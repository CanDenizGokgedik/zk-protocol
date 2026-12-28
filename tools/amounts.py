#!/usr/bin/env python3
"""How well can an attacker who also knows amounts trace money?
Relays see no amounts. A merchant knows what it received, a payer what it paid; neither learns the change. Amounts therefore give inequalities,
not equalities: a note cannot be smaller than the sum of what was spent from it. All relays are attackers; a share `pay` of merchants and
payers also share their amounts (1: everyone).
The attacker filters the balance distribution of every leaf in time order and sums paths over (leaf, balance). Questions:
  source: which payment did the money of this purchase first come from? (a merchant finds the customer's employer)
  both ends: which purchase did a customer who came back on the same chain make in between? (the question of revisit.py)
  large: `source`, only for the most expensive 10% of purchases
Approximation: "each leaf is spent at most once" is not used. Check: the assigned probability must match the true frequency.
Assumptions (synthetic): those of revisit.py; log-normal amounts (median income 20, purchase 5 units, sigma 1), independent of habits.
Table in docs/MEASUREMENTS.md: `amounts.py 6 70` (22 min on an M1); the short default run only tests the tool."""
import math, random, sys
import numpy as np
from multiprocessing import Pool
from crowd import habit

AGAIN, SEE, TOP = 0.75, 1 / 60, 256
EAGER, QUICK, SLOW, EVERY = 0.5, 5 / 60, 24.0, 1

def law(mid, sigma=1.0):
    """log-normal truncated to the integers 1..TOP-1"""
    c = [0.5 * (1 + math.erf(math.log((x + .5) / mid) / sigma / math.sqrt(2))) for x in range(TOP)]
    p = np.diff([0] + c); p[0] = 0
    return p / p.sum()
INCOME, BUY = law(20), law(5)
UNSEEN = np.array([[BUY[b - c] if b >= c else 0 for c in range(TOP)] for b in range(TOP)])   # balance b -> c, amount unknown

def spend(v, a):       # balance distribution -> after the purchase (its sum: probability of being possible)
    if a < 0: return v @ UNSEEN
    out = np.zeros_like(v); out[:TOP - a] = v[a:]; return out
def before(g, a):      # the same step backwards: g(rest) -> g(before)
    if a < 0: return UNSEEN @ g
    out = np.zeros_like(g); out[a:] = g[:TOP - a]; return out

def world(rate, extra, days, seed):
    r = random.Random(seed)
    def chain(t, bal):
        out = []
        while r.random() < AGAIN:
            a = r.choices(range(TOP), BUY)[0]
            if a > bal: break       # if it is not enough the note leaves the chain
            t = (math.floor(t / EVERY) + 1) * EVERY + r.expovariate(1 / (QUICK if r.random() < EAGER else SLOW)) + r.random() * extra
            bal -= a; out.append((t, a))
        return out
    pay = lambda: r.choices(range(TOP), INCOME)[0]
    per = rate / 24 / (sum(len(chain(0, pay())) for _ in range(20000)) / 20000)
    leaves, t = [], 0.0      # (time, amount, previous); amount: of the income, or what the purchase spent
    while (t := t + r.expovariate(per)) < days * 24:
        a = pay(); leaves.append((t, a, -1)); prev = len(leaves) - 1
        for u, b in chain(t, a):
            if u > days * 24: break
            leaves.append((u, b, prev)); prev = len(leaves) - 1
    order = sorted(range(len(leaves)), key=lambda i: leaves[i][0])
    at = {i: n for n, i in enumerate(order)}; at[-1] = -1
    return np.array([leaves[i][0] for i in order]), [leaves[i][1] for i in order], [at[leaves[i][2]] for i in order]

def run(rate, extra, share, days, seed, most):
    u, amt, par = world(rate, extra, days, seed)
    cdf, n, r = habit(EAGER, QUICK, SLOW, extra), len(u), random.Random(seed + 1)
    seen = [a if r.random() < share else -1 for a in amt]
    lo, born = np.floor(u / SEE) * SEE, (np.floor(u / EVERY) + 1) * EVERY
    span = 8 * SLOW + extra + EVERY
    D, W, first = np.zeros((n, TOP)), [None] * n, np.searchsorted(u, u - span)
    for j in range(n):
        if par[j] < 0:
            if seen[j] < 0: D[j] = INCOME
            else: D[j, seen[j]] = 1
            continue
        gap = lo[j] - born[first[j]:j]
        w = np.where(gap > -SEE, cdf(gap + SEE) - cdf(gap), 0)
        v = spend(w @ D[first[j]:j], seen[j])
        s = v.sum()
        if s <= 0: D[j] = INCOME; W[j] = 0 * w; continue
        W[j], D[j] = w / s, v / s
    def back(e, a):
        """G[k - a](b): sum of the paths from leaf k with balance b to e"""
        G = np.zeros((e - a, TOP))
        for j in range(e, a, -1):
            if W[j] is None: continue
            h = before(np.ones(TOP) if j == e else G[j - a], seen[j])
            f = max(first[j], a)
            G[f - a:j - a] += np.outer(W[j][f - first[j]:], h)
        return G
    def ups(x):
        v = []
        while par[x] >= 0: x = par[x]; v.append(x)
        return v
    out = {"source": [], "large": [], "both ends": []}
    good = [e for e in range(n) if par[e] >= 0 and u[e] > 1.5 * span]
    big = sorted(good, key=lambda e: -amt[e])[:len(good) // 10]
    r.shuffle(good); r.shuffle(big)
    for name, es in (("source", good[:most]), ("large", big[:most])):
        for e in es:
            a = int(np.searchsorted(u, u[e] - 1.5 * span))
            p = (D[a:e] * back(e, a)).sum(1)
            p[[par[k] >= 0 for k in range(a, e)]] = 0
            i = int(p.argmax()); out[name].append((a + i == ups(e)[-1], p[i]))
    pairs = [(x, e, k) for e in good for k, x in enumerate(ups(e)) if k and par[x] >= 0]
    r.shuffle(pairs)
    for a, e, k in pairs[:most]:
        G, F = back(e, a), np.zeros((e - a, TOP)); F[0] = D[a]
        for j in range(a + 1, e):
            if W[j] is None: continue
            f = max(first[j], a)
            F[j - a] = spend(W[j][f - first[j]:] @ F[f - a:j - a], seen[j])
        p = (F * G).sum(1)
        direct = W[e][a - first[e]] * (D[a] @ before(np.ones(TOP), seen[e])) if a >= first[e] else 0
        p /= p[0] - direct; p[0] = 0
        i = int(p.argmax()); out["both ends"].append((a + i in ups(e)[:k], p[i]))
    return out

CASES = [(rate, extra, share) for rate in (20, 100) for extra in (0, 24) for share in (0, .5, 1)]
def job(x): c, s, most = x; return c, run(*c, {20: 90, 100: 40}[c[0]], s, most)

if __name__ == "__main__":
    seeds, most = int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) if len(sys.argv) > 2 else 40
    got = {c: {} for c in CASES}
    with Pool(4) as p:
        for c, o in p.imap_unordered(job, [(c, s, most) for c in CASES[::-1] for s in range(seeds)], chunksize=1):
            for k, v in o.items(): got[c].setdefault(k, []).extend(v)
    print("Share found correctly (+- one standard error) [assigned probability; count]")
    print("PASS/day delay sharing amounts | source | source, most expensive 10% | both ends")
    for c in CASES:
        cells = []
        for k in ("source", "large", "both ends"):
            a = np.array(got[c][k], float); m, q = a.mean(0); e = math.sqrt(max(m * (1 - m), 1e-3) / len(a))
            cells.append(f"{100 * m:.1f}% +- {100 * e:.1f} [{100 * q:.1f}%; {len(a)}]")
            if k != "large": assert abs(m - q) < 4 * math.sqrt(q * (1 - q) / len(a)) + .02, (c, k, m, q)
        print(f"{c[0]:8} {c[1]:7} {str(round(100 * c[2])) + '%':>14} | " + " | ".join(cells), flush=True)
