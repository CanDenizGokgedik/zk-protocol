#!/usr/bin/env python3
"""Can a merchant who sees the same customer twice find the purchases the customer made elsewhere in between?
The merchant recognises its own leaf in a payment; the other leaf in the certificate is the customer's change. If the customer spends that change in a chain and
comes back, the merchant knows both ends of the path. All relays work with the merchant: they see the time of every PASS.
The attacker links each PASS to earlier leaves with Bayes weights (the density of crowd.py) and sums all paths between the two ends.
  both ends: the change of the first visit and the second visit are on the same chain (the attacker knows this: the worst case)
  one end: the visits were paid with unrelated notes; the attacker follows the change of one forward and the money of the other backward
Cell: how often the PASS that the attacker finds most likely really belongs to the customer.
Approximation: "each leaf is spent at most once" is not used for other users. Check: the assigned probability must match the true frequency.
Assumptions (synthetic): one zone, Poisson income, independent habits, one chain of money per customer. Times in hours."""
import math, random, sys
import numpy as np
from multiprocessing import Pool
from crowd import habit

AGAIN, SEE = 0.75, 1 / 60   # probability that change is spent again; resolution of the observation

def world(rate, every, extra, days, seed, eager, quick, slow):
    """rate: PASSes per day in the zone. Returns: times of PASSes, the previous link of each (-1: from income), times of income leaves."""
    r, end = random.Random(seed), days * 24
    income, ev, t = [], [], 0.0
    per = rate / 24 * (1 - AGAIN) / AGAIN   # on average AGAIN/(1-AGAIN) PASSes per income
    while True:
        t += r.expovariate(per)
        if t > end: break
        income.append(t); born, prev = t, None
        while r.random() < AGAIN:
            k = (math.floor(born / every) + 1) * every
            u = k + r.expovariate(1 / (quick if r.random() < eager else slow)) + r.random() * extra
            if u > end: break
            ev.append((u, prev)); prev = len(ev) - 1; born = u
    order = sorted(range(len(ev)), key=lambda i: ev[i][0])
    at = {i: n for n, i in enumerate(order)}
    return np.array([ev[i][0] for i in order]), [at[ev[i][1]] if ev[i][1] is not None else -1 for i in order], np.array(income)

def run(rate, every, extra, days, seed, eager=0.5, quick=5 / 60, slow=24.0, most=400):
    u, par, inc = world(rate, every, extra, days, seed, eager, quick, slow)
    cdf = habit(eager, quick, slow, extra)
    n, lo = len(u), np.floor(u / SEE) * SEE
    tick = lambda t: (np.floor(t / every) + 1) * every
    # Weight per tick. Which of the two leaves of a PASS is the change is not known: 1/2 each, 1 in total. Recipients do not
    # spend with PASS (they collect); if they did there would be more candidates and a weaker attack.
    born = tick(u)
    ks, cnt = np.unique(np.concatenate([born, tick(inc)]), return_counts=True)
    total = np.array([(cnt[ks < x + SEE] * (cdf(x + SEE - ks[ks < x + SEE]) - cdf(x - ks[ks < x + SEE]))).sum() for x in lo])
    r, out = random.Random(seed + 1), {"both": [], "forward": [], "back": [], "skipped": 0}
    kids = {p: i for i, p in enumerate(par) if p >= 0}
    def up(x):
        v = []
        while par[x] >= 0: x = par[x]; v.append(x)
        return v
    def down(x):
        v = []
        while x in kids: x = kids[x]; v.append(x)
        return v
    def links(a, b):
        """PASSes between a and b, and the weight of the change of i being spent in j"""
        ids = np.arange(a, b + 1)
        gap = lo[ids][None, :] - born[ids][:, None]
        return np.triu(np.where(gap > -SEE, cdf(gap + SEE) - cdf(gap), 0) / total[ids][None, :], 1)
    def flow(A):   # sum of all paths from the first node to every node
        F = np.zeros(len(A)); F[0] = 1
        for j in range(1, len(A)): F[j] = F[:j] @ A[:j, j]
        return F
    note = lambda name, p, first, true: out[name].append((len(true), first + int(p.argmax()) in true, float(p.max())))
    span = 8 * slow + extra + every
    # both ends: two visits on one chain with at least one purchase in between; the attacker knows only "at least one"
    pairs = [(x, e, k) for e in range(n) for k, x in enumerate(up(e)) if k]
    r.shuffle(pairs)
    for a, e, k in pairs[:most]:
        if e - a > 4000: out["skipped"] += 1; continue
        A = links(a, e); A[0, -1] = 0
        F, B = flow(A), flow(A[::-1, ::-1].T)[::-1]
        p = F * B / F[-1]; p[0] = p[-1] = 0
        note("both", p, a, up(e)[:k])
    # one end: what follows and precedes a random PASS; the chain may also end or begin there
    inside = np.flatnonzero((u > span) & (u < u[-1] - span))
    for x in r.sample(list(map(int, inside)), min(most // 2, len(inside))):
        b = min(int(np.searchsorted(u, u[x] + span)), x + 4000, n - 1)
        F = flow(links(x, b)); F[0] = 0; note("forward", F, x, down(x))
        a = max(int(np.searchsorted(u, u[x] - span)), x - 4000, 0)
        B = flow(links(a, x)[::-1, ::-1].T)[::-1].copy(); B[-1] = 0; note("back", B, a, up(x))
    return out

CASES = [(20, 1, 0), (20, 1, 24), (100, 1, 0), (100, 24, 0), (100, 1, 24)]
def job(a):
    (rate, every, extra), seed = a
    return a[0], run(rate, every, extra, {20: 150, 100: 60}[rate], seed)

if __name__ == "__main__":
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    got = {c: {} for c in CASES}
    with Pool(4) as p:
        for c, o in p.imap_unordered(job, [(c, s) for c in CASES[::-1] for s in range(seeds)], chunksize=1):
            for k, v in o.items(): got[c][k] = got[c][k] + v if k in got[c] else v
    print("Another purchase of the customer named correctly; [count; over all samples: right / assigned]")
    print("PASS/day interval delay | both ends | forward from the first visit | backward from the last visit")
    for c in CASES:
        cells = []
        for k in ("both", "forward", "back"):
            a = np.array(got[c][k], float)
            has = a[a[:, 0] > 0]   # those who really have another purchase
            hit, conf = a[:, 1].mean(), a[:, 2].mean()
            cells.append(f"{100 * has[:, 1].mean():.1f}% [{len(a)}; {100 * hit:.1f}% / {100 * conf:.1f}%]")
            assert abs(hit - conf) < 5 * math.sqrt(max(conf * (1 - conf), 1e-3) / len(a)) + .01, (c, k, hit, conf)
        print(f"{c[0]:8} {c[1]:6} {c[2]:7} | " + " | ".join(cells) + (f"  skipped {got[c]['skipped']}" if got[c]["skipped"] else ""), flush=True)
