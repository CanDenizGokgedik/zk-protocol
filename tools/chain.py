#!/usr/bin/env python3
"""When received money is spent again and again (a chain of PASSes), can an attacker trace it to the first payment?
The attacker sees the time of every PASS and the two leaves it adds to the list (the recipient's part, the change), not which leaf is spent.
For every PASS it gives Bayes weights to the earlier leaves (the same density as crowd.py) and multiplies them along the chain to the first payment.
Approximation: "each leaf is spent at most once" is not used; with it the attacker could do somewhat better.
Check: the average probability the attacker assigns to its guess must equal how often it is right.
Assumptions (synthetic): one zone (money does not leave it: the best case for the attacker), Poisson arrivals, independent habits. Times in hours."""
import heapq, math, random, sys
import numpy as np
from multiprocessing import Pool
from crowd import habit

def run(rate, every, extra, again, days, seed, eager=0.5, quick=5 / 60, slow=24.0):
    """again: probability that a leaf is spent with a PASS. Returns per PASS (depth, found the first payment, probability assigned to it)."""
    r, cdf, see = random.Random(seed), habit(eager, quick, slow, extra), 1 / 60
    end = days * 24
    ticks = [[] for _ in range(int(end / every) + 2)]  # tick -> leaf numbers
    origin, depth, queue = [], [], []  # leaf -> true first payment, depth
    def leaf(t, src, d):
        i, k = len(origin), int(t // every) + 1
        origin.append(src); depth.append(d)
        if k < len(ticks): ticks[k].append(i)
        if r.random() < again:
            hurry = r.random() < eager
            u = k * every + r.expovariate(1 / (quick if hurry else slow)) + r.random() * extra
            if u < end: heapq.heappush(queue, (u, i))
    t, n = r.expovariate(rate / 24), 0
    cap = int(rate * days * 1.3) + 50
    post = {}  # leaf -> distribution over first payments; a single point for a leaf from outside
    out = []
    while t < end or queue:
        if t < end and (not queue or t < queue[0][0]):
            post[len(origin)] = n; leaf(t, n, 0); n += 1
            t += r.expovariate(rate / 24)
            continue
        u, i = heapq.heappop(queue)
        lo, q, s = math.floor(u / see) * see, np.zeros(cap), 0.0
        ks = np.arange(int(u // every) + 1)
        ws = cdf(lo + see - ks * every) - cdf(lo - ks * every)
        for k in np.flatnonzero(ws > 1e-9):
            w = float(ws[k])
            for j in ticks[k]:
                s += w
                p = post[j]
                if isinstance(p, int): q[p] += w
                else: q += w * p
        q /= s
        top = int(q.argmax())
        out.append((depth[i] + 1, top == origin[i], float(q[top])))
        q = q.astype(np.float32)
        for _ in range(2): post[len(origin)] = q; leaf(u, origin[i], depth[i] + 1)
    return out

CASES = [(rate, every, extra) for rate in (20, 100) for every, extra in ((1, 0), (24, 0), (1, 24))]
def job(a):
    (rate, every, extra), seed = a
    return a[0], run(rate, every, extra, 0.4, 60 if rate == 20 else 14, seed)

if __name__ == "__main__":
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    got = {c: [] for c in CASES}
    with Pool(4) as p:
        for c, o in p.imap_unordered(job, [(c, s) for c in CASES for s in range(seeds)]): got[c] += o
    print("payments/day interval delay | depth: first payment found (assigned probability) [count]")
    for c in CASES:
        o = got[c]; cells = []
        for d in (1, 2, 3, 4):
            x = [y for y in o if y[0] == d]
            cells.append(f"{d}: {100 * np.mean([y[1] for y in x]):.1f}% ({100 * np.mean([y[2] for y in x]):.1f}%) [{len(x)}]" if x else f"{d}: -")
        hit, conf, m = np.mean([y[1] for y in o]), np.mean([y[2] for y in o]), len(o)
        err = 4 * math.sqrt(max(hit * (1 - hit), 1e-4) / m) + 0.01
        print(f"{c[0]:9} {c[1]:6} {c[2]:7} | " + "  ".join(cells) + f"   all {100 * hit:.1f}% ({100 * conf:.1f}%)", flush=True)
        assert abs(hit - conf) < err, "the attacker's confidence does not match reality"
