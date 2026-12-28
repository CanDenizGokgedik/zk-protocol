"""When does more collateral (K > 1) help? Two options with the same collateral:
  big: one zone, K(s) times the collateral        pack: B separate zones with K=1 each (B times in total)
The user goes to a random large city; some relays may be out of reach. n=12, f=1, q=3, RTT estimated from distance.
Both sides are optimised separately for each scenario (they know it): big by full search, pack by greedy search + swaps."""
import itertools, math, contextlib, io, numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    import anon
q, f, n = 3, 1, 12
K = lambda s, q=q, f=f: max(1, (s-f)//(q-f))
rng = np.random.default_rng(2)
N = 1500; D = anon.D[:N]; FAIL = 1e6
def lat(D, s):
    Z = np.array(list(itertools.combinations(range(n), s)))
    return np.concatenate([np.partition(D[:, z], q-1, axis=2)[:, :, q-1] for z in np.array_split(Z, 8)], 1)
def pack(L, b):
    best = np.full(len(L), FAIL); M = []
    for _ in range(b):
        j = int(np.minimum(best[:, None], L).mean(0).argmin()); M.append(j); best = np.minimum(best, L[:, j])
    while True:
        cur, moved = L[:, M].min(1).mean(), False
        for i in range(b):
            rest = L[:, M[:i]+M[i+1:]].min(1) if b > 1 else np.full(len(L), FAIL)
            c = np.minimum(rest[:, None], L).mean(0); j = int(c.argmin())
            if c[j] < cur-1e-9: M[i], cur, moved = j, c[j], True
        if not moved: return L[:, M].min(1)
def show(x):
    ok = x < FAIL; return f"{100*ok.mean():5.1f}% {x[ok].mean():4.0f}ms"
def cut(kind, k):
    m = D.copy()
    if kind == "random": bad = np.argsort(rng.random(D.shape), 1)[:, :k]
    else: bad = np.argsort(D, 1)[:, n-k:]                       # only the nearest n-k relays can be reached
    np.put_along_axis(m, bad, FAIL, 1); return m
def measure():
    sizes = {b: max(s for s in range(q, n+1) if K(s) == b) for b in range(1, 6)}
    print("share of users able to pay, their mean approval time (big | pack)")
    print(f"{'scenario':<26}" + "".join(f"{'collateral '+str(b)+'x':>32}" for b in (1, 3, 5)))
    for name, m in [("no outage", D)] + [(f"{k} random relays down", cut("random", k)) for k in (1, 3, 5)] \
                 + [(f"only the nearest {n-k}", cut("regional", k)) for k in (6, 7, 8, 9)]:
        L4, out = lat(m, 4), ""
        for b in (1, 3, 5):
            L = lat(m, sizes[b]); out += f"{show(L[:, L.mean(0).argmin()])+' |'+show(pack(L4, b)):>32}"
        print(f"{name:<26}{out}")
def cover_cost(s, q, f):
    """Cheapest total K of a pack of zones that contains every q of s relays (full search)."""
    todo = {c: i for i, c in enumerate(itertools.combinations(range(s), q))}; full = (1 << len(todo))-1
    zones = []
    for r in range(q, s+1):
        if r < s and K(r+1, q, f) == K(r, q, f): continue       # a larger one costs the same
        for z in itertools.combinations(range(s), r): zones.append((sum(1 << todo[c] for c in itertools.combinations(z, q)), K(r, q, f)))
    best = K(s, q, f)                                           # one big zone
    def go(done, cost):
        nonlocal best
        if cost >= best: return
        if done == full: best = cost; return
        low = (~done & full) & -(~done & full)
        for m, k in zones:
            if m & low: go(done | m, cost+k)
    go(0, 0); return best
def schonheim(v, k, t):
    x = 1
    for i in range(t-1, -1, -1): x = -(-(v-i)*x//(k-i))
    return x
if __name__ == "__main__":
    measure()
    c = [(s, q_, f_) for f_ in range(0, 3) for q_ in range(f_+1, 6) for s in range(q_, 9)]
    for a in c: assert cover_cost(*a) == K(*a), a
    print(f"guarantee: for {len(c)} (s,q,f) no pack that covers every q-subset is cheaper than K(s)")
    print(f"every 3 of 12 relays with K=1 zones only: at least {schonheim(12, 2*q-f-1, q)} zones (Schonheim bound); one zone {K(12)}x")
