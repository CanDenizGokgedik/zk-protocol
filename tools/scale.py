"""How does the gain of a small zone change with n and f? A zone with K=1 needs at least 3f+1 relays (q=2f+1); as f approaches n/3 the zone becomes the whole network.
Relays are in large cities in proportion to population, 2000 users, latency estimated from distance; mean of 5 random placements.
  menu 4: four zones of 3f+1     fixed: one zone of 3f+1
  majority: floor((n+f)/2)+1 approvals from the whole network, the smallest quorum that prevents double spending without collateral (THE FAIR RIVAL)     full: n-f approvals
Candidate zones: the 3f+1 nearest neighbours of every relay and 300 random zones over the whole network; menu by greedy search + swaps."""
import contextlib, io, numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    import anon
C = np.array([u[:2] for u in anon.U], float); w = anon.w/anon.w.sum()
def run(n, f, seed, users=2000):
    rng = np.random.default_rng(seed)
    P = C[rng.choice(len(C), users, p=w)] + rng.normal(0, 2, (users, 2))
    R = C[rng.choice(len(C), n, p=w)] + rng.normal(0, .5, (n, 2))
    D, s, q = anon.dist(P, R)+5, 3*f+1, 2*f+1
    near = np.argsort(anon.dist(R, R), 1)[:, :s]
    Z = np.unique(np.sort(np.r_[near, np.argsort(rng.random((300, n)), 1)[:, :s]], 1), axis=0)
    L = np.stack([np.partition(D[:, z], q-1, 1)[:, q-1] for z in Z], 1)
    def pick(m):
        best, M = np.full(users, 1e9), []
        for _ in range(m):
            j = int(np.minimum(best[:, None], L).mean(0).argmin()); M.append(j); best = np.minimum(best, L[:, j])
        while True:
            cur, moved = L[:, M].min(1).mean(), False
            for i in range(m):
                rest = L[:, M[:i]+M[i+1:]].min(1) if m > 1 else np.full(users, 1e9)
                c = np.minimum(rest[:, None], L).mean(0); j = int(c.argmin())
                if c[j] < cur-1e-9: M[i], cur, moved = j, c[j], True
            if not moved: return L[:, M].min(1)
    full = np.partition(D, n-f-1, 1)[:, n-f-1]; g = (n+f)//2; maj = np.partition(D, g, 1)[:, g]
    return [x for a in (pick(4), pick(1), maj, full) for x in (a.mean(), np.percentile(a, 95))]
if __name__ == "__main__":
    print(f"{'n':>3}{'f':>4}{'f/n':>6}{'zone':>7}{'menu 4':>14}{'fixed':>14}{'majority':>14}{'full':>14}   mean / 95% ms")
    for n in (12, 24, 48, 64):
        for f in sorted({1, n//12, n//8, n//6, n//4, (n-1)//3}):
            r = np.mean([run(n, f, sd) for sd in range(5)], 0)
            print(f"{n:>3}{f:>4}{f/n:>6.2f}{3*f+1:>7}" + "".join(f"{r[i]:>8.0f} /{r[i+1]:>4.0f}" for i in (0, 2, 4, 6)))
