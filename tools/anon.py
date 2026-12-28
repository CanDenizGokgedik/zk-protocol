"""How much does choosing a zone give away? n=12, f=1, q=3, s=4 (K=1). Latency = the q-th nearest relay in the zone (estimated RTT).
The attacker knows the location and selection rule of every account and sees Z in a SPEND.
  L = sum_Z max_u P(Z|u): the anonymity set shrinks from N to N/L at worst (min-capacity; an upper bound for any prior knowledge).
  crowd = how many of 1000 reservations share a Z, for the unluckiest 10% of users (the same Z -> spends can be linked)."""
import itertools, numpy as np
R = [(41,29),(50,9),(51.5,0),(40.7,-74),(37.8,-122),(-23.5,-46.6),(-26,28),(19,73),(1.3,103.8),(35.7,139.7),(-33.9,151.2),(6.5,3.4)]
# large cities: latitude, longitude, approximate population (millions)
U = [(35.7,139.7,37),(28.6,77.2,32),(31.2,121.5,28),(23.8,90.4,22),(-23.5,-46.6,22),(19.4,-99.1,22),(30,31.2,21),(39.9,116.4,21),
     (19.1,72.9,21),(34.7,135.5,19),(24.9,67,17),(29.6,106.5,17),(41,29,16),(-4.3,15.3,16),(6.5,3.4,15),(-34.6,-58.4,15),(22.6,88.4,15),
     (14.6,121,14),(23.1,113.3,14),(-22.9,-43.2,13),(40.7,-74,19),(34,-118.2,12),(55.8,37.6,12),(13.1,80.3,11),(48.9,2.4,11),(-6.2,106.8,11),
     (13.8,100.5,11),(51.5,-.1,9),(4.7,-74.1,11),(-12,-77,11),(35.7,51.4,9),(37.6,127,10),(41.9,-87.6,9),(1.3,103.8,6),(-26.2,28,6),
     (40.4,-3.7,7),(52.5,13.4,4),(-33.9,151.2,5),(43.7,-79.4,6),(37.8,-122.4,5),(-1.3,36.8,5),(24.7,46.7,7)]
q, s, N = 3, 4, 4000
rng = np.random.default_rng(1)
def dist(a, b):  # ms; a metric
    a, b = np.radians(a)[:, None], np.radians(b)[None]
    h = np.sin((b[..., 0]-a[..., 0])/2)**2 + np.cos(a[..., 0])*np.cos(b[..., 0])*np.sin((b[..., 1]-a[..., 1])/2)**2
    return 2*6371*np.arcsin(np.sqrt(np.clip(h, 0, 1)))/100
w = np.array([u[2] for u in U], float)
pos = np.array([u[:2] for u in U], float)[rng.choice(len(U), N, p=w/w.sum())] + rng.normal(0, 2, (N, 2))
D = dist(pos, np.array(R, float)) + 5
Z = np.array(list(itertools.combinations(range(12), s)))
LAT = np.sort(D[:, Z], axis=2)[:, :, q-1]          # user x zone
def menu(m):                                        # greedy + swaps
    best = np.full(N, 1e9); M = []
    for _ in range(m):
        j = int(np.minimum(best[:, None], LAT).mean(0).argmin()); M.append(j); best = np.minimum(best, LAT[:, j])
    while True:
        cur, moved = LAT[:, M].min(1).mean(), False
        for i in range(m):
            rest = LAT[:, M[:i]+M[i+1:]].min(1) if m > 1 else np.full(N, 1e9)
            c = np.minimum(rest[:, None], LAT).mean(0); j = int(c.argmin())
            if c[j] < cur - 1e-9: M[i], cur, moved = j, c[j], True
        if not moved: return M
def probs(lat, beta):                               # P(Z|u) ~ exp(-beta*latency/2); beta=None: the fastest
    if beta is None: return (np.arange(lat.shape[1]) == lat.argmin(1)[:, None]).astype(float)
    e = np.exp(-beta/2*(lat - lat.min(1, keepdims=True))); return e/e.sum(1, keepdims=True)
def row(name, P, lat):
    l = (P*lat).sum(1); share = P.mean(0)
    crowd = np.sort((P*share).sum(1)*1000)[N//10]
    print(f"{name:<34}{l.mean():>6.0f}{np.percentile(l, 95):>7.0f}{P.max(0).sum():>8.2f}{crowd:>10.0f}")
print(f"{'rule':<34}{'avg ms':>6}{'95%':>7}{'L':>8}{'crowd':>10}")
row("free: nearest zone (495 candidates)", probs(LAT, None), LAT)
# K>1: Z is the same for everyone, but which q relays signed is visible
near = np.sort(np.argsort(D, 1)[:, :q], 1); _, inv = np.unique(near, axis=0, return_inverse=True); inv = inv.ravel()
row("all (K=5), ask the nearest 3", (np.arange(inv.max()+1) == inv[:, None]).astype(float), np.repeat(np.sort(D, 1)[:, [q-1]], inv.max()+1, 1))
for b in (.1, .03): row(f"free, noise beta={b}", probs(LAT, b), LAT)
for m in (1, 2, 3, 4, 6, 8, 12):
    L = LAT[:, menu(m)]; row(f"menu {m}", probs(L, None), L)
    if m in (4, 8):
        for b in (.1, .03, .01): row(f"menu {m}, noise beta={b}", probs(L, b), L)
# Picking from the menu but asking only the nearest q relays shows the signers too
for m in (4,):
    M = menu(m); c = LAT[:, M].argmin(1); zz = Z[M][c]
    who = np.sort(np.take_along_axis(zz, np.argsort(np.take_along_axis(D, zz, 1), 1)[:, :q], 1), 1)
    _, inv = np.unique(np.c_[c, who], axis=0, return_inverse=True); inv = inv.ravel(); k = inv.max()+1
    row(f"menu {m}, ask only the nearest 3", (np.arange(k) == inv[:, None]).astype(float), np.repeat(LAT[:, M].min(1)[:, None], k, 1))
# Test of the noisy choice: P(Z|u)/P(Z|v) <= exp(beta*d(u,v))
I = rng.choice(N, 300, replace=False); d = dist(pos[I], pos[I]); worst = -1e9
for m, b in itertools.product((2, 4, 8), (.01, .03, .1)):
    lp = np.log(probs(LAT[I][:, menu(m)], b)); worst = max(worst, ((lp[:, None]-lp[None]).max(2) - b*d).max())
print("noise bound:", "not violated" if worst < 1e-9 else f"VIOLATED {worst}", "(300x300 pairs, 9 settings)"); assert worst < 1e-9
