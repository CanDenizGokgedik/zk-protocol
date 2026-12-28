"""Comparison with the anonymous payment of Zef (arXiv 2201.05671). ZEF'S CODE WAS NOT RUN: round structure from its paper, cities from our demo.
Network time only; cryptography is FREE on both sides (in Zef's favour: it reports 142 ms for verification on its own machines, ours takes ~3 ms).
  accept: 1 round in Zef (paper: final once the certificate R* is formed), q approvals from the zone here
  coin:   2 rounds in Zef; the recipient then holds money that can be spent again. Our counterpart is CLAIM, not computed here.
  Zef*:   a setting that is NOT in the paper: the smallest quorum that prevents double spending when n > 3f+1, floor((n+f)/2)+1."""
from itertools import combinations
from math import radians as r, sin, cos, asin, sqrt
C = [(41,29),(50,9),(51.5,0),(40.7,-74),(37.8,-122),(-23.5,-46.6),(-26,28),(19,73),(1.3,103.8),(35.7,139.7),(-33.9,151.2),(6.5,3.4)]
def rtt(a, b):
    (p, l), (q, m) = [(r(x), r(y)) for x, y in (C[a], C[b])]
    return 2*6371*asin(sqrt(sin((q-p)/2)**2 + cos(p)*cos(q)*sin((m-l)/2)**2))/100 + 5
D = [[rtt(a, b) for b in range(12)] for a in range(12)]
kth = lambda c, z, k: sorted(D[c][i] for i in z)[k-1]
mean = lambda v: sum(v)/len(v)
def menu(f, m=4):
    Z = [[kth(c, z, 2*f+1) for c in range(12)] for z in combinations(range(12), 3*f+1)]; best = [1e9]*12
    for _ in range(m): best = min(([min(a, b) for a, b in zip(best, z)] for z in Z), key=sum)
    return mean(best)
if __name__ == "__main__":
    print(f"{'f':>2}{'ours: accept':>13}{'Zef accept':>11}{'Zef coin':>12}{'Zef* accept':>12}{'Zef* coin':>13}   mean ms, network only")
    for f in (1, 2, 3):
        z, s = (mean([kth(c, range(12), k) for c in range(12)]) for k in (12-f, (12+f)//2+1))
        print(f"{f:>2}{menu(f):>13.0f}{z:>11.0f}{2*z:>12.0f}{s:>12.0f}{2*s:>13.0f}")
