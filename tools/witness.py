"""How many failures does witnessing of numbers (`src/witness.rs`, strict mode) survive? All sets are tried in small networks.

A relay gives its answer once n-1-f other relays have its number on disk. When it starts from an old backup it waits for answers of n-1-f others. Of the others, b are malicious
(they hide what they know) and r-1 were rolled back at the same time (they forgot the number). It is missed if all common members of the writers and the responders are among these."""
import sys
from itertools import combinations

def missed(n, f, bad):
    """The first `bad` of the others do not know or hide it; can a rolled-back relay start unnoticed?"""
    others, k = range(n - 1), n - 1 - f
    return any(all(i < bad for i in set(a) & set(b)) for a in combinations(others, k) for b in combinations(others, k))

ok = True
print("  n  f | survives  b+r | n-1-2f")
for f in range(1, 4):
    for n in range(3 * f + 1, min(3 * f + 5, 12)):
        # b+r: those bad at the same time, itself included
        most = max((t for t in range(1, n) if not missed(n, f, t - 1)), default=0)
        ok &= most == n - 1 - 2 * f
        print(f"{n:3}{f:3} | {most:13} | {n - 1 - 2 * f}")
print("PASS: the bound is exactly n-1-2f; f for n=3f+1" if ok else "FAIL")
sys.exit(not ok)
