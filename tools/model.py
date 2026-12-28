"""Tries every distribution of honest relay votes for one slot (version with zones).
Zone Z: s relays. Weak approval: q from Z; finality and burning: c = max(q, s+f-q+1) signatures from Z.
t of the malicious relays are inside Z; all of them sign everything. An honest relay gives one vote per nullifier.
Solvency: accepted copies <= K - refund."""
from functools import lru_cache

@lru_cache(None)
def parts(total, top):
    if total == 0: return ((),)
    return tuple((a,) + r for a in range(min(total, top), 0, -1) for r in parts(total - a, a))

def check(n, f, q, s, fin=None):
    K, c, most, worst = max(1, (s - f) // (q - f)), fin or max(q, s + f - q + 1), 0, -99
    for t in range(max(0, f - (n - s)), min(f, s) + 1):
        h = s - t
        for burn in range(h + 1):
            for voted in range(h - burn + 1):
                for xs in parts(voted, voted):
                    copies = sum(x + t >= q for x in xs)
                    credit = K if burn + t >= c else (K - 1 if any(x + t >= c for x in xs) else 0)
                    most, worst = max(most, copies), max(worst, copies - (K - credit))
    return K, c, most, worst

def pass_ok(n, f, q, s, need=None):
    """PASS (v0.40): in a zone with K=1, can two copies of a note, or one copy and a CLAIM (n-f), both be approved? An honest relay approves one option."""
    need = need or n - f
    for t in range(max(0, f - (n - s)), min(f, s) + 1):
        h, out = s - t, (n - s) - (f - t)
        for x in range(h + 1):
            for y in range(h - x + 1):
                claim = (h - x - y) + out + f >= need   # all remaining honest relays vote for the claim
                if (x + t >= q) + (y + t >= q) + claim > 1: return False
    return True

if __name__ == "__main__":
    good = weakc = one = 0
    for n in range(4, 17):
        for f in range(0, (n - 1) // 3 + 1):
            for q in range(f + 1, n - f + 1):   # q > f is enough for safety
                for s in range(q, n + 1):
                    K, c, most, worst = check(n, f, q, s)
                    assert most == K and worst <= 0, (n, f, q, s, K, c, most, worst)
                    assert (K == 1) == (s + f - q + 1 <= q), (n, f, q, s)   # K=1 <=> a weak approval is already final
                    if q > 2 * f: assert s < 3 * f + 1 or c <= s - f or c == q, (n, f, q, s)   # finality can be reached with honest relays
                    good += 1; one += K == 1
                    if K > 1 and c > q: weakc += check(n, f, q, s, c - 1)[3] > 0
    print(f"PASS: {good} parameters: no loss, the bound is tight (K=1 in {one} of them).")
    print(f"negative control: with finality threshold c-1 a hole was found for {weakc} parameters.")
    assert weakc
    ps = [(n, f, q, s) for n in range(4, 25) for f in range(0, (n-1)//3+1) for q in range(2*f+1, n-f+1) for s in range(q, n+1) if (s-f)//(q-f) <= 1]
    assert all(pass_ok(*x) for x in ps)
    bad = sum(not pass_ok(n, f, q, s, n-f-1) for n, f, q, s in ps); assert bad
    print(f"PASS: for {len(ps)} parameters a note is either spent once or claimed; with claim threshold n-f-1 both would happen for {bad} of them.")
