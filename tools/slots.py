"""Equal and doubling slots with the same collateral (K=1): how many payments can be made with one spend each, without splitting?
Amounts are log-normal with spread `sigma`. The collateral is `C` times the median amount. Each trial runs until the reservation is not enough.
Policy: the smallest free slot that covers the amount. A synthetic distribution, not real payment data."""
import numpy as np
rng = np.random.default_rng(1)
def run(slots, pay):
    """(payments made before the first refusal, payments made if refused ones are skipped)"""
    s, first, done = sorted(slots), None, 0
    for a in pay:
        k = next((k for k, v in enumerate(s) if v >= a), None)
        if k is None: first = done if first is None else first
        else: s.pop(k); done += 1
    return (done if first is None else first), done
flat, geo = lambda C: [C / 8] * 8, lambda C: [C / 255 * 2 ** i for i in range(8)]
assert run([1] * 8, [1] * 9) == (8, 8) and run(geo(255), [128, 128, 64]) == (1, 2)
print("collateral/median  sigma   first payment fits one slot        payments until the first refusal (mean)")
for C in (8, 16, 64, 256):
    for sig in (.5, 1.5, 2.5):
        r = []
        for make in (flat, geo):
            pays = np.exp(sig * rng.standard_normal((4000, 8)))
            f = [run(make(C), p)[0] for p in pays]
            r.append((np.mean([p[0] <= max(make(C)) for p in pays]), np.mean(f)))
        print(f"{C:>10} {sig:>10}      equal {100*r[0][0]:>5.1f}% doubling {100*r[1][0]:>5.1f}%     equal {r[0][1]:.2f}  doubling {r[1][1]:.2f}")
