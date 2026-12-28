#!/usr/bin/env python3
"""The crowd in time that is left when a received payment is spent (PASS), as a function of the tick interval.
The attacker (all relays) sees when every payment arrives and when every PASS happens, and knows the distribution of habits. The probability that a PASS
spends note i is proportional to f(t - L_i): L_i is the tick at which the note was listed, f the density of the wait after listing (exact Bayes).
Notes listed at the same tick have equal weight, so they are counted per tick.
Assumptions (synthetic): Poisson arrivals, independent habits, one zone, listing only at ticks. Times in hours."""
import math
import numpy as np
from multiprocessing import Pool

SEE = 1 / 60  # the attacker uses time in slices of one minute

def habit(eager, quick, slow, extra=0.0, share=1.0):
    """Cumulative distribution of the time from listing to spending. share: the part that applies the extra delay."""
    def one(x, m, d):
        if not d: return 1 - np.exp(-x / m)
        a = np.minimum(x, d)  # exponential + uniform
        return (a - m * (np.exp(-(x - a) / m) - np.exp(-x / m))) / d
    parts = [(w * v, m, d) for w, m in ((eager, quick), (1 - eager, slow)) for v, d in ((share, extra), (1 - share, 0.0)) if w * v]
    return lambda x: sum(w * one(np.maximum(x, 0.0), m, d) for w, m, d in parts)

def crowd(rate, every, eager, quick, slow, extra=0.0, trials=3000, seed=1, share=1.0, waits_too=True):
    """rate: payments per day into the zone. every: tick interval. eager: the part in a hurry; they wait quick on average, the others slow.
    extra: uniform delay in [0, extra] that a part `share` of the clients adds after listing. The victim is in a hurry; it applies the delay if waits_too.
    Returns: (probability that the attacker guesses right, median of exp(entropy), mean time from payment to spend)."""
    r, lam = np.random.default_rng(seed), rate / 24 * every
    cdf = habit(eager, quick, slow, extra, share)
    span = max(quick, slow if eager < 1 else 0) * 8 + extra
    hit, sizes, waits = 0.0, [], []
    for _ in range(trials):
        t = r.exponential(quick) + r.random() * (extra if waits_too else 0)  # the victim's tick is at time 0
        waits.append(t + r.random() * every)
        ks = np.arange(-math.ceil(span / every), math.floor(t / every) + 1)
        ago = math.floor(t / SEE) * SEE - ks * every
        c, w = r.poisson(lam, len(ks)) + (ks == 0), cdf(ago + SEE) - cdf(ago)
        on = (c > 0) & (w > 0)
        c, w = c[on], w[on]
        s = (c * w).sum()
        hit += w.max() / s; sizes.append(math.exp(math.log(s) - (c * w * np.log(w)).sum() / s))
    sizes.sort()
    return hit / trials, sizes[trials // 2], sum(waits) / trials

def check():
    # everyone spends right at the tick: the crowd is what was listed at that tick (1 + Poisson(60)); guessing probability E[1/(1+N)]
    g, c, _ = crowd(240, 6, 1, 0.001, 0.001)
    assert abs(c - 61) < 3 and abs(g * 60 - 1) < 0.05, (g, c)
    # very frequent ticks, one exponential habit: exp(entropy) ~ e * (arrivals per hour) * mean
    _, c, _ = crowd(2400, 0.1, 1, 2, 2, trials=600)
    assert abs(c / (math.e * 100 * 2) - 1) < 0.06, c
    # a user who is alone is always found
    assert crowd(1e-6, 6, 1, 1, 1, trials=200)[0] > 0.999

PLANS = ((1, 0), (6, 0), (24, 0), (1, 12), (1, 24), (6, 24))
def row(a):
    rate, every, extra = a
    return a, crowd(rate, every, 0.5, 5 / 60, 72, extra)

def part(a): return a, crowd(100, 1, 0.5, 5 / 60, 72, 24, 1500, share=a[0], waits_too=a[1])[0]

if __name__ == "__main__":
    check()
    print("payments/day  interval  extra delay | guessed right  effective crowd  mean wait (hours)")
    with Pool(4) as p:
        for (rate, every, extra), (g, c, w) in p.imap(row, [(r, *x) for r in (20, 100, 1000) for x in PLANS]):
            print(f"{rate:9} {every:7} {extra:11} | {100 * g:11.1f}% {c:16.1f} {w:13.1f}", flush=True)
        print("\nIf only some clients apply the delay (0-24 hours), 1 hour interval, 100 payments per day: guessed right")
        for (share, waits), g in p.imap(part, [(s, w) for s in (0.05, 0.25, 0.5, 1.0) for w in (True, False) if w or s < 1]):
            print(f"applied by {100 * share:3.0f}%, victim {'waits       ' if waits else 'does not wait'}: {100 * g:.1f}%", flush=True)
