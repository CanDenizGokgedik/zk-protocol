#!/usr/bin/env python3
"""How long should new collateral rest? Setting collateral aside (an account step) shows the account, a spend does not. Someone who locks and pays at once
is found by time. All relays work together: they see when every step and every spend happens and know the distribution of habits.
The attacker spreads a spend over all collateral locked so far, by the density of spending at that age (Bayes).
Cell: mean probability assigned to the true account of someone who wants to make the first payment right after locking.
The rest is drawn once per collateral, uniformly from 0 to R hours; purchases that wait are made as soon as it ends.
Assumptions (synthetic): one zone, Poisson locks, independent people, 8 rights per collateral. That account steps may be padding is not counted (cautious).
Not real user data. Times in hours."""
import numpy as np
rng = np.random.default_rng(1)
SLOTS, QUICK, GAP, EAGER = 8, 0.1, 42.0, 0.5   # delay of someone who wants to pay at once; time between later purchases; share of those who pay at once
EDGE = np.concatenate([[0], np.geomspace(1 / 60, 24 * 120, 160)])

def spends(n, R, eager):
    """ages at spending for n locks (n x 8), and which rows are in a hurry"""
    e = rng.random(n) < eager
    first = np.where(e, rng.exponential(QUICK, n), rng.exponential(GAP, n))
    t = np.cumsum(np.column_stack([first, rng.exponential(GAP, (n, SLOTS - 1))]), axis=1)
    return np.maximum(t, rng.random((n, 1)) * R), e

def density(R, eager=EAGER, n=150_000):
    a, _ = spends(n, R, eager)
    return np.histogram(a, EDGE)[0] / np.diff(EDGE) / n

def at(g, a): return np.where(a < EDGE[-1], g[np.minimum(np.searchsorted(EDGE, a, "right") - 1, len(g) - 1)], 0)

def victim(rate, R, ages, g):
    """ages: true ages of the spends in question. Returns: probability assigned to the true account, and the sum of squared probabilities"""
    p, q = [], []
    for a in ages:
        w = at(g, rng.random(rng.poisson(rate / 24 * EDGE[-1])) * EDGE[-1])
        s = w.sum() + (x := at(g, np.array([a]))[0])
        p.append(x / s); q.append(((w / s) ** 2).sum() + (x / s) ** 2)
    return np.array(p), np.array(q)

if __name__ == "__main__":
    # calibration: for a random spend the mean probability given to the truth equals the mean of the sum of squared probabilities
    g = density(6)
    a, _ = spends(1500, 6, EAGER)
    p, q = victim(20, 6, a[np.arange(1500), rng.integers(SLOTS, size=1500)], g)
    assert abs(p.mean() - q.mean()) < 4 * (p - q).std() / 1500 ** .5 + 1e-4, (p.mean(), q.mean())
    # limit: with a single lock the attacker is certain
    assert victim(0, 6, [1.0], g)[0][0] == 1
    rest = (0, 1, 6, 24, 72)
    for eager in (EAGER, 0.05):
        print(f"\nshare paying at once {eager * 100:.0f}%   (mean extra wait R/2)")
        print(f"{'locks per day':<16}" + "".join(f"{f'R={R} h':>10}" for R in rest))
        gs = {R: density(R, eager) for R in rest}
        for rate in (5, 20, 100, 1000):
            row = []
            for R in rest:
                a, e = spends(600, R, 1.0)
                p, _ = victim(rate, R, a[:, 0], gs[R])
                row.append(f"{p.mean() * 100:.1f}%")
            print(f"{rate:<16}" + "".join(f"{x:>10}" for x in row))
