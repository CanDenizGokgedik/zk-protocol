"""Long-term intersection: a merchant who recognises T payments of the same customer, together with all relays, intersects the accounts that
followed the schedule on the days of those payments. Spending happens only while online; a beat is visible if the account is online or if the offline
period has lasted at most `d` days (beats prepared in advance and left with a custodian).
The attacker makes the best Bayes guess: accounts are equally likely at first, payment days are drawn uniformly from online days.
Assumptions: independent accounts, one beat per day, geometric lengths of periods. Not real user data."""
import numpy as np
N, DAYS, MEAN, REPS = 1000, 365, 2.0, 400   # N: accounts in the same zone (4000 in 4 zones)
rng = np.random.default_rng(1)

def online(q):
    """Markov: offline periods of MEAN days on average, a part q of all days in the long run."""
    back, away = 1 / MEAN, q / (1 - q) / MEAN
    x = np.empty((N, DAYS), bool)
    x[:, 0] = rng.random(N) >= q
    for t in range(1, DAYS):
        u = rng.random(N)
        x[:, t] = np.where(x[:, t - 1], u >= away, u < back)
    return x

def cover(x, d):
    """The first d days of a gap are filled: of a longer period the start is covered and the end is visible."""
    y, run = x.copy(), np.zeros(N, int)
    for t in range(DAYS):
        run = np.where(x[:, t], 0, run + 1)
        y[:, t] |= run <= d
    return y

def attack(x, seen, T):
    hit = size = 0.
    for _ in range(REPS):
        u = rng.integers(N)
        days = rng.choice(np.flatnonzero(x[u]), T, replace=False)
        ok = seen[:, days].all(1)
        w = np.where(ok, -T * np.log(np.maximum(seen.sum(1), 1)), -np.inf)
        p = np.exp(w - w[ok].max()); p /= p.sum()
        hit += p[u]; size += 1 / (p ** 2).sum()
    return hit / REPS, size / REPS

if __name__ == "__main__":
    print(f"{N} accounts, {DAYS} days. Cell: effective crowd (mean probability given to the right account)")
    print(f"{'offline':<12}{'covered':<9}" + "".join(f"{f'T={T}':>18}" for T in (1, 5, 20, 50, 100)))
    for q in (.02, .1, .3):
        x = online(q)
        for d in (0, 3, 7, 14):
            s = cover(x, d)
            r = [attack(x, s, T) for T in (1, 5, 20, 50, 100)]
            print(f"{f'{q*100:.0f}%':<12}{d:<9}" + "".join(f"{f'{b:.0f} ({a:.3f})':>18}" for a, b in r))
            if d == 0:   # expected under independence: 1 + (N-1)(1-q)^T
                e = 1 + (N - 1) * (1 - q) ** 5
                assert abs(r[1][1] - e) < .15 * e, (r[1][1], e)
