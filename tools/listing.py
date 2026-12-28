"""After how many payments can a new payment be spent or collected? Two lists must advance one after the other: first the closing list reaches a
grid length, then its root enters the list of roots and THAT list reaches a grid length.
Assumptions: 2 closing leaves per payment, one reservation every 8 payments; every grid root of every publisher (12) is approved and listed,
relays see the same order, no network delay. `old`: at most 4 significant bits in both lists. `new`: in the list of roots also every 4th root after 16."""
import bisect, random
CAP, N = 16384, 12
def grid(n): return n > 0 and (n & -n) << 4 > n
def fine(n): return grid(n) or n % 4 == 0
def usable(total, g):
    """Returns (index of the closing leaf -> payment at which it becomes usable), both increasing."""
    pos = lambda n: n if n <= CAP else CAP//2 + (n - CAP//2 - 1) % (CAP//2) + 1      # length inside the window
    closed = resv = roots = 0; waiting, steps = [], []
    for t in range(1, total + 1):
        new = []
        for _ in range(2):
            closed += 1
            if grid(pos(closed)): new.append(closed)
        if t % 8 == 0:
            resv += 1
            if grid(pos(resv)): new.append(0)
        for c in new:
            for _ in range(N):
                roots += 1
                if c: waiting.append(c)
                if g(pos(roots)) and waiting: steps.append((waiting[-1], t)); waiting = []
    return steps
if __name__ == "__main__":
    random.seed(1); H = (1_000, 10_000, 100_000, 1_000_000)
    print("payments until a new payment can be used (mean / most), by age of the network")
    for name, g in (("old", grid), ("new", fine)):
        s = usable(2_200_000, g); cl = [x[0] for x in s]; out = []
        for h in H:
            v = []
            for t in random.sample(range(h, 2*h), 1000):
                i = bisect.bisect_left(cl, 2*t)
                if i < len(s): v.append(s[i][1] - t)
            out.append(f"{sum(v)/len(v):>8.0f} /{max(v):>6}" if len(v) == 1000 else "     (not measured)")
        print(f"{name}: " + "  ".join(f"{h:>9,}:{o}" for h, o in zip(H, out)))
