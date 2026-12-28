"""Checks the agreement on a set in the sealed count (PREP, LOCK, OPEN) in every state for small parameters.

n=4, f=1: relay 3 is malicious and signs everything; the leader of every round is malicious too. Messages can be held back, so signatures accumulate.
We look for lock certificates (n-f signatures) for two different sets. If they exist, honest relays give shares of two totals, and the difference can open a single vote.
State of an honest relay: (round and set of the last preparation, round and set of the lock). Rounds advance separately at each relay and never go back."""
import sys
N, F, SETS = 4, 1, 2
H = N - F  # honest relays; H - F honest signatures make a certificate, because F malicious ones are always ready
NEED = N - F - F

def search(rounds, lock=True, why=True, once=True, quorum=NEED, late=False):
    """With options to switch rules off; True if two sets can be locked."""
    start = (tuple(((-1, None), (-1, None)) for _ in range(H)), frozenset(), frozenset())  # relays, PREP signatures, LOCK signatures
    seen, todo = {start}, [start]
    while todo:
        rel, prep, locks = todo.pop()
        cert = lambda box, r, s: sum((i, r, s) in box for i in range(H)) >= quorum
        if len({s for r in range(rounds) for s in range(SETS) if cert(locks, r, s)}) > 1: return True, len(seen)
        out = []
        for i in range(H):
            (pr, ps), (lr, ls) = rel[i]
            now = max(pr, lr)
            for r in range(max(now, 0), rounds):
                for s in range(SETS):
                    # PREP: no signature for another set in this round; if locked, the same set or a preparation certificate not older than the lock
                    ok = not (once and pr == r and ps != s)
                    if lock and ls is not None and ls != s:
                        ok = ok and why and any(cert(prep, q, s) for q in range(0 if late else lr, r))
                    if ok and (i, r, s) not in prep:
                        out.append((rel[:i] + (((r, s), (lr, ls)),) + rel[i+1:], prep | {(i, r, s)}, locks))
                    # LOCK: with the preparation certificate of this round
                    if cert(prep, r, s) and (i, r, s) not in locks:
                        out.append((rel[:i] + (((pr, ps), (r, s)),) + rel[i+1:], prep, locks | {(i, r, s)}))
        for x in out:
            if x not in seen: seen.add(x); todo.append(x)
    return False, len(seen)

R = 3
bad, k = search(R)
assert not bad
print(f"PASS: n={N}, f={F}, {R} rounds, {SETS} sets: in none of {k} states are two sets locked.")
for name, opt in [("no lock", dict(lock=False)), ("two preparations in a round", dict(once=False)), ("an old preparation certificate opens the lock", dict(late=True)), ("certificate one signature short", dict(quorum=NEED - 1))]:
    r, _ = search(R, **opt)
    assert r, name
    print(f"negative control: {name}: two sets are locked.")
# liveness: if a locked relay could never move to another set it could get stuck
print("note: for liveness it is enough that an honest leader reaches n-f relays within a day; this model checks safety only.")
