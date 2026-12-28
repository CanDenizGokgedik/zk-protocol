"""Rule for deleting records: does every relay, whatever its epoch (it only moves forward), give at most one vote per nf?
Birth b; a request proves `now`: 0 <= now-b <= L. Relay e accepts if now+G >= e and now <= e+1; it tags the record with `now`
and deletes it when now+G+L < e. All reachable states (e, record) are visited for small L, G."""
def votes_twice(L, G, top, proof_hi=True, keep=0):
    """proof_hi=False: the circuit does not enforce now >= b. keep<0: the relay deletes too early."""
    for b in range(top + 1):
        todo, seen = [(0, None, False)], set()   # (epoch, tag of the record, has it voted)
        while todo:
            s = todo.pop()
            if s in seen: continue
            seen.add(s)
            e, tag, voted = s
            if e < top:
                t = tag if tag is not None and not tag + G + L + keep < e + 1 else None
                todo.append((e + 1, t, voted))
            for now in range(max(0, e - G), e + 2):
                if now - b > L or (proof_hi and now < b) or tag is not None: continue
                if voted: return True
                todo.append((e, now, True))
    return False
n = 0
for L in range(0, 6):
    for G in range(0, 4):
        top = 3 * (L + G) + 4
        assert not votes_twice(L, G, top), (L, G)
        assert votes_twice(L, G, top, keep=-1) , (L, G)         # deleting one epoch early
        assert votes_twice(L, G, top, proof_hi=False), (L, G)   # if the upper bound is not proved
        n += 1
print(f"{n} (L, G) pairs: a deleted record never leads to a second vote. Negative controls: deleting one epoch early and not proving now >= birth open a hole for every pair.")
def listed_long_enough(L, G, keep):
    """If relay epochs differ by at most G, does a leaf listed in epoch ep stay as long as the reservation can be accepted at any relay?"""
    base = 2 * G + 1
    for ep in range(base, base + 2 * G + 1):
        for er in range(max(0, ep - G), ep + G + 1):          # the relay that approves the opening
            for b in range(max(0, er - G), er + 2):           # the latest birth is the worst: b <= now <= er+1
                for er2 in range(er, b + L + G + 1):          # later: now2 >= er2-G and now2 <= b+L
                    if er2 + G > ep + keep: return False      # the publisher's epoch may be er2+G; it deletes if ep+keep < epoch
    return True
m = 0
for L in range(0, 12):
    for G in range(0, 6):
        k = L + 3 * G + 1
        assert listed_long_enough(L, G, k) and not listed_long_enough(L, G, k - 1), (L, G)
        m += 1
print(f"{m} (L, G) pairs: with KEEP = L+3G+1 a list entry lasts as long as the reservation; one less does not.")
