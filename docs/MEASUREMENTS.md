# Measurements and simulations
**Read this first.** Everything ran on one Apple M1 that was usually busy with other work, often with one to three runs per number. **Nothing was measured on the internet:** delays between cities are estimated from distance or emulated on one machine.
Users, habits and amounts in the simulations are synthetic. Numbers were taken at the versions given and not repeated for later ones. "95%" is the 95th percentile.

## Pages
| Program | Constraints | Key before v0.110 | Key now | Loading, with checks |
|---|---|---|---|---|
| poll | 8,368 | 3.73 MB | 1.62 MB | 0.25 -> 0.35 s |
| maze (11x11, 32 steps) | 20,176 | 8.57 MB | 3.59 MB | 0.61 -> 0.79 s |
| 300 comparisons | 59,106 | 22.82 MB | 11.42 MB | 2.47 -> 3.15 s |

- Opening a page from a site on the same computer, proof included: 9x9 sudoku (14,016 constraints) 0.89-0.94 s, maze 1.3-1.4 s (three tries each, before the smaller key, which adds about 0.2 s locally).
- The maze page over a limited link (local proxy, median of three): 6.3 -> 3.6 s at 20 Mbit/s, 2.5 -> 2.0 s at 100 Mbit/s.
- Joint setup of the poll program: both phases of three people 57 s in total; an audit 2.4 s. `zkp confirm` 13 s. Sealed vote program (23,235 constraints): `setup-next` 70 s, audit 3.7 s, one vote 9-16 s while other tests ran, counting three votes 10 s. One measurement each.
- **Guards** (`examples/guards.rs`; three guards, `F = 1`, proof excluded, two runs). Time added to one entry:

| Round trip | Entries at once | v0.104, median | v0.105, median |
|---|---|---|---|
| 0 ms | 1 | 17-18 ms | 16-19 ms |
| 0 ms | 8 | 43-45 ms | 24-33 ms |
| 50 ms | 1 | 141-148 ms | 77-78 ms |
| 50 ms | 8 | 190-206 ms | 134-142 ms |

## Payment latency (`n = 12`, `f = 1`, `q = 3`)
This table counts one round trip per request, so it assumes open connections. City-to-city delay is **estimated from distance**.

| Zone | Collateral | Approval, mean / worst | Finality | Works when only the nearest 5 cities are reachable |
|---|---|---|---|---|
| Fixed committee (4) | 1x | 93 / 184 ms | 93 ms | 6/12 |
| **Common menu (4 zones)** | **1x** | **71 / 106 ms** | **71 ms** | **12/12** |
| Nearest 8 | 3x | 69 / 99 ms | 111 ms | 12/12 |
| All 12 | 5x | 68 / 97 ms | 156 ms | 12/12 |
| **Whole network, 7 approvals (fair rival)** | 1x | 117-119 / 157 ms | 117-119 ms | 0/12 |
| Whole network, `n-f` = 11 | 1x | 157 / 185 ms | 157 ms | 0/12 |

Seven approvals, `floor((n+f)/2)+1`, is the smallest quorum that prevents double spending without collateral, so gains should be read against it. The menu was chosen for these 12 cities, which favours it.

**With connection setup** (`examples/wan.rs`; a proxy emulates delay and the TCP handshake; two runs, 24 payments each; means in ms):

| | New connection | Open connection | New, lossy | Open, lossy |
|---|---|---|---|---|
| Fixed committee, 3/4 | 285 / 282 | 109 / 109 | 345 / 365 | 126 / 131 |
| **Common menu, 3/4** | 226 / 221 | **89 / 86** | 317 / 256 | **104 / 92** |
| Whole network, 7/12 | 338 / 336 | 127 / 127 | 384 / 380 | 139 / 138 |
| Whole network, 11/12 | 471 / 468 | 169 / 169 | 572 / 571 | 195 / 256 |
| Certificate + joint signature | 1258 / 1426 | 678 / 743 | 1797 / 1963 | 1028 / 997 |
| Job, direct, 11 answers | 532 / 549 | 180 / 184 | 784 / 827 | 323 / 361 |
| Job, through an entry, 11 answers | 971 / 924 | 297 / 281 | 1580 / 1434 | 537 / 525 |

Against the fair rival the gain here is 30-32%. The lossy path drops 1% of packets and adds jitter of 10% on average; these values were chosen, not measured. Bandwidth and congestion are not modelled.

**Larger networks** (`tools/scale.py`, synthetic, mean / 95% in ms):

| n | f | Zone | Menu of 4 | One fixed zone | `floor((n+f)/2)+1` | `n-f` |
|---|---|---|---|---|---|---|
| 12 | 1 | 4 | 52 / 94 | 77 / 164 | 93 / 152 | 136 / 187 |
| 12 | 3 | 10 | 93 / 152 | 96 / 167 | 101 / 156 | 111 / 168 |
| 64 | 1 | 4 | 30 / 67 | 71 / 154 | 86 / 141 | 172 / 200 |
| 64 | 5 | 16 | 43 / 87 | 75 / 164 | 89 / 149 | 157 / 192 |
| 64 | 16 | 49 | 86 / 141 | 93 / 173 | 102 / 159 | 121 / 176 |
| 64 | 21 | 64 | 107 / 164 | 107 / 164 | 107 / 164 | 107 / 164 |

**The gain needs a small `f` and vanishes as `f` approaches `n/3`.** A small `f` in a large network is a strong assumption, because all faults may fall into the chosen zone.

**Zef** (`tools/compare.py`; its code was *not* run, round structure from its paper, cryptography free on both sides). Mean ms, ours: acceptance; Zef: acceptance / new coin; `Zef*` is our own variant with the smaller safe quorum:

| | Ours | Zef | Zef* |
|---|---|---|---|
| `f = 1` | 60 | 141 / 281 | 98 / 196 |
| `f = 2` | 81 | 131 / 262 | 106 / 211 |
| `f = 3` | 98 | 118 / 237 | 106 / 211 |

**When does more collateral help?** (`tools/travel.py`, 1500 synthetic users.) On average a large zone (`K > 1`) is **not** better than several `K = 1` zones with the same collateral. It helps under heavy, unexpected failures and when reach must be guaranteed. The table is in Section 6 of the [paper](../PAPER.md).

## Proving and verifying
| | With a common list | List-free (used by `zkp cash`) |
|---|---|---|
| `SPEND` | 9,470 + 7,724 constraints, 238 + 190 ms | 6,641 constraints, 127 ms |
| `PASS` | 10,608 + 7,724, 261 + 190 ms | 7,779, 151 ms |
| `BURN` | 15,721 + 7,724, 377 + 195 ms | 12,892, 274 ms |
| `ROLL`, joint closing | 28,173 + 2 x 7,724, 644 + 390 ms | 22,515, 458 ms |
| `ROLL`, eight closings | 74,305 + 2 x 7,724, 1,751 + 390 ms | 52,211, 849 ms |
| `CLAIM`, eight payments | 72,003 + 7,724, 1,704 + 195 ms | 52,738, 894 ms |
| Verification at the relay | 4.0 ms | 2.1 ms |

Medians of 9 or 15 (`examples/sealed.rs`). At payment time a prepared `SPEND` needs one signature, 0.015 ms. The payment split proof takes 41 ms (1,527 constraints) while approvals are on their way.

## Relay capacity
One relay in its own process, loopback TCP, log synced to disk (`examples/load.rs`; 256 different list-free spends per round, 6 rounds, v0.92, single verification):

| Load | Rate | Median / 95% / 99% |
|---|---|---|
| 1 client | 123-124/s | 8 / 9 / 11 ms |
| 16 clients | 1403-1451/s | 10-11 / 18-19 / 24-28 ms |
| 64 clients | 1520-1533/s | 34-38 / 73-77 / 80-86 ms |
| 128 clients | 1528-1531/s | 65-71 / 124-129 / 130-136 ms |
| random arrivals, ~700/s | | 16-17 / 23 / 28 ms |
| random arrivals, ~1260/s | | 18-19 / 30-36 / 41-46 ms |
| *with lists, 64 clients* | 800-843/s | 62-76 / 125-158 / 132-169 ms |

- With batch verification (v0.95), 64 clients reach 2045-2249/s against 1517-1528/s (three runs each). One separate run was worse (1510/s); the reason was not found.
- Verification is the limit: requests without a proof reach about 10,400/s. An early run right after the machine became idle gave 538/s and was left out of the table.
- **Invalid proofs** in payment certificates (one run per cell, certificates/s):

| Share invalid | One by one | v0.95 | v0.96 |
|---|---|---|---|
| 0% | 1505-1577 | 2913 | 3064 |
| 0.1% | 1307-1455 | 1676 | 2846 |
| 1% | 1428-1459 | 1667 | 2225 |
| 5% | 1412-1470 | 1447 | 1424 |
| 20% | 1438-1454 | 1404 | 1395 |

- **Four minutes of load** (`examples/soak.rs`, 16 connections, about 165,000 certificates): `SPEND` stayed at a median of 8-14 ms. Without lists, memory ended at 55 MB instead of 415 MB and reopening took 0.4 s instead of 12 s. The load generators shared the machine, so these rates are not the relay's limit.
  With payment certificates and three epoch changes, two samples taken while the load was paused took 94 and 366 ms; slow disk syncs may explain the first, the second is unexplained.
- **`--strict`** (`examples/strict.rs`, four relays on one machine, three runs): median for one client 4.8-4.9 -> 12.8-14.6 ms; with 8 clients 927-1096 -> 223-248 certificates/s. With `--copies` as well, 152-164/s (v0.105). A real network adds a round trip.
- **Copying a log** (`examples/copies.rs`): 60,000 certificates over an emulated 50 ms round trip in 1.5 s, 9.4 s before v0.102. While a log is being shortened, the longest wait for a record to reach two copies was 0.42 s for an 18 MB log and 0.38 s for 37 MB (`examples/pause.rs`, one run each; usual median 0.13-0.14 s).
- **Opening a log** (`examples/opening.rs`): 165,000 certificates (100 MB) needed 138.1 MB of memory at peak (260.7 MB before v0.106), 8.7 MB afterwards, 6.8 s the first time.
- **Growth** (synthetic, 48,000 payments, v0.67): 179 bytes of log and 216 bytes of memory per payment. By calculation, 10 million payments a year mean about 1.8 GB of log and 2.2 GB of memory.

**Floods** (`bench nonce`; four relays and 64 attackers on the same 8 cores, two runs):

| 64 connections send `NONCE` | Joint signature, median / 95% | `SPEND`, median |
|---|---|---|
| no attack | 2.6 / 2.9 ms | 2.1 ms |
| without stamps | 137-245 / 340-500 ms | 5-6 ms |
| the same stamp again, v0.92 | **never obtained** | almost stopped |
| the same stamp again, v0.93 | 156-209 / 634-682 ms | 5.6 ms |

While 300 stamped requests kept two places busy, a request with a token waited 1.8 ms (median, 2.7 ms worst). Rejecting a made-up token costs a relay 104 us, issuing 16 tokens 2.8 ms.

## Privacy simulations
The observer controls all relays, knows the distribution of habits and guesses optimally unless stated. Users are independent and there is one zone. An observer who also uses addresses or past habits does better.

**Resting new collateral** (`tools/rest.py`). Average probability given to the right account of someone who wants to pay right after locking collateral (half of the users do):

| Locks per day | no rest | up to 1 h | up to 6 h | up to 24 h | up to 72 h |
|---|---|---|---|---|---|
| 5 | 54.1% | 24.8% | 6.0% | 2.7% | 1.8% |
| 20 | 26.0% | 7.4% | 1.6% | 0.6% | 0.4% |
| 100 | 6.9% | 1.6% | 0.3% | 0.1% | 0.1% |
| 1000 | 0.8% | 0.2% | 0.0% | 0.0% | 0.0% |

**Which payment is being spent?** (`tools/crowd.py`; the victim spends about 5 minutes after listing; the delay is applied by all clients.)

| Listing interval + delay | Mean wait | 20 payments/day | 100 | 1000 |
|---|---|---|---|---|
| 1 h | 0.6 h | **57%** | 18% | 1.9% |
| 6 h | 3 h | 18% | 3.8% | 0.4% |
| 24 h | 12 h | 4.9% | 1.0% | 0.1% |
| 1 h + 0-12 h | 6.5 h | 5.6% | 1.1% | 0.1% |
| 1 h + 0-24 h | 12.5 h | **3.1%** | 0.6% | 0.1% |

If only 5% of the clients wait, a waiting one is found 5.2% of the time and the others 17.7% (100 payments per day).

**A chain of payments** (`tools/chain.py`): finding the first payment at 20 per day and hourly listing succeeds 35%, 13%, 4.9% and 3.7% of the time for the first four hops, so the first spend is the weak point. The tracer does not use that each leaf is spent only once; a stronger one exists.

**A customer who returns to the same merchant** (`tools/revisit.py`; the merchant works with all relays). How often another purchase of the customer is named correctly:

| `PASS`/day in the zone, interval + delay | Both ends known | Forward from the first visit | Backward from the last |
|---|---|---|---|
| 20, 1 h | **57%** | 43% | 36% |
| 20, 1 h + 0-24 h | 6.6% | 5.4% | 4.7% |
| 100, 1 h | **24%** | 20% | 12% |
| 100, 24 h | 1.4% | 0.3% | 0.7% |
| 100, 1 h + 0-24 h | 1.4% | 0.8% | 1.5% |

**A returning customer who spends without waiting is not protected in a small zone.** `PASS` hides which note is spent, not when.

**An observer who also knows amounts** (`tools/amounts.py`; relays, merchants and payers all work together; without -> with amounts; 420 trials, standard error at most 2.4 points):

| `PASS`/day, delay | Source of the money | Source, most expensive 10% | Both ends |
|---|---|---|---|
| 20, none | 21% -> 24% | 21% -> **30%** | 61% -> 61% |
| 20, 0-24 h | 2.9% -> 3.1% | 2.9% -> 6.4% | 6.2% -> 7.1% |
| 100, none | 9.3% -> 11% | 8.3% -> **15%** | 24% -> 25% |
| 100, 0-24 h | 0.2% -> 0.7% | 0.2% -> 1.2% | 1.7% -> 1.2% |

Fixed-price subscriptions and unusual salaries were not studied and may leak more.

**Offline days over months** (`tools/linger.py`; 1000 accounts, 365 days). Effective crowd left after `T` payments recognised by a merchant:

| Offline days | Gaps covered up to | T=5 | T=20 | T=50 | T=100 |
|---|---|---|---|---|---|
| 2% | 0 days | 901 | 634 | 275 | 70 |
| 10% | 0 | 580 | 98 | **4** | 1 |
| 10% | 3 | 935 | 749 | 440 | 164 |
| 10% | 7 | 996 | 982 | **948** | 873 |
| 30% | 0 | 160 | 2 | 1 | 1 |
| 30% | 7 | 987 | 947 | 853 | 684 |

**Choosing a zone** (`tools/anon.py`; 4000 users, 42 cities, `K = 1`). The last column is a lower bound for all but the unluckiest 10%, among 1000 reservations:

| Rule | Approval, mean / 95% | Anonymity set shrinks by | Reservations with the same `Z` |
|---|---|---|---|
| free choice, nearest zone | 58 / 85 ms | 14x | 26 |
| fixed committee | 83 / 118 ms | 1x | 1000 |
| menu of 2 | 64 / 108 ms | 2x | 459 |
| **menu of 4** | **58 / 86 ms** | **4x** | **152** |
| menu of 4, asking only the nearest 3 relays | 58 / 86 ms | 8x | 69 |
| menu of 4 with random choice (`beta = 0.03`) | 85 / 111 ms | 1.9x | 238 |

*Negative result:* adding randomness to the choice does not pay; a menu of 2 gives similar privacy and is faster.

**Waiting for the common list** (`tools/listing.py`, simulation; payments until a new one can be used, mean / most, by age of the network):

| | 1,000 payments | 10,000 | 100,000 | 1,000,000 |
|---|---|---|---|---|
| before v0.41 | 287 / 639 | 3,101 / 8,697 | 10,180 / 20,959 | 20,865 / 41,447 |
| since v0.41 | 64 / 127 | 255 / 511 | 251 / 511 | 259 / 511 |

**Equal or doubling slots** (`tools/slots.py`, synthetic log-normal amounts). Payments until the first refusal, equal / doubling:

| Collateral / median amount | Spread | First payment fits one slot | Payments until the first refusal |
|---|---|---|---|
| 8 | 0.5 | 50% / 100% | 1.0 / 3.1 |
| 16 | 0.5 | 91% / 100% | **5.5** / 4.3 |
| 16 | 1.5 | 67% / 92% | 2.0 / 4.0 |
| 64 | 0.5 | 100% / 100% | **8.0** / 6.5 |
| 64 | 2.5 | 80% / 92% | 3.3 / 5.2 |
