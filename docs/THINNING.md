# Less than one address, still 44,074 places to look

[A later count](PREFIXES.md) uses all prefix scores and a sharper bound at the same horizon. This page preserves the original single-horizon calculation for comparison.

The [previous reduction](AFTER-SEVEN.md) left 44,074 possible remainders for a least failing checkpoint. The test here looks inside every one of them. Write the actual start as

```text
n = a + 4,478,976 k
```

Here a is the old address. Reading d more binary digits of k splits each address into exactly `2^d` equal parts. A remaining part contains all indices with that same low-bit pattern. **Passing the test leaves the question open.** Failing the test guarantees that n reaches 1 or that its orbit meets the orbit of a smaller checkpoint, a number congruent to 5 modulo 12.

At 352 extra bits the retained parts of all the old addresses together occupy **about 0.26849 of one original address**. All 44,074 addresses still have a retained part. This is a fraction of residue classes. It measures neither the frequency of actual failures nor a probability that Collatz is true.

[Proof of both inequalities](../CollatzMarks/Thin.lean) · [Exact integer count](../checks/ExactCount.lean) · [Runnable reader](../scripts/read_frontier.py)

| Extra bits in k | Shortcut steps | Remaining share in original address units | Share of the 44,074 |
| ---: | ---: | ---: | ---: |
| 64 | 75 | 4,780.44354 | 10.8464% |
| 128 | 139 | 492.06767 | 1.11646% |
| 192 | 203 | 55.08192 | 0.12498% |
| 256 | 267 | 6.43284 | 0.014596% |
| 320 | 331 | 0.77058 | 0.001748% |
| 352 | 363 | 0.26849 | 0.000609% |

The reader evaluates each row separately with exact integers before rounding. Each test observes the score at its own horizon. The table does not multiply the successive percentages. Lean checks the general formula at every depth and the full integer value at 352 bits.

## The test

One shortcut performs an ordinary halving at an even input. At an odd input it performs `3n+1` and the immediately forced halving. Count the odd inputs to the first `11 + 8r` shortcuts. A count **below `5r + 5`** suffices for the handoff.

There are two reasons.

1. **Height.** Suppose a positive start has neither a visit to 1 nor a meeting with a smaller checkpoint. The [earlier ancestor bound](../CollatzMarks/Ancestry.lean) forces every orbit value x to satisfy `n+1 ≤ 16(x+1)`. The [verified interval](../CERTIFICATE.md) therefore ensures `x+1 ≥ 256`. For the next shortcut S, `512(S(x)+1) ≤ 257 × 3^e × (x+1)`, where e is 1 at an odd input and 0 at an even input. Multiplying these bounds shows that fewer than `5r+5` odd moves are impossible. The proof uses `512^8 > 257^8 × 3^5` and a corresponding comparison for the initial eleven steps.
2. **Counting.** A and B are the two children obtained by choosing one more bit of k. Through the old depth they have the same odd count. Their endpoints differ by an odd number, so exactly one child incurs the next odd update. That identity alone gives the binomial count. No stochastic model of an orbit is used.

With u odd inputs in the first 11 steps, the exact number of retained children at this horizon is

```text
sum of choose(8r, j) over 0 ≤ j ≤ 8r with u+j ≥ 5r+5.
```

The implementation uses the identity for arbitrary functions of the score in `binomial_reading`. The score itself depends only on the low d bits of k for d = 8r. For each allowed binary row all its original ternary columns have the same *number* of retained children. The actual k values may differ. The exact-count client uses the verified row widths and the recurrence for adjacent binomial coefficients.

This follows the classical parity-counting approach to stopping times. [Tao’s introduction, page 2](https://arxiv.org/pdf/1909.03562#page=2) describes the earlier almost-everywhere results of Terras and Everett. The claims here concern this explicit test for an ordinary checkpoint handoff on the stated grid.

## From a count to a meeting

For a retained parent with positive quotient, a low score at the 352-bit depth guarantees a concrete meeting. The original takes at most 587 ordinary steps. The smaller checkpoint takes at most eight and spends exactly one odd update. Its value is strictly below two thirds of the original. The [ordinary clock lemma](../CollatzMarks/Prices.lean) supplies these bounds. The [reader](../scripts/read_frontier.py) returns the two starts, two clocks and shared value for a qualifying input. The [budget examples](LINEAR-WINDOWS.md#finding-the-actual-companion) also show why no fixed finite test settles the universal question.

## Where the quantifiers matter

Lean proves a uniform schedule in `fraction`. For any natural b, looking at `32(b+6)` extra bits leaves less than `1/2^b` of **each** address. The theorem bounds the fraction at each scheduled depth independently.

A stronger obstruction than a single leftover bit pattern also holds. Choose any finite sequence of scheduled rounds through H and any lower bound B. At address 236,201 there is a genuine integer index k at least B that survives every one of those tests, reaches 1, and eventually leaves all later tests. See `surviving_then_leaving`, which uses the [positive-component construction](../CollatzMarks/Progression.lean).

**The missing step is whether every fixed natural index eventually leaves.** In `collatz_iff_exit` this has exactly the strength of ordinary Collatz on the refined parent grid. Once a trajectory reaches 1, its shortcut tail alternates 1 and 2 and forces eventual exit. Conversely, a least failing checkpoint cannot leave even once. An index chosen afresh at each larger depth does not answer that question.

## Reproduce it

After the [standard build](../README.md#replay), run these from the checkout.

```sh
python3 -B scripts/read_frontier.py --rounds 44
python3 -B scripts/read_frontier.py --address 236201 --quotient 1 --rounds 2
python3 -B scripts/read_frontier.py --check
lake env python3 -B scripts/check_windows.py
```

The first two commands report the grid total and an optional individual decision. The check compares twelve small grids against direct iteration and exercises the [linear windows](LINEAR-WINDOWS.md) for costs 10 through 200. The last command checks the exact-count and two-receipt Lean clients and replays them with the bundled checker. The [reference client](../checks/AgainstUpstream.lean) tests both the handoff and the open equivalence with the pinned ordinary benchmark.
