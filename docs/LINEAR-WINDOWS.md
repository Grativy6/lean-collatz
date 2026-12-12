# Paying for the first meeting

A **checkpoint** is a positive number congruent to 5 modulo 12. Start with `n = 236201 + 4478976k`. Suppose the path of a smaller checkpoint p meets this path. The original path has taken i ordinary steps. The companion has taken j ordinary steps. Its **price** is the number of odd updates among those j steps. It may take as many halvings as necessary.

## Two questions on the same slip

> Can the companion meet the original path by step 110 for at most ten odd updates?

These quotient indices agree on their first 24 low binary digits and their first 16 low ternary digits. Both give the single remainder 706,641,170,659,558 modulo `2^24 × 3^16`.

| Index k | Answer | Next binary digit |
| ---: | :---: | :---: |
| 100,370,811,981,265,126 | Yes | 1 |
| 1,275,408,155,933,444,274,406 | No | 0 |

The next bit repairs this particular pair. Lean proves the more general failure by constructing opposite answers arbitrarily far out with the same low 24 bits and any chosen remainder modulo any odd number. This includes arbitrarily many ternary digits. The [pair](../checks/TwoReceipts.lean) and the [general obstruction](../CollatzMarks/Clock.lean) distinguish the question from [direct ancestry through 14 odd updates](REVERSE-DEPTH.md), which a purely ternary remainder does settle.

## A route you can follow

Take the first index above. The original start is 449,558,457,964,598,949,227,177. After three ordinary moves, the next 32 marks are ones. The final ten marks are

```text
2, 2, 2, 4, 3, 2, 2, 2, 7, 7
```

Each mark counts the halvings immediately after one odd update. The original clock reaches 110. The companion 69,364,588,962,464,743,423,997 takes 22 ordinary steps, ten of them odd. Both arrive at **999,977,933,018,696,443,955,999**. No route with fewer than ten odd updates meets any of the first 111 states, counting time zero. This is a minimum price over the window. The first meeting and the cheapest meeting are separate questions.

The same precise word occurs exactly when k leaves remainder 100,370,811,981,265,126 on division by `2^57`. Every lift has price ten through time 110. Other words can have that price too. The [proof](../CollatzMarks/LinearExit.lean) calls these results `Example.ten_word_iff` and `Example.ten_family`.

## How the proof scales

Write `n = 5 + 108q` with `q = 2187 + 41472k`. Every start here already has four factors of three in q. During the initial run of one-cuts, every meeting at time t with a smaller checkpoint costs at least

```text
floor(max(t - 2, 0) / 2) + d + 6       whenever 3^d divides q.
```

In the proof, the forward rise pays for part of the exponent of three on the companion’s side. Projecting the source backward then forces it to be at least as large as the start. At time zero a separate projection of the last r marks down to five excludes two more possible lengths. [Rising price](../CollatzMarks/RisingPrice.lean)

For price C at least ten, the tail is constructed from right to left. The auxiliary number m records `2^K (y+1) = 3^C (z+m)`, where K is the total number of tail halvings and z and y are its endpoints. Prepending a mark k replaces m by `(2^k m + 1)/3`. Both nonzero residues modulo three are allowed until the last lift. Reserving one halving when the residue is one keeps the whole tail within `4C − 3` halvings. A final seven-cut keeps earlier intermediate endpoints high. These bounds and the [five extra halvings](../CollatzMarks/Excess.lean) rule out a cheaper arrival anywhere in the window.

For **every C ≥ 10** the result is an infinite progression with a common horizon i satisfying **2i + 50 < 31C**. The first member may be arbitrarily large and meet any prescribed positive orbit. The progressions can change with C, and a later point can admit a cheaper meeting. The [one-mark construction](REVERSE-DEPTH.md) used 173,967 steps on its cost-ten example. The present example uses 110 steps on a different start.

## Finding the actual companion

The [grid test](THINNING.md) provides a second route. Given an eligible address above the original verified interval and a low count at the 352-bit depth, the reader finds a state x with `64x ≤ n`. Take the first e between zero and five with `2^e x ≡ 4 (mod 9)`. Write that product as `4 + 9u`. Then `p = 5 + 12u` takes three ordinary steps to the product and e halvings to x. Lean proves `3p < 2n`, **at most 587 steps** on the original path and at most eight on the companion, with exactly one odd update.

For example, 236,201 at time 81 and 19,205 at time 5 both reach 3,601. The first meeting with *any* smaller checkpoint was already at time 42. [One-odd comparison](../CollatzMarks/OneOdd.lean)

There are also genuine misses. In any block of `2^352` consecutive indices at this address, at least two starts have neither a hit of 1 by time 587 nor a meeting by then costing at most 51 odd moves. Fewer than one in 44,074 miss even that test. In the general theorem, the forward horizon is `327 + 52b`, the odd budget is `9 + 3b` and each block has `2^(192 + 32b)` indices. At least `2^(38+b)` miss the test, but the missing fraction is less than `2^(−b)`. [Budget proof](../CollatzMarks/Prices.lean)

## Replay

```sh
python3 -B scripts/linear_window.py 10
python3 -B scripts/read_frontier.py --pair
python3 -B scripts/read_frontier.py --quotient 0
lake env python3 -B scripts/check_windows.py
lake env python3 -B scripts/check_windows.py --clocks
```

The final command adds the longer [first meeting at 55](../checks/FirstAt55.lean), the [five-row reader](../checks/FirstClockBoard.lean), the [fixed-window obstruction](../checks/NoShortWindow.lean) and the [first 6,561 indices](../checks/FirstGrid.lean). Each of those 6,561 individual starts has a meeting by time 406. The upper bound on that interval does not extend automatically to other representatives of the same remainders.

## Credits and scope

Christopher D. Pang posed the unlimited reverse-step question. Hearthline’s Room A developed the first-clock checks. Room B supplied the moving-exit construction, the affine tail recurrence and the one-odd-update comparison. The coordinator proved the rising lower bound, tightened the tail and ternary digit requirements, and connected the result to the grid count and the opposite-answer pair. Unrestricted convergence remains open.
