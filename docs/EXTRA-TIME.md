# When two more steps help

Take **926,868,103**. Its first ordinary step lands on **2,780,604,310**. Can a smaller start congruent to 5 modulo 12 get to either number in 43 steps?

No. Give it one more step and **481,655,465** works. Seven steps take it to 812,793,599. The last 37 take it to the meeting. [Lean checks the threshold](../checks/ExtraTime.lean).

## Exact exceptions

Write `n = 7 + 4 · 3^7 · q`. The two targets are n and its first step. Here is every minimum incoming time through 47 ordinary steps for a smaller 5-modulo-12 start. A path to n is also an answer when both targets are allowed.

| Earliest time | Target | Label |
| ---: | --- | --- |
| 42 | First step | q ≡ 53,464 mod 59,049 |
| 44 | First step | q ≡ 105,952 mod 177,147 |
| 46 | n itself | q ≡ 289,128 mod 531,441 |
| 46 | First step | q ≡ 361,831 mod 531,441 |
| 47 | First step | q mod 531,441 belongs to the [twelve remaining labels](../CollatzMarks/NextCheckpoint/Witness.lean) |

There are 26 distinct hits per 531,441 labels. Restrict the target to n and only the direct row survives. [Exclusions](../CollatzMarks/NextCheckpoint/Tables.lean) and [witnesses](../CollatzMarks/NextCheckpoint/Witness.lean) give the two directions of [two_times](../CollatzMarks/NextCheckpoint/Decision.lean).

On the [single-even progression](FIRST-CHECKPOINT.md) the same rules work through original time 179. At time 180 an even progression index u also admits a marked partner in one step. With any smaller start allowed, extending the incoming limit from 42 to 45 changes no answers through original time 180. For the first example at u = 0, even the wider limits still give first contact at 180.

## Why the fourth turn changes the construction

For `q = 2187t + 976`, put `A = 7,487,231 + 2^24 t`. From A it takes 37 ordinary steps to reach the first step of n. Write `A + 1 = 3^r v` with r positive, put `b = 2^r v` and assume `b ≡ 2 mod 3`.

| Incoming start | Marked 5 mod 12 when | Smaller than n when | Steps to first step of n |
| --- | --- | --- | ---: |
| P = (4b − 5)/3 | b ≡ 5 mod 9 | Always | 40 + 2r |
| Q = 4b − 3 | Always | r ≥ 4 | 39 + 2r |

The starts satisfy Q = 3P + 2. The paths meet after four steps from P and three from Q. At r = 4 the second path first fits below n, saves one step and uses one fewer ternary digit. For q = 479,929 it sends 2,908,995,581 to 12,595,256,698 in 47 steps. [General construction](../CollatzMarks/NextCheckpoint/Parents.lean). For larger r this provides witnesses without asserting global minimality.

## A separate improvement to the first failed pair bound

Suppose k is the least positive start missing 1. The first failed adjacent pair would begin at 2k. Keep the [same 18-bit test](AFTER-TURN.md) on k. Now allow a smaller positive start to reach k **or its first step**, with no explicit deadline on the smaller path. Count at most seven additional odd updates compared with the target, so the incoming limits are seven and eight respectively.

For odd k ≥ 4,478,976, this question is [exactly decidable from k mod 2,187](../checks/IncomingCensus.lean). [Compression](../CollatzMarks/NextCheckpoint/Sync.lean) moves both targets to the odd shortcut. The [growth estimate](../CollatzMarks/NextCheckpoint/Gain.lean) proves that a bounded search suffices. In particular, 12 is search fuel, not an ordinary-step deadline.

| Test on k | Retained ternary labels | Upper bound per 1,146,617,856 pair labels |
| --- | ---: | ---: |
| Earlier test | 1,174 | 5,958,050 |
| Two targets | 1,159 | 5,881,925 |

The [grid proof](../CollatzMarks/NextCheckpoint/Grid.lean) combines 5,075 binary labels with 1,159 ternary labels. The 76,125 reduction is in the upper bound. A surviving label need never contain a failure. The ordinary Collatz conjecture remains open.

After the normal project build, run these separately. The census uses a substantial kernel computation.

```sh
lake env lean -DwarningAsError=true checks/ExtraTime.lean
lake env lean -DwarningAsError=true checks/IncomingCensus.lean
```
