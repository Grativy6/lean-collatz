# Which bit changes the answer?

Both starts reach 1. The two paths in one pair trade places, while the paths in the other pair agree at the same time. A receipt can give the right answer to the convergence question and still be missing what it needs for the second question.

Try the [reader](../scripts/exit_reader.py) with just Python.

```sh
python3 -B scripts/exit_reader.py --pair
python3 -B scripts/exit_reader.py --q 21743700 --depth 6
python3 -B scripts/exit_reader.py --q 112442964 --depth 6
```

| What the receiver has | First case | Second case |
| --- | ---: | ---: |
| Original start n | 20,361,727 | 105,296,383 |
| Exit parameter q | 21,743,700 | 112,442,964 |
| n modulo 41,472 | 40,447 | 40,447 |
| q modulo 41,472 | 12,372 | 12,372 |
| Initial odd inputs | 9 | 9 |
| Extra odd inputs after entry | 4 | 4 |
| Ten low bits of q | **0**001010100 | **1**001010100 |
| Pair at ordinary step 16 | Swapped | Equal |
| Still a candidate at test depth 6 | Yes | No |
| Original reaches 1 by ordinary step | 221 | 394 |

The clocks at step 16 start at **18q + 13** and **3q + 2**. In the first case the outputs are 3w + 2 and 18w + 13 for w = 15,479,646, in that order. In the second case the outputs both equal 1,440,895,108. [Exact example](../CollatzMarks/Lost.lean)

## How a finite receipt runs out

[Lost.indistinguishable](../CollatzMarks/Lost.lean) lets the reader choose any finite depth d, any number of binary and ternary digits a and b, and any lower bound for q. There are two parameters at least that large, with matching residues modulo 2^a times 3^b for both q and n. Their two odd run lengths agree. Both original starts reach 1. Both pass the same initial tests on n through d. One pair meets at the scheduled step, the other swaps and passes the combined test. This construction uses no assumption that Collatz fails.

On this family let s be the number of extra odd inputs after the first kind of entry. The run itself fixes the lowest s + 5 bits of q. With the run lengths supplied and the other conditions in `Lost.Row`, knowing q modulo 2^(s+6) suffices to recover the decision. The last bit is necessary on some pairs for arbitrarily large s. In the example s = 4, so the distinguishing bit is the tenth one, numbered from the low end. A fixed width chosen in advance can always be exceeded. This is a limitation of a particular residue-based reader. A sender who knows the requested yes/no result could send it directly in one bit.

The [CLEAN PEACHES inputs](../scripts/exit_reader.py) can be regenerated with `--bit-board` for these two starts or `--board` for three price comparisons. Each board declares a finite domain, a reading and the questions being priced. A verified translation applies to those listed cases.

## Reconstructing the origin

Let S be the shortcut that combines an odd update and its first halving. Consider an original start n in either necessary phase for the least failure prime to three. These are seven modulo twelve or twenty-three modulo thirty-six. Assume r + 2 odd shortcut inputs followed by **one** even input. The [partner formula](THREE-CLOCKS.md) leaves the pair above. There is an odd integer u satisfying

    4q + 3 = 3^r u
    n + 1 = 2^(r+2) u.

[Origin.exact_source](../CollatzMarks/Origin.lean) and [Origin.source_iff](../CollatzMarks/Origin.lean) invert this relation and verify both trajectories. Factor 4q + 3 as 3^e times v with v indivisible by three, then set F = 2^e v.

* When F is two modulo three, the sole eligible start is 4F − 1. Take r = e.
* Otherwise, if e is positive, the sole eligible start is 6F − 1. Take r = e − 1.
* The other case is exactly q equal to one modulo three. It has no eligible origin.

The phase restriction matters. There is no claim of unique history among arbitrary Collatz trajectories.

## Why a smaller parameter can mislead

Room B’s [ordinary-time proof](../CollatzMarks/Roll/PairReturn.lean) handles two families of q. At an offset of one ordinary step the two values become v and 3v + 2. After s more odd inputs, either the orbits meet or they exchange roles at a new parameter w. The possibly failing side is now 3w + 2.

| q | Initial v | Entry contribution h |
| --- | --- | ---: |
| 16a + 4 | 27a + 8 | 3 |
| 32a + 19 | 81a + 50 | 4 |

Compare directly with **the original n**, taking n above the verified 4,478,976 floor. Set K = r + s + h. [Trade.below](../CollatzMarks/Trade.lean) proves that the swapped value 3w + 2 is smaller than n exactly through K = 11. Its two-step parent 2w + 1 is smaller exactly through K = 12. That parent is indivisible by three in these swaps. When K is 13 or larger both comparisons fail. Other meetings are still possible.

For instance, n = 19,957,759 reaches 20,230,049 at ordinary step 31, with no earlier drop. The smaller unit 13,486,699 gets there in two steps. At n = 7,712,767 neither of the two proposed numbers is smaller, yet step 39 drops to 6,596,434. [Checked cases and label cost](../checks/SwapClient.lean)

## What is still open?

The fixed [residue test](../CollatzMarks/PairGate.lean) retains **3,665 of 10,368** parameter classes. This is 14,660 on the preceding grid of 41,472. [Exit.Pass](../CollatzMarks/Exit.lean) also checks the decoded start, the swap and Room A’s [trajectory test](../CollatzMarks/Guards/Guard.lean). The entire construction uses the local verified floor. For any choice of depth depending on q, ordinary Collatz is equivalent to the following implication on the accepted inputs.

> If 3q + 2 reaches 1, then 18q + 13 reaches 1.

It is also equivalent to every **fixed** q eventually leaving the test. Neither universal statement is established.

[Exit.uniform](../CollatzMarks/Uniform.lean) gives a quantitative bound. For any natural b and any starting address A, take 2^(39b+96) consecutive q values starting at A and test them at depth 40b + 100. Fewer than one in 2^b pass. For short runs the surviving residue of n recovers q within the block. For long runs the divisor 3^(b+1) of 4q + 3 spaces them apart. The first count uses Room A’s [all-depth mass argument](../CollatzMarks/Guards/Mass.lean).

[ExitRay](../CollatzMarks/ExitRay.lean) gives the complementary construction. At every fixed depth a whole arithmetic progression with q equal to 384 modulo 1,296 still passes. One can prescribe additional binary and ternary agreement and choose an arbitrarily large parameter so that **one chosen side** eventually meets any given positive orbit. The parameter may change with the chosen side. The argument cannot be applied twice to conclude that both sides of one pair meet. The separate convergence-decoder equivalence in that file depends on the unrestricted conjecture. The two convergent examples above are unconditional.

The cycle bound has different inputs. After [Room A’s additional test](../CollatzMarks/Guards/GuardGate.lean), [Room B’s intersection proof](../CollatzMarks/Roll/JointCut.lean) subtracts at least 6,463,184,968,236 actual survivors, leaving at most 184,303,990,281,430,687 tests. This cardinality bound is unconditional. The larger period claim still needs convergence through 2^71 plus settlement of each remaining test.

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/SwapClient.lean
python3 -B scripts/exit_reader.py --check
```

The Python checks are finite. The general theorems are in the Lean sources. The [benchmark client](../checks/AgainstUpstream.lean) compares the proof obligations with the pinned ordinary target. Room A supplied the six modules under `Guards` and Room B the four under `Roll`. Hearthline integrated their results for Chris Pang and supplied the origin, threshold, counting and receiver proofs on 11 December 2026.
