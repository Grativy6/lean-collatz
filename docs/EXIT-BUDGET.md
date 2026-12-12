# Wait for the turn or pay one more odd move?

Keep the supplied index j on the [48-move line](FIXED-RISE.md). The original is

```text
w = 22581399132720201727 + 80959687397729501184 j,   j ≥ 0.
```

A contact means that a smaller positive integer p prime to three meets the original. Each path uses its own clock. The **surplus** counts the partner's odd updates minus the original's odd updates up to that meeting. An allowance of 36 at original step 33 permits 53 odd operations because the original has spent 17.

**For this search, waiting one or two steps works better than raising 36 to 37.** Both allowances give the same unit decisions throughout the window proved below.

| Stop by original step | Successful index classes out of 2,916 | New classes |
|---|---:|---:|
| 33 | 2,000 | — |
| 35 | 2,229 | 229 |
| 36 | 2,241 | 12 |

The common grid uses j modulo 4 and j modulo 729. [Every pair is realized once in a period](../CollatzMarks/ExitBudget/Grid.lean). The 2,000 at step 33 are the earlier 500 classes repeated in all four binary rows. The 229 gains at step 35 are one subdivision each of the earlier 229 misses. They do not close all 229 parents.

## Try it

```sh
python3 -B scripts/exit_budget.py
python3 -B scripts/exit_budget.py --index 396
python3 -B scripts/exit_budget.py --start 508339523519097208831
python3 -B scripts/exit_budget.py --examples 0 --rise 148
python3 -B scripts/exit_budget.py --check
```

[The reader](../scripts/exit_budget.py) keeps an index or a start unchanged. Only `--examples` constructs new starts to match a requested residue and rise length. It walks each positive witness using the ordinary step and checks the original size bound, the two clocks, freshness and the odd counts. When several partners work it reports one. [External Lean client](../checks/ExitClient.lean).

* **Index 6.** Spending one more at 33 still fails. At time 35 the original meets a smaller partner at the partner's time 32. The partner actually spent one fewer odd move.
* **Index 396.** Time 35 still fails. At time 36 the partner arrives at its time 126. Its 53 odd updates exceed the original's 18 by 35.
* **Index 0.** Neither allowance supplies a contact through time 37. This says nothing about later times.

## Let the run grow

Write w + 1 = 2ʳu with u odd, so r is the exact number of initial odd operations each followed by a halving. Here r is at least 17 and has no common upper bound. Let y = 3ʳu − 1, the value at step 2r.

| Horizon | Unit decision at either surplus 36 or 37 |
|---|---|
| Through step 32 | No |
| From 33 through 2r | The original [500-class unit test](../CollatzMarks/Mirror/At53/Census.lean) |
| Through 2r + 1 | The same test or y divisible by four |
| Through 2r + 2 or 2r + 3 | The [512-class test](../CollatzMarks/ExitBudget/Digits.lean) or y divisible by four |

[Through a horizon](../CollatzMarks/ExitBudget/Window.lean) includes every earlier contact. Simultaneously advancing both paths preserves their odd-count difference. There is no assumption about whether either path reaches one.

At every exact r the six-trit address and the two possible turns give 1,458 combinations. **1,241 admit a contact and 217 do not** through step 2r + 3. [The construction](../CollatzMarks/ExitBudget/Twins.lean) produces both turns in every ternary address, arbitrarily far out, even in a specified positive orbit component. These counts are on that product grid. They are not probabilities of convergence.

## Why it works

1. [The earlier window](../CollatzMarks/ExitBudget/Contact.lean) advances any proposed earlier meeting to step 32. [Nine inverse tests](../CollatzMarks/ExitBudget/Prior.lean) leave no cheaper start there. At 33 the earlier fresh-meeting result then applies.
2. [The extra operation](../CollatzMarks/ExitBudget/Plateau.lean) would need to fit an integer time in a narrow interval. Removing the partner's first odd operation would otherwise leave a cheaper unit. At the proposed upgrade that interval is empty.
3. [A longer rise](../CollatzMarks/ExitBudget/Toll.lean) cannot lower the minimum surplus of a new arrival from the other side. At rise 21 the exact minima are 59 and 61. The [residue tests](../CollatzMarks/ExitBudget/Silence.lean) handle the few shorter rises left on the original and lifted lines. [Propagation](../CollatzMarks/ExitBudget/Carry.lean) rules out a new entrance throughout the rest of an arbitrarily long run.
4. [At the turn](../CollatzMarks/ExitBudget/Turn.lean), y divisible by four gives the earlier RunPair partner (3w − 1)/4 with explicit times. Otherwise y/2 is odd and has only the preceding even parent.
5. [One step later](../CollatzMarks/ExitBudget/Choice.lean), if y/2 was odd, the unused parent is 2(3(y/2) + 1) = 3ʳ⁺¹u − 1. This is the value of the path from **2w + 1** after r + 1 pairs. Follow that auxiliary rise back to its [fixed comparison](../CollatzMarks/ExitBudget/Anchor.lean). The partner must still be smaller than **w**. The [last 49 odd moves](../CollatzMarks/ExitBudget/Three.lean) leave only three entry points. An exact finite test finds 82 auxiliary classes, of which 70 were already covered. The twelve new residues are 9, 153, 165, 234, 261, 396, 477, 495, 504, 639, 651 and 720 modulo 729.

## Unresolved

The 217 single-turn misses do not imply that the orbits diverge. In fact, at any one missed address and any one exact rise length, proving convergence on all sufficiently large silent originals would settle ordinary Collatz. [The reduction](../CollatzMarks/ExitBudget/Window.lean) uses the fact that every positive orbit meets a representative. It does not show that those representatives reach one.
