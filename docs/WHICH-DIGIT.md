# When two classes do more than a million and one

Consider all positive integers

    N(q) = 262144q + 244735,       q ≥ 0.

Here are two proposed smaller partners. Write F for one ordinary Collatz step.

| Condition | Smaller partner | Clock from N | Clock from partner |
| --- | --- | ---: | ---: |
| q is even | P(q) = 177147q + 165383 | 30 | 1 |
| q is odd | Q(q) = 221184q + 206495 | 31 | 23 |

Each equality at the listed times holds exactly on its stated half. The [Lean derivation](../CollatzMarks/Mixed/Separation.lean) gives both directions, and both partners are positive and smaller for all q. This supplies the smaller contact required to exclude the entire progression from being the least failure. It leaves the first possible meeting time open.

## One choice

At time 30 the original reading is Z = 531441q + 496150 = 3P + 1. If P is odd, one ordinary step from P reaches Z. If P is even, Z is odd and one ordinary step from Z reaches 3Z + 1. That is exactly the reading from Q at step 23.

The same argument works whenever a reached integer X has the form 3p + 1 with 0 < p < N. The new [J instruction](../CollatzMarks/Mixed/Relay.lean) checks this condition on the whole line. Its continuation is 3X + 1. On a branch where p already reaches X, the smaller partner has been found. No claim that both steps apply is needed.

## A strict increase in what one word can prove

* The original four letters are U (one shortcut), E and O (undo an even or odd shortcut), and T (use the earlier switch). [Search.correct](../CollatzMarks/Mixed/Exhaust.lean) decides whether **any** such word works on a fixed positive stride. The decision uses a proven search limit. On this progression the answer is no.
* With J added, [one script](../CollatzMarks/Mixed/Separation.lean) works on the whole line. [JumpLimit](../CollatzMarks/Mixed/JumpLimit.lean) proves that any success requiring the extension has a certificate of the form U…U J followed by inverse moves only. Trying additional switches cannot add a fourth target.
* More precisely, let z be the terminal line reached by advancing while the stride is even. Keep the [three original targets](THREE-TARGETS.md). The third target 3z + 1 now also qualifies if the J guard holds at z. An eligible smaller sender still has to reach the target. The [combined argument](../CollatzMarks/Mixed/Combined.lean) rules out further effects of mixing the two switches.

## Exactly which extra digit?

Split q into congruence classes q = m·j + r and allow one original word per class. For every m > 0, **all classes have words if and only if m is even**. In particular, any number of extra base-three digits leaves a gap. This is [JumpFamily.exact_cost](../CollatzMarks/Mixed/Width.lean).

For even m every class has fixed parity. [Refinement](../CollatzMarks/Mixed/Refinement.lean) proves a general fact. Whenever J adds a case, an even refinement admits direct meetings, without either switch.

For odd m look at r = 0. The terminal line is 531441m·j + 496150. The two old shifted targets are unavailable because neither required site can lie in the allowed band. A uniform direct sender would, at j = 0, give a starting number below 244735 reaching 496150 in shortcut time. [The finite descent argument](../CollatzMarks/Mixed/Barrier.lean) and [60 checked blocks](../CollatzMarks/Mixed/NoShortcut.lean) exclude every such start at **all** shortcut times. Between consecutive shortcut ticks, the ordinary step from 165383 does reach 496150. Skipping that intermediate observation is exactly where this proof language loses a witness.

This concerns residues of q, the specified clock pairs and the stated languages. The modulus does not bound the usefulness of an arbitrary codebook with that many labels.

## Grid and replay

The [next resolution](CHILD-GRID.md) keeps both children separate. Its period is twice the one used here.

The J proposals remove all 1,110 previously surviving ternary labels at binary row 244735 and seven at row 234587. The latter are 169, 727, 1348, 1456, 1942, 2023 and 2185 modulo 2187. The [updated count](MIXED-CELLS.md) is at most **5,082,927** labels per period of 1,146,617,856 for a first failed adjacent pair.

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/JumpClient.lean
python3 -B scripts/mixed_hints.py --check
```

The [separate numerical proof](../checks/MixedCensus.lean) uses about 21 GiB of peak resident memory. Its proof checks that the count is an upper bound and that the surviving list is necessary. General Collatz convergence remains open.
