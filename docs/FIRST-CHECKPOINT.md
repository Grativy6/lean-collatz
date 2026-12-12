# The first smaller checkpoint on a single-even branch

The [previous example](AFTER-TURN.md) missed a smaller partner at original step 34 with 42 steps on the other path. Follow that same original **181,159,593,492,557,671** a little farther.

| Start | Steps | Common value |
| ---: | ---: | ---: |
| 181,159,593,492,557,671 | 180 | 349,341,068,962,836,448 |
| 116,447,022,987,612,149 | 1 | 349,341,068,962,836,448 |

The second start is **5 modulo 12**. No smaller positive start meets the first through step 179 when the incoming path has up to 42 ordinary steps. The original drops below its own start for the first time at step 181. [Lean client](../checks/FirstCheckpoint.lean)

This is the local mathematical follow-up to the earlier rise and drop results. All clocks count the ordinary map T. A single halving is one step. An odd input takes one step to reach three times its value plus one.

## An exact rule on the whole progression

Let K be the original start above. For a natural u put

```text
n = K + 2^111 · 3^7 · u
q = 20,708,686,956,168 + 2^109 · u
n = 7 + 4 · 3^7 · q
```

Give n up to t steps and a smaller start up to j steps, with 0 ≤ t ≤ 180 and 0 ≤ j ≤ 42. Each row below is sufficient. The relevant rows together are necessary.

| Allowed smaller starts | Condition on the clocks | Condition on the label |
| --- | --- | --- |
| Any | j ≥ 41 | q mod 19,683 = 13,566 |
| Any | t ≥ 1 and j ≥ 37 | q mod 2,187 = 976 |
| Any | t ≥ 1 and j = 42 | q mod 19,683 is in the eight-entry list below |
| Any | t = 180 and j ≥ 1 | Every u |
| 5 modulo 12 | t ≥ 1 and j = 42 | q mod 59,049 = 53,464 |
| 5 modulo 12 | t = 180 and j ≥ 1 | u is even |

The eight remaining labels are 1,705, 3,622, 3,649, 4,927, 10,751, 11,506, 12,358 and 13,965. The step-180 rule uses the parity of u. [Exact decision theorems](../CollatzMarks/FirstCheckpoint/Rules.lean)

## Where the cost changes

At the reference u = 0, the first seven ternary digits of n are already part of the family. The eighth suffices to rule out earlier checkpoint contacts. The ninth is necessary to rule out **all** earlier contacts. Each bound has a counterexample one digit short. [Threshold proof](../CollatzMarks/FirstCheckpoint/Boundary.lean)

The early rules through t = 1 hold on the larger family 7 + 4 × 3⁷ × q for arbitrary natural q. The progression through K has the extra property that no new success can first appear at original times 2 through 179. These are separate results.

## Why the negative answers are checkable

- [Height](../CollatzMarks/FirstCheckpoint/Height.lean) bounds how high a reverse branch can be reached within the remaining time. A state divisible by three has only even incoming steps.
- [Line arithmetic](../CollatzMarks/FirstCheckpoint/Line.lean) checks the slope and the constant. [The inverse tree](../CollatzMarks/FirstCheckpoint/Tree.lean) splits into the two possible parents, 2x and, only when x is 4 modulo 6, (x − 1)/3.
- [The forward walk](../CollatzMarks/FirstCheckpoint/Walk.lean) reuses the previous exclusion when the incoming path takes the same last step. For a checkpoint 12a + 5 its third iterate is 9a + 4. The first three positions get their own direct check before using this sharper bound.
- [Ternary refinement](../CollatzMarks/FirstCheckpoint/Refine.lean) splits unresolved branches, retaining every residue that still needs a witness. [Negative control](../CollatzMarks/FirstCheckpoint/Early.lean) · [Ordinary witnesses](../CollatzMarks/FirstCheckpoint/Positive.lean) · [Long prefix](../CollatzMarks/FirstCheckpoint/Later.lean)

## Replay

From the local checkout, with the pinned dependencies present, run

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/FirstCheckpoint.lean
```

## Unresolved

The 42-step incoming limit is part of this certificate. It cannot rule out an earlier meeting with a slower partner. The unrestricted Collatz conjecture remains open.
