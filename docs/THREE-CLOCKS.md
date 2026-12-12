# Three answers at 236,201

**How soon can my path meet the path of a smaller number?** The answer depends on which smaller numbers count. Give the smaller number as much time as it wants. Count ordinary Collatz steps from 236,201, with time zero allowed.

| Allowed smaller starts | Earliest step from 236,201 | One smaller start | Steps from there | Shared value |
| --- | ---: | ---: | ---: | ---: |
| All positive integers | 0 | 157,467 | 2 | 236,201 |
| Positive integers indivisible by three | 3 | 177,151 | 0 | 177,151 |
| Checkpoints, five modulo twelve | 42 | 8,417 | 1 | 25,252 |

The first witness is a multiple of three. The second leaves remainder seven modulo twelve. Neither qualifies for the third row. This is why an earlier meeting can coexist with the exact 42-step limit.

[Lean proof of all deadlines](../CollatzMarks/ThreeClocks.lean) · [First checkpoint](../CollatzMarks/FirstMeeting.lean) · [Standalone counts and examples](../scripts/three_clocks.py)

## Why three really is first

The ordinary path begins

    236201 → 708604 → 354302 → 177151.

If a smaller start had met this path by step two, following the common tail would take it to 354,302. For smaller starts indivisible by three, the kernel checks that no such visit is possible. All their successors stay indivisible by three. Even starts and those one modulo four drop quickly or reach 1. The remaining 39,366 starts fall into residues 7 and 11 modulo 12. A finite check follows them to a smaller number or to 1, testing for the target first. The proof then uses strong induction. It can skip the intermediate odd-update output because that output is one modulo three and the forbidden target is two modulo three. The fuel bounds just the checked segment.

An independent Python pass follows each of the 236,200 positive smaller starts until its first match with the 43 listed positions or a visit to 1. All positions are distinct and outside the terminal loop. The longest scan takes 442 ordinary steps.

## What the receipt needs to carry

Suppose a person supplies only the starting value and asks the deadline question later. For a single deadline before 42, a yes/no bit suffices and some distinction is necessary. At 42 or later the answer is always yes. A reusable receipt that must answer **every** deadline, without knowing which rule was used, needs three labels, or two fixed-width bits. [Decoder proof](../checks/CompanionRules.lean)

Try the deadlines 0 and 3. With just the first and third rules in view, copying one answer to the other always works. Add the middle rule. The lists of possible words for both questions are still “no” and “yes”. Now a “no” at zero can become a “yes” at three. The paired answers carry information that neither list has on its own. The optional CLEAN PEACHES board checks those pairs.

## A smaller partner during an odd run

Write S for the shortcut, which performs the first halving together with an odd update. For n congruent to three modulo four put p = (3n − 1)/4. Then p is smaller and is two modulo three. The first two shortcut inputs from n are odd. After two steps the value is 3p + 2.

While the original continues through odd inputs, its current value stays three times the partner’s value plus two, with the original two shortcut steps ahead. Take the first even input. There are two possibilities.

* **Two even inputs in succession.** The next two shortcuts on both paths produce the same value. The argument handles arbitrary lengths of the initial odd run. At 79, p = 59. In ordinary time the paths already meet at 202 after nine and six steps, and one more halving takes each to 101.
* **One even input followed by an odd input.** After one shortcut on the original and two on the partner the values are 18q + 13 and 3q + 2 for the same natural q. At 31 the partner is 23, q = 6 and the new values are 121 and 20. The rule by itself says nothing about how long those two paths take to meet.

[The two cases](../CollatzMarks/RunPair.lean) also explain a meeting at ordinary step 24 from 236,201. Apply the rule after reaching 177,151. The partner 132,863 reaches 5,107,738 in 18 steps. It leaves remainder eleven modulo twelve.

## Where the full conjecture reappears

If any positive start failed, one indivisible by three would fail as well. Strip its powers of two and make one odd update. Choose the least failing start n among numbers indivisible by three. Every shortcut on its path stays at or above n. In particular n must be three modulo four. The smaller partner p must reach 1.

Two consecutive evens at the end of the initial odd run would force n to converge with p. Even later on the path, any such run starting at a value x congruent to three modulo four forces 3x > 4n. In the one-even case, 3q + 2 reaches 1 and 18q + 13 fails. Consequently the following are each equivalent to ordinary Collatz.

1. For every natural q, the orbits of 18q + 13 and 3q + 2 meet, allowing different clocks.
2. For every natural q, if 3q + 2 reaches 1 then 18q + 13 reaches 1.

The exact comparison with both benchmark types is in [the separate client](../checks/AgainstUpstream.lean). **The transfer for every q remains open.**

## A smaller finite test for the period bound

Take the [existing conditional cycle argument](CYCLE-GATE.md) and write V = 2^71. Assume convergence through V. A short nontrivial cycle would have a minimum prime to three no larger than floor(4V/3). Therefore the **least failing positive integer prime to three** is also in this interval above V. The latter need not lie on that particular cycle. This change of minimum allows a meeting with any smaller start prime to three to discharge a candidate.

The same odd-count barrier applies at every prefix of this least failure. [Counting the odd-run exclusion](../CollatzMarks/RunGate.lean) removes one additional parity prefix at every length from 6 through 68, along with its entire continuation. It is the prefix consisting solely of odds followed by two evens. Shorter such prefixes already fail the barrier. Of 364,249,198,012,174,112 binary codes, 303,288,025,875,529,563 remain.

Room A’s five-step identity takes 8d + 3 to 9d + 4. If the least failure is 9d + 4, the smaller parent must be divisible by three and must exceed V. That leaves only residue 4 modulo 27 there, and forces 8n > 9V + 5. The other possible residues are 1 and 7 modulo nine.

[The combined bound](../CollatzMarks/UnitMinimum.lean) splits each of the latter two columns into consecutive intervals of widths nine times 2^66, 2^63 and 2^62 respectively. The residue modulo nine and the indicated binary digits identify at most one value in each interval. The short last column fits into width 27 times 2^64. The bounds use different binary depths to match these widths.

| Depth | Allowed prefixes | Times used |
| ---: | ---: | ---: |
| 66 | 81,535,976,168,087,561 | 2 |
| 63 | 12,303,155,268,018,275 | 2 |
| 62 | 6,151,577,634,009,138 | 2 |
| 64 | 22,921,837,336,714,661 | 1 |

The summed **upper bound** is 222,903,255,476,944,609, down 38.8% from the old bound. This cardinality proof is unconditional. A period of at least 217,976,794,617 shortcuts still needs both convergence through V and the remaining tests. Each test accepts convergence or an actual meeting with a smaller number prime to three. There is no reduction here in the earlier 44,074 checkpoint addresses. That count answers a different question.

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/CompanionRules.lean
python3 -B scripts/three_clocks.py
python3 -B scripts/three_clocks.py --check
python3 -B scripts/three_clocks.py --board
```

For another example try `--start 79` or any positive input three modulo four. The table and script are local. No network or signature is needed for these readings.
