# A fixed input at step 51

The [first price calculation](STEP-51.md) found two sharp odd budgets. Which **supplied** starts hit those prices? The answer on this progression takes at most 44 low ternary digits of its index. The rule never edits the input.

```text
n = 275607850087 + 293534171136 q,   q ≥ 0
```

This is exactly the step-51 family from that calculation with n ≡ 1819 mod 2187. A fresh meeting at ordinary step 51 means the two paths have the same value there and at the partner’s indicated time, with no earlier original observation anywhere in the partner prefix. An odd move triples and adds one. Halvings count towards ordinary time only.

| Allowed smaller partner | Odd budget | Forced partner clock | Low trits of q needed in the worst case |
| --- | ---: | ---: | ---: |
| Any | 73 | 175 | 41 |
| Prime to three | 73 | 175 | 42 |
| Checkpoint at 5 mod 12 | 75 | 180 | 44 |

Each yes determines the partner uniquely. Each no covers every partner of that kind within the indicated budget at the specified step. An earlier or later meeting, a cost above the budget and reaching 1 are different questions.

## Try it

```sh
python3 -B scripts/fixed_meeting.py
python3 -B scripts/fixed_meeting.py --trits 43
python3 -B scripts/fixed_meeting.py --trits 44
python3 -B scripts/fixed_meeting.py --start 175455247041464773633033690549351
python3 -B scripts/fixed_meeting.py --index 14165692732352164576
python3 -B scripts/fixed_meeting.py --check
```

The default input is the original [73/75 example](../checks/MirrorClient.lean). The reader computes the answers with integer arithmetic and walks all reported witnesses. `--trits` limits the observation to that many low digits of the index q. The program compares all compatible completions of the relevant suffix by counting residues. An incomplete record can already force a no.

## How to read the index

A trit is a base-three digit. Choose the row using q modulo three. Let c be the code in the second column and d the three-trit block starting above the first 41 trits of q.

| q mod 3 | c | d required for a marked partner |
| ---: | ---: | ---: |
| 0 | 24470399984262094590 | 13 |
| 1 | 14165692732352164576 | 25 |
| 2 | 17338409107022349851 | 8 |

1. The unrestricted 73-move answer is yes exactly when q mod 3⁴¹ = c. A no here settles all three rows of the question table.
2. On a yes put u = ⌊q/3⁴¹⌋. The unique 73-move partner is the [ordinary base](../CollatzMarks/Alternates/Code.lean) for the selected row plus 2¹⁰³u. Its remainder modulo three only needs u mod 3.
3. The 75-move checkpoint exists exactly when the first test succeeds and d = u mod 27 has the required value above. Its five-step path to the 73-move partner has halving counts 2, 1. In fact if those two partners are p and x, respectively, then 8x = 9p + 7.

Each code has 27 possible next blocks. All permit the 73-move partner. Exactly 18 make it prime to three, with one of those also permitting the marked 75-move partner. [Resolution](../CollatzMarks/Alternates/Resolution.lean) shows that each trit bound is sharp even given any fixed number of extra low binary digits.

## Does one more odd move help?

The [74-move theorem](../CollatzMarks/Alternates/OneMore.lean) answers this for the partner prime to three. A fresh return from p using exactly 74 odd moves takes 177 ordinary steps. It forces a 73-move partner u with 2(u + 1) = 3(p + 1). Thus u is 2 modulo 3, so it already qualifies. The existing unit test answers both budgets.

For example, at q = 14165692732352164576 the 73-move partner is divisible by three. There is no eligible substitute through 74. The question for an unmarked unit at 75 remains separate.

## Why the lookup is complete

At the new meeting the only unused way into the original’s even observation passes through its double. [Entry](../CollatzMarks/Alternates/Entry.lean) separates the clocks at that point. A segment with 32 odd moves needs at least 92 ordinary steps by the previous residue calculation. At the sharp prices, the [height and spacing bounds](../CollatzMarks/Alternates/Forced.lean) force equality. The earlier portion consists of 41 single cuts in the first case. In the marked case the first two-cut is followed by 42 singles.

The [inverse rule](../CollatzMarks/Alternates/Roots.lean) and [finite census](../CollatzMarks/Alternates/Census.lean) leave exactly three candidates for the entry into those 92 steps. Each is a base value plus 2⁶²q. The prefix equations determine which q and which partner can work. [Lines](../CollatzMarks/Alternates/Lines.lean) checks real meetings on every surviving progression. [Lookup](../CollatzMarks/Alternates/Lookup.lean) proves the two directions and uniqueness.

Counting successful paths can overstate the number of covered originals. In a [separate step-19 example](../CollatzMarks/Alternates/Overlap.lean), two distinct smaller checkpoints at the same odd cost of 57 take 134 and 140 ordinary steps. They work on the same progression.

## What changed for the ordinary proof?

For the middle row, n ≡ 6193 mod 6561. [Screen](../CollatzMarks/Alternates/Screen.lean) proves each of the 17 extra prime-to-three refinements has arbitrarily large convergent examples surviving the earlier fixed screens, including the older marked check. These are refinements of a particular index class. They do not subtract 17 from a global count of unresolved classes.

A cheaper start divisible by three does not meet the hypothesis of the least-unit argument. The updated reduction uses only the unit result. The remaining universal descent statement is open.

[Standalone reader](../scripts/fixed_meeting.py) · [Ordinary client](../checks/AlternateClient.lean) · [Pinned target comparison](../checks/AgainstUpstream.lean)

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/AlternateClient.lean
```
