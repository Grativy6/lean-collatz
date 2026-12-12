# Test the original at the family price

Start the clock at w, an odd integer with 2ʳ dividing w + 1. Its next r odd updates are each followed by a halving. At step 2r − 1 the original is at an even number. Can a smaller start first meet it there for the lowest odd cost available anywhere in its class?

The [previous reader](RISE-PRICE.md) can choose another original to realize a minimum. The [fixed reader](../scripts/fixed_rise.py) keeps the supplied w. Try the two examples, then change the index or supply an actual number.

```sh
python3 -B scripts/fixed_rise.py
python3 -B scripts/fixed_rise.py --index 42
python3 -B scripts/fixed_rise.py --index 285
python3 -B scripts/fixed_rise.py --start 3422888269837359251455
python3 -B scripts/fixed_rise.py --start 10211976840623921430527 --threes 1
python3 -B scripts/fixed_rise.py --check
```

The default rise is 17. The original clock reads **33**. The partner has its own clock. A fresh meeting excludes any earlier original observation from the entire partner prefix. A unit partner is prime to three. A checkpoint starts at 5 modulo 12.

## One original, three different questions

Consider the line of originals

```text
w = 22581399132720201727 + 80959687397729501184 j,   j ≥ 0.
```

This is [exactly the set](../CollatzMarks/Mirror/UnitLine.lean) attaining the unrestricted price 48 at this rise. At j = 42 the original is **3,422,888,269,837,359,251,455**. All three rows below reach the same value at their own indicated times.

| Requirement | Smaller partner | Ordinary steps | Minimum odd moves |
|---|---:|---:|---:|
| Any | 3,119,633,780,026,824,982,527 | 113 | 48 |
| Unit | 2,464,895,826,194,034,554,095 | 123 | 52 |
| Checkpoint | 3,286,527,768,258,712,738,793 | 126 | 53 |

The first partner is divisible by three. The second arrives by a different path. The third reaches the second in three steps. The [external client](../checks/FixedRiseClient.lean) checks the ordinary values directly and applies the general certificates. Index 285 has the same answers for all three requirements through cost 52, then fails the checkpoint test at 53.

## Why the cheaper route is forced

Write w + 1 = 2ʳ · 3ᵈ · u. Keep the [coverage condition](RISE-PRICE.md#retaining-factors-of-three) on r and d. Set R = r + d. The auxiliary path halves even values and sends odd a to 3a − 1. Let h be the minimum number of halvings on such a path to 4 with exactly R odd moves.

The [price certificate](../CollatzMarks/Mirror/Plan.lean) gives a total odd cost R + s. For fee F = 1 for an arbitrary partner or 2 for a checkpoint, s is the first positive count with

```text
F · 2^s · (4 · 2^h) < 3^s · (2^r · 3^d).
```

1. The last R odd operations need the shortest mirror clock. One more halving there would double the height required of the prefix. Even on the shortest clock the prefix must achieve **more than two thirds** of its capacity. [Extraction](../CollatzMarks/Mirror/Extract.lean)
2. A [spare halving](../CollatzMarks/Mirror/Prefix.lean) anywhere in the prefix violates that inequality. Only the checkpoint's compulsory two-cut is allowed. After that, every odd operation takes exactly one halving.
3. For each [shortest seed](../CollatzMarks/Mirror/Roots.lean) a, set x = 4 · 2ʰ · u − a. In the unrestricted case require x + 1 = 3ˢv. Then p + 1 = 2ˢv. For a checkpoint require x + 1 = 3^(s−1) v and 2^(s−1) v ≡ 5 modulo 9. Then 3p + 5 = 4 · 2^(s−1) v. [Alignment](../CollatzMarks/Mirror/Alignment.lean)
4. The [size bound](../CollatzMarks/Mirror/Unique.lean) puts every possible seed below 3^(s−1). Two successful readings with the same low s−1 ternary digits of u must have the same seed. A supplied original has at most one partner at the family minimum for each requirement.

[Connection](../CollatzMarks/Mirror/Connect.lean) gives the ordinary meeting. The reader directly checks freshness. The proved lower bound on nontrivial periods already guarantees freshness for the short clocks used here. Outside that range the Lean lookup theorem also accepts a sufficient size bound.

## When the checkpoint test is free

Once the ordinary winner q is known, the [checkpoint test](../CollatzMarks/Mirror/Gate.lean) at the **same original** takes a single remainder. The family price difference is either one or two odd operations.

| Price difference | Required reading | Checkpoint p | Route into q |
|---:|---|---|---|
| 1 | q ≡ 4 modulo 9 | (4q − 1)/3 | 3 ordinary steps |
| 2 | q ≡ 20 modulo 27 | (8q − 7)/9 | 5 ordinary steps |

[The two directions](../CollatzMarks/Mirror/FreshLink.lean) preserve freshness without a period assumption. If the unrestricted minimum is unavailable here, the checkpoint minimum is unavailable too.

## When the first partner fails the unit test

On the line above, q = 20580775643620311039 + 2⁶⁶ j. Its residue modulo three equals j modulo three. A checkpoint at cost 50 exists exactly at j ≡ 20 modulo 27.

For j divisible by three the [four backward candidates](../CollatzMarks/Mirror/FourRoots.lean) at a common clock leave just two possible entry points for a unit. One cannot be reached in time. At the other, [the last two-cut](../CollatzMarks/Mirror/LastCut.lean) forces a unit route through 52 to spend exactly 52 odd moves and 123 ordinary steps. Its start p satisfies

```text
81(p + 1) = 16(4q + 3).
```

[Seed 545](../CollatzMarks/Mirror/SecondTail.lean) constructs the replacement. [The exact unit test](../CollatzMarks/Mirror/Replacement.lean) on this third is j ≡ 42 or 123 modulo 243. A checkpoint through 53 on this third exists exactly at j ≡ 42 modulo 729. The second of these tests does not describe the other two thirds.

## One more odd move

Every nonnegative j on this line has a definite answer for each of the following two questions. [Lean proves both equivalences and counts the successful residues](../CollatzMarks/Mirror/At53/Census.lean).

| First meeting at step 33 within 53 odd operations | Yes among 729 classes | No within this search |
|---|---:|---:|
| Smaller partner prime to three | 500 | 229 |
| Smaller checkpoint at 5 modulo 12 | 69 | 660 |

All 69 checkpoint classes lie among the 500 unit classes. Each successful unit class excludes every one of its originals as a least failing unit. Raising the unit budget from 52 to 53 adds exactly eight classes on this grid. Their residues are 54, 150, 228, 384, 393, 471, 540 and 627.

### Why the table repeats

The unrestricted winner q advances by 2⁶⁶ for each increment of j. Split before the last 48 odd operations on a competing path. A checkpoint first spends a two-cut, leaving a state congruent to 4 modulo 9. For a unit we require just a nonzero remainder modulo 3. A branch that reaches the meeting for the first time from the other side has to come from twice the meeting value.

The [height and clock bounds](../CollatzMarks/Mirror/At53/Bounds.lean) leave four possible odd entry points to that suffix for a checkpoint. These are q, 2q + 1, 4q + 1 and 4q + 3. The [unit calculation](../CollatzMarks/Mirror/At53/Extra.lean) can also use 8q + 5 and 8q + 7. [Each listed entry actually reaches the required value](../CollatzMarks/Mirror/At53/Entries.lean).

[The short backward test](../CollatzMarks/Mirror/At53/Backward.lean) reconstructs the prefix. Reversing a halving doubles the endpoint. Reversing an odd operation is possible only at 4 modulo 6 and uses one extra ternary digit. A checkpoint needs at most four reversed odd operations plus two digits to read its initial residue. A unit needs at most five plus one. In both cases six digits suffice. The even stride supplies the parity bit.

The [checkpoint proof](../CollatzMarks/Mirror/At53/Marked.lean) and [unit proof](../CollatzMarks/Mirror/At53/Unit.lean) check the inverse search in both directions. A count for one period therefore applies to every j, including arbitrarily large ones. The [reader](../scripts/fixed_rise.py) reconstructs and walks positive witnesses rather than trusting a list of successful classes. Try indices 42, 54, 123 and 285.

## Unresolved

[164 of 243](../CollatzMarks/Mirror/Status.lean) residue classes of j now have a smaller unit by cost 52. This excludes their originals as least failing units. Through 53 moves the remaining 229 of 729 can still have more expensive, earlier or later meetings. These are subdivisions of this line, separate from the old 44,074 checkpoint addresses. Proving convergence of the unrestricted partners even on any one fixed nonempty ternary progression is equivalent to the full ordinary conjecture by [partner_target](../CollatzMarks/Mirror/UnitLine.lean).
