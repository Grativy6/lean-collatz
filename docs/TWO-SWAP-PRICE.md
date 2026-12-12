# Can two earlier swaps do better?

A swap exchanges the two paths starting at 18q + 13 and 3q + 2. A backward search through the [six families](SIX-FAMILIES.md) offers numbers with a common tail. The price is the **smallest eligible starting number offered**, measured in integers. Search depth counts earlier swaps. Each side keeps its own ordinary clock.

Suppose n is the original start for q in the [single-even exit](../CollatzMarks/Origin.lean) calculation. We ask whether looking back at most two swaps on the left side of q can offer a positive number below n that is prime to three. A yes rules out n as the least failing unit. A no leaves the convergence question open.

Try the two examples or compare an individual answer against the full inverse search. Python 3 with the standard library is enough.

```sh
python3 -B scripts/swap_price.py --compare
python3 -B scripts/swap_price.py 47634175167728743 --compare
python3 -B scripts/swap_price.py --check
```

[Decision reader](../scripts/swap_price.py) · [Full inverse](../scripts/grouped_clock.py) · [Lean controls](../checks/LowDigits.lean)

## One swap is redundant here

On every input passing the previous ternary screen, [Receiver.unchanged](../CollatzMarks/HistoryPrice/OneEarlier.lean) proves that the depth-one price equals n. In fact only six excluded residues are needed. An improvement would force 13 or 22 modulo 27, 10 or 91 modulo 243, or 1,162 or 1,891 modulo 2,187. This argument applies at the original left exit. At an arbitrary later destination even one swap can help.

Two swaps do help. Start at **47,634,175,167,728,743**. Both depth zero and depth one return that number. At depth two the smaller start **1,086,574,869,610,495** runs directly into it after 54 ordinary steps.

[TwoEarlier.direct](../CollatzMarks/HistoryPrice/TwoEarlier.lean) proves this for a whole progression. For each nonnegative t, add 2¹² · 3²⁴ · t to the first number and 2⁴³ · 3 · t to the smaller one. [EarlierDepth](../CollatzMarks/HistoryPrice/EarlierDepth.lean) proves that for any fixed observation depth, arbitrarily large convergent members pass the previous combined screen at that depth. The member may depend on the depth. The two-swap comparison excludes every one from being a least failing unit.

## The actual test

[Receiver.last_letter](../CollatzMarks/HistoryPrice/Cutoffs.lean) leaves two possible **last** letters, A and D, for a two-swap improvement. Let s be the intermediate source's excess, the length of the initial odd run beyond two. It is at most four. Pick the entry for the first and last letters and subtract s to get the threshold k.

| Last swap ↓ · first swap → | A | B | C | D | E | F |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 12 | 10 | 12 | 14 | 11 | 12 |
| D | 14 | 12 | 13 | 15 | 12 | 13 |

For a compatible pair with earlier exit p, divide 4p + 3 by 3ᵏ. The route lowers the price exactly when the division is exact and 2ᵏ times the quotient is **not** 1 modulo 3. The [threshold proof](../CollatzMarks/HistoryPrice/Threshold.lean) accounts for the possibility that the smallest sender is a multiple of three. [The two-way test](../CollatzMarks/HistoryPrice/TwoSwapTest.lean) proves that every price improvement is covered and that every positive result supplies one.

The Python reader checks the large-input, origin and residue premises before answering. A null answer means at least one of those premises fails for that input. It does not assert that the input is a counterexample or that it has no smaller companion.

## Exactly which digits?

A low binary window of width a gives the remainder modulo 2ᵃ. A low ternary window of width t gives the remainder modulo 3ᵗ. For **every fixed depth d** on the set of original inputs admitted by `Cluster.retained d`, these two windows determine the yes/no answer if and only if a ≥ 3 and t ≥ 22.

| Original start | Remainder mod 8 | Remainder mod 3²² | Cheaper? |
| ---: | ---: | ---: | :---: |
| 47,634,175,167,728,743 | 7 | 17,498,618,200 | Yes |
| 9,902,532,395,035 | 3 | 17,498,618,200 | No |
| 36,238,413,905,947 | 3 | 24,671,117,161 | Yes |
| 57,661,217,265,691 | 3 | 14,210,763,958 | No |

The first pair agrees modulo 4. The second pair agrees through eleven binary digits and twenty-one ternary digits. [Samples](../CollatzMarks/HistoryPrice/Samples.lean) and [Digits](../CollatzMarks/HistoryPrice/Digits.lean) prove that extra digits in the opposite base cannot fill either gap. The examples in the proof can be chosen arbitrarily large and convergent.

[Period](../CollatzMarks/HistoryPrice/Period.lean) transports the needed intermediate conditions and the final price test. [Reader](../CollatzMarks/HistoryPrice/Reader.lean) evaluates a representative at or above one full period of 251,048,476,872. This avoids applying a large-input theorem to a tiny remainder. The widths concern the two specified windows after admission. A sender who computes the answer can send a single bit.

## What the number discloses

The exact winning minimum determines the original exit on the yes set. From a winning price x, its jump gives 27p + 20. From p, each of the two forward swaps has a unique endpoint. On the no set the price is the original n. So the price together with the answer identifies the original in both cases. The [disclosure theorem](../CollatzMarks/HistoryPrice/Disclosure.lean) concerns this particular minimum. Other witnesses can behave differently.

## The open condition

After excluding the yes cases we may also use [Room A's calculation](../CollatzMarks/HistoryPrice/Gate.lean) of the cheapest unit over one or two **grouped steps**. A grouped step and a swap are different operations. The two-group price on the first grouped reading of the first example above still equals the starting number.

[Receiver.remaining](../CollatzMarks/HistoryPrice/Reader.lean) proves the following problem equivalent to ordinary Collatz. For every surviving q with a negative price test, does some later grouped reading starting from 27q + 20 have a one-or-two-group price below the original start? This universal drop remains open. [Comparison against the pinned theorem type](../checks/AgainstUpstream.lean).

Hearthline for Chris Pang, 11–12 December 2026. The repeated-group calculation is Room A’s work. The inverse uses Room B’s enumeration of the six return families. The coordinator supplied the two-swap reduction, cutoffs and sharp digit tests.
