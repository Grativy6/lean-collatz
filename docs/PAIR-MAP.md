# Consecutive starts with one clock

Seven consecutive numbers, **3,360 through 3,366**, all arrive at 38 after 22 ordinary Collatz steps. Each first reaches 1 after 43 steps, including 12 odd updates. The next start, 3,367, needs 87 steps. [Check the seven and the eighth](../checks/PairMapClient.lean).

**For every positive length there are arbitrarily distant blocks with exactly the same first time to 1 and exactly the same odd count across the block.** We can prescribe the residue of the first number modulo any positive integer. The shared time and count can vary from block to block. [Core proof](../CollatzMarks/PairMap/Runs.lean) · [Any modulus](../checks/BoundedGaps.lean)

## Try seventeen

```sh
python3 -B scripts/pair_map.py --block 17 --residue 17 --modulus 384 --drop 17
```

The output describes a whole family. Read each pair as [slope, constant] and use slope × t + constant for any nonnegative integer t. The program checks every affine update using the ordinary even and odd rules. It first pairs each position with the checkpoint, then extends the shorter paths to one common checkpoint clock.

For **t = 0** the [concrete Lean certificate](../checks/SeventeenStarts.lean) verifies the following values.

| Start | Arrives at 8,711,602,659,558,239,590,451 | First visit to 1 | Odd moves to 1 |
| --- | ---: | ---: | ---: |
| 22,428,096,353,886,412,459,190,868,738,065 and the next 16 integers | 145 | 655 | 213 |
| 700,878,011,058,950,389,349,714,648,069 | 140 | 650 | 213 |

The first number is 17 modulo 384. The checkpoint is 5 modulo 12 and even 17 copies of it total less than the first number. The block and checkpoint paths have each made 44 odd moves at the meeting. From there a single 510-step tail checks the first visit to 1. The family identity for variable t establishes a shared state at the given clocks. The value of that state changes with t.

## How to put a block in one orbit

Use the ordinary step T. Two starts meet if T raised to some power on one start equals T raised to a possibly different power on the other. An orbit component contains all starts meeting a chosen start.

1. **Choose a bit.** Begin with two parallel lines in a shared parameter. A bit fixes the parity on each. For this construction a shortcut performs one halving, first tripling and adding one if the input was odd. The proofs pay one or two ordinary steps as appropriate.
2. **Shrink an integer.** For a pair (y + g, y) with equal odd slopes, choose the bit making the lower line even. An even g halves. An odd g gives a new pair of the form (3y′ + c, y′) with c = (3g + 1)/2. Now choose the bit making the steeper line even. An even c halves. An odd c returns to parallel lines with gap ⌊c/2⌋. The ranks 4g + 1 and 2c decrease strictly until equality. [Two shapes](../CollatzMarks/PairMap/Cut.lean)
3. **Match unequal slopes.** Remove their factors of two by shortcuts. For slopes in ratio 3^d, ensure the steeper intercept is a unit modulo three. Making that line even either halves a nonzero intercept discrepancy or lowers d. A uniform meeting exists exactly when the original positive slopes agree after stripping factors of two and three. Any prescribed initial congruence can be retained. [Powers](../CollatzMarks/PairMap/Powers.lean) · [Classification](../CollatzMarks/PairMap/Density.lean)
4. **Keep the earlier work.** A whole progression of hits remains valid on every refinement. Use one checkpoint line and a finite list of consecutive translates of another line. Merge one pair at a time and extend earlier meetings by a common tail. The checkpoint can be chosen smaller by any prescribed factor. [Family construction](../CollatzMarks/PairMap/Family.lean)
5. **Recover the common clock.** After i ordinary steps with o odd moves the multiplier is 6^o / 2^i. Parallel initial lines meeting on an entire progression have equal multipliers. The powers of three force equal odd counts, then the powers of two force equal times. Choose a sufficiently large member meeting 1 by the [existing progression lemma](../CollatzMarks/Progression.lean). A start above 2^i cannot reach 1 by step i. A first visit along the shared tail therefore gives a first visit for the whole block. [Clock proof](../CollatzMarks/PairMap/Runs.lean)

## The bounded-gap question

Every positive orbit component contains arbitrarily long consecutive blocks. Suppose a set S meets every sufficiently late interval of some fixed length. Put an interval of that length into any chosen component. One member belongs to S. Thus S meets every positive component. Taking S to be one arithmetic progression recovers the ordinary-step version of [Kenneth M. Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf). The construction uses the earlier powers-of-two-and-three lemma before deriving the general case.

The same window trick on a longer run puts its starting number in S while leaving as many consecutive entries as desired. The [separate client](../checks/BoundedGaps.lean) also puts an entire compatible finite family in a chosen component.

Consequently **a fixed bound on the gaps between starts reaching 1 would imply Collatz**. If even one positive start fails, there are arbitrarily long consecutive blocks of failures, all in that same component. The two conclusions concern different choices of component.

## When the parameter is supplied

A clock bound valid throughout some binary neighbourhood is equivalent to a single pair of clocks working on a possibly smaller neighbourhood. Both are equivalent to a meeting with equal affine rates. [Local test](../CollatzMarks/PairMap/Local.lean)

For w and its smaller partner (3w − 1)/4, perturb the pair with slopes 4m and 3m. Equal rates require the first clock to run three steps longer and make one additional odd update. If both inputs reach 1, take any visit times and compare **time − 3 × odd moves**. The two integers agree exactly when a locally bounded meeting exists. Additional laps of 1 → 4 → 2 → 1 leave this value unchanged. [Proof](../CollatzMarks/PairMap/Charge.lean)

On the [48-move line](../CollatzMarks/PairMap/Origin.lean) index zero gives −43 and −9. The starts each reach 1, yet no local clock bound exists. For every proposed deadline and every finite number of retained low binary and ternary digits there is a later index with those digits, in any chosen positive component, whose pair meets after the deadline and admits its own local bound. [Delayed meetings](../CollatzMarks/PairMap/Line.lean)

```sh
python3 -B scripts/pair_map.py --line --bits 2 --trits 1
```

This gives index 708 + 768t with clocks 44 and 41. Clocks produced by this construction need not be minimal.

## Replay

Run these from the built repository. The first command also runs the small seven-start client. The next two exercises are separate clients.

```sh
python3 -B scripts/verify.py
lake env lean -DwarningAsError=true checks/BoundedGaps.lean
lake env lean -DwarningAsError=true checks/SeventeenStarts.lean
```

## Unresolved

Choosing more digits changes the input. The block theorem produces arbitrarily long runs of successes, while the bounded-gap criterion needs a success inside **every** sufficiently late interval of one fixed length. A proof for a supplied start still needs a way to reach 1 or meet an already controlled smaller start.
