# A first meeting at any chosen rise

**Pick when two paths should first meet.** For every integer r ≥ 1, there are arbitrarily large original Collatz starts and smaller checkpoints at 5 modulo 12 that first meet at original step 17 + 2r. The companion has its own clock. On the progression we construct, it uses exactly ⌊18r/5⌋ + 54 odd updates and at most 10r + 133 ordinary steps.

[Family theorem](../CollatzMarks/LongReturn/Family.lean) · [Independent client](../checks/LongClient.lean) · [Python reader](../scripts/long_return.py)

This chooses the original to suit the meeting. **The remaining problem asks for a way back for a given original.** The construction imposes no claim of optimal cost. For example, at r = 17 it spends 115 odd moves. A different family in [the step-51 proof](STEP-51.md) attains 75.

## Try it

```sh
python3 -B scripts/long_return.py --demo
python3 -B scripts/long_return.py --rise 17 --length 34 --extra-trits 1
python3 -B scripts/long_return.py --test 7498855 --rise 3
python3 -B scripts/long_return.py --lift 7498855 --rise 3 --bits 24
python3 -B scripts/long_return.py --check
```

* The demo compares two finite prefixes with 199 identical displayed values. Add `--full` for the exact numbers and the shared display.
* In generation mode, `--length` selects the exact length of the rise. It must be at least two and at least r. The default is the smaller allowed value. `--index` chooses the member of the progression, starting at zero. Large integers travel as strings. Very large ones use hexadecimal.
* `--test` keeps the supplied start unchanged. A failed phase test leaves other possible routes open. The reader reports a hit only after replaying the ordinary steps. A fresh meeting is a stronger property than a hit.
* `--lift` takes a compatible reference and produces a **different** larger original with matching low digits. The reference need not have a known fate. The requested bits and at least eight ternary digits are preserved. Each extra trit increases the price parameter by one.

The Python reader is independent integer arithmetic. The formal results live in the Lean modules linked below.

## Building the return

An ordinary step T halves an even integer and sends an odd integer x to 3x + 1. A fresh meeting means that no earlier observation on the original prefix equals any observation in the companion prefix, including its final point.

Write n = 4096v + 3175. After 18 ordinary steps, w = 26244v + 20351. If 2ʳ divides w + 1, the next r odd operations are each followed by a halving. Call the result of those pairs y. Then

```text
2ʳ (y + 1) = 3ʳ (w + 1).
```

The original visits 2y at step 17 + 2r from an odd predecessor. Our partner will enter 2y from 4y. The initial construction preserves n ≡ 6193 modulo 6561 and any chosen exact run length e ≥ max(2,r). [Coordinates](../CollatzMarks/LongReturn/Coordinates.lean) constructs those starts.

### How much can we afford to reverse?

A backward odd operation replaces b by (2ᵃ b − 1)/3. For a ≥ 1 this is an odd predecessor whenever the division is exact. It costs a halvings on the way back. For every positive target prime to three and every k ≥ 0, [route](../CollatzMarks/LongReturn/Cover.lean) produces k backward odd moves with total halving count A satisfying

```text
2A ≤ 5k + 3.
```

Only the final predecessor can be a multiple of three. [Trial](../CollatzMarks/LongReturn/Table.lean) looks ahead up to ten moves. It can stop early after i moves when the cost so far is at most 5i/2 and the new endpoint is prime to three. At that point the remaining problem has strictly fewer moves and the same cost rule. [Short endings](../CollatzMarks/LongReturn/Ends.lean) allow the extra three only at the end. [Soundness](../CollatzMarks/LongReturn/Sound.lean) proves that each successful residue choice lifts to actual paths. No external table is trusted.

### Leave the higher digits free

Apply this to 4y with k = r + 16. The resulting sender z has the exact shift rule

```text
T^(k+A) (z + 2^A t) = 4y + 3^k t.
```

[Route](../CollatzMarks/LongReturn/Route.lean) retains the clock and proves 3ᵏ(z + 1) ≤ 2ᴬ(4y + 1). Varying v by multiples of 2ᵉ · 3⁸ now changes z with a pure power-of-two stride. That stride is invertible modulo every power of three.

For h = ⌊13r/5⌋ + 37 choose the higher digits so that 2ʰ(z + 1)/3ʰ is an integer congruent to 5 modulo 9. Subtract one to get x. The smaller checkpoint p = (4x − 1)/3 is 5 modulo 12. It takes three ordinary steps to x, another 2h to z, then k + A to 4y and one last halving to 2y. [Attachment](../CollatzMarks/LongReturn/Attach.lean) proves the divisibility and the path.

[Rate](../CollatzMarks/LongReturn/Rate.lean) and [size](../CollatzMarks/LongReturn/Size.lean) keep the strict comparison p < n with integer inequalities. To handle the tight case r = 3 the proof uses 80(w + 1) ≤ 513n. Ten base cases and a step of ten suffice for every r.

[Firstness](../CollatzMarks/LongReturn/First.lean) bounds a positive periodic value with period j by 4ʲ. We choose the initial progression far enough out to exceed that bound for both clocks. Equal remaining times after an earlier intersection would force the same immediate predecessor. Unequal times would force a short period at 2y. Both possibilities are excluded. [Connect](../CollatzMarks/LongReturn/Connect.lean) assembles the clocks.

## What can the earlier screens miss?

[Preserve](../CollatzMarks/LongReturn/Preserve.lean) retains any fixed number of low bits and trits of a compatible reference, using the price for r + d when retaining 8 + d trits. [Beyond](../CollatzMarks/LongReturn/Beyond.lean) chooses one extra trit and an arbitrarily long run to avoid the earlier tests, including the previous step-51 progression, through any fixed observation window. [Screen](../CollatzMarks/LongReturn/Screen.lean) removes the new certified lines from the least-failure search using a lower bound and divisibility test. It gives the remaining equivalence to ordinary Collatz.

[Line](../CollatzMarks/LongReturn/Line.lean) also proves that every positive orbit shares a future value with some member of each line, and with its smaller partner. This uses the workbench’s [progression theorem](../CollatzMarks/Progression.lean). The line contains no least failure. Proving all its partners reach 1 would nevertheless prove ordinary Collatz. That universal step is open.

## Same display, different histories

The smaller example starts at 3,175 and reaches 1 at step 198. The other starts with a 637-bit number and reaches 1 at step 5,202. Read the first 199 values modulo 1,679,616. The entire smaller trajectory fits inside that modulus, so the display gives its exact values. The larger trajectory gives the same display through step 198.

[Twins](../CollatzMarks/LongReturn/Twins.lean) proves no smaller positive start can meet 3,175 by step 32, even if the other clock runs without a limit. At step 31 the [larger example](../CollatzMarks/LongReturn/Demo.lean) has a fresh marked return. For any fixed finite window of bits and trits there are convergent pairs with that disagreement.

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/LongClient.lean
```

The construction grew from Room A’s inverse-word argument and Room B’s work on first meetings. Hearthline integrated and checked it for Chris Pang on 12 December 2026.
