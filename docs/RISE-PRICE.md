# The cost of a fresh meeting on a rise

Two originals can have the same last 64 bits and start with exactly 17 rising pairs of steps. A smaller companion can first meet one at step 33 for **48** odd operations. The other costs **52**. Both minima refer to the actual numbers printed by the first two commands below. [Lean client](../checks/RiseClient.lean)

```sh
python3 -B scripts/rise_price.py
python3 -B scripts/rise_price.py --threes 1
python3 -B scripts/rise_price.py --marked
python3 -B scripts/rise_price.py --rise 18 --marked
python3 -B scripts/rise_price.py --bits 352 --reference 131071
python3 -B scripts/rise_price.py --check
```

The [reader](../scripts/rise_price.py) **constructs a new original** with the requested low bits. The reference is a template. Each reported pair is walked using the ordinary positive rule. A seed cap limits the search. If the next interval cannot be exhausted and no witness was found, the reader returns an open result.

## What is minimized?

Start the clock at w. For r ≥ 1, require 2ʳ to divide w + 1. This guarantees r consecutive pairs consisting of an odd operation and a halving. Call the value after the pairs y. The meeting of interest is at **2y**, ordinary time **2r − 1**, just before the last halving. No earlier value of the original may occur anywhere on the companion prefix, including its endpoint.

Count only odd operations on the companion, which starts strictly below w and has its own clock. The original may vary over the whole specified class. A marked companion must start at 5 modulo 12. The unrestricted companion has no residue condition. Either minimum can be realized by a partner prime to three.

| Rise r | Extra requirement | Time on w | Any smaller partner | Marked partner |
|---:|---|---:|---:|---:|
| 17 | None | 33 | 48 | 50 |
| 17 | 3 divides w + 1 | 33 | 52 | 53 |
| 18 | None | 35 | 53 | 54 |

[Proof of the numbers](../CollatzMarks/Mirror/Prices.lean). The earlier [step-51 question](STEP-51.md) starts 18 steps before the rise and compares partners to the smaller original at that earlier time. Its separate prices still apply.

## One clock for both questions

For the auxiliary rule, halve an even a and send an odd a to 3a − 1. Let H(r) be the fewest halvings in any path to 4 with exactly r odd operations. For a fee F of 1 (any) or 2 (marked), the minimum is r + s for the **least positive s** satisfying

```text
F · 2^s · 4 · 2^H(r) < 3^s · 2^r.
```

1. **Necessity.** The partner must enter 2y from 4y, since the odd predecessor is already on the original. Mirror its last r odd operations up to 4y. The opposite signs of the two constant terms cancel. If the suffix starts at x, its mirror starts at a and uses h halvings, then x + a = 4 · 2ʰ · (w + 1)/2ʳ. The [height comparison](../CollatzMarks/Mirror/Required.lean) keeps the offsets and gives the strict inequality. A checkpoint pays an extra initial halving.
2. **Sufficiency.** Given a qualifying path, write w + 1 = 2ʳu. Choose u so x + 1 admits a prefix of single cuts. The marked case prepends one two-cut. A large enough u rules out a repeated endpoint within the two finite clocks. [Construction and fixed-input test](../CollatzMarks/Mirror/Realize.lean). On a supplied w the arithmetic equalities and phase in `fixed` suffice to exclude a [least failing unit](../CollatzMarks/Mirror/Transfer.lean) even without that size condition.
3. **Computation.** [The clock exists for every positive r](../CollatzMarks/Mirror/Decision.lean). At h halvings the [product bound](../CollatzMarks/Mirror/Product.lean) implies (3ʳa)⁶ ≤ (2r + 1)(4 · 2ʰ)⁶. It suffices to test finitely many seeds. The Lean exclusion test [pads shorter histories](../CollatzMarks/Mirror/Table.lean) with leading doublings. At r = 17, 240 seeds exclude all h ≤ 32. Seed 273 attains 33. At r = 18, 647 seeds exclude all h ≤ 35. Seed 727 attains 36.
4. **The checkpoint surcharge.** Each extra odd operation buys a factor 3/2 in the comparison. One such factor is less than two, while its square is greater than two. The [two minima differ by one or two](../CollatzMarks/Mirror/Premium.lean) at every positive rise. Each optimization can choose its own original.

## Retaining factors of three

Write K(r) for either minimum, with the partner rule held fixed. If 3ᵈ must also divide w + 1, the new minimum at the **same** original time 2r − 1 is

```text
K(r + d) − d.
```

[Transfer](../CollatzMarks/Mirror/Transfer.lean) proves the identity whenever either inequality holds.

```text
(2(r+d)+1) · 2^(6r) ≤ 3^(6r)
2^112 · 2^r ≤ 3^r
```

The first covers d = 1 for every positive r. The second covers every d once r ≥ 192. These are sufficient bounds. The digit condition means **at least** d factors. For instance, the second row above follows from the third by subtracting one from each price.

## What survives at arbitrarily large sizes?

[Band counting](../CollatzMarks/Mirror/Bands.lean) reflects the finite subtract-one path into the positive parity calculation. Odd states of size at least 8192ⁱ remain above 1 after 13i shortcuts. Until then the shifted states on that one path cannot coincide. Low odd counts land in a short interval, while high counts are scarce in the binary residues. [The sum over height bands](../CollatzMarks/Sparse.lean) and the product bound give a [uniform estimate](../CollatzMarks/Mirror/Uniform.lean) independent of both clocks.

This has two consequences.

* **Across rises.** For every fixed m, eventually every cheaper start making this fresh meeting pays more than 2r + m odd moves. A price at most 2r + m would give an odd seed a ≥ 3 with 2ᵐa < 2¹¹² · 3ᵐ. Each such seed visits 4 at most once, hence determines at most one r. The [finite exception count](../CollatzMarks/Mirror/Margin.lean) bounds how many rises could be exceptions. It gives no numerical bound on their last position.
* **At a fixed rise.** For r ≥ 192 any finite binary reading compatible with the rise occurs on originals with arbitrarily high **finite** minima. The same reading also occurs on originals achieving the least price. Both assertions still hold if the originals have to meet the orbit of any prescribed positive integer. At r = 17 the [two explicitly priced classes](../CollatzMarks/Mirror/Density.lean) already give different minimum costs with arbitrarily many matching low bits.

## Unresolved

Each constructed original has a smaller companion and is excluded as a least failing unit. The argument does not supply one for every given original. Other meeting times and the unrestricted Collatz conjecture remain open.
