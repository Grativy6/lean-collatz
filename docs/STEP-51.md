# The price of joining at step 51

Take the ordinary Collatz rule T. One **ordinary step** halves an even number or triples an odd number and adds one. Only the latter counts as an **odd move**.

A smaller companion gets its own clock. Ask how few odd moves it needs to meet the original for the first time at the original’s step 51. Require the two finite prefixes to have no match involving an earlier original observation. We call this a [fresh meeting](../CollatzMarks/Mirror/First.lean). A path that joined at step 9 and stayed with the original cannot count again.

## One example

```text
Original      271809883885237192208694825323623     51 ordinary steps
Partner       257468847472176626125625509281791    175 ordinary steps    73 odd
Checkpoint    228861197753045889889444897139369    180 ordinary steps    75 odd

Shared value   3431758560985116880874794012343935840
```

Five ordinary steps take the checkpoint to the partner. Two of the five are odd moves. The partner is 11 modulo 12 and the checkpoint is 5 modulo 12. **No smaller start can do it for 72 odd moves. No smaller checkpoint can do it for 74.** Each minimum is over all smaller starts of its specified kind, with no limit on halvings. The ordinary step counts displayed above belong to the witnesses.

[Lean example](../checks/MirrorClient.lean) · [Exact minima on two progressions](../CollatzMarks/Mirror/Attain.lean) · [Standalone Python reader](../scripts/meeting_cost.py)

## Which starts?

For v ≥ 0 put n = 4096v + 3175. At step 18 we are at w = 26244v + 20351. Suppose 2¹⁷ divides w + 1. The next 17 odd updates each have at least one halving available. Here step 51 is the seventeenth odd update after step 18. Step 52 halves its result. These are ordinary step numbers starting with n at time zero.

| Domain | Any smaller start | Smaller checkpoint |
| --- | ---: | ---: |
| All such v | ≥ 63 | ≥ 65 |
| Also n ≡ 1819 modulo 2187 | ≥ 73 | ≥ 75 |

These are [uniform lower bounds](../CollatzMarks/Mirror/Sharp.lean). Each row has an infinite subfamily where both are attained together. The second row includes the example above. For each z ≥ 0 add the following increments to the example multiplied by z.

| Value | Increment per unit of z |
| --- | --- |
| Original | 2²⁷ · 3⁵¹ |
| Partner | 2¹⁰³ · 27 |
| Checkpoint | 2¹⁰⁶ · 3 |
| Shared value | 2 · 3⁷⁶ |

[Witness](../CollatzMarks/Mirror/Witness.lean) checks the entire prefixes and costs by affine arithmetic. The first row’s witness family has originals divisible by three. The second has originals 6193 modulo 6561 and survives the older all-depth search through the six swap families. This narrower family is the one used by the new screen.

## Where the lower bound comes from

1. **The turn.** At rise r let y be the value just after its compulsory halving. Then 2ʳ(y + 1) = 3ʳ(w + 1). The meeting must occur at 2y. There is only one way into y because y is 2 modulo 3. At 2y a companion entering from the same odd predecessor has already met the original. A fresh one must have come from **4y**.
2. **A second path.** Take the piece of the companion accounting for its last r odd moves before 4y. Attach a path ending at 4 with the same parity pattern. It halves even values and sends odd a to 3a − 1. At an odd step the two constants cancel. The sum triples exactly. At a halving the sum halves exactly. [Shadow](../CollatzMarks/Mirror/Shadow.lean) and [Bridge](../CollatzMarks/Mirror/Bridge.lean) prove when both constructions are possible.
3. **Bound the correction.** After reaching 4 the second path stays at 2 and 1, so its earlier odd values are distinct and at least 3. For that set S, [Loss](../CollatzMarks/Mirror/Loss.lean) proves that the sixth power of the product of 3a/(3a − 1) over S is at most 2|S| + 1. [Product](../CollatzMarks/Mirror/Product.lean) relates the product to the actual path. No assumption about how other 3a − 1 trajectories behave is needed.
4. **Price the whole route.** For a fresh companion with k odd moves at rise r, [Rising](../CollatzMarks/Mirror/Rising.lean) proves k > r and the inequality below. [Charge](../CollatzMarks/Mirror/Charge.lean) gives a useful consequence. Whenever 2r + 1 ≤ 11ᵐ, we have **k + m ≥ 2r + 5**. This holds at every rise the run actually reaches.

```text
(32 · 2^(k−r) · 3^r)^6 ≤ (2r + 1) · (5 · 3^(k−r) · 2^r)^6
```

At r = 17 the inequality gives 38. Since 3 divides w + 1, we may also mirror 18 odd moves here. [Table](../CollatzMarks/Mirror/Table.lean) pads shorter paths with leading doublings and reduces the exclusion through 53 steps to 647 magnitudes. The shadow starting at 727 attains 54 steps. [Height](../CollatzMarks/Mirror/Height.lean) then raises the lower bounds to 56 and 58.

**Use the preserved digits.** The 25-odd suffix ending at 4y needs at least 72 ordinary steps. On the narrower domain the 32-odd suffix needs at least 92. [Residue](../CollatzMarks/Mirror/Residue.lean) prunes the reverse search using the target modulo twice a power of three. [Block](../CollatzMarks/Mirror/Block.lean) splits the larger computation into kernel-sized cases. [HeightTest](../CollatzMarks/Mirror/HeightTest.lean) bounds the earlier starting value. Combining these costs with the extra halving from a marked start gives the two sharp rows.

## How it helps the ordinary target

The odd quotient changes the cheapest sender of the third grouped observation. Counting one **or** two grouped moves gives exactly 6912v + 5359. That always exceeds n. [Plateau](../CollatzMarks/Mirror/Plateau.lean) proves it directly. The new test detects a different return.

[Screen](../CollatzMarks/Mirror/Screen.lean) recognizes the second witness progression by one remainder. If the lookup occurs later on a trajectory, it compares the recovered checkpoint against the **original** start. The witness gives a genuine smaller meeting, ruling out a least failing start prime to three.

For any chosen finite screen depth, window and lower bound, [Survive](../CollatzMarks/Mirror/Survive.lean) and [useful](../CollatzMarks/Mirror/Screen.lean) give a converging input above that bound with no saving in the earlier six-family search at any depth and no short signal in the window. The new screen detects it. Different choices can require different starts.

**Ordinary Collatz remains open.** [Remaining](../CollatzMarks/Mirror/Screen.lean) states what still has to be shown for the inputs that survive. These cost minima are for a fresh meeting at step 51. They do not give the minimum for a different step, a direct ancestor, or all smaller starts without a clock condition.

## Replay

```sh
python3 -B scripts/meeting_cost.py --budget 74
python3 -B scripts/meeting_cost.py --budget 74 --rule marked
python3 -B scripts/meeting_cost.py --family full --index 17 --json
python3 -B scripts/meeting_cost.py --rise 17
python3 -B scripts/meeting_cost.py --scan 271809883885237192208694825323623
python3 -B scripts/meeting_cost.py --check
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/MirrorClient.lean
```

The Python tool reconstructs the actual paths and independently checks both finite suffix boundaries. Minimality comes from Lean. A scan that misses reports the searched window and leaves other routes open.
