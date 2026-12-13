# A guaranteed meeting with no fixed deadline

Let T be the ordinary Collatz step. Write **Meet(n,p)** when some iterate of n equals some iterate of p. The clocks may differ.

Take any natural q and put

```text
n = 32,768q + 26,367
x = 59,049q + 47,516
p = 27,648q + 22,247
```

**For every q, n meets a smaller positive start.** The construction chooses either ⌊x/2⌋ or p. **For any fixed pair of deadlines**, some q has no meeting with *any* smaller positive start within those deadlines. Such q occur above every floor, even if the eventual orbit component is prescribed in advance. [Receiving client](../checks/MixedClient.lean)

## The choice

Direct iteration gives T²⁵(n) = x and T¹⁸(p) = 3x + 2. Also x < 2n and 0 < p < n. Write x + 1 = 2ʳu with u odd.

| 3ʳu modulo 4 | Selected smaller start | Ordinary clock from n | Ordinary clock from the selected start |
| ---: | --- | ---: | ---: |
| 1 | ⌊x/2⌋ | 2r + 26 | 2r |
| 3 | p | 2r + 27 | 2r + 19 |

These are certified times. Earlier meetings may exist. [Explicit proof](../CollatzMarks/Mixed/Clocks.lean) · [Both choices at every run length](../CollatzMarks/Mixed/Choices.lean)

For the first row the end of the rise is divisible by four. For the second row the two paths from 2x and 2x+1 meet. Their first steps include x and 3x+2 respectively. [The general switch](../CollatzMarks/Mixed/Switch.lean) needs no deadline.

## Why the clocks cannot be bounded uniformly

The [earlier band test](../CollatzMarks/AfterTurn/Prefix.lean) places a smaller path's intermediate value y in a band

```text
3^e · b ≤ y ≤ 3^e · (b+1) − 1.
```

Here b = 47,516. The old sufficient condition really fails. A path from 22,247 reaches 142,550, the final integer of the e = 1 band. The sharp comparison observes that equality at the upper endpoint would require every shortcut in the compared suffix to be odd. This forces e = 0. [Strict inequality](../CollatzMarks/Mixed/Sharp.lean)

[The finite check](../CollatzMarks/Mixed/Bands.lean) follows each small start below 26,367 until it falls below itself, reusing the smaller cases by induction. The boundary start is checked separately. Only the spurious endpoint just identified needs to be allowed. [Kernel computation](../CollatzMarks/Mixed/Checked.lean)

Choose q with many factors of three and with x+1 divisible by a large power of two. The [delay proof](../CollatzMarks/Mixed/Delay.lean) excludes all smaller arrivals within the chosen window. It even allows the other path any number of halvings when its extra odd moves are capped.

## Combining the two digit tests

The [previous grid](PAIR-ARRIVAL.md) retained at most 4,600 × 1,110 = 5,106,000 labels per 1,146,617,856 for the beginning of a first failed adjacent pair. Sometimes a binary label and a ternary label each pass alone while their combination admits a smaller partner.

| Step in the generator | Additional exclusions | Remaining upper bound |
| --- | ---: | ---: |
| Independent filters | — | 5,106,000 |
| Direct mixed meetings | 4,925 | 5,101,075 |
| Two possible routes | 2,544 | 5,098,531 |
| [Original relay words](RELAY.md) | 14,487 | 5,084,044 |
| [The new J move](WHICH-DIGIT.md) | 1,117 | **5,082,927** |

[The generator](../scripts/mixed_hints.py) supplies candidate rules. The first k on the combined label is checked by congruences. The smaller p and the two shortcut profiles are checked directly. Slopes then lift the result to every high part, using either an equality or the switch. [Lifting](../CollatzMarks/Mixed/Lift.lean) · [Row accounting](../CollatzMarks/Mixed/Rows.lean) · [Generated data](../CollatzMarks/Mixed/Sample.lean)

The counts refer to addresses, not to actual failures. In [MixedCensus](../checks/MixedCensus.lean), `limit` bounds the size of the proposed list. `all_checks` validates every row, and `enough` proves the reduction of the full problem. A cardinality bound by itself would not show that the list covers all possible first failures.

## Replay

After the project build, use the small client first. The numerical census is separate. Its Lean run used about 21 GiB peak resident memory.

```sh
python3 -B scripts/mixed_hints.py --check
lake env lean -DwarningAsError=true checks/MixedClient.lean
lake env lean -DwarningAsError=true checks/MixedCensus.lean
```

The full conjecture remains open. This progression excludes a least failure even where every fixed pair of clocks misses some real meetings.
