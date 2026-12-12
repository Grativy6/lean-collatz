# The meeting a clock can miss

Apply the ordinary Collatz rule to 7 and 44. The odd input triples and adds one. The even input halves. They meet immediately at 22.

| Ordinary step | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| From 7 | **7** | 22 | 11 | 34 | 17 | 52 | 26 | 13 | 40 | **20** |
| From 44 | **44** | 22 | **11** | 34 | 17 | 52 | 26 | 13 | 40 | **20** |

The bold numbers are the ones our grouped clock records. The recorder sees both at 20 at ordinary step nine. A reader who calls that the first meeting is eight steps late. The grouped observer from 7 has made one move. The one from 44 has made two. Both starts reach 1 by ordinary step 16.

Try the [Python reader](../scripts/grouped_clock.py) in the checkout. It needs only Python 3 and the adjacent readers.

```sh
python3 -B scripts/grouped_clock.py
python3 -B scripts/grouped_clock.py --odd 31
python3 -B scripts/grouped_clock.py --arrival 20
python3 -B scripts/grouped_clock.py --read 188025603 0 3
python3 -B scripts/grouped_clock.py --check
```

## One grouped move

Let T be the ordinary step. For J(n), write n + 1 = 2ᵉu with u odd. Put z = 3ᵉu. Set δ to zero if z is 1 modulo 4, and to one if it is 3 modulo 4.

$$J(n)=\frac{3^\delta z-1}{4},\qquad T^{2e+2+\delta}(n)=J(n).$$

The e odd updates and their halvings take the path to z − 1. If this is divisible by four, halve twice. Otherwise halve, triple and add one, then halve. The [step proof](../CollatzMarks/Cluster/Step.lean) also accounts for grouping across the 1, 4, 2 loop. Reaching 1 in ordinary time is equivalent to reaching 2 in grouped time.

[Clocks](../CollatzMarks/Cluster/Clocks.lean) proves that two positive ordinary trajectories meet if and only if their grouped trajectories meet, allowing separate counts on each path. At a shared value v = 2ᵃb with b odd, both are guaranteed to sample J(b) after another a + 2 + index(b) ordinary steps. It can happen earlier.

[Delay](../CollatzMarks/Cluster/Delay.lean) proves that **no fixed waiting period** detects every first meeting. Choose odd y, then start a second path at 2(3y + 1). They coincide after one step. The second path samples the first path's destination on its second grouped move. The first path records no intermediate value. Making y + 1 divisible by many twos delays that observation arbitrarily, even among pairs known to reach 1. This last existence claim uses [convergence somewhere in each progression](../CollatzMarks/Progression.lean).

## Reading backward

Given a destination w, remove r factors of three from 4w + 1. There are exactly **2r + 1** possible senders and exactly one at each ordinary duration from 2 through 2r + 2. For duration t + 2 the unique sender satisfies

$$n+1=2^{\lfloor t/2\rfloor}\frac{4w+1}{3^{\lceil t/2\rceil}}.$$

For w = 20 we have 4w + 1 = 81 = 3⁴. Read across in clock order.

| Steps | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Sender | 80 | 26 | 53 | 17 | 35 | 11 | 23 | **7** | 15 |

When there is a choice, the **second-longest clock** always gives the smallest sender. Among odd durations, going two ticks longer multiplies n + 1 by 2/3. The last odd duration beats the last even one by a factor of two in n + 1. [Inverse and count](../CollatzMarks/Cluster/Inverse.lean) · [Minimum proof](../CollatzMarks/Cluster/Minimum.lean)

Call that minimum L(w) and write P(n) = L(J(n)). Then P(n) ≤ n, J(P(n)) = J(n), and P(P(n)) = P(n). Store only representatives x with P(x) = x. One move on that system is x ↦ P(J(x)). Iterating it from P(n) gives the representative of every grouped reading from n. Proving all positive representatives reach 1 would prove ordinary Collatz, and conversely. **The universal convergence step is open.** P can move backward to a different path, so this compression alone gives no strict descent.

## Which return is useful?

The least-failure search in this project needs a smaller number prime to three. The smallest sender might be divisible by three. [Unit](../CollatzMarks/Cluster/Unit.lean) selects the cheapest eligible sender, called best(w), whenever one exists. A singleton can have no eligible sender. The reader returns null in that case. The Lean function returns the singleton, and its unit guarantee requires an eligible source.

At the single-even exit q, J(n) = 27q + 20. The old [origin decoder](../CollatzMarks/Origin.lean) gives exactly the cheapest eligible sender of this destination whenever it reports a source. If we hit a later w for which best(w) is smaller than the original n, we can rule out n as the least failing unit. A successful comparison can happen before the trajectory itself ever drops below n.

[Early](../CollatzMarks/Cluster/Early.lean) proves this on q = 1024a + 103 with excess 8. The fifth grouped reading is 729a + 74 at ordinary time 36. Its smallest sender, 432a + 43, gets there in seven steps. The original is still at or above its starting number throughout those 36 steps.

## The two rooms

* Room A counted smaller parents reaching 2n + 1 and parents reached after a first swap. The [combined ternary test](../CollatzMarks/Shift/Coverage.lean) keeps 2,264 of 6,561 original residues, down from 2,330. The [price comparison](../CollatzMarks/Shift/Filtering.lean) preserves the two clocks and their individual hypotheses.
* Room B found two different histories with nine swaps, 116 ordinary steps and identical counters, reaching w = 8,951,392,769,757,825,823,965 in the base example. The [old screen](../CollatzMarks/Returns/Screening.lean) keeps both through depth 23, just one through 26, then neither. The [clock proof](../CollatzMarks/Returns/FiveClocks.lean) locates their first ordinary meeting at step 134 and first shared grouped observation at step 137, on moves 31 and 30.
* [The combined cases](../CollatzMarks/Cluster/Cases.lean) hold on the whole lifted family. The larger original first dips at 39, the smaller at 44. Both pass Room A's test at depth 23. The new [comparison](../CollatzMarks/Cluster/Companion.lean) discharges the lower one without needing those 44 steps. The lower one remains available as a witness against the other. Rejecting a candidate for first failure never invalidates its mathematics.

## How far back?

[Receiver](../CollatzMarks/Cluster/Receiver.lean) finds the least offer in six families of backward swap histories. The destination and orientation determine which side to trace. The depth limits how many swaps may be undone. At depth zero the endpoint itself already offers a witness. A longer search cannot raise the minimum.

At destination 188,025,603 on side zero, depths 0, 1, 2 and 3 give 594,253,759, 352,150,375, 231,607,039 and 137,248,615. These are search prices. No claim of least failure attaches to those numbers. The [standalone Lean client](../checks/Grouped.lean) checks them.

If the original n really were the least failure prime to three, it would have to equal this minimum for **every** search depth at least the length of its history. Otherwise the search gives a smaller witness sharing the same tail. J(n) then recovers q. This conditional recovery needs neither the elapsed time nor the intermediate counters.

[Descent](../CollatzMarks/Cluster/Descent.lean) leaves one open inequality. For every retained q, some k must satisfy best(Jᵏ(27q + 20)) < start(q). [Terminal](../CollatzMarks/Cluster/Terminal.lean) gives a second formulation at the end of the six return families. Each is proved equivalent to the [pinned ordinary target](../checks/AgainstUpstream.lean), with negative checks against using the equivalences as proofs of convergence.

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/Grouped.lean
python3 -B scripts/grouped_clock.py --check
```

This chapter integrates work by Chris Pang and Hearthline’s three rooms on 11 December 2026. The library is independent of the optional PEACHES client.
