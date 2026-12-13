# Why the sixth tick needs an exception

A checkpoint is a positive integer leaving remainder 5 modulo 12. A visitor starts at a smaller checkpoint. We ask if they can meet by target tick i when the visitor may use at most d more odd moves than the target. A halving and an odd update each take one ordinary tick. The visitor has its own clock.

## The first exception

Try **5 and 389**. They agree modulo 384. At 5 there is no smaller checkpoint. At 389 the smaller checkpoint 293 works even at zero allowance.

| Path | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Target | 389 | 1168 | 584 | 292 | 146 | 73 | **220** |
| Visitor | 293 | 880 | 440 | **220** | | | |

This comes from the loop. Starting at 5, both tick 3 and tick 6 read 4. Lift the target to 5 + 192k and the visitor to 5 + 144k. Both readings become 4 + 108k. The visitor is smaller exactly when k is positive. Choosing k equal to **any** proposed positive modulus gives a yes at a target indistinguishable from the no at 5. This works at every later deadline and every nonnegative allowance.

[The exact result](../CollatzMarks/VisitRay/Exception.lean) is stronger than the example. At six ticks with no extra odd moves, on checkpoints **above** 5 the remainder modulo m answers every question exactly when 128 divides m. Include 5 and no positive modulus works.

## Six steps, zero extra odd moves

| Target deadline | Checkpoints with a visitor |
| --- | --- |
| 0 to 3 | None |
| 4 or 5 | Exactly those congruent to 77 modulo 96 |
| 6 | Exclude 5 itself. Accept residues 5, 29, 53, 77, 101, 173, 197, 221, 269, 293 and 365 modulo 384. |

The residue modulo 384 is determined by the residue modulo 128 together with the known checkpoint condition. At 53 and 245 the low six bits agree and the seventh bit differs. Only 53 gets a visitor by tick six.

[Lean checks the finite table](../CollatzMarks/VisitRay/Six.lean) for one period beyond an explicit threshold. The [inverse reader](../CollatzMarks/VisitRay/Read.lean) peels off a halving or a last odd update. The existing [clock inequality](../CollatzMarks/ReverseDepth.lean) bounds the visitor time even though the question gives no deadline for the visitor. A [separate client](../checks/SixTicks.lean) checks the two examples.

## What holds at every fixed deadline and allowance?

Fix a positive base n. Its i-step path uses a odd moves and e halvings. Record any checkpoint p arriving at the same value at time j with h ≤ a+d odd moves and b halvings. Allow p to be large at the base. Write

    M = 12 · 2^e · 3^d
    V = 12 · 2^b · 3^(a+d-h)

[Transport](../CollatzMarks/VisitRay/Ordinary.lean) and its [converse](../CollatzMarks/VisitRay/Family.lean) give an exact test on n + Mk. Every possible visitor there comes from a base route, and p + Vk is smaller precisely when p + Vk < n + Mk. Each route therefore works on an initial segment, a final segment, all indices or none. Take their union. [Two misses bracket only misses](../CollatzMarks/VisitRay/Interval.lean).

Does some very long route keep changing the answer? [The scale comparison](../CollatzMarks/VisitRay/Scale.lean) bounds the intercepts by Mp < V(n + 2^e) and Vn < M(p + 2^b). These bounds and the common factors in the strides give [one cutoff](../CollatzMarks/VisitRay/Tail.lean) for all routes. Once 12k ≥ max(2^e, 3^d + 1), a route works exactly when V < M, or V = M and p < n.

For a single uniform [period](../CollatzMarks/VisitRay/Period.lean), let P = 12 · 2^i · 3^d and B = ⌈max(2^i, 3^d + 1)/12⌉. Then at n > PB the answer is unchanged by adding P. These sufficient bounds need no claim of minimality.

The visitor test can exclude a least failing checkpoint. The theorem gives no fixed deadline at which every checkpoint acquires a visitor. It leaves the unrestricted Collatz conjecture open.
