# Can a smaller visitor disappear?

**A route can disappear. The visit can survive on a different clock.** Start at 17. At tick twelve it reaches 1. The visitor starting at 5 reaches the same 1 at tick five, and again at tick twenty after five more laps. Both meetings allow at most three extra odd moves.

| Original route | Lift by k | First positive lift |
| --- | --- | ---: |
| Target at 12 | 17 + 165,888k | 165,905 |
| Visitor at 5 | 5 + 46,656k | 46,661 |
| Visitor at 20 | 5 + 196,608k | 196,613 |

At the next index the 20-tick visitor is too large. It still reaches the right place. The 5-tick visitor stays smaller at every index. [Lean checks all indices](../CollatzMarks/VisitRay/Seventeen.lean).

## Replacement above the verified floor

The [earlier period theorem](VISIT-RAYS.md) supplied a sufficient starting threshold depending on the full period. The [new theorem](../CollatzMarks/VisitRay/Floor.lean) works immediately above **4,478,976** for every target deadline through 610 and every allowance through 305 extra odd moves. More precisely, the target may have taken up to 305 odd moves. The visitor has its own clock.

Let e and a be the target's halving and odd counts at the deadline, and d the allowance. Compare a checkpoint n with every target

    n + 12 · 2^e · 3^d · k,    k ≥ 0.

The answer about the **existence** of a smaller checkpoint visitor is constant across these targets. If the base has a visitor, one route suffices for the entire progression. The proof allows a different route from the one originally observed.

### Why this holds

1. **Replace a path when it goes low.** A checkpoint trajectory avoids multiples of 3. For any such value y there is an exponent b between 0 and 7 with 2ᵇy ≡ 16 modulo 36. Then p = (2ᵇy − 1)/3 is a checkpoint reaching y in one odd move and b halvings. If 43y < n, this p is smaller than n. [The path induction](../CollatzMarks/VisitRay/Replacement.lean) never spends more odd moves than the original route.
2. **Bound the additive error.** Write R = 2ᵇ/3ʰ for the inverse multiplier of the chosen route. At high values the induction keeps R ≤ 45. A halving leaves the endpoint product Ry unchanged. An odd move increases it by R/3, at most 15. With H original odd moves and n ≥ 323H we can keep Ry ≤ n + 15H.
3. **Compare scales.** When the odd counts differ by at most 305, two unequal candidate multipliers differ by a factor of at least 480/479. [The proof](../CollatzMarks/VisitRay/Separation.lean) compares 305 powers of three with their two neighboring powers of two. It covers arbitrarily large halving counts.
4. **Use the margin.** At H ≤ 610 the additive error times 479 is at most 4,382,850. That is below the verified floor. [The comparison](../CollatzMarks/VisitRay/Permanent.lean) then rules out a replacement route that grows faster than its target. In the other direction, if the base has no visitor, applying the same induction to the target forces its own path to obey the bound. A route winning only on the tail would contradict that bound.

The constants are sufficient. No assertion of sharpness is needed. The [fourth-tick client](../checks/FourthClient.lean) applies the result to an actual fourth-tick gain at every index.

## Unresolved

[The unrestricted cover statement](../CollatzMarks/VisitRay/Cover.lean) lets each base above the checked floor have its own deadline. At zero extra odd cost, requiring a visitor by that deadline on every lift is equivalent to ordinary Collatz. One direction takes k = 0. In the other direction, if the target reaches 1, the route from 5 to 1 lifts to the entire progression. The existence of suitable deadlines for all bases is still open. So is persistence outside the proven margins.
