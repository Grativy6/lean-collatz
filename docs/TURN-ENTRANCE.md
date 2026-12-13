# When does a smaller partner first get in?

The search starts at a positive integer n. The ordinary map halves an even integer and sends an odd one to 3n + 1. We ask whether its path meets one from any positive p < n.

## A meeting on move three

| Start | Ordinary moves to the meeting | Odd moves | Shared value |
| ---: | ---: | ---: | ---: |
| 5,805,109,179 | 3 | 2 | 26,122,991,308 |
| 4,295,230,911 | 31 | 13 | 26,122,991,308 |

The smaller start spends **eleven more odd moves** than the original. Both clocks count ordinary moves. Halvings are free in the comparison. [Check the example](../checks/EntranceClient.lean).

Write n + 1 = 2^r u with u odd and r ≥ 2. Each of the first r odd moves is followed by one halving, reaching y = 3^r u − 1 after 2r ordinary moves. This page concerns y ≡ 2 modulo 4. After another halving the next input is odd. At time 2r + 2 the path from n meets the one from 2n + 1 at its time 2r + 3.

The **full question** allows any observation of n through time 2r + 3. The **short question** sees only times 0 and 1 of n and 2n + 1. In both questions the same original threshold p < n applies. At a proposed contact the partner may have used at most d more odd moves than the target at that contact. Its elapsed time is unrestricted.

## Two different limits

| What must the short question preserve? | Guaranteed through | First failure |
| --- | ---: | ---: |
| The answer for each specified smaller p | d = 8 | 9 |
| Whether any smaller positive p works, n ≥ 7 | d = 10 | 11 |

At n = 220,203 and d = 9, p = 183,295 reaches 990,916 after 26 steps. The original needs three. The short question misses that partner. Another start, 154,655, reaches 440,407 = 2n + 1 in 14 steps. [The concrete failure](../CollatzMarks/Mixed/Ninth.lean) and [the general replacement proof](../CollatzMarks/Mixed/Substitute.lean) explain why the existential answer lasts longer.

At eleven, the five lines below each supply a smaller visitor at time three. Write n = 177,147q + a and p = 131,072q + b. Whenever n ≡ 3 modulo 4 the contact holds at ordinary times 3 and 31. Thus none of these five trit classes can house the least positive failure. On a turn as above with n ≥ 6^11, no smaller visitor qualifies at ten and both short targets fail even at eleven. The first possible time at eleven is three.

| a | b |
| ---: | ---: |
| 1,989 | 1,471 |
| 88,227 | 65,279 |
| 157,771 | 116,735 |
| 158,463 | 117,247 |
| 160,020 | 118,399 |

[Five checked families](../CollatzMarks/Mixed/Five.lean) · [Price of the side entrance](../CollatzMarks/Mixed/EntryPrice.lean). These five consequences hold separately from the [earlier 19-bit count](QUARTER-RETURN.md). No subtraction from that count is justified here.

## Why a finite reading can work

If two paths already meet, advancing both by the same number of steps preserves the odd-count difference. To arrive somewhere new at a later odd update, a smaller visitor must enter through the unused even predecessor. The [mirror bound](../CollatzMarks/ExitBudget/Toll.lean) charges that entrance. At a fixed allowance this rules out fresh entrances sufficiently far up either rise. [Two prefixes](../CollatzMarks/Mixed/TwoPrefixes.lean) keeps the partner fixed.

[Rearrange the free halvings](../CollatzMarks/Mixed/Slope.lean). With a fixed count of odd moves, moving those halvings to the front gives an upper bound on the endpoint. When n ≥ 6^d this forces any smaller visitor to win the strict slope comparison. The [finite reverse test](../CollatzMarks/Mixed/Meter.lean) then sees every qualifying visitor, including those allowed arbitrarily many halvings.

For every d, once r ≥ 2d + 1 as well as r ≥ 2, the last d base-three digits of n suffice for existence. This is a sufficient rise threshold. For d ≤ 11 the [two-step calculation](../CollatzMarks/Mixed/LastTrit.lean) already works at every r ≥ 2. [General result](../CollatzMarks/Mixed/Reading.lean).

At d = 11, even fixing the rise length and moving the size threshold arbitrarily high, an integer remainder modulo M determines this answer for every eligible input **if and only if 177,147 divides M**. The [modulus theorem](../CollatzMarks/Mixed/Modulus.lean) concerns residues. A sender given the answer could simply send a yes/no bit.

## Every 54 exponents

Fix a positive odd u and vary r. Every block of 54 consecutive exponents beginning at m ≥ 2 contains a turn of the required kind with a qualifying smaller partner at d = 4. One can choose clocks at most 2r + 2 and 2r + 12. This allows any smaller positive partner, unlike the [power-of-two calculation](WINDOW-TRADE.md).

For every d from 4 through 10 this guarantee is sharp for the full question. Core 5 misses on 84 through 136 inclusive. Below 4, no finite width suffices. [Constructive routes](../CollatzMarks/Mixed/FiftyFour.lean) · [Sharpness](../CollatzMarks/Mixed/Frequent.lean).

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/EntranceClient.lean
```

## Unresolved

These results do not give descent for every start. Even unlimited odd moves cannot force a visitor if the original window is too short. At n = 7 no smaller positive path meets it through time 9. At time 10 it reaches 10, the first step from 3. [The checked boundary](../CollatzMarks/Mixed/Beyond.lean) gives a reason to continue past the joint.
