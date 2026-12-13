# Only one reading needs the extra bit

[The earlier calculation](TURN-ENTRANCE.md) allowed eleven extra odd moves. Now give a smaller partner twelve. Throughout this page n = 2^r u − 1, with u positive and odd, r ≥ 2, and 3^r u ≡ 3 modulo 4. The size threshold for the exact reader is n ≥ 6^12 = 2,176,782,336.

The question is whether some positive p < n can meet the original through its ordinary step 2r + 3. The partner has its own clock. At a meeting the number of odd operations on the partner may exceed the number on the original by at most twelve. Halvings are unlimited.

| Original | r | n modulo 531,441 | n modulo 8 | Visitor? |
| ---: | ---: | ---: | ---: | --- |
| 2,182,603,275 | 2 | 506,529 | 3 | No through step 7 |
| 2,180,477,511 | 3 | 506,529 | 7 | Yes at step 5 |

These starts agree on all twelve ternary digits. They also both end in 11 in binary. The digit immediately before those two ones changes the answer. The [receiving file](../checks/DepthClient.lean) checks the example and the visitor's identity.

## What is forced

For any two eligible starts with the same twelve trits, one with r = 2 and the other with r ≥ 3, the latter keeps every yes from the former. **The answers differ exactly at 506,529.** At that address only the longer rise admits a visitor. The [comparison theorem](../CollatzMarks/Mixed/OnlySplit.lean) holds for all lifts. For equal rise categories [the two readings agree](../CollatzMarks/Mixed/Twelfth.lean).

Write n = 4,251,528q + 3,695,175. Then p = 4,194,304q + 3,645,439 is positive and smaller. Its 36th step equals the fifth step from n. Their odd counts are 15 and 3. This [positive witness](../CollatzMarks/Mixed/Fifth.lean) even works below the reader floor and excludes the entire progression from being a least failure.

On the longer side above the floor, through step four there is no qualifying visitor. On step five the [necessity proof](../CollatzMarks/Mixed/Necessity.lean) forces this p and this time. Later contacts can have different partners. Both example paths to their common value 14,718,223,204 are ordinary Collatz iterations.

## Why only this address?

At the third odd operation a new arrival must use the other incoming edge. At this allowance the earlier [mirror price](../CollatzMarks/Mirror/Extract.lean) leaves an auxiliary path to 4 with exactly three odd moves and eight halvings. Its sole admissible seed is 39. This forces 128n + 90 to be divisible by 531,441. The only possible residue is 506,529.

[The exact modulus theorem](../CollatzMarks/Mixed/MixedModulus.lean) shows that a single integer remainder decides the question on the whole domain above any higher cutoff exactly when the modulus is divisible by 4,251,528 = 8 × 3^12. A reader can instead carry the twelve trits and request the third binary digit only for that one address.

The [general compression](../CollatzMarks/Mixed/Clipped.lean) handles every nonnegative surplus d for n ≥ 6^d. It clips the two initial runs separately to 2d + 1 odd operations or their actual length, whichever is smaller. For twelve the sharper mirror bound reduces that cap to three. The [pruned search](../CollatzMarks/Mixed/Pruned.lean) proves that skipping impossible branches preserves the answer.

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/DepthClient.lean
```

## Unresolved

A no leaves all contacts beyond the stated original window open. The exclusion above is a residue class for a least failure. It does not by itself give a new bound on the earlier 19-bit grid or prove the unrestricted conjecture.
