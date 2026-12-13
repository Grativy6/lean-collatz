# What can arrive during the second climb?

A visitor is a positive start p below the original n. It may take as many ordinary steps as it likes. To qualify at an observation it must reach the same integer while using at most d more odd moves than n has used at that observation. Halvings are free in this comparison. This is a test for a possible descent by meeting an earlier start. It leaves convergence open.

## The question that changed

Take **4,385,592,295** and count ordinary Collatz moves. It reaches **33,303,091,498** at step 10. A smaller start, **4,326,563,839**, gets there at step 41. Their odd counts are 5 and 17. At allowance 12, step 9 was too early for every smaller visitor.

| Start | Last twelve trits | Modulo 64 | By the first turn | Through the second climb |
| ---: | ---: | ---: | --- | --- |
| 4,402,598,407 | 141,163 | 7 | No | No |
| 4,385,592,295 | 141,163 | 39 | No | Yes |

[Check both inputs and clocks](../checks/SecondClient.lean).

## Where to start the clocks

Write n + 1 = 2^r u with u odd and r ≥ 2. A shortcut halves an even input, or sends an odd input x to (3x+1)/2. The first r shortcuts reach 3^r u − 1 at ordinary time 2r. This page assumes an exit of 2 modulo 4. The next halving gives the odd integer x = (3^r u − 1)/2. Write x + 1 = 2^s v with v odd.

The [previous window](TWELFTH.md) ended at ordinary step 2r + 3, after the first odd shortcut from x. The longer window follows all s odd shortcuts from x, through time 2r + 1 + 2s. Both compare the visitor to n, even when x is very large. At s = 1 the windows coincide.

## The three possible approaches at d ≤ 13

A contact advances with both paths without changing their difference in odd moves. A genuinely new contact at an odd operation must use the other incoming edge. If that operation is the i-th of the second climb and its following halving gives Y, the visitor must have passed through 4Y. [Window reduction](../CollatzMarks/Second/Window.lean).

Split off the last i odd moves on the visiting path into 4Y. The [mirror calculation](../CollatzMarks/Second/Offset.lean) uses the rule 3x − 1 on odd inputs. It leaves a strictly positive remainder B. Removing the high digits from the preceding r odd moves then gives an [ordinary path](../CollatzMarks/Second/Positive.lean) from a positive w to B. The two paths can be [lifted back](../CollatzMarks/Second/Factor.lean) to prove a meeting.

Let b and c count the extra halvings on those two sections. Their price satisfies 2^d · 2^(b+c+1) < 3^d. The [finite classification](../CollatzMarks/Second/Shapes.lean) and [incoming queries](../CollatzMarks/Second/Queries.lean) leave only the following possibilities at d ≤ 13. All have i = 2 and require s ≥ 2.

| First length r | b | c | w | Visitor must reach | Minimum allowance to try it |
| ---: | ---: | ---: | ---: | --- | ---: |
| 2 | 3 | 2 | 1 | 64(n+1)+1 | 11 |
| 2 | 3 | 3 | 3 | 128(n+1)+3 | 12 |
| 3 | 3 | 3 | 1 | 128(n+1)+1 | 12 |

The visitor still needs an actual prefix to that target. For a fixed p the three tests, together with the first window, are exact. For existence, the [affine receipts](../CollatzMarks/Second/Receipts.lean) cover all possible prefixes in this price range. The second row of the table adds a path on a class already covered by the first.

## What changes at twelve?

For n ≥ 6^12 exactly fourteen ternary labels can change a no into a yes. The [formula](../CollatzMarks/Second/Bits.lean) and [proof](../CollatzMarks/Second/Gains.lean) give the complete rule.

* When n ≡ 27 modulo 32, the label modulo 531,441 must belong to the thirteen-element list `gains`. The visitor enters at ordinary step 8.
* When n ≡ 39 modulo 64, the label must be 141,163. The visitor enters at step 10.
* A tempting additional class, 211,745 in the first case, already had a visitor. Its new route contributes no new yes.

The previous exceptional label 506,529 still depends on the third low bit. The [exact uniform modulus](../CollatzMarks/Second/Modulus.lean) is 64 · 531,441 = 34,012,224. The [general theorem](../CollatzMarks/Second/General.lean) gives sufficient readings modulo 2^(3d+4) and 3^d at n ≥ 6^d, for every allowance d.

## What this cannot settle

When d ≤ r+1 there is no new visitor inside the second climb. For any fixed r,s ≥ 2, the allowance 6(r+s) buys a side entrance for arbitrarily large starts in every positive orbit component. In each of those components there are also arbitrarily large misses at the same allowance and lengths. [Construction and converse](../CollatzMarks/Second/Together.lean). Even choosing any finite allowance from the two lengths leaves a missed subfamily on which convergence is equivalent to the unrestricted conjecture.

Take n = 7. Here r = 3, s = 1. No smaller path meets it through step 9. One more halving lands on 10, already reached by 3 and 6. The [next-halving result](../CollatzMarks/Second/Together.lean) covers r = 2 or 3 when the second exit is divisible by four. The next problem is to follow paths beyond both climbs. [What changes when the allowance grows with n?](STEP-95.md)

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/SecondClient.lean
```
