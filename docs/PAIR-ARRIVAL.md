# When two paths meet at 40

The two original starts are 2k and 2k+1. A visitor starts at a **positive integer below k**. Count ordinary Collatz steps. At original time i a visit qualifies when its path has used at most d more odd updates than the original has used at i. It may take as many halvings as needed.

## The example

Take k = 7. The paths from 14 and 15 first meet at 40 on step 9. Their next three terms are 20, 10 and 5. With d = 0, there is no qualifying visitor through step 10. At step 11 the entire list is **3 → 10** and **6 → 3 → 10**. Both visitors use one odd update. Step 12 admits 5 itself, a marked visitor (5 modulo 12) at incoming time zero.

The same calculation works for every natural q. Take k = 2,048q + 7 and m = 1,296q + 5. [The pair](../CollatzMarks/PairArrival/Senders.lean) first meets at 8m on step 9. On step 11 the two visitors at d = 0 are 864q + 3 and twice that number. On step 12 both paths first fall below k, reaching m.

## What one extra odd move buys

| Extra moves | q modulo 3 | First visitor to 2k’s path | First visitor to (2k+1)’s path | First marked visitor on either path |
| ---: | --- | ---: | ---: | ---: |
| 0 | Any | 11 | 11 | 12 |
| 1 | 0 or 1 | 11 | 11 | 12 |
| 1 | 2 | 0 | 9 | 12 |

When q = 2, k = 4,103. The visitor 2,735 reaches 8,206 immediately by spending one odd move. It can reach the other path at their joint, 20,776. That visitor is 3 modulo 4, so it cannot be 5 modulo 12.

[The uniqueness argument](../CollatzMarks/PairArrival/Exception.lean) compares the two paths at the top of a run of odd shortcuts. The extra allowance can buy just one extra incoming shortcut there. [The resulting classification](../CollatzMarks/PairArrival/Change.lean) proves both columns including the unchanged marked time.

For any d, [the original 11 and 12 deadlines](../CollatzMarks/PairArrival/Word.lean) hold whenever k mod 3^d is zero or one. This is a sufficient condition. For every d there are such examples above any chosen floor in the orbit component of any positive start.

## How far a fixed filter can take us

If k were the least failure, 2k and 2k+1 would form the first failed adjacent pair. Keep the [previous widths](EXTRA-TIME.md) on k.

* [Binary](../CollatzMarks/PairArrival/Binary.lean). At the last shortcut determined by 18 low bits, a reverse route removes 475 labels. The intercept and slope comparison proves the visitor stays smaller for every high part.
* [Ternary](../CollatzMarks/PairArrival/Partner.lean). Also inspect 2k+1 and its first ordinary step, still requiring the visitor to start below k. Of the previous 1,159 labels, 45 go at 2k+1. Advancing it one step removes 136, 717, 1,896 and 2,118. The split into 45 and four comes from the independent [forward enumeration](../scripts/arrival.py).

The [kernel census](../checks/ArrivalCensus.lean) counts **4,600 × 1,110 = 5,106,000** as an upper bound per 1,146,617,856 first-pair labels. The bound fell by 775,925. Surviving addresses do not establish failures.

[Every finite version of this filter has a survivor](../CollatzMarks/PairArrival/Survivor.lean). Prescribe a long run of trailing ones in binary and zeros in ternary. Arbitrarily large lifts can belong to any positive orbit component, even the one containing 1. A fixed search can keep missing smaller approaches through the first meeting. A proof by descent must also handle what happens outside that window, change the information it uses or allow the budgets to depend on the start.

## Check the claims

After the standard project build, run the [small receiving client](../checks/ArrivalClient.lean) and the enumeration. The separate large census used about 15 GiB peak resident memory on the local verification run.

```sh
lake env lean -DwarningAsError=true checks/ArrivalClient.lean
python3 -B scripts/arrival.py --check
lake env lean -DwarningAsError=true checks/ArrivalCensus.lean
```
