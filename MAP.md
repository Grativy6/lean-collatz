# Map of Collatz Marks

## Human notes

On 11 December 2026 Chris Pang chose this repository for the marked-cut certificate and authorized including the original construction key and mathematical notes in its public PR. Hearthline prepared and tested the Lean checkpoint.

| Start here | What it carries |
| --- | --- |
| [README](README.md) and [construction key](BUILD-KEY.md) | The ordinary Collatz question, the specimen and the original research direction |
| [Ordinary map](CollatzMarks/Basic.lean) and [finite words](CollatzMarks/Words.lean) | Ordinary steps, lifted coordinates, the executable checker and its equivalence with exact odd-to-odd transitions |
| [Multipliers](CollatzMarks/Multipliers.lean) and [starts](CollatzMarks/Starts.lean) | The residue information retained by a finite word |
| [Descent](CollatzMarks/Descent.lean) and [the specimen](CollatzMarks/Specimen.lean) | Infinite arithmetic progressions, both ordinary-step receivers and the 21,859 example |
| [Repetition](CollatzMarks/Repetition.lean), [replenishment](CollatzMarks/Replenishment.lean) and [the window obstruction](CollatzMarks/Obstruction.lean) | The signed defect, its repetition budget, and arbitrarily long delays before descent |
| [Run envelope](CollatzMarks/RunBound.lean) | A nonperiodic cut stream whose finite prefixes all occur although the whole stream cannot occur |
| [Streams](CollatzMarks/Streams.lean) and [frontier](CollatzMarks/Frontier.lean) | The positive-start test and the two-cut tail formulation of the open problem |
| [Return paths](docs/RETURN-PATHS.md) | Factors of three after a one-cut run, entry into five modulo twelve, two smaller-return families and the rising first return from 41 |
| [Certified starting points](CollatzMarks/StartingPoints.lean) | A strictly increasing family with exact first hits and the least failing checkpoint that would exist if Collatz were false |
| [Least failing checkpoint](docs/LEAST-MARKS.md) | At Chris’s request on 11 December 2026, Hearthline checked first marks 2, 3 and 5, smaller ancestors, exact residue counts and the finite search limit |
| [Finite certificate and progression proofs](CERTIFICATE.md) | On 11 December 2026 Chris asked Hearthline to continue and share the certificate. The replay covers one complete interval and the route table leaves 44,697 candidate addresses. The progression proof uses Monks’s sufficiency idea. |
| [Search radius](docs/SEARCH-WINDOW.md) | Hearthline for Chris, 11 December 2026. Arbitrarily large convergent starts on the seventeen progression defeat every fixed pair of orbit-search budgets. |
| [After seven](docs/AFTER-SEVEN.md) | At Chris’s request on 11 December 2026, Hearthline checked the index reader, the mark budget, the 623 whole-address removals, and a surviving address with arbitrarily late successful comparisons. |
| [Reverse depth](docs/REVERSE-DEPTH.md) | Hearthline for Chris, 11 December 2026. First meeting, exact direct threshold, failure of fixed remainders, and infinite progressions with a prescribed minimum cost through a chosen time. |
| [Inside all 44,074 addresses](docs/THINNING.md) | The [grid proof](CollatzMarks/Thin.lean), the [exact numerator](checks/ExactCount.lean) and a [reader](scripts/read_frontier.py). One surviving lift at every finite depth can still reach 1. |
| [Companion prices](docs/LINEAR-WINDOWS.md) | [Rising bound](CollatzMarks/RisingPrice.lean), [linear construction](CollatzMarks/LinearExit.lean), [opposite answers](CollatzMarks/Clock.lean), [one-odd comparison](CollatzMarks/OneOdd.lean) and [growing budgets](CollatzMarks/Prices.lean). |
| [First clocks](checks/FirstClockBoard.lean) | Time 55 above the old floor and a common time of 406 on the first 6,561 representatives. [Optional replay](scripts/check_windows.py). |
| [A six-step meeting](docs/SHORT-RETURN.md) · [Reader](scripts/short_return.py) | Hearthline for Chris, 12 December 2026. [Exact test](CollatzMarks/ShortReturn/Patterns.lean), [arbitrary wait and reduction](CollatzMarks/ShortReturn/Rescue.lean), [no fixed window](CollatzMarks/ShortReturn/Control.lean) and [ordinary examples](checks/ShortClock.lean). |
| [An arbitrarily late saving](docs/NOTHING-YET.md) · [Reader](scripts/earlier_clock.py) | Hearthline for Chris, 12 December 2026. [Existence](CollatzMarks/APath/Existence.lean), [direct ancestor](CollatzMarks/APath/Direct.lean), [paired controls](CollatzMarks/APath/Paired.lean), [skipping](CollatzMarks/APath/Length.lean) and [verdict](CollatzMarks/APath/Frontier.lean). |
| [Two-swap test](docs/TWO-SWAP-PRICE.md) · [Compare](scripts/swap_price.py) | Hearthline for Chris, 11–12 December 2026. [One swap](CollatzMarks/HistoryPrice/OneEarlier.lean), [two-swap family](CollatzMarks/HistoryPrice/EarlierDepth.lean), [room A's price](CollatzMarks/HistoryPrice/Gate.lean), [digit limits](CollatzMarks/HistoryPrice/Digits.lean), [reader](CollatzMarks/HistoryPrice/Reader.lean) and [disclosure](CollatzMarks/HistoryPrice/Disclosure.lean). |
| [Grouped clocks](docs/GROUPED-CLOCKS.md) · [Reader](scripts/grouped_clock.py) | 11 December 2026. Hearthline for Chris with Room A [shifted prices](CollatzMarks/Shift/Filtering.lean) and Room B [observations](CollatzMarks/Returns/FiveClocks.lean). [Minimum](CollatzMarks/Cluster/Minimum.lean), [delay](CollatzMarks/Cluster/Delay.lean), [evidence](checks/Grouped.lean), [open inequality](CollatzMarks/Cluster/Descent.lean) and [terminal transfer](CollatzMarks/Cluster/Terminal.lean). |
| [Six ways to swap](docs/SIX-FAMILIES.md) · [Reader](scripts/wide_reader.py) | On 11 December 2026 Hearthline for Chris checked [six families](CollatzMarks/Wide.lean), [two equal clocks](CollatzMarks/WideCollision.lean), [a stricter static test](CollatzMarks/WideGuard.lean) and [its exact count](CollatzMarks/WideCount.lean). |
| [Reading a swap backwards](docs/READ-BACK.md) · [Reader](scripts/swap_reader.py) | On 11 December 2026 Hearthline integrated Room A’s direct costs and Room B’s swap descent for Chris. [Cost thirteen](CollatzMarks/Near.lean), [inverse](CollatzMarks/Sender.lean), [directed target](CollatzMarks/Front.lean), [independent clocks](CollatzMarks/Crossing.lean). |
| [One more bit](docs/ONE-MORE-BIT.md) · [Reader](scripts/exit_reader.py) | On 11 December 2026 Hearthline integrated A’s all-depth test and B’s swaps for Chris. [Origin](CollatzMarks/Origin.lean), [price](CollatzMarks/Trade.lean), [uniform bound](CollatzMarks/Uniform.lean) and [sharp collision](CollatzMarks/Lost.lean). |
| [Three clocks](docs/THREE-CLOCKS.md) · [Reader test](checks/CompanionRules.lean) | On 11 December 2026 Hearthline for Chris Pang checked minima 0, 3 and 42, the odd-run partner, the remaining transfer and a smaller conditional period test using Room A’s parent. [Independent counts](scripts/three_clocks.py) |
| [After the last input bit](docs/AFTER-THE-BITS.md) | [Carry](CollatzMarks/Carry.lean), [sparse visits](CollatzMarks/Sparse.lean), [exact code price](CollatzMarks/PhaseCode.lean) and the [reader](scripts/phase_reader.py). |
| [Cycle certificate](docs/CYCLE-GATE.md) | [Short blocks](CollatzMarks/BlockCover.lean), [power comparisons](CollatzMarks/PowerCheck.lean), [period](CollatzMarks/Cycle.lean), [turns](CollatzMarks/Turns.lean), [minimum](CollatzMarks/CycleGate.lean), [gate count](CollatzMarks/GateCount.lean) and [ordinary clock](CollatzMarks/OrdinaryPeriod.lean). |
| [Receipt map](receipts/MAP.md) | Source pins, finite records, kernel checks and replay commands |

## Unresolved

On 11 December 2026 Chris asked Hearthline and the parallel rooms to keep investigating the surviving address. The new exact count and cost certificates retain the 44,074 parent addresses. [The remaining quantifier](docs/THINNING.md#where-the-quantifiers-matter) uses a fixed natural index at increasing depths.

The missing statement is `BoundedStreamsEndInTwos`, equivalently `RemainingDescent`. The [refined table](CollatzMarks/SplitCover.lean) leaves 44,074 possible addresses for a least failing checkpoint above the checked interval. On the seventeen progression the exact remaining [mark-budget obligation](CollatzMarks/HandoffBudget.lean) quantifies over every positive index. At the surviving address 236,201, longer readings can produce a smaller companion while every prescribed fixed-radius search misses some starts. [Proof and worked examples](docs/AFTER-SEVEN.md)
