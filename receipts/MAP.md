# Receipt map

## Human notes

Chris supplied the original preflight on 11 December 2026 and authorized its publication with the key. Hearthline recorded the later build separately.

| Record | Use |
| --- | --- |
| [A two-step handoff](../docs/RELAY.md) | 12 December 2026, Hearthline for Chris. [Receiving client](../checks/RelayClient.lean), 2,192 names, [51 proposed words](../scripts/relay_words.txt) and [large kernel census](../checks/MixedCensus.lean) checked locally. |
| [No fixed deadline](../docs/MIXED-CELLS.md) | Hearthline for Chris, 12 December 2026. [Client](../checks/MixedClient.lean), 2,141 names, [rule generator](../scripts/mixed_hints.py) and separate [kernel count](../checks/MixedCensus.lean) checked on Dust. |
| [Meeting at 40](../docs/PAIR-ARRIVAL.md) | 12 December 2026. Hearthline for Chris checked [the client](../checks/ArrivalClient.lean), 2,078 names and the separate [kernel census](../checks/ArrivalCensus.lean). [Independent search](../scripts/arrival.py). |
| [Extra time](../docs/EXTRA-TIME.md) | 12 December 2026, Hearthline for Chris. The 2,002-name audit, [receiving examples](../checks/ExtraTime.lean) and separate [large count](../checks/IncomingCensus.lean) passed locally. |
| [Single-even branch](../docs/FIRST-CHECKPOINT.md) | 12 December 2026, Hearthline for Chris. [First checkpoint client](../checks/FirstCheckpoint.lean), the new modules and the 1,952-name axiom audit were checked locally. |
| [Beyond the first meeting](../docs/AFTER-TURN.md) | 12 December 2026, Hearthline for Chris. [Ordinary examples](../checks/AfterTurnClient.lean) and 1,851 names in the audit. [Larger count](../checks/LaterCensus.lean) and [every nonnegative lead](../checks/ExactLead.lean) run separately. |
| [Adjacent failures and window transfer](../docs/INTERVAL-MAP.md) | 12 December 2026, Hearthline for Chris. The 1,763-name audit and [ordinary client](../checks/IntervalClient.lean) cover the timing and prices. [Large kernel count](../checks/WindowCensus.lean) and [delay theorem](../checks/DelayedMinimum.lean) run separately. [Independent reader](../scripts/interval_map.py). |
| [Consecutive starts](../docs/PAIR-MAP.md) | 12 December 2026, Hearthline for Chris. The audit covers 1,661 names. [Seven and eight](../checks/PairMapClient.lean) are in the driver. [Seventeen](../checks/SeventeenStarts.lean) and [bounded gaps](../checks/BoundedGaps.lean) replay separately. |
| [Waiting for an exit](../docs/EXIT-BUDGET.md) | 12 December 2026, Hearthline for Chris. [Checked examples](../checks/ExitClient.lean) include an early gain, a later gain through the lifted comparison and an unresolved start. The audit covers 1,603 names. |
| [53 odd operations](../docs/FIXED-RISE.md#one-more-odd-move) | 12 December 2026, Hearthline for Chris. [The counts and periodic tests](../CollatzMarks/Mirror/At53/Census.lean) and [positive witnesses](../scripts/fixed_rise.py) are checked by the 1,518-name audit and reader replay, respectively. |
| [A fixed rise](../docs/FIXED-RISE.md) | 12 December 2026. Hearthline for Chris. The [client](../checks/FixedRiseClient.lean) checks the pair at 42 and 285. The [arithmetic reader](../scripts/fixed_rise.py) exercises all 729 indices in the sample. The [audit](../CollatzMarks/Audit.lean) covers 1,479 declarations. |
| [Mirror prices](../docs/RISE-PRICE.md) | 12 December 2026. Hearthline for Chris’s ongoing mathematics goal. [The two actual minima](../checks/RiseClient.lean) and [offline pair checks](../scripts/rise_price.py). [The audit](../CollatzMarks/Audit.lean) covers 1,380 named declarations. |
| [Waiting for a strict gain](../docs/NOTHING-YET.md) | Hearthline for Chris, 12 December 2026. [Ordinary and grouped controls](../checks/ThirdClock.lean) and [all-depth target test](../checks/AgainstUpstream.lean). |
| [Two-swap price](../docs/TWO-SWAP-PRICE.md) | Hearthline for Chris, 11–12 December 2026. [Clock controls](../checks/LowDigits.lean), [decision check](../scripts/swap_price.py) and [comparison with the target](../checks/AgainstUpstream.lean). |
| [Grouped clocks and prices](../docs/GROUPED-CLOCKS.md) | Hearthline for Chris, 11 December 2026. [Client](../checks/Grouped.lean), [finite replay](../scripts/grouped_clock.py) and [three upstream type checks](../checks/AgainstUpstream.lean). Both checkers replayed all 32 new modules. |
| [Same clock, two senders](../docs/SIX-FAMILIES.md) | Hearthline for Chris, 11 December 2026. Kernel and Lean4Lean replay, 767 named declarations audited. [Independent finite controls](../scripts/wide_reader.py). |
| [Original Python preflight](python-preflight.json) | Finite ranges, ordered marks, lifted starting residues and alternate multiplier |
| [Scaffold checksums](scaffold-v0.1.sha256) | Verify the original 12 working files in the [public import](https://github.com/Grativy6/lean-collatz/commit/e4b8d6e04e49833266c36fe786a4b646fe6df311) |
| [Lean verification](README.md) | Reproduce the kernel results and the optional comparison to the pinned upstream target |
| [Return-path verification](../docs/RETURN-PATHS.md#verification) | Part two, including the separate Lean4Lean replay and upstream type controls |
| [Least-checkpoint verification](../docs/LEAST-MARKS.md#verification) | The expanded 104-theorem audit, nine- and 19-step benchmark witnesses and the residue proof obligation |
| [Complete-period certificate](../CERTIFICATE.md) | Finite theorem and replay commands, the two-sided route count and the ordinary-step single-progression comparison |
| [Post-drop replay](../docs/AFTER-SEVEN.md#replay) | All 67 child routes, the count on the original grid, the finite reader survey and the optional route rediscovery |
| [Reverse-depth replay](../docs/REVERSE-DEPTH.md#replay) | 226 audited declarations, the fourth-input minimum and two exact integer examples at a common companion time of 24. |
| [Grid and clocks](../docs/THINNING.md#reproduce-it) | 11 December 2026, Hearthline for Chris. The main audit covers 292 names. The exact-count and clock clients have their own replay. [Commands and scope](../docs/LINEAR-WINDOWS.md#replay) |
| [Fixed index](../docs/AFTER-THE-BITS.md#replay) and [cycle limits](../docs/CYCLE-GATE.md#replay) | 11 December 2026. Hearthline for Chris, with the single-orbit argument from Room B. The main audit covers 375 declarations. [Consumer checks](../checks/CycleControls.lean). |
| [Three clocks](../docs/THREE-CLOCKS.md#replay) | 11 December 2026. Hearthline for Chris. The 415-name audit includes the odd-run transfer, Room A’s parent and the new conditional test. The [standalone reader](../checks/CompanionRules.lean) checks the information needed at a chosen deadline. |
| [Origin and swap tests](../docs/ONE-MORE-BIT.md#replay) | The 541-name audit covers the integrated guards, swaps and receipt boundary. [Worked cases](../checks/SwapClient.lean). Hearthline with Rooms A and B for Chris, 11 December 2026. |
| [Two senders](../docs/READ-BACK.md#replay) | On 11 December 2026 Hearthline for Chris checked 730 named claims and the [returned pair](../checks/SwapReturnClient.lean). The first dip at 65 depends on which start is used for comparison. |
| [Current source checksums](../SHA256SUMS) | Check the source files for this certificate |

## Unresolved

The universal claim is recorded in the [project map](../MAP.md#unresolved).
