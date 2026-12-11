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
| [Receipt map](receipts/MAP.md) | Source pins, finite records, kernel checks and replay commands |

## Unresolved

The missing statement is `BoundedStreamsEndInTwos`, equivalently `RemainingDescent`. The [route table](CollatzMarks/RouteData.lean) leaves 44,697 possible addresses for a least failing checkpoint above the checked interval. Alternatively, settling the entire [17 modulo 384 progression](CollatzMarks/Progression.lean) would suffice. The seven-step return decreases the index inside that progression when `q = 25 + 32s`. Establishing convergence at every index remains open. Section 6 of the [supplied notes](docs/MARKED-CUTS.md) gives further proposed asymptotic restrictions.
