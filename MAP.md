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
| [Receipt map](receipts/MAP.md) | Source pins, finite records, kernel checks and replay commands |

## Unresolved

The missing statement is `BoundedStreamsEndInTwos`, equivalently `RemainingDescent`. The [residue formulation](CollatzMarks/MarkSieve.lean) asks for a universal argument in each of 157,027 classes. The [finite-horizon obstruction](CollatzMarks/MarkLimits.lean) shows why a fixed number of forward steps cannot force the proposed dip. Section 6 of the [supplied notes](docs/MARKED-CUTS.md) gives further proposed asymptotic restrictions.
