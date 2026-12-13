# Collatz Marks

**The unrestricted Collatz conjecture remains open.** This Lean 4 project proves that every positive start through **4,478,976** reaches 1 and gives exact results about infinite families of paths. Christopher D. Pang’s starting idea was to record the number of halvings after each odd step. These counts are the marks.

## Let the meeting time depend on the start

[Two smaller visitors](docs/NEIGHBOR.md) settle the entire 231,413 family. Together with 32 more routes, they exclude 1,434 whole classes of potential least failures. Try `python3 -B scripts/neighbor.py --target 231413` to replay the meeting at 370,696. [Lean client](checks/NeighborClient.lean)

## What changes at seven?

[The seventh tick](docs/SEVENTH.md) rules out 7,797 more refined classes under the twelve-extra-odd-move limit. Only fourteen refinements remain at address 231,413. One of those clears completely at price fourteen. Try `python3 -B scripts/seventh_tick.py --target 4541441` or [inspect the Lean client](checks/SeventhClient.lean).

## What changes at five and six?

[The fifth and sixth ticks](docs/FIFTH-SIXTH.md) add 135 and 56 exclusions on the same refined grid. On the surviving binary branches only one progression first meets at six. Try `python3 -B scripts/six_step.py --target 14949545` or [read the client](checks/FifthClient.lean) for the exception outside those branches.

## What does the fourth tick buy?

[One more target tick](docs/FOURTH-TICK.md) excludes **648,630 more** possible least-failure classes at twelve extra odd moves. It leaves 30,596,161 of 32,127,030 refinements. All 44,070 parents still have survivors. Try `python3 -B scripts/fourth_cut.py --target 4495481`.

[Two routes from 5 to 1](docs/PERSISTENT-VISITORS.md) give opposite results when lifted alongside 17. Above the verified floor, a successful visitor can always be replaced by one that stays smaller throughout the matched progression for deadlines through 610 and allowances through 305.

## When can one small exception spoil every modulus?

[The sixth tick](docs/VISIT-RAYS.md) is the first such deadline with zero extra odd moves. For checkpoints above 5 the modulus 128 suffices. Include 5 itself and no positive modulus suffices. The general proof gives eventual periodicity for every fixed deadline and allowance.

## What changes when the target moves?

[The first three steps](docs/MOVING-CUT.md) rule out **95,672 additional refined classes** as least failing checkpoints. Step two adds none. At step three, 6,653 and 19,138,529 have opposite answers despite agreeing modulo 3^14. Try `python3 -B scripts/moving_cut.py --remainder 6653` or [read the separate client](checks/MovingCutClient.lean).

## What does a direct visit remove?

[All direct paths through twelve odd moves](docs/DIRECT-SPECTRUM.md) exclude **786,567 of 32,127,030** refined classes. All 44,070 original parents retain a survivor. The largest reduction is at target remainder 137 modulo 2187, where 591 of 729 refinements have a visitor. Try `python3 -B scripts/direct_spectrum.py --column 137` or [read the separate Lean client](checks/DirectSpectrum.lean).

## What if the original clock stays at zero?

[One more odd move](docs/TWELVE.md) admits **17 additional index residues** through tick 20. One arrival happens at the starting line. The smaller checkpoint 6,240,032,681 reaches 6,325,167,101 in 31 ordinary steps. Its whole progression is verified. Try `python3 -B scripts/allowance.py --read 531441 487760 12 0`, then replace 531441 with 1594323.

## What changes with five more odd moves?

[Three starts can share any finite forward parity record](docs/ALLOWANCE.md). At allowance six their first meetings with smaller checkpoints are all at step 415. Raise the allowance to eleven and the answers become **3, 19 and 415**. The [fourth row at 137](docs/FULL-158.md) is now exact too. It stays at 415. Try `python3 -B scripts/allowance.py --length 137` or open the [separate Lean client](checks/AllowanceClient.lean).

To test a partial reading, run `python3 -B scripts/allowance.py --read 531441 463703 11 414`. Change only the final number to 415. The same reading now has two possible answers. The program returns an actual start for each.

## First at 415

[The 158-rise question](docs/FIRST-415.md) now has an exact answer. Across a whole progression the first eligible meeting is at step **415** with allowance six. A unique smaller checkpoint reaches that value at **430**. The other arm has exactly the same first 249 shortcut parities and no qualifying meeting by the deadline. Try `python3 -B scripts/first_158.py` or inspect [the receiver proof](checks/First158Client.lean).

## Why fifteen steps apart?

[Two paths keep arriving fifteen ticks apart](docs/CLOCK-GAP.md). On this family the difference has to be six odd moves and nine halvings. The [twelve-halving table](docs/CLOCK-GAP.md#the-first-twelve-halvings) gives the first possible entry in that window and the least allowance that buys it, for every selected rise of length three or more.

Replay the original 158-rise example with `python3 -B scripts/side_step.py --rises 158` or inspect [the earlier proof](checks/ClockGapClient.lean). The [shorter clock rules](docs/CLOCK-GAP.md#how-much-of-the-start-matters) remove six more progressions and the odd half of address 852,989 from the refined count.

## How much can a forward history tell us?

[Two starts can share any finite number of shortcut parities](docs/PARITY-TWINS.md) and still have different earliest meetings with smaller checkpoints. With eleven extra odd moves both first meet at step 31. With twelve, one first meets at **3** and the other at **31**. A single bit from the starting number decides which answer to give on the two families.

On the even-index half of 852,989 there are also arbitrarily long delays followed by a guaranteed smaller checkpoint. [Try the step-47 example](checks/SideClient.lean) with `python3 -B scripts/side_step.py --rises 11`.

At a fixed allowance of six, [the next six exact times](docs/PARITY-TWINS.md#six-more-rows) move both ways. Fourteen rises give a first meeting at 59. Fifteen give one at 57.

## Four whole addresses

[Every lift has a smaller partner](docs/WHOLE-ADDRESSES.md) on four more arithmetic progressions, leaving **44,070** candidate addresses modulo 4,478,976. Try `python3 -B scripts/whole_addresses.py 614299865` for one meeting.

The same odd count can allow two different answers. Keeping the current value modulo 27 cuts a further **75.514%** of the refinements left by the earlier checks at depth 352. [Try indices 137 and 225](checks/LocalFloorClient.lean).

[Why 25?](docs/WHY-25.md) At 24 repeats a price already rules out the height-12 family. At 25 and above the score passes through the defining prefix. The clock proof still gives a smaller partner. [Check the two clocks](checks/HorizonClient.lean) or run `python3 -B scripts/clock_intersection.py --check`.

## What happened before the last tick?

[Checking every prefix](docs/PREFIXES.md) keeps **4.522512%** of the cells allowed by the old final score on the same 352-bit refinement. In that earlier test each of the 44,074 parent addresses had surviving children. A separate pair of clocks resolves more children of 236,201. The pointwise obligation remains open.

[Changing the visitor’s initial climb](docs/CLIMBS.md) turns a missed comparison into two successful lengths on one family. Another has eight lengths in three groups. Try `python3 -B scripts/read_climbs.py 23 4933` or `python3 -B scripts/read_prefixes.py --check`.

## When does a smaller path get in?

[A visitor smaller by an exponential factor](docs/BRIDGE.md). For every k ≥ 2 there are arbitrarily large starts that meet a partner less than 1/2^(k+1) of their size. One bit can change the answer at the proposed clocks. A second family catches up eight ticks later.

[Four visitors at the same meeting](docs/FOUR-GUESTS.md). On an infinite family the original start and its neighbour two below meet after exactly 5k+4 steps. For k ≥ 18 the fastest visitor uses 5k−9 steps at zero allowance. One more odd move can change the number of visitors while leaving the meeting time unchanged.

[The negative-five cycle](docs/MINUS-FIVE.md) gives an exact rule for every n = 8^k u − 5 with k positive and u odd. With no extra odd moves the first meeting is at 5k through nine repeats. After that a different entrance can work at 5k+2. From 22 repeats onward every such start is still clear at that deadline. The visitor has its own unrestricted clock.

[The next three ticks on the 453 branch](docs/FORK.md) distinguish two first-meeting times and a miss. At fourteen repeats a smaller visitor takes three ticks to do what takes just one at thirteen.

## Two clocks, 29 steps apart

[Arbitrarily late first meetings](docs/PAIRED-DELAY.md). For every k ≥ 0, arbitrarily large starts wait exactly 12k+41 steps for a qualifying visitor, even with a logarithmic allowance of extra odd moves. A smaller partner takes 12k+12 steps. [Try step 41](checks/BeyondClient.lean).

[When the first partner misses](docs/EXIT-FIVE.md), the smaller path can catch up eight ticks later. At nine repeats one digit changes which branch gets there first. In the step-41 example left open earlier, the first qualifying arrival is at 71. The proposed partner joins at 171.

## One more halving

[Counting smaller visitors](docs/VISITORS.md). Across five ternary labels on specified climbs the ninth extra odd move buys a unique arrival. The tenth can add a second visitor without changing the yes or no. See [the two-clock example](checks/SpareClient.lean).

[Two starts agree on eleven bits and nine trits](docs/HALVING.md). One gets a smaller visitor on the twentieth tick. The other does not. A single bit from the second peak settles that question across an infinite family. Reading from the original start can require arbitrarily many low bits.

## After the first turn

[The second climb](docs/SECOND-RISE.md) gives fourteen ternary labels where continuing can recover a missed visitor at twelve extra odd moves. One more route already had a successful answer. The [receiving client](checks/SecondClient.lean) tests a concrete pair that agrees on all twelve trits.

[Steps 94, 95 and 96](docs/STEP-95.md). For 27 + 2^59 · 3^d the first qualifying visitor arrives at 95 for all sufficiently large d, even allowing the integer base-three logarithm of the start plus any fixed number of extra odd moves. The first drop is at 96.

## One exception in 531,441

[The twelfth extra odd move](docs/TWELFTH.md) changes what a receiver needs. At exactly one twelve-trit reading, 506,529, a single binary digit decides whether a smaller visitor can get in before the clock runs out. [Check the two actual starts](checks/DepthClient.lean).

## Can the short check lose a visitor?

[Two clocks, two questions](docs/TURN-ENTRANCE.md). At nine extra odd moves a short test can miss a particular smaller partner. Through ten it still detects whether anyone works. At eleven even that answer can change. The [receiving client](checks/EntranceClient.lean) checks a meeting after 3 and 31 ordinary steps and rules out five classes for a least failure.

## Which start can meet an earlier one?

[The exact window](docs/WINDOW-TRADE.md) depends on how much time the two paths get and how many bits the partner may drop. For the specified exits, 13 extra shortcuts guarantee a meeting somewhere in every 128 exponents. A fourteenth brings this down to 102 when eighths are available. With eight shortcuts a single bit separates a 64-position guarantee from arbitrarily long gaps.

## An unbounded family of quarter returns

Fix any positive odd u. Among every 128 consecutive nonnegative exponents d, some start 2^(d+2) · u − 1 meets its own integer quarter. [See the proof](docs/QUARTER-RETURN.md) or run `python3 -B scripts/replay_children.py --example`. A second argument and five paired tests lower the [current first-pair bound](checks/QuarterCensus.lean) to 9,346,063 labels per period of 2,293,235,712.

## Which child is still open?

[One more binary digit](docs/CHILD-GRID.md) removes 818,676 child labels. The first child table gives an upper bound of 9,347,178 addresses per period of 2,293,235,712. Whenever precisely one side remains, the binary row tells us which side. [Try the small example](checks/ChildExample.lean) with `python3 -B scripts/replay_children.py --example`.

## Two classes or a million and one?

For every start 262,144q + 244,735 a smaller partner exists. [Which digit helps?](docs/WHICH-DIGIT.md) proves that the original four moves can cover all residue classes of q exactly for even moduli. A new move covers the whole family at once. It lowers the [first-pair bound](docs/MIXED-CELLS.md) by 1,117 labels.

## Can a single route serve the whole family?

[Three targets suffice](docs/THREE-TARGETS.md) for the original four-letter language. One switch always suffices when a word exists. No word works on 4q + 3, although 3 itself reaches 1 in seven ordinary steps.

## Which switch can stay?

[Two routes from 897](docs/CLOCK-ORDER.md) have the same totals but require different choices. Every finite chain of live switches and shortcut meetings reduces to at most one switch. Within one band, the maximum running clock difference picks a valid site. If a switch is necessary at the recorded times, this site is unique.

## A two-step handoff

Every 262,144q + 19,455 has a smaller partner even though no fixed pair of search deadlines always finds one. [Joining observations](docs/RELAY.md) saves two steps per path and gives a second certificate. The [combined filter](docs/MIXED-CELLS.md) leaves at most 5,082,927 labels per 1,146,617,856.

## A guaranteed meeting with no fixed deadline

Every start of the form 32,768q + 26,367 meets a smaller start. No fixed pair of search deadlines always finds one there. [The time formulas and proof](docs/MIXED-CELLS.md) also describe the starting point of the combined filter.

## What changes if we allow one extra odd move?

[The paths from 14 and 15 meet at 40](docs/PAIR-ARRIVAL.md). On a whole family, one extra odd move can change the first contact time from 11 to 0 or 9. The first 5-modulo-12 contact stays at 12. [The filter](CollatzMarks/PairArrival/Survivor.lean) retains at least one label at every finite resolution.

## When two more steps help

[The first new exception](docs/EXTRA-TIME.md) needs exactly 44 steps on the smaller path. A separate seven-digit test narrows the first failed pair to at most 5,881,925 labels per 1,146,617,856. The [kernel census](checks/IncomingCensus.lean) runs separately.

## What happens when the step-34 test misses?

The second worked example finds a smaller 5-modulo-12 checkpoint at 180, one step before its own first drop. [An exact decision rule](docs/FIRST-CHECKPOINT.md) describes all earlier exceptions on a progression through that start.

## A smaller partner at step 34, a drop at step 42

A trajectory can join a smaller start's path any prescribed number of ordinary steps before its own first drop. [The example, proof and refined count](docs/AFTER-TURN.md) show why the choice of clock matters.

## What the first failure would look like

If k is the least positive start that misses 1, the first failed adjacent pair is **2k and 2k + 1**. Its first meeting time is determined by the factors of two in k + 1. [See the proof, the address count and the 17-position transfer](docs/INTERVAL-MAP.md).

## Consecutive starts, one clock

**3,360 through 3,366** all reach 38 at step 22 and first reach 1 at step 43. The next start takes 87 steps. Lean proves that runs of equal first hitting time and equal odd count can be arbitrarily long and arbitrarily far out. The [block construction](docs/PAIR-MAP.md) includes a checked example with 17 consecutive starts, a smaller checkpoint and a [standalone reader](scripts/pair_map.py).

## Try two paths

The ordinary rule halves an even number and sends an odd number n to 3n + 1. What can you learn about two paths from a record that keeps only the low digits?

```sh
python3 -B scripts/long_return.py --demo
```

The two starts give the same **199 readings** modulo 1,679,616, including 4 → 2 → 1. One actually reaches 1 at step 198. The other first reaches 1 at step 5,202. [Lean checks both first visits](CollatzMarks/LongReturn/Demo.lean).

## Where to start

| Question | Open |
| --- | --- |
| What has been verified for every start up to the finite bound? | [Finite certificate](CERTIFICATE.md) |
| How do the marks work? | [Follow 21,859](#follow-one-start) |
| How much sooner can a smaller path meet the original? | [Exact lead](docs/AFTER-TURN.md) |
| Where could the first adjacent failures occur? | [Binary and ternary tests](docs/INTERVAL-MAP.md) |
| Can whole runs of consecutive starts reach 1 together? | [An arbitrary length and a concrete 17](docs/PAIR-MAP.md) |
| What changes when we wait for the next turn? | [A variable window with two clocks](docs/EXIT-BUDGET.md) |
| Which supplied starts actually attain a family minimum? | [Fixed-input theorem and replacement tests](docs/FIXED-RISE.md) |
| How much extra does a checkpoint cost? | [One or two odd moves at every rise](docs/RISE-PRICE.md) |
| Can we choose when two paths first meet? | [A construction for every rise length](docs/LONG-RETURN.md) |
| Can we test a supplied start without changing it? | [Step-51 lookup and the 74-move result](docs/FIXED-MEETING.md) |
| How do I check the work? | [Replay instructions](#replay) · [All source hashes](SHA256SUMS) |
| What still needs a proof? | [Open question](#what-would-finish-the-proof) · [Map](MAP.md) |

## Meeting times and smaller partners

[Wait or spend another odd move?](docs/EXIT-BUDGET.md) On the 48-move line, waiting until step 35 adds 229 classes on a common grid of 2,916. Raising the relative allowance from 36 to 37 at step 33 adds none. The window theorem extends to arbitrarily long initial rises. Try `python3 -B scripts/exit_budget.py`.

[Keep the original fixed](docs/FIXED-RISE.md). The [53-move classification](docs/FIXED-RISE.md#one-more-odd-move) gives 500 unit classes and 69 checkpoint classes out of 729 on one infinite line. At index 42 the cheapest partner is divisible by three. A different one arrives four odd moves later, and a checkpoint can join it for one more. Index 285 loses that last option. Try `python3 -B scripts/fixed_rise.py`.

[The same 64 bits, two different prices](docs/RISE-PRICE.md). At rise 17 the cheapest fresh meeting costs 48 odd moves. Requiring three to divide the shifted original raises the minimum to 52. Run `python3 -B scripts/rise_price.py` with and without `--threes 1`. Each command constructs a new pair and walks both paths.

[Can this start use the shortcut?](docs/FIXED-MEETING.md) The step-51 lookup classifies every input in the screened progression at the two sharp budgets. Try `python3 -B scripts/fixed_meeting.py --trits 43` and repeat with 44.

[Choose the first meeting time](docs/LONG-RETURN.md). For each rise r ≥ 1 a whole progression of pairs first meet at original step 17 + 2r. Another pair gives 199 identical displayed readings while reaching 1 at different steps. Try `python3 -B scripts/long_return.py --demo`.

[What does it cost to meet at step 51?](docs/STEP-51.md) One infinite progression has exact minima of 73 odd updates for a smaller partner and 75 for a smaller 5 modulo 12 checkpoint. Try `python3 -B scripts/meeting_cost.py --budget 74`.

[A smaller checkpoint in six moves](docs/SHORT-RETURN.md). The smaller path meets the original at step 50 even when neither one-step parent is small enough. The grouped search can notice arbitrarily late. Try `python3 -B scripts/short_return.py --start 197164135 --window 51`.

[Nothing yet, or never?](docs/NOTHING-YET.md) A cheaper direct ancestor can first appear at any chosen depth from two onward. Another input can agree for as many digits and checks as you like and never improve. Try `python3 -B scripts/earlier_clock.py --compare`.

[Can two earlier swaps do better?](docs/TWO-SWAP-PRICE.md) One earlier swap cannot lower the original price after the ternary screen. Two can. Three low binary and 22 low ternary digits settle this particular yes/no question, with sharp lower bounds. Try `python3 -B scripts/swap_price.py --compare`.

[The meeting a clock can miss](docs/GROUPED-CLOCKS.md). Both paths from 7 and 44 meet in one step. The grouped record first shows a shared value at step nine. The exact inverse recovers all possible senders and the smallest eligible one. Try `python3 -B scripts/grouped_clock.py`.

[Six ways to swap](docs/SIX-FAMILIES.md). Two senders share the same arrival, clock and swap count. A stronger static test removes 12,055 of the old candidates on a common grid of 839,808 q residues. Try `python3 -B scripts/wide_reader.py`.

[Read a chain of swaps backwards](docs/READ-BACK.md). One destination can have two senders. Even after arbitrarily many swaps, one extra bit is enough if the count is known. Try `python3 -B scripts/swap_reader.py`.

[Two starts, one missing bit](docs/ONE-MORE-BIT.md). Both reach 1. Matching finite digits and both run lengths can still leave a later swap unresolved. The first bit that answers it can be arbitrarily far out. Try `python3 -B scripts/exit_reader.py --pair`.

## Finite checks and remaining classes

**[Replay the finite certificate](CERTIFICATE.md)**. Lean proves that all **4,478,976** positive starts in the first period reach 1. The same page links the 77 infinite-family witnesses and the reduction of unrestricted Collatz to the single progression `17 + 384q`.

The [seven-step handoff](docs/AFTER-SEVEN.md) reads a smaller seventeen-family index from subsequent marks. The first split proofs removed **623** homes for a least failing checkpoint. The [new return proof](docs/WHOLE-ADDRESSES.md) removes **four more**. The all-index obligation remains open.

At **236,201** no smaller checkpoint ever reaches the start, yet one joins its orbit exactly 42 steps later. The [reverse-depth certificate](docs/REVERSE-DEPTH.md) classifies direct visits through fourteen odd updates and constructs entire families whose minimum meeting cost through a chosen time is any prescribed integer from ten upward.

[One start, three clocks](docs/THREE-CLOCKS.md) gives exact first meetings at **0, 3 and 42** under three companion rules. A partner formula reduces the unrestricted question to a transfer between 3q + 2 and 18q + 13. The conditional period test has a smaller upper bound. Try `python3 -B scripts/three_clocks.py`.

**How small can the unresolved part get?** The [counting proof](docs/THINNING.md) splits each of the earlier 44,074 addresses by 352 more binary digits. That single score left about **0.26849 of one original address**. Including the new tests leaves about **0.00297311** in the same units. The unresolved condition is whether every fixed natural index eventually exits.

The [two clocks](docs/LINEAR-WINDOWS.md) show how to find an actual cheaper companion, what a receipt can tell you about it and how much work a fixed budget can miss. For a concrete answer run `python3 -B scripts/read_frontier.py --quotient 0`.

[What happens after the last input bit?](docs/AFTER-THE-BITS.md) One bit of quotient leaves 162 different positions on the remaining path. Lean checks the exact label count and a pair whose twelfth parity reading separates them. Try `python3 -B scripts/phase_reader.py --check`.

[How short could a loop be?](docs/CYCLE-GATE.md) The local floor rules out a nontrivial return below 15,241 shortcuts or 24,857 ordinary steps. The separate large-period comparison states its additional assumptions explicitly.

## Follow one start

At **21,859**, the first odd update gives 65,578. One halving leaves **32,789**. The next odd update gives **98,368**, and six halvings leave **1,537**. Those first two marks are `[1, 6]`.

The same nine ordinary steps take **every** start `256q + 99` to `18q + 7`, strictly smaller, for every natural `q`. The specimen is the case `q = 85`. Its full certificate checks all **57 odd updates and 105 halvings**, its first visit to 1 at step **162**, and its maximum **98,368**. [Lean certificate](CollatzMarks/Specimen.lean)

There is an infinite family with a certified finish as well. Start at **466,325** and repeatedly replace the starting number by `64n + 21`. At index `t`, the ordinary trajectory lands on 21,859 after `6t+7` steps and first reaches 1 after `6t+169`. [Proof and the least-counterexample starting point](docs/RETURN-PATHS.md#a-start-with-a-complete-certificate)

## What the marks determine

For an odd start and odd multiplier, a nonempty word with total cut count `K` determines the multiplier modulo `2^(K+1)`. In the specimen, the multiplier `3 + 2^106` gives exactly the same 57 marks and a **1,792-digit endpoint**. With the multiplier fixed instead, every prescribed finite positive word has exactly one starting residue modulo that same power of two. [Multiplier theorem](CollatzMarks/Multipliers.lean) · [Starting residues](CollatzMarks/Starts.lean)

A repeated word has an exact divisibility budget. If the word can repeat arbitrarily often from one start, a single copy returns to that start. A two-cut step can nevertheless create an arbitrarily long run of one-cuts. [Repetition theorem](CollatzMarks/Repetition.lean) · [Replenishment family](CollatzMarks/Replenishment.lean)

The distinction between a finite and an infinite history is visible in one example. Take runs of one-cuts of lengths 1, 2, 4, 8 and so on, separated by a single two-cut. **Every finite prefix is realizable. No single positive integer realizes the entire stream.** The proof bounds the length of a one-run by its starting position and the original integer. [Checked obstruction](CollatzMarks/RunBound.lean)

## What would finish the proof?

It would suffice to prove that every start above one congruent to **7, 11 or 15 modulo 16** eventually reaches a smaller positive integer. The other residue classes already descend. No fixed number of ordinary steps can witness descent at every start. [Residue reduction](CollatzMarks/Descent.lean) · [Unbounded waiting times](CollatzMarks/Obstruction.lean)

There is also a return class. Every positive start reaches 1 or a number congruent to **5 modulo 12**. From 41 the first such return is 161, while every start `384q + 17` returns to the smaller `108q + 5` in seven ordinary steps. Two proved families leave a sufficient smaller-return obligation on 27 residue classes modulo 384. [Return paths, examples and verification](docs/RETURN-PATHS.md)

A smaller checkpoint can also reach the candidate from behind. For example, **nine steps take every `233 + 384q` to `593 + 972q`**. The endpoint cannot be the least failing checkpoint because its smaller ancestor would fail too. Combining forward and backward proofs leaves **157,027 candidate residue classes modulo 4,478,976**. Ruling out every member of each surviving class would prove Collatz. [Proof, examples and limits of the search](docs/LEAST-MARKS.md)

There is an equivalent question in Chris’s coordinates. Among infinite positive cut sequences, bounded least prefix representatives characterize exactly the sequences belonging to a single positive start. Does every such sequence eventually consist entirely of two-cuts? Lean checks both directions of the equivalence with ordinary Collatz. The universal implication is still open. [Bounded representatives](CollatzMarks/Streams.lean) · [Equivalence](CollatzMarks/Frontier.lean)

## Replay

With Python 3.10+ and Elan installed, run this from the checkout:

```sh
python3 scripts/verify.py --fetch-cache
```

The driver checks the original Python receipt and twenty-one arithmetic readers, builds with **Lean 4.33.1**, audits the transitive axioms of [4,198 named declarations](CollatzMarks/Audit.lean), replays the project modules with `leanchecker` and runs thirty-six receiving clients. Once dependencies are present, `python3 scripts/verify.py` repeats the checks. Mathlib is pinned in [lake-manifest.json](lake-manifest.json).

For the additional target comparison, pass `--upstream /path/to/formal-conjectures` with that checkout at `257e56652a37ca1bc24f201bb6eb248e558ab8c3`. The separate client checks the actual Wikipedia and Erdős 1135 target types by definitional equality and uses the pinned ordinary step for the specimen. [Compatibility client](checks/AgainstUpstream.lean) · [Verification receipt](receipts/README.md)

## Provenance

Chris Pang supplied the research direction, the marked-cut viewpoint, the 21,859 specimen, and the challenge to investigate the full conjecture. Hearthline assisted with the original derivations and the Lean formalization. The supplied [construction key](BUILD-KEY.md), [mathematical notes](docs/MARKED-CUTS.md), and [target pins and prior literature](TARGETS.md) retain their original wording and status at preparation. The [original public source snapshot](https://github.com/Grativy6/lean-collatz/commit/e4b8d6e04e49833266c36fe786a4b646fe6df311) preserves the pre-certificate files. [Project map](MAP.md)
