# Three targets for a whole progression

This page concerns the original U, E, O and T alphabet. [The J extension](WHICH-DIGIT.md) admits another way to qualify for the third target.

Suppose one word accepted by the original [relay checker](../CollatzMarks/Mixed/Relay.lean) works on an arithmetic progression A·q + b. Can we choose a short replacement **before** seeing q?

**Yes.** The [one-word theorem](../CollatzMarks/Mixed/Word.lean) needs at most one switch. It keeps the same slope and intercept at the start and can choose a different smaller endpoint. The earlier [clock result](CLOCK-ORDER.md) preserved the specified split times for live sites. Here we can change the schedule and must serve the whole progression, including early exits.

## Three tests

Take shortcuts U from the starting line k while its stride is even. For A > 0 this terminates at a line z with odd stride. Its members have varying parity. Any two uniformly connected lines reach the same [terminal line](../CollatzMarks/Mixed/Terminal.lean).

Read each entry below as a line in the same parameter. A sender must have a positive intercept below b and a stride at most A. A switch site must have intercept at least 2 and below 2b, and stride at most 2A.

| Target for the smaller sender | Extra condition on a switch site |
| --- | --- |
| z | None |
| 3z + 2 | A site reaches z by odd shortcuts alone |
| 3z + 1 | A site reaches 2z by odd shortcuts alone |

Zero odd shortcuts are allowed. [Classification](../CollatzMarks/Mixed/Targets.lean) proves that at least one row works exactly when some accepted word exists, regardless of length or switch count. The shifted rows require **both** a site and a sender.

## Why the search ends

* In the [affine graph](../CollatzMarks/Mixed/Rays.lean), one shortcut takes 2p to p or 2p+1 to 3p+2. The latter output is the switch S(p). A [run of odd steps](../CollatzMarks/Mixed/OddRun.lean) can carry a parent line back from its endpoint.
* Track a switched line S(x) beside x. [Forward](../CollatzMarks/Mixed/Forward.lean) leaves four possibilities. A smaller parent works, the ordinary paths merge, or the current pair has the shape (u,3u+2) or (u,3u+1). The last shape occurs just after an even step.
* At a meeting, [the incoming path](../CollatzMarks/Mixed/Adjacent.lean) either consists entirely of odd shortcuts or has a first halving. Splitting there removes a switch or produces a smaller line. [Repeated removal](../CollatzMarks/Mixed/Once.lean) and [writing the letters back](../CollatzMarks/Mixed/Leg.lean) give a word the original checker accepts.
* Any i consecutive forward steps require 2ⁱ to divide the input stride. Every inverse path is a forward path read the other way. A switch triples the stride, preserving its factors of two. With integer logarithms this gives a complete length bound of 2·(log₂ A + log₂ (2A)) + 1. When A = 2¹⁸·3⁷ this is 119 letters.

## A negative answer with a precise meaning

[The receiving file](../checks/WordClient.lean) proves that **no** word works on 4q + 3. Its terminal line is 9q + 8. Every allowed smaller sender has terminal stride below 9, which rules out all three targets. Yet the first member, 3, reaches 1 in seven ordinary steps. This excludes a uniform certificate in one language. Finer progressions and other methods remain available.

Run `lake build CollatzMarks CollatzMarks.Audit` followed by `lake env lean -DwarningAsError=true checks/WordClient.lean`. The [earlier numerical upper bound](RELAY.md) remains 5,084,044 labels per period. Whether one can force a smaller meeting for every surviving input remains open.
