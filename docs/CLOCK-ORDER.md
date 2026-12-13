# Which switch can stay?

Start at **897**. Both routes use seven shortcut ticks forward and twelve backward. The order decides which switch can carry the route alone.

| Sites | Changes between sites | Running score | Only site that works |
| --- | --- | --- | --- |
| 897, 559, 1063 | −12, +7 | 0, −12, −5 | 897 |
| 897, 569, 1065 | +7, −12 | 0, 7, −5 | 569 |

The shortcut U halves an even number and sends an odd n to (3n+1)/2. Write S(x) = 3x+2. To move from site x to the next site y, first switch from x to S(x), then use a pair (i,j) witnessing Uⁱ(S(x)) = Uʲ(y). The final destination is S of the last site. The change on that link is i−j.

Try the first row. U¹²(559) = 2693 = S(897) and U⁷(S(559)) = 1063. Combining (0,12) with (7,0) leaves (0,5). Five steps from S(1063) reach 2693. Keeping just the switch at 897 works. Erasing it would require 897 = 2693.

In the second row U⁷(S(897)) = 569 and U¹²(1065) = 1709 = S(569). The combined pair is (7,12). The two readings without any switch would be 569 and 1709. The middle switch connects exactly those values.

[Order.lean](../CollatzMarks/Mixed/Order.lean) proves both rows for every natural q. Add 6,718,464q to both first sites, 4,194,304q and 4,251,528q to their respective middle sites, and 7,962,624q to both last sites. The endpoints in the table stay two apart. All six sites lie between the first row's middle site and twice that value, excluding the upper endpoint.

## Why one is enough

A site is live if it is odd and its first even shortcut value is 2 modulo 4. Otherwise the ordinary path meets that of its integer half. Where the site is at least two and below twice the starting value, this half is a smaller positive partner. [Live test and half exit](../CollatzMarks/Mixed/Phase.lean).

The two readings at a live switch, advanced together, can be equal or have the form (u,3u+2) or (u,3u+1). The extra residue conditions in [Alignment](../CollatzMarks/Mixed/Alignment.lean) prevent two unequal pairs from lining up end to start. Thus if Uⁱ(S(x)) = Uʲ(y) for live x and y, one may erase at least one switch using that same pair of clocks. [Phase.normal](../CollatzMarks/Mixed/Chain.lean) extends this to every finite chain of shortcut meetings and live switches, with any allowed set of sites.

## Which one?

If all sites lie in a common band k ≤ x < 2k, [Timing](../CollatzMarks/Mixed/Timing.lean) lets the clocks decide. For i ≥ j erase the earlier switch. For i ≤ j erase the later one. An unsynchronized trajectory is still rising or one step beyond. A trajectory which already synchronized has spent at least one halving. Catching a rise at the wrong clock order would require a factor of three in height, outside this band. The last unmatched readings have unique predecessors.

[Peak](../CollatzMarks/Mixed/Peak.lean) starts the score at zero, adds i−j at each link, and keeps the last site attaining the maximum. The exact split uses the combined clocks on each side of that site. [Winner](../CollatzMarks/Mixed/Winner.lean) proves uniqueness whenever direct erasure fails. If two sites work separately, the readings in the intervening chain are squeezed to equality at the combined clocks. [The shorter comparison proof](../CollatzMarks/Mixed/Unique.lean) uses only the first site's two contacts and the later site's incoming one.

## Scope and replay

[Prefix](../CollatzMarks/Mixed/Prefix.lean) connects the result to the [executable checker](../CollatzMarks/Mixed/Relay.lean). Each accepted word, evaluated at a particular lift, has a prefix with a smaller positive endpoint or a usable half exit, reachable through meetings and at most one live switch. [Bypass](../CollatzMarks/Mixed/Bypass.lean) also gives a literal same-length replacement for a surviving stretch of inverse steps. Its [suffix test](../CollatzMarks/Mixed/Suffix.lean) reads just parity and one additional bit.

A switch counts as zero in the supplied shortcut schedule. Expanding its meeting takes time in ordinary Collatz steps. These are exact schedule results, with no assertion about first contact. The prefix and site can vary with the lift. The later [three-target result](THREE-TARGETS.md) gives one uniform word with at most one switch, allowing different clocks. This calculation leaves the [previous census](RELAY.md) unchanged.

Run `lake build CollatzMarks CollatzMarks.Audit` and `lake env lean -DwarningAsError=true checks/PhaseClient.lean`. The [client](../checks/PhaseClient.lean) reuses the progression 19,455 modulo 262,144, checks a middle-only route and rejects 15 as a live switch.
