# Three first meetings on the same parity record

Choose any finite number of shortcut input parities. Three arbitrarily
large starts can agree on every one. Ask when each original path can
first meet a smaller checkpoint. The allowance tells the smaller path
how many extra odd steps it may use at that meeting.

| Index t modulo 243 | First at allowance 6 | First at allowance 11 | Smaller path's clock at allowance 11 |
| ---: | ---: | ---: | ---: |
| 53 | 415 | 3 | 31 |
| 150 | 415 | 19 | 47 |
| 129 | 415 | 415 | 430 |
| 137 | 415 | 415 | 430 |

These rows use the specific binary class below. The first three
are the [three-clock theorem](../checks/AllowanceClient.lean).
The [fourth row and every remaining residue](FULL-158.md) now have an exact first time on this binary class.
[Run the comparison](../scripts/allowance.py) with plain Python.

```sh
python3 -B scripts/allowance.py --length 137
python3 -B scripts/allowance.py --check
python3 -B scripts/side_step.py --rises 158 --allow 7
LEAN_NUM_THREADS=1 lake build CollatzMarks.Allowance.Precision
lake env lean -DwarningAsError=true checks/AllowanceClient.lean
```

## Who can get there first?

The start is n(t) = 852989 + 8957952t. An eligible checkpoint p is
smaller than n(t) and is 5 modulo 12. A meeting by h requires ordinary
clocks i ≤ h and j such that T^i(n(t)) = T^j(p). The odd count on the
second path may exceed the first by at most the allowance. There is
no time limit on j. A shortcut takes an odd step and its forced
halving together, or a single halving at an even input.

For **every** natural t the [first twenty steps](../CollatzMarks/Allowance/Early.lean)
have an exact classification. No meeting is available through 20 with
ten extra odds or fewer. At eleven, precisely two classes get one.
Write t = 243q + r. Both visitors have stride 1610612736 in q.

| r | Smaller checkpoint | Odd counts at the meeting | Ordinary clocks |
| ---: | --- | --- | --- |
| 53 | 351917033 + 1610612736q | 1 and 12 | 3 and 31 |
| 150 | 994836521 + 1610612736q | 8 and 19 | 19 and 47 |

Extend any earlier meeting to the original's step 19. From there a
[reverse search](../CollatzMarks/Allowance/Branch.lean) follows both
possible predecessors. It splits the index into three classes only
when the next inverse needs a new ternary digit. Each split preserves
the clocks. The [accepted leaves](../CollatzMarks/Allowance/Leaves.lean)
have exactly the two forms above and spend all 19 odds by the cut.
[Forward replay](../CollatzMarks/Allowance/Offers.lean) checks the two
visitors and rules out entry one step earlier. Step 20 cannot admit a
new one. Its value exceeds the original and is 2 modulo 3, so any
incoming path must have just halved the step-19 value.

## When a bigger allowance cannot buy an earlier visit

Let A be the [index of the 158-rise example](FIRST-415.md). For
any k ≥ 0, choose t with

    t = A modulo 2^238
    3^k divides 32t + 3.

At allowance 6+k the first meeting is **415**. Exactly one eligible
checkpoint can arrive by then. It is 599081 + 6291456t at its own
clock 430, spending 172 odd moves against 166. This includes every
index returned by the 158-rise generator for its requested allowance.
The [complete rule](../CollatzMarks/Allowance/Meeting.lean) also treats
the opposite bit, where the exclusion lasts through 415. The condition
on t depends on the allowance. It gives no unlimited budget on a single
fixed start.

Here is what lets the proof handle growing budgets.

1. Suppose an arrival used more than 172 odd updates at either of the
   even cuts surrounding 415. The [mirrored path](../CollatzMarks/Allowance/Lift.lean)
   accounts for 158 of them. The remaining prefix must use at least 15.
2. Set Q = 2187(32t+3). The prefix ends at a value LQ+b. Enough
   factors of three allow the [projection](../CollatzMarks/Allowance/Project.lean)
   to subtract the variable part while preserving the prefix's odd
   count and the checkpoint residue. Only 1,099 small starts remain.
3. A [mirror length v ≥ 163](../CollatzMarks/Allowance/High.lean)
   forces b ≥ 675679. The [checked small traces](../CollatzMarks/Allowance/Trace.lean)
   all stay below that bound. At shorter lengths the two earlier
   terminal calculations leave only offsets 7 and 13.
4. [One or two steps back](../CollatzMarks/Allowance/Low.lean) make
   the short entrances integral. The only surviving value, 75086,
   requires projected start 9257 at shortcut 16. Its 12 odd updates
   plus two more give 14. That contradicts the required 15.

Consequently every qualifying visit through the deadline was already
affordable at six. The [earlier uniqueness proof](FIRST-415.md) applies.

## What a remainder must preserve

For the table, choose the index equal to A modulo a sufficiently large
power of two, and independently choose its residue modulo 243. The
[construction](../CollatzMarks/Allowance/Three.lean) works at every
finite precision. In particular 129 is the unique residue satisfying
243 ∣ 32t+3. The first two rows show why dropping that condition can
change the answer.

If the only reading is the **original start n(t) modulo m**, the
following are [necessary and sufficient](../CollatzMarks/Allowance/Precision.lean)
for a receiver that knows which question and domain apply.

| Question | Domain | Requirement on m |
| --- | --- | --- |
| Every deadline through 20 at every allowance through 11 | All t | 3^12 divides m |
| By step 415 at allowance 6+k | t agrees with A modulo 2^237 and 3^k divides 32t+3 | 2^250 divides m |
| Both, with each domain supplied | As above | 3^12 times 2^250 divides m |

The factors include those already in the stride 8957952 = 2^12 · 3^7.
At an insufficient modulus for the second question, [every reachable
reading](../CollatzMarks/Allowance/Modulus.lean) has an arbitrarily
large counterpart with the opposite answer. These are results about
remainder encodings. A sender who can compute an answer could send
just one bit for a yes-or-no question.

## Unresolved

The [complete rule through eleven](FULL-158.md) removes the ternary
restriction for that budget range. [Twelve](TWELVE.md) needs one
more ternary digit. At higher allowances, a general
answer without the tag remains open. The 44,070 parent addresses and
the unrestricted Collatz question remain.
