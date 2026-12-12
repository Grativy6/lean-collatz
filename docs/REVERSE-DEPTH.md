# What does it cost to meet a smaller checkpoint?

Start at **236,201**. No smaller checkpoint ever reaches that number. Yet 42 steps later, the orbit meets the one from 8,417. It takes that smaller start just one step.

```text
T^41(236201) = 50504
T^42(236201) = 25252 = T(8417)
```

Here `T` halves an even number and sends an odd number to three times itself plus one. A checkpoint is a positive integer congruent to 5 modulo 12. Set `home(k) = 236201 + 4478976 k` for natural k.

**A direct ancestor** is a checkpoint `p < n` for which `T^j(p) = n`. **A meeting** allows `T^j(p) = T^i(n)`. Its cost counts odd updates on the companion’s j-step path from p. Both clocks count ordinary steps. A cap on odd updates leaves the number of halvings unrestricted.

## Why 42 really is first

Lean checks all 19,683 smaller checkpoints in 81 blocks of 243. For each one it tests the path to 1 or a strictly smaller checkpoint, checking each state against 50,504 before stopping. Strong induction extends the result over every later step. The 1, 4, 2 loop also avoids 50,504. A meeting at any time from 0 through 41 would lead the companion to 50,504. This rules out even a direct ancestor with unlimited reverse time. [First meeting proof](../CollatzMarks/FirstMeeting.lean)

## How much a remainder can tell us

Every row below has the same remainder 236,201 on division by 4,478,976. Every row meets a smaller checkpoint. Changing the question to *how cheaply a smaller checkpoint can reach the start itself* separates all four.

| k | Start | Minimum direct odd updates | Witness |
| ---: | ---: | ---: | --- |
| 0 | 236,201 | No direct route | First meeting at time 42 |
| 3,160 | 14,153,800,361 | 14 | 12,411,818,153 in 36 steps |
| 8,992 | 40,275,188,393 | 15 | 23,545,540,265 in 38 steps |
| 645 | 2,889,175,721 | 16 | 2,252,079,785 in 41 steps |

For **every k**, there is a direct route of cost at most 14 exactly when `k % 6561 = 3160`. Every such route uses 14 odd updates and 22 halvings. For any natural t take

```text
n = 14153800361 + 29386561536 t
p = 12411818153 + 25769803776 t
```

The marks from p to n are `[2,1,1,1,1,1,1,2,2,1,3,1,2,3]`. The proof projects the last seven marks to an orbit ending at 5. At most fourteen halvings leave just one projected source, 33. A bound on the total growth forces the first seven marks and hence the quotient congruence. This also rules out a route cheaper than 15 on the third row. [Exact classification](../CollatzMarks/ReverseMinimum.lean)

The [fourth-row client](../checks/Fourth.lean) rules out cost 15 separately. Its target is `19394321 + 200 × 3^15`. Removing that last term from the endpoint of a fifteen-mark path removes `200 × 2^S` from its source, where S counts halvings. At 24 halvings that amount already exceeds the start. Only the words with at most 23 halvings remain, and Lean rules them out by exact reverse search.

Every arithmetic progression of quotient indices with positive step contains an entire subprogression of direct successes. Pick any positive modulus and keep the same remainder as k = 0. Some of those successes require arbitrarily many odd moves even with that extra information. Thus **no fixed modulus decides direct ancestry**. The bounded question above has a different answer. [Projection and separation](../CollatzMarks/ReverseTwins.lean) · [Ternary construction](../CollatzMarks/DeepAncestors.lean) · [Ordinary clocks](../CollatzMarks/ReverseDepth.lean)

## Any exact cost from ten upward

For every integer **C ≥ 10**, Lean constructs an infinite arithmetic progression of indices and one forward time i shared across that progression. For each start n there, the following statements hold.

- The path through time i avoids 1. At time i it is at an odd number y above n.
- A smaller checkpoint reaches y using exactly C odd updates.
- Any smaller checkpoint reaching **any point** from time 0 through i must use at least C odd updates. Its ordinary clock can be as long as needed.

The first member can be chosen arbitrarily large and in the component of any specified positive target. Taking 1 gives a convergent first member. Membership of the other terms in that same component is a separate question.

### Why the cheaper paths fail

Write `C = L + 10`. After the first three ordinary steps, prescribe a long run of marks equal to one followed by a single mark `J = 2 × 3^(L+9) + 1`. Balance the run length so that the endpoint is high but a smaller witness still fits. The exit leaves exactly C factors of three in `y + 1`.

A shorter companion path to y needs **five extra halvings** beyond one per odd update. To see the constraint, strip off its final one-cuts. While the endpoint is minus one modulo nine, even marks are impossible. A mark of three would give a predecessor divisible by three, which neither a checkpoint nor the result of an odd update can be. A mark of five would require a preceding mark, and the initial checkpoint already costs at least one extra halving. This loss of a factor of at least 32 puts y out of reach at any cheaper price. [Divisibility and height](../CollatzMarks/Excess.lean)

Congruences exclude early meetings. The rest of the rising run is too high. Once the last block of halvings starts, any earlier arrival in that block would carry through to y at zero extra odd cost. The two examples below happen to take the same ordinary time on the companion’s side.

| Minimum odd updates | Bits in n | Forward steps i | Companion steps j |
| ---: | ---: | ---: | ---: |
| 10 | 106,753 | 173,967 | 24 |
| 11 | 320,087 | 521,887 | 24 |

[ExactWindow and exact_progression](../CollatzMarks/MovingWindow.lean) · [Integer replay of the two examples](../scripts/check_reverse.py)

The lower bound stops at time i. A later meeting may be cheaper. These families leave the count of **44,074** surviving parent addresses unchanged. What remains open is to force a visit to 1 or a smaller companion for every candidate. [Previous reduction](AFTER-SEVEN.md)

## Replay

From the project root with the pinned toolchain and dependencies installed, run

```sh
python3 scripts/verify.py
lake env lean -DwarningAsError=true checks/Fourth.lean
python3 scripts/check_reverse.py
```

On first setup, add `--fetch-cache` to the first command. The main audit covers 226 named declarations. The separate fourth-row client checks the extra minimum. The Python examples replay concrete paths with integer arithmetic. The universal cost bounds are in Lean. The [optional compatibility client](../checks/AgainstUpstream.lean) expands both clocks against the pinned ordinary step.

Christopher D. Pang asked whether reversing as many odd steps as necessary could exclude the whole address. Hearthline coordinated the proof. A parallel investigation found the projection to five and independently calculated the fourteen-mark family. Another supplied the rising run and moving exit. The coordinator proved the exact minimum through a narrower family of windows. The fourth start came from testing the limits of a one-bit decoder in the APCI project.
