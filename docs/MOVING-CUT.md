# Let the target move

In the [direct test](DIRECT-SPECTRUM.md) the original target stayed
at time zero. Here it may take three ordinary Collatz steps. A
visitor must start at a smaller checkpoint (5 modulo 12), and at
their meeting it may have used **at most twelve more odd updates**
than the target. A halving costs no odd updates. Each path has its
own clock.

## One bit changes the third tick

**6,653** and **19,138,529** have the same remainder modulo 3^14.
The first admits a visitor at tick 3. The other has none through 3.
Both belong to the previously surviving parent grid.

| Original | First eligible target tick | Visitor | Visitor tick | Common value |
| ---: | ---: | ---: | ---: | ---: |
| 137 | 0 | 125 | 18 | 137 |
| 802,697 | 1 | 395,945 | 31 | 2,408,092 |
| 6,653 | 3 | 3,113 | 20 | 4,990 |
| 19,138,529 | None through 3 | | | |

The first clock is minimized. The other clock gives a witness.

```sh
python3 -B scripts/moving_cut.py --target 802697
python3 -B scripts/moving_cut.py --remainder 6653
python3 -B scripts/moving_cut.py --check
```

A reader that sees only n modulo m needs a multiple of **3^13**
to decide every tick-one question. By tick three it needs a multiple
of **8 · 3^13**. These are [necessary and sufficient](../CollatzMarks/MovingCut/Modulus.lean)
even on the surviving parents. Checkpoints already read 1 modulo 4,
so there is just one more binary choice. Any finite number of
ternary digits can leave opposite answers when this bit is absent.

## How the decisions are made

Let S halve an even input or send an odd one to (3x+1)/2. A visit
at target time i uses ordinary Collatz steps, counting the odd
step and the subsequent halving separately.

The old [inverse tree](../CollatzMarks/Across/Tree.lean) can also
test a shifted value x. Start its bookkeeping at b shortcut ticks
and a odd moves. It searches for a checkpoint p reaching x in
s shortcuts with h odd inputs, such that

    a+h ≤ 12    and    2^(b+s) < 3^(a+h).

[The scale proof](../CollatzMarks/MovingCut/Band.lean) shows this
test recovers exactly the comparison with the original n when
a ≤ 1 and

    2^b n ≤ 3^a (x+1) ≤ 2^b (n+1).

The proof handles small inputs separately. There is no size
threshold on n. Denote a successful test by R(b,a,x).

### Tick one

Remove trailing halvings after the visitor's last odd step. Its
odd input x must satisfy 3x+1 = 2^b (3n+1). The price limits b
to at most seven. Odd b fail modulo three. For b = 2, x = 4n+1
is divisible by three, impossible on a checkpoint's orbit.
The [three remaining tests](../CollatzMarks/MovingCut/One.lean)
are R(0,0,n), R(4,0,16n+5) and R(6,0,64n+21). The first is
exactly the direct question.

### Tick two

The value (3n+1)/2 exceeds n and is 2 modulo 3. It can only
be reached from its double. That is the preceding target value.
This halving buys no new meeting.

### Tick three

Write n = 4v+1. The new value is 3v+1. A visitor entering by
halving was already present at tick two. An entrance by an odd
step needs v odd, or equivalently n = 5 modulo 8.

Now put n = 5+12q, so v = 3q+1. The [two inverse shortcuts](../CollatzMarks/MovingCut/Three.lean)
leading to v reduce the new test to R(0,0,4+12q) or R(0,1,4q+1).
The second term has already spent an odd move. Split q into three
classes before entering its tree. [The digit proof](../CollatzMarks/MovingCut/Digits.lean)
accounts for that trit exactly once.

## What changed across the grid?

The denominator is the same 32,127,030 refined classes as in the
direct test. The original 44,070 parents have 729 refinements each.
The [checked counts](../CollatzMarks/MovingCut/Census.lean) use
unions, so multiple visitors or earlier meetings never count twice.

| Target deadline | Covered by then | Newly covered | Parents with a hit |
| ---: | ---: | ---: | ---: |
| 0 | 786,567 | 786,567 | 21,659 |
| 1 | 787,751 | 1,184 | 22,103 |
| 2 | 787,751 | 0 | 22,103 |
| 3 | 882,239 | 94,488 | 23,340 |

This leaves **31,244,791** classes. The bound of 591 covered
refinements per live parent still holds. The [external client](../checks/MovingCutClient.lean)
checks the differences, the worked examples and the resulting
obligation.

```sh
LEAN_NUM_THREADS=1 lake build CollatzMarks.MovingCut.Exit
lake env lean -DwarningAsError=true checks/MovingCutClient.lean
```

## Unresolved

A positive result excludes a least failing checkpoint. A negative
one leaves later ticks and larger allowances open. [Every parent](../CollatzMarks/MovingCut/Exit.lean)
still has at least one surviving refinement at every finite binary
depth when the earlier clock and price filters are included.
Proving that each fixed natural index eventually exits would settle
ordinary Collatz. The surviving index can vary with depth.
