# A smaller checkpoint in six moves

The original and its companion can meet **before the original drops**. The next odd reading tells us how to find the companion by arithmetic.

Try `python3 -B scripts/short_return.py --start 197164135 --window 51`. In the ordinary rule an even number halves and an odd number triples and adds one. Here is the whole smaller path through the next odd reading.

```text
189705257 → 569115772 → 284557886 → 142278943
          → 426836830 → 213418415 → 640255246 → 320127623
```

The original reaches **640,255,246** at step 50. The smaller number reaches it at step 6. A one-step search misses. The only one-step parents are 213,418,415 and 1,280,510,492, both too large. The marked sender is 5 modulo 12. Read the numbers of halvings after each odd update to the next odd number and you get **2, 1, 1**.

## Read any odd observation

Let `n` be the original start and `y ≥ n` an odd value on its path. Suppose we want a smaller `p` equal to 5 modulo 12 that reaches `y` using at most three odd updates. Halvings have no separate limit. [The complete test](../CollatzMarks/ShortReturn/Patterns.lean) is as follows.

| Halvings | Congruence and size | Recovered p | Ordinary steps to y |
| --- | --- | --- | ---: |
| 2, 1 | y ≡ 20 mod 27 and 8y < 9n + 7 | (8y − 7) / 9 | 5 |
| 2, 1, 1 | y ≡ 71 mod 81 and 16y < 27n + 29 | (16y − 29) / 27 | 7 |

The first odd update forces at least two halvings, every subsequent one at least one. Too many halvings put the endpoint below the starting checkpoint. Lean proves necessity, sufficiency and uniqueness of the sender and time in this budget. The two rows are disjoint. The last step to y is a halving, so the second row can already meet the original at 2y in six moves when y is observed at positive time.

[A signal](../CollatzMarks/ShortReturn/Alert.lean) at an odd observation is any of the following.

* The value is below n.
* A smaller positive number prime to three reaches 2y in one step. For y ≥ n this requires y ≡ 2 or 8 mod 9 and 2y < 3n + 1.
* Either row of the table applies.

A least failing start among positive numbers prime to three cannot produce a signal. The one-step parent need not carry the checkpoint mark. The reader reports the two tests separately. It can also inspect step zero, where the question is about a predecessor of 2y, even if the original has yet to visit 2y.

## How long can the older test wait?

[Two progressions](../CollatzMarks/ShortReturn/Ray.lean) use z ≥ 0. Here T is the ordinary step. Both rows satisfy T^i(n) = T^6(p) = 2y and T^(i+1)(n) = y. That corner is the only intersection of the two indicated prefixes, including both starting points.

| n | p | i | Is any one-step parent of 2y smaller than n? |
| --- | --- | ---: | --- |
| 63,605,863 + 67,108,864z | 48,355,241 + 51,018,336z | 40 | Yes |
| 197,164,135 + 4,294,967,296z | 189,705,257 + 4,132,485,216z | 50 | No |

On each line restrict n further to 1,819 modulo 2,187. The [one-or-two-group minimum](../CollatzMarks/HistoryPrice/Gate.lean) first comes in below n at group 8 or 10 respectively, counting from group 1. The preceding group observes y. [Price](../CollatzMarks/ShortReturn/Price.lean) proves this comparison. The older test can see the short companion at the next group because two grouped moves from p equal one from y.

For any finite screen depth, wait D and lower bound, [arbitrary_wait](../CollatzMarks/ShortReturn/Rescue.lean) gives an n above that bound in **each** restricted line, passing the screen, reaching 1 and getting no saving at any depth of the [six-family earlier search](NOTHING-YET.md). Through ordinary step i + 1 + 2D there is no dip below n and [exactly one signal](../CollatzMarks/ShortReturn/Silence.lean), at i + 1. The first successful grouped comparison costs at least i + 3 + 2D ordinary steps of the original.

The construction [chooses high binary digits](../CollatzMarks/ShortReturn/Select.lean) to make y + 1 divisible by a large power of two. The next grouped step then contains a long rising run. The ternary condition keeps the earlier search closed. Different requested waits can give different n. The comparison measures mathematical clocks, not wall time.

## Where the proof still has to go

[Outlast](../CollatzMarks/ShortReturn/Control.lean) proves a matching limit. For **any fixed ordinary window** and screen depth there are arbitrarily large convergent starts that pass the screen, never save in the six-family search and show no dip, no signal and no cheaper one-or-two-group result inside the window. Thus no constant window settles this route.

[Reduced target](../CollatzMarks/ShortReturn/Rescue.lean) gives an equivalence to ordinary Collatz. Among retained starts with no six-family saving ever and no signal in a chosen window, the one-or-two-group price must eventually fall below the original. The window can depend on the input. **That last universal implication is open.**

## Replay

```sh
python3 -B scripts/short_return.py
python3 -B scripts/short_return.py --start 7498855 --window 53
python3 -B scripts/short_return.py --start 7498855 --window 54
python3 -B scripts/short_return.py --check
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/ShortClock.lean
```

[The small client](../checks/ShortClock.lean) checks specific witnesses for 7,498,855 and both progressions. The smaller unit reaches 18,263,398 when the original has taken 53 steps. The test reads the following odd number at 54. The finite Python controls independently enumerate small marked sources. [Upstream comparison](../checks/AgainstUpstream.lean) checks the reduction against the pinned ordinary statement.

The progression argument reuses Room A’s two-point method for grouped clocks. Room B’s finite rectangle argument isolates the first common point of the two prefixes. Hearthline integrated them for Chris Pang on 12 December 2026.
