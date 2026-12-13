# When the first meeting moves from 31 to 3

Two starts can agree on **as many shortcut parities as you ask for**
and have different first meetings with a smaller checkpoint. One
additional base-three digit of the start resolves this example.

A checkpoint is a positive integer congruent to 5 modulo 12. A
meeting has two ordinary clocks. If the original reaches a value in
i steps and the smaller checkpoint reaches it in j steps, we say the
meeting is at i. The allowance is how many more odd updates the
checkpoint may spend than the original has spent by then. There is
no cap on the number of halvings. A shortcut combines an odd update
with its compulsory halving, or simply halves an even input.

## Try the two families

Add any nonnegative multiple of 53,496,602,689,536 to either start.
The multiples may be chosen independently.

| Original start | Modulo 2,187 | Modulo 6,561 | First at allowance 0 through 11 | First at allowance 12 |
| ---: | ---: | ---: | ---: | ---: |
| 1,825,102,951,421 | 59 | 4,433 | 31 | **3** |
| 25,748,137,899,005 | 59 | 59 | 31 | **31** |

The first example reaches 1,368,827,213,566 in three steps, spending
one odd update. The checkpoint 900,268,869,161 reaches that value
in 33 steps, spending thirteen. The difference is twelve. With one
less allowed, no qualifying checkpoint reaches any point of the
original path through step 30. At step 31 the original reaches
308,333,885,704, one ordinary step from 102,777,961,901.

The [two progressions](../CollatzMarks/Side/Twins.lean) and
[deadline answers](../CollatzMarks/Side/Answers.lean) include
the lower bounds. [The inverse test](../CollatzMarks/Side/Costs.lean)
only stops a branch when arithmetic rules it out. Reaching the
recursion limit makes the certificate fail.

## How little has to travel?

For this pair of families, a residue modulo a positive integer m
determines every deadline answer through allowance twelve **if and
only if 6,561 divides m**. If m lacks a factor of 3 in that eighth
position, there are arbitrarily large representatives of the second
family agreeing with the very first representative of the first
family modulo m. They disagree at allowance twelve, deadline three.
In particular m can be any power of two. The [parity theorem](../CollatzMarks/Carry.lean)
converts this to equal finite shortcut parity sequences.

The [exact modulus proof](../CollatzMarks/Side/Modulus.lean)
also gives a one-bit encoding on these families. Record whether the
remainder modulo 6,561 is 4,433. The bit is unnecessary at allowances
zero through eleven. This result concerns a declared question and
domain. It does not say the entire orbit can be reconstructed from
that bit, or that the parity sequences coincide forever.

## Where the comparison came from

On address 852,989 modulo 4,478,976 the odd-index half has a
[uniform return](../CollatzMarks/Side/Entry.lean) after 21 versus
36 ordinary steps. For the even-index half put

    n = 852989 + 8957952t = 13181 + 128q
    q = 6561 + 69984t
    x = 1366328 + 14348907t
    32(x + 1) = 675807 + 6561q.

At step 20 the original is at x, with eight odd updates. Suppose
2^r divides x + 1. The next r pairs are odd updates followed by
halvings. If 3^(d+1) divides q, **no** smaller checkpoint meets
the original by step 20 + 2r within allowance d. This applies with
d = 6 for every t, including r = 0.

The [selection rule](../CollatzMarks/Side/Select.lean) adds a binary
condition ensuring a long enough drop and a ternary condition
fixing the desired allowance. Both can be imposed at once, and every
lift of the resulting class works. For r ≥ 3, the exclusion extends
four more ordinary steps. By step 22 + 4r the original itself reaches
a [smaller checkpoint](../CollatzMarks/Side/Landing.lean).

| Rises r in the selected class | Conclusion for the chosen allowance, at least six |
| ---: | --- |
| 3 through 10 | First meeting at 20 + 2r + 5. One ordinary step suffices for the partner. |
| 11 | First meeting at 47. The one-step partner is larger than the start. A smaller partner takes 62 ordinary steps. |
| 12 and above | No meeting through 20 + 2r + 4. A smaller checkpoint occurs by 22 + 4r. See the sharper table at allowance six below. |

At r = 3, step 27 has a one-move visitor congruent to **1** modulo
12. Counting it as a checkpoint would change the question. At r = 11,
the [replacement](../CollatzMarks/Side/Eleven.lean) comes from the
projected start 9,257. The original spends 19 odd updates and the
partner 25. At step 47 the [exact extra cost](../CollatzMarks/Side/Switch.lean)
is six. [Every qualifying partner](../CollatzMarks/Side/Answers.lean)
there with at most 25 odd updates takes at least 62 ordinary steps.

## Why the earlier clocks fail

Let y be the value at the top of the rise. The only possible new
entrance during the first four halvings leads back to a state z
with 3z + 2 = y. [Ordinary predecessors](../CollatzMarks/Side/Fall.lean)
reduce the problem to two targets, y itself and this side entrance.

If a shortcut segment from p has a odd and e even inputs and ends at
v, its [offset](../CollatzMarks/Side/Bound.lean) satisfies

    3^a (p + 1) ≤ 2^(a+e) (v + 1) ≤ 3^a (p + 2^e).

For either target the path must have at least r + 7 shortcuts.
The [top calculation](../CollatzMarks/Side/Length.lean) and
[side calculation](../CollatzMarks/Side/Longer.lean) use the first
two compulsory moves of a checkpoint in shortcut time. Align the
last r + 5 shortcuts with the target. The remaining prefix has at
least two steps, so translating its start by a multiple of its
dyadic stride preserves the residue modulo four. The divisibility
of q supplies the factor of three that preserves the checkpoint.

For c = 27 at the top and c = 9 at the other entrance, any cheap
visitor projects to a checkpoint at most 13,181. Some value w on
its shortcut orbit must satisfy

    6561(w + 1) ≤ 3^e c · 675807 ≤ 6561(w + 2^e),

where e counts the even inputs in the aligned suffix. The
[finite check](../CollatzMarks/Side/Trace.lean) follows 1,099
checkpoints to the terminal loop. It retains the exceptional
values 2,780, 25,028 and 75,086. The [local bits](../CollatzMarks/Side/Boundary.lean)
exclude two of them. The [slope comparison](../CollatzMarks/Side/Projection.lean)
at 25,028 returns the original start itself.

The [later investigation](CLOCK-GAP.md) classifies the first twelve halvings for all selected rise lengths at allowance six. It also proves why the 9257 partner takes fifteen extra ordinary steps.

## Six more rows

At allowance six the first meeting can move **earlier** with a
longer initial rise. The smaller partner may take more ordinary
steps than the original. Each row covers every lift of the selected
index class.

| Rises | First original step | Partner steps | Original odd moves | Partner odd moves |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 51 | 7 | 20 | 3 |
| 13 | 57 | 1 | 21 | 1 |
| 14 | 59 | 1 | 22 | 1 |
| 15 | 57 | 72 | 23 | 29 |
| 16 | 63 | 1 | 24 | 1 |
| 17 | 61 | 76 | 25 | 31 |

The [affine checker](../CollatzMarks/Side/Table.lean) follows
both paths through their penultimate values. A final odd step on
the partner's clock joins a halving on the original clock. The
reverse cost tree excludes every earlier point in each row.
[The six certificates](../CollatzMarks/Side/Entries.lean) are
reduced in Lean. The [client](../checks/SideClient.lean) applies
the result to every member of the original congruence.

With a larger allowance the same pair still meets. The program
prints the witnessed time and leaves the minimum open for that
request. Try the same start at lift zero with allowances six and
seven.

```sh
python3 -B scripts/side_step.py --rises 15 --allow 6
python3 -B scripts/side_step.py --rises 15 --allow 7
```

## Replay

```sh
python3 -B scripts/side_step.py --rises 3 --allow 137
python3 -B scripts/side_step.py --rises 11
python3 -B scripts/side_step.py --rises 12
python3 -B scripts/side_step.py --check
lake build CollatzMarks.Side.Entries
lake env lean -DwarningAsError=true checks/SideClient.lean
```

The [reader](../scripts/side_step.py) walks the ordinary witnesses.
Its independent controls compare finite reverse searches and the
projected trajectories. The [Lean client](../checks/SideClient.lean)
uses the theorems for lower bounds and unbounded families.

## Unresolved

[Every prescribed pair of finite search clocks can miss](../CollatzMarks/Side/Address.lean)
even on arbitrarily large convergent examples with a guaranteed
later drop. The selected classes can also be put in the component of
any positive target. Knowing that they reach a smaller checkpoint
does not establish convergence of that checkpoint without a further
argument. The entire even-index family is still open. No additional
whole address has been removed from the 44,070.
