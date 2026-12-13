# What if the visitor climbs for a different length?

Use the ordinary Collatz step. Fix k ≥ 2, u positive and
n = 8^k u − 5. A guest of length s starts at p = 2^s u − 1.
Consider **every** s ≥ 0 with 0 < p < n. At a meeting, count the
guest only if it has used at most as many odd moves as the original.
Its halving count and total time have no preset bound.

On the missed reading 3^(2k−1)u ≡ 95 modulo 128 from
[the earlier bridge](BRIDGE.md), **no length works through step
5k+9**. [Proof including the one small exception to the height
estimate](../CollatzMarks/Climbs/Miss.lean)

Some lengths work later. The following example changes just the
guest's initial climb. Run `python3 -B scripts/read_climbs.py 23 4933`.

| Role | Start | Ordinary steps | Odd moves |
| --- | ---: | ---: | ---: |
| Original | 2,911,929,232,499,494,979,895,291 | 130 | 49 |
| Length 43 | 43,391,126,878,552,063 | 104 | 49 |
| Length 44 | 86,782,253,757,104,127 | 105 | 49 |

All reach 288,199,118,919,588,933,952,120. No start of this form can
join by step 129 at this allowance. These are the only two lengths
and the only qualifying guest clocks at step 130. The old length,
45, misses. [Receiving proof](../checks/ClimbClient.lean)

## The reader

Let H be the exact exponent of two dividing 3^(2k+2)u − 5, and
q the remaining odd factor. On this branch H ≥ 7. At time 5k+H+2
the original reaches q. The next tick takes it to 3q+1.
[Ordinary clock calculation](../CollatzMarks/Climbs/Site.lean)

A guest first performs s odd moves, each with its compulsory
halving, to reach 3^s u − 1. Let b count the additional odd moves.
For the next tick, the complete classification assumes

* 4·4^H < 3^(2k+2)u, and
* u does not divide 3(2^H − 5).

The first condition separates the possible rates of growth. The
second excludes a guest arriving during its initial climb.
[The exact statement](../CollatzMarks/Climbs/Exact.lean) gives

    s + b = 2k+3,    0 ≤ b ≤ H,    guest clock = s + 2k+3 + H.

Test only b = 0 through H. Each b prescribes one input residue
modulo 2^(H+1) because 3 is invertible there. The reader checks
H shortcuts starting from half of that residue rounded down.
[Why the clock is forced](../CollatzMarks/Climbs/Lock.lean) ·
[Conversion to shortcuts](../CollatzMarks/Climbs/Compress.lean) ·
[Proof of the residue calculation](../CollatzMarks/Climbs/Reader.lean)

A positive test gives a meeting even without the two extra
conditions, provided s = 2k+3−b is nonnegative and below 3k.
The script labels this weaker scope explicitly. A missing entry
outside the complete scope leaves that possibility open.

| H | Accepted b before checking s |
| ---: | --- |
| 7–11 | None |
| 12 | 5, 6 |
| 13–15 | None |
| 16 | 7, 8 |
| 34 | 13, 14, 15, 16 |
| 94 | 29, 30, 43, 44 |
| 208 | 97, 98, 103, 104, 109, 110, 111, 112 |

The general [pair law](../CollatzMarks/Climbs/Pairs.lean) says
2j+1 and 2j+2 pass together. Zero never passes. Two adjacent
climb lengths correspond to p and 2p+1. Their paths have
already joined when the final comparison is made. Clipping
to nonnegative, smaller starts can remove one member of a pair.

[The example at k = 137](../CollatzMarks/Climbs/Examples.lean)
has eight lengths in three groups. For H = 208 they are
165–168, 173–174 and 179–180. Their first qualifying original
tick is 896. The hypotheses are realizable above every floor,
with prescribed ternary digits in every positive orbit component.
[Construction and reduction](../CollatzMarks/Climbs/Realize.lean)

## Back to 236,201

Write N(t) = 236201 + 4478976t. At step 19 it reaches
x = 4540211 + 86093442t. Now treat x as the original start of
the calculation above. For H = 12 and every k ≥ 4, exactly one
index residue modulo 2^(3k+12) supplies the exit.

Every start in each of those subfamilies meets a strictly smaller
checkpoint congruent to 5 modulo 12. One member p of the guest
pair reads 1 modulo 3, so 4p+1 is a checkpoint and needs just two
extra steps. The size comparison is against N(t) itself.
[Address test](../CollatzMarks/Climbs/Home.lean) ·
[Checkpoint conversion](../CollatzMarks/Climbs/Checkpoint.lean) ·
[Uniform proof](../CollatzMarks/Climbs/Twelve.lean)

| k | Index residue | Modulus | Example N | Smaller checkpoint | Clocks |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1,339,236 | 2²⁴ | 5,998,406,138,537 | 3,603,107,544,701 | 54 and 30 |
| 7 | 3,130,427,236 | 2³³ | 14,021,108,460,026,537 | 2,105,541,060,018,173 | 69 and 43 |

The k = 4 row overlaps the new [prefix screen](PREFIXES.md)
completely. The k = 7 row removes additional cases. No whole
parent address has been removed. The unrestricted conjecture
and later meetings beyond each stated cutoff remain open.
