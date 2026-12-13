# Four whole addresses and the next trit

A **checkpoint** is a positive integer congruent to 5 modulo 12. If
two Collatz paths meet, their futures agree from that point onward.
So if n were the least checkpoint that never reaches 1, no smaller
checkpoint could meet it. The two paths may take different amounts
of time. A meeting alone leaves the common future open.

## Which whole addresses came off the grid?

The earlier [split covers](AFTER-SEVEN.md) left 44,074 addresses
modulo 4,478,976. For **every** nonnegative j, each entry in this
table plus 4,478,976j has a strictly smaller checkpoint partner.

| Address | Modulo 2048 | Modulo 2187 | Routes in the second check |
| ---: | ---: | ---: | ---: |
| 680,153 | 217 | 2183 | 13 |
| 1,502,465 | 1281 | 2183 | 13 |
| 1,632,593 | 337 | 1091 | 14 |
| 4,249,337 | 1785 | 2183 | 15 |

[Lean](../CollatzMarks/LocalFloor/Families.lean) handles a few
binary branches directly. On the rest, a short path connects n to
w − 1 with w = 3(n + 4) or w = 2n + 5. We have w ≡ 3 modulo 4.
The paths from w − 1 and 3w − 1 meet after two steps and one step.

Write w = 3^(r+1)u with u prime to 3. Exactly one of h = r and
h = r + 1 makes 2^h u equal to 1 modulo 3. The partner is

    p = 8 · 2^h · u − 3.

It reads 5 modulo 12 and hits w − 1 or 3w − 1 in 4 + 2h steps.
The inequalities for both choices already hold at the minimum
known exponent of three. Removing another factor of three multiplies
the upper bound for p + 3 by 2/3. This is why the
[transfer](../CollatzMarks/LocalFloor/Transfer.lean) works no
matter how late the last factor appears.

For example, 614,299,865 takes 13 ordinary steps to reach 97,184,159.
The checkpoint 383,504,381 takes 33. Ask for any positive start in the
four addresses, or replay the separate [55 routes](../scripts/whole_routes.txt).
Each line gives the address, modulus m, residue r and word for indices
j = r + mℓ. F is a forward shortcut. E and O are the even and odd
inverse shortcuts. The replay checks affine coefficients and that
the index classes partition each address.

```sh
python3 -B scripts/whole_addresses.py 614299865
python3 -B scripts/whole_addresses.py --check
```

[Counting the labels](../CollatzMarks/LocalFloor/Grid.lean) leaves
**44,070** on that original grid.

## Why keep the third base-three digit?

On the surviving address n = 236201 + 4478976t, both t = 137 and
t = 225 have 12 odd updates in 19 shortcuts. Both outputs are 2
modulo 9. The two outputs are 11 and 20 modulo 27. In the latter
case the formula (8x − 7)/9 gives a checkpoint that reaches x
in five ordinary steps. The extra digit is relevant to this question.

| Index | Shortcut | Start | Partner | Meeting | Ordinary steps |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 225 | 19 | 1,008,005,801 | 908,229,593 | 1,021,758,293 | 31 and 5 |
| 137 | 29 | 613,855,913 | 65,625,917 | 49,219,438 | 45 and 3 |

The [client](../checks/LocalFloorClient.lean) proves the two
meetings also hold with the corresponding affine changes when
the index increases by any multiple of 2^8 and 2^18 respectively.

For a still unresolved start n prime to 3 and a visited value x,
the [price calculation](../CollatzMarks/LocalFloor/Trit.lean) proves
27(n + 1) ≤ factor(x mod 27)(x + 1). Each factor comes from a path
or a previously checked bound. Combining it with the growth bound
gives a necessary inequality for a odd updates in s shortcuts.

    485a + 1045 ≥ 306s + extra(x mod 27)

[Integer powers](../CollatzMarks/LocalFloor/Price.lean) certify
the comparison. At s = 19 the cost at residue 11 requires 12 odd
updates. The cost at 20 requires 13. A failure proves a visit to 1
or a smaller checkpoint meeting. Passing a test only keeps the case open.

## Count in the same units

One cell at depth d fixes an address and the low d bits of its index.
A shift by one period reverses the next parity and keeps the old
residues and scores. Thus a cell with state (r,a) has children
(14r mod 27,a) and (14(3r + 1) mod 27,a + 1). Apply each child's
own minimum before continuing. This is an exact split with no
independence assumption.

The [earlier calculation](PREFIXES.md) already includes a clock
correction at index 3130427236 modulo 2^33. That branch fails the
new price at shortcut 43. [Containment](../CollatzMarks/LocalFloor/Test.lean)
keeps it from being subtracted twice.

| Remaining at depth 352 | In units of 2^352 cells |
| --- | ---: |
| Previous score and clock calculation | 0.01214250653 |
| After removing the four whole addresses | 0.01214224577 |
| After checking the state at every shortcut from 11 through 363 | 0.00297310578 |

The [exact comparison](../CollatzMarks/LocalFloor/Census.lean) places
the last count between 24.485% and 24.486% of the preceding count.
The [Lean recurrence](../CollatzMarks/LocalFloor/Count.lean) packs
score counts into integers. The [Python control](../scripts/phase_floor.py)
uses a sparse table and compares 63,488 lifts with direct walks.

```sh
python3 -B scripts/phase_floor.py --check
lake build CollatzMarks.LocalFloor.Census
lake env lean -DwarningAsError=true checks/LocalFloorClient.lean
```

[Why 25?](WHY-25.md) counts the additional removals from the height-12 clock proof and gives the exact threshold for all repeat counts.

## Unresolved

Every remaining address has a passing refinement at every finite depth.
The [exact target](../CollatzMarks/LocalFloor/Test.lean) asks whether
each **fixed natural index** eventually fails a test. A new survivor
can be chosen at each depth, so these two statements can hold together.
