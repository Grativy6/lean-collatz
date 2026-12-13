# How much time does a smaller partner need?

Take an odd positive core u. Write N(r) = 2^r u − 1. For r ≥ 4 we ask whether the path from N(r) can join a smaller one obtained by dropping h binary digits, meaning the integer part of N(r) / 2^h with h ≥ 1.

A **shortcut** halves an even number. On an odd number it takes 3n+1 and then halves it in the same step. The first r shortcuts from N(r) finish at 3^r u − 1. Count only positions where this **exit is 2 modulo 4**. An exit divisible by 4 can already use a neighboring path via the two-step identity in [Records](../CollatzMarks/Mixed/Records.lean).

Each side gets its own stopping time. The limits are r+t shortcuts on the first side and max(r−h, 0)+t on the partner. A window means consecutive **exponents** beginning at any m ≥ 4. The question is whether at least one counted position in every such window has a meeting.

## Exact widths

| Extra shortcuts t | Allowed h | Least window guaranteed across all positive odd cores |
| --- | --- | --- |
| 0 to 8 | Any positive h | No finite guarantee |
| 9 to 13 | h = 1 suffices | 128 |
| 14 | 1, or 1 and 2 | 128 |
| 14 | 1 through 3, or more | 102 |

[Schedule](../CollatzMarks/Mixed/Partners.lean) proves the complete statement through t = 14 for any cap on h, including zero. [Sharpness](../CollatzMarks/Mixed/SharpWindow.lean) allows all powers of two. [Receiving examples](../checks/SpectrumClient.lean) include ordinary steps.

For u = 8,402,501, start the window at 36. With t = 13 there is no qualifying exponent until 163, position 128. With t = 14 and only a half or quarter, the same 127 places miss. Allow the eighth and the first qualifying exponent becomes 137, position 102. Its ordinary paths meet at steps 292 and 289. Widening the partner choice alone cannot buy the improvement.

The upper bound uses a short table. [Span](../CollatzMarks/Mixed/Span.lean) tests 3^(r−4) u modulo 512. When a block needs a finer look, only residue 367 needs refinement. All 32 lifts modulo 16,384 are accounted for. [Slots](../CollatzMarks/Mixed/Slots.lean) pairs adjacent endings so an eighth suffices where a sixteenth works. The ordinary-step statement separately supplies a quarter or sixteenth with explicit times.

## What if the core is fixed?

At exactly eight extra shortcuts the answer splits. [Theorem exact_eight](../CollatzMarks/Mixed/Phases.lean) applies to every positive odd core.

* u ≡ 1 or 3 modulo 8. Every block of 64 exponents contains a hit using the half. Blocks of 63 can miss even with all divisions allowed.
* u ≡ 5 or 7 modulo 8. Arbitrarily long blocks miss. For these cores at least 3^8, every r ≥ 16 misses within this allowance.

For large cores a meeting forces the two final readings to agree. The reason is that the small rounding terms agree modulo u and are both below u. This leaves equal unused times on the two paths. See [Detector](../CollatzMarks/Mixed/Detector.lean). For smaller cores a missed endpoint test could hide a meeting at unequal offsets. [Sparse](../CollatzMarks/Mixed/Sparse.lean) shows two suitably separated blocks cannot both hide one. The proof uses a larger comparison scale for the remainders while keeping the actual meeting budget fixed. At eight shortcuts the only possible synchronized phase for r ≥ 16 has 3^(r−4) u ≡ 187 modulo 256. That phase returns every 64 steps on the first side and never occurs on the second.

## Limits

[All divisions](../CollatzMarks/Mixed/Divisions.lean) proves a complementary statement about **ordinary** clocks. For each odd u and any fixed extra allowance B, every inclusive interval [m, m+7(B+2)] with m ≥ 20(B+2) contains a counted exponent where all divisions miss at times up to 2r+B and 2 max(r−h,0)+B. This still permits a later meeting or a different smaller start. One witness per block does not imply descent of every start. The unrestricted conjecture remains open.

## Replay

From the pinned checkout with dependencies installed, run

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/SpectrumClient.lean
```

The [earlier quarter result](QUARTER-RETURN.md) counts a separate set of first-pair labels. Its upper bound of 9,346,063 per period is unchanged here.
