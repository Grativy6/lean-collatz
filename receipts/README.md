# First Lean certificate

**Checked on Dust on 11 December 2026 by Hearthline for Chris Pang.** The independent package uses Lean `4.33.1` (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The original four draft lemmas compiled at those pins before the import list was narrowed.

| Check | Result |
| --- | --- |
| Supplied ZIP | SHA-256 `74b72c1f50546cf3abbf3d201e4a20cc13d13e900f5aa0b476909cb2a5bab530`. All 13 tracked files matched the supplied Git commit `274cb9137b95c66774ae8ea35d87f8e06ea1efcb`, including the 12 entries in its original checksum manifest. |
| Python replay | `python3 scripts/check_marks.py` reproduced the supplied JSON byte for byte on Linux. Its explicit bounds include 1,360 word/multiplier pairs, 9,984 repetition cases and 50 replenishment examples. |
| Ordinary witness | A separate loop applying one ordinary update at a time gave first arrival 162 and maximum 98,368. Lean checks those numbers, the exact cut word and the alternate endpoint's digit count. |
| Axioms | The [audit](../CollatzMarks/Audit.lean) checked 34 named declarations. Every transitive axiom fell within `propext`, `Classical.choice` and `Quot.sound`. It also checked that the independent library had imported neither upstream open declaration. |
| Kernel replay | Lean’s `leanchecker --verbose CollatzMarks` replayed the project root and 12 project modules from their imports. This uses the Lean kernel bundled with the pin. |
| Receiving target | In a separate checkout at the [Formal Conjectures pin](../TARGETS.md), both actual target types and the ordinary step matched by `rfl`. The specimen and the conditional theorem also passed the axiom check in that environment. |

The source ZIP contained an independent Git root. The [public import](https://github.com/Grativy6/lean-collatz/commit/e4b8d6e04e49833266c36fe786a4b646fe6df311) preserves its tracked bytes alongside the destination repository's existing Apache-2.0 license. The [original SHA-256 list](scaffold-v0.1.sha256) applies to that import. [SHA256SUMS](../SHA256SUMS) covers the certificate checkpoint.

## Replay commands

```sh
python3 scripts/verify.py --fetch-cache
python3 scripts/verify.py --upstream /path/to/formal-conjectures
```

The second command is optional. It checks the reference revision and both source blob identities before building the isolated comparison. The independent project builds with Mathlib alone. [Verification driver](../scripts/verify.py) · [Original finite test data](python-preflight.json)

## Open result

The unconditional certificates cover finite histories, infinite families of starts, and explicit impossible infinite histories. Full convergence still requires a proof of eventual descent for every remaining start or, equivalently, a proof of the bounded-stream tail assertion.
