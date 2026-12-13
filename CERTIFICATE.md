# Every positive start through 4,478,976 reaches 1

The ordinary Collatz rule halves an even number and sends an odd number to three times that number plus one. Lean proves that **each integer from 1 through 4,478,976, inclusive, eventually reaches 1**. The bound applies to the starting number. Intermediate values and hitting times may exceed it. [Proof](CollatzMarks/IntervalCertificate.lean) · [Standalone reader](checks/Certificate.lean)

```lean
theorem reaches_one_through_period (n : ℕ) (hn : 0 < n) (hlim : n ≤ 4478976) :
    ∃ t : ℕ, (collatzStep^[t]) n = 1
```

From this checkout with Elan and Python installed, run

```sh
python3 scripts/verify.py --fetch-cache
lake env lean checks/Certificate.lean
```

The reader prints the theorem's type and its transitive axioms. The verification driver also builds the independent library, audits the named results and runs the bundled kernel checker. The optional benchmark comparison uses the actual ordinary step from the pinned [Formal Conjectures source](TARGETS.md). The unrestricted conjecture remains open. [Verification driver](scripts/verify.py) · [Benchmark client](checks/AgainstUpstream.lean)

## How the finite certificate works

Two lines describe a family of starting numbers and their current values. When the current value is positive and already smaller for the entire family, every member has a descent witness. Otherwise the checker can split the family according to the parity of its index. Once a family contains only one start in the requested interval, a table of 32 entries advances it through five shortcuts per lookup. Lean verifies every entry against ordinary steps. Strong induction joins these descents to the base case at 1. [Checker and its soundness theorem](CollatzMarks/Interval.lean) · [Ordinary-step formula](CollatzMarks/Shortcut.lean)

The kernel checks 256 blocks covering 17,496 input indices apiece. The base case handles 1. Each block proof can be checked separately. The driver also replays the compiled project modules on one checker worker to limit peak memory. [Block certificate](CollatzMarks/IntervalCertificate.lean)

The interval covers exactly one period of this workbench's residue table. Independent projects have checked much larger ranges computationally. Oliveira e Silva gives the affine shortcut formula and a stopping-time search tree. Chessing234's Lean project uses kernel-checked blocks and documents its range below 3,998,720. Bařina reports computational verification up to `2^71`. The present source implements its own checker at the repository's pinned Lean version. [Oliveira e Silva, sections 3–4](https://www.ams.org/mcom/1999-68-225/S0025-5718-99-01031-5/S0025-5718-99-01031-5.pdf) · [Chessing234's Lean source](https://github.com/Chessing234/collatz/blob/5907d2342ae461b0dbc605a4fb72bae3e29343da/Collatz/Search/VerifiedRung14187.lean) · [Bařina, 2025](https://doi.org/10.1007/s11227-025-07337-0)

## What holds beyond the interval

[Four complete progressions](docs/WHOLE-ADDRESSES.md) reduce the earlier count of 44,074 parent addresses to **44,070**. Split each into 729 ternary refinements. The [direct test](docs/DIRECT-SPECTRUM.md) and the [first three target steps](docs/MOVING-CUT.md) together exclude 882,239 of 32,127,030 refined classes as possible least failing checkpoints. Every parent still has surviving refinements. The finite bound above is unchanged.

The [fourth tick](docs/FOURTH-TICK.md) raises that count to 1,530,869 and leaves at least 122 refinements per parent. The [replacement theorem](docs/PERSISTENT-VISITORS.md) also gives a uniform guarantee for visits above the verified interval at bounded prices and deadlines. The [new cover equivalence](CollatzMarks/VisitRay/Cover.lean) keeps the question of unrestricted deadlines open.

The [next two ticks](docs/FIFTH-SIXTH.md) exclude another 191 refinements for a total of 1,531,060. They leave all 44,070 parents represented. The [revised coverage criterion](CollatzMarks/Fifth/Exit.lean) retains the ordinary target and the earlier binary filters.

The [seventh tick](docs/SEVENTH.md) adds 7,797 at price twelve. At 231,413 a further refinement clears at price fourteen, leaving 30,588,172 on the original grid after this targeted extension. [The coverage statement](CollatzMarks/Seventh/Exit.lean) keeps the finer partial exclusions too.

[Adaptive meetings](docs/NEIGHBOR.md) exclude 1,434 whole parents. The combined test leaves **42,636 parents** with **29,600,332 refinements**. [The overlap proof](CollatzMarks/Neighbor/Final.lean) subtracts the one refinement already cleared at price fourteen. The deadline can now depend on the input. [The remaining condition](CollatzMarks/Neighbor/Exit.lean) still quantifies over every index in a surviving progression.

For a short replay, compare the opposite answers from the same partial reading.

```sh
python3 -B scripts/moving_cut.py --remainder 6653
```

The [subsequent handoff certificate](docs/AFTER-SEVEN.md) keeps this finite bound and refines the least-failure count to **44,074**. It includes a reader that returns an actual smaller seventeen index and verifies the two meeting times.

Two starts twelve apart give a small example. Both `321 + 512q` and `309 + 512q` reach **`17 + 27q` in twelve ordinary steps**, for every natural `q`. More generally, each of 77 certified routes joins an entire family to smaller checkpoints. Together they remove **112,330** of the previous **157,027** possible addresses of the smallest failing checkpoint. The remaining **44,697** are residue classes modulo 4,478,976, each with infinitely many members. The finite certificate settles their first positive representatives. [Route semantics](CollatzMarks/Route.lean) · [Witnesses and checked count](CollatzMarks/RouteData.lean) · [Reproduce the search](scripts/find_routes.py)

Kenneth M. Monks proved in 2006 that every nonconstant positive arithmetic progression is sufficient for Collatz. This workbench gives a direct proof for differences `2^a · 3^b` in the ordinary-step convention. Every positive orbit meets the orbit of an arbitrarily large member of any such progression. In particular, proving that **every `17 + 384q` reaches 1** would prove full Collatz. There are provably arbitrarily large convergent starts in every address. If a counterexample exists, every address would contain arbitrarily large failing starts as well. [Monks, Theorem 1.1](https://monks.scranton.edu/files/pubs/SufficiencyRev4.pdf) · [Earlier Lean formalization of the general theorem](https://github.com/tcosmo/Monks2006_lean/blob/85645c4a6694cf14e2b5ed0726082ac4b24b100a/Monks2006/Proof.lean) · [This project's proof](CollatzMarks/Progression.lean)

The earlier Lean source declares two auxiliaries, `primitive_root_two_mod_three_pow` and `back_trace_dense`, as axioms. Our restricted proof constructs ternary digits using the odd sibling map `y ↦ 4y + 1`. It also shows that any finite marked word can be preserved while translating its start into a chosen positive component. [Earlier declaration sites](https://github.com/tcosmo/Monks2006_lean/blob/85645c4a6694cf14e2b5ed0726082ac4b24b100a/Monks2006/Proof.lean#L32) · [Transitive axiom audit](CollatzMarks/Audit.lean)

Seven ordinary steps take `17 + 384q` to `5 + 108q`, which is smaller. For `q = 25 + 32s` this actually returns to the same progression at the smaller index `7 + 9s`. At ten steps the endpoint is `4 + 81q`. If we start at the seven-step endpoint and look for an equal or larger state of the form `4 + 81p`, the new index must satisfy **`p > q`**. The construction giving an orbit meeting supplies no descent through this route. Even among convergent starts at four modulo 81, no fixed time forces an ordinary step below the start. [Index identities, obstruction and open implication](CollatzMarks/Progression.lean)

There is a limit even when both orbits get a search clock. For every finite radius, some arbitrarily far-out convergent member of the seventeen progression avoids 1 throughout that window and has no meeting in the window with any smaller member. A first example is 401. [Two-sided search limit and proof](docs/SEARCH-WINDOW.md)
