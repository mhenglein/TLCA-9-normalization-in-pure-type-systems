# Proof and verification guide

The [original question](research/problem.md) concerns all legal expressions in
a pure type system. Weak normalization (WN) means there is a finite path to
a normal form. Strong normalization (SN) rules out every infinite path.

## Where to find each proof

The identifiers refer to the [research plan](research/plan.md).
The [paper](paper/normalization.pdf) gives the arguments in order.

| Claim | Result | Lean proof |
|---|---|---|
| C1 | OpenAI's full β theorem for arbitrary specifications | [`weak_implies_strong`](formal/OAI/Computability/TypeSystem/Normalization.lean#L82) |
| C2 | The independent statement is equivalent in both directions | [Definitions](formal/TLCA9/Statement.lean), [translation](formal/TLCA9/Bridge.lean), [`problem_iff`](formal/TLCA9/Transfer.lean#L11), [`problem9`](formal/TLCA9.lean#L10) |
| C3 | The one-redex tests characterize WN and hence SN | [Test proof](formal/TLCA9/Tests.lean), [`tests_iff`](formal/TLCA9/Transfer.lean#L61), [`tests_iff_strong`](formal/TLCA9.lean#L47) |
| C4 | One function of annotated depth bounds runs from strongly normalizing raw terms | [Shapes](formal/TLCA9/Shape.lean), [`depth_bound`](formal/TLCA9/Bounds.lean#L157) |
| C5 | Independent changes to free inputs preserve WN, SN and every finite prefix length | [Substitution](formal/TLCA9/Inputs.lean), [runs and examples](formal/TLCA9/Dynamics.lean) |
| C6 | The tests imply the same bound with changing inputs | [`input_uniform`](formal/TLCA9.lean#L70), [`input_bgk`](formal/TLCA9.lean#L75) |
| C7 | Changing inputs preserves the exact lengths to a normal form | [`Finishes`](formal/TLCA9/Dynamics.lean#L92), [`input_finishes_iff`](formal/TLCA9/Dynamics.lean#L111) |

The proof of equivalence in C2 is independent of C1. C3 first derives WN
using only typing and reduction lemmas. C4, C5 and C7 use only Lean's base library.
The [examples](formal/TLCA9/Examples.lean) check capture avoidance,
reduction in annotations and nonfunctional rules. [Further examples](formal/TLCA9/Dynamics.lean#L131)
show infinite branching and what fails if inputs may be lambdas.

## Verification evidence

On 13 December 2026, Lean 4.34.1 replayed 11,321 declarations for [47 theorems](scripts/roots.txt).
The only axioms used were `Classical.choice`, `Quot.sound` and `propext`.
The [verification record](research/verification.md) explains exactly what
was checked, including how the pinned challenge was compared with the solution.

* **Current build** · [Full macOS log](results/verification.txt) · [GitHub Actions on main](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/workflows/formal.yml?query=branch%3Amain)
* **Original 46-theorem runs** · [Linux](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/runs/49110778128) · [macOS](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/0405036e59bd258100bca21f41f835635aabb9db/results/verification.txt)
* **Source checks** · [Pinned files](sources/lock.json) · [Interface comparison](results/pin-check.txt) · [Upstream build](results/upstream-build.txt)
* **Kernel checks** · [Exact axioms](results/axioms.tsv) · [Replay](results/kernel.txt) · [Standalone check](results/standalone.txt)
* **Internal model reviews** · [Mathematics](research/math-review.md) · [Lean](research/lean-review.md)

No gap or shorter independent proof of C1 was found. The test family may
be infinite. A computable rate for a suitable typed subclass remains a
separate question. The reviews do not constitute external peer review.
