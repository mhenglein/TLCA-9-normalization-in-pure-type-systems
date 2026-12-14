# Proof and verification guide

The [original question](research/problem.md) concerns all legal expressions in
a pure type system. Weak normalization (WN) means there is a finite path to
a normal form. Strong normalization (SN) rules out every infinite path.

## Where to find each proof

The identifiers refer to the [research plan](research/plan.md).
The [paper](paper/normalization.pdf) gives the arguments in order.
The [LaTeX](paper/normalization.tex) is its sole source. The new Lean proofs
are pinned to `82665b6`. Unchanged modules retain the [previous pin](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/tree/6bedc467daf81893ee9796f2da7668f8f8cdc20b/formal).

| Claim | Result | Lean proof |
|---|---|---|
| C1 | OpenAI's full β theorem for arbitrary specifications | [`weak_implies_strong`](formal/OAI/Computability/TypeSystem/Normalization.lean#L82) |
| C2 | The independent statement is equivalent in both directions | [Definitions](formal/TLCA9/Statement.lean), [translation](formal/TLCA9/Bridge.lean), [`problem_iff`](formal/TLCA9/Transfer.lean#L11), [`problem9`](formal/TLCA9.lean#L10) |
| C3 | The one-redex tests characterize WN and hence SN | [Test proof](formal/TLCA9/Tests.lean), [`tests_iff`](formal/TLCA9/Transfer.lean#L61), [`tests_iff_strong`](formal/TLCA9.lean#L47) |
| C4 | One function of annotated depth bounds runs from strongly normalizing raw terms | [Shapes](formal/TLCA9/Shape.lean), [`depth_bound`](formal/TLCA9/Bounds.lean#L157) |
| C5 | Independent changes to free inputs preserve WN, SN and every finite prefix length | [Substitution](formal/TLCA9/Inputs.lean), [runs and examples](formal/TLCA9/Dynamics.lean) |
| C6 | The tests imply the same bound with changing inputs | [`input_uniform`](formal/TLCA9.lean#L70), [`input_bgk`](formal/TLCA9.lean#L75) |
| C7 | Changing inputs preserves the exact lengths to a normal form | [`Finishes`](formal/TLCA9/Inputs.lean#L229), [`input_finishes_iff`](formal/TLCA9/Inputs.lean#L248) |
| C8 | Typed terms can have arbitrarily many consecutive missing finishing lengths | [Family and typing](formal/TLCA9/Worked.lean#L24-L87), [`arbitrary_gaps`](formal/TLCA9/Worked.lean#L257) |

The proof of equivalence in C2 is independent of C1. C3 first derives WN
using only typing and reduction lemmas. C4, C5, C7 and C8 use only Lean's base library.
All five numbered results in the paper have Lean proofs.

## Worked examples

* [The open annotation](formal/TLCA9/Examples.lean) checks reduction inside
  a type, capture avoidance and rules with two outputs.
  [The notation checks](formal/TLCA9/Notation.lean#L111) connect the named
  examples to their indexed terms.
* The [three-copy term](formal/TLCA9/Worked.lean#L269-L310) finishes in
  two or four steps. Three steps never finish. With d + 2 copies the
  finishing lengths are exactly 2 and d + 3, and [every intervening
  length](formal/TLCA9/Worked.lean#L247) is possible as a prefix.
* [Infinite branching](formal/TLCA9/Dynamics.lean#L84) can occur under the
  input rule. [The counterexamples](formal/TLCA9/Restrictions.lean#L57)
  give infinite paths when either restriction on inputs is dropped.

## Verification evidence

On 14 December 2026, Lean 4.34.1 replayed 11,464 declarations for [74 theorems](scripts/roots.txt).
The only axioms used were `Classical.choice`, `Quot.sound` and `propext`.
[Separate replays](results/finishing.txt) used no axioms for C7 or any
of the eight family results in C8.
The [verification record](research/verification.md) explains exactly what
was checked, including how the pinned challenge was compared with the solution.

* **Current build** · [macOS checks](results/verification.txt) · [Paper and source archive](results/paper.txt)
* **Previous 65-theorem run** · [macOS](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/e5ab0801aa6352ce37ae48ee7c0a86054cc9b1fc/results/verification.txt) · [GitHub Actions on main](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/workflows/formal.yml?query=branch%3Amain)
* **Previous 47-theorem runs** · [Linux](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/runs/49116846308) · [macOS](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/5850627d7aa52ec1e6b0a36062bcc489e5a6c187/results/verification.txt)
* **Original 46-theorem runs** · [Linux](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/runs/49110778128) · [macOS](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/0405036e59bd258100bca21f41f835635aabb9db/results/verification.txt)
* **Source checks** · [Pinned files](sources/lock.json) · [Interface comparison](results/pin-check.txt) · [Upstream build](results/upstream-build.txt)
* **Kernel checks** · [Exact axioms](results/axioms.tsv) · [Replay](results/kernel.txt) · [Standalone check](results/standalone.txt)
* **Internal model reviews** · [Mathematics](research/math-review.md) · [Lean](research/lean-review.md)

The [next question](research/plan.md#c8-arbitrarily-many-missing-lengths-14-december-2026)
about finite sets of finishing lengths remains open here.
No gap or shorter independent proof of C1 was found. The test family may
be infinite. A computable rate for a suitable typed subclass remains a
separate question. The reviews do not constitute external peer review.
