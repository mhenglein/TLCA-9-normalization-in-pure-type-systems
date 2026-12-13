# Research index

The [problem](problem.md) and [initial approach](../notes/2026-12-13-plan.md)
fix the scope. See [STATE](../STATE.md) for the latest verification status.

| ID | Claim | Depends on | Evidence |
|---|---|---|---|
| C1 | OpenAI family 245 proves the β BGK implication | Pinned source and Lean kernel | [Proof](../formal/OAI/Computability/TypeSystem/Normalization.lean), [original build](../results/upstream-build.txt) |
| C2 | The independent system proposition agrees in both directions | Basic syntax, typing metatheory for alternative readings | [Statement](../formal/TLCA9/Statement.lean), [bridge](../formal/TLCA9/Bridge.lean), [transfer](../formal/TLCA9/Transfer.lean) |
| C3 | Tests with two normal lambdas in normal contexts characterize WN | Typing and reduction lemmas only | [Tests](../formal/TLCA9/Tests.lean), [transfer](../formal/TLCA9/Transfer.lean) |
| C4 | A universal bound by initial annotated depth for SN raw terms | Lean base library only | [Shapes](../formal/TLCA9/Shape.lean), [bounds](../formal/TLCA9/Bounds.lean) |
| C5 | Independent free replacements preserve WN, SN and all prefix lengths | C4, base library | [Filling proof](../formal/TLCA9/Inputs.lean), [run proofs and examples](../formal/TLCA9/Dynamics.lean) |
| C6 | The test hypothesis gives bounded strong normalization even with changing inputs | C1 through C5 | [Composition](../formal/TLCA9.lean) |

## Tests of the claims

* [Open annotation and capture](../formal/TLCA9/Examples.lean) exercise
  declaration scope, two-valued relations, a redex inside an annotation
  and a shift across an inner binder.
* [Changing inputs](../formal/TLCA9/Dynamics.lean) shows a strict new step,
  infinitely many possible successors, and a loop if normal lambdas are
  admitted as replacements.
* [Verification design](verification.md) records which checks cover what.

## What remains outside these claims

No shorter derivation of C1 independent of the candidate argument was found.
The tests need not be a finite list. The cap is a classical function.
Whether one can obtain an effective bound for a meaningful typed subclass
without a supplied normalization proof is a separate research question.
