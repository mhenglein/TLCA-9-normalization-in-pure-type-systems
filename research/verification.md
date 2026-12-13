# Verification record

## Which theorem is being checked?

OpenAI's [scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/245.md)
links to [the challenge](../sources/openai/TypeSystemNormalization.lean.txt).
The placeholder at the end of that file belongs to the public test specification.
The [challenge JSON](../sources/openai/TypeSystemNormalization.json) asks for
`OAI.PureTypeSystem.weak_implies_strong` in
`OAI.Computability.TypeSystem.Normalization`. It lists no separate definition
targets and disables Nanoda.

[The source checker](../scripts/sources.py) checks the link, JSON, exact
prefix defining the syntax through system SN in
[Basic.lean](../formal/OAI/Computability/TypeSystem/Basic.lean), and exact
theorem header in [Normalization.lean](../formal/OAI/Computability/TypeSystem/Normalization.lean).
It traces all 33 source modules reachable from the solution. The only outside
import is Mathlib. The challenge file lives outside the build as plain text.
The local equivalence of the two propositions, `problem_iff`, also goes the
other way. The independent judgement system can supply the same universal
statement in the original vocabulary.

The local comparison and kernel checks replace running the Linux-oriented
Comparator CLI. We did not run that CLI, Nanoda or another kernel
implementation. A [community run](https://mathcommunity.github.io/oai-math-revised/papers/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/)
is separate evidence.

## Scope checks

| Question | Local witness | Consequence |
|---|---|---|
| Are sorts arbitrary? | `Spec`, `Spec.oai`, `problem_iff` | Parameterized by any Lean universe, with no typeclasses or global finiteness assumption. |
| Are both relations unrestricted? | `Examples.ax_one`, `ax_two`, `two_products` | Same input, two outputs for each relation. No chosen principal sort. |
| Does substitution avoid capture? | `enc_shift`, `enc_plug`, `Examples.capture` | The cutoff changes only in binder bodies. The inserted term shifts to cross binders. |
| Which redexes count? | `Step`, `step_iff`, `Examples.open_annotation` | Root plus both children of application, abstraction and product. |
| Are open judgements covered? | `derives_iff`, `valid_iff`, `occurs_iff`, `typable_iff` | Finite prefixes, newest declaration first. A derivation implies validity. |
| What if a right-hand type is an unsorted sort? | `subjects_iff`, `both_sides`, `legal_step` | A literal sort is already normal. Otherwise the type is itself a subject. |
| Which conversions count? | `conv_iff` | Arbitrary finite raw β zigzags, even through untyped intermediate terms. |
| Does SN mean no infinite sequence? | `sn_iff`, `strong_iff` | Reversing the arguments of β in accessibility makes successors the recursive premises. |
| Is a graph exclusion assumed? | `relational_exclusion` and `normalization_of_finite_exclusion` | The former discharges the latter's premise. |
| Is the main proof circular? | Import structure below | None of the premises for the bridge, tests or raw extensions imports the final theorem. |

## Worked examples

[Notation.lean](../formal/TLCA9/Notation.lean) checks the paper's notation.
`read_render` gives a named spelling for every indexed raw term.
`canonical` preserves the indexed reading of any spelling that parses.
Equality up to renaming is defined by that reading. Both formal typing
systems use indices. There is no separate system of named typing rules.

* `named_examples` reads the actual terms `M` and `N` in their open contexts.
  `toy_rules` checks the two pairs of product inputs and the unsorted outputs.
  `annotation_exact` proves the unique step for both `D` and `M`.
* `admits_iff` handles the empty context without axioms. `shape_example`
  checks the difference between bound and free leaves under one binder.
* [Restrictions.lean](../formal/TLCA9/Restrictions.lean) proves the raw
  counterexample to a termwise WN implication. It also proves that each
  relaxed input rule allows an infinite path from a typed normal term.
  For terms over natural-number sorts, `changed_iff` checks that restoring
  both conditions gives exactly `InputStep`.

## Exact lengths to a normal form

[`Finishes R m n`](../formal/TLCA9/Dynamics.lean#L92-L95) counts exactly
`n` steps from `m` to a term with no `R`-successor. A prefix may still have
a successor. [`input_finishes_iff`](../formal/TLCA9/Dynamics.lean#L111)
proves equality of these finishing lengths for both relations without a
typing hypothesis. It uses `propext` and `Quot.sound`.

[Worked.lean](../formal/TLCA9/Worked.lean) checks the example in Section 5.

| Lean result | What it proves |
|---|---|
| [`typing`](../formal/TLCA9/Worked.lean#L31) | The context is valid. The start and endpoint both have type `U`. |
| [`first_steps` and `paths`](../formal/TLCA9/Worked.lean#L80-L99) | There are exactly two ordinary first choices. Both displayed paths end at the same normal term. |
| [`exact_lengths` and `exact_input_lengths`](../formal/TLCA9/Worked.lean#L157-L174) | In either relation a path can finish in exactly `n` steps if and only if `n = 2` or `n = 4`. |
| [`prefix_bound` and `missing_three`](../formal/TLCA9/Worked.lean#L193-L210) | All prefixes have length at most four. A three-step prefix exists. No three-step prefix can end in normal form. |

The ordinary typing, paths and length classification use no axioms.
The other three checks use only `propext` and `Quot.sound`.

## Dependency order

The local [statement](../formal/TLCA9/Statement.lean) and eight more
modules use only Lean's base library. These are Examples, Shape, Bounds,
Inputs, Dynamics, Worked, Restrictions and Notation.
The bridge imports the original Basic module.
The normal-context proof in Tests imports the original Typing module, which
provides generation, substitution, regularity and subject reduction.
Transfer imports Bridge, Tests and Bounds. Only the [top-level module](../formal/TLCA9.lean)
combines the preceding results with the original Normalization module.

In the other direction, the vendored proof has no imports from this project.
The finite specification appears in auxiliary statements only. In
[Restriction.lean](../formal/OAI/Computability/TypeSystem/Restriction.lean),
`finite_support` selects the axiom and product tuples a derivation uses.
`finite_counterexample` retracts to their endpoint sorts. It maps all
remaining labels, including any extra ones in raw conversions. The finite
case can then contradict the transported bad application. The existence
of an axiom follows from a derivation. No inhabitant of an empty sort set is
chosen in the universal theorem.

## Trust boundary

* The compiler and runtime are the official Lean 4.34.1 release, commit
  `5045d0056413266e57c625dcd7c365b10e377c52`. The original
  [manifest](../sources/openai/lake-manifest.json) pins Mathlib to
  `d13f23b723b8a846827a245b89c10fc7d3f11612`. The
  [project manifest](../formal/lake-manifest.json) retains exactly the
  nine dependencies needed here. The original monorepo's unrelated packages
  and build hooks do not enter this build.
* The [proof sources](../formal/OAI/Computability/TypeSystem) are byte-for-byte
  upstream. The 41-file upstream comparison re-fetches all source files,
  metadata, license and paper at the full Git revision. A fresh checkout
  includes 40 files from this pin.
  The paper, thesis and TLCA webpage are linked in [the source notes](../sources/README.md).
  If local copies are present at the paths in the manifest, the checker
  verifies those too. Only the OpenAI files are fetched with `--online`.
* [Axiom checking](../scripts/axioms.py) asks Lean for each of the
  [listed theorems](../scripts/roots.txt), rejects unexpected axioms and
  requires exact equality with [the reviewed table](../results/axioms.tsv).
  Rows without a second value have no axiom dependencies. Axiom names refer
  to Lean's foundational principles, separate from the parameter A of a PTS.
  Of the 65 checked theorems, 30 use all three permitted axioms, 11 use
  only `Quot.sound` and `propext`, one uses only `propext` and 23 use none.
* [Replay.lean](../scripts/Replay.lean) is a separate program. It reads full
  proof bodies, walks the transitive constants of the roots, includes mutual
  inductives and constructors, and rejects missing, unsafe and partial
  dependencies. It checks the axiom whitelist again on the collected
  declarations. It starts with an empty kernel environment and uses Lean's
  kernel replay procedure. It checks every resulting type and compares every
  root proof with its source. No imported theorem is trusted as an axiom
  merely because it came from a cache. The check covers the proof closure.
  It does not replay unrelated Mathlib theorems or unused tactics.
* [standalone.sh](../scripts/standalone.sh) also rebuilds the independent
  base-library part in a new directory, then invokes the stock
  `leanchecker -v --fresh TLCA9.Notation` on the whole resulting environment.
  Code that runs a checker is outside the proof. The source scan is an extra
  diagnostic. The kernel checks are the decisive evidence.
* Formal verification does not certify the historical interpretation,
  bibliographic priority, or the absence of implementation bugs in Lean.
  The [paper](../paper/normalization.pdf) explains the comparison
  with named syntax and gives the proofs of the extra claims.
