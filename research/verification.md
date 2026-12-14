# Verification record

## Reproduce the checks

Use Bash and [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1).
For a local installation on Apple silicon macOS or x86-64 Linux, run
`bash scripts/bootstrap.sh` with curl, shasum and a tar that reads Zstandard.
The complete build also needs Git, curl and Python 3.9 or later.

From the repository root, choose the scope you need.

| Command | Coverage |
|---|---|
| `bash scripts/standalone.sh --finishes` | Build Statement and Inputs in a fresh directory and replay just the exact-length theorem and its dependencies. |
| `bash scripts/standalone.sh` | Also build all nine base-library modules and replay the resulting environment with Lean's stock checker. |
| `bash scripts/check.sh --online` | Check pins, build the integrated project, compare 74 axiom reports, replay their proof dependencies, then run the standalone checks. |

The first full run downloads the pinned dependencies and Mathlib cache.
Omit `--online` to skip the 41 upstream downloads for source comparison.
Use `shasum -a 256 --check results/checked-files.sha256` to check the local
proof and verification sources. The [macOS run](../results/verification.txt)
on 14 December 2026 completed all checks at
`82665b6bb6b0cbaf5c42388dda78414355819db0`. It replayed 11,464 declarations.
The [upstream build](../results/upstream-build.txt) compiled all 33 original
modules before the integrated check. This revision has no Linux CI result here.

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

[`Finishes R m n`](../formal/TLCA9/Inputs.lean#L229-L231) counts exactly
`n` steps to a term with no `R`-successor. The [transfer proof](../formal/TLCA9/Inputs.lean#L233-L252)
pulls the converted path back through the first filling. The step simulation
in the other direction rules out a step at a pulled-back normal endpoint.
For the converse, use identity fillings. The same normality equivalence
handles the empty path. There is no typing, finite branching or system
normalization hypothesis.

[Focused comparisons](../results/finishing.txt) use Lean 4.34.1 and the
same [kernel replay program](../scripts/Replay.lean) on the single root
`TLCA9.input_finishes_iff`. The module count includes the defining module.
The declaration count includes only constants reached from the root.

| Revision | Local modules needed to compile it | Declarations replayed | Axioms |
|---|---|---:|---|
| [e5ab080](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/e5ab0801aa6352ce37ae48ee7c0a86054cc9b1fc/formal/TLCA9/Dynamics.lean#L111) | Statement, Examples, Shape, Bounds, Inputs, Dynamics | 1,565 | `Quot.sound`, `propext` |
| [82665b6](../formal/TLCA9/Inputs.lean#L248) | Statement, Inputs | 350 | None |

The main declaration shrank from 16 lines to five by sharing the normality
lemma with the weak normalization proof. Moving it into Inputs removes the
extra imports. The reduction in reachable declarations
comes from direct inequalities on indices and rewriting the lifting
identities without the arithmetic solver or propositional simplification.
The shape and depth theorems remain available separately. The system-wide
implication still uses OpenAI's complete proof.

As a compatibility check, the types of the 44 existing public declarations
in Inputs, Dynamics and Worked printed identically at the two revisions. This comparison
also included the printed definitions of `raiseBy`, `NonLambda`, `Fill`,
`InputStep`, `InputRun`, `InputWN`, `InputSN` and `Finishes`. Lean accepted
the original three-arrow type and three-copy term by reflexivity in
both versions. The text comparison is a diagnostic. Kernel replay
checks the new proofs.

### Typed gaps

The fixed specification is [`toy`](../formal/TLCA9/Examples.lean#L7-L9).
The context changes with the number of copies. No claim is made that
terms reached after a change of inputs have the original type or that
both relations have the same endpoints.

| Lean result in `Examples.MissingLength.Family` | What it checks |
|---|---|
| [`typing`](../formal/TLCA9/Worked.lean#L70-L87) | For every arity k the context is valid and the initial term and displayed ordinary result both have type U. |
| [`first_steps`](../formal/TLCA9/Worked.lean#L182-L192) | The ordinary first step contracts the argument or the outer redex. Annotations and the body admit no step. |
| [`exact_lengths` and `exact_input_lengths`](../formal/TLCA9/Worked.lean#L201-L218) | The attainable finishing lengths are exactly 2 and k + 1. These are 1 and 2 for k = 0 and coincide for k = 1. |
| [`prefix_iff` and `input_prefix_iff`](../formal/TLCA9/Worked.lean#L229-L244) | For positive arity k, every length from 0 through k + 1 is possible and none longer. |
| [`gap` and `arbitrary_gaps`](../formal/TLCA9/Worked.lean#L247-L265) | One typed term at k = d + 2 realizes both classifications. Every length strictly between 2 and d + 3 is a prefix and cannot finish. |

The [copy invariant](../formal/TLCA9/Worked.lean#L98-L173) proves progress
when the count is positive and a decrease by exactly one for **every**
ordinary step. The argument covers all orders. The earlier [three-copy
example](../formal/TLCA9/Worked.lean#L268-L310) specializes these results
and retains both displayed paths to the same normal term. All eight family
theorems replayed together with 448 declarations and no axioms. The seven
original example theorems are also axiom-free.

## Reproduce the paper

With Tectonic 0.17.0 run `python3 scripts/paper.py` and then
`python3 scripts/paper.py --check`. The latter rebuilds from an extracted
archive in a fresh directory, checks for material TeX warnings, and compares
both files byte for byte. In the extracted ZIP, run

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode normalization.tex
```

The [paper record](../results/paper.txt) includes the separate ZIP rebuild,
hashes and link checks. Links to changed declarations are pinned to the
local proof commit. They require that commit to be available on GitHub.
The [earlier paper](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/e5ab0801aa6352ce37ae48ee7c0a86054cc9b1fc/paper/normalization.pdf)
and its archive also passed the reproducibility check before editing.
The revision preserves the five numbered results, moves the endpoint
argument into Theorem 4 and extends Example 5.2 to all arities.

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
  Of the 74 checked theorems, 30 use all three permitted axioms, three use
  only `Quot.sound` and `propext`, one uses only `propext` and 40 use none.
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
