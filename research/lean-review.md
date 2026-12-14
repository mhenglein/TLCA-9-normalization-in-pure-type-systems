# Internal Lean review, 13 December 2026

A separate read-only reviewer checked the new modules against
the pinned comparator and proof. A second pass covered the changing-input
result, the integrated file, the replay tool and sections 4 and 5 of the note.
This was an internal model review, with no external sign-off.

## Findings

* The theorem has both unrestricted relations, arbitrary sort universes,
  all open contexts, both sides of judgements and full reduction. The two
  encodings agree on cutoff shifts, substitution, conversion, steps, typing,
  validity, finite paths, WN and SN.
* Normalizing declaration types preserves the identity substitution as
  a typed map. The proof first derives system WN. The original theorem
  supplies the implication to SN.
* Erasing labels keeps binding and annotation positions. Step lifting rules
  out an extra reduction in the finite shape. The bound is classical and
  independent of the sort universe.
* [Inputs.lean](../formal/TLCA9/Inputs.lean) raises replacement indices
  across surrounding binders and proves compatibility with contraction.
  Both directions cover all six child positions and the root.
  [Dynamics.lean](../formal/TLCA9/Dynamics.lean) requires a contraction after
  the changes. It uses ordinary finite branching only. The new relation
  may branch infinitely and need not preserve typing.
* The proof closure replay starts with an empty kernel, rejects unsafe or
  partial dependencies, compares the types of all checked declarations and
  compares the requested proof terms. The verification executable uses
  Lean's unsafe module loader in isolation. No proof imports the executable.
  The verifier checks reachable constants, with no claim about unrelated
  imported declarations.

The first pass questioned whether a dependency path resolved against the
parent. The reviewer checked the working-directory change in
[env.sh](../scripts/env.sh) and withdrew the concern. The final scripts
use absolute paths based on the project root for dependency setup.

## Review of the examples

A follow-up reviewer checked the imports, the list of 65 theorems and
the standalone build order. The reviewer confirmed that the two relaxed
rules in [Restrictions.lean](../formal/TLCA9/Restrictions.lean) each
produce an infinite path from a typed normal term. The paper states the
scope of `changed_iff` for the example's sort set.

The reviewer also checked [Notation.lean](../formal/TLCA9/Notation.lean).
The round trip preserves the indexed reading. The paper now specifies
this convention for renaming and the separate tag for extra free names.

**Verdict.** No material gap, mismatch, variable capture or circular
dependency was found. The original proof and local additions remain
distinct. See [the verification record](verification.md).

## Exact lengths and gaps, 14 December 2026

A separate internal reviewer compared `Inputs` and `Dynamics` with
`e5ab080`. The cutoff inequalities include equality for shifting and a
strict inequality when removing a binder. The two uses of `Finishes.rec`
keep the step count and the normal endpoint condition. The proof still
allows open raw terms, independent occurrence choices, duplication and
erasure, with no assumption about branching or normalization of a system.
The reviewer checked the import change and the separation of the focused
check from the full build.

The gap reviewer checked the de Bruijn indices, both ordinary first
choices and the special case k = 3 against the original paths and the
named term. A second pass checked the single-witness statement
`Family.arbitrary_gaps`, the standalone script, and the ordering of
all 74 roots and axiom rows. Neither review involved running a checker.
See the [verification record](verification.md) for the separate runs.
