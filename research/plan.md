# Research plan, 13 December 2026

1. C1. Follow OpenAI family 245 to its comparator and exact proof. Check the
   declarations and signature, dependency revisions and permitted axioms. Replay
   the unedited modules and the completed local project from a fresh kernel.
2. C2. Define an independent syntax with cutoff substitution, seven rules,
   full β, finite paths and absence of infinite chains. Translate both ways.
   Relate subjects, expected types and declarations without any functionality.
   Test annotation steps, capture avoidance, and a nonfunctional specification.
3. C3. Test whether WN for just well-typed applications of two normal lambdas
   in normal contexts implies SN. Use subject reduction, context transport
   and induction, then C1. Avoid assuming context normalization up front.
4. C4. Seek a bound uniform in contexts, signatures and sort universes by
   projecting raw terms into finitely many shapes for each size. Prove step
   lifting as well as projection. No computable rate is presumed.
5. Falsification and review. Check actual reductions, a top sort without a
   higher sort, empty cases and hypotheses against the historical sources.
   Obtain separate internal mathematical and Lean audits. Record limits.

## Follow-up on the stronger result

C3 was resolved with a structural induction giving one normalizing path,
avoiding the invalid claim that normalizing children preserves every path.
C4 uses tree depth, which is at most the total number of syntax nodes.
C5 arose from the fact that a normal term whose root is not a lambda
cannot create an application redex when substituted. The proof generalizes
this observation to repeated changes, chosen per free occurrence. C6 then
follows without assuming the later terms are typable.

## Verification notes

The first Mathlib extraction stopped before finishing. After confirming that
the process had ended, the cache tool unpacked the remaining 1,169 cached
files. All 33 upstream modules subsequently compiled from their pinned sources.
The bridge initially needed explicit unfolding of renaming on variables.
For lifting redexes, direct inversion on a computed expression failed. The
final proof keeps an equality and inverts it before the head contraction.
A draft of the axiom reporter requested an unsupported pretty-print option.
The current reporter uses plain Lean output. None of these fixes changed
the upstream proof.

## C7. Exact lengths to normal form

Distinguish a prefix from a completed reduction. The extra endpoint
condition matters even for typed terms. Corollary 5 and
[`input_finishes_iff`](../formal/TLCA9/Inputs.lean#L248) prove that
changing inputs preserves exactly which lengths can end in normal form.
This uses C5's two simulations and no system normalization premise.
[Worked.lean](../formal/TLCA9/Worked.lean) checks the typing and proves
that the only finishing lengths in the example are two and four.
Both relations also admit an unfinished run of three steps.

## C8. Arbitrarily many missing lengths, 14 December 2026

[Issue 1](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/issues/1) continues the three-copy example of C7.
We found the fixed example on main at `e5ab080`. The counting argument
already allowed an arbitrary number of pending copies. The revised
[proof](../formal/TLCA9/Worked.lean#L257-L265) makes the arity, context
and typing derivation vary together. For every natural number d, a single
typed term has finishing lengths {2, d + 3} and prefix lengths 0 through
d + 3 in both relations. This resolves the gap question here.

Duplication is a classical source of unequal lengths.
[Sørensen, Remark 1.7.48 and §1.8](https://di.ku.dk/forskning/Publikationer/tekniske_rapporter/tekniske-rapporter-1997/97-27.pdf#page=72)
gives a two-copy example and discusses extremal lengths of developments.
The present proof counts every order in the annotated calculus and
transfers the exact set of lengths to changing inputs. This comparison
is not an exhaustive priority search.

**Open here.** Subtract the least finishing length from every finishing
length of a strongly normalizing typed term. Can every finite set of
natural numbers containing zero arise this way in the same system?
C8 realizes every two-element set of this form. C7 reduces the question
to ordinary β.

## Publication checklist for every paper update

Follow the [publication standard](../AGENTS.md) for this paper and future
companions. Keep the independent verification of TLCA 9 and its extensions in scope.
Distinguish OpenAI's proof from the results proved here. Keep unresolved
questions and unverified variants separate.

1. Keep `paper/normalization.tex` as the only paper source. Publish its
   compiled PDF and standalone source ZIP alongside it. Keep the build
   command in the README.
   Update the Lean checks when changing a mathematical claim or example.
2. Build the PDF from a clean source directory. Inspect every page, check
   the references and compare the claims with the Lean results.
3. Publish the source, matching PDF and ZIP on the public default branch.
   Verify all three files and their README links on GitHub before closing
   the update.
