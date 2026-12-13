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
