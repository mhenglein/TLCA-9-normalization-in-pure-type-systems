# Internal mathematical review, 13 December 2026

A separate read-only reviewer examined the historical sources, the manuscript,
the test theorem, the shape and depth proofs and the changing-input extension.
This was an internal model review. No external reviewer was contacted.

**Initial objection.** Normalizing the children of a nonterminating term can
delete an infinite path. Also, OpenAI's Proposition 59 uses an arbitrary
open term. One cannot simply replace its WN premise by the smaller tests
inside the diagonal argument.

**Resolution.** The reviewer checked the separate proof in
[Tests.lean](../formal/TLCA9/Tests.lean) and withdrew the objection. The
induction asks for one terminating path only. It derives full WN before
the main theorem is invoked. It first handles subjects in contexts with WN
declarations. A typed identity transports the test to a normal context.
This avoids assuming WN of the entire system during the induction.
The note makes this order explicit.

The reviewer found the depth proof valid for full annotated depth. It uses a
classical bound over a finite cover, without asserting a computable rate.
The changing-input proof works even with infinitely many successors because
each finite prefix length occurs under ordinary β. The reviewer checked that
the result permits ill-typed intermediate expressions and does not claim
subject reduction for the extended relation.

The reviewer also checked the credit to prior authors and the separation of
βη and K. The main BGK implication still relies on OpenAI. No priority
conclusion follows from this review.

## Follow-up on Corollary 5

A separate internal model review checked the exact-length argument before
reading [the Lean change](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/6bedc467daf81893ee9796f2da7668f8f8cdc20b/formal/TLCA9/Dynamics.lean#L92-L126).
The normal endpoint condition is essential. A prefix can have length three
even when the only lengths to a normal form are two and four.

The reviewer also checked the typed example in the [LaTeX paper](../paper/normalization.tex).
Giving the head variable `g` three arguments of type `U` makes the example
typable using the product rule `(V,V,V)`. The general equality of finishing
lengths holds without a typing hypothesis.

A follow-up review compared the displayed reductions with
[Worked.lean](../formal/TLCA9/Worked.lean). It checked the indices of
`x`, `g` and `u`, the two possible first steps and the count of pending
copies. This covers all six orders of reducing the three copies. The proof
of the exact lengths uses no normalization assumption on the system.

## Journal manuscript

An independent internal reader compared the revised manuscript with the
[previous LaTeX](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/d843fed160b7752b081d97e0b895b2ad6e3ecb42/paper/normalization.tex).
The revision retains the five main results and the examples. The proof
of Theorem 2 now identifies the finite branching argument used to obtain
a normal endpoint. Corollary 5 describes the two starting terms explicitly.
Example 5.3 starts from the normal variable `x` before filling it with
`I x` and contracting back to `x`.

## Review of the revision of 14 December 2026

An independent internal reader derived the variable-arity argument,
then compared the implementation and revised Section 5 with the previous
three-copy example. The product rule is (V,V,V), and the variable g has
one arrow for each occurrence of u. The head cannot become a redex in
the ordinary reduction. Progress at every positive count rules out
stopping early, while strict decrease rules out any longer run. For zero
copies the outer contraction erases the argument. For one copy the two
lengths coincide. The prefix formula for positive arity includes the tie.

The reader also checked the shortened proof of Corollary 5. Pulling back
an ordinary path preserves a normal endpoint by step matching in the
opposite direction. The reader flagged a missing restriction in the README.
The uniform bound there now applies explicitly to legal starting terms.
Neither that bound nor the typing of a changing-input successor is needed
to transfer finishing lengths. This was a source review, separate from
the kernel checks and from external peer review.
