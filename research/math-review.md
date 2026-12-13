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
