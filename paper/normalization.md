# One-redex tests and changing inputs in pure type systems

Marcus Henglein · 13 December 2026 · [PDF](normalization.pdf) · [LaTeX](normalization.tex)

**TLCA Problem 9.** For full β reduction, the answer is yes. OpenAI proved the
general theorem in 2026. This note checks its scope, proves an independent Lean
formulation equivalent, and derives two refinements. One uses tests with a
single redex. The other lets each free occurrence receive a normal term
whose root is not a lambda before each contraction. This preserves even
the exact lengths to normal form.

## 1. A term that still has work to do

Take a sort U with two axioms, U ∶ V and U ∶ W. Let V and W have no axioms
above them. Allow both V and W as the output sort of products with input
sorts (V,V) or (U,U). In context x ∶ U put

    I = λz:U. z
    D = I x
    M = λy:D. y

The sort U has sort V, so Πz:U. U has both sorts V and W. Thus I has this
product type. The application D has type U. Since U itself is a sort, D can
serve as a binder annotation. The rule (U,U,V) forms Πy:D. D, the type of M.

The body y cannot step. Nevertheless M reduces in one step to λy:x. y
because D contracts to x. There is no further redex. A procedure that skips
annotations would already stop at M.

[Examples.lean](../formal/TLCA9/Examples.lean) checks the two axiom outputs,
both product outputs, open typing, the annotation step and the normal endpoint.
Here U,V,W are the literal sorts numbered 0,1,2. No claim that the whole
example system normalizes is needed.

## 2. Exact question

Fix any set S of sorts, any relation A on pairs of sorts and any relation R on
triples. A raw term is a variable, sort, application, annotated lambda or
dependent product. A binder scopes over the second child only. One β step
contracts one application of a lambda by capture-avoiding substitution, at
the root or within either child of any binary constructor. A normal form
has no such step. A term is weakly normalizing (WN) if some finite path,
possibly empty, reaches a normal form. It is strongly normalizing (SN) if no
infinite path starts there.

The judgement Γ ⊢ m ∶ T uses the following rules.

1. Start with a sort axiom in the empty context.
2. Given Γ ⊢ D ∶ s, append fresh x ∶ D and derive x ∶ D.
3. With the same premise, carry any previous judgement into the extension.
4. Form Πx:D. B at sort k when D has sort i, B has sort j under x ∶ D,
   and (i,j,k) belongs to R.
5. Type λx:D. b at Πx:D. B when b has type B under the binder and the
   product itself has a sort.
6. Apply a term of type Πx:D. B to a term a of type D, obtaining B[a/x].
7. Replace a type by a β-convertible type that has a sort. Conversion is a
   finite zigzag on raw terms, with no need to type intermediate expansions.

A valid context is finite and each declared type has a sort in its preceding
prefix. A term is legal if it occurs on either side of a derivable judgement.
Only the chosen expression reduces. The external context stays fixed.

**Theorem 1 (OpenAI, β case of Barendregt, Geuvers and Klop).** If every
legal expression in every valid context is WN, every such expression is SN.

The quantifier over terms lies inside each system property. One WN
expression alone does not give this implication. No choice of a unique type
or output sort occurs in the assumptions. The set S may be infinite or empty.

### Why this is the historical statement

[Geuvers, definitions 4.2.1 to 4.2.4, 4.4.2 and conjecture 8.1.2](https://www.cs.ru.nl/~herman/PUBS/Proefschrift.pdf)
uses named variables and counts either side of a judgement. The Lean
[statement](../formal/TLCA9/Statement.lean) numbers variables by distance
from their binder or position in the open context. To pass from names to
indices, read the current names newest first. Under a binder prepend its
fresh name only for the body. For the reverse direction assign fresh names
successively. These two traversals undo one another up to renaming. A raw
conversion chain may use additional free variables. For any finite chain,
reserve distinct fresh names for its extra indices, or assign them fresh
indices above the context. This also explains why conversion is unrestricted.

In the thesis a context must admit some judgement. A derivation implies prefix
validity. Conversely a nonempty valid context admits its last variable
judgement. An empty context without any axiom contributes no expressions
under either convention. The Lean theorem `typable_iff` removes the context
guard exactly. The theorem `legal_step` proves closure under a raw step in the
same context. For a type on the right, regularity gives a literal sort, which
cannot step, or a sorted subject, to which subject reduction applies.

The names-to-indices explanation above is mathematical. The two Lean
presentations both use indices. No theorem about parsing a particular named
syntax is assumed or claimed.

### Proof by transfer

[Bridge.lean](../formal/TLCA9/Bridge.lean) maps the five constructors bijectively.
The local syntax shifts at a cutoff and substitutes for one index. OpenAI
renames free indices and uses simultaneous substitutions. The comparison
has two identities. Shifting at k renames each i ≥ k to i+1. Substitution
at k leaves lower indices alone, replaces k by the argument, and lowers
larger indices by one. Under a binder the cutoff increases by one and the
argument shifts by one. Induction proves both identities, including the
unshifted annotation case.

Induct on the seven step rules in both directions, using the substitution
identity at the root. Concatenation and reversal turn conversion zigzags into
the equivalence closure and back. Induction on typing derivations translates
all seven typing rules. Induction on context formation and case analysis
on the two sides of a judgement translate validity and legality. Finite paths
and normal endpoints then agree. An infinite path translates pointwise. For
the converse link with accessibility, a failure of accessibility allows one
to choose a successor that again fails accessibility and iterate. An
accessible term cannot start such a chain.

Thus the two WN predicates agree and the two SN predicates agree. Every
specification in either presentation has an exact counterpart. The theorem
`problem_iff` in [Transfer.lean](../formal/TLCA9/Transfer.lean) proves
equivalence of the universal assertions before the proof of Theorem 1
is imported. Applying the pinned theorem gives `problem9` and
`geuvers_beta` in [TLCA9.lean](../formal/TLCA9.lean). Regularity also shows
that WN of all subjects suffices. The result covers expected types and
each declaration in its original prefix, as recorded by `both_sides`. ∎

### Where the original proof does the hard work

The following guide summarizes the candidate and diagonal arguments in
[OpenAI's proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/paper.pdf). The transfer above uses that proof.

* A failure of SN gives a typed bad application with SN children. A finite
  derivation uses only finitely many axiom and product tuples. Take their
  endpoint sorts. Assign all other sorts to one retained sort. This maps the
  derivation, including raw conversion, into a finite system. Every old step
  maps to a step. Inclusion followed by the retraction transfers WN to that
  system. An axiom in the derivation supplies the retained sort.
* For a normal type, record the whole set of sorts that can classify it.
  These sets are the vertices of a finite graph. A product tests its domain
  contravariantly and its codomain covariantly. This gives the two edge signs.
  Propositions 20 and 21 propagate the candidate argument over components
  and give closure of SN under the required typed applications.
* Without an odd signed cycle the component uses the ordered fixed point of
  Proposition 22. If no product triple lies wholly inside the component,
  Proposition 25 applies. The remaining case uses the observation construction
  of Proposition 34. Here observations test a term against argument stacks.
  Semantic substitution and transport of reduction allow dependent application.
* The last construction requires an exclusion. In a forbidden configuration,
  the labelled calculus builds a proof-mode term at a terminal formula
  (Proposition 57). Erasing mode labels retains annotations. WN supplies a
  finite ordinary normalization of that open term. Lifting it by Lemma 35
  would leave a proof-mode inhabitant with normal erasure, impossible by
  the descent of Lemma 58. Data-mode inhabitants do not refute that descent.
  This proves Proposition 59 and discharges the remaining premise in Lean.

The last two lines of reasoning meet in
[Normalization.lean](../formal/OAI/Computability/TypeSystem/Normalization.lean).
The finite-only argument receives the proved exclusion. Finite restriction
then discharges the global claim.

## 3. A smaller family of tests

Call a context normal if each stored declaration is normal. Test just the
typable applications

    (λx:A. b) (λy:D. d)

in normal contexts for which both abstractions, including their annotations,
are normal. Each test has precisely one redex. Ask whether it has **some**
finite normalization. This is generally an infinite family of tests.

**Theorem 2.** All tests pass if and only if the system is WN, and hence if
and only if it is SN. If any legal term starts an infinite reduction, a test
somewhere in the same system has no normal form.

**Proof.** First suppose that every declaration in Γ is WN. Normalize the
declarations in prefix order. Maintain a typed identity from the original
context into the new one. When D has sort s, transport that judgement by
the identity. If D reduces to normal D′, subject reduction gives D′ the
same sort. Extend the new context by D′. Its newest variable can still be
given type D by conversion, since the transported D has a sort. Old
variables weaken. Thus the typed identity extends. In particular, any
original judgement can be made in the normal context without changing its
subject or its expected type.

Now prove WN of a typable subject by induction on its syntax, assuming WN
of the declarations in its own context. A variable or sort is done.
For either binder, generation supplies a sorted domain. Normalize that
domain by induction. Its WN makes the body induction applicable in the
original extended context. Combine the two paths under the binder.

For f a, generation supplies typings of f and a. Normalize both by induction
to g and c. Subject reduction types g c. If g is not a lambda, g c is normal.
If both are lambdas, transport the judgement to the normal context above
and apply the test. Otherwise g is a lambda and c is a normal non-lambda.
Substituting c into the normal body cannot expose a redex. A new redex would
need a formerly variable function position to become a lambda. Shifting
under a binder preserves both normality and the non-lambda condition.
The single contraction therefore ends in a normal form.

Induction on valid prefixes now supplies WN of all declarations. Regularity
covers the other side of every judgement. This proves system WN without
using system SN. Apply Theorem 1. This uses OpenAI’s typing metatheory for the test lemmas and
its full normalization argument for the last implication. Conversely SN
implies WN by following
successors until none remains. Contraposition gives the obstruction claim. ∎

The key order matters. Normalizing the children may discard a divergent
path. It is enough to produce one terminating path here. Only after deriving
WN for **every** legal expression do we invoke Theorem 1. No step tries to
convert an arbitrary infinite path into an infinite path with normal children.
See [Tests.lean](../formal/TLCA9/Tests.lean) and `obstruction`.

## 4. A common bound independent of the system

Give a leaf depth zero. At an application, lambda or product take one plus the
larger child depth. Count the annotation.

**Lemma 3.** There is a single function C on natural numbers such that every
finite reduction prefix from any SN raw term of depth at most d has length
at most C(d). The same function works for every sort universe.

**Proof.** Ordinary β is finitely branching. If finite prefix lengths from
a term were unbounded, some immediate reduct would have unbounded lengths,
since otherwise a finite maximum plus one would suffice. Iteration gives
an infinite path. Conversely an infinite path has unbounded prefix lengths.

At depth k in binders, keep every index below k. Replace each larger or
equal index and every sort by index k. This is one inert free leaf. Retain
both children of each constructor. The map commutes with shifting and with
substitution when the corresponding depth is adjusted. A step maps to a
step. Conversely no new lambda can be created in a function position, so
each step of the image lifts to one in the source with the prescribed image.
Thus the sets of possible prefix lengths agree, including zero.

There are finitely many images at depth bound d starting with k = 0.
At a leaf there are k+1 choices. At a binder only the second child increases
k. Take a common bound over the bounded members of this finite list, using
zero for the others. This choice depends only on d. It need not be possible
to tell which members to use by this proof. ∎

[Shape.lean](../formal/TLCA9/Shape.lean) and [Bounds.lean](../formal/TLCA9/Bounds.lean)
use only Lean's base library. The bound is classical and no computable rate
for typable terms is claimed.

## 5. Allowing new inputs before every contraction

Permit a simultaneous change to any set of free variable **occurrences**.
Different occurrences of the same variable may receive different terms.
Every inserted term must be β-normal and must not be a lambda at its root.
It may be arbitrarily large or ill-typed. Shift its free indices past all
surrounding binders to prevent capture. Sorts stay fixed. After that round
take exactly one full β step. The choices may change before each contraction.
A replacement alone never counts as a step. Only the starting term has to
be legal for the system conclusion. Typing and conversion are unchanged.

For example D from section 1 has only the ordinary successor x. Under the
new rule it can reach any variable in one step. Thus even a legal starting
term can have infinitely many successors.

**Theorem 4.** For every raw term the two relations have exactly the same
sets of finite prefix lengths, the same WN property and the same SN property.
Consequently the tests of Theorem 2 suffice for strong normalization with
changing inputs, bounded by C(d) for the **initial** depth d. System WN for
the new relation also implies system SN for it.

**Proof.** Write Fₖ(m,u) for a permitted filling of m inside k binders.
Under a binder use k+1 for the body. A free occurrence at index i ≥ k may
receive any permitted term lifted by k. The lifted term contains none of
the k surrounding variables.

Filling is stable under inserting a binder and under contracting one.
In particular if Fₖ₊₁(b,b′) and Fₖ(a,a′) hold, so does
Fₖ(b[a/0], b′[a′/0]). Prove this by induction through the body, increasing
the substitution index under each binder. In the replacement case inserting
one binder raises the payload by one more. Removing one binder lowers it
by one. Substitution never enters a slot of the payload bound by that binder.
The index being replaced in the original body cannot itself have been filled.
Duplication copies an allowed filling, and erasure discards it.

Each step from u then lifts to a step from m with related results. No step
can occur inside an inserted term, and no inserted term can supply the lambda
of a new redex. At a root contraction use the substitution fact just proved.
Conversely any redex of m remains at the same position in u, and contracting
both leaves related results. The argument treats annotation positions
exactly like the other children.

For a run of n+1 changing-input steps, write the first as a filling followed by
one ordinary step. By induction its remaining n steps give an ordinary prefix
of length n from that reduct. Prepend the first contraction and lift the whole
prefix back through the first filling. This avoids any assumption that two
rounds of replacements compose. The reverse inclusion uses identity fillings.
The same lifting works for a path to a normal form, since the forward
simulation reflects normal endpoints. Ordinary normal forms admit no new step.
For SN, an infinite changing-input path would violate the ordinary length bound.
The other direction again uses identity fillings. Apply Theorem 2 and Lemma 3. ∎

### Which lengths reach a normal form?

For a relation Q write `L_Q(m)` for the set of lengths n for which exactly
n steps from m lead to a term with no Q-successor. This records more than
the set of prefix lengths or the existence of one terminating path.

**Corollary 5.** For every raw term, ordinary β and changing-input reduction
have exactly the same sets of lengths to a normal form.

**Proof.** Given Fₖ(m,u), lift an ordinary normalizing path from u to m,
one step at a time. The lengths agree. At length zero, a step from m would
push forward to a step from u, contradicting normality. For a positive
length, pull back the first step and use induction on the resulting filling.

Now induct on the length of a changing-input path to a normal form.
At length zero there is no ordinary step because identity fillings are
allowed. Otherwise write the first step as a filling of m to u followed
by a contraction to v. Induction gives an ordinary normalizing path from
v. Prepend the contraction and lift through the first filling. In the
other direction use identity fillings throughout. Ordinary normal forms
remain normal under the extended relation. ∎

**A missing length.** In the system of section 1, extend the context by
g ∶ U → U → U → U. Here the arrow denotes a nondependent product, formed
using (V,V,V). With D = I x, put N = (λu:U. g u u u) D. The body has type
U under u ∶ U, so the abstraction has type U → U and N has type U.

    N → (λu:U. g u u u) x → g x x x
    N → g D D D → g x D D → g x x D → g x x x

These are the only first choices. Once there are three copies of D, any
order requires exactly three more contractions. A prefix of length three
exists, yet neither relation can finish in three steps. The two sets of
finishing lengths are {2,4}. This example is a calculation on paper.
Lean checks the general equality in
[`input_finishes_iff`](../formal/TLCA9/Dynamics.lean#L111).

### Why both restrictions matter

Allow a reducible replacement for x, and
repeatedly insert I x then contract back to x. Allow a normal lambda instead,
and start with the typed normal application f x. Replace both variables by
δ = λz:U. z z. The resulting δ δ contracts to itself. This is an untyped
payload experiment. The source judgement, normality of δ and its self-loop
are checked in [Dynamics.lean](../formal/TLCA9/Dynamics.lean). The general
binder proof is in [Inputs.lean](../formal/TLCA9/Inputs.lean).

## 6. Attribution and limits

The [original TLCA entry](https://tlca.di.unito.it/opltlca/opltlcasu16.html)
credits Barendregt, Geuvers and Klop and lists Morten Heine Sørensen as
submitter. Earlier restricted results include
[Sørensen, Theorem 3.5.20](https://di.ku.dk/forskning/Publikationer/tekniske_rapporter/tekniske-rapporter-1997/97-27.pdf),
[Barthe, Hatcliff and Sørensen](https://doi.org/10.1016/S0304-3975(01)00012-3)
and [Mull's translation](https://nmmull.github.io/pdfs/thunk.pdf).
[OpenAI, family 245](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/245.md)
supplies Theorem 1 and its Lean proof. We found no missing formal step in
that implication. The independent statement, transfer and refinements here
build on it. They do not shorten the main candidate argument.

A related idea occurs in [Accattoli and Guerrieri, Lemma 3 and Proposition 4](https://www.irif.fr/~giuliog/implementinglong.pdf)
for substitution of inert terms in open call-by-value evaluation. Theorem 4
uses full annotated β, arbitrary independent occurrences and repeated changes.
We make no claim to priority for these consequences.

[Pradhan, Vick, Fang and Kwan](https://github.com/localmotiveproofs/PTS-beta-eta)
study βη-conversion. [Villatoro, Theorem 1.1](https://hexagonmath.org/pdf/2612.00215v1)
studies Barthe's K extension. Neither development is imported or verified here.
The separate comparison between conversion systems in Geuvers 8.1.3 is
also outside this claim.

### Formal checks and authorship

The [Lean sources at d7a3556](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/tree/d7a3556f2cde37f799dffcbd78367c94672e0ce4/formal)
use Lean 4.34.1. The project compares the challenge definitions and theorem
header with OpenAI’s solution and replays the dependencies of 47 theorems.
All 33 original modules are unchanged. The checks permit only `propext`,
`Quot.sound` and `Classical.choice`. The standalone check includes Corollary 5.
The system results require the full build. We did not run the Comparator CLI
or a second kernel implementation. See [the verification record](../research/verification.md).

Marcus Henglein used Codex for analysis, formalization, writing and internal
reviews. There was no external peer review.
