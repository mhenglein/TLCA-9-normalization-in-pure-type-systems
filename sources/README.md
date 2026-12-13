# Sources and attribution

Read on 13 December 2026. [lock.json](lock.json) stores local SHA-256
digests and original paths. The historical sources and the preprint are
linked below. The repository omits their local reading copies.
The [Apache 2.0 license](../formal/OAI/LICENSE) covers the unchanged
OpenAI files under `formal/OAI/` and `sources/openai/`, and the pinned
`formal/lean-toolchain`. The [scope snapshot](openai/245.md.txt) preserves
the upstream bytes as plain text. Its working links appear below.

## Question and prior work

* [TLCA Problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html)
  lists Morten Heine Sørensen as submitter
  and Henk Barendregt, Herman Geuvers and Jan Willem Klop as originators.
* [J. H. Geuvers, *Logics and Type Systems*, 1993](https://www.cs.ru.nl/~herman/PUBS/Proefschrift.pdf).
  Definitions 4.2.1 to 4.2.4, pp. 75-77,
  specify the variables, contexts and systems. Definition 4.4.2 on p. 94
  gives SN. Conjecture 8.1.2 on p. 186 includes the β question. The separate
  8.1.3 compares systems with different conversion rules.
* [Sørensen, Theorem 3.5.20](https://di.ku.dk/forskning/Publikationer/tekniske_rapporter/tekniske-rapporter-1997/97-27.pdf)
  treats generalized nondependent, clean, negatable systems. See also
  [Barthe, Hatcliff and Sørensen, 2001](https://doi.org/10.1016/S0304-3975(01)00012-3)
  and [Mull's thunkification report](https://nmmull.github.io/pdfs/thunk.pdf).
* A related observation about inert substitutions is in
  [Accattoli and Guerrieri, *Abstract Machines for Open Call-by-Value*, Lemma 3 and Proposition 4](https://www.irif.fr/~giuliog/implementinglong.pdf).
  Different evaluation rules and different payload conditions matter here.

## Exact β proof

The pin is [openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1).
The [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/paper.pdf) is dated 25 September 2026. The [scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/245.md)
links to [the challenge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TypeSystemNormalization.lean).
The [companion JSON](openai/TypeSystemNormalization.json) names the solution
module and theorem. The [challenge snapshot](openai/TypeSystemNormalization.lean.txt)
is plain text and cannot be imported by the project. The
[original proof sources](../formal/OAI/Computability/TypeSystem) are unchanged.

The [community project](https://mathcommunity.github.io/oai-math-revised/papers/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/)
reports an accepted comparator run. Its result is background, separate
from the independent local checks.

## Adjacent 2026 results

* [Pradhan, Vick, Fang and Kwan](https://github.com/localmotiveproofs/PTS-beta-eta)
  give a separate Lean development for βη-conversion, including a discussion of
  why this differs from Geuvers 8.1.3.
* [Francisco R. Villatoro, *Strong normalization for the K-extension of arbitrary pure type systems*, Theorem 1.1](https://hexagonmath.org/pdf/2612.00215v1)
  treats the additional K constant and its own contraction rule.

These works were consulted for scope. Neither adjacent formalization was
replayed here. The literature check is not an exhaustive priority search.
