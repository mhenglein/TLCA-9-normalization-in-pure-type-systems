# TLCA 9. Weak versus strong normalization in pure type systems

**Yes, for full β reduction.** [OpenAI proved](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/TypeSystem/Normalization.lean#L82)
that if every legal expression has a path to normal form, every reduction
from every legal expression terminates. The hypothesis in
[TLCA Problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html) covers
the whole system, including open contexts, both sides of judgements and
steps in annotations. Sorts are arbitrary and rules may have multiple outputs.

[Paper (PDF)](paper/normalization.pdf) ·
[LaTeX](paper/normalization.tex) ·
[Source ZIP](paper/normalization-source.zip) ·
[Lean proof](formal/TLCA9.lean#L10) ·
[Verification guide](STATE.md) ·
[Run the checks](#check-the-proof)

We replayed OpenAI's proof and [proved our independent statement equivalent](formal/TLCA9/Transfer.lean#L11).
It suffices to find a normal form for every typable application of two
normal lambdas in a context of normal declarations. When all tests pass,
one classical function of initial depth, including annotations, bounds
runs from legal starting terms.

## Which lengths reach a normal form?

Before each β step, each free variable occurrence may independently receive
a normal term whose root is not a lambda. Only contractions count as steps.
This preserves weak and strong normalization,
all prefix lengths and [every exact finishing length](formal/TLCA9/Inputs.lean#L229-L252),
even for untyped terms.

A [typed example](formal/TLCA9/Worked.lean#L277-L310) can finish in two or
four steps. It can take three steps, but cannot finish then. For any
nonnegative integer d, let `g` take `d + 2` arguments of type `U` and return `U`.
With `x : U` and `I = λz:U. z`, consider

```text
(λu:U. g u … u) (I x)
```

Reducing `I x` first leaves one step. Contracting the outer redex first
leaves `d + 2` independent copies. [Lean verifies](formal/TLCA9/Worked.lean#L247-L265)
that in both relations **the finishing lengths are exactly 2 and d + 3**.
The prefix lengths are exactly 0 through d + 3.

## Check the proof

Use Lean 4.34.1. On Apple silicon macOS or x86-64 Linux, the first command
installs it locally and can be skipped if it is already on your PATH.

```sh
bash scripts/bootstrap.sh
bash scripts/standalone.sh --finishes
bash scripts/check.sh --online
```

The focused check needs only Lean and Bash. Omit `--finishes` to include
the examples and other base-library results. The full check downloads
dependencies, compares the pinned sources and exact axiom sets, and replays
the proofs in a fresh kernel. See [requirements and checks](research/verification.md).

## Build the paper

With [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0),
run `python3 scripts/paper.py` to build the PDF and ZIP or add `--check`
to verify both. The ZIP includes standalone instructions.

Marcus Henglein used Codex for analysis, formalization, writing, tools and
internal reviews. No priority or external peer review is claimed. βη and
the K extension are outside these checks.

[Sources](sources/README.md) · [Citation](CITATION.cff) ·
[MIT](LICENSE) · [OpenAI files (Apache 2.0)](formal/OAI/LICENSE)
