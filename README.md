# TLCA 9. Weak versus strong normalization in pure type systems

[TLCA Problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html) asks
whether weak normalization implies strong normalization.

**Yes, for full β reduction.** If every legal expression in every valid context
has **some** path to a normal form, then **every** reduction path terminates.
The hypothesis covers the whole system.

[OpenAI proved the general theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/TypeSystem/Normalization.lean#L82).
This project states the problem independently in Lean, proves the two
statements equivalent and replays OpenAI's proof. It covers arbitrary sorts,
open contexts and multiple outputs for both axioms and product rules.

[Paper (PDF)](paper/normalization.pdf) ·
[Editable LaTeX](paper/normalization.tex) ·
[Read on GitHub](paper/normalization.md) ·
[See the Lean statement](formal/TLCA9/Statement.lean#L88-L95) ·
[Find each theorem and its checks](STATE.md)

## Why annotations matter

In `λy:((λz:U. z) x). y`, the body `y` is already normal. The type of `y`
still reduces, giving `λy:x. y`. The [Lean example](formal/TLCA9/Examples.lean)
checks this step in a system where a single input can have two output sorts.

## Further results

* **One-redex tests.** It suffices to find a normal form for every typable
  application of two normal lambdas in a context of normal declarations.
  Only the outer application can contract. There can be infinitely many tests.
* **Changing inputs.** Before each β step, each free variable occurrence
  may independently receive any normal term whose root is not a lambda.
  This preserves weak and strong normalization, all finite prefix lengths
  and the [exact lengths to a normal form](paper/normalization.md#which-lengths-reach-a-normal-form).
  For example, a term can finish in two or four steps but never three.
* **A common bound.** For any system that passes the tests, one function
  bounds the number of steps from a legal expression, even with changing
  inputs. It depends only on the initial depth, including annotations.
  The proof gives no algorithm for computing the bound.

## Check the proof

From the repository root on x86-64 Linux or Apple silicon macOS, run

```sh
bash scripts/bootstrap.sh
bash scripts/check.sh --online
```

The first command installs [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1)
inside this project. Skip it if that release is on your PATH.
Use Bash, Git, Python 3.9+ and curl. The installer also needs `shasum`
and `tar` with Zstandard support. The first build downloads dependencies.
Omit `--online` to skip the comparison against the 41 files on GitHub.

[GitHub Actions](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/actions/workflows/formal.yml)
checks the sources, builds all 33 original modules, compares the axioms for
47 theorems and replays their dependencies in a fresh Lean kernel.

For a smaller check with only Lean and Bash, run `bash scripts/standalone.sh`.
It verifies the independent definitions, examples, depth bound and changing
inputs. The main implication requires the full check.

## Build the paper

The LaTeX file includes the bibliography. From the repository root, use
[Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0).
The first run may download TeX packages.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode paper/normalization.tex
```

This writes `paper/normalization.pdf`. The fixed date makes repeat builds
with the same TeX bundle reproducible.

## Credit and scope

Marcus Henglein used Codex for analysis, formalization, writing, tooling
and internal reviews. This project makes no priority claim. It does not
verify βη or the K conjecture.

[Sources](sources/README.md) · [Citation](CITATION.cff) ·
[MIT for this project](LICENSE) · [Apache 2.0 for OpenAI files](formal/OAI/LICENSE)
