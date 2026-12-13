# TLCA 9. Weak versus strong normalization in pure type systems

[TLCA Problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html)
asks whether weak normalization implies strong normalization.

**Yes, for full β reduction.** If every legal expression in every valid context
has **some** path to a normal form, then **every** reduction path terminates.
The hypothesis covers the whole system.

[OpenAI proved the general theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/TypeSystem/Normalization.lean#L82).
We replayed OpenAI's proof and proved that our [independent Lean statement](formal/TLCA9/Statement.lean#L88-L95)
is equivalent. Both cover arbitrary sorts, open contexts and multiple
outputs for both axioms and product rules.

[Paper (PDF)](paper/normalization.pdf) ·
[Editable LaTeX](paper/normalization.tex) ·
[Download LaTeX source (ZIP)](https://raw.githubusercontent.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/main/paper/normalization-source.zip) ·
[Lean proof](formal/TLCA9.lean#L10) ·
[Verification guide](STATE.md) ·
[Run the checks](#check-the-proof)

**What’s checked.** Lean verifies all five main results, the worked
examples and the counterexamples. The [two-path example](formal/TLCA9/Worked.lean#L157-L210)
can reach normal form in exactly two or four steps. Three steps are
possible, but never end in normal form.

**Scope.** We found no gap in the β proof. A shorter independent proof
and a computable bound for a suitable typed subclass remain open here.

## Further results

* **One-redex tests.** It suffices to find a normal form for every typable
  application of two normal lambdas in a context of normal declarations.
  Only the outer application can contract. There can be infinitely many tests.
* **Changing inputs.** Before each β step, each free variable occurrence
  may independently receive any normal term whose root is not a lambda.
  This preserves weak and strong normalization, all finite prefix lengths
  and the [exact lengths to a normal form](formal/TLCA9/Dynamics.lean#L111).
* **A common bound.** For any system that passes the tests, one function
  bounds the number of steps from a legal expression, even with changing
  inputs. It depends only on the initial depth, including annotations.
  The proof gives no algorithm for computing the bound.

The [annotation example](formal/TLCA9/Examples.lean) shows why types count.
In `λy:((λz:U. z) x). y`, the body `y` is normal. Its type still reduces,
giving `λy:x. y`.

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
65 theorems and replays their dependencies in a fresh Lean kernel.

For a smaller check with only Lean and Bash, run `bash scripts/standalone.sh`.
It verifies the independent definitions, examples, depth bound and changing
inputs. The main implication requires the full check.

## Build the paper

[The source package](paper/normalization-source.zip) contains the editable
LaTeX, its bibliography, the license and build instructions. From the
repository root, use [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0).
The first run may download TeX packages.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode paper/normalization.tex
```

This writes `paper/normalization.pdf`. Inside the extracted ZIP, use the
same command with `normalization.tex` as the filename. To rebuild the
PDF and ZIP together, run `python3 scripts/paper.py`. Add `--check` to
verify both against a clean build without overwriting them.

## Credit and scope

Marcus Henglein used Codex for analysis, formalization, writing, tooling
and internal reviews. This project makes no priority claim. It does not
verify βη or the K conjecture.

[Sources](sources/README.md) · [Citation](CITATION.cff) ·
[MIT for this project](LICENSE) · [Apache 2.0 for OpenAI files](formal/OAI/LICENSE)
