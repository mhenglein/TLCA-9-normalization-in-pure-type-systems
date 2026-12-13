# TLCA 9. Weak versus strong normalization in pure type systems

[TLCA Problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html)
asks whether weak normalization of a pure type system implies strong
normalization. If every legal expression has **some** path to a normal form,
must **every** reduction path terminate?

**Yes for full β.** [OpenAI's theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/TypeSystem/Normalization.lean#L82)
proves the general case. The hypothesis covers all legal expressions in all
valid contexts. The theorem allows arbitrary sort sets and nonfunctional
axioms and product rules. Reduction includes type annotations.

For example, `λy:((λz:U. z) x). y` can reduce to `λy:x. y` even though its
body is already normal. The [worked example](paper/normalization.md#1-a-term-that-still-has-work-to-do)
checks this step in a system where one input can have two output sorts.

[Read the mathematical note and example](paper/normalization.md) ·
[See the independent statement](formal/TLCA9/Statement.lean) ·
[Inspect the final theorems](formal/TLCA9.lean) ·
[Check status and evidence](STATE.md)

## What is added here

* **Statement check.** A separate Lean development defines substitution at
  an index, conversion by zigzags and SN by absence of infinite paths.
  The [bridge](formal/TLCA9/Bridge.lean) proves both directions against the
  original declarations. [Transfer](formal/TLCA9/Transfer.lean) proves
  equivalence at the system level without importing the main theorem.
* **A smaller test family.** It suffices to check WN of typable applications
  of two normal lambdas in contexts of normal declarations. Each contains
  just one redex. The tests characterize system WN. They can still be infinite in number.
* **A larger reduction relation.** Before each contraction, individual free
  occurrences may receive arbitrary normal terms other than lambdas. Choices
  may differ even for two occurrences of the same variable. This adds infinitely
  many possible outputs to a simple typed example. The possible finite run
  lengths, WN and SN are exactly preserved on all raw terms.
* **A uniform bound.** One classical bound depending only on initial
  annotated tree depth works across all these systems, even with those
  replacements. No algorithm for the bound is given.

The main proof remains OpenAI's. No missing β proof was supplied by this
project. See [attribution and scope](sources/README.md). Nothing here
verifies βη or K, settles priority or represents external peer review.

## Reproduce locally

Use [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1), Python 3.9 or newer, Bash, curl and Git.
The first full build needs network access for the pinned dependencies and
Mathlib cache. On x86-64 Linux or Apple silicon macOS, `bash scripts/bootstrap.sh`
installs the pinned toolchain locally. On other platforms put it on PATH.
From this directory run

```sh
bash scripts/check.sh
```

The Git checkout includes 40 pinned OpenAI files. Pass `--online` to
fetch and compare all 41 upstream files, including the linked paper.
The check verifies hashes and the comparator interface, checks exact Git
revisions, builds the project, compares 46 axiom reports and replays the
theorems with their dependencies from an empty Lean kernel. It also rebuilds
the six base-library modules in a temporary directory and runs the stock
fresh checker on their combined import. Run the last check alone with

```sh
bash scripts/standalone.sh
```

That command needs only the pinned Lean toolchain and Bash. It checks the
independent syntax, examples, bound and changing-input proofs. The full
system theorem needs the complete build. See [verification details](research/verification.md)
for the trust boundary. All output and dependency checkouts stay under
`.work/` and `formal/.lake/`. The scripts do not publish anything.

## Credit and license

Marcus Henglein's project uses Codex for the analysis, Lean proofs of
the bridge and extensions, scripts, writing and internal reviews.
[OpenAI](sources/README.md#exact-β-proof) supplied the original general proof.
See [citation information](CITATION.cff) and [prior work](sources/README.md).

The [MIT license](LICENSE) applies to the original work here.
The unchanged OpenAI files listed in [the source manifest](sources/lock.json)
retain [Apache 2.0](formal/OAI/LICENSE).
