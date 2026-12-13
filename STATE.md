# Project state

Verification on 13 December 2026.

**C1 and C2.** The β theorem is OpenAI's existing result. An independent
formulation of [TLCA 9](research/problem.md) has been proved equivalent in Lean.
The original 33 modules and the local development compiled. A fresh kernel
accepted all 11,315 dependencies and target declarations for 46 theorems.

**C3 to C6.** The local Lean proofs cover the single-redex criterion, a bound
by complete syntax depth and β with independently changing free inputs.
The latter gives infinitely many possible successors while preserving every
possible finite prefix length. The raw extensions use Lean's base library
only. The system theorem uses OpenAI's normalization proof.

| Evidence | What to inspect |
|---|---|
| [Mathematical note](paper/normalization.md) | Statement, worked example, proof and scope |
| [Claim index](research/INDEX.md) | Individual results and dependencies |
| [Verification design](research/verification.md) | Kernel and source checks, limits |
| [Complete run](results/verification.txt) | Final online source verification, build, 46 reports and both fresh replays |
| [Pinned source check](results/pin-check.txt) | Full upstream SHA and interface comparison |
| [Upstream build](results/upstream-build.txt) | All 33 unmodified proof modules |
| [Axiom table](results/axioms.tsv) | Exact per-theorem axiom lists |
| [Kernel replay](results/kernel.txt) | Theorem names and size of the dependency closure |
| [Base-library check](results/standalone.txt) | Independent stock fresh replay |
| [Mathematical review](reviews/mathematics.md) | Original objection, resolution and scope |
| [Lean review](reviews/lean.md) | Formalization, kernel boundaries and follow-up |

No gap was found in the general β proof. The extensions provide additional
theorems. No shorter independent proof of the main implication or priority
claim is offered. βη and K are separate, unverified here. The reviews were internal model checks.
