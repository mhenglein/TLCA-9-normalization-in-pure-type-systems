# Publication standard for TLCA 9

Apply this standard to the main manuscript, technical companions and appendices,
including every later update. Preserve stricter research and review requirements.
Keep all changes and build products inside this checkout. Use one writer per file
and bounded builds on a shared machine. Check the working tree and live branches
before editing. Preserve unrelated work and coordinate with any active writer.

## Mathematical content

- State the question, principal result and central idea early. Give enough
  definitions, proofs and examples for a specialist to read the argument
  without opening the code. Put long constructions and implementation details
  in a technical appendix where appropriate.
- Compare each revision with its predecessor. Preserve definitions,
  quantifiers, assumptions, proof dependencies, examples, counterexamples,
  qualifications, citations, authorship and the disclosure of AI assistance.
  Distinguish prior work, refinements, unproved ideas and open questions.
- Credit OpenAI for the general full β theorem. Retain the arbitrary sort set,
  relational rules, open contexts, both sides of judgements and reduction in
  annotations. Keep βη and the K extension separate. Make no unsupported
  priority or peer-review claim.
- Compare every formal claim with its actual Lean declaration. Keep direct,
  revision-pinned declaration links, toolchain and reproduction commands in a
  verification section or appendix. State the exact scope of machine checks.
  Preserve source pins, axiom audits, kernel replay and independent review.
  Update the proofs and checks with any changed result or example.

## Manuscripts

- Use editable LaTeX as the only paper source. Use the standard single-column
  `article` class, 11 pt on A4, margins near 3 cm, Latin Modern or Computer
  Modern text with matching mathematics, and black on white. Use justified,
  naturally indented paragraphs, a conventional title, author, date, abstract,
  numbered sections and subsections, plain page numbers and unobtrusive links.
- Let LaTeX paginate. Avoid page targets, manual page layouts, forced breaks,
  banner headings, decorative rules, colored text, shaded boxes and repeated
  disclosures. Use a consistent style across manuscripts.
- Use semantic theorem, proof, definition, example and remark environments.
  Set notation in math mode, align derivations and inference rules, and use
  automatic labels, references and citations. Prefer standard packages such
  as AMS-LaTeX, mathtools, microtype, booktabs, hyperref and cleveref.
  Use BibTeX or a complete equivalent bibliography. Keep macros minimal.
- Use clear academic English. Keep progress reports and verification
  inventories out of the main argument.

## Checks and publication

1. Build each paper from clean sources. Keep the documented command and
   requirements current. For this paper use `python3 scripts/paper.py` to
   build the PDF and source ZIP, then `python3 scripts/paper.py --check`.
   Include every local input, bibliography, figure and style in its archive.
   Check that a fresh extraction rebuilds the published PDF.
2. Inspect the log, references, embedded fonts and links. Render and inspect
   every page for missing glyphs, overflows, alignment, spacing and page
   transitions. Resolve material warnings. Check links and numbering in all
   supporting files.
3. Obtain an independent reading for clarity and mathematical fidelity.
   Recheck affected claims after edits. Run the repository checks in the
   README, including the exact axiom comparison and both fresh kernel
   checks. Use a clean Linux build for the full replay where appropriate.
4. Keep the README concise. Link the primary PDF, editable source, standalone
   source package, Lean proof and reproduction steps directly. Preserve
   `paper/normalization.pdf` and existing public links. Retire duplicate
   formats only after preserving their unique content and fixing links.
5. Follow the repository's review and integration rules. When publication
   is authorized, publish matched sources, PDFs and archives together on
   the default branch. Verify the live commit, checks, links and downloaded
   bytes. Record the commit, evidence, scope and remaining gaps. Do not
   submit papers, contact researchers or change authorship without separate
   authorization.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
