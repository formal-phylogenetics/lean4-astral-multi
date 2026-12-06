# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the ASTRAL family and
  for this paper to be formalized in full, with decisions left to the agents.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension,
  Claude Agent SDK), one session with sub-agents; no earlier draft.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection of
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Sub-agents of Claude Opus 5.5, other than the writers,
  checked every statement against the paper before the proofs, compared the formal proofs with the
  paper's arguments, and checked the report's findings and account of the literature against the
  paper and the sources.

## Round 1 (2026-12-05 and 2026-12-06)

How it was made:

- Setup: the repository was started from the collection's templates, on its train (Lean and Mathlib
  `v4.37.0-rc1`), requiring lean4-phylogenetics, lean4-phylo-species-tree, lean4-astral and
  lean4-allman2011. The paper was read from its published version, with no TeX source; a sub-agent
  searched for later versions, errata and earlier formalizations, and read ASTRAL's code.
- Statements: the main session stated every claim of the paper, the cited results and the
  Challenge, and wrote the routes of the paper's proofs by hand; a sub-agent checked the statements
  against the paper, and its requests (a corrected docstring, the counting claims in the Challenge,
  a lemma on the search space, the link between the quartets around a branch and the library's
  notion) were applied.
- Proofs: sub-agents proved the files in parallel, each against the compiled statements of the
  others: the lemmas on the extended tree; the cited results (the extended-tree identity for any
  number of individuals, the maximum-likelihood length); the quartet score and the small sections;
  the dynamic program; consistency and the compared theorems; the branch lengths and Fig. 1; the
  equivalence with constrained trees on the individuals; consistency with the search space of
  Section 2.4. The main session integrated their work, made the proofs follow the paper's routes,
  and ran the cleanup.
- Checks: the main session ran the axiom audit, the route check and Comparator (Lean and NanoDa
  kernels); a sub-agent compared the formal proofs with the paper's arguments, and the proofs it
  found to depart were rewritten along the paper.
- Audit: the main session wrote the report and the README; a sub-agent gathered the literature, and
  another checked the findings and the literature section, whose corrections were applied.

Figures, from 2026-12-05 22:50:48 CST (UTC-6) to the commit that completes [`REPORT.md`](REPORT.md), 2026-12-06
00:50:59 CST:

- elapsed time: 2.00 hours;
- sub-agents: 15 launched by the main session, at most 7 running at once, with 2 resumptions;
  3.4 hours of sub-agent working time;
- sub-agents: 937 tool calls; tokens: 1.29 M output, 3.84 M input, 149 M cache reads;
- main session: 261 tool calls; tokens: 0.48 M output, 0.92 M input, 156 M cache reads;
- model calls: Claude Opus 5.5, 268 in the main session and 883 in the sub-agents.

The figures leave out the packaging for Palomar, after the report.
