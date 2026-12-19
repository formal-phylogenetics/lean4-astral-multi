# ASTRAL-multi (Rabiee, Sayyari, Mirarab 2019), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral-multi/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral-multi/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Maryam Rabiee, Erfan Sayyari and Siavash Mirarab
(2019), "Multi-allele species reconstruction using ASTRAL", Molecular Phylogenetics and Evolution
130, 286–296, [doi:10.1016/j.ympev.2018.10.033](https://doi.org/10.1016/j.ympev.2018.10.033).
ASTRAL estimates a species tree from gene trees by maximizing the number of quartet trees it shares
with them; the paper extends it to several individuals per species. The score of a species tree is
that of its extended tree, with the individuals of each species as a polytomy under its leaf; quartets
of individuals of four species are important, the others trivial; ASTRAL's dynamic program runs over
clusters that keep each species whole and stops at single species. The paper argues that this
optimizes the score and is statistically consistent under the multispecies coalescent with several
individuals per species.

Every mathematical claim of the paper is formalized. Each is proved, by the paper's own argument
where it gives one, except a count of Section 2.5 that is false and is refuted, with its correct
form proved; the statements that need a condition the paper leaves out are proved with it. The
results that the proofs take from other works are proved too. The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Section 2.2: the extended tree, the quartet score (2), trivial and important quartets | Proved; the score follows Eq. (2), which differs from Section 2.1's on unresolved restrictions by a constant (E2) |
| Section 2.2: statistical consistency | Proved, for a binary species tree (E5), for every search space that holds it and for the search space of Section 2.4 |
| Section 2.3: the dynamic program, how often it counts each quartet, its optimality and its value | Proved |
| Section 2.4: the search space, the default number of rounds | Proved, with the species-closed sides of the extended consensus trees (E7) |
| Section 2.5: terminal branches, the quartets around them, the quadripartitions, the ML length | Proved; each quartet is counted twice, not `d` times (E10); the ML formula needs `z ≥ 1/3` (E11) |
| Section 1: the equivalence with monophyly-constrained trees on the individuals | Proved, for the quartet score (E1) |
| Section 3.4: FN rate and NRF, semi-terminal branches | Proved |
| Fig. 1: its examples | Proved; its unrooted panel differs from its rooted tree (E12) |
| Sections 3–5: experiments | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/AstralMulti/Challenge.lean`](palomar/AstralMulti/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 2.2 ✓ | [`AstralMulti.isImportant_iff`](AstralMulti/QuartetScore.lean#L443), [`AstralMulti.isTrivial_iff`](AstralMulti/QuartetScore.lean#L455) | A set of four individuals is important exactly when they are of four species, and trivial otherwise. |
| Section 2.2 ✓ | [`AstralMulti.consistency`](AstralMulti/Consistency.lean#L450) | For a binary species tree and independent gene trees under the multispecies coalescent with the individuals sampled through `m`, the probability that ASTRAL-multi returns the extended species tree, for every search space that respects the species and holds its bipartitions, tends to 1. |
| Sections 2.2, 2.4 ✓ | [`AstralMulti.consistency_default`](AstralMulti/DefaultMode.lean#L326) | The same with the search space of Section 2.4, built from the greedy consensus of subsampled gene trees, for any choice of the subsamples and any rule for breaking ties. |
| Section 2.2 | [`AstralMulti.displayCF_lt_of_important`](AstralMulti/Consistency.lean#L138) | On an important quartet, the species tree's topology is strictly the most probable. |
| Section 2.3 ✓ | [`AstralMulti.dp_optimal`](AstralMulti/Recursion.lean#L1121) | With allowed clusters that keep each species whole, ASTRAL-multi returns the extended tree of a binary species tree of largest quartet score among those drawing from them. |
| Section 2.3 ✓ | [`AstralMulti.card_dpAnchors_of_four`](AstralMulti/Recursion.lean#L968), [`AstralMulti.dpAnchors_of_le_two`](AstralMulti/Recursion.lean#L984), [`AstralMulti.card_dpAnchors_of_three`](AstralMulti/Recursion.lean#L1014) | An important quartet is counted twice, a quartet of at most two species never, a trivial quartet `a₁a₂\|bc` of three species once. |
| Section 2.3 ✓ | [`AstralMulti.dp_value`](AstralMulti/Recursion.lean#L1193) | The value of the recursion is twice the score, minus twice its part on trivial quartets, plus the weight of the trivial quartets it counts. |
| Section 2.5 ✓ | [`AstralMulti.card_aroundQuartets`](AstralMulti/BranchLength.lean#L156), [`AstralMulti.card_filter_mem_quadQuartets`](AstralMulti/BranchLength.lean#L442), [`AstralMulti.not_forall_card_eq_d`](AstralMulti/BranchLength.lean#L462), [`AstralMulti.average_quadQuartets`](AstralMulti/BranchLength.lean#L503) | `(d choose 2)\|X\|\|Y\|` quartets around a terminal branch; each lies in two of the `d` quadripartitions; the average of the `d` proportions is the proportion around the branch. |
| Section 2.5 ✓ | [`AstralMulti.mlLength_eq`](AstralMulti/BranchLength.lean#L528) | For `1/3 ≤ z < 1`, `-ln (3/2)(1 - z)` is the maximum-likelihood length. |
| Section 1 ✓ | [`AstralMulti.isMax_quartetScore_iff`](AstralMulti/Introduction.lean#L582) | The best species trees are the species trees of the best binary trees on the individuals with every species monophyletic. |
| Section 3.4 ✓ | [`AstralMulti.fnRate_eq_nrfDistance`](AstralMulti/Evaluation.lean#L61) | For binary trees the FN rate is the normalized Robinson–Foulds distance. |
| Section 2.4 ✓ | [`AstralMulti.defaultRounds_examples`](AstralMulti/SearchSpace.lean#L216) | 4, 5, 6 and 7 rounds for 5, 10, 20 and 40 individuals. |

The Challenge also compares [`AstralMultiChallenge.exists_isMultiSample`](palomar/AstralMulti/Challenge.lean#L620) (samples exist),
[`AstralMultiChallenge.rootedDist_two_individuals`](palomar/AstralMulti/Challenge.lean#L629) (two individuals of a species with pendant length
`t` coalesce first with probability `1 - (2/3) e^{-t}`) and
[`AstralMultiChallenge.returns_of_forall_eq_extend`](palomar/AstralMulti/Challenge.lean#L636) (if every gene tree is the extended tree of a
binary species tree, ASTRAL-multi returns it), which tie the Challenge's definitions to known values.

## What the audit found

| | Finding |
| --- | --- |
| E10 | "We have counted each quartet exactly `d` times, so we divide the sum by `d`" (Section 2.5): each quartet around a terminal branch is in two of the `d` quadripartitions; averaging the `d` proportions, as ASTRAL's code does, gives the right value when every individual of the species is in each gene tree. |
| E12 | Fig. 1's unrooted panel has the split `AB \| CD`, its rooted tree `AD \| BC`; the example `{1, 2, 5, 9}` holds for the unrooted panel only. |
| E5, E9, E11 | Consistency needs a binary species tree; a terminal branch is internal in the extended tree for a species with two individuals and two individuals outside it; the ML formula needs `z ≥ 1/3`. |
| E3 | The identity of the coalescent processes attributed to Corollary 10 of Allman et al. 2011b is a step of its proof, for at most two individuals; Allman et al. 2011a assert it for any number; it holds, and is proved here. |
| E1, E4, E6, E7 | The monophyly equivalence, the consistency argument "by the same argument", the count of three-species quartets and the wording of `X` leave steps unargued or imprecise; all hold. |
| E2, E8 | Sections 2.1 and 2.2 define the score differently on unresolved quartets, by a quantity the same for all binary species trees; ASTRAL's code computes the default rounds from the mean number of individuals, the paper from the maximum. |

The full list is in [REPORT.md](docs/AstralMulti/REPORT.md). Every formal proof follows the paper's
argument; the route check records the uses of results that the paper leaves implicit or that the
representation makes direct ([REPORT.md](docs/AstralMulti/REPORT.md), Section 7).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only
  on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results from prior work that each
  result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/AstralMulti/paper_routes.tsv`](docs/AstralMulti/paper_routes.tsv),
  written from the text, since the paper has no TeX source).
- Comparator accepts the Solution under the Lean and NanoDa kernels.
- AI agents have reviewed the statements and the proofs against the paper
  ([CREDITS.md](docs/AstralMulti/CREDITS.md)); no person has reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sets, probability, the strong law of large numbers |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, quartet trees, the multispecies coalescent and its extended species tree, ASTRAL's tripartitions and Lemma 1 in rooted form |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) | The library of ASTRAL and the methods built on it: under dominance of its quartet trees, a binary tree is the unique one of largest score |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) | Mirarab et al. 2014: the steps of the proof of Theorem 2, and Lemma 5 of Allman, Degnan, Rhodes 2011 restated |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) | Allman, Degnan, Rhodes 2011: the four-taxon gene tree probabilities, the marginalization of the coalescent, the three-taxon formula |

## Palomar

[`palomar/AstralMulti/`](palomar/AstralMulti) holds the submission:
[`Challenge.lean`](palomar/AstralMulti/Challenge.lean) (the statements, in Mathlib's vocabulary,
with the definitions copied from [`AstralMulti/Defs.lean`](AstralMulti/Defs.lean)),
[`Solution.lean`](palomar/AstralMulti/Solution.lean) (their proofs, from the library, through
[`AstralMulti/Bridge.lean`](AstralMulti/Bridge.lean)) and
[`comparator.json`](palomar/AstralMulti/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/AstralMulti/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/AstralMulti/paper_routes.tsv --accept docs/AstralMulti/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required
libraries: build them first (`lake build Phylogenetics PhyloSpeciesTree PhyloAstral Astral Allman2011 Complexity`).

## Layout

| Path | Holds |
| --- | --- |
| [`AstralMulti/`](AstralMulti) | The paper's results: the model and the extended tree, the quartet score (Section 2.2), the dynamic program (2.3), consistency (2.2), the search space and consistency with it (2.4), branch lengths (2.5), the background (2.1), the introduction (1), the evaluation (3.4), Fig. 1, the compared examples |
| [`AstralMulti/External/`](AstralMulti/External) | The results the paper takes from other works, proved ([README](AstralMulti/External/README.md)) |
| [`AstralMulti/Defs.lean`](AstralMulti/Defs.lean), [`AstralMulti/Bridge.lean`](AstralMulti/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/AstralMulti/`](palomar/AstralMulti) | The Palomar submission |
| [`docs/AstralMulti/`](docs/AstralMulti) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- The extended species tree is Allman, Degnan and Rhodes's (2011a); the consistency of
  ASTRAL-multi was later proved under gene duplication and loss (Legried et al. 2021) and DLCoal
  (Markin and Eulenstein 2021; Hill, Legried, Roch 2022), on the paper's account of trivial quartets.
  The paper's place in the literature, and what could come next:
  [REPORT.md](docs/AstralMulti/REPORT.md), Sections 10 and 11.
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure; no person has
  reviewed the proofs yet. How it was made: [CREDITS.md](docs/AstralMulti/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
