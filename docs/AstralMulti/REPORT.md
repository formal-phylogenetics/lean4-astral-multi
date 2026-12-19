# Audit of the paper and the formalization

Paper: M. Rabiee, E. Sayyari, S. Mirarab, *Multi-allele species reconstruction using ASTRAL*,
Molecular Phylogenetics and Evolution 130 (2019) 286–296,
[doi:10.1016/j.ympev.2018.10.033](https://doi.org/10.1016/j.ympev.2018.10.033) (preprint: bioRxiv
[10.1101/439489](https://doi.org/10.1101/439489), October 2018). The paper has no public TeX source:
the audit was made against the published text. Section, equation and figure numbers are the
paper's; the claims stated in running text carry the labels of
[`paper_routes.tsv`](paper_routes.tsv) (`sec2.2:important`, …), which their Lean results name in
their docstrings.

Status of the formalization:

- Every mathematical claim of Section 2 ("Theory") is stated: the extended species tree and the
  quartet score of Eq. (2), trivial and important quartets, statistical consistency under the
  multispecies coalescent with several individuals per species, the dynamic program with its two
  changes and how often it counts each quartet, the search space, and the branch lengths of terminal
  branches. Each is proved, except the count of quartets in the quadripartitions of a terminal
  branch, which is false and is refuted, with its correct form proved (E10); the statements that
  need a condition the paper leaves out are proved with it (E5, E9, E11). So are the claims of
  Section 1 (estimating the species tree is estimating the best tree on the individuals with every
  species monophyletic), of Section 3.4 (the FN rate of fully resolved trees is the normalized
  Robinson–Foulds distance; the semi-terminal branches) and the examples of Fig. 1.
- Consistency is proved for every search space that holds the species tree, and for the search
  space that Section 2.4 builds from subsampled gene trees and their greedy consensus, under any rule
  for breaking ties and any choice of the subsampled individuals, which the paper's argument covers
  implicitly.
- The results that the proofs take from other works are proved (Section 2): the identity of the
  coalescent with several individuals per species and the one-lineage coalescent on the extended
  species tree, for any number of individuals (asserted without proof by Allman, Degnan, Rhodes
  2011a, and made in the proof of Corollary 10 of their 2011b paper for at most two), from
  lean4-phylogenetics; the four-taxon
  probabilities and the marginalization of the coalescent, from lean4-allman2011; Lemma 1 and the
  steps of the proof of Theorem 2 of Mirarab et al. 2014, from lean4-phylogenetics and lean4-astral;
  the maximum-likelihood branch length of Sayyari and Mirarab 2016.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of
  the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The main results are restated in Mathlib's vocabulary in
  [`palomar/AstralMulti/Challenge.lean`](../../palomar/AstralMulti/Challenge.lean) and proved in
  [`palomar/AstralMulti/Solution.lean`](../../palomar/AstralMulti/Solution.lean); Comparator accepts the
  Solution under the Lean and NanoDa kernels.
- Every formal proof follows the paper's argument where the paper gives one. The route check records
  the uses of results that the paper leaves implicit or that the representation makes direct
  (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E10: each quartet around a terminal branch is counted twice by the `d` quadripartitions, not `d` times; dividing the sum of the `d` proportions by `d` is right, dividing the sum of the counts is not. E12: the unrooted panel of Fig. 1 does not match its rooted species tree, and the example `{1, 2, 5, 9}` of a quartet around the branch `B` holds only for the unrooted panel. |
| Gaps | E1: the equivalence with monophyly-constrained trees on the individuals is asserted without argument; it holds for the quartet score. E2: Sections 2.1 and 2.2 define the quartet score in two ways that differ on unresolved restrictions, by a quantity that is the same for all binary species trees. E4: consistency is argued by analogy; the analogy needs the marginalization of the coalescent to four individuals on an extended tree with polytomies, the grouping of the quartet trees of individuals by their species quartet tree, and, for the search space of Section 2.4, that some gene tree eventually has every species monophyletic with the species tree's topology. E6: that a trivial quartet of three species is counted only once needs the uniqueness of the node that separates three species, which the text does not argue. E7: read literally, "`X` will include all bipartitions" of the extended trees includes the bipartitions of the individuals' pendant edges, against constraint (i); ASTRAL's code keeps only species-closed clusters. |
| Missing hypotheses | E5: consistency needs a binary species tree. E9: a terminal branch is internal in the extended tree only for a species with at least two individuals and with at least two individuals outside it. E11: the maximum-likelihood formula needs a fraction of agreeing quartets of at least `1/3`. |
| Redundant hypotheses | The topology that the extended tree induces is the most probable on every set of four individuals that it resolves, not only on important quartets, and for any species tree (Section 5). |
| Use of cited results | E3: the identity of the multi-individual coalescent with the coalescent on the extended tree, attributed to Corollary 10 of Allman et al. 2011b, is a step of its proof made for at most two lineages per taxon; Allman et al. 2011a assert it for any number without proof; it holds, and lean4-phylogenetics proves it. The other cited results are used correctly. |
| Paper and software | E8: ASTRAL's code computes the default number of rounds from the mean number of individuals per species, not from the maximum. |
| Typos | E13: names in a chain of inequalities, `W` for `w`, "species" for "species tree" and for "individual", the numbering of the subsampled trees, a missing letter, agreement slips. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The multispecies coalescent with lineages sampled through a surjection `m : R → S` is the coalescent with one lineage per leaf on the extended species tree, in which the lineages of each species form a polytomy | Section 2.2: "a coalescent process on the extended tree with one sample per species leads to exactly the same distribution of gene trees as the multiple-individual process on the original species tree" | E. S. Allman, J. H. Degnan, J. A. Rhodes, J. Math. Biol. 62 (2011) 833–862, proof of Corollary 10, for at most two lineages per taxon; their J. Theor. Biol. 289 (2011) 96–106, Section 2, for any number, asserted without proof (E3) | [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.unrootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L48) | The sources' reason, made a proof for any number of lineages: a lineage alone on the pendant edge of an individual cannot coalesce, so the forest entering the population above the individuals of a species is the forest of their singletons. Adapted from [`Phylogenetics.SpeciesTree.rootedDist_extend`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/MultiSample.lean#L429) of lean4-phylogenetics, which treats at most two |
| On four taxa, with an internal edge of length `t > 0`, the matching unrooted gene tree has probability `1 - (2/3) e^{-t}`, each other `(1/3) e^{-t}` | Section 2.2: "the unrooted species tree topology matches the most probable unrooted gene tree (Allman et al., 2011b)" | Allman, Degnan, Rhodes 2011b, Section 4.1, and Section 5 for nonbinary species trees | [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46) | The source's, in lean4-allman2011 |
| Marginalization: the gene trees restricted to a set of taxa follow the coalescent on the restricted species tree | Section 2.2, implicitly: the four-taxon probabilities are applied to four individuals of the extended tree | Allman, Degnan, Rhodes 2011b, Lemma 5, stated there for binary species trees | [`External.Allman2011.lemma5`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/External/Allman2011/Lemma5.lean#L27) (lean4-astral's restatement); its application to quartet trees, [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | The source's argument, in lean4-allman2011, which proves it for any species tree: the application to the extended tree, which has polytomies when a species has three individuals or more, needs this generality. The application to quartet trees is lean4-astral's theorem, in its proof of Theorem 2 of Mirarab et al. 2014 |
| A quartet tree displayed by a binary tree is associated to the tripartitions of exactly two of its nodes; one that is not displayed, to none | Section 2.3: an important quartet is counted "exactly twice, just like single individual ASTRAL" | S. Mirarab et al., Bioinformatics 30 (2014) i541–i548, Supplement, Lemma 1 (the case of a quartet tree that is not displayed is added) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31) | [`Phylogenetics.IsHierarchy.card_filter_isAnchorOf`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L474) of lean4-phylogenetics, the rooted form of lean4-astral's [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Tripartitions.lean#L168) |
| The strong law of large numbers for gene trees; an event that holds almost surely for all large `k` has probability tending to `1` | Section 2.2: "the same argument used to prove ASTRAL statistically consistent … (Mirarab et al., 2014) can be used here …" | Mirarab et al. 2014, proof of Theorem 2 | [`External.Mirarab2014.ae_tendsto_freq`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L37) | lean4-astral's |
| The maximum-likelihood length of a branch from the fraction `z` of its quartets that agree with the species tree is `-ln (3/2)(1 - z)` when `z ≥ 1/3`, and `0` otherwise | Section 2.5: ASTRAL estimates "the ML branch length as `-ln (3/2)(1 - ∑ qᵢ/k)`" | E. Sayyari, S. Mirarab, Mol. Biol. Evol. 33 (2016) 1654–1668, "Calculation of branch length" | [`External.SayyariMirarab2016.mlLength_spec`](../../AstralMulti/External/SayyariMirarab2016/BranchLength.lean#L73) | The formalization's own: the inequality `log x ≤ x - 1`, with equality only at `x = 1` (Gibbs' inequality), applied to the log-likelihood as a function of `e^{-d}`; it also gives uniqueness. The source's proof, in its supplementary material (Section 3.3: the log-likelihood is concave, its stationary point is `-ln (3/2)(1 - z)`, and the estimate is the larger of it and `0`), is not followed: the paper uses only the statement |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A binary tree is determined by its quartet trees | Consistency: the maximum of the score is unique; the output on identical gene trees | [`Phylogenetics.IsBinaryTree.eq_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1094) (lean4-phylogenetics), and for the unique maximum through [`PhyloAstral.quartetSupport_lt_of_dominates`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/347864ddfa34dbda467db92071993b7354348f97/PhyloAstral/Dominance.lean#L56) (lean4-phylo-astral) |
| Every quartet tree on four species is displayed by some binary species tree | Section 2.2, important quartets | [`AstralMulti.exists_isBinaryTree_displays`](../../AstralMulti/Extend.lean#L484), from the binary completion of a forest, [`Phylogenetics.exists_binary_completion`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Coalescent/BinaryForest.lean#L353) |
| Every binary rooted gene tree has positive probability under the multispecies coalescent | Consistency with the search space of Section 2.4 | [`Phylogenetics.geneTreeDist_pos`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Basic.lean#L75) (lean4-phylogenetics) |
| An unrooted tree is a family of pairwise compatible splits; one that displays a quartet tree on every four taxa is binary | Section 1, the species tree of a constrained tree on the individuals | [`Phylogenetics.isUnrootedTree_iff`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L184), [`Phylogenetics.isBinaryTree_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Detach.lean#L177) (lean4-phylogenetics) |
| Two binary unrooted trees on the same taxa have as many internal edges, so for them the FN rate is the normalized Robinson–Foulds distance | Section 3.4, FN rate and NRF | [`Phylogenetics.fnRate_eq_nrfDistance`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L173), on the rational rates [`Phylogenetics.fnRate`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L143) and [`Phylogenetics.nrfDistance`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L148), which are this repository's as real numbers ([`AstralMulti.fnRate_eq_cast_fnRate`](../../AstralMulti/Evaluation.lean#L48), [`AstralMulti.nrfDistance_eq_cast_nrfDistance`](../../AstralMulti/Evaluation.lean#L54)) (lean4-phylogenetics) |
| The multispecies coalescent defines a probability distribution; independent copies of a random gene tree exist | The model of Section 2.2 | [`Allman2011.rootedDist_nonneg`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Model.lean#L43), [`Allman2011.rootedDist_sum`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Model.lean#L49) (lean4-allman2011), `MeasureTheory.Measure.infinitePi` (Mathlib), in [`AstralMulti.exists_isMultiSample`](../../AstralMulti/Consistency.lean#L83) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Allman, Degnan, Rhodes 2011b, Corollary 10 | Section 2.2 | Cited for a step of its proof, made there for at most two lineages per taxon; the general form is asserted in Allman et al. 2011a. Correct: it holds for any number (E3) |
| Allman, Degnan, Rhodes 2011b, the most probable unrooted gene tree on four taxa | Section 2.2 | Correct. For an important quartet and a binary species tree the restricted four-taxon tree is binary; the marginalization that gives it is applied to the extended tree, which has polytomies, so it needs Lemma 5 for nonbinary species trees, which the source states for binary ones (E4) |
| Mirarab et al. 2014, Lemma 1 and Theorem 2 | Sections 2.2 and 2.3 | Correct; the argument of Theorem 2 applies once the quartet trees of individuals are grouped by their species quartet tree (E4), for a binary species tree (E5) |
| Mirarab and Warnow 2015 (ASTRAL-II), Eq. 2, the weight `w` of a tripartition | Sections 2.1 and 2.3 | Correct: `w(X\|Y\|Z)` counts the quartet trees with one cherry split between two parts and the other in the third ([`AstralMulti.isAnchoredAt_quartetTree_iff`](../../AstralMulti/Recursion.lean#L147), [`AstralMulti.displays_of_isAnchoredAt`](../../AstralMulti/Background.lean#L44)) |
| Sayyari and Mirarab 2016, the maximum-likelihood branch length | Section 2.5 | Applied without the source's condition `z ≥ 1/3` (E11) |

The other citations give context and are not used in proofs: the NP-hardness of the quartet problem
(Lafond and Scornavacca), the consistency of constrained ASTRAL (Mirarab et al. 2014), the
consistency of NJst after its correction (Allman et al. 2016), the linear growth of ASTRAL-III's set
`X` (Zhang et al. 2018), ASTRAL-II's and ASTRAL-III's heuristics for `X` and their similarity matrix,
the local posterior probability (Sayyari and Mirarab 2016), and the simulation tools and empirical
studies.

## 3. Errors and gaps in the paper

### E1. Section 1: species trees as constrained trees on the individuals

The introduction says that a summary method "can estimate the best species tree labeled with names
of species; this is equivalent to finding the best species tree labeled with individual names
constrained to each species being monophyletic". No argument is given. For the quartet score it
holds: a binary tree on the individuals in which every species is monophyletic collapses to a binary
species tree; its score is the quartet score of that species tree plus a part that depends only on
its sides within the species; and those sides can be grafted onto any binary species tree. So a
species tree has the largest quartet score exactly when it is the species tree of a best constrained
tree on the individuals ([`AstralMulti.isMax_quartetScore_iff`](../../AstralMulti/Introduction.lean#L582), with
[`AstralMulti.isBinaryTree_collapse`](../../AstralMulti/Introduction.lean#L338), [`AstralMulti.exists_graft`](../../AstralMulti/Introduction.lean#L409) and
[`AstralMulti.treeScore_sub_quartetScore`](../../AstralMulti/Introduction.lean#L547)).

### E2. Sections 2.1 and 2.2: two definitions of the quartet score

Section 2.1 defines the score of a candidate tree as "the number of the `k (n choose 4)` quartet trees
that the candidate tree also induces", which counts resolved quartet trees. Eq. (2) counts the sets of
four individuals on which `T_ext` and the gene tree are "topologically identical", which also counts a
gene tree that leaves unresolved a set with three or four individuals of one species, unresolved in
every extended tree. Among binary species trees the two differ by a quantity that does not depend on
the species tree, so the optimization is the same; for a nonbinary species tree, Eq. (2) also counts
the gene trees that leave unresolved the important quartets that the species tree leaves unresolved.
The formalization follows Eq. (2) ([`AstralMulti.quartetScore`](../../AstralMulti/QuartetScore.lean#L65)).

### E3. Section 2.2: the identity of the two coalescent processes

"We do so using results by Allman et al. (2011b) who showed (Corollary 10 (Allman et al., 2011b))
that a coalescent process on the extended tree with one sample per species leads to exactly the same
distribution of gene trees as the multiple-individual process on the original species tree."
Corollary 10 of Allman et al. 2011b is an identifiability statement: "the gene tree distribution
determines the species tree's rooted topology, internal edge lengths, and for any taxon with
`ℓᵢ > 1` the length of the pendant edge". The identity is a step of its proof, made after "We may
assume all `ℓᵢ` are either 1 or 2, by marginalizing over any additional individuals", with the
extended tree "attaching to any leaf `i` for which `ℓᵢ = 2` a pair of edges", and with "one sample
per leaf" of the extended tree, that is per individual. The paper's extended tree, with the
individuals of each species as a polytomy, is the definition of Allman, Degnan, Rhodes 2011a
(J. Theor. Biol. 289, Section 2), who assert the identity for any number of individuals: "One readily
checks that the probability of such a gene tree under the multispecies coalescent on the extended
species tree is exactly the same as the probability of the gene tree under a multiple individual
sampling scheme on the species tree". The identity holds for any number of individuals, by the reason
the sources give ([`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43); [`AstralMulti.isMultiSample_iff`](../../AstralMulti/Consistency.lean#L120)).

### E4. Section 2.2: the consistency argument

"For all important quartets, since one individual is chosen per species, the unrooted species tree
topology matches the most probable unrooted gene tree (Allman et al., 2011b) … Therefore, the same
argument used to prove ASTRAL statistically consistent for the single individual datasets (Mirarab
et al., 2014) can be used here to argue that ASTRAL is statistically consistent." The argument
holds, with steps that the text leaves out:

1. the gene trees restricted to four individuals follow the coalescent on the extended tree
   restricted to them (the marginalization, Lemma 5 of Allman et al. 2011b, not cited, and applied to
   an extended tree that has polytomies when a species has three individuals or more), and the
   four-taxon probabilities apply to that restricted tree, a species tree on four leaves with an
   internal edge of positive length ([`AstralMulti.displayCF_lt_of_important`](../../AstralMulti/Consistency.lean#L138));
2. the score is a weighted quartet score of the species tree, with the weight of a species quartet
   tree the total weight of the quartet trees of individuals of four species that map to it, plus a
   quantity that does not depend on the species tree; the margins of Mirarab et al.'s argument are
   between these grouped weights, and each grouped margin is a sum over the sets of one individual of
   each of the four species of positive margins ([`AstralMulti.unique_max`](../../AstralMulti/Consistency.lean#L435));
3. the algorithm returns an optimum of the score, which Section 2.3 shows after the claim
   ([`AstralMulti.consistency`](../../AstralMulti/Consistency.lean#L450) uses [`AstralMulti.dp_optimal`](../../AstralMulti/Recursion.lean#L1121));
4. with the search space of Section 2.4, built from subsampled gene trees, Mirarab et al.'s argument
   for the default mode: with probability tending to one some gene tree has every species
   monophyletic and the topology of the species tree, so that each of its subsampled trees, their
   greedy consensus and its extension give the species tree's bipartitions
   ([`AstralMulti.consistency_default`](../../AstralMulti/DefaultMode.lean#L326)), as Legried et al. (2021) and Hill, Legried, Roch (2022) argue
   for ASTRAL-multi's default version.

### E5. Section 2.2: consistency needs a binary species tree

The dynamic program returns binary trees, so it cannot return a species tree with a polytomy, and the
statement "ASTRAL is a statistically consistent estimator of the species tree" needs a binary species
tree, as for single-individual ASTRAL. The formalization assumes it ([`AstralMulti.consistency`](../../AstralMulti/Consistency.lean#L450),
[`AstralMulti.consistency_exact`](../../AstralMulti/Consistency.lean#L478), [`AstralMulti.consistency_default`](../../AstralMulti/DefaultMode.lean#L326)). Section 4 gives the
counterexample.

### E6. Section 2.3: a trivial quartet of three species is counted once

"For any species considered by the search space of the dynamic programming, there exist a
tripartition `A'|A - A'|L - A` scored in Eq. (1) where `a₁` and `a₂` belong to one side, `b` belongs to
a different side, and `c` belongs to the third side … Moreover, these quartets will be counted only
once since there could never be a tripartition where `b` and `c` belong to one side, `a₁` to another
side, and `a₂` to a third side." The reason given excludes the tripartitions associated to the
cherry `{a₁, a₂}`. That the tripartition associated to the cherry `{b, c}` is unique needs that
exactly one node of a binary species tree separates three given species, which the text does not
argue. It holds: such a node holds exactly two of the three species in its two children and is the
least cluster that contains them, and two such clusters share one of the three species, hence are
nested and equal. The formal proof follows the paper's split by cherries and adds this step
([`AstralMulti.card_dpAnchors_of_three`](../../AstralMulti/Recursion.lean#L1014)).

### E7. Sections 2.3 and 2.4: the pendant bipartitions of the individuals

Constraint (i) of the dynamic program says that "the set `X′` never includes a cluster (half a
bipartition) that has some but not all individuals of a species", and Section 2.4 recalls that "any
`A ∈ X` should include either all or none of the individuals of any species". The construction then
says that "the set `X` will include all bipartitions of `t″₁ … t″_k` as well as selected resolutions
of their polytomies". Read literally, the extended trees `t″ᵢ` have the bipartitions `{r} | R - {r}`
of the pendant edges of the individuals, which split every species with at least two individuals, and
resolving the polytomy of the individuals of a species would add others; with such clusters the
recursion could split a species (for `m⁻¹(s) = {r₁, r₂}`: `{r₁} | R - {r₁}`, then
`{r₂} | m⁻¹(S - {s})`) and its value would change. The paper's restatement of the constraint shows the
intended reading, and ASTRAL's code adds only the lifts of the clusters of the species-labelled
consensus trees (`WQDataCollection.java`, `addSpeciesBipartitionToX`). With the species-closed sides
of the extended trees, `X` meets the conditions of the recursion
([`AstralMulti.extendedSearchSpace_spec`](../../AstralMulti/SearchSpace.lean#L177), [`AstralMulti.isSpeciesClosed_of_mem_extend`](../../AstralMulti/SearchSpace.lean#L149),
[`AstralMulti.mem_extend_cases`](../../AstralMulti/SearchSpace.lean#L161)), and the dynamic program optimizes the score
([`AstralMulti.dp_optimal`](../../AstralMulti/Recursion.lean#L1121)).

### E8. Section 2.4: the default number of rounds

The paper sets the number of rounds "by default to `1 + ⌈log₂ max_{i ∈ S} |{j ∈ R : m(j) = i}|⌉`",
with the examples "if the maximum number of individuals per species is 5, 10, 20, or 40, the number of
rounds is set to 4, 5, 6, or 7", which the formula gives ([`AstralMulti.defaultRounds_examples`](../../AstralMulti/SearchSpace.lean#L216)).
ASTRAL's code (`WQDataCollection.java`, lines 237–246, since April 2017) computes
`⌈log₂(2 · mean)⌉ = 1 + ⌈log₂ mean⌉`, with `mean` the number of individuals divided by the number of
species (`SpeciesMapper.meanSampling`, `SpeciesMapper.java`, lines 196–198). The two agree when every
species has the same number of individuals, and on the paper's simulations, where one outgroup has a
single individual (D2 with five individuals: `⌈log₂(2 · 1001/201)⌉ = 4 = 1 + ⌈log₂ 5⌉`).

### E9. Section 2.5: terminal branches as internal branches

"Terminal branches are internal branches in the extended species tree": the side `m⁻¹(s)` of the
extended tree is internal when the species `s` has at least two individuals and at least two
individuals are outside it, which holds as soon as there are three species
([`AstralMulti.lift_singleton_mem_internalSides`](../../AstralMulti/BranchLength.lean#L145)). A species with a single individual, such as the
outgroup of the dataset D2, keeps a terminal branch.

### E10. Section 2.5: "we have counted each quartet exactly `d` times"

"For each individual `i`, we create a quadripartition of leaves: `{i} | m⁻¹(s) - {i} | X | Y` … This
will require only `d` calculations per terminal branch; at the end, we have counted each quartet
exactly `d` times, so we divide the sum by `d`." A quartet `{a₁, a₂, x, y}` around the branch lies in
the quadripartitions of `i = a₁` and `i = a₂` only: it is counted twice, not `d` times, and for
`d ≥ 3` the claim is false ([`AstralMulti.card_filter_mem_quadQuartets`](../../AstralMulti/BranchLength.lean#L442),
[`AstralMulti.not_forall_card_eq_d`](../../AstralMulti/BranchLength.lean#L462)). The numbers of agreeing quartets of the `d` quadripartitions add
up to twice the number around the branch ([`AstralMulti.sum_card_filter_quadQuartets`](../../AstralMulti/BranchLength.lean#L478)), so dividing
their sum by `d` gives `2/d` times it. Each quadripartition has `(d - 1)|X||Y|` quartets, and the
average of the `d` proportions of agreeing quartets is the proportion around the branch
([`AstralMulti.average_quadQuartets`](../../AstralMulti/BranchLength.lean#L503)). ASTRAL's code (`WQInference.java`) averages per-gene normalized
frequencies, so it computes the right proportion when every individual of the species is in the gene
tree; when some are missing, it weights each gene by the number of individuals of the species it has.

### E11. Section 2.5: the maximum-likelihood formula

The paper gives the estimate "`-ln (3/2)(1 - ∑ qᵢ/k)`" without condition. Sayyari and Mirarab 2016
state it "when `z₁ ≥ n/3` and `z₁ ≥ (n + 2λ)/3`, respectively; otherwise, ML=MAP=0": below `1/3` the
formula is a negative length ([`AstralMulti.neg_log_lt_zero_of_lt`](../../AstralMulti/BranchLength.lean#L545)), and the maximum-likelihood length
is `0`. For a fraction `z = ∑ qᵢ/k` with `1/3 ≤ z < 1`, the formula is the unique maximizer of the
likelihood ([`AstralMulti.mlLength_eq`](../../AstralMulti/BranchLength.lean#L528), [`External.SayyariMirarab2016.mlLength_spec`](../../AstralMulti/External/SayyariMirarab2016/BranchLength.lean#L73)). ASTRAL's code
applies the threshold, and reports the MAP estimate with `λ = 0.5` by default (`Posterior.java`).

### E12. Section 2.5 and Fig. 1: the quartet `{1, 2, 5, 9}`

The left and middle panels of Fig. 1 draw the species tree `((α, (β, γ)), δ)`, with the individuals
`1`–`4` of `α`, `5, 6, 8` of `β`, `9`–`11` of `γ` and `12`–`15` of `δ`; unrooted, it has the split
`αδ | βγ`, and the node next to `α` separates `{α}`, `{β, γ}` and `{δ}`. The right panel, the "unrooted
extended species tree", has the split `αβ | γδ` instead, with `X = {5, 6, 8}` and `Y = {9, …, 15}` on
the two sides of the semi-terminal branch `B` of `s = α` ([`AstralMulti.Figure1.fig1_drawn_ne`](../../AstralMulti/Figure1.lean#L84); the
formalization names the species `0` to `3`). The example of Section 2.5, "`{1, 2, 5, 9}` in Fig. 1",
of a quartet whose length is that of `B`, holds for the right panel
([`AstralMulti.Figure1.fig1_around_drawn`](../../AstralMulti/Figure1.lean#L91)) and not for the tree of the left panels, where `5` and `9`
are on one side ([`AstralMulti.Figure1.fig1_around_rooted`](../../AstralMulti/Figure1.lean#L104)). The other examples of the text and the
caption hold ([`AstralMulti.Figure1.fig1_important`](../../AstralMulti/Figure1.lean#L50), [`AstralMulti.Figure1.fig1_trivial_resolved`](../../AstralMulti/Figure1.lean#L55),
[`AstralMulti.Figure1.fig1_trivial_unresolved`](../../AstralMulti/Figure1.lean#L73)).

### E13. Typos

- Section 2.2: "if two individual are from one species"; "(e.g., `{1, 2, 5, 6}` in Fig. 1))".
- Section 2.3: "`Q = {a₁, a₂, b, c}` where `m(a₁) = m(a₂) ≠ m(b₁) ≠ m(c₁)`": `b₁`, `c₁` for `b`, `c`,
  and the chain of `≠` should say that `m(a₁)`, `m(b)`, `m(c)` are pairwise distinct; "at most two of
  sides of `X|Y|Z`"; "can never be counted by any `W(X|Y|Z)` calculation": `W` for `w`; "For any
  species considered by the search space": "species tree".
- Section 2.4: the trees are numbered `t′_{i,0} … t′_{i,99}`, then `t′_{i,1} … t′_{i,100}`; the
  default "starts with 1 rounds if all species have a single species": "a single individual"; "our
  tests that shows".
- Section 2.5: "which estimate the ML branch length" for "estimates"; "the two sides of the opposite
  sides of the branch"; "the length of the quartet tree correspond exactly"; "Also ote that".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 2.2, consistency (E5) | The species tree is binary | A species tree with a polytomy on four species `a, b, c, d`: every tree the dynamic program returns is binary, so it differs from the species tree for every input | `hσ : σ.IsBinary` in [`AstralMulti.consistency`](../../AstralMulti/Consistency.lean#L450) and [`AstralMulti.unique_max`](../../AstralMulti/Consistency.lean#L435) |
| Section 2.5, terminal branches (E9) | The species has at least two individuals, and at least two individuals are outside it | A species with one individual: its branch is the pendant edge of that individual. Two species, `s` with two individuals and one other with one: `m⁻¹(s)` has a single individual on its other side | `h2`, `h2'` in [`AstralMulti.lift_singleton_mem_internalSides`](../../AstralMulti/BranchLength.lean#L145) |
| Section 2.5, the maximum-likelihood formula (E11) | `∑ qᵢ/k ≥ 1/3` | `∑ qᵢ/k = 0`: the formula gives `-ln (3/2) < 0`, the maximum-likelihood length is `0` | `h13` in [`AstralMulti.mlLength_eq`](../../AstralMulti/BranchLength.lean#L528) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Section 2.2: on an important quartet the species tree's topology is the most probable ([`AstralMulti.displayCF_lt_of_important`](../../AstralMulti/Consistency.lean#L138)) | The four individuals of four species, and a binary species tree: the quartet tree that the extended tree displays is the most probable on its four individuals whenever it is resolved there, also for two individuals of one species (whose pendant edge has positive length) | Dropped |
| Section 2.5: the internal path of a quartet around a semi-terminal branch ([`AstralMulti.around_semiTerminal`](../../AstralMulti/BranchLength.lean#L170)) | That the species tree is an unrooted tree: the vertex partition at the node next to the species suffices | Dropped |

The Challenge keeps the paper's hypotheses.

## 6. How the formalization reads the paper

- Species form a finite type `S`, individuals a finite type `R`, and `m : R → S` maps each individual
  to its species. The paper's extended tree adds `m⁻¹(s)` under each leaf `s`; the statements that need
  every species to have an individual assume `m` surjective.
- Trees are families of sides of splits, pendant edges included (lean4-phylogenetics); rooted trees
  are hierarchies of clusters. The extended species tree [`AstralMulti.extend`](../../AstralMulti/Model.lean#L50) has the sides `m⁻¹(A)` for
  the sides `A` of the species tree and the sides of the pendant edges of the individuals;
  [`AstralMulti.collapse`](../../AstralMulti/Model.lean#L63) removes the terminal branches.
- A gene tree is given by its leaf set `Rᵢ ⊆ R`, nonempty, and the sides of its splits
  ([`AstralMulti.IsTreeOn`](../../AstralMulti/Model.lean#L57)). The restriction `t|Q` to four taxa is the set of quartet trees on `Q` that
  `t` displays ([`AstralMulti.topologyOn`](../../AstralMulti/QuartetScore.lean#L48)), one if resolved and none if not; "topologically identical"
  is equality of these sets.
- Trivial and important quartets quantify over the extended trees of binary species trees, the trees
  that ASTRAL returns. A gene tree's topology on `Q` "contradicts" an extended tree when the two are
  not topologically identical, the `I` of Eq. (2); the paper's reason for the unresolved case ("cannot
  contradict") reads it as incompatibility, under which the same quartets are trivial.
- The recursion takes values in `WithBot ℝ`, `⊥` when a cluster has no tree; at the boundary
  `|m(A)| = 1` backtracking returns the polytomy of the individuals of `A`; ASTRAL-multi's output is any
  tree that backtracking can produce, whatever the rule for breaking ties. The counts of Section 2.3
  are stated on the tripartitions of every binary rooted species tree lifted to the individuals
  ([`AstralMulti.dpAnchors`](../../AstralMulti/Recursion.lean#L120)), which include the tripartitions that the recursion scores on its output
  ([`AstralMulti.IsMultiTraceback.exists_extend`](../../AstralMulti/Recursion.lean#L436)).
- The search space of Section 2.4: the greedy consensus processes the sides of the subsampled trees in
  an order of nonincreasing frequency, under any rule for breaking ties ([`AstralMulti.IsGreedyConsensus`](../../AstralMulti/DefaultMode.lean#L74));
  the subsampled individuals are any choice of one individual of each species; `X` holds the
  species-closed sides of the extended consensus trees ([`AstralMulti.extendedSearchSpace`](../../AstralMulti/SearchSpace.lean#L170)) and
  whatever ASTRAL-III's heuristics add that keeps each species whole and is closed under complement.
- Gene trees are an independent sequence with the law of the multispecies coalescent on a species tree
  with positive edge lengths, pendant edges included, and the individuals sampled through `m`
  ([`AstralMulti.IsMultiSample`](../../AstralMulti/Consistency.lean#L56)). Statistical consistency means that the probability that ASTRAL-multi
  returns the extended species tree tends to `1`.
- The maximum-likelihood branch length is Sayyari and Mirarab's, for a fraction `z` of agreeing
  quartets, with the alternatives' counts entering through their sum.
- The FN rate and the normalized Robinson–Foulds distance count the sides of the internal edges; each
  bipartition counts twice, in numerators and denominators alike. The NRF distance is the number of
  bipartitions of either tree missing from the other over the total number of bipartitions of the two.
- Fig. 1 has no individual `7`: its individuals are the labels `1` to `15` but `7`.

## 7. Departures from the paper's proofs

Every formal proof follows the paper's argument where the paper gives one. The route check
([`route_differences.tsv`](route_differences.tsv)) records these differences, none a departure:

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| `sec2.2:most-probable` | The four-taxon probabilities of Allman et al. applied to an important quartet | The same, through the marginalization to four individuals (Lemma 5 of Allman et al., [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27)) | The paper uses the marginalization without citing it (E4) |
| `sec2.2:consistency` | Mirarab et al.'s argument | The same, with the optimality of the dynamic program | The paper's claim is about the algorithm, and Section 2.3 shows that it optimizes the score, as Mirarab et al. use their Theorem 1 (E4) |
| `sec2.3:le2-never`, `sec2.3:three-once` | The parts of the scored tripartitions keep each species whole (`sec2.3:sides`) | The counts are stated on lifted tripartitions, whose parts keep each species whole by definition; `sec2.3:sides` enters through `sec2.3:extended` | A choice of representation (Section 6) |
| `sec2.3:optimizes` | "it does not matter if we count a given trivial quartet, as long as we either always count it or always ignore it" | The same, with the constancy of the part of the score on trivial quartets (Section 2.2) | The paper leaves the constancy implicit |

The cited results' proofs follow their sources' arguments, except the maximum-likelihood length,
proved by Gibbs' inequality (Section 2).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean).

| Result | Lean | Results from prior work used | Axioms |
| --- | --- | --- | --- |
| Sec. 1, monophyly | [`AstralMulti.isMax_quartetScore_iff`](../../AstralMulti/Introduction.lean#L582) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.1, quartet count, one tree | [`AstralMulti.card_displays_of_isBinaryTree`](../../AstralMulti/Background.lean#L29) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.1, quartet count | [`AstralMulti.sum_card_displays`](../../AstralMulti/Background.lean#L35) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.1, w | [`AstralMulti.displays_of_isAnchoredAt`](../../AstralMulti/Background.lean#L44) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, important | [`AstralMulti.isImportant_of_card_image`](../../AstralMulti/QuartetScore.lean#L297) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, three species | [`AstralMulti.topologyOn_extend_of_three`](../../AstralMulti/QuartetScore.lean#L325) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, two and two | [`AstralMulti.topologyOn_extend_of_two_two`](../../AstralMulti/QuartetScore.lean#L334) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, unresolved | [`AstralMulti.topologyOn_extend_of_three_le`](../../AstralMulti/QuartetScore.lean#L344) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, trivial, topology | [`AstralMulti.topologyOn_extend_eq_of_card_image_le`](../../AstralMulti/QuartetScore.lean#L371) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, trivial | [`AstralMulti.isTrivial_of_card_image_le`](../../AstralMulti/QuartetScore.lean#L431) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, important iff | [`AstralMulti.isImportant_iff`](../../AstralMulti/QuartetScore.lean#L443) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, trivial iff | [`AstralMulti.isTrivial_iff`](../../AstralMulti/QuartetScore.lean#L455) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, inconsequential | [`AstralMulti.quartetScore_sub`](../../AstralMulti/QuartetScore.lean#L498) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.2, extended tree | [`AstralMulti.isMultiSample_iff`](../../AstralMulti/Consistency.lean#L120) | [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43) | propext, Classical.choice, Quot.sound |
| Sec. 2.2, most probable | [`AstralMulti.displayCF_lt_of_important`](../../AstralMulti/Consistency.lean#L138) | [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46), [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | propext, Classical.choice, Quot.sound |
| Sec. 2.2, unique max | [`AstralMulti.unique_max`](../../AstralMulti/Consistency.lean#L435) | [`External.Mirarab2014.ae_tendsto_freq`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L37), [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46), [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | propext, Classical.choice, Quot.sound |
| Sec. 2.2, consistency | [`AstralMulti.consistency`](../../AstralMulti/Consistency.lean#L450) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31), [`External.Mirarab2014.ae_tendsto_freq`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L37), [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46), [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | propext, Classical.choice, Quot.sound |
| Sec. 2.2, consistency, exact | [`AstralMulti.consistency_exact`](../../AstralMulti/Consistency.lean#L478) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31), [`External.Mirarab2014.ae_tendsto_freq`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L37), [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46), [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | propext, Classical.choice, Quot.sound |
| Sec. 2.3, recursion | [`AstralMulti.dpWeight_le_multiValue`](../../AstralMulti/Recursion.lean#L459) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, counting rule | [`AstralMulti.isAnchoredAt_quartetTree_iff`](../../AstralMulti/Recursion.lean#L147) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, species in one part | [`AstralMulti.isSpeciesClosed_parts`](../../AstralMulti/Recursion.lean#L223) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, extended tree | [`AstralMulti.IsMultiTraceback.exists_extend`](../../AstralMulti/Recursion.lean#L436) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, important twice | [`AstralMulti.card_dpAnchors_of_four`](../../AstralMulti/Recursion.lean#L968) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31) | propext, Classical.choice, Quot.sound |
| Sec. 2.3, two species never | [`AstralMulti.dpAnchors_of_le_two`](../../AstralMulti/Recursion.lean#L984) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, three species once | [`AstralMulti.card_dpAnchors_of_three`](../../AstralMulti/Recursion.lean#L1014) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, does not matter | [`AstralMulti.isMax_iff_of_sub_const`](../../AstralMulti/Recursion.lean#L1108) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.3, optimizes | [`AstralMulti.dp_optimal`](../../AstralMulti/Recursion.lean#L1121) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31) | propext, Classical.choice, Quot.sound |
| Sec. 2.3, value | [`AstralMulti.dp_value`](../../AstralMulti/Recursion.lean#L1193) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31) | propext, Classical.choice, Quot.sound |
| Sec. 2.3, value differs | [`AstralMulti.exists_dp_value_ne`](../../AstralMulti/Recursion.lean#L1219) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31) | propext, Classical.choice, Quot.sound |
| Sec. 2.4, induced trees | [`AstralMulti.isUnrootedTree_subsample`](../../AstralMulti/SearchSpace.lean#L97) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.4, constraint | [`AstralMulti.isSpeciesClosed_of_mem_extend`](../../AstralMulti/SearchSpace.lean#L149) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.4, search space | [`AstralMulti.extendedSearchSpace_spec`](../../AstralMulti/SearchSpace.lean#L177) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.4, one round | [`AstralMulti.defaultRounds_of_le_one`](../../AstralMulti/SearchSpace.lean#L208) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.4, rounds | [`AstralMulti.defaultRounds_examples`](../../AstralMulti/SearchSpace.lean#L216) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.4, default mode | [`AstralMulti.consistency_default`](../../AstralMulti/DefaultMode.lean#L326) | [`External.Mirarab2014.lemma1_rooted`](../../AstralMulti/External/Mirarab2014/Lemma1.lean#L31), [`External.Mirarab2014.ae_tendsto_freq`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](../../AstralMulti/External/Mirarab2014/Consistency.lean#L37), [`External.Allman2011.rootedDist_extend`](../../AstralMulti/External/Allman2011/Extend.lean#L43), [`External.Allman2011.four_unrootedDist_of_mem`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L33), [`External.Allman2011.four_unrootedDist_of_ne`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L40), [`External.Allman2011.unrootedLength_pos`](../../AstralMulti/External/Allman2011/FourTaxa.lean#L46), [`External.Allman2011.sum_displays_eq_restrict`](../../AstralMulti/External/Allman2011/Quartets.lean#L27) | propext, Classical.choice, Quot.sound |
| Sec. 2.5, terminal branches | [`AstralMulti.lift_singleton_mem_internalSides`](../../AstralMulti/BranchLength.lean#L145) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, quartets around | [`AstralMulti.card_aroundQuartets`](../../AstralMulti/BranchLength.lean#L156) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, around, path | [`AstralMulti.around_semiTerminal`](../../AstralMulti/BranchLength.lean#L170) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, around, multipartition | [`AstralMulti.aroundQuartets_eq_image_multipartitionQuartets`](../../AstralMulti/BranchLength.lean#L240) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, two quadripartitions | [`AstralMulti.card_filter_mem_quadQuartets`](../../AstralMulti/BranchLength.lean#L442) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, not d | [`AstralMulti.not_forall_card_eq_d`](../../AstralMulti/BranchLength.lean#L462) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, counted twice | [`AstralMulti.sum_card_filter_quadQuartets`](../../AstralMulti/BranchLength.lean#L478) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, average | [`AstralMulti.average_quadQuartets`](../../AstralMulti/BranchLength.lean#L503) | – | propext, Classical.choice, Quot.sound |
| Sec. 2.5, ML length | [`AstralMulti.mlLength_eq`](../../AstralMulti/BranchLength.lean#L528) | [`External.SayyariMirarab2016.mlLength_spec`](../../AstralMulti/External/SayyariMirarab2016/BranchLength.lean#L73) | propext, Classical.choice, Quot.sound |
| Sec. 2.5, ML length below 1/3 | [`AstralMulti.neg_log_lt_zero_of_lt`](../../AstralMulti/BranchLength.lean#L545) | – | propext, Classical.choice, Quot.sound |
| Sec. 3.4, FN and NRF | [`AstralMulti.fnRate_eq_nrfDistance`](../../AstralMulti/Evaluation.lean#L61) | – | propext, Classical.choice, Quot.sound |
| Sec. 3.4, semi-terminal | [`AstralMulti.semiTerminal_fn`](../../AstralMulti/Evaluation.lean#L82) | – | propext, Classical.choice, Quot.sound |
| Sec. 3.4, semi-terminal, ASTRAL-multi | [`AstralMulti.semiTerminalSides_subset_of_isMultiOutput`](../../AstralMulti/Evaluation.lean#L193) | – | propext, Classical.choice, Quot.sound |
| Sec. 3.4, internal sides | [`AstralMulti.internalSides_extend`](../../AstralMulti/Evaluation.lean#L103) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, important | [`AstralMulti.Figure1.fig1_important`](../../AstralMulti/Figure1.lean#L50) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, trivial, resolved | [`AstralMulti.Figure1.fig1_trivial_resolved`](../../AstralMulti/Figure1.lean#L55) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, trivial, unresolved | [`AstralMulti.Figure1.fig1_trivial_unresolved`](../../AstralMulti/Figure1.lean#L73) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, unrooted panel | [`AstralMulti.Figure1.fig1_drawn_ne`](../../AstralMulti/Figure1.lean#L84) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, around, drawn | [`AstralMulti.Figure1.fig1_around_drawn`](../../AstralMulti/Figure1.lean#L91) | – | propext, Classical.choice, Quot.sound |
| Fig. 1, around, rooted | [`AstralMulti.Figure1.fig1_around_rooted`](../../AstralMulti/Figure1.lean#L104) | – | propext, Classical.choice, Quot.sound |

Every proof uses the results that the paper's proof cites, except the differences recorded in
[`route_differences.tsv`](route_differences.tsv), each with its reason (Section 7).

## 9. Not formalized

- The experiments and their findings (Sections 3, 4 and 5), but for the claims of Section 3.4 that are
  mathematical (the FN rate and the semi-terminal branches).
- The algorithmic descriptions without a mathematical claim: ASTRAL-III's heuristics that add to `X`
  and the similarity matrix of pairs of species (Algorithm S1 of the supplement). The paper's text
  defines that matrix as the average of the similarities of the pairs of individuals of each pair of
  species; Algorithm S1 as printed adds `GS[s(i), s(j)]` to `S[i, j]` for individuals `i, j`, where
  the average adds `GS[i, j]` to `S[s(i), s(j)]`, and writes `S[i, j]/D[i] × D[j]` for the division
  by `D[i] D[j]`. The supplement's other contents are tables, figures and the simulation procedure
  (Appendix B), with no mathematical claim. What the paper
  relies on is formalized: the subsampled trees are trees on the species
  ([`AstralMulti.isUnrootedTree_subsample`](../../AstralMulti/SearchSpace.lean#L97)), the extended trees respect the species (E7), and
  consistency holds whatever the heuristics add that keeps each species whole.
- The local posterior probability of terminal branches: the paper only says that it "can also" be
  computed from the frequencies (Sayyari and Mirarab 2016).
- The citations that give context (Section 2).

## 10. The paper in the literature

### Before the paper

The multispecies coalescent with several individuals per species goes back to Takahata (1989). The
extended species tree, with the individuals of a species as a polytomy, is the definition of Allman,
Degnan and Rhodes (2011a), who use it for clade probabilities; their 2011b paper proves that the
distribution of unrooted gene trees with several individuals determines the rooted species tree and
the pendant lengths of the species sampled at least twice (Corollary 10). Summary methods that took
several individuals were distance methods (STAR and STEAC, Liu et al. 2009; NJst, Liu and Yu 2011,
whose pooled average over individuals Allman, Degnan and Rhodes (TCBB 2018, online 2016) showed not
statistically consistent, proposing an average within each locus and naming the method USTAR) and
the likelihood method STEM, besides Bayesian co-estimation (*BEAST) and minimizing deep coalescence
with multiple alleles (Yu, Warnow, Nakhleh 2011), whose clusters that keep each species whole
anticipate the dynamic program here. SVDquartets relabelled lineages by species without a theory for
several individuals (Chifman and Kubatko 2014). ASTRAL (Mirarab et al. 2014), ASTRAL-II (2015) and
ASTRAL-III (Zhang et al. 2018) take one individual per species; ASTRAL had an untested
multi-individual mode from version 4.5.0, which the paper replaces. Among simulation studies of
sampling individuals versus genes, Maddison and Knowles (2006), McCormack et al. (2009) and Huang et
al. (2010) found that more individuals help in shallow trees; Patel (2013) did not, in agreement with
the paper's simulations with hundreds of genes.

### Concurrent work

We know of no other consistency result for a quartet method with several individuals per species
from the time. Shekhar, Roch and Mirarab (2018) gave the sample complexity of single-individual
ASTRAL; Sayyari and Mirarab (2018) a polytomy test from the quartets around a branch; ASTRAL-MP (Yin,
Zhang, Mirarab 2019) parallelized ASTRAL, whose code keeps the multi-individual mode.

### Since the paper

The paper's quartet score, and its argument that the quartets of fewer than four species contribute
to the score of every species tree equally ("those Js with fewer than 4 species contribute equally to
all species tree topologies", in Legried et al.'s words), are the basis of the consistency of
ASTRAL-multi, with gene copies treated as individuals, under gene duplication and loss (Legried,
Molloy, Warnow, Roch, RECOMB 2020 and J. Comput. Biol. 2021, exact and default modes) and under
DLCoal (Markin and Eulenstein, Bioinformatics 2021; Hill, Legried, Roch, Ann. Appl. Probab. 2022,
who also bound the sample complexity of ASTRAL-one and leave bounds for ASTRAL-multi open).
ASTRAL-Pro (Zhang et al. 2020) and ASTRAL-Pro 2 define another score for multi-copy gene trees.
wASTRAL (Zhang and Mirarab 2022) accepts multi-individual input; ASTRAL-IV, in ASTER (Zhang, Nielsen,
Mirarab 2025), handles it more efficiently and, through CASTLES-Pro, gives terminal and internal
branch lengths in substitution units. SODA (Rabiee and Mirarab 2020) suggests a delimitation of
species from quartet frequencies and the polytomy test. We know of no later work that reports an
error in the paper's theory. The review of Mirarab, Nakhleh and Warnow (2021) notes that all the
methods it discusses assume the species delimited, and that species delimitation is best considered
open (catalogue question `mirarab2021.4`).

### Formalizations

We know of none outside this collection; within it, lean4-allman2011 formalizes Allman, Degnan and
Rhodes 2011b and lean4-astral Mirarab et al. 2014, which this formalization requires.

## 11. What's next

### Simpler arguments and stronger statements found along the way

- The most probable topology ([`AstralMulti.displayCF_lt_of_important`](../../AstralMulti/Consistency.lean#L138)) does not need the quartet to be
  important nor the species tree to be binary: on any four individuals that the extended tree
  resolves, its quartet tree is the most probable, since the restricted extended tree has an internal
  edge of positive length. Positive pendant lengths make the trivial quartets of the form `a₁a₂|bc`
  informative about the pendant edge, which is what Section 2.5 uses.
- The cases of trivial quartets have one statement: an extended tree on four individuals of at most
  three species displays the quartet tree whose cherry is the set of individuals of one species, if
  there is one, whatever the species tree (a lemma of [`AstralMulti/QuartetScore.lean`](../../AstralMulti/QuartetScore.lean)); in particular
  two individuals of each of two species are a case of [`AstralMulti.topologyOn_extend_of_three`](../../AstralMulti/QuartetScore.lean#L325).

### Open directions

- Species trees with polytomies (E5): what ASTRAL-multi returns when the species tree is not binary.
- Misdelimited species (catalogue question `astral-multi.3`): the quartet score of a wrong mapping
  converges to its expectation, and the open part is which species tree maximizes that limit. In
  that expectation, a label given to the individuals of two species acts as a hybrid leaf attached
  to the tips of those two species, with inheritance probabilities their shares of the label's
  individuals, and with the quartets that contain the label counted once for each of its
  individuals. So the failures of ASTRAL under hybridization shown by Dinh and Baños (Mol. Biol.
  Evol. 2025) carry over: lumping two species that are not sisters can make the limit wrong on the
  relationships among the species that are delimited correctly. Species delimitation is open
  (Mirarab, Nakhleh and Warnow 2021, catalogue question `mirarab2021.4`).
- Terminal branch lengths when individuals are missing from some gene trees (E10): ASTRAL's estimator
  then weights genes by the number of individuals present; when which individuals a gene has does not
  depend on its gene tree, it is consistent by the law of large numbers, and its efficiency and the
  choice of weights are open.
- Sample complexity of ASTRAL-multi under the multispecies coalescent, and the trade-off between
  individuals and genes that the paper studies empirically (catalogue question `astral-multi.1` asks
  why more individuals helped little; Roch (Biocomputing 2013) asks to extend the analysis of
  multilocus methods to many alleles per population, `roch2012.3`; `hill2022.1` asks for the bounds
  under duplication and loss).
