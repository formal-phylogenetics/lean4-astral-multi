# Allman, Degnan, Rhodes 2011

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862,
[doi:10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7). Rabiee et al. cite it
as Allman et al. (2011b). The extended tree with a polytomy under each taxon is defined in their
*Determining species tree topologies from clade probabilities under the coalescent*, J. Theor.
Biol. 289 (2011) 96-106, Section 2 (Allman et al. 2011a), which asserts the identity below for any
number of lineages, without proof.

## The statements

- [`External.Allman2011.rootedDist_extend`](Extend.lean#L43) ([`Extend.lean`](Extend.lean)): the multispecies coalescent with the
  lineages `L` sampled through a surjection `s : L → X` is the coalescent with one lineage per leaf
  on the extended species tree, which has the lineages of each taxon as a polytomy under its leaf.
  [`External.Allman2011.unrootedDist_extend`](Extend.lean#L48): the same for unrooted gene trees.
- [`External.Allman2011.four_unrootedDist_of_mem`](FourTaxa.lean#L33), `four_unrootedDist_of_ne`, `unrootedLength_pos`
  ([`FourTaxa.lean`](FourTaxa.lean), Sections 4.1 and 5 of the source): on four taxa, with an internal edge of
  length `t > 0`, the unrooted gene tree that matches it has probability `1 - (2/3) e^{-t}`, and each
  other `(1/3) e^{-t}`.
- [`External.Allman2011.lemma5`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/External/Allman2011/Lemma5.lean#L27) (Lemma 5 of the source), the restatement of lean4-astral, which this
  repository uses: marginalization; and its application to quartet trees on four taxa,
  [`External.Allman2011.sum_displays_eq_restrict`](Quartets.lean#L27) ([`Quartets.lean`](Quartets.lean)).

## How the paper uses them

Section 2.2: "We do so using results by Allman et al. (2011b) who showed (Corollary 10 …) that a
coalescent process on the extended tree with one sample per species leads to exactly the same
distribution of gene trees as the multiple-individual process on the original species tree", and
"For all important quartets, since one individual is chosen per species, the unrooted species tree
topology matches the most probable unrooted gene tree (Allman et al., 2011b)". The proof of
[`AstralMulti.displayCF_lt_of_important`](../../Consistency.lean#L138) restricts the extended tree to four individuals of four
species (Lemma 5, which the paper does not cite) and applies the four-taxon probabilities.

Corollary 10 of the source is an identifiability statement; the identity of distributions is a step
of its proof, made after "marginalizing over any additional individuals", with at most two lineages
per taxon, so that the extended tree is binary. The paper uses it for any number of individuals,
with polytomies, the form that Allman et al. 2011a assert.

## The proofs

- `rootedDist_extend` and `unrootedDist_extend`: the theorems of lean4-phylogenetics for any number
  of lineages, [`Phylogenetics.SpeciesTree.rootedDist_eq_rootedDist_extend`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/MultiSample.lean#L413) and
  [`Phylogenetics.SpeciesTree.unrootedDist_extend`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/MultiSample.lean#L421), on its construction of the extended tree,
  [`Phylogenetics.SpeciesTree.extend`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/MultiSample.lean#L202), by the source's argument: a lineage alone on the pendant edge
  of a leaf of the extended tree cannot coalesce, so the forest entering the population above the
  lineages of a taxon is the forest of their singletons, as in the multiple-sample process.
- The four-taxon probabilities and Lemma 5: the theorems [`Allman2011.n4_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/Nonbinary/FourTaxa.lean#L186),
  [`Allman2011.n4_unrootedDist_of_ne`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/Nonbinary/FourTaxa.lean#L198), [`Allman2011.four_unrootedLength_pos`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Analysis.lean#L164) and [`Allman2011.lemma5`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/Identifiability/Lemma5.lean#L56)
  of lean4-allman2011, by the source's arguments.
- [`External.Allman2011.sum_displays_eq_restrict`](Quartets.lean#L27): lean4-astral's theorem
  ([`Astral.sum_displays_eq_restrict`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Coalescent.lean#L187)), from Lemma 5: a family of sides displays a quartet tree on
  four taxa exactly when its restriction to them does.
