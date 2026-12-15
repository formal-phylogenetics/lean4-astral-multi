module

public import Phylogenetics.MSC.MultiSample
public import Allman2011.Model

/-!
# Allman, Degnan, Rhodes 2011: several lineages per taxon, through the extended species tree

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862, proof
of Corollary 10: "a coalescent process on the extended species tree with one sample per leaf leads
to exactly the same distribution of topological gene trees as the multiple-sample process on the
original species tree". Allman et al. use it after marginalizing to at most two lineages per taxon,
so that their extended tree is binary. Their earlier paper (E. S. Allman, J. H. Degnan,
J. A. Rhodes, *Determining species tree topologies from clade probabilities under the coalescent*,
J. Theor. Biol. 289 (2011) 96-106, Section 2) defines the extended tree with a polytomy under each
taxon and asserts the identity for any number of lineages ("One readily checks that the probability
of such a gene tree under the multispecies coalescent on the extended species tree is exactly the
same as the probability of the gene tree under a multiple individual sampling scheme"); Rabiee et
al. 2019 (Section 2.2) use it in that form.

`Phylogenetics.SpeciesTree.extend` builds the extended tree for any sampling map, polytomies
included, and lean4-phylogenetics proves the identity for any number of lineages per taxon
(`Phylogenetics.SpeciesTree.rootedDist_eq_rootedDist_extend`,
`Phylogenetics.SpeciesTree.unrootedDist_extend`): a lineage alone on the pendant edge of an
individual cannot coalesce, so the forest entering the population above `m⁻¹(s)` is the forest of
the singletons of `m⁻¹(s)`, as in the multiple-sample process. The statements below are the source's
claim, proved by the library's theorems.
-/

@[expose] public noncomputable section

namespace External.Allman2011

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- **The extended species tree** (`allman2011:cor:intra`, Allman, Degnan, Rhodes 2011, proof of
Corollary 10, for any number of lineages per taxon). The multispecies coalescent on `σ` with the
lineages `L` sampled through a surjection `s : L → X` is the coalescent with one lineage per leaf
on the extended species tree. -/
theorem rootedDist_extend (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (G : Finset (Finset L)) : σ.rootedDist s G = (σ.extend s hs).rootedDist id G :=
  σ.rootedDist_eq_rootedDist_extend hs G

/-- The same for unrooted gene trees. -/
theorem unrootedDist_extend (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (T : Finset (Finset L)) : σ.unrootedDist s T = (σ.extend s hs).unrootedDist id T :=
  σ.unrootedDist_extend hs T

end External.Allman2011
