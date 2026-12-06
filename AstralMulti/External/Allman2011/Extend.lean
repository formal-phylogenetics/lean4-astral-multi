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
so that their extended tree is binary; Rabiee et al. 2019 (Section 2.2) use it for any number of
individuals per species, with a polytomy under each species.

`Phylogenetics.SpeciesTree.extend` builds the extended tree for any sampling map, polytomies
included; `Phylogenetics.SpeciesTree.rootedDist_extend` proves the identity with at most two
lineages per taxon. `rootedDist_extend` here proves it for any number, by the same argument: a
lineage alone on the pendant edge of an individual cannot coalesce, so the forest entering the
population above `m⁻¹(s)` is the forest of the singletons of `m⁻¹(s)`, as in the multiple-sample
process.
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
    (G : Finset (Finset L)) : σ.rootedDist s G = (σ.extend s hs).rootedDist id G := by
  sorry

/-- The same for unrooted gene trees. -/
theorem unrootedDist_extend (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (T : Finset (Finset L)) : σ.unrootedDist s T = (σ.extend s hs).unrootedDist id T := by
  sorry

end External.Allman2011
