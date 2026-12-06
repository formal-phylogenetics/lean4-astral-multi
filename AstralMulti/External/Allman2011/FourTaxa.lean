module

public import Allman2011.Nonbinary.FourTaxa
public import Allman2011.Identifiability.Lemma5
public import Allman2011.FourTaxa.Analysis

/-!
# Allman, Degnan, Rhodes 2011: four taxa, and marginalization

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862.

* Section 4.1, and Section 5 for nonbinary species trees: on four taxa, with an internal edge
  `A | Aᶜ` of length `t > 0`, the unrooted gene tree with the split `A | Aᶜ` has probability
  `1 - (2/3) e^{-t}`, and each of the two others `(1/3) e^{-t}`. Rabiee et al. 2019 (Section 2.2):
  "For all important quartets, since one individual is chosen per species, the unrooted species tree
  topology matches the most probable unrooted gene tree (Allman et al., 2011b)".
* Lemma 5: the multispecies coalescent restricted to a set of taxa is the coalescent on the species
  tree restricted to that set.

All three are proved in lean4-allman2011 (`Allman2011.n4_unrootedDist_of_mem`,
`Allman2011.n4_unrootedDist_of_ne`, `Allman2011.four_unrootedLength_pos`, `Allman2011.lemma5`).
-/

@[expose] public noncomputable section

namespace External.Allman2011

open Finset Phylogenetics Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The matching quartet tree** (`allman2011:prop:4taxa`, Allman, Degnan, Rhodes 2011, Sections 4.1
and 5). -/
theorem four_unrootedDist_of_mem (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    σ.unrootedDist id (treeOfClusters {A}) = 1 - 2 / 3 * exp (-σ.unrootedLength A) :=
  _root_.Allman2011.n4_unrootedDist_of_mem hX σ hA hA2

/-- **The other quartet trees** (`allman2011:prop:4taxa`, Allman, Degnan, Rhodes 2011, Sections 4.1 and
5). -/
theorem four_unrootedDist_of_ne (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A B : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) (hB2 : #B = 2) (hBA : B ≠ A) (hBA' : B ≠ Aᶜ) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 * exp (-σ.unrootedLength A) :=
  _root_.Allman2011.n4_unrootedDist_of_ne hX σ hA hA2 hB2 hBA hBA'

/-- The length of an edge of the unrooted species tree is positive. -/
theorem unrootedLength_pos (σ : SpeciesTree X) {A : Finset X} (hA : A ∈ unroot σ.clusters) :
    0 < σ.unrootedLength A :=
  _root_.Allman2011.four_unrootedLength_pos σ hA

/-- **Marginalization** (`allman2011:lem:margin`, Allman, Degnan, Rhodes 2011, Lemma 5). -/
theorem lemma5 (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) (T' : Finset (Finset S)) :
    (σ.restrict S hS).unrootedDist id T' =
      ∑ T, if restrictSplits S T = T' then σ.unrootedDist id T else 0 :=
  _root_.Allman2011.lemma5 σ S hS T'

end External.Allman2011
