module

public import Phylogenetics.Tree.AstralDP

/-!
# Mirarab et al. 2014: each quartet tree maps to two nodes

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548, Section 2 and
Supplement, Lemma 1: a quartet tree displayed by a binary tree is associated to exactly two of its
nodes, and one that is not displayed to none. Rabiee et al. 2019 (Section 2.3): "an important
quartet will be counted by the dynamic programming exactly twice, just like single individual
ASTRAL". lean4-astral proves Lemma 1 on unrooted trees (`Astral.lemma1`); the rooted form, over the
clusters of a binary rooted tree with the tripartitions of the dynamic program, is
`Phylogenetics.IsHierarchy.card_filter_isAnchorOf` of lean4-phylogenetics.
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Each quartet tree maps to two nodes** (`astral:supp:lemma1`, Mirarab et al. 2014, Supplement,
Lemma 1, for rooted binary trees): the clusters of a binary rooted tree at which a quartet tree is
associated to the tripartition into the two children and the complement are two if the tree
displays it, and none otherwise. -/
theorem lemma1_rooted {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (s : QuartetTree X) :
    (H.filter fun U => IsAnchorOf H U s).card = if Displays (unroot H) s then 2 else 0 :=
  hH.card_filter_isAnchorOf hbin s

end External.Mirarab2014
