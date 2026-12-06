module

public import AstralMulti.QuartetScore

/-!
# Species trees as trees on the individuals with monophyletic species

Rabiee, Sayyari, Mirarab 2019, Section 1: a summary method "can estimate the best species tree
labeled with names of species; this is equivalent to finding the best species tree labeled with
individual names constrained to each species being monophyletic."

For the quartet score: a binary tree `U` on the individuals in which every species is monophyletic
collapses, by removing the terminal branches, to a binary species tree; the score of `U` is the
quartet score of that species tree plus a part that depends only on the subtrees of `U` within the
species; and those subtrees can be grafted onto any binary species tree. So the species trees of
the best constrained trees on the individuals are exactly the species trees of largest quartet
score (`isMax_quartetScore_iff`).

## Conventions

* `treeScore L 𝒯 U` is the quartet score (2) of a tree `U` on the individuals, the extended tree
  replaced by `U`; `quartetScore m L 𝒯 T = treeScore L 𝒯 (extend m T)`.
* A species `s` is monophyletic in `U` when `m⁻¹(s)` is a side of `U` (or is all the individuals).
* The subtrees of `U` within the species are the sides of `U` contained in some `m⁻¹(s)`.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The quartet score (2) of a tree `U` on the individuals. -/
def treeScore {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (U : Finset (Finset R)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q => topologyOn U Q = topologyOn (𝒯 i) Q)

/-- The species `s` is monophyletic in the tree `U` on the individuals. -/
def IsMonophyletic (m : R → S) (U : Finset (Finset R)) (s : S) : Prop :=
  lift m {s} ∈ U ∨ lift m {s} = univ

/-- A binary tree on the individuals in which every species is monophyletic. -/
def IsConstrained (m : R → S) (U : Finset (Finset R)) : Prop :=
  IsBinaryTree U ∧ ∀ s, IsMonophyletic m U s

/-- The sides of `U` within the species: contained in the individuals of one species. -/
def withinSides (m : R → S) (U : Finset (Finset R)) : Finset (Finset R) :=
  U.filter fun A => ∃ s, A ⊆ lift m {s}

variable (m : R → S)

/-- The quartet score of a species tree is the score of its extended tree. -/
theorem quartetScore_eq_treeScore {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : quartetScore m L 𝒯 T = treeScore L 𝒯 (extend m T) := by
  sorry

/-- Removing the terminal branches of a constrained tree gives a binary species tree. -/
theorem isBinaryTree_collapse (hm : Function.Surjective m) {U : Finset (Finset R)}
    (hU : IsConstrained m U) : IsBinaryTree (collapse m U) := by
  sorry

/-- **Grafting.** The subtrees within the species of a constrained tree can be grafted onto any
binary species tree: some constrained tree collapses to it and has the same sides within the
species. -/
theorem exists_graft (hm : Function.Surjective m) {U : Finset (Finset R)} (hU : IsConstrained m U)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    ∃ U', IsConstrained m U' ∧ collapse m U' = T ∧ withinSides m U' = withinSides m U := by
  sorry

/-- **The score of a constrained tree.** The score of a constrained tree minus the quartet score of
its species tree depends only on its sides within the species. -/
theorem treeScore_sub_quartetScore (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) {U U' : Finset (Finset R)}
    (hU : IsConstrained m U) (hU' : IsConstrained m U') (h : withinSides m U = withinSides m U') :
    (treeScore L 𝒯 U : ℤ) - quartetScore m L 𝒯 (collapse m U) =
      (treeScore L 𝒯 U' : ℤ) - quartetScore m L 𝒯 (collapse m U') := by
  sorry

/-- **The species-level problem is the constrained individual-level problem** (`sec1:monophyly`,
Section 1). A binary species tree has the largest quartet score exactly when it is the species tree
of a constrained tree on the individuals of largest score among the constrained trees. -/
theorem isMax_quartetScore_iff (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    (∀ T', IsBinaryTree T' → quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T) ↔
      ∃ U, IsConstrained m U ∧ collapse m U = T ∧
        ∀ U', IsConstrained m U' → treeScore L 𝒯 U' ≤ treeScore L 𝒯 U := by
  sorry

end AstralMulti
