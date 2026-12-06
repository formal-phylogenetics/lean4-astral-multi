module

public import AstralMulti.QuartetScore
public import Astral.Approach.Tripartitions

/-!
# Background on ASTRAL

Rabiee, Sayyari, Mirarab 2019, Section 2.1. "We are given a set of `k` unrooted gene trees, singly
labeled by the leaf-set `L` of `n` taxa. There are `k (n choose 4)` quartet trees induced by the input
set." The recursion (1) scores a tripartition with `w`, which "computes the number of gene tree
quartet topologies that match any species tree that includes the tripartition" (ASTRAL-II, Eq. 2;
the tripartition weight of Mirarab et al. 2014, `Phylogenetics.tripartitionWeight`).

The quartet trees induced by a gene tree are counted for binary gene trees, which induce a quartet
tree on every set of four taxa.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **A binary tree on `n` taxa induces `n choose 4` quartet trees** (`sec2.1:quartet-count`). -/
theorem card_displays_of_isBinaryTree {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    #(univ.filter fun q : QuartetTree X => Displays T q) = (Fintype.card X).choose 4 := by
  sorry

/-- **`k` binary gene trees induce `k (n choose 4)` quartet trees** (`sec2.1:quartet-count`,
Section 2.1). -/
theorem sum_card_displays {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    ∑ i, #(univ.filter fun q : QuartetTree X => Displays (𝒯 i) q) = k * (Fintype.card X).choose 4 := by
  sorry

/-- **The quartet trees that `w` counts at a tripartition match every tree with that tripartition**
(`sec2.1:w`, Section 2.1, from ASTRAL-II's Eq. 2; Mirarab et al. 2014, Supplement, Lemma 1). If a node
of an unrooted tree `T` splits the taxa into `A`, `B`, `C`, every quartet tree associated to the
tripartition `A|B|C` is displayed by `T`. -/
theorem displays_of_isAnchoredAt {T : Finset (Finset X)} {A B C : Finset X}
    (hP : IsVertexPartition T {A, B, C}) {q : QuartetTree X} (hq : IsAnchoredAt A B C q) :
    Displays T q := by
  sorry

end AstralMulti
