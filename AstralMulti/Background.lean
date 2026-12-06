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
  -- a quartet tree displayed by `T` is determined by its taxa, and `T` resolves every four taxa
  rw [← card_univ, ← card_powersetCard]
  have hU : IsUnrootedTree T := by
    obtain ⟨H, hH, rfl, -⟩ := hT
    exact ⟨H, hH, rfl⟩
  refine card_bij (fun q _ => q.taxa) (fun q _ => mem_powersetCard.2 ⟨subset_univ _, q.card_taxa⟩)
    (fun q hq q' hq' he => hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 he) ?_
  intro Q hQ
  obtain ⟨s, hs, hd⟩ := hT.exists_displays (mem_powersetCard.1 hQ).2
  exact ⟨s, mem_filter.2 ⟨mem_univ _, hd⟩, mem_treesOn.1 hs⟩

/-- **`k` binary gene trees induce `k (n choose 4)` quartet trees** (`sec2.1:quartet-count`,
Section 2.1). -/
theorem sum_card_displays {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    ∑ i, #(univ.filter fun q : QuartetTree X => Displays (𝒯 i) q) = k * (Fintype.card X).choose 4 := by
  simp only [card_displays_of_isBinaryTree (h𝒯 _), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **The quartet trees that `w` counts at a tripartition match every tree with that tripartition**
(`sec2.1:w`, Section 2.1, from ASTRAL-II's Eq. 2; Mirarab et al. 2014, Supplement, Lemma 1). If a node
of an unrooted tree `T` splits the taxa into `A`, `B`, `C`, every quartet tree associated to the
tripartition `A|B|C` is displayed by `T`. -/
theorem displays_of_isAnchoredAt {T : Finset (Finset X)} {A B C : Finset X}
    (hP : IsVertexPartition T {A, B, C}) {q : QuartetTree X} (hq : IsAnchoredAt A B C q) :
    Displays T q := by
  -- the three listed blocks are distinct, since the partition has at least three blocks
  have h3 := hP.three_le
  have hAB : A ≠ B := by
    rintro rfl
    have : #({A, A, C} : Finset (Finset X)) ≤ 2 := by
      rw [insert_idem]
      exact card_le_two
    omega
  have hAC : A ≠ C := by
    rintro rfl
    have : #({A, B, A} : Finset (Finset X)) ≤ 2 := by
      rw [insert_eq_of_mem (by simp)]
      exact card_le_two
    omega
  have hBC : B ≠ C := by
    rintro rfl
    have : #({A, B, B} : Finset (Finset X)) ≤ 2 := by
      rw [pair_eq_singleton]
      exact card_le_two
    omega
  -- the block holding the other cherry is a side of `T` that meets the four taxa in that cherry
  exact Astral.IsAnchoredAtVertex.displays hP
    ⟨A, by simp, B, by simp, C, by simp, hAB, hAC, hBC, hq⟩

end AstralMulti
