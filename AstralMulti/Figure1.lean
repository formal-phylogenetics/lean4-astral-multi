module

public import AstralMulti.BranchLength

/-!
# Figure 1

Rabiee, Sayyari, Mirarab 2019, Fig. 1: "The illustration of rooted and unrooted extended species
tree." The species tree has four species, here `A = 0`, `B = 1`, `C = 2`, `D = 3`, rooted as
`((A, (B, C)), D)`; the extended trees label the individuals `1, 2, 3, 4` (`A`), `5, 6, 8` (`B`),
`9, 10, 11` (`C`) and `12, 13, 14, 15` (`D`); there is no individual `7`. The caption: "Only quartets
that have individuals from four species are important; the remaining quartets are trivial. For the
top two trivial quartets, the extended species tree induces a resolved tree, but all valid extended
species trees define the same tree … For the bottom two trivial quartets, all extended species trees
give an unresolved quartet". The quartets are `{1, 5, 9, 12}` (important), `{1, 2, 9, 12}`,
`{1, 2, 5, 6}`, `{1, 2, 3, 5}`, `{1, 2, 3, 4}` (Section 2.2).

The unrooted extended tree drawn on the right has the semi-terminal branch `B` of `s = A`, with the
opposite sides `X = {5, 6, 8}` and `Y = {9, …, 15}`, and the example `{1, 2, 5, 9}` of a quartet around
`B` (Section 2.5). That drawing has the split `AB | CD`; the rooted tree `((A, (B, C)), D)` of the left
and middle panels, unrooted, has the split `AD | BC`, around whose branch of `A` the quartet
`{1, 2, 5, 9}` does not lie (`fig1_drawn_ne`, `fig1_around_rooted`).
-/

@[expose] public noncomputable section

namespace AstralMulti.Figure1

open Finset Phylogenetics AstralMulti
open scoped Classical

/-- The individuals of Fig. 1: the labels `1` to `15` but `7`. -/
abbrev Ind : Type := {n : Fin 16 // n ≠ 0 ∧ n ≠ 7}

/-- The individual labeled `n`. -/
def ind (n : Fin 16) (h : n ≠ 0 ∧ n ≠ 7 := by decide) : Ind := ⟨n, h⟩

/-- The species of the individuals: `A = 0` for `1`-`4`, `B = 1` for `5, 6, 8`, `C = 2` for `9`-`11`,
`D = 3` for `12`-`15`. -/
def species (r : Ind) : Fin 4 :=
  if r.1 ≤ 4 then 0 else if r.1 ≤ 8 then 1 else if r.1 ≤ 11 then 2 else 3

/-- The rooted species tree `((A, (B, C)), D)` of the left and middle panels, by its clusters. -/
def rooted : Finset (Finset (Fin 4)) := {univ, {0, 1, 2}, {1, 2}, {0}, {1}, {2}, {3}}

/-- The unrooted species tree of the right panel, `AB | CD`. -/
def drawn : Finset (Finset (Fin 4)) := unroot {univ, {0, 1}, {0}, {1}, {2}, {3}}

/-- **The important quartet of Fig. 1** (`fig1:examples`): `{1, 5, 9, 12}`. -/
theorem fig1_important : IsImportant species {ind 1, ind 5, ind 9, ind 12} := by
  exact isImportant_of_card_image species (by decide) (by decide)

/-- A binary species tree is an unrooted tree. -/
private theorem fig1_isUnrootedTree {T : Finset (Finset (Fin 4))} (hT : IsBinaryTree T) :
    IsUnrootedTree T := by
  obtain ⟨H, hH, hu, -⟩ := hT
  exact ⟨H, hH, hu⟩

/-- **The top two trivial quartets of Fig. 1** (`fig1:examples`): `{1, 2, 9, 12}` and `{1, 2, 5, 6}` are
trivial, and every extended species tree induces on them the same resolved tree. -/
theorem fig1_trivial_resolved :
    ∀ Q ∈ ({{ind 1, ind 2, ind 9, ind 12}, {ind 1, ind 2, ind 5, ind 6}} : Finset (Finset Ind)),
      IsTrivial species Q ∧ ∃ q, ∀ T : Finset (Finset (Fin 4)), IsBinaryTree T →
        topologyOn (extend species T) Q = {q} := by
  intro Q hQ
  simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl
  · exact ⟨isTrivial_of_card_image_le species (by decide) (by decide),
      quartetTree (ind 1) (ind 2) (ind 9) (ind 12) (by decide), fun T hT =>
        topologyOn_extend_of_three species (by decide) (by decide) (by decide) (by decide)
          (by decide) (fig1_isUnrootedTree hT)⟩
  · exact ⟨isTrivial_of_card_image_le species (by decide) (by decide),
      quartetTree (ind 1) (ind 2) (ind 5) (ind 6) (by decide), fun T hT =>
        topologyOn_extend_of_two_two species (by decide) (by decide) (by decide) (by decide)
          (fig1_isUnrootedTree hT)⟩

/-- **The bottom two trivial quartets of Fig. 1** (`fig1:examples`): `{1, 2, 3, 5}` and `{1, 2, 3, 4}` are
trivial, and every extended species tree leaves them unresolved. -/
theorem fig1_trivial_unresolved :
    ∀ Q ∈ ({{ind 1, ind 2, ind 3, ind 5}, {ind 1, ind 2, ind 3, ind 4}} : Finset (Finset Ind)),
      IsTrivial species Q ∧ ∀ T : Finset (Finset (Fin 4)), topologyOn (extend species T) Q = ∅ := by
  intro Q hQ
  simp only [mem_insert, mem_singleton] at hQ
  -- three of the individuals are of the species `A`
  rcases hQ with rfl | rfl <;>
    exact ⟨isTrivial_of_card_image_le species (by decide) (by decide),
      topologyOn_extend_of_three_le species (s := 0) (by decide) (by decide)⟩

/-- **The unrooted panel is not the unrooted tree of the rooted panels** (`fig1:drawn`). -/
theorem fig1_drawn_ne : drawn ≠ unroot rooted := by
  decide

/-- **The quartet `{1, 2, 5, 9}` is around the branch of `A` in the unrooted panel** (`fig1:around`,
Section 2.5, "e.g., `{1, 2, 5, 9}` in Fig. 1"): the node next to `A` splits the species into `{A}`,
`{B}`, `{C, D}`, and the quartet has two individuals of `A`, one of `B` and one of `C ∪ D`; there are
`(4 choose 2) · 3 · 7 = 126` such quartets. -/
theorem fig1_around_drawn :
    IsVertexPartition drawn {{0}, {1}, {2, 3}} ∧
      {ind 1, ind 2, ind 5, ind 9} ∈
        aroundQuartets (lift species {0}) (lift species {1}) (lift species {2, 3}) ∧
      #(aroundQuartets (lift species {0}) (lift species {1}) (lift species {2, 3})) = 126 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · rw [aroundQuartets, mem_filter, mem_powersetCard]
    decide
  · rw [card_aroundQuartets (by decide) (by decide) (by decide)]
    decide

/-- **In the rooted panels' tree, `{1, 2, 5, 9}` is not around the branch of `A`** (`fig1:around`): there
the node next to `A` splits the species into `{A}`, `{B, C}`, `{D}`, and `5` and `9` are on one side. -/
theorem fig1_around_rooted :
    IsVertexPartition (unroot rooted) {{0}, {1, 2}, {3}} ∧
      {ind 1, ind 2, ind 5, ind 9} ∉
        aroundQuartets (lift species {0}) (lift species {1, 2}) (lift species {3}) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  rw [aroundQuartets, mem_filter, mem_powersetCard]
  decide

end AstralMulti.Figure1
