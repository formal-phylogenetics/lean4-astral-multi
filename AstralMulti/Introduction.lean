module

public import AstralMulti.QuartetScore
import Phylogenetics.Tree.Detach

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

/-! ### The sides of a constrained tree -/

section Sides

variable {m}

/-- A nonempty set of taxa other than all of them leaves at least two taxa. -/
private theorem two_le_card_of_ne_univ {X : Type*} [Fintype X] {A : Finset X} (hne : A.Nonempty)
    (hu : A ≠ univ) : 2 ≤ Fintype.card X := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra! h
    exact hu (eq_univ_of_forall h)
  have : 1 < Fintype.card X := Fintype.one_lt_card_iff.2 ⟨a, b, fun e => hb (e ▸ ha)⟩
  omega

/-- Compatibility of two sets is symmetric. -/
private theorem compatible_symm {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    B ⊆ A ∨ A ⊆ B ∨ Disjoint B A ∨ B ∪ A = univ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (by rwa [union_comm])))

omit [DecidableEq R] in
/-- With two species or more, the individuals of one species are not all the individuals. -/
private theorem lift_singleton_ne_univ (hm : Function.Surjective m) (hS : 2 ≤ Fintype.card S)
    (s : S) : lift m {s} ≠ univ := by
  rw [Ne, lift_eq_univ_iff hm]
  intro h
  have := congrArg card h
  rw [card_singleton, card_univ] at this
  omega

/-- With two species or more, each species is a side of a constrained tree. -/
private theorem lift_mem_of_isConstrained (hm : Function.Surjective m) {U : Finset (Finset R)}
    (hU : IsConstrained m U) (hS : 2 ≤ Fintype.card S) (s : S) : lift m {s} ∈ U :=
  Or.resolve_right (hU.2 s) (lift_singleton_ne_univ hm hS s)

omit [Fintype S] in
/-- **The sides of a constrained tree.** By compatibility with the individuals of each species, a
side of a constrained tree is species-closed, or lies within a species, or its complement does. -/
private theorem side_trichotomy {U : Finset (Finset R)} (hU : IsConstrained m U) {C : Finset R}
    (hC : C ∈ U) : IsSpeciesClosed m C ∨ ∃ s, C ⊆ lift m {s} ∨ Cᶜ ⊆ lift m {s} := by
  by_cases hsc : IsSpeciesClosed m C
  · exact Or.inl hsc
  right
  obtain ⟨r, r', he, hr, hr'⟩ : ∃ r r', m r = m r' ∧ r ∈ C ∧ r' ∉ C := by
    unfold IsSpeciesClosed at hsc
    push Not at hsc
    exact hsc
  refine ⟨m r, ?_⟩
  have hr₁ : r ∈ lift m {m r} := by simp
  have hr₁' : r' ∈ lift m {m r} := by simp [he]
  rcases hU.2 (m r) with hmem | huniv
  · rcases hU.1.isUnrootedTree.compatible hmem hC with h | h | h | h
    · exact absurd (h hr₁') hr'
    · exact Or.inl h
    · exact absurd hr (disjoint_left.1 h hr₁)
    · refine Or.inr fun x hx => ?_
      have hx' : x ∈ lift m {m r} ∪ C := by
        rw [h]
        exact mem_univ x
      rcases mem_union.1 hx' with h1 | h1
      · exact h1
      · exact absurd h1 (mem_compl.1 hx)
  · exact Or.inl (huniv ▸ subset_univ C)

omit [Fintype S] in
/-- A species-closed set is compatible with a set within a species, or whose complement is. -/
private theorem compatible_of_isSpeciesClosed {A B : Finset R} (hA : IsSpeciesClosed m A) {s : S}
    (hB : B ⊆ lift m {s} ∨ Bᶜ ⊆ lift m {s}) : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ := by
  rcases hA.lift_singleton_subset_or_disjoint s with h | h <;> rcases hB with hB | hB
  · exact Or.inr (Or.inl (hB.trans h))
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x => ?_)))
    by_cases hx : x ∈ B
    · exact mem_union_right _ hx
    · exact mem_union_left _ (h (hB (mem_compl.2 hx)))
  · exact Or.inr (Or.inr (Or.inl (h.mono_left hB).symm))
  · refine Or.inl fun x hx => ?_
    by_contra hxB
    exact disjoint_left.1 h (hB (mem_compl.2 hxB)) hx

omit [Fintype S] [DecidableEq R] in
/-- A nonempty species-closed set within a species is that species. -/
private theorem eq_lift_of_subset {C : Finset R} (hC : IsSpeciesClosed m C) (hne : C.Nonempty)
    {s : S} (h : C ⊆ lift m {s}) : C = lift m {s} := by
  rcases hC.lift_singleton_subset_or_disjoint s with h' | h'
  · exact subset_antisymm h h'
  · obtain ⟨r, hr⟩ := hne
    exact absurd hr (disjoint_left.1 h' (h hr))

omit [Fintype S] in
/-- On individuals of distinct species, a species meets them in at most one. -/
private theorem card_lift_inter_le_one {Q : Finset R} (hQ : Set.InjOn m Q) (s : S) :
    #(lift m {s} ∩ Q) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_inter, mem_lift, mem_singleton] at ha hb
  exact hQ ha.2 hb.2 (ha.1.trans hb.1.symm)

omit [Fintype S] in
/-- A side of a constrained tree that meets four individuals of four species in two of them is
species-closed. -/
private theorem isSpeciesClosed_of_card_inter_eq_two {U : Finset (Finset R)}
    (hU : IsConstrained m U) {A : Finset R} (hA : A ∈ U) {Q : Finset R} (hQ : #Q = 4)
    (hinj : Set.InjOn m Q) (h2 : #(A ∩ Q) = 2) : IsSpeciesClosed m A := by
  rcases side_trichotomy hU hA with h | ⟨s, h | h⟩
  · exact h
  · have := (card_le_card (inter_subset_inter_right h : A ∩ Q ⊆ lift m {s} ∩ Q)).trans
      (card_lift_inter_le_one hinj s)
    omega
  · have hsub : Q \ A ⊆ lift m {s} ∩ Q := fun x hx =>
      mem_inter.2 ⟨h (mem_compl.2 (mem_sdiff.1 hx).2), (mem_sdiff.1 hx).1⟩
    have h1 := (card_le_card hsub).trans (card_lift_inter_le_one hinj s)
    have h3 := card_sdiff_add_card_inter Q A
    rw [inter_comm] at h3
    omega

omit [Fintype S] in
/-- A set that meets four individuals in two of them is not species-closed when three of them are
of one species. -/
private theorem not_isSpeciesClosed_of_three_le {A Q : Finset R} {s : S} (hQ : #Q = 4)
    (h3 : 3 ≤ #(lift m {s} ∩ Q)) (h2 : #(A ∩ Q) = 2) : ¬ IsSpeciesClosed m A := by
  intro hsc
  rcases hsc.lift_singleton_subset_or_disjoint s with hsub | hdis
  · have := card_le_card (inter_subset_inter_right hsub : lift m {s} ∩ Q ⊆ A ∩ Q)
    omega
  · have hsub : lift m {s} ∩ Q ⊆ Q \ A := fun x hx =>
      mem_sdiff.2 ⟨(mem_inter.1 hx).2, disjoint_left.1 hdis (mem_inter.1 hx).1⟩
    have h1 := card_le_card hsub
    have h4 := card_sdiff_add_card_inter Q A
    rw [inter_comm] at h4
    omega

omit [Fintype S] in
/-- Individuals of fewer species than individuals include two of one species. -/
private theorem exists_two_le_card_lift_inter {Q : Finset R} (h3 : #(Q.image m) < #Q) :
    ∃ s, 2 ≤ #(lift m {s} ∩ Q) := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h3 (f := m)
    (fun x hx => mem_coe.2 (mem_image_of_mem m (mem_coe.1 hx)))
  refine ⟨m a, ?_⟩
  have hsub : ({a, b} : Finset R) ⊆ lift m {m a} ∩ Q := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_inter.2 ⟨by simp, ha⟩
    · rw [mem_singleton.1 hx]
      exact mem_inter.2 ⟨by simp [he], hb⟩
  exact (card_pair hab).symm.le.trans (card_le_card hsub)

omit [Fintype S] [Fintype R] [DecidableEq R] in
/-- The sides of `collapse m U` are the images of the species-closed sides of `U`. -/
private theorem mem_collapse {U : Finset (Finset R)} {B : Finset S} :
    B ∈ collapse m U ↔ ∃ C ∈ U, IsSpeciesClosed m C ∧ C.image m = B := by
  simp only [collapse, mem_image, mem_filter, and_assoc]

/-- The image of the complement of a species-closed set is the complement of its image. -/
private theorem image_compl_of_isSpeciesClosed (hm : Function.Surjective m) {C : Finset R}
    (hC : IsSpeciesClosed m C) : Cᶜ.image m = (C.image m)ᶜ := by
  have : Cᶜ = lift m (C.image m)ᶜ := by rw [lift_compl, (isSpeciesClosed_iff_lift_image m).1 hC]
  rw [this, image_lift hm]

/-- Sets of species whose sets of individuals are compatible are compatible. -/
private theorem compatible_of_lift (hm : Function.Surjective m) {A B : Finset S}
    (h : lift m A ⊆ lift m B ∨ lift m B ⊆ lift m A ∨ Disjoint (lift m A) (lift m B) ∨
      lift m A ∪ lift m B = univ) : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ := by
  rcases h with h | h | h | h
  · exact Or.inl ((lift_subset_lift_iff hm).1 h)
  · exact Or.inr (Or.inl ((lift_subset_lift_iff hm).1 h))
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun s hsA hsB => ?_)))
    obtain ⟨r, rfl⟩ := hm s
    exact disjoint_left.1 h ((mem_lift m).2 hsA) ((mem_lift m).2 hsB)
  · refine Or.inr (Or.inr (Or.inr ?_))
    rwa [← lift_union, lift_eq_univ_iff hm] at h

/-- With at most one species, no side of an unrooted tree on the individuals is species-closed. -/
private theorem collapse_eq_empty {U : Finset (Finset R)} (hU : IsUnrootedTree U)
    (hS : ¬ 2 ≤ Fintype.card S) : collapse m U = ∅ := by
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  refine eq_empty_of_forall_notMem fun B hB => ?_
  obtain ⟨C, hC, hsc, -⟩ := mem_collapse.1 hB
  obtain ⟨c, hc⟩ := hU.nonempty_of_mem hC
  obtain ⟨d, hd⟩ := hU.nonempty_of_mem (hU.compl_mem hC)
  exact mem_compl.1 hd (hsc c d (Subsingleton.elim _ _) hc)

/-- With at most one species, an unrooted species tree has no side. -/
private theorem eq_empty_of_not_two_le {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    (hS : ¬ 2 ≤ Fintype.card S) : T = ∅ :=
  eq_empty_of_forall_notMem fun _ hA => hS (hT.two_le_card_of_mem hA)

omit [Fintype S] in
/-- The extended tree of the species tree of an unrooted tree `U` on the individuals has only
sides of `U`: the species-closed sides of `U`, and the pendant sides. -/
private theorem extend_collapse_subset {U : Finset (Finset R)} (hU : IsUnrootedTree U) :
    extend m (collapse m U) ⊆ U := by
  intro A hA
  obtain ⟨⟨hne, hnu⟩, ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
  · obtain ⟨C, hC, hsc, rfl⟩ := mem_collapse.1 hB
    rwa [(isSpeciesClosed_iff_lift_image m).1 hsc]
  · exact (hU.isSplitFamily (two_le_card_of_ne_univ hne hnu)).singleton_mem r
  · have hs := hU.isSplitFamily (two_le_card_of_ne_univ hne hnu)
    exact hs.compl_mem _ (hs.singleton_mem r)

omit [Fintype S] in
/-- On four individuals of four species, a constrained tree and the extended tree of its species
tree induce the same topology. -/
private theorem topologyOn_eq_extend_collapse {U : Finset (Finset R)} (hU : IsConstrained m U)
    {Q : Finset R} (hQ : #Q = 4) (h4 : #(Q.image m) = 4) :
    topologyOn U Q = topologyOn (extend m (collapse m U)) Q := by
  have hUt := hU.1.isUnrootedTree
  have hinj : Set.InjOn m Q := card_image_iff.1 (h4.trans hQ.symm)
  unfold topologyOn
  refine filter_congr fun q hq => ⟨fun hd => ?_, fun hd => hd.mono (extend_collapse_subset hUt)⟩
  obtain ⟨A, hA, hAq⟩ := hd
  have hAQ : A ∩ Q ∈ q.val := mem_treesOn.1 hq ▸ hAq
  have hsc := isSpeciesClosed_of_card_inter_eq_two hU hA hQ hinj (q.card_of_mem hAQ)
  refine ⟨A, (mem_extend m).2 ⟨⟨hUt.nonempty_of_mem hA, fun h => ?_⟩, Or.inl ⟨A.image m,
    mem_collapse.2 ⟨A, hA, hsc, rfl⟩, (isSpeciesClosed_iff_lift_image m).1 hsc⟩⟩, hAq⟩
  have := hUt.nonempty_of_mem (hUt.compl_mem hA)
  rw [h, compl_univ] at this
  exact not_nonempty_empty this

/-- On four individuals of at most three species, a constrained tree displays a quartet tree
exactly when a side within a species, or its complement, meets them in a cherry of it. -/
private theorem displays_iff_withinSides {U : Finset (Finset R)} (hU : IsConstrained m U)
    {Q : Finset R} (hQ : #Q = 4) (h3 : #(Q.image m) < #Q) {q : QuartetTree R} (hq : q.taxa = Q) :
    Displays U q ↔ ∃ C ∈ withinSides m U, C ∩ Q ∈ q.val ∨ Cᶜ ∩ Q ∈ q.val := by
  have hUt := hU.1.isUnrootedTree
  constructor
  · intro hd
    obtain ⟨A, hA, hAq⟩ := hd
    have hAQ : A ∩ Q ∈ q.val := hq ▸ hAq
    have hA2 := q.card_of_mem hAQ
    obtain ⟨s, hs⟩ := exists_two_le_card_lift_inter h3
    by_cases h2 : #(lift m {s} ∩ Q) = 2
    · -- the species `s` is a side, and resolves the four individuals
      have hD : lift m {s} ∈ U := Or.resolve_right (hU.2 s) fun h => by
        rw [h, univ_inter] at h2
        omega
      refine ⟨lift m {s}, mem_filter.2 ⟨hD, s, subset_refl _⟩, Or.inl ?_⟩
      have := hUt.displays_unique (displays_quartetOfCherry hD hQ h2) ⟨A, hA, hAq⟩
        (by rw [quartetOfCherry_taxa, hq])
      rw [← this, quartetOfCherry_val]
      exact mem_insert_self _ _
    · -- three or four of them are of the species `s`
      rcases side_trichotomy hU hA with hsc | ⟨t, ht | ht⟩
      · exact absurd hsc (not_isSpeciesClosed_of_three_le (s := s) hQ (by omega) hA2)
      · exact ⟨A, mem_filter.2 ⟨hA, t, ht⟩, Or.inl hAQ⟩
      · exact ⟨Aᶜ, mem_filter.2 ⟨hUt.compl_mem hA, t, ht⟩, Or.inr (by rwa [compl_compl])⟩
  · rintro ⟨C, hC, h | h⟩
    · exact ⟨C, (mem_filter.1 hC).1, hq ▸ h⟩
    · exact ⟨Cᶜ, hUt.compl_mem (mem_filter.1 hC).1, hq ▸ h⟩

/-- On four individuals of at most three species, constrained trees with the same sides within the
species induce the same topology. -/
private theorem topologyOn_eq_of_withinSides {U U' : Finset (Finset R)} (hU : IsConstrained m U)
    (hU' : IsConstrained m U') (h : withinSides m U = withinSides m U') {Q : Finset R}
    (hQ : #Q = 4) (h3 : #(Q.image m) < #Q) : topologyOn U Q = topologyOn U' Q := by
  unfold topologyOn
  refine filter_congr fun q hq => ?_
  rw [displays_iff_withinSides hU hQ h3 (mem_treesOn.1 hq),
    displays_iff_withinSides hU' hQ h3 (mem_treesOn.1 hq), h]

/-- Constrained trees exist: a maximal refinement of an extended species tree is one. -/
private theorem exists_isConstrained (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) : ∃ U, IsConstrained m U := by
  obtain ⟨U, hU, hUmax⟩ := (univ.filter fun U : Finset (Finset R) =>
      IsUnrootedTree U ∧ extend m T ⊆ U).exists_max_image card
    ⟨extend m T, mem_filter.2 ⟨mem_univ _, isUnrootedTree_extend hm hT, subset_refl _⟩⟩
  obtain ⟨-, hUt, hEU⟩ := mem_filter.1 hU
  refine ⟨U, ?_, fun s => ?_⟩
  · by_contra hb
    obtain ⟨U', hU't, hss⟩ := exists_ssubset_of_not_isBinaryTree hUt hb
    exact absurd (hUmax U' (mem_filter.2 ⟨mem_univ _, hU't, hEU.trans hss.subset⟩))
      (not_le.2 (card_lt_card hss))
  · by_cases hu : lift m {s} = univ
    · exact Or.inr hu
    · have hu' : ({s} : Finset S) ≠ univ := fun h => hu (by rw [h, lift_univ])
      have hS := two_le_card_of_ne_univ (singleton_nonempty s) hu'
      exact Or.inl (hEU (lift_mem_extend hm ((hT.isSplitFamily hS).singleton_mem s)
        (singleton_nonempty s) hu'))

end Sides

omit [Fintype S] in
/-- The quartet score of a species tree is the score of its extended tree. -/
theorem quartetScore_eq_treeScore {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : quartetScore m L 𝒯 T = treeScore L 𝒯 (extend m T) := by
  rfl

/-- Removing the terminal branches of a constrained tree gives a binary species tree. -/
theorem isBinaryTree_collapse (hm : Function.Surjective m) {U : Finset (Finset R)}
    (hU : IsConstrained m U) : IsBinaryTree (collapse m U) := by
  have hUt := hU.1.isUnrootedTree
  by_cases hS : 2 ≤ Fintype.card S
  swap
  · -- one species: the tree with no side, rooted at the single species
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain ⟨H, hH, -, -⟩ := hU.1
    obtain ⟨r, -⟩ := hH.2.2.1 univ hH.1
    have hu : ∀ x : S, ({x} : Finset S) = univ := fun x =>
      eq_univ_of_forall fun y => mem_singleton.2 (Subsingleton.elim y x)
    rw [collapse_eq_empty hUt hS]
    refine ⟨{univ}, ⟨mem_singleton_self _, fun x => mem_singleton.2 (hu x), fun A hA => ?_,
      fun A hA B hB => ?_⟩, by simp [unroot], fun A _ hA2 => absurd (hA2.trans (card_le_univ A)) hS⟩
    · rw [mem_singleton.1 hA]
      exact ⟨m r, mem_univ _⟩
    · rw [mem_singleton.1 hA, mem_singleton.1 hB]
      exact Or.inl (subset_refl _)
  have hR : 2 ≤ Fintype.card R := hS.trans (Fintype.card_le_of_surjective m hm)
  have hUs := hUt.isSplitFamily hR
  -- the images of the species-closed sides form a split family
  have hCT : IsUnrootedTree (collapse m U) := by
    refine (isUnrootedTree_iff hS _).2 ⟨fun B hB => ?_, fun B hB => ?_, fun B hB => ?_,
      fun s => ?_, fun A hA B hB => ?_⟩
    · obtain ⟨C, hC, -, rfl⟩ := mem_collapse.1 hB
      exact (hUs.nonempty C hC).image m
    · obtain ⟨C, hC, hsc, rfl⟩ := mem_collapse.1 hB
      rw [← image_compl_of_isSpeciesClosed hm hsc]
      exact (hUs.compl_nonempty C hC).image m
    · obtain ⟨C, hC, hsc, rfl⟩ := mem_collapse.1 hB
      exact mem_collapse.2 ⟨Cᶜ, hUs.compl_mem C hC, hsc.compl,
        image_compl_of_isSpeciesClosed hm hsc⟩
    · exact mem_collapse.2 ⟨lift m {s}, lift_mem_of_isConstrained hm hU hS s,
        isSpeciesClosed_lift m _, image_lift hm _⟩
    · obtain ⟨C, hC, hsc, rfl⟩ := mem_collapse.1 hA
      obtain ⟨D, hD, hsd, rfl⟩ := mem_collapse.1 hB
      apply compatible_of_lift hm
      rw [(isSpeciesClosed_iff_lift_image m).1 hsc, (isSpeciesClosed_iff_lift_image m).1 hsd]
      exact hUs.compatible C hC D hD
  -- on four species, one individual of each: the side of `U` resolving them is species-closed
  refine isBinaryTree_of_forall_displays hCT fun q hq => ?_
  set g := Function.surjInv hm
  have hg : ∀ s, m (g s) = s := Function.surjInv_eq hm
  have hginj : Function.Injective g := Function.injective_surjInv hm
  have hQ : #(q.image g) = 4 := by rw [card_image_of_injective _ hginj, hq]
  have hinj : Set.InjOn m (q.image g) := by
    intro x hx y hy hxy
    obtain ⟨s, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [hg, hg] at hxy
    rw [hxy]
  obtain ⟨p, hp, A, hA, hAp⟩ := hU.1.exists_displays hQ
  rw [mem_treesOn.1 hp] at hAp
  have h2 := p.card_of_mem hAp
  have hsc := isSpeciesClosed_of_card_inter_eq_two hU hA hQ hinj h2
  have hBq : A.image m ∩ q = (A ∩ q.image g).image m := by
    ext s
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hs⟩
      exact ⟨g (m r), ⟨hsc r _ (hg _).symm hr, m r, hs, rfl⟩, hg _⟩
    · rintro ⟨r, ⟨hr, t, ht, rfl⟩, rfl⟩
      exact ⟨⟨g t, hr, rfl⟩, by rw [hg]; exact ht⟩
  have hinj' : Set.InjOn m ↑(A ∩ q.image g) := hinj.mono (coe_subset.2 inter_subset_right)
  have hB2 : #(A.image m ∩ q) = 2 := by rw [hBq, card_image_of_injOn hinj', h2]
  exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hq inter_subset_right hB2),
    displays_quartetOfCherry (mem_collapse.2 ⟨A, hA, hsc, rfl⟩) hq hB2⟩

/-- **Grafting.** The subtrees within the species of a constrained tree can be grafted onto any
binary species tree: some constrained tree collapses to it and has the same sides within the
species. -/
theorem exists_graft (hm : Function.Surjective m) {U : Finset (Finset R)} (hU : IsConstrained m U)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    ∃ U', IsConstrained m U' ∧ collapse m U' = T ∧ withinSides m U' = withinSides m U := by
  have hUt := hU.1.isUnrootedTree
  have hTt := hT.isUnrootedTree
  by_cases hS : 2 ≤ Fintype.card S
  swap
  · exact ⟨U, hU, by rw [collapse_eq_empty hUt hS, eq_empty_of_not_two_le hTt hS], rfl⟩
  have hR : 2 ≤ Fintype.card R := hS.trans (Fintype.card_le_of_surjective m hm)
  have hUs := hUt.isSplitFamily hR
  have hTs := hTt.isSplitFamily hS
  have hEs := (isUnrootedTree_extend hm hTt).isSplitFamily hR
  have hlift : ∀ s, lift m {s} ∈ U := lift_mem_of_isConstrained hm hU hS
  have hliftE : ∀ s, lift m {s} ∈ extend m T := fun s => lift_mem_extend hm
    (hTs.singleton_mem s) (singleton_nonempty s) fun h =>
      lift_singleton_ne_univ hm hS s (by rw [h, lift_univ])
  -- the sides of `U` within a species, and their complements
  obtain ⟨W, hW⟩ : ∃ W : Finset (Finset R),
      ∀ C, C ∈ W ↔ C ∈ U ∧ ∃ s, C ⊆ lift m {s} ∨ Cᶜ ⊆ lift m {s} :=
    ⟨_, fun _ => mem_filter⟩
  have hWU : ∀ C ∈ W, C ∈ U := fun C hC => ((hW C).1 hC).1
  have hliftW : ∀ s, lift m {s} ∈ W := fun s => (hW _).2 ⟨hlift s, s, Or.inl (subset_refl _)⟩
  -- the sides of the extended tree are species-closed, or pendant sides, which `U` has
  have hEsc : ∀ A ∈ extend m T, IsSpeciesClosed m A ∨ A ∈ U := by
    intro A hA
    obtain ⟨-, ⟨B, -, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
    · exact Or.inl (isSpeciesClosed_lift m B)
    · exact Or.inr (hUs.singleton_mem r)
    · exact Or.inr (hUs.compl_mem _ (hUs.singleton_mem r))
  have hcompat : ∀ A ∈ extend m T, ∀ B ∈ W, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ := by
    intro A hA B hB
    obtain ⟨hBU, s, hs⟩ := (hW B).1 hB
    rcases hEsc A hA with hsc | hAU
    · exact compatible_of_isSpeciesClosed hsc hs
    · exact hUs.compatible A hAU B hBU
  -- the grafted tree: the extended tree of `T` with the sides of `U` within the species
  obtain ⟨U', hU'⟩ : ∃ U' : Finset (Finset R), ∀ C, C ∈ U' ↔ C ∈ extend m T ∨ C ∈ W :=
    ⟨_, fun _ => mem_union⟩
  have hU's : IsSplitFamily U' := by
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_,
      fun r => (hU' _).2 (Or.inl (hEs.singleton_mem r)), fun A hA B hB => ?_⟩
    · rcases (hU' A).1 hA with h | h
      · exact hEs.nonempty A h
      · exact hUs.nonempty A (hWU A h)
    · rcases (hU' A).1 hA with h | h
      · exact hEs.compl_nonempty A h
      · exact hUs.compl_nonempty A (hWU A h)
    · rcases (hU' A).1 hA with h | h
      · exact (hU' _).2 (Or.inl (hEs.compl_mem A h))
      · obtain ⟨hAU, s, hs⟩ := (hW A).1 h
        refine (hU' _).2 (Or.inr ((hW _).2 ⟨hUs.compl_mem A hAU, s, ?_⟩))
        rw [compl_compl]
        exact hs.symm
    · rcases (hU' A).1 hA with h | h <;> rcases (hU' B).1 hB with h' | h'
      · exact hEs.compatible A h B h'
      · exact hcompat A h B h'
      · exact compatible_symm (hcompat B h' A h)
      · exact hUs.compatible A (hWU A h) B (hWU B h')
  have hU't : IsUnrootedTree U' := (isUnrootedTree_iff hR _).2 hU's
  -- it resolves every four individuals
  have hbin : IsBinaryTree U' := by
    refine isBinaryTree_of_forall_displays hU't fun Q hQ => ?_
    suffices h : ∃ C ∈ U', #(C ∩ Q) = 2 by
      obtain ⟨C, hC, h2⟩ := h
      exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hQ inter_subset_right h2),
        displays_quartetOfCherry hC hQ h2⟩
    by_cases h4 : #(Q.image m) = 4
    · -- four species: a side of `T` resolves them
      have hinj : Set.InjOn m Q := card_image_iff.1 (h4.trans hQ.symm)
      obtain ⟨p, hp, D, hD, hDp⟩ := hT.exists_displays h4
      rw [mem_treesOn.1 hp] at hDp
      have h2 := p.card_of_mem hDp
      have himg : (lift m D ∩ Q).image m = D ∩ Q.image m := by
        ext s
        simp only [mem_image, mem_inter, mem_lift]
        constructor
        · rintro ⟨r, ⟨hrD, hrQ⟩, rfl⟩
          exact ⟨hrD, r, hrQ, rfl⟩
        · rintro ⟨hsD, r, hrQ, rfl⟩
          exact ⟨r, ⟨hsD, hrQ⟩, rfl⟩
      have hinj' : Set.InjOn m ↑(lift m D ∩ Q) := hinj.mono (coe_subset.2 inter_subset_right)
      refine ⟨lift m D, (hU' _).2 (Or.inl (lift_mem_extend hm hD (hTs.nonempty D hD)
        fun h => ?_)), ?_⟩
      · exact (hTs.compl_nonempty D hD).ne_empty (by rw [h, compl_univ])
      · rw [← card_image_of_injOn hinj', himg, h2]
    · obtain ⟨s, hs⟩ := exists_two_le_card_lift_inter (m := m) (Q := Q)
        (by have := card_image_le (s := Q) (f := m); omega)
      by_cases h2 : #(lift m {s} ∩ Q) = 2
      · -- two individuals of the species `s`
        exact ⟨lift m {s}, (hU' _).2 (Or.inr (hliftW s)), h2⟩
      · -- three or four individuals of the species `s`: the side of `U` resolving them
        obtain ⟨p, hp, A, hA, hAp⟩ := hU.1.exists_displays hQ
        rw [mem_treesOn.1 hp] at hAp
        have hA2 := p.card_of_mem hAp
        rcases side_trichotomy hU hA with hsc | hw
        · exact absurd hsc (not_isSpeciesClosed_of_three_le (s := s) hQ (by omega) hA2)
        · exact ⟨A, (hU' _).2 (Or.inr ((hW A).2 ⟨hA, hw⟩)), hA2⟩
  -- its species-closed sides are those of the extended tree
  have hcol : collapse m U' = T := by
    have hWsc : ∀ C ∈ W, IsSpeciesClosed m C → C ∈ extend m T := by
      intro C hC hsc
      obtain ⟨hCU, s, hs | hs⟩ := (hW C).1 hC
      · rw [eq_lift_of_subset hsc (hUs.nonempty C hCU) hs]
        exact hliftE s
      · have hCc := eq_lift_of_subset hsc.compl (hUs.compl_nonempty C hCU) hs
        rw [← compl_compl C, hCc]
        exact hEs.compl_mem _ (hliftE s)
    have : U'.filter (IsSpeciesClosed m) = (extend m T).filter (IsSpeciesClosed m) := by
      ext C
      simp only [mem_filter, hU']
      constructor
      · rintro ⟨h | h, hsc⟩
        · exact ⟨h, hsc⟩
        · exact ⟨hWsc C h hsc, hsc⟩
      · rintro ⟨h, hsc⟩
        exact ⟨Or.inl h, hsc⟩
    unfold collapse
    rw [this]
    exact collapse_extend hm hTt
  -- its sides within the species are those of `U`
  have hwithin : withinSides m U' = withinSides m U := by
    ext C
    simp only [withinSides, mem_filter]
    constructor
    · rintro ⟨hC, s, hs⟩
      refine ⟨?_, s, hs⟩
      rcases (hU' C).1 hC with h | h
      · rcases hEsc C h with hsc | hCU
        · rw [eq_lift_of_subset hsc (hEs.nonempty C h) hs]
          exact hlift s
        · exact hCU
      · exact hWU C h
    · rintro ⟨hC, s, hs⟩
      exact ⟨(hU' C).2 (Or.inr ((hW C).2 ⟨hC, s, Or.inl hs⟩)), s, hs⟩
  exact ⟨U', ⟨hbin, fun s => Or.inl ((hU' _).2 (Or.inr (hliftW s)))⟩, hcol, hwithin⟩

/-- **The score of a constrained tree.** The score of a constrained tree minus the quartet score of
its species tree depends only on its sides within the species. -/
theorem treeScore_sub_quartetScore (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) {U U' : Finset (Finset R)}
    (hU : IsConstrained m U) (hU' : IsConstrained m U') (h : withinSides m U = withinSides m U') :
    (treeScore L 𝒯 U : ℤ) - quartetScore m L 𝒯 (collapse m U) =
      (treeScore L 𝒯 U' : ℤ) - quartetScore m L 𝒯 (collapse m U') := by
  have hT := (isBinaryTree_collapse m hm hU).isUnrootedTree
  have hT' := (isBinaryTree_collapse m hm hU').isUnrootedTree
  -- on each set of four individuals, the two differences agree
  have key : ∀ i, ∀ Q ∈ (L i).powersetCard 4,
      ((if topologyOn U Q = topologyOn (𝒯 i) Q then 1 else 0 : ℤ) -
        if topologyOn (extend m (collapse m U)) Q = topologyOn (𝒯 i) Q then 1 else 0) =
      ((if topologyOn U' Q = topologyOn (𝒯 i) Q then 1 else 0 : ℤ) -
        if topologyOn (extend m (collapse m U')) Q = topologyOn (𝒯 i) Q then 1 else 0) := by
    intro i Q hQ
    have hQ4 := (mem_powersetCard.1 hQ).2
    by_cases h4 : #(Q.image m) = 4
    · -- four species: each tree agrees with the extended tree of its species tree
      rw [← topologyOn_eq_extend_collapse hU hQ4 h4, ← topologyOn_eq_extend_collapse hU' hQ4 h4]
      simp
    · -- at most three species: the topologies depend only on the sides within the species
      have h3 : #(Q.image m) < #Q := by
        have := card_image_le (s := Q) (f := m)
        omega
      rw [topologyOn_eq_of_withinSides hU hU' h hQ4 h3,
        topologyOn_extend_eq_of_card_image_le m hQ4 (by omega) hT hT']
  unfold quartetScore treeScore
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (key i)

/-- **The species-level problem is the constrained individual-level problem** (`sec1:monophyly`,
Section 1). A binary species tree has the largest quartet score exactly when it is the species tree
of a constrained tree on the individuals of largest score among the constrained trees. -/
theorem isMax_quartetScore_iff (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    (∀ T', IsBinaryTree T' → quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T) ↔
      ∃ U, IsConstrained m U ∧ collapse m U = T ∧
        ∀ U', IsConstrained m U' → treeScore L 𝒯 U' ≤ treeScore L 𝒯 U := by
  constructor
  · -- graft a best constrained tree onto `T`
    intro hmax
    obtain ⟨U₀, hU₀⟩ := exists_isConstrained hm hT.isUnrootedTree
    obtain ⟨U, hU, hUmax⟩ := (univ.filter (IsConstrained m)).exists_max_image (treeScore L 𝒯)
      ⟨U₀, mem_filter.2 ⟨mem_univ _, hU₀⟩⟩
    replace hU := (mem_filter.1 hU).2
    obtain ⟨U', hU', hcol, hW⟩ := exists_graft m hm hU hT
    refine ⟨U', hU', hcol, fun V hV => ?_⟩
    have h1 := hUmax V (mem_filter.2 ⟨mem_univ _, hV⟩)
    have h2 := treeScore_sub_quartetScore m hm L 𝒯 hU' hU hW
    have h3 := hmax _ (isBinaryTree_collapse m hm hU)
    rw [hcol] at h2
    omega
  · -- graft the best constrained tree onto any binary species tree
    rintro ⟨U, hU, rfl, hUmax⟩ T' hT'
    obtain ⟨U', hU', hcol, hW⟩ := exists_graft m hm hU hT'
    have h1 := hUmax U' hU'
    have h2 := treeScore_sub_quartetScore m hm L 𝒯 hU' hU hW
    rw [hcol] at h2
    omega

end AstralMulti
