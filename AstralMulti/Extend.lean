module

public import AstralMulti.Model
import Phylogenetics.Coalescent.BinaryForest
import Astral.Approach.Relabel

/-!
# The extended species tree: basic facts

Lemmas on `lift`, `IsSpeciesClosed`, `extend` and `collapse` (Section 2.2), used throughout.

## API

* `mem_lift`, `lift_univ`, `lift_empty`, `lift_compl`, `lift_inter`, `lift_union`, `lift_sdiff`,
  `lift_mono`; with `m` surjective: `lift_subset_lift_iff`, `lift_injective`, `lift_nonempty_iff`,
  `lift_eq_univ_iff`, `image_lift`.
* `isSpeciesClosed_lift`, `isSpeciesClosed_iff_lift_image`, `IsSpeciesClosed.compl`,
  `IsSpeciesClosed.inter`, `IsSpeciesClosed.union`, `IsSpeciesClosed.sdiff`,
  `IsSpeciesClosed.lift_singleton_subset_or_disjoint` (a species-closed set contains all or none of
  `m⁻¹(s)`).
* `mem_extend`, `lift_mem_extend`, `singleton_mem_extend`, `compl_singleton_mem_extend`;
  `extend_unroot` (the unrooted tree of the rooted extension, `Phylogenetics.extendClusters`),
  `isUnrootedTree_extend`, `collapse_extend`.
* `speciesQuartet m q`, the image of a quartet tree of individuals of four species
  (`isQuartetTree_speciesQuartet`, `taxa_speciesQuartet`), and `displays_extend_iff`: the extended
  tree displays `q` exactly when the species tree displays its image. The image map is injective on
  the quartet trees on four individuals of four species (`speciesQuartet_injOn`) and onto the
  quartet trees on their species (`exists_speciesQuartet_eq`).
* `exists_isBinaryTree_displays`: every quartet tree on four species is displayed by some binary
  species tree.
* `IsTreeOn.displays_unique`: a gene tree displays at most one quartet tree on four of its leaves;
  `isTreeOn_univ_iff`: a gene tree on all the individuals is an unrooted tree.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The image of a quartet tree of individuals under the map to the species: a quartet tree on four
species when the four individuals are of four species. -/
def speciesQuartet (m : R → S) (q : QuartetTree R) : Finset (Finset S) := q.val.image (Finset.image m)

variable (m : R → S)

/-! ### Lifting sets of species -/

omit [Fintype S] [DecidableEq R] in
@[simp] theorem mem_lift {A : Finset S} {r : R} : r ∈ lift m A ↔ m r ∈ A := by
  simp [lift]

omit [DecidableEq R] in
@[simp] theorem lift_univ : lift m (univ : Finset S) = univ := by
  ext r; simp

omit [Fintype S] [DecidableEq R] in
@[simp] theorem lift_empty : lift m (∅ : Finset S) = ∅ := by
  ext r; simp

theorem lift_compl (A : Finset S) : lift m Aᶜ = (lift m A)ᶜ := by
  ext r; simp

omit [Fintype S] in
theorem lift_inter (A B : Finset S) : lift m (A ∩ B) = lift m A ∩ lift m B := by
  ext r; simp

omit [Fintype S] in
theorem lift_union (A B : Finset S) : lift m (A ∪ B) = lift m A ∪ lift m B := by
  ext r; simp

omit [Fintype S] in
theorem lift_sdiff (A B : Finset S) : lift m (A \ B) = lift m A \ lift m B := by
  ext r; simp

omit [Fintype S] [DecidableEq R] in
theorem lift_mono {A B : Finset S} (h : A ⊆ B) : lift m A ⊆ lift m B := fun r hr => by
  rw [mem_lift] at hr ⊢; exact h hr

variable {m}

omit [Fintype S] [DecidableEq R] in
theorem lift_subset_lift_iff (hm : Function.Surjective m) {A B : Finset S} :
    lift m A ⊆ lift m B ↔ A ⊆ B := by
  refine ⟨fun h s hs => ?_, lift_mono m⟩
  obtain ⟨r, rfl⟩ := hm s
  exact (mem_lift m).1 (h ((mem_lift m).2 hs))

omit [Fintype S] [DecidableEq R] in
theorem lift_injective (hm : Function.Surjective m) : Function.Injective (lift m) := by
  intro A B h
  exact subset_antisymm ((lift_subset_lift_iff hm).1 h.le) ((lift_subset_lift_iff hm).1 h.ge)

omit [Fintype S] [DecidableEq R] in
theorem lift_nonempty_iff (hm : Function.Surjective m) {A : Finset S} :
    (lift m A).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨m r, (mem_lift m).1 hr⟩
  · rintro ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := hm s
    exact ⟨r, (mem_lift m).2 hs⟩

omit [DecidableEq R] in
theorem lift_eq_univ_iff (hm : Function.Surjective m) {A : Finset S} :
    lift m A = univ ↔ A = univ := by
  constructor
  · intro h
    exact lift_injective hm (h.trans (lift_univ m).symm)
  · rintro rfl
    exact lift_univ m

omit [Fintype S] [DecidableEq R] in
theorem image_lift (hm : Function.Surjective m) (A : Finset S) : (lift m A).image m = A := by
  ext s
  rw [mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (mem_lift m).1 hr
  · intro hs
    obtain ⟨r, rfl⟩ := hm s
    exact ⟨r, (mem_lift m).2 hs, rfl⟩

/-! ### Species-closed sets -/

variable (m)

omit [Fintype S] [DecidableEq R] in
theorem isSpeciesClosed_lift (A : Finset S) : IsSpeciesClosed m (lift m A) := by
  intro r r' h hr
  rw [mem_lift] at hr ⊢
  rwa [← h]

omit [Fintype S] [DecidableEq R] in
theorem isSpeciesClosed_iff_lift_image {A : Finset R} :
    IsSpeciesClosed m A ↔ lift m (A.image m) = A := by
  constructor
  · intro h
    ext r
    rw [mem_lift, mem_image]
    exact ⟨fun ⟨r', hr', he⟩ => h r' r he hr', fun hr => ⟨r, hr, rfl⟩⟩
  · intro h
    rw [← h]
    exact isSpeciesClosed_lift m _

variable {m}

omit [Fintype S] [DecidableEq S] in
theorem IsSpeciesClosed.compl {A : Finset R} (h : IsSpeciesClosed m A) : IsSpeciesClosed m Aᶜ := by
  intro r r' he hr
  exact mem_compl.2 fun hr' => mem_compl.1 hr (h r' r he.symm hr')

omit [Fintype S] [DecidableEq S] [Fintype R] in
theorem IsSpeciesClosed.inter {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A ∩ B) := by
  intro r r' he hr
  exact mem_inter.2 ⟨hA r r' he (mem_inter.1 hr).1, hB r r' he (mem_inter.1 hr).2⟩

omit [Fintype S] [DecidableEq S] [Fintype R] in
theorem IsSpeciesClosed.union {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A ∪ B) := by
  intro r r' he hr
  rcases mem_union.1 hr with hr | hr
  · exact mem_union_left _ (hA r r' he hr)
  · exact mem_union_right _ (hB r r' he hr)

omit [Fintype S] [DecidableEq S] [Fintype R] in
theorem IsSpeciesClosed.sdiff {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A \ B) := by
  intro r r' he hr
  exact mem_sdiff.2 ⟨hA r r' he (mem_sdiff.1 hr).1, fun h' => (mem_sdiff.1 hr).2 (hB r' r he.symm h')⟩

omit [Fintype S] [DecidableEq R] in
/-- A species-closed set contains all or none of the individuals of a species. -/
theorem IsSpeciesClosed.lift_singleton_subset_or_disjoint {A : Finset R} (h : IsSpeciesClosed m A)
    (s : S) : lift m {s} ⊆ A ∨ Disjoint (lift m {s}) A := by
  by_cases hs : ∃ r ∈ A, m r = s
  · obtain ⟨r, hr, rfl⟩ := hs
    refine Or.inl fun r' hr' => ?_
    rw [mem_lift, mem_singleton] at hr'
    exact h r r' hr'.symm hr
  · refine Or.inr (disjoint_left.2 fun r hr hrA => hs ⟨r, hrA, ?_⟩)
    rw [mem_lift, mem_singleton] at hr
    exact hr

/-! ### The extended tree -/

variable (m)

omit [Fintype S] in
theorem mem_extend {T : Finset (Finset S)} {A : Finset R} :
    A ∈ extend m T ↔ (A.Nonempty ∧ A ≠ univ) ∧
      ((∃ B ∈ T, lift m B = A) ∨ ∃ r, A = {r} ∨ A = {r}ᶜ) := by
  unfold extend
  rw [mem_filter, and_comm]
  refine and_congr_right fun _ => ?_
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ((⟨B, hB, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · exact Or.inl ⟨B, hB, rfl⟩
    · exact Or.inr ⟨r, Or.inl rfl⟩
    · exact Or.inr ⟨r, Or.inr rfl⟩
  · rintro (⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩)
    · exact Or.inl (Or.inl ⟨B, hB, rfl⟩)
    · exact Or.inl (Or.inr ⟨r, rfl⟩)
    · exact Or.inr ⟨r, rfl⟩

variable {m}

theorem lift_mem_extend (hm : Function.Surjective m) {T : Finset (Finset S)} {B : Finset S}
    (hB : B ∈ T) (hne : B.Nonempty) (hu : B ≠ univ) : lift m B ∈ extend m T := by
  exact (mem_extend m).2 ⟨⟨(lift_nonempty_iff hm).2 hne, fun h => hu ((lift_eq_univ_iff hm).1 h)⟩,
    Or.inl ⟨B, hB, rfl⟩⟩

omit [Fintype S] in
theorem singleton_mem_extend {T : Finset (Finset S)} (hR : 2 ≤ Fintype.card R) (r : R) :
    {r} ∈ extend m T := by
  refine (mem_extend m).2 ⟨⟨singleton_nonempty r, fun h => ?_⟩, Or.inr ⟨r, Or.inl rfl⟩⟩
  have := congrArg card h
  rw [card_singleton, card_univ] at this
  omega

omit [Fintype S] in
theorem compl_singleton_mem_extend {T : Finset (Finset S)} (hR : 2 ≤ Fintype.card R) (r : R) :
    ({r} : Finset R)ᶜ ∈ extend m T := by
  refine (mem_extend m).2 ⟨⟨?_, fun h => ?_⟩, Or.inr ⟨r, Or.inr rfl⟩⟩
  · rw [← card_pos, card_compl, card_singleton]
    omega
  · have := mem_univ r
    rw [← h, mem_compl] at this
    exact this (mem_singleton_self r)

omit [Fintype S] in
/-- The clusters of the rooted extension are the lifts of the clusters and the singletons. -/
private theorem mem_extendClusters_iff {H : Finset (Finset S)} {C : Finset R} :
    C ∈ extendClusters H m ↔ (∃ A ∈ H, lift m A = C) ∨ ∃ r, {r} = C := by
  unfold extendClusters
  simp only [mem_union, mem_image, mem_univ, true_and]
  rfl

/-- The extended tree of an unrooted species tree is the unrooted tree of the rooted extension of
any of its rootings. -/
theorem extend_unroot (hm : Function.Surjective m) {H : Finset (Finset S)} (hH : IsHierarchy H) :
    extend m (unroot H) = unroot (extendClusters H m) := by
  have hne : ∀ C ∈ extendClusters H m, C.Nonempty := by
    intro C hC
    rcases mem_extendClusters_iff.1 hC with ⟨A, hA, rfl⟩ | ⟨r, rfl⟩
    · exact (lift_nonempty_iff hm).2 (hH.2.2.1 A hA)
    · exact singleton_nonempty r
  ext C
  rw [mem_extend, mem_unroot]
  constructor
  · rintro ⟨⟨hCne, hCu⟩, ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩⟩
    · rcases mem_unroot.1 hB with ⟨hBH, -⟩ | ⟨hBH, -⟩
      · exact Or.inl ⟨mem_extendClusters_iff.2 (Or.inl ⟨B, hBH, rfl⟩), hCu⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← lift_compl]
          exact mem_extendClusters_iff.2 (Or.inl ⟨_, hBH, rfl⟩)
        · rw [Ne, compl_eq_univ_iff]
          exact hCne.ne_empty
    · exact Or.inl ⟨mem_extendClusters_iff.2 (Or.inr ⟨r, rfl⟩), hCu⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [compl_compl]
        exact mem_extendClusters_iff.2 (Or.inr ⟨r, rfl⟩)
      · rw [Ne, compl_eq_univ_iff]
        exact hCne.ne_empty
  · rintro (⟨hC, hCu⟩ | ⟨hC, hCu⟩)
    · refine ⟨⟨hne C hC, hCu⟩, ?_⟩
      rcases mem_extendClusters_iff.1 hC with ⟨A, hA, rfl⟩ | ⟨r, rfl⟩
      · refine Or.inl ⟨A, mem_unroot.2 (Or.inl ⟨hA, ?_⟩), rfl⟩
        rintro rfl
        exact hCu (lift_univ m)
      · exact Or.inr ⟨r, Or.inl rfl⟩
    · refine ⟨⟨ne_empty_iff_nonempty.1 fun h => hCu (by rw [h, compl_empty]),
        fun h => (hne _ hC).ne_empty (by rw [h, compl_univ])⟩, ?_⟩
      rcases mem_extendClusters_iff.1 hC with ⟨A, hA, hAC⟩ | ⟨r, hr⟩
      · refine Or.inl ⟨Aᶜ, mem_unroot.2 (Or.inr ⟨by rwa [compl_compl], ?_⟩), ?_⟩
        · rw [compl_compl]
          rintro rfl
          exact hCu (by rw [← hAC, lift_univ])
        · rw [lift_compl, hAC, compl_compl]
      · exact Or.inr ⟨r, Or.inr (by rw [hr, compl_compl])⟩

/-- The extended tree of an unrooted species tree is an unrooted tree on the individuals. -/
theorem isUnrootedTree_extend (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) : IsUnrootedTree (extend m T) := by
  obtain ⟨H, hH, rfl⟩ := hT
  let σ : SpeciesTree S :=
    ⟨H, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2, fun _ => 1, fun _ _ _ => one_pos⟩
  exact ⟨extendClusters H m, (σ.extend m hm).isHierarchy, (extend_unroot hm hH).symm⟩

/-- Removing the terminal branches of the extended tree gives back the species tree. -/
theorem collapse_extend (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) : collapse m (extend m T) = T := by
  ext B
  unfold collapse
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨C, ⟨hC, hcl⟩, rfl⟩
    obtain ⟨⟨hCne, hCu⟩, hC'⟩ := (mem_extend m).1 hC
    have hCB : lift m (C.image m) = C := (isSpeciesClosed_iff_lift_image m).1 hcl
    -- the image of `C` is a nonempty proper set of species, so there are at least two species
    have hS : 2 ≤ Fintype.card S := by
      obtain ⟨s, hs⟩ := hCne.image m
      obtain ⟨t, ht⟩ : ∃ t, t ∉ C.image m := by
        by_contra! h
        exact hCu (by rw [← hCB, eq_univ_of_forall h, lift_univ])
      have : 1 < Fintype.card S := Fintype.one_lt_card_iff.2 ⟨s, t, fun e => ht (e ▸ hs)⟩
      omega
    have hTs := hT.isSplitFamily hS
    rcases hC' with ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩
    · rwa [image_lift hm]
    · rw [image_singleton]
      exact hTs.singleton_mem (m r)
    · have h1 : lift m (({r} : Finset R)ᶜ.image m)ᶜ = {r} := by
        rw [lift_compl, hCB, compl_compl]
      have h2 : (({r} : Finset R)ᶜ.image m)ᶜ = {m r} := by
        rw [← image_lift hm (({r} : Finset R)ᶜ.image m)ᶜ, h1, image_singleton]
      rw [← compl_compl (({r} : Finset R)ᶜ.image m), h2]
      exact hTs.compl_mem _ (hTs.singleton_mem (m r))
  · intro hB
    refine ⟨lift m B, ⟨lift_mem_extend hm hB (hT.nonempty_of_mem hB) fun h => ?_,
      isSpeciesClosed_lift m B⟩, image_lift hm B⟩
    have := hT.nonempty_of_mem (hT.compl_mem hB)
    rw [h, compl_univ] at this
    exact not_nonempty_empty this

/-! ### Quartets of four species -/

omit [Fintype S] [Fintype R] in
/-- The image of a quartet tree of individuals of four species is a quartet tree on the species. -/
theorem isQuartetTree_speciesQuartet {q : QuartetTree R} (h : #(q.taxa.image m) = 4) :
    IsQuartetTree (speciesQuartet m q) := by
  have hinj : Set.InjOn m q.taxa := card_image_iff.1 (h.trans q.card_taxa.symm)
  obtain ⟨B, C, hq, hB, hC, hBC, ht⟩ := q.exists_eq_pair
  have hBq : B ⊆ q.taxa := ht ▸ subset_union_left
  have hCq : C ⊆ q.taxa := ht ▸ subset_union_right
  have hB' : #(B.image m) = 2 := by rw [card_image_of_injOn (hinj.mono hBq), hB]
  have hC' : #(C.image m) = 2 := by rw [card_image_of_injOn (hinj.mono hCq), hC]
  have hd : Disjoint (B.image m) (C.image m) := by
    refine disjoint_left.2 fun s hsB hsC => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hsB
    obtain ⟨c, hc, hcb⟩ := mem_image.1 hsC
    rw [hinj (hCq hc) (hBq hb) hcb] at hc
    exact disjoint_left.1 hBC hb hc
  have hne : B.image m ≠ C.image m := by
    intro he
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < #(B.image m) by omega)
    exact disjoint_left.1 hd hs (he ▸ hs)
  unfold speciesQuartet
  rw [hq, image_insert, image_singleton]
  refine ⟨card_pair hne, fun D hD => ?_, fun D hD E hE hDE => ?_⟩
  · rcases mem_insert.1 hD with rfl | hD
    · exact hB'
    · rw [mem_singleton.1 hD]
      exact hC'
  · rcases mem_insert.1 hD with rfl | hD <;> rcases mem_insert.1 hE with rfl | hE
    · exact absurd rfl hDE
    · rw [mem_singleton.1 hE]
      exact hd
    · rw [mem_singleton.1 hD]
      exact hd.symm
    · exact absurd ((mem_singleton.1 hD).trans (mem_singleton.1 hE).symm) hDE

omit [Fintype S] [Fintype R] in
/-- The taxa of the image are the species of the taxa. -/
theorem taxa_speciesQuartet {q : QuartetTree R} (h : #(q.taxa.image m) = 4) :
    QuartetTree.taxa ⟨speciesQuartet m q, isQuartetTree_speciesQuartet h⟩ = q.taxa.image m := by
  ext s
  simp only [QuartetTree.taxa, speciesQuartet, mem_sup, id, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hs⟩
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    exact ⟨r, ⟨B, hB, hr⟩, rfl⟩
  · rintro ⟨r, ⟨B, hB, hr⟩, rfl⟩
    exact ⟨_, ⟨B, hB, rfl⟩, mem_image_of_mem m hr⟩

omit [Fintype S] in
/-- **On four species, the extended tree displays what the species tree displays.** -/
theorem displays_extend_iff {T : Finset (Finset S)} {q : QuartetTree R}
    (h : #(q.taxa.image m) = 4) :
    Displays (extend m T) q ↔ Displays T ⟨speciesQuartet m q, isQuartetTree_speciesQuartet h⟩ := by
  have hinj : Set.InjOn m q.taxa := card_image_iff.1 (h.trans q.card_taxa.symm)
  have hq4 := q.card_taxa
  unfold Displays
  rw [taxa_speciesQuartet h]
  change (∃ A ∈ extend m T, A ∩ q.taxa ∈ q.val) ↔
    ∃ B ∈ T, B ∩ q.taxa.image m ∈ speciesQuartet m q
  constructor
  · rintro ⟨A, hA, hAq⟩
    have hc := q.card_of_mem hAq
    obtain ⟨-, ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
    · refine ⟨B, hB, ?_⟩
      have key : (lift m B ∩ q.taxa).image m = B ∩ q.taxa.image m := by
        ext s
        simp only [mem_image, mem_inter, mem_lift]
        constructor
        · rintro ⟨r, ⟨hrB, hrq⟩, rfl⟩
          exact ⟨hrB, r, hrq, rfl⟩
        · rintro ⟨hsB, r, hrq, rfl⟩
          exact ⟨r, ⟨hsB, hrq⟩, rfl⟩
      rw [← key]
      exact mem_image_of_mem _ hAq
    · have : #({r} ∩ q.taxa) ≤ 1 := (card_le_card inter_subset_left).trans (card_singleton r).le
      omega
    · have hsub : q.taxa.erase r ⊆ {r}ᶜ ∩ q.taxa := fun x hx => by
        rw [mem_erase] at hx
        exact mem_inter.2 ⟨mem_compl.2 fun h' => hx.1 (mem_singleton.1 h'), hx.2⟩
      have := (pred_card_le_card_erase (s := q.taxa) (a := r)).trans (card_le_card hsub)
      omega
  · rintro ⟨B, hB, hBq⟩
    obtain ⟨D, hD, hDB⟩ := mem_image.1 hBq
    have hDq : D ⊆ q.taxa := q.subset_taxa hD
    have hLD : lift m B ∩ q.taxa = D := by
      ext r
      rw [mem_inter, mem_lift]
      constructor
      · rintro ⟨hrB, hrq⟩
        have : m r ∈ D.image m := hDB ▸ mem_inter.2 ⟨hrB, mem_image_of_mem m hrq⟩
        obtain ⟨r', hr', he⟩ := mem_image.1 this
        rwa [← hinj (hDq hr') hrq he]
      · intro hr
        have : m r ∈ B ∩ q.taxa.image m := hDB ▸ mem_image_of_mem m hr
        exact ⟨(mem_inter.1 this).1, hDq hr⟩
    have hDc := q.card_of_mem hD
    refine ⟨lift m B, (mem_extend m).2 ⟨⟨?_, fun hu => ?_⟩, Or.inl ⟨B, hB, rfl⟩⟩, by rw [hLD]; exact hD⟩
    · obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #D by omega)
      exact ⟨r, (mem_inter.1 (hLD ▸ hr)).1⟩
    · rw [hu, univ_inter] at hLD
      rw [hLD] at hq4
      omega

omit [Fintype S] [Fintype R] in
/-- The image map is a bijection from the quartet trees on four individuals of four species onto
the quartet trees on their species. -/
theorem speciesQuartet_injOn {q q' : QuartetTree R} (h : #(q.taxa.image m) = 4)
    (htaxa : q.taxa = q'.taxa) (heq : speciesQuartet m q = speciesQuartet m q') : q = q' := by
  have hinj : Set.InjOn m q.taxa := card_image_iff.1 (h.trans q.card_taxa.symm)
  obtain ⟨B, C, hq, -, -, -, -⟩ := q.exists_eq_pair
  have hB : B ∈ q.val := by
    rw [hq]
    exact mem_insert_self _ _
  have : B.image m ∈ speciesQuartet m q' := heq ▸ mem_image_of_mem _ hB
  obtain ⟨B', hB', he⟩ := mem_image.1 this
  have hBB' : B' = B := by
    apply coe_injective
    rw [← hinj.image_eq_image_iff (htaxa ▸ coe_subset.2 (q'.subset_taxa hB'))
      (coe_subset.2 (q.subset_taxa hB)), ← coe_image, ← coe_image, he]
  exact QuartetTree.eq_of_taxa_eq_of_mem htaxa hB (hBB' ▸ hB')

omit [Fintype S] in
/-- Every quartet tree on the species of four individuals of four species is the image of a quartet
tree on those individuals. -/
theorem exists_speciesQuartet_eq {Q : Finset R} (hQ : #Q = 4) (h : #(Q.image m) = 4)
    (p : QuartetTree S) (hp : p.taxa = Q.image m) :
    ∃ q ∈ treesOn Q, speciesQuartet m q = p.val := by
  have hinj : Set.InjOn m Q := card_image_iff.1 (h.trans hQ.symm)
  obtain ⟨B, C, hpBC, hB, -, -, -⟩ := p.exists_eq_pair
  have hBp : B ∈ p.val := by
    rw [hpBC]
    exact mem_insert_self _ _
  set D := Q.filter fun r => m r ∈ B with hD
  have hDQ : D ⊆ Q := filter_subset _ _
  have hDB : D.image m = B := by
    ext s
    rw [mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (mem_filter.1 hr).2
    · intro hs
      obtain ⟨r, hr, rfl⟩ := mem_image.1 (hp ▸ p.subset_taxa hBp hs)
      exact ⟨r, mem_filter.2 ⟨hr, hs⟩, rfl⟩
  have hD2 : #D = 2 := by rw [← card_image_of_injOn (hinj.mono hDQ), hDB, hB]
  refine ⟨quartetOfCherry Q D hQ hDQ hD2, mem_treesOn.2 (quartetOfCherry_taxa _ _ _ _ _), ?_⟩
  rw [speciesQuartet, quartetOfCherry_val, image_insert, image_singleton, hDB,
    p.eq_pair_of_mem hBp, image_sdiff_of_injOn hinj hDQ, hDB, hp]

/-! ### Binary species trees -/

/-- Every quartet tree on four species is displayed by a binary species tree. -/
theorem exists_isBinaryTree_displays (p : QuartetTree S) : ∃ T, IsBinaryTree T ∧ Displays T p := by
  obtain ⟨B, C, hp, hB, hC, hBC, ht⟩ := p.exists_eq_pair
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hB
  have : Nonempty S := ⟨a⟩
  -- the forest of singletons with `a` and `b` merged, completed to a binary rooted tree
  have hF : IsGoodForest (univ.image fun l => ({l} : Finset S)) := isGoodForest_singletons univ
  have hroot : ∀ x, ({x} : Finset S) ∈ roots (univ.image fun l => ({l} : Finset S)) := fun x => by
    rw [roots_image_singleton]
    exact mem_image_of_mem _ (mem_univ x)
  have hF' := hF.merge (hroot a) (hroot b) fun h => hab (singleton_injective h)
  obtain ⟨G, hFG, hG, hlin, hone⟩ := exists_binary_completion hF' (insert_nonempty _ _)
    (by rw [lineages_insert, lineages_image_singleton, union_eq_right.2 (subset_univ _)])
  have hGH : IsBinaryHierarchy G := isGoodForest_iff_binaryHierarchy.2 ⟨hG, hlin, hone⟩
  have habG : ({a, b} : Finset S) ∈ G := by
    rw [insert_eq]
    exact hFG (mem_insert_self _ _)
  refine ⟨unroot G, isBinaryTree_iff.2 ⟨G, hGH, rfl⟩, {a, b}, mem_unroot.2 (Or.inl ⟨habG, ?_⟩), ?_⟩
  · intro hu
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < #C by omega)
    exact disjoint_left.1 hBC (hu ▸ mem_univ c) hc
  · rw [ht, inter_eq_left.2 subset_union_left, hp]
    exact mem_insert_self _ _

/-! ### Gene trees -/

omit [Fintype R] in
/-- A gene tree displays at most one quartet tree on four of its leaves. -/
theorem IsTreeOn.displays_unique {L : Finset R} {t : Finset (Finset R)} (ht : IsTreeOn L t)
    {q q' : QuartetTree R} (hqL : q.taxa ⊆ L) (hq : Displays t q) (hq' : Displays t q')
    (h : q.taxa = q'.taxa) : q = q' := by
  obtain ⟨A, hA, hAs⟩ := hq
  obtain ⟨A', hA', hAs'⟩ := hq'
  rw [← h] at hAs'
  have hc := q.card_of_mem hAs
  have hc' := q'.card_of_mem hAs'
  have hq4 := q.card_taxa
  -- two sides of a tree on `L` are compatible within `L`
  have hcomp : A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A' ∨ L ⊆ A ∪ A' := by
    have hAL := ht.1 A hA
    have hAL' := ht.1 A' hA'
    rcases ht.2.compatible (mem_image_of_mem (fun A => A.subtype (· ∈ L)) hA)
        (mem_image_of_mem (fun A => A.subtype (· ∈ L)) hA') with h1 | h1 | h1 | h1
    · refine Or.inl fun x hx => ?_
      have : (⟨x, hAL hx⟩ : L) ∈ A.subtype (· ∈ L) := mem_subtype.2 hx
      exact mem_subtype.1 (h1 this)
    · refine Or.inr (Or.inl fun x hx => ?_)
      have : (⟨x, hAL' hx⟩ : L) ∈ A'.subtype (· ∈ L) := mem_subtype.2 hx
      exact mem_subtype.1 (h1 this)
    · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' => ?_)))
      exact disjoint_left.1 h1 (mem_subtype.2 hx : (⟨x, hAL hx⟩ : L) ∈ A.subtype (· ∈ L))
        (mem_subtype.2 hx')
    · refine Or.inr (Or.inr (Or.inr fun x hx => ?_))
      have : (⟨x, hx⟩ : L) ∈ A.subtype (· ∈ L) ∪ A'.subtype (· ∈ L) := h1 ▸ mem_univ _
      rcases mem_union.1 this with h2 | h2
      · exact mem_union_left _ (mem_subtype.1 h2)
      · exact mem_union_right _ (mem_subtype.1 h2)
  rcases hcomp with hsub | hsub | hdis | hun
  · have : A ∩ q.taxa = A' ∩ q.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h hAs (this ▸ hAs')
  · have : A' ∩ q.taxa = A ∩ q.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h (this ▸ hAs) hAs'
  · have hsd := q.sdiff_mem hAs
    have : A' ∩ q.taxa = q.taxa \ (A ∩ q.taxa) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_inter.1 hx
        exact mem_sdiff.2 ⟨h2, fun h3 => disjoint_left.1 hdis (mem_inter.1 h3).1 h1⟩
      · rw [card_sdiff_of_subset inter_subset_right]
        omega
    exact QuartetTree.eq_of_taxa_eq_of_mem h (this ▸ hsd) hAs'
  · have hsd := q'.sdiff_mem hAs'
    have : q'.taxa \ (A' ∩ q.taxa) = A ∩ q.taxa := by
      rw [← h]
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
        rcases mem_union.1 (hun (hqL h1)) with h3 | h3
        · exact mem_inter.2 ⟨h3, h1⟩
        · exact absurd (mem_inter.2 ⟨h3, h1⟩) h2
      · rw [card_sdiff_of_subset inter_subset_right]
        omega
    exact QuartetTree.eq_of_taxa_eq_of_mem h hAs (this ▸ hsd)

/-- A complete gene tree is an unrooted tree on all the individuals. -/
theorem isTreeOn_univ_iff {t : Finset (Finset R)} : IsTreeOn univ t ↔ IsUnrootedTree t := by
  -- the sets of elements of the subtype `univ` are the relabellings of the sets of individuals
  let e : {x // x ∈ (univ : Finset R)} ≃ R := Equiv.subtypeUnivEquiv mem_univ
  have himg : (t.image fun A => A.subtype (· ∈ (univ : Finset R))) = Astral.relabel e.symm t := by
    unfold Astral.relabel
    congr 1
    funext A
    ext x
    simp only [e, Equiv.subtypeUnivEquiv, mem_subtype, mem_image, Equiv.coe_fn_symm_mk]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  unfold IsTreeOn
  rw [himg]
  constructor
  · rintro ⟨-, h⟩
    have := Astral.isUnrootedTree_relabel e h
    rwa [Astral.relabel_relabel_symm] at this
  · intro h
    exact ⟨fun A _ => subset_univ A, Astral.isUnrootedTree_relabel e.symm h⟩

end AstralMulti
