module

public import AstralMulti.Model

/-!
# The extended species tree: basic facts

Lemmas on `lift`, `IsSpeciesClosed`, `extend` and `collapse` (Section 2.2), used throughout.

## API

* `mem_lift`, `lift_univ`, `lift_empty`, `lift_compl`, `lift_inter`, `lift_union`, `lift_sdiff`,
  `lift_mono`; with `m` surjective: `lift_subset_lift_iff`, `lift_injective`, `lift_nonempty_iff`,
  `lift_eq_univ_iff`, `image_lift`.
* `isSpeciesClosed_lift`, `isSpeciesClosed_iff_lift_image`, `IsSpeciesClosed.compl`,
  `IsSpeciesClosed.inter`, `IsSpeciesClosed.union`, `IsSpeciesClosed.sdiff`,
  `IsSpeciesClosed.card_inter_lift_singleton` (a species-closed set meets `m⁻¹(s)` in nothing or in
  all of it).
* `mem_extend`, `lift_mem_extend`, `singleton_mem_extend`, `compl_singleton_mem_extend`;
  `extend_unroot` (the unrooted tree of the rooted extension, `Phylogenetics.extendClusters`),
  `isUnrootedTree_extend`, `collapse_extend`.
* `speciesQuartet m q`, the image of a quartet tree of individuals of four species, and
  `displays_extend_iff`: the extended tree displays `q` exactly when the species tree displays its
  image.
* `exists_isBinaryTree_displays`: every quartet tree on four species is displayed by some binary
  species tree.
* `IsTreeOn.displays_unique`: a gene tree displays at most one quartet tree on four of its leaves.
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

@[simp] theorem mem_lift {A : Finset S} {r : R} : r ∈ lift m A ↔ m r ∈ A := by
  simp [lift]

@[simp] theorem lift_univ : lift m (univ : Finset S) = univ := by
  ext r; simp

@[simp] theorem lift_empty : lift m (∅ : Finset S) = ∅ := by
  ext r; simp

theorem lift_compl (A : Finset S) : lift m Aᶜ = (lift m A)ᶜ := by
  ext r; simp

theorem lift_inter (A B : Finset S) : lift m (A ∩ B) = lift m A ∩ lift m B := by
  ext r; simp

theorem lift_union (A B : Finset S) : lift m (A ∪ B) = lift m A ∪ lift m B := by
  ext r; simp

theorem lift_sdiff (A B : Finset S) : lift m (A \ B) = lift m A \ lift m B := by
  ext r; simp

theorem lift_mono {A B : Finset S} (h : A ⊆ B) : lift m A ⊆ lift m B := fun r hr => by
  rw [mem_lift] at hr ⊢; exact h hr

variable {m}

theorem lift_subset_lift_iff (hm : Function.Surjective m) {A B : Finset S} :
    lift m A ⊆ lift m B ↔ A ⊆ B := by
  sorry

theorem lift_injective (hm : Function.Surjective m) : Function.Injective (lift m) := by
  sorry

theorem lift_nonempty_iff (hm : Function.Surjective m) {A : Finset S} :
    (lift m A).Nonempty ↔ A.Nonempty := by
  sorry

theorem lift_eq_univ_iff (hm : Function.Surjective m) {A : Finset S} :
    lift m A = univ ↔ A = univ := by
  sorry

theorem image_lift (hm : Function.Surjective m) (A : Finset S) : (lift m A).image m = A := by
  sorry

/-! ### Species-closed sets -/

variable (m)

theorem isSpeciesClosed_lift (A : Finset S) : IsSpeciesClosed m (lift m A) := by
  sorry

theorem isSpeciesClosed_iff_lift_image {A : Finset R} :
    IsSpeciesClosed m A ↔ lift m (A.image m) = A := by
  sorry

variable {m}

theorem IsSpeciesClosed.compl {A : Finset R} (h : IsSpeciesClosed m A) : IsSpeciesClosed m Aᶜ := by
  sorry

theorem IsSpeciesClosed.inter {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A ∩ B) := by
  sorry

theorem IsSpeciesClosed.union {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A ∪ B) := by
  sorry

theorem IsSpeciesClosed.sdiff {A B : Finset R} (hA : IsSpeciesClosed m A)
    (hB : IsSpeciesClosed m B) : IsSpeciesClosed m (A \ B) := by
  sorry

/-- A species-closed set contains all or none of the individuals of a species. -/
theorem IsSpeciesClosed.lift_singleton_subset_or_disjoint {A : Finset R} (h : IsSpeciesClosed m A)
    (s : S) : lift m {s} ⊆ A ∨ Disjoint (lift m {s}) A := by
  sorry

/-! ### The extended tree -/

variable (m)

theorem mem_extend {T : Finset (Finset S)} {A : Finset R} :
    A ∈ extend m T ↔ (A.Nonempty ∧ A ≠ univ) ∧
      ((∃ B ∈ T, lift m B = A) ∨ ∃ r, A = {r} ∨ A = {r}ᶜ) := by
  sorry

variable {m}

theorem lift_mem_extend (hm : Function.Surjective m) {T : Finset (Finset S)} {B : Finset S}
    (hB : B ∈ T) (hne : B.Nonempty) (hu : B ≠ univ) : lift m B ∈ extend m T := by
  sorry

theorem singleton_mem_extend {T : Finset (Finset S)} (hR : 2 ≤ Fintype.card R) (r : R) :
    {r} ∈ extend m T := by
  sorry

theorem compl_singleton_mem_extend {T : Finset (Finset S)} (hR : 2 ≤ Fintype.card R) (r : R) :
    ({r} : Finset R)ᶜ ∈ extend m T := by
  sorry

/-- The extended tree of an unrooted species tree is the unrooted tree of the rooted extension of
any of its rootings. -/
theorem extend_unroot (hm : Function.Surjective m) {H : Finset (Finset S)} (hH : IsHierarchy H) :
    extend m (unroot H) = unroot (extendClusters H m) := by
  sorry

/-- The extended tree of an unrooted species tree is an unrooted tree on the individuals. -/
theorem isUnrootedTree_extend (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) : IsUnrootedTree (extend m T) := by
  sorry

/-- Removing the terminal branches of the extended tree gives back the species tree. -/
theorem collapse_extend (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) : collapse m (extend m T) = T := by
  sorry

/-! ### Quartets of four species -/

/-- The image of a quartet tree of individuals of four species is a quartet tree on the species. -/
theorem isQuartetTree_speciesQuartet {q : QuartetTree R} (h : #(q.taxa.image m) = 4) :
    IsQuartetTree (speciesQuartet m q) := by
  sorry

/-- The taxa of the image are the species of the taxa. -/
theorem taxa_speciesQuartet {q : QuartetTree R} (h : #(q.taxa.image m) = 4) :
    QuartetTree.taxa ⟨speciesQuartet m q, isQuartetTree_speciesQuartet h⟩ = q.taxa.image m := by
  sorry

/-- **On four species, the extended tree displays what the species tree displays.** -/
theorem displays_extend_iff {T : Finset (Finset S)} {q : QuartetTree R}
    (h : #(q.taxa.image m) = 4) :
    Displays (extend m T) q ↔ Displays T ⟨speciesQuartet m q, isQuartetTree_speciesQuartet h⟩ := by
  sorry

/-- The image map is a bijection from the quartet trees on four individuals of four species onto
the quartet trees on their species. -/
theorem speciesQuartet_injOn {q q' : QuartetTree R} (h : #(q.taxa.image m) = 4)
    (htaxa : q.taxa = q'.taxa) (heq : speciesQuartet m q = speciesQuartet m q') : q = q' := by
  sorry

/-- Every quartet tree on the species of four individuals of four species is the image of a quartet
tree on those individuals. -/
theorem exists_speciesQuartet_eq {Q : Finset R} (hQ : #Q = 4) (h : #(Q.image m) = 4)
    (p : QuartetTree S) (hp : p.taxa = Q.image m) :
    ∃ q ∈ treesOn Q, speciesQuartet m q = p.val := by
  sorry

/-! ### Binary species trees -/

/-- Every quartet tree on four species is displayed by a binary species tree. -/
theorem exists_isBinaryTree_displays (p : QuartetTree S) : ∃ T, IsBinaryTree T ∧ Displays T p := by
  sorry

/-! ### Gene trees -/

/-- A gene tree displays at most one quartet tree on four of its leaves. -/
theorem IsTreeOn.displays_unique {L : Finset R} {t : Finset (Finset R)} (ht : IsTreeOn L t)
    {q q' : QuartetTree R} (hqL : q.taxa ⊆ L) (hq : Displays t q) (hq' : Displays t q')
    (h : q.taxa = q'.taxa) : q = q' := by
  sorry

/-- A complete gene tree is an unrooted tree on all the individuals. -/
theorem isTreeOn_univ_iff {t : Finset (Finset R)} : IsTreeOn univ t ↔ IsUnrootedTree t := by
  sorry

end AstralMulti
