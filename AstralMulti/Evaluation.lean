module

public import AstralMulti.Recursion
import Phylogenetics.Hierarchy.Counts

/-!
# The evaluation metric

Rabiee, Sayyari, Mirarab 2019, Section 3.4. "we measure the False Negative (FN) rate, defined as the
proportion of bipartitions in the true tree that are missing from the estimated tree. Note that since
our trees are fully resolved, the FN rate is equal to the Normalized Robinson-Foulds (NRF)
distance." For ASTRAL-ind, the reference is the extended species tree, and the FN rate is split
between "branches that are terminal in the species tree but are internal in the extended species
tree (we call these semi-terminal branches …) and … internal branches". "The FN rate for the
semi-terminal branches gives the percentage of species that have not been recovered as monophyletic
in ASTRAL-ind; the FN for semi-terminal branches is zero by construction for ASTRAL-multi."

## Conventions

* The bipartitions of a tree are its internal edges, given by their sides (`internalSides`, both
  sides with at least two taxa); each counts twice, as its two sides, in both numerator and
  denominator, which changes no rate.
* The normalized Robinson-Foulds distance is the number of bipartitions of either tree missing from
  the other, divided by the total number of bipartitions of the two trees.
* A species `s` is monophyletic in a tree on the individuals when `m⁻¹(s)` is a side of it.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The false negative rate of the estimated tree `T'` with respect to the true tree `T`. -/
def fnRate (T T' : Finset (Finset X)) : ℝ :=
  (#(internalSides T \ internalSides T') : ℝ) / #(internalSides T)

/-- The normalized Robinson-Foulds distance. -/
def nrfDistance (T T' : Finset (Finset X)) : ℝ :=
  ((#(internalSides T \ internalSides T') + #(internalSides T' \ internalSides T) : ℕ) : ℝ) /
    (#(internalSides T) + #(internalSides T') : ℕ)

/-- The sides of a tree on at least two taxa that are not sides of internal edges are those of the
pendant edges: the singletons and their complements. -/
private theorem ev_filter_not_internal {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hX : 2 ≤ Fintype.card X) :
    T.filter (fun A => ¬ (2 ≤ #A ∧ 2 ≤ #Aᶜ)) =
      univ.image (fun x => ({x} : Finset X)) ∪ univ.image (fun x => ({x} : Finset X)ᶜ) := by
  have hSF := hT.isSplitFamily hX
  ext A
  simp only [mem_filter, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hA, h⟩
    have h1 := card_pos.2 (hSF.nonempty A hA)
    have h2 := card_pos.2 (hSF.compl_nonempty A hA)
    rcases not_and_or.1 h with h | h
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (show #A = 1 by omega)
      exact Or.inl ⟨x, rfl⟩
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show #Aᶜ = 1 by omega)
      exact Or.inr ⟨x, by rw [← hx, compl_compl]⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨hSF.singleton_mem x, by simp⟩
    · exact ⟨hSF.compl_mem _ (hSF.singleton_mem x), by simp⟩

/-- Two binary trees on the same taxa have the same number of internal edges: they have the same
number of sides, `2(2n - 3)`, and the same sides of pendant edges. -/
private theorem ev_card_internalSides_eq {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : #(internalSides T) = #(internalSides T') := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
    obtain ⟨H', hH', rfl⟩ := isBinaryTree_iff.1 hT'
    have hc := counts_card_unroot hH hX
    have hc' := counts_card_unroot hH' hX
    have e := card_filter_add_card_filter_not (s := unroot H) (fun A => 2 ≤ #A ∧ 2 ≤ #Aᶜ)
    have e' := card_filter_add_card_filter_not (s := unroot H') (fun A => 2 ≤ #A ∧ 2 ≤ #Aᶜ)
    rw [ev_filter_not_internal ⟨H, hH.1, rfl⟩ hX] at e
    rw [ev_filter_not_internal ⟨H', hH'.1, rfl⟩ hX] at e'
    unfold internalSides
    omega
  · have h0 : ∀ U : Finset (Finset X), internalSides U = ∅ := fun U =>
      filter_false_of_mem fun A _ h => by
        have := card_le_univ A
        omega
    rw [h0, h0]

/-- **For fully resolved trees the FN rate is the NRF distance** (`sec3.4:fn-nrf`, Section 3.4). -/
theorem fnRate_eq_nrfDistance {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : fnRate T T' = nrfDistance T T' := by
  -- the two trees have the same number `n` of internal sides, so each misses as many of the
  -- other's as the other misses of its own, and NRF = 2a / 2n = a / n
  have hc := ev_card_internalSides_eq hT hT'
  have h1 := card_sdiff_add_card_inter (internalSides T) (internalSides T')
  have h2 := card_sdiff_add_card_inter (internalSides T') (internalSides T)
  rw [inter_comm] at h2
  have ha : #(internalSides T' \ internalSides T) = #(internalSides T \ internalSides T') := by
    omega
  unfold fnRate nrfDistance
  rw [ha, ← hc]
  push_cast
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The species whose branch is semi-terminal: terminal in the species tree and internal in the
extended species tree (at least two individuals of the species, and at least two others). -/
def multiSpecies (m : R → S) : Finset S :=
  univ.filter fun s => 2 ≤ #(lift m {s}) ∧ 2 ≤ #(lift m {s})ᶜ

/-- The sides of the semi-terminal branches of the extended species tree. -/
def semiTerminalSides (m : R → S) : Finset (Finset R) := (multiSpecies m).image fun s => lift m {s}

variable (m : R → S)

/-- **The FN rate of the semi-terminal branches is the share of species not recovered as
monophyletic** (`sec3.4:semi-terminal`, Section 3.4): the proportion of the semi-terminal sides
missing from a tree `U` on the individuals is the proportion of the species with at least two
individuals that are not monophyletic in `U`. -/
theorem semiTerminal_fn (U : Finset (Finset R)) :
    (#((semiTerminalSides m).filter fun A => A ∉ U) : ℝ) / #(semiTerminalSides m) =
      (#((multiSpecies m).filter fun s => lift m {s} ∉ U) : ℝ) / #(multiSpecies m) := by
  -- `s ↦ m⁻¹(s)` is injective on the species with an individual
  have hinj : Set.InjOn (fun s => lift m {s}) (multiSpecies m) := by
    intro s hs s' _ h
    obtain ⟨r, hr⟩ : (lift m {s}).Nonempty :=
      card_pos.1 (by have := (mem_filter.1 hs).2.1; omega)
    have h' : lift m {s} = lift m {s'} := h
    have hr' : r ∈ lift m {s'} := h' ▸ hr
    rw [mem_lift, mem_singleton] at hr hr'
    exact hr.symm.trans hr'
  unfold semiTerminalSides
  rw [filter_image, card_image_of_injOn hinj,
    card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]

/-- **The internal branches of the extended tree** (`sec3.4:semi-terminal`, Section 3.4: the
branches "that are terminal in the species tree but are internal in the extended species tree … and
… the branches that are internal in both"). The sides of the internal edges of the extended tree
are the lifts of the sides of the internal edges of the species tree, and the semi-terminal sides
with their complements; the two parts are disjoint. -/
theorem internalSides_extend (hm : Function.Surjective m) {T : Finset (Finset S)}
    (hT : IsUnrootedTree T) :
    internalSides (extend m T) =
      (internalSides T).image (lift m) ∪
        (semiTerminalSides m ∪ (semiTerminalSides m).image compl) ∧
    Disjoint ((internalSides T).image (lift m))
      (semiTerminalSides m ∪ (semiTerminalSides m).image compl) := by
  -- a lift has at least as many individuals as species
  have hcard : ∀ B : Finset S, #B ≤ #(lift m B) := fun B => by
    calc #B = #((lift m B).image m) := by rw [image_lift hm]
      _ ≤ #(lift m B) := card_image_le
  have hmS : ∀ s, s ∈ multiSpecies m ↔ 2 ≤ #(lift m {s}) ∧ 2 ≤ #(lift m {s})ᶜ := fun s => by
    simp [multiSpecies]
  have hsts : ∀ A, A ∈ semiTerminalSides m ∪ (semiTerminalSides m).image compl ↔
      ∃ s ∈ multiSpecies m, A = lift m {s} ∨ A = (lift m {s})ᶜ := fun A => by
    simp only [semiTerminalSides, mem_union, mem_image]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
      · exact ⟨s, hs, Or.inl rfl⟩
      · exact ⟨s, hs, Or.inr rfl⟩
    · rintro ⟨s, hs, rfl | rfl⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · ext A
    rw [mem_union, hsts]
    simp only [internalSides, mem_filter, mem_image]
    constructor
    · rintro ⟨hA, h2, h2'⟩
      obtain ⟨-, ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
      · by_cases hBi : 2 ≤ #B ∧ 2 ≤ #Bᶜ
        · exact Or.inl ⟨B, ⟨hB, hBi⟩, rfl⟩
        · -- a side of a pendant edge of the species tree: `{s}` or its complement
          right
          have h1 := card_pos.2 (hT.nonempty_of_mem hB)
          have h1' := card_pos.2 (hT.nonempty_of_mem (hT.compl_mem hB))
          rcases not_and_or.1 hBi with h | h
          · obtain ⟨s, rfl⟩ := card_eq_one.1 (show #B = 1 by omega)
            exact ⟨s, (hmS s).2 ⟨h2, h2'⟩, Or.inl rfl⟩
          · obtain ⟨s, hs⟩ := card_eq_one.1 (show #Bᶜ = 1 by omega)
            have hB' : B = {s}ᶜ := by rw [← hs, compl_compl]
            subst hB'
            rw [lift_compl] at h2 h2' ⊢
            rw [compl_compl] at h2'
            exact ⟨s, (hmS s).2 ⟨h2', h2⟩, Or.inr rfl⟩
      · rw [card_singleton] at h2
        omega
      · rw [compl_compl, card_singleton] at h2'
        omega
    · rintro (⟨B, ⟨hB, h2, h2'⟩, rfl⟩ | ⟨s, hs, rfl | rfl⟩)
      · refine ⟨lift_mem_extend hm hB (card_pos.1 (by omega)) fun h => ?_, h2.trans (hcard B), ?_⟩
        · rw [h, compl_univ, card_empty] at h2'
          omega
        · rw [← lift_compl]
          exact h2'.trans (hcard _)
      · obtain ⟨h2, h2'⟩ := (hmS s).1 hs
        -- another species has an individual, so `{s}` is a side of the species tree
        obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #(lift m {s})ᶜ by omega)
        have hrs : m r ≠ s := fun h => mem_compl.1 hr (by simp [h])
        have hS : 2 ≤ Fintype.card S := by
          have : 1 < Fintype.card S := Fintype.one_lt_card_iff.2 ⟨m r, s, hrs⟩
          omega
        refine ⟨lift_mem_extend hm ((hT.isSplitFamily hS).singleton_mem s) (singleton_nonempty s)
          fun h => hrs ?_, h2, h2'⟩
        have : m r ∈ ({s} : Finset S) := h ▸ mem_univ (m r)
        exact mem_singleton.1 this
      · obtain ⟨h2, h2'⟩ := (hmS s).1 hs
        obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #(lift m {s})ᶜ by omega)
        have hrs : m r ≠ s := fun h => mem_compl.1 hr (by simp [h])
        have hS : 2 ≤ Fintype.card S := by
          have : 1 < Fintype.card S := Fintype.one_lt_card_iff.2 ⟨m r, s, hrs⟩
          omega
        rw [← lift_compl]
        refine ⟨lift_mem_extend hm (hT.compl_mem ((hT.isSplitFamily hS).singleton_mem s)) ⟨m r, by
          simpa using hrs⟩ fun h => ?_, by rwa [lift_compl], by rwa [lift_compl, compl_compl]⟩
        rw [compl_eq_univ_iff] at h
        exact (singleton_nonempty s).ne_empty h
  · -- a lift of an internal side is neither `m⁻¹(s)` nor its complement
    refine disjoint_left.2 fun A hA hA' => ?_
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    obtain ⟨-, h2, h2'⟩ := mem_filter.1 hB
    obtain ⟨s, -, h | h⟩ := (hsts _).1 hA'
    · rw [lift_injective hm h, card_singleton] at h2
      omega
    · rw [← lift_compl] at h
      rw [lift_injective hm h, compl_compl, card_singleton] at h2'
      omega

/-- **The semi-terminal branches are in every output of ASTRAL-multi** (`sec3.4:semi-terminal`,
Section 3.4: "the FN for semi-terminal branches is zero by construction for ASTRAL-multi"). -/
theorem semiTerminalSides_subset_of_isMultiOutput (hm : Function.Surjective m)
    {w : QuartetTree R → ℝ} {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A)
    {U : Finset (Finset R)} (hU : IsMultiOutput w m 𝒞 U) (hS : 2 ≤ Fintype.card S) :
    semiTerminalSides m ⊆ U := by
  obtain ⟨H, hH, rfl⟩ := hU
  obtain ⟨HS, hHS, -, -, -, hext, -⟩ := IsMultiTraceback.exists_extend m hm h𝒞 hH
  rw [hext]
  intro A hA
  obtain ⟨s, -, rfl⟩ := mem_image.1 hA
  -- `{s}` is the side of a pendant edge of the species tree
  have hsu : ({s} : Finset S) ≠ univ := fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  exact lift_mem_extend hm (mem_unroot.2 (Or.inl ⟨hHS.1.2.1 s, hsu⟩)) (singleton_nonempty s) hsu

end AstralMulti
