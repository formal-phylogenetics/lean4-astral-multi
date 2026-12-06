module

public import AstralMulti.Consistency
public import Allman2011.Introduction.Equation1

/-!
# Compared theorems: the definitions on known cases

Two facts that tie the definitions to known values, for the Challenge:

* with two species `a, b`, the pendant edge of `a` of length `t`, and two individuals of `a`, the
  gene tree `((a₁, a₂), b)` has probability `1 - (2/3) e^{-t}`: the two lineages of `a` coalesce on
  the pendant edge with probability `1 - e^{-t}`, and otherwise first with probability `1/3` among
  three lineages above the root. Through the extended species tree (`isMultiSample_iff`'s
  `External.Allman2011.rootedDist_extend`), it is Equation (1) of Allman, Degnan, Rhodes 2011 for
  the extended tree `((a₁, a₂):t, b)`.
* if every gene tree is the extended tree of a binary species tree, ASTRAL-multi returns that
  extended tree.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics Real
open scoped Classical

/-- The gene tree `((a₁, a₂), b)` with two individuals of `a` has probability `1 - (2/3) e^{-t}`, `t`
the length of the pendant edge of `a`. -/
theorem rootedDist_two_individuals (σ : SpeciesTree (Fin 2)) :
    σ.rootedDist ![0, 0, 1] {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0}) := by
  have hm : Function.Surjective (![0, 0, 1] : Fin 3 → Fin 2) := by decide
  -- a species tree on two species has the clusters `{a, b}`, `{a}`, `{b}`
  have hσc : σ.clusters = {univ, {0}, {1}} := by
    ext A
    constructor
    · intro hA
      have key : ∀ A : Finset (Fin 2), A.Nonempty →
          A ∈ ({univ, {0}, {1}} : Finset (Finset (Fin 2))) := by decide
      exact key A (σ.nonempty_of_mem A hA)
    · intro hA
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact σ.univ_mem
      · exact σ.singleton_mem 0
      · exact σ.singleton_mem 1
  -- the extended tree `((a₁, a₂), b)`
  have hτc : (σ.extend _ hm).clusters = {univ, {0}, {1}, {2}, {0, 1}} := by
    show extendClusters σ.clusters ![0, 0, 1] = _
    rw [hσc]
    decide
  -- the edge above `{a₁, a₂}` is the pendant edge of `a`
  have hlen : (σ.extend _ hm).length {0, 1} = σ.length {0} := by
    show σ.extendLength ![0, 0, 1] {0, 1} = σ.length {0}
    have hex : ∃ A ∈ σ.clusters, (univ.filter fun l => (![0, 0, 1] : Fin 3 → Fin 2) l ∈ A) =
        {0, 1} ∧ 2 ≤ #({0, 1} : Finset (Fin 3)) :=
      ⟨{0}, σ.singleton_mem 0, by decide, by decide⟩
    unfold SpeciesTree.extendLength
    rw [dite_eq_left hex]
    obtain ⟨hA, hAe, -⟩ := hex.choose_spec
    congr 1
    generalize hex.choose = A at hA hAe ⊢
    rw [hσc] at hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with h | h | h <;> rw [h] at hAe ⊢ <;> revert hAe <;> decide
  have hc : (σ.extend _ hm).clusters = clusters3 := by
    rw [hτc]
    decide
  have h := (Allman2011.equation1 (σ.extend _ hm) hc).1
  have ht : rootedTree3 {0, 1} = ({univ, {0}, {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))) := by
    decide
  rw [External.Allman2011.rootedDist_extend σ hm, ← ht, h, hlen]

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- If every gene tree, at least one, is the extended tree of a binary species tree `T` on all the
individuals, ASTRAL-multi returns that extended tree, for every search space respecting the species
and holding the lifted bipartitions of `T`. -/
theorem returns_of_forall_eq_extend {m : R → S} (hm : Function.Surjective m) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) (hT𝒞 : T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U →
        U = extend m T := by
  have h𝒯 : ∀ i : Fin k, IsTreeOn (allLeaves R k i) ((fun _ => extend m T) i) := fun _ =>
    isTreeOn_univ_iff.2 (isUnrootedTree_extend hm hT.isUnrootedTree)
  obtain ⟨hex, hopt⟩ := dp_optimal m hm (allLeaves R k) (fun _ => extend m T) h𝒯 h𝒞 hc
    ⟨T, hT, hT𝒞⟩
  refine ⟨hex, fun U hU => ?_⟩
  obtain ⟨T', hT', -, rfl, -, hmax⟩ := hopt U hU
  by_cases hne : T' = T
  · rw [hne]
  exfalso
  have hle := hmax T hT hT𝒞
  -- a quartet tree on four species that `T'` displays and `T` does not
  obtain ⟨p, hp, hp'⟩ : ∃ p, Displays T' p ∧ ¬ Displays T p := by
    by_contra hno
    push Not at hno
    exact hne (Astral.eq_of_forall_displays hT' hT hno)
  -- the quartet tree of individuals over it, one individual of each species
  have hg : Function.Injective (Function.surjInv hm) := Function.injective_surjInv hm
  have hQ4 : #(p.taxa.image (Function.surjInv hm)) = 4 := by
    rw [card_image_of_injective _ hg, p.card_taxa]
  have hQm : (p.taxa.image (Function.surjInv hm)).image m = p.taxa := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := p.taxa)]
    exact image_congr fun s _ => Function.surjInv_eq hm s
  obtain ⟨q, hq, he⟩ := exists_speciesQuartet_eq hQ4 (by rw [hQm, p.card_taxa]) p hQm.symm
  have h4 : #(q.taxa.image m) = 4 := by rw [mem_treesOn.1 hq, hQm, p.card_taxa]
  have hpq : (⟨speciesQuartet m q, isQuartetTree_speciesQuartet h4⟩ : QuartetTree S) = p :=
    Subtype.ext he
  have hd' : Displays (extend m T') q := (displays_extend_iff h4).2 (hpq ▸ hp)
  have hd : ¬ Displays (extend m T) q := fun h => hp' (hpq ▸ (displays_extend_iff h4).1 h)
  -- every gene tree agrees with `T` on every set of four individuals, and disagrees with `T'` on
  -- the taxa of `q`
  have hlt : quartetScore m (allLeaves R k) (fun _ => extend m T) T' <
      quartetScore m (allLeaves R k) (fun _ => extend m T) T := by
    unfold quartetScore allLeaves
    calc ∑ _i : Fin k, #(((univ : Finset R).powersetCard 4).filter fun Q =>
          topologyOn (extend m T') Q = topologyOn (extend m T) Q)
        < ∑ _i : Fin k, #((univ : Finset R).powersetCard 4) := by
          refine sum_lt_sum (fun i _ => card_le_card (filter_subset _ _))
            ⟨⟨0, hk⟩, mem_univ _, card_lt_card (filter_ssubset.2 ⟨q.taxa,
              mem_powersetCard.2 ⟨subset_univ _, q.card_taxa⟩, fun heq => ?_⟩)⟩
          have hqm : q ∈ topologyOn (extend m T') q.taxa := mem_filter.2 ⟨mem_treesOn.2 rfl, hd'⟩
          rw [heq] at hqm
          exact hd (mem_filter.1 hqm).2
      _ = ∑ _i : Fin k, #(((univ : Finset R).powersetCard 4).filter fun Q =>
          topologyOn (extend m T) Q = topologyOn (extend m T) Q) := by
          simp
  omega

end AstralMulti
