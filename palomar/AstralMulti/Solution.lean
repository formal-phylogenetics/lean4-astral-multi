module

public import AstralMulti.Defs
public import AstralMulti.Bridge

/-! # ASTRAL-multi (Rabiee, Sayyari, Mirarab 2019): the proofs of the statements of record

Restates each theorem of `AstralMulti.Challenge` word for word, in the namespace
`AstralMultiChallenge`, and proves it from the library, through the agreement of the Challenge's
definitions with those of the library (`AstralMulti.Bridge`). It is the entry point of the library.
-/

@[expose] public noncomputable section

universe u v

namespace AstralMultiChallenge

open Finset MeasureTheory Filter Topology Real
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- **Important quartets** (Section 2.2). -/
theorem isImportant_iff (m : R → S) {Q : Finset R} (hQ : #Q = 4) :
    IsImportant m Q ↔ #(Q.image m) = 4 := by
  exact (isImportant_iff' m Q).trans (AstralMulti.isImportant_iff m hQ)

/-- **Trivial quartets** (Section 2.2). -/
theorem isTrivial_iff (m : R → S) {Q : Finset R} (hQ : #Q = 4) :
    IsTrivial m Q ↔ #(Q.image m) ≤ 3 := by
  exact (isTrivial_iff' m Q).trans (AstralMulti.isTrivial_iff m hQ)

/-- **ASTRAL-multi optimizes the quartet score** (Section 2.3). -/
theorem dp_optimal {m : R → S} (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞)
    (hne : ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U →
        ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞 ∧ U = extend m T ∧
          collapse m U = T ∧
          ∀ T' : Finset (Finset S), IsBinaryTree T' → T'.image (lift m) ⊆ 𝒞 →
            quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T := by
  simp only [isMultiOutput_iff]
  exact AstralMulti.dp_optimal m hm L 𝒯 h𝒯 h𝒞 hc hne

/-- **The value of the recursion** (Section 2.3). -/
theorem dp_value {m : R → S} (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {U : Finset (Finset R)}
    (hU : IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) {T : Finset (Finset S)} (hT : IsBinaryTree T)
    (hUT : U = extend m T) :
    multiValue (geneWeight L 𝒯) m 𝒞 univ =
      ((2 * (quartetScore m L 𝒯 T : ℝ) - 2 * trivialScore m L 𝒯 T +
        threeWeight m (geneWeight L 𝒯) : ℝ) : WithBot ℝ) := by
  rw [multiValue_eq]
  exact AstralMulti.dp_value m hm L 𝒯 h𝒯 h𝒞 ((isMultiOutput_iff _ _ _ _).1 hU) hT hUT

/-- **Statistical consistency** (Section 2.2). -/
theorem consistency {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (lift m) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h := AstralMulti.consistency (σ := σ.toRoot) ((SpeciesTree.isBinary_toRoot σ).2 hσ) hm
    ((isMultiSample_iff σ m P G).1 hG)
  simp only [isMultiOutput_iff]
  exact h

/-- **Statistical consistency with the search space of Section 2.4** (Sections 2.2 and 2.4): for
any choice of the subsampled individuals, any greedy consensus of the subsampled trees, and any
search space that holds the species-closed sides of the extended consensus trees, keeps each species
whole and is closed under complement. -/
theorem consistency_default {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G)
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Tendsto (fun k => P {ω | ∀ c : Fin k → Fin r → Fin n → S → R,
      (∀ i j t s, m (c i j t s) = s) → ∀ C : Fin k → Fin r → Finset (Finset S),
      (∀ i j, IsGreedyConsensus (fun t => subsample (c i j t) (geneTrees G k ω i)) (C i j)) →
      ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) → (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) →
        extendedSearchSpace m (Function.uncurry C ∘ finProdFinEquiv.symm) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h := AstralMulti.consistency_default (σ := σ.toRoot) ((SpeciesTree.isBinary_toRoot σ).2 hσ)
    hm ((isMultiSample_iff σ m P G).1 hG) hr hn
  simp only [isMultiOutput_iff]
  exact h

/-- **Each quartet around a semi-terminal branch lies in exactly two quadripartitions**
(Section 2.5). -/
theorem card_filter_mem_quadQuartets {D X Y Q : Finset R} (hQ : Q ∈ aroundQuartets D X Y) :
    #(D.filter fun i => Q ∈ quadQuartets D X Y i) = 2 := by
  exact AstralMulti.card_filter_mem_quadQuartets hQ

/-- **Averaging over the quadripartitions** (Section 2.5). -/
theorem average_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 2 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty)
    (p : Finset R → Prop) [DecidablePred p] :
    (∑ i ∈ D, (#((quadQuartets D X Y i).filter p) : ℝ) / #(quadQuartets D X Y i)) / #D =
      (#((aroundQuartets D X Y).filter p) : ℝ) / #(aroundQuartets D X Y) := by
  exact AstralMulti.average_quadQuartets hDX hDY hXY hD hX hY p

/-- **The quartets around a semi-terminal branch** (Section 2.5). -/
theorem card_aroundQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) : #(aroundQuartets D X Y) = (#D).choose 2 * (#X).choose 1 * (#Y).choose 1 := by
  exact AstralMulti.card_aroundQuartets hDX hDY hXY

/-- **The maximum-likelihood branch length** (Section 2.5, after Sayyari and Mirarab 2016). -/
theorem mlLength_isMax {z : ℝ} (h13 : 1 / 3 ≤ z) (h1 : z < 1) :
    0 ≤ -log (3 / 2 * (1 - z)) ∧ ∀ d, 0 ≤ d →
      logLik z d ≤ logLik z (-log (3 / 2 * (1 - z))) ∧
        (logLik z d = logLik z (-log (3 / 2 * (1 - z))) → d = -log (3 / 2 * (1 - z))) := by
  have h := External.SayyariMirarab2016.mlLength_spec (z := z) (by linarith) h1
  have hml : External.SayyariMirarab2016.mlLength z = -log (3 / 2 * (1 - z)) := by
    rw [External.SayyariMirarab2016.mlLength, ite_eq_left h13]
  rw [hml] at h
  refine ⟨h.1, fun d hd => ?_⟩
  simp only [logLik_eq]
  exact h.2 d hd

/-- **The constrained problem on the individuals** (Section 1). -/
theorem isMax_quartetScore_iff {m : R → S} (hm : Function.Surjective m) {k : ℕ}
    (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R)) {T : Finset (Finset S)}
    (hT : IsBinaryTree T) :
    (∀ T', IsBinaryTree T' → quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T) ↔
      ∃ U, IsConstrained m U ∧ collapse m U = T ∧
        ∀ U', IsConstrained m U' → treeScore L 𝒯 U' ≤ treeScore L 𝒯 U := by
  exact AstralMulti.isMax_quartetScore_iff m hm L 𝒯 hT

/-- **The FN rate is the NRF distance for binary trees** (Section 3.4). -/
theorem fnRate_eq_nrfDistance {X : Type*} [Fintype X] [DecidableEq X] {T T' : Finset (Finset X)}
    (hT : IsBinaryTree T) (hT' : IsBinaryTree T') : fnRate T T' = nrfDistance T T' := by
  exact AstralMulti.fnRate_eq_nrfDistance hT hT'

omit [DecidableEq R] in
/-- **The default number of rounds** (Section 2.4). -/
theorem defaultRounds_examples (m : R → S) :
    (maxIndividuals m = 5 → defaultRounds m = 4) ∧ (maxIndividuals m = 10 → defaultRounds m = 5) ∧
      (maxIndividuals m = 20 → defaultRounds m = 6) ∧ (maxIndividuals m = 40 → defaultRounds m = 7) := by
  exact AstralMulti.defaultRounds_examples m

/-- **An important quartet is counted exactly twice** (Section 2.3): twice if the extended species
tree displays it, never otherwise. -/
theorem card_dpAnchors_of_four {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 4) :
    #(dpAnchors m H q) = if Displays (extend m (unroot H)) q then 2 else 0 := by
  exact AstralMulti.card_dpAnchors_of_four m hm hH hq

/-- **Quartets of at most two species are never counted** (Section 2.3). -/
theorem dpAnchors_of_le_two {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) ≤ 2) : dpAnchors m H q = ∅ := by
  exact AstralMulti.dpAnchors_of_le_two m hm hH hq

/-- **A trivial quartet `a₁a₂|bc` of three species is counted exactly once** (Section 2.3). -/
theorem card_dpAnchors_of_three {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ∃ B ∈ q.val, #(B.image m) = 1) : #(dpAnchors m H q) = 1 := by
  exact AstralMulti.card_dpAnchors_of_three m hm hH hq hB

/-- **A quartet around a semi-terminal branch is not in `d` quadripartitions** (Section 2.5, "we
have counted each quartet exactly `d` times"): with at least three individuals in `D`, some quartet
around the branch lies in fewer than `d` of them. -/
theorem not_forall_card_eq_d {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 3 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ¬ ∀ Q ∈ aroundQuartets D X Y, #(D.filter fun i => Q ∈ quadQuartets D X Y i) = #D := by
  exact AstralMulti.not_forall_card_eq_d hDX hDY hXY hD hX hY

/-- A compared theorem: samples of gene trees from the multispecies coalescent with several
individuals per species exist, so that `consistency` is not vacuous. -/
theorem exists_isMultiSample {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [Fintype R]
    [DecidableEq R] (σ : SpeciesTree S) (m : R → S) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset R)), IsMultiSample σ m P G := by
  obtain ⟨Ω, hΩ, P, hP, G, hG⟩ := AstralMulti.exists_isMultiSample σ.toRoot m
  exact ⟨Ω, hΩ, P, hP, G, (isMultiSample_iff σ m P G).2 hG⟩

/-- A compared theorem: for two species `a = 0`, `b = 1`, with the pendant edge of `a` of length `t`,
and the individuals `a₁ = 0`, `a₂ = 1` of `a` and `b₁ = 2` of `b`, the rooted gene tree `((a₁, a₂), b₁)`
has probability `1 - (2/3) e^{-t}`. -/
theorem rootedDist_two_individuals (σ : SpeciesTree (Fin 2)) :
    σ.rootedDist ![0, 0, 1] {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0}) := by
  rw [← SpeciesTree.rootedDist_toRoot]
  exact AstralMulti.rootedDist_two_individuals σ.toRoot

/-- A compared theorem: if every gene tree, at least one, is the extended tree of a binary species
tree `T` on all the individuals, ASTRAL-multi returns that extended tree, for every search space
respecting the species and holding the lifted bipartitions of `T`. -/
theorem returns_of_forall_eq_extend {m : R → S} (hm : Function.Surjective m) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) (hT𝒞 : T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U →
        U = extend m T := by
  simp only [isMultiOutput_iff]
  exact AstralMulti.returns_of_forall_eq_extend hm hk hT h𝒞 hc hT𝒞

end AstralMultiChallenge
