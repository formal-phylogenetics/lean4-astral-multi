module

public import AstralMulti.Recursion
public import AstralMulti.External.Allman2011.Extend
public import AstralMulti.External.Allman2011.FourTaxa
public import AstralMulti.External.Allman2011.Quartets
public import AstralMulti.External.Mirarab2014.Consistency

/-!
# Statistical consistency of ASTRAL-multi

Rabiee, Sayyari, Mirarab 2019, Section 2.2: "To show the connection between the quartet score and
ILS, we show that ASTRAL is a statistically consistent estimator of the species tree for
multi-individual randomly-sampled error-free gene trees given a correct mapping between species and
individuals. We do so using results by Allman et al. (2011b) who showed (Corollary 10 …) that a
coalescent process on the extended tree with one sample per species leads to exactly the same
distribution of gene trees as the multiple-individual process on the original species tree." Then,
"For all important quartets, since one individual is chosen per species, the unrooted species tree
topology matches the most probable unrooted gene tree (Allman et al., 2011b). Thus, trivial quartets
are inconsequential in the choice of the species tree and for important quartets, the central
results required for proving ASTRAL statistically consistent carries through to multi-individual
datasets. Therefore, the same argument used to prove ASTRAL statistically consistent for the single
individual datasets (Mirarab et al., 2014) can be used here to argue that ASTRAL is statistically
consistent."

## Conventions

* The species tree is a binary `Phylogenetics.SpeciesTree` with lengths in coalescent units; the
  individuals are sampled through a surjection `m : R → S` (each species has an individual).
* `IsMultiSample σ m P G`: the rooted gene trees `G 0, G 1, …` are independent, each with the law
  of the multispecies coalescent on `σ` with the individuals sampled through `m`. ASTRAL-multi's
  input after `k` genes is the unrooted topologies of the first `k`, on all the individuals.
* Statistical consistency: the probability that the score has its unique maximum at the species
  tree, and that ASTRAL-multi returns its extended tree for every search space that holds it, tends
  to `1` as the number of genes grows.

The construction of samples (`exists_isMultiSample`) and the unique maximum from the margins are
adapted from lean4-astral's `Astral.exists_isMSCSample` and `Astral.score_lt_of_margin` (commit
`c111153`, Apache-2.0), for several individuals per species and for arbitrary weights.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

universe u v

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- A sequence of independent rooted gene trees on the individuals, each with the law of the
multispecies coalescent on the species tree `σ`, with the individuals sampled through `m`. -/
structure IsMultiSample (σ : SpeciesTree S) (m : R → S) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → Ω → Finset (Finset R)) : Prop where
  /-- The gene trees are random variables. -/
  measurable : ∀ i g, MeasurableSet (G i ⁻¹' {g})
  /-- The gene trees are independent. -/
  indep : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset R)),
    P (⋂ i ∈ s, G i ⁻¹' {g i}) = ∏ i ∈ s, P (G i ⁻¹' {g i})
  /-- Each gene tree has the law of the multispecies coalescent on `σ`. -/
  law : ∀ i g, P.real (G i ⁻¹' {g}) = σ.rootedDist m g

/-- ASTRAL-multi's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset R)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset R) :=
  fun i => unroot (G i ω)

/-- The leaf sets of complete gene trees: all the individuals. -/
def allLeaves (R : Type*) [Fintype R] (k : ℕ) : Fin k → Finset R := fun _ => univ

/-- The exact version of the search space: all the sets of individuals, other than `∅` and `R`, that
contain all or none of the individuals of each species. -/
def allSpeciesClosed (m : R → S) : Finset (Finset R) :=
  univ.filter fun A => A.Nonempty ∧ A ≠ univ ∧ IsSpeciesClosed m A

/-- Samples exist: for every species tree and sampling map, some probability space carries a
sequence of independent gene trees from the multispecies coalescent, so that the statements about
samples are not vacuous. -/
theorem exists_isMultiSample {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [Fintype R]
    [DecidableEq R] (σ : SpeciesTree S) (m : R → S) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset R)), IsMultiSample σ m P G := by
  let mS : MeasurableSpace (Finset (Finset R)) := ⊤
  have hsum : ∑ g, ENNReal.ofReal (σ.rootedDist m g) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => Allman2011.rootedDist_nonneg σ m g),
      Allman2011.rootedDist_sum, ENNReal.ofReal_one]
  let μ : Measure (Finset (Finset R)) := (PMF.ofFintype _ hsum).toMeasure
  have hmeas : ∀ g : Finset (Finset R), MeasurableSet ({g} : Set (Finset (Finset R))) := fun _ =>
    MeasurableSpace.measurableSet_top
  have hμ : ∀ g, μ {g} = ENNReal.ofReal (σ.rootedDist m g) := fun g => by
    simp only [μ]
    rw [PMF.toMeasure_apply_singleton _ _ (hmeas g), PMF.ofFintype_apply]
  -- the coordinates of the product of copies of the law
  have hcyl : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset R)),
      (⋂ i ∈ s, (fun ω : ℕ → Finset (Finset R) => ω i) ⁻¹' {g i}) = Set.pi (↑s) fun i => {g i} := by
    intro s g
    ext ω
    simp [Set.mem_pi]
  have hcoord : ∀ i g, Measure.infinitePi (fun _ : ℕ => μ)
      ((fun ω : ℕ → Finset (Finset R) => ω i) ⁻¹' {g}) = μ {g} := by
    intro i g
    have := hcyl {i} fun _ => g
    simp only [mem_singleton, Set.iInter_iInter_eq_left] at this
    rw [this, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun j _ => hmeas g), prod_singleton]
  refine ⟨ℕ → Finset (Finset R), MeasurableSpace.pi, Measure.infinitePi fun _ => μ, inferInstance,
    fun i ω => ω i, fun i g => (hmeas g).preimage (measurable_pi_apply i), fun s g => ?_,
    fun i g => ?_⟩
  · rw [hcyl, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => hmeas (g i))]
    exact prod_congr rfl fun i _ => (hcoord i (g i)).symm
  · rw [Measure.real, hcoord, hμ, ENNReal.toReal_ofReal (Allman2011.rootedDist_nonneg σ m g)]

/-- **The multi-individual process is the one-individual process on the extended tree**
(`sec2.2:allman-ext`, Section 2.2, citing Allman et al. 2011b, Corollary 10, through
`External.Allman2011.rootedDist_extend`): a sample of gene trees with several individuals per
species is a sample with one lineage per leaf of the extended species tree. -/
theorem isMultiSample_iff (σ : SpeciesTree S) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : ℕ → Ω → Finset (Finset R)) :
    IsMultiSample σ m P G ↔ Astral.IsMSCSample (σ.extend m hm) P G := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, External.Allman2011.rootedDist_extend σ hm]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, ← External.Allman2011.rootedDist_extend σ hm]⟩

/-- **The species tree's topology is the most probable on an important quartet**
(`sec2.2:most-probable`, Section 2.2: "For all important quartets, since one individual is chosen
per species, the unrooted species tree topology matches the most probable unrooted gene tree
(Allman et al., 2011b)"). For a quartet tree displayed by the extended species tree, each
alternative quartet tree is less probable in the gene trees. The paper states it for an important
quartet and a binary species tree; the proof needs neither: the extended tree restricted to the four
individuals has an internal edge of positive length, to which the four-taxon probabilities apply,
after the marginalization to the four individuals (Lemma 5 of Allman et al., which the paper does not
cite). -/
theorem displayCF_lt_of_important {σ : SpeciesTree S} {m : R → S}
    (hm : Function.Surjective m) {q r : QuartetTree R}
    (hq : Displays (extend m (unroot σ.clusters)) q) (hr : r ∈ q.alternatives) :
    displayCF (σ.rootedDist m) unroot r < displayCF (σ.rootedDist m) unroot q := by
  set σe := σ.extend m hm with hσe
  -- the probabilities are those of the extended tree, with one lineage per individual
  have hcf : ∀ x : QuartetTree R, displayCF (σ.rootedDist m) unroot x =
      ∑ T, if Displays T x then σe.unrootedDist id T else 0 := by
    intro x
    rw [← Astral.displayCF_eq_sum]
    unfold displayCF
    simp_rw [External.Allman2011.rootedDist_extend σ hm]
    rfl
  set Q := q.taxa with hQdef
  have hQ4 : #Q = 4 := q.card_taxa
  have hQne : Q.Nonempty := card_pos.1 (by omega)
  have hrQ : r.taxa = Q := (QuartetTree.mem_alternatives.1 hr).1
  have hrq : r ≠ q := (QuartetTree.mem_alternatives.1 hr).2
  have hY : Fintype.card Q = 4 := by rw [Fintype.card_coe, hQ4]
  set τ := σe.restrict Q hQne with hτ
  -- the extended tree displays `q`
  have hdisp : Displays (unroot σe.clusters) q := by
    have h := hq
    rw [extend_unroot hm σ.isHierarchy] at h
    exact h
  obtain ⟨P, P', hqv, -, -, -, -⟩ := q.exists_eq_pair
  have hP : P ∈ q.val := by rw [hqv]; simp
  -- on the four individuals of `q`, the restricted species tree has the split of `q`
  have hmatch : Displays (unroot τ.clusters)
      (Astral.toSubtype Q hQ4 P (q.subset_taxa hP) (q.card_of_mem hP)) := by
    rw [SpeciesTree.restrict_unroot]
    exact (Astral.displays_restrictSplits_iff hQ4 _ rfl hP).2 hdisp
  obtain ⟨A, hA, hAy⟩ := hmatch
  have hytaxa : (Astral.toSubtype Q hQ4 P (q.subset_taxa hP) (q.card_of_mem hP)).taxa = univ := by
    simp [Astral.toSubtype]
  rw [hytaxa, inter_univ] at hAy
  have hA2 : #A = 2 := QuartetTree.card_of_mem _ hAy
  have hq_eq : displayCF (σ.rootedDist m) unroot q = τ.unrootedDist id (treeOfClusters {A}) := by
    rw [hcf, External.Allman2011.sum_displays_eq_restrict σe hQ4 hQne rfl hP,
      Astral.four_sum_displays hY τ _ hAy]
  -- the alternative `r`
  obtain ⟨Pr, Pr', hrv, -, -, -, -⟩ := r.exists_eq_pair
  have hPr : Pr ∈ r.val := by rw [hrv]; simp
  set yr := Astral.toSubtype Q hQ4 Pr (hrQ ▸ r.subset_taxa hPr) (r.card_of_mem hPr) with hyr
  have hB : Pr.subtype (· ∈ Q) ∈ yr.val := by simp [yr, Astral.toSubtype]
  have hB2 : #(Pr.subtype (· ∈ Q)) = 2 := yr.card_of_mem hB
  have hr_eq : displayCF (σ.rootedDist m) unroot r =
      τ.unrootedDist id (treeOfClusters {Pr.subtype (· ∈ Q)}) := by
    rw [hcf, External.Allman2011.sum_displays_eq_restrict σe hQ4 hQne hrQ hPr,
      Astral.four_sum_displays hY τ _ hB]
  -- the split of `r` is not that of `q`, since the extended tree displays only `q` on `Q`
  have hyrtaxa : yr.taxa = univ := by simp [yr, Astral.toSubtype]
  have hnot : ¬ A ∈ yr.val := by
    intro hAr
    have hd : Displays (unroot τ.clusters) yr := ⟨A, hA, by rw [hyrtaxa, inter_univ]; exact hAr⟩
    rw [SpeciesTree.restrict_unroot] at hd
    have hdr := (Astral.displays_restrictSplits_iff hQ4 _ hrQ hPr).1 hd
    exact hrq (IsUnrootedTree.displays_unique ⟨σe.clusters, σe.isHierarchy, rfl⟩ hdr hdisp hrQ)
  have hBA : Pr.subtype (· ∈ Q) ≠ A := fun h => hnot (h ▸ hB)
  have hBA' : Pr.subtype (· ∈ Q) ≠ Aᶜ := by
    intro h
    apply hnot
    have hv := yr.eq_pair_of_mem hB
    rw [hyrtaxa, h, ← compl_eq_univ_sdiff, compl_compl] at hv
    rw [hv]
    simp
  have ht := External.Allman2011.unrootedLength_pos τ hA
  have hexp : Real.exp (-τ.unrootedLength A) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rw [hq_eq, hr_eq, External.Allman2011.four_unrootedDist_of_mem hY τ hA hA2,
    External.Allman2011.four_unrootedDist_of_ne hY τ hA hA2 hB2 hBA hBA']
  linarith

/-! ### The weights of the quartet trees on four species -/

/-- The weight of a quartet tree `p` on four species: the total weight of the quartet trees of
individuals of those four species, one individual each, whose image is `p`. -/
private def speciesWeight (m : R → S) (w : QuartetTree R → ℝ) (p : QuartetTree S) : ℝ :=
  ∑ q, if #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p.val then w q else 0

omit [Fintype S] [Fintype R] in
/-- The image of a quartet tree of individuals of four species, as a quartet tree on the species,
has the species of its individuals as taxa. -/
private theorem taxa_eq_of_speciesQuartet_eq {m : R → S} {q : QuartetTree R}
    (h4 : #(q.taxa.image m) = 4) {p : QuartetTree S} (he : speciesQuartet m q = p.val) :
    p.taxa = q.taxa.image m := by
  have : (⟨speciesQuartet m q, isQuartetTree_speciesQuartet h4⟩ : QuartetTree S) = p :=
    Subtype.ext he
  rw [← this, taxa_speciesQuartet h4]

/-- **The important part of the score, by quartet trees on four species.** The total weight of the
quartet trees of individuals of four species that the extended tree displays is the sum, over the
quartet trees on four species that the species tree displays, of their weights
(`displays_extend_iff`). -/
private theorem sum_four_eq_quartetSupport (m : R → S) (T : Finset (Finset S))
    (w : QuartetTree R → ℝ) :
    (∑ q : QuartetTree R, if #(q.taxa.image m) = 4 ∧ Displays (extend m T) q then w q else 0) =
      quartetSupport (speciesWeight m w) T := by
  unfold quartetSupport speciesWeight
  have h : ∀ p : QuartetTree S, (if Displays T p then ∑ q : QuartetTree R,
      (if #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p.val then w q else 0) else 0) =
      ∑ q : QuartetTree R, if #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p.val ∧ Displays T p
        then w q else 0 := by
    intro p
    by_cases hp : Displays T p
    · rw [ite_eq_left hp]
      exact sum_congr rfl fun q _ => by simp only [hp, and_true]
    · rw [ite_eq_right hp]
      exact (sum_eq_zero fun q _ => by simp [hp]).symm
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h4 : #(q.taxa.image m) = 4
  · rw [Finset.sum_eq_single ⟨speciesQuartet m q, isQuartetTree_speciesQuartet h4⟩]
    · simp only [h4, true_and, displays_extend_iff h4]
    · intro p _ hp
      rw [ite_eq_right]
      rintro ⟨-, he, -⟩
      exact hp (Subtype.ext he.symm)
    · simp
  · simp [h4]

/-- **Comparing the weights of two quartet trees on four species.** If, among the quartet trees of
individuals of four species mapping to `p`, each is heavier than its alternatives, then `p` is
heavier than each of its alternatives `p'`: the quartet trees mapping to `p'` are, one for one, the
alternatives on the same individuals of those mapping to `p` (`exists_speciesQuartet_eq`,
`speciesQuartet_injOn`), and there are some, each species having an individual. -/
private theorem speciesWeight_lt {m : R → S} (hm : Function.Surjective m) {p p' : QuartetTree S}
    (hp' : p' ∈ p.alternatives) {f : QuartetTree R → ℝ}
    (hf : ∀ q r : QuartetTree R, #(q.taxa.image m) = 4 → speciesQuartet m q = p.val →
      r ∈ q.alternatives → f r < f q) :
    speciesWeight m f p' < speciesWeight m f p := by
  have hpp : p'.taxa = p.taxa := (QuartetTree.mem_alternatives.1 hp').1
  have hne : p' ≠ p := (QuartetTree.mem_alternatives.1 hp').2
  unfold speciesWeight
  rw [← sum_filter, ← sum_filter]
  set F := univ.filter fun q : QuartetTree R =>
    #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p.val with hF
  set F' := univ.filter fun q : QuartetTree R =>
    #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p'.val with hF'
  -- one individual of each species of `p` carries a quartet tree mapping to `p`
  obtain ⟨q₀, hq₀⟩ : F.Nonempty := by
    have hg : Function.Injective (Function.surjInv hm) := Function.injective_surjInv hm
    have hQ4 : #(p.taxa.image (Function.surjInv hm)) = 4 := by
      rw [card_image_of_injective _ hg, p.card_taxa]
    have hQm : (p.taxa.image (Function.surjInv hm)).image m = p.taxa := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := p.taxa)]
      exact image_congr fun s _ => Function.surjInv_eq hm s
    obtain ⟨q, hq, he⟩ := exists_speciesQuartet_eq hQ4 (by rw [hQm, p.card_taxa]) p hQm.symm
    refine ⟨q, mem_filter.2 ⟨mem_univ _, ?_, he⟩⟩
    rw [mem_treesOn.1 hq, hQm, p.card_taxa]
  -- the partner of a quartet tree mapping to `p`: the quartet tree on the same individuals that
  -- maps to `p'`
  have hex : ∀ q ∈ F, ∃ r ∈ treesOn q.taxa, speciesQuartet m r = p'.val := by
    intro q hq
    obtain ⟨-, h4, he⟩ := mem_filter.1 hq
    exact exists_speciesQuartet_eq q.card_taxa h4 p'
      (hpp.trans (taxa_eq_of_speciesQuartet_eq h4 he))
  have : Nonempty (QuartetTree R) := ⟨q₀⟩
  choose! φ hφt hφ using hex
  have h4φ : ∀ q ∈ F, #((φ q).taxa.image m) = 4 := fun q hq => by
    rw [mem_treesOn.1 (hφt q hq)]
    exact (mem_filter.1 hq).2.1
  have hsum : ∑ q ∈ F', f q = ∑ q ∈ F, f (φ q) := by
    symm
    refine sum_bij (fun q _ => φ q) (fun q hq => mem_filter.2 ⟨mem_univ _, h4φ q hq, hφ q hq⟩)
      (fun q₁ h₁ q₂ h₂ he => ?_) (fun r hr => ?_) (fun _ _ => rfl)
    · have h1 := mem_filter.1 h₁
      have h2 := mem_filter.1 h₂
      have ht : q₁.taxa = q₂.taxa := by
        rw [← mem_treesOn.1 (hφt q₁ h₁), ← mem_treesOn.1 (hφt q₂ h₂)]
        exact congrArg QuartetTree.taxa he
      exact speciesQuartet_injOn h1.2.1 ht (h1.2.2.trans h2.2.2.symm)
    · obtain ⟨-, h4r, her⟩ := mem_filter.1 hr
      obtain ⟨q, hq, he⟩ := exists_speciesQuartet_eq r.card_taxa h4r p
        (hpp.symm.trans (taxa_eq_of_speciesQuartet_eq h4r her))
      have hqt := mem_treesOn.1 hq
      have hqF : q ∈ F := mem_filter.2 ⟨mem_univ _, by rw [hqt]; exact h4r, he⟩
      refine ⟨q, hqF, speciesQuartet_injOn (h4φ q hqF) ?_ ((hφ q hqF).trans her.symm)⟩
      rw [mem_treesOn.1 (hφt q hqF), hqt]
  rw [hsum]
  refine sum_lt_sum_of_nonempty ⟨q₀, hq₀⟩ fun q hq => ?_
  obtain ⟨-, h4, he⟩ := mem_filter.1 hq
  refine hf q (φ q) h4 he (QuartetTree.mem_alternatives.2 ⟨mem_treesOn.1 (hφt q hq), fun h => ?_⟩)
  exact hne (Subtype.ext (by rw [← hφ q hq, h, he]))

/-- **The quartet trees on four species of the species tree are the most probable**, summed over the quartet trees of individuals of four species
mapping to it, the probability of a quartet tree that the species tree displays exceeds that of each
alternative, by `displayCF_lt_of_important` on each set of four individuals. -/
private theorem speciesWeight_displayCF_lt {σ : SpeciesTree S} {m : R → S}
    (hm : Function.Surjective m) {p p' : QuartetTree S} (hp : Displays (unroot σ.clusters) p)
    (hp' : p' ∈ p.alternatives) :
    speciesWeight m (displayCF (σ.rootedDist m) unroot) p' <
      speciesWeight m (displayCF (σ.rootedDist m) unroot) p := by
  refine speciesWeight_lt hm hp' fun q r h4 he hr => displayCF_lt_of_important hm ?_ hr
  rw [displays_extend_iff h4]
  have : (⟨speciesQuartet m q, isQuartetTree_speciesQuartet h4⟩ : QuartetTree S) = p :=
    Subtype.ext he
  rw [this]
  exact hp

/-- **The unique maximum, from the margins** (Mirarab et al. 2014, proof of Theorem 2, as
`Astral.score_lt_of_margin`, for any weights of the quartet trees). If each quartet tree of a binary
tree `T*` is heavier than either of its alternatives, then `T*` has a larger total weight of
displayed quartet trees than every other binary tree. -/
private theorem quartetSupport_lt_of_margin {Tstar : Finset (Finset S)} (hTs : IsBinaryTree Tstar)
    {W : QuartetTree S → ℝ}
    (hmar : ∀ s r : QuartetTree S, Displays Tstar s → r ∈ s.alternatives → W r < W s)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) (hne : T ≠ Tstar) :
    quartetSupport W T < quartetSupport W Tstar := by
  have hUs := hTs.isUnrootedTree
  have hU := hT.isUnrootedTree
  -- the quartet tree of `T*` on the four species of `q`
  let star : QuartetTree S → QuartetTree S := fun q => (hTs.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays Tstar (star q) := fun q =>
    (hTs.exists_displays q.card_taxa).choose_spec
  have hle : ∀ q, Displays T q → W q ≤ W (star q) := fun q _ => by
    by_cases h : q = star q
    · rw [← h]
    · exact (hmar (star q) q (hstar q).2 (QuartetTree.mem_alternatives.2
        ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)).le
  -- `T` misses a quartet tree of `T*`
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays Tstar q := by
    by_contra hno
    push Not at hno
    exact hne (Astral.eq_of_forall_displays hT hTs hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), W q
      < ∑ q ∈ univ.filter (fun q => Displays T q), W (star q) := by
        refine sum_lt_sum (fun q hq => hle q (mem_filter.1 hq).2)
          ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩, ?_⟩
        exact hmar (star q₀) q₀ (hstar q₀).2 (QuartetTree.mem_alternatives.2
          ⟨(mem_treesOn.1 (hstar q₀).1).symm, hq₀s⟩)
    _ = ∑ q ∈ univ.filter (fun q => Displays Tstar q), W q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-! ### Almost surely, for all large numbers of genes -/

/-- The weight of a quartet tree among the first `k` complete gene trees: the number of them that
display it. -/
private theorem geneWeight_geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset R)) (k : ℕ) (ω : Ω)
    (q : QuartetTree R) :
    geneWeight (allLeaves R k) (geneTrees G k ω) q =
      (#((range k).filter fun i => Displays (unroot (G i ω)) q) : ℝ) := by
  unfold geneWeight allLeaves geneTrees
  simp only [subset_univ, true_and]
  congr 1
  rw [card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if Displays (unroot (G i ω)) q then 1 else 0) k

/-- **The unique maximum, almost surely for all large `k`** (Mirarab et al. 2014, proof of
Theorem 2, through the extended tree). Almost surely, every gene tree is an unrooted tree on the
individuals, and, for all large `k`, the quartet score of the unrooted species tree is larger than
that of every other binary species tree. The trivial quartets do not change the difference of two
scores (`quartetScore_sub`); the important part is the total weight of the displayed quartet trees
on four species (`importantScore_eq_sum`, `displays_extend_iff`); by the strong law of large numbers
on the extended tree (`isMultiSample_iff`), the weights divided by `k` converge to the
probabilities, under which the species tree's quartet trees are the heaviest
(`speciesWeight_displayCF_lt`). -/
private theorem ae_eventually_unique_max {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    ∀ᵐ ω ∂P, (∀ i, IsUnrootedTree (unroot (G i ω))) ∧
      ∀ᶠ k in atTop, ∀ T : Finset (Finset S), IsBinaryTree T → T ≠ unroot σ.clusters →
        quartetScore m (allLeaves R k) (geneTrees G k ω) T <
          quartetScore m (allLeaves R k) (geneTrees G k ω) (unroot σ.clusters) := by
  have hG' := (isMultiSample_iff σ hm P G).1 hG
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  have hall : ∀ᵐ ω ∂P, ∀ q : QuartetTree R, Tendsto (fun k : ℕ =>
      (#((range k).filter fun i => Displays (unroot (G i ω)) q) : ℝ) / k) atTop
        (𝓝 (displayCF (σ.rootedDist m) unroot q)) := by
    refine ae_all_iff.2 fun q => ?_
    have h := External.Mirarab2014.ae_tendsto_freq hG' (fun g => Displays (unroot g) q)
    have hc : (∑ g, if Displays (unroot g) q then (σ.extend m hm).rootedDist id g else 0) =
        displayCF (σ.rootedDist m) unroot q := by
      unfold displayCF
      simp_rw [External.Allman2011.rootedDist_extend σ hm]
    rw [hc] at h
    exact h
  filter_upwards [Astral.ae_isBinaryHierarchy hG', hall] with ω hH hω
  refine ⟨fun i => ⟨G i ω, (hH i).1, rfl⟩, ?_⟩
  -- the weights of the quartet trees on four species, divided by `k`, converge
  have hlim : ∀ p : QuartetTree S, Tendsto (fun k : ℕ =>
      speciesWeight m (geneWeight (allLeaves R k) (geneTrees G k ω)) p / k) atTop
        (𝓝 (speciesWeight m (displayCF (σ.rootedDist m) unroot) p)) := by
    intro p
    unfold speciesWeight
    simp_rw [sum_div]
    refine tendsto_finsetSum _ fun q _ => ?_
    by_cases hq : #(q.taxa.image m) = 4 ∧ speciesQuartet m q = p.val
    · simp only [ite_eq_left hq, geneWeight_geneTrees]
      exact hω q
    · simp only [ite_eq_right hq, zero_div]
      exact tendsto_const_nhds
  -- the margins
  have hmargin : ∀ᶠ k in atTop, ∀ p p' : QuartetTree S, Displays (unroot σ.clusters) p →
      p' ∈ p.alternatives → speciesWeight m (geneWeight (allLeaves R k) (geneTrees G k ω)) p' <
        speciesWeight m (geneWeight (allLeaves R k) (geneTrees G k ω)) p := by
    refine eventually_all.2 fun p => eventually_all.2 fun p' => ?_
    by_cases hp : Displays (unroot σ.clusters) p
    · by_cases hp' : p' ∈ p.alternatives
      · have hlt := speciesWeight_displayCF_lt hm hp hp'
        have hev := ((hlim p).sub (hlim p')).eventually (lt_mem_nhds (sub_pos.2 hlt))
        filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
        intro _ _
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
        rw [← sub_div, div_pos_iff_of_pos_right hkpos, sub_pos] at hk
        exact hk
      · exact Eventually.of_forall fun _ _ h => absurd h hp'
    · exact Eventually.of_forall fun _ h => absurd h hp
  filter_upwards [hmargin] with k hk
  intro T hT hne
  have h𝒯 : ∀ i, IsTreeOn (allLeaves R k i) (geneTrees G k ω i) := fun i =>
    isTreeOn_univ_iff.2 ⟨G i ω, (hH i).1, rfl⟩
  have himp : ∀ T', IsBinaryTree T' → (importantScore m (allLeaves R k) (geneTrees G k ω) T' : ℝ) =
      quartetSupport (speciesWeight m (geneWeight (allLeaves R k) (geneTrees G k ω))) T' :=
    fun T' hT' => by rw [importantScore_eq_sum m _ _ h𝒯 hT', sum_four_eq_quartetSupport]
  have hlt := quartetSupport_lt_of_margin hTs hk hT hne
  rw [← himp T hT, ← himp _ hTs] at hlt
  have hlt' : importantScore m (allLeaves R k) (geneTrees G k ω) T <
      importantScore m (allLeaves R k) (geneTrees G k ω) (unroot σ.clusters) := by
    exact_mod_cast hlt
  have hsub := quartetScore_sub m (allLeaves R k) (geneTrees G k ω) hT.isUnrootedTree
    hTs.isUnrootedTree
  omega

/-- **The unique maximum** (`sec2.2:consistency`, Section 2.2, by the argument of Mirarab et al. 2014,
Theorem 2). With probability tending to `1` as the number of genes grows, the quartet score of the
unrooted species tree is larger than that of every other binary species tree. -/
theorem unique_max {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ T : Finset (Finset S), IsBinaryTree T → T ≠ unroot σ.clusters →
      quartetScore m (allLeaves R k) (geneTrees G k ω) T <
        quartetScore m (allLeaves R k) (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) := by
  refine External.Mirarab2014.tendsto_measure_of_ae_eventually ?_
  filter_upwards [ae_eventually_unique_max hσ hm hG] with ω hω
  exact hω.2

/-- **ASTRAL-multi is statistically consistent** (`sec2.2:consistency`, Section 2.2). With
probability tending to `1` as the number of genes grows, for every search space whose clusters
contain all or none of the individuals of each species, closed under complement and holding the
lifted bipartitions of the species tree, ASTRAL-multi returns a tree, and every tree that it can
return is the extended tree of the unrooted species tree. -/
theorem consistency {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (lift m) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  refine External.Mirarab2014.tendsto_measure_of_ae_eventually ?_
  filter_upwards [ae_eventually_unique_max hσ hm hG] with ω hω
  filter_upwards [hω.2] with k hk
  intro 𝒞 h𝒞 hc hs𝒞
  have h𝒯 : ∀ i, IsTreeOn (allLeaves R k i) (geneTrees G k ω i) := fun i =>
    isTreeOn_univ_iff.2 (hω.1 i)
  obtain ⟨hex, hopt⟩ := dp_optimal m hm (allLeaves R k) (geneTrees G k ω) h𝒯 h𝒞 hc ⟨_, hTs, hs𝒞⟩
  refine ⟨hex, fun U hU => ?_⟩
  obtain ⟨T, hT, -, rfl, -, hmax⟩ := hopt U hU
  -- the output's species tree has the largest score, so it is the species tree
  by_cases hne : T = unroot σ.clusters
  · rw [hne]
  · have h1 := hk T hT hne
    have h2 := hmax _ hTs hs𝒞
    omega

/-- **The exact version is statistically consistent** (`sec2.2:consistency`, Section 2.2): with all
the bipartitions that respect the species as the search space. -/
theorem consistency_exact {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω |
      (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m (allSpeciesClosed m) U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m (allSpeciesClosed m) U →
        U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  -- the species-closed sets form a search space that holds the lifted sides of the species tree
  have h𝒞 : ∀ A ∈ allSpeciesClosed m, IsSpeciesClosed m A := fun A hA =>
    (mem_filter.1 hA).2.2.2
  have hc : ∀ A ∈ allSpeciesClosed m, Aᶜ ∈ allSpeciesClosed m := by
    intro A hA
    obtain ⟨-, hne, hu, hcl⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_, hcl.compl⟩
    · rw [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]
      exact hu
    · rw [Ne, compl_eq_univ_iff]
      exact hne.ne_empty
  have hs𝒞 : (unroot σ.clusters).image (lift m) ⊆ allSpeciesClosed m := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
    have hBne : B.Nonempty ∧ B ≠ univ := by
      rcases mem_unroot.1 hB with ⟨hBH, hBu⟩ | ⟨hBH, hBu⟩
      · exact ⟨σ.nonempty_of_mem B hBH, hBu⟩
      · refine ⟨?_, fun h => ?_⟩
        · rw [← ne_empty_iff_nonempty, Ne, ← compl_eq_univ_iff]
          exact hBu
        · have := σ.nonempty_of_mem _ hBH
          rw [h, compl_univ] at this
          exact not_nonempty_empty this
    refine mem_filter.2 ⟨mem_univ _, (lift_nonempty_iff hm).2 hBne.1,
      fun h => hBne.2 ((lift_eq_univ_iff hm).1 h), isSpeciesClosed_lift m B⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (consistency hσ hm hG) tendsto_const_nhds
    (fun k => measure_mono fun ω hω => hω _ h𝒞 hc hs𝒞) (fun k => prob_le_one)

end AstralMulti
