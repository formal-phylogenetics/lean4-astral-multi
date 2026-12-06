module

public import Phylogenetics.MSC.MultiSample
public import Allman2011.Model

/-!
# Allman, Degnan, Rhodes 2011: several lineages per taxon, through the extended species tree

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862, proof
of Corollary 10: "a coalescent process on the extended species tree with one sample per leaf leads
to exactly the same distribution of topological gene trees as the multiple-sample process on the
original species tree". Allman et al. use it after marginalizing to at most two lineages per taxon,
so that their extended tree is binary. Their earlier paper (E. S. Allman, J. H. Degnan,
J. A. Rhodes, *Determining species tree topologies from clade probabilities under the coalescent*,
J. Theor. Biol. 289 (2011) 96-106, Section 2) defines the extended tree with a polytomy under each
taxon and asserts the identity for any number of lineages ("One readily checks that the probability
of such a gene tree under the multispecies coalescent on the extended species tree is exactly the
same as the probability of the gene tree under a multiple individual sampling scheme"); Rabiee et
al. 2019 (Section 2.2) use it in that form.

`Phylogenetics.SpeciesTree.extend` builds the extended tree for any sampling map, polytomies
included; `Phylogenetics.SpeciesTree.rootedDist_extend` proves the identity with at most two
lineages per taxon. `rootedDist_extend` here proves it for any number, by the same argument: a
lineage alone on the pendant edge of an individual cannot coalesce, so the forest entering the
population above `m⁻¹(s)` is the forest of the singletons of `m⁻¹(s)`, as in the multiple-sample
process.

The proof is by induction on the clusters of `σ`. At a cluster `A` with at least two taxa, the
children of `s⁻¹(A)` in the extended tree are the preimages of the children of `A`, and the edge
above `s⁻¹(A)` has the length of the edge above `A`. At a leaf `{x}` with one lineage `l`,
`s⁻¹({x}) = {l}` is a leaf of the extended tree. At a leaf `{x}` with several lineages, the children
of `s⁻¹({x})` are the singletons `{l}` of its lineages, each of which leaves its population as the
forest `{{l}}` with probability `1`; their union, the forest entering the population above
`s⁻¹({x})`, is the forest of the singletons of `s⁻¹({x})`, the forest that enters the population
above `{x}` in the multiple-sample process. The argument is adapted from lean4-phylogenetics'
`Phylogenetics/MSC/MultiSample.lean` (Apache-2.0).
-/

@[expose] public noncomputable section

namespace External.Allman2011

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### Preimages of clusters under the sampling map -/

omit [Fintype X] in
private lemma ext_mem_extendClusters {H : Finset (Finset X)} (s : L → X) {A : Finset X}
    (hA : A ∈ H) : (univ.filter fun l => s l ∈ A) ∈ extendClusters H s :=
  mem_union_left _ (mem_image_of_mem _ hA)

omit [DecidableEq L] in
private lemma ext_pre_univ (s : L → X) :
    (univ.filter fun l => s l ∈ (univ : Finset X)) = univ :=
  filter_true_of_mem fun _ _ => mem_univ _

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_singleton (s : L → X) (x : X) :
    (univ.filter fun l => s l ∈ ({x} : Finset X)) = univ.filter fun l => s l = x := by
  simp only [mem_singleton]

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_mono (s : L → X) {A B : Finset X} (h : A ⊆ B) :
    (univ.filter fun l => s l ∈ A) ⊆ univ.filter fun l => s l ∈ B :=
  fun l hl => mem_filter.2 ⟨mem_univ l, h (mem_filter.1 hl).2⟩

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_subset_pre {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    (univ.filter fun l => s l ∈ A) ⊆ (univ.filter fun l => s l ∈ B) ↔ A ⊆ B := by
  refine ⟨fun h x hx => ?_, ext_pre_mono s⟩
  obtain ⟨l, rfl⟩ := hs x
  exact (mem_filter.1 (h (mem_filter.2 ⟨mem_univ l, hx⟩))).2

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_inj {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    (univ.filter fun l => s l ∈ A) = (univ.filter fun l => s l ∈ B) ↔ A = B := by
  refine ⟨fun h => subset_antisymm ?_ ?_, fun h => h ▸ rfl⟩
  · exact (ext_pre_subset_pre hs).1 h.le
  · exact (ext_pre_subset_pre hs).1 h.ge

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_ssubset_pre {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    (univ.filter fun l => s l ∈ A) ⊂ (univ.filter fun l => s l ∈ B) ↔ A ⊂ B := by
  rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne, ext_pre_subset_pre hs, Ne, Ne,
    ext_pre_inj hs]

omit [DecidableEq L] in
private lemma ext_pre_ne_univ {s : L → X} (hs : Function.Surjective s) {A : Finset X}
    (hA : A ≠ univ) : (univ.filter fun l => s l ∈ A) ≠ univ :=
  fun h => hA ((ext_pre_inj hs).1 (h.trans (ext_pre_univ s).symm))

omit [Fintype X] [DecidableEq L] in
private lemma ext_pre_nonempty {s : L → X} (hs : Function.Surjective s) {A : Finset X}
    (hA : A.Nonempty) : (univ.filter fun l => s l ∈ A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨l, rfl⟩ := hs x
  exact ⟨l, mem_filter.2 ⟨mem_univ l, hx⟩⟩

omit [Fintype X] [DecidableEq L] in
private lemma ext_card_le_card_pre {s : L → X} (hs : Function.Surjective s) (A : Finset X) :
    #A ≤ #(univ.filter fun l => s l ∈ A) := by
  refine (card_le_card (t := (univ.filter fun l => s l ∈ A).image s) fun x hx => ?_).trans
    card_image_le
  obtain ⟨l, rfl⟩ := hs x
  exact mem_image_of_mem s (mem_filter.2 ⟨mem_univ l, hx⟩)

omit [Fintype X] in
private lemma ext_sampledForest_pre (s : L → X) (A : Finset X) :
    sampledForest s A = sampledForest id (univ.filter fun l => s l ∈ A) := by
  unfold sampledForest
  congr 1
  ext l
  simp

/-! ### The populations and the children of the extended tree -/

/-- The edge above the preimage of a cluster with at least two lineages keeps its length. -/
private lemma ext_extendLength_pre (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {A : Finset X} (hA : A ∈ σ.clusters)
    (h2 : 2 ≤ #(univ.filter fun l => s l ∈ A)) :
    σ.extendLength s (univ.filter fun l => s l ∈ A) = σ.length A := by
  unfold SpeciesTree.extendLength
  have h : ∃ A' ∈ σ.clusters, (univ.filter fun l => s l ∈ A') =
      (univ.filter fun l => s l ∈ A) ∧ 2 ≤ #(univ.filter fun l => s l ∈ A) := ⟨A, hA, rfl, h2⟩
  rw [dite_eq_left h, (ext_pre_inj hs).1 h.choose_spec.2.1]

/-- The population above the preimage of a cluster with at least two lineages is the population
above the cluster. -/
private lemma ext_populationKernel_pre (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {A : Finset X} (hA : A ∈ σ.clusters)
    (h2 : 2 ≤ #(univ.filter fun l => s l ∈ A)) :
    populationKernel (L := L) σ.length A =
      populationKernel (σ.extendLength s) (univ.filter fun l => s l ∈ A) := by
  unfold populationKernel
  by_cases hAu : A = univ
  · subst hAu
    rw [ite_eq_left rfl, ite_eq_left (ext_pre_univ s)]
  · rw [ite_eq_right hAu, ite_eq_right (ext_pre_ne_univ hs hAu),
      ext_extendLength_pre σ hs hA h2]

/-- The children of the preimage of a cluster with at least two taxa are the preimages of its
children. -/
private lemma ext_childClusters_pre (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {A : Finset X} (h2 : 2 ≤ #A) :
    childClusters (extendClusters σ.clusters s) (univ.filter fun l => s l ∈ A) =
      (childClusters σ.clusters A).image fun B => univ.filter fun l => s l ∈ B := by
  ext C
  rw [mem_image]
  constructor
  · intro hC
    obtain ⟨hCE, hCA, hmax⟩ := mem_childClusters.1 hC
    rcases mem_union.1 hCE with hCE | hCE
    · obtain ⟨D, hD, rfl⟩ := mem_image.1 hCE
      refine ⟨D, mem_childClusters.2 ⟨hD, (ext_pre_ssubset_pre hs).1 hCA,
        fun D' hD' hDD' hD'A => ?_⟩, rfl⟩
      exact hmax _ (ext_mem_extendClusters s hD') ((ext_pre_ssubset_pre hs).2 hDD')
        ((ext_pre_ssubset_pre hs).2 hD'A)
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hCE
      have hl : s l ∈ A := (mem_filter.1 (hCA.subset (mem_singleton_self l))).2
      obtain ⟨B, hB, hlB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hl
      refine ⟨B, hB, ?_⟩
      have hsub : {l} ⊆ univ.filter fun l => s l ∈ B :=
        singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ _, hlB⟩)
      rcases hsub.eq_or_ssubset with h | h
      · exact h.symm
      · exact absurd ((ext_pre_ssubset_pre hs).2 (mem_childClusters.1 hB).2.1)
          (hmax _ (ext_mem_extendClusters s (mem_childClusters.1 hB).1) h)
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hBH, hBA, hmax⟩ := mem_childClusters.1 hB
    refine mem_childClusters.2 ⟨ext_mem_extendClusters s hBH, (ext_pre_ssubset_pre hs).2 hBA,
      fun C hC hBC hCA => ?_⟩
    rcases mem_union.1 hC with hC | hC
    · obtain ⟨D, hD, rfl⟩ := mem_image.1 hC
      exact hmax D hD ((ext_pre_ssubset_pre hs).1 hBC) ((ext_pre_ssubset_pre hs).1 hCA)
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hC
      rw [ssubset_singleton_iff] at hBC
      exact (ext_pre_nonempty hs (σ.nonempty_of_mem B hBH)).ne_empty hBC

omit [DecidableEq L] in
/-- No cluster of the extended tree is the preimage of a cluster strictly inside a leaf `{x}`. -/
private lemma ext_not_pre_ssubset_singleton (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {D : Finset X} (hD : D ∈ σ.clusters) (x : X) :
    ¬ (univ.filter fun l => s l ∈ D) ⊂ univ.filter fun l => s l = x := by
  rw [← ext_pre_singleton s x, ext_pre_ssubset_pre hs, ssubset_singleton_iff]
  exact (σ.nonempty_of_mem D hD).ne_empty

/-- The children of the preimage `s⁻¹({x})` of a taxon with at least two lineages are the
singletons of its lineages. -/
private lemma ext_childClusters_pre_singleton (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {x : X} (h2 : 2 ≤ #(univ.filter fun l => s l = x)) :
    childClusters (extendClusters σ.clusters s) (univ.filter fun l => s l = x) =
      (univ.filter fun l => s l = x).image fun l => {l} := by
  ext C
  rw [mem_image]
  constructor
  · intro hC
    obtain ⟨hCE, hCP, -⟩ := mem_childClusters.1 hC
    rcases mem_union.1 hCE with hCE | hCE
    · obtain ⟨D, hD, rfl⟩ := mem_image.1 hCE
      exact absurd hCP (ext_not_pre_ssubset_singleton σ hs hD x)
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hCE
      exact ⟨l, hCP.subset (mem_singleton_self l), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine mem_childClusters.2 ⟨σ.extend_singleton_mem s l,
      (singleton_subset_iff.2 hl).ssubset_of_ne fun h => ?_, fun D hD hlD hDP => ?_⟩
    · have := congrArg card h
      rw [card_singleton] at this
      omega
    · rcases mem_union.1 hD with hD | hD
      · obtain ⟨A', hA', rfl⟩ := mem_image.1 hD
        exact ext_not_pre_ssubset_singleton σ hs hA' x hDP
      · obtain ⟨l', -, rfl⟩ := mem_image.1 hD
        exact (singleton_nonempty l).ne_empty (ssubset_singleton_iff.1 hlD)

/-- Reindexing a sum over the functions on a finset along an equivalence. -/
private lemma ext_sum_pi_equiv {ι κ α : Type*} [Fintype α] [DecidableEq ι] [DecidableEq κ]
    {S : Finset ι} {T : Finset κ} (e : S ≃ T) (g : (T → α) → ℝ) :
    ∑ f : T → α, g f = ∑ f : S → α, g (fun C => f (e.symm C)) :=
  (Fintype.sum_equiv (e.arrowCongr (Equiv.refl α)) _ _ fun _ => rfl).symm

/-- The multispecies coalescent below a cluster `A` is the multispecies coalescent below `s⁻¹(A)`
in the extended species tree, with one lineage per leaf. -/
private lemma ext_forestDist_extend (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) {A : Finset X} (hA : A ∈ σ.clusters) (G : Finset (Finset L)) :
    forestDist σ.clusters σ.length s A G =
      forestDist (extendClusters σ.clusters s) (σ.extendLength s) id
        (univ.filter fun l => s l ∈ A) G := by
  have hE : IsHierarchy (extendClusters σ.clusters s) := (σ.extend s hs).isHierarchy
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  obtain ⟨x, hx⟩ := σ.nonempty_of_mem A hA
  rcases Nat.lt_or_ge 1 #A with hA2 | hA1
  · -- an internal node: the children of `s⁻¹(A)` are the preimages of the children of `A`
    have hpre2 : 2 ≤ #(univ.filter fun l => s l ∈ A) :=
      (show 2 ≤ #A from hA2).trans (ext_card_le_card_pre hs A)
    have hch := ext_childClusters_pre σ hs (show 2 ≤ #A from hA2)
    have hmem : ∀ B : childClusters σ.clusters A,
        (univ.filter fun l => s l ∈ (B : Finset X)) ∈
          childClusters (extendClusters σ.clusters s) (univ.filter fun l => s l ∈ A) :=
      fun B => hch ▸ mem_image_of_mem _ B.2
    let e : childClusters σ.clusters A ≃
        childClusters (extendClusters σ.clusters s) (univ.filter fun l => s l ∈ A) :=
      Equiv.ofBijective (fun B => ⟨_, hmem B⟩)
        ⟨fun B B' h => Subtype.ext ((ext_pre_inj hs).1 (congrArg Subtype.val h)), fun C => by
          have hC : (C : Finset L) ∈
              (childClusters σ.clusters A).image fun B => univ.filter fun l => s l ∈ B := by
            rw [← hch]
            exact C.2
          obtain ⟨B, hB, hBC⟩ := mem_image.1 hC
          exact ⟨⟨B, hB⟩, Subtype.ext hBC⟩⟩
    have he : ∀ B, ((e B : Finset L)) = univ.filter fun l => s l ∈ (B : Finset X) := fun _ => rfl
    rw [forestDist.eq_1 σ.clusters σ.length, forestDist.eq_1 (extendClusters σ.clusters s),
      ext_sum_pi_equiv e]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    · refine Fintype.prod_equiv e _ _ fun B => ?_
      dsimp only
      rw [e.symm_apply_apply, he,
        ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1]
    · rw [ext_populationKernel_pre σ hs hA hpre2, ext_sampledForest_pre s A]
      congr 2
      refine le_antisymm (Finset.sup_le fun B _ => ?_) (Finset.sup_le fun C _ => ?_)
      · have := Finset.le_sup (f := fun C => g (e.symm C)) (mem_univ (e B))
        simpa using this
      · exact Finset.le_sup (mem_univ _)
  · -- a leaf `{x}`
    have hAx : A = {x} :=
      eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 hA1 y hy x hx⟩
    subst hAx
    have hx1 : 1 ≤ #(univ.filter fun l => s l = x) := by
      obtain ⟨l, hl⟩ := hs x
      exact card_pos.2 ⟨l, mem_filter.2 ⟨mem_univ l, hl⟩⟩
    rcases hx1.eq_or_lt with h1 | h2
    · -- one lineage `l`: `s⁻¹({x}) = {l}` is a leaf of the extended tree
      obtain ⟨l, hl⟩ := card_eq_one.1 h1.symm
      rw [forestDist_singleton_of_card_le_one σ.isHierarchy σ.length h1.symm.le,
        ext_pre_singleton, hl, forestDist_id_singleton hE, ext_sampledForest_pre s {x},
        ext_pre_singleton, hl]
      congr 2
      ext C
      simp [sampledForest, eq_comm]
    · -- several lineages: each leaves its pendant edge alone, as its singleton
      have h2 : 2 ≤ #(univ.filter fun l => s l = x) := h2
      have hch := ext_childClusters_pre_singleton σ hs h2
      rw [forestDist_of_childClusters_eq_empty (σ.isHierarchy.childClusters_singleton x),
        ext_populationKernel_pre σ hs hA (by rw [ext_pre_singleton]; exact h2),
        ext_sampledForest_pre s {x}, ext_pre_singleton,
        forestDist.eq_1 (extendClusters σ.clusters s)]
      have hprod : ∀ f : childClusters (extendClusters σ.clusters s)
          (univ.filter fun l => s l = x) → Finset (Finset L),
          (∏ C : childClusters (extendClusters σ.clusters s) (univ.filter fun l => s l = x),
            forestDist (extendClusters σ.clusters s) (σ.extendLength s) id C (f C)) =
            if f = fun C : childClusters (extendClusters σ.clusters s)
              (univ.filter fun l => s l = x) => {(C : Finset L)} then 1 else 0 := by
        intro f
        have hC : ∀ C : childClusters (extendClusters σ.clusters s)
            (univ.filter fun l => s l = x),
            forestDist (extendClusters σ.clusters s) (σ.extendLength s) id C (f C) =
              if f C = {(C : Finset L)} then 1 else 0 := by
          intro C
          have hCm : (C : Finset L) ∈ (univ.filter fun l => s l = x).image fun l => {l} :=
            hch ▸ C.2
          obtain ⟨l, -, hl⟩ := mem_image.1 hCm
          rw [← hl, forestDist_id_singleton hE]
        simp_rw [hC]
        rw [Fintype.prod_ite_zero, prod_const_one]
        simp only [funext_iff]
      simp_rw [hprod, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
      congr 1
      rw [univ_eq_attach, sup_attach _ fun C => ({C} : Finset (Finset L)), sup_singleton_eq_self,
        hch, ← sampledForest_id, union_self]

/-- **The extended species tree** (`allman2011:cor:intra`, Allman, Degnan, Rhodes 2011, proof of
Corollary 10, for any number of lineages per taxon). The multispecies coalescent on `σ` with the
lineages `L` sampled through a surjection `s : L → X` is the coalescent with one lineage per leaf
on the extended species tree. -/
theorem rootedDist_extend (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (G : Finset (Finset L)) : σ.rootedDist s G = (σ.extend s hs).rootedDist id G := by
  unfold SpeciesTree.rootedDist
  rw [ext_forestDist_extend σ hs σ.univ_mem G, ext_pre_univ]
  rfl

/-- The same for unrooted gene trees. -/
theorem unrootedDist_extend (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (T : Finset (Finset L)) : σ.unrootedDist s T = (σ.extend s hs).unrootedDist id T := by
  unfold SpeciesTree.unrootedDist
  exact Finset.sum_congr rfl fun G _ => by rw [rootedDist_extend σ hs G]

end External.Allman2011
