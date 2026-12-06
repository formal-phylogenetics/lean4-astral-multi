module

public import AstralMulti.Consistency
public import AstralMulti.SearchSpace
import Phylogenetics.Tree.Detach

/-!
# Statistical consistency of the default mode

Rabiee, Sayyari, Mirarab 2019, Section 2.4: "for each gene tree `tᵢ`, we create 100 singly-labeled
gene trees `t'_{i,0} … t'_{i,99}` by randomly choosing one individual from each species, taking the
induced tree, and renaming leaves from `R` to `S` using the mapping `m`. Then, we compute the greedy
consensus of `t'_{i,1} … t'_{i,100}`, which will be labeled by `S`, and we extend it (just like
building an extended species tree) to get the tree `t''ᵢ` on leaf-set `R`. We proceed to build the
set `X` using the usual ASTRAL-III approach with `t''₁ … t''_k` as input", and "we repeat the entire
process for `r` rounds". Section 2.2 argues that ASTRAL-multi is statistically consistent by "the
same argument used to prove ASTRAL statistically consistent for the single individual datasets
(Mirarab et al., 2014)", whose Theorem 2 covers ASTRAL's default mode: with probability tending to
one, some gene tree has the topology of the species tree, so that the search space holds its
bipartitions. Legried et al. (2021) and Hill, Legried, Roch (2022) argue in this way for the default
version of ASTRAL-multi.

The argument for the search space of Section 2.4: a binary refinement of the extended species tree
has positive probability as a gene tree (`isMultiSample_iff`, `Phylogenetics.geneTreeDist_pos`), so
with probability tending to one some gene tree is one; every tree that it induces on one individual
per species is the species tree (`subsample_eq_of_extend_subset`); the greedy consensus of copies of
one tree is that tree (`isGreedyConsensus_const`); the search space then holds the lifted sides of
the species tree, and `consistency` applies.

## Conventions

* The greedy consensus of trees `𝒮 j` on the species, given by the sides of their splits, takes the
  sides of the trees in an order of nonincreasing frequency (`sideCount`), ties broken in any order,
  and adds each side, with its complement, when it is compatible with all the sides already added
  (`greedyStep`). `IsGreedyConsensus 𝒮 C` says that `C` is the result for one such order.
* In round `j`, the `t`-th singly-labeled tree of gene `i` is induced by the choice `c i j t` of one
  individual of each species (`subsample`), and `C i j` is the greedy consensus of these trees for
  `t < n` (the paper's `n = 100`). The paper chooses the individuals at random; the statements hold
  for every choice.
* The search space holds the allowed clusters of the extended consensus trees of all the genes and
  rounds (`extendedSearchSpace`, indexed by `Fin (k * r)` through `finProdFinEquiv`), and the sets
  that ASTRAL-III's heuristics add, as long as they contain all or none of the individuals of each
  species and come with their complements.

The positive probability of a gene tree and its almost sure appearance among the gene trees are
adapted from lean4-astral's `Astral.pos_prob_matching` and `Astral.ae_eventually_gene_tree` (commit
`c111153`, Apache-2.0), for any binary gene tree.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-! ### The greedy consensus -/

/-- The frequency of a side `A` among the trees `𝒮 j`: the number of them that have it. -/
def sideCount {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) (A : Finset S) : ℕ :=
  #(univ.filter fun j => A ∈ 𝒮 j)

/-- A step of the greedy consensus: the side `A` is added, with its complement, to the sides `acc`
already added when it is compatible with each of them. -/
def greedyStep (acc : Finset (Finset S)) (A : Finset S) : Finset (Finset S) :=
  if ∀ B ∈ acc, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ then insert Aᶜ (insert A acc) else acc

/-- **The greedy consensus** (Section 2.4) of trees `𝒮 j` on the species, given by the sides of
their splits: `C` is obtained by taking the sides of the trees, each once, in an order of
nonincreasing frequency, ties broken in any order, and adding each side with its complement when it
is compatible with all the sides already added. -/
def IsGreedyConsensus {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) (C : Finset (Finset S)) : Prop :=
  ∃ ℓ : List (Finset S), ℓ.Nodup ∧ (∀ A, A ∈ ℓ ↔ ∃ j, A ∈ 𝒮 j) ∧
    ℓ.Pairwise (fun A B => sideCount 𝒮 B ≤ sideCount 𝒮 A) ∧ C = ℓ.foldl greedyStep ∅

/-- Greedy consensus trees exist: the sides of the trees sorted by nonincreasing frequency give
one. -/
theorem exists_isGreedyConsensus {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) :
    ∃ C, IsGreedyConsensus 𝒮 C := by
  let le : Finset S → Finset S → Bool := fun A B => decide (sideCount 𝒮 B ≤ sideCount 𝒮 A)
  have hperm := List.mergeSort_perm (univ.biUnion 𝒮).toList le
  refine ⟨_, _, hperm.nodup_iff.2 (nodup_toList _), fun A => ?_, ?_, rfl⟩
  · rw [hperm.mem_iff, mem_toList, mem_biUnion]
    simp
  · refine (List.pairwise_mergeSort (le := le) (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp
      fun h => of_decide_eq_true h
    · simp only [le, decide_eq_true_eq] at hab hbc ⊢
      omega
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- Folding the greedy steps over sides of one unrooted tree, from sides of that tree, adds them all
with their complements: each is compatible with all the others. -/
private theorem dm_foldl_greedyStep {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    ∀ (ℓ : List (Finset S)) (acc : Finset (Finset S)), acc ⊆ T → (∀ A ∈ ℓ, A ∈ T) →
      ∀ X, X ∈ ℓ.foldl greedyStep acc ↔ X ∈ acc ∨ X ∈ ℓ ∨ Xᶜ ∈ ℓ
  | [], acc, _, _, X => by simp
  | A :: ℓ, acc, hacc, hℓ, X => by
    have hA : A ∈ T := hℓ A List.mem_cons_self
    have hstep : greedyStep acc A = insert Aᶜ (insert A acc) :=
      ite_eq_left fun B hB => hT.compatible hA (hacc hB)
    have hacc' : insert Aᶜ (insert A acc) ⊆ T := by
      intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · exact hT.compl_mem hA
      rcases mem_insert.1 hB with rfl | hB
      · exact hA
      · exact hacc hB
    rw [List.foldl_cons, hstep,
      dm_foldl_greedyStep hT ℓ _ hacc' (fun B hB => hℓ B (List.mem_cons_of_mem _ hB)) X]
    have e : X = Aᶜ ↔ Xᶜ = A := by rw [eq_compl_comm, eq_comm]
    simp only [mem_insert, List.mem_cons, e]
    tauto

/-- **The greedy consensus of copies of one tree** (Section 2.4). If the trees `𝒮 j`, at least one,
are all the same unrooted tree `T`, every greedy consensus of them is `T`: all the sides of `T` have
the same frequency, and each is compatible with all the others. -/
theorem isGreedyConsensus_const {l : ℕ} (hl : 0 < l) {𝒮 : Fin l → Finset (Finset S)}
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) (h𝒮 : ∀ j, 𝒮 j = T) {C : Finset (Finset S)}
    (hC : IsGreedyConsensus 𝒮 C) : C = T := by
  obtain ⟨ℓ, -, hmem, -, rfl⟩ := hC
  have hℓ : ∀ A, A ∈ ℓ ↔ A ∈ T := fun A => by
    rw [hmem]
    exact ⟨fun ⟨j, hj⟩ => h𝒮 j ▸ hj, fun h => ⟨⟨0, hl⟩, (h𝒮 _).symm ▸ h⟩⟩
  ext X
  rw [dm_foldl_greedyStep hT ℓ ∅ (empty_subset _) (fun A hA => (hℓ A).1 hA) X, hℓ, hℓ]
  constructor
  · rintro (h | h | h)
    · simp at h
    · exact h
    · simpa using hT.compl_mem h
  · exact fun h => Or.inr (Or.inl h)

/-! ### The trees induced by a refinement of the extended species tree -/

/-- Compatibility of two sets is preserved by complementing the first. -/
private theorem dm_compat_compl {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    Aᶜ ⊆ B ∨ B ⊆ Aᶜ ∨ Disjoint Aᶜ B ∨ Aᶜ ∪ B = univ := by
  rcases h with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ A
    · exact mem_union_right _ (h hx)
    · exact mem_union_left _ (mem_compl.2 hx)
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxA hxB => mem_compl.1 hxA (h hxB))))
  · exact Or.inr (Or.inl fun x hxB => mem_compl.2 fun hxA => disjoint_left.1 h hxA hxB)
  · refine Or.inl fun x hx => ?_
    have : x ∈ A ∪ B := h ▸ mem_univ x
    exact (mem_union.1 this).resolve_left (mem_compl.1 hx)

/-- A binary tree has no proper refinement: a set compatible with every side of a binary tree, other
than `∅` and all the taxa, is a side of it. Adding it and its complement gives an unrooted tree,
which displays only quartet trees of the binary tree, so has only its sides. -/
private theorem dm_mem_of_compatible {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsBinaryTree T) {B : Finset X} (hB : B.Nonempty)
    (hBu : B ≠ univ) (hc : ∀ A ∈ T, B ⊆ A ∨ A ⊆ B ∨ Disjoint B A ∨ B ∪ A = univ) : B ∈ T := by
  have hBc : Bᶜ.Nonempty := (compl_ne_univ_iff_nonempty Bᶜ).1 (by rwa [compl_compl])
  have hX : 2 ≤ Fintype.card X := by
    have h1 := card_pos.2 hB
    have h2 := card_pos.2 hBc
    rw [card_compl] at h2
    omega
  have hTU := hT.isUnrootedTree
  have hTs := hTU.isSplitFamily hX
  have hTT' : T ⊆ insert Bᶜ (insert B T) := (subset_insert _ _).trans (subset_insert _ _)
  have hmem : ∀ {A}, A ∈ insert Bᶜ (insert B T) ↔ A = Bᶜ ∨ A = B ∨ A ∈ T := fun {A} => by
    simp only [mem_insert]
  have hT' : IsUnrootedTree (insert Bᶜ (insert B T)) := by
    rw [isUnrootedTree_iff hX]
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_, fun x => hTT' (hTs.singleton_mem x),
      fun A hA A' hA' => ?_⟩
    · rcases hmem.1 hA with rfl | rfl | hA
      · exact hBc
      · exact hB
      · exact hTs.nonempty A hA
    · rcases hmem.1 hA with rfl | rfl | hA
      · rwa [compl_compl]
      · exact hBc
      · exact hTs.compl_nonempty A hA
    · rcases hmem.1 hA with rfl | rfl | hA
      · rw [compl_compl]
        exact hmem.2 (Or.inr (Or.inl rfl))
      · exact hmem.2 (Or.inl rfl)
      · exact hTT' (hTs.compl_mem A hA)
    · have hB' : ∀ A' ∈ insert Bᶜ (insert B T),
          B ⊆ A' ∨ A' ⊆ B ∨ Disjoint B A' ∨ B ∪ A' = univ := by
        intro A' hA'
        rcases hmem.1 hA' with h | h | hA'
        · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
          rw [h, mem_union, mem_compl]
          exact em _
        · rw [h]
          exact Or.inl subset_rfl
        · exact hc A' hA'
      have hBc' := fun A' hA' => dm_compat_compl (hB' A' hA')
      rcases hmem.1 hA with h | h | hA
      · rw [h]
        exact hBc' A' hA'
      · rw [h]
        exact hB' A' hA'
      rcases hmem.1 hA' with h' | h' | hA'
      · rw [h']
        exact compatible_symm (hBc' A (hTT' hA))
      · rw [h']
        exact compatible_symm (hB' A (hTT' hA))
      · exact hTs.compatible A hA A' hA'
  have hsub : insert Bᶜ (insert B T) ⊆ T := subset_of_forall_displays hTU hT' fun s hs => by
    obtain ⟨r, hr, hdr⟩ := hT.exists_displays s.card_taxa
    rwa [← hT'.displays_unique (Displays.mono hTT' hdr) hs (mem_treesOn.1 hr)]
  exact hsub (hmem.2 (Or.inr (Or.inl rfl)))

/-- Preimages preserve compatibility. -/
private theorem dm_compat_filter {c : S → R} {A A' : Finset R}
    (h : A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A' ∨ A ∪ A' = univ) :
    (univ.filter fun s => c s ∈ A) ⊆ univ.filter (fun s => c s ∈ A') ∨
      univ.filter (fun s => c s ∈ A') ⊆ univ.filter (fun s => c s ∈ A) ∨
      Disjoint (univ.filter fun s => c s ∈ A) (univ.filter fun s => c s ∈ A') ∨
      (univ.filter fun s => c s ∈ A) ∪ univ.filter (fun s => c s ∈ A') = univ := by
  rcases h with h | h | h | h
  · exact Or.inl (monotone_filter_right _ fun s _ hs => h hs)
  · exact Or.inr (Or.inl (monotone_filter_right _ fun s _ hs => h hs))
  · exact Or.inr (Or.inr (Or.inl (disjoint_filter.2 fun s _ h1 h2 => disjoint_left.1 h h1 h2)))
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun s => ?_)))
    have : c s ∈ A ∪ A' := h ▸ mem_univ (c s)
    simpa [mem_union] using this

/-- A side of an unrooted tree is not all the taxa. -/
private theorem dm_ne_univ {X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}
    (hT : IsUnrootedTree T) {B : Finset X} (hB : B ∈ T) : B ≠ univ := fun h => by
  have := hT.nonempty_of_mem (hT.compl_mem hB)
  rw [h, compl_univ] at this
  exact not_nonempty_empty this

/-- **The trees induced by a refinement of the extended species tree** (Section 2.4). Let `U` be an
unrooted tree on the individuals that refines the extended tree of a binary species tree `T`. For
every choice `c` of one individual of each species, the tree that `U` induces on these individuals,
renamed by `m`, is `T`. The lifted sides of `T` give back the sides of `T`; every other side of `U`
gives a set of species compatible with all the sides of `T`, which is a side of `T`, `∅` or all the
species, since `T` is binary. -/
theorem subsample_eq_of_extend_subset {m : R → S} {T : Finset (Finset S)} (hT : IsBinaryTree T)
    {U : Finset (Finset R)} (hU : IsUnrootedTree U) (hTU : extend m T ⊆ U) {c : S → R}
    (hc : ∀ s, m (c s) = s) : subsample c U = T := by
  have hm : Function.Surjective m := fun s => ⟨c s, hc s⟩
  have hTt := hT.isUnrootedTree
  have hpre : ∀ B : Finset S, (univ.filter fun s => c s ∈ lift m B) = B := fun B => by
    ext s
    simp [hc]
  have hlift : ∀ B ∈ T, lift m B ∈ U := fun B hB =>
    hTU (lift_mem_extend hm hB (hTt.nonempty_of_mem hB) (dm_ne_univ hTt hB))
  ext B
  unfold subsample
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hne, hu⟩
    refine dm_mem_of_compatible hT hne hu fun B' hB' => ?_
    have key := dm_compat_filter (c := c) (hU.compatible hA (hlift B' hB'))
    rwa [hpre B'] at key
  · intro hB
    exact ⟨⟨lift m B, hlift B hB, hpre B⟩, hTt.nonempty_of_mem hB, dm_ne_univ hTt hB⟩

/-! ### A gene tree refining the extended species tree -/

/-- Every unrooted tree has a binary refinement: a refinement with the most sides is binary. -/
private theorem dm_exists_binary_refinement {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsUnrootedTree T) : ∃ U, IsBinaryTree U ∧ T ⊆ U := by
  obtain ⟨U, hU, hUmax⟩ := (univ.filter fun U : Finset (Finset X) =>
      IsUnrootedTree U ∧ T ⊆ U).exists_max_image card
    ⟨T, mem_filter.2 ⟨mem_univ _, hT, subset_refl _⟩⟩
  obtain ⟨-, hUt, hTU⟩ := mem_filter.1 hU
  refine ⟨U, ?_, hTU⟩
  by_contra hb
  obtain ⟨U', hU't, hss⟩ := exists_ssubset_of_not_isBinaryTree hUt hb
  exact absurd (hUmax U' (mem_filter.2 ⟨mem_univ _, hU't, hTU.trans hss.subset⟩))
    (not_le.2 (card_lt_card hss))

/-- The topology of a binary rooted tree on the leaves of a species tree has positive probability as
a gene tree (as `Astral.pos_prob_matching`, for any binary rooted tree). -/
private theorem dm_pos_prob {X : Type*} [Fintype X] [DecidableEq X] (τ : SpeciesTree X)
    {G₀ : Finset (Finset X)} (hG₀ : IsBinaryHierarchy G₀) :
    0 < ∑ g, if unroot g = unroot G₀ then τ.rootedDist id g else 0 := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ := τ.nonempty_of_mem univ τ.univ_mem
    exact ⟨x⟩
  have hnn : ∀ g, 0 ≤ (if unroot g = unroot G₀ then τ.rootedDist id g else 0) := fun g => by
    split_ifs
    · exact Allman2011.rootedDist_nonneg τ id g
    · exact le_rfl
  by_cases hX : 2 ≤ Fintype.card X
  · have hpos : 0 < τ.rootedDist id G₀ := by
      rw [τ.rootedDist_eq_geneTreeDist (le_refl 0)]
      exact geneTreeDist_pos (hierarchyNetwork_isPhylogenetic τ.clusters τ.isHierarchy hX)
        τ.isMetric_hierarchyMetric ⟨le_rfl, zero_le_one⟩ hG₀
    calc (0 : ℝ) < τ.rootedDist id G₀ := hpos
      _ = if unroot G₀ = unroot G₀ then τ.rootedDist id G₀ else 0 := by simp
      _ ≤ _ := single_le_sum (fun g _ => hnn g) (mem_univ G₀)
  · -- one taxon: every gene tree has the empty unrooted tree
    have hempty : ∀ g, τ.rootedDist id g ≠ 0 → unroot g = unroot G₀ := by
      intro g hg
      obtain ⟨hgH, -⟩ := model_rootedDist_support τ id hg
      rw [TreeMetric.eq_empty_of_card_lt_two (by omega) ⟨g, hgH, rfl⟩,
        TreeMetric.eq_empty_of_card_lt_two (by omega) ⟨G₀, hG₀.1, rfl⟩]
    have : (∑ g, if unroot g = unroot G₀ then τ.rootedDist id g else 0) =
        ∑ g, τ.rootedDist id g := by
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : τ.rootedDist id g = 0
      · simp [hg]
      · simp [hempty g hg]
    rw [this, Allman2011.rootedDist_sum]
    exact one_pos

/-- Almost surely, for all large `k`, one of the first `k` gene trees has the topology of a given
binary rooted tree (as `Astral.ae_eventually_gene_tree`, by the strong law of large numbers). -/
private theorem dm_ae_eventually_unroot {X : Type*} [Fintype X] [DecidableEq X] {τ : SpeciesTree X}
    {G₀ : Finset (Finset X)} (hG₀ : IsBinaryHierarchy G₀) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample τ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot G₀ := by
  filter_upwards [External.Mirarab2014.ae_tendsto_freq hG (fun g => unroot g = unroot G₀)]
    with ω hω
  filter_upwards [hω.eventually (lt_mem_nhds (dm_pos_prob τ hG₀))] with k hk
  rcases div_pos_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast h)
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    exact ⟨i, mem_range.1 hi1, hi2⟩
  · exact absurd h (not_lt.2 (Nat.cast_nonneg _))

/-! ### Statistical consistency -/

/-- **ASTRAL-multi is statistically consistent in its default mode** (`sec2.4:default-consistency`,
Section 2.2 and Section 2.4, by the argument of Mirarab et al. 2014, Theorem 2, for the default
mode). The search space is built as in Section 2.4, over `r ≥ 1` rounds with `n ≥ 1`
singly-labeled trees per gene and round: for gene `i` and round `j`, `C i j` is a greedy consensus
of the trees that the gene tree induces on the individuals `c i j t`, one of each species, renamed
by `m`; the search space holds the sides of the extended trees of all the `C i j` that contain all
or none of the individuals of each species, and possibly other such sets, closed under complement.
With probability tending to `1` as the number of genes grows, for every such choice of individuals,
consensus trees and search space, ASTRAL-multi returns a tree, and every tree that it can return is
the extended tree of the unrooted species tree. -/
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
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  have hTu := hTs.isUnrootedTree
  -- a binary rooted tree on the individuals whose unrooted tree refines the extended species tree
  obtain ⟨U₀, hU₀, hEU₀⟩ := dm_exists_binary_refinement (isUnrootedTree_extend hm hTu)
  obtain ⟨G₀, hG₀, rfl⟩ := isBinaryTree_iff.1 hU₀
  -- with probability tending to `1`, one of the gene trees has its topology
  let F : ℕ → Set Ω := fun k => {ω | ∃ i < k, unroot (G i ω) = unroot G₀}
  have hFmeas : ∀ k, MeasurableSet (F k) := by
    intro k
    have : F k = ⋃ i ∈ range k,
        ⋃ g ∈ univ.filter (fun g : Finset (Finset R) => unroot g = unroot G₀), G i ⁻¹' {g} := by
      ext ω
      simp [F]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun i _ =>
      Finset.measurableSet_biUnion _ fun g _ => hG.measurable i g
  have hF : Tendsto (fun k => P (F k)) atTop (𝓝 1) :=
    External.Mirarab2014.tendsto_measure_of_ae_eventually
      (dm_ae_eventually_unroot hG₀ ((isMultiSample_iff σ hm P G).1 hG))
  have hFc : Tendsto (fun k => P (F k)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hF (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun k => (prob_compl_eq_one_sub (hFmeas k)).symm
  -- on that event, the event of `consistency` implies the statement's
  have hlow := ENNReal.Tendsto.sub (consistency hσ hm hG) hFc (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one)
  rw [tsub_le_iff_right]
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ (F k)ᶜ)
  by_cases hωF : ω ∈ F k
  · obtain ⟨i, hi, hiG⟩ := hωF
    refine Or.inl fun c hc C hC 𝒞 h𝒞 hc𝒞 hs𝒞 => hω 𝒞 h𝒞 hc𝒞 (Subset.trans ?_ hs𝒞)
    -- the greedy consensus of the trees that gene `i` induces is the species tree
    have hCi : C ⟨i, hi⟩ ⟨0, hr⟩ = unroot σ.clusters := by
      refine isGreedyConsensus_const hn hTu (fun t => ?_) (hC ⟨i, hi⟩ ⟨0, hr⟩)
      change subsample _ (unroot (G i ω)) = _
      rw [hiG]
      exact subsample_eq_of_extend_subset hTs ⟨G₀, hG₀.1, rfl⟩ hEU₀ (hc _ _ t)
    -- so the search space holds the lifted sides of the species tree
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨finProdFinEquiv (⟨i, hi⟩, ⟨0, hr⟩), mem_univ _, ?_⟩,
      isSpeciesClosed_lift m B⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Function.uncurry_apply_pair, hCi]
    exact lift_mem_extend hm hB (hTu.nonempty_of_mem hB) (dm_ne_univ hTu hB)
  · exact Or.inr hωF

end AstralMulti
