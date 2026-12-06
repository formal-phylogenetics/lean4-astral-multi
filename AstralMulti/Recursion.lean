module

public import AstralMulti.QuartetScore
import AstralMulti.External.Mirarab2014.Lemma1

/-!
# The dynamic program for multi-individual datasets

Rabiee, Sayyari, Mirarab 2019, Section 2.3. ASTRAL's recursion (Section 2.1, Eq. (1))

  `V(A) = max_{A', A - A' ∈ X} V(A') + V(A - A') + w(A'|A - A'|L - A)`

is used "with the two changes: (i) the set `X` never includes a cluster (half a bipartition) that
has some but not all individuals of a species; (ii) the boundary condition is changed to
`|m(A)| = 1`". Then:

* "for any `w(X|Y|Z)` calculation, all individuals of any species will belong to only one of `X`,
  `Y`, or `Z`" (`isSpeciesClosed_parts`);
* "The dynamic programming produces the extended species tree, which can be simply mapped to an
  `S`-labeled species tree by removing all terminal branches" (`IsMultiTraceback.exists_extend`);
* "an important quartet will be counted by the dynamic programming exactly twice, just like single
  individual ASTRAL" (`card_dpAnchors_of_four`); quartets of at most two species "can never be
  counted by any `W(X|Y|Z)` calculation" (`dpAnchors_of_le_two`); a quartet `a₁a₂|bc` with `a₁, a₂` of
  one species is counted exactly once, whatever the species tree (`card_dpAnchors_of_three`);
* "the dynamic programming, with two simple modifications, will optimize the quartet score
  correctly. However, it will not compute the correct quartet score because it fails to count some
  trivial quartets" (`dp_optimal`, `dp_value`, `exists_dp_value_ne`).

## Conventions

* `multiValue w m 𝒞 C` is the recursion on the clusters `C` of individuals, with the allowed
  clusters `𝒞` (the paper's `X*`, the sides of the bipartitions of `X`) and the weights `w` of the
  quartet trees on `R`; `W = tripartitionWeight w` counts the quartet trees associated to a
  tripartition (`Phylogenetics.IsAnchoredAt`), the paper's `w(X|Y|Z)`. Its value is `⊥` when `C` has
  no tree.
* At the boundary (`|m(C)| = 1`), backtracking returns the polytomy of the individuals of `C`
  (`IsMultiTraceback.leaf`); the output of ASTRAL-multi is the unrooted tree of the rooted tree that
  backtracking returns from all the individuals, under any rule for breaking ties.
* On a rooted species tree `H` (a hierarchy on `S`), the dynamic program scores at each cluster `U`
  the tripartition of the individuals into the lifted children of `U` and the lifted complement;
  `dpAnchors m H q` holds the clusters at which the quartet tree `q` is counted, and `dpWeight w m H`
  is the total.

Some lemmas on binary cluster trees (the children of a node built from two subtrees) are adapted
from lean4-phylogenetics' `Phylogenetics/Tree/AstralDP.lean` (commit `3fcabfd`, Apache-2.0), where
they are private.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-! ### The recursion -/

/-- **The recursion of ASTRAL-multi** (`sec2.3:dp`, Section 2.3): Eq. (1) on clusters of individuals
with the boundary condition `|m(C)| = 1`, over the allowed splits of `C` (both parts in `𝒞`). -/
def multiValue (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) (C : Finset R) :
    WithBot ℝ :=
  if #(C.image m) = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      multiValue w m 𝒞 A.1 + multiValue w m 𝒞 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by #C
decreasing_by
  · exact card_lt_of_mem_astralSplits A.2
  · exact card_sdiff_lt_of_mem_astralSplits A.2

omit [Fintype S] in
theorem multiValue_of_card_image_eq_one (w : QuartetTree R → ℝ) (m : R → S)
    (𝒞 : Finset (Finset R)) {C : Finset R} (h : #(C.image m) = 1) : multiValue w m 𝒞 C = 0 := by
  rw [multiValue, ite_eq_left h]

omit [Fintype S] in
theorem multiValue_of_card_image_ne_one (w : QuartetTree R → ℝ) (m : R → S)
    (𝒞 : Finset (Finset R)) {C : Finset R} (h : #(C.image m) ≠ 1) :
    multiValue w m 𝒞 C = (astralSplits 𝒞 C).sup fun A =>
      multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
        ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [multiValue, ite_eq_right h]
  exact sup_attach (astralSplits 𝒞 C) fun A =>
    multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def multiOptimalSplits (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (C : Finset R) : Finset (Finset R) :=
  (astralSplits 𝒞 C).filter fun A =>
    multiValue w m 𝒞 C = multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `H` is a rooted tree on `C` (given by its
clusters) that backtracking can produce. At the boundary, the individuals of `C` form a
polytomy. -/
inductive IsMultiTraceback (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) :
    Finset R → Finset (Finset R) → Prop
  | leaf {C : Finset R} (h : #(C.image m) = 1) :
      IsMultiTraceback w m 𝒞 C (insert C (C.image fun r => {r}))
  | node {C A : Finset R} {H₁ H₂ : Finset (Finset R)} (hA : A ∈ multiOptimalSplits w m 𝒞 C)
      (h₁ : IsMultiTraceback w m 𝒞 A H₁) (h₂ : IsMultiTraceback w m 𝒞 (C \ A) H₂) :
      IsMultiTraceback w m 𝒞 C (insert C (H₁ ∪ H₂))

/-- An output of ASTRAL-multi with the weights `w` and the allowed clusters `𝒞`: the unrooted tree
of a tree that backtracking produces from all the individuals. -/
def IsMultiOutput (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (U : Finset (Finset R)) : Prop :=
  ∃ H, IsMultiTraceback w m 𝒞 univ H ∧ U = unroot H

/-! ### The tripartitions that the recursion scores -/

/-- The clusters `U` of the rooted species tree `H` at which the dynamic program counts the quartet
tree `q`: `q` is associated to the tripartition of the individuals into the lifted children of `U`
and the lifted complement of `U`. -/
def dpAnchors (m : R → S) (H : Finset (Finset S)) (q : QuartetTree R) : Finset (Finset S) :=
  H.filter fun U => IsAnchorOf (H.image (lift m)) (lift m U) q

/-- The total weight that the dynamic program gives to the rooted species tree `H`: the sum, over
its clusters, of the weights of the lifted tripartitions. -/
def dpWeight (w : QuartetTree R → ℝ) (m : R → S) (H : Finset (Finset S)) : ℝ :=
  ∑ U ∈ H, nodeWeight w (H.image (lift m)) (lift m U)

/-- The total weight of the quartet trees `a₁a₂|bc` with `a₁, a₂` of one species and `b, c` of two
others: the trivial quartets that the dynamic program counts, once each. -/
def threeWeight (m : R → S) (w : QuartetTree R → ℝ) : ℝ :=
  ∑ q, if #(q.taxa.image m) = 3 ∧ ∃ B ∈ q.val, #(B.image m) = 1 then w q else 0

variable (m : R → S)

omit [Fintype R] in
/-- Two pairs that are equal have the same elements, in some order. -/
private theorem dp_eq_or_eq_of_pair_eq {x y a b : R} (h : ({x, y} : Finset R) = {a, b}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have := congrArg (fun s : Finset R => (s : Set R)) h
  simp only [coe_pair] at this
  exact Set.pair_eq_pair_iff.1 this

/-- A property of the values of a permutation of `Fin 3` at `0, 1, 2` holds for some permutation
exactly when it holds for one of the six arrangements of `0, 1, 2`. -/
private theorem dp_exists_perm_iff (P : Fin 3 → Fin 3 → Fin 3 → Prop) :
    (∃ σ : Equiv.Perm (Fin 3), P (σ 0) (σ 1) (σ 2)) ↔
      P 0 1 2 ∨ P 1 0 2 ∨ P 1 2 0 ∨ P 2 1 0 ∨ P 2 0 1 ∨ P 0 2 1 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 3), (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) := by decide
  have hex : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by decide
  constructor
  · rintro ⟨σ, hσ⟩
    rcases hperm σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] at hσ <;> simp only [hσ, true_or, or_true]
  · have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → P i j k →
        ∃ σ : Equiv.Perm (Fin 3), P (σ 0) (σ 1) (σ 2) := by
      intro i j k hij hik hjk hP
      obtain ⟨σ, h0, h1, h2⟩ := hex i j k hij hik hjk
      exact ⟨σ, by rwa [h0, h1, h2]⟩
    rintro (h | h | h | h | h | h) <;> exact key _ _ _ (by decide) (by decide) (by decide) h

omit [Fintype R] in
/-- **The counting rule** (`sec2.3:count-rule`, Section 2.3: "A gene tree quartet topology `ab/cd` is
counted by the `w(X|Y|Z)` function if there exists a permutation of `(X, Y, Z)` denoted as
`(U₁, U₂, U₃)` so that `a ∈ U₁, b ∈ U₂` and `c, d ∈ U₃` or `c ∈ U₁, d ∈ U₂` and `a, b ∈ U₃`"). -/
theorem isAnchoredAt_quartetTree_iff {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (X Y Z : Finset R) :
    IsAnchoredAt X Y Z (quartetTree a b c d h) ↔
      ∃ σ : Equiv.Perm (Fin 3),
        (a ∈ ![X, Y, Z] (σ 0) ∧ b ∈ ![X, Y, Z] (σ 1) ∧ c ∈ ![X, Y, Z] (σ 2) ∧
            d ∈ ![X, Y, Z] (σ 2)) ∨
          (c ∈ ![X, Y, Z] (σ 0) ∧ d ∈ ![X, Y, Z] (σ 1) ∧ a ∈ ![X, Y, Z] (σ 2) ∧
            b ∈ ![X, Y, Z] (σ 2)) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  have hsdab : ({a, b, c, d} : Finset R) \ {a, b} = {c, d} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      tauto
    · rintro (rfl | rfl)
      · exact ⟨by tauto, by tauto⟩
      · exact ⟨by tauto, by tauto⟩
  have hsdcd : ({a, b, c, d} : Finset R) \ {c, d} = {a, b} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      tauto
    · rintro (rfl | rfl)
      · exact ⟨by tauto, by tauto⟩
      · exact ⟨by tauto, by tauto⟩
  -- the quartet tree `ab|cd` is split by `(U₁, U₂, U₃)` when one cherry has a taxon in each of
  -- `U₁`, `U₂` and the other cherry lies in `U₃`
  have hsplit : ∀ U₁ U₂ U₃ : Finset R, IsSplitBy U₁ U₂ U₃ (quartetTree a b c d h) ↔
      ((a ∈ U₁ ∧ b ∈ U₂ ∧ c ∈ U₃ ∧ d ∈ U₃) ∨ (c ∈ U₁ ∧ d ∈ U₂ ∧ a ∈ U₃ ∧ b ∈ U₃)) ∨
        ((a ∈ U₂ ∧ b ∈ U₁ ∧ c ∈ U₃ ∧ d ∈ U₃) ∨ (c ∈ U₂ ∧ d ∈ U₁ ∧ a ∈ U₃ ∧ b ∈ U₃)) := by
    intro U₁ U₂ U₃
    unfold IsSplitBy
    rw [quartetTree_val, quartetTree_taxa]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, hsub⟩
      rcases mem_insert.1 hxy with hxy | hxy
      · rw [hxy, hsdab] at hsub
        have hc := hsub (mem_insert_self c {d})
        have hd := hsub (mem_insert_of_mem (mem_singleton_self d))
        rcases dp_eq_or_eq_of_pair_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl ⟨hx, hy, hc, hd⟩)
        · exact Or.inr (Or.inl ⟨hy, hx, hc, hd⟩)
      · rw [mem_singleton] at hxy
        rw [hxy, hsdcd] at hsub
        have ha := hsub (mem_insert_self a {b})
        have hb := hsub (mem_insert_of_mem (mem_singleton_self b))
        rcases dp_eq_or_eq_of_pair_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨hx, hy, ha, hb⟩)
        · exact Or.inr (Or.inr ⟨hy, hx, ha, hb⟩)
    · have hcdm : ({c, d} : Finset R) ∈ ({{a, b}, {c, d}} : Finset (Finset R)) :=
        mem_insert_of_mem (mem_singleton_self _)
      have habm : ({a, b} : Finset R) ∈ ({{a, b}, {c, d}} : Finset (Finset R)) :=
        mem_insert_self _ _
      have hcdsub : ∀ {c' d'}, c' ∈ U₃ → d' ∈ U₃ → ({c', d'} : Finset R) ⊆ U₃ := fun h1 h2 =>
        insert_subset h1 (singleton_subset_iff.2 h2)
      rintro ((⟨ha, hb, hc, hd⟩ | ⟨hc, hd, ha, hb⟩) | (⟨ha, hb, hc, hd⟩ | ⟨hc, hd, ha, hb⟩))
      · exact ⟨a, ha, b, hb, habm, by rw [hsdab]; exact hcdsub hc hd⟩
      · exact ⟨c, hc, d, hd, hcdm, by rw [hsdcd]; exact hcdsub ha hb⟩
      · exact ⟨b, hb, a, ha, by rw [pair_comm b a]; exact habm,
          by rw [pair_comm b a, hsdab]; exact hcdsub hc hd⟩
      · exact ⟨d, hd, c, hc, by rw [pair_comm d c]; exact hcdm,
          by rw [pair_comm d c, hsdcd]; exact hcdsub ha hb⟩
  unfold IsAnchoredAt
  rw [hsplit, hsplit, hsplit, dp_exists_perm_iff fun i j k =>
    (a ∈ ![X, Y, Z] i ∧ b ∈ ![X, Y, Z] j ∧ c ∈ ![X, Y, Z] k ∧ d ∈ ![X, Y, Z] k) ∨
      (c ∈ ![X, Y, Z] i ∧ d ∈ ![X, Y, Z] j ∧ a ∈ ![X, Y, Z] k ∧ b ∈ ![X, Y, Z] k)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, or_assoc]

omit [Fintype S] [DecidableEq S] in
/-- **Each species lies in one part** (`sec2.3:sides`, Section 2.3: "With these constraints, for any
`w(X|Y|Z)` calculation, all individuals of any species will belong to only one of `X`, `Y`, or
`Z`"). When the allowed clusters contain all or none of the individuals of each species, so do the
three parts of every tripartition that the recursion scores from a cluster that does. -/
theorem isSpeciesClosed_parts {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A)
    {C A : Finset R} (hC : IsSpeciesClosed m C) (hA : A ∈ astralSplits 𝒞 C) :
    IsSpeciesClosed m A ∧ IsSpeciesClosed m (C \ A) ∧ IsSpeciesClosed m Cᶜ := by
  obtain ⟨hA𝒞, -, -, hCA⟩ := mem_filter.1 hA
  exact ⟨h𝒞 A hA𝒞, h𝒞 _ hCA, hC.compl⟩

/-! ### Rooted species trees and the recursion -/

section ClusterTree

variable {X : Type*} [Fintype X] [DecidableEq X] {𝒞' : Finset (Finset X)}

private theorem dp_childClusters_eq_of_forall {F F' : Finset (Finset X)} {U : Finset X}
    (hF' : F' ⊆ F) (h : ∀ V ∈ F, V ⊂ U → V ∈ F') : childClusters F U = childClusters F' U := by
  ext V
  simp only [mem_childClusters]
  constructor
  · rintro ⟨hV, hVU, hmax⟩
    exact ⟨h V hV hVU, hVU, fun C hC => hmax C (hF' hC)⟩
  · rintro ⟨hV, hVU, hmax⟩
    exact ⟨hF' hV, hVU, fun C hC hVC hCU => hmax C (h C hC hCU) hVC hCU⟩

omit [Fintype X] in
private theorem dp_ssubset_union_left_of {A B : Finset X} (hB : B.Nonempty) (hAB : Disjoint A B) :
    A ⊂ A ∪ B := by
  obtain ⟨x, hx⟩ := hB
  exact (ssubset_iff_of_subset subset_union_left).2
    ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩

/-- Below a node of the left subtree, a tree and its left subtree have the same children. -/
private theorem dp_childClusters_insert_left {A B T : Finset X} {FA FB : Finset (Finset X)}
    (hFA : IsBinaryClusterTree 𝒞' A FA) (hFB : IsBinaryClusterTree 𝒞' B FB) (hAB : Disjoint A B)
    (hT : A ⊆ T) {U : Finset X} (hU : U ∈ FA) :
    childClusters (insert T (FA ∪ FB)) U = childClusters FA U := by
  refine dp_childClusters_eq_of_forall
    (fun V hV => mem_insert_of_mem (mem_union_left _ hV)) fun V hV hVU => ?_
  have hUA := hFA.subset U hU
  rcases mem_insert.1 hV with rfl | hV
  · exact absurd (hVU.trans_subset hUA) (not_ssubset_of_subset hT)
  · rcases mem_union.1 hV with hV | hV
    · exact hV
    · obtain ⟨x, hx⟩ := hFB.nonempty V hV
      exact absurd (hFB.subset V hV hx) (disjoint_left.1 hAB (hUA (hVU.subset hx)))

/-- Below a node of the right subtree, a tree and its right subtree have the same children. -/
private theorem dp_childClusters_insert_right {A B T : Finset X} {FA FB : Finset (Finset X)}
    (hFA : IsBinaryClusterTree 𝒞' A FA) (hFB : IsBinaryClusterTree 𝒞' B FB) (hAB : Disjoint A B)
    (hT : B ⊆ T) {U : Finset X} (hU : U ∈ FB) :
    childClusters (insert T (FA ∪ FB)) U = childClusters FB U := by
  rw [union_comm FA FB]
  exact dp_childClusters_insert_left hFB hFA hAB.symm hT hU

/-- The children of the root of a tree are the roots of its two subtrees. -/
private theorem dp_childClusters_node {A B : Finset X} {FA FB : Finset (Finset X)}
    (hFA : IsBinaryClusterTree 𝒞' A FA) (hFB : IsBinaryClusterTree 𝒞' B FB) (hAB : Disjoint A B) :
    childClusters (insert (A ∪ B) (FA ∪ FB)) (A ∪ B) = {A, B} := by
  have hAne := hFA.nonempty A hFA.self_mem
  have hBne := hFB.nonempty B hFB.self_mem
  have hAT := dp_ssubset_union_left_of hBne hAB
  have hBT : B ⊂ A ∪ B := union_comm A B ▸ dp_ssubset_union_left_of hAne hAB.symm
  have hAm : A ∈ insert (A ∪ B) (FA ∪ FB) := mem_insert_of_mem (mem_union_left _ hFA.self_mem)
  have hBm : B ∈ insert (A ∪ B) (FA ∪ FB) := mem_insert_of_mem (mem_union_right _ hFB.self_mem)
  ext V
  rw [mem_childClusters]
  constructor
  · rintro ⟨hV, hVT, hmax⟩
    rcases mem_insert.1 hV with rfl | hV
    · exact absurd hVT (ssubset_irrefl _)
    · rcases mem_union.1 hV with hV | hV
      · have hVA : V = A := by
          by_contra hne
          exact hmax A hAm (ssubset_of_subset_of_ne (hFA.subset V hV) hne) hAT
        simp [hVA]
      · have hVB : V = B := by
          by_contra hne
          exact hmax B hBm (ssubset_of_subset_of_ne (hFB.subset V hV) hne) hBT
        simp [hVB]
  · intro hV
    rcases mem_insert.1 hV with rfl | hV
    · refine ⟨hAm, hAT, fun W hW hVW hWT => ?_⟩
      rcases mem_insert.1 hW with rfl | hW
      · exact ssubset_irrefl _ hWT
      · rcases mem_union.1 hW with hW | hW
        · exact not_subset_of_ssubset hVW (hFA.subset W hW)
        · obtain ⟨x, hx⟩ := hAne
          exact disjoint_left.1 hAB hx (hFB.subset W hW (hVW.subset hx))
    · rw [mem_singleton] at hV
      subst hV
      refine ⟨hBm, hBT, fun W hW hVW hWT => ?_⟩
      rcases mem_insert.1 hW with rfl | hW
      · exact ssubset_irrefl _ hWT
      · rcases mem_union.1 hW with hW | hW
        · obtain ⟨x, hx⟩ := hBne
          exact disjoint_left.1 hAB (hFA.subset W hW (hVW.subset hx)) hx
        · exact not_subset_of_ssubset hVW (hFB.subset W hW)

end ClusterTree

variable {m}

omit [Fintype S] [DecidableEq R] in
private theorem dp_lift_ssubset_lift_iff (hm : Function.Surjective m) {A B : Finset S} :
    lift m A ⊂ lift m B ↔ A ⊂ B := by
  rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne, lift_subset_lift_iff hm, Ne, Ne,
    (lift_injective hm).eq_iff]

/-- The children of a lifted cluster in the lifted family are the lifts of its children. -/
private theorem dp_childClusters_image_lift (hm : Function.Surjective m) (H : Finset (Finset S))
    (U : Finset S) :
    childClusters (H.image (lift m)) (lift m U) = (childClusters H U).image (lift m) := by
  ext V
  simp only [mem_childClusters, mem_image]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hAU, hmax⟩
    refine ⟨A, ⟨hA, (dp_lift_ssubset_lift_iff hm).1 hAU, fun C hC hAC hCU => ?_⟩, rfl⟩
    exact hmax (lift m C) ⟨C, hC, rfl⟩ ((dp_lift_ssubset_lift_iff hm).2 hAC)
      ((dp_lift_ssubset_lift_iff hm).2 hCU)
  · rintro ⟨A, ⟨hA, hAU, hmax⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, (dp_lift_ssubset_lift_iff hm).2 hAU, ?_⟩
    rintro _ ⟨C, hC, rfl⟩ hAC hCU
    exact hmax C hC ((dp_lift_ssubset_lift_iff hm).1 hAC) ((dp_lift_ssubset_lift_iff hm).1 hCU)

/-- The weight of a lifted node depends only on the children of the node. -/
private theorem dp_nodeWeight_congr (hm : Function.Surjective m) (w : QuartetTree R → ℝ)
    {H H' : Finset (Finset S)} {U : Finset S} (h : childClusters H U = childClusters H' U) :
    nodeWeight w (H.image (lift m)) (lift m U) = nodeWeight w (H'.image (lift m)) (lift m U) :=
  nodeWeight_congr w (by rw [dp_childClusters_image_lift hm, dp_childClusters_image_lift hm, h])

omit [Fintype S] in
private theorem dp_dpWeight_leaf (w : QuartetTree R → ℝ) (s : S) : dpWeight w m {{s}} = 0 := by
  unfold dpWeight
  rw [sum_singleton]
  refine nodeWeight_eq_zero w ?_
  ext V
  simp only [mem_childClusters, image_singleton, mem_singleton, notMem_empty, iff_false]
  rintro ⟨rfl, h, -⟩
  exact ssubset_irrefl _ h

/-- The total weight of a tree with subtrees `FA`, `FB`: the summand of the recursion at the lift of
its root. -/
private theorem dp_dpWeight_node (hm : Function.Surjective m) (w : QuartetTree R → ℝ)
    {𝒞' : Finset (Finset S)} {A B : Finset S} {FA FB : Finset (Finset S)}
    (hFA : IsBinaryClusterTree 𝒞' A FA) (hFB : IsBinaryClusterTree 𝒞' B FB) (hAB : Disjoint A B) :
    dpWeight w m (insert (A ∪ B) (FA ∪ FB)) = dpWeight w m FA + dpWeight w m FB +
      tripartitionWeight w (lift m A) (lift m B) (lift m (A ∪ B))ᶜ := by
  have hAne := hFA.nonempty A hFA.self_mem
  have hBne := hFB.nonempty B hFB.self_mem
  have hnot : A ∪ B ∉ FA ∪ FB := by
    intro hmem
    rcases mem_union.1 hmem with hmem | hmem
    · exact not_subset_of_ssubset (dp_ssubset_union_left_of hBne hAB) (hFA.subset _ hmem)
    · have hBT : B ⊂ A ∪ B := union_comm A B ▸ dp_ssubset_union_left_of hAne hAB.symm
      exact not_subset_of_ssubset hBT (hFB.subset _ hmem)
  have hdisj : Disjoint FA FB := disjoint_left.2 fun U hUA hUB => by
    obtain ⟨x, hx⟩ := hFA.nonempty U hUA
    exact disjoint_left.1 hAB (hFA.subset U hUA hx) (hFB.subset U hUB hx)
  have hne : lift m A ≠ lift m B := by
    intro h
    have hAB' := lift_injective hm h
    subst hAB'
    obtain ⟨x, hx⟩ := hAne
    exact disjoint_left.1 hAB hx hx
  have hch : childClusters ((insert (A ∪ B) (FA ∪ FB)).image (lift m)) (lift m (A ∪ B)) =
      {lift m A, lift m B} := by
    rw [dp_childClusters_image_lift hm, dp_childClusters_node hFA hFB hAB, image_insert,
      image_singleton]
  unfold dpWeight
  rw [sum_insert hnot, sum_union hdisj, nodeWeight_eq_tripartitionWeight w hne hch,
    sum_congr rfl fun U hU => dp_nodeWeight_congr hm w
      (dp_childClusters_insert_left hFA hFB hAB subset_union_left hU),
    sum_congr rfl fun U hU => dp_nodeWeight_congr hm w
      (dp_childClusters_insert_right hFA hFB hAB subset_union_right hU)]
  ring

/-- The sets of species whose lifts are allowed clusters. -/
private def dpSpeciesClusters (m : R → S) (𝒞 : Finset (Finset R)) : Finset (Finset S) :=
  univ.filter fun A => lift m A ∈ 𝒞

/-- A binary rooted tree on the species `C` whose clusters other than `C` lift into `𝒞` has total
weight at most the value of the recursion at the individuals of `C`. -/
private theorem dp_coe_dpWeight_le (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)} {C : Finset S} {HS : Finset (Finset S)}
    (h : IsBinaryClusterTree (dpSpeciesClusters m 𝒞) C HS) :
    ((dpWeight w m HS : ℝ) : WithBot ℝ) ≤ multiValue w m 𝒞 (lift m C) := by
  induction h with
  | leaf x =>
    rw [dp_dpWeight_leaf,
      multiValue_of_card_image_eq_one w m 𝒞 (by rw [image_lift hm, card_singleton])]
    exact le_rfl
  | @node A B FA FB hA hB hAB hFA hFB ihA ihB =>
    have hAne := hFA.nonempty A hFA.self_mem
    have hBne := hFB.nonempty B hFB.self_mem
    have hcard : #((lift m (A ∪ B)).image m) ≠ 1 := by
      rw [image_lift hm, card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : lift m A ⊂ lift m (A ∪ B) :=
      (dp_lift_ssubset_lift_iff hm).2 (dp_ssubset_union_left_of hBne hAB)
    have hsd : lift m (A ∪ B) \ lift m A = lift m B := by
      rw [← lift_sdiff, union_sdiff_cancel_left hAB]
    have hmem : lift m A ∈ astralSplits 𝒞 (lift m (A ∪ B)) :=
      mem_filter.2 ⟨(mem_filter.1 hA).2, (lift_nonempty_iff hm).2 hAne, hAT,
        by rw [hsd]; exact (mem_filter.1 hB).2⟩
    rw [dp_dpWeight_node hm w hFA hFB hAB, multiValue_of_card_image_ne_one w m 𝒞 hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    rw [WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ihA ihB) le_rfl

/-- What backtracking produces from a species-closed set `C` of individuals, with species-closed
allowed clusters: the lift of a binary rooted tree on the species of `C` whose clusters other than
the root lift into `𝒞`, with the individuals of each species as a polytomy; its value is the total
weight of that tree. -/
private theorem dp_isMultiTraceback_spec (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {C : Finset R}
    {H : Finset (Finset R)} (h : IsMultiTraceback w m 𝒞 C H) (hC : IsSpeciesClosed m C) :
    ∃ HS, IsBinaryClusterTree (dpSpeciesClusters m 𝒞) (C.image m) HS ∧
      H = HS.image (lift m) ∪ C.image (fun r => {r}) ∧
      multiValue w m 𝒞 C = ((dpWeight w m HS : ℝ) : WithBot ℝ) := by
  revert hC
  induction h with
  | @leaf C h1 =>
    intro hC
    obtain ⟨s, hs⟩ := card_eq_one.1 h1
    have hCs : lift m {s} = C := by
      rw [← hs]
      exact (isSpeciesClosed_iff_lift_image m).1 hC
    refine ⟨{{s}}, by rw [hs]; exact .leaf s, ?_, ?_⟩
    · rw [image_singleton, hCs]
      rfl
    · rw [multiValue_of_card_image_eq_one w m 𝒞 h1, dp_dpWeight_leaf]
      rfl
  | @node C A H₁ H₂ hA h₁ h₂ ih₁ ih₂ =>
    intro hC
    obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
    obtain ⟨hA𝒞, -, hAC, hcompl⟩ := mem_filter.1 hsplit
    -- each species lies in one part of the tripartition scored at `C`
    obtain ⟨hAc, hBc, -⟩ := isSpeciesClosed_parts m h𝒞 hC hsplit
    obtain ⟨HS₁, hHS₁, rfl, hv₁⟩ := ih₁ hAc
    obtain ⟨HS₂, hHS₂, rfl, hv₂⟩ := ih₂ hBc
    have hlA := (isSpeciesClosed_iff_lift_image m).1 hAc
    have hlB := (isSpeciesClosed_iff_lift_image m).1 hBc
    have hlC := (isSpeciesClosed_iff_lift_image m).1 hC
    have hdisj : Disjoint (A.image m) ((C \ A).image m) := by
      rw [disjoint_left]
      intro s hsA hsB
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hsA
      obtain ⟨b, hb, hab⟩ := mem_image.1 hsB
      exact (mem_sdiff.1 hb).2 (hAc a b hab.symm ha)
    have hCe : A.image m ∪ (C \ A).image m = C.image m := by
      rw [← image_union, union_sdiff_of_subset hAC.subset]
    have hmA : A.image m ∈ dpSpeciesClusters m 𝒞 := mem_filter.2 ⟨mem_univ _, by rwa [hlA]⟩
    have hmB : (C \ A).image m ∈ dpSpeciesClusters m 𝒞 := mem_filter.2 ⟨mem_univ _, by rwa [hlB]⟩
    have htree := IsBinaryClusterTree.node hmA hmB hdisj hHS₁ hHS₂
    have hw := dp_dpWeight_node hm w hHS₁ hHS₂ hdisj
    rw [hCe] at htree hw
    refine ⟨_, htree, ?_, ?_⟩
    · rw [image_insert, image_union, hlC]
      have hsing : C.image (fun r => ({r} : Finset R)) =
          A.image (fun r => {r}) ∪ (C \ A).image (fun r => {r}) := by
        rw [← image_union, union_sdiff_of_subset hAC.subset]
      rw [hsing]
      ext V
      simp only [mem_insert, mem_union]
      tauto
    · rw [hval, hv₁, hv₂, hw, hlA, hlB, hlC, WithBot.coe_add, WithBot.coe_add]

variable (m)

omit [Fintype S] in
/-- Backtracking can run from every set of individuals whose value is not `⊥`. -/
private theorem dp_exists_isMultiTraceback_of_ne_bot (w : QuartetTree R → ℝ)
    (𝒞 : Finset (Finset R)) {C : Finset R} (hC : multiValue w m 𝒞 C ≠ ⊥) :
    ∃ H, IsMultiTraceback w m 𝒞 C H := by
  induction hn : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : #(C.image m) = 1
    · exact ⟨_, .leaf h1⟩
    · have hsup := multiValue_of_card_image_ne_one w m 𝒞 h1
      have hne : (astralSplits 𝒞 C).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        rw [he, sup_empty] at hsup
        exact hC hsup
      obtain ⟨A₀, hA₀, hval₀⟩ := exists_mem_eq_sup (astralSplits 𝒞 C) hne fun A =>
        multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
          ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)
      have hval := hsup.trans hval₀
      have hopt : A₀ ∈ multiOptimalSplits w m 𝒞 C := mem_filter.2 ⟨hA₀, hval⟩
      rw [hval] at hC
      have hbot₁ : multiValue w m 𝒞 A₀ ≠ ⊥ := fun hb => hC (by rw [hb]; simp)
      have hbot₂ : multiValue w m 𝒞 (C \ A₀) ≠ ⊥ := fun hb => hC (by rw [hb]; simp)
      obtain ⟨H₁, h₁⟩ := ih _ (hn ▸ card_lt_of_mem_astralSplits hA₀) hbot₁ rfl
      obtain ⟨H₂, h₂⟩ := ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA₀) hbot₂ rfl
      exact ⟨_, .node hopt h₁ h₂⟩

/-- **The dynamic program produces the extended species tree** (`sec2.3:extended`, Section 2.3). With
allowed clusters that contain all or none of the individuals of each species, a tree that
backtracking produces from all the individuals is the lift of a binary rooted species tree whose
clusters other than the root lift into `𝒞`, with the individuals of each species as a polytomy; its
value is the total weight of that species tree; and its unrooted tree is the extended tree of the
unrooted species tree, which removing the terminal branches maps back to it. -/
theorem IsMultiTraceback.exists_extend (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {H : Finset (Finset R)}
    (h : IsMultiTraceback w m 𝒞 univ H) :
    ∃ HS : Finset (Finset S), IsBinaryHierarchy HS ∧ (HS.erase univ).image (lift m) ⊆ 𝒞 ∧
      H = extendClusters HS m ∧ multiValue w m 𝒞 univ = ((dpWeight w m HS : ℝ) : WithBot ℝ) ∧
      unroot H = extend m (unroot HS) ∧ collapse m (unroot H) = unroot HS := by
  obtain ⟨HS, hHS, rfl, hval⟩ :=
    dp_isMultiTraceback_spec hm h𝒞 h (fun _ _ _ _ => mem_univ _)
  rw [image_univ_of_surjective hm] at hHS
  obtain ⟨hHier, hbin, hmem⟩ := isBinaryClusterTree_univ_iff.1 hHS
  have hext : HS.image (lift m) ∪ univ.image (fun r => ({r} : Finset R)) = extendClusters HS m :=
    rfl
  refine ⟨HS, isBinaryHierarchy_iff_card_childClusters.2 ⟨hHier, hbin⟩, ?_, hext, hval, ?_, ?_⟩
  · intro V hV
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hV
    obtain ⟨hne, hU⟩ := mem_erase.1 hU
    exact (mem_filter.1 (hmem U hU hne)).2
  · rw [hext, extend_unroot hm hHier]
  · rw [hext, ← extend_unroot hm hHier, collapse_extend hm ⟨HS, hHier, rfl⟩]

/-- **The recursion maximizes the total weight** (`sec2.3:dp`, Section 2.3, ASTRAL's recursion with
the two changes). Every binary rooted species tree whose clusters other than the root lift into `𝒞`
has total weight at most the value of the recursion at all the individuals. -/
theorem dpWeight_le_multiValue (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)}
    {HS : Finset (Finset S)} (hHS : IsBinaryHierarchy HS) (h𝒞 : (HS.erase univ).image (lift m) ⊆ 𝒞) :
    ((dpWeight w m HS : ℝ) : WithBot ℝ) ≤ multiValue w m 𝒞 univ := by
  obtain ⟨hH, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hHS
  have hHS' : IsBinaryClusterTree (dpSpeciesClusters m 𝒞) univ HS :=
    .of_isHierarchy hH hbin fun U hU hne =>
      mem_filter.2 ⟨mem_univ _, h𝒞 (mem_image_of_mem _ (mem_erase.2 ⟨hne, hU⟩))⟩
  have := dp_coe_dpWeight_le hm (w := w) hHS'
  rwa [lift_univ] at this

/-- Backtracking can run: if some binary rooted species tree has its clusters other than the root
lifting into `𝒞`, then backtracking produces a tree from all the individuals. -/
theorem exists_isMultiTraceback (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)}
    {HS : Finset (Finset S)} (hHS : IsBinaryHierarchy HS) (h𝒞 : (HS.erase univ).image (lift m) ⊆ 𝒞) :
    ∃ H, IsMultiTraceback w m 𝒞 univ H := by
  refine dp_exists_isMultiTraceback_of_ne_bot m w 𝒞 fun hb => ?_
  have := dpWeight_le_multiValue m hm (w := w) hHS h𝒞
  rw [hb, le_bot_iff] at this
  exact WithBot.coe_ne_bot this

/-! ### How often the recursion counts a quartet tree -/

section Anchors

variable {m}

/-- The clusters at which the dynamic program counts a quartet tree: those with two children such
that the quartet tree is associated to the tripartition of the individuals into their lifts and the
lifted complement. -/
private theorem dp_isAnchorOf_iff (hm : Function.Surjective m) {H : Finset (Finset S)}
    {U : Finset S} {q : QuartetTree R} :
    IsAnchorOf (H.image (lift m)) (lift m U) q ↔
      ∃ A ∈ childClusters H U, ∃ B ∈ childClusters H U, A ≠ B ∧
        IsAnchoredAt (lift m A) (lift m B) (lift m Uᶜ) q := by
  unfold IsAnchorOf
  rw [dp_childClusters_image_lift hm, lift_compl]
  constructor
  · rintro ⟨A', hA', B', hB', hne, h⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    exact ⟨A, hA, B, hB, fun e => hne (e ▸ rfl), h⟩
  · rintro ⟨A, hA, B, hB, hne, h⟩
    exact ⟨_, mem_image_of_mem _ hA, _, mem_image_of_mem _ hB,
      fun e => hne (lift_injective hm e), h⟩

omit [Fintype R] in
/-- Each part of a tripartition to which a quartet tree is associated holds one of its taxa. -/
private theorem dp_exists_of_isSplitBy {X Y Z : Finset R} {q : QuartetTree R}
    (h : IsSplitBy X Y Z q) :
    (∃ x ∈ q.taxa, x ∈ X) ∧ (∃ y ∈ q.taxa, y ∈ Y) ∧ ∃ z ∈ q.taxa, z ∈ Z := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  have hP := q.subset_taxa hab
  have hc := q.card_of_mem (q.sdiff_mem hab)
  obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #(q.taxa \ {a, b}) by omega)
  exact ⟨⟨a, hP (mem_insert_self _ _), ha⟩, ⟨b, hP (mem_insert_of_mem (mem_singleton_self _)), hb⟩,
    ⟨z, (mem_sdiff.1 hz).1, hsub hz⟩⟩

omit [Fintype R] in
private theorem dp_exists_of_isAnchoredAt {X Y Z : Finset R} {q : QuartetTree R}
    (h : IsAnchoredAt X Y Z q) :
    (∃ x ∈ q.taxa, x ∈ X) ∧ (∃ y ∈ q.taxa, y ∈ Y) ∧ ∃ z ∈ q.taxa, z ∈ Z := by
  rcases h with h | h | h
  · exact dp_exists_of_isSplitBy h
  · obtain ⟨h1, h2, h3⟩ := dp_exists_of_isSplitBy h
    exact ⟨h3, h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := dp_exists_of_isSplitBy h
    exact ⟨h2, h3, h1⟩

omit [Fintype S] [DecidableEq S] [Fintype R] in
/-- In a tripartition into pairwise disjoint parts, the first two species-closed, two individuals of
one species of a quartet tree split by it form a cherry. -/
private theorem dp_pair_mem_of_isSplitBy {X Y Z : Finset R} (hX : IsSpeciesClosed m X)
    (hY : IsSpeciesClosed m Y) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    {q : QuartetTree R} (h : IsSplitBy X Y Z q) {u v : R} (hu : u ∈ q.taxa) (hv : v ∈ q.taxa)
    (huv : u ≠ v) (he : m u = m v) : ({u, v} : Finset R) ∈ q.val := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  -- an individual of the cherry `{a, b}` has no other individual of its species in `q`
  have key : ∀ x ∈ q.taxa, ∀ y ∈ q.taxa, x ≠ y → m x = m y → x ∉ ({a, b} : Finset R) := by
    intro x hx y hy hxy hexy hxab
    have hyab : y ∈ ({a, b} : Finset R) := by
      by_contra hyab
      have hyZ : y ∈ Z := hsub (mem_sdiff.2 ⟨hy, hyab⟩)
      rcases mem_insert.1 hxab with hxa | hxb
      · exact disjoint_left.1 hXZ (hX x y hexy (hxa ▸ ha)) hyZ
      · exact disjoint_left.1 hYZ (hY x y hexy ((mem_singleton.1 hxb) ▸ hb)) hyZ
    rcases mem_insert.1 hxab with hxa | hxb <;> rcases mem_insert.1 hyab with hya | hyb
    · exact hxy (hxa.trans hya.symm)
    · exact disjoint_left.1 hXY (hX x y hexy (hxa ▸ ha)) ((mem_singleton.1 hyb) ▸ hb)
    · exact disjoint_left.1 hXY (hX y x hexy.symm (hya ▸ ha)) ((mem_singleton.1 hxb) ▸ hb)
    · exact hxy ((mem_singleton.1 hxb).trans (mem_singleton.1 hyb).symm)
  have hu' : u ∈ q.taxa \ {a, b} := mem_sdiff.2 ⟨hu, key u hu v hv huv he⟩
  have hv' : v ∈ q.taxa \ {a, b} := mem_sdiff.2 ⟨hv, key v hv u hu huv.symm he.symm⟩
  have hc := q.card_of_mem (q.sdiff_mem hab)
  have huvsub : ({u, v} : Finset R) ⊆ q.taxa \ {a, b} :=
    insert_subset hu' (singleton_subset_iff.2 hv')
  rw [eq_of_subset_of_card_le huvsub (by rw [hc, card_pair huv])]
  exact q.sdiff_mem hab

omit [Fintype S] [DecidableEq S] [Fintype R] in
/-- In a tripartition into pairwise disjoint species-closed parts, two individuals of one species
of an associated quartet tree form a cherry. -/
private theorem dp_pair_mem_of_isAnchoredAt {X Y Z : Finset R} (hX : IsSpeciesClosed m X)
    (hY : IsSpeciesClosed m Y) (hZ : IsSpeciesClosed m Z) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) {q : QuartetTree R} (h : IsAnchoredAt X Y Z q)
    {u v : R} (hu : u ∈ q.taxa) (hv : v ∈ q.taxa) (huv : u ≠ v) (he : m u = m v) :
    ({u, v} : Finset R) ∈ q.val := by
  rcases h with h | h | h
  · exact dp_pair_mem_of_isSplitBy hX hY hXY hXZ hYZ h hu hv huv he
  · exact dp_pair_mem_of_isSplitBy hY hZ hYZ hXY.symm hXZ.symm h hu hv huv he
  · exact dp_pair_mem_of_isSplitBy hZ hX hXZ.symm hYZ.symm hXY h hu hv huv he

omit [Fintype S] [DecidableEq R] in
private theorem dp_disjoint_lift {A B : Finset S} (h : Disjoint A B) :
    Disjoint (lift m A) (lift m B) :=
  disjoint_left.2 fun _ h1 h2 => disjoint_left.1 h ((mem_lift m).1 h1) ((mem_lift m).1 h2)

omit [Fintype S] in
/-- On four individuals of four species, the quartet tree `q` is associated to a lifted tripartition
exactly when its image is associated to the tripartition of the species. -/
private theorem dp_isSplitBy_lift_iff {q : QuartetTree R} (hq : #(q.taxa.image m) = 4)
    (A B C : Finset S) :
    IsSplitBy (lift m A) (lift m B) (lift m C) q ↔
      IsSplitBy A B C ⟨speciesQuartet m q, isQuartetTree_speciesQuartet hq⟩ := by
  have hinj : Set.InjOn m q.taxa := card_image_iff.1 (hq.trans q.card_taxa.symm)
  have htaxa := taxa_speciesQuartet hq
  constructor
  · rintro ⟨a, ha, b, hb, hab, hsub⟩
    refine ⟨m a, (mem_lift m).1 ha, m b, (mem_lift m).1 hb, ?_, ?_⟩
    · have : ({m a, m b} : Finset S) = ({a, b} : Finset R).image m := by
        rw [image_insert, image_singleton]
      rw [this]
      exact mem_image_of_mem _ hab
    · rw [htaxa]
      intro s hs
      obtain ⟨hs1, hs2⟩ := mem_sdiff.1 hs
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hs1
      have hrab : r ∉ ({a, b} : Finset R) := by
        intro h
        rcases mem_insert.1 h with h | h
        · exact hs2 (h ▸ mem_insert_self _ _)
        · exact hs2 ((mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _))
      exact (mem_lift m).1 (hsub (mem_sdiff.2 ⟨hr, hrab⟩))
  · rintro ⟨x, hx, y, hy, hxy, hsub⟩
    have hxy2 := (isQuartetTree_speciesQuartet hq).2.1 _ hxy
    obtain ⟨D, hD, hDxy⟩ := mem_image.1 hxy
    have hDq := q.subset_taxa hD
    obtain ⟨a, ha, hax⟩ := mem_image.1 (show x ∈ D.image m by rw [hDxy]; exact mem_insert_self _ _)
    obtain ⟨b, hb, hby⟩ := mem_image.1
      (show y ∈ D.image m by rw [hDxy]; exact mem_insert_of_mem (mem_singleton_self _))
    have hxy' : x ≠ y := by
      rintro rfl
      rw [pair_eq_singleton, card_singleton] at hxy2
      omega
    have hab : a ≠ b := fun h => hxy' (by rw [← hax, ← hby, h])
    have hDab : ({a, b} : Finset R) = D :=
      eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.2 hb))
        (by rw [q.card_of_mem hD, card_pair hab])
    refine ⟨a, (mem_lift m).2 (hax ▸ hx), b, (mem_lift m).2 (hby ▸ hy), hDab ▸ hD, ?_⟩
    intro r hr
    obtain ⟨hrq, hrab⟩ := mem_sdiff.1 hr
    rw [mem_lift]
    apply hsub
    rw [htaxa]
    refine mem_sdiff.2 ⟨mem_image_of_mem m hrq, fun hmr => ?_⟩
    rcases mem_insert.1 hmr with h | h
    · exact hrab (by rw [hinj hrq (hDq ha) (h.trans hax.symm)]; exact mem_insert_self _ _)
    · rw [mem_singleton] at h
      exact hrab (by rw [hinj hrq (hDq hb) (h.trans hby.symm)];
                     exact mem_insert_of_mem (mem_singleton_self _))

omit [Fintype S] in
private theorem dp_isAnchoredAt_lift_iff {q : QuartetTree R} (hq : #(q.taxa.image m) = 4)
    (A B C : Finset S) :
    IsAnchoredAt (lift m A) (lift m B) (lift m C) q ↔
      IsAnchoredAt A B C ⟨speciesQuartet m q, isQuartetTree_speciesQuartet hq⟩ := by
  unfold IsAnchoredAt
  rw [dp_isSplitBy_lift_iff hq, dp_isSplitBy_lift_iff hq, dp_isSplitBy_lift_iff hq]

/-- The cluster `U` of `H` separates the species `T` into three parts: two children of `U`, and the
complement of `U`, each hold some of them. -/
private def Separates (H : Finset (Finset S)) (U T : Finset S) : Prop :=
  ∃ A ∈ childClusters H U, ∃ B ∈ childClusters H U, A ≠ B ∧
    (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty ∧ (T \ U).Nonempty

/-- A cluster separates three species into three parts exactly when it holds exactly two of them and
is the least cluster holding those two. -/
private theorem dp_separates_iff {H : Finset (Finset S)} (hH : IsHierarchy H) {T U : Finset S}
    (hT : #T = 3) (hU : U ∈ H) :
    Separates H U T ↔ #(T ∩ U) = 2 ∧ lca H (T ∩ U) = U := by
  constructor
  · rintro ⟨A, hA, B, hB, hne, ⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩
    obtain ⟨huT, huA⟩ := mem_inter.1 hu
    obtain ⟨hvT, hvB⟩ := mem_inter.1 hv
    obtain ⟨htT, htU⟩ := mem_sdiff.1 ht
    have huv : u ≠ v := fun e =>
      disjoint_left.1 (hH.disjoint_of_mem_childClusters hA hB hne) huA (e ▸ hvB)
    have hsub : ({u, v} : Finset S) ⊆ T ∩ U :=
      insert_subset (mem_inter.2 ⟨huT, (mem_childClusters.1 hA).2.1.subset huA⟩)
        (singleton_subset_iff.2 (mem_inter.2 ⟨hvT, (mem_childClusters.1 hB).2.1.subset hvB⟩))
    have hlt : #(T ∩ U) < 3 := by
      rw [← hT]
      exact card_lt_card ((ssubset_iff_of_subset inter_subset_left).2
        ⟨t, htT, fun h => htU (mem_inter.1 h).2⟩)
    have h2 : #(T ∩ U) = 2 := by
      have := card_le_card hsub
      rw [card_pair huv] at this
      omega
    have heq : ({u, v} : Finset S) = T ∩ U :=
      eq_of_subset_of_card_le hsub (by rw [h2, card_pair huv])
    refine ⟨h2, ?_⟩
    rw [← heq]
    exact hH.lca_pair_eq_of_mem_childClusters hU hA hB hne huA hvB
  · rintro ⟨h2, hlca⟩
    obtain ⟨u, v, huv, huvT⟩ := card_eq_two.1 h2
    have hu : u ∈ T ∩ U := huvT ▸ mem_insert_self u {v}
    have hv : v ∈ T ∩ U := huvT ▸ mem_insert_of_mem (mem_singleton_self v)
    have hU2 : 2 ≤ #U := by
      have := card_le_card
        (insert_subset (mem_inter.1 hu).2 (singleton_subset_iff.2 (mem_inter.1 hv).2))
      rwa [card_pair huv] at this
    obtain ⟨A, hA, huA⟩ := hH.exists_mem_childClusters hU2 (mem_inter.1 hu).2
    obtain ⟨B, hB, hvB⟩ := hH.exists_mem_childClusters hU2 (mem_inter.1 hv).2
    -- `u` and `v` lie in different children, since `U` is the least cluster holding them
    have hne : A ≠ B := by
      rintro rfl
      obtain ⟨hAH, hAU, -⟩ := mem_childClusters.1 hA
      have : lca H (T ∩ U) ⊆ A := by
        rw [huvT]
        exact lca_subset hAH (insert_subset huA (singleton_subset_iff.2 hvB))
      rw [hlca] at this
      exact not_subset_of_ssubset hAU this
    have hout : (T \ U).Nonempty :=
      card_pos.1 (by have := card_sdiff_add_card_inter T U; omega)
    exact ⟨A, hA, B, hB, hne, ⟨u, mem_inter.2 ⟨(mem_inter.1 hu).1, huA⟩⟩,
      ⟨v, mem_inter.2 ⟨(mem_inter.1 hv).1, hvB⟩⟩, hout⟩

/-- In a hierarchy, two clusters each holding exactly two of three species, and least among the
clusters holding those two, are equal: the two pairs share a species, so the clusters are nested,
and then they hold the same pair. -/
private theorem dp_eq_of_lca {H : Finset (Finset S)} (hH : IsHierarchy H) {T U U' : Finset S}
    (hT : #T = 3) (hU : U ∈ H) (hU' : U' ∈ H) (h2 : #(T ∩ U) = 2) (h : lca H (T ∩ U) = U)
    (h2' : #(T ∩ U') = 2) (h' : lca H (T ∩ U') = U') : U = U' := by
  obtain ⟨e, he⟩ : (T ∩ U ∩ (T ∩ U')).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hd : Disjoint (T ∩ U) (T ∩ U') := disjoint_iff_inter_eq_empty.2 hne
    have := card_le_card (union_subset (inter_subset_left (s₁ := T) (s₂ := U))
      (inter_subset_left (s₁ := T) (s₂ := U')))
    rw [card_union_of_disjoint hd] at this
    omega
  have heU : e ∈ U := (mem_inter.1 (mem_inter.1 he).1).2
  have heU' : e ∈ U' := (mem_inter.1 (mem_inter.1 he).2).2
  rcases hH.subset_or_subset_of_mem hU hU' heU heU' with hsub | hsub
  · have heq : T ∩ U = T ∩ U' :=
      eq_of_subset_of_card_le (inter_subset_inter_left hsub) (by omega)
    rw [← h, ← h', heq]
  · have heq : T ∩ U' = T ∩ U :=
      eq_of_subset_of_card_le (inter_subset_inter_left hsub) (by omega)
    rw [← h, ← h', heq]

/-- **Three species have a separating cluster** in a binary hierarchy: below the least cluster
holding the three, its two children split them as two and one, and the least cluster holding the
two separates the three. -/
private theorem dp_exists_separates {H : Finset (Finset S)} (hH : IsBinaryHierarchy H)
    {T : Finset S} (hT : #T = 3) : ∃ U ∈ H, Separates H U T := by
  obtain ⟨hHier, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hH
  have hTne : T.Nonempty := card_pos.1 (by omega)
  -- a cluster holding exactly two of the three species
  obtain ⟨K, hK, hK2⟩ : ∃ K ∈ H, #(T ∩ K) = 2 := by
    have hV := hHier.lca_mem hTne
    have hTV : T ⊆ lca H T := subset_lca H T
    have hV2 : 2 ≤ #(lca H T) := le_trans (by omega) (card_le_card hTV)
    obtain ⟨K₁, K₂, hK, hch⟩ := card_eq_two.1 (hbin _ hV hV2)
    have hK₁ : K₁ ∈ childClusters H (lca H T) := by rw [hch]; exact mem_insert_self _ _
    have hK₂ : K₂ ∈ childClusters H (lca H T) := by
      rw [hch]; exact mem_insert_of_mem (mem_singleton_self _)
    have hcov : K₁ ∪ K₂ = lca H T := by
      have := hHier.sup_childClusters hV2
      rwa [hch, sup_insert, sup_singleton] at this
    have hdis := hHier.disjoint_of_mem_childClusters hK₁ hK₂ hK
    have hsum : #(T ∩ K₁) + #(T ∩ K₂) = 3 := by
      rw [← card_union_of_disjoint (hdis.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, hcov, inter_eq_left.2 hTV, hT]
    -- neither child holds the three species
    have hlt : ∀ K ∈ childClusters H (lca H T), #(T ∩ K) ≠ 3 := by
      intro K hKc h3
      have hTK : T ⊆ K := by
        have := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := K)) (by omega)
        rw [← this]
        exact inter_subset_right
      obtain ⟨hKH, hKV, -⟩ := mem_childClusters.1 hKc
      exact not_subset_of_ssubset hKV (lca_subset hKH hTK)
    by_cases h₁ : #(T ∩ K₁) = 2
    · exact ⟨K₁, (mem_childClusters.1 hK₁).1, h₁⟩
    · refine ⟨K₂, (mem_childClusters.1 hK₂).1, ?_⟩
      have := hlt K₁ hK₁
      have := hlt K₂ hK₂
      omega
  -- the least cluster holding those two
  have hne : (T ∩ K).Nonempty := card_pos.1 (by omega)
  have hU₀ := hHier.lca_mem hne
  have hU₀K : lca H (T ∩ K) ⊆ K := lca_subset hK inter_subset_right
  have heq : T ∩ lca H (T ∩ K) = T ∩ K := by
    refine Subset.antisymm (inter_subset_inter_left hU₀K) fun s hs => ?_
    exact mem_inter.2 ⟨(mem_inter.1 hs).1, subset_lca H (T ∩ K) hs⟩
  exact ⟨_, hU₀, (dp_separates_iff hHier hT hU₀).2 ⟨by rw [heq, hK2], by rw [heq]⟩⟩

/-- **At most one cluster separates three leaves**, a step that the paper leaves out: in a rooted
tree, two clusters that separate three given leaves into three parts are equal. Each of them holds
exactly two of the leaves and is the least cluster holding them; the two pairs share a leaf, so the
clusters are nested and hold the same pair. With the existence of a separating cluster, exactly one
cluster of a binary rooted tree separates three given leaves into three parts. -/
private theorem dp_separates_unique {H : Finset (Finset S)} (hH : IsHierarchy H)
    {T U U' : Finset S} (hT : #T = 3) (hU : U ∈ H) (hU' : U' ∈ H) (h : Separates H U T)
    (h' : Separates H U' T) : U = U' := by
  obtain ⟨h2, hl⟩ := (dp_separates_iff hH hT hU).1 h
  obtain ⟨h2', hl'⟩ := (dp_separates_iff hH hT hU').1 h'
  exact dp_eq_of_lca hH hT hU hU' h2 hl h2' hl'

/-- **The cherry of one species is never split** (Section 2.3: "there could never be a tripartition
where `b` and `c` belong to one side, `a₁` to another side, and `a₂` to a third side"): two
individuals of one species never lie in two different parts of a lifted tripartition, since the
parts are lifts of disjoint sets of species. -/
private theorem dp_not_isCherryAnchor (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {U : Finset S} {P Q : Finset R} (hP : ∀ x ∈ P, ∀ y ∈ P, m x = m y) :
    ¬ IsCherryAnchor (H.image (lift m)) (lift m U) P Q := by
  rintro ⟨A', hA', B', hB', hne, a, ha, b, rfl, h⟩
  rw [dp_childClusters_image_lift hm] at hA' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
  -- `b` is of the species of `a`, so it lies in the lift of `A`, as `a` does
  have hbA : b ∈ lift m A := isSpeciesClosed_lift m A a b
    (hP a (mem_insert_self a {b}) b (mem_insert_of_mem (mem_singleton_self b))) ha
  rcases h with ⟨hbB, -⟩ | ⟨hbU, -⟩
  · exact disjoint_left.1 (dp_disjoint_lift (hH.disjoint_of_mem_childClusters hA hB
      fun e => hne (e ▸ rfl))) hbA hbB
  · exact hbU (lift_mono m (mem_childClusters.1 hA).2.1.subset hbA)

/-- The cherry `{b, c}` of a quartet tree is split at a cluster `U` when `b` lies in the lift of a
child `A` of `U` and either `c` lies in the lift of another child and the other cherry outside the
lift of `U`, or `c` lies outside the lift of `U` and the other cherry in the lift of another
child. -/
private theorem dp_isCherryAnchor_lift (hm : Function.Surjective m) {H : Finset (Finset S)}
    {U A B : Finset S} (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U) (hne : A ≠ B)
    {P Q : Finset R} {b c : R} (hQ : Q = {b, c}) (hb : m b ∈ A)
    (h : (m c ∈ B ∧ ∀ r ∈ P, m r ∉ U) ∨ (m c ∉ U ∧ ∀ r ∈ P, m r ∈ B)) :
    IsCherryAnchor (H.image (lift m)) (lift m U) Q P := by
  have hA' : lift m A ∈ childClusters (H.image (lift m)) (lift m U) := by
    rw [dp_childClusters_image_lift hm]
    exact mem_image_of_mem _ hA
  have hB' : lift m B ∈ childClusters (H.image (lift m)) (lift m U) := by
    rw [dp_childClusters_image_lift hm]
    exact mem_image_of_mem _ hB
  refine ⟨_, hA', _, hB', fun e => hne (lift_injective hm e), b, (mem_lift m).2 hb, c, hQ, ?_⟩
  rcases h with ⟨hc, hP⟩ | ⟨hc, hP⟩
  · refine Or.inl ⟨(mem_lift m).2 hc, fun r hr => ?_⟩
    rw [← lift_compl, mem_lift, mem_compl]
    exact hP r hr
  · exact Or.inr ⟨fun h => hc ((mem_lift m).1 h), fun r hr => (mem_lift m).2 (hP r hr)⟩

/-- Three items, each in one of three parts, no two in the same part, are in three different
parts. -/
private theorem dp_three_parts {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Prop} (pa : a₁ ∨ a₂ ∨ a₃)
    (pb : b₁ ∨ b₂ ∨ b₃) (pc : c₁ ∨ c₂ ∨ c₃) (eab : ¬ (a₁ ∧ b₁) ∧ ¬ (a₂ ∧ b₂) ∧ ¬ (a₃ ∧ b₃))
    (eac : ¬ (a₁ ∧ c₁) ∧ ¬ (a₂ ∧ c₂) ∧ ¬ (a₃ ∧ c₃))
    (ebc : ¬ (b₁ ∧ c₁) ∧ ¬ (b₂ ∧ c₂) ∧ ¬ (b₃ ∧ c₃)) :
    (a₃ ∧ ((b₁ ∧ c₂) ∨ (c₁ ∧ b₂))) ∨ (a₁ ∧ ((b₂ ∧ c₃) ∨ (c₂ ∧ b₃))) ∨
      (a₂ ∧ ((b₃ ∧ c₁) ∨ (c₃ ∧ b₁))) := by
  obtain ⟨e₁, e₂, e₃⟩ := eab
  obtain ⟨f₁, f₂, f₃⟩ := eac
  obtain ⟨g₁, g₂, g₃⟩ := ebc
  rcases pa with ha | ha | ha <;> rcases pb with hb | hb | hb <;> rcases pc with hc | hc | hc <;>
    first
    | exact (e₁ ⟨ha, hb⟩).elim | exact (e₂ ⟨ha, hb⟩).elim | exact (e₃ ⟨ha, hb⟩).elim
    | exact (f₁ ⟨ha, hc⟩).elim | exact (f₂ ⟨ha, hc⟩).elim | exact (f₃ ⟨ha, hc⟩).elim
    | exact (g₁ ⟨hb, hc⟩).elim | exact (g₂ ⟨hb, hc⟩).elim | exact (g₃ ⟨hb, hc⟩).elim
    | exact Or.inl ⟨ha, Or.inl ⟨hb, hc⟩⟩ | exact Or.inl ⟨ha, Or.inr ⟨hc, hb⟩⟩
    | exact Or.inr (Or.inl ⟨ha, Or.inl ⟨hb, hc⟩⟩) | exact Or.inr (Or.inl ⟨ha, Or.inr ⟨hc, hb⟩⟩)
    | exact Or.inr (Or.inr ⟨ha, Or.inl ⟨hb, hc⟩⟩) | exact Or.inr (Or.inr ⟨ha, Or.inr ⟨hc, hb⟩⟩)

/-- For a quartet tree `a₁a₂|bc` of three species, with the cherry `P = {a₁, a₂}` of species `σ`,
the cherry `{b, c}` is split at a cluster exactly when the cluster separates the three species:
`b` and `c` then lie in two of the three parts, and `a₁, a₂` in the third. -/
private theorem dp_isCherryAnchor_iff_separates (hm : Function.Surjective m)
    {H : Finset (Finset S)} (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    {P : Finset R} (hP : P ∈ q.val) {σ : S} (hPσ : ∀ r ∈ P, m r = σ) {U : Finset S} :
    IsCherryAnchor (H.image (lift m)) (lift m U) (q.taxa \ P) P ↔
      Separates H U (q.taxa.image m) := by
  set T := q.taxa.image m with hTdef
  have hPq := q.subset_taxa hP
  obtain ⟨a, ha⟩ : P.Nonempty := card_pos.1 (by rw [q.card_of_mem hP]; omega)
  constructor
  · rintro ⟨A', hA', B', hB', hne, b, hb, c, hQ, h⟩
    rw [dp_childClusters_image_lift hm] at hA' hB'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    have hbq : b ∈ q.taxa := (mem_sdiff.1 (hQ ▸ mem_insert_self b {c})).1
    have hcq : c ∈ q.taxa := (mem_sdiff.1 (hQ ▸ mem_insert_of_mem (mem_singleton_self c))).1
    refine ⟨A, hA, B, hB, fun e => hne (e ▸ rfl),
      ⟨m b, mem_inter.2 ⟨mem_image_of_mem m hbq, (mem_lift m).1 hb⟩⟩, ?_⟩
    rcases h with ⟨hcB, hPU⟩ | ⟨hcU, hPB⟩
    · have haU := hPU ha
      rw [← lift_compl, mem_lift] at haU
      exact ⟨⟨m c, mem_inter.2 ⟨mem_image_of_mem m hcq, (mem_lift m).1 hcB⟩⟩,
        ⟨m a, mem_sdiff.2 ⟨mem_image_of_mem m (hPq ha), mem_compl.1 haU⟩⟩⟩
    · exact ⟨⟨m a, mem_inter.2 ⟨mem_image_of_mem m (hPq ha), (mem_lift m).1 (hPB ha)⟩⟩,
        ⟨m c, mem_sdiff.2 ⟨mem_image_of_mem m hcq, fun h => hcU ((mem_lift m).2 h)⟩⟩⟩
  · rintro ⟨A, hA, B, hB, hne, ⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩
    obtain ⟨huT, huA⟩ := mem_inter.1 hu
    obtain ⟨hvT, hvB⟩ := mem_inter.1 hv
    obtain ⟨htT, htU⟩ := mem_sdiff.1 ht
    have hAB := hH.disjoint_of_mem_childClusters hA hB hne
    have hAU := (mem_childClusters.1 hA).2.1.subset
    have hBU := (mem_childClusters.1 hB).2.1.subset
    -- the three parts hold one species each
    have huv : u ≠ v := fun e => disjoint_left.1 hAB huA (e ▸ hvB)
    have hut : u ≠ t := fun e => htU (e ▸ hAU huA)
    have hvt : v ≠ t := fun e => htU (e ▸ hBU hvB)
    have hT3 : T = {u, v, t} := (eq_of_subset_of_card_le
      (insert_subset huT (insert_subset hvT (singleton_subset_iff.2 htT)))
      (by rw [hq, card_eq_three.2 ⟨u, v, t, huv, hut, hvt, rfl⟩])).symm
    have hloc : ∀ s ∈ T, (s ∈ A → s = u) ∧ (s ∈ B → s = v) ∧ (s ∈ Uᶜ → s = t) := by
      intro s hs
      rw [hT3, mem_insert, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨fun _ => rfl, fun h => absurd h (disjoint_left.1 hAB huA),
          fun h => absurd (hAU huA) (mem_compl.1 h)⟩
      · exact ⟨fun h => absurd hvB (disjoint_left.1 hAB h), fun _ => rfl,
          fun h => absurd (hBU hvB) (mem_compl.1 h)⟩
      · exact ⟨fun h => absurd (hAU h) htU, fun h => absurd (hBU h) htU, fun _ => rfl⟩
    have hpart : ∀ s ∈ T, s ∈ A ∨ s ∈ B ∨ s ∈ Uᶜ := by
      intro s hs
      rw [hT3, mem_insert, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl huA
      · exact Or.inr (Or.inl hvB)
      · exact Or.inr (Or.inr (mem_compl.2 htU))
    have hexcl : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' →
        ¬ (s ∈ A ∧ s' ∈ A) ∧ ¬ (s ∈ B ∧ s' ∈ B) ∧ ¬ (s ∈ Uᶜ ∧ s' ∈ Uᶜ) := by
      intro s hs s' hs' hss'
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · exact hss' (((hloc s hs).1 h1).trans ((hloc s' hs').1 h2).symm)
      · exact hss' (((hloc s hs).2.1 h1).trans ((hloc s' hs').2.1 h2).symm)
      · exact hss' (((hloc s hs).2.2 h1).trans ((hloc s' hs').2.2 h2).symm)
    -- the other cherry `{b, c}`, and the three species `σ`, `m b`, `m c`, which are distinct
    obtain ⟨b, c, hbc, hQbc⟩ := card_eq_two.1 (q.card_of_mem (q.sdiff_mem hP))
    have hQcb : q.taxa \ P = {c, b} := hQbc.trans (pair_comm b c)
    have hbq : b ∈ q.taxa := (mem_sdiff.1 (hQbc ▸ mem_insert_self b {c})).1
    have hcq : c ∈ q.taxa := (mem_sdiff.1 (hQbc ▸ mem_insert_of_mem (mem_singleton_self c))).1
    have hσT : σ ∈ T := hPσ a ha ▸ mem_image_of_mem m (hPq ha)
    have hbT : m b ∈ T := mem_image_of_mem m hbq
    have hcT : m c ∈ T := mem_image_of_mem m hcq
    have hTeq : T = {σ, m b, m c} := by
      refine Subset.antisymm (fun s hs => ?_) (insert_subset hσT (insert_subset hbT
        (singleton_subset_iff.2 hcT)))
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
      by_cases hrP : r ∈ P
      · rw [hPσ r hrP]
        exact mem_insert_self _ _
      · have : r ∈ ({b, c} : Finset R) := hQbc ▸ mem_sdiff.2 ⟨hr, hrP⟩
        rcases mem_insert.1 this with rfl | h
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [mem_singleton.1 h]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have h3 := hq
    rw [hTeq] at h3
    have hσb : σ ≠ m b := fun h => by
      rw [h, insert_eq_of_mem (mem_insert_self _ _)] at h3
      exact absurd (h3 ▸ card_le_two) (by norm_num)
    have hσc : σ ≠ m c := fun h => by
      rw [h, insert_eq_of_mem (mem_insert_of_mem (mem_singleton_self _))] at h3
      exact absurd (h3 ▸ card_le_two) (by norm_num)
    have hbc' : m b ≠ m c := fun h => by
      rw [h, pair_eq_singleton] at h3
      exact absurd (h3 ▸ card_le_two) (by norm_num)
    have hPout : σ ∈ Uᶜ → ∀ r ∈ P, m r ∉ U := fun h r hr => (hPσ r hr) ▸ mem_compl.1 h
    have hPin : ∀ {X : Finset S}, σ ∈ X → ∀ r ∈ P, m r ∈ X := fun h r hr => (hPσ r hr) ▸ h
    -- the three species lie in the three parts, one in each
    rcases dp_three_parts (hpart σ hσT) (hpart (m b) hbT) (hpart (m c) hcT)
        (hexcl σ hσT (m b) hbT hσb) (hexcl σ hσT (m c) hcT hσc) (hexcl (m b) hbT (m c) hcT hbc')
      with ⟨hσ', ⟨hb, hc⟩ | ⟨hc, hb⟩⟩ | ⟨hσ', ⟨hb, hc⟩ | ⟨hc, hb⟩⟩ | ⟨hσ', ⟨hb, hc⟩ | ⟨hc, hb⟩⟩
    · exact dp_isCherryAnchor_lift hm hA hB hne hQbc hb (Or.inl ⟨hc, hPout hσ'⟩)
    · exact dp_isCherryAnchor_lift hm hA hB hne hQcb hc (Or.inl ⟨hb, hPout hσ'⟩)
    · exact dp_isCherryAnchor_lift hm hB hA hne.symm hQbc hb
        (Or.inr ⟨mem_compl.1 hc, hPin hσ'⟩)
    · exact dp_isCherryAnchor_lift hm hB hA hne.symm hQcb hc
        (Or.inr ⟨mem_compl.1 hb, hPin hσ'⟩)
    · exact dp_isCherryAnchor_lift hm hA hB hne hQcb hc (Or.inr ⟨mem_compl.1 hb, hPin hσ'⟩)
    · exact dp_isCherryAnchor_lift hm hA hB hne hQbc hb (Or.inr ⟨mem_compl.1 hc, hPin hσ'⟩)

end Anchors


omit [Fintype S] in
/-- The total weight is the sum over the quartet trees of their weights, each counted once for
each cluster at which the dynamic program counts it. -/
theorem dpWeight_eq_sum (w : QuartetTree R → ℝ) (H : Finset (Finset S)) :
    dpWeight w m H = ∑ q, (#(dpAnchors m H q) : ℝ) * w q := by
  unfold dpWeight nodeWeight dpAnchors
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **An important quartet is counted exactly twice** (`sec2.3:important-twice`, Section 2.3: "an
important quartet will be counted by the dynamic programming exactly twice, just like single
individual ASTRAL, because the constraints have no bearing on quartets with one individual from four
different species"): twice if the extended species tree displays it, and never otherwise. -/
theorem card_dpAnchors_of_four (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 4) :
    #(dpAnchors m H q) = if Displays (extend m (unroot H)) q then 2 else 0 := by
  obtain ⟨hHier, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hH
  have hfilter : dpAnchors m H q =
      H.filter fun U => IsAnchorOf H U ⟨speciesQuartet m q, isQuartetTree_speciesQuartet hq⟩ := by
    refine filter_congr fun U _ => ?_
    rw [dp_isAnchorOf_iff hm]
    unfold IsAnchorOf
    simp only [dp_isAnchoredAt_lift_iff hq]
  rw [hfilter, External.Mirarab2014.lemma1_rooted hHier hbin]
  exact if_congr (displays_extend_iff hq).symm rfl rfl

/-- **Quartets of at most two species are never counted** (`sec2.3:le2-never`, Section 2.3: "A quartet
`Q` with individuals from two or one species (`|m(Q)| ≤ 2`) will always intersect with at most two of
sides of `X|Y|Z`, and thus, can never be counted by any `W(X|Y|Z)` calculation"). -/
theorem dpAnchors_of_le_two (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) ≤ 2) : dpAnchors m H q = ∅ := by
  refine filter_eq_empty_iff.2 fun U _ hanc => ?_
  obtain ⟨A, hA, B, hB, hne, h⟩ := (dp_isAnchorOf_iff hm).1 hanc
  have hAB := hH.disjoint_of_mem_childClusters hA hB hne
  have hAU := (mem_childClusters.1 hA).2.1.subset
  have hBU := (mem_childClusters.1 hB).2.1.subset
  obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, ⟨z, hz, hzC⟩⟩ := dp_exists_of_isAnchoredAt h
  rw [mem_lift] at hxA hyB hzC
  -- the three taxa are of three species
  have hxy : m x ≠ m y := fun e => disjoint_left.1 hAB hxA (e ▸ hyB)
  have hxz : m x ≠ m z := fun e => mem_compl.1 hzC (e ▸ hAU hxA)
  have hyz : m y ≠ m z := fun e => mem_compl.1 hzC (e ▸ hBU hyB)
  have hsub : ({m x, m y, m z} : Finset S) ⊆ q.taxa.image m :=
    insert_subset (mem_image_of_mem m hx) (insert_subset (mem_image_of_mem m hy)
      (singleton_subset_iff.2 (mem_image_of_mem m hz)))
  have h3 : #({m x, m y, m z} : Finset S) = 3 := card_eq_three.2 ⟨_, _, _, hxy, hxz, hyz, rfl⟩
  have := card_le_card hsub
  omega

/-- **A trivial quartet of three species is counted exactly once** (`sec2.3:three-once`, Section
2.3: for `Q = {a₁, a₂, b, c}` with `m(a₁) = m(a₂)`, "For any species considered by the search space
of the dynamic programming, there exist a tripartition … where `a₁` and `a₂` belong to one side, `b`
belongs to a different side, and `c` belongs to the third side … Note that this is true for any tree
that the dynamic programming could produce. Moreover, these quartets will be counted only once since
there could never be a tripartition where `b` and `c` belong to one side, `a₁` to another side, and
`a₂` to a third side"): the quartet tree `a₁a₂|bc` is counted at exactly one cluster of every binary
rooted species tree. It is counted where one of its cherries has its two individuals in two parts
and the other cherry in the third; the cherry `{a₁, a₂}` never is, and the cherry `{b, c}` is at the
clusters that separate the three species into three parts, of which there is exactly one. -/
theorem card_dpAnchors_of_three (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ∃ B ∈ q.val, #(B.image m) = 1) : #(dpAnchors m H q) = 1 := by
  obtain ⟨P, hP, hP1⟩ := hB
  obtain ⟨σ, hσ⟩ := card_eq_one.1 hP1
  have hPσ : ∀ r ∈ P, m r = σ := fun r hr => mem_singleton.1 (hσ ▸ mem_image_of_mem m hr)
  have hsd : q.taxa \ (q.taxa \ P) = P := Finset.sdiff_sdiff_eq_self (q.subset_taxa hP)
  -- the clusters at which `q` is counted: those at which a cherry of `q` is split; the cherry `P`
  -- of one species never is, and the other cherry is at the clusters separating the three species
  have hfilter : dpAnchors m H q = H.filter fun U => Separates H U (q.taxa.image m) := by
    refine filter_congr fun U _ => ?_
    rw [isAnchorOf_iff, ← dp_isCherryAnchor_iff_separates hm hH.1 hq hP hPσ]
    constructor
    · rintro ⟨P', hP', h⟩
      rw [q.eq_pair_of_mem hP, mem_insert, mem_singleton] at hP'
      rcases hP' with rfl | rfl
      · exact absurd h (dp_not_isCherryAnchor hm hH.1 fun x hx y hy =>
          (hPσ x hx).trans (hPσ y hy).symm)
      · rwa [hsd] at h
    · intro h
      exact ⟨q.taxa \ P, q.sdiff_mem hP, by rwa [hsd]⟩
  -- exactly one cluster separates the three species
  obtain ⟨U₀, hU₀, h₀⟩ := dp_exists_separates hH hq
  rw [hfilter, card_eq_one]
  refine ⟨U₀, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hU₀, h₀⟩, fun U hU => ?_⟩⟩
  obtain ⟨hU, h⟩ := mem_filter.1 hU
  exact dp_separates_unique hH.1 hq hU hU₀ h h₀

/-- The other resolutions of a quartet of three species, `a₁b|a₂c`, are never counted: the two
individuals of one species would lie in two parts. -/
theorem dpAnchors_of_three_of_not (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ¬ ∃ B ∈ q.val, #(B.image m) = 1) : dpAnchors m H q = ∅ := by
  refine filter_eq_empty_iff.2 fun U _ hanc => ?_
  obtain ⟨A, hA, B, hB', hne, h⟩ := (dp_isAnchorOf_iff hm).1 hanc
  have hAB := hH.disjoint_of_mem_childClusters hA hB' hne
  have hAU := (mem_childClusters.1 hA).2.1.subset
  have hBU := (mem_childClusters.1 hB').2.1.subset
  -- two individuals of `q` of one species
  obtain ⟨u, hu, v, hv, huv, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (t := q.taxa.image m) (by rw [hq, q.card_taxa]; omega) fun r hr => mem_image_of_mem m hr
  -- they form a cherry, since the three parts are species-closed
  have hpair := dp_pair_mem_of_isAnchoredAt (isSpeciesClosed_lift m A) (isSpeciesClosed_lift m B)
    (isSpeciesClosed_lift m Uᶜ) (dp_disjoint_lift hAB)
    (dp_disjoint_lift (disjoint_compl_right.mono_left hAU))
    (dp_disjoint_lift (disjoint_compl_right.mono_left hBU)) h hu hv huv he
  refine hB ⟨{u, v}, hpair, ?_⟩
  rw [image_insert, image_singleton, he, pair_eq_singleton, card_singleton]

/-- **The total weight of a species tree** (Section 2.3, the cases above together): twice the weight
of the quartet trees of four species that the extended tree displays, plus the weight of the
quartet trees `a₁a₂|bc` of three species. -/
theorem dpWeight_eq (hm : Function.Surjective m) (w : QuartetTree R → ℝ) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) :
    dpWeight w m H =
      2 * (∑ q, if #(q.taxa.image m) = 4 ∧ Displays (extend m (unroot H)) q then w q else 0) +
        threeWeight m w := by
  rw [dpWeight_eq_sum, threeWeight, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have hle : #(q.taxa.image m) ≤ 4 := card_image_le.trans q.card_taxa.le
  by_cases h4 : #(q.taxa.image m) = 4
  · rw [card_dpAnchors_of_four m hm hH h4]
    simp only [h4, true_and, show (4 : ℕ) ≠ 3 by decide, false_and, ite_false, add_zero]
    split_ifs <;> push_cast <;> ring
  · by_cases h3 : #(q.taxa.image m) = 3
    · by_cases hB : ∃ B ∈ q.val, #(B.image m) = 1
      · rw [card_dpAnchors_of_three m hm hH h3 hB]
        simp [h3, hB]
      · rw [dpAnchors_of_three_of_not m hm hH.1 h3 hB]
        simp [h3, hB]
    · rw [dpAnchors_of_le_two m hm hH.1 (by omega)]
      simp [h3, h4]

/-- **The score from the total weight**: for gene trees on their leaf sets, twice the quartet score of
a binary species tree is the total weight that the dynamic program gives to any of its rootings,
plus twice its part on trivial quartets (which is the same for every species tree,
`trivialScore_eq`), minus the weight of the trivial quartets that the dynamic program counts. -/
theorem two_mul_quartetScore (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) :
    2 * (quartetScore m L 𝒯 (unroot H) : ℝ) =
      dpWeight (geneWeight L 𝒯) m H + 2 * trivialScore m L 𝒯 (unroot H) -
        threeWeight m (geneWeight L 𝒯) := by
  have hT : IsBinaryTree (unroot H) := isBinaryTree_iff.2 ⟨H, hH, rfl⟩
  rw [quartetScore_eq_add, Nat.cast_add, importantScore_eq_sum m L 𝒯 h𝒯 hT,
    dpWeight_eq m hm _ hH]
  ring

/-! ### ASTRAL-multi optimizes the quartet score -/

/-- **Counting a trivial quartet does not matter** (`sec2.3:does-not-matter`, Section 2.3: "to find
the species tree that maximizes the score, it does not matter if we count a given trivial quartet,
as long as we either always count it or always ignore it"): two objectives that differ by a
quantity independent of the species tree have the same optima. -/
theorem isMax_iff_of_sub_const {ι : Type*} (p : ι → Prop) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ T, p T → f T = g T + c) {T : ι} (hT : p T) :
    (∀ T', p T' → f T' ≤ f T) ↔ ∀ T', p T' → g T' ≤ g T := by
  refine forall₂_congr fun T' hT' => ?_
  rw [h T' hT', h T hT, add_le_add_iff_right]

/-- **ASTRAL-multi optimizes the quartet score** (`sec2.3:optimizes`, Section 2.3: "the dynamic
programming, with two simple modifications, will optimize the quartet score correctly"). With
allowed clusters that contain all or none of the individuals of each species, closed under
complement, and holding the lifted bipartitions of some binary species tree, ASTRAL-multi returns a
tree, and every tree that it can return, whatever the rule for breaking ties, is the extended tree of
a binary species tree drawing its bipartitions from `𝒞` whose quartet score is the largest among
those trees; removing the terminal branches gives that species tree. -/
theorem dp_optimal (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞)
    (hne : ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U →
        ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞 ∧ U = extend m T ∧
          collapse m U = T ∧
          ∀ T' : Finset (Finset S), IsBinaryTree T' → T'.image (lift m) ⊆ 𝒞 →
            quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T := by
  -- a binary species tree drawing its sides from `𝒞` has a binary rooting whose clusters other
  -- than the root lift into `𝒞`
  have hroot : ∀ {T' : Finset (Finset S)}, IsBinaryTree T' → T'.image (lift m) ⊆ 𝒞 →
      ∃ HS, IsBinaryHierarchy HS ∧ (HS.erase univ).image (lift m) ⊆ 𝒞 ∧ unroot HS = T' := by
    intro T' hT' hsub
    obtain ⟨HS, hHS, hHSu⟩ := hT'.exists_isBinaryClusterTree (𝒞 := dpSpeciesClusters m 𝒞)
      fun A hA => mem_filter.2 ⟨mem_univ _, hsub (mem_image_of_mem _ hA)⟩
    obtain ⟨hHier, hbin, hmem⟩ := isBinaryClusterTree_univ_iff.1 hHS
    refine ⟨HS, isBinaryHierarchy_iff_card_childClusters.2 ⟨hHier, hbin⟩, ?_, hHSu⟩
    intro V hV
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hV
    obtain ⟨hne, hU⟩ := mem_erase.1 hU
    exact (mem_filter.1 (hmem U hU hne)).2
  refine ⟨?_, fun U hU => ?_⟩
  · obtain ⟨T, hT, hsub⟩ := hne
    obtain ⟨HS, hHS, h𝒞', -⟩ := hroot hT hsub
    obtain ⟨H, hH⟩ := exists_isMultiTraceback m hm (w := geneWeight L 𝒯) hHS h𝒞'
    exact ⟨unroot H, H, hH, rfl⟩
  · obtain ⟨H, hH, rfl⟩ := hU
    obtain ⟨HS, hHS, h𝒞', rfl, hval, hext, hcoll⟩ := hH.exists_extend m hm h𝒞
    refine ⟨unroot HS, isBinaryTree_iff.2 ⟨HS, hHS, rfl⟩, ?_, hext, hcoll, ?_⟩
    · intro V hV
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hV
      rcases mem_unroot.1 hA with ⟨hA, hne⟩ | ⟨hA, hne⟩
      · exact h𝒞' (mem_image_of_mem _ (mem_erase.2 ⟨hne, hA⟩))
      · have := hc _ (h𝒞' (mem_image_of_mem _ (mem_erase.2 ⟨hne, hA⟩)))
        rwa [← lift_compl, compl_compl] at this
    · intro T' hT' hsub
      obtain ⟨HS', hHS', h𝒞'', rfl⟩ := hroot hT' hsub
      -- the rooted species trees that the recursion ranges over
      let p : Finset (Finset S) → Prop := fun H =>
        IsBinaryHierarchy H ∧ (H.erase univ).image (lift m) ⊆ 𝒞
      -- the recursion's objective counts the important quartets twice, the trivial quartets of
      -- three species once and the others never: it differs from twice the quartet score by a
      -- quantity that does not depend on the species tree
      have hconst : ∀ H, p H → 2 * (quartetScore m L 𝒯 (unroot H) : ℝ) =
          dpWeight (geneWeight L 𝒯) m H +
            (2 * trivialScore m L 𝒯 (unroot HS) - threeWeight m (geneWeight L 𝒯)) := by
        intro H hH
        rw [two_mul_quartetScore m hm L 𝒯 h𝒯 hH.1,
          trivialScore_eq m L 𝒯 (T := unroot H) (T' := unroot HS) ⟨H, hH.1.1, rfl⟩
            ⟨HS, hHS.1, rfl⟩]
        ring
      -- the tree that backtracking returns maximizes the recursion's objective
      have hmax : ∀ H, p H → dpWeight (geneWeight L 𝒯) m H ≤ dpWeight (geneWeight L 𝒯) m HS := by
        intro H hH
        have hle := dpWeight_le_multiValue m hm (w := geneWeight L 𝒯) hH.1 hH.2
        rw [hval] at hle
        exact_mod_cast hle
      -- so it maximizes the quartet score: the trivial quartets do not matter
      have h := (isMax_iff_of_sub_const p (fun H => 2 * (quartetScore m L 𝒯 (unroot H) : ℝ))
        (fun H => dpWeight (geneWeight L 𝒯) m H) _ hconst ⟨hHS, h𝒞'⟩).2 hmax HS' ⟨hHS', h𝒞''⟩
      have : (quartetScore m L 𝒯 (unroot HS') : ℝ) ≤ quartetScore m L 𝒯 (unroot HS) := by
        linarith
      exact_mod_cast this

/-- **The value of the recursion is not the quartet score** (`sec2.3:not-score`, Section 2.3: "it will
not compute the correct quartet score because it fails to count some trivial quartets. To address
this, in the end, the score of the species tree is recomputed with a simple procedure that
explicitly counts trivial quartets"). For an output `U = T_ext`, the value of the recursion at all
the individuals is twice the quartet score of `T`, minus twice its part on trivial quartets, plus
the weight of the trivial quartets of three species that the recursion counts. -/
theorem dp_value (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {U : Finset (Finset R)}
    (hU : IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) {T : Finset (Finset S)} (hT : IsBinaryTree T)
    (hUT : U = extend m T) :
    multiValue (geneWeight L 𝒯) m 𝒞 univ =
      ((2 * (quartetScore m L 𝒯 T : ℝ) - 2 * trivialScore m L 𝒯 T +
        threeWeight m (geneWeight L 𝒯) : ℝ) : WithBot ℝ) := by
  obtain ⟨H, hH, rfl⟩ := hU
  obtain ⟨HS, hHS, -, -, hval, hext, -⟩ := hH.exists_extend m hm h𝒞
  have hTu : IsUnrootedTree T := by
    obtain ⟨H', hH', rfl, -⟩ := hT
    exact ⟨H', hH', rfl⟩
  -- removing the terminal branches of the output gives back `T`: the unrooted tree of `HS`
  have hTHS : T = unroot HS := by
    rw [← collapse_extend hm hTu, ← hUT, hext, collapse_extend hm ⟨HS, hHS.1, rfl⟩]
  subst hTHS
  rw [hval]
  have := two_mul_quartetScore m hm L 𝒯 h𝒯 hHS
  exact congrArg _ (by linarith)

/-- **The value of the recursion differs from twice the score** (`sec2.3:not-score:example`, Section 2.3).
On three species, one of them with two individuals, and one gene tree `a₁a₂|bc`, the only quartet is
trivial and agrees with the output, so the quartet score is `1`, while the recursion counts it once:
its value is `1`, not `2` (the single-individual relation between the two, Mirarab et al. 2014,
fails). -/
theorem exists_dp_value_ne :
    ∃ (m : Fin 4 → Fin 3) (L : Fin 1 → Finset (Fin 4)) (𝒯 : Fin 1 → Finset (Finset (Fin 4)))
      (𝒞 : Finset (Finset (Fin 4))) (U : Finset (Finset (Fin 4))) (T : Finset (Finset (Fin 3))),
      Function.Surjective m ∧ (∀ i, IsTreeOn (L i) (𝒯 i)) ∧ (∀ A ∈ 𝒞, IsSpeciesClosed m A) ∧
        (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) ∧ IsMultiOutput (geneWeight L 𝒯) m 𝒞 U ∧ IsBinaryTree T ∧
        U = extend m T ∧ quartetScore m L 𝒯 T = 1 ∧ multiValue (geneWeight L 𝒯) m 𝒞 univ = 1 := by
  -- the individuals `0, 1` of species `0`, `2` of species `1`, `3` of species `2`
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 4 → Fin 3, m₀ = ![0, 0, 1, 2] := ⟨_, rfl⟩
  have hsurj : Function.Surjective m₀ := by rw [hm₀]; decide
  -- the gene tree `01|23`
  obtain ⟨G, hG⟩ : ∃ G : Finset (Finset (Fin 4)), G = {univ, {0, 1}, {0}, {1}, {2}, {3}} :=
    ⟨_, rfl⟩
  have hGH : IsHierarchy G := by
    rw [hG]
    unfold IsHierarchy
    decide
  have ht : IsTreeOn univ (unroot G) := isTreeOn_univ_iff.2 ⟨G, hGH, rfl⟩
  -- the allowed clusters: the nonempty proper species-closed sets
  let 𝒞₀ : Finset (Finset (Fin 4)) :=
    univ.filter fun A => A.Nonempty ∧ A ≠ univ ∧ IsSpeciesClosed m₀ A
  have h𝒞 : ∀ A ∈ 𝒞₀, IsSpeciesClosed m₀ A := fun A hA => (mem_filter.1 hA).2.2.2
  have hc : ∀ A ∈ 𝒞₀, Aᶜ ∈ 𝒞₀ := by
    intro A hA
    obtain ⟨-, hne, hu, hcl⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_, hcl.compl⟩
    · rw [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]
      exact hu
    · rw [Ne, compl_eq_univ_iff]
      exact hne.ne_empty
  have hTu : ∀ {T : Finset (Finset (Fin 3))}, IsBinaryTree T → IsUnrootedTree T := by
    rintro T ⟨H, hH, rfl, -⟩
    exact ⟨H, hH, rfl⟩
  have hlift : ∀ {T : Finset (Finset (Fin 3))}, IsUnrootedTree T → T.image (lift m₀) ⊆ 𝒞₀ := by
    intro T hT V hV
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hV
    have hAc := hT.nonempty_of_mem (hT.compl_mem hA)
    refine mem_filter.2 ⟨mem_univ _, (lift_nonempty_iff hsurj).2 (hT.nonempty_of_mem hA),
      fun h => ?_, isSpeciesClosed_lift m₀ A⟩
    rw [lift_eq_univ_iff hsurj] at h
    rw [h, compl_univ] at hAc
    exact not_nonempty_empty hAc
  -- a binary species tree
  have hT₀ : IsBinaryTree (unroot ({univ, {0, 1}, {0}, {1}, {2}} : Finset (Finset (Fin 3)))) :=
    isBinaryTree_iff.2 ⟨_, by unfold IsBinaryHierarchy IsHierarchy; decide, rfl⟩
  obtain ⟨⟨U, hU⟩, hout⟩ := dp_optimal m₀ hsurj (fun _ => univ) (fun _ => unroot G) (fun _ => ht)
    h𝒞 hc ⟨_, hT₀, hlift (hTu hT₀)⟩
  obtain ⟨T, hT, -, hUT, -, -⟩ := hout U hU
  -- the only set of four individuals, and the quartet tree `01|23` on it
  have h4 : #({0, 1, 2, 3} : Finset (Fin 4)) = 4 := by decide
  have huniv : ({0, 1, 2, 3} : Finset (Fin 4)) = univ := by decide
  have hq₀ : (quartetTree (0 : Fin 4) 1 2 3 h4).taxa = univ := by rw [quartetTree_taxa, huniv]
  have hpow : (univ : Finset (Fin 4)).powersetCard 4 = {univ} := by
    have := powersetCard_self (univ : Finset (Fin 4))
    rwa [card_univ, Fintype.card_fin] at this
  have hdisp : Displays (unroot G) (quartetTree 0 1 2 3 h4) := by
    refine ⟨{0, 1}, mem_unroot.2 (Or.inl ⟨by rw [hG]; decide, by decide⟩), ?_⟩
    rw [hq₀, inter_univ, quartetTree_val]
    exact mem_insert_self _ _
  -- the extended tree and the gene tree both resolve the four individuals as `01|23`
  have hext : topologyOn (extend m₀ T) univ = {quartetTree 0 1 2 3 h4} := by
    rw [← huniv]
    exact topologyOn_extend_of_three m₀ h4 (by rw [hm₀]; decide) (by rw [hm₀]; decide)
      (by rw [hm₀]; decide) (hTu hT)
  have hgene : topologyOn (unroot G) univ = {quartetTree 0 1 2 3 h4} := by
    ext q
    rw [topologyOn, mem_filter, mem_treesOn, mem_singleton]
    constructor
    · rintro ⟨hq, hdq⟩
      exact ht.displays_unique (subset_univ _) hdq hdisp (hq.trans hq₀.symm)
    · rintro rfl
      exact ⟨hq₀, hdisp⟩
  have hscore : quartetScore m₀ (fun _ : Fin 1 => univ) (fun _ => unroot G) T = 1 := by
    rw [quartetScore, Fin.sum_univ_one, hpow, filter_singleton, ite_eq_left (hext.trans hgene.symm),
      card_singleton]
  have htriv : trivialScore m₀ (fun _ : Fin 1 => univ) (fun _ => unroot G) T = 1 := by
    rw [trivialScore, Fin.sum_univ_one, hpow, filter_singleton,
      ite_eq_left ⟨(card_le_univ _).trans (by rw [Fintype.card_fin]), hext.trans hgene.symm⟩,
      card_singleton]
  -- the recursion counts the trivial quartet `01|23` once
  have hthree : threeWeight m₀ (geneWeight (fun _ : Fin 1 => univ) fun _ => unroot G) = 1 := by
    have hpair : ∀ x y : Fin 4, x ≠ y → m₀ x = m₀ y → ({x, y} : Finset (Fin 4)) = {0, 1} := by
      rw [hm₀]
      decide
    rw [threeWeight, sum_eq_single (quartetTree 0 1 2 3 h4)]
    · rw [ite_eq_left ⟨by rw [hq₀, hm₀]; decide, {0, 1},
        by rw [quartetTree_val]; exact mem_insert_self _ _, by rw [hm₀]; decide⟩, geneWeight,
        filter_true_of_mem fun i _ => ⟨subset_univ _, hdisp⟩]
      simp
    · intro q _ hq
      refine ite_eq_right ?_
      rintro ⟨-, B, hB, hB1⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (q.card_of_mem hB)
      have he : m₀ x = m₀ y := by
        by_contra hne
        rw [image_insert, image_singleton, card_pair hne] at hB1
        omega
      rw [hpair x y hxy he] at hB
      have hqt : q.taxa = univ := eq_univ_of_card _ (by rw [q.card_taxa, Fintype.card_fin])
      exact hq (QuartetTree.eq_of_taxa_eq_of_mem (hqt.trans hq₀.symm) hB
        (by rw [quartetTree_val]; exact mem_insert_self _ _))
    · intro h
      exact absurd (mem_univ _) h
  refine ⟨m₀, fun _ => univ, fun _ => unroot G, 𝒞₀, U, T, hsurj, fun _ => ht, h𝒞, hc, hU, hT, hUT,
    hscore, ?_⟩
  rw [dp_value m₀ hsurj _ _ (fun _ => ht) h𝒞 hU hT hUT, hscore, htriv, hthree]
  norm_num

end AstralMulti
