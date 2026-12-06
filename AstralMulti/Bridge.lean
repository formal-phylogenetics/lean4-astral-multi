module

public import AstralMulti.Defs
public import AstralMulti.Consistency
public import AstralMulti.BranchLength
public import AstralMulti.SearchSpace
public import AstralMulti.Evaluation
public import AstralMulti.Introduction
public import AstralMulti.Examples
public import AstralMulti.DefaultMode

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `AstralMulti.Defs`, in the namespace
`AstralMultiChallenge`, which import only Mathlib. The library states the paper's results with the
definitions of `Phylogenetics` and of its own modules, which have the same text. This module proves
that the two agree, so that the Solution can apply the library's theorems to the Challenge's
statements.

The bridge of the multispecies coalescent (`forestDist_eq`, `SpeciesTree.toRoot` and its lemmas)
is adapted from `Astral/Bridge.lean` of lean4-astral (commit `c111153`, Apache-2.0), itself adapted
from lean4-allman2011.
-/

@[expose] public noncomputable section

namespace AstralMultiChallenge

open Finset MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The multispecies coalescent -/

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (G : Finset (Finset L)) : unroot G = Phylogenetics.unroot G := rfl

/-- The multispecies coalescent of the Challenge is that of `Phylogenetics`. -/
theorem forestDist_eq (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X) (A : Finset X)
    (G : Finset (Finset L)) : forestDist H len s A G = Phylogenetics.forestDist H len s A G := by
  induction h : #A using Nat.strong_induction_on generalizing A G with
  | _ n ih =>
    rw [forestDist, Phylogenetics.forestDist]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    refine prod_congr rfl fun B _ => ih #B.1 ?_ B.1 (f B) rfl
    exact h ▸ card_lt_card (mem_filter.1 B.2).2.1

namespace SpeciesTree

/-- The species tree of `Phylogenetics` with the same clusters and lengths. -/
def toRoot (σ : SpeciesTree X) : Phylogenetics.SpeciesTree X where
  clusters := σ.clusters
  univ_mem := σ.univ_mem
  singleton_mem := σ.singleton_mem
  nonempty_of_mem := σ.nonempty_of_mem
  laminar := σ.laminar
  length := σ.length
  length_pos := σ.length_pos

@[simp] theorem toRoot_clusters (σ : SpeciesTree X) : σ.toRoot.clusters = σ.clusters := rfl

@[simp] theorem toRoot_length (σ : SpeciesTree X) : σ.toRoot.length = σ.length := rfl

theorem isBinary_toRoot (σ : SpeciesTree X) : σ.toRoot.IsBinary ↔ σ.IsBinary := Iff.rfl

theorem rootedDist_toRoot (σ : SpeciesTree X) (s : L → X) :
    σ.toRoot.rootedDist s = σ.rootedDist s :=
  funext fun G => (forestDist_eq σ.clusters σ.length s univ G).symm

end SpeciesTree

/-! ### Trees and quartet trees -/

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem isUnrootedTree_iff (T : Finset (Finset X)) :
    IsUnrootedTree T ↔ Phylogenetics.IsUnrootedTree T := Iff.rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

omit [Fintype X] in
theorem quartetTree_eq : QuartetTree X = Phylogenetics.QuartetTree X := rfl

omit [Fintype X] in
theorem displays_iff (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

theorem topologyOn_eq (t : Finset (Finset X)) (Q : Finset X) :
    topologyOn t Q = AstralMulti.topologyOn t Q := rfl

theorem isBinaryHierarchy_iff (H : Finset (Finset X)) :
    IsBinaryHierarchy H ↔ Phylogenetics.IsBinaryHierarchy H := Iff.rfl

theorem isAnchorOf_iff (H : Finset (Finset X)) (U : Finset X) (s : QuartetTree X) :
    IsAnchorOf H U s ↔ Phylogenetics.IsAnchorOf H U s := Iff.rfl

theorem tripartitionWeight_eq (w : QuartetTree X → ℝ) (A B C : Finset X) :
    tripartitionWeight w A B C = Phylogenetics.tripartitionWeight w A B C := by
  unfold tripartitionWeight Phylogenetics.tripartitionWeight
  congr 1

omit [Fintype X] in
theorem astralSplits_eq (𝒞 : Finset (Finset X)) (C : Finset X) :
    astralSplits 𝒞 C = Phylogenetics.astralSplits 𝒞 C := rfl

theorem internalSides_eq (T : Finset (Finset X)) :
    internalSides T = Phylogenetics.internalSides T := rfl

theorem fnRate_eq (T T' : Finset (Finset X)) : fnRate T T' = AstralMulti.fnRate T T' := rfl

theorem nrfDistance_eq (T T' : Finset (Finset X)) :
    nrfDistance T T' = AstralMulti.nrfDistance T T' := rfl

/-! ### Individuals and species -/

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

omit [Fintype S] [DecidableEq R] in
theorem lift_eq (m : R → S) (A : Finset S) : lift m A = AstralMulti.lift m A := rfl

omit [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem isSpeciesClosed_iff (m : R → S) (A : Finset R) :
    IsSpeciesClosed m A ↔ AstralMulti.IsSpeciesClosed m A := Iff.rfl

omit [Fintype S] in
theorem extend_eq (m : R → S) (T : Finset (Finset S)) : extend m T = AstralMulti.extend m T := rfl

omit [Fintype S] [Fintype R] [DecidableEq R] in
theorem collapse_eq (m : R → S) (U : Finset (Finset R)) :
    collapse m U = AstralMulti.collapse m U := rfl

omit [Fintype R] in
theorem isTreeOn_iff (L : Finset R) (t : Finset (Finset R)) :
    IsTreeOn L t ↔ AstralMulti.IsTreeOn L t := Iff.rfl

omit [Fintype S] in
theorem quartetScore_eq (m : R → S) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (T : Finset (Finset S)) :
    quartetScore m L 𝒯 T = AstralMulti.quartetScore m L 𝒯 T := rfl

omit [Fintype S] in
theorem trivialScore_eq (m : R → S) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (T : Finset (Finset S)) :
    trivialScore m L 𝒯 T = AstralMulti.trivialScore m L 𝒯 T := rfl

omit [Fintype R] in
theorem geneWeight_eq {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R)) :
    geneWeight L 𝒯 = AstralMulti.geneWeight L 𝒯 := rfl

theorem isTrivial_iff' (m : R → S) (Q : Finset R) : IsTrivial m Q ↔ AstralMulti.IsTrivial m Q :=
  Iff.rfl

theorem isImportant_iff' (m : R → S) (Q : Finset R) :
    IsImportant m Q ↔ AstralMulti.IsImportant m Q := Iff.rfl

omit [Fintype S] in
/-- The recursion of the Challenge is that of the library. -/
theorem multiValue_eq (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) (C : Finset R) :
    multiValue w m 𝒞 C = AstralMulti.multiValue w m 𝒞 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : #(C.image m) = 1
    · rw [multiValue, ite_eq_left h1, AstralMulti.multiValue_of_card_image_eq_one w m 𝒞 h1]
    · rw [multiValue, ite_eq_right h1, AstralMulti.multiValue_of_card_image_ne_one w m 𝒞 h1,
        ← Finset.sup_attach (Phylogenetics.astralSplits 𝒞 C) (fun A =>
          AstralMulti.multiValue w m 𝒞 A + AstralMulti.multiValue w m 𝒞 (C \ A) +
            ((Phylogenetics.tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ))]
      refine Finset.sup_congr rfl fun A _ => ?_
      have hA' := (mem_filter.1 A.2)
      rw [ih #A.1 (h ▸ card_lt_card hA'.2.2.1) A.1 rfl,
        ih #(C \ A.1) (h ▸ card_lt_card (sdiff_ssubset hA'.2.2.1.subset hA'.2.1)) _ rfl,
        tripartitionWeight_eq]

omit [Fintype S] in
theorem multiOptimalSplits_eq (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (C : Finset R) : multiOptimalSplits w m 𝒞 C = AstralMulti.multiOptimalSplits w m 𝒞 C := by
  unfold multiOptimalSplits AstralMulti.multiOptimalSplits
  refine filter_congr fun A _ => ?_
  rw [multiValue_eq, multiValue_eq, multiValue_eq, tripartitionWeight_eq]

omit [Fintype S] in
/-- Backtracking in the Challenge is backtracking in the library. -/
theorem isMultiTraceback_iff (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (C : Finset R) (H : Finset (Finset R)) :
    IsMultiTraceback w m 𝒞 C H ↔ AstralMulti.IsMultiTraceback w m 𝒞 C H := by
  constructor
  · intro h
    induction h with
    | leaf h => exact .leaf h
    | node hA _ _ ih₁ ih₂ => exact .node (multiOptimalSplits_eq w m 𝒞 _ ▸ hA) ih₁ ih₂
  · intro h
    induction h with
    | leaf h => exact .leaf h
    | node hA _ _ ih₁ ih₂ => exact .node ((multiOptimalSplits_eq w m 𝒞 _).symm ▸ hA) ih₁ ih₂

omit [Fintype S] in
theorem isMultiOutput_iff (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (U : Finset (Finset R)) : IsMultiOutput w m 𝒞 U ↔ AstralMulti.IsMultiOutput w m 𝒞 U := by
  unfold IsMultiOutput AstralMulti.IsMultiOutput
  exact exists_congr fun H => and_congr_left fun _ => isMultiTraceback_iff _ _ _ _ _

omit [Fintype S] in
theorem dpAnchors_eq (m : R → S) (H : Finset (Finset S)) (q : QuartetTree R) :
    dpAnchors m H q = AstralMulti.dpAnchors m H q := rfl

omit [Fintype S] in
theorem threeWeight_eq (m : R → S) (w : QuartetTree R → ℝ) :
    threeWeight m w = AstralMulti.threeWeight m w := rfl

theorem isMultiSample_iff (σ : SpeciesTree S) (m : R → S) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → Ω → Finset (Finset R)) :
    IsMultiSample σ m P G ↔ AstralMulti.IsMultiSample σ.toRoot m P G := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩

theorem geneTrees_eq {Ω : Type*} (G : ℕ → Ω → Finset (Finset R)) (k : ℕ) (ω : Ω) :
    geneTrees G k ω = AstralMulti.geneTrees G k ω := rfl

omit [DecidableEq R] in
theorem allLeaves_eq (k : ℕ) : allLeaves R k = AstralMulti.allLeaves R k := rfl

omit [Fintype S] [DecidableEq S] in
theorem allSpeciesClosed_eq (m : R → S) :
    allSpeciesClosed m = AstralMulti.allSpeciesClosed m := rfl

theorem aroundQuartets_eq (D X Y : Finset R) :
    aroundQuartets D X Y = AstralMulti.aroundQuartets D X Y := rfl

theorem quadQuartets_eq (D X Y : Finset R) (i : R) :
    quadQuartets D X Y i = AstralMulti.quadQuartets D X Y i := rfl

omit [DecidableEq R] in
theorem maxIndividuals_eq (m : R → S) : maxIndividuals m = AstralMulti.maxIndividuals m := rfl

omit [DecidableEq R] in
theorem defaultRounds_eq (m : R → S) : defaultRounds m = AstralMulti.defaultRounds m := rfl

theorem treeScore_eq {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (U : Finset (Finset R)) : treeScore L 𝒯 U = AstralMulti.treeScore L 𝒯 U := rfl

omit [Fintype S] in
theorem isConstrained_iff (m : R → S) (U : Finset (Finset R)) :
    IsConstrained m U ↔ AstralMulti.IsConstrained m U := Iff.rfl

omit [Fintype R] in
theorem subsample_eq (c : S → R) (t : Finset (Finset R)) :
    subsample c t = AstralMulti.subsample c t := rfl

omit [Fintype S] in
theorem extendedSearchSpace_eq (m : R → S) {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) :
    extendedSearchSpace m 𝒮 = AstralMulti.extendedSearchSpace m 𝒮 := rfl

theorem isGreedyConsensus_iff {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) (C : Finset (Finset S)) :
    IsGreedyConsensus 𝒮 C ↔ AstralMulti.IsGreedyConsensus 𝒮 C := Iff.rfl

/-- The log-likelihood of the Challenge is that of Sayyari and Mirarab 2016. -/
theorem logLik_eq (z d : ℝ) : logLik z d = External.SayyariMirarab2016.logLik z d := by
  unfold logLik External.SayyariMirarab2016.logLik External.SayyariMirarab2016.matchProb
  ring_nf

end AstralMultiChallenge
