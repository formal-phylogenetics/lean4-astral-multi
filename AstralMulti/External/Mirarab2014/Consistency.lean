module

public import Astral.Approach.Theorem2

/-!
# Mirarab et al. 2014: the steps of the proof of Theorem 2

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548, Theorem 2 and its
proof. Rabiee et al. 2019 (Section 2.2): "the same argument used to prove ASTRAL statistically
consistent for the single individual datasets (Mirarab et al., 2014) can be used here". The steps of
that argument used here, for independent gene trees with one lineage per leaf of a species tree,
are proved in lean4-astral:

* the frequencies of the gene trees converge almost surely (`Astral.ae_tendsto_freq`), and an event
  that holds almost surely for all large `k` has probability tending to `1`
  (`Astral.tendsto_measure_of_ae_eventually`);
* the probability that a gene tree displays a quartet tree on four taxa is that of the species tree
  restricted to those taxa (`Astral.sum_displays_eq_restrict`, by Lemma 5 of Allman et al. 2011).
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The strong law of large numbers for gene trees** (`astral:thm2`, Mirarab et al. 2014, proof of
Theorem 2: quartet topologies "appear with greater frequency"). -/
theorem ae_tendsto_freq {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)} (hG : Astral.IsMSCSample σ P G)
    (Φ : Finset (Finset X) → Prop) [DecidablePred Φ] :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (#((range k).filter fun i => Φ (G i ω)) : ℝ) / k) atTop
      (𝓝 (∑ g, if Φ g then σ.rootedDist id g else 0)) :=
  Astral.ae_tendsto_freq hG Φ

/-- An event that holds almost surely for all large `k` has probability tending to `1`. -/
theorem tendsto_measure_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ E k) :
    Tendsto (fun k => P (E k)) atTop (𝓝 1) :=
  Astral.tendsto_measure_of_ae_eventually h

/-- **Quartets, through the species tree restricted to four taxa** (`astral:thm2`, Mirarab et al.
2014, proof of Theorem 2, by Lemma 5 of Allman et al. 2011). -/
theorem sum_displays_eq_restrict (σ : SpeciesTree X) {S : Finset X} (hS : #S = 4)
    (hSne : S.Nonempty) {x : QuartetTree X} (hx : x.taxa = S) {P : Finset X} (hP : P ∈ x.val) :
    (∑ T, if Displays T x then σ.unrootedDist id T else 0) =
      ∑ T', if Displays T' (Astral.toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) then
        (σ.restrict S hSne).unrootedDist id T' else 0 :=
  Astral.sum_displays_eq_restrict σ hS hSne hx hP

end External.Mirarab2014
