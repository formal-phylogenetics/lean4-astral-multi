module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sayyari, Mirarab 2016: the maximum-likelihood length of a branch

E. Sayyari, S. Mirarab, *Fast coalescent-based computation of local branch support from quartet
frequencies*, Mol. Biol. Evol. 33 (2016) 1654-1668, Section "Calculation of branch length": for a
quartet around a branch of length `d` (coalescent units), the gene trees display the species tree's
quartet topology with probability `θ = 1 - (2/3) e^{-d}` and each of the two others with probability
`(1 - θ)/2 = (1/3) e^{-d}`; "the ML estimate for its length is `-ln (3/2)(1 - Z₁/n)` … when
`Z₁ ≥ n/3` …; otherwise, ML = 0", where `Z₁` of the `n` genes display the species tree's topology.

Here `z = Z₁/n` is the frequency of the matching topology, and the log-likelihood of `d` per gene
is `z log θ(d) + (1 - z) log((1 - θ(d))/2)` (the counts of the two alternatives enter only through
their sum). Rabiee et al. 2019 (Section 2.5) use the estimate `-ln (3/2)(1 - ∑ qᵢ/k)` with
`z = ∑ qᵢ/k`.
-/

@[expose] public noncomputable section

namespace External.SayyariMirarab2016

open Real

/-- The probability `θ(d) = 1 - (2/3) e^{-d}` that a gene tree displays the species tree's topology
on a quartet around a branch of length `d`. -/
def matchProb (d : ℝ) : ℝ := 1 - 2 / 3 * exp (-d)

/-- The log-likelihood per gene of the length `d`, when a fraction `z` of the genes display the
species tree's topology. -/
def logLik (z d : ℝ) : ℝ := z * log (matchProb d) + (1 - z) * log ((1 - matchProb d) / 2)

/-- The maximum-likelihood length: `-ln (3/2)(1 - z)` when `z ≥ 1/3`, and `0` otherwise. -/
def mlLength (z : ℝ) : ℝ := if 1 / 3 ≤ z then -log (3 / 2 * (1 - z)) else 0

/-- **The maximum-likelihood length** (`sayyari2016:thm:ml`, Sayyari, Mirarab 2016, Section
"Calculation of branch length"). For a frequency `0 ≤ z < 1` of the matching topology, `mlLength z`
is a nonnegative length, and it is the unique maximizer of the likelihood over the nonnegative
lengths. -/
theorem mlLength_spec {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ mlLength z ∧ ∀ d, 0 ≤ d →
      logLik z d ≤ logLik z (mlLength z) ∧ (logLik z d = logLik z (mlLength z) → d = mlLength z) := by
  sorry

end External.SayyariMirarab2016
