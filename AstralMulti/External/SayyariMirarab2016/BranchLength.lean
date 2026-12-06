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

The proof of `mlLength_spec` is a Gibbs-type comparison through `log t ≤ t - 1`, strict for
`t ≠ 1`, with `u = e^{-d} ∈ (0, 1]`: the log-likelihood is `z log(1 - 2u/3) + (1 - z) log(u/3)`.
When `z ≥ 1/3`, the maximizer is `d* = -log u*` with `u* = (3/2)(1 - z)`, for which
`1 - 2u*/3 = z`, and `logLik z d - logLik z d* ≤ z((1 - 2u/3)/z - 1) + (1 - z)(u/u* - 1) = 0`. When
`z < 1/3`, the maximizer is `d* = 0`, `u* = 1`, and `logLik z d - logLik z 0 ≤ (1 - u)(3z - 1) ≤ 0`.
In both cases the bound `(1 - z) log(u/u*) ≤ (1 - z)(u/u* - 1)` is strict unless `u = u*`, so `d*`
is the unique maximizer.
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

/-- The log-likelihood in terms of `u = e^{-d}`. -/
private lemma sm_logLik_eq (z d : ℝ) :
    logLik z d = z * log (1 - 2 / 3 * exp (-d)) + (1 - z) * log (exp (-d) / 3) := by
  unfold logLik matchProb
  rw [show (1 - (1 - 2 / 3 * exp (-d))) / 2 = exp (-d) / 3 by ring]

/-- The comparison `log t ≤ t - 1`, strict in the second term: for positive `p, q, p', q'` with
`q ≠ q'`, `z log p + (1 - z) log q` is below `z log p' + (1 - z) log q'` plus
`z (p/p' - 1) + (1 - z)(q/q' - 1)`. -/
private lemma sm_compare {z p q p' q' : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (hq : 0 < q)
    (hp' : 0 < p') (hq' : 0 < q') (hqq : q ≠ q') :
    z * log p + (1 - z) * log q <
      z * log p' + (1 - z) * log q' + (z * (p / p' - 1) + (1 - z) * (q / q' - 1)) := by
  have h1 : log (p / p') ≤ p / p' - 1 := log_le_sub_one_of_pos (div_pos hp hp')
  have h2 : log (q / q') < q / q' - 1 :=
    log_lt_sub_one_of_pos (div_pos hq hq') (by rwa [Ne, div_eq_one_iff_eq hq'.ne'])
  rw [log_div hp.ne' hp'.ne'] at h1
  rw [log_div hq.ne' hq'.ne'] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 hz0
  have h2' := mul_lt_mul_of_pos_left h2 (sub_pos.2 hz1)
  linarith

/-- **The maximum-likelihood length** (`sayyari2016:thm:ml`, Sayyari, Mirarab 2016, Section
"Calculation of branch length"). For a frequency `0 ≤ z < 1` of the matching topology, `mlLength z`
is a nonnegative length, and it is the unique maximizer of the likelihood over the nonnegative
lengths. -/
theorem mlLength_spec {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ mlLength z ∧ ∀ d, 0 ≤ d →
      logLik z d ≤ logLik z (mlLength z) ∧ (logLik z d = logLik z (mlLength z) → d = mlLength z) := by
  -- the nonnegativity, and the strict comparison with every other nonnegative length
  suffices h : 0 ≤ mlLength z ∧
      ∀ d, 0 ≤ d → d ≠ mlLength z → logLik z d < logLik z (mlLength z) by
    refine ⟨h.1, fun d hd => ⟨?_, fun heq => ?_⟩⟩
    · rcases eq_or_ne d (mlLength z) with hdm | hdm
      · rw [hdm]
      · exact (h.2 d hd hdm).le
    · by_contra hdm
      exact (h.2 d hd hdm).ne heq
  have hz1' : 0 < 1 - z := sub_pos.2 hz1
  unfold mlLength
  split_ifs with h3
  · -- `z ≥ 1/3`: the maximizer is `u* = (3/2)(1 - z)`
    set u' := 3 / 2 * (1 - z) with hu'
    have hu'0 : 0 < u' := by positivity
    have hu'1 : u' ≤ 1 := by rw [hu']; linarith
    have hz : 0 < z := by linarith
    refine ⟨neg_nonneg.2 (log_nonpos hu'0.le hu'1), fun d hd hdm => ?_⟩
    have hexp : exp (-(-log u')) = u' := by rw [neg_neg, exp_log hu'0]
    rw [sm_logLik_eq z (-log u'), hexp, sm_logLik_eq,
      show 1 - 2 / 3 * u' = z by rw [hu']; ring]
    have hu0 : 0 < exp (-d) := exp_pos _
    have hu1 : exp (-d) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hd)
    have hne : exp (-d) / 3 ≠ u' / 3 := by
      intro h
      apply hdm
      have h' : exp (-d) = exp (-(-log u')) := by rw [hexp]; linarith
      linarith [exp_injective h']
    have hlt := sm_compare hz0 hz1 (p := 1 - 2 / 3 * exp (-d)) (p' := z) (by linarith)
      (by positivity) hz (by positivity) hne
    have hzero : z * ((1 - 2 / 3 * exp (-d)) / z - 1) + (1 - z) * (exp (-d) / 3 / (u' / 3) - 1) =
        0 := by
      rw [hu']
      field_simp
      ring
    linarith
  · -- `z < 1/3`: the maximizer is the length `0`, `u* = 1`
    refine ⟨le_rfl, fun d hd hdm => ?_⟩
    have hd0 : 0 < d := lt_of_le_of_ne hd (Ne.symm hdm)
    rw [sm_logLik_eq z 0, neg_zero, exp_zero, sm_logLik_eq,
      show (1 : ℝ) - 2 / 3 * 1 = 1 / 3 by norm_num]
    have hu0 : 0 < exp (-d) := exp_pos _
    have hu1 : exp (-d) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hd0)
    have hne : exp (-d) / 3 ≠ 1 / 3 := by
      intro h
      linarith
    have hlt := sm_compare hz0 hz1 (p := 1 - 2 / 3 * exp (-d)) (p' := 1 / 3) (by linarith)
      (by positivity) (by norm_num) (by norm_num) hne
    have hneg :
        z * ((1 - 2 / 3 * exp (-d)) / (1 / 3) - 1) + (1 - z) * (exp (-d) / 3 / (1 / 3) - 1) =
          (1 - exp (-d)) * (3 * z - 1) := by
      field_simp
      ring
    have hprod : (1 - exp (-d)) * (3 * z - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

end External.SayyariMirarab2016
