module

public import AstralMulti.QuartetScore
public import AstralMulti.External.SayyariMirarab2016.BranchLength

/-!
# Branch lengths of the terminal branches

Rabiee, Sayyari, Mirarab 2019, Section 2.5. "One benefit of having multi-individual datasets is
that the branch length for terminal branches can also be computed because terminal branches are
internal branches in the extended species tree." ASTRAL estimates "the ML branch length as
`-ln (3/2)(1 - ∑ qᵢ / k)`; here, `qᵢ` is the fraction of quartets defined 'around' the branch of
interest that agree with the species tree topology in gene tree `tᵢ`". "For the terminal branch `B`
corresponding to the species `s` in the unrooted extended species tree, let `X` and `Y` be the two
sides of the opposite sides of the branch `B` (see Fig. 1). There are `(d choose 2)(|X| choose 1)
(|Y| choose 1)` quartets such that the length of the quartet tree correspond exactly to the length of
`B`." Then: "For each individual `i`, we create a quadripartition of leaves:
`{i} | m⁻¹(s) - {i} | X | Y`. … This will require only `d` calculations per terminal branch; at the
end, we have counted each quartet exactly `d` times, so we divide the sum by `d`."

Each quartet around `B` lies in exactly two of the `d` quadripartitions, those of its two
individuals of `s`, not in `d` of them (`card_filter_mem_quadQuartets`, `not_forall_card_eq_d`).
Dividing by `d` the sum of the `d` proportions of agreeing quartets (each over the `(d - 1)|X||Y|`
quartets of its quadripartition) does give the proportion over the quartets around `B`
(`average_quadQuartets`).

## Conventions

* `D = m⁻¹(s)` is the set of the `d` individuals of `s`; the node of the species tree adjacent to the
  leaf `s` has the vertex partition `{{s}, A, B}`, and `X = m⁻¹(A)`, `Y = m⁻¹(B)`.
* A quartet around the semi-terminal branch has two individuals of `D`, one of `X` and one of `Y`.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics Real
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The sets of four individuals around the semi-terminal branch of `D` with opposite sides `X` and
`Y`: two individuals of `D`, one of `X`, one of `Y`. -/
def aroundQuartets (D X Y : Finset R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q => #(Q ∩ D) = 2 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

/-- The sets of four individuals around the quadripartition `{i} | D - {i} | X | Y`: `i`, one other
individual of `D`, one of `X`, one of `Y`. -/
def quadQuartets (D X Y : Finset R) (i : R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q =>
    i ∈ Q ∧ #(Q ∩ D.erase i) = 1 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

variable (m : R → S)

/-- **Terminal branches are internal branches of the extended tree** (`sec2.5:terminal-internal`,
Section 2.5). For a species `s` with at least two individuals, and at least two other individuals,
the semi-terminal side `m⁻¹(s)` is the side of an internal edge of the extended species tree. -/
theorem lift_singleton_mem_internalSides {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    (hS : 2 ≤ Fintype.card S) {s : S} (h2 : 2 ≤ #(lift m {s})) (h2' : 2 ≤ #(lift m {s})ᶜ) :
    lift m {s} ∈ internalSides (extend m T) := by
  sorry

/-- **The number of quartets around a semi-terminal branch** (`sec2.5:count`, Section 2.5: "There are
`(d choose 2)(|X| choose 1)(|Y| choose 1)` quartets"). -/
theorem card_aroundQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) : #(aroundQuartets D X Y) = (#D).choose 2 * (#X).choose 1 * (#Y).choose 1 := by
  sorry

/-- **The quartet tree of a quartet around a semi-terminal branch has that branch as its internal
path** (`sec2.5:count`, Section 2.5: "the length of the quartet tree correspond exactly to the length
of `B` (e.g., `{1, 2, 5, 9}` in Fig. 1)"). Let the node of the species tree adjacent to the leaf `s`
split the species into `{s}`, `A`, `B`. For a set `Q` of two individuals of `s`, one of `A` and one of
`B`, the extended tree has the side `m⁻¹(s)`, which splits `Q` into its two individuals of `s` and
the other two, and every side of the extended tree that splits `Q` that way is `m⁻¹(s)` or its
complement. -/
theorem around_semiTerminal {T : Finset (Finset S)} (hT : IsUnrootedTree T) {s : S}
    {A B : Finset S} (hP : IsVertexPartition T {{s}, A, B}) {Q : Finset R}
    (hQ : Q ∈ aroundQuartets (lift m {s}) (lift m A) (lift m B)) :
    lift m {s} ∈ extend m T ∧
      ∀ C ∈ extend m T, (C ∩ Q = Q ∩ lift m {s} ∨ C ∩ Q = Q \ lift m {s}) →
        C = lift m {s} ∨ C = (lift m {s})ᶜ := by
  sorry

/-- The quartets of the quadripartition of `i ∈ D` are quartets around the branch of `D`. -/
theorem quadQuartets_subset {D X Y : Finset R} {i : R} (hi : i ∈ D) :
    quadQuartets D X Y i ⊆ aroundQuartets D X Y := by
  sorry

/-- The quadripartition of `i ∈ D` has `(d - 1)|X||Y|` quartets. -/
theorem card_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) {i : R} (hi : i ∈ D) :
    #(quadQuartets D X Y i) = (#D - 1) * #X * #Y := by
  sorry

/-- **Each quartet around the branch lies in exactly two quadripartitions** (`sec2.5:d-times`, Section
2.5, where the paper says `d`): those of its two individuals of `D`. -/
theorem card_filter_mem_quadQuartets {D X Y : Finset R} {Q : Finset R}
    (hQ : Q ∈ aroundQuartets D X Y) : #(D.filter fun i => Q ∈ quadQuartets D X Y i) = 2 := by
  sorry

/-- **"Counted each quartet exactly `d` times" fails for `d ≥ 3`** (`sec2.5:d-times`, Section 2.5).
With at least three individuals in `D` and nonempty `X`, `Y`, some quartet around the branch lies
in fewer than `d` of the quadripartitions. -/
theorem not_forall_card_eq_d {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 3 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ¬ ∀ Q ∈ aroundQuartets D X Y, #(D.filter fun i => Q ∈ quadQuartets D X Y i) = #D := by
  sorry

/-- **The sum over the quadripartitions counts each quartet twice** (`sec2.5:d-times`, Section 2.5):
for any property of quartets (agreeing with the species tree in a gene tree), the numbers of
quartets with the property in the `d` quadripartitions add up to twice their number around the
branch. -/
theorem sum_card_filter_quadQuartets {D X Y : Finset R} (p : Finset R → Prop) [DecidablePred p] :
    ∑ i ∈ D, #((quadQuartets D X Y i).filter p) = 2 * #((aroundQuartets D X Y).filter p) := by
  sorry

/-- **Dividing by `d` the sum of the proportions** (`sec2.5:d-times`, Section 2.5: "we divide the sum
by `d`"). The average over the `d` quadripartitions of the proportion of their quartets with a
property is the proportion of the quartets around the branch with it. -/
theorem average_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 2 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty)
    (p : Finset R → Prop) [DecidablePred p] :
    (∑ i ∈ D, (#((quadQuartets D X Y i).filter p) : ℝ) / #(quadQuartets D X Y i)) / #D =
      (#((aroundQuartets D X Y).filter p) : ℝ) / #(aroundQuartets D X Y) := by
  sorry

/-- **The maximum-likelihood branch length** (`sec2.5:ml`, Section 2.5, citing Sayyari and Mirarab
2016): when the average `z = ∑ qᵢ / k` of the fractions of agreeing quartets is at least `1/3` (and
less than `1`), the maximum-likelihood length is `-ln (3/2)(1 - z)`. -/
theorem mlLength_eq {k : ℕ} (q : Fin k → ℝ) (h13 : 1 / 3 ≤ (∑ i, q i) / k)
    (h1 : (∑ i, q i) / k < 1) :
    External.SayyariMirarab2016.mlLength ((∑ i, q i) / k) = -log (3 / 2 * (1 - (∑ i, q i) / k)) ∧
      ∀ d, 0 ≤ d → External.SayyariMirarab2016.logLik ((∑ i, q i) / k) d ≤
        External.SayyariMirarab2016.logLik ((∑ i, q i) / k)
          (-log (3 / 2 * (1 - (∑ i, q i) / k))) := by
  sorry

/-- **The formula needs `z ≥ 1/3`** (`sec2.5:ml`, Section 2.5): below `1/3` the formula
`-ln (3/2)(1 - z)` is a negative length, and the maximum-likelihood length is `0` (Sayyari and
Mirarab 2016). -/
theorem neg_log_lt_zero_of_lt {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1 / 3) :
    -log (3 / 2 * (1 - z)) < 0 ∧ External.SayyariMirarab2016.mlLength z = 0 := by
  sorry

end AstralMulti
