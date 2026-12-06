module

public import AstralMulti.Recursion

/-!
# The evaluation metric

Rabiee, Sayyari, Mirarab 2019, Section 3.4. "we measure the False Negative (FN) rate, defined as the
proportion of bipartitions in the true tree that are missing from the estimated tree. Note that since
our trees are fully resolved, the FN rate is equal to the Normalized Robinson-Foulds (NRF)
distance." For ASTRAL-ind, the reference is the extended species tree, and the FN rate is split
between "branches that are terminal in the species tree but are internal in the extended species
tree (we call these semi-terminal branches …) and … internal branches". "The FN rate for the
semi-terminal branches gives the percentage of species that have not been recovered as monophyletic
in ASTRAL-ind; the FN for semi-terminal branches is zero by construction for ASTRAL-multi."

## Conventions

* The bipartitions of a tree are its internal edges, given by their sides (`internalSides`, both
  sides with at least two taxa); each counts twice, as its two sides, in both numerator and
  denominator, which changes no rate.
* The normalized Robinson-Foulds distance is the number of bipartitions of either tree missing from
  the other, divided by the total number of bipartitions of the two trees.
* A species `s` is monophyletic in a tree on the individuals when `m⁻¹(s)` is a side of it.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The false negative rate of the estimated tree `T'` with respect to the true tree `T`. -/
def fnRate (T T' : Finset (Finset X)) : ℝ :=
  (#(internalSides T \ internalSides T') : ℝ) / #(internalSides T)

/-- The normalized Robinson-Foulds distance. -/
def nrfDistance (T T' : Finset (Finset X)) : ℝ :=
  ((#(internalSides T \ internalSides T') + #(internalSides T' \ internalSides T) : ℕ) : ℝ) /
    (#(internalSides T) + #(internalSides T') : ℕ)

/-- **For fully resolved trees the FN rate is the NRF distance** (`sec3.4:fn-nrf`, Section 3.4). -/
theorem fnRate_eq_nrfDistance {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : fnRate T T' = nrfDistance T T' := by
  sorry

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The species with at least two individuals: those whose branch is semi-terminal in the extended
species tree. -/
def multiSpecies (m : R → S) : Finset S := univ.filter fun s => 2 ≤ #(lift m {s})

/-- The sides of the semi-terminal branches of the extended species tree. -/
def semiTerminalSides (m : R → S) : Finset (Finset R) := (multiSpecies m).image fun s => lift m {s}

variable (m : R → S)

/-- **The FN rate of the semi-terminal branches is the share of species not recovered as
monophyletic** (`sec3.4:semi-terminal`, Section 3.4): the proportion of the semi-terminal sides
missing from a tree `U` on the individuals is the proportion of the species with at least two
individuals that are not monophyletic in `U`. -/
theorem semiTerminal_fn (U : Finset (Finset R)) :
    (#((semiTerminalSides m).filter fun A => A ∉ U) : ℝ) / #(semiTerminalSides m) =
      (#((multiSpecies m).filter fun s => lift m {s} ∉ U) : ℝ) / #(multiSpecies m) := by
  sorry

/-- **The semi-terminal branches are in every output of ASTRAL-multi** (`sec3.4:semi-terminal`,
Section 3.4: "the FN for semi-terminal branches is zero by construction for ASTRAL-multi"). -/
theorem semiTerminalSides_subset_of_isMultiOutput (hm : Function.Surjective m)
    {w : QuartetTree R → ℝ} {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A)
    {U : Finset (Finset R)} (hU : IsMultiOutput w m 𝒞 U) (hS : 2 ≤ Fintype.card S) :
    semiTerminalSides m ⊆ U := by
  sorry

end AstralMulti
