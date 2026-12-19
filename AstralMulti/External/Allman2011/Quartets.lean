module

public import Astral.Approach.Coalescent

/-!
# Allman, Degnan, Rhodes 2011, Lemma 5, for quartet trees

Lemma 5 of Allman, Degnan, Rhodes 2011 (`External.Allman2011.lemma5`) applied to four taxa: the
probability that a gene tree displays a quartet tree on four taxa `S` is the probability that a
gene tree of the species tree restricted to `S` displays it. The argument is Lemma 5, with the fact
that a family of sides displays a quartet tree on `S` exactly when its restriction to `S` does
(`Astral.displays_restrictSplits_iff`). lean4-astral proves it, in its proof of Theorem 2 of
Mirarab et al. 2014 (`Astral.sum_displays_eq_restrict`).
-/

@[expose] public noncomputable section

namespace External.Allman2011

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Marginalization, for quartet trees** (`allman2011:lem:margin`, Allman, Degnan, Rhodes 2011,
Lemma 5, on four taxa). -/
theorem sum_displays_eq_restrict (σ : SpeciesTree X) {S : Finset X} (hS : #S = 4)
    (hSne : S.Nonempty) {x : QuartetTree X} (hx : x.taxa = S) {P : Finset X} (hP : P ∈ x.val) :
    (∑ T, if Displays T x then σ.unrootedDist id T else 0) =
      ∑ T', if Displays T' (Astral.toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) then
        (σ.restrict S hSne).unrootedDist id T' else 0 :=
  Astral.sum_displays_eq_restrict σ hS hSne hx hP

end External.Allman2011
