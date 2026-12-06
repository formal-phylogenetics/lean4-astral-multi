module

public import AstralMulti.Consistency
public import Allman2011.Introduction.Equation1

/-!
# Compared theorems: the definitions on known cases

Two facts that tie the definitions to known values, for the Challenge:

* with two species `a, b`, the pendant edge of `a` of length `t`, and two individuals of `a`, the
  gene tree `((a₁, a₂), b)` has probability `1 - (2/3) e^{-t}`: the two lineages of `a` coalesce on
  the pendant edge with probability `1 - e^{-t}`, and otherwise first with probability `1/3` among
  three lineages above the root. Through the extended species tree (`isMultiSample_iff`'s
  `External.Allman2011.rootedDist_extend`), it is Equation (1) of Allman, Degnan, Rhodes 2011 for
  the extended tree `((a₁, a₂):t, b)`.
* if every gene tree is the extended tree of a binary species tree, ASTRAL-multi returns that
  extended tree.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics Real
open scoped Classical

/-- The gene tree `((a₁, a₂), b)` with two individuals of `a` has probability `1 - (2/3) e^{-t}`, `t`
the length of the pendant edge of `a`. -/
theorem rootedDist_two_individuals (σ : SpeciesTree (Fin 2)) :
    σ.rootedDist ![0, 0, 1] {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0}) := by
  sorry

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- If every gene tree, at least one, is the extended tree of a binary species tree `T` on all the
individuals, ASTRAL-multi returns that extended tree, for every search space respecting the species
and holding the lifted bipartitions of `T`. -/
theorem returns_of_forall_eq_extend {m : R → S} (hm : Function.Surjective m) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) (hT𝒞 : T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U →
        U = extend m T := by
  sorry

end AstralMulti
