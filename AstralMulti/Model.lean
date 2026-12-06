module

public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.MSC.MultiSample

/-!
# Individuals, species and the extended species tree

Rabiee, Sayyari, Mirarab 2019, Section 2.2: "Let `S = {1…n}` be the set of species and let
`R = {1…m}` be the set of individuals. The input is a mapping `m : R → S` from individuals to
species". "For any species tree `T` labeled by `S`, we define an extended species tree `T_ext`,
labeled by `R`. The extended tree is built by adding to each leaf of `T` all individuals
corresponding to that species as a polytomy (Fig. 1); i.e., for leaf `s ∈ S` of `T`, add a child
`r ∈ R` for every `r ∈ m⁻¹(s)`."

## Conventions

* Species form a finite type `S`, individuals a finite type `R`, and `m : R → S` maps each
  individual to its species. The paper's extended tree has, under each leaf `s`, the individuals
  of `m⁻¹(s)`: where a statement needs every species to have an individual, it assumes `m`
  surjective.
* An unrooted tree is the family of the sides of its splits, pendant edges included
  (`Phylogenetics.IsUnrootedTree`). The extended tree `extend m T` has the sides `m⁻¹(A)` for the
  sides `A` of `T`, and the sides `{r}` and `R - {r}` of the pendant edges of the individuals;
  the side `m⁻¹(s)` of the edge above the polytomy of `s` is the paper's semi-terminal branch.
* `collapse m U` removes the terminal branches: it keeps the sides of `U` that contain all or
  none of the individuals of each species (`IsSpeciesClosed`), as sets of species.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- `m⁻¹(A)`: the individuals of the species in `A`. -/
def lift (m : R → S) (A : Finset S) : Finset R := univ.filter fun r => m r ∈ A

/-- A set of individuals that includes all or none of the individuals of each species. -/
def IsSpeciesClosed (m : R → S) (A : Finset R) : Prop :=
  ∀ r r', m r = m r' → r ∈ A → r' ∈ A

/-- **The extended species tree** (`def:ext`, Section 2.2 and Fig. 1). The unrooted tree on the
individuals obtained from the species tree `T` by adding under each leaf `s` the individuals of
`m⁻¹(s)` as a polytomy: its sides are `m⁻¹(A)` for the sides `A` of `T`, and the sides of the pendant
edges of the individuals. -/
def extend (m : R → S) (T : Finset (Finset S)) : Finset (Finset R) :=
  (T.image (lift m) ∪ univ.image (fun r => ({r} : Finset R)) ∪
    univ.image (fun r => ({r} : Finset R)ᶜ)).filter fun A => A.Nonempty ∧ A ≠ univ

/-- `t` is an unrooted tree on the leaf set `L ⊆ R`: its sides are subsets of `L`, and they are the
sides of the splits of an unrooted tree on `L`. The leaf set is then nonempty, since a tree has a
leaf: a gene with no individuals has no gene tree. -/
def IsTreeOn (L : Finset R) (t : Finset (Finset R)) : Prop :=
  (∀ A ∈ t, A ⊆ L) ∧ IsUnrootedTree (t.image fun A => A.subtype (· ∈ L))

/-- Removing the terminal branches (Section 2.3: the extended species tree "can be simply mapped to
an `S`-labeled species tree by removing all terminal branches"): the sides of `U` that are unions of
species, as sets of species. -/
def collapse (m : R → S) (U : Finset (Finset R)) : Finset (Finset S) :=
  (U.filter (IsSpeciesClosed m)).image (Finset.image m)

end AstralMulti
