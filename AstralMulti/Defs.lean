module

public import Mathlib

/-!
# The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/AstralMulti/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2):
rooted species trees with edge lengths, Kingman's coalescent and the multispecies coalescent with
several individuals per species; unrooted trees and quartet trees; the extended species tree, the
quartet score for multiple individuals, trivial and important quartets; the dynamic program of
ASTRAL-multi and its backtracking; the quartets around a semi-terminal branch; the
maximum-likelihood branch length; the evaluation metrics. They are in the namespace
`AstralMultiChallenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library uses the
definitions of `Phylogenetics` and of its own modules, which have the same text, and proves that
the two agree (`AstralMulti.Bridge`).

## Conventions

* Species form a finite type `S`, individuals a finite type `R`, and `m : R → S` maps each
  individual to its species.
* A rooted tree on a finite set is identified with its set of clusters; a *hierarchy* contains all
  the leaves and every singleton, its clusters are nonempty, and any two are nested or disjoint.
* An unrooted tree is identified with the set of sides of its splits, pendant edges included:
  `unroot H` consists of every non-root cluster of `H` and its complement. It is *binary* when it
  has a rooting in which every cluster with two leaves or more has exactly two children.
* A quartet tree `ab|cd` is the pair `{{a, b}, {c, d}}`; a tree displays it when one of its sides
  meets `{a, b, c, d}` in a cherry. The restriction `t|Q` to four taxa is the set of quartet trees on
  `Q` that `t` displays (one if resolved, none if not).
* A gene tree is given by its leaf set `L ⊆ R` and the sides of its splits, subsets of `L`.
* The extended species tree `extend m T` has the sides `m⁻¹(A)` for the sides `A` of `T`, and the
  sides of the pendant edges of the individuals.
* The recursion `multiValue` takes values in `WithBot ℝ`, `⊥` when a cluster has no tree;
  backtracking (`IsMultiTraceback`) chooses among the optimal splits by any rule, and returns the
  individuals of one species as a polytomy.
* In the multispecies coalescent, the forest entering the population above a cluster `A` is the
  union of the forests leaving the populations of its children, with the singletons of the
  individuals sampled at `A`; Kingman's coalescent runs for the length of the edge above `A`, or an
  infinite time above the root.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralMultiChallenge

open Finset MeasureTheory

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The roots of a forest `F`: its maximal clusters. -/
def roots (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A

/-- The generator of Kingman's coalescent on forests. From a forest `F` with `k` roots, each of
the `k.choose 2` pairs of distinct roots `A, B` merges at rate `1`; the merge adds the cluster
`A ∪ B` to `F`. -/
noncomputable def kingmanGenerator : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if G = F then -((#(roots F)).choose 2 : ℝ)
    else if ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F then 1 else 0

/-- The transition probabilities of Kingman's coalescent on forests over a time `t`, in
coalescent units: the matrix exponential `exp (t • Q)` of the generator. -/
noncomputable def kingmanTransition (t : ℝ) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  NormedSpace.exp (t • kingmanGenerator)

/-- The transition probabilities of Kingman's coalescent on forests over an infinite time: the
entrywise limits of `kingmanTransition t` as `t → ∞`. -/
noncomputable def kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G => Filter.limUnder Filter.atTop fun t : ℝ => kingmanTransition t F G

end Kingman

section MultispeciesCoalescent

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H`
strictly contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The forest of singleton clusters `{l}` of the lineages `l` sampled from the taxa in `A` (at an
internal cluster these singletons already belong to the forests of its children). -/
def sampledForest (s : L → X) (A : Finset X) : Finset (Finset L) :=
  (univ.filter fun l => s l ∈ A).image fun l => {l}

/-- The population on the edge above the cluster `A`: Kingman's coalescent runs for the time
`len A`, or, above the root `A = univ`, for an infinite time. -/
noncomputable def populationKernel (len : Finset X → ℝ) (A : Finset X) :
    Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  if A = univ then kingmanAbsorption else kingmanTransition (len A)

/-- The multispecies coalescent on the species tree with clusters `H` and edge lengths `len`,
with lineages sampled according to `s : L → X`: `forestDist H len s A G` is the probability that
the forest of gene lineages leaving the population above the cluster `A` (at its ancient end) is
`G`. The forests leaving the populations of the children of `A` are independent; their union,
together with the singletons of the lineages sampled at `A`, enters the population above `A`. -/
noncomputable def forestDist (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset L),
    (∏ B : childClusters H A, forestDist H len s B (f B)) *
      populationKernel len A (univ.sup f ∪ sampledForest s A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

/-- A rooted species tree on the taxa `X`: a hierarchy of clusters on `X`, with a strictly positive
length, in coalescent units, on the edge above each cluster other than the root `univ`. The
lengths of pendant edges (above singletons) matter when several individuals are sampled from a
species. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The clusters: the sets of taxa below the nodes of the tree. -/
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  /-- The length of the edge above each cluster (its value at `univ` and at non-clusters is
  irrelevant). -/
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- The unrooted tree of a rooted tree (or of a rooted forest) `G`: the sides of the splits
induced by its non-root clusters. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

namespace SpeciesTree

/-- A species tree is binary if every cluster with at least two taxa is the union of two disjoint
clusters (equivalently, every internal node has exactly two children). -/
def IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ #A → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

/-- The distribution of rooted gene trees (topologies, given by their clusters) under the
multispecies coalescent on `σ`, with lineages sampled according to `s : L → X`. -/
noncomputable def rootedDist (σ : SpeciesTree X) (s : L → X) (G : Finset (Finset L)) : ℝ :=
  forestDist σ.clusters σ.length s univ G

end SpeciesTree

end MultispeciesCoalescent

section Trees

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An unrooted tree on `X`, given by the sides of its splits. -/
def IsUnrootedTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T

/-- A rooted binary tree, given by its clusters: a hierarchy in which every cluster with at least
two leaves is the union of two disjoint clusters. -/
def IsBinaryHierarchy (G : Finset (Finset X)) : Prop :=
  IsHierarchy G ∧ ∀ A ∈ G, 2 ≤ #A → ∃ B ∈ G, ∃ C ∈ G, Disjoint B C ∧ B ∪ C = A

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

omit [Fintype X] in
/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The three resolved quartet trees on a set of four taxa. -/
def treesOn (q : Finset X) : Finset (QuartetTree X) := univ.filter fun r => r.taxa = q

/-- The tree (given by the sides of its splits) displays the quartet tree `ab|cd`: some split
restricts to `ab|cd`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- `t|Q`: the quartet trees on the four taxa `Q` displayed by `t`, one when `t|Q` is resolved and
none when it is unresolved. -/
def topologyOn (t : Finset (Finset X)) (Q : Finset X) : Finset (QuartetTree X) :=
  (treesOn Q).filter fun q => Displays t q

/-- The topologies that a tree can induce on four taxa `Q`: unresolved, or one of the three quartet
trees on `Q`. -/
def IsTopologyOn (Q : Finset X) (τ : Finset (QuartetTree X)) : Prop :=
  τ = ∅ ∨ ∃ q ∈ treesOn Q, τ = {q}

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C

/-- The quartet tree `s` is associated to the tripartition `(A|B|C)`: one cherry has its taxa in two
of the parts, and the other cherry lies in the third part. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s

/-- The weight `w(A|B|C)` of a tripartition: the total weight of the quartet trees associated to
it. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- The cluster `U` of `H` is an anchor of the quartet tree `s`: `s` is associated to the
tripartition of `U` into two of its children and the complement `Uᶜ`. -/
def IsAnchorOf (H : Finset (Finset X)) (U : Finset X) (s : QuartetTree X) : Prop :=
  ∃ A ∈ childClusters H U, ∃ B ∈ childClusters H U, A ≠ B ∧ IsAnchoredAt A B Uᶜ s

/-- The allowed splits of `C`: the nonempty `A' ⊂ C` with `A' ∈ X*` and `C - A' ∈ X*`. -/
def astralSplits (𝒞 : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  𝒞.filter fun A => A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ 𝒞

/-- The sides of the internal edges of `T`: both sides have at least two taxa. -/
def internalSides (T : Finset (Finset X)) : Finset (Finset X) :=
  T.filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card

/-- The false negative rate of the estimated tree `T'` with respect to the true tree `T`. -/
def fnRate (T T' : Finset (Finset X)) : ℝ :=
  (#(internalSides T \ internalSides T') : ℝ) / #(internalSides T)

/-- The normalized Robinson-Foulds distance. -/
def nrfDistance (T T' : Finset (Finset X)) : ℝ :=
  ((#(internalSides T \ internalSides T') + #(internalSides T' \ internalSides T) : ℕ) : ℝ) /
    (#(internalSides T) + #(internalSides T') : ℕ)

end Trees

section Individuals

open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- `m⁻¹(A)`: the individuals of the species in `A`. -/
def lift (m : R → S) (A : Finset S) : Finset R := univ.filter fun r => m r ∈ A

/-- A set of individuals that includes all or none of the individuals of each species. -/
def IsSpeciesClosed (m : R → S) (A : Finset R) : Prop :=
  ∀ r r', m r = m r' → r ∈ A → r' ∈ A

/-- The extended species tree: the tree on the individuals obtained from the species tree `T` by
adding under each leaf `s` the individuals of `m⁻¹(s)` as a polytomy. -/
def extend (m : R → S) (T : Finset (Finset S)) : Finset (Finset R) :=
  (T.image (lift m) ∪ univ.image (fun r => ({r} : Finset R)) ∪
    univ.image (fun r => ({r} : Finset R)ᶜ)).filter fun A => A.Nonempty ∧ A ≠ univ

/-- Removing the terminal branches: the sides of `U` that are unions of species, as sets of
species. -/
def collapse (m : R → S) (U : Finset (Finset R)) : Finset (Finset S) :=
  (U.filter (IsSpeciesClosed m)).image (Finset.image m)

/-- `t` is an unrooted tree on the leaf set `L ⊆ R` (nonempty, since a tree has a leaf). -/
def IsTreeOn (L : Finset R) (t : Finset (Finset R)) : Prop :=
  (∀ A ∈ t, A ⊆ L) ∧ IsUnrootedTree (t.image fun A => A.subtype (· ∈ L))

/-- The quartet score (2) of the species tree `T` with respect to the gene trees `𝒯` with leaf
sets `L`. -/
def quartetScore (m : R → S) {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q => topologyOn (extend m T) Q = topologyOn (𝒯 i) Q)

/-- The part of the quartet score coming from the sets of four individuals of at most three
species. -/
def trivialScore (m : R → S) {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q =>
    #(Q.image m) ≤ 3 ∧ topologyOn (extend m T) Q = topologyOn (𝒯 i) Q)

/-- `w(q)`: the number of gene trees that have the four taxa of `q` and display it. -/
def geneWeight {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (q : QuartetTree R) : ℝ :=
  #(univ.filter fun i => q.taxa ⊆ L i ∧ Displays (𝒯 i) q)

/-- A trivial quartet: every topology that a gene tree can induce on `Q` contradicts every extended
species tree, or contradicts none. -/
def IsTrivial (m : R → S) (Q : Finset R) : Prop :=
  ∀ τ, IsTopologyOn Q τ →
    (∀ T : Finset (Finset S), IsBinaryTree T → topologyOn (extend m T) Q ≠ τ) ∨
      ∀ T : Finset (Finset S), IsBinaryTree T → topologyOn (extend m T) Q = τ

/-- An important quartet: some resolution of `Q` matches some extended species trees and
contradicts others. -/
def IsImportant (m : R → S) (Q : Finset R) : Prop :=
  ∃ q ∈ treesOn Q, (∃ T : Finset (Finset S), IsBinaryTree T ∧ topologyOn (extend m T) Q = {q}) ∧
    ∃ T : Finset (Finset S), IsBinaryTree T ∧ topologyOn (extend m T) Q ≠ {q}

/-- The recursion of ASTRAL-multi: Eq. (1) on clusters of individuals with the boundary condition
`|m(C)| = 1`. -/
def multiValue (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) (C : Finset R) :
    WithBot ℝ :=
  if #(C.image m) = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      multiValue w m 𝒞 A.1 + multiValue w m 𝒞 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by #C
decreasing_by
  · exact card_lt_card (mem_filter.1 A.2).2.2.1
  · obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 A.2
    exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def multiOptimalSplits (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (C : Finset R) : Finset (Finset R) :=
  (astralSplits 𝒞 C).filter fun A =>
    multiValue w m 𝒞 C = multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties; at the boundary, the individuals of `C` form a
polytomy. -/
inductive IsMultiTraceback (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) :
    Finset R → Finset (Finset R) → Prop
  | leaf {C : Finset R} (h : #(C.image m) = 1) :
      IsMultiTraceback w m 𝒞 C (insert C (C.image fun r => {r}))
  | node {C A : Finset R} {H₁ H₂ : Finset (Finset R)} (hA : A ∈ multiOptimalSplits w m 𝒞 C)
      (h₁ : IsMultiTraceback w m 𝒞 A H₁) (h₂ : IsMultiTraceback w m 𝒞 (C \ A) H₂) :
      IsMultiTraceback w m 𝒞 C (insert C (H₁ ∪ H₂))

/-- An output of ASTRAL-multi: the unrooted tree of a tree that backtracking produces from all the
individuals. -/
def IsMultiOutput (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (U : Finset (Finset R)) : Prop :=
  ∃ H, IsMultiTraceback w m 𝒞 univ H ∧ U = unroot H

/-- The clusters `U` of the rooted species tree `H` at which the dynamic program counts the quartet
tree `q`: `q` is associated to the tripartition of the individuals into the lifted children of `U`
and the lifted complement of `U`. -/
def dpAnchors (m : R → S) (H : Finset (Finset S)) (q : QuartetTree R) : Finset (Finset S) :=
  H.filter fun U => IsAnchorOf (H.image (lift m)) (lift m U) q

/-- The total weight of the quartet trees `a₁a₂|bc` with `a₁, a₂` of one species and `b, c` of two
others. -/
def threeWeight (m : R → S) (w : QuartetTree R → ℝ) : ℝ :=
  ∑ q, if #(q.taxa.image m) = 3 ∧ ∃ B ∈ q.val, #(B.image m) = 1 then w q else 0

/-- A sequence of independent rooted gene trees on the individuals, each with the law of the
multispecies coalescent on the species tree `σ`, with the individuals sampled through `m`. -/
structure IsMultiSample (σ : SpeciesTree S) (m : R → S) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → Ω → Finset (Finset R)) : Prop where
  /-- The gene trees are random variables. -/
  measurable : ∀ i g, MeasurableSet (G i ⁻¹' {g})
  /-- The gene trees are independent. -/
  indep : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset R)),
    P (⋂ i ∈ s, G i ⁻¹' {g i}) = ∏ i ∈ s, P (G i ⁻¹' {g i})
  /-- Each gene tree has the law of the multispecies coalescent on `σ`. -/
  law : ∀ i g, P.real (G i ⁻¹' {g}) = σ.rootedDist m g

/-- ASTRAL-multi's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset R)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset R) :=
  fun i => unroot (G i ω)

/-- The leaf sets of complete gene trees: all the individuals. -/
def allLeaves (R : Type*) [Fintype R] (k : ℕ) : Fin k → Finset R := fun _ => univ

/-- All the sets of individuals, other than `∅` and `R`, that contain all or none of the individuals
of each species: the search space of the exact version. -/
def allSpeciesClosed (m : R → S) : Finset (Finset R) :=
  univ.filter fun A => A.Nonempty ∧ A ≠ univ ∧ IsSpeciesClosed m A

/-- The sets of four individuals around the semi-terminal branch of `D` with opposite sides `X` and
`Y`: two individuals of `D`, one of `X`, one of `Y`. -/
def aroundQuartets (D X Y : Finset R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q => #(Q ∩ D) = 2 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

/-- The sets of four individuals around the quadripartition `{i} | D - {i} | X | Y`. -/
def quadQuartets (D X Y : Finset R) (i : R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q =>
    i ∈ Q ∧ #(Q ∩ D.erase i) = 1 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

/-- The largest number of individuals of a species. -/
def maxIndividuals (m : R → S) : ℕ := univ.sup fun s => #(lift m {s})

/-- The default number of rounds, `1 + ⌈log₂ max_{i ∈ S} |m⁻¹(i)|⌉`. -/
def defaultRounds (m : R → S) : ℕ := 1 + Nat.clog 2 (maxIndividuals m)

/-- The quartet score (2) of a tree `U` on the individuals. -/
def treeScore {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (U : Finset (Finset R)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q => topologyOn U Q = topologyOn (𝒯 i) Q)

/-- A binary tree on the individuals in which every species is monophyletic. -/
def IsConstrained (m : R → S) (U : Finset (Finset R)) : Prop :=
  IsBinaryTree U ∧ ∀ s, lift m {s} ∈ U ∨ lift m {s} = univ

/-- The tree induced by `t` on the individuals `c(S)`, one per species, renamed by `m` (each `c s`
becomes `s`). -/
def subsample (c : S → R) (t : Finset (Finset R)) : Finset (Finset S) :=
  (t.image fun A => univ.filter fun s => c s ∈ A).filter fun B => B.Nonempty ∧ B ≠ univ

/-- The allowed clusters built from species trees `𝒮 j`: the sides of their extended trees that
contain all or none of the individuals of each species. -/
def extendedSearchSpace (m : R → S) {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) : Finset (Finset R) :=
  (univ.biUnion fun j => extend m (𝒮 j)).filter (IsSpeciesClosed m)

/-- The number of the trees `𝒮 j` that have the side `A`. -/
def sideCount {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) (A : Finset S) : ℕ :=
  #(univ.filter fun j => A ∈ 𝒮 j)

/-- A step of the greedy consensus: the side `A` is added, with its complement, to the sides `acc`
already added when it is compatible with each of them. -/
def greedyStep (acc : Finset (Finset S)) (A : Finset S) : Finset (Finset S) :=
  if ∀ B ∈ acc, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ then insert Aᶜ (insert A acc) else acc

/-- The greedy consensus of the trees `𝒮 j` on the species: the sides of the trees, each once, in an
order of nonincreasing frequency (ties broken by any order), each added with its complement when
compatible with those already added. -/
def IsGreedyConsensus {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) (C : Finset (Finset S)) : Prop :=
  ∃ ℓ : List (Finset S), ℓ.Nodup ∧ (∀ A, A ∈ ℓ ↔ ∃ j, A ∈ 𝒮 j) ∧
    ℓ.Pairwise (fun A B => sideCount 𝒮 B ≤ sideCount 𝒮 A) ∧ C = ℓ.foldl greedyStep ∅

end Individuals

/-- The log-likelihood per gene of the length `d` of a branch, when a fraction `z` of the genes
display the species tree's topology on a quartet around it, which they do with probability
`1 - (2/3) e^{-d}`, and each of the two others with probability `(1/3) e^{-d}`. -/
def logLik (z d : ℝ) : ℝ :=
  z * Real.log (1 - 2 / 3 * Real.exp (-d)) + (1 - z) * Real.log ((2 / 3 * Real.exp (-d)) / 2)

end AstralMultiChallenge
-- END SHARED DEFINITIONS
