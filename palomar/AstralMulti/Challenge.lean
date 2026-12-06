module

public import Mathlib

/-!
# Challenge: ASTRAL-multi (Rabiee, Sayyari, Mirarab 2019)

The main results of M. Rabiee, E. Sayyari, S. Mirarab, *Multi-allele species reconstruction using
ASTRAL*, Molecular Phylogenetics and Evolution 130 (2019) 286–296,
doi:10.1016/j.ympev.2018.10.033, stated in the vocabulary of Mathlib. The definitions below and the
theorems are in the namespace `AstralMultiChallenge`.

## The objects (the shared definitions below)

* Species form a finite type `S`, individuals a finite type `R`, and `m : R → S` maps each
  individual to its species; `lift m A` is `m⁻¹(A)`. A rooted tree is the set of its clusters (a
  *hierarchy*); an unrooted tree is the set of the sides of its splits, pendant edges included
  (`unroot H` for a rooted tree `H`); `IsBinaryTree T` says that `T` has a rooting in which every
  cluster with at least two leaves has exactly two children.
* A quartet tree `ab|cd` is the pair of its cherries; `Displays T s` says that a side of `T` meets
  `{a, b, c, d}` in a cherry of `s`; `topologyOn t Q` is the restriction `t|Q`, the set of quartet
  trees on `Q` that `t` displays (empty when `t|Q` is unresolved).
* The extended species tree `extend m T` (Section 2.2): the individuals of each species added as a
  polytomy under its leaf. `collapse m U` removes the terminal branches.
* The input: gene trees `𝒯 i` on leaf sets `L i ⊆ R` (`IsTreeOn`). The quartet score (Eq. (2)):
  `quartetScore m L 𝒯 T` counts the pairs of a gene `i` and four individuals `Q ⊆ L i` on which the
  extended tree and the gene tree are topologically identical. `IsTrivial m Q`: every topology on
  `Q` contradicts every extended species tree or none; `IsImportant m Q`: some resolution matches
  some extended species trees and contradicts others.
* ASTRAL-multi (Section 2.3): `geneWeight L 𝒯 q` counts the gene trees displaying `q`;
  `tripartitionWeight` is the paper's `w(X|Y|Z)`; `multiValue` is the recursion (1) with the
  boundary condition `|m(C)| = 1` over the allowed clusters `𝒞`; `IsMultiTraceback` is
  backtracking under any rule for breaking ties, and `IsMultiOutput w m 𝒞 U` says that `U` is the
  unrooted tree of a tree it produces from all the individuals.
* The multispecies coalescent: `SpeciesTree.rootedDist σ m G` is the probability of the rooted gene
  tree `G` with the individuals sampled through `m`, defined through Kingman's coalescent on forests;
  `IsMultiSample σ m P G`: the random gene trees `G 0, G 1, …` are independent with that law.
* Section 2.5: `aroundQuartets D X Y`, the sets of four individuals around the semi-terminal branch
  of the species with individuals `D`, opposite sides `X`, `Y`; `quadQuartets D X Y i`, those of the
  quadripartition `{i} | D - {i} | X | Y`; `logLik z d`, the log-likelihood of a branch length `d`.

## The theorems

* `isImportant_iff`, `isTrivial_iff` (Section 2.2): a quartet is important exactly when its four
  individuals are of four species, and trivial otherwise.
* `dp_optimal` (Section 2.3): with allowed clusters respecting the species, ASTRAL-multi returns
  the extended tree of a binary species tree of largest quartet score among those drawing from `𝒞`.
* `card_dpAnchors_of_four`, `dpAnchors_of_le_two`, `card_dpAnchors_of_three` (Section 2.3): an
  important quartet is counted twice (if the extended tree displays it), a quartet of at most two
  species never, and a trivial quartet `a₁a₂|bc` of three species exactly once.
* `dp_value` (Section 2.3): the value of the recursion is twice the score, minus twice the part on
  trivial quartets, plus the weight of the trivial quartets it counts.
* `consistency` (Section 2.2): under the multispecies coalescent with several individuals per
  species, the probability that ASTRAL-multi returns the extended species tree, for every search
  space holding it, tends to `1`; `consistency_default` (Sections 2.2 and 2.4): the same with the
  search space built from the greedy consensus of subsampled gene trees (`IsGreedyConsensus`,
  `subsample`, `extendedSearchSpace`).
* `card_aroundQuartets`, `card_filter_mem_quadQuartets`, `not_forall_card_eq_d`,
  `average_quadQuartets` (Section 2.5): there are `(d choose 2)|X||Y|` quartets around a
  semi-terminal branch; each lies in exactly two of the `d` quadripartitions, not in `d` of them as
  the paper says; and averaging the `d` proportions gives the proportion around the branch.
* `mlLength_isMax` (Section 2.5, after Sayyari and Mirarab 2016): `-ln (3/2)(1 - z)` maximizes the
  likelihood for `1/3 ≤ z < 1`.
* `isMax_quartetScore_iff` (Section 1): the best species trees are the species trees of the best
  trees on the individuals with every species monophyletic.
* `fnRate_eq_nrfDistance` (Section 3.4): for binary trees, the FN rate is the normalized RF
  distance.
* `defaultRounds_examples` (Section 2.4): 4, 5, 6, 7 rounds for 5, 10, 20, 40 individuals.

Compared theorems, which tie the definitions to known facts:

* `exists_isMultiSample`: samples exist, so that `consistency` is not vacuous.
* `rootedDist_two_individuals`: for two species `a, b` with the pendant edge of `a` of length `t`
  and two individuals of `a`, the gene tree `((a₁, a₂), b)` has probability `1 - (2/3) e^{-t}`.
* `returns_of_forall_eq_extend`: if every gene tree is the extended tree of a binary species tree,
  ASTRAL-multi returns it.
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

universe u v

namespace AstralMultiChallenge

open Finset MeasureTheory Filter Topology Real
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- **Important quartets** (Section 2.2). -/
theorem isImportant_iff (m : R → S) {Q : Finset R} (hQ : #Q = 4) :
    IsImportant m Q ↔ #(Q.image m) = 4 := by
  sorry

/-- **Trivial quartets** (Section 2.2). -/
theorem isTrivial_iff (m : R → S) {Q : Finset R} (hQ : #Q = 4) :
    IsTrivial m Q ↔ #(Q.image m) ≤ 3 := by
  sorry

/-- **ASTRAL-multi optimizes the quartet score** (Section 2.3). -/
theorem dp_optimal {m : R → S} (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞)
    (hne : ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight L 𝒯) m 𝒞 U →
        ∃ T : Finset (Finset S), IsBinaryTree T ∧ T.image (lift m) ⊆ 𝒞 ∧ U = extend m T ∧
          collapse m U = T ∧
          ∀ T' : Finset (Finset S), IsBinaryTree T' → T'.image (lift m) ⊆ 𝒞 →
            quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T := by
  sorry

/-- **The value of the recursion** (Section 2.3). -/
theorem dp_value {m : R → S} (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {U : Finset (Finset R)}
    (hU : IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) {T : Finset (Finset S)} (hT : IsBinaryTree T)
    (hUT : U = extend m T) :
    multiValue (geneWeight L 𝒯) m 𝒞 univ =
      ((2 * (quartetScore m L 𝒯 T : ℝ) - 2 * trivialScore m L 𝒯 T +
        threeWeight m (geneWeight L 𝒯) : ℝ) : WithBot ℝ) := by
  sorry

/-- **Statistical consistency** (Section 2.2). -/
theorem consistency {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (lift m) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Statistical consistency with the search space of Section 2.4** (Sections 2.2 and 2.4): for
any choice of the subsampled individuals, any greedy consensus of the subsampled trees, and any
search space that holds the species-closed sides of the extended consensus trees, keeps each species
whole and is closed under complement. -/
theorem consistency_default {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G)
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Tendsto (fun k => P {ω | ∀ c : Fin k → Fin r → Fin n → S → R,
      (∀ i j t s, m (c i j t s) = s) → ∀ C : Fin k → Fin r → Finset (Finset S),
      (∀ i j, IsGreedyConsensus (fun t => subsample (c i j t) (geneTrees G k ω i)) (C i j)) →
      ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) → (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) →
        extendedSearchSpace m (Function.uncurry C ∘ finProdFinEquiv.symm) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Each quartet around a semi-terminal branch lies in exactly two quadripartitions**
(Section 2.5). -/
theorem card_filter_mem_quadQuartets {D X Y Q : Finset R} (hQ : Q ∈ aroundQuartets D X Y) :
    #(D.filter fun i => Q ∈ quadQuartets D X Y i) = 2 := by
  sorry

/-- **Averaging over the quadripartitions** (Section 2.5). -/
theorem average_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 2 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty)
    (p : Finset R → Prop) [DecidablePred p] :
    (∑ i ∈ D, (#((quadQuartets D X Y i).filter p) : ℝ) / #(quadQuartets D X Y i)) / #D =
      (#((aroundQuartets D X Y).filter p) : ℝ) / #(aroundQuartets D X Y) := by
  sorry

/-- **The quartets around a semi-terminal branch** (Section 2.5). -/
theorem card_aroundQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) : #(aroundQuartets D X Y) = (#D).choose 2 * (#X).choose 1 * (#Y).choose 1 := by
  sorry

/-- **The maximum-likelihood branch length** (Section 2.5, after Sayyari and Mirarab 2016). -/
theorem mlLength_isMax {z : ℝ} (h13 : 1 / 3 ≤ z) (h1 : z < 1) :
    0 ≤ -log (3 / 2 * (1 - z)) ∧ ∀ d, 0 ≤ d →
      logLik z d ≤ logLik z (-log (3 / 2 * (1 - z))) ∧
        (logLik z d = logLik z (-log (3 / 2 * (1 - z))) → d = -log (3 / 2 * (1 - z))) := by
  sorry

/-- **The constrained problem on the individuals** (Section 1). -/
theorem isMax_quartetScore_iff {m : R → S} (hm : Function.Surjective m) {k : ℕ}
    (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R)) {T : Finset (Finset S)}
    (hT : IsBinaryTree T) :
    (∀ T', IsBinaryTree T' → quartetScore m L 𝒯 T' ≤ quartetScore m L 𝒯 T) ↔
      ∃ U, IsConstrained m U ∧ collapse m U = T ∧
        ∀ U', IsConstrained m U' → treeScore L 𝒯 U' ≤ treeScore L 𝒯 U := by
  sorry

/-- **The FN rate is the NRF distance for binary trees** (Section 3.4). -/
theorem fnRate_eq_nrfDistance {X : Type*} [Fintype X] [DecidableEq X] {T T' : Finset (Finset X)}
    (hT : IsBinaryTree T) (hT' : IsBinaryTree T') : fnRate T T' = nrfDistance T T' := by
  sorry

omit [DecidableEq R] in
/-- **The default number of rounds** (Section 2.4). -/
theorem defaultRounds_examples (m : R → S) :
    (maxIndividuals m = 5 → defaultRounds m = 4) ∧ (maxIndividuals m = 10 → defaultRounds m = 5) ∧
      (maxIndividuals m = 20 → defaultRounds m = 6) ∧ (maxIndividuals m = 40 → defaultRounds m = 7) := by
  sorry

/-- **An important quartet is counted exactly twice** (Section 2.3): twice if the extended species
tree displays it, never otherwise. -/
theorem card_dpAnchors_of_four {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 4) :
    #(dpAnchors m H q) = if Displays (extend m (unroot H)) q then 2 else 0 := by
  sorry

/-- **Quartets of at most two species are never counted** (Section 2.3). -/
theorem dpAnchors_of_le_two {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) ≤ 2) : dpAnchors m H q = ∅ := by
  sorry

/-- **A trivial quartet `a₁a₂|bc` of three species is counted exactly once** (Section 2.3). -/
theorem card_dpAnchors_of_three {m : R → S} (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ∃ B ∈ q.val, #(B.image m) = 1) : #(dpAnchors m H q) = 1 := by
  sorry

/-- **A quartet around a semi-terminal branch is not in `d` quadripartitions** (Section 2.5, "we
have counted each quartet exactly `d` times"): with at least three individuals in `D`, some quartet
around the branch lies in fewer than `d` of them. -/
theorem not_forall_card_eq_d {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 3 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ¬ ∀ Q ∈ aroundQuartets D X Y, #(D.filter fun i => Q ∈ quadQuartets D X Y i) = #D := by
  sorry

/-- A compared theorem: samples of gene trees from the multispecies coalescent with several
individuals per species exist, so that `consistency` is not vacuous. -/
theorem exists_isMultiSample {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [Fintype R]
    [DecidableEq R] (σ : SpeciesTree S) (m : R → S) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset R)), IsMultiSample σ m P G := by
  sorry

/-- A compared theorem: for two species `a = 0`, `b = 1`, with the pendant edge of `a` of length `t`,
and the individuals `a₁ = 0`, `a₂ = 1` of `a` and `b₁ = 2` of `b`, the rooted gene tree `((a₁, a₂), b₁)`
has probability `1 - (2/3) e^{-t}`. -/
theorem rootedDist_two_individuals (σ : SpeciesTree (Fin 2)) :
    σ.rootedDist ![0, 0, 1] {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0}) := by
  sorry

/-- A compared theorem: if every gene tree, at least one, is the extended tree of a binary species
tree `T` on all the individuals, ASTRAL-multi returns that extended tree, for every search space
respecting the species and holding the lifted bipartitions of `T`. -/
theorem returns_of_forall_eq_extend {m : R → S} (hm : Function.Surjective m) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Finset S)} (hT : IsBinaryTree T) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) (hc : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) (hT𝒞 : T.image (lift m) ⊆ 𝒞) :
    (∃ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) fun _ => extend m T) m 𝒞 U →
        U = extend m T := by
  sorry

end AstralMultiChallenge
