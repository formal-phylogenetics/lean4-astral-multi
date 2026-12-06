module

public import AstralMulti.Recursion
public import AstralMulti.External.Allman2011.Extend
public import AstralMulti.External.Allman2011.FourTaxa
public import AstralMulti.External.Mirarab2014.Consistency

/-!
# Statistical consistency of ASTRAL-multi

Rabiee, Sayyari, Mirarab 2019, Section 2.2: "To show the connection between the quartet score and
ILS, we show that ASTRAL is a statistically consistent estimator of the species tree for
multi-individual randomly-sampled error-free gene trees given a correct mapping between species and
individuals. We do so using results by Allman et al. (2011b) who showed (Corollary 10 …) that a
coalescent process on the extended tree with one sample per species leads to exactly the same
distribution of gene trees as the multiple-individual process on the original species tree." Then,
"For all important quartets, since one individual is chosen per species, the unrooted species tree
topology matches the most probable unrooted gene tree (Allman et al., 2011b). Thus, trivial quartets
are inconsequential in the choice of the species tree and for important quartets, the central
results required for proving ASTRAL statistically consistent carries through to multi-individual
datasets. Therefore, the same argument used to prove ASTRAL statistically consistent for the single
individual datasets (Mirarab et al., 2014) can be used here to argue that ASTRAL is statistically
consistent."

## Conventions

* The species tree is a binary `Phylogenetics.SpeciesTree` with lengths in coalescent units; the
  individuals are sampled through a surjection `m : R → S` (each species has an individual).
* `IsMultiSample σ m P G`: the rooted gene trees `G 0, G 1, …` are independent, each with the law
  of the multispecies coalescent on `σ` with the individuals sampled through `m`. ASTRAL-multi's
  input after `k` genes is the unrooted topologies of the first `k`, on all the individuals.
* Statistical consistency: the probability that the score has its unique maximum at the species
  tree, and that ASTRAL-multi returns its extended tree for every search space that holds it, tends
  to `1` as the number of genes grows.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

universe u v

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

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

/-- The exact version of the search space: all the sets of individuals, other than `∅` and `R`, that
contain all or none of the individuals of each species. -/
def allSpeciesClosed (m : R → S) : Finset (Finset R) :=
  univ.filter fun A => A.Nonempty ∧ A ≠ univ ∧ IsSpeciesClosed m A

/-- Samples exist: for every species tree and sampling map, some probability space carries a
sequence of independent gene trees from the multispecies coalescent, so that the statements about
samples are not vacuous. -/
theorem exists_isMultiSample {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [Fintype R]
    [DecidableEq R] (σ : SpeciesTree S) (m : R → S) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset R)), IsMultiSample σ m P G := by
  sorry

/-- **The multi-individual process is the one-individual process on the extended tree**
(`sec2.2:allman-ext`, Section 2.2, citing Allman et al. 2011b, Corollary 10, through
`External.Allman2011.rootedDist_extend`): a sample of gene trees with several individuals per
species is a sample with one lineage per leaf of the extended species tree. -/
theorem isMultiSample_iff (σ : SpeciesTree S) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : ℕ → Ω → Finset (Finset R)) :
    IsMultiSample σ m P G ↔ Astral.IsMSCSample (σ.extend m hm) P G := by
  sorry

/-- **The species tree's topology is the most probable on an important quartet**
(`sec2.2:most-probable`, Section 2.2: "For all important quartets, since one individual is chosen
per species, the unrooted species tree topology matches the most probable unrooted gene tree
(Allman et al., 2011b)"). For a binary species tree and a quartet tree of individuals of four
species displayed by the extended species tree, each alternative quartet tree is less probable in
the gene trees. -/
theorem displayCF_lt_of_important {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {q r : QuartetTree R} (h4 : #(q.taxa.image m) = 4)
    (hq : Displays (extend m (unroot σ.clusters)) q) (hr : r ∈ q.alternatives) :
    displayCF (σ.rootedDist m) unroot r < displayCF (σ.rootedDist m) unroot q := by
  sorry

/-- **The unique maximum** (`sec2.2:consistency`, Section 2.2, by the argument of Mirarab et al. 2014,
Theorem 2). With probability tending to `1` as the number of genes grows, the quartet score of the
unrooted species tree is larger than that of every other binary species tree. -/
theorem unique_max {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ T : Finset (Finset S), IsBinaryTree T → T ≠ unroot σ.clusters →
      quartetScore m (allLeaves R k) (geneTrees G k ω) T <
        quartetScore m (allLeaves R k) (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **ASTRAL-multi is statistically consistent** (`sec2.2:consistency`, Section 2.2). With
probability tending to `1` as the number of genes grows, for every search space whose clusters
contain all or none of the individuals of each species, closed under complement and holding the
lifted bipartitions of the species tree, ASTRAL-multi returns a tree, and every tree that it can
return is the extended tree of the unrooted species tree. -/
theorem consistency {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S} (hm : Function.Surjective m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (lift m) ⊆ 𝒞 →
        (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m 𝒞 U →
          U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **The exact version is statistically consistent** (`sec2.2:consistency`, Section 2.2): with all
the bipartitions that respect the species as the search space. -/
theorem consistency_exact {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)} (hG : IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω |
      (∃ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m (allSpeciesClosed m) U) ∧
      ∀ U, IsMultiOutput (geneWeight (allLeaves R k) (geneTrees G k ω)) m (allSpeciesClosed m) U →
        U = extend m (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

end AstralMulti
