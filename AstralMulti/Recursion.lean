module

public import AstralMulti.QuartetScore

/-!
# The dynamic program for multi-individual datasets

Rabiee, Sayyari, Mirarab 2019, Section 2.3. ASTRAL's recursion (Section 2.1, Eq. (1))

  `V(A) = max_{A', A - A' ∈ X} V(A') + V(A - A') + w(A'|A - A'|L - A)`

is used "with the two changes: (i) the set `X` never includes a cluster (half a bipartition) that
has some but not all individuals of a species; (ii) the boundary condition is changed to
`|m(A)| = 1`". Then:

* "for any `w(X|Y|Z)` calculation, all individuals of any species will belong to only one of `X`,
  `Y`, or `Z`" (`isSpeciesClosed_parts`);
* "The dynamic programming produces the extended species tree, which can be simply mapped to an
  `S`-labeled species tree by removing all terminal branches" (`IsMultiTraceback.exists_extend`);
* "an important quartet will be counted by the dynamic programming exactly twice, just like single
  individual ASTRAL" (`card_dpAnchors_of_four`); quartets of at most two species "can never be
  counted by any `W(X|Y|Z)` calculation" (`dpAnchors_of_le_two`); a quartet `a₁a₂|bc` with `a₁, a₂` of
  one species is counted exactly once, whatever the species tree (`card_dpAnchors_of_three`);
* "the dynamic programming, with two simple modifications, will optimize the quartet score
  correctly. However, it will not compute the correct quartet score because it fails to count some
  trivial quartets" (`dp_optimal`, `dp_value`, `exists_dp_value_ne`).

## Conventions

* `multiValue w m 𝒞 C` is the recursion on the clusters `C` of individuals, with the allowed
  clusters `𝒞` (the paper's `X*`, the sides of the bipartitions of `X`) and the weights `w` of the
  quartet trees on `R`; `W = tripartitionWeight w` counts the quartet trees associated to a
  tripartition (`Phylogenetics.IsAnchoredAt`), the paper's `w(X|Y|Z)`. Its value is `⊥` when `C` has
  no tree.
* At the boundary (`|m(C)| = 1`), backtracking returns the polytomy of the individuals of `C`
  (`IsMultiTraceback.leaf`); the output of ASTRAL-multi is the unrooted tree of the rooted tree that
  backtracking returns from all the individuals, under any rule for breaking ties.
* On a rooted species tree `H` (a hierarchy on `S`), the dynamic program scores at each cluster `U`
  the tripartition of the individuals into the lifted children of `U` and the lifted complement;
  `dpAnchors m H q` holds the clusters at which the quartet tree `q` is counted, and `dpWeight w m H`
  is the total.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-! ### The recursion -/

/-- **The recursion of ASTRAL-multi** (`sec2.3:dp`, Section 2.3): Eq. (1) on clusters of individuals
with the boundary condition `|m(C)| = 1`, over the allowed splits of `C` (both parts in `𝒞`). -/
def multiValue (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) (C : Finset R) :
    WithBot ℝ :=
  if #(C.image m) = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      multiValue w m 𝒞 A.1 + multiValue w m 𝒞 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by #C
decreasing_by
  · exact card_lt_of_mem_astralSplits A.2
  · exact card_sdiff_lt_of_mem_astralSplits A.2

theorem multiValue_of_card_image_eq_one (w : QuartetTree R → ℝ) (m : R → S)
    (𝒞 : Finset (Finset R)) {C : Finset R} (h : #(C.image m) = 1) : multiValue w m 𝒞 C = 0 := by
  rw [multiValue, if_pos h]

theorem multiValue_of_card_image_ne_one (w : QuartetTree R → ℝ) (m : R → S)
    (𝒞 : Finset (Finset R)) {C : Finset R} (h : #(C.image m) ≠ 1) :
    multiValue w m 𝒞 C = (astralSplits 𝒞 C).sup fun A =>
      multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
        ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [multiValue, if_neg h]
  exact sup_attach (astralSplits 𝒞 C) fun A =>
    multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def multiOptimalSplits (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (C : Finset R) : Finset (Finset R) :=
  (astralSplits 𝒞 C).filter fun A =>
    multiValue w m 𝒞 C = multiValue w m 𝒞 A + multiValue w m 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `H` is a rooted tree on `C` (given by its
clusters) that backtracking can produce. At the boundary, the individuals of `C` form a
polytomy. -/
inductive IsMultiTraceback (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R)) :
    Finset R → Finset (Finset R) → Prop
  | leaf {C : Finset R} (h : #(C.image m) = 1) :
      IsMultiTraceback w m 𝒞 C (insert C (C.image fun r => {r}))
  | node {C A : Finset R} {H₁ H₂ : Finset (Finset R)} (hA : A ∈ multiOptimalSplits w m 𝒞 C)
      (h₁ : IsMultiTraceback w m 𝒞 A H₁) (h₂ : IsMultiTraceback w m 𝒞 (C \ A) H₂) :
      IsMultiTraceback w m 𝒞 C (insert C (H₁ ∪ H₂))

/-- An output of ASTRAL-multi with the weights `w` and the allowed clusters `𝒞`: the unrooted tree
of a tree that backtracking produces from all the individuals. -/
def IsMultiOutput (w : QuartetTree R → ℝ) (m : R → S) (𝒞 : Finset (Finset R))
    (U : Finset (Finset R)) : Prop :=
  ∃ H, IsMultiTraceback w m 𝒞 univ H ∧ U = unroot H

/-! ### The tripartitions that the recursion scores -/

/-- The clusters `U` of the rooted species tree `H` at which the dynamic program counts the quartet
tree `q`: `q` is associated to the tripartition of the individuals into the lifted children of `U`
and the lifted complement of `U`. -/
def dpAnchors (m : R → S) (H : Finset (Finset S)) (q : QuartetTree R) : Finset (Finset S) :=
  H.filter fun U => IsAnchorOf (H.image (lift m)) (lift m U) q

/-- The total weight that the dynamic program gives to the rooted species tree `H`: the sum, over
its clusters, of the weights of the lifted tripartitions. -/
def dpWeight (w : QuartetTree R → ℝ) (m : R → S) (H : Finset (Finset S)) : ℝ :=
  ∑ U ∈ H, nodeWeight w (H.image (lift m)) (lift m U)

/-- The total weight of the quartet trees `a₁a₂|bc` with `a₁, a₂` of one species and `b, c` of two
others: the trivial quartets that the dynamic program counts, once each. -/
def threeWeight (m : R → S) (w : QuartetTree R → ℝ) : ℝ :=
  ∑ q, if #(q.taxa.image m) = 3 ∧ ∃ B ∈ q.val, #(B.image m) = 1 then w q else 0

variable (m : R → S)

/-- **The counting rule** (`sec2.3:count-rule`, Section 2.3: "A gene tree quartet topology `ab/cd` is
counted by the `w(X|Y|Z)` function if there exists a permutation of `(X, Y, Z)` denoted as
`(U₁, U₂, U₃)` so that `a ∈ U₁, b ∈ U₂` and `c, d ∈ U₃` or `c ∈ U₁, d ∈ U₂` and `a, b ∈ U₃`"). -/
theorem isAnchoredAt_quartetTree_iff {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (X Y Z : Finset R) :
    IsAnchoredAt X Y Z (quartetTree a b c d h) ↔
      ∃ σ : Equiv.Perm (Fin 3),
        (a ∈ ![X, Y, Z] (σ 0) ∧ b ∈ ![X, Y, Z] (σ 1) ∧ c ∈ ![X, Y, Z] (σ 2) ∧
            d ∈ ![X, Y, Z] (σ 2)) ∨
          (c ∈ ![X, Y, Z] (σ 0) ∧ d ∈ ![X, Y, Z] (σ 1) ∧ a ∈ ![X, Y, Z] (σ 2) ∧
            b ∈ ![X, Y, Z] (σ 2)) := by
  sorry

/-- **Each species lies in one part** (`sec2.3:sides`, Section 2.3: "With these constraints, for any
`w(X|Y|Z)` calculation, all individuals of any species will belong to only one of `X`, `Y`, or
`Z`"). When the allowed clusters contain all or none of the individuals of each species, so do the
three parts of every tripartition that the recursion scores from a cluster that does. -/
theorem isSpeciesClosed_parts {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A)
    {C A : Finset R} (hC : IsSpeciesClosed m C) (hA : A ∈ astralSplits 𝒞 C) :
    IsSpeciesClosed m A ∧ IsSpeciesClosed m (C \ A) ∧ IsSpeciesClosed m Cᶜ := by
  sorry

/-- **The dynamic program produces the extended species tree** (`sec2.3:extended`, Section 2.3). With
allowed clusters that contain all or none of the individuals of each species, a tree that
backtracking produces from all the individuals is the lift of a binary rooted species tree whose
clusters other than the root lift into `𝒞`, with the individuals of each species as a polytomy; its
value is the total weight of that species tree; and its unrooted tree is the extended tree of the
unrooted species tree, which removing the terminal branches maps back to it. -/
theorem IsMultiTraceback.exists_extend (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)} (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {H : Finset (Finset R)}
    (h : IsMultiTraceback w m 𝒞 univ H) :
    ∃ HS : Finset (Finset S), IsBinaryHierarchy HS ∧ (HS.erase univ).image (lift m) ⊆ 𝒞 ∧
      H = extendClusters HS m ∧ multiValue w m 𝒞 univ = ((dpWeight w m HS : ℝ) : WithBot ℝ) ∧
      unroot H = extend m (unroot HS) ∧ collapse m (unroot H) = unroot HS := by
  sorry

/-- **The recursion maximizes the total weight** (`sec2.3:dp`, Section 2.3, ASTRAL's recursion with
the two changes). Every binary rooted species tree whose clusters other than the root lift into `𝒞`
has total weight at most the value of the recursion at all the individuals. -/
theorem dpWeight_le_multiValue (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)}
    {HS : Finset (Finset S)} (hHS : IsBinaryHierarchy HS) (h𝒞 : (HS.erase univ).image (lift m) ⊆ 𝒞) :
    ((dpWeight w m HS : ℝ) : WithBot ℝ) ≤ multiValue w m 𝒞 univ := by
  sorry

/-- Backtracking can run: if some binary rooted species tree has its clusters other than the root
lifting into `𝒞`, then backtracking produces a tree from all the individuals. -/
theorem exists_isMultiTraceback (hm : Function.Surjective m) {w : QuartetTree R → ℝ}
    {𝒞 : Finset (Finset R)}
    {HS : Finset (Finset S)} (hHS : IsBinaryHierarchy HS) (h𝒞 : (HS.erase univ).image (lift m) ⊆ 𝒞) :
    ∃ H, IsMultiTraceback w m 𝒞 univ H := by
  sorry

/-! ### How often the recursion counts a quartet tree -/

/-- The total weight is the sum over the quartet trees of their weights, each counted once for
each cluster at which the dynamic program counts it. -/
theorem dpWeight_eq_sum (w : QuartetTree R → ℝ) (H : Finset (Finset S)) :
    dpWeight w m H = ∑ q, (#(dpAnchors m H q) : ℝ) * w q := by
  sorry

/-- **An important quartet is counted exactly twice** (`sec2.3:important-twice`, Section 2.3: "an
important quartet will be counted by the dynamic programming exactly twice, just like single
individual ASTRAL, because the constraints have no bearing on quartets with one individual from four
different species"): twice if the extended species tree displays it, and never otherwise. -/
theorem card_dpAnchors_of_four (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 4) :
    #(dpAnchors m H q) = if Displays (extend m (unroot H)) q then 2 else 0 := by
  sorry

/-- **Quartets of at most two species are never counted** (`sec2.3:le2-never`, Section 2.3: "A quartet
`Q` with individuals from two or one species (`|m(Q)| ≤ 2`) will always intersect with at most two of
sides of `X|Y|Z`, and thus, can never be counted by any `W(X|Y|Z)` calculation"). -/
theorem dpAnchors_of_le_two (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) ≤ 2) : dpAnchors m H q = ∅ := by
  sorry

/-- **A trivial quartet of three species is counted exactly once** (`sec2.3:three-once`,
`sec2.3:three-exists`, Section 2.3: for `Q = {a₁, a₂, b, c}` with `m(a₁) = m(a₂)`, "For any species
considered by the search space of the dynamic programming, there exist a tripartition … where `a₁`
and `a₂` belong to one side, `b` belongs to a different side, and `c` belongs to the third side … Note
that this is true for any tree that the dynamic programming could produce. Moreover, these quartets
will be counted only once"): the quartet tree `a₁a₂|bc` is counted at exactly one cluster of every
binary rooted species tree. -/
theorem card_dpAnchors_of_three (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ∃ B ∈ q.val, #(B.image m) = 1) : #(dpAnchors m H q) = 1 := by
  sorry

/-- The other resolutions of a quartet of three species, `a₁b|a₂c`, are never counted: the two
individuals of one species would lie in two parts. -/
theorem dpAnchors_of_three_of_not (hm : Function.Surjective m) {H : Finset (Finset S)}
    (hH : IsHierarchy H) {q : QuartetTree R} (hq : #(q.taxa.image m) = 3)
    (hB : ¬ ∃ B ∈ q.val, #(B.image m) = 1) : dpAnchors m H q = ∅ := by
  sorry

/-- **The total weight of a species tree** (Section 2.3, the cases above together): twice the weight
of the quartet trees of four species that the extended tree displays, plus the weight of the
quartet trees `a₁a₂|bc` of three species. -/
theorem dpWeight_eq (hm : Function.Surjective m) (w : QuartetTree R → ℝ) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) :
    dpWeight w m H =
      2 * (∑ q, if #(q.taxa.image m) = 4 ∧ Displays (extend m (unroot H)) q then w q else 0) +
        threeWeight m w := by
  sorry

/-- **The score from the total weight**: for gene trees on their leaf sets, twice the quartet score of
a binary species tree is the total weight that the dynamic program gives to any of its rootings,
plus twice its part on trivial quartets (which is the same for every species tree,
`trivialScore_eq`), minus the weight of the trivial quartets that the dynamic program counts. -/
theorem two_mul_quartetScore (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {H : Finset (Finset S)}
    (hH : IsBinaryHierarchy H) :
    2 * (quartetScore m L 𝒯 (unroot H) : ℝ) =
      dpWeight (geneWeight L 𝒯) m H + 2 * trivialScore m L 𝒯 (unroot H) -
        threeWeight m (geneWeight L 𝒯) := by
  sorry

/-! ### ASTRAL-multi optimizes the quartet score -/

/-- **Counting a trivial quartet does not matter** (`sec2.3:does-not-matter`, Section 2.3: "to find
the species tree that maximizes the score, it does not matter if we count a given trivial quartet,
as long as we either always count it or always ignore it"): two objectives that differ by a
quantity independent of the species tree have the same optima. -/
theorem isMax_iff_of_sub_const {ι : Type*} (p : ι → Prop) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ T, p T → f T = g T + c) {T : ι} (hT : p T) :
    (∀ T', p T' → f T' ≤ f T) ↔ ∀ T', p T' → g T' ≤ g T := by
  sorry

/-- **ASTRAL-multi optimizes the quartet score** (`sec2.3:optimizes`, Section 2.3: "the dynamic
programming, with two simple modifications, will optimize the quartet score correctly"). With
allowed clusters that contain all or none of the individuals of each species, closed under
complement, and holding the lifted bipartitions of some binary species tree, ASTRAL-multi returns a
tree, and every tree that it can return, whatever the rule for breaking ties, is the extended tree of
a binary species tree drawing its bipartitions from `𝒞` whose quartet score is the largest among
those trees; removing the terminal branches gives that species tree. -/
theorem dp_optimal (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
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

/-- **The value of the recursion is not the quartet score** (`sec2.3:not-score`, Section 2.3: "it will
not compute the correct quartet score because it fails to count some trivial quartets. To address
this, in the end, the score of the species tree is recomputed with a simple procedure that
explicitly counts trivial quartets"). For an output `U = T_ext`, the value of the recursion at all
the individuals is twice the quartet score of `T`, minus twice its part on trivial quartets, plus
the weight of the trivial quartets of three species that the recursion counts. -/
theorem dp_value (hm : Function.Surjective m) {k : ℕ} (L : Fin k → Finset R)
    (𝒯 : Fin k → Finset (Finset R)) (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {𝒞 : Finset (Finset R)}
    (h𝒞 : ∀ A ∈ 𝒞, IsSpeciesClosed m A) {U : Finset (Finset R)}
    (hU : IsMultiOutput (geneWeight L 𝒯) m 𝒞 U) {T : Finset (Finset S)} (hT : IsBinaryTree T)
    (hUT : U = extend m T) :
    multiValue (geneWeight L 𝒯) m 𝒞 univ =
      ((2 * (quartetScore m L 𝒯 T : ℝ) - 2 * trivialScore m L 𝒯 T +
        threeWeight m (geneWeight L 𝒯) : ℝ) : WithBot ℝ) := by
  sorry

/-- **The value of the recursion differs from twice the score** (`sec2.3:not-score`, Section 2.3).
On three species, one of them with two individuals, and one gene tree `a₁a₂|bc`, the only quartet is
trivial and agrees with the output, so the quartet score is `1`, while the recursion counts it once:
its value is `1`, not `2` (the single-individual relation between the two, Mirarab et al. 2014,
fails). -/
theorem exists_dp_value_ne :
    ∃ (m : Fin 4 → Fin 3) (L : Fin 1 → Finset (Fin 4)) (𝒯 : Fin 1 → Finset (Finset (Fin 4)))
      (𝒞 : Finset (Finset (Fin 4))) (U : Finset (Finset (Fin 4))) (T : Finset (Finset (Fin 3))),
      Function.Surjective m ∧ (∀ i, IsTreeOn (L i) (𝒯 i)) ∧ (∀ A ∈ 𝒞, IsSpeciesClosed m A) ∧
        (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) ∧ IsMultiOutput (geneWeight L 𝒯) m 𝒞 U ∧ IsBinaryTree T ∧
        U = extend m T ∧ quartetScore m L 𝒯 T = 1 ∧ multiValue (geneWeight L 𝒯) m 𝒞 univ = 1 := by
  sorry

end AstralMulti
