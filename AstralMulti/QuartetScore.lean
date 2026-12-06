module

public import AstralMulti.Extend

/-!
# The quartet score for multiple individuals, and trivial and important quartets

Rabiee, Sayyari, Mirarab 2019, Section 2.2. The input is a set `{t₁…t_k}` of unrooted gene trees,
"each labeled by `Rᵢ ⊆ R`". The quartet score of a species tree `T` is that of its extended tree:

  `Q(T) = ∑_{i=1}^k ∑_{{a,b,c,d} ⊆ Rᵢ} I(T_ext|{a,b,c,d}, tᵢ|{a,b,c,d})`     (2)

"where `I(t₁, t₂)` indicates if its arguments are topologically identical trees and `t|A` denotes
the tree `t` restricted to the set `A`". Quartets of individuals are trivial or important: "A quartet
`Q = {a,b,c,d}` is trivial if any gene tree reduced to `Q` either contradicts every extended
species tree or contradicts no extended species tree; in contrast, a gene tree resolution of an
important quartet matches some extended species trees and contradicts others." "It's easy to see
that a quartet `Q` is important if `|m(Q)| = 4`", and "all other quartets … are trivial".

## Conventions

* A gene tree is given by its leaf set `L i` and the sides of its splits `𝒯 i`, which are subsets
  of `L i` (`IsTreeOn`: they form an unrooted tree on `L i`).
* `topologyOn t Q`, the restriction `t|Q` to four taxa, is the set of the quartet trees on `Q` that
  `t` displays: one quartet tree when `t|Q` is resolved, none when it is unresolved. Two trees
  restricted to `Q` are topologically identical when these sets are equal.
* The extended species trees are those of the binary species trees (ASTRAL searches binary trees).
* `geneWeight L 𝒯 q` is the number of gene trees whose leaf set holds the taxa of the quartet tree
  `q` and that display it: the weights that the dynamic program sums (Section 2.3).
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

section Defs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `t|Q`: the quartet trees on the four taxa `Q` displayed by `t`. It has one element when `t|Q` is
resolved, and none when `t|Q` is unresolved. -/
def topologyOn (t : Finset (Finset X)) (Q : Finset X) : Finset (QuartetTree X) :=
  (treesOn Q).filter fun q => Displays t q

/-- The topologies that a tree can induce on four taxa `Q`: unresolved, or one of the three quartet
trees on `Q`. -/
def IsTopologyOn (Q : Finset X) (τ : Finset (QuartetTree X)) : Prop :=
  τ = ∅ ∨ ∃ q ∈ treesOn Q, τ = {q}

end Defs

/-- **The quartet score** (`eq:2`, Section 2.2, Eq. (2)) of the species tree `T` with respect to the
gene trees `𝒯` with leaf sets `L`: the number of pairs of a gene `i` and a set `Q ⊆ L i` of four
individuals on which the extended species tree and the gene tree are topologically identical. -/
def quartetScore (m : R → S) {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q => topologyOn (extend m T) Q = topologyOn (𝒯 i) Q)

/-- The part of the quartet score coming from the sets of four individuals of four species. -/
def importantScore (m : R → S) {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q =>
    #(Q.image m) = 4 ∧ topologyOn (extend m T) Q = topologyOn (𝒯 i) Q)

/-- The part of the quartet score coming from the sets of four individuals of at most three
species. -/
def trivialScore (m : R → S) {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) : ℕ :=
  ∑ i, #(((L i).powersetCard 4).filter fun Q =>
    #(Q.image m) ≤ 3 ∧ topologyOn (extend m T) Q = topologyOn (𝒯 i) Q)

/-- `w(q)`: the number of gene trees that have the four taxa of the quartet tree `q` and display it.
The dynamic program's weights `w(X|Y|Z)` sum it over the quartet trees associated to a
tripartition. -/
def geneWeight {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (q : QuartetTree R) : ℝ :=
  #(univ.filter fun i => q.taxa ⊆ L i ∧ Displays (𝒯 i) q)

/-- A trivial quartet (`def:trivial`, Section 2.2): every topology that a gene tree can induce on `Q`
contradicts every extended species tree, or contradicts none. -/
def IsTrivial (m : R → S) (Q : Finset R) : Prop :=
  ∀ τ, IsTopologyOn Q τ →
    (∀ T : Finset (Finset S), IsBinaryTree T → topologyOn (extend m T) Q ≠ τ) ∨
      ∀ T : Finset (Finset S), IsBinaryTree T → topologyOn (extend m T) Q = τ

/-- An important quartet (`def:important`, Section 2.2): some resolution of `Q` matches some extended
species trees and contradicts others. -/
def IsImportant (m : R → S) (Q : Finset R) : Prop :=
  ∃ q ∈ treesOn Q, (∃ T : Finset (Finset S), IsBinaryTree T ∧ topologyOn (extend m T) Q = {q}) ∧
    ∃ T : Finset (Finset S), IsBinaryTree T ∧ topologyOn (extend m T) Q ≠ {q}

variable (m : R → S)

/-! ### Trivial and important quartets -/

/-- **Quartets of four species are important** (`sec2.2:important`, Section 2.2: "It's easy to see
that a quartet `Q` is important if `|m(Q)| = 4`; i.e., if it includes at most a single individual
from any species"). -/
theorem isImportant_of_card_image {Q : Finset R} (hQ : #Q = 4) (hm : #(Q.image m) = 4) :
    IsImportant m Q := by
  sorry

/-- **Two individuals of one species and two of two others** (`sec2.2:trivial3`, Section 2.2: for
`|m(Q)| = 3`, "Any unrooted gene tree that puts `a` and `b` on one side of a quartet and `c` and `d` on
the other side will match every possible extended species tree. Similarly, every gene tree that
puts `a` and `b` on the opposite side of a quartet tree will contradict any possible extended species
tree"). Every extended tree restricted to `{a, b, c, d}` is the quartet tree `ab|cd`. -/
theorem topologyOn_extend_of_three {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (hab : m a = m b) (hca : m c ≠ m a) (hda : m d ≠ m a) (hcd : m c ≠ m d)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    topologyOn (extend m T) {a, b, c, d} = {quartetTree a b c d h} := by
  sorry

/-- **Two individuals of each of two species** (`sec2.2:trivial22`, Section 2.2: "A similar argument
carries if two individual are from one species and the other from a second species (`|m(Q)| = 2`;
e.g., `{1, 2, 5, 6}` in Fig. 1)"). Every extended tree restricted to `{a, b, c, d}` is `ab|cd`. -/
theorem topologyOn_extend_of_two_two {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (hab : m a = m b) (hcd : m c = m d) (hac : m a ≠ m c)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    topologyOn (extend m T) {a, b, c, d} = {quartetTree a b c d h} := by
  sorry

/-- **Three or four individuals of one species** (`sec2.2:unresolved`, Section 2.2: "Quartets that
include three (e.g., `{1, 2, 3, 5}` in Fig. 1) or four (e.g., `{1, 2, 3, 4}` in Fig. 1) individuals
from the same species will always be unresolved in any extended species tree"). -/
theorem topologyOn_extend_of_three_le {Q : Finset R} (hQ : #Q = 4) {s : S}
    (hs : 3 ≤ #(Q.filter fun r => m r = s)) (T : Finset (Finset S)) :
    topologyOn (extend m T) Q = ∅ := by
  sorry

/-- **The topology of an extended tree on a quartet of at most three species does not depend on
the species tree** (`sec2.2:trivial`, Section 2.2, the three cases above together). -/
theorem topologyOn_extend_eq_of_card_image_le {Q : Finset R} (hQ : #Q = 4)
    (hm : #(Q.image m) ≤ 3) {T T' : Finset (Finset S)} (hT : IsUnrootedTree T)
    (hT' : IsUnrootedTree T') :
    topologyOn (extend m T) Q = topologyOn (extend m T') Q := by
  sorry

/-- **All other quartets are trivial** (`sec2.2:trivial`, Section 2.2: "All other quartets (i.e., those
that include at least one species with multiple individuals) are trivial"). -/
theorem isTrivial_of_card_image_le {Q : Finset R} (hQ : #Q = 4) (hm : #(Q.image m) ≤ 3) :
    IsTrivial m Q := by
  sorry

/-- **Important quartets are exactly those of four species** (`sec2.2:important`, `sec2.2:trivial`,
Section 2.2). -/
theorem isImportant_iff {Q : Finset R} (hQ : #Q = 4) : IsImportant m Q ↔ #(Q.image m) = 4 := by
  sorry

/-- **Trivial quartets are exactly those of at most three species** (`sec2.2:trivial`,
`sec2.2:important`, Section 2.2). -/
theorem isTrivial_iff {Q : Finset R} (hQ : #Q = 4) : IsTrivial m Q ↔ #(Q.image m) ≤ 3 := by
  sorry

/-! ### Trivial quartets are inconsequential -/

/-- The quartet score is the sum of its parts on important and on trivial quartets. -/
theorem quartetScore_eq_add {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) :
    quartetScore m L 𝒯 T = importantScore m L 𝒯 T + trivialScore m L 𝒯 T := by
  sorry

/-- The part of the score on trivial quartets is the same for every species tree. -/
theorem trivialScore_eq {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    {T T' : Finset (Finset S)} (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') :
    trivialScore m L 𝒯 T = trivialScore m L 𝒯 T' := by
  sorry

/-- **Trivial quartets are inconsequential** (`sec2.2:inconsequential`, Section 2.2: "trivial quartets
are inconsequential in the choice of the species tree"): the difference of the scores of two
species trees is the difference of their parts on important quartets. -/
theorem quartetScore_sub {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    {T T' : Finset (Finset S)} (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') :
    (quartetScore m L 𝒯 T : ℤ) - quartetScore m L 𝒯 T' =
      (importantScore m L 𝒯 T : ℤ) - importantScore m L 𝒯 T' := by
  sorry

/-- **The important part, through the weights.** On a set of four individuals of four species, the
extended tree of a binary species tree displays one quartet tree, and a gene tree agrees with it
when it displays that quartet tree; so the important part of the score is the total weight of the
quartet trees of four species that the extended tree displays. -/
theorem importantScore_eq_sum {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    (importantScore m L 𝒯 T : ℝ) =
      ∑ q, if #(q.taxa.image m) = 4 ∧ Displays (extend m T) q then geneWeight L 𝒯 q else 0 := by
  sorry

end AstralMulti
