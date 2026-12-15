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
individuals on which the extended species tree and the gene tree are topologically identical.
Two unresolved restrictions are topologically identical, so on a set with three or four individuals
of one species, which every extended tree leaves unresolved, Eq. (2) counts the gene trees that
leave it unresolved too; Section 2.1 counts only the quartet trees that both trees induce. The two
readings differ by a quantity that does not depend on the species tree. -/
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

/-! ### The sides of an extended tree on four individuals -/

/-- A binary tree is an unrooted tree. -/
private theorem qs_isUnrootedTree {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    IsUnrootedTree T := by
  obtain ⟨H, hH, rfl, -⟩ := hT
  exact ⟨H, hH, rfl⟩

omit [Fintype S] in
/-- A side of an extended tree that meets the taxa of a quartet tree in one of its cherries
contains all or none of the individuals of each species: the sides `{r}` and `R - {r}` meet four
taxa in one or three of them. -/
private theorem qs_exists_speciesClosed_of_displays {T : Finset (Finset S)} {q : QuartetTree R}
    (h : Displays (extend m T) q) : ∃ A, IsSpeciesClosed m A ∧ A ∩ q.taxa ∈ q.val := by
  obtain ⟨A, hA, hAq⟩ := h
  have hc := q.card_of_mem hAq
  have hq4 := q.card_taxa
  obtain ⟨-, ⟨B, -, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
  · exact ⟨lift m B, isSpeciesClosed_lift m B, hAq⟩
  · have : #({r} ∩ q.taxa) ≤ 1 := (card_le_card inter_subset_left).trans (card_singleton r).le
    omega
  · have hsub : q.taxa.erase r ⊆ {r}ᶜ ∩ q.taxa := fun x hx => by
      rw [mem_erase] at hx
      exact mem_inter.2 ⟨mem_compl.2 fun h' => hx.1 (mem_singleton.1 h'), hx.2⟩
    have := (pred_card_le_card_erase (s := q.taxa) (a := r)).trans (card_le_card hsub)
    omega

omit [Fintype S] in
/-- A species-closed set that contains `x` and meets `Q` in at most two individuals, among which `x`
and another individual `y` of the species of `x`, meets `Q` in the individuals of that species. -/
private theorem qs_inter_eq_of_speciesClosed {A Q : Finset R} (hA : IsSpeciesClosed m A)
    {x y : R} (hxA : x ∈ A) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) (hm : m x = m y)
    (h2 : #(A ∩ Q) ≤ 2) : A ∩ Q = Q ∩ lift m {m x} := by
  symm
  refine eq_of_subset_of_card_le (fun z hz => ?_) (h2.trans ?_)
  · obtain ⟨hzQ, hz⟩ := mem_inter.1 hz
    rw [mem_lift, mem_singleton] at hz
    exact mem_inter.2 ⟨hA x z hz.symm hxA, hzQ⟩
  · have hsub : ({x, y} : Finset R) ⊆ Q ∩ lift m {m x} := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_inter.2 ⟨hx, by simp⟩
      · rw [mem_singleton.1 hz]
        exact mem_inter.2 ⟨hy, by simp [hm]⟩
    exact (card_pair hxy).symm.le.trans (card_le_card hsub)

/-- **On four individuals of at most three species, an extended tree displays a quartet tree exactly
when one of its cherries is the set of the individuals of one species among the four.** Two of the
four individuals are of one species, and a species-closed side keeps them together; conversely, the
side `m⁻¹(s)` of the edge above the polytomy of `s` is in every extended tree. -/
private theorem qs_displays_extend_iff {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    {Q : Finset R} (hm : #(Q.image m) ≤ 3) {q : QuartetTree R} (hq : q.taxa = Q) :
    Displays (extend m T) q ↔ ∃ B ∈ q.val, ∃ s, Q ∩ lift m {s} = B := by
  have hQ4 : #Q = 4 := hq ▸ q.card_taxa
  constructor
  · intro h
    obtain ⟨A, hA, hAq⟩ := qs_exists_speciesClosed_of_displays m h
    rw [hq] at hAq
    have hc := q.card_of_mem hAq
    obtain ⟨x, hx, y, hy, hxy, hmxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (t := Q.image m) (by omega) (f := m) (fun z hz => mem_image_of_mem m hz)
    by_cases hxA : x ∈ A
    · exact ⟨A ∩ Q, hAq, m x,
        (qs_inter_eq_of_speciesClosed m hA hxA hx hy hxy hmxy (by omega)).symm⟩
    · have hsd := q.sdiff_mem (hq ▸ hAq)
      rw [hq] at hsd
      have he : Q \ (A ∩ Q) = Aᶜ ∩ Q := by
        ext z
        simp only [mem_sdiff, mem_inter, mem_compl]
        tauto
      have hc' := q.card_of_mem hsd
      rw [he] at hsd hc'
      exact ⟨Aᶜ ∩ Q, hsd, m x, (qs_inter_eq_of_speciesClosed m hA.compl (mem_compl.2 hxA) hx hy
        hxy hmxy (by omega)).symm⟩
  · rintro ⟨B, hB, s, hBs⟩
    have hc := q.card_of_mem hB
    have hBQ : B ⊆ Q := hq ▸ q.subset_taxa hB
    obtain ⟨z, hz⟩ : (Q \ B).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hBQ]
      omega
    obtain ⟨hzQ, hzB⟩ := mem_sdiff.1 hz
    have hzs : m z ≠ s := fun h => hzB (hBs ▸ mem_inter.2 ⟨hzQ, by simp [h]⟩)
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #B by omega)
    have hxs : m x = s := by
      have := (mem_inter.1 (hBs ▸ hx : x ∈ Q ∩ lift m {s})).2
      rwa [mem_lift, mem_singleton] at this
    have hS : 2 ≤ Fintype.card S := by
      have : 1 < Fintype.card S := Fintype.one_lt_card_iff.2 ⟨m z, s, hzs⟩
      omega
    refine ⟨lift m {s}, (mem_extend m).2 ⟨⟨⟨x, by simp [hxs]⟩, fun hu => ?_⟩,
      Or.inl ⟨{s}, (hT.isSplitFamily hS).singleton_mem s, rfl⟩⟩, ?_⟩
    · have : z ∈ lift m {s} := hu ▸ mem_univ z
      rw [mem_lift, mem_singleton] at this
      exact hzs this
    · rwa [hq, inter_comm, hBs]

/-- On four individuals of which only `a` and `b` share a species, every extended tree restricts to
`ab|cd`. -/
private theorem qs_topologyOn_extend_pair {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (hab : m a = m b) (hca : m c ≠ m a) (hda : m d ≠ m a)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    topologyOn (extend m T) {a, b, c, d} = {quartetTree a b c d h} := by
  obtain ⟨hab', -, -, -, -, hcd'⟩ := Finset.ne_of_card_four h
  have hm : #(({a, b, c, d} : Finset R).image m) ≤ 3 := by
    rw [image_insert, image_insert, image_insert, image_singleton, hab, insert_idem]
    exact card_le_three
  -- a cherry made of the individuals of one species is `{a, b}` or `{c, d}`
  have key : ∀ B : Finset R, #B = 2 → B ⊆ {a, b, c, d} →
      (∃ s, ({a, b, c, d} : Finset R) ∩ lift m {s} = B) → B = {a, b} ∨ B = {c, d} := by
    rintro B hB2 hBQ ⟨s, hs⟩
    have hmem : ∀ z, z ∈ B ↔ z ∈ ({a, b, c, d} : Finset R) ∧ m z = s := fun z => by
      rw [← hs, mem_inter, mem_lift, mem_singleton]
    by_cases ha : a ∈ B
    · left
      have hb : b ∈ B := (hmem b).2 ⟨by simp, hab ▸ ((hmem a).1 ha).2⟩
      symm
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hB2, card_pair hab'])
      rcases mem_insert.1 hz with rfl | hz
      · exact ha
      · rw [mem_singleton.1 hz]
        exact hb
    · right
      have hb : b ∉ B := fun hb => ha ((hmem a).2 ⟨by simp, hab ▸ ((hmem b).1 hb).2⟩)
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hB2, card_pair hcd'])
      have := hBQ hz
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | h' | h'
      · exact absurd hz ha
      · exact absurd hz hb
      · exact Or.inl h'
      · exact Or.inr h'
  ext q
  simp only [topologyOn, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hq, hd⟩
    have hqt := mem_treesOn.1 hq
    obtain ⟨B, hB, hBs⟩ := (qs_displays_extend_iff m hT hm hqt).1 hd
    have hBQ : B ⊆ {a, b, c, d} := hqt ▸ q.subset_taxa hB
    rcases key B (q.card_of_mem hB) hBQ hBs with rfl | rfl
    · exact QuartetTree.eq_of_taxa_eq_of_mem (by rw [hqt, quartetTree_taxa]) hB (by simp)
    · exact QuartetTree.eq_of_taxa_eq_of_mem (by rw [hqt, quartetTree_taxa]) hB (by simp)
  · rintro rfl
    refine ⟨mem_treesOn.2 (quartetTree_taxa a b c d h), (qs_displays_extend_iff m hT hm
      (quartetTree_taxa a b c d h)).2 ⟨{a, b}, by simp, m a, ?_⟩⟩
    ext z
    simp only [mem_inter, mem_insert, mem_singleton, mem_lift]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hz hca
      · exact absurd hz hda
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩

/-- On four individuals of four species, the extended tree of a species tree displays at most one
quartet tree, as the species tree does on their species. -/
private theorem qs_displays_extend_unique {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    {q q' : QuartetTree R} (h : #(q.taxa.image m) = 4) (htaxa : q.taxa = q'.taxa)
    (hq : Displays (extend m T) q) (hq' : Displays (extend m T) q') : q = q' := by
  have h' : #(q'.taxa.image m) = 4 := htaxa ▸ h
  rw [displays_extend_iff h] at hq
  rw [displays_extend_iff h'] at hq'
  have := hT.displays_unique hq hq' (by rw [taxa_speciesQuartet h, taxa_speciesQuartet h', htaxa])
  exact speciesQuartet_injOn h htaxa (congrArg Subtype.val this)

/-- On four individuals of four species, the extended tree of a binary species tree displays a
quartet tree. -/
private theorem qs_exists_displays_extend {T : Finset (Finset S)} (hT : IsBinaryTree T)
    {Q : Finset R} (hQ : #Q = 4) (hm : #(Q.image m) = 4) :
    ∃ q ∈ treesOn Q, Displays (extend m T) q := by
  obtain ⟨p, hp, hpT⟩ := hT.exists_displays hm
  obtain ⟨q, hq, hqp⟩ := exists_speciesQuartet_eq hQ hm p (mem_treesOn.1 hp)
  have hq4 : #(q.taxa.image m) = 4 := by rw [mem_treesOn.1 hq]; exact hm
  refine ⟨q, hq, (displays_extend_iff hq4).2 ?_⟩
  have : (⟨speciesQuartet m q, isQuartetTree_speciesQuartet hq4⟩ : QuartetTree S) = p :=
    Subtype.ext hqp
  rwa [this]

/-- On four individuals of four species, an extended tree that displays `q` restricts to `q`. -/
private theorem qs_topologyOn_extend_eq_singleton {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    {Q : Finset R} (hm : #(Q.image m) = 4) {q : QuartetTree R} (hq : q ∈ treesOn Q)
    (hd : Displays (extend m T) q) : topologyOn (extend m T) Q = {q} := by
  have hqt := mem_treesOn.1 hq
  ext q'
  simp only [topologyOn, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hq', hd'⟩
    exact qs_displays_extend_unique m hT (hqt ▸ hm : #(q.taxa.image m) = 4)
      (hqt.trans (mem_treesOn.1 hq').symm) hd hd' |>.symm
  · rintro rfl
    exact ⟨hq, hd⟩

/-! ### Trivial and important quartets -/

/-- **Quartets of four species are important** (`sec2.2:important`, Section 2.2: "It's easy to see
that a quartet `Q` is important if `|m(Q)| = 4`; i.e., if it includes at most a single individual
from any species"). -/
theorem isImportant_of_card_image {Q : Finset R} (hQ : #Q = 4) (hm : #(Q.image m) = 4) :
    IsImportant m Q := by
  -- a quartet tree `p` on the four species, and the quartet tree `q` on `Q` above it
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #(treesOn (Q.image m)) by rw [card_treesOn hm]; omega)
  obtain ⟨q, hq, hqp⟩ := exists_speciesQuartet_eq hQ hm p (mem_treesOn.1 hp)
  have hq4 : #(q.taxa.image m) = 4 := by rw [mem_treesOn.1 hq]; exact hm
  have hqp' : (⟨speciesQuartet m q, isQuartetTree_speciesQuartet hq4⟩ : QuartetTree S) = p :=
    Subtype.ext hqp
  refine ⟨q, hq, ?_, ?_⟩
  · -- a binary species tree displaying `p` has an extended tree restricting to `q`
    obtain ⟨T₁, hT₁, hd⟩ := exists_isBinaryTree_displays p
    refine ⟨T₁, hT₁, qs_topologyOn_extend_eq_singleton m (qs_isUnrootedTree hT₁) hm hq ?_⟩
    rw [displays_extend_iff hq4, hqp']
    exact hd
  · -- a binary species tree displaying an alternative `p'` of `p` does not display `p`
    obtain ⟨p', hp'⟩ := card_pos.1 (show 0 < #p.alternatives by rw [p.card_alternatives]; omega)
    obtain ⟨hp't, hp'p⟩ := QuartetTree.mem_alternatives.1 hp'
    obtain ⟨T₂, hT₂, hd⟩ := exists_isBinaryTree_displays p'
    refine ⟨T₂, hT₂, fun he => hp'p ?_⟩
    have hdq : Displays (extend m T₂) q := (mem_filter.1 (he ▸ mem_singleton_self q)).2
    rw [displays_extend_iff hq4, hqp'] at hdq
    exact (qs_isUnrootedTree hT₂).displays_unique hd hdq hp't

/-- **Two individuals of one species and two of two others** (`sec2.2:trivial3`, Section 2.2: for
`|m(Q)| = 3`, "Any unrooted gene tree that puts `a` and `b` on one side of a quartet and `c` and `d` on
the other side will match every possible extended species tree. Similarly, every gene tree that
puts `a` and `b` on the opposite side of a quartet tree will contradict any possible extended species
tree"). Every extended tree restricted to `{a, b, c, d}` is the quartet tree `ab|cd`. -/
theorem topologyOn_extend_of_three {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (hab : m a = m b) (hca : m c ≠ m a) (hda : m d ≠ m a)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    topologyOn (extend m T) {a, b, c, d} = {quartetTree a b c d h} := by
  exact qs_topologyOn_extend_pair m h hab hca hda hT

/-- **Two individuals of each of two species** (`sec2.2:trivial22`, Section 2.2: "A similar argument
carries if two individual are from one species and the other from a second species (`|m(Q)| = 2`;
e.g., `{1, 2, 5, 6}` in Fig. 1)"). Every extended tree restricted to `{a, b, c, d}` is `ab|cd`. -/
theorem topologyOn_extend_of_two_two {a b c d : R} (h : #({a, b, c, d} : Finset R) = 4)
    (hab : m a = m b) (hcd : m c = m d) (hac : m a ≠ m c)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) :
    topologyOn (extend m T) {a, b, c, d} = {quartetTree a b c d h} := by
  exact qs_topologyOn_extend_pair m h hab hac.symm (fun h' => hac (hcd.trans h').symm) hT

omit [Fintype S] in
/-- **Three or four individuals of one species** (`sec2.2:unresolved`, Section 2.2: "Quartets that
include three (e.g., `{1, 2, 3, 5}` in Fig. 1) or four (e.g., `{1, 2, 3, 4}` in Fig. 1) individuals
from the same species will always be unresolved in any extended species tree"). -/
theorem topologyOn_extend_of_three_le {Q : Finset R} (hQ : #Q = 4) {s : S}
    (hs : 3 ≤ #(Q.filter fun r => m r = s)) (T : Finset (Finset S)) :
    topologyOn (extend m T) Q = ∅ := by
  refine filter_eq_empty_iff.2 fun q hq hd => ?_
  have hqt := mem_treesOn.1 hq
  obtain ⟨A, hA, hAq⟩ := qs_exists_speciesClosed_of_displays m hd
  rw [hqt] at hAq
  have hc := q.card_of_mem hAq
  -- the individuals of `s` in `Q` are all in `A`, or none is
  set F := Q.filter fun r => m r = s with hF
  by_cases hin : ∃ r ∈ F, r ∈ A
  · obtain ⟨r, hrF, hrA⟩ := hin
    have hsub : F ⊆ A ∩ Q := fun r' hr' => by
      obtain ⟨hr'Q, hr's⟩ := mem_filter.1 hr'
      exact mem_inter.2 ⟨hA r r' ((mem_filter.1 hrF).2.trans hr's.symm) hrA, hr'Q⟩
    have := card_le_card hsub
    omega
  · simp only [not_exists, not_and] at hin
    have hsub : A ∩ Q ⊆ Q \ F := fun r hr => by
      obtain ⟨hrA, hrQ⟩ := mem_inter.1 hr
      exact mem_sdiff.2 ⟨hrQ, fun hrF => hin r hrF hrA⟩
    have := card_le_card hsub
    rw [card_sdiff_of_subset (show F ⊆ Q from filter_subset _ _)] at this
    omega

/-- **The topology of an extended tree on a quartet of at most three species does not depend on
the species tree** (`sec2.2:trivial`, Section 2.2, the three cases above together). -/
theorem topologyOn_extend_eq_of_card_image_le {Q : Finset R} (hQ : #Q = 4)
    (hm : #(Q.image m) ≤ 3) {T T' : Finset (Finset S)} (hT : IsUnrootedTree T)
    (hT' : IsUnrootedTree T') :
    topologyOn (extend m T) Q = topologyOn (extend m T') Q := by
  -- three or four individuals of one species: unresolved in every extended tree
  by_cases h3 : ∃ s, 3 ≤ #(Q.filter fun r => m r = s)
  · obtain ⟨s, hs⟩ := h3
    rw [topologyOn_extend_of_three_le m hQ hs T, topologyOn_extend_of_three_le m hQ hs T']
  push Not at h3
  -- otherwise two individuals `a, b` of one species, and two others `c, d` of other species
  obtain ⟨a, ha, b, hb, hab, hmab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Q.image m) (by omega) (fun r hr => mem_image_of_mem m hr)
  have hsub : ({a, b} : Finset R) ⊆ Q := by
    intro r hr
    rcases mem_insert.1 hr with rfl | hr
    · exact ha
    · rw [mem_singleton.1 hr]; exact hb
  have hcard : #(Q \ {a, b}) = 2 := by
    rw [card_sdiff_of_subset hsub, hQ, card_pair hab]
  obtain ⟨c, d, hcd, hcdQ⟩ := card_eq_two.1 hcard
  have hc : c ∈ Q \ {a, b} := by rw [hcdQ]; simp
  have hd : d ∈ Q \ {a, b} := by rw [hcdQ]; simp
  have hQeq : Q = {a, b, c, d} := by
    rw [← union_sdiff_of_subset hsub, hcdQ]
    ext r
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have h4 : #({a, b, c, d} : Finset R) = 4 := hQeq ▸ hQ
  -- the other two are not of the species of `a` and `b`
  have hnot : ∀ e ∈ Q \ {a, b}, m e ≠ m a := by
    intro e he hme
    have hsub3 : ({a, b, e} : Finset R) ⊆ Q.filter fun r => m r = m a := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact mem_filter.2 ⟨ha, rfl⟩
      · exact mem_filter.2 ⟨hb, hmab.symm⟩
      · exact mem_filter.2 ⟨(mem_sdiff.1 he).1, hme⟩
    have heab : e ∉ ({a, b} : Finset R) := (mem_sdiff.1 he).2
    have h3' : #({a, b, e} : Finset R) = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · intro h; exact heab (by rw [h]; simp)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hab, fun h => heab (by rw [← h]; simp)⟩
    have := card_le_card hsub3
    have := h3 (m a)
    omega
  have hca := hnot c hc
  have hda := hnot d hd
  rw [hQeq]
  by_cases hmcd : m c = m d
  · -- two individuals of each of two species
    rw [topologyOn_extend_of_two_two m h4 hmab hmcd (fun h => hca h.symm) hT,
      topologyOn_extend_of_two_two m h4 hmab hmcd (fun h => hca h.symm) hT']
  · -- two individuals of one species and two of two others
    rw [topologyOn_extend_of_three m h4 hmab hca hda hT,
      topologyOn_extend_of_three m h4 hmab hca hda hT']

/-- **All other quartets are trivial** (`sec2.2:trivial`, Section 2.2: "All other quartets (i.e., those
that include at least one species with multiple individuals) are trivial"). -/
theorem isTrivial_of_card_image_le {Q : Finset R} (hQ : #Q = 4) (hm : #(Q.image m) ≤ 3) :
    IsTrivial m Q := by
  intro τ _
  by_cases h : ∃ T : Finset (Finset S), IsBinaryTree T ∧ topologyOn (extend m T) Q = τ
  · obtain ⟨T, hT, rfl⟩ := h
    exact Or.inr fun T' hT' =>
      topologyOn_extend_eq_of_card_image_le m hQ hm (qs_isUnrootedTree hT')
        (qs_isUnrootedTree hT)
  · exact Or.inl fun T hT he => h ⟨T, hT, he⟩

/-- **Important quartets are exactly those of four species** (`sec2.2:classification`, Section
2.2: a quartet "is important if `|m(Q)| = 4`" and "All other quartets … are trivial"). -/
theorem isImportant_iff {Q : Finset R} (hQ : #Q = 4) : IsImportant m Q ↔ #(Q.image m) = 4 := by
  refine ⟨fun h => ?_, isImportant_of_card_image m hQ⟩
  by_contra hne
  have hm : #(Q.image m) ≤ 3 := by
    have := card_image_le (s := Q) (f := m)
    omega
  obtain ⟨q, -, ⟨T₁, hT₁, h₁⟩, T₂, hT₂, h₂⟩ := h
  exact h₂ ((topologyOn_extend_eq_of_card_image_le m hQ hm (qs_isUnrootedTree hT₂)
    (qs_isUnrootedTree hT₁)).trans h₁)

/-- **Trivial quartets are exactly those of at most three species** (`sec2.2:classification`,
Section 2.2). -/
theorem isTrivial_iff {Q : Finset R} (hQ : #Q = 4) : IsTrivial m Q ↔ #(Q.image m) ≤ 3 := by
  refine ⟨fun h => ?_, isTrivial_of_card_image_le m hQ⟩
  by_contra hne
  have hm : #(Q.image m) = 4 := by
    have := card_image_le (s := Q) (f := m)
    omega
  obtain ⟨q, hq, ⟨T₁, hT₁, h₁⟩, T₂, hT₂, h₂⟩ := isImportant_of_card_image m hQ hm
  rcases h {q} (Or.inr ⟨q, hq, rfl⟩) with h' | h'
  · exact h' T₁ hT₁ h₁
  · exact h₂ (h' T₂ hT₂)

/-! ### Trivial quartets are inconsequential -/

omit [Fintype S] in
/-- The quartet score is the sum of its parts on important and on trivial quartets. -/
theorem quartetScore_eq_add {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (T : Finset (Finset S)) :
    quartetScore m L 𝒯 T = importantScore m L 𝒯 T + trivialScore m L 𝒯 T := by
  unfold quartetScore importantScore trivialScore
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun Q hQ => ?_
  have hle : #(Q.image m) ≤ 4 := (mem_powersetCard.1 hQ).2 ▸ card_image_le
  by_cases h4 : #(Q.image m) = 4
  · have h3 : ¬ #(Q.image m) ≤ 3 := by omega
    simp [h4]
  · have h3 : #(Q.image m) ≤ 3 := by omega
    simp [h4, h3]

/-- The part of the score on trivial quartets is the same for every species tree. -/
theorem trivialScore_eq {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    {T T' : Finset (Finset S)} (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') :
    trivialScore m L 𝒯 T = trivialScore m L 𝒯 T' := by
  unfold trivialScore
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine filter_congr fun Q hQ => and_congr_right fun hm => ?_
  rw [topologyOn_extend_eq_of_card_image_le m (mem_powersetCard.1 hQ).2 hm hT hT']

/-- **Trivial quartets are inconsequential** (`sec2.2:inconsequential`, Section 2.2: "trivial quartets
are inconsequential in the choice of the species tree"): the difference of the scores of two
species trees is the difference of their parts on important quartets. -/
theorem quartetScore_sub {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    {T T' : Finset (Finset S)} (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') :
    (quartetScore m L 𝒯 T : ℤ) - quartetScore m L 𝒯 T' =
      (importantScore m L 𝒯 T : ℤ) - importantScore m L 𝒯 T' := by
  rw [quartetScore_eq_add, quartetScore_eq_add, trivialScore_eq m L 𝒯 hT hT']
  push_cast
  ring

/-- **The important part, through the weights.** On a set of four individuals of four species, the
extended tree of a binary species tree displays one quartet tree, and a gene tree agrees with it
when it displays that quartet tree; so the important part of the score is the total weight of the
quartet trees of four species that the extended tree displays. -/
theorem importantScore_eq_sum {k : ℕ} (L : Fin k → Finset R) (𝒯 : Fin k → Finset (Finset R))
    (h𝒯 : ∀ i, IsTreeOn (L i) (𝒯 i)) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    (importantScore m L 𝒯 T : ℝ) =
      ∑ q, if #(q.taxa.image m) = 4 ∧ Displays (extend m T) q then geneWeight L 𝒯 q else 0 := by
  have hU := qs_isUnrootedTree hT
  -- for each gene, the agreeing sets of four individuals of four species are the taxa of the
  -- quartet trees of four species displayed by both trees
  have key : ∀ i, #(((L i).powersetCard 4).filter fun Q =>
      #(Q.image m) = 4 ∧ topologyOn (extend m T) Q = topologyOn (𝒯 i) Q) =
      #(univ.filter fun q : QuartetTree R => (#(q.taxa.image m) = 4 ∧ Displays (extend m T) q) ∧
        q.taxa ⊆ L i ∧ Displays (𝒯 i) q) := by
    intro i
    symm
    refine card_bij (fun q _ => q.taxa) ?_ ?_ ?_
    · intro q hq
      obtain ⟨⟨h4, hd⟩, hL, hdi⟩ := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨hL, q.card_taxa⟩, h4, ?_⟩
      rw [qs_topologyOn_extend_eq_singleton m hU h4 (mem_treesOn.2 rfl) hd]
      ext q'
      simp only [topologyOn, mem_filter, mem_singleton, mem_treesOn]
      constructor
      · rintro rfl
        exact ⟨rfl, hdi⟩
      · rintro ⟨ht, hd'⟩
        exact ((h𝒯 i).displays_unique hL hdi hd' ht.symm).symm
    · intro q hq q' hq' he
      exact qs_displays_extend_unique m hU (mem_filter.1 hq).2.1.1 he (mem_filter.1 hq).2.1.2
        (mem_filter.1 hq').2.1.2
    · intro Q hQ
      obtain ⟨hQL, h4⟩ := mem_powersetCard.1 (mem_filter.1 hQ).1
      obtain ⟨hm, htop⟩ := (mem_filter.1 hQ).2
      obtain ⟨q, hq, hd⟩ := qs_exists_displays_extend m hT h4 hm
      have hqt := mem_treesOn.1 hq
      have hdi : q ∈ topologyOn (𝒯 i) Q := htop ▸ mem_filter.2 ⟨hq, hd⟩
      exact ⟨q, mem_filter.2 ⟨mem_univ _, ⟨hqt ▸ hm, hd⟩, hqt ▸ hQL, (mem_filter.1 hdi).2⟩, hqt⟩
  unfold importantScore geneWeight
  push_cast
  simp_rw [key, natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : #(q.taxa.image m) = 4 ∧ Displays (extend m T) q
  · simp only [h, true_and, ite_true]
  · simp only [h, false_and, ite_false, sum_const_zero]

end AstralMulti
