module

public import AstralMulti.QuartetScore
public import AstralMulti.External.SayyariMirarab2016.BranchLength

/-!
# Branch lengths of the terminal branches

Rabiee, Sayyari, Mirarab 2019, Section 2.5. "One benefit of having multi-individual datasets is
that the branch length for terminal branches can also be computed because terminal branches are
internal branches in the extended species tree." ASTRAL estimates "the ML branch length as
`-ln (3/2)(1 - ∑ qᵢ / k)`; here, `qᵢ` is the fraction of quartets defined 'around' the branch of
interest that agree with the species tree topology in gene tree `tᵢ`". "For the terminal branch `B`
corresponding to the species `s` in the unrooted extended species tree, let `X` and `Y` be the two
sides of the opposite sides of the branch `B` (see Fig. 1). There are `(d choose 2)(|X| choose 1)
(|Y| choose 1)` quartets such that the length of the quartet tree correspond exactly to the length of
`B`." Then: "For each individual `i`, we create a quadripartition of leaves:
`{i} | m⁻¹(s) - {i} | X | Y`. … This will require only `d` calculations per terminal branch; at the
end, we have counted each quartet exactly `d` times, so we divide the sum by `d`."

Each quartet around `B` lies in exactly two of the `d` quadripartitions, those of its two
individuals of `s`, not in `d` of them (`card_filter_mem_quadQuartets`, `not_forall_card_eq_d`).
Dividing by `d` the sum of the `d` proportions of agreeing quartets (each over the `(d - 1)|X||Y|`
quartets of its quadripartition) does give the proportion over the quartets around `B`
(`average_quadQuartets`).

## Conventions

* `D = m⁻¹(s)` is the set of the `d` individuals of `s`; the node of the species tree adjacent to the
  leaf `s` has the vertex partition `{{s}, A, B}`, and `X = m⁻¹(A)`, `Y = m⁻¹(B)`.
* A quartet around the semi-terminal branch has two individuals of `D`, one of `X` and one of `Y`.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics Real
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- The sets of four individuals around the semi-terminal branch of `D` with opposite sides `X` and
`Y`: two individuals of `D`, one of `X`, one of `Y`. -/
def aroundQuartets (D X Y : Finset R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q => #(Q ∩ D) = 2 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

/-- The sets of four individuals around the quadripartition `{i} | D - {i} | X | Y`: `i`, one other
individual of `D`, one of `X`, one of `Y`. -/
def quadQuartets (D X Y : Finset R) (i : R) : Finset (Finset R) :=
  (univ.powersetCard 4).filter fun Q =>
    i ∈ Q ∧ #(Q ∩ D.erase i) = 1 ∧ #(Q ∩ X) = 1 ∧ #(Q ∩ Y) = 1

omit [Fintype R] in
/-- A union of subsets of four pairwise disjoint sets meets each of them in its own part, and its
size is the sum of the sizes of the parts. -/
private theorem bl_union_inter {P₁ P₂ P₃ P₄ A B C E : Finset R} (h₁ : P₁ ⊆ A) (h₂ : P₂ ⊆ B)
    (h₃ : P₃ ⊆ C) (h₄ : P₄ ⊆ E) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBE : Disjoint B E) (hCE : Disjoint C E) :
    (P₁ ∪ P₂ ∪ P₃ ∪ P₄) ∩ A = P₁ ∧ (P₁ ∪ P₂ ∪ P₃ ∪ P₄) ∩ B = P₂ ∧
      (P₁ ∪ P₂ ∪ P₃ ∪ P₄) ∩ C = P₃ ∧ (P₁ ∪ P₂ ∪ P₃ ∪ P₄) ∩ E = P₄ ∧
      #(P₁ ∪ P₂ ∪ P₃ ∪ P₄) = #P₁ + #P₂ + #P₃ + #P₄ := by
  have hcard : #(P₁ ∪ P₂ ∪ P₃ ∪ P₄) = #P₁ + #P₂ + #P₃ + #P₄ := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · exact hAB.mono h₁ h₂
    · exact disjoint_union_left.2 ⟨hAC.mono h₁ h₃, hBC.mono h₂ h₃⟩
    · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hAE.mono h₁ h₄, hBE.mono h₂ h₄⟩,
        hCE.mono h₃ h₄⟩
  refine ⟨?_, ?_, ?_, ?_, hcard⟩
  · ext x
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAB h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAC h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAE h
    have := @h₁ x; have := @h₂ x; have := @h₃ x; have := @h₄ x
    simp only [mem_inter, mem_union]
    tauto
  · ext x
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAB h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hBC h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hBE h
    have := @h₁ x; have := @h₂ x; have := @h₃ x; have := @h₄ x
    simp only [mem_inter, mem_union]
    tauto
  · ext x
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAC h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hBC h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hCE h
    have := @h₁ x; have := @h₂ x; have := @h₃ x; have := @h₄ x
    simp only [mem_inter, mem_union]
    tauto
  · ext x
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hAE h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hBE h
    have : x ∈ _ → x ∉ _ := fun h => disjoint_left.1 hCE h
    have := @h₁ x; have := @h₂ x; have := @h₃ x; have := @h₄ x
    simp only [mem_inter, mem_union]
    tauto

/-- The sets with `a`, `b`, `c`, `e` elements in four pairwise disjoint sets `A`, `B`, `C`, `E`, and
no other element: `(|A| choose a)(|B| choose b)(|C| choose c)(|E| choose e)` of them. -/
private theorem bl_card_filter_inter {A B C E : Finset R} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hAE : Disjoint A E) (hBC : Disjoint B C) (hBE : Disjoint B E)
    (hCE : Disjoint C E) (a b c e : ℕ) :
    #((univ.powersetCard (a + b + c + e)).filter fun Q =>
        #(Q ∩ A) = a ∧ #(Q ∩ B) = b ∧ #(Q ∩ C) = c ∧ #(Q ∩ E) = e) =
      (#A).choose a * (#B).choose b * (#C).choose c * (#E).choose e := by
  rw [← card_powersetCard a A, ← card_powersetCard b B, ← card_powersetCard c C,
    ← card_powersetCard e E, ← card_product, ← card_product, ← card_product]
  symm
  refine card_nbij' (fun x => x.1.1.1 ∪ x.1.1.2 ∪ x.1.2 ∪ x.2)
    (fun Q => (((Q ∩ A, Q ∩ B), Q ∩ C), Q ∩ E)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨P₁, P₂⟩, P₃⟩, P₄⟩ hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hx
    obtain ⟨⟨⟨⟨h₁, c₁⟩, h₂, c₂⟩, h₃, c₃⟩, h₄, c₄⟩ := hx
    obtain ⟨e₁, e₂, e₃, e₄, hc⟩ := bl_union_inter h₁ h₂ h₃ h₄ hAB hAC hAE hBC hBE hCE
    simp only [mem_coe, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [hc, c₁, c₂, c₃, c₄]⟩, by rw [e₁, c₁], by rw [e₂, c₂],
      by rw [e₃, c₃], by rw [e₄, c₄]⟩
  · intro Q hQ
    simp only [mem_coe, mem_filter, mem_powersetCard] at hQ
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨⟨⟨inter_subset_right, hQ.2.1⟩, inter_subset_right, hQ.2.2.1⟩, inter_subset_right,
      hQ.2.2.2.1⟩, inter_subset_right, hQ.2.2.2.2⟩
  · rintro ⟨⟨⟨P₁, P₂⟩, P₃⟩, P₄⟩ hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hx
    obtain ⟨⟨⟨⟨h₁, -⟩, h₂, -⟩, h₃, -⟩, h₄, -⟩ := hx
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ := bl_union_inter h₁ h₂ h₃ h₄ hAB hAC hAE hBC hBE hCE
    simp only [e₁, e₂, e₃, e₄]
  · intro Q hQ
    simp only [mem_coe, mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨-, hQc⟩, c₁, c₂, c₃, c₄⟩ := hQ
    obtain ⟨-, -, -, -, hc⟩ := bl_union_inter (P₁ := Q ∩ A) (P₂ := Q ∩ B) (P₃ := Q ∩ C)
      (P₄ := Q ∩ E) inter_subset_right inter_subset_right inter_subset_right inter_subset_right
      hAB hAC hAE hBC hBE hCE
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [union_subset_iff]
      exact ⟨⟨⟨inter_subset_left, inter_subset_left⟩, inter_subset_left⟩, inter_subset_left⟩
    · rw [hQc, hc, c₁, c₂, c₃, c₄]

variable (m : R → S)

/-- **Terminal branches are internal branches of the extended tree** (`sec2.5:terminal-internal`,
Section 2.5). For a species `s` with at least two individuals, and at least two other individuals,
the semi-terminal side `m⁻¹(s)` is the side of an internal edge of the extended species tree. -/
theorem lift_singleton_mem_internalSides {T : Finset (Finset S)} (hT : IsUnrootedTree T)
    (hS : 2 ≤ Fintype.card S) {s : S} (h2 : 2 ≤ #(lift m {s})) (h2' : 2 ≤ #(lift m {s})ᶜ) :
    lift m {s} ∈ internalSides (extend m T) := by
  have hsT : ({s} : Finset S) ∈ T := (hT.isSplitFamily hS).singleton_mem s
  refine mem_filter.2 ⟨(mem_extend m).2 ⟨⟨card_pos.1 (by omega), fun h => ?_⟩,
    Or.inl ⟨{s}, hsT, rfl⟩⟩, h2, h2'⟩
  rw [h, compl_univ, card_empty] at h2'
  omega

/-- **The number of quartets around a semi-terminal branch** (`sec2.5:count`, Section 2.5: "There are
`(d choose 2)(|X| choose 1)(|Y| choose 1)` quartets"). -/
theorem card_aroundQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) : #(aroundQuartets D X Y) = (#D).choose 2 * (#X).choose 1 * (#Y).choose 1 := by
  have h := bl_card_filter_inter hDX hDY (disjoint_empty_right D) hXY (disjoint_empty_right X)
    (disjoint_empty_right Y) 2 1 1 0
  simp only [inter_empty, card_empty, and_true, Nat.choose_zero_right, mul_one] at h
  exact h

/-- **The quartet tree of a quartet around a semi-terminal branch has that branch as its internal
path** (`sec2.5:count`, Section 2.5: "the length of the quartet tree correspond exactly to the length
of `B` (e.g., `{1, 2, 5, 9}` in Fig. 1)"). Let the node of the species tree adjacent to the leaf `s`
split the species into `{s}`, `A`, `B`. For a set `Q` of two individuals of `s`, one of `A` and one of
`B`, the extended tree has the side `m⁻¹(s)`, which splits `Q` into its two individuals of `s` and
the other two, and every side of the extended tree that splits `Q` that way is `m⁻¹(s)` or its
complement. -/
theorem around_semiTerminal {T : Finset (Finset S)} (hT : IsUnrootedTree T) {s : S}
    {A B : Finset S} (hP : IsVertexPartition T {{s}, A, B}) {Q : Finset R}
    (hQ : Q ∈ aroundQuartets (lift m {s}) (lift m A) (lift m B)) :
    lift m {s} ∈ extend m T ∧
      ∀ C ∈ extend m T, (C ∩ Q = Q ∩ lift m {s} ∨ C ∩ Q = Q \ lift m {s}) →
        C = lift m {s} ∨ C = (lift m {s})ᶜ := by
  rw [aroundQuartets, mem_filter, mem_powersetCard] at hQ
  obtain ⟨⟨-, hQ4⟩, hQs, hQA, hQB⟩ := hQ
  have hsT : ({s} : Finset S) ∈ T := hP.mem _ (mem_insert_self _ _)
  have hsd : #(Q \ lift m {s}) = 2 := by
    have := card_sdiff_add_card_inter Q (lift m {s})
    omega
  refine ⟨(mem_extend m).2 ⟨⟨(card_pos.1 (by omega : 0 < #(Q ∩ lift m {s}))).mono
    inter_subset_right, fun h => ?_⟩, Or.inl ⟨{s}, hsT, rfl⟩⟩, fun C hC hCQ => ?_⟩
  · rw [h, inter_univ] at hQs
    omega
  -- the side `C` meets `Q` in two individuals
  have hc : #(C ∩ Q) = 2 := by
    rcases hCQ with h | h <;> rw [h] <;> assumption
  have hcQ : #(Q \ C) + #(C ∩ Q) = 4 := by
    rw [inter_comm, card_sdiff_add_card_inter, hQ4]
  -- the lift of a set of species inside `A'` meets `Q` only in individuals of `A'`, and the lift
  -- of a set whose complement is inside `A'` misses only individuals of `A'`
  have hin : ∀ {E A' : Finset S}, E ⊆ A' → #(lift m E ∩ Q) ≤ #(Q ∩ lift m A') := fun hE =>
    card_le_card fun x hx => mem_inter.2 ⟨(mem_inter.1 hx).2, lift_mono m hE (mem_inter.1 hx).1⟩
  have hout : ∀ {E A' : Finset S}, Eᶜ ⊆ A' → #(Q \ lift m E) ≤ #(Q ∩ lift m A') := by
    intro E A' hE
    refine card_le_card fun x hx => mem_inter.2 ⟨(mem_sdiff.1 hx).1, ?_⟩
    exact (mem_lift m).2 (hE (mem_compl.2 fun h => (mem_sdiff.1 hx).2 ((mem_lift m).2 h)))
  -- `C` is the lift of a side `E` of `T`, which lies in a block of the vertex partition or has its
  -- complement in one, or a side of a pendant edge, which meets `Q` in one or in three individuals
  obtain ⟨-, ⟨E, hE, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hC
  · have hblock : ∀ {A' : Finset S}, A' ∈ ({{s}, A, B} : Finset (Finset S)) →
        A' = {s} ∨ #(Q ∩ lift m A') ≤ 1 := by
      intro A' hA'
      simp only [mem_insert, mem_singleton] at hA'
      rcases hA' with h | h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, hQA])
      · exact Or.inr (by rw [h, hQB])
    rcases hP.edge_in_block E hE with ⟨A', hA', hEA'⟩ | ⟨A', hA', hEA'⟩
    · rcases hblock hA' with rfl | h1
      · rcases subset_singleton_iff.1 hEA' with rfl | rfl
        · rw [lift_empty, empty_inter, card_empty] at hc
          omega
        · exact Or.inl rfl
      · have := hin hEA'
        omega
    · rcases hblock hA' with rfl | h1
      · rcases subset_singleton_iff.1 hEA' with h | h
        · rw [compl_eq_empty_iff] at h
          rw [h, lift_univ, univ_inter, hQ4] at hc
          omega
        · right
          rw [← lift_compl, ← h, compl_compl]
      · have := hout hEA'
        omega
  · have := card_le_card (inter_subset_left : {r} ∩ Q ⊆ {r})
    rw [card_singleton] at this
    omega
  · have h3 : #Q - 1 ≤ #({r}ᶜ ∩ Q) := (pred_card_le_card_erase).trans (card_le_card
      fun x hx => mem_inter.2 ⟨mem_compl.2 fun h => (mem_erase.1 hx).1 (mem_singleton.1 h),
        (mem_erase.1 hx).2⟩)
    omega

/-- **The quartets around the semi-terminal branch** (`sec2.5:count`, Section 2.5: a quartet is
"around" a branch "if each of its four leaves come from the subtree attached to one of the four
branches adjacent to" it). The quartets around the edge `m⁻¹(s)` of the extended tree, drawing their
taxa from distinct blocks of the multipartition at that edge (`Phylogenetics.multipartitionQuartets`),
are the sets of two individuals of `s`, one of `m⁻¹(A)` and one of `m⁻¹(B)`. -/
theorem aroundQuartets_eq_image_multipartitionQuartets (hm : Function.Surjective m)
    {T : Finset (Finset S)} (hT : IsUnrootedTree T) {s : S} {A B : Finset S}
    (hP : IsVertexPartition T {{s}, A, B}) :
    aroundQuartets (lift m {s}) (lift m A) (lift m B) =
      (multipartitionQuartets (extend m T) (lift m {s})).image QuartetTree.taxa := by
  -- the blocks `{s}`, `A`, `B` are distinct, pairwise disjoint sides of `T` covering the species
  have hsP : ({s} : Finset S) ∈ ({{s}, A, B} : Finset (Finset S)) := mem_insert_self _ _
  have hAP : A ∈ ({{s}, A, B} : Finset (Finset S)) := mem_insert_of_mem (mem_insert_self _ _)
  have hBP : B ∈ ({{s}, A, B} : Finset (Finset S)) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have h3 := hP.three_le
  have hsA : ({s} : Finset S) ≠ A := by
    rintro rfl
    rw [insert_idem] at h3
    exact absurd (h3.trans card_le_two) (by omega)
  have hsB : ({s} : Finset S) ≠ B := by
    rintro rfl
    rw [pair_comm, insert_idem] at h3
    exact absurd (h3.trans card_le_two) (by omega)
  have hAB' : A ≠ B := by
    rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self A)] at h3
    exact absurd (h3.trans card_le_two) (by omega)
  have hsA' : s ∉ A := fun h =>
    disjoint_left.1 (hP.pairwiseDisjoint _ hsP _ hAP hsA) (mem_singleton_self s) h
  have hsB' : s ∉ B := fun h =>
    disjoint_left.1 (hP.pairwiseDisjoint _ hsP _ hBP hsB) (mem_singleton_self s) h
  have hAB : Disjoint A B := hP.pairwiseDisjoint _ hAP _ hBP hAB'
  have hAT : A ∈ T := hP.mem _ hAP
  have hBT : B ∈ T := hP.mem _ hBP
  -- an individual not of `s` is of `A` or of `B`
  have hcov : ∀ r, r ∉ lift m {s} → r ∈ lift m A ∨ r ∈ lift m B := by
    intro r hr
    obtain ⟨C, hC, hrC⟩ := hP.exists_mem_block (m r)
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact absurd ((mem_lift m).2 hrC) hr
    · exact Or.inl ((mem_lift m).2 hrC)
    · exact Or.inr ((mem_lift m).2 hrC)
  have hLA : ∀ r, r ∈ lift m A → r ∉ lift m {s} := fun r hr hs => by
    rw [mem_lift] at hr hs
    rw [mem_singleton.1 hs] at hr
    exact hsA' hr
  have hLB : ∀ r, r ∈ lift m B → r ∉ lift m {s} := fun r hr hs => by
    rw [mem_lift] at hr hs
    rw [mem_singleton.1 hs] at hr
    exact hsB' hr
  -- a block other than `{s}` holds at most one taxon of a set around the branch
  have hblock : ∀ {Q : Finset R}, #(Q ∩ lift m A) = 1 → #(Q ∩ lift m B) = 1 →
      ∀ {A' : Finset S}, A' ∈ ({{s}, A, B} : Finset (Finset S)) →
        A' = {s} ∨ #(Q ∩ lift m A') ≤ 1 := by
    intro Q hQA hQB A' hA'
    simp only [mem_insert, mem_singleton] at hA'
    rcases hA' with h | h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h, hQA])
    · exact Or.inr (by rw [h, hQB])
  ext Q
  constructor
  · intro hQ
    rw [aroundQuartets, mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨-, hQ4⟩, hQs, hQA, hQB⟩ := hQ
    have h2 : #(lift m {s} ∩ Q) = 2 := by rwa [inter_comm]
    have hc2 : #((lift m {s})ᶜ ∩ Q) = 2 := by
      have := card_sdiff_add_card_inter Q (lift m {s})
      rw [show (lift m {s})ᶜ ∩ Q = Q \ lift m {s} by ext x; simp [and_comm]]
      omega
    refine mem_image.2 ⟨quartetOfCherry Q (lift m {s} ∩ Q) hQ4 inter_subset_right h2, ?_,
      quartetOfCherry_taxa _ _ _ _ _⟩
    simp only [multipartitionQuartets, bipartitionQuartets, mem_filter, mem_univ, true_and,
      quartetOfCherry_taxa, quartetOfCherry_val]
    refine ⟨mem_insert_self _ _, ?_, ?_⟩
    · -- no side strictly inside `m⁻¹(s)` holds the two individuals of `s`
      rintro ⟨C, hC, hCL, hLC⟩
      obtain ⟨-, ⟨E, -, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hC
      · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #(lift m {s} ∩ Q))
        have hxE := (mem_lift m).1 (hLC hx)
        rw [(mem_lift m).1 (mem_inter.1 hx).1 |> mem_singleton.1] at hxE
        refine hCL.2 fun y hy => (mem_lift m).2 ?_
        rw [mem_singleton.1 ((mem_lift m).1 hy)]
        exact hxE
      · have := card_le_card hLC
        rw [card_singleton] at this
        omega
      · have hsub : (lift m {s})ᶜ ∩ Q ⊆ {r} := fun x hx => by
          by_contra h
          exact mem_compl.1 (mem_inter.1 hx).1 (hCL.1 (mem_compl.2 h))
        have := card_le_card hsub
        rw [card_singleton] at this
        omega
    · -- no side strictly inside the complement holds the other two individuals
      rintro ⟨C, hC, hCL, hLC⟩
      obtain ⟨-, ⟨E, hE, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hC
      · rcases hP.edge_in_block E hE with ⟨A', hA', hEA'⟩ | ⟨A', hA', hEA'⟩
        · rcases hblock hQA hQB hA' with rfl | h1
          · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #((lift m {s})ᶜ ∩ Q))
            exact mem_compl.1 (mem_inter.1 hx).1 (lift_mono m hEA' (hLC hx))
          · have : (lift m {s})ᶜ ∩ Q ⊆ Q ∩ lift m A' := fun x hx =>
              mem_inter.2 ⟨(mem_inter.1 hx).2, lift_mono m hEA' (hLC hx)⟩
            have := card_le_card this
            omega
        · rcases hblock hQA hQB hA' with rfl | h1
          · refine hCL.2 fun x hx => (mem_lift m).2 ?_
            by_contra h
            exact mem_compl.1 hx ((mem_lift m).2 (hEA' (mem_compl.2 h)))
          · have : lift m {s} ∩ Q ⊆ Q ∩ lift m A' := fun x hx => by
              refine mem_inter.2 ⟨(mem_inter.1 hx).2,
                (mem_lift m).2 (hEA' (mem_compl.2 fun h => ?_))⟩
              exact mem_compl.1 (hCL.1 ((mem_lift m).2 h)) (mem_inter.1 hx).1
            have := card_le_card this
            omega
      · have := card_le_card hLC
        rw [card_singleton] at this
        omega
      · have hsub : lift m {s} ∩ Q ⊆ {r} := fun x hx => by
          by_contra h
          exact mem_compl.1 (hCL.1 (mem_compl.2 h)) (mem_inter.1 hx).1
        have := card_le_card hsub
        rw [card_singleton] at this
        omega
  · intro hQ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hQ
    simp only [multipartitionQuartets, bipartitionQuartets, mem_filter, mem_univ, true_and] at hq
    obtain ⟨hqL, -, hq2⟩ := hq
    have hQs : #(q.taxa ∩ lift m {s}) = 2 := by rw [inter_comm]; exact q.card_of_mem hqL
    -- the two taxa of `q` off `m⁻¹(s)` are of `A` or `B`
    have hsum : #(q.taxa ∩ lift m A) + #(q.taxa ∩ lift m B) = 2 := by
      have hu : q.taxa \ lift m {s} = q.taxa ∩ lift m A ∪ q.taxa ∩ lift m B := by
        ext x
        simp only [mem_sdiff, mem_union, mem_inter]
        constructor
        · rintro ⟨hx, hxs⟩
          rcases hcov x hxs with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
          · exact ⟨hx, hLA x h⟩
          · exact ⟨hx, hLB x h⟩
      have hd : Disjoint (q.taxa ∩ lift m A) (q.taxa ∩ lift m B) :=
        disjoint_left.2 fun x hxA hxB => disjoint_left.1 hAB ((mem_lift m).1 (mem_inter.1 hxA).2)
          ((mem_lift m).1 (mem_inter.1 hxB).2)
      have := card_sdiff_add_card_inter q.taxa (lift m {s})
      rw [hu, card_union_of_disjoint hd, hQs, q.card_taxa] at this
      omega
    -- if both were of `A`, the side `m⁻¹(A)`, strictly inside the complement of `m⁻¹(s)`, would
    -- hold them
    have hno : ∀ {A' B' : Finset S}, A' ∈ T → B' ∈ T → s ∉ A' → s ∉ B' → Disjoint A' B' →
        (∀ r, r ∉ lift m {s} → r ∈ lift m A' ∨ r ∈ lift m B') → #(q.taxa ∩ lift m B') ≠ 0 := by
      intro A' B' hA'T hB'T hsA'' hsB'' hA'B' hcov' h0
      apply hq2
      refine ⟨lift m A', lift_mem_extend hm hA'T (hT.nonempty_of_mem hA'T)
        (fun h => hsA'' (h ▸ mem_univ s)), ⟨fun x hx => mem_compl.2 fun hs => ?_, fun h => ?_⟩,
        fun x hx => ?_⟩
      · rw [mem_lift] at hx hs
        rw [mem_singleton.1 hs] at hx
        exact hsA'' hx
      · obtain ⟨t, ht⟩ := hT.nonempty_of_mem hB'T
        obtain ⟨y, rfl⟩ := hm t
        have hy : y ∈ (lift m {s})ᶜ := mem_compl.2 fun hs => hsB'' (by
          rw [← mem_singleton.1 ((mem_lift m).1 hs)]
          exact ht)
        exact disjoint_left.1 hA'B' ((mem_lift m).1 (h hy)) ht
      · rcases hcov' x (mem_compl.1 (mem_inter.1 hx).1) with h | h
        · exact h
        · exact absurd (card_pos.2 ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).2, h⟩⟩) (by omega)
    have hA0 := hno hAT hBT hsA' hsB' hAB hcov
    have hB0 := hno hBT hAT hsB' hsA' hAB.symm fun r hr => (hcov r hr).symm
    rw [aroundQuartets, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, q.card_taxa⟩, hQs, by omega, by omega⟩

/-- The quartets of the quadripartition of `i ∈ D` are quartets around the branch of `D`. -/
theorem quadQuartets_subset {D X Y : Finset R} {i : R} (hi : i ∈ D) :
    quadQuartets D X Y i ⊆ aroundQuartets D X Y := by
  intro Q hQ
  rw [quadQuartets, mem_filter] at hQ
  obtain ⟨hQ4, hiQ, hD, hX, hY⟩ := hQ
  refine mem_filter.2 ⟨hQ4, ?_, hX, hY⟩
  rw [inter_erase, card_erase_of_mem (mem_inter.2 ⟨hiQ, hi⟩)] at hD
  have : 0 < #(Q ∩ D) := card_pos.2 ⟨i, mem_inter.2 ⟨hiQ, hi⟩⟩
  omega

/-- The quadripartition of `i ∈ D` has `(d - 1)|X||Y|` quartets. -/
theorem card_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) {i : R} (hi : i ∈ D) :
    #(quadQuartets D X Y i) = (#D - 1) * #X * #Y := by
  have hiX : Disjoint {i} X := disjoint_singleton_left.2 (disjoint_left.1 hDX hi)
  have hiY : Disjoint {i} Y := disjoint_singleton_left.2 (disjoint_left.1 hDY hi)
  have h := bl_card_filter_inter (disjoint_singleton_left.2 (notMem_erase i D)) hiX hiY
    (hDX.mono_left (erase_subset i D)) (hDY.mono_left (erase_subset i D)) hXY 1 1 1 1
  rw [card_singleton, card_erase_of_mem hi, Nat.choose_one_right, Nat.choose_one_right,
    Nat.choose_one_right, Nat.choose_one_right, one_mul] at h
  rw [← h, quadQuartets]
  congr 1
  refine filter_congr fun Q _ => and_congr_left fun _ => ⟨fun hi => ?_, fun h1 => ?_⟩
  · rw [inter_singleton_of_mem hi, card_singleton]
  · obtain ⟨j, hj⟩ := card_eq_one.1 h1
    have : j ∈ Q ∩ {i} := hj ▸ mem_singleton_self j
    rw [mem_inter, mem_singleton] at this
    exact this.2 ▸ this.1

/-- **Each quartet around the branch lies in exactly two quadripartitions** (`sec2.5:d-times`, Section
2.5, where the paper says `d`): those of its two individuals of `D`. -/
theorem card_filter_mem_quadQuartets {D X Y : Finset R} {Q : Finset R}
    (hQ : Q ∈ aroundQuartets D X Y) : #(D.filter fun i => Q ∈ quadQuartets D X Y i) = 2 := by
  have hQ' := hQ
  rw [aroundQuartets, mem_filter] at hQ'
  obtain ⟨hQ4, hD, hX, hY⟩ := hQ'
  -- the quadripartitions holding `Q` are those of its two individuals of `D`
  have h : (D.filter fun i => Q ∈ quadQuartets D X Y i) = Q ∩ D := by
    ext i
    rw [mem_filter, mem_inter, quadQuartets, mem_filter]
    constructor
    · rintro ⟨hi, -, hiQ, -⟩
      exact ⟨hiQ, hi⟩
    · rintro ⟨hiQ, hi⟩
      refine ⟨hi, hQ4, hiQ, ?_, hX, hY⟩
      rw [inter_erase, card_erase_of_mem (mem_inter.2 ⟨hiQ, hi⟩), hD]
  rw [h, hD]

/-- **"Counted each quartet exactly `d` times" fails for `d ≥ 3`** (`sec2.5:d-times`, Section 2.5).
With at least three individuals in `D` and nonempty `X`, `Y`, some quartet around the branch lies
in fewer than `d` of the quadripartitions. -/
theorem not_forall_card_eq_d {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 3 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ¬ ∀ Q ∈ aroundQuartets D X Y, #(D.filter fun i => Q ∈ quadQuartets D X Y i) = #D := by
  intro h
  have hpos : 0 < #(aroundQuartets D X Y) := by
    rw [card_aroundQuartets hDX hDY hXY, Nat.choose_one_right, Nat.choose_one_right]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (card_pos.2 hX)) (card_pos.2 hY)
  obtain ⟨Q, hQ⟩ := card_pos.1 hpos
  have := h Q hQ
  rw [card_filter_mem_quadQuartets hQ] at this
  omega

/-- **The sum over the quadripartitions counts each quartet twice** (`sec2.5:d-times`, Section 2.5):
for any property of quartets (agreeing with the species tree in a gene tree), the numbers of
quartets with the property in the `d` quadripartitions add up to twice their number around the
branch. -/
theorem sum_card_filter_quadQuartets {D X Y : Finset R} (p : Finset R → Prop) [DecidablePred p] :
    ∑ i ∈ D, #((quadQuartets D X Y i).filter p) = 2 * #((aroundQuartets D X Y).filter p) := by
  -- count the pairs of an individual `i` of `D` and a quartet of its quadripartition
  have h1 : ∀ i ∈ D, #((quadQuartets D X Y i).filter p) =
      ∑ Q ∈ (aroundQuartets D X Y).filter p, if Q ∈ quadQuartets D X Y i then 1 else 0 := by
    intro i hi
    rw [← card_filter]
    congr 1
    ext Q
    simp only [mem_filter]
    constructor
    · rintro ⟨hQ, hp⟩
      exact ⟨⟨quadQuartets_subset hi hQ, hp⟩, hQ⟩
    · rintro ⟨⟨-, hp⟩, hQ⟩
      exact ⟨hQ, hp⟩
  have h2 : ∀ Q ∈ (aroundQuartets D X Y).filter p,
      (∑ i ∈ D, if Q ∈ quadQuartets D X Y i then 1 else 0) = 2 := by
    intro Q hQ
    rw [← card_filter]
    exact card_filter_mem_quadQuartets (mem_filter.1 hQ).1
  rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- **Dividing by `d` the sum of the proportions** (`sec2.5:d-times`, Section 2.5: "we divide the sum
by `d`"). The average over the `d` quadripartitions of the proportion of their quartets with a
property is the proportion of the quartets around the branch with it. -/
theorem average_quadQuartets {D X Y : Finset R} (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hXY : Disjoint X Y) (hD : 2 ≤ #D) (hX : X.Nonempty) (hY : Y.Nonempty)
    (p : Finset R → Prop) [DecidablePred p] :
    (∑ i ∈ D, (#((quadQuartets D X Y i).filter p) : ℝ) / #(quadQuartets D X Y i)) / #D =
      (#((aroundQuartets D X Y).filter p) : ℝ) / #(aroundQuartets D X Y) := by
  have hq : ∀ i ∈ D, (#((quadQuartets D X Y i).filter p) : ℝ) / #(quadQuartets D X Y i) =
      (#((quadQuartets D X Y i).filter p) : ℝ) / (((#D - 1 : ℕ) : ℝ) * #X * #Y) := by
    intro i hi
    rw [card_quadQuartets hDX hDY hXY hi]
    push_cast
    ring
  rw [sum_congr rfl hq, ← sum_div, ← Nat.cast_sum, sum_card_filter_quadQuartets,
    card_aroundQuartets hDX hDY hXY, Nat.choose_one_right, Nat.choose_one_right]
  push_cast
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega), Nat.cast_one]
  have hd : (2 : ℝ) ≤ #D := by exact_mod_cast hD
  have hx : (0 : ℝ) < #X := by exact_mod_cast card_pos.2 hX
  have hy : (0 : ℝ) < #Y := by exact_mod_cast card_pos.2 hY
  have hd1 : (#D : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (#D : ℝ) ≠ 0 := by linarith
  field_simp

/-- **The maximum-likelihood branch length** (`sec2.5:ml`, Section 2.5, citing Sayyari and Mirarab
2016): when the average `z = ∑ qᵢ / k` of the fractions of agreeing quartets is at least `1/3` (and
less than `1`), the maximum-likelihood length is `-ln (3/2)(1 - z)`. -/
theorem mlLength_eq {k : ℕ} (q : Fin k → ℝ) (h13 : 1 / 3 ≤ (∑ i, q i) / k)
    (h1 : (∑ i, q i) / k < 1) :
    External.SayyariMirarab2016.mlLength ((∑ i, q i) / k) = -log (3 / 2 * (1 - (∑ i, q i) / k)) ∧
      ∀ d, 0 ≤ d → External.SayyariMirarab2016.logLik ((∑ i, q i) / k) d ≤
        External.SayyariMirarab2016.logLik ((∑ i, q i) / k)
          (-log (3 / 2 * (1 - (∑ i, q i) / k))) := by
  have hml : External.SayyariMirarab2016.mlLength ((∑ i, q i) / k) =
      -log (3 / 2 * (1 - (∑ i, q i) / k)) := by
    unfold External.SayyariMirarab2016.mlLength
    rw [ite_eq_left h13]
  refine ⟨hml, fun d hd => ?_⟩
  rw [← hml]
  exact ((External.SayyariMirarab2016.mlLength_spec (by linarith) h1).2 d hd).1

/-- **The formula needs `z ≥ 1/3`** (`sec2.5:ml`, Section 2.5): below `1/3` the formula
`-ln (3/2)(1 - z)` is a negative length, and the maximum-likelihood length is `0` (Sayyari and
Mirarab 2016). -/
theorem neg_log_lt_zero_of_lt {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1 / 3) :
    -log (3 / 2 * (1 - z)) < 0 ∧ External.SayyariMirarab2016.mlLength z = 0 := by
  refine ⟨neg_lt_zero.2 (log_pos (by linarith)), ?_⟩
  unfold External.SayyariMirarab2016.mlLength
  rw [ite_eq_right (not_le.2 hz)]

end AstralMulti
