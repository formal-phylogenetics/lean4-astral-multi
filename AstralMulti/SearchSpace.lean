module

public import AstralMulti.QuartetScore

/-!
# The search space

Rabiee, Sayyari, Mirarab 2019, Section 2.4. "Recall that any `A ∈ X` should include either all or
none of the individuals of any species. Simply adding bipartitions from the gene trees, as
ASTRAL-I, ASTRAL-II, and ASTRAL-III all do, will violate this constraint. In order to address this,
for each gene tree `tᵢ`, we create 100 singly-labeled gene trees `t_{i,0} … t_{i,99}` by randomly
choosing one individual from each species, taking the induced tree, and renaming leaves from `R` to
`S` using the mapping `m`. Then, we compute the greedy consensus of `t_{i,1} … t_{i,100}`, which will
be labeled by `S`, and we extend it (just like building an extended species tree) to get the tree
`t̂ᵢ` on leaf-set `R`" (the paper numbers the same 100 trees from 0 and then from 1). The process
is repeated for `r` rounds, "setting `r` by default to
`1 + ⌈log₂ max_{i ∈ S} |{j ∈ R : m(j) = i}|⌉`", which "starts with 1 rounds if all species have a
single [individual] … if the maximum number of individuals per species is 5, 10, 20, or 40, the
number of rounds is set to 4, 5, 6, or 7, respectively".

## Conventions

* `subsample c t` is the tree induced by `t` on the individuals `c(S)`, one per species
  (`m (c s) = s`), with the leaf `c s` renamed `s`. It needs one individual of each species in the
  gene tree's leaf set: a gene tree missing a species gives, in the paper's procedure, a tree on
  fewer species, which is not formalized.
* The greedy consensus and ASTRAL-III's heuristics, which choose the bipartitions, are not
  formalized: the statements here concern what any choice gives. The extension of a tree on `S`
  is `extend m`.
-/

@[expose] public noncomputable section

namespace AstralMulti

open Finset Phylogenetics
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- `t_{i,j}`: the tree induced by `t` on the individuals `c(S)`, one per species, renamed by `m`
(each `c s` becomes `s`). -/
def subsample (c : S → R) (t : Finset (Finset R)) : Finset (Finset S) :=
  (t.image fun A => univ.filter fun s => c s ∈ A).filter fun B => B.Nonempty ∧ B ≠ univ

/-- The largest number of individuals of a species. -/
def maxIndividuals (m : R → S) : ℕ := univ.sup fun s => #(lift m {s})

/-- The default number of rounds, `1 + ⌈log₂ max_{i ∈ S} |m⁻¹(i)|⌉`. -/
def defaultRounds (m : R → S) : ℕ := 1 + Nat.clog 2 (maxIndividuals m)

/-- The preimages, under an injective map from the species, of the sides of a split family, other
than `∅` and the whole set, form a split family on the species. -/
private theorem ss_isSplitFamily_preimage {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Finset (Finset Y)} (hT : IsSplitFamily T) {f : S → Y} (hf : Function.Injective f)
    (hS : 2 ≤ Fintype.card S) :
    IsSplitFamily ((T.image fun D => univ.filter fun s => f s ∈ D).filter
      fun B => B.Nonempty ∧ B ≠ univ) := by
  have hmem : ∀ {B : Finset S}, B ∈ (T.image fun D => univ.filter fun s => f s ∈ D).filter
      (fun B => B.Nonempty ∧ B ≠ univ) ↔
        (∃ D ∈ T, (univ.filter fun s => f s ∈ D) = B) ∧ B.Nonempty ∧ B ≠ univ := by
    intro B
    simp only [mem_filter, mem_image]
  have hcompl : ∀ {B : Finset S}, B ≠ univ → Bᶜ.Nonempty := fun {B} h =>
    (compl_ne_univ_iff_nonempty Bᶜ).1 (by rwa [compl_compl])
  refine ⟨fun B hB => (hmem.1 hB).2.1, fun B hB => hcompl (hmem.1 hB).2.2, fun B hB => ?_,
    fun s => ?_, fun B hB B' hB' => ?_⟩
  · obtain ⟨⟨D, hD, rfl⟩, hne, hu⟩ := hmem.1 hB
    refine hmem.2 ⟨⟨Dᶜ, hT.compl_mem D hD, ?_⟩, hcompl hu, ?_⟩
    · ext s
      simp
    · rw [Ne, compl_eq_univ_iff]
      exact hne.ne_empty
  · refine hmem.2 ⟨⟨{f s}, hT.singleton_mem (f s), ?_⟩, singleton_nonempty s, fun h => ?_⟩
    · ext s'
      simp [hf.eq_iff]
    · have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
  · obtain ⟨⟨D, hD, rfl⟩, -⟩ := hmem.1 hB
    obtain ⟨⟨D', hD', rfl⟩, -⟩ := hmem.1 hB'
    rcases hT.compatible D hD D' hD' with h | h | h | h
    · exact Or.inl (monotone_filter_right _ fun s _ hs => h hs)
    · exact Or.inr (Or.inl (monotone_filter_right _ fun s _ hs => h hs))
    · exact Or.inr (Or.inr (Or.inl (disjoint_filter.2 fun s _ h1 h2 => disjoint_left.1 h h1 h2)))
    · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun s => ?_)))
      have : f s ∈ D ∪ D' := h ▸ mem_univ (f s)
      simpa [mem_union] using this

variable (m : R → S)

omit [Fintype R] in
/-- **The induced trees are trees on the species** (`sec2.4:subsample`, Section 2.4: the singly
labeled trees, and their greedy consensus, "will be labeled by `S`"). For a gene tree on the
individuals `L` and a choice `c` of one individual of each species in `L`, the induced tree renamed
by `m` is an unrooted tree on `S`. -/
theorem isUnrootedTree_subsample {L : Finset R} {t : Finset (Finset R)} (ht : IsTreeOn L t)
    {c : S → R} (hc : ∀ s, m (c s) = s) (hcL : ∀ s, c s ∈ L) :
    IsUnrootedTree (subsample c t) := by
  obtain ⟨-, hU⟩ := ht
  -- `c` is injective, as `m ∘ c` is the identity; it lands in `L`
  have hcinj : Function.Injective c := fun s s' h => by rw [← hc s, ← hc s', h]
  let c' : S → L := fun s => ⟨c s, hcL s⟩
  have hc'inj : Function.Injective c' := fun s s' h => hcinj (congrArg Subtype.val h)
  -- the subsample is the preimage under `c'` of the tree on `L`
  have heq : subsample c t = (((t.image fun A => A.subtype (· ∈ L)).image
      fun D => univ.filter fun s => c' s ∈ D).filter fun B => B.Nonempty ∧ B ≠ univ) := by
    unfold subsample
    rw [image_image]
    congr 2
    funext A
    ext s
    simp [c', mem_subtype]
  have : Nonempty S := by
    obtain ⟨H, hH, -⟩ := hU
    obtain ⟨x, -⟩ := hH.2.2.1 _ hH.1
    exact ⟨m x.1⟩
  by_cases hS : 2 ≤ Fintype.card S
  · have hL : 2 ≤ Fintype.card L := hS.trans (Fintype.card_le_of_injective c' hc'inj)
    rw [heq, isUnrootedTree_iff hS]
    exact ss_isSplitFamily_preimage (hU.isSplitFamily hL) hc'inj hS
  · -- one species: the subsample has no side, and it is the tree of the hierarchy `{S}`
    have h1 : Fintype.card S = 1 := by
      have := Fintype.card_pos (α := S)
      omega
    have hempty : subsample c t = ∅ := by
      refine filter_false_of_mem fun B _ hB => hB.2 (eq_univ_of_card B ?_)
      have := card_pos.2 hB.1
      have := card_le_univ B
      omega
    rw [hempty]
    refine ⟨{univ}, ⟨mem_singleton_self _, fun x => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩, ?_⟩
    · rw [mem_singleton]
      exact eq_univ_of_card _ (by rw [card_singleton, h1])
    · rw [mem_singleton.1 hA]
      exact univ_nonempty
    · rw [mem_singleton.1 hA, mem_singleton.1 hB]
      exact Or.inl Subset.rfl
    · unfold unroot
      simp

omit [Fintype S] in
/-- **The extended trees respect the species** (`sec2.4:constraint`, Section 2.4). Every side of the
extended tree of a species tree with at least two individuals on each side contains all or none of
the individuals of each species. The other sides are those of the pendant edges of the individuals
(`mem_extend_cases`), which split a species with two individuals or more: constraint (i) of
Section 2.3 requires leaving them out of `X`, which the paper's "the set `X` will include all
bipartitions of `t̂₁ … t̂_k`" does not say. -/
theorem isSpeciesClosed_of_mem_extend {T : Finset (Finset S)} {A : Finset R}
    (hA : A ∈ extend m T) (h2 : 2 ≤ #A) (h2' : 2 ≤ #Aᶜ) : IsSpeciesClosed m A := by
  obtain ⟨-, ⟨B, -, rfl⟩ | ⟨r, rfl | rfl⟩⟩ := (mem_extend m).1 hA
  · exact isSpeciesClosed_lift m B
  · rw [card_singleton] at h2
    omega
  · rw [compl_compl, card_singleton] at h2'
    omega

omit [Fintype S] in
/-- The other sides of an extended tree are the sides of the pendant edges of the individuals, or
also respect the species. -/
theorem mem_extend_cases {T : Finset (Finset S)} {A : Finset R} (hA : A ∈ extend m T) :
    IsSpeciesClosed m A ∨ ∃ r, A = {r} ∨ A = {r}ᶜ := by
  obtain ⟨-, ⟨B, -, rfl⟩ | ⟨r, h⟩⟩ := (mem_extend m).1 hA
  · exact Or.inl (isSpeciesClosed_lift m B)
  · exact Or.inr ⟨r, h⟩

/-- The allowed clusters built from species trees `𝒮 j` (Section 2.4, the extended greedy consensus
trees): the sides of their extended trees that contain all or none of the individuals of each
species. -/
def extendedSearchSpace (m : R → S) {l : ℕ} (𝒮 : Fin l → Finset (Finset S)) : Finset (Finset R) :=
  (univ.biUnion fun j => extend m (𝒮 j)).filter (IsSpeciesClosed m)

/-- **The search space of Section 2.4 meets the conditions of the recursion** (`sec2.4:constraint`).
Built from unrooted species trees, its clusters contain all or none of the individuals of each
species, it is closed under complement, and it holds the lifted sides of each of the trees, so that
`dp_optimal` applies to it. -/
theorem extendedSearchSpace_spec (hm : Function.Surjective m) {l : ℕ}
    (𝒮 : Fin l → Finset (Finset S)) (h𝒮 : ∀ j, IsUnrootedTree (𝒮 j)) :
    (∀ A ∈ extendedSearchSpace m 𝒮, IsSpeciesClosed m A) ∧
      (∀ A ∈ extendedSearchSpace m 𝒮, Aᶜ ∈ extendedSearchSpace m 𝒮) ∧
      ∀ j, (𝒮 j).image (lift m) ⊆ extendedSearchSpace m 𝒮 := by
  have hmem : ∀ {A : Finset R}, A ∈ extendedSearchSpace m 𝒮 ↔
      (∃ j, A ∈ extend m (𝒮 j)) ∧ IsSpeciesClosed m A := fun {A} => by
    simp [extendedSearchSpace, mem_biUnion]
  refine ⟨fun A hA => (hmem.1 hA).2, fun A hA => ?_, fun j A hA => ?_⟩
  · -- the complement of a side of an extended tree is a side of it
    obtain ⟨⟨j, hj⟩, hcl⟩ := hmem.1 hA
    obtain ⟨⟨hne, hu⟩, hA'⟩ := (mem_extend m).1 hj
    have hcne : Aᶜ.Nonempty := (compl_ne_univ_iff_nonempty Aᶜ).1 (by rwa [compl_compl])
    have hcu : Aᶜ ≠ univ := (compl_ne_univ_iff_nonempty A).2 hne
    refine hmem.2 ⟨⟨j, (mem_extend m).2 ⟨⟨hcne, hcu⟩, ?_⟩⟩, hcl.compl⟩
    rcases hA' with ⟨B, hB, rfl⟩ | ⟨r, rfl | rfl⟩
    · exact Or.inl ⟨Bᶜ, (h𝒮 j).compl_mem hB, lift_compl m B⟩
    · exact Or.inr ⟨r, Or.inr rfl⟩
    · exact Or.inr ⟨r, Or.inl (compl_compl _)⟩
  · -- the lift of a side of a species tree is a side of its extended tree
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    have hBu : B ≠ univ := fun h => by
      have := (h𝒮 j).nonempty_of_mem ((h𝒮 j).compl_mem hB)
      rw [h, compl_univ] at this
      exact not_nonempty_empty this
    exact hmem.2 ⟨⟨j, lift_mem_extend hm hB ((h𝒮 j).nonempty_of_mem hB) hBu⟩,
      isSpeciesClosed_lift m B⟩

omit [DecidableEq R] in
/-- **One round for one individual per species** (`sec2.4:rounds`, Section 2.4: the default "starts
with 1 rounds if all species have a single species", meaning a single individual). -/
theorem defaultRounds_of_le_one (h : ∀ s, #(lift m {s}) ≤ 1) : defaultRounds m = 1 := by
  unfold defaultRounds maxIndividuals
  rw [Nat.clog_of_right_le_one (Finset.sup_le fun s _ => h s)]

omit [DecidableEq R] in
/-- **The default number of rounds for 5, 10, 20 and 40 individuals** (`sec2.4:rounds`, Section 2.4:
"if the maximum number of individuals per species is 5, 10, 20, or 40, the number of rounds is set to
4, 5, 6, or 7, respectively"). -/
theorem defaultRounds_examples :
    (maxIndividuals m = 5 → defaultRounds m = 4) ∧ (maxIndividuals m = 10 → defaultRounds m = 5) ∧
      (maxIndividuals m = 20 → defaultRounds m = 6) ∧ (maxIndividuals m = 40 → defaultRounds m = 7) := by
  unfold defaultRounds
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> decide

omit [DecidableEq R] in
/-- The number of rounds grows logarithmically: `r - 1` is the least `e` with
`max |m⁻¹(i)| ≤ 2^e`. -/
theorem defaultRounds_spec (e : ℕ) : maxIndividuals m ≤ 2 ^ e ↔ defaultRounds m ≤ 1 + e := by
  unfold defaultRounds
  rw [← Nat.clog_le_iff_le_pow one_lt_two]
  omega

end AstralMulti
