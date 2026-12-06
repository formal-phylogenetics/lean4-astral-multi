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
`t̂ᵢ` on leaf-set `R`." The process is repeated for `r` rounds, "setting `r` by default to
`1 + ⌈log₂ max_{i ∈ S} |{j ∈ R : m(j) = i}|⌉`", which "starts with 1 rounds if all species have a
single [individual] … if the maximum number of individuals per species is 5, 10, 20, or 40, the
number of rounds is set to 4, 5, 6, or 7, respectively".

## Conventions

* `subsample c t` is the tree induced by `t` on the individuals `c(S)`, one per species
  (`m (c s) = s`), with the leaf `c s` renamed `s`.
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

variable (m : R → S)

/-- **The induced trees are trees on the species** (`sec2.4:subsample`, Section 2.4: the singly
labeled trees, and their greedy consensus, "will be labeled by `S`"). For a gene tree on the
individuals `L` and a choice `c` of one individual of each species in `L`, the induced tree renamed
by `m` is an unrooted tree on `S`. -/
theorem isUnrootedTree_subsample {L : Finset R} {t : Finset (Finset R)} (ht : IsTreeOn L t)
    {c : S → R} (hc : ∀ s, m (c s) = s) (hcL : ∀ s, c s ∈ L) :
    IsUnrootedTree (subsample c t) := by
  sorry

/-- **The extended trees respect the species** (`sec2.4:constraint`, Section 2.4). Every side of the
extended tree of a species tree other than the sides of the pendant edges of the individuals
contains all or none of the individuals of each species: so do the bipartitions of the trees
`t̂ᵢ` that build `X`, except those of the pendant edges, which the dynamic program never uses (it
stops at single species). -/
theorem isSpeciesClosed_of_mem_extend {T : Finset (Finset S)} {A : Finset R}
    (hA : A ∈ extend m T) (h2 : 2 ≤ #A) (h2' : 2 ≤ #Aᶜ) : IsSpeciesClosed m A := by
  sorry

/-- The other sides of an extended tree are the sides of the pendant edges of the individuals, or
also respect the species. -/
theorem mem_extend_cases {T : Finset (Finset S)} {A : Finset R} (hA : A ∈ extend m T) :
    IsSpeciesClosed m A ∨ ∃ r, A = {r} ∨ A = {r}ᶜ := by
  sorry

/-- **One round for one individual per species** (`sec2.4:rounds`, Section 2.4: the default "starts
with 1 rounds if all species have a single species", meaning a single individual). -/
theorem defaultRounds_of_le_one (h : ∀ s, #(lift m {s}) ≤ 1) : defaultRounds m = 1 := by
  sorry

/-- **The default number of rounds for 5, 10, 20 and 40 individuals** (`sec2.4:rounds`, Section 2.4:
"if the maximum number of individuals per species is 5, 10, 20, or 40, the number of rounds is set to
4, 5, 6, or 7, respectively"). -/
theorem defaultRounds_examples :
    (maxIndividuals m = 5 → defaultRounds m = 4) ∧ (maxIndividuals m = 10 → defaultRounds m = 5) ∧
      (maxIndividuals m = 20 → defaultRounds m = 6) ∧ (maxIndividuals m = 40 → defaultRounds m = 7) := by
  sorry

/-- The number of rounds grows logarithmically: `r - 1` is the least `e` with
`max |m⁻¹(i)| ≤ 2^e`. -/
theorem defaultRounds_spec (e : ℕ) : maxIndividuals m ≤ 2 ^ e ↔ defaultRounds m ≤ 1 + e := by
  sorry

end AstralMulti
