# Mirarab et al. 2014

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462).
Formalized in [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this
repository requires.

## The statements

- `External.Mirarab2014.lemma1` (`Lemma1.lean`, Supplement, Lemma 1, for rooted binary trees): a
  quartet tree is associated to the tripartitions of exactly two clusters of a binary rooted tree if
  the tree displays it, and of none otherwise.
- `External.Mirarab2014.ae_tendsto_freq`, `tendsto_measure_of_ae_eventually`,
  `sum_displays_eq_restrict` (`Consistency.lean`, steps of the proof of Theorem 2): the strong law
  of large numbers for gene trees, the passage from almost sure eventual events to probabilities
  tending to one, and the probability of a quartet tree through the species tree restricted to four
  taxa.

## How the paper uses them

Section 2.3: "an important quartet will be counted by the dynamic programming exactly twice, just
like single individual ASTRAL" (Lemma 1). Section 2.2: "the same argument used to prove ASTRAL
statistically consistent for the single individual datasets (Mirarab et al., 2014) can be used here
to argue that ASTRAL is statistically consistent" (Theorem 2's argument).

## The proofs

`lemma1` is `Phylogenetics.IsHierarchy.card_filter_isAnchorOf` of lean4-phylogenetics, the rooted
form of lean4-astral's `Astral.lemma1`. The steps of Theorem 2 are the theorems
`Astral.ae_tendsto_freq`, `Astral.tendsto_measure_of_ae_eventually` and
`Astral.sum_displays_eq_restrict` of lean4-astral.
