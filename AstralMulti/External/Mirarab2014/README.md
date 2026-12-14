# Mirarab et al. 2014

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462).
Formalized in [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this
repository requires.

## The statements

- [`External.Mirarab2014.lemma1_rooted`](Lemma1.lean#L31) ([`Lemma1.lean`](Lemma1.lean), Supplement, Lemma 1, for rooted binary trees): a
  quartet tree is associated to the tripartitions of exactly two clusters of a binary rooted tree if
  the tree displays it, and of none otherwise.
- [`External.Mirarab2014.ae_tendsto_freq`](Consistency.lean#L29), [`External.Mirarab2014.tendsto_measure_of_ae_eventually`](Consistency.lean#L37)
  ([`Consistency.lean`](Consistency.lean), steps of the proof of Theorem 2): the strong law of large numbers for gene
  trees, and the passage from almost sure eventual events to probabilities tending to one.

## How the paper uses them

Section 2.3: "an important quartet will be counted by the dynamic programming exactly twice, just
like single individual ASTRAL" (Lemma 1). Section 2.2: "the same argument used to prove ASTRAL
statistically consistent for the single individual datasets (Mirarab et al., 2014) can be used here
to argue that ASTRAL is statistically consistent" (Theorem 2's argument).

## The proofs

`lemma1_rooted` is [`Phylogenetics.IsHierarchy.card_filter_isAnchorOf`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/AstralDP.lean#L427) of lean4-phylogenetics, the rooted
form of lean4-astral's [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Tripartitions.lean#L167). The steps of Theorem 2 are the theorems
[`Astral.ae_tendsto_freq`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Theorem2.lean#L45) and [`Astral.tendsto_measure_of_ae_eventually`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Theorem2.lean#L117) of lean4-astral. The other
steps of that argument, the margins and the unique maximum, are made for the grouped weights of the
quartet trees of individuals in [`AstralMulti/Consistency.lean`](../../Consistency.lean) (the margin argument of
[`Astral.score_lt_of_margin`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Theorem2.lean#L179) for arbitrary weights, there as a private lemma).
