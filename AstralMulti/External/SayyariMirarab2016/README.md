# Sayyari, Mirarab 2016

E. Sayyari, S. Mirarab, *Fast coalescent-based computation of local branch support from quartet
frequencies*, Mol. Biol. Evol. 33 (2016) 1654-1668,
[doi:10.1093/molbev/msw079](https://doi.org/10.1093/molbev/msw079).

## The statement

[`External.SayyariMirarab2016.mlLength_spec`](BranchLength.lean#L73) ([`BranchLength.lean`](BranchLength.lean), the source's Section "Calculation
of branch length"): if a fraction `z` (`0 ≤ z < 1`) of the gene trees display the species tree's
topology on the quartets around a branch, the length that maximizes the likelihood over the
nonnegative lengths `d`, under the probabilities `1 - (2/3) e^{-d}` of the matching topology and
`(1/3) e^{-d}` of each other, is `-ln (3/2)(1 - z)` when `z ≥ 1/3`, and `0` otherwise; it is the
unique maximizer.

## How the paper uses it

Section 2.5: ASTRAL estimates "the ML branch length as `-ln (3/2)(1 - ∑ qᵢ/k)`", applied to the
terminal branches of species with several individuals, which are internal branches of the extended
species tree ([`AstralMulti.mlLength_eq`](../../BranchLength.lean#L528)). The paper states the formula without the condition
`z ≥ 1/3`, below which it gives a negative length ([`AstralMulti.neg_log_lt_zero_of_lt`](../../BranchLength.lean#L545)).

## The proof

The formalization's own argument: the inequality `log x ≤ x - 1`, with equality only at `x = 1`
(the argument of Gibbs' inequality), applied to the log-likelihood as a function of `u = e^{-d}`,
which also gives uniqueness. The source's proof, in its supplementary material (Section 3.3), shows
that the log-likelihood is concave and finds its stationary point; the paper uses only the
statement.
