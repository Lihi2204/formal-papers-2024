# Unions of Intervals in Codes Based on Powers of Sets (`arXiv:2408.15144`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of **"Unions of intervals in codes based on powers of sets"** by Thomas Karam (`arXiv:2408.15144`, *European Journal of Combinatorics*).

## Source & Attribution

- **Title**: *Unions of intervals in codes based on powers of sets*
- **Author(s)**: Thomas Karam
- **Copyright**: Copyright © 2026 Thomas Karam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15144 (`arXiv:2408.15144v1`); DOI: https://doi.org/10.1016/j.ejc.2026.104350; European Journal of Combinatorics (Rank #102)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and mathematical remarks across Sections 1–4 of `arXiv:2408.15144` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external axioms. Open background conjectures discussed in Section 1 (Gowers' polynomial density Hales–Jewett conjecture and the power-difference conjecture) are formulated as `Prop` predicates in `PaperLib.Combinatorics.Ramsey.PowerDifference` (with unconditional proofs of their $k = 1$, $d = 1$, and first-factor Sperner specializations) and bridged to the $[n]$-indexed conventions of `arXiv:2408.15144` in `Papers/arxiv_2408_15144/MainResults.lean`.

## Module Structure & Section Mapping

All paper-specific declarations reside inside `namespace Papers.arxiv_2408_15144` and are re-exported by `Papers/arxiv_2408_15144.lean`:

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction: notations, conjectures, main result) | Ambient notations (`[n]`, `[a, b]`, density), Conjectures 1.1 & 1.2, Sperner & cylinder reductions, Theorem 1.3, density-$1/2$ interval-tightening refutations | `PaperLib/Combinatorics/Ramsey/PowerDifference.lean`, `Papers/arxiv_2408_15144/Defs.lean`, `Papers/arxiv_2408_15144/MainResults.lean` | `Combinatorics.PolynomialDensityHalesJewettConjecture`, `Combinatorics.PowerDifferenceConjecture`, `exists_code_no_intervalUnion_pow_symmDiff`, `polyDHJConjectureIntervalOneAt_iff`, `powerDifferenceConjectureIntervalOneAt_iff`, `not_symmPowerDifference_intervalUnion_at_half`, `not_powerDifference_intervalUnion_at_half` |
| Section 2 (The case of one interval) | Diagonal-coset upper bound, coordinate-repetition lift $i_d : [n]^2 \to [n]^d$, four-square interval identity, $\mathrm{Sym}([n]^2)$ basis & $\mathbb{F}_2$ linear independence, Theorem 2.1, Theorem 2.2, $d = 1$ & three-square identities, explicit length-$7$ odd cycle | `Papers/arxiv_2408_15144/Defs.lean`, `Papers/arxiv_2408_15144/OneInterval.lean` | `setIndicator_four_square_interval`, `symGridPairBasis`, `symGridSquareIntervalBasis`, `linearIndependent_setIndicator_square_subinterval`, `exists_code_no_interval_pow_symmDiff`, `exists_graph_code_no_interval_clique_symmDiff`, `setIndicator_three_disjoint_squares_eq_zero`, `sevenCycleWalk_isCycle_powerInclusionGraph`, `not_isBipartite_powerInclusionGraph` |
| Section 3 (Extending the proof to unions of several intervals) | Coordinate-repetition lift $i_{d, D}$, value sets $V(T)$ & $V(E, J)$, Proposition 3.1, Lemma 3.2, Proposition 3.3, Lemma 3.4, threshold sharpness & odd $(2^{d + 1} - 1)$-cycle for $k > \lfloor d / 2 \rfloor$ | `Papers/arxiv_2408_15144/SeveralIntervals.lean`, `Papers/arxiv_2408_15144/MainResults.lean` | `valueSet`, `valueBetweenSet`, `card_setIndicator_setPow_eq_card_setIndicator_valueSet`, `sum_omegaCube_setIndicator_setPow_eq`, `setIndicator_valueSet_mem_span_intervalUnionFamily`, `linearIndependent_setIndicator_intervalUnionFamily`, `sum_neg_one_pow_card_setIndicator_setPow_eq_zero`, `exists_odd_isCycle_two_pow_succ_sub_one`, `not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt` |
| Section 4 (Final comments) | Proposition 4.1 qualitative TFAE & quantitative parameter bounds, nested $a$-ary set-operator generalization $F_n : \mathcal{P}([n])^a \to \mathcal{P}([n]^d)$ | `Papers/arxiv_2408_15144/MainResults.lean` | `HasUnrestrictedPowerSymmDiff`, `HasBoundedIntervalsPowerSymmDiff`, `HasBoundedCardPowerSymmDiff`, `powerSymmDiff_tfae`, `powerSymmDiff_quantitative`, `IsNestedSetOperator`, `nestedSymmDiff_tfae` |
