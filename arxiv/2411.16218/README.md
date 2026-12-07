# Canonical Ramsey Numbers for Partite Hypergraphs (`arXiv:2411.16218`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Canonical Ramsey numbers for partite hypergraphs* by Matías Azócar Carvajal, Giovanne Santos, and Mathias Schacht (`arXiv:2411.16218`, dated 2026-07-02).

All definitions, propositions, the asymptotic lower bound (1.1), Section 3 parameter hierarchies, Theorem 1.2, and the sharp $k = 2$ bound with exponent $(3 + \varepsilon) t$ are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *Canonical Ramsey numbers for partite hypergraphs*
- **Author(s)**: Matías Azócar Carvajal, Giovanne Santos, Mathias Schacht
- **Copyright**: Copyright © 2026 Matías Azócar Carvajal, Giovanne Santos, Mathias Schacht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16218 (`arXiv:2411.16218v2`); arXiv math.CO (2026-07-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All paper-specific declarations live inside `namespace Papers.arxiv_2411_16218` and are built on top of canonical shared hypergraph and canonical Ramsey carriers (`TauCeti.UniformHypergraph`, `Hypergraph.IsPartite`, `Nat.IsMultipartiteErdosRado`, `Nat.multipartiteErdosRado`, and `Nat.bipartiteErdosRado`).

Formalized items from `canonical-partite.tex`:
- **Definition 1.1**: $J$-canonical, monochromatic ($\emptyset$-canonical), and rainbow ($[k]$-canonical) edge colourings (`PartiteHypergraph.IsJCanonicalOn`, `PartiteHypergraph.IsJCanonical`, `PartiteHypergraph.IsCanonicalOn`, `PartiteHypergraph.IsCanonical`, `PartiteHypergraph.IsMonochromaticOn`, `PartiteHypergraph.IsRainbowOn`), canonical copies (`PartiteHypergraph.HasJCanonicalCopy`, `PartiteHypergraph.HasCanonicalCopy`), and the partite Erdős–Rado number (`IsPartiteErdosRado`, `erdosRadoPartite`, `erdosRadoPartite_eq_multipartiteErdosRado`, `le_erdosRadoPartite`).
- **Equation (1.1)**: finite $(t^k - 1)$-colour counting lower bound $\mathrm{ER}(K^{(k)}_{t,\dots,t}) \ge t^{(1 - o(1)) t^{k-1}}$ (`pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado`, `pow_sub_one_le_two_mul_erdosRadoPartite`, `erdosRadoPartite_ge_rpow_sub`, `multipartiteErdosRado_ge_rpow_sub`, `exists_tendsto_zero_erdosRadoPartite_ge`, `exists_tendsto_zero_multipartiteErdosRado_ge`, `lowerBound_nonvacuous`).
- **Theorem 1.2**: upper bounds $\mathrm{ER}(K^{(2)}_{t,t}) \le t^{4t}$ for $t \ge 2^{24}$, $\mathrm{ER}(K^{(3)}_{t,t,t}) \le t^{30 t^3}$ for $t \ge 2^{20}$, and $\mathrm{ER}(K^{(k)}_{t,\dots,t}) \le t^{t^{k^2}}$ for $k \ge 4$ and $t \ge 2^{2k+1}$ (`main_thm_1_2`, `multipartiteErdosRado_main_thm_1_2`, `erdosRadoPartite_two_le_four_mul`, `bipartiteErdosRado_le_four_mul`, `erdosRadoPartite_three_le`, `multipartiteErdosRado_three_le`, `erdosRadoPartite_le_of_four_le`, `multipartiteErdosRado_le_of_four_le`).
- **Sharp $k = 2$ $(3 + \varepsilon) t$ Remark**: $\mathrm{ER}(K^{(2)}_{t,t}) \le t^{(3 + \varepsilon)t}$ for every $\varepsilon > 0$ and sufficiently large $t$ (`erdosRadoPartite_two_le_rpow_add`, `bipartiteErdosRado_le_rpow_add`).
- **Proposition 2.1 & Equation (2.3)**: real binomial lower bound (`realChoose_gt_of_two_mul_le`) and unbalanced Erdős / Kővári–Sós–Turán partite copy count and existence (`PartiteHypergraph.card_copySet_gt_of_density`, `PartiteHypergraph.card_copySet_gt_of_density_const`, `PartiteHypergraph.copySet_nonempty_of_density`, `PartiteHypergraph.copySet_nonempty_of_density_const`).
- **Definition 2.2**: $(\delta, J)$-, $(\delta, j)$-, and $\boldsymbol{\delta}$-bounded colourings, $(\delta_0, \emptyset)$ characterization, and heavy-tuple extraction (`PartiteHypergraph.IsDeltaJBoundedOn`, `PartiteHypergraph.IsDeltaJBounded`, `PartiteHypergraph.IsDeltajBoundedOn`, `PartiteHypergraph.IsDeltajBounded`, `PartiteHypergraph.IsBoundedColoringOn`, `PartiteHypergraph.IsBoundedColoring`, `PartiteHypergraph.isDeltaJBoundedOn_empty_iff`, `PartiteHypergraph.exists_heavy_tuples_of_not_isDeltaJBoundedOn`).
- **Equation (2.6)**: obstruction-pair count bounds (`PartiteHypergraph.card_exactObstructionPairs_le`, `PartiteHypergraph.card_allObstructionPairs_le`).
- **Proposition 2.3**: rainbow $K^{(k)}_{t,\dots,t}$ copy in $\boldsymbol{\delta}$-bounded colourings of complete partite hypergraphs (`completePartite_hasRainbowCopy_of_isBoundedColoringOn`, `completePartite_hasRainbowCopy_of_isBoundedColoring`).
- **Proposition 2.4**: induced subhypergraphs of part size $m$, density $\ge d/2$, and rainbow colouring via Markov and Chebyshev variance bounds (`PartiteHypergraph.exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn`, `PartiteHypergraph.exists_inducedSub_rainbow_density_ge_of_isBoundedColoring`).
- **Section 3 Inequalities (3.1)–(3.5) & Joint Non-Vacuity**: parameter systems (`ineq0`, `ineq1`, `ineqJExt`, `ineqBdd`, `ineqJRainbow`, `IsValidParamSystem`, `isValidParamSystem_two_of_rpow_le`, `two_pow_four_mul`, `isValidParamSystem_three`, `isValidParamSystem_general`, `isPartiteErdosRado_of_isValidParamSystem`) and joint non-vacuity checks (`isValidParamSystem_two_nonvacuous`, `isValidParamSystem_three_nonvacuous`, `isValidParamSystem_general_nonvacuous`, `prop21_nonvacuous`, `prop23_nonvacuous`, `prop24_nonvacuous`).

## Module Map

- [Papers/arxiv_2411_16218.lean](Papers/arxiv_2411_16218/) — Umbrella module exporting the entire paper.
- [Defs.lean](Papers/arxiv_2411_16218/Defs.lean) — Partite hypergraphs, canonical colourings (Definition 1.1), `erdosRadoPartite`, and bounded colourings (Definition 2.2).
- [LowerBound.lean](Papers/arxiv_2411_16218/LowerBound.lean) — Finite $(t^k - 1)$-colour counting proof of the asymptotic lower bound (1.1).
- [Extremal.lean](Papers/arxiv_2411_16218/Extremal.lean) — Real binomial coefficients, Jensen convexity, inequality (2.3), and Proposition 2.1.
- [BoundedColorings.lean](Papers/arxiv_2411_16218/BoundedColorings.lean) — Obstruction pairs (2.6), independent $m$-subset sampling, and Proposition 2.3.
- [DensityRainbow.lean](Papers/arxiv_2411_16218/DensityRainbow.lean) — Proposition 2.4 via Markov and Chebyshev variance bounds.
- [ParameterBounds.lean](Papers/arxiv_2411_16218/ParameterBounds.lean) — Section 3 parameter inequalities (3.1)–(3.5) for $k = 2$, $k = 3$, and $k \ge 4$.
- [MainResult.lean](Papers/arxiv_2411_16218/MainResult.lean) — Coordinate permutations, Section 3 dichotomy, Theorem 1.2, and joint non-vacuity checks.

## Formalization Notes

None.

All compiled definitions (Definitions 1.1 and 2.2), Equation (1.1), Proposition 2.1, Proposition 2.3, Proposition 2.4, Section 3 parameter inequalities (3.1)–(3.5) for $k = 2$, $k = 3$ (with $\delta_2 = 2^{-7} t^{-3}$, $m_2 = t^{7t}$, $\delta_1 = \delta_0 = 2^{-10} t^{-29t}$, and $n = t^{30 t^3}$ for $t \ge 2^{20}$), and $k \ge 4$ (for $t \ge 2^{2k+1}$), as well as Theorem 1.2 of `canonical-partite.tex` (`arXiv:2411.16218`) formalize without discrepancy.
