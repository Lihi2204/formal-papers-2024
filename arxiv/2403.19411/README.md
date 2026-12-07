# Formalization of `arXiv:2403.19411`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical formulations, computational complexity reductions, Indicator Diving heuristic, and performance evaluation metrics from Halbig, Hoen, Gleixner, Witzig, and Weninger (`arXiv:2403.19411`).

## Source & Attribution

- **Title**: *A diving heuristic for mixed-integer problems with unbounded semi-continuous variables*
- **Author(s)**: Katrin Halbig, Alexander Hoen, Ambros Gleixner, Jakob Witzig, Dieter Weninger
- **Copyright**: Copyright © 2024 Katrin Halbig, Alexander Hoen, Ambros Gleixner, Jakob Witzig, Dieter Weninger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19411 (`arXiv:2403.19411v2`, submitted 2024-03-28, dated October 2024); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Semi-continuous variable domains `{0} ∪ [s, u]` (`u : WithTop ℝ`), polyhedral recession-cone dichotomy, lifted `(y, z)` convex hulls, Jeroslow–Vielma mixed-binary linear unrepresentability for `u = ∞`, and scalar Big-$M$ vs. indicator formulations (`PaperLib.Optimization.SemiContinuous.Basic`, `PaperLib.Optimization.SemiContinuous.Formulations`).
  - Mixed-integer linear programs with bounded and unbounded semi-continuous variables, exact equivalence of the indicator reformulation, Big-$M$ vs. indicator LP relaxations, and strict three-way LP/MIP objective gap separation (`Papers/arxiv_2403_19411/Formulations.lean`).
  - Algebraic reduction from 0-1 integer programming and Turing-machine polynomial-time Karp reductions (`Computability.PolyTimeManyOneReducible`) from `Partition` and `ZeroOneIP` to the semi-continuous MIP decision problem (`Papers/arxiv_2403_19411/Formulations.lean`, `Papers/arxiv_2403_19411/Complexity.lean`).
  - The Indicator Diving heuristic (Algorithm 1): candidate set characterization `K = ∅ ↔ IsIndFeasible`, indicator score function, sigmoid scaling into `(-300, -100)`, three-tier priority separation, `0.5 * s_j` rounding and bound rules, validity preservation, permanent fixing of indicator variables, boundedness-independence across finite and infinite upper bounds, recursive soundness, and an exact root-node execution trace on `gapBenchmarkMIP` (`Papers/arxiv_2403_19411/IndicatorDiving.lean`).
  - Heuristic performance evaluation metrics: primal gap `PG(R)`, primal integral `PI`, and shifted geometric mean `sgm`, including range bounds, monotonicity under improving incumbents, early-incumbent reward theorems, AM–GM upper bound, and shift monotonicity (`Papers/arxiv_2403_19411/Metrics.lean`).
- **Out of formalization scope**:
  - Empirical solver benchmarks in Section 4 (`section_results.tex`, lines 10–31 and 72–319: SCIP 9.0 / SoPlex 6.0.3 runs on `SCM`, `Cellphone`, and `MIPLIB 2017` test sets) and open research questions in Section 5 (`section_conclusions.tex`).

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Single-variable theory) | `PaperLib/Optimization/SemiContinuous/Basic.lean` | `Optimization.semiContDomain`, `Optimization.semiContCost`, `Optimization.convexHull_semiContLiftedSet_coe`, `Optimization.not_isClosed_convexHull_semiContLiftedSet_top`, `Optimization.no_mixedBinaryLinearFormulation_unbounded_semiCont` |
| Section 2 (Scalar Big-$M$ vs. indicator) | `PaperLib/Optimization/SemiContinuous/Formulations.lean` | `Optimization.SatisfiesSemiContBigM`, `Optimization.SatisfiesSemiContInd`, `Optimization.exists_satisfiesSemiContInd_iff`, `Optimization.indLPRelax_obj_lt_bigMLPRelax_obj` |
| Sections 1–2 (MIP formulations & LP relaxations) | `Papers/arxiv_2403_19411/Formulations.lean` | `Papers.arxiv_2403_19411.SemiContMIP`, `SemiContMIP.IsOrigFeasible`, `SemiContMIP.IsIndFeasible`, `SemiContMIP.hasFeasibleWithValueLe_iff_ind`, `SemiContMIP.IsIndLPRelaxFeasible`, `gapBenchmarkMIP_strict_three_way_gap`, `ZeroOneIP.toSemiContMIP_hasFeasibleWithValueLe_iff` |
| Section 1 (NP-hardness Karp reductions) | `Papers/arxiv_2403_19411/Complexity.lean` | `Papers.arxiv_2403_19411.IntSemiContMIPDecision`, `semiContMIPDecisionLanguage`, `polyTimeManyOneReducible_partition_zeroOneIP`, `polyTimeManyOneReducible_zeroOneIP_semiContMIP`, `polyTimeManyOneReducible_partition_semiContMIP` |
| Section 3 (Indicator Diving heuristic) | `Papers/arxiv_2403_19411/IndicatorDiving.lean` | `Papers.arxiv_2403_19411.candidateSet`, `candidateSet_eq_empty_iff_isIndFeasible`, `indScore`, `sigmoidScale`, `divingScore`, `indRound`, `indBound`, `boundedness_independence`, `runIndicatorDiving`, `runIndicatorDiving_sound`, `gapBenchmarkMIP_indicatorDiving_finds_optimal` |
| Section 4 (Performance metrics) | `Papers/arxiv_2403_19411/Metrics.lean` | `Papers.arxiv_2403_19411.primalGapVal`, `primalGapObj`, `primalIntegral`, `primalIntegral_single_incumbent_lt`, `shiftedGeomMean`, `shiftedGeomMean_le_arithMean`, `shiftedGeomMean_mono_shift` |
| Umbrella export | `Papers/arxiv_2403_19411.lean` | Re-exports `Formulations`, `Complexity`, `IndicatorDiving`, and `Metrics` |
