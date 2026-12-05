# Formalization of `arXiv:2402.02062`: Parsimonious Learning-Augmented Approximations for Dense Instances of NP-hard Problems

This package formalizes all definitions, sampling and randomized-rounding lemmas, algorithms, main theorems, and dense combinatorial optimization applications from *Parsimonious Learning-Augmented Approximations for Dense Instances of $\mathcal{NP}$-hard Problems* (`arXiv:2402.02062`) in Lean 4 (`v4.36.0`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Parsimonious Learning-Augmented Approximations for Dense Instances of $\mathcal{NP}$-hard Problems*
- **Author(s)**: Evripidis Bampis, Bruno Escoffier, Michalis Xefteris
- **Copyright**: \Copyright{Evripidis Bampis, Bruno Escoffier, Michalis Xefteris}
- **Source**: https://arxiv.org/abs/2402.02062 (`arXiv:2402.02062`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2402_02062` and are re-exported by `Papers/arxiv_2402_02062.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_02062/Defs.lean` | Density definitions (`IsDenseGraph`, `IsDenseDigraph`, `IsDenseHypergraph`, `IsDenseKSat`), PIPs and `c`-smoothness, prediction error, LAA framework (`IsConsistent`, `IsSmoothApprox`, `IsRobust`). |
| `Papers/arxiv_2402_02062/Concentration.lean` | Uniform-with-replacement sampling and randomized rounding PMFs; Sampling Lemma 1, General Sampling Lemma, and Linear Randomized Rounding Lemma. |
| `Papers/arxiv_2402_02062/MaxCut.lean` | `Max-CUT` quadratic formulation, balanced-cut lower bounds, LP relaxation, `\textsc{LA-PTAS-Cut}`, Theorem `ptas_0`, and `O(n^{3.5})` runtime bound. |
| `Papers/arxiv_2402_02062/LaaCut.lean` | Boosted Goemans–Williamson rounding via `CslibFrontier`, `\textsc{LAA-Cut}`, and Theorem `MaxcutTime`. |
| `Papers/arxiv_2402_02062/SmoothPoly.lean` | Unique decomposition of smooth polynomials (Lemma `form`), `\textsc{Evaluate}` (Lemma `general_estimation`), `\textsc{Linearize}` (Lemma `error_dependence`), and degree-`d` rounding (Lemma `general_round`). |
| `Papers/arxiv_2402_02062/GeneralPIP.lean` | Binary-search `\textsc{LA-PTAS}`, Theorem `general_theorem`, simultaneous objective and all-constraint feasibility, runtime bounds, and `\textsc{LAA-General}` (Theorem `general-fixed-time`). |
| `Papers/arxiv_2402_02062/Applications.lean` | Dense `Max-k-SAT` and `Max-HYPERCUT(d)` arithmetizations, smoothness proofs, averaging bounds, and `\textsc{LA-PTAS}` guarantees. |
| `Papers/arxiv_2402_02062/GraphApplications.lean` | Dense `Max-DICUT` (oriented and general loopless digraphs, plus equivalence with `Cslib.Algorithms.Lean.MaxDicut.dicutValue`) and `k`-Densest Subgraph (cardinality repair and `\textsc{LA-PTAS}` guarantee). |
| `Papers/arxiv_2402_02062/Witnesses.lean` | Concrete intended-domain joint non-vacuity witnesses for every headline approximation and running-time theorem. |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `Digraph`, `MvPolynomial`, `MeasureTheory`, `ProbabilityTheory`, `Finset`, `Finsupp`, and real analysis.
- **TauCeti**: `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`) for `d`-uniform hypergraphs in `Max-HYPERCUT(d)` and its complete-hypergraph witness.
- **Cslib / CslibFrontier**: `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.BoundedDifferences`, `CslibFrontier.Probability.PMF.{Event,EventBind,Uniform}` for concentration and PMF composition; `CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson` and `CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson` for Goemans–Williamson SDP rounding in `LaaCut`; `CslibFrontier.Algorithms.Lean.MaxDicut.GoemansWilliamson` for `Max-DICUT` cut-value correspondence.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2402_02062.*`) |
| :--- | :--- |
| Definition 1: Density (`main.tex:139-141`) | `IsDenseGraph`, `IsDenseDigraph`, `IsDenseHypergraph`, `IsDenseKSat` |
| Definition 2: Degree-`d` PIP (`main.tex:144-152`) | `PolynomialIntegerProgram`, `PolynomialIntegerProgram.IsDegree`, `PolynomialIntegerProgram.IsFeasibleSol`, `PolynomialIntegerProgram.optValue` |
| Definition 3: `c`-Smooth Polynomial / PIP (`main.tex:156-160`) | `IsSmooth`, `IsSmoothPIP` (see Formalization Note 1) |
| Definition 4: Prediction `error` (`main.tex:165-171`) | `predictionErrorNat`, `predictionError` |
| LAA Framework: Consistency, Robustness, Smoothness (`main.tex:178-183`) | `IsApproxWithProb`, `IsConsistent`, `IsRobust`, `IsSmoothApprox` |
| `Max-CUT` Quadratic Formulation (`main.tex:195, 204-208`) | `maxCutVal`, `maxCutCutVal`, `maxCutOpt`, `maxCutPoly`, `isSmooth_maxCutPoly`, `maxCutCutVal_eq_cslibCutValue` |
| Lemma 1 (`sampling_lemma_1`, `main.tex:233-238`) | `sampling_lemma_1` |
| Prediction Error Propagation (`eq_2`, `eq_4`, `main.tex:243-258`) | `maxCutGoodSample`, `maxCutPredEst_bound`, `maxCutGoodSample_compl_prob` |
| `Max-CUT` Linear Program & Value Bound (`maxcut_opt`, `main.tex:270-300`) | `maxCutLPFeasible`, `maxCutLPObj`, `maxCutLPOpt_bound` |
| Randomized Rounding Lemma (`round_1`, `main.tex:305-308`) | `randomized_rounding_linear_tight`, `randomized_rounding_linear`, `maxCutRoundGood_compl_prob` |
| Algorithm `\textsc{LA-PTAS-Cut}` & Theorem `ptas_0` (`main.tex:217-228, 336-352`) | `laPtasCutPMF`, `laPtasCut_approx`, `laPtasCut_runtime` (see Formalization Note 2) |
| Algorithm `\textsc{LAA-Cut}` & Theorem `MaxcutTime` (`main.tex:123-125, 361-367, 374-376`) | `gwSingleTrial_prob`, `gwBoosted_good_prob`, `laaCutMeasure`, `laaCutVal`, `laaCut_guarantee`, `laaCut_runtime` |
| Smooth Polynomial Magnitude Bound (`main.tex:382`) | `abs_eval_le_two_mul_c_mul_e_mul_pow` |
| Lemma `form`: Smooth Decomposition (`main.tex:386-392`) | `decompConst`, `decompTerm`, `smoothPoly_decomp_unique` |
| General Sampling Lemma (`general_sampling`, `main.tex:473-478`) | `general_sampling` (see Modeling Notes) |
| Algorithm `\textsc{Evaluate}` & Lemma `general_estimation` (`main.tex:480-572`) | `evaluate`, `EvaluateGood`, `evaluate_approx` |
| Algorithm `\textsc{Linearize}` & Lemma `error_dependence` (`main.tex:579-650`) | `LinearConstraint`, `linErrRadius`, `linearize`, `linearize_length_le`, `linearize_feasible_of_evaluateGood`, `linearize_error_dependence` |
| Randomized Rounding for Smooth Polynomials (`general_round`, `main.tex:655-661`) | `randomized_rounding_smooth_poly_tight`, `randomized_rounding_smooth_poly` |
| Algorithm `\textsc{LA-PTAS}` & Theorem `general_theorem` (`main.tex:398-404, 663-689`) | `pipLinearSystem`, `binarySearchInterval`, `laPtasPMF`, `laPtas_approx_prob`, `laPtas_approx`, `laPtasFixedError_approx_feasible`, `exists_binarySearchSteps`, `laPtas_runtime` |
| Algorithm `\textsc{LAA-General}` & Theorem `general-fixed-time` (`main.tex:407-419`) | `laaGeneralMeasure`, `laaGeneralVal`, `laaGeneral_guarantee`, `laaGeneral_runtime` |
| Application 1: Dense `Max-k-SAT` (`main.tex:426-439`) | `clausePoly`, `maxKSatPoly`, `maxKSatPIP`, `isSmooth_maxKSatPoly`, `maxKSatOpt_ge`, `laPtas_maxKSat_approx` |
| Application 2: Dense `Max-DICUT` (`main.tex:694-706`) | `maxDicutPoly`, `maxDicutPIP`, `maxDicutVal_eq_cslibDicutValue`, `isSmooth_maxDicutPoly_oriented`, `isSmooth_maxDicutPoly`, `maxDicutOpt_ge_balanced`, `laPtas_maxDicut_approx` (see Formalization Note 3) |
| Application 3: Dense `Max-HYPERCUT(d)` (`main.tex:708-711`) | `hyperedgePoly`, `maxHypercutPoly`, `maxHypercutPIP`, `isSmooth_maxHypercutPoly`, `maxHypercutOpt_ge`, `laPtas_maxHypercut_approx` |
| Application 4: `k`-Densest Subgraph (`main.tex:713-725`) | `densestSubgraphObj`, `cardConstrPoly`, `densestSubgraphPIP`, `isSmoothPIP_densestSubgraphPIP`, `densestSubgraphOpt_ge`, `densestSubgraph_repair`, `laPtas_densestSubgraph_approx` (see Formalization Note 4) |

## Formalization Notes

During formalization of `arXiv:2402.02062`, four minor statement/proof-step discrepancies in the source preprint required explicit precision in Lean. In each case we commit a public compiling witness under standard Lean axioms together with the sharp repaired lemma and full downstream theorem proofs:

1. **Exponent in the definition of `c`-smoothness (`main.tex:157`, `arXiv:2402.02062`)**: Definition 3 prints the coefficient bound for each degree-`i` monomial as `c * n^(d - 1)` instead of the Arora–Karger–Karpinski bound `c * n^(d - i)` used throughout the rest of the paper (e.g., Lemma `form` at `main.tex:386-392`). As witnessed by `Papers.arxiv_2402_02062.literal_smooth_def_counterexample`, the quadratic polynomial `4 X_0 X_1` on `n = 4` variables satisfies the literal `1 * n^(2 - 1) = 4` bound yet cannot be decomposed with `1`-smooth degree-`1` factors. `IsSmooth c d p` uses the intended `c * n^(d - i)` bound, under which `smoothPoly_decomp_unique` and all downstream theorems hold in full.
2. **`Max-CUT` averaging lower bound for odd `n` (`main.tex:347`, `arXiv:2402.02062`)**: The proof of Theorem `ptas_0` writes `|OPT| ≥ |E|/2 = δ n(n-1)/2 ≥ δ n^2/4` for all `n ≥ 2`. Because `|E| = δ n(n-1)/2`, half the edges is `δ n(n-1)/4`, and even the sharp balanced-cut bound `δ n^2/4` holds only for even `n`: on `K_3` (`δ = 1`, `n = 3`), `maxCutOpt = 2 < 9/4`, proved in `Papers.arxiv_2402_02062.maxCutOpt_complete_three_lt`. We prove both the sharp even-`n` bound `maxCutOpt_ge_even` (`≥ δ n^2/4`) and the universal balanced-cut bound `maxCutOpt_ge_balanced` (`≥ δ (n^2 - 1)/4` for all `n ≥ 2`). Theorem `ptas_0` (`laPtasCut_approx`) and Theorem `MaxcutTime` (`laaCut_guarantee`) still hold with the paper's exact constant `8` by absorbing the `O(1)` odd-`n` term into the `ε`-budget for sufficiently large `n`.
3. **`Max-DICUT` smoothness and odd-`n` averaging bound (`main.tex:696, 701, 704`, `arXiv:2402.02062`)**: On a general loopless directed graph allowing antiparallel arc pairs `(u, v)` and `(v, u)`, both arcs contribute `-X_u X_v`, making the degree-`2` coefficient `-2`; thus `maxDicutPoly` is `2`-smooth rather than `1`-smooth, as witnessed on the complete loopless digraph on `Fin 2` by `Papers.arxiv_2402_02062.maxDicutPoly_not_one_smooth_complete_two`. For oriented (asymmetric) digraphs, `isSmooth_maxDicutPoly_oriented` establishes `1`-smoothness and `laPtas_maxDicut_approx` recovers the paper's exact `32 e * error / (δ |S|)` factor; for general loopless digraphs, `isSmooth_maxDicutPoly` gives `2`-smoothness and a `64 e * error / (δ |S|)` factor. Similarly, `|OPT| ≥ δ n^2/4` (`main.tex:701`) fails for odd `n` (`Papers.arxiv_2402_02062.maxDicutOpt_complete_three_lt`: on complete loopless `Fin 3`, `|OPT| = 2 < 9/4`), and is repaired via `maxDicutOpt_ge_balanced` (`|OPT| ≥ δ (n^2 - 1)/4`), with the `O(1)` gap absorbed into `ε` for sufficiently large `n`.
4. **`k`-Densest Subgraph averaging lower bound (`main.tex:716`, `arXiv:2402.02062`)**: Averaging over all `k`-vertex subsets of a `δ`-dense graph gives the exact lower bound `|OPT| ≥ δ k(k - 1)/2` (`Papers.arxiv_2402_02062.densestSubgraphOpt_ge`), which is strictly below `γ^2 δ n^2 / 2` on finite graphs: on `K_4` with `k = 2` and `γ = 1/2`, `|OPT| = 1 < 2`, witnessed by `Papers.arxiv_2402_02062.densestSubgraphOpt_complete_four_lt`. Since `δ k(k - 1)/2 ≥ γ^2 δ n^2/2 - O(n)`, `laPtas_densestSubgraph_approx` absorbs the `O(n)` term into `ε` for sufficiently large `n` and recovers the multiplicative `(1 - ε - 16 e * error / (γ^2 δ |S|))` guarantee on exact `k`-vertex subgraphs obtained via `densestSubgraph_repair`.

### Modeling Notes

- **Explicit sample-size constant in `general_sampling` (`main.tex:474`)**: Lemma `general_sampling` states `d ≥ 0` with `g = Θ(f d β / ε^3)`. To cover `d = 0` uniformly alongside `d ≥ 1`, `Papers.arxiv_2402_02062.general_sampling` uses the explicit threshold `6 (f + 1) (d + 1) β ln n / min ε (ε^2)` (and `evaluate_approx` handles `d = 0` deterministically).

- **Parametric LP / SDP solver running times**: Following `main.tex:351, 362, 403, 688`, the running-time theorems (`laPtasCut_runtime`, `laaCut_runtime`, `laPtas_runtime`, `laaGeneral_runtime`) are parameterized over any LP solver cost `T_LP v r ≤ C_LP * (max v r)^(5/2)` (e.g., Vaidya's algorithm) and parallel approximation algorithm cost `T_GW` / `T_ALG`, paired with the verified structural constraint counts (`2 n` for `Max-CUT`, `4 (m + 1) n^(d - 1)` for `pipLinearSystem`) and binary-search iteration bound `exists_binarySearchSteps` (`T ≤ 12 ln(c n^d)`).
- **Joint non-vacuity**: `Papers/arxiv_2402_02062/Witnesses.lean` explicitly inhabits all hypotheses of every headline approximation and running-time theorem simultaneously on concrete non-degenerate instances (`K_n`, dense `2`-SAT, oriented transitive tournament, complete `3`-uniform hypergraph, and concrete polynomial solver costs).
