# Distributed Recursion Revisited (`arXiv:2411.09554`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of pooling formulations, Distributed Recursion (DR), Flow-Formulation Successive Linear Programming (`SLP-F`), and Penalty Distributed Recursion (PDR), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The notes below record two statement discrepancies in the compiled source of Zhang, Dong, Wei, Wang, Xu, Chen, and Dai, *Distributed Recursion Revisited* (`arXiv:2411.09554`, submitted 2024-11-14, compiled via `DR_revisited.tex`), together with verified Lean 4 counterexamples on non-degenerate pooling networks and proved amended statements in `Papers/arxiv_2411_09554/Errata.lean`, `Formulations.lean`, and `PenaltyDR.lean` (under standard Lean axioms, inside `namespace Papers.arxiv_2411_09554`).

### 1. Exact Penalty Optimality Direction for `(P)` vs. `(P^p)` (`section_analysis-arXiv.tex:335`)

- **Compiled source location (`arXiv:2411.09554`)**: Section 3.3, `section_analysis-arXiv.tex:335` (paragraph following `\eqref{prob:pooling-P-penalty}` / `\eqref{cons:material-balance-j-ubP}`).
- **Source statement**: *"Under mild conditions, a local minimum of problem `\eqref{prob:pooling-P}` is also a local minimum of problem `\eqref{prob:pooling-P-penalty}`, provided that `\mu_{jk}` and `\nu_{jk}` are larger than the optimal Lagrange multipliers for the nonlinear constraints `\eqref{cons:material-balance-j-lb}` and `\eqref{cons:material-balance-j-ub}`; see Luenberger (2021, Chapter 13, Exact Penalty Theorem)."*
- **Note**: Both `(P)` (`\eqref{prob:pooling-P}`) and `(P^p)` (`\eqref{prob:pooling-P-penalty}`) are maximization problems (`\max_{y,\alpha}` and `\max_{y,\alpha,s}`), and the nonnegative slack penalty `- \sum_{j,k} (\mu_{jk} s_{jk}^{\min} + \nu_{jk} s_{jk}^{\max})` is subtracted in `(P^p)` under the constraints `s_{jk}^{\min}, s_{jk}^{\max} \ge 0`, `\dots + s_{jk}^{\min} \ge \dots`, and `\dots - s_{jk}^{\max} \le \dots`. Whenever any weight satisfies `\mu_{jk} > 0` or `\nu_{jk} > 0`, increasing the corresponding slack variable preserves feasibility while strictly decreasing the objective, so `(P^p)` has no feasible local minimizers (`not_isLocalMinOn_pPenalty`, and likewise `not_isLocalMinOn_fPenalty` for `(F^p)`).
- **Lean counterexamples**:
  - `err1Network` (`err1Network_isWellPosed`, `err1Network_standard_arcWeights`, satisfying standard weight signs `w_{in} \le 0`, `w_{out} \ge 0`): `(err1YStar, err1AlphaStar)` is a global minimizer of `(P)` (`err1_isMinOn_P`) with `0 < poolOutflow` (`err1_poolOutflow_pos`), LICQ (`err1_hasLICQ`), and unique KKT multipliers `λ^{\min} = 0`, `λ^{\max} = 1` on `toNLP_P` (`err1_isKKTPoint`), yet for any `μ > 0` and `ν > 1` (e.g., `μ = 1`, `ν = 2`), `((err1YStar, err1AlphaStar), 0, 0)` is not a local minimizer of `(P^p)` (`err1_not_isLocalMinOn_pPenalty`).
  - `haverlyNetwork` (`haverlyNetwork_isWellPosed`): `(haverlyYStar, haverlyAlphaStar)` is a global maximizer of `(P)` (`haverly_isMaxOn_P`) satisfying LICQ (`haverly_hasLICQ`) with KKT multipliers `(0, 1)` on `(P)^-` (`haverly_isKKTPoint_neg`); for `μ > 0`, `ν > 1`, `((haverlyYStar, haverlyAlphaStar), 0, 0)` is a local maximizer of `(P^p)` (`haverly_isLocalMaxOn_pPenalty`) while not being a local minimizer (`haverly_not_isLocalMinOn_pPenalty`). Combined in `erratum1_counterexamples_and_repair`.
- **Formalized statement**: A local **maximum** of `(P)` satisfying `C^1` regularity and LICQ becomes a local **maximum** of `(P^p)` at zero slack when `μ_{jk} > λ^*_{\min,jk}` and `ν_{jk} > λ^*_{\max,jk}` for the unique KKT multipliers of the negated minimization program `(P)^-` (`isLocalMaxOn_pPenalty_of_hasLICQ` in `Formulations.lean`, proved from `Optimization.isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_contDiffAt_hasLICQ`).

### 2. Swapped Penalty Parameter Indices in Algorithm 4 (`section_analysis-arXiv.tex:394–395`)

- **Compiled source location (`arXiv:2411.09554`)**: Section 3.3, Algorithm 4, `section_analysis-arXiv.tex:394–395`.
- **Source statement**: Line 394 updates `\mu_{jk} \leftarrow \delta \mu_{jk}` if `[s^{t+1}]_{jk}^{\max} > 0`, and line 395 updates `\nu_{jk} \leftarrow \delta \nu_{jk}` if `[s^{t+1}]_{jk}^{\min} > 0`.
- **Note**: In `(PSLP(y^t))` (`\eqref{prob:pooling-F-PSLP}`), `μ_{jk}` weights `s_{jk}^{\min}` (the lower-bound slack in `\eqref{yPSLP:material-balance-j-lb}`) and `ν_{jk}` weights `s_{jk}^{\max}` (the upper-bound slack in `\eqref{yPSLP:material-balance-j-ub}`). Lines 394–395 invert the pairing (`alg4VerbatimUpdate`): when a lower-bound violation `[s^{t+1}]_{jk}^{\min} > 0` occurs, `alg4VerbatimUpdate` multiplies `ν_{jk}` rather than `μ_{jk}`, leaving the active penalty weight `μ_{jk}` unchanged.
- **Lean counterexample**: On the well-posed network `err2Network` (`err2Network_isWellPosed`) initialized at `err2Y0` (infeasible for `(F)`, `err2_y0_not_isFFeasible`) with Section 4 parameter defaults `μ₀ = ν₀ = 1` (`err2UnitPenalty`) and `δ = 10`, step `t = 0` uniquely selects `(err2Y0, err2SMin1, 0)` with `s^{\min} = 1 > 0` and `s^{\max} = 0` (`err2_step0_unique_max`). Any trajectory using `alg4VerbatimUpdate` keeps `μ_t = 1` while `ν_t = 10^t` for all `t`, stalling permanently at `err2Y0` with `s^{\min}_{t+1} = 1 ≠ 0` (`err2_verbatim_stalls`).
- **Formalized statement**: Matching each slack to its own penalty parameter (`pslpMatchedUpdate` in `PenaltyDR.lean`: update `μ_{jk} ← δ μ_{jk}` when `[s^{t+1}]_{jk}^{\min} > 0` and `ν_{jk} ← δ ν_{jk}` when `[s^{t+1}]_{jk}^{\max} > 0`) raises `μ₁ = 10, ν₁ = 1` after step 0 on `err2Network`, immediately making `(err2YOpt, 0, 0)` the unique global maximizer of `(PSLP)` (`err2_matched_recovers_global_opt`, `erratum2_counterexample_and_repair`), which is `(F)`- and `(P)`-feasible and attains the global maximum `7/2` (`err2_yOpt_isMaxOn_F`).

## Source & Attribution

- **Title**: *Distributed Recursion Revisited*
- **Author(s)**: Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei Wei, Yan-Ru Wang, Ze-Jin Xu, Wei-Kun Chen, Yu-Hong Dai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.09554 (`arXiv:2411.09554v1`, submitted 2024-11-14; single arXiv version); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope covered**: All mathematical definitions, optimization formulations (`(mcf)`, `(P)`, `(F)`, `(F^p)`, `(P^p)`, `(LP(x^t))`, `(SLP)`, `(DR)`, `(SLP-F)`, `(PSLP)`), algorithmic fixed-point theorems (Algorithms 1–4), smoothness and non-differentiability results for pool qualities `q_{\ell k}(y)`, Lasdon–Joffe (1990) positive-outflow equivalence, Greenberg (1995) zero-outflow blocking, the main equivalence theorem between `(DR)` and `(SLP-F)` (including the commutative diagram `fig:relationship-nlp-lp`), objective dominance of `(PSLP)` over `(DR)`/`(SLP-F)`, and verified repairs for two statement discrepancies in Section 3.3 (`Errata.lean`, `## Formalization Notes`).
- **Exclusions**: Empirical Julia/Gurobi computational benchmarks in Section 4 (`section_computational_result-arXiv.tex`, Tables 1–2 and optimality-gap performance profiles) are numerical experiments outside the mathematical formalization. The un-`\input`ed draft file `section_equivalence-arXiv.tex` is not compiled in `DR_revisited.tex` and is excluded.
- **Canonical carriers & library reuse**: Built on `TauCeti.Combinatorics.Network.{Acyclic,SetFlow}` (`TauCeti.Assignment`, `TauCeti.SetFlow`, `TauCeti.Network.ofCapacity`), `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker` (`Optimization.NonlinearProgram`, `HasLICQ`, `IsKKTPoint`), and `PaperLib.Optimization.NonlinearProgramming.ExactPenalty` (`Optimization.ineqSlackPenaltyMaxProgram` and LICQ partial exact-penalty theorems).

## Section-to-Module Map

| Source section / compiled TeX | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (`section_problem-arXiv.tex`) | `Papers/arxiv_2411_09554/Network.lean` | `Vertex`, `CandidateArc`, `Network`, `Network.IsWellPosed`, `Network.toAssignment_isAcyclic`, `Network.objective`, linearity & Fréchet-derivative CLMs |
| Sec. 2.1 & 3.1 & 3.3 | `Papers/arxiv_2411_09554/Formulations.lean` | `Network.IsLinearFlowFeasible`, `Network.IsPFullFeasible`, `Network.IsPFeasible`, `toNLP_P`, `Network.poolQuality`, `Network.IsFFeasible`, `toNLP_F`, `(P) ↔ (F)` equivalence, `Network.IsFPenaltyFeasible`, `Network.IsPPenaltyFeasible`, `isLocalMaxOn_pPenalty_of_hasLICQ`, `not_isLocalMinOn_pPenalty` |
| Sec. 2.2 (`section_problem-arXiv.tex`) | `Papers/arxiv_2411_09554/SLPAndDR.lean` | `linearizeNLP`, `slpBilinearApprox`, `Network.IsSLP_P_Feasible`, `sigmaApproxRaw`, `sigmaApprox`, `qualityError`, `distFactor`, `Network.IsDRRawFeasible`, `Network.IsDRFeasible`, `isDRRawFeasible_iff_exists_isSLP_P_Feasible_of_pos`, `slp_P_blocks_pool_of_poolOutflow_eq_zero_lt`, `exists_slp_P_blocked_drFeasible` |
| Sec. 3.1–3.2 (`section_analysis-arXiv.tex`) | `Papers/arxiv_2411_09554/Equivalence.lean` | `contDiffAt_poolQuality_of_pos`, `fderiv_poolQuality_of_pos`, `not_differentiableAt_poolQuality_mul_flowLJ_of_poolOutflow_eq_zero`, `tauApprox`, `Network.IsSLPF_Feasible`, `toNLP_SLPF`, `sigmaApprox_eq_tauApprox`, `isDRFeasible_iff_isSLPF_Feasible`, `toNLP_DR_eq_toNLP_SLPF`, `alg2_iterate_iff_alg3_iterate` |
| Sec. 3.3 (`section_analysis-arXiv.tex`) | `Papers/arxiv_2411_09554/PenaltyDR.lean` | `Network.IsPSLPFeasible`, `toNLP_PSLP`, `isPSLPFeasible_zero_iff`, `exists_isPSLPFeasible`, `sSup_dr_le_sSup_pslp`, `pslp_fixed_point_isFeasible`, `pslpMatchedUpdate`, `exists_pslp_strictly_better_than_dr`, `haverlyNetwork`, `haverly_hasLICQ`, `haverly_isLocalMaxOn_pPenalty` |
| Sec. 3.3 statement discrepancies (`section_analysis-arXiv.tex:335, 394–395`) | `Papers/arxiv_2411_09554/Errata.lean` | `err1Network`, `err1_isMinOn_P`, `err1_isKKTPoint`, `err1_not_isLocalMinOn_pPenalty`, `erratum1_counterexamples_and_repair`, `alg4VerbatimUpdate`, `err2Network`, `err2_step0_unique_max`, `err2_verbatim_stalls`, `err2_matched_recovers_global_opt`, `erratum2_counterexample_and_repair` |
| Umbrella re-export | `Papers/arxiv_2411_09554.lean` | Public re-export of all six submodules |

All declarations in `Papers/arxiv_2411_09554/` live inside `namespace Papers.arxiv_2411_09554`.
