# Scalarization via Utility Functions in Multi-Objective Optimization (`arXiv:2401.13831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, Cobb–Douglas / Leontief / CES scalarizations, algorithmic convergence theory, and Slater-point reduction in `main3.tex` (`arXiv:2401.13831v1`, 2024-01-24).

## Formalization Notes

### Statement and Proof Notes (`arXiv:2401.13831`)

This document records mathematical statement discrepancies and proof/notation notes observed when formalizing `main3.tex` (`arXiv:2401.13831`, compiled lines 1–1706) in Lean 4 under the paper's standing assumptions from Section 2 (closed convex `K`, convex `f_j`, and nonempty bounded disagreement feasible set `{x ∈ K | f_j(x) ≤ a_j}`). Every statement-level note below is backed by a compiling counterexample satisfying all standing assumptions of the source paper.

### 1. Statement Discrepancies Requiring Amended Hypotheses

### 1.1 Omitted Slater condition in Cobb–Douglas, Leontief, and negative-`ρ` CES propositions
- **Source locations**:
  - Proposition 3.4 (iii) (`main3.tex:534`),
  - Proposition 3.5 (Cobb–Douglas objective uniqueness, `main3.tex:540–542`),
  - Proposition 3.6 (ii) (Cobb–Douglas Pareto recovery, `main3.tex:565`),
  - Proposition 3.11 (iii) (`main3.tex:771`),
  - Proposition 3.17 (iii) (`main3.tex:984`),
  - Proposition 3.18 (CES objective uniqueness for `ρ < 0`, `main3.tex:999–1001`),
  - Proposition 3.19 (ii) (CES Pareto recovery for `ρ < 0`, `main3.tex:1010`).
- **Note**: Each statement assumes strictly positive weights `α_j > 0` (`j = 1, ..., m`) and concludes either that every scalarizer is a Slater point (`f_j(x^*) < a_j`), that all scalarizers share the same objective vector `f(\widehat x) = f(\widetilde x)`, or that every scalarizer is Pareto optimal (`x^* ∈ P`), without assuming the Slater condition (`SatisfiesDisagSlater K f a`) for (2). When no Slater point exists, one constraint `f_{j_0}(x) = a_{j_0}` can hold identically on `disagFeasibleSet K f a`, making `uCD`, `uMIN`, and `uCES` (`ρ < 0`) vanish on the entire disagreement feasible set.
- **Formalization**: `isSlaterPoint_of_isScalarOpt_uCD`, `apply_eq_of_isScalarOpt_uCD`, `isEfficient_of_isScalarOpt_uCD`, `isSlaterPoint_of_isScalarOpt_uMIN`, `isSlaterPoint_of_isScalarOpt_uCES`, `apply_eq_of_isScalarOpt_uCES_of_neg_rho`, and `isEfficient_of_isScalarOpt_uCES_of_neg_rho` take `(hsl : SatisfiesDisagSlater K f a)`.
- **Counterexample**: [`counterexample_omitted_slater`](Papers/arxiv_2401_13831/Counterexamples.lean) (`K = [0, 1]`, `f(x) = (0, x)`, `a = (0, 1)`, `α = (1, 1)`, `xHat = 0`, `xTilde = 1`): all standing assumptions hold and both `0` and `1` maximize `uCD`, `uMIN`, and `uCES` (`κ = 1/2, ρ = -1`), yet `1` is neither a Slater point nor Pareto optimal and `f(0) ≠ f(1)`.

### 1.2 Strict monotonicity of `uCES` on `ℝ^m_+` when `ρ < 0`
- **Source location**: Proposition 3.15 (iii) (`main3.tex:909`).
- **Note**: The proposition states that if `α_j > 0` for all `j`, then `u_CES` is strictly monotone on its domain `ℝ^m_+` (with `ρ ∈ (-∞, 1] \ {0}` in force from `main3.tex:877`). For `ρ < 0` and `m ≥ 2`, `u_CES` extends continuously to `0` on every boundary point having some zero coordinate `y_{j_0} = 0`, so increasing a different coordinate leaves `u_CES` equal to `0`. Thus `u_CES` is strictly monotone on `ℝ^m_+` when `0 < ρ ≤ 1`, and strictly monotone on `ℝ^m_{++}` (the interior of its domain) when `ρ < 0`.
- **Formalization**: Split into `isUtilityStrictMonoOn_uCES_nonnegOrthant` (`0 < ρ`) and `isUtilityStrictMonoOn_uCES_posOrthant` (`ρ ≠ 0`) in `Papers/arxiv_2401_13831/CES.lean`.
- **Counterexample**: [`not_isUtilityStrictMonoOn_uCES_nonnegOrthant_of_neg`](Papers/arxiv_2401_13831/CES.lean) (`[Nontrivial ι]`, any `α > 0`, `κ > 0`, `ρ < 0`).

### 1.3 CES objective uniqueness at `ρ = 1`
- **Source location**: Proposition 3.18 (`main3.tex:999–1001`).
- **Note**: The statement concludes `f(\widehat x) = f(\widetilde x)` for all scalar solutions whenever `α_j > 0` (`∀ j`) and `κ ∈ (0, 1)`, without excluding `ρ = 1` (the proposition cites Proposition 3.16, whose strict concavity parts cover `ρ ∈ (0, 1)` and `ρ < 0`, omitting `ρ = 1`). When `ρ = 1`, `u_CES(y) = (∑ α_j y_j)^κ` depends only on the weighted sum `∑ α_j y_j`, so distinct objective vectors with equal weighted sum can both be maximizers even under `SatisfiesDisagSlater`, compactness, convexity, `α_j > 0`, and `κ ∈ (0, 1)`.
- **Formalization**: `apply_eq_of_isScalarOpt_uCES_of_pos_rho` assumes `0 < ρ` and `ρ < 1`, while `apply_eq_of_isScalarOpt_uCES_of_neg_rho` assumes `ρ < 0` and `SatisfiesDisagSlater K f a`.
- **Counterexample**: [`counterexample_ces_uniqueness_rho_one`](Papers/arxiv_2401_13831/Counterexamples.lean) (`K = {(x_0, x_1) ≥ 0 | 1 ≤ x_0 + x_1 ≤ 2}`, `f = id`, `a = (2, 2)`, `α = (1, 1)`, `κ = 1/2`, `ρ = 1`, `xHat = (1, 0)`, `xTilde = (0, 1)`).

### 1.4 Pareto efficiency vs. Geoffrion proper efficiency in inverse scalarizations
- **Source locations**:
  - Theorem 3.7 (ii) (`main3.tex:576`),
  - Theorem 3.20 (ii) (`main3.tex:1021`),
  - Theorem 3.21 (i) (`main3.tex:1091`).
- **Note**: Each claim assumes only Pareto optimality (`\widehat x ∈ P`) and applies a positive linear scalarization theorem (Ehrgott 2005, Theorem 4.1) to obtain strictly positive weights `α_j > 0` such that `\widehat x` solves the utility scalarization. On convex multi-objective problems, Pareto optimal points that are not Geoffrion properly efficient need not maximize `uCD` or `uCES` for any strictly positive weights `α`, even when `\widehat x` is a Slater point.
- **Formalization**: `exists_pos_weights_isScalarOpt_uCD_of_isGeoffrionProperlyEfficient`, `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_neg`, and `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_pos` require `Multiobjective.IsGeoffrionProperlyEfficient K f xHat`.
- **Counterexamples**: [`not_scalarOpt_unitDisk_uCD`](Papers/arxiv_2401_13831/Counterexamples.lean) and [`not_scalarOpt_unitDisk_uCES`](Papers/arxiv_2401_13831/Counterexamples.lean) on the unit disk `x_0^2 + x_1^2 ≤ 1` with `f = id`, `a = (1, 1)`, and `xHat = (-1, 0)`.

### 1.5 Non-Slater boundary points in Theorem 3.21 (i) for `0 < ρ < 1`
- **Source location**: Theorem 3.21 (i) (`main3.tex:1091`).
- **Note**: For `ρ ∈ (0, 1]`, part (i) assumes only that `\widehat x ∈ P` is feasible (`f(\widehat x) ≤ a`) rather than a Slater point (`f(\widehat x) < a`). When `0 < ρ < 1` and some constraint is active (`f_j(\widehat x) = a_j`), the utility term `(a_j - f_j(x))^ρ` has infinite right slope at `f_j(\widehat x) = a_j`, so even a Geoffrion properly efficient feasible point under `SatisfiesDisagSlater` can fail to solve (19) for every strictly positive weight vector `α`. (At `ρ = 1`, feasibility suffices because `z^1` is linear.)
- **Formalization**: `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_pos` adds `ρ = 1 ∨ IsSlaterPoint K f a xHat`.
- **Counterexample**: [`not_scalarOpt_uCES_boundary_of_pos_rho_lt_one`](Papers/arxiv_2401_13831/Counterexamples.lean) (`K = [0, 2]`, `f(x) = (x, 2 - x)`, `a = (1, 2)`, `xHat = 1`, with Slater point `1/2`).

### 1.6 Step feasibility `x^k + α^k d^k ∈ K` in Lemma 4.2 (iv)
- **Source location**: Lemma 4.2 (iv) (`main3.tex:1316–1317`, proof `main3.tex:1349`).
- **Note**: Part (iv) asserts that any stepsize `α^k ∈ (0, 2(1 - γ)β / L]` satisfies the Armijo increase condition, omitting the feasibility condition `x^k + α^k d^k ∈ K` (needed in the proof at `main3.tex:1349` to place `[x^k, x^k + α^k d^k] ⊆ \mathcal{L}_{x^0}`). When `2(1 - γ)β / L > 1`, `x^k + α^k d^k` can leave `K` (and exit `dom h`, sending `h` to `-∞`) even when `d^k` is the projected-gradient direction with `x^k + d^k ∈ K`. For projected-gradient directions, `x^k + α^k d^k ∈ K` holds automatically whenever `α^k ≤ 1` by convexity of `K` (used in `le_of_isBacktrackStep` via `min 1 (2(1 - γ)β / L)`).
- **Formalization**: `armijo_of_le_lipschitz_bound` adds `(hxkα_K : xk + α • dk ∈ K)`.
- **Counterexample**: [`counterexample_armijo_lipschitz_requires_mem`](Papers/arxiv_2401_13831/AlgorithmCounterexamples.lean) (`K = [0, 1]`, `f(x) = (x - 1/2)^4 + 10x`, `a = 10`, `u = uCD 1`, `x^0 = x^k = 1/2`, `d^k = -1/2` projected gradient with `τ = 1/20`, `L = 3`, `β = 20`, `γ = 1/2`, `α = 5 ≤ 20/3`).

### 1.7 Uniform positive lower bound on `α^k_{base}` in Theorem 4.4
- **Source location**: Theorem 4.4 (`main3.tex:1385–1388`, proof `main3.tex:1390`) and Remark 4.3 (`main3.tex:1375–1381`).
- **Note**: Remark 4.3 allows any `α^k_{base} > 0`, whereas the proof of Theorem 4.4 restarts backtracking with `α^k_{base} > 2(1 - γ)β / L` for all `k` (or any uniform positive lower bound `∃ η₀ > 0, ∀ k, η₀ ≤ α^k_{base}`). Without such a lower bound, choosing `α^k_{base} → 0` allows backtracking to accept `j^k = 0` at every step so that `x^k` converges to a non-stationary, non-optimal Slater point.
- **Formalization**: `isScalarOpt_of_mem_clusterSet_projectedGrad` adds `(hη₀ : 0 < η₀)` and `(hαBase : ∀ k, η₀ ≤ αBase k)`.
- **Counterexample**: [`counterexample_convergence_requires_alphaBase_lower_bound`](Papers/arxiv_2401_13831/AlgorithmCounterexamples.lean) (`K = [-1, 1]`, `f(x) = x^2`, `a = 1`, `u = uCD 1`, `τ = 1`, `γ = δ = 1/2`, `α^k_{base} = 2^{-(k+3)}`, `x^0 = 1/2`, converging to `xBar ∈ [1/4, 1/2]` rather than the global maximizer `0`).

### 2. Proof-Level and Notation Notes (Statements Valid Verbatim)

- **Leontief inverse scalarization proof (Theorem 3.13 (i), `main3.tex:804–828`)**: The theorem statement holds as written (`exists_nonneg_weights_isScalarOpt_uMIN_of_isEfficient`), but setting `α_j = 0` for active constraints `f_j(\widehat x) = a_j` makes `\min_j α_j (a_j - f_j(\widehat x)) = 0 ≠ 1 = α_j (a_j - f_j(\widehat x))` for `j ∈ J_>(\widehat x)` whenever any constraint is active (`counterexample_leontief_proof_min_ne` in `Papers/arxiv_2401_13831/Counterexamples.lean`); line 827 also writes `J_0(\widehat x)` for `J_>(\widehat x)`. Placing weight `1` on a single strict index `jBar ∈ J_>(\widehat x)` (from Proposition 2.5) and `0` elsewhere repairs the proof.
- **Theorem 4.5 (iii) (`main3.tex:1459, 1470`)**: Prints `|J| = m` where `|\overline{J}| = m` is meant (`efficient_of_card_badDisagIndices_eq`).
- **Compromise programming remark (Section 3.3, `main3.tex:1176`)**: Prints `I_j = 1 / (a_j - \min_{j=1,\ldots,m} f_j(x))` where `\min_{x \in K} f_j(x)` (or `\min_{x \in K} g_j(x)`) is intended; unused downstream because `b = 0` is taken.
- **Appendix proofs (`main3.tex:1601, 1611`)**: Proposition 3.3 (i) divides by `α = ∑ α_j` (the trivial constant case `α = 0` holds separately), and line 1611 prints `u_{\text{CES}}(\widehat y)` for `u_{\text{CD}}(\widehat y)`.
- **Generalization (Proposition 3.3 (iii), `main3.tex:508`)**: Pseudoconcavity of `uCD` on `posOrthant ι` holds for all `α_j ≥ 0` without assuming `1 < ∑ α_j` (`isPseudoconcaveRealOn_uCD_posOrthant`).

## Source & Attribution

- **Title**: *Scalarization via utility functions in multi-objective optimization*
- **Author(s)**: Lorenzo Lampariello, Simone Sagratella, Valerio Giuseppe Sasso, Vladimir Shikhman
- **Copyright**: Copyright © 2024 Lorenzo Lampariello, Simone Sagratella, Valerio Giuseppe Sasso, Vladimir Shikhman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13831 (`arXiv:2401.13831`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: All paper declarations live inside `namespace Papers.arxiv_2401_13831` and are exported via `Papers/arxiv_2401_13831.lean`.
- **Amended statement discrepancies**: Seven statement-level discrepancies and several minor proof/notation discrepancies discovered during formalization are documented with compiling counterexamples in [`## Formalization Notes`](#formalization-notes); all affected theorems are formalized with the amended hypotheses and explicit counterexamples refuting the omitted conditions under the paper's standing assumptions.
- **Empirical Section 5 boundary**: Section 5 ("Portfolio-selection and numerical results", lines 1525–1589) describes numerical experiments on historical Thomson Reuters Datastream DJIA ($n = 28$) and NDX ($n = 91$) datasets (`Figures/DIJA_Frontier.png`, `Figures/NDX_Frontier.png`, Table I); while the proprietary financial time series and numerical benchmark tables are not formalized, [`portfolio_scalarization_witness`](Papers/arxiv_2401_13831/Witnesses.lean) formally instantiates the Section 5 Markowitz–ESG quadratic-risk / linear-return / linear-ESG simplex optimization model on `EuclideanSpace ℝ (Fin 2)` across `uCD`, `uMIN`, and `uCES`.

## Modules & Source Correspondence

| Module | Source Coverage (`main3.tex`, compiled L1–1706) | Key Declarations (`Papers.arxiv_2401_13831`) |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2 (L150–381): orthants, (2), Slater condition (Definition 2.3), (3), Definition 2.7 (barrier), Definition 2.9 (monotonicity), pseudoconcavity | `nonnegOrthant`, `posOrthant`, `disagFeasibleSet`, `SatisfiesDisagSlater`, `IsSlaterPoint`, `scalarObj`, `IsScalarOpt`, `IsBarrierUtility`, `IsUtilityMonoOn`, `IsUtilityWeaklyStrictMonoOn`, `IsUtilityStrictMonoOn`, `IsConcaveUtility`, `IsStrictConcaveUtilityOn`, `IsPseudoconcaveRealOn` |
| `Framework.lean` | Section 2 (L206–429): Propositions 2.4–2.6, 2.8, Theorem 2.10, Propositions 2.11–2.13 | `weaklyEfficient_of_not_satisfiesDisagSlater`, `exists_lt_of_isWeaklyEfficient_of_slater`, `mem_disagFeasibleSet_of_isScalarOpt`, `isSlaterPoint_of_isScalarOpt_of_isBarrier`, `isWeaklyEfficient_of_isScalarOpt`, `isEfficient_of_isScalarOpt`, `isEfficient_of_isScalarOpt_of_isSlaterPoint`, `isConcaveUtility_scalarObj`, `isPseudoconcaveRealOn_scalarObj_slaterSet`, `exists_isScalarOpt`, `apply_eq_of_isScalarOpt`, `apply_eq_of_isScalarOpt_of_isSlaterPoint` |
| `CobbDouglas.lean` | Section 3.1 & Appendix (L436–511, L1597–1642): (6), Propositions 3.1–3.3 | `uCD`, `hasNonnegOrthantDom_uCD`, `continuousOnDom_uCD`, `hasFDerivAt_uCD_toReal`, `contDiffOn_uCD_posOrthant`, `isBarrierUtility_uCD`, `isUtilityMonoOn_uCD`, `isUtilityWeaklyStrictMonoOn_uCD`, `isUtilityStrictMonoOn_uCD_posOrthant`, `isConcaveUtility_uCD`, `isStrictConcaveUtilityOn_uCD_posOrthant`, `isPseudoconcaveRealOn_uCD_posOrthant` |
| `CobbDouglasSol.lean` | Section 3.1 (L512–693): (7), Propositions 3.4–3.6, Theorem 3.7 | `exists_isScalarOpt_uCD`, `mem_disagFeasibleSet_of_isScalarOpt_uCD`, `isSlaterPoint_of_isScalarOpt_uCD`, `apply_eq_of_isScalarOpt_uCD`, `isWeaklyEfficient_of_isScalarOpt_uCD`, `isEfficient_of_isScalarOpt_uCD`, `exists_nonneg_weights_isScalarOpt_uCD_of_isWeaklyEfficient`, `exists_pos_weights_isScalarOpt_uCD_of_isGeoffrionProperlyEfficient` |
| `Leontief.lean` | Section 3.2 (L694–855): (14), Propositions 3.8–3.12, Theorem 3.13 | `uMIN`, `hasNonnegOrthantDom_uMIN`, `continuousOnDom_uMIN`, `isBarrierUtility_uMIN`, `isUtilityMonoOn_uMIN`, `isUtilityWeaklyStrictMonoOn_uMIN`, `isConcaveUtility_uMIN`, `exists_isScalarOpt_uMIN`, `mem_disagFeasibleSet_of_isScalarOpt_uMIN`, `isSlaterPoint_of_isScalarOpt_uMIN`, `isWeaklyEfficient_of_isScalarOpt_uMIN`, `exists_pos_weights_isScalarOpt_uMIN_of_isWeaklyEfficient`, `exists_nonneg_weights_isScalarOpt_uMIN_of_isEfficient` |
| `CES.lean` | Section 3.3 & Appendix (L856–960, L1644–1699): (17), (18), Propositions 3.14–3.16 | `uCESVal`, `uCES`, `uCES_one_one`, `hasNonnegOrthantDom_uCES`, `continuousOnDom_uCES`, `hasFDerivAt_uCES_toReal`, `contDiffOn_uCES_posOrthant`, `isBarrierUtility_uCES`, `isUtilityMonoOn_uCES`, `isUtilityWeaklyStrictMonoOn_uCES`, `isUtilityStrictMonoOn_uCES_nonnegOrthant`, `isUtilityStrictMonoOn_uCES_posOrthant`, `not_isUtilityStrictMonoOn_uCES_nonnegOrthant_of_neg`, `isConcaveUtility_uCES`, `isStrictConcaveUtilityOn_uCES_nonnegOrthant`, `isStrictConcaveUtilityOn_uCES_posOrthant` |
| `CESCharacterization.lean` | Section 3.3 (L962–1193): (19), Propositions 3.17–3.19, Theorems 3.20–3.21, compromise programming remark | `exists_isScalarOpt_uCES`, `isSlaterPoint_of_isScalarOpt_uCES`, `apply_eq_of_isScalarOpt_uCES_of_pos_rho`, `apply_eq_of_isScalarOpt_uCES_of_neg_rho`, `isWeaklyEfficient_of_isScalarOpt_uCES`, `isEfficient_of_isScalarOpt_uCES_of_pos_rho`, `isEfficient_of_isScalarOpt_uCES_of_neg_rho`, `exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_neg`, `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_neg`, `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_pos`, `exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_pos`, `compromiseObj`, `convexOn_compromiseObj`, `isScalarOpt_uCES_iff_isMinOn_compromise` |
| `Algorithm.lean` | Section 4 (L1195–1406): Theorem 4.1, Algorithm 1, Lemma 4.2 (i)–(v), Remark 4.3, Theorem 4.4 | `differentiableOn_scalarObj_toReal_slaterOpenSet`, `locallyLipschitzOn_gradient_scalarObj_slaterOpenSet`, `isScalarOpt_of_stationary_of_isBarrier`, `IsArmijoStep`, `IsAlgOneSeq`, `exists_armijo_stepsize_of_feasible_dir`, `isSlaterPoint_of_algOneSeq`, `tendsto_alpha_norm_sq_zero`, `armijo_of_le_lipschitz_bound`, `projectedGradDir_ascent`, `IsBacktrackStep`, `exists_projectedGrad_backtracking_seq`, `clusterSet_nonempty_of_algOneSeq`, `isScalarOpt_of_mem_clusterSet_projectedGrad` |
| `AlgorithmSlater.lean` | Section 4 (L1407–1524): Algorithm 2, Theorem 4.5, reduced multi-objective problem, Proposition 4.6 | `badDisagIndices`, `algTwoPoint`, `exists_slater_or_subset_efficient`, `isSlaterPoint_algTwoPoint_of_badDisagIndices_empty`, `weaklyEfficient_of_card_badDisagIndices_pos`, `efficient_of_card_badDisagIndices_eq`, `reducedFeasibleSet`, `satisfiesDisagSlater_reduced`, `efficient_disag_iff_reduced` |
| `Witnesses.lean` | Sections 3–5: joint intended-domain non-vacuity checks | `portfolio_scalarization_witness`, `algorithm_one_convergence_witness`, `algorithm_two_reduced_witness` |
| `Counterexamples.lean` | Section 3: compiling counterexamples for `## Formalization Notes` | `not_scalarOpt_unitDisk_uCD`, `not_scalarOpt_unitDisk_uCES`, `not_scalarOpt_uCES_boundary_of_pos_rho_lt_one`, `counterexample_omitted_slater`, `counterexample_ces_uniqueness_rho_one`, `counterexample_leontief_proof_min_ne` |
| `AlgorithmCounterexamples.lean` | Section 4: compiling algorithmic counterexamples for `## Formalization Notes` | `counterexample_armijo_lipschitz_requires_mem`, `counterexample_convergence_requires_alphaBase_lower_bound` |

## Shared Carriers & Library Reuse

- Disagreement feasible sets and Slater qualification: `TauCeti.ineqFeasibleSet` and `TauCeti.HasSlaterCondition` (`PaperLib.Optimization.Convex.FenchelRockafellar`).
- Multi-objective Pareto efficiency, weak efficiency, linear scalarization, and Geoffrion proper efficiency: `Multiobjective.StronglyDominates`, `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsGeoffrionProperlyEfficient`, `Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn`, and `Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient` (`PaperLib.Optimization.Multiobjective.{Basic,ProperEfficiency}`).
- Convexity of CES / power-mean components and positive-homogeneous quasiconcave utilities: `Convex.concaveOn_weightedPowerMean` and `Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos` (`PaperLib.Analysis.Convex.PowerMean`).
- Hilbert-space projections, cluster sets, and gradient Lipschitz descent: `Optimization.metricProj`, `Optimization.clusterSet`, and `Optimization.descent_lemma_of_gradient_lipschitzOn_segment` (`PaperLib.Optimization.TrustRegion.{ProjectedGradient,ClusterSet}`, `PaperLib.Optimization.NonlinearProgramming.MeritFunction`).
