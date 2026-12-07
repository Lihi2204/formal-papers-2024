# Efficient Unit Commitment Constraint Screening under Uncertainty (`arXiv:2408.05185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of `arXiv:2408.05185v1` (*Efficient Unit Commitment Constraint Screening under Uncertainty*, compiled from `arxiv_ver.tex` and `Problem_formulation.tex`), together with the corresponding counterexamples formalized in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) and the amended formulations used in [`Models.lean`](Papers/arxiv_2408_05185/Models.lean), [`Screening.lean`](Papers/arxiv_2408_05185/Screening.lean), [`ParametricMplp.lean`](Papers/arxiv_2408_05185/ParametricMplp.lean), and [`MultiAreaModel.lean`](Papers/arxiv_2408_05185/MultiAreaModel.lean).

### 1. Affine Recourse Sign and System Power Balance

- **Source location**: `Problem_formulation.tex`, Section 2.2, Eqs. `(2)`–`(3)` vs. Eqs. `(4d)`, `(6g)`, and Figure 1 (`Uncertain_influence.jpg`).
- **Note**: Defining forecast mismatch as $\hat{\ell} = \ell + \omega$ and total mismatch $\Omega = \sum_i \omega_i$, Eq. `(3)` prints the recourse dispatch as $x_i(\omega) = x_i + \alpha_i \Omega$ with $\sum_i \alpha_i = 1$. Whenever nominal generation balances nominal demand ($\sum_i x_i = \sum_i \hat{\ell}_i$) and $\Omega \ne 0$, the additive sign produces net generation $\sum_i x_i(\omega) = \sum_i \ell_i + 2\Omega$, violating the power balance equations `(4d)` and `(6g)` ($\sum_i x_i(\omega) = \sum_i (\hat{\ell}_i - \omega_i)$) by $2\Omega$. Figure 1 displays the balance-preserving formula $x_i(\ell) = x_i^0 + \frac{1}{N}\sum (\ell_i - \hat{\ell}_i) = x_i^0 - \alpha_i \Omega$.
- **Lean witness & repair**: `recourse_sign_balance_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) witnesses the net imbalance `2 ≠ 0` on `twoBusGrid` (`IsPowerGrid twoBusGrid`). `PowerGrid.recourseDispatch` in [`Models.lean`](Papers/arxiv_2408_05185/Models.lean) implements `x i - α i * ∑ k, ω k`, and `recourse_balance_eq` / `recourse_balance_iff` prove exact balance preservation.

### 2. Cross-Covariance Omission in Chance-Constrained Line-Flow Variance

- **Source location**: `arxiv_ver.tex`, Section 3.2, line 252 (prose following Eq. `(12)`).
- **Note**: For correlated dispatch adjustments $x_i(\omega) - \hat{\ell}_i + \omega_i = (x_i - \hat{\ell}_i) + \omega_i - \alpha_i \Omega$, line 252 writes
  \[
    \sigma_{f_j(\omega)}^2 = \sum_{i=1}^N a_{i,j}^2 \bigl(\sigma_{\omega_i}^2 + \alpha_i^2 \sigma_\Omega^2\bigr),
  \]
  which omits the off-diagonal terms in $q_j^\top \Sigma_\omega q_j$ where $q_{j,k} = a_{k,j} - \sum_i a_{i,j} \alpha_i$, even for independent errors $\Sigma_\omega = I$.
- **Lean witness & repair**: `cc_flow_variance_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) proves on `twoBusGrid` under $\mathcal{N}(0, I_2)$ that `printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 = 3 / 2`, whereas the exact directional projection variance `(twoBusGrid.ccFlowStd 1 0) ^ 2` equals `1 / 2` (and equals `5 / 2` under the `+ α_i Ω` recourse sign). `PowerGrid.ccFlowStd` in [`Models.lean`](Papers/arxiv_2408_05185/Models.lean) uses the exact quadratic form $\sqrt{\langle q_j, \Sigma_\omega q_j\rangle}$, and `ccFlowChance_iff` proves the exact equivalence with the chance constraint.

### 3. Chance-Constrained Screening Reserve Absolute Value, Tightened Flow Bounds, and Cross-References

- **Source location**: `arxiv_ver.tex`, Section 3.2, Eq. `(12)`, Eq. `(12c)`, Eqs. `(12d)`–`(12e)`, and Lemma 2.
- **Discrepancies**:
  1. **Missing absolute value in reserve bound**: Eq. `(12c)` prints $r_i \ge \alpha_i \Phi^{-1}(1 - \varepsilon_x)\sigma_\Omega$ without $|\alpha_i|$, which becomes negative when $\alpha_i < 0$ whereas symmetric reserve adequacy `(10a)`–`(10b)` requires $|\alpha_i| \Phi^{-1}(1 - \varepsilon_x)\sigma_\Omega \le r_i$. (Note that `Problem_formulation.tex:38` restricts $\alpha_i \in \{0, 1/|G|\} \subseteq \mathbb{R}_{\ge 0}$, so `|α_i|` in `ccReserve_iff_exists` and `ccReserveChance_iff` generalizes Eq. `(12c)` to arbitrary signed participation factors.) Additionally, while the algebraic quantile equivalences `ccGenChance_iff` and `ccReserve_iff_exists` hold for unconstrained $r_i \in \mathbb{R}$ across all $\varepsilon_x \in (0, 1)$, restricting $\varepsilon_x \in (0, 1/2]$ (as in `prob_symm_inner_le_iff_of_hasLaw`, `ccReserveChance_iff`, and `ccReserveChance_iff_exists`, where $\Phi^{-1}(1 - \varepsilon_x) \ge 0$) is implicitly needed to enforce nonnegative reserves $r_i \ge 0$.
  2. **Unshifted vs. tightened screening comparison**: Comparing nominal line flow only against $\overline{\mathbf{f}}_k$ rather than the variance-tightened limit $\overline{\mathbf{f}}_k - \Phi^{-1}(1 - \varepsilon_f)\sigma_{f_k(\omega)}$ can miss non-redundant constraints of the chance-constrained UC problem `(6)`.
  3. **Proof cross-reference slip in Lemma 2**: On `arxiv_ver.tex` line 262, the proof of Lemma 2 cites Eqs. `(4)` and `(9)` in place of Eqs. `(6)` and `(12)`.
- **Lean witness & repair**: `cc_screening_unshifted_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) constructs `threeBusCCErrataGrid` where line `1` is excluded from `paperUnshiftedCCScreenedSet` yet lies in `ccRealActiveSetErrata`, and omitting line `1` strictly enlarges `PowerGrid.ccFeasible`. [`Models.lean`](Papers/arxiv_2408_05185/Models.lean) (`ccReserveChance_iff`, `ccReserve_iff_exists`) and [`Screening.lean`](Papers/arxiv_2408_05185/Screening.lean) (`ccScreeningDomain`, `ccScreenedActiveSet`, `ccRealActiveSet_subset_ccScreenedActiveSet`, `cc_screening_invariance`) incorporate `|α_i|`, exact `ccFlowStd`, and tightened bounds `ccEffectiveFlowLimit`, proving Lemma 2 faithfully.

### 4. Sign of the Lower Transmission Line-Flow Bound

- **Source location**: `Problem_formulation.tex`, Eqs. `(1c)` and `(4c)`, and `arxiv_ver.tex`, Eq. `(7c)`.
- **Note**: Each of `(1c)`, `(4c)`, and `(7c)` prints $+\overline{\mathbf{f}}_j$ (respectively $+\overline{\mathbf{f}}_k$) as the lower bound on line flow ($\overline{\mathbf{f}}_j \le f_j \le \overline{\mathbf{f}}_j$), forcing equality $f_j = \overline{\mathbf{f}}_j$ rather than the symmetric two-sided thermal constraint $-\overline{\mathbf{f}}_j \le f_j \le \overline{\mathbf{f}}_j$ used in Eqs. `(6d)`, `(8c)`, `(9c)`, and `(12d)`.
- **Lean witness & repair**: `literal_lower_flow_bound_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) verifies on `twoBusGrid` that `(![1, 1], ![2, 8])` is deterministic feasible yet fails `literalPrintedDetFeasible` (line flow `-3 < 3`), while `(![1, 1], ![5, 5])` is robust feasible yet fails `literalPrintedRobustFeasible` (nominal flow `0 < 3`). All UC and screening models in [`Models.lean`](Papers/arxiv_2408_05185/Models.lean) and [`Screening.lean`](Papers/arxiv_2408_05185/Screening.lean) use `-G.flowLimit j ≤ ... ≤ G.flowLimit j`.

### 5. Multi-Area Equations: Area Superscript on Commitments and Omitted Inter-Area Tie Lines

- **Source location**: `arxiv_ver.tex`, Section 4.2, Eqs. `(18)`–`(20)` vs. Figure 5 (`uc_de.jpg`) and lines 390, 399–403.
- **Discrepancies**:
  1. Eqs. `(18b)` and `(20b)` print $u_i \underline{x}^g_i \le x^g_i \le u^g_i \overline{x}^g_i$ without the area superscript $g$ on the lower-bound commitment $u_i$, and Eq. `(19b)` cross-references Eq. `(1b)`.
  2. Displayed Eqs. `(18)`–`(20)` omit the inter-area tie-line flows and coupling terms depicted in Figure 5 (`uc_de.jpg`) and discussed in lines 399–403 ("mapping from the tie-lie scheduling to optimal line flow"), and Eq. `(20)` omits the angle-reference constraint `\delta^{ref} = 0` for the area containing the reference bus (noted in the prose at line 390).
- **Lean formalization & repair**: `MultiAreaPowerGrid` in [`MultiAreaModel.lean`](Papers/arxiv_2408_05185/MultiAreaModel.lean) models both intra-area lines and inter-area tie lines (`tieLineFlow`, `tieNodalOutflow`) together with the area-indexed commitment `u g i` and reference-bus condition when `g = G.refArea`, proving Lemma 4 (`wholeRealIntraActiveSet_subset_wholeScreened`, `wholeScreenedIntraActiveSet_subset_areaScreened`, `multiArea_screening_invariance` under relaxed whole-screening nonemptiness) and specialization to Eqs. `(18)`–`(20)` at `numTieLines = 0` (`multiArea_screening_invariance_of_numTieLines_zero`), alongside tie-schedule MPLP piecewise affinity (`areaScreening_tieSchedule_piecewiseAffine` in [`MultiAreaMplp.lean`](Papers/arxiv_2408_05185/MultiAreaMplp.lean)).

### 6. Explicit Regularity Hypotheses in MPLP Critical-Region Theory

- **Source location**: `arxiv_ver.tex`, Section 4.1, Definition 1 (lines 291–304), Lemma 3 (lines 306–308), and Theorem 1 (lines 310–312).
- **Note**: Definition 1 assumes nonemptiness of the optimal solution set $\mathcal{Y}^*(\theta)$, and Lemma 3 invokes "no (primal or dual) degeneracy" for critical-region partitioning and convexity. In [`ParametricMplp.lean`](Papers/arxiv_2408_05185/ParametricMplp.lean), `mplp_criticalRegion_partition_and_convex` isolates the exact algebraic hypotheses needed: optimal attainment `hopt` and strict complementarity `hsc`. Theorem 1 (`mplp_convex_and_piecewiseAffine`) requires only primal attainment `hopt`, which [`ScreeningMplp.lean`](Papers/arxiv_2408_05185/ScreeningMplp.lean) and [`MultiAreaMplp.lean`](Papers/arxiv_2408_05185/MultiAreaMplp.lean) discharge unconditionally from screening feasibility via `Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow`.

## Source & Attribution

- **Title**: *Efficient Unit Commitment Constraint Screening under Uncertainty*
- **Author(s)**: Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, Danny H. K. Tsang
- **Copyright**: Copyright © 2024 Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, Danny H. K. Tsang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05185 (`arXiv:2408.05185v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, formulations, lemmas, theorems, and structural examples in Sections 2–4 and Figures 1–5 of the compiled source (`arxiv_ver.tex` and `Problem_formulation.tex`, corresponding to `arXiv:2408.05185v1`). All declarations in `Papers.arxiv_2408_05185` and its underlying reusable optimization modules are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unverified postulates.

- **Outside formal proof scope**: Section 5 ("Case studies", `arxiv_ver.tex` lines 469–640) reports empirical MATLAB/YALMIP/MPT3 simulation timings and sample infeasibility rates on IEEE 39-, 118-, and 300-bus MATPOWER systems, which are computational experiments rather than mathematical theorems.
- **Discrepancies documented in `## Formalization Notes`**: Several typographical/mathematical discrepancies in the compiled preprint—most notably the recourse policy sign in Eq. `(3)`, omission of cross-covariances in the chance-constrained line-flow variance on line 252, omission of `|\alpha_i|` in Eq. `(12c)`, lower transmission limit signs in Eqs. `(1c)`, `(4c)`, `(7c)`, and omitted inter-area tie lines and area superscripts in Eqs. `(18)`–`(20)`—are witnessed by concrete `PowerGrid` counterexamples in [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) and repaired in [`Models.lean`](Papers/arxiv_2408_05185/Models.lean), [`Screening.lean`](Papers/arxiv_2408_05185/Screening.lean), and [`MultiAreaModel.lean`](Papers/arxiv_2408_05185/MultiAreaModel.lean).

## Module Overview

### `Papers/arxiv_2408_05185/` Modules

| Module | Contents |
|:--- |:--- |
| [`Models.lean`](Papers/arxiv_2408_05185/Models.lean) | DC PTDF `PowerGrid` carrier, affine recourse, deterministic/robust/chance-constrained UC models, Gaussian quantile reformulations, and Figure 1 two-bus witnesses |
| [`Errata.lean`](Papers/arxiv_2408_05185/Errata.lean) | Four explicit `PowerGrid` counterexamples witnessing compiled-source discrepancies |
| [`Screening.lean`](Papers/arxiv_2408_05185/Screening.lean) | Deterministic, robust, and repaired CC constraint screening models, active-set inclusions (Lemmas 1–2), cross-model deterministic reduction (`Testing 3` for arbitrary `ω` in the uncertainty box), invariance theorems, and 2-/3-bus comparisons |
| [`ParametricMplp.lean`](Papers/arxiv_2408_05185/ParametricMplp.lean) | General MPLP optimal partitions, critical-region convexity under strict complementarity, piecewise affinity (Def. 1, Lemma 3, Theorem 1), and matrix assembly helpers |
| [`ScreeningMplp.lean`](Papers/arxiv_2408_05185/ScreeningMplp.lean) | Explicit RHS MPLP matrix encodings for deterministic, CC, and robust screening, attainment from feasibility, piecewise affinity, and two-bus MPLP witnesses |
| [`MultiAreaModel.lean`](Papers/arxiv_2408_05185/MultiAreaModel.lean) | Decomposable `MultiAreaPowerGrid` carrier with tie lines, whole-system vs. area-level screening, inclusion chain, and multi-area invariance (Lemma 4) |
| [`MultiAreaMplp.lean`](Papers/arxiv_2408_05185/MultiAreaMplp.lean) | Area-level RHS MPLP encodings, Kirchhoff attainment from feasibility, tie-line schedule piecewise affinity, and non-degenerate two-area witnesses |

### Supporting Foundation Modules

- [`ConstraintScreening.lean`](Papers/arxiv_2408_05185/ConstraintScreening.lean) (also generalized in [`PaperLib/Optimization/Convex/ConstraintScreening.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/ConstraintScreening.lean)): abstract convex symmetric box constraint screening, projection monotonicity, pullback invariance, and multivariate Gaussian affine/reserve chance-constraint quantile reformulations.
- [`MultiParametricLinear.lean`](Papers/arxiv_2408_05185/MultiParametricLinear.lean) (also generalized in [`PaperLib/Optimization/LinearProgramming/MultiParametricLinear.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/MultiParametricLinear.lean)): right-hand-side MPLP primal–dual theory, unconditional strong duality and attainment from boundedness below, optimal constraint partitions, critical-region convexity under strict complementarity, convexity/continuity, and finite max-affine representations.

## Source Correspondence Table

| Source Item (`arxiv_ver.tex` / `Problem_formulation.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Eq. `(1)` (Deterministic UC) | `PowerGrid`, `IsPowerGrid`, `PowerGrid.detCost`, `PowerGrid.detFeasible`, `PowerGrid.IsDetOptimal`, `PowerGrid.singleStepDetFeasible` |
| Section 2.2, Eqs. `(2)`–`(3)` (Uncertainty & affine recourse) | `PowerGrid.recourseDispatch`, `recourse_balance_eq`, `recourse_balance_iff`, `PowerGrid.literalRecourseDispatch` |
| Section 2.3, Eqs. `(4)`–`(5)` (Box set & Robust UC) | `boxUncertaintySet`, `PowerGrid.robustFeasible`, `PowerGrid.robustWorstCaseCost`, `PowerGrid.IsRobustOptimal`, `robustReducedFeasible_subset_singleStepDet` |
| Section 2.4, Eq. `(6)` & Section 3.2 Eqs. `(10)`–`(12)` (CC-UC & quantile reformulation) | `PowerGrid.ccFeasible`, `PowerGrid.ccExpectedCost`, `PowerGrid.IsCCOptimal`, `ccGenChance_iff`, `ccReserveChance_iff`, `ccReserve_iff_exists`, `ccFlowChance_iff`, `mem_ccFeasible_det_iff` |
| Figure 1 (`Uncertain_influence.jpg`, 2-bus example) | `twoBusGrid`, `twoBus_detOptimal_witness`, `twoBus_robustFeasible_witness`, `twoBus_ccFeasible_witness`, `twoBus_screening_comparison_witness` |
| Section 3, Eq. `(7)` (Deterministic screening) | `PowerGrid.detScreeningDomain`, `PowerGrid.detScreenedActiveSet`, `detRealActiveSet_subset_detScreenedActiveSet`, `singleStepDet_screening_invariance`, `det_multistep_screening_invariance` |
| Section 3.1, Eqs. `(8)`–`(9)`, Lemma 1, Fig. 3 `Testing 3` | `PowerGrid.roRecourseScreeningDomain`, `PowerGrid.roScreeningDomain`, `PowerGrid.roScreenedActiveSet`, `roRealActiveSet_subset_roScreenedActiveSet`, `robust_screening_invariance`, `detScreenedActiveSet_subset_roScreenedActiveSet`, `detRealActiveSet_subset_roScreenedActiveSet`, `det_using_roScreening_invariance`, `det_using_roScreening_optVal_eq`, `twoBus_det_using_roScreening_witness` |
| Section 3.2, Eq. `(12)`, Lemma 2 | `PowerGrid.ccScreeningDomain`, `PowerGrid.ccScreenedActiveSet`, `ccRealActiveSet_subset_ccScreenedActiveSet`, `cc_screening_invariance`, `cc_screening_optVal_eq`, `threeBus_strict_cc_screening_witness` |
| Section 4.1, Eq. `(13)`, Def. 1 Eqs. `(14)`–`(15)`, Lemma 3, Theorem 1 | `mplp_optimalPartition`, `mplp_criticalRegion_partition_and_convex`, `mplp_convex_and_piecewiseAffine`, `PiecewiseAffineBounds`, `twoRegionMplp_criticalRegion_witness` |
| Section 4.1, Eqs. `(16)`–`(17)` (Screening MPLP mappings) | `detScreeningMplp*`, `detScreening_piecewiseAffine`, `ccScreeningMplp*`, `ccScreening_piecewiseAffine`, `roScreeningMplp*`, `roScreening_piecewiseAffine`, `twoBus_detScreening_piecewiseAffine_witness`, `twoBus_ccScreening_piecewiseAffine_witness`, `twoBus_roScreening_piecewiseAffine_witness` |
| Section 4.2, Eqs. `(18)`–`(21)`, Lemma 4, Fig. 5 `uc_de.jpg` | `MultiAreaPowerGrid`, `IsMultiAreaPowerGrid`, `MultiAreaPowerGrid.wholeFeasible`, `wholeRealIntraActiveSet_subset_wholeScreened`, `wholeScreenedIntraActiveSet_subset_areaScreened`, `multiArea_screening_invariance`, `areaScreening_mplp_piecewiseAffine`, `areaScreening_tieSchedule_piecewiseAffine`, `twoAreaWitness`, `twoArea_screening_mplp_witness`, `twoArea_fractional_hne_witness` |
