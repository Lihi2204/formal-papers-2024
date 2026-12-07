# Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems (`arXiv:2411.08284`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang, *Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems* (`arXiv:2411.08284`, DOI: `10.1088/1361-6420/ad9d73`, *Inverse Problems*).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source (`SZZH_IOP_2024aXr.tex`, `arXiv:2411.08284v1`, DOI `10.1088/1361-6420/ad9d73`) of Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang, *Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems*, together with the compiling Lean 4 counterexamples in `Papers/arxiv_2411_08284/Errata.lean` and the repaired formalizations.

---

### 1. Omission of $\delta_{2k} < 1$ in the Support-Constrained Least-Squares Pursuit Bound

- **Source location**: `SZZH_IOP_2024aXr.tex`, Section 2.1, Lemma 2.3 (lines 229–240).
- **Note**: Lemma 2.3 states that for any $y = Ax + \nu$ and any $\Omega \subseteq \{1, \dots, n\}$ with $|\Omega| \le k$, the support-constrained least-squares minimizer $u^* = \arg\min_{\mathrm{supp}(u) \subseteq \Omega} \|y - Au\|_2^2$ satisfies
  $$\|u^* - x_S\|_2 \le \frac{1}{\sqrt{1 - \delta_{2k}^2}} \|(x_S)_{\overline{\Omega}}\|_2 + \frac{\sqrt{1 + \delta_k}}{1 - \delta_{2k}} \|\nu'\|_2,$$
  omitting the restricted isometry hypothesis $\delta_{2k} < 1$ present in the cited references (Foucart 2011, Eq. (3.21); Zhao 2020, p. 49). When $\delta_{2k} = 1$, both denominators $\sqrt{1 - \delta_{2k}^2}$ and $1 - \delta_{2k}$ vanish, and the minimizer $u^*$ is not unique.
- **Counterexample (`Papers.arxiv_2411_08284.erratum_pursuit_without_rip`)**: Take $m = 1$, $n = 2$, $k = 1$, $A = 0 \in \mathbb{R}^{1 \times 2}$, $x = (1, 0)^\top$, $\nu = 0$, $y = 0$, $\Omega = \{0\}$, and $u^* = (10, 0)^\top$. Every hypothesis stated in Lemma 2.3 holds ($m < n$, $y = Ax + \nu$, $|\Omega| \le k$, and $u^*$ minimizes $\|y - Au\|_2^2 = 0$ subject to $\mathrm{supp}(u) \subseteq \Omega$), while $\delta_1(A) = \delta_2(A) = 1$, $\sqrt{1 - \delta_{2k}^2} = 1 - \delta_{2k} = 0$, and $\|u^* - x_S\|_2 = 9 > 0$.
- **Formalization**: `Papers.arxiv_2411_08284.EuclideanSpace.IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le` (`Papers/arxiv_2411_08284/Basic.lean`) includes the explicit hypothesis `ric A (2 * k) < 1`.

---

### 2. Omission of Range Inclusion $\sum_{i=1}^k \theta_i \phi_i(z_i) \in \Psi(\Lambda)$ in Generalized Mean Regularity

- **Source location**: `SZZH_IOP_2024aXr.tex`, Section 2.2, Lemma 2.5, Eq. (2.2) (lines 256–266).
- **Note**: Lemma 2.5 assumes that $\Lambda \subseteq \mathbb{R}$ is an open interval containing $[0, 1]$, $\theta \in \mathbb{R}_{++}^k$, and $\Psi, \phi_i : \Lambda \to \mathbb{R}$ are strictly increasing, $C^2$, convex (with each $\phi_i$ strictly convex), and satisfy the curvature-ratio inequalities $\tau_i \phi_i(t)\phi_i''(t) \ge [\phi_i'(t)]^2$ and $\tau \Psi(t)\Psi''(t) \le [\Psi'(t)]^2$ with $\tau \ge \max_i \tau_i > 0$. It then asserts that $\Gamma_\theta(z) = \Psi^{-1}(\sum_{i=1}^k \theta_i \phi_i(z_i))$ is well-defined, convex, strictly increasing, and $C^2$ on $\Lambda^k$. When $\Lambda$ is bounded or half-bounded, however, the sum $\sum_{i=1}^k \theta_i \phi_i(z_i)$ need not lie in $\Psi(\Lambda)$, so $\Psi^{-1}$ is undefined at that sum.
- **Counterexample (`Papers.arxiv_2411_08284.erratum_genMean_range_omitted`)**: Take $k = 1$, $\Lambda = (-1, 2) \supseteq [0, 1]$, $\Psi(t) = \phi_0(t) = e^t$, $\theta_0 = e^2$, and $\tau = \tau_0 = 1$. Every printed hypothesis holds on $\Lambda$, yet at $z = (0) \in \Lambda^1$ we have $\theta_0 \phi_0(z_0) = e^2 \notin (e^{-1}, e^2) = \Psi(\Lambda)$.
- **Formalization**: `Papers.arxiv_2411_08284.Convex.genMean_convex_strictMono_contDiff` (`Papers/arxiv_2411_08284/GeneralizedMean.lean`) adds the range-inclusion hypothesis `∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ` (which holds automatically in all instances of Example 2.6).

---

### 3. Non-Strictness of the Selection-Ratio Bound $g(\gamma) < 1$

- **Source location**: `SZZH_IOP_2024aXr.tex`, Section 3, Lemma 3.1, Eq. (3.2) (lines 373–383).
- **Note**: Equation (3.2) defines
  $$g(\gamma) = \frac{2\gamma c}{\sqrt{\|\nabla f(0)\|_2^2 + 2\gamma c \lambda_*} + \|\nabla f(0)\|_2}$$
  for $\gamma \in (0, 1]$ and asserts $g(\gamma) < 1$ unconditionally for every generalized mean function $f(z) = \Gamma_\theta(z) - \Gamma_\theta(0)$ satisfying Lemma 2.5. When $k = 1$, $\lambda_* = 0$, and $\gamma = 1$, one has $\|\nabla f(0)\|_2 = c > 0$ and $g(1) = 1$.
- **Counterexample (`Papers.arxiv_2411_08284.erratum_selectionRatio_not_strict_lt_one`)**: Take $k = 1$, $\Lambda = \mathbb{R}$, $\Psi(t) = \phi_0(t) = e^t$, $\theta_0 = 1$, and $\gamma = 1$. Then $f(z) = z_0$, $c = 1$, $\|\nabla f(0)\|_2 = 1$, $\lambda_* = 0$, and $g(1) = 1$.
- **Formalization**: `Papers.arxiv_2411_08284.Convex.dtamSelectionRatio_le_one` (`Papers/arxiv_2411_08284/SelectionRatio.lean`) proves the sharp bound $0 < g(\gamma) \le 1$, and `Papers.arxiv_2411_08284.Convex.dtamSelectionRatio_lt_one_iff` characterizes strict inequality $g(\gamma) < 1$ as $(\gamma < 1 \vee c < \|\nabla f(0)\|_2 \vee 0 < \lambda_*)$ (which holds whenever $k \ge 2$ or $\gamma < 1$).

---

### 4. Omission of Initial-Iterate Hypotheses in the PGROTP ($\bar{q} = k$) Error Bound

- **Source location**: `SZZH_IOP_2024aXr.tex`, Section 3, Corollary 3.9, Eq. (3.51) (lines 800–816).
- **Note**: Corollary 3.9 states that for any sequence $\{x^p\}$ generated by PGROTP (Algorithm 1, lines 298–320) with $\bar{q} = k$ and $\delta_{3k}(A) < \delta^*$,
  $$\|x^p - x_S\|_2 \le \hat{\varrho}^p \|x^0 - x_S\|_2 + \frac{\hat{C}}{1 - \hat{\varrho}} \|\nu'\|_2$$
  for all $p \ge 0$, without placing any assumption on the initial point $x^0 \in \mathbb{R}^n$. Unlike DTAM (Algorithm 2, line 330), which fixes $x^0 = 0$, Algorithm 1 accepts an arbitrary input $x^0 \in \mathbb{R}^n$, and the proof of Corollary 3.9 invokes both $|\mathrm{supp}(x^0)| \le k$ and $(\hat{r}^0)_{\mathrm{supp}(x^0)} = 0$ (Eq. (3.13)). When $x^0$ is dense with $A x^0 = y$, the error bound fails at $p = 1$.
- **Counterexample (`Papers.arxiv_2411_08284.erratum_pgrotp_without_sparse_init`)**: Take $m = 300$, $n = 301$, $k = 1$, $A = [I_{300} \mid 300^{-1/2}\mathbf{1}_{300}]$, $x = e_{300}$, $\nu = 0$, $y = A x$, and dense initial iterate $x^0 = (300^{-1/2}, \dots, 300^{-1/2}, 0)^\top$. Then $\delta_3(A) \le \sqrt{2/300} < 0.082 < 0.272 < \delta^*$, $A x^0 = y$ so $\hat{r}^0 = 0$, and there exists a valid PGROTP iterate sequence starting at $x^0$ whose first iterate $x^1 = 300^{-1/2} e_{i_0}$ ($i_0 < 300$) satisfies
  $$\|x^1 - x_S\|_2 = \sqrt{1 + \frac{1}{300}} > 1 > \frac{\sqrt{2}}{2} > \hat{\varrho}\|x^0 - x_S\|_2 + \frac{\hat{C}}{1 - \hat{\varrho}}\|\nu'\|_2.$$
- **Formalization**: `Papers.arxiv_2411_08284.pgrotp_error_bound` (`Papers/arxiv_2411_08284/PGROTPConvergence.lean`) includes the explicit initial-iterate hypotheses `(support (xSeq 0)).card ≤ k` and `restrict (support (xSeq 0)) (lsNegGrad A y (xSeq 0)) = 0`, and `Papers.arxiv_2411_08284.pgrotp_error_bound_zero_init` specializes to $x^0 = 0$.

## Source & Attribution

- **Title**: *Dynamic thresholding algorithm with memory for linear inverse problems*
- **Author(s)**: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, Zheng-Hai Huang
- **Copyright**: Copyright © 2024 Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, Zheng-Hai Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08284 (`arXiv:2411.08284v1`); DOI: https://doi.org/10.1088/1361-6420/ad9d73; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, lemma, proposition, theorem, corollary, and remark proof in Sections 2 and 3 of `SZZH_IOP_2024aXr.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Four minor statement omissions or strict-inequality edge cases in the source text are amended in the main theorems and accompanied by compiling counterexamples in `Papers/arxiv_2411_08284/Errata.lean` (see `## Formalization Notes`).
- Section 4 of the preprint reports empirical CPU timings, recovery frequencies, audio SNR tables, and image denoising PSNR tables on benchmark datasets; those empirical plots and tables are not mathematical theorems and are outside the formalization scope.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_08284.lean` | Top-level umbrella re-exporting all paper modules. |
| `Papers/arxiv_2411_08284/Basic.lean` | Euclidean support, coordinate restriction, Hadamard product, top-$k$ index selection, hard thresholding, restricted isometry constants (`Definition 2.1`), Gram/transpose operator bounds (`Lemma 2.2`), least-squares pursuit stability (`Lemma 2.3`), hard-thresholding bound (`Lemma 2.4`), and mutual-coherence RIC bounds (`Remark 3.8`). |
| `Papers/arxiv_2411_08284/GeneralizedMean.lean` | Coordinate gradient and Hessian calculus on `EuclideanSpace ℝ (Fin k)`, Rayleigh-quotient maximum eigenvalue for symmetric matrices, generalized mean functions $\Gamma_\theta(z) = \Psi^{-1}(\sum_{i=1}^k \theta_i \phi_i(z_i))$, and regularity (`Lemma 2.5`). |
| `Papers/arxiv_2411_08284/SelectionRatio.lean` | Log-sum-exp, shifted power, and $\Delta_{1,1}$/$\Delta_{1,2}$ generalized mean families (`Example 2.6`), second-order Taylor and convexity bounds on $[0, 1]^k$, and sharp selection-ratio bounds $0 < g(\gamma) \le 1$ (`Lemma 3.1`). |
| `Papers/arxiv_2411_08284/RateFunctions.lean` | Univariate functions $G(t)$ and $\hat{G}(t)$, unique critical RIC roots $\delta(\gamma)$ and $\delta^* \approx 0.272$ (`Lemma 3.3`, `Corollary 3.9`), forgetting-factor bounds, contraction rates, noise constants, parameter monotonicity (`Remarks 3.6–3.7`), and sample thresholds (`Remark 3.8`). |
| `Papers/arxiv_2411_08284/Algorithms.lean` | PGROTP (`Algorithm 1`), DTAM (`Algorithm 2`), subproblem dimension bound $|V^p| \le 2k$ (`Remark 2.7`), dynamic index-selection norm lower bound (`Lemma 3.1`), and norm-equivalence generalization (`Remark 3.10`). |
| `Papers/arxiv_2411_08284/Convergence.lean` | Support complementarity between iterates and negative gradients, memory-sum search-direction bounds (`Lemma 3.2`), single-step projection-and-thresholding estimate, DTAM linear convergence error bound (`Theorem 3.5`), noiseless sparse specialization (`Remark 3.6`), and Gaussian coherence RIP bound (`Remark 3.8`). |
| `Papers/arxiv_2411_08284/PGROTPConvergence.lean` | Linear convergence error bound for PGROTP with $\bar{q} = k$ (`Corollary 3.9`) and a joint intended-domain non-vacuity witness (`exists_dtam_and_pgrotp_joint_witness`). |
| `Papers/arxiv_2411_08284/Errata.lean` | Compiling Lean 4 counterexamples for all four discrepancies documented in `## Formalization Notes`. |

## Source Correspondence

| Source Item (`SZZH_IOP_2024aXr.tex`) | Lean Declaration(s) in `Papers.arxiv_2411_08284` |
|:--- |:--- |
| Table 1 | `EuclideanSpace.{support, restrict, absVec, hadamard, onesVec, indVec, topMagIndices, hardThresholdVec, subvec}` |
| Definition 2.1 | `Matrix.{ric, isRestrictedIsometry_ric, HasRIPOfOrder, HasRIPOfOrder.le_rows_of_lt_cols}` |
| Lemma 2.2 | `Matrix.{norm_restrict_id_sub_gram_le, norm_restrict_transpose_le}` |
| Lemma 2.3 | `EuclideanSpace.IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le` (disproof without $\delta_{2k} < 1$: `erratum_pursuit_without_rip`) |
| Lemma 2.4 | `EuclideanSpace.norm_sub_hardThresholdVec_le` |
| Lemma 2.5 | `Convex.genMean_convex_strictMono_contDiff` (disproof without range inclusion: `erratum_genMean_range_omitted`) |
| Example 2.6 | `Convex.{genMean_exp_eq, genMean_exp_regularity, genMean_shiftedPower_eq, genMean_shiftedPower_regularity, genMean_delta11_delta12_eq, genMean_delta11_delta12_regularity}` |
| Algorithm 1 | `pgrotpSimplex`, `IsPGROTPWeightMinimizer`, `lsNegGrad`, `IsPGROTPStep`, `IsPGROTPSeq`, `pgrotpIter` |
| Algorithm 2 | `dtamSearchDir`, `dtamRatioSubvec`, `dtamDynamicIndex`, `dtamSubspaceSimplex`, `IsDTAMWeightMinimizer`, `dtamCandidateSupport`, `IsDTAMStep`, `IsDTAMSeq`, `dtamIter` |
| Remark 2.7 | `card_dtamCandidateSupport_le` |
| Lemma 3.1 | `Convex.{dtamSelectionRatio_pos, dtamSelectionRatio_le_one, dtamSelectionRatio_lt_one_iff}`, `dtam_selection_norm_ge` (disproof of $g(1) < 1$: `erratum_selectionRatio_not_strict_lt_one`) |
| Lemma 3.2 | `dtamMemorySum`, `dtam_restrict_support_sub_zero_le`, `dtam_restrict_support_sub_le` |
| Lemma 3.3 | `Optimization.{strictMonoOn_dtamG, continuousOn_dtamG, existsUnique_dtamG_root, dtamDelta_spec}` |
| Theorem 3.5 | `dtam_step_norm_sub_le`, `dtam_error_bound`, `dtam_error_bound_genMean` |
| Remark 3.6 | `dtam_sparse_noiseless_bound`, `dtam_sparse_noiseless_bound_zero_beta`, `Optimization.strictAntiOn_dtamRhoTilde` |
| Remark 3.7 | `Optimization.{strictMonoOn_dtamRho, strictMonoOn_dtamNoiseConst, strictMonoOn_dtamNoiseConst_div_one_sub_dtamRho}` |
| Remark 3.8 | `Matrix.{HasUnitCols, ric_le_mul_mutualCoherence}`, `Optimization.dtamSampleThreshold_coherence_lt`, `dtam_gaussian_coherence_rip` |
| Corollary 3.9 | `Optimization.pgrotpDeltaStar_bounds`, `pgrotp_step_norm_sub_le`, `pgrotp_error_bound`, `pgrotp_error_bound_zero_init`, `pgrotp_sparse_noiseless_bound` (disproof without sparse init: `erratum_pgrotp_without_sparse_init`) |
| Remark 3.10 | `SatisfiesSelectionRatioBound`, `satisfiesSelectionRatioBound_of_norm_equiv`, `satisfiesSelectionRatioBound_norm` |
