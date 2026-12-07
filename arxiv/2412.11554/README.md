# Lean 4 Formalization of `arXiv:2412.11554v4` (HP-ACCORD)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning Massive-scale Partial Correlation Networks in Clinical Multi-omics Studies with HP-ACCORD*
- **Author(s)**: Sungdong Lee, Joshua Bang, Youngrae Kim, Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won
- **Copyright**: Copyright © 2025 Sungdong Lee, Joshua Bang, Youngrae Kim, Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11554 (`arXiv:2412.11554v4`); accepted for publication in *Annals of Applied Statistics* (arXiv stat.ML, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers **all** compiled mathematical definitions, constructions, lemmas,
propositions, theorems, corollaries, and proofs in both top-level LaTeX sources (`main.tex` and
`supp.tex`) of `arXiv:2412.11554v4`, verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem`s, and zero open-conjecture
axioms.

Empirical simulation studies, biological multi-omics case studies, plots, and hardware benchmark
discussions (`draft/05-numerical.tex`, `draft/06-casestudy.tex`, `draft/07-discussion.tex`,
`draft/A2-debiasing.tex`, `draft/A3-complexity.tex`) contain no numbered mathematical theorems, while
the theoretical quantities introduced alongside them—the extended pseudo-BIC criterion (`accordEpBic`),
1DMM distributed matrix-multiplication identity (`twoStepOneDimDistMatMul_eq_accordSmoothGrad`), and
debiased ACCORD consistency (`accord_debiased_subgaussian_consistency`)—are formalized.

## Formalization Notes

Four source statements in `arXiv:2412.11554v4` contain edge-case or missing-factor discrepancies;
each has an explicit standard-Lean-axioms counterexample and a sharp repaired theorem covering all
downstream results (detailed below with full derivations and exact TeX lines):

1. **`Lemma A.1(1)` (`draft/A1-proofs.tex:37-44`, item 1 at line `40`)**: `not_lemma_a1_part1_at_lam_zero` refutes the
   $\lambda = 0$ solution dichotomy when $n < p$; repaired by `accord_unique_or_uncountable` ($\lambda > 0$)
   and `accord_unique_or_uncountable_of_nonempty` ($\lambda \ge 0$ with nonempty solution set).
2. **`Theorem 3.2` (`draft/03-algorithm.tex:72-75`)**: `not_accord_unique_of_columnsInGeneralPositionPaper_eq`
   (`generalPositionBoundaryMatrix`) refutes uniqueness at the $n = p = 4$ boundary under the $n$-subset
   predicate; repaired by `accord_unique_of_columnsInGeneralPosition` ($1 \le k \le n$ signed subsets)
   and `accord_unique_of_columnsInGeneralPositionPaper` (verbatim predicate for $p > n$).
3. **`Corollary 4.1` (`draft/04-theory.tex:167`)**: `not_corollary_4_4_without_kappaGamma` refutes the
   debiased $\ell_\infty$ bound omitting $\kappa_{\Gamma^*}$; repaired by
   `accord_debiased_subgaussian_consistency` restoring $\kappa_{\Gamma^*}$ from `draft/A1-proofs.tex:1058`.
4. **`Corollary A.2` (`draft/A1-proofs.tex:1135`)**: `not_corollary_a7_without_m_pow` refutes the
   polynomial-tail sign-consistency sample-size threshold omitting $m^{2 + 1/m}$; repaired by
   `accord_polynomial_tail_sign_consistency` restoring $m^{2 + 1/m}$.

---

This section records verified mathematical discrepancies found during Lean 4 formalization of
Sungdong Lee, Joshua Bang, Youngrae Kim, Hyungwon Choi, Sang-Yun Oh, and Joong-Ho Won,
*"Learning Massive-scale Partial Correlation Networks in Clinical Multi-omics Studies with
HP-ACCORD"* (`arXiv:2412.11554v4`, compiled via both `main.tex` and `supp.tex`).

Every discrepancy below is classified as a repairable statement/hypotheses/constant omission:
each original compiled claim is refuted by an explicit finite-dimensional or probabilistic
counterexample formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and a sharp repaired theorem together with all downstream results is proved in
`Papers.arxiv_2412_11554`.

*(Note: Both Theorem 4.1 and Theorem 4.2 are mathematically sound verbatim as written in
`draft/04-theory.tex` and are proved without modification in `accord_l2_consistency` and
`accord_subgaussian_selection`.)*

---

### 1. `Lemma A.1(1)` (`draft/A1-proofs.tex:37-44`, `arXiv:2412.11554v4`)

- **Compiled claim**: For any $S = \frac{1}{n}X^T X$ and
  $\lambda \ge 0$, problem `(3.2)` *"has either a unique solution or an (uncountably) infinite number
  of solutions."*
- **Discrepancy**: The proof (`draft/A1-proofs.tex:47-49`) asserts coercivity for all
  $\lambda \ge 0$, but when $\lambda = 0$ and $n < p$ (so $S$ is singular), the objective
  $\frac{1}{2}\operatorname{tr}(\Omega^T\Omega S) - \log\det \Omega_D$ is unbounded below on
  $\{\Omega \in \mathbb{R}^{p \times p} : \Omega_{ii} > 0\}$. Specifically, at $n = 1$, $p = 2$,
  $X = \begin{bmatrix} 1 & 2 \end{bmatrix}$, and $\lambda = 0$, the family
  $\Omega_t = \begin{pmatrix} 1 & 0 \\ -2t & t \end{pmatrix}$ ($t > 0$) fixes the quadratic term
  at $1/2$ while sending $-\log\det(\Omega_t)_D = -\log t \to -\infty$ as $t \to \infty$, leaving
  zero global minimizers.
- **Lean 4 counterexample**: `Papers.arxiv_2412_11554.not_lemma_a1_part1_at_lam_zero` in
  `Papers/arxiv_2412_11554/PopulationAndUniqueness.lean`.
- **Sharp repair**:
  - Require $\lambda > 0$, where sublevel compactness (`isCompact_accordSublevel`) guarantees
    existence (`exists_isAccordEstimator`) and the unique-or-uncountable dichotomy holds
    unconditionally (`Papers.arxiv_2412_11554.accord_unique_or_uncountable`); or
  - Retain $\lambda \ge 0$ with an explicit nonemptiness hypothesis on the solution set
    (`Papers.arxiv_2412_11554.accord_unique_or_uncountable_of_nonempty`).

---

### 2. `Theorem 3.2` (`draft/03-algorithm.tex:72-75`, `arXiv:2412.11554v4`)

- **Compiled claim**: `draft/03-algorithm.tex:72` defines a matrix
  $X \in \mathbb{R}^{n \times p}$ ($p \ge n$) as having columns in general position if the affine
  span of any $n$ signed points $\{s_1 X_{i_1}, \dots, s_n X_{i_n}\}$ ($s_r \in \{-1, 1\}$) contains
  no $\{\pm X_i : i \neq i_1, \dots, i_n\}$, and Theorem 3.2 asserts uniqueness of the ACCORD
  estimator under this condition.
- **Discrepancy**: At the boundary $p = n$, every $n$-element index set $\{i_1, \dots, i_n\}$
  exhausts all $p$ columns, so $\{i : i \neq i_1, \dots, i_n\} = \emptyset$ and the $n$-subset
  general-position condition holds vacuously for *every* $n \times n$ matrix. Even among matrices
  whose columns are all nonzero and pairwise non-collinear, uniqueness can fail at $p = n$. In
  particular, at $n = p = 4$ and $\lambda = 1$,
  $$X = \begin{pmatrix}
    12 & -8 & -8 & -8 \\
    0 & 4 & 4 & 4 \\
    0 & 4 & -4 & 0 \\
    0 & 1 & -1 & 0
  \end{pmatrix}$$
  has nonzero, pairwise non-collinear columns, satisfies the paper's $n$-subset general position
  predicate (`ColumnsInGeneralPositionPaper`), and admits two distinct global ACCORD minimizers.
- **Lean 4 counterexample**:
  `Papers.arxiv_2412_11554.not_accord_unique_of_columnsInGeneralPositionPaper_eq` using
  `Papers.arxiv_2412_11554.generalPositionBoundaryMatrix` in
  `Papers/arxiv_2412_11554/PopulationAndUniqueness.lean`.
- **Sharp repair**:
  - Quantify signed-subset general position over all subset sizes $1 \le k \le n$
    (`Papers.arxiv_2412_11554.ColumnsInGeneralPosition`), following Tibshirani (2013), yielding
    uniqueness for all $1 \le n$ and $p$
    (`Papers.arxiv_2412_11554.accord_unique_of_columnsInGeneralPosition`); and
  - Show that when $n < p$ (strictly high-dimensional), the paper's $n$-subset predicate
    (`ColumnsInGeneralPositionPaper`) is equivalent to `ColumnsInGeneralPosition`
    (`columnsInGeneralPositionPaper_iff`), giving uniqueness under the verbatim predicate for $p > n$
    (`Papers.arxiv_2412_11554.accord_unique_of_columnsInGeneralPositionPaper`).

---

### 3. `Corollary 4.1` (`draft/04-theory.tex:160-169`, `arXiv:2412.11554v4`)

- **Compiled claim** (`draft/04-theory.tex:167`): Under the hypotheses
  of Theorem 4.3, the debiased estimator $\breve{\Omega}$ satisfies
  $$\|\breve{\Omega} - \Omega^*\|_\infty \le 24\sqrt{2}(1 + 4\sigma^2)(\max_{i \in [p]}\Sigma^*_{ii})
    \kappa_{\Omega^*}(1 + 10\alpha^{-1})\sqrt{(\tau \log p + \log 4)/n}$$
  with probability at least $1 - p^{-(\tau - 2)}$.
- **Discrepancy**: The factor $\kappa_{\Gamma^*}$ present in the appendix proof
  (`draft/A1-proofs.tex:1058`) was inadvertently dropped on `draft/04-theory.tex:167`. Under uniform
  rescaling $\Sigma^* = c^2 I_p$, $\Theta^* = c^{-2} I_p$, $\Omega^* = c^{-1} I_p$, the product
  $(\max_i \Sigma^*_{ii})\kappa_{\Omega^*} = c$ shrinks as $c \to 0$, whereas $\kappa_{\Gamma^*} =
  \frac{1}{2} c^{-2}$ grows, so the true estimation error scales with $\kappa_{\Gamma^*}$. For
  $p = 2$, $\alpha = 1/2$, $\sigma = 1$, $\tau = 4$, $\varphi = 1/2$, $\Sigma^* = 10^{-4} I_2$,
  $\Theta^* = 10^4 I_2$, $n = 5 \times 10^{10}$, and i.i.d. centered continuous (`NullSingletonClass`)
  Gaussian vectors $X_k \sim \mathcal{N}(0, 10^{-4} I_2)$, all hypotheses of Theorem 4.3 and
  $0 \le \varphi < 1$ hold while the event that $\breve{\Omega}$ satisfies the verbatim line-167
  bound has probability at most $1/4 < 3/4 = 1 - p^{-(\tau - 2)}$.
- **Lean 4 counterexample**: `Papers.arxiv_2412_11554.not_corollary_4_4_without_kappaGamma` in
  `Papers/arxiv_2412_11554/SelectionAndDebiasing.lean`.
- **Sharp repair**: Restore $\kappa_{\Gamma^*}$ from `draft/A1-proofs.tex:1058` to the error bound
  (`Papers.arxiv_2412_11554.accord_debiased_subgaussian_consistency`).

---

### 4. `Corollary A.2` (`draft/A1-proofs.tex:1132-1143`, `arXiv:2412.11554v4`)

- **Compiled claim** (`draft/A1-proofs.tex:1135`): Under the
  conditions of Corollary A.1 (with standardized $4m$-th moment bound
  $K_m$ and $\sigma^2 := \max_j \Sigma^*_{jj}$), perfect sign recovery holds with probability at
  least $1 - p^{-(\tau - 2)}$ provided
  $$n > 4\sigma^4 (K_m + 1)^{1/m} p^{\tau/m} /
    \min\{\omega_{\min}/[6\kappa_{\Gamma^*}\kappa_{\Omega^*}(1 + 10/\alpha)], \delta\}^2.$$
- **Discrepancy**: The factor $m^{2 + 1/m}$ present in `Corollary A.1` (`draft/A1-proofs.tex:1111`,
  arising from $c_*^{-1/m}$ in `draft/A1-proofs.tex:1074,1081`) was omitted from the threshold in
  `Corollary A.2` (`draft/A1-proofs.tex:1135`). Because $\lambda$ still carries
  $m^{1 + 1/(2m)}$, omitting $m^{2 + 1/m}$ from $n$ allows $m$ to be chosen large enough relative
  to $n$ that $\lambda$ shrinks off-diagonal estimates to zero while $n$ still exceeds the verbatim
  line-1135 threshold. Concretely, for $p = 2$, off-diagonal covariance $\rho = 10^{-4}$
  ($\Sigma^* = \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}$), $\tau = 4$, $\alpha = 1/2$,
  $d = \max_i |\operatorname{supp}(\Theta^*)_i| = 2$, $m = 1000d = 2000$, $K_m = 9^m$,
  $n = 2 \times 10^{14} d^2$, and i.i.d. centered continuous (`NullSingletonClass`) random vectors
  $X_k = U_k Z_k$ where $U_k \sim \mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ is independent of a
  correlated Rademacher pair $Z_k \in \{-1, 1\}^2$ with $\mathbb{P}(Z_{k,0} = Z_{k,1}) = (1+\rho)/2$,
  the verbatim threshold holds yet $\lambda > 10\rho$ forces $\hat{\Omega}_{01} = 0$ whenever
  $|S_{01} - \rho| < \rho$, $|S_{00} - 1| < 1/4$, and $|S_{11} - 1| < 1/4$ (an event whose
  complement has probability $< 3/4$ by Chebyshev's inequality and a union bound, and in fact
  $< 10^{-5}$), refuting the sign-consistency probability bound $\ge 1 - p^{-(\tau - 2)} = 3/4$.
- **Lean 4 counterexample**: `Papers.arxiv_2412_11554.not_corollary_a7_without_m_pow` in
  `Papers/arxiv_2412_11554/PolynomialTails.lean`.
- **Sharp repair**: Restore $m^{2 + 1/m}$ matching `Corollary A.1`
  (`Papers.arxiv_2412_11554.accord_polynomial_tail_sign_consistency`, jointly witnessed
  non-vacuous in `accord_polynomial_tail_sign_consistency_nonvacuity`).

## Module Map

### Upstream Reusable Foundation (`PaperLib/`)

| Module | Paper-Independent Mathematical Content |
| :--- | :--- |
| [EntrywiseConcentration.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/SampleCovariance/EntrywiseConcentration.lean) | Sub-Gaussian Bernstein & Ravikumar et al. (2011) Lemmas 1–2 entrywise sample second-moment concentration (small- and general-deviation sub-Gaussian tails, plus bounded $4m$-th moment tails) and non-vacuity witness |

### Paper Formalization (`Papers.arxiv_2412_11554`)

| Module | Paper Sections & Key Declarations |
| :--- | :--- |
| [../arxiv_2412_11554.lean](Papers/arxiv_2412_11554/) | Top-level umbrella exporting all 14 paper modules |
| [Defs.lean](Papers/arxiv_2412_11554/Defs.lean) | Bridge lemmas for canonical `PaperLib`/`TauCeti` matrix norms, splittings, and sample second moments (`Matrix.diagPart`, `Matrix.offDiagPart`, `Matrix.entryL1Norm`, `Matrix.frobInner`, `Matrix.frobNorm`, `Matrix.entryMaxNorm`, `Matrix.linftyOpNorm`, `Matrix.spectralNorm`, `TauCeti.sampleSecondMoment`), supports, column-major vectorization, Kronecker Hessian `accordPopHessian`, ACCORD objectives/reparameterizations (`accordLoss`, `accordRisk`, `accordObj`, `accordTransform`, `trueAccordParam`, `partialCorrMatrix`), KKT predicates, general position predicates, FBS proximal step `accordProxStep`, `accordEpBic`, `IsOracleAccordEstimator`, `IsDebiasedAccordEstimator`, `IrrepresentabilityCondition`, `kappaOmega`, `kappaGamma`, `gammaOne`, `omegaMin`, `accordRestrictedCone` |
| [PopulationAndUniqueness.lean](Papers/arxiv_2412_11554/PopulationAndUniqueness.lean) | Sec 2 CONCORD inconsistency (`concordPopResidual_eq_zero_iff_diagPart_eq_one`, `concordInconsistencyWitness_properties`), Sec 3.1 Theorem 3.1 (`accordPopHessian_posDef`, `strictConvexOn_accordRisk`, `accordRisk_unique_min_trueAccordParam`, `tendsto_accordPartialCorrEst_accordTransform_inv`, `isCompact_accordSublevel`, `exists_isAccordEstimator`), Lemma A.1 + Erratum 1, Theorem 3.2 + Erratum 2 |
| [ProximalSplitting.lean](Papers/arxiv_2412_11554/ProximalSplitting.lean) | Sec 3.2–3.6 smooth quadratic upper bound, ISTA gradient non-Lipschitzness (`not_lipschitz_accordEmpGrad`), unique proximal minimizer `accordProxStep_isUniqueMin`, backtracking step size (`accordBacktrackStepSize_spec`), 1DMM identity `twoStepOneDimDistMatMul_eq_accordSmoothGrad`, sublevel bounds |
| [ErrorBound.lean](Papers/arxiv_2412_11554/ErrorBound.lean) | Hoffman polyhedral error bound application yielding quadratic error growth (`exists_accord_quadratic_error_bound`) and Kurdyka–Łojasiewicz inequality (`accord_kl_inequality`) |
| [LinearConvergence.lean](Papers/arxiv_2412_11554/LinearConvergence.lean) | Theorem 3.3 global monotone and non-asymptotic linear convergence (`accord_fbs_linear_convergence_step_bounds`, `accord_fbs_linear_convergence_fixed`, `accord_fbs_linear_convergence_backtrack`, `accord_fbs_linear_convergence`) + `accord_fbs_linear_convergence_nonvacuity` |
| [BregmanTruncation.lean](Papers/arxiv_2412_11554/BregmanTruncation.lean) | Quadratic truncation `quadTrunc`, directional second/$(2+\eta)$ moment lower bounds, positive definiteness of $\Sigma^*$ and $\Theta^*$, and Bregman cone lower bound (`accordBregmanError_ge_half_kappa_on_cone`) |
| [EmpiricalProcessTools.lean](Papers/arxiv_2412_11554/EmpiricalProcessTools.lean) | Appendix Lemmas A.2–A.5: functional Hoeffding inequality (`functional_hoeffding_inf_le`), Rademacher symmetrization (`rademacher_symmetrization_sup_le`), Ledoux–Talagrand contraction (`ledoux_talagrand_contraction_le`), and finite-max sub-Gaussian expectation bound (`expect_max_abs_le_sqrt_two_log_two_mul`) |
| [RestrictedStrongConvexity.lean](Papers/arxiv_2412_11554/RestrictedStrongConvexity.lean) | Theorem A.2 empirical Bregman restricted strong convexity (`accord_restricted_strong_convexity`) via peeling over dyadic $\ell_1$ shells |
| [L2Consistency.lean](Papers/arxiv_2412_11554/L2Consistency.lean) | Deterministic M-estimator analysis (`deterministic_accord_l1_frob_bound`), Theorem 4.1 finite-sample $\ell_1$/Frobenius error bounds (`accord_l2_consistency`), Remark 4.1 (`kappaOmega_le_maxRowDegree_mul_sup_sqrt_diag`, `kappaOmega_le_maxRowDegree_div_sqrt_of_minEig`), + `accord_l2_consistency_nonvacuity` |
| [SupportInequalities.lean](Papers/arxiv_2412_11554/SupportInequalities.lean) | Lemmas A.8–A.10: Hessian/inverse-diagonal bounds (`inv_diag_le_cov_diag_of_posDef`, `gammaOne_sq_le_sup_diag_cov`, `one_half_le_gammaOne_sq_mul_kappaGamma`), Neumann-series diagonal remainder (`accordDiagRemainder_eq_neg_mul_tsum`, `entryMaxNorm_accordDiagRemainder_le`) |
| [OracleControl.lean](Papers/arxiv_2412_11554/OracleControl.lean) | Brouwer fixed-point / Miranda-type oracle control (`isOracleAccordEstimator_unique_of_bdd`, `oracle_accord_error_bound_of_bdd`, `oracle_accord_error_bound`) |
| [TailRecovery.lean](Papers/arxiv_2412_11554/TailRecovery.lean) | Strict dual feasibility (`strict_dual_feasibility_sharp`, `strict_dual_feasibility`), debiased oracle identification (`debiased_recovery_on_good_event`), Definition A.3 (`TailCondition`), Theorems A.4–A.5 (`general_tail_consistency`, `general_tail_sign_consistency`) |
| [SelectionAndDebiasing.lean](Papers/arxiv_2412_11554/SelectionAndDebiasing.lean) | Theorem 4.2 (`accord_subgaussian_selection`), Remark 4.2 (`accord_subgaussian_min_sample_rate`), Theorem 4.3 (`accord_subgaussian_sign_consistency`), repaired Corollary 4.1 (`accord_debiased_subgaussian_consistency`), and Erratum 3 (`not_corollary_4_4_without_kappaGamma`) |
| [PolynomialTails.lean](Papers/arxiv_2412_11554/PolynomialTails.lean) | $4m$-th moment `TailCondition` (`tailCondition_of_moment_bound`), closed-form thresholds (`tailThreshold_polyTailFun`, `tailSampleBound_polyTailFun_lt`), Corollary A.1 (`accord_polynomial_tail_selection`), repaired Corollary A.2 (`accord_polynomial_tail_sign_consistency`), Erratum 4 (`not_corollary_a7_without_m_pow`), + `accord_polynomial_tail_sign_consistency_nonvacuity` |
