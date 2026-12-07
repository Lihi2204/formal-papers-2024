# Formalization of `arXiv:2406.00937`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quoc Tran-Dinh, *Stochastic Variance-Reduced Forward-Reflected-Backward
Splitting Methods for Nonmonotone Generalized Equations* (`arXiv:2406.00937`, ICML 2025).

## Scope

All theoretical definitions, assumptions, lemmas, theorems, corollaries, remarks, and mathematical
examples in the compiled paper (`VROG_icml2025_camera_ready.tex`, `main_paper.tex`, and
`supp_docs.tex`, Sections 1–4 and Appendices A–D) are formalized in Lean 4 on canonical `Mathlib`
and `PaperLib` carriers (real Hilbert spaces, `MonotoneOperator.IsMaximalMonotone`,
`MonotoneOperator.IsWeakMintyAt`, `MonotoneOperator.resolvent`, `MonotoneOperator.fbResidual`,
`ProbabilityTheory.miniBatchAvg`, `MeasureTheory.Filtration`, and `MeasureTheory.condExp`).
Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms.

The empirical benchmark descriptions and plots in Section 5 (`main_paper.tex:756-904`) and
Appendix E (`supp_docs.tex:1009-1458`) are computational experiments rather than mathematical
theorems and are outside the scope of the formal proofs. Verified discrepancies in the compiled
source (Theorem 4.1's $\hat{\Theta}_2$ factor, Corollary 3.3's $\gamma = 3/4$ constant,
coupled-batch SAGA in Lemma B.2, non-cubic rounding of $b = \lfloor n^{2/3} \rfloor$, and the
planar matrix in Appendix A.2) are documented with compiling counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes).

## Module Map

All declarations live inside `namespace Papers.arxiv_2406_00937` and are exported by
`Papers/arxiv_2406_00937.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_00937/Defs.lean` | Finite-sum operator `finiteSumOp`, Assumptions 1.1–1.4 (`IsAveragedLipschitz`, `IsMaximalMonotone`, `IsWeakMintyAt`), VIP/fixed-point/forward-backward residual and implementable VFRBS resolvent equivalences, forward-reflected quantity `frq`, Definition 2.1 (`IsUnbiasedVREstimator`), VFR/VFRBS trajectories, and theorem constants. |
| `Papers/arxiv_2406_00937/Estimators.lean` | Conditional uniform without-replacement mini-batch and Bernoulli sampling, Loopless-SVRG estimator (Lemmas 2.1 and B.1), SAGA estimator (Lemmas 2.2 and B.2 under decoupled table updates), and the coupled-batch SAGA variance-reduction theorem (`lemma_saga_estimator_coupled`). |
| `Papers/arxiv_2406_00937/VFRConvergence.lean` | VFR Lyapunov functions (`vfrL`, `vfrE`), Lemma C.1 (`lemma_C1_vfr_key_estimate`), Theorem 3.1 (`theorem_3_1_vfr_convergence`), VFR + SVRG (Corollaries C.2 and 3.2), and VFR + SAGA (Corollary C.3 and amended Corollary 3.3). |
| `Papers/arxiv_2406_00937/VFRBSConvergence.lean` | VFRBS potential functions (`vfrbsL`, `vfrbsE`, `vfrbsR0Sq`), Lemma D.1 (`lemma_D1_vfrbs_condExp_bound`, `lemma_D1_vfrbs_key_bounds`, and the sharpened $k = 0$ descent `lemma_D1_vfrbs_step_zero_sharp`), Theorem 4.1 (`theorem_4_1_vfrbs_convergence`), Corollaries 4.2 and 4.3, and Remark D.2 (`remark_D2_lower_bounds_of_eta`). |
| `Papers/arxiv_2406_00937/Examples.lean` | Appendix A.2 counterexample and skew-symmetric repair, compiling counterexamples for every item in `## Formalization Notes`, and non-degenerate joint non-vacuity witnesses for Theorems 3.1 and 4.1 on `EuclideanSpace ℝ (Fin 2)`. |

## Formalization Notes

This file records discrepancies identified during the Lean 4 formalization of Quoc Tran-Dinh,
*Stochastic Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone
Generalized Equations* (`arXiv:2406.00937`, compiled from `VROG_icml2025_camera_ready.tex`,
`main_paper.tex`, and `supp_docs.tex`). Each item cites the compiled source location, states the
exact discrepancy, points to a compiling Lean 4 counterexample in
`Papers/arxiv_2406_00937/Examples.lean`, and records the sharp amended statement proved in the
formalization.

### 1. Theorem 4.1 (`th:VROG4NI_convergence`, `main_paper.tex:676-701`) — Extraneous $\hat{R}_0^2$ Factor in $\hat{\Theta}_2$ and Boundary Step Size

- **Source location**: `main_paper.tex:686` and `main_paper.tex:697` (and `main_paper.tex:493, 503`
  for the analogous $\eta = 1/(L\sqrt{M})$ boundary in Theorem 3.1).
- **Note**: In Theorem 4.1, $\hat{\Theta}_2$ is defined as
  $\hat{\Theta}_2 := \frac{4(3\gamma - 1)\hat{R}_0^2}{(1 - \gamma)(1 - M L^2 \eta^2)}$,
  which already contains a factor of $\hat{R}_0^2$, and is then multiplied by $\hat{R}_0^2$ again
  in the second inequality of `(VROG4NI_convergence_bound1)`:
  $\frac{1}{K+1}\sum_{k=0}^K \mathbb{E}[\|x^k - x^{k-1}\|^2] \le \frac{\hat{\Theta}_2 \hat{R}_0^2}{K+1}$,
  yielding $\hat{R}_0^4$ on the right-hand side instead of $\hat{R}_0^2$. For small initial error
  $\hat{R}_0 \ll 1$, the bound is violated. In addition, both Theorem 3.1 ($\Theta_2$) and
  Theorem 4.1 ($\hat{\Theta}_2$) allow $\eta = 1/(L\sqrt{M})$, where the denominator
  $1 - M L^2 \eta^2$ vanishes.
- **Counterexample**: `Papers.arxiv_2406_00937.counterexample_thm_4_1_theta2_extra_R0Sq`
  constructs a deterministic instance on $\mathbb{R}$ ($G(x) = x$, $T = 0$, $x^\star = 0$,
  $\kappa = 0$, $\gamma = 3/4$, $\eta = 1/3 < 2/3$, $x^0 = 10^{-3}$, $K = 1$) satisfying all
  hypotheses of Theorem 4.1 for which the printed right-hand side with $\hat{R}_0^4$ is strictly
  smaller than the left-hand side.
- **Formalization**: In `Papers/arxiv_2406_00937/Defs.lean` and `VFRBSConvergence.lean`
  (`vfrbsTheta2`, `theorem_4_1_vfrbs_convergence`), $\hat{\Theta}_2$ is defined without the extra
  factor as $\frac{4(3\gamma - 1)}{(1 - \gamma)(1 - M L^2 \eta^2)}$ for $\eta < 1/(L\sqrt{M})$,
  and the un-divided bound with $(1 - M L^2 \eta^2)$ on the left-hand side is proved for all
  $\eta \le 1/(L\sqrt{M})$ (and similarly in `theorem_3_1_vfr_convergence` for Theorem 3.1).
  Note that the first bound of Theorem 4.1 holds verbatim as printed: although the proof in
  `supp_docs.tex:912` omits the $\mu \gamma^2 \eta^2 \|G x^0 + v^0\|^2$ term from $\mathcal{L}_0$,
  `lemma_D1_vfrbs_step_zero_sharp` proves that using the sharper initial potential
  $\mathcal{L}_0' = \|x^0 + \gamma\eta(G x^0 + v^0) - x^\star\|^2$ yields the exact same
  telescoping inequality and preserves the printed bound with $\hat{R}_0^2$ and $\hat{\Theta}_1$.

### 2. Corollary 3.3 (`co:SVRG_convergence1_v3`, `main_paper.tex:552-564`, `supp_docs.tex:661-665`) — Numerical Constant for $\sigma$ and Rate Denominator

- **Source location**: `main_paper.tex:554, 559` and `supp_docs.tex:662, 664`.
- **Note**: For $\gamma = 3/4$ and $1 \le b \le n^{2/3}$, Corollary 3.3 states
  $\eta := \frac{1}{L\sqrt{M}} \ge \frac{0.1494 b^{3/2}}{n L}$ via evaluating
  $\sigma = \frac{\sqrt{3(2\gamma - 1)}}{\sqrt{10 + 61\gamma + 13\gamma^2 + 48\gamma^3}}$ as
  $0.14948$. At $\gamma = 3/4$, the denominator radicand is $1333/16$, so
  $\sigma = \sqrt{24/1333} \approx 0.13418 < 0.1494$. Furthermore, equation
  `(SFP_convergence_bound_v3)` writes $\frac{489 L^2 \|x^0 - x^\star\|^2}{b \mathbf{p}^2 (K+1)}$,
  referencing the SVRG probability parameter $\mathbf{p}$ (absent from SAGA) instead of $n^2/b^3$,
  with constant $489$ derived from the $0.1494$ value.
- **Counterexample**: `Papers.arxiv_2406_00937.counterexample_cor_3_3_eta_and_const` (and
  `vfrSagaSigma_three_fourths_lt_claimed`) verifies at $n = 1000$, $b = 100$ ($1 \le b = n^{2/3}$),
  $L = 1$ that $\frac{1}{L\sqrt{M}} \approx 0.14783 < 0.1494 = \frac{0.1494 b^{3/2}}{n L}$ and
  $\frac{32}{3}(1 + M) \approx 498.78 > 489 \frac{n^2}{b^3}$.
- **Formalization**: `Papers.arxiv_2406_00937.corollary_3_3_vfr_saga_repaired` proves
  $\sigma(3/4) \ge 0.1341$, the sharper step-size lower bound
  $\eta \ge \frac{0.1440 b^{3/2}}{n L}$ (via the algebraic identity
  $2 b^2 + 4(1 + \gamma^2)(n - b)(2n + b) \le 8(1 + \gamma^2) n^2$), the convergence bound with
  $526 \frac{n^2}{b^3}$ (and hence $604 \frac{n^2}{b^3}$), and $\Gamma(3/4) \le 842 \le 2816$.

### 3. Lemma B.2 (`le:SAGA_estimator_full`, `supp_docs.tex:269-289, 323-325`) — Coupled Mini-Batch Dependence in SAGA Table Update

- **Source location**: `main_paper.tex:413-417` and `supp_docs.tex:283-284, 324-325`.
- **Note**: The proof step at `supp_docs.tex:324-325` expands $\Delta_k$ into
  $(1 - b/n)\cdots + (b/n)\cdots$ as if the table-update mini-batch $\mathcal{B}_{k-1}$ were
  conditionally independent of $x^k$. When the same mini-batch $\mathcal{B}_{k-1}$ is used both to
  compute $x^k$ and to update $\hat{G}^k$ (`main_paper.tex:413-417`), the indicator
  $\mathbf{1}_{i \notin \mathcal{B}_{k-1}}$ and $\|G_i x^k - G_i x^{k-1}\|^2$ can correlate,
  violating the tighter coefficient $C = \frac{2(n - b)(2n + b) + b^2}{n b^2}$ of
  `supp_docs.tex:283, 288`.
- **Counterexample**: `Papers.arxiv_2406_00937.counterexample_lemma_B2_saga_coupled` constructs
  a genuine probability space ($\Omega = \mathbb{N} \to \mathrm{Fin}\,12$, uniform without-replacement
  batches of size $b = 11$ out of $n = 12$) with globally Lipschitz $G_i$, exact
  `IsCondUniformMiniBatch`, and exact `sagaTableUpdate` where the recurrence of Lemma B.2 fails
  strictly at $k = 3$.
- **Formalization**: `Papers/arxiv_2406_00937/Estimators.lean` proves both:
  1. `lemma_B2_saga_estimator_full` (and `lemma_2_2_saga_estimator`): the exact printed constants
     under a decoupled table-update mini-batch conditionally independent of $x^{k+1}$;
  2. `lemma_saga_estimator_coupled`: for coupled mini-batches ($\mathcal{B}_{\mathrm{update}} =
     \mathcal{B}$) without any independence assumption between $x^{k+1}$ and $\mathcal{B}_k$, the
     recurrence holds with the sharp coupled constant $C = \frac{4n + 2b}{b^2}$ (retaining the
     same $\rho = \frac{b}{2n}$, $\hat{C} = \frac{2(n - b)(2n + b)\gamma^2}{n b^2}$, and
     $\mathcal{O}(n + n^{2/3}\epsilon^{-2})$ scaling).

### 4. Corollaries 3.2, 3.3, C.2, C.3, 4.2, and 4.3 (`main_paper.tex:536, 563, 728, 747`, `supp_docs.tex:594, 654, 946, 979`) — Non-Cubic Rounding in $b = \lfloor n^{2/3} \rfloor$

- **Source location**: `supp_docs.tex:594, 654, 946, 979` and corresponding complexity clauses in
  Corollaries 3.2, 3.3, C.2, C.3, 4.2, and 4.3.
- **Note**: Setting $b := \lfloor n^{2/3} \rfloor$ and $\mathbf{p} := n^{-1/3}$ satisfies
  $b \mathbf{p}^2 = 1$ and $n^2 / b^2 = n^{2/3}$ only when $n^{2/3}$ is an integer (i.e., $n = m^3$
  is a perfect cube). When $n$ is not a perfect cube, $b < n^{2/3}$, so $b \mathbf{p}^2 < 1$ and
  the non-asymptotic factors $\frac{n}{b\mathbf{p}} + \frac{3}{\mathbf{p}^2}$ (SVRG) and
  $\frac{3 n^2}{b^2}$ (SAGA) strictly exceed $4 n^{2/3}$ and $3 n^{2/3}$, respectively.
- **Counterexample**: `Papers.arxiv_2406_00937.counterexample_floor_cube_complexity` verifies at
  $n = 2$ ($b = \lfloor 2^{2/3} \rfloor = 1$, $\mathbf{p} = 2^{-1/3}$) that $b \mathbf{p}^2 < 1$,
  $\frac{n}{b\mathbf{p}} + \frac{3}{\mathbf{p}^2} > 4 \cdot 2^{2/3}$, and
  $\frac{3 n^2}{b^2} > 3 \cdot 2^{2/3}$.
- **Formalization**: The four general corollaries (`corollary_C2_vfr_svrg_general`,
  `corollary_C3_vfr_saga_general`, `corollary_4_2_vfrbs_svrg`, and `corollary_4_3_vfrbs_saga`) in
  `VFRConvergence.lean` and `VFRBSConvergence.lean` prove both the general non-asymptotic oracle
  complexity bound in terms of $(n, b, \mathbf{p})$ (valid for all $1 \le b \le n^{2/3}$) and the
  exact printed $4\Gamma n^{2/3}$ / $3\Gamma n^{2/3}$ constant bounds in the cubic regime
  $n = m^3$, $b = m^2$, $\mathbf{p} = m^{-1}$; the $\gamma = 3/4$ specializations
  (`corollary_3_2_vfr_svrg` and `corollary_3_3_vfr_saga_repaired`) prove the concrete-constant
  iteration-count bounds for general $(n, b, \mathbf{p})$ together with the cubic-regime oracle
  complexity bounds.

### 5. Appendix A.2 (`apdix:subsec:nonmonotone_examples`, `supp_docs.tex:129-150`) — Symmetric Matrix Sign in Planar Nonmonotone Example

- **Source location**: `supp_docs.tex:132-149`.
- **Note**: For $\mathbf{G} := \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ and
  $\mathbf{T} := \begin{bmatrix} -\epsilon & 0 \\ 0 & 0 \end{bmatrix}$, the text states that
  $\mathbf{G}$ is symmetric positive semidefinite and that $\Psi = G + T$ is
  $\epsilon$-co-hypomonotone for any $\epsilon > 0$. In fact, $\mathbf{G}$ has eigenvalues $\pm 1$
  (so $\langle \mathbf{G}(1, -1), (1, -1) \rangle = -2 < 0$) and $\Psi$ fails to be
  $\epsilon$-co-hypomonotone whenever $0 < \epsilon < 1/\sqrt{2}$.
- **Counterexample**: `Papers.arxiv_2406_00937.appendixA2_printed_G_not_psd` and
  `appendixA2_printed_not_cohypomonotone`.
- **Formalization**: Replacing $\mathbf{G}$ by the skew-symmetric matrix
  $\begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ yields $\frac{1}{2}(\mathbf{G} + \mathbf{G}^\top) = 0$
  positive semidefinite, $\|\mathbf{G}\| = 1$, nonmonotonicity of $\Psi = G + T$, and
  $\epsilon$-co-hypomonotonicity (hence weak-Minty at $0$ with $\kappa = \epsilon$) for every
  $\epsilon > 0$ (`appendixA2_repaired_skew_inner_zero`, `appendixA2_repaired_norm_sub`,
  `appendixA2_repaired_nonmonotone`, `appendixA2_repaired_cohypomonotone`).

## Source & Attribution

- **Title**: *Stochastic Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone Generalized Equations*
- **Author(s)**: Quoc Tran-Dinh
- **Copyright**: Copyright © 2025 Quoc Tran-Dinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00937 (`arXiv:2406.00937v2`); ICML 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
