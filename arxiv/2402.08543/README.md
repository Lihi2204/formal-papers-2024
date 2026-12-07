# Theoretical Analysis of Leave-one-out Cross Validation for Non-differentiable Penalties under High-dimensional Settings (`arXiv:2402.08543v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, examples, mathematical remarks, and main theorem
of:

> Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, and Arian Maleki,
> *"Theoretical Analysis of Leave-one-out Cross Validation for Non-differentiable Penalties under
> High-dimensional Settings"*, `arXiv:2402.08543v2` (`math.ST`, 2024),
> https://arxiv.org/abs/2402.08543.

All declarations live in `namespace Papers.arxiv_2402_08543` (exported by
`Papers/arxiv_2402_08543.lean`) and are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms, on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. (Unnumbered Remark 2.2 in
`Consistency_LO.tex`, lines 388–390, is heuristic intuition prose comparing the $1/n$ rate to an
average of $n$ terms; every formalizable mathematical remark in Section 2.3 and Appendix D is
formalized.)

---

## Mathematical Overview

In high-dimensional M-estimation where sample size $n$ and dimension $p$ grow proportionally
($n / p \le \gamma_0$), classical leave-one-out cross-validation ($\mathrm{LO}$) estimates the
conditional out-of-sample prediction risk ($\mathrm{OO}$) of regularized empirical risk minimizers
over a closed convex constraint set $\Theta \subseteq \mathbb{R}^p$ with an elastic-net-augmented
non-differentiable regularizer $\lambda\big((1 - \eta) r_0(\beta) + \eta\|\beta\|_2^2\big)$
($\lambda > 0$, $\eta \in (0, 1)$). Under Gaussian covariates $\mathbf{x}_i \sim \mathcal{N}(0, \Sigma)$
with $\Sigma \preceq (C_X / p) I_p$ and convex $C^1$ losses $\ell, \phi$ of polynomial growth, the
main theorem (Theorem 2.1) establishes the non-asymptotic $L^2$ risk-estimation bound

$$\mathbb{E}\big[(\mathrm{LO} - \mathrm{OO})^2\big] \le \frac{C_v}{n},$$

implying $\mathrm{Var}(\mathrm{LO} - \mathrm{OO}) \le C_v / n$ and high-dimensional consistency in
probability $\mathrm{LO} - \mathrm{OO} \xrightarrow{p} 0$ as $n, p \to \infty$ with
$n / p \le \gamma_0$.

---

## Module Architecture & Source Correspondence (`arXiv:2402.08543v2`)

| Module | Compiled Source Coverage (`Consistency_LO.tex`) | Key Declarations in `Papers.arxiv_2402_08543` |
|:--- |:--- |:--- |
| `Defs.lean` | Section 1.2 (Eqs. 1–2), Section 2.1 (Assumptions A1–A5), Section 3.2 (Lemma 4, Eq. (7)), Appendix D.3 (Lemma 10) | `rermObjectiveSubset`, `rermMinimizer`, `rermMinimizerLeaveOne`, `rermMinimizerLeaveTwo`, `norm_rermMinimizer_sub_smooth_le`, `norm_rermMinimizer_sub_leaveOne_le`, `measurable_rermMinimizerSubset_subsetSigmaAlg`, `leaveOneOutRisk`, `outOfSampleRisk`, `cvTermV1`, `cvTermV2`, `integral_lo_sub_oo_sq_le_two_mul_add`, `IsPolyGrowthLoss`, `HasBoundedMoments` |
| `ProbLemmas.lean` | Appendix A (Lemma 8, Lemma 9) | `rosenthalNonnegConst`, `integral_sum_rpow_le_rosenthal`, `integral_norm_pow_eight_le_of_multivariateGaussian`, `integral_norm_pow_eight_le_of_multivariateGaussian_pos`, `integral_inner_pow_two_mul_le_of_multivariateGaussian`, `exists_counterexample_sum_xi_conc_linear_CX` |
| `GaussianSmoothing.lean` | Section 3.1 (Eq. (3), Lemma 1), Appendix D.1 (Hölder convexity & norm/seminorm remarks) | `stdGaussianDensity`, `gaussianSmooth`, `abs_gaussianSmooth_sub_le`, `tendsto_iSup_subtype_abs_gaussianSmooth_sub`, `tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub`, `contDiff_gaussianSmooth_of_holder`, `contDiffOn_gaussianSmooth_of_integrable_gt_one`, `eq_const_of_convexOn_of_holder_lt_one`, `integrable_seminorm_stdGaussian`, `contDiff_gaussianSmooth_seminorm`, `tendsto_iSup_abs_gaussianSmooth_seminorm` |
| `ConvexTools.lean` | Section 3.1 (Lemma 2, Eq. (6), Lemma 3), Appendix D.2 (Eq. (13) Jacobian remark) | `isMinOn_add_iff_eq_proximalOp`, `proximalOp_charIndicator_eq_metricProj`, `isMinOn_iff_eq_metricProj`, `mem_and_isMinOn_iff_eq_metricProj`, `exists_matrix_integral_eq_metricProj_sub`, `hasDerivAt_metricProj_segment`, `deriv_metricProj_segment` |
| `Examples.lean` | Appendix B (Bounded SNR), Appendix C.1 (Assumption A4), Appendix C.2 (Assumption A5) | `variance_inner_le_of_multivariateGaussian`, `le_variance_inner_of_multivariateGaussian`, `logistic_inv_var_bounds`, `poisson_inv_var_lower_bound`, `poisson_inv_var_upper_bound`, `lassoPenalty`, `groupLassoPenalty`, `genLassoPenalty`, `convexOn_schattenNorm`, `abs_schattenNorm_sub_le_sqrt_card_frobenius`, `linearLoss`, `isPolyGrowthLoss_linearLoss`, `hasBoundedMoments_linear_gaussian`, `logisticLoss`, `poissonLoss`, `poissonLoss_poly_growth`, `poisson_gaussian_moment_le`, `exists_const_poisson_gaussian_moment_le` |
| `MomentBounds.lean` | Section 3.2 (Lemma 5, Lemma 6), Appendix D.4–D.5 | `phiMomentConst`, `sqrt_integral_deriv_phi_sq_le`, `betaMomentConst`, `integral_inv_p_norm_sq_rpow_le_subset`, `ellDerivMomentConst`, `integral_deriv_ell_pow_eight_le_subset`, `integral_deriv_ell_pow_eight_le_leaveOne`, `integral_deriv_ell_pow_eight_le_leaveTwo` |
| `RiskBoundV2.lean` | Section 3.2 (Eq. (9), Eq. (11)) | `predRisk`, `abs_predRisk_sub_le`, `continuous_predRisk`, `cv2Const`, `memLp_cvTermV2_and_integral_sq_le` |
| `RiskBoundV1.lean` | Section 3.2 (Lemma 7), Appendix D.6 (constant $C_{v1}$ bound) | `cv1Const`, `memLp_cvTermV1_and_integral_sq_le` |
| `MainTheorem.lean` | Section 2.3 (Theorem 2.1, Remarks 2.1 & 2.3), Section 3.1–3.2 smoothing bridge, theorem-level formalization notes counterexamples & non-vacuity | `tendsto_rermMinimizer_gaussianSmooth`, `tendsto_rermMinimizerSubset_gaussianSmooth_seminorm`, `rermMinimizer_gaussianSmooth_eq_metricProj`, `cvConst`, `memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le`, `integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le_of_lipschitz`, `variance_leaveOneOutRisk_sub_outOfSampleRisk_le`, `tendsto_prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge`, `exists_lasso_linearRegression_satisfying_thm_main` |

### Shared Canonical Carriers

- Parameter vectors & inner products: `EuclideanSpace ℝ (Fin p)` (`PiLp 2`) with `⟪·, ·⟫_ℝ` and
  `Seminorm ℝ (EuclideanSpace ℝ (Fin p))`.
- Metric projection & proximal calculus: `Optimization.metricProj`,
  `VariationalAnalysis.proximalOp`, `VariationalAnalysis.charIndicator`,
  `TauCeti.moreauYosidaResolvent`.
- Matrix & Schatten norms: `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.schattenNorm`.
- Probability & distributions: `MeasureTheory.Measure`, `ProbabilityTheory.condExp`,
  `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`,
  `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.stdGaussian`,
  `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.poissonMeasure`.

### Documented Source Repairs

All mathematical repairs required for universal soundness — including the feasibility anchor
$0 \in \Theta$ and penalty normalization $r_0(0) = 0$ in Lemma 6 and
Theorem 2.1, inclusion of the omitted Assumption A5 parameters in $C_\phi, C_\beta, C_\ell,
C_v$, the multivariate Jacobian factor $\alpha^p$, $\mathbb{R}^p$ vs. $\Theta$ integration domain,
and threshold $\alpha > 1$ in Lemma 1, lower semicontinuity in
Lemma 2, quartic scaling $C_X^4$ (and $p = 1$ constant $105$) in
Lemma 8, the $\sqrt{m}\,\|D\|_{\mathrm{op}}$ Lipschitz bound for Generalized
LASSO, and the Appendix C.2 intermediate displays — are documented with compiling counterexamples in
`## Formalization Notes`.

---

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`Consistency_LO.tex` of Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad,
and Arian Maleki, *"Theoretical Analysis of Leave-one-out Cross Validation for Non-differentiable
Penalties under High-dimensional Settings"* (`arXiv:2402.08543v2`, `math.ST`, 2024), together with
the repairs adopted in `namespace Papers.arxiv_2402_08543` and the compiling counterexamples that
witness each point on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.

---

### 1. Feasibility Anchor $0 \in \Theta$ and Penalty Normalization $r_0(0) = 0$ in Lemma 6 and Theorem 2.1

- **Source location (`arXiv:2402.08543v2`)**: Section 2.1, Assumption A1 (`Consistency_LO.tex`,
  line 298) and Assumption A4 (line 305); Section 2.3, Theorem 2.1 (lines 361–377);
  Section 3.2, Lemma 6 (lines 786–796); Appendix D.5 (lines 1618–1621).
- **Statement in source**: Assumption A1 requires $\Theta \subset \mathbb{R}^p$ to be a closed
  convex set (implicitly nonempty) and Assumption A4 requires $r_0$ to be nonnegative, convex, and
  Lipschitz continuous, without requiring $0 \in \Theta$ or $r_0(0) = 0$. The proof of Lemma 6
  at lines 1618–1621 compares the objective at the minimizer
  $\hat\beta$ against the origin via $h(\hat\beta) \le h(0) \le \sum_{j=1}^n \ell(y_j, 0)$, which
  uses both $0 \in \Theta$ and $r_0(0) = 0$.
- **Note**: Without $0 \in \Theta$ (for instance $\Theta = \{(R, 0)\} \subseteq \mathbb{R}^2$
  with $r_0 \equiv 0$) or without $r_0(0) = 0$ (for instance $\Theta = \mathbb{R}^2$, $\ell \equiv 0$,
  and $r_0(\beta) = 2 R |\beta_1 - R|$), all stated Assumptions A1–A5 hold with fixed parameters
  $(\gamma_0, \lambda, \eta, C, c_X, C_X, s, C_Y)$, yet $\hat\beta = \hat\beta_{/1} = (R, 0)$
  deterministically, so $p^{-1}\|\hat\beta\|_2^2 = R^2 / 2$ and
  $\mathbb{E}[(\mathrm{LO} - \mathrm{OO})^2] = R^4 / 8$ become arbitrarily large as $R \to \infty$.
- **Formalization repair & counterexamples**: `integral_inv_p_norm_sq_rpow_le_subset`,
  `integral_deriv_ell_pow_eight_le_subset`, `memLp_cvTermV2_and_integral_sq_le`,
  `memLp_cvTermV1_and_integral_sq_le`, and
  `memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le` include explicit hypotheses
  `(hΘ₀ : 0 ∈ Θ)` and `(hr₀_zero : r₀ 0 = 0)`. Counterexamples are proved in
  `Papers.arxiv_2402_08543.exists_counterexample_assumption_a5_without_zero_mem`,
  `Papers.arxiv_2402_08543.exists_counterexample_assumption_a5_without_r0_zero`
  (`MomentBounds.lean`),
  `Papers.arxiv_2402_08543.exists_counterexample_thm_main_without_zero_mem`, and
  `Papers.arxiv_2402_08543.exists_counterexample_thm_main_without_r0_zero`
  (`MainTheorem.lean`).

---

### 2. Omitted Assumption A5 Parameters in $C_\phi$, $C_\beta$, $C_\ell$, and $C_v$

- **Source location (`arXiv:2402.08543v2`)**: Section 2.1, Assumption A5 (`Consistency_LO.tex`,
  lines 314–324); Section 2.3, Theorem 2.1 (lines 361–377); Section 3.2, Lemma 5 (lines 699–724)
  and Lemma 6 (lines 786–796).
- **Statement in source**: Assumption A5 posits a constant $C > 0$ bounding $|\ell(y, z)|$,
  $|\dot\ell(y, z)|$, $|\phi(y, z)|$, and $|\dot\phi(y, z)|$ by $C(1 + |y|^s + |z|^s)$ and response
  moment bounds $C_Y(m)$. Lemma 5 (line 700) states that $C_\phi$ depends
  only on $\{s, C_X\}$ (omitting both $C$ and $C_Y(4s)$), while the parameter lists for $C_\beta(t)$
  (`{\gamma_0, \lambda, \eta, C_Y(\cdot), s, t}`), $C_\ell$
  (`{\gamma_0, \lambda, \eta, C_Y(\cdot), s, C_X}`), and $C_v$
  (`{\gamma_0, \lambda, \eta, C_X, s, C_Y(\cdot)}`) omit $C$.
- **Note**: In Lemma 5, fixing $(s, C_X) = (2, 1)$ and $C = 1$ while
  varying $Y_0$ makes $\sqrt{\mathbb{E}[\phi_0(\beta)^2]}$ arbitrarily large via $C_Y(4s)$; in
  Theorem 2.1, fixing $(\gamma_0, \lambda, \eta, C_X, s, C_Y)$ with $0 \in \Theta$
  and $r_0(0) = 0$ while scaling $\phi = K \cdot \mathrm{linearLoss}$ ($C = K$) makes
  $\mathbb{E}[(\mathrm{LO} - \mathrm{OO})^2] = K^2 / 2$ arbitrarily large.
- **Formalization repair & counterexamples**: `phiMomentConst` takes `(C, s, C_X, C_Y (4 * s))`,
  and `betaMomentConst`, `ellDerivMomentConst`, `cv2Const`, `cv1Const`, and `cvConst` include `C`.
  Counterexamples are proved in
  `Papers.arxiv_2402_08543.exists_counterexample_mean_dphi0_missing_A5_params`
  (`MomentBounds.lean`) and `Papers.arxiv_2402_08543.exists_counterexample_thm_main_missing_C`
  (`MainTheorem.lean`).

---

### 3. Multivariate Jacobian $\alpha^p$, Integration Domain $\mathbb{R}^p$ vs. $\Theta$, and Global vs. $\Theta$-Restricted Hölder Continuity in Gaussian Smoothing

- **Source location (`arXiv:2402.08543v2`)**: Section 3.1, Eq. (3) (`Consistency_LO.tex`,
  line 424), Lemma 1 Part (2) (lines 433–440), and Appendix D.1 (lines 1216–1220 and 1260–1267).
- **Statement in source**: Eq. (3) writes $r_0^\alpha(\beta) = \int_\Theta r_0(\beta - z) \alpha
  \phi(\alpha z)\,dz$, Appendix D.1 (line 1216) extends $r_0$ to $\mathbb{R}^p$ by setting
  $r_0(\beta) = 0$ for $\beta \notin \Theta$ and integrates $\alpha \phi(\alpha z)$ over
  $\mathbb{R}^p$, and Lemma 1 Part (2) assumes $(L, k)$-Hölder continuity only for $x, y \in \Theta$.
- **Note**:
  1. Under $u = \alpha z$ on $\mathbb{R}^p$ ($\alpha > 0$), $du = \alpha^p\,dz$; with scalar factor
     $\alpha$ in dimension $p = 2$ and $r_0 \equiv 1$, the integral over $\mathbb{R}^2$ equals
     $\alpha^{-1} \to 0 \neq 1 = r_0(\beta)$ as $\alpha \to \infty$.
  2. Even with normalized kernel $\alpha^p \phi(\alpha z)$, integrating over $\Theta = [0, 1]
     \subset \mathbb{R}$ (or extending $r_0 \equiv 1$ by $0$ outside $\Theta$ as at line 1216)
     gives $\le 1/2$ at boundary point $\beta = 1 \in \Theta$ for every $\alpha > 0$, so uniform
     convergence to $r_0$ on $\Theta$ does not hold; conversely, if $r_0$ is integrated over
     $\mathbb{R}^p$ while $(L, k)$-Hölder continuity is assumed only on $\Theta = [-1, 1]$ (e.g.,
     $r_0(x) = \max(0, |x| - 1) e^{x^2}$), $r_0(\beta - \alpha^{-1} u)$ need not be Gaussian
     integrable at $\alpha = 1$.
- **Formalization repair & counterexamples**: `gaussianSmooth r₀ α β` is defined as
  $\mathbb{E}_{u \sim \mathcal{N}(0, I_p)}[r_0(\beta - \alpha^{-1} u)]$ on $\mathbb{R}^p$
  (`gaussianSmooth_eq_integral_density` gives the $\alpha^p \phi(\alpha z)$ kernel),
  `tendsto_iSup_subtype_abs_gaussianSmooth_sub` assumes global $(L, k)$-Hölder continuity on
  $\mathbb{R}^p$ (satisfied by Assumption A4 regularizers), and
  `tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub` provides the canonical metric-projection
  extension $r_0 \circ \Pi_\Theta$ when $r_0$ is $(L, k)$-Hölder only on closed convex $\Theta$.
  Counterexamples are proved in
  `Papers.arxiv_2402_08543.exists_counterexample_gaussian_smooth_unnormalized`,
  `Papers.arxiv_2402_08543.exists_counterexample_gaussian_smooth_restricted_domain`, and
  `Papers.arxiv_2402_08543.exists_counterexample_gaussian_smooth_holder_on_subset_not_integrable`
  (`GaussianSmoothing.lean`).

---

### 4. Integrability Threshold $\alpha > 1$ vs. $\alpha > 0$ in Lemma 1 Part (1)

- **Source location (`arXiv:2402.08543v2`)**: Section 3.1, Lemma 1 Part (1) (`Consistency_LO.tex`,
  lines 431–432) and Appendix D.1 (lines 1218–1257).
- **Statement in source**: Assuming $r_0(z) \|z\|_2^k \exp(-\frac{1}{2}\|\beta_0 - z\|_2^2)$ is
  integrable for some $\beta_0 \in \mathbb{R}^p$, Part (1) states that $r_0^\alpha \in
  C^k(\mathrm{int}(\Theta))$ for every $\alpha > 0$.
- **Note**: Dominating the shifted Gaussian kernel $\exp(-\frac{\alpha^2}{2}\|\beta - z\|_2^2)$
  against $\exp(-\frac{1}{2}\|\beta_0 - z\|_2^2)$ for arbitrary $\beta \neq \beta_0$ requires
  $\alpha^2 > 1$ (which holds throughout the $\alpha \to \infty$ smoothing limit in Section 3.2;
  under polynomial or Hölder growth, smoothness holds for all $\alpha > 0$). For $p = 1$,
  $\alpha = 1$, $k = 0$, $\beta_0 = 0$, and $r_0(z) = \exp(\frac{1}{2}z^2 - 2|z|)$, the
  integrability hypothesis holds ($\int_{\mathbb{R}} e^{-2|z|}\,dz = 1$), yet at $\beta = 3$ the
  convolution integrand equals $(2\pi)^{-1/2} e^{z - 9/2}$ on $[0, \infty)$ and is not Lebesgue
  integrable.
- **Formalization repair & counterexample**: `contDiff_gaussianSmooth_of_integrable_gt_one` and
  `contDiffOn_gaussianSmooth_of_integrable_gt_one` prove $C^\infty$ / $C^k$ smoothness under
  `1 < α`, and `Papers.arxiv_2402_08543.exists_counterexample_gaussian_smooth_integrable_le_one`
  (`GaussianSmoothing.lean`) proves the $\alpha = 1$ counterexample.

---

### 5. Lower Semicontinuity of $R$ in Lemma 2

- **Source location (`arXiv:2402.08543v2`)**: Section 3.1, Lemma 2 (`Consistency_LO.tex`,
  lines 457–481), citing Proposition 3.1 (iii)(b) of P. L. Combettes and
  V. R. Wajs, *"Signal recovery by proximal forward-backward splitting"*, Multiscale Modeling &
  Simulation 4(4) (2005), 1168–1200.
- **Statement in source**: Lemma 2 states the equivalence
  $x = \mathrm{prox}_R(x - \nabla L(x)) \iff x \in \arg\min(L + R)$ assuming $R$ is proper convex
  with $\mathrm{dom}(R)$ closed and $L$ is convex on $\mathrm{dom}(R)$, omitting the
  lower-semicontinuity hypothesis of $\Gamma_0(\mathcal{H})$ in Combettes and Wajs (2005),
  Proposition 3.1. (In the paper's constrained specialization $R = \delta_\Theta$ for closed convex
  $\Theta$, lower semicontinuity holds automatically.)
- **Note**: Even when $\mathrm{dom}(R)$ is closed, $R$ need not be lower semicontinuous at
  boundary points: for $R : \mathbb{R} \to \overline{\mathbb{R}}$ defined by $R(0) = 1$,
  $R(x) = 0$ on $(0, 1]$, and $+\infty$ outside $[0, 1]$ with $L \equiv 0$, $R$ is proper convex
  with closed effective domain $\mathrm{dom}(R) = [0, 1]$, yet the Moreau–Yosida resolvent set
  $\arg\min_z \{R(z) + \frac{1}{2}|z|^2\}$ at $0$ is empty (because the infimum $0$ is not
  attained) and $0 = \mathrm{prox}_R(0 - \nabla L(0))$ does not minimize $L + R$.
- **Formalization repair & counterexample**: `isMinOn_add_iff_eq_proximalOp` assumes
  `ConvexOn ℝ {z | R z ≠ ⊤} L` together with `(hR_lsc : LowerSemicontinuous R)` (discharged
  automatically from `IsClosed Θ` in `isMinOn_iff_eq_metricProj` and
  `mem_and_isMinOn_iff_eq_metricProj`), and
  `Papers.arxiv_2402_08543.exists_counterexample_prox_resolvent_empty_without_lsc`
  (`ConvexTools.lean`) proves the closed-domain counterexample.

---

### 6. Quartic Scaling $C_X^4$ vs. $C_X$ (and $p = 1$ Constant $105$) in Lemma 8

- **Source location (`arXiv:2402.08543v2`)**: Appendix A, Lemma 8 (`Consistency_LO.tex`,
  lines 920–967; note line 921 refers to Assumption A2 where Gaussian
  covariates are Assumption A3 at line 302).
- **Statement in source**: While lines 962–965 in the proof compute
  $\mathbb{E}\|\mathbf{x}_i\|_2^8 \le 24 C_X^4$ for $p \ge 2$, the lemma display at line 934 prints
  $\mathbb{E}\|\mathbf{x}_i\|_2^8 \le 24 C_X$. In addition, Section 3.2 applies the eighth-moment
  bound for all $p \ge 1$, where at $p = 1$ a standard normal satisfies
  $\mathbb{E}[Z^8] = 7!! = 105$.
- **Note**: For $p = 2$, $c_X = C_X = 10$, and $S = 5 I_2$,
  $\mathbb{E}\|\mathbf{x}_i\|_2^8 = 24 C_X^4 = 240000 > 240 = 24 C_X$.
- **Formalization repair & counterexample**: `integral_norm_pow_eight_le_of_multivariateGaussian`
  proves $\mathbb{E}\|\mathbf{x}_i\|_2^8 \le 24 C_X^4$ for $p \ge 2$,
  `integral_norm_pow_eight_le_of_multivariateGaussian_pos` proves
  $\mathbb{E}\|\mathbf{x}_i\|_2^8 \le 105 C_X^4$ for all $p \ge 1$ (used in `cv2Const` and
  `cv1Const`), and `Papers.arxiv_2402_08543.exists_counterexample_sum_xi_conc_linear_CX`
  (`ProbLemmas.lean`) proves the $p = 2, C_X = 10$ counterexample.

---

### 7. Euclidean-to-$\ell_1$ Lipschitz Constant $\sqrt{m}\,\|D\|_{\mathrm{op}}$ for Generalized LASSO

- **Source location (`arXiv:2402.08543v2`)**: Appendix C.1 (`Consistency_LO.tex`,
  lines 1037–1039) and Appendix D.1 (lines 1280–1283).
- **Statement in source**: For $r_0(\beta) = \|D\beta\|_1$ ($D \in \mathbb{R}^{m \times p}$),
  Appendix C.1 (line 1038) states Lipschitz constant $\sigma_{\max}(D) = \|D\|_{\mathrm{op}}$
  (without $\sqrt{m}$), whereas Appendix D.1 (line 1281) writes $|r_0(x) - r_0(y)| \le
  \sqrt{m}\|x - y\|_2$ (without $\|D\|_{\mathrm{op}}$).
- **Note**: For $m = p = 4$, $D = I_4$ ($\|D\|_{\mathrm{op}} = 1$), and
  $\beta = (1, 1, 1, 1)$, $\|D\beta\|_1 = 4 > 2 = \|D\|_{\mathrm{op}}\|\beta\|_2$; conversely, for
  $m = p = 1$ and $D = 2 I_1$, $|r_0(1) - r_0(0)| = 2 > 1 = \sqrt{m}\|1 - 0\|_2$.
- **Formalization repair & counterexamples**: `lipschitzWith_genLassoPenalty` proves the sharp
  $(\sqrt{m}\,\|D\|_{\mathrm{op}})$-Lipschitz bound, and
  `Papers.arxiv_2402_08543.exists_counterexample_genLasso_opNorm_lipschitz` and
  `Papers.arxiv_2402_08543.exists_counterexample_genLasso_sqrt_m_lipschitz` (`Examples.lean`)
  disprove each partial bound.

---

### 8. Logistic Loss Display Sign and Intermediate Poisson Inequalities in Appendix C.2

- **Source location (`arXiv:2402.08543v2`)**: Appendix C.2 (`Consistency_LO.tex`,
  lines 1129, 1164, and 1179).
- **Statement in source**:
  1. Line 1129 displays the logistic negative log-likelihood as
     $y \log(1 - e^{-z}) + (1 - y) \log(1 + e^z)$ (whereas the derivative display at line 1137 uses
     the standard logistic loss $y \log(1 + e^{-z}) + (1 - y) \log(1 + e^z)$).
  2. Line 1164 writes the conditional Poisson moment inequality
     $\mathbb{E}(|y|^m \mid \mathbf{x}_i) \le (C_* \mu)^m m^m$ for $y \mid \mathbf{x}_i \sim
     \mathrm{Poisson}(\mu)$ on the way to the marginal display
     $\mathbb{E}[y^m] \le (C_* m)^m e^{m^2 C_X \xi^2 / 2}$ (lines 1168–1173).
  3. Line 1179 writes the intermediate Poisson log-likelihood bound
     $|y \log \log(1 + e^z)| \le |y \log(\log 2 + |z|)|$ on the way to quadratic growth
     $\ell(y, z) \le C(y^2 + z^2 + 1)$ (line 1182).
- **Note**:
  1. For $z \le 0$, $1 - e^{-z} \le 0$ lies outside $(0, \infty)$, whereas
     $-\log((1 + e^{-z})^{-1}) = \log(1 + e^{-z})$.
  2. At $m = 2$, $\mathbb{E}_{y \sim \mathrm{Poisson}(\mu)}[y^2] = \mu + \mu^2$, which exceeds
     $(C_* \mu)^2 \cdot 2^2 = 4 C_*^2 \mu^2$ as $\mu \to 0^+$ for any constant $C_* > 0$; however,
     the target marginal bound $\mathbb{E}[y^m] \le (C_* m)^m e^{m^2 C_X \xi^2 / 2}$ at lines
     1168–1173 holds for all $m \ge 0$ via Poisson exponential moments.
  3. At $y = 1$ and $z = -4$, $|\log \log(1 + e^{-4})| > 2 > |\log(\log 2 + 4)|$, although the
     target quadratic bound at line 1182 holds globally via $|\log \log(1 + e^z)| \le 1 + |z|$.
- **Formalization repair & counterexamples**: `logisticLoss` uses $\log(1 + e^{-z})$,
  `exists_const_poisson_gaussian_moment_le` (alongside `poisson_gaussian_moment_le`) proves the
  exact marginal moment display $\mathbb{E}[y^m] \le (C_* m)^m e^{m^2 C_X \xi^2 / 2}$ for all
  $m \in \mathbb{N}$, and `poissonLoss_poly_growth` proves the global quadratic loss bound;
  counterexamples to the three intermediate/printed displays are proved in
  `Papers.arxiv_2402_08543.exists_counterexample_logistic_printed_sign`,
  `Papers.arxiv_2402_08543.exists_counterexample_poisson_cond_moment_step` (`Examples.lean`), and
  `Papers.arxiv_2402_08543.exists_counterexample_poisson_intermediate_log_bound`
  (`MainTheorem.lean`).

## Source & Attribution

- **Adapted work**: This Lean 4 formalization is an AI-generated mathematical adaptation and
  translation of:
  - **Title**: *Theoretical Analysis of Leave-one-out Cross Validation for Non-differentiable
    Penalties under High-dimensional Settings*
  - **Authors**: Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, and Arian Maleki
  - **Identifier & URL**: `arXiv:2402.08543v2` (`arXiv math.ST`, 2024-02-13),
    https://arxiv.org/abs/2402.08543
  - **Original copyright**: Copyright (c) 2024 Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, and
    Arian Maleki.
  - **Source license**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
    https://creativecommons.org/licenses/by/4.0/ (full legal code and disclaimer of warranties:
    https://creativecommons.org/licenses/by/4.0/legalcode). The original work is provided "as is"
    without warranties or representations of any kind.
  - **Modifications & non-endorsement**: Mathematical definitions, lemmas, examples, remarks, and
    theorems from `Consistency_LO.tex` (`arXiv:2402.08543v2`) were
    translated and formalized in Lean 4 inside `namespace Papers.arxiv_2402_08543`, with
    documented hypothesis and constant repairs recorded in `## Formalization Notes`. No endorsement
    by the original authors is implied.
