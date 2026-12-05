module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v1),
   https://arxiv.org/abs/2405.15020v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Papers.arxiv_2405_15020.ExactAdjoint

/-!
# Exponential Integrator Solvers for Adjoint Diffusion ODEs

This module formalizes the exponential integrator $\varphi$-function calculus on the half log-SNR
domain, the $(k - 1)$-th order Taylor expansion of the exact log-SNR adjoint variation-of-constants
integrals with explicit $\mathcal{O}(|h|^{k+1})$ remainder bounds, the single-step and multi-step
first-order and second-order AdjointDEIS solvers (`AdjointDEIS-1`, `AdjointDEIS-2`, and
`AdjointDEIS-2M`), the buffered multi-step execution over arbitrary time grids, and the factor-of-2
Stratonovich SDE solver variant.

## Main declarations

* `Papers.arxiv_2405_15020.phiSeries_zero_real`,
  `Papers.arxiv_2405_15020.phiSeries_succ_integral_real`,
  `Papers.arxiv_2405_15020.phiSeries_succ_recurrence`,
  `Papers.arxiv_2405_15020.phiSeries_one_eq`,
  `Papers.arxiv_2405_15020.phiSeries_two_eq`: real scalar specializations, integral identity,
  recurrence relation, and closed-form expressions for `NumericalAnalysis.phiSeries`.
* `Papers.arxiv_2405_15020.integral_exp_neg_mul_pow_div_factorial` and
  `Papers.arxiv_2405_15020.integral_halfLogSNR_exp_neg_mul_pow_div_factorial`: exact analytical
  evaluation of the exponentially weighted monomial integrals
  $\int_{\lambda_t}^{\lambda_s} e^{-\lambda} \frac{(\lambda - \lambda_t)^n}{n!}\,\mathrm{d}\lambda
  = \frac{\sigma_s}{\alpha_s} h^{n+1} \varphi_{n+1}(h)$ and its $n = 0, 1$ corollaries.
* `Papers.arxiv_2405_15020.scaledVJPX`, `Papers.arxiv_2405_15020.scaledVJPZ`,
  `Papers.arxiv_2405_15020.scaledVJPTheta`, `Papers.arxiv_2405_15020.modelScaledVJPX`,
  `Papers.arxiv_2405_15020.modelScaledVJPZ`, `Papers.arxiv_2405_15020.modelScaledVJPTheta`:
  scaled vector-Jacobian products with respect to state, conditioning, and model parameters.
* `Papers.arxiv_2405_15020.adjoint_x_exact_logSNR_taylor`,
  `Papers.arxiv_2405_15020.adjoint_z_exact_logSNR_taylor`, and
  `Papers.arxiv_2405_15020.adjoint_theta_exact_logSNR_taylor`: $(k - 1)$-th order log-SNR Taylor
  expansions of the exact adjoint trajectories with explicit $\mathcal{O}(|h|^{k+1})$ remainder
  norm bounds.
* `Papers.arxiv_2405_15020.adjointDEIS1Step`, `Papers.arxiv_2405_15020.adjointDEIS1Run`,
  `Papers.arxiv_2405_15020.tendsto_secant_logSNR_deriv`,
  `Papers.arxiv_2405_15020.expm1_div_two_sub_phi2_mul_bound`,
  `Papers.arxiv_2405_15020.tendsto_expm1_div_two_sub_phi2_mul_div_sq`: first-order AdjointDEIS-1
  solver, log-SNR secant derivative limit, and quadratic $\varphi_2$ weight approximation bound
  with sharp asymptotic constant $1/12$.
* `Papers.arxiv_2405_15020.adjointDEIS2ExactStep`,
  `Papers.arxiv_2405_15020.adjointDEIS2MStep`,
  `Papers.arxiv_2405_15020.adjointDEIS2MRun`,
  `Papers.arxiv_2405_15020.adjointDEIS2MAlgStep_eq_adjointDEIS2MStep`, and
  `Papers.arxiv_2405_15020.adjointDEIS2MSDERun`: second-order single-step and multi-step
  AdjointDEIS-2M solvers, buffered grid execution with AdjointDEIS-1 startup, algebraic
  equivalence between the buffered `(D_i, E_i, F_i)` formulation and the two-point difference
  update, and the Stratonovich diffusion SDE factor-of-2 variant.

## Source correspondence

* Section 2.2, Eq. (2.8), Eq. (2.9), Eq. (2.10), and
  Appendix B.2, Eqs. (B.15)–(B.16), (B.21):
  `scaledVJPX`, `scaledVJPZ`, `scaledVJPTheta`, `modelScaledVJPX`, `modelScaledVJPZ`,
  `modelScaledVJPTheta`, `adjoint_x_exact_logSNR_taylor`, `adjoint_z_exact_logSNR_taylor`,
  `adjoint_theta_exact_logSNR_taylor`.
* Appendix B.2, Eqs. (B.17)–(B.20) (`\label{eq:exponential_integral}`, lines 1060–1075):
  `phiSeries_zero_real`, `phiSeries_succ_integral_real`, `phiSeries_succ_recurrence`,
  `phiSeries_one_eq`, `phiSeries_two_eq`, `integral_exp_neg_mul_pow_div_factorial`,
  `integral_halfLogSNR_exp_neg_mul_pow_div_factorial`, `integral_halfLogSNR_exp_neg_zero`,
  `integral_halfLogSNR_exp_neg_sub`.
* Section 2.2, Eq. (2.11) and Appendix B.3, Eqs. (B.22)–(B.23):
  `adjointDEIS1StepX`, `adjointDEIS1StepZ`, `adjointDEIS1StepTheta`, `adjointDEIS1Step`,
  `adjointDEIS1Step_eq_taylor_one`, `adjointDEIS1Run`.
* Section 2.2, Eq. (2.12) and Appendix B.4, Eqs. (B.24)–(B.31):
  `tendsto_secant_logSNR_deriv`, `expm1_div_two_sub_phi2_mul_eq`,
  `expm1_div_two_sub_phi2_mul_bound`, `tendsto_expm1_div_two_sub_phi2_mul_div_sq`,
  `adjointDEIS2ExactStepX`, `adjointDEIS2ExactStepZ`, `adjointDEIS2ExactStepTheta`,
  `adjointDEIS2ExactStep`, `adjointDEIS2MStepX`, `adjointDEIS2MStepZ`,
  `adjointDEIS2MStepTheta`, `adjointDEIS2MStep`.
* Appendix G.1, Algorithm 1 (`\label{alg:adjointDEIS-2M}`, lines 1668–1702):
  `adjointDEIS2MBufferComb`, `adjointDEIS2MAlgStep`,
  `adjointDEIS2MAlgStep_eq_adjointDEIS2MStep`, `adjointDEIS2MRun`,
  `adjointDEIS2MSDERun`, `adjointDEIS2MSDERun_eq_two_smul_noise`.

## Formalization notes

* In Appendix G.1, Algorithm 1 (`\label{alg:adjointDEIS-2M}`, line 1684), the startup update for
  $\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_1)$ outside the `for i = 1, ..., M - 1` loop writes
  $\frac{\alpha_{t_i}}{\alpha_{t_1}}\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_0)$ with an unbound
  loop subscript $i$; matching Section 2.2 Eq. (2.11) and Appendix B.3 Eq. (B.22) (as well as the
  $\alpha_{t_0}$ factors in lines 1684–1686), the numerator at the startup step from $t_0$ to $t_1$
  is $\alpha_{t_0}$, i.e., $\frac{\alpha_{t_0}}{\alpha_{t_1}}$ (`adjointDEIS2MRun_one`).
-/

public section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1. Exponential Integrator `φ`-Functions and Half Log-SNR Monomial Integrals -/

/-- On `ℝ`, `NumericalAnalysis.phiSeries 0 h` equals `Real.exp h`. -/
theorem phiSeries_zero_real (h : ℝ) : NumericalAnalysis.phiSeries 0 h = Real.exp h := by
  rw [NumericalAnalysis.phiSeries_zero, Real.exp_eq_exp_ℝ]

/-- Evaluation of `NumericalAnalysis.phiSeries n` at `0 : ℝ` yields `(n ! : ℝ)⁻¹`. -/
theorem phiSeries_apply_zero_real (n : ℕ) :
    NumericalAnalysis.phiSeries n (0 : ℝ) = (n.factorial : ℝ)⁻¹ :=
  NumericalAnalysis.phiSeries_apply_zero_field n

/-- Integral representation of the scalar exponential integrator function $\varphi_{n+1}(h)$:
$\varphi_{n+1}(h) = \int_0^1 \frac{u^n}{n!} e^{(1 - u) h}\,\mathrm{d}u$. -/
theorem phiSeries_succ_integral_real (n : ℕ) (h : ℝ) :
    NumericalAnalysis.phiSeries (n + 1) h =
      ∫ u in (0 : ℝ)..1, (u ^ n / (n.factorial : ℝ)) * Real.exp ((1 - u) * h) := by
  rw [NumericalAnalysis.phiSeries_succ_eq_integral]
  refine integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Invertibility-free scalar recurrence $h \varphi_{n+1}(h) = \varphi_n(h) - (n!)^{-1}$ on `ℝ`. -/
theorem mul_phiSeries_succ_real (n : ℕ) (h : ℝ) :
    h * NumericalAnalysis.phiSeries (n + 1) h =
      NumericalAnalysis.phiSeries n h - (n.factorial : ℝ)⁻¹ := by
  have hmul := NumericalAnalysis.mul_phiSeries_succ n h
  rwa [← Algebra.algebraMap_eq_smul_one, map_inv₀, map_natCast] at hmul

/-- Quotient recurrence $\varphi_{n+1}(h) = (\varphi_n(h) - \varphi_n(0)) / h$ for $h \ne 0$. -/
theorem phiSeries_succ_recurrence (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    NumericalAnalysis.phiSeries (n + 1) h =
      (NumericalAnalysis.phiSeries n h - NumericalAnalysis.phiSeries n (0 : ℝ)) / h := by
  rw [NumericalAnalysis.phiSeries_apply_zero_field, NumericalAnalysis.phiSeries_succ_eq_div n hh]

/-- Product identity $h \varphi_1(h) = e^h - 1$ valid for all $h \in \mathbb{R}$. -/
theorem mul_phiSeries_one_real (h : ℝ) :
    h * NumericalAnalysis.phiSeries 1 h = Real.exp h - 1 := by
  have h0 := mul_phiSeries_succ_real 0 h
  rwa [phiSeries_zero_real, Nat.factorial_zero, Nat.cast_one, inv_one] at h0

/-- Closed form $\varphi_1(h) = (e^h - 1) / h$ for $h \ne 0$. -/
theorem phiSeries_one_eq {h : ℝ} (hh : h ≠ 0) :
    NumericalAnalysis.phiSeries 1 h = (Real.exp h - 1) / h :=
  (eq_div_iff hh).mpr (by rw [mul_comm, mul_phiSeries_one_real])

/-- Product identity $h^2 \varphi_2(h) = e^h - h - 1$ valid for all $h \in \mathbb{R}$. -/
theorem sq_mul_phiSeries_two_real (h : ℝ) :
    h ^ 2 * NumericalAnalysis.phiSeries 2 h = Real.exp h - h - 1 := by
  calc h ^ 2 * NumericalAnalysis.phiSeries 2 h
      = h * (h * NumericalAnalysis.phiSeries (1 + 1) h) := by ring
    _ = h * (NumericalAnalysis.phiSeries 1 h - (1 : ℝ)⁻¹) := by
        rw [mul_phiSeries_succ_real 1 h]; simp
    _ = h * NumericalAnalysis.phiSeries 1 h - h := by ring
    _ = Real.exp h - h - 1 := by rw [mul_phiSeries_one_real]; ring

/-- Closed form $\varphi_2(h) = (e^h - h - 1) / h^2$ for $h \ne 0$. -/
theorem phiSeries_two_eq {h : ℝ} (hh : h ≠ 0) :
    NumericalAnalysis.phiSeries 2 h = (Real.exp h - h - 1) / h ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 hh)).mpr (by rw [mul_comm, sq_mul_phiSeries_two_real])

/-- Nonnegativity of $\varphi_{n+1}(h)$ for all $n \in \mathbb{N}$ and $h \in \mathbb{R}$. -/
theorem phiSeries_succ_nonneg (n : ℕ) (h : ℝ) :
    0 ≤ NumericalAnalysis.phiSeries (n + 1) h := by
  rw [phiSeries_succ_integral_real]
  refine integral_nonneg zero_le_one fun u hu ↦ ?_
  exact mul_nonneg (div_nonneg (pow_nonneg hu.1 n) (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- Upper bound $\varphi_{n+1}(h) \le e^{|h|} / (n + 1)!$ for all $n \in \mathbb{N}$ and
$h \in \mathbb{R}$. -/
theorem phiSeries_succ_le_exp_abs_div_factorial (n : ℕ) (h : ℝ) :
    NumericalAnalysis.phiSeries (n + 1) h ≤ Real.exp |h| / ((n + 1).factorial : ℝ) := by
  rw [phiSeries_succ_integral_real]
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (u ^ n / (n.factorial : ℝ)) * Real.exp ((1 - u) * h)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (u ^ n / (n.factorial : ℝ)) * Real.exp |h|) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hle : ∫ u in (0 : ℝ)..1, (u ^ n / (n.factorial : ℝ)) * Real.exp ((1 - u) * h) ≤
      ∫ u in (0 : ℝ)..1, (u ^ n / (n.factorial : ℝ)) * Real.exp |h| := by
    refine integral_mono_on zero_le_one hint1 hint2 fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (div_nonneg (pow_nonneg hu.1 n) (Nat.cast_nonneg _))
    calc (1 - u) * h ≤ |(1 - u) * h| := le_abs_self _
      _ = |1 - u| * |h| := abs_mul _ _
      _ ≤ 1 * |h| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
          rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
      _ = |h| := one_mul _
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [zero_pow (Nat.succ_ne_zero n), sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- Absolute value bound $|\varphi_{n+1}(h)| \le e^{|h|} / (n + 1)!$ on `ℝ`. -/
theorem abs_phiSeries_succ_le_exp_abs_div_factorial (n : ℕ) (h : ℝ) :
    |NumericalAnalysis.phiSeries (n + 1) h| ≤ Real.exp |h| / ((n + 1).factorial : ℝ) := by
  rw [abs_of_nonneg (phiSeries_succ_nonneg n h)]
  exact phiSeries_succ_le_exp_abs_div_factorial n h

/-- Exact analytical formula for the exponentially weighted monomial integral: for any
$\lambda_t, \lambda_s \in \mathbb{R}$ and $n \in \mathbb{N}$ with $h = \lambda_s - \lambda_t$,
$\int_{\lambda_t}^{\lambda_s} e^{-\lambda} \frac{(\lambda - \lambda_t)^n}{n!}\,\mathrm{d}\lambda =
e^{-\lambda_s} h^{n+1} \varphi_{n+1}(h)$. -/
theorem integral_exp_neg_mul_pow_div_factorial (lam_t lam_s : ℝ) (n : ℕ) :
    (∫ l in lam_t..lam_s, Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) =
      Real.exp (-lam_s) * (lam_s - lam_t) ^ (n + 1) *
        NumericalAnalysis.phiSeries (n + 1) (lam_s - lam_t) := by
  set h := lam_s - lam_t
  rcases eq_or_ne h 0 with hh0 | hh
  · have hls : lam_s = lam_t := sub_eq_zero.mp hh0
    simp [hls, h]
  · rw [phiSeries_succ_integral_real]
    have hsub := intervalIntegral.integral_comp_mul_add
      (fun l ↦ Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) hh lam_t
      (a := (0 : ℝ)) (b := (1 : ℝ))
    have h0 : h * 0 + lam_t = lam_t := by ring
    have h1 : h * 1 + lam_t = lam_s := by simp [h]
    rw [h0, h1] at hsub
    have hsub' :
        (∫ l in lam_t..lam_s, Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) =
          h * ∫ u in (0 : ℝ)..1,
            Real.exp (-(h * u + lam_t)) * ((h * u + lam_t - lam_t) ^ n / (n.factorial : ℝ)) := by
      rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    rw [hsub', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun u _ ↦ ?_
    have hexp : -(h * u + lam_t) = -lam_s + (1 - u) * h := by simp [h]; ring
    have hbase : h * u + lam_t - lam_t = h * u := by ring
    rw [hexp, Real.exp_add, hbase, mul_pow]; ring

/-- Half log-SNR specialization of the exponentially weighted monomial integral: when
$\alpha_s > 0$ and $\sigma_s > 0$, with $\lambda_u = \log(\alpha_u / \sigma_u)$ and
$h = \lambda_s - \lambda_t$,
$\int_{\lambda_t}^{\lambda_s} e^{-\lambda} \frac{(\lambda - \lambda_t)^n}{n!}\,\mathrm{d}\lambda =
\frac{\sigma_s}{\alpha_s} h^{n+1} \varphi_{n+1}(h)$. -/
theorem integral_halfLogSNR_exp_neg_mul_pow_div_factorial {α σ : ℝ → ℝ} (t : ℝ) {s : ℝ}
    (hαs : 0 < α s) (hσs : 0 < σ s) (n : ℕ) :
    (∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        Real.exp (-l) * ((l - halfLogSNR α σ t) ^ n / (n.factorial : ℝ))) =
      (σ s / α s) * (halfLogSNR α σ s - halfLogSNR α σ t) ^ (n + 1) *
        NumericalAnalysis.phiSeries (n + 1) (halfLogSNR α σ s - halfLogSNR α σ t) := by
  rw [integral_exp_neg_mul_pow_div_factorial, exp_neg_halfLogSNR hαs hσs]

/-- Zeroth-order ($n = 0$) half log-SNR exponential integral:
$\int_{\lambda_t}^{\lambda_s} e^{-\lambda}\,\mathrm{d}\lambda =
\frac{\sigma_s}{\alpha_s}(e^{\lambda_s - \lambda_t} - 1)$. -/
theorem integral_halfLogSNR_exp_neg_zero {α σ : ℝ → ℝ} (t : ℝ) {s : ℝ}
    (hαs : 0 < α s) (hσs : 0 < σ s) :
    (∫ l in halfLogSNR α σ t..halfLogSNR α σ s, Real.exp (-l)) =
      (σ s / α s) * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1) := by
  have h := integral_halfLogSNR_exp_neg_mul_pow_div_factorial t hαs hσs 0
  simpa [mul_assoc, mul_phiSeries_one_real] using h

/-- First-order ($n = 1$) half log-SNR exponential integral:
$\int_{\lambda_t}^{\lambda_s} e^{-\lambda}(\lambda - \lambda_t)\,\mathrm{d}\lambda =
\frac{\sigma_s}{\alpha_s}(e^{\lambda_s - \lambda_t} - (\lambda_s - \lambda_t) - 1)$. -/
theorem integral_halfLogSNR_exp_neg_sub {α σ : ℝ → ℝ} (t : ℝ) {s : ℝ}
    (hαs : 0 < α s) (hσs : 0 < σ s) :
    (∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        Real.exp (-l) * (l - halfLogSNR α σ t)) =
      (σ s / α s) *
        (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) -
          (halfLogSNR α σ s - halfLogSNR α σ t) - 1) := by
  have h := integral_halfLogSNR_exp_neg_mul_pow_div_factorial t hαs hσs 1
  simpa [mul_assoc, sq_mul_phiSeries_two_real] using h

/-! ### 2. Scaled Vector-Jacobian Products and `(k - 1)`-th Order Log-SNR Taylor Expansion -/

section ScaledVJP

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scaled state vector-Jacobian product
$\boldsymbol{V}(\boldsymbol{x}; t) = \alpha_t^2 (\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_x)$. -/
noncomputable def scaledVJPX (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) : X →L[ℝ] ℝ :=
  (α_t ^ 2) • a_x.comp Jx

/-- Definitional unfolding of `scaledVJPX`. -/
theorem scaledVJPX_def (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) :
    scaledVJPX α_t a_x Jx = (α_t ^ 2) • a_x.comp Jx := by rfl

/-- Pointwise evaluation of `scaledVJPX`. -/
@[simp, grind =]
theorem scaledVJPX_apply (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) (v : X) :
    scaledVJPX α_t a_x Jx v = α_t ^ 2 * a_x (Jx v) := by simp [scaledVJPX]

/-- Scaled conditioning vector-Jacobian product
$\boldsymbol{V}(\boldsymbol{z}; t) = \alpha_t (\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_z)$. -/
noncomputable def scaledVJPZ [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) : Z →L[ℝ] ℝ :=
  α_t • a_x.comp Jz

/-- Definitional unfolding of `scaledVJPZ`. -/
theorem scaledVJPZ_def [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) :
    scaledVJPZ α_t a_x Jz = α_t • a_x.comp Jz := by rfl

/-- Pointwise evaluation of `scaledVJPZ`. -/
@[simp, grind =]
theorem scaledVJPZ_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) (v : Z) :
    scaledVJPZ α_t a_x Jz v = α_t * a_x (Jz v) := by simp [scaledVJPZ]

/-- Scaled parameter vector-Jacobian product
$\boldsymbol{V}(\theta; t) = \alpha_t (\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_\theta)$. -/
noncomputable def scaledVJPTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) : Θ →L[ℝ] ℝ :=
  α_t • a_x.comp Jθ

/-- Definitional unfolding of `scaledVJPTheta`. -/
theorem scaledVJPTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) :
    scaledVJPTheta α_t a_x Jθ = α_t • a_x.comp Jθ := by rfl

/-- Pointwise evaluation of `scaledVJPTheta`. -/
@[simp, grind =]
theorem scaledVJPTheta_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α_t : ℝ) (a_x : X →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) (v : Θ) :
    scaledVJPTheta α_t a_x Jθ v = α_t * a_x (Jθ v) := by simp [scaledVJPTheta]

/-- Scaled state vector-Jacobian product of a noise prediction network
$\boldsymbol{\epsilon}_\theta(\boldsymbol{x}, \boldsymbol{z}, t)$ evaluated via `fderiv ℝ` with
respect to $\boldsymbol{x}$. -/
noncomputable def modelScaledVJPX (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) : X →L[ℝ] ℝ :=
  scaledVJPX (α t) a_x (fderiv ℝ (fun x' ↦ ε θ x' z t) x)

/-- Definitional unfolding of `modelScaledVJPX`. -/
theorem modelScaledVJPX_def (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) :
    modelScaledVJPX α ε θ x z a_x t =
      scaledVJPX (α t) a_x (fderiv ℝ (fun x' ↦ ε θ x' z t) x) := by rfl

/-- Pointwise evaluation of `modelScaledVJPX`. -/
@[simp, grind =]
theorem modelScaledVJPX_apply (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) (v : X) :
    modelScaledVJPX α ε θ x z a_x t v =
      α t ^ 2 * a_x (fderiv ℝ (fun x' ↦ ε θ x' z t) x v) := by simp [modelScaledVJPX]

/-- Scaled conditioning vector-Jacobian product of a noise prediction network
$\boldsymbol{\epsilon}_\theta(\boldsymbol{x}, \boldsymbol{z}, t)$ evaluated via `fderiv ℝ` with
respect to $\boldsymbol{z}$. -/
noncomputable def modelScaledVJPZ [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) : Z →L[ℝ] ℝ :=
  scaledVJPZ (α t) a_x (fderiv ℝ (fun z' ↦ ε θ x z' t) z)

/-- Definitional unfolding of `modelScaledVJPZ`. -/
theorem modelScaledVJPZ_def [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) :
    modelScaledVJPZ α ε θ x z a_x t =
      scaledVJPZ (α t) a_x (fderiv ℝ (fun z' ↦ ε θ x z' t) z) := by rfl

/-- Pointwise evaluation of `modelScaledVJPZ`. -/
@[simp, grind =]
theorem modelScaledVJPZ_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) (v : Z) :
    modelScaledVJPZ α ε θ x z a_x t v =
      α t * a_x (fderiv ℝ (fun z' ↦ ε θ x z' t) z v) := by simp [modelScaledVJPZ]

/-- Scaled parameter vector-Jacobian product of a noise prediction network
$\boldsymbol{\epsilon}_\theta(\boldsymbol{x}, \boldsymbol{z}, t)$ evaluated via `fderiv ℝ` with
respect to $\theta$. -/
noncomputable def modelScaledVJPTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) : Θ →L[ℝ] ℝ :=
  scaledVJPTheta (α t) a_x (fderiv ℝ (fun θ' ↦ ε θ' x z t) θ)

/-- Definitional unfolding of `modelScaledVJPTheta`. -/
theorem modelScaledVJPTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) :
    modelScaledVJPTheta α ε θ x z a_x t =
      scaledVJPTheta (α t) a_x (fderiv ℝ (fun θ' ↦ ε θ' x z t) θ) := by rfl

/-- Pointwise evaluation of `modelScaledVJPTheta`. -/
@[simp, grind =]
theorem modelScaledVJPTheta_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) (v : Θ) :
    modelScaledVJPTheta α ε θ x z a_x t v =
      α t * a_x (fderiv ℝ (fun θ' ↦ ε θ' x z t) θ v) := by simp [modelScaledVJPTheta]

end ScaledVJP

section TaylorExpansion

private theorem hasDerivAt_sub_pow_div_factorial (a : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - a) ^ (m + 1) / ((m + 1).factorial : ℝ))
      ((x - a) ^ m / (m.factorial : ℝ)) x := by
  refine (((hasDerivAt_id x).sub_const a).pow (m + 1) |>.div_const
      ((m + 1).factorial : ℝ)).congr_deriv ?_
  dsimp only [id]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem integral_abs_sub_pow_eq (a l : ℝ) (k : ℕ) :
    ∫ x in Ioc (min a l) (max a l), |x - a| ^ k = |l - a| ^ (k + 1) / (k + 1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le (min_le_max (a := a) (b := l))]
  rcases le_total a l with hal | hla
  · rw [min_eq_left hal, max_eq_right hal]
    have hcongr : EqOn (fun x : ℝ ↦ |x - a| ^ k) (fun x : ℝ ↦ (x - a) ^ k) (uIcc a l) := by
      intro x hx; dsimp only; rw [uIcc_of_le hal] at hx; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [integral_congr hcongr, integral_comp_sub_right (fun y : ℝ ↦ y ^ k) a, sub_self,
      integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, abs_of_nonneg (sub_nonneg.mpr hal)]
  · rw [min_eq_right hla, max_eq_left hla]
    have hcongr : EqOn (fun x : ℝ ↦ |x - a| ^ k) (fun x : ℝ ↦ (a - x) ^ k) (uIcc l a) := by
      intro x hx; dsimp only; rw [uIcc_of_le hla] at hx
      rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    rw [integral_congr hcongr, integral_comp_sub_left (fun y : ℝ ↦ y ^ k) a, sub_self,
      integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, ← abs_neg, neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hla)]

private theorem norm_intervalIntegral_le_Ioc {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : Continuous g) (hbound : ∀ x ∈ uIcc a b, ‖f x‖ ≤ g x) :
    ‖∫ x in a..b, f x‖ ≤ ∫ x in Ioc (min a b) (max a b), g x := by
  have hmaj : IntegrableOn g (Ioc (min a b) (max a b)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (min_le_max (a := a) (b := b))]
    exact hg_cont.intervalIntegrable _ _
  have hae : ∀ᵐ x ∂volume.restrict (Ioc (min a b) (max a b)), ‖f x‖ ≤ g x :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun x hx ↦ hbound x ⟨hx.1.le, hx.2⟩)
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    simpa [min_eq_left hab, max_eq_right hab] using norm_integral_le_of_norm_le hmaj hae
  · rw [intervalIntegral.integral_symm b a, norm_neg, intervalIntegral.integral_of_le hba]
    simpa [min_eq_right hba, max_eq_left hba] using norm_integral_le_of_norm_le hmaj hae

/-- Sharp Banach-space Taylor remainder bound on an unordered interval `uIcc a b` in terms of
`iteratedDeriv`: if $V : \mathbb{R} \to F$ has differentiable iterated derivatives of orders $< k$,
continuous $k$-th derivative on `uIcc a b`, and $\|V^{(k)}(u)\| \le M$ on `uIcc a b`, then
$\left\|V(l) - \sum_{n=0}^{k-1} \frac{(l - a)^n}{n!} V^{(n)}(a)\right\| \le \frac{M}{k!} |l - a|^k$
for all $l \in \mathrm{uIcc}(a, b)$. -/
theorem norm_sub_sum_range_iteratedDeriv_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : ℝ → F} {a b M : ℝ} (k : ℕ)
    (hd : ∀ m < k, ∀ u ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv m V) u)
    (hc : ContinuousOn (iteratedDeriv k V) (uIcc a b))
    (hM : ∀ u ∈ uIcc a b, ‖iteratedDeriv k V u‖ ≤ M)
    {l : ℝ} (hl : l ∈ uIcc a b) :
    ‖V l - ∑ n ∈ Finset.range k, ((l - a) ^ n / (n.factorial : ℝ)) • iteratedDeriv n V a‖ ≤
      M * |l - a| ^ k / (k.factorial : ℝ) := by
  induction k generalizing V l with
  | zero => simpa using hM l hl
  | succ k ih =>
    have hsub_uIcc : uIcc a l ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc hl
    let R : ℝ → F := fun x ↦
      V x - ∑ n ∈ Finset.range (k + 1), ((x - a) ^ n / (n.factorial : ℝ)) • iteratedDeriv n V a
    let R' : ℝ → F := fun x ↦
      deriv V x -
        ∑ m ∈ Finset.range k, ((x - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m (deriv V) a
    have hR_zero : R a = 0 := by
      simp [R, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _)]
    have hR_deriv : ∀ x ∈ uIcc a l, HasDerivAt R (R' x) x := by
      intro x hx
      have hVx : HasDerivAt V (deriv V x) x :=
        (hd 0 (Nat.zero_lt_succ k) x (hsub_uIcc hx)).hasDerivAt
      have hfun : (fun y ↦ ∑ n ∈ Finset.range (k + 1),
            ((y - a) ^ n / (n.factorial : ℝ)) • iteratedDeriv n V a) =
          (fun _ ↦ V a) + fun y ↦ ∑ m ∈ Finset.range k,
            ((y - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) • iteratedDeriv m (deriv V) a := by
        ext y; rw [Finset.sum_range_succ']
        simp [Pi.add_apply, add_comm (V a), iteratedDeriv_succ']
      have hsum : HasDerivAt (fun y ↦ ∑ m ∈ Finset.range k,
            ((y - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) • iteratedDeriv m (deriv V) a)
          (∑ m ∈ Finset.range k,
            ((x - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m (deriv V) a) x := by
        simpa using HasDerivAt.fun_sum fun m _ ↦
          (hasDerivAt_sub_pow_div_factorial a m x).smul_const (iteratedDeriv m (deriv V) a)
      have hpoly : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (k + 1),
            ((y - a) ^ n / (n.factorial : ℝ)) • iteratedDeriv n V a)
          (∑ m ∈ Finset.range k,
            ((x - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m (deriv V) a) x := by
        rw [hfun, ← zero_add (∑ m ∈ Finset.range k, _)]
        exact (hasDerivAt_const x (V a)).add hsum
      exact hVx.sub hpoly
    have hderiv_cont : ContinuousOn (deriv V) (uIcc a b) := by
      rcases k with _ | k'
      · simpa [iteratedDeriv_one] using hc
      · intro u hu
        have hdu := hd 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k')) u hu
        rw [iteratedDeriv_one] at hdu; exact hdu.continuousAt.continuousWithinAt
    have hR'_cont : ContinuousOn R' (uIcc a l) :=
      (hderiv_cont.mono hsub_uIcc).sub (continuousOn_finsetSum _ fun m _ ↦
        (((continuousOn_id.sub continuousOn_const).pow m).div_const _).smul continuousOn_const)
    have hftc := integral_eq_sub_of_hasDerivAt hR_deriv hR'_cont.intervalIntegrable
    rw [hR_zero, sub_zero] at hftc
    have hd_succ : ∀ m < k, ∀ u ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv m (deriv V)) u := by
      intro m hm u hu; rw [← iteratedDeriv_succ']; exact hd (m + 1) (Nat.succ_lt_succ hm) u hu
    have hc_succ : ContinuousOn (iteratedDeriv k (deriv V)) (uIcc a b) := by
      rwa [← iteratedDeriv_succ']
    have hM_succ : ∀ u ∈ uIcc a b, ‖iteratedDeriv k (deriv V) u‖ ≤ M := by
      intro u hu; rw [← iteratedDeriv_succ']; exact hM u hu
    have hnorm_int := norm_intervalIntegral_le_Ioc (f := R')
      (g := fun x ↦ (M / (k.factorial : ℝ)) * |x - a| ^ k) (by fun_prop) fun x hx ↦ by
        simpa [R', div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
          ih hd_succ hc_succ hM_succ (hsub_uIcc hx)
    change ‖R l‖ ≤ _
    rw [← hftc]
    refine hnorm_int.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_abs_sub_pow_eq]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp

/-- Exponentially weighted $(k - 1)$-th order Taylor decomposition of
$\int_{\lambda_t}^{\lambda_s} e^{-\lambda} V(\lambda)\,\mathrm{d}\lambda$ in a complete real normed
space, with explicit $\mathcal{O}(|h|^{k+1})$ remainder norm bound. -/
theorem integral_exp_neg_smul_taylor_expansion {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : ℝ → F} {lam_t lam_s M_k : ℝ} (k : ℕ)
    (hd : ∀ m < k, ∀ l ∈ uIcc lam_t lam_s, DifferentiableAt ℝ (iteratedDeriv m V) l)
    (hc : ContinuousOn (iteratedDeriv k V) (uIcc lam_t lam_s))
    (hM : ∀ l ∈ uIcc lam_t lam_s, ‖iteratedDeriv k V l‖ ≤ M_k) :
    let h := lam_s - lam_t
    ∃ R : F,
      (∫ l in lam_t..lam_s, Real.exp (-l) • V l) =
        (∑ n ∈ Finset.range k,
          (Real.exp (-lam_s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V lam_t) + R ∧
      ‖R‖ ≤ (Real.exp (-lam_s) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) *
        |h| ^ (k + 1) := by
  intro h
  have hV_cont : ContinuousOn V (uIcc lam_t lam_s) := by
    rcases k with _ | k'
    · simpa using hc
    · intro l hl; simpa using (hd 0 (Nat.zero_lt_succ k') l hl).continuousAt.continuousWithinAt
  let P : ℝ → F := fun l ↦
    ∑ n ∈ Finset.range k, ((l - lam_t) ^ n / (n.factorial : ℝ)) • iteratedDeriv n V lam_t
  let rem : ℝ → F := fun l ↦ Real.exp (-l) • (V l - P l)
  refine ⟨∫ l in lam_t..lam_s, rem l, ?_, ?_⟩
  · have hP_cont : ContinuousOn P (uIcc lam_t lam_s) :=
      continuousOn_finsetSum _ fun n _ ↦
        (((continuousOn_id.sub continuousOn_const).pow n).div_const _).smul continuousOn_const
    have hintV : IntervalIntegrable (fun l ↦ Real.exp (-l) • V l) volume lam_t lam_s :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.smul hV_cont).intervalIntegrable
    have hintP : IntervalIntegrable (fun l ↦ Real.exp (-l) • P l) volume lam_t lam_s :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.smul hP_cont).intervalIntegrable
    have hsplit : (∫ l in lam_t..lam_s, Real.exp (-l) • V l) =
        (∫ l in lam_t..lam_s, Real.exp (-l) • P l) + ∫ l in lam_t..lam_s, rem l := by
      rw [← intervalIntegral.integral_add hintP (by simpa [rem, smul_sub] using hintV.sub hintP)]
      exact integral_congr fun l _ ↦ by simp [rem, smul_sub]
    rw [hsplit]; congr 1
    have hsum_fn : (fun l ↦ Real.exp (-l) • P l) = fun l ↦ ∑ n ∈ Finset.range k,
        (Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) • iteratedDeriv n V lam_t := by
      ext l; simp [P, Finset.smul_sum, smul_smul]
    have hint_sum : ∀ S : Finset ℕ,
        (∫ l in lam_t..lam_s, ∑ n ∈ S,
          (Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) • iteratedDeriv n V lam_t) =
        ∑ n ∈ S, ∫ l in lam_t..lam_s,
          (Real.exp (-l) * ((l - lam_t) ^ n / (n.factorial : ℝ))) • iteratedDeriv n V lam_t := by
      have hterm_cont : ∀ m : ℕ, ContinuousOn
          (fun l ↦ (Real.exp (-l) * ((l - lam_t) ^ m / (m.factorial : ℝ))) •
            iteratedDeriv m V lam_t) (uIcc lam_t lam_s) := fun m ↦
        (((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (((continuousOn_id.sub continuousOn_const).pow m).div_const _)).smul continuousOn_const)
      intro S; refine Finset.induction_on S (by simp) fun m S hm ihS ↦ ?_
      have hi1 : IntervalIntegrable _ volume lam_t lam_s := (hterm_cont m).intervalIntegrable
      have hi2 : IntervalIntegrable _ volume lam_t lam_s :=
        (continuousOn_finsetSum S fun n _ ↦ hterm_cont n).intervalIntegrable
      simp_rw [Finset.sum_insert hm]
      rw [intervalIntegral.integral_add hi1 hi2, ihS]
    rw [hsum_fn, hint_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, integral_exp_neg_mul_pow_div_factorial]
  · have hexp_le : ∀ l ∈ uIcc lam_t lam_s, Real.exp (-l) ≤ Real.exp (-lam_s) * Real.exp |h| := by
      intro l hl; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmin : min lam_t lam_s ≤ l := hl.1
      rcases le_total lam_t lam_s with hle | hge
      · rw [min_eq_left hle] at hmin; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [min_eq_right hge] at hmin; linarith [abs_nonneg h]
    have hnorm_int := norm_intervalIntegral_le_Ioc (f := rem)
      (g := fun l ↦ (Real.exp (-lam_s) * Real.exp |h| * M_k / (k.factorial : ℝ)) * |l - lam_t| ^ k)
      (by fun_prop) fun l hl ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have htaylor := norm_sub_sum_range_iteratedDeriv_le k hd hc hM hl
        calc Real.exp (-l) * ‖V l - P l‖
            ≤ (Real.exp (-lam_s) * Real.exp |h|) * (M_k * |l - lam_t| ^ k / (k.factorial : ℝ)) :=
              mul_le_mul (hexp_le l hl) htaylor (norm_nonneg _) (by positivity)
          _ = (Real.exp (-lam_s) * Real.exp |h| * M_k / (k.factorial : ℝ)) * |l - lam_t| ^ k := by
              ring
    refine hnorm_int.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_abs_sub_pow_eq]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have habs_h : |lam_s - lam_t| = |h| := rfl
    rw [habs_h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- $(k - 1)$-th order Taylor expansion of the exact state adjoint solution
$\boldsymbol{a}_{\boldsymbol{x}}(s)$ in the half log-SNR domain with explicit
$\mathcal{O}(|h|^{k+1})$ remainder norm bound. -/
theorem adjoint_x_exact_logSNR_taylor {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {V_x : ℝ → X →L[ℝ] ℝ} {t s M_k : ℝ} (k : ℕ)
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u) (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hJx_cont : ContinuousOn Jx (uIcc t s))
    (ha_x : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jx u)) u)
    (hV_eq : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      V_x l = scaledVJPX (α (t_lam l)) (a_x (t_lam l)) (Jx (t_lam l)))
    (hV_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      DifferentiableAt ℝ (iteratedDeriv m V_x) l)
    (hV_cont : ContinuousOn (iteratedDeriv k V_x) (uIcc (halfLogSNR α σ t) (halfLogSNR α σ s)))
    (hV_bound : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      ‖iteratedDeriv k V_x l‖ ≤ M_k) :
    let h := halfLogSNR α σ s - halfLogSNR α σ t
    ∃ R_x : X →L[ℝ] ℝ,
      a_x s = (α t / α s) • a_x t +
        (1 / α s) • (∑ n ∈ Finset.range k,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_x (halfLogSNR α σ t)) + R_x ∧
      ‖R_x‖ ≤ ((σ s / α s ^ 2) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) *
        |h| ^ (k + 1) := by
  intro h
  have hexact := adjoint_x_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont hJx_cont ha_x
  have hαs : 0 < α s := hα_pos s right_mem_uIcc
  have hσs : 0 < σ s := hσ_pos s right_mem_uIcc
  have hint_eq :
      (∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x (t_lam l)).comp (Jx (t_lam l))) =
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s, Real.exp (-l) • V_x l :=
    integral_congr fun l hl ↦ by
      rw [hV_eq l hl, scaledVJPX_def, smul_smul, mul_comm (Real.exp (-l))]
  obtain ⟨R, hR_eq, hR_norm⟩ :=
    integral_exp_neg_smul_taylor_expansion k hV_diff hV_cont hV_bound
  refine ⟨(1 / α s) • R, ?_, ?_⟩
  · rw [hexact, hint_eq, hR_eq, exp_neg_halfLogSNR hαs hσs, smul_add, add_assoc]
  · rw [exp_neg_halfLogSNR hαs hσs] at hR_norm
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hαs.le)]
    calc (1 / α s) * ‖R‖
        ≤ (1 / α s) *
            (((σ s / α s) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) * |h| ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hR_norm (one_div_nonneg.mpr hαs.le)
      _ = ((σ s / α s ^ 2) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) * |h| ^ (k + 1) := by
          field_simp

/-- $(k - 1)$-th order Taylor expansion of the exact conditioning adjoint solution
$\boldsymbol{a}_{\boldsymbol{z}}(s)$ in the half log-SNR domain with explicit
$\mathcal{O}(|h|^{k+1})$ remainder norm bound. -/
theorem adjoint_z_exact_logSNR_taylor [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α σ t_lam : ℝ → ℝ} {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {Jz : ℝ → Z →L[ℝ] X}
    {V_z : ℝ → Z →L[ℝ] ℝ} {t s M_k : ℝ} (k : ℕ)
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u) (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (ha_x_cont : ContinuousOn a_x (uIcc t s)) (hJz_cont : ContinuousOn Jz (uIcc t s))
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jz u))) u)
    (hV_eq : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      V_z l = scaledVJPZ (α (t_lam l)) (a_x (t_lam l)) (Jz (t_lam l)))
    (hV_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      DifferentiableAt ℝ (iteratedDeriv m V_z) l)
    (hV_cont : ContinuousOn (iteratedDeriv k V_z) (uIcc (halfLogSNR α σ t) (halfLogSNR α σ s)))
    (hV_bound : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      ‖iteratedDeriv k V_z l‖ ≤ M_k) :
    let h := halfLogSNR α σ s - halfLogSNR α σ t
    ∃ R_z : Z →L[ℝ] ℝ,
      a_z s = a_z t +
        (∑ n ∈ Finset.range k,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_z (halfLogSNR α σ t)) + R_z ∧
      ‖R_z‖ ≤ ((σ s / α s) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) *
        |h| ^ (k + 1) := by
  intro h
  have hexact := adjoint_z_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont ha_x_cont
    hJz_cont ha_z
  have hαs : 0 < α s := hα_pos s right_mem_uIcc
  have hσs : 0 < σ s := hσ_pos s right_mem_uIcc
  have hint_eq :
      (∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jz (t_lam l))) =
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s, Real.exp (-l) • V_z l :=
    integral_congr fun l hl ↦ by
      rw [hV_eq l hl, scaledVJPZ_def, smul_smul, mul_comm (Real.exp (-l))]
  obtain ⟨R, hR_eq, hR_norm⟩ :=
    integral_exp_neg_smul_taylor_expansion k hV_diff hV_cont hV_bound
  refine ⟨R, ?_, ?_⟩
  · rw [hexact, hint_eq, hR_eq, exp_neg_halfLogSNR hαs hσs, add_assoc]
  · rwa [exp_neg_halfLogSNR hαs hσs] at hR_norm

/-- $(k - 1)$-th order Taylor expansion of the exact parameter adjoint solution
$\boldsymbol{a}_\theta(s)$ in the half log-SNR domain with explicit $\mathcal{O}(|h|^{k+1})$
remainder norm bound. -/
theorem adjoint_theta_exact_logSNR_taylor [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ t_lam : ℝ → ℝ} {a_x : ℝ → X →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {Jθ : ℝ → Θ →L[ℝ] X}
    {V_θ : ℝ → Θ →L[ℝ] ℝ} {t s M_k : ℝ} (k : ℕ)
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u) (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (ha_x_cont : ContinuousOn a_x (uIcc t s)) (hJθ_cont : ContinuousOn Jθ (uIcc t s))
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jθ u))) u)
    (hV_eq : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      V_θ l = scaledVJPTheta (α (t_lam l)) (a_x (t_lam l)) (Jθ (t_lam l)))
    (hV_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      DifferentiableAt ℝ (iteratedDeriv m V_θ) l)
    (hV_cont : ContinuousOn (iteratedDeriv k V_θ) (uIcc (halfLogSNR α σ t) (halfLogSNR α σ s)))
    (hV_bound : ∀ l ∈ uIcc (halfLogSNR α σ t) (halfLogSNR α σ s),
      ‖iteratedDeriv k V_θ l‖ ≤ M_k) :
    let h := halfLogSNR α σ s - halfLogSNR α σ t
    ∃ R_θ : Θ →L[ℝ] ℝ,
      a_θ s = a_θ t +
        (∑ n ∈ Finset.range k,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_θ (halfLogSNR α σ t)) + R_θ ∧
      ‖R_θ‖ ≤ ((σ s / α s) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) *
        |h| ^ (k + 1) :=
  adjoint_z_exact_logSNR_taylor k hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont ha_x_cont hJθ_cont
    ha_θ hV_eq hV_diff hV_cont hV_bound

end TaylorExpansion

/-! ### 3. AdjointDEIS-1, AdjointDEIS-2, AdjointDEIS-2M, and Multi-Step Buffer Execution -/

section Solvers

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single-step AdjointDEIS-1 update for the state adjoint covector
$\boldsymbol{a}_{\boldsymbol{x}}$ from time $t$ to time $s$:
$\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(s) = \frac{\alpha_t}{\alpha_s}
\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t) + \sigma_s (e^h - 1)\frac{\alpha_t^2}{\alpha_s^2}
(\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t) \circ_L J_x)$. -/
noncomputable def adjointDEIS1StepX (α σ : ℝ → ℝ) (t s : ℝ)
    (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) : X →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  (α t / α s) • a_x + (σ s * (Real.exp h - 1) * (α t ^ 2 / α s ^ 2)) • a_x.comp Jx

/-- Definitional unfolding of `adjointDEIS1StepX`. -/
theorem adjointDEIS1StepX_def (α σ : ℝ → ℝ) (t s : ℝ)
    (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) :
    adjointDEIS1StepX α σ t s a_x Jx =
      (α t / α s) • a_x +
        (σ s * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1) *
          (α t ^ 2 / α s ^ 2)) • a_x.comp Jx := by rfl

/-- Expression of `adjointDEIS1StepX` in terms of `scaledVJPX`. -/
theorem adjointDEIS1StepX_eq_scaledVJP (α σ : ℝ → ℝ) (t s : ℝ)
    (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) :
    adjointDEIS1StepX α σ t s a_x Jx =
      (α t / α s) • a_x +
        ((σ s / α s ^ 2) * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1)) •
          scaledVJPX (α t) a_x Jx := by
  ext v; simp [adjointDEIS1StepX, scaledVJPX]; ring

/-- Single-step AdjointDEIS-1 update for the conditioning adjoint covector
$\boldsymbol{a}_{\boldsymbol{z}}$ from time $t$ to time $s$. -/
noncomputable def adjointDEIS1StepZ [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) : Z →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  a_z + (σ s * (Real.exp h - 1) * (α t / α s)) • a_x.comp Jz

/-- Definitional unfolding of `adjointDEIS1StepZ`. -/
theorem adjointDEIS1StepZ_def [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) :
    adjointDEIS1StepZ α σ t s a_x a_z Jz =
      a_z + (σ s * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1) *
        (α t / α s)) • a_x.comp Jz := by rfl

/-- Expression of `adjointDEIS1StepZ` in terms of `scaledVJPZ`. -/
theorem adjointDEIS1StepZ_eq_scaledVJP [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) :
    adjointDEIS1StepZ α σ t s a_x a_z Jz =
      a_z + ((σ s / α s) * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1)) •
        scaledVJPZ (α t) a_x Jz := by
  ext v; simp [adjointDEIS1StepZ, scaledVJPZ]; ring

/-- Single-step AdjointDEIS-1 update for the parameter adjoint covector $\boldsymbol{a}_\theta$ from
time $t$ to time $s$. -/
noncomputable def adjointDEIS1StepTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_θ : Θ →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) : Θ →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  a_θ + (σ s * (Real.exp h - 1) * (α t / α s)) • a_x.comp Jθ

/-- Definitional unfolding of `adjointDEIS1StepTheta`. -/
theorem adjointDEIS1StepTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_θ : Θ →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) :
    adjointDEIS1StepTheta α σ t s a_x a_θ Jθ =
      a_θ + (σ s * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1) *
        (α t / α s)) • a_x.comp Jθ := by rfl

/-- Expression of `adjointDEIS1StepTheta` in terms of `scaledVJPTheta`. -/
theorem adjointDEIS1StepTheta_eq_scaledVJP [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α σ : ℝ → ℝ) (t s : ℝ) (a_x : X →L[ℝ] ℝ) (a_θ : Θ →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) :
    adjointDEIS1StepTheta α σ t s a_x a_θ Jθ =
      a_θ + ((σ s / α s) * (Real.exp (halfLogSNR α σ s - halfLogSNR α σ t) - 1)) •
        scaledVJPTheta (α t) a_x Jθ := by
  ext v; simp [adjointDEIS1StepTheta, scaledVJPTheta]; ring

section AugmentedSolvers

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Combined single-step AdjointDEIS-1 update for the augmented adjoint triple
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$. -/
noncomputable def adjointDEIS1Step (α σ : ℝ → ℝ) (t s : ℝ)
    (a : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) (Jθ : Θ →L[ℝ] X) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  (adjointDEIS1StepX α σ t s a.1 Jx,
   adjointDEIS1StepZ α σ t s a.1 a.2.1 Jz,
   adjointDEIS1StepTheta α σ t s a.1 a.2.2 Jθ)

/-- Definitional unfolding of `adjointDEIS1Step`. -/
theorem adjointDEIS1Step_def (α σ : ℝ → ℝ) (t s : ℝ)
    (a : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) (Jθ : Θ →L[ℝ] X) :
    adjointDEIS1Step α σ t s a Jx Jz Jθ =
      (adjointDEIS1StepX α σ t s a.1 Jx,
       adjointDEIS1StepZ α σ t s a.1 a.2.1 Jz,
       adjointDEIS1StepTheta α σ t s a.1 a.2.2 Jθ) := by rfl

/-- Equivalence between `adjointDEIS1Step` and the $k = 1$ truncated log-SNR Taylor expansion. -/
theorem adjointDEIS1Step_eq_taylor_one (α σ : ℝ → ℝ) (t s : ℝ)
    (a : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) (Jθ : Θ →L[ℝ] X)
    {V_x : ℝ → X →L[ℝ] ℝ} {V_z : ℝ → Z →L[ℝ] ℝ} {V_θ : ℝ → Θ →L[ℝ] ℝ}
    (hVx : V_x (halfLogSNR α σ t) = scaledVJPX (α t) a.1 Jx)
    (hVz : V_z (halfLogSNR α σ t) = scaledVJPZ (α t) a.1 Jz)
    (hVθ : V_θ (halfLogSNR α σ t) = scaledVJPTheta (α t) a.1 Jθ) :
    let h := halfLogSNR α σ s - halfLogSNR α σ t
    adjointDEIS1Step α σ t s a Jx Jz Jθ =
      ((α t / α s) • a.1 + (1 / α s) • ∑ n ∈ Finset.range 1,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_x (halfLogSNR α σ t),
       a.2.1 + ∑ n ∈ Finset.range 1,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_z (halfLogSNR α σ t),
       a.2.2 + ∑ n ∈ Finset.range 1,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_θ (halfLogSNR α σ t)) := by
  intro h
  simp only [adjointDEIS1Step_def, adjointDEIS1StepX_eq_scaledVJP,
    adjointDEIS1StepZ_eq_scaledVJP, adjointDEIS1StepTheta_eq_scaledVJP,
    Finset.sum_range_one, zero_add, pow_one, iteratedDeriv_zero, hVx, hVz, hVθ,
    mul_assoc, mul_phiSeries_one_real]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  ext v; dsimp only [h]; simp only [add_apply, smul_apply, smul_eq_mul, sq]; ring

/-- Multi-step execution of AdjointDEIS-1 over a discrete time grid `t : Fin (M + 1) → ℝ` given a
noise prediction network $\boldsymbol{\epsilon}_\theta$, forward state sequence `x`, and initial
state covector `a_x0` (with initial conditioning and parameter covectors set to zero). -/
noncomputable def adjointDEIS1Run {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  Fin.induction (motive := fun _ ↦ (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) (a_x0, 0, 0)
    (fun i a_curr ↦
      let ti := t i.castSucc
      let xi := x i.castSucc
      adjointDEIS1Step α σ ti (t i.succ) a_curr
        (fderiv ℝ (fun x' ↦ ε θ x' z ti) xi)
        (fderiv ℝ (fun z' ↦ ε θ xi z' ti) z)
        (fderiv ℝ (fun θ' ↦ ε θ' xi z ti) θ))

/-- Initial value of `adjointDEIS1Run` at step `0`. -/
@[simp, grind =]
theorem adjointDEIS1Run_zero {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    adjointDEIS1Run α σ ε θ z t x a_x0 0 = (a_x0, 0, 0) := by simp [adjointDEIS1Run]

/-- One-step recurrence of `adjointDEIS1Run` from `i.castSucc` to `i.succ`. -/
@[simp, grind =]
theorem adjointDEIS1Run_succ {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) (i : Fin M) :
    adjointDEIS1Run α σ ε θ z t x a_x0 i.succ =
      adjointDEIS1Step α σ (t i.castSucc) (t i.succ)
        (adjointDEIS1Run α σ ε θ z t x a_x0 i.castSucc)
        (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x i.castSucc))
        (fderiv ℝ (fun z' ↦ ε θ (x i.castSucc) z' (t i.castSucc)) z)
        (fderiv ℝ (fun θ' ↦ ε θ' (x i.castSucc) z (t i.castSucc)) θ) := by simp [adjointDEIS1Run]

end AugmentedSolvers

/-- Backward secant limit identity in the half log-SNR domain: for any normed space $F$,
$\lim_{\lambda_r \to \lambda_t} \frac{V(\lambda_t) - V(\lambda_r)}{\lambda_t - \lambda_r} =
V'(\lambda_t)$, and equivalently with $\rho(\lambda_r) = (\lambda_t - \lambda_r) / h$ for $h \ne 0$,
$\lim_{\lambda_r \to \lambda_t} (\rho(\lambda_r) h)^{-1} (V(\lambda_t) - V(\lambda_r)) =
V'(\lambda_t)$. -/
theorem tendsto_secant_logSNR_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℝ → F} {lam_t : ℝ} (hV : DifferentiableAt ℝ V lam_t) :
    Tendsto (fun lam_r ↦ (lam_t - lam_r)⁻¹ • (V lam_t - V lam_r))
        (𝓝[≠] lam_t) (𝓝 (deriv V lam_t)) ∧
      ∀ {h : ℝ}, h ≠ 0 →
        Tendsto (fun lam_r ↦ (((lam_t - lam_r) / h) * h)⁻¹ • (V lam_t - V lam_r))
          (𝓝[≠] lam_t) (𝓝 (deriv V lam_t)) := by
  have h1 : Tendsto (fun lam_r ↦ (lam_t - lam_r)⁻¹ • (V lam_t - V lam_r))
      (𝓝[≠] lam_t) (𝓝 (deriv V lam_t)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hV.hasDerivAt).congr fun lam_r ↦ ?_
    rw [slope_def_module, show (lam_r - lam_t)⁻¹ = -(lam_t - lam_r)⁻¹ by
      rw [← neg_sub lam_t lam_r, inv_neg], neg_smul, ← smul_neg, neg_sub]
  exact ⟨h1, fun {h} hh ↦ h1.congr fun lam_r ↦ by rw [div_mul_cancel₀ _ hh]⟩

/-- Exact algebraic factorization of the exponential weight simplification discrepancy via
$\varphi$-functions valid for all $h \ne 0$:
$\frac{e^h - 1}{2} - \frac{e^h - h - 1}{h} =
h^2 \left(\frac{1}{2}\varphi_2(h) - \varphi_3(h)\right)$. -/
theorem expm1_div_two_sub_phi2_mul_eq {h : ℝ} (hh0 : h ≠ 0) :
    (Real.exp h - 1) / 2 - (Real.exp h - h - 1) / h =
      h ^ 2 *
        ((1 / 2 : ℝ) * NumericalAnalysis.phiSeries 2 h - NumericalAnalysis.phiSeries 3 h) := by
  have hφ2 : (Real.exp h - h - 1) / h = h * NumericalAnalysis.phiSeries 2 h := by
    rw [phiSeries_two_eq hh0]; field_simp
  have hφ1 : (Real.exp h - 1) / 2 = (h / 2) * NumericalAnalysis.phiSeries 1 h := by
    rw [phiSeries_one_eq hh0]; field_simp
  have hrec1 := mul_phiSeries_succ_real 1 h
  have hrec2 := mul_phiSeries_succ_real 2 h
  simp only [Nat.factorial_one, Nat.cast_one, inv_one] at hrec1
  have hrec2' : h * NumericalAnalysis.phiSeries 3 h =
      NumericalAnalysis.phiSeries 2 h - 1 / 2 := by
    simpa [show (2 : ℕ).factorial = 2 from rfl] using hrec2
  have e1 : NumericalAnalysis.phiSeries 1 h = h * NumericalAnalysis.phiSeries 2 h + 1 := by
    linarith [hrec1]
  have e2 : NumericalAnalysis.phiSeries 2 h = h * NumericalAnalysis.phiSeries 3 h + 1 / 2 := by
    linarith [hrec2']
  rw [hφ1, hφ2, e1]; nth_rw 2 [e2]; ring

/-- Quadratic bound on the $\varphi_2$ exponential weight approximation: for all $h \ne 0$ with
$|h| \le H$,
$\left|\frac{e^h - 1}{2} - \frac{e^h - h - 1}{h}\right| \le \frac{e^H}{4} h^2$. -/
theorem expm1_div_two_sub_phi2_mul_bound {h H : ℝ} (hh0 : h ≠ 0) (hh : |h| ≤ H) :
    |(Real.exp h - 1) / 2 - (Real.exp h - h - 1) / h| ≤ (Real.exp H / 4) * h ^ 2 := by
  rw [expm1_div_two_sub_phi2_mul_eq hh0, abs_mul, abs_sq]
  have h2_nn := phiSeries_succ_nonneg 1 h
  have h3_nn := phiSeries_succ_nonneg 2 h
  have h2_le := (phiSeries_succ_le_exp_abs_div_factorial 1 h).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity))
  have h3_le := (phiSeries_succ_le_exp_abs_div_factorial 2 h).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity))
  rw [show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at h2_le
  rw [show ((2 + 1 : ℕ).factorial : ℝ) = 6 by norm_num] at h3_le
  have habs : |(1 / 2 : ℝ) * NumericalAnalysis.phiSeries 2 h - NumericalAnalysis.phiSeries 3 h| ≤
      Real.exp H / 4 := abs_le.mpr ⟨by linarith [Real.exp_pos H], by linarith [Real.exp_pos H]⟩
  linarith [mul_le_mul_of_nonneg_left habs (sq_nonneg h)]

/-- Sharp asymptotic limit of the exponential weight simplification error:
$\lim_{h \to 0,\, h \ne 0} \frac{(e^h - 1) / 2 - (e^h - h - 1) / h}{h^2} = \frac{1}{12}$. -/
theorem tendsto_expm1_div_two_sub_phi2_mul_div_sq :
    Tendsto (fun h : ℝ ↦ ((Real.exp h - 1) / 2 - (Real.exp h - h - 1) / h) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 12 : ℝ)) := by
  have hcongr :
      (fun h : ℝ ↦ ((Real.exp h - 1) / 2 - (Real.exp h - h - 1) / h) / h ^ 2) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ 1 / 12 +
        h * ((1 / 2 : ℝ) * NumericalAnalysis.phiSeries 3 h -
          NumericalAnalysis.phiSeries 4 h)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [expm1_div_two_sub_phi2_mul_eq hh, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh)]
    have hrec2 := mul_phiSeries_succ_real 2 h
    have hrec3 := mul_phiSeries_succ_real 3 h
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrec2
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hrec3
    have h2 : NumericalAnalysis.phiSeries 2 h = h * NumericalAnalysis.phiSeries 3 h + 1 / 2 := by
      linarith
    have h3 : NumericalAnalysis.phiSeries 3 h = h * NumericalAnalysis.phiSeries 4 h + 1 / 6 := by
      linarith
    calc (1 / 2 : ℝ) * NumericalAnalysis.phiSeries 2 h - NumericalAnalysis.phiSeries 3 h
        = (1 / 2 : ℝ) * (h * NumericalAnalysis.phiSeries 3 h + 1 / 2) -
            (h * NumericalAnalysis.phiSeries 4 h + 1 / 6) := by rw [h2, ← h3]
      _ = 1 / 12 +
          h * ((1 / 2 : ℝ) * NumericalAnalysis.phiSeries 3 h -
            NumericalAnalysis.phiSeries 4 h) := by ring
  refine Tendsto.congr' hcongr.symm ?_
  suffices hzero : Tendsto
      (fun h : ℝ ↦
        h * ((1 / 2 : ℝ) * NumericalAnalysis.phiSeries 3 h - NumericalAnalysis.phiSeries 4 h))
      (𝓝 0) (𝓝 0) by
    simpa using (tendsto_const_nhds.add hzero).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h| * Real.exp 1) ?_
    (by simpa using (continuous_abs.tendsto 0).mul_const (Real.exp 1))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hh_lt : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hh1 : |h| ≤ 1 := hh_lt.le
  have h3_le := (abs_phiSeries_succ_le_exp_abs_div_factorial 2 h).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh1) (by positivity))
  have h4_le := (abs_phiSeries_succ_le_exp_abs_div_factorial 3 h).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh1) (by positivity))
  rw [show ((2 + 1 : ℕ).factorial : ℝ) = 6 by norm_num] at h3_le
  rw [show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num] at h4_le
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  calc |(1 / 2 : ℝ) * NumericalAnalysis.phiSeries 3 h - NumericalAnalysis.phiSeries 4 h|
      ≤ |(1 / 2 : ℝ) * NumericalAnalysis.phiSeries 3 h| + |NumericalAnalysis.phiSeries 4 h| :=
        abs_sub _ _
    _ = (1 / 2 : ℝ) * |NumericalAnalysis.phiSeries 3 h| + |NumericalAnalysis.phiSeries 4 h| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ Real.exp 1 := by linarith [Real.exp_pos 1]

section SecondOrderSolvers

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Single-step exact-derivative AdjointDEIS-2 update for $\boldsymbol{a}_{\boldsymbol{x}}$ from $t$
to $s$ using the scaled VJP $V_x$ and its exact log-SNR derivative $V_x'$. -/
noncomputable def adjointDEIS2ExactStepX (α σ : ℝ → ℝ) (t s : ℝ)
    (a_x V_x V_x' : X →L[ℝ] ℝ) : X →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  (α t / α s) • a_x +
    (1 / α s) • (((σ s / α s) * (Real.exp h - 1)) • V_x +
      ((σ s / α s) * (Real.exp h - h - 1)) • V_x')

/-- Single-step exact-derivative AdjointDEIS-2 update for $\boldsymbol{a}_{\boldsymbol{z}}$ from $t$
to $s$ using the scaled VJP $V_z$ and its exact log-SNR derivative $V_z'$. -/
noncomputable def adjointDEIS2ExactStepZ (α σ : ℝ → ℝ) (t s : ℝ)
    (a_z V_z V_z' : Z →L[ℝ] ℝ) : Z →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  a_z + ((σ s / α s) * (Real.exp h - 1)) • V_z +
    ((σ s / α s) * (Real.exp h - h - 1)) • V_z'

/-- Single-step exact-derivative AdjointDEIS-2 update for $\boldsymbol{a}_\theta$ from $t$ to $s$
using the scaled VJP $V_\theta$ and its exact log-SNR derivative $V_\theta'$. -/
noncomputable def adjointDEIS2ExactStepTheta (α σ : ℝ → ℝ) (t s : ℝ)
    (a_θ V_θ V_θ' : Θ →L[ℝ] ℝ) : Θ →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  a_θ + ((σ s / α s) * (Real.exp h - 1)) • V_θ +
    ((σ s / α s) * (Real.exp h - h - 1)) • V_θ'

/-- Combined exact-derivative AdjointDEIS-2 step for
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$. -/
noncomputable def adjointDEIS2ExactStep (α σ : ℝ → ℝ) (t s : ℝ)
    (a V V' : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  (adjointDEIS2ExactStepX α σ t s a.1 V.1 V'.1,
   adjointDEIS2ExactStepZ α σ t s a.2.1 V.2.1 V'.2.1,
   adjointDEIS2ExactStepTheta α σ t s a.2.2 V.2.2 V'.2.2)

/-- Equivalence between `adjointDEIS2ExactStep` and the $k = 2$ truncated log-SNR Taylor
expansion. -/
theorem adjointDEIS2ExactStep_eq_taylor_two (α σ : ℝ → ℝ) (t s : ℝ)
    (a : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (V_x : ℝ → X →L[ℝ] ℝ) (V_z : ℝ → Z →L[ℝ] ℝ) (V_θ : ℝ → Θ →L[ℝ] ℝ) :
    let lam_t := halfLogSNR α σ t
    let h := halfLogSNR α σ s - lam_t
    adjointDEIS2ExactStep α σ t s a
        (V_x lam_t, V_z lam_t, V_θ lam_t) (deriv V_x lam_t, deriv V_z lam_t, deriv V_θ lam_t) =
      ((α t / α s) • a.1 + (1 / α s) • ∑ n ∈ Finset.range 2,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_x lam_t,
       a.2.1 + ∑ n ∈ Finset.range 2,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_z lam_t,
       a.2.2 + ∑ n ∈ Finset.range 2,
          ((σ s / α s) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_θ lam_t) := by
  intro lam_t h
  dsimp only [lam_t, h]
  simp only [adjointDEIS2ExactStep, adjointDEIS2ExactStepX, adjointDEIS2ExactStepZ,
    adjointDEIS2ExactStepTheta, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    show 1 + 1 = 2 from rfl, iteratedDeriv_zero, iteratedDeriv_one, mul_assoc,
    mul_phiSeries_one_real, sq_mul_phiSeries_two_real, add_assoc]

/-- Two-step AdjointDEIS-2M update for the state covector $\boldsymbol{a}_{\boldsymbol{x}}(s)$ from
previous time $r < t < s$ with $\rho = (\lambda_t - \lambda_r) / (\lambda_s - \lambda_t)$. -/
noncomputable def adjointDEIS2MStepX (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (Jx_r Jx_t : X →L[ℝ] X) : X →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
  (α t / α s) • a_x_t +
    (σ s * (Real.exp h - 1) * (α t ^ 2 / α s ^ 2)) • a_x_t.comp Jx_t +
    (σ s * ((Real.exp h - 1) / (2 * ρ))) •
      ((α t ^ 2 / α s ^ 2) • a_x_t.comp Jx_t - (α r ^ 2 / α s ^ 2) • a_x_r.comp Jx_r)

/-- Definitional unfolding of `adjointDEIS2MStepX`. -/
theorem adjointDEIS2MStepX_def (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (Jx_r Jx_t : X →L[ℝ] X) :
    adjointDEIS2MStepX α σ r t s a_x_r a_x_t Jx_r Jx_t =
      let h := halfLogSNR α σ s - halfLogSNR α σ t
      let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
      (α t / α s) • a_x_t +
        (σ s * (Real.exp h - 1) * (α t ^ 2 / α s ^ 2)) • a_x_t.comp Jx_t +
        (σ s * ((Real.exp h - 1) / (2 * ρ))) •
          ((α t ^ 2 / α s ^ 2) • a_x_t.comp Jx_t -
            (α r ^ 2 / α s ^ 2) • a_x_r.comp Jx_r) := by rfl

/-- Two-step AdjointDEIS-2M update for the conditioning covector
$\boldsymbol{a}_{\boldsymbol{z}}(s)$ from previous time $r < t < s$. -/
noncomputable def adjointDEIS2MStepZ (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (a_z_t : Z →L[ℝ] ℝ) (Jz_r Jz_t : Z →L[ℝ] X) : Z →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
  a_z_t +
    (σ s * (Real.exp h - 1) * (α t / α s)) • a_x_t.comp Jz_t +
    (σ s * ((Real.exp h - 1) / (2 * ρ))) •
      ((α t / α s) • a_x_t.comp Jz_t - (α r / α s) • a_x_r.comp Jz_r)

/-- Definitional unfolding of `adjointDEIS2MStepZ`. -/
theorem adjointDEIS2MStepZ_def (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (a_z_t : Z →L[ℝ] ℝ) (Jz_r Jz_t : Z →L[ℝ] X) :
    adjointDEIS2MStepZ α σ r t s a_x_r a_x_t a_z_t Jz_r Jz_t =
      let h := halfLogSNR α σ s - halfLogSNR α σ t
      let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
      a_z_t +
        (σ s * (Real.exp h - 1) * (α t / α s)) • a_x_t.comp Jz_t +
        (σ s * ((Real.exp h - 1) / (2 * ρ))) •
          ((α t / α s) • a_x_t.comp Jz_t - (α r / α s) • a_x_r.comp Jz_r) := by rfl

/-- Two-step AdjointDEIS-2M update for the parameter covector $\boldsymbol{a}_\theta(s)$ from
previous time $r < t < s$. -/
noncomputable def adjointDEIS2MStepTheta (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (a_θ_t : Θ →L[ℝ] ℝ) (Jθ_r Jθ_t : Θ →L[ℝ] X) : Θ →L[ℝ] ℝ :=
  let h := halfLogSNR α σ s - halfLogSNR α σ t
  let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
  a_θ_t +
    (σ s * (Real.exp h - 1) * (α t / α s)) • a_x_t.comp Jθ_t +
    (σ s * ((Real.exp h - 1) / (2 * ρ))) •
      ((α t / α s) • a_x_t.comp Jθ_t - (α r / α s) • a_x_r.comp Jθ_r)

/-- Definitional unfolding of `adjointDEIS2MStepTheta`. -/
theorem adjointDEIS2MStepTheta_def (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r a_x_t : X →L[ℝ] ℝ) (a_θ_t : Θ →L[ℝ] ℝ) (Jθ_r Jθ_t : Θ →L[ℝ] X) :
    adjointDEIS2MStepTheta α σ r t s a_x_r a_x_t a_θ_t Jθ_r Jθ_t =
      let h := halfLogSNR α σ s - halfLogSNR α σ t
      let ρ := (halfLogSNR α σ t - halfLogSNR α σ r) / h
      a_θ_t +
        (σ s * (Real.exp h - 1) * (α t / α s)) • a_x_t.comp Jθ_t +
        (σ s * ((Real.exp h - 1) / (2 * ρ))) •
          ((α t / α s) • a_x_t.comp Jθ_t - (α r / α s) • a_x_r.comp Jθ_r) := by rfl

/-- Combined two-step AdjointDEIS-2M update for
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$. -/
noncomputable def adjointDEIS2MStep (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r : X →L[ℝ] ℝ) (a_t : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx_r Jx_t : X →L[ℝ] X) (Jz_r Jz_t : Z →L[ℝ] X) (Jθ_r Jθ_t : Θ →L[ℝ] X) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  (adjointDEIS2MStepX α σ r t s a_x_r a_t.1 Jx_r Jx_t,
   adjointDEIS2MStepZ α σ r t s a_x_r a_t.1 a_t.2.1 Jz_r Jz_t,
   adjointDEIS2MStepTheta α σ r t s a_x_r a_t.1 a_t.2.2 Jθ_r Jθ_t)

/-- Definitional unfolding of `adjointDEIS2MStep`. -/
theorem adjointDEIS2MStep_def (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r : X →L[ℝ] ℝ) (a_t : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx_r Jx_t : X →L[ℝ] X) (Jz_r Jz_t : Z →L[ℝ] X) (Jθ_r Jθ_t : Θ →L[ℝ] X) :
    adjointDEIS2MStep α σ r t s a_x_r a_t Jx_r Jx_t Jz_r Jz_t Jθ_r Jθ_t =
      (adjointDEIS2MStepX α σ r t s a_x_r a_t.1 Jx_r Jx_t,
       adjointDEIS2MStepZ α σ r t s a_x_r a_t.1 a_t.2.1 Jz_r Jz_t,
       adjointDEIS2MStepTheta α σ r t s a_x_r a_t.1 a_t.2.2 Jθ_r Jθ_t) := by rfl

/-- Multi-step Adams-Bashforth-style linear combination
$\mathbf{D}_i = (1 + \frac{1}{2\rho}) V_{\mathrm{curr}} - \frac{1}{2\rho} V_{\mathrm{prev}}$ used to
update $(\mathbf{D}_i, \mathbf{E}_i, \mathbf{F}_i)$ from the two-element VJP buffer $Q$. -/
noncomputable def adjointDEIS2MBufferComb {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ρ : ℝ) (V_curr V_prev : F) : F :=
  (1 + 1 / (2 * ρ)) • V_curr - (1 / (2 * ρ)) • V_prev

/-- Definitional unfolding of `adjointDEIS2MBufferComb`. -/
theorem adjointDEIS2MBufferComb_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ρ : ℝ) (V_curr V_prev : F) :
    adjointDEIS2MBufferComb ρ V_curr V_prev =
      (1 + 1 / (2 * ρ)) • V_curr - (1 / (2 * ρ)) • V_prev := by rfl

/-- Buffered `(D_i, E_i, F_i)` update step of AdjointDEIS-2M with general drift-score weight factor
`κ` (`κ = 1` for the empirical probability flow ODE and `κ = 2` for the Stratonovich diffusion
SDE). -/
noncomputable def adjointDEIS2MAlgStepWithFactor (κ h_prev h_curr α_curr α_next σ_next : ℝ)
    (a_curr V_prev V_curr : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  let ρ := h_prev / h_curr
  let D := adjointDEIS2MBufferComb ρ V_curr.1 V_prev.1
  let E := adjointDEIS2MBufferComb ρ V_curr.2.1 V_prev.2.1
  let F := adjointDEIS2MBufferComb ρ V_curr.2.2 V_prev.2.2
  ((α_curr / α_next) • a_curr.1 + (κ * (σ_next / α_next ^ 2) * (Real.exp h_curr - 1)) • D,
   a_curr.2.1 + (κ * (σ_next / α_next) * (Real.exp h_curr - 1)) • E,
   a_curr.2.2 + (κ * (σ_next / α_next) * (Real.exp h_curr - 1)) • F)

/-- Definitional unfolding of `adjointDEIS2MAlgStepWithFactor`. -/
theorem adjointDEIS2MAlgStepWithFactor_def (κ h_prev h_curr α_curr α_next σ_next : ℝ)
    (a_curr V_prev V_curr : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    adjointDEIS2MAlgStepWithFactor κ h_prev h_curr α_curr α_next σ_next a_curr V_prev V_curr =
      let ρ := h_prev / h_curr
      let D := adjointDEIS2MBufferComb ρ V_curr.1 V_prev.1
      let E := adjointDEIS2MBufferComb ρ V_curr.2.1 V_prev.2.1
      let F := adjointDEIS2MBufferComb ρ V_curr.2.2 V_prev.2.2
      ((α_curr / α_next) • a_curr.1 + (κ * (σ_next / α_next ^ 2) * (Real.exp h_curr - 1)) • D,
       a_curr.2.1 + (κ * (σ_next / α_next) * (Real.exp h_curr - 1)) • E,
       a_curr.2.2 + (κ * (σ_next / α_next) * (Real.exp h_curr - 1)) • F) := by rfl

/-- Buffered `(D_i, E_i, F_i)` update step of AdjointDEIS-2M for the empirical probability flow ODE
(`κ = 1`). -/
noncomputable def adjointDEIS2MAlgStep (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_curr V_prev V_curr : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  adjointDEIS2MAlgStepWithFactor 1
    (halfLogSNR α σ t - halfLogSNR α σ r) (halfLogSNR α σ s - halfLogSNR α σ t)
    (α t) (α s) (σ s) a_curr V_prev V_curr

/-- Definitional unfolding of `adjointDEIS2MAlgStep`. -/
theorem adjointDEIS2MAlgStep_def (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_curr V_prev V_curr : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    adjointDEIS2MAlgStep α σ r t s a_curr V_prev V_curr =
      adjointDEIS2MAlgStepWithFactor 1
        (halfLogSNR α σ t - halfLogSNR α σ r) (halfLogSNR α σ s - halfLogSNR α σ t)
        (α t) (α s) (σ s) a_curr V_prev V_curr := by rfl

/-- Exact algebraic equivalence between the buffered `(D_i, E_i, F_i)` update `adjointDEIS2MAlgStep`
and the analytical two-step difference formula `adjointDEIS2MStep`. -/
theorem adjointDEIS2MAlgStep_eq_adjointDEIS2MStep (α σ : ℝ → ℝ) (r t s : ℝ)
    (a_x_r : X →L[ℝ] ℝ) (a_t : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ))
    (Jx_r Jx_t : X →L[ℝ] X) (Jz_r Jz_t : Z →L[ℝ] X) (Jθ_r Jθ_t : Θ →L[ℝ] X) :
    adjointDEIS2MAlgStep α σ r t s a_t
        (scaledVJPX (α r) a_x_r Jx_r, scaledVJPZ (α r) a_x_r Jz_r,
          scaledVJPTheta (α r) a_x_r Jθ_r)
        (scaledVJPX (α t) a_t.1 Jx_t, scaledVJPZ (α t) a_t.1 Jz_t,
          scaledVJPTheta (α t) a_t.1 Jθ_t) =
      adjointDEIS2MStep α σ r t s a_x_r a_t Jx_r Jx_t Jz_r Jz_t Jθ_r Jθ_t := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext v
    simp only [adjointDEIS2MAlgStep, adjointDEIS2MAlgStepWithFactor, adjointDEIS2MBufferComb,
      adjointDEIS2MStep, adjointDEIS2MStepX, scaledVJPX_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, one_mul]
    ring
  · ext v
    simp only [adjointDEIS2MAlgStep, adjointDEIS2MAlgStepWithFactor, adjointDEIS2MBufferComb,
      adjointDEIS2MStep, adjointDEIS2MStepZ, scaledVJPZ_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, one_mul]
    ring
  · ext v
    simp only [adjointDEIS2MAlgStep, adjointDEIS2MAlgStepWithFactor, adjointDEIS2MBufferComb,
      adjointDEIS2MStep, adjointDEIS2MStepTheta, scaledVJPTheta_apply, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, one_mul]
    ring

private noncomputable def modelScaledVJPTriple (α : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (a_x : X →L[ℝ] ℝ) (t : ℝ) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  (modelScaledVJPX α ε θ x z a_x t,
   modelScaledVJPZ α ε θ x z a_x t,
   modelScaledVJPTheta α ε θ x z a_x t)

private noncomputable def adjointDEIS1StartupWithFactor (κ : ℝ) (α σ : ℝ → ℝ) (t0 t1 : ℝ)
    (a0 V0 : (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  let h0 := halfLogSNR α σ t1 - halfLogSNR α σ t0
  ((α t0 / α t1) • a0.1 + (κ * (σ t1 / α t1 ^ 2) * (Real.exp h0 - 1)) • V0.1,
   a0.2.1 + (κ * (σ t1 / α t1) * (Real.exp h0 - 1)) • V0.2.1,
   a0.2.2 + (κ * (σ t1 / α t1) * (Real.exp h0 - 1)) • V0.2.2)

private noncomputable def adjointDEIS2MStateBufferWithFactor {M : ℕ} (κ : ℝ) (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    Fin (M + 1) →
      ((X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) ×
        ((X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) :=
  Fin.induction
    (motive := fun _ ↦
      ((X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)) ×
        ((X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)))
    ((a_x0, 0, 0), modelScaledVJPTriple α ε θ (x 0) z a_x0 (t 0))
    (fun j st ↦
      let a_curr := st.1
      let V_prev := st.2
      let tj := t j.castSucc
      let xj := x j.castSucc
      let V_curr := modelScaledVJPTriple α ε θ xj z a_curr.1 tj
      if _h0 : (j : ℕ) = 0 then
        (adjointDEIS1StartupWithFactor κ α σ tj (t j.succ) a_curr V_curr, V_curr)
      else
        let j_prev : Fin (M + 1) := ⟨(j : ℕ) - 1, by omega⟩
        let h_prev := halfLogSNR α σ tj - halfLogSNR α σ (t j_prev)
        let h_curr := halfLogSNR α σ (t j.succ) - halfLogSNR α σ tj
        (adjointDEIS2MAlgStepWithFactor κ h_prev h_curr (α tj) (α (t j.succ)) (σ (t j.succ))
          a_curr V_prev V_curr, V_curr))

/-- Full multi-step AdjointDEIS-2M solver over a monotonically increasing time grid
`t : Fin (M + 1) → ℝ`: initializes `(a_x0, 0, 0)` at `t 0`, executes the repaired AdjointDEIS-1
startup step from `t 0` to `t 1` with ratio `α(t 0) / α(t 1)`, and executes buffered `(D_i, E_i,
F_i)` two-step updates for `i = 1, ..., M - 1`. -/
noncomputable def adjointDEIS2MRun {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  fun k ↦ (adjointDEIS2MStateBufferWithFactor 1 α σ ε θ z t x a_x0 k).1

/-- Factor-of-2 AdjointDEIS-2M solver variant for the continuous adjoint equations of Stratonovich
diffusion SDEs over a discrete time grid `t : Fin (M + 1) → ℝ`. -/
noncomputable def adjointDEIS2MSDERun {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  fun k ↦ (adjointDEIS2MStateBufferWithFactor 2 α σ ε θ z t x a_x0 k).1

private theorem adjointDEIS2MBuffer_eq {M : ℕ} (κ : ℝ) (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) (i : Fin M) :
    (adjointDEIS2MStateBufferWithFactor κ α σ ε θ z t x a_x0 i.succ).2 =
      modelScaledVJPTriple α ε θ (x i.castSucc) z
        (adjointDEIS2MStateBufferWithFactor κ α σ ε θ z t x a_x0 i.castSucc).1.1
        (t i.castSucc) := by
  simp only [adjointDEIS2MStateBufferWithFactor, Fin.induction_succ]
  split_ifs <;> rfl

/-- Initial value of `adjointDEIS2MRun` at step `0`. -/
@[simp, grind =]
theorem adjointDEIS2MRun_zero {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    adjointDEIS2MRun α σ ε θ z t x a_x0 0 = (a_x0, 0, 0) := by
  simp [adjointDEIS2MRun, adjointDEIS2MStateBufferWithFactor]

/-- Startup step of `adjointDEIS2MRun` at index `1` (`1 ≤ M`): coincides with the single-step
`adjointDEIS1Step` from `t 0` to `t 1` using the repaired scale ratio `α(t 0) / α(t 1)`. -/
theorem adjointDEIS2MRun_one {M : ℕ} (hM : 1 ≤ M) (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    let idx1 : Fin (M + 1) := ⟨1, Nat.lt_succ_of_le hM⟩
    adjointDEIS2MRun α σ ε θ z t x a_x0 idx1 =
      adjointDEIS1Step α σ (t 0) (t idx1) (a_x0, 0, 0)
        (fderiv ℝ (fun x' ↦ ε θ x' z (t 0)) (x 0))
        (fderiv ℝ (fun z' ↦ ε θ (x 0) z' (t 0)) z)
        (fderiv ℝ (fun θ' ↦ ε θ' (x 0) z (t 0)) θ) := by
  intro idx1
  let j0 : Fin M := ⟨0, hM⟩
  have hj0_succ : j0.succ = idx1 := rfl
  have hj0_cast : j0.castSucc = (0 : Fin (M + 1)) := rfl
  rw [← hj0_succ, adjointDEIS2MRun, adjointDEIS2MStateBufferWithFactor, Fin.induction_succ]
  simp only [j0, ↓reduceDIte, hj0_cast, Fin.induction_zero, adjointDEIS1StartupWithFactor,
    modelScaledVJPTriple, modelScaledVJPX_def, modelScaledVJPZ_def, modelScaledVJPTheta_def,
    adjointDEIS1Step_def, adjointDEIS1StepX_eq_scaledVJP, adjointDEIS1StepZ_eq_scaledVJP,
    adjointDEIS1StepTheta_eq_scaledVJP, one_mul, hj0_succ]

/-- Multi-step recurrence of `adjointDEIS2MRun` for step `i + 2 ≤ M` (loop index
`j = i + 1 ∈ {1, ..., M - 1}`): coincides with both the buffered `(D, E, F)` update
`adjointDEIS2MAlgStep` and the two-point difference formula `adjointDEIS2MStep`. -/
theorem adjointDEIS2MRun_succ_succ {M i : ℕ} (hi : i + 2 ≤ M) (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z) (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X)
    (a_x0 : X →L[ℝ] ℝ) :
    let idx0 : Fin (M + 1) := ⟨i, by omega⟩
    let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
    let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
    let run := adjointDEIS2MRun α σ ε θ z t x a_x0
    run idx2 = adjointDEIS2MAlgStep α σ (t idx0) (t idx1) (t idx2) (run idx1)
      (modelScaledVJPX α ε θ (x idx0) z (run idx0).1 (t idx0),
       modelScaledVJPZ α ε θ (x idx0) z (run idx0).1 (t idx0),
       modelScaledVJPTheta α ε θ (x idx0) z (run idx0).1 (t idx0))
      (modelScaledVJPX α ε θ (x idx1) z (run idx1).1 (t idx1),
       modelScaledVJPZ α ε θ (x idx1) z (run idx1).1 (t idx1),
       modelScaledVJPTheta α ε θ (x idx1) z (run idx1).1 (t idx1)) ∧
    run idx2 = adjointDEIS2MStep α σ (t idx0) (t idx1) (t idx2) (run idx0).1 (run idx1)
      (fderiv ℝ (fun x' ↦ ε θ x' z (t idx0)) (x idx0))
      (fderiv ℝ (fun x' ↦ ε θ x' z (t idx1)) (x idx1))
      (fderiv ℝ (fun z' ↦ ε θ (x idx0) z' (t idx0)) z)
      (fderiv ℝ (fun z' ↦ ε θ (x idx1) z' (t idx1)) z)
      (fderiv ℝ (fun θ' ↦ ε θ' (x idx0) z (t idx0)) θ)
      (fderiv ℝ (fun θ' ↦ ε θ' (x idx1) z (t idx1)) θ) := by
  intro idx0 idx1 idx2 run
  let j0 : Fin M := ⟨i, by omega⟩
  let j1 : Fin M := ⟨i + 1, by omega⟩
  have hbuf := adjointDEIS2MBuffer_eq 1 α σ ε θ z t x a_x0 j0
  have hstep : run idx2 = adjointDEIS2MAlgStep α σ (t idx0) (t idx1) (t idx2) (run idx1)
      (modelScaledVJPTriple α ε θ (x idx0) z (run idx0).1 (t idx0))
      (modelScaledVJPTriple α ε θ (x idx1) z (run idx1).1 (t idx1)) := by
    change (adjointDEIS2MStateBufferWithFactor 1 α σ ε θ z t x a_x0 j1.succ).1 = _
    rw [adjointDEIS2MStateBufferWithFactor, Fin.induction_succ]
    simp only [show (j1 : ℕ) ≠ 0 from Nat.succ_ne_zero i, ↓reduceDIte]
    change adjointDEIS2MAlgStepWithFactor 1 (halfLogSNR α σ (t idx1) - halfLogSNR α σ (t idx0))
      (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) (α (t idx1)) (α (t idx2)) (σ (t idx2))
      (run idx1) (adjointDEIS2MStateBufferWithFactor 1 α σ ε θ z t x a_x0 j0.succ).2
      (modelScaledVJPTriple α ε θ (x idx1) z (run idx1).1 (t idx1)) = _
    rw [hbuf, adjointDEIS2MAlgStep]; dsimp only [j0, Fin.castSucc_mk, run, adjointDEIS2MRun]
  exact ⟨hstep, hstep.trans (adjointDEIS2MAlgStep_eq_adjointDEIS2MStep α σ (t idx0) (t idx1)
    (t idx2) (run idx0).1 (run idx1) _ _ _ _ _ _)⟩

/-- Exact correspondence between the factor-of-2 Stratonovich diffusion SDE solver
`adjointDEIS2MSDERun` on noise prediction network $\boldsymbol{\epsilon}_\theta$ and the probability
flow ODE solver `adjointDEIS2MRun` on the doubled score network $2\boldsymbol{\epsilon}_\theta$. -/
theorem adjointDEIS2MSDERun_eq_two_smul_noise {M : ℕ} (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    adjointDEIS2MSDERun α σ ε θ z t x a_x0 =
      adjointDEIS2MRun α σ (fun θ' x' z' u ↦ (2 : ℝ) • ε θ' x' z' u) θ z t x a_x0 := by
  let ε2 : Θ → X → Z → ℝ → X := fun θ' x' z' u ↦ (2 : ℝ) • ε θ' x' z' u
  have hV : ∀ x' a_x u, modelScaledVJPTriple α ε2 θ x' z a_x u =
      ((2 : ℝ) • (modelScaledVJPTriple α ε θ x' z a_x u).1,
       (2 : ℝ) • (modelScaledVJPTriple α ε θ x' z a_x u).2.1,
       (2 : ℝ) • (modelScaledVJPTriple α ε θ x' z a_x u).2.2) := by
    intro x' a_x u
    have hfx : (fun y ↦ ε2 θ y z u) = (2 : ℝ) • fun y ↦ ε θ y z u := rfl
    have hfz : (fun y ↦ ε2 θ x' y u) = (2 : ℝ) • fun y ↦ ε θ x' y u := rfl
    have hfθ : (fun y ↦ ε2 y x' z u) = (2 : ℝ) • fun y ↦ ε y x' z u := rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext v; simp only [modelScaledVJPTriple, modelScaledVJPX_apply, hfx,
        fderiv_const_smul_field, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]; ring
    · ext v; simp only [modelScaledVJPTriple, modelScaledVJPZ_apply, hfz,
        fderiv_const_smul_field, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]; ring
    · ext v; simp only [modelScaledVJPTriple, modelScaledVJPTheta_apply, hfθ,
        fderiv_const_smul_field, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]; ring
  suffices hst : ∀ k : Fin (M + 1),
      (adjointDEIS2MStateBufferWithFactor 2 α σ ε θ z t x a_x0 k).1 =
        (adjointDEIS2MStateBufferWithFactor 1 α σ ε2 θ z t x a_x0 k).1 ∧
      (adjointDEIS2MStateBufferWithFactor 1 α σ ε2 θ z t x a_x0 k).2 =
        ((2 : ℝ) • (adjointDEIS2MStateBufferWithFactor 2 α σ ε θ z t x a_x0 k).2.1,
         (2 : ℝ) • (adjointDEIS2MStateBufferWithFactor 2 α σ ε θ z t x a_x0 k).2.2.1,
         (2 : ℝ) • (adjointDEIS2MStateBufferWithFactor 2 α σ ε θ z t x a_x0 k).2.2.2) by
    ext k : 1; exact (hst k).1
  refine Fin.induction ?_ ?_
  · simp only [adjointDEIS2MStateBufferWithFactor, Fin.induction_zero]
    exact ⟨trivial, hV (x 0) a_x0 (t 0)⟩
  · intro j ⟨ih1, ih2⟩
    simp only [adjointDEIS2MStateBufferWithFactor, Fin.induction_succ] at ih1 ih2 ⊢
    rw [← ih1]
    split_ifs
    · refine ⟨?_, hV _ _ _⟩
      rw [hV]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext v; simp [adjointDEIS1StartupWithFactor]; ring)
    · refine ⟨?_, hV _ _ _⟩
      rw [ih2, hV]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (ext v; simp [adjointDEIS2MAlgStepWithFactor, adjointDEIS2MBufferComb]; ring)

end SecondOrderSolvers

end Solvers

end Papers.arxiv_2405_15020
