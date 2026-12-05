module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.GeneralTheorem
public import Papers.arxiv_2405_11363.Sobolev

/-!
# Optimal Recovery of Derivatives from Noisy Fourier Data

Formalization of Section 3 ("Recovery of functions and their derivatives from the Fourier
transform given with random error", lines 414–460) of K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`), reducing derivative recovery on the unit Sobolev
ball $W_2^r(\mathbb{R})$ to the Section 2 general optimal recovery framework via Parseval's
identity and evaluating the cutoff objective, threshold $t_\delta$, optimal cutoff filter,
and optimal recovery error in closed form.

## Main declarations

* **Section 3 weights and ratio monotonicity**:
  `Papers.arxiv_2405_11363.sobolevWeightNu`, `Papers.arxiv_2405_11363.sobolevWeightNu_def`,
  `Papers.arxiv_2405_11363.sobolevWeightNu_nonneg`, `Papers.arxiv_2405_11363.sobolevWeightNu_pos`,
  `Papers.arxiv_2405_11363.sobolevWeightNu_ae_pos`, `Papers.arxiv_2405_11363.sobolevWeightNu_even`,
  `Papers.arxiv_2405_11363.continuous_sobolevWeightNu`,
  `Papers.arxiv_2405_11363.sqrt_sobolevWeightNu`,
  `Papers.arxiv_2405_11363.derivMultiplierMu`, `Papers.arxiv_2405_11363.derivMultiplierMu_def`,
  `Papers.arxiv_2405_11363.norm_derivMultiplierMu`,
  `Papers.arxiv_2405_11363.norm_sq_derivMultiplierMu`,
  `Papers.arxiv_2405_11363.norm_derivMultiplierMu_pos`,
  `Papers.arxiv_2405_11363.norm_derivMultiplierMu_ae_pos`,
  `Papers.arxiv_2405_11363.norm_derivMultiplierMu_even`,
  `Papers.arxiv_2405_11363.continuous_derivMultiplierMu`,
  `Papers.arxiv_2405_11363.deriv_ratio_eq`, `Papers.arxiv_2405_11363.deriv_ratio_antitoneOn`.
* **Sobolev derivative recovery errors and Parseval reduction**:
  `Papers.arxiv_2405_11363.sobolevMethodErrorSq`,
  `Papers.arxiv_2405_11363.sobolevMethodErrorSq_def`,
  `Papers.arxiv_2405_11363.sobolevMethodError`, `Papers.arxiv_2405_11363.sobolevMethodError_def`,
  `Papers.arxiv_2405_11363.sobolevMethodError_nonneg`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorSq`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorSq_def`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryError`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryError_def`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryError_nonneg`,
  `Papers.arxiv_2405_11363.sobolevMethodErrorSq_eq_methodErrorSq`,
  `Papers.arxiv_2405_11363.sobolevMethodError_eq_methodError`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorSq_eq`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryError_eq`.
* **Closed-form cutoff objective, threshold, optimal filter, and error integral**:
  `Papers.arxiv_2405_11363.derivCutoffObjective`,
  `Papers.arxiv_2405_11363.derivCutoffObjective_def`,
  `Papers.arxiv_2405_11363.derivCutoffObjective_zero`,
  `Papers.arxiv_2405_11363.derivCutoffObjective_nonneg`,
  `Papers.arxiv_2405_11363.cutoffObjective_deriv_eq`,
  `Papers.arxiv_2405_11363.tendsto_cutoffObjective_deriv_atTop`,
  `Papers.arxiv_2405_11363.derivCutoff`, `Papers.arxiv_2405_11363.derivCutoff_def`,
  `Papers.arxiv_2405_11363.derivCutoff_pos`, `Papers.arxiv_2405_11363.cutoffObjective_derivCutoff`,
  `Papers.arxiv_2405_11363.derivMultiplierWeight`,
  `Papers.arxiv_2405_11363.derivMultiplierWeight_def`,
  `Papers.arxiv_2405_11363.derivMultiplierWeight_nonneg`,
  `Papers.arxiv_2405_11363.derivMultiplierWeight_le_one`,
  `Papers.arxiv_2405_11363.optimalMultiplierWeight_deriv_eq`,
  `Papers.arxiv_2405_11363.derivMultiplierWeight_eq_zero_of_abs_ge`,
  `Papers.arxiv_2405_11363.derivOptimalMethod`, `Papers.arxiv_2405_11363.derivOptimalMethod_def`,
  `Papers.arxiv_2405_11363.scaled_fourierL2_derivOptimalMethod`,
  `Papers.arxiv_2405_11363.derivOptimalErrorFormula`,
  `Papers.arxiv_2405_11363.derivOptimalErrorFormula_def`,
  `Papers.arxiv_2405_11363.derivOptimalErrorFormula_nonneg`,
  `Papers.arxiv_2405_11363.integral_derivMultiplierWeight_eq`.
* **Main Section 3 optimal recovery theorem and joint non-vacuity witness**:
  `Papers.arxiv_2405_11363.derivative_optimalRecovery_theorem`,
  `Papers.arxiv_2405_11363.derivative_optimalRecovery_joint_witness`.

## Source correspondence

Read against `main.tex` (Section 3, lines 414–460):

* Sobolev derivative recovery error `e(D^k, W_2^r(\mathbb{R}), \delta, \varphi)` and optimal
  recovery error `E(D^k, W_2^r(\mathbb{R}), \delta)` (lines 421–430):
  `sobolevMethodErrorSq`, `sobolevMethodError`, `sobolevOptimalRecoveryErrorSq`,
  `sobolevOptimalRecoveryError`.
* Parseval reduction to Section 2 with angular-frequency weights (lines 432–438):
  `sobolevWeightNu`, `derivMultiplierMu`, `sobolevMethodErrorSq_eq_methodErrorSq`,
  `sobolevOptimalRecoveryError_eq`.
* Closed-form cutoff objective `f(s)` and unique positive threshold `t_\delta` (lines 439–443):
  `derivCutoffObjective`, `cutoffObjective_deriv_eq`, `derivCutoff`,
  `cutoffObjective_derivCutoff`.
* Section 3 optimal recovery theorem: closed-form error `E(D^k, W_2^r(\mathbb{R}), \delta)` and
  optimal cutoff Fourier multiplier method `\varphi` (lines 446–456):
  `derivMultiplierWeight`, `derivOptimalMethod`, `derivOptimalErrorFormula`,
  `derivative_optimalRecovery_theorem`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

private theorem setIntegral_abs_pow_Icc (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Set.Icc (-s) s, |t| ^ m = 2 * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ m) := continuous_abs.pow m
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-s) 0) (hcont.intervalIntegrable 0 s)]
  have hneg : ∫ t in (-s)..(0 : ℝ), |t| ^ m = ∫ t in (0 : ℝ)..s, |t| ^ m := by
    have h1 : (fun t : ℝ ↦ |t| ^ m) = fun t : ℝ ↦ |-t| ^ m := by ext t; simp [abs_neg]
    conv_lhs => rw [h1]
    simpa only [neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ |t| ^ m) (a := -s) (b := 0))
  have hpos : ∫ t in (0 : ℝ)..s, |t| ^ m = ∫ t in (0 : ℝ)..s, t ^ m := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hs] at ht
    rw [abs_of_nonneg ht.1]
  rw [hneg, hpos, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  ring

private def scaledFourier (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 f

private def scaledFourierInv (g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourierL2.symm (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • g)

private theorem scaledFourier_apply_inv (g : Lp ℂ 2 (volume : Measure ℝ)) :
    scaledFourier (scaledFourierInv g) = g := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [scaledFourier, scaledFourierInv, fourierL2.apply_symm_apply, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt, Complex.ofReal_one, one_smul]

private theorem scaledFourier_sub (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    scaledFourier (f - g) = scaledFourier f - scaledFourier g := by
  rw [scaledFourier, scaledFourier, scaledFourier, map_sub, smul_sub]

private theorem enorm_scaledFourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖scaledFourier f‖ₑ = ‖f‖ₑ := by
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq : ‖scaledFourier f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [scaledFourier, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt),
      mul_pow, inv_pow, Real.sq_sqrt hpi.le, norm_sq_fourierL2]
    field_simp [hpi.ne']
  have hnorm : ‖scaledFourier f‖ = ‖f‖ := by
    nlinarith [norm_nonneg (scaledFourier f), norm_nonneg f]
  rw [← ofReal_norm, ← ofReal_norm, hnorm]

private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

end Helpers

section WeightsAndMultiplier

/-- Weight function $\nu(t) = (2\pi)^{-1} t^{2r}$ for the Fourier-side representation of the
unit Sobolev ball $W_2^r(\mathbb{R})$ (`main.tex` line 434). -/
def sobolevWeightNu (r : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * t ^ (2 * r)

/-- Definitional unfolding of `sobolevWeightNu`. -/
theorem sobolevWeightNu_def (r : ℕ) (t : ℝ) :
    sobolevWeightNu r t = (2 * Real.pi)⁻¹ * t ^ (2 * r) := rfl

/-- Non-negativity of `sobolevWeightNu`. -/
@[simp] theorem sobolevWeightNu_nonneg (r : ℕ) (t : ℝ) : 0 ≤ sobolevWeightNu r t := by
  rw [sobolevWeightNu_def, pow_mul]; positivity

/-- Strict positivity of `sobolevWeightNu r t` away from `t = 0`. -/
theorem sobolevWeightNu_pos (r : ℕ) {t : ℝ} (ht : t ≠ 0) : 0 < sobolevWeightNu r t := by
  rw [sobolevWeightNu_def, pow_mul]
  exact mul_pos (by positivity) (pow_pos (sq_pos_of_ne_zero ht) r)

/-- Almost-everywhere strict positivity of `sobolevWeightNu r`. -/
theorem sobolevWeightNu_ae_pos (r : ℕ) : ∀ᵐ t ∂volume, 0 < sobolevWeightNu r t := by
  filter_upwards [ae_ne_zero] with t ht; exact sobolevWeightNu_pos r ht

/-- Evenness of `sobolevWeightNu r`. -/
theorem sobolevWeightNu_even (r : ℕ) : Function.Even (sobolevWeightNu r) := fun t ↦ by
  rw [sobolevWeightNu_def, sobolevWeightNu_def, pow_mul, pow_mul, neg_sq]

/-- Continuity of `sobolevWeightNu r`. -/
theorem continuous_sobolevWeightNu (r : ℕ) : Continuous (sobolevWeightNu r) := by
  rw [show sobolevWeightNu r = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r) from
    funext (sobolevWeightNu_def r)]
  fun_prop

/-- Square root formula for `sobolevWeightNu`:
`Real.sqrt (sobolevWeightNu r t) = (Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r`. -/
theorem sqrt_sobolevWeightNu (r : ℕ) (t : ℝ) :
    Real.sqrt (sobolevWeightNu r t) = (Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r := by
  rw [sobolevWeightNu_def, Real.sqrt_mul (by positivity), Real.sqrt_inv,
    show t ^ (2 * r) = (t ^ r) ^ 2 by rw [mul_comm, pow_mul],
    Real.sqrt_sq_eq_abs, abs_pow]

/-- Fourier-side derivative multiplier $\mu(t) = (2\pi)^{-1/2} (it)^k$ arising from Parseval's
identity (`main.tex` line 435). -/
def derivMultiplierMu (k : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * (Complex.I * (t : ℂ)) ^ k

/-- Definitional unfolding of `derivMultiplierMu`. -/
theorem derivMultiplierMu_def (k : ℕ) (t : ℝ) :
    derivMultiplierMu k t = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * (Complex.I * (t : ℂ)) ^ k := rfl

/-- Norm formula `‖derivMultiplierMu k t‖ = (Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ k`. -/
@[simp] theorem norm_derivMultiplierMu (k : ℕ) (t : ℝ) :
    ‖derivMultiplierMu k t‖ = (Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ k := by
  rw [derivMultiplierMu_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Squared norm formula `‖derivMultiplierMu k t‖ ^ 2 = (2 * Real.pi)⁻¹ * t ^ (2 * k)`. -/
theorem norm_sq_derivMultiplierMu (k : ℕ) (t : ℝ) :
    ‖derivMultiplierMu k t‖ ^ 2 = (2 * Real.pi)⁻¹ * t ^ (2 * k) := by
  rw [norm_derivMultiplierMu, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul, mul_comm 2 k]

/-- Strict positivity of `‖derivMultiplierMu k t‖` away from `t = 0`. -/
theorem norm_derivMultiplierMu_pos (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    0 < ‖derivMultiplierMu k t‖ := by
  rw [norm_derivMultiplierMu]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (pow_pos (abs_pos.mpr ht) k)

/-- Almost-everywhere strict positivity of `‖derivMultiplierMu k‖`. -/
theorem norm_derivMultiplierMu_ae_pos (k : ℕ) : ∀ᵐ t ∂volume, 0 < ‖derivMultiplierMu k t‖ := by
  filter_upwards [ae_ne_zero] with t ht; exact norm_derivMultiplierMu_pos k ht

/-- Evenness of `t ↦ ‖derivMultiplierMu k t‖`. -/
theorem norm_derivMultiplierMu_even (k : ℕ) :
    Function.Even (fun t ↦ ‖derivMultiplierMu k t‖) := fun t ↦ by
  simp [norm_derivMultiplierMu, abs_neg]

/-- Continuity of `derivMultiplierMu k`. -/
theorem continuous_derivMultiplierMu (k : ℕ) : Continuous (derivMultiplierMu k) := by
  rw [show derivMultiplierMu k = fun t : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) *
    (Complex.I * (t : ℂ)) ^ k from funext (derivMultiplierMu_def k)]
  fun_prop

/-- Ratio identity for `k ≤ r` and `t ≠ 0`:
`‖derivMultiplierMu k t‖ / Real.sqrt (sobolevWeightNu r t) = (|t| ^ (r - k))⁻¹`. -/
theorem deriv_ratio_eq {k r : ℕ} (hkr : k ≤ r) {t : ℝ} (ht : t ≠ 0) :
    ‖derivMultiplierMu k t‖ / Real.sqrt (sobolevWeightNu r t) = (|t| ^ (r - k))⁻¹ := by
  rw [norm_derivMultiplierMu, sqrt_sobolevWeightNu]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have habs : 0 < |t| := abs_pos.mpr ht
  have hpow : |t| ^ r = |t| ^ k * |t| ^ (r - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkr]
  rw [hpow]
  field_simp [hsqrt, (pow_pos habs k).ne', (pow_pos habs (r - k)).ne']

/-- Antitonicity of `t ↦ ‖derivMultiplierMu k t‖ / Real.sqrt (sobolevWeightNu r t)` on
`Set.Ioi 0` whenever `k ≤ r`. -/
theorem deriv_ratio_antitoneOn {k r : ℕ} (hkr : k ≤ r) :
    AntitoneOn (fun t ↦ ‖derivMultiplierMu k t‖ / Real.sqrt (sobolevWeightNu r t)) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [deriv_ratio_eq hkr ha.out.ne', deriv_ratio_eq hkr hb.out.ne',
    abs_of_pos ha.out, abs_of_pos hb.out]
  exact inv_anti₀ (pow_pos ha.out (r - k)) (pow_le_pow_left₀ ha.out.le hab (r - k))

end WeightsAndMultiplier

section SobolevRecoveryErrors

/-- Squared worst-case recovery error `e^2(D^k, W_2^r(\mathbb{R}), \delta, \varphi)` in `ℝ≥0∞`
for recovering the $k$-th Sobolev derivative from noisy Fourier data in `Y_\delta(Fx)`. -/
def sobolevMethodErrorSq (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ⨆ (x : sobolevBallW2 r) (y : admissibleRandomL2Funs (fourierL2 x.1) δ),
    ∫⁻ ω : y.1.Ω, ‖sobolevDerivLp k x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob

/-- Worst-case recovery error `e(D^k, W_2^r(\mathbb{R}), \delta, \varphi)`. -/
def sobolevMethodError (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (sobolevMethodErrorSq k r δ φ).toReal

/-- Squared optimal recovery error `E^2(D^k, W_2^r(\mathbb{R}), \delta)` in `ℝ≥0∞`. -/
def sobolevOptimalRecoveryErrorSq (k r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
    sobolevMethodErrorSq k r δ φ

/-- Optimal recovery error `E(D^k, W_2^r(\mathbb{R}), \delta)`. -/
def sobolevOptimalRecoveryError (k r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (sobolevOptimalRecoveryErrorSq k r δ).toReal

/-- Definitional unfolding of `sobolevMethodErrorSq`. -/
theorem sobolevMethodErrorSq_def (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevMethodErrorSq k r δ φ =
      ⨆ (x : sobolevBallW2 r) (y : admissibleRandomL2Funs (fourierL2 x.1) δ),
        ∫⁻ ω : y.1.Ω, ‖sobolevDerivLp k x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob := rfl

/-- Definitional unfolding of `sobolevMethodError`. -/
theorem sobolevMethodError_def (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevMethodError k r δ φ = Real.sqrt (sobolevMethodErrorSq k r δ φ).toReal := rfl

/-- Definitional unfolding of `sobolevOptimalRecoveryErrorSq`. -/
theorem sobolevOptimalRecoveryErrorSq_def (k r : ℕ) (δ : ℝ) :
    sobolevOptimalRecoveryErrorSq k r δ =
      ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
        sobolevMethodErrorSq k r δ φ := rfl

/-- Definitional unfolding of `sobolevOptimalRecoveryError`. -/
theorem sobolevOptimalRecoveryError_def (k r : ℕ) (δ : ℝ) :
    sobolevOptimalRecoveryError k r δ =
      Real.sqrt (sobolevOptimalRecoveryErrorSq k r δ).toReal := rfl

/-- Non-negativity of `sobolevMethodError`. -/
@[simp] theorem sobolevMethodError_nonneg (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ sobolevMethodError k r δ φ := Real.sqrt_nonneg _

/-- Non-negativity of `sobolevOptimalRecoveryError`. -/
@[simp] theorem sobolevOptimalRecoveryError_nonneg (k r : ℕ) (δ : ℝ) :
    0 ≤ sobolevOptimalRecoveryError k r δ := Real.sqrt_nonneg _

private theorem scaledFourier_sobolevDerivLp {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) :
    scaledFourier (sobolevDerivLp k x) = mulOp (derivMultiplierMu k) (fourierL2 x) := by
  have hmem_k : MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * (fourierL2 x : ℝ → ℂ) t) 2 volume :=
    (memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx
  have hmem_mu : MemLp (fun t : ℝ ↦ derivMultiplierMu k t * (fourierL2 x : ℝ → ℂ) t) 2 volume := by
    have heq : (fun t : ℝ ↦ derivMultiplierMu k t * (fourierL2 x : ℝ → ℂ) t) =
        fun t : ℝ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          ((Complex.I * (t : ℂ)) ^ k * (fourierL2 x : ℝ → ℂ) t) := by
      ext t; rw [derivMultiplierMu_def, mul_assoc]
    rw [heq]
    exact hmem_k.const_mul _
  apply Lp.ext_iff.mpr
  rw [scaledFourier]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
    (fourierL2 (sobolevDerivLp k x)), coeFn_fourierL2_sobolevDerivLp hx,
    coeFn_mulOp hmem_mu] with t ht1 ht2 ht3
  rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, ht3, derivMultiplierMu_def, mul_assoc]

/-- Parseval reduction for squared recovery error (`k ≤ r`): recovering `sobolevDerivLp k x` on
`sobolevBallW2 r` under `φ` is identical to recovering `mulOp (derivMultiplierMu k)` on
`weightedL2Ellipsoid (sobolevWeightNu r)` under `z ↦ (√(2π))⁻¹ • fourierL2 (φ z)`. -/
theorem sobolevMethodErrorSq_eq_methodErrorSq {k r : ℕ} (hkr : k ≤ r) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevMethodErrorSq k r δ φ =
      methodErrorSq (derivMultiplierMu k) (weightedL2Ellipsoid (sobolevWeightNu r)) δ
        (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (φ z)) := by
  let ψ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (φ z)
  have hnu : sobolevWeightNu r = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r) :=
    funext (sobolevWeightNu_def r)
  have heq_x : ∀ x : sobolevBallW2 r,
      (⨆ y : admissibleRandomL2Funs (fourierL2 x.1) δ,
        ∫⁻ ω : y.1.Ω, ‖sobolevDerivLp k x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob) =
      (⨆ y : admissibleRandomL2Funs (fourierL2 x.1) δ,
        ∫⁻ ω : y.1.Ω,
          ‖mulOp (derivMultiplierMu k) (fourierL2 x.1) - ψ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob) := by
    intro x
    have hx_r : MemSobolevW2 r x.1 := (mem_sobolevBallW2_iff r x.1).mp x.2 |>.1
    have hx_k : MemSobolevW2 k x.1 := memSobolevW2_of_le hkr hx_r
    refine iSup_congr fun y ↦ lintegral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← enorm_scaledFourier (sobolevDerivLp k x.1 - φ (y.1.toLp ω)),
      scaledFourier_sub, scaledFourier_sobolevDerivLp hx_k]
    rfl
  rw [sobolevMethodErrorSq_def, methodErrorSq_def]
  simp_rw [heq_x]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    have hx_ell : fourierL2 x.1 ∈ weightedL2Ellipsoid (sobolevWeightNu r) := by
      rw [hnu]
      exact (mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid r x.1).mp x.2
    exact le_iSup_of_le ⟨fourierL2 x.1, hx_ell⟩ le_rfl
  · refine iSup_le fun u ↦ ?_
    have hx_ball : fourierL2.symm u.1 ∈ sobolevBallW2 r := by
      rw [mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid, fourierL2.apply_symm_apply, ← hnu]
      exact u.2
    refine le_iSup_of_le ⟨fourierL2.symm u.1, hx_ball⟩ ?_
    rw [fourierL2.apply_symm_apply]

/-- Parseval reduction for real-valued method error (`k ≤ r`). -/
theorem sobolevMethodError_eq_methodError {k r : ℕ} (hkr : k ≤ r) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevMethodError k r δ φ =
      methodError (derivMultiplierMu k) (weightedL2Ellipsoid (sobolevWeightNu r)) δ
        (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (φ z)) := by
  rw [sobolevMethodError_def, methodError_def, sobolevMethodErrorSq_eq_methodErrorSq hkr]

/-- Parseval reduction for squared optimal recovery error (`k ≤ r`). -/
theorem sobolevOptimalRecoveryErrorSq_eq {k r : ℕ} (hkr : k ≤ r) (δ : ℝ) :
    sobolevOptimalRecoveryErrorSq k r δ =
      optimalRecoveryErrorSq (derivMultiplierMu k) (weightedL2Ellipsoid (sobolevWeightNu r)) δ := by
  rw [sobolevOptimalRecoveryErrorSq_def, optimalRecoveryErrorSq_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ψ ↦ ?_
    let φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
      fun z ↦ scaledFourierInv (ψ z)
    have hcomp : (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (φ z)) = ψ := by
      ext1 z
      exact scaledFourier_apply_inv (ψ z)
    exact (iInf_le _ φ).trans_eq (by
      rw [sobolevMethodErrorSq_eq_methodErrorSq hkr δ φ, hcomp])
  · refine le_iInf fun φ ↦ ?_
    rw [sobolevMethodErrorSq_eq_methodErrorSq hkr δ φ]
    exact iInf_le _ _

/-- Parseval reduction for real-valued optimal recovery error (`k ≤ r`). -/
theorem sobolevOptimalRecoveryError_eq {k r : ℕ} (hkr : k ≤ r) (δ : ℝ) :
    sobolevOptimalRecoveryError k r δ =
      optimalRecoveryError (derivMultiplierMu k) (weightedL2Ellipsoid (sobolevWeightNu r)) δ := by
  rw [sobolevOptimalRecoveryError_def, optimalRecoveryError_def,
    sobolevOptimalRecoveryErrorSq_eq hkr]

end SobolevRecoveryErrors

section ClosedFormFormulas

/-- Closed-form Section 3 cutoff objective (Erratum 3 repaired):
`Real.pi⁻¹ * ((r - k) / ((2 * r + 1) * (r + k + 1))) * s ^ (2 * r + 1)`. -/
def derivCutoffObjective (k r : ℕ) (s : ℝ) : ℝ :=
  Real.pi⁻¹ * (((r - k : ℕ) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) *
    s ^ (2 * r + 1)

/-- Definitional unfolding of `derivCutoffObjective`. -/
theorem derivCutoffObjective_def (k r : ℕ) (s : ℝ) :
    derivCutoffObjective k r s =
      Real.pi⁻¹ * (((r - k : ℕ) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) *
        s ^ (2 * r + 1) := rfl

/-- `derivCutoffObjective k r 0 = 0`. -/
@[simp] theorem derivCutoffObjective_zero (k r : ℕ) : derivCutoffObjective k r 0 = 0 := by
  rw [derivCutoffObjective_def, zero_pow (Nat.succ_ne_zero _), mul_zero]

/-- Non-negativity of `derivCutoffObjective k r s` for `0 ≤ s`. -/
theorem derivCutoffObjective_nonneg (k r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ derivCutoffObjective k r s := by
  rw [derivCutoffObjective_def]
  positivity

/-- Closed-form evaluation of `cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r) s` for
`k < r` and `0 ≤ s`. -/
theorem cutoffObjective_deriv_eq {k r : ℕ} (hkr : k < r) {s : ℝ} (hs : 0 ≤ s) :
    cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r) s = derivCutoffObjective k r s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [cutoffObjective_zero, derivCutoffObjective_zero]
  have hae : cutoffIntegrand (derivMultiplierMu k) (sobolevWeightNu r) s =ᵐ[volume]
      fun t : ℝ ↦ (2 * Real.pi)⁻¹ * (s ^ (r - k) * |t| ^ (r + k) - |t| ^ (2 * r)) := by
    filter_upwards [ae_ne_zero] with t ht
    rw [cutoffIntegrand_def, sqrt_sobolevWeightNu, norm_derivMultiplierMu, sqrt_sobolevWeightNu,
      norm_derivMultiplierMu, sobolevWeightNu_def, abs_of_pos hs_pos]
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    have hs0 : s ≠ 0 := hs_pos.ne'
    have htabs : |t| ≠ 0 := (abs_pos.mpr ht).ne'
    have hpow_r : |t| ^ (2 * r) = t ^ (2 * r) := by rw [pow_mul, sq_abs, ← pow_mul]
    have hpow_rk : |t| ^ r = |t| ^ k * |t| ^ (r - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkr.le]
    have hpow_sr : s ^ r = s ^ k * s ^ (r - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkr.le]
    have hpow_2r : |t| ^ (2 * r) = |t| ^ (r - k) * |t| ^ (r + k) := by
      rw [← pow_add]; congr 1; omega
    rw [← hpow_r, hpow_rk, hpow_sr]
    conv_lhs => arg 2; rw [hpow_2r]
    field_simp [hsqrt, hs0, htabs]; rw [hpow_2r]; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ s ^ (r - k) * |t| ^ (r + k)) (Set.Icc (-s) s) volume :=
    (continuous_const.mul (continuous_abs.pow (r + k))).integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * r)) (Set.Icc (-s) s) volume :=
    (continuous_abs.pow (2 * r)).integrableOn_Icc
  rw [cutoffObjective_def, integral_congr_ae hae.restrict, integral_const_mul,
    integral_sub hint1 hint2, integral_const_mul, setIntegral_abs_pow_Icc (r + k) hs,
    setIntegral_abs_pow_Icc (2 * r) hs]
  have hpow_mul : s ^ (r - k) * (2 * s ^ (r + k + 1) / ((r + k + 1 : ℕ) : ℝ)) =
      2 * s ^ (2 * r + 1) / ((r + k + 1 : ℕ) : ℝ) := by
    have hexp : r - k + (r + k + 1) = 2 * r + 1 := by omega
    rw [mul_div_assoc', ← mul_assoc, mul_comm (s ^ (r - k)) 2, mul_assoc, ← pow_add, hexp]
  rw [hpow_mul, derivCutoffObjective_def]
  have hrk : (r - k : ℕ) + (r + k + 1) = 2 * r + 1 := by omega
  have hcast : ((2 * r + 1 : ℕ) : ℝ) - ((r + k + 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) := by
    have : ((2 * r + 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + ((r + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hrk.symm
    linarith
  have h1 : (((2 * r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h2 : (((r + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, h1, h2]; linarith [hcast]

/-- Divergence `Tendsto (cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r)) atTop atTop`
for `k < r`. -/
theorem tendsto_cutoffObjective_deriv_atTop {k r : ℕ} (hkr : k < r) :
    Tendsto (cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r)) atTop atTop := by
  let c : ℝ :=
    Real.pi⁻¹ * (((r - k : ℕ) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ)))
  have hc : 0 < c := by
    have hnum : (0 : ℝ) < ((r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkr)
    dsimp [c]
    positivity
  have htend_obj : Tendsto (derivCutoffObjective k r) atTop atTop := by
    have heq : derivCutoffObjective k r = fun s : ℝ ↦ c * s ^ (2 * r + 1) := by
      ext s
      rw [derivCutoffObjective_def]
    rw [heq]
    exact Tendsto.const_mul_atTop hc (tendsto_pow_atTop (Nat.succ_ne_zero _))
  exact htend_obj.congr'
    (eventually_atTop.mpr ⟨0, fun s hs ↦ (cutoffObjective_deriv_eq hkr hs).symm⟩)

/-- Explicit positive cutoff threshold $t_\delta$ solving `f(t_\delta) = \delta^{-2}` in Section 3
(Erratum 3 repaired). -/
def derivCutoff (k r : ℕ) (δ : ℝ) : ℝ :=
  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ) / (δ ^ 2 * ((r - k : ℕ) : ℝ))) ^
    ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `derivCutoff`. -/
theorem derivCutoff_def (k r : ℕ) (δ : ℝ) :
    derivCutoff k r δ =
      (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ) /
        (δ ^ 2 * ((r - k : ℕ) : ℝ))) ^ ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := rfl

/-- Positivity of `derivCutoff k r δ` for `k < r` and `0 < δ`. -/
theorem derivCutoff_pos {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) : 0 < derivCutoff k r δ := by
  rw [derivCutoff_def]
  have hnum : (0 : ℝ) < ((r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkr)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Exact threshold equation `cutoffObjective ... (derivCutoff k r δ) = (δ ^ 2)⁻¹`
for `k < r` and `0 < δ`. -/
theorem cutoffObjective_derivCutoff {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) :
    cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) = (δ ^ 2)⁻¹ := by
  have ht_pos : 0 < derivCutoff k r δ := derivCutoff_pos hkr hδ
  rw [cutoffObjective_deriv_eq hkr ht_pos.le, derivCutoffObjective_def, derivCutoff_def]
  let B : ℝ :=
    Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ) / (δ ^ 2 * ((r - k : ℕ) : ℝ))
  have hrk : (0 : ℝ) < ((r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkr)
  have hB : 0 < B := by dsimp [B]; positivity
  have h1 : (((2 * r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpow : (B ^ ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ))) ^ (2 * r + 1) = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, one_div_mul_cancel h1, Real.rpow_one]
  change Real.pi⁻¹ * (((r - k : ℕ) : ℝ) / (((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) *
    (B ^ ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ))) ^ (2 * r + 1) = (δ ^ 2)⁻¹
  rw [hpow]
  dsimp [B]
  field_simp [Real.pi_ne_zero, hδ.ne', hrk.ne', h1]

/-- Closed-form Section 3 optimal multiplier cutoff weight $\alpha(t)$ (Erratum 3 repaired,
with $|t|^{r-k}$ and $\delta^2 / \pi$). -/
def derivMultiplierWeight (k r : ℕ) (δ t : ℝ) : ℝ :=
  max (1 - |t| ^ (r - k) *
    (δ ^ 2 * ((r - k : ℕ) : ℝ) /
      (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) ^
      (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ))) 0

/-- Definitional unfolding of `derivMultiplierWeight`. -/
theorem derivMultiplierWeight_def (k r : ℕ) (δ t : ℝ) :
    derivMultiplierWeight k r δ t =
      max (1 - |t| ^ (r - k) *
        (δ ^ 2 * ((r - k : ℕ) : ℝ) /
          (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) ^
          (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ))) 0 := rfl

/-- Non-negativity of `derivMultiplierWeight`. -/
@[simp] theorem derivMultiplierWeight_nonneg (k r : ℕ) (δ t : ℝ) :
    0 ≤ derivMultiplierWeight k r δ t := le_max_right _ _

/-- Upper bound `derivMultiplierWeight k r δ t ≤ 1`. -/
@[simp] theorem derivMultiplierWeight_le_one (k r : ℕ) (δ t : ℝ) :
    derivMultiplierWeight k r δ t ≤ 1 := by
  rw [derivMultiplierWeight_def]
  have hnn : 0 ≤ |t| ^ (r - k) *
      (δ ^ 2 * ((r - k : ℕ) : ℝ) /
        (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) ^
        (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := by positivity
  exact max_le (by linarith) zero_le_one

private theorem inv_derivCutoff_pow_eq {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) :
    (derivCutoff k r δ ^ (r - k))⁻¹ =
      (δ ^ 2 * ((r - k : ℕ) : ℝ) /
        (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))) ^
        (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := by
  let A : ℝ :=
    δ ^ 2 * ((r - k : ℕ) : ℝ) / (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ))
  have hrk : (0 : ℝ) < ((r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkr)
  have hA : 0 < A := by dsimp [A]; positivity
  rw [derivCutoff_def, ← inv_pow, ← Real.inv_rpow (by positivity)]
  have hinv : (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ) /
      (δ ^ 2 * ((r - k : ℕ) : ℝ)))⁻¹ = A := by
    dsimp [A]; rw [inv_div]
  rw [hinv, ← Real.rpow_natCast, ← Real.rpow_mul hA.le, one_div_mul_eq_div]

/-- Exact identification between `optimalMultiplierWeight` for Section 3 weights at `derivCutoff`
and `derivMultiplierWeight` for all `t : ℝ`. -/
theorem optimalMultiplierWeight_deriv_eq {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    optimalMultiplierWeight (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) t =
      derivMultiplierWeight k r δ t := by
  have ht_pos : 0 < derivCutoff k r δ := derivCutoff_pos hkr hδ
  rw [optimalMultiplierWeight_def, derivMultiplierWeight_def]
  by_cases ht0 : t = 0
  · subst ht0
    have hnu0 : sobolevWeightNu r 0 = 0 := by
      rw [sobolevWeightNu_def, zero_pow (by omega), mul_zero]
    have hrk0 : r - k ≠ 0 := by omega
    simp [hnu0, hrk0]
  · have hratio_t : Real.sqrt (sobolevWeightNu r t) / ‖derivMultiplierMu k t‖ = |t| ^ (r - k) := by
      have h := deriv_ratio_eq hkr.le ht0
      rw [← inv_div, h, inv_inv]
    have hratio_td :
        ‖derivMultiplierMu k (derivCutoff k r δ)‖ /
            Real.sqrt (sobolevWeightNu r (derivCutoff k r δ)) =
          (derivCutoff k r δ ^ (r - k))⁻¹ := by
      rw [deriv_ratio_eq hkr.le ht_pos.ne', abs_of_pos ht_pos]
    rw [hratio_t, hratio_td, inv_derivCutoff_pow_eq hkr hδ]

/-- Vanishing of `derivMultiplierWeight k r δ t` for `derivCutoff k r δ ≤ |t|`. -/
theorem derivMultiplierWeight_eq_zero_of_abs_ge {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : derivCutoff k r δ ≤ |t|) : derivMultiplierWeight k r δ t = 0 := by
  rw [← optimalMultiplierWeight_deriv_eq hkr hδ t]
  exact optimalMultiplierWeight_eq_zero_of_abs_ge (continuous_sobolevWeightNu r)
    (sobolevWeightNu_ae_pos r) (sobolevWeightNu_even r) (continuous_derivMultiplierMu k)
    (norm_derivMultiplierMu_ae_pos k) (norm_derivMultiplierMu_even k)
    (deriv_ratio_antitoneOn hkr.le) (derivCutoff_pos hkr hδ) ht

/-- Explicit optimal recovery method in Section 3:
`\varphi(y)(t) = F^{-1}((it)^k \alpha(t) y(t))(t)` (`main.tex` line 451). -/
def derivOptimalMethod (k r : ℕ) (δ : ℝ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  fourierL2.symm
    (mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) y)

/-- Definitional unfolding of `derivOptimalMethod`. -/
theorem derivOptimalMethod_def (k r : ℕ) (δ : ℝ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    derivOptimalMethod k r δ y =
      fourierL2.symm
        (mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) y) :=
  rfl

/-- Under `k < r` and `0 < δ`, the scaled Fourier transform of `derivOptimalMethod k r δ y`
equals `optimalMultiplierMethod (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) y`.
-/
theorem scaled_fourierL2_derivOptimalMethod {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ)
    (y : Lp ℂ 2 (volume : Measure ℝ)) :
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (derivOptimalMethod k r δ y) =
      optimalMultiplierMethod (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) y := by
  have ht_pos : 0 < derivCutoff k r δ := derivCutoff_pos hkr hδ
  have hmem_opt : MemLp
      (fun t ↦ ((optimalMultiplierWeight (derivMultiplierMu k) (sobolevWeightNu r)
        (derivCutoff k r δ) t : ℝ) : ℂ) * derivMultiplierMu k t * (y : ℝ → ℂ) t) 2 volume :=
    memLp_optimalMultiplierMethod_integrand (continuous_sobolevWeightNu r)
      (sobolevWeightNu_ae_pos r) (sobolevWeightNu_even r) (continuous_derivMultiplierMu k)
      (norm_derivMultiplierMu_ae_pos k) (norm_derivMultiplierMu_even k)
      (deriv_ratio_antitoneOn hkr.le) ht_pos y
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let c : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  have hmul_c : c * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = 1 := by
    dsimp [c]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt, Complex.ofReal_one]
  have hsymbol : ∀ t : ℝ,
      ((Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) * (y : ℝ → ℂ) t =
        c * (((optimalMultiplierWeight (derivMultiplierMu k) (sobolevWeightNu r)
          (derivCutoff k r δ) t : ℝ) : ℂ) * derivMultiplierMu k t * (y : ℝ → ℂ) t) := by
    intro t
    rw [optimalMultiplierWeight_deriv_eq hkr hδ t, derivMultiplierMu_def]
    calc
      ((Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) * (y : ℝ → ℂ) t
        = (c * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) *
            ((derivMultiplierWeight k r δ t : ℂ) * (Complex.I * (t : ℂ)) ^ k *
              (y : ℝ → ℂ) t) := by rw [hmul_c, one_mul]; ring
      _ = c * (((derivMultiplierWeight k r δ t : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * (Complex.I * (t : ℂ)) ^ k) *
            (y : ℝ → ℂ) t) := by ring
  have hmem_deriv : MemLp
      (fun t : ℝ ↦ ((Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) *
        (y : ℝ → ℂ) t) 2 volume :=
    (hmem_opt.const_mul c).ae_eq (.of_forall fun t ↦ (hsymbol t).symm)
  apply Lp.ext_iff.mpr
  rw [derivOptimalMethod_def, fourierL2.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
      (mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * (derivMultiplierWeight k r δ t : ℂ)) y),
    coeFn_mulOp hmem_deriv,
    coeFn_optimalMultiplierMethod (continuous_sobolevWeightNu r) (sobolevWeightNu_ae_pos r)
      (sobolevWeightNu_even r) (continuous_derivMultiplierMu k) (norm_derivMultiplierMu_ae_pos k)
      (norm_derivMultiplierMu_even k) (deriv_ratio_antitoneOn hkr.le) ht_pos y] with t ht1 ht2 ht3
  rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, hsymbol t, ht3, ← mul_assoc]
  dsimp [c]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt, Complex.ofReal_one, one_mul]

/-- Closed-form Section 3 optimal recovery error $E(D^k, W_2^r(\mathbb{R}), \delta)$
(Erratum 3 repaired: $\delta^2 / \pi$ and exponent $(r - k)/(2r + 1)$). -/
def derivOptimalErrorFormula (k r : ℕ) (δ : ℝ) : ℝ :=
  ((2 * r + 1 : ℕ) : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * r + 1 : ℕ) : ℝ))) /
    Real.sqrt (2 * k + 1 : ℕ) *
    (δ ^ 2 / Real.pi * ((r - k : ℕ) : ℝ) / ((r + k + 1 : ℕ) : ℝ)) ^
      (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `derivOptimalErrorFormula`. -/
theorem derivOptimalErrorFormula_def (k r : ℕ) (δ : ℝ) :
    derivOptimalErrorFormula k r δ =
      ((2 * r + 1 : ℕ) : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * r + 1 : ℕ) : ℝ))) /
        Real.sqrt (2 * k + 1 : ℕ) *
        (δ ^ 2 / Real.pi * ((r - k : ℕ) : ℝ) / ((r + k + 1 : ℕ) : ℝ)) ^
          (((r - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := rfl

/-- Non-negativity of `derivOptimalErrorFormula`. -/
@[simp] theorem derivOptimalErrorFormula_nonneg (k r : ℕ) (δ : ℝ) :
    0 ≤ derivOptimalErrorFormula k r δ := by
  rw [derivOptimalErrorFormula_def]
  positivity

/-- Closed-form integral evaluation for the Section 3 optimal recovery error:
`δ^2 * ∫ t in Icc (-t_δ) t_δ, ‖derivMultiplierMu k t‖^2 * derivMultiplierWeight k r δ t =
(derivOptimalErrorFormula k r δ)^2`. -/
theorem integral_derivMultiplierWeight_eq {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) :
    δ ^ 2 * ∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
      ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t =
      (derivOptimalErrorFormula k r δ) ^ 2 := by
  let t_δ : ℝ := derivCutoff k r δ
  have ht_pos : 0 < t_δ := derivCutoff_pos hkr hδ
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (-t_δ) t_δ),
      ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t =
        (2 * Real.pi)⁻¹ * (|t| ^ (2 * k) - (t_δ ^ (r - k))⁻¹ * |t| ^ (r + k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have habs_le : |t| ≤ t_δ := abs_le.mpr ht
    have hpow_le : |t| ^ (r - k) * (t_δ ^ (r - k))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos ht_pos (r - k))]
      exact pow_le_pow_left₀ (abs_nonneg t) habs_le (r - k)
    have hw : derivMultiplierWeight k r δ t = 1 - |t| ^ (r - k) * (t_δ ^ (r - k))⁻¹ := by
      rw [derivMultiplierWeight_def, ← inv_derivCutoff_pow_eq hkr hδ,
        max_eq_left (sub_nonneg.mpr hpow_le)]
    have hnorm : ‖derivMultiplierMu k t‖ ^ 2 = (2 * Real.pi)⁻¹ * |t| ^ (2 * k) := by
      rw [norm_sq_derivMultiplierMu, pow_mul, ← sq_abs, ← pow_mul]
    have hpow_add : |t| ^ (2 * k) * |t| ^ (r - k) = |t| ^ (r + k) := by
      rw [← pow_add]; congr 1; omega
    rw [hw, hnorm]
    calc
      (2 * Real.pi)⁻¹ * |t| ^ (2 * k) * (1 - |t| ^ (r - k) * (t_δ ^ (r - k))⁻¹)
        = (2 * Real.pi)⁻¹ *
            (|t| ^ (2 * k) - (t_δ ^ (r - k))⁻¹ * (|t| ^ (2 * k) * |t| ^ (r - k))) := by ring
      _ = (2 * Real.pi)⁻¹ * (|t| ^ (2 * k) - (t_δ ^ (r - k))⁻¹ * |t| ^ (r + k)) := by
          rw [hpow_add]
  have hint1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * k)) (Set.Icc (-t_δ) t_δ) volume :=
    (continuous_abs.pow (2 * k)).integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ (t_δ ^ (r - k))⁻¹ * |t| ^ (r + k))
      (Set.Icc (-t_δ) t_δ) volume :=
    (continuous_const.mul (continuous_abs.pow (r + k))).integrableOn_Icc
  have hint_eq : ∫ t in Set.Icc (-t_δ) t_δ,
      ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t =
      Real.pi⁻¹ * ((r - k : ℕ) : ℝ) /
        (((2 * k + 1 : ℕ) : ℝ) * ((r + k + 1 : ℕ) : ℝ)) * t_δ ^ (2 * k + 1) := by
    rw [integral_congr_ae hae, integral_const_mul, integral_sub hint1 hint2, integral_const_mul,
      setIntegral_abs_pow_Icc (2 * k) ht_pos.le, setIntegral_abs_pow_Icc (r + k) ht_pos.le]
    have hexp_t : r + k + 1 = (r - k) + (2 * k + 1) := by omega
    have hpow_t : t_δ ^ (r + k + 1) = t_δ ^ (r - k) * t_δ ^ (2 * k + 1) := by
      rw [hexp_t, pow_add]
    have hcast_diff : ((r + k + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) := by
      have hc : ((r + k + 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hexp_t
      linarith
    have htd_rk : t_δ ^ (r - k) ≠ 0 := (pow_pos ht_pos (r - k)).ne'
    have h2k : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrk1 : ((r + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hpow_t]; field_simp [Real.pi_ne_zero, htd_rk, h2k, hrk1]; linarith [hcast_diff]
  let c₁ : ℝ := ((2 * r + 1 : ℕ) : ℝ)
  let c₂ : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let d₁ : ℝ := ((r - k : ℕ) : ℝ)
  let d₂ : ℝ := ((r + k + 1 : ℕ) : ℝ)
  let A : ℝ := δ ^ 2 / Real.pi * d₁ / d₂
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hd₁ : 0 < d₁ := by dsimp [d₁]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkr)
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have ht_rpow : t_δ = (c₁ * A⁻¹) ^ ((1 : ℝ) / c₁) := by
    dsimp [t_δ, derivCutoff, c₁, A, d₁, d₂]; congr 1
    field_simp [Real.pi_ne_zero, hδ.ne', hc₁.ne', hd₁.ne', hd₂.ne']
  have ht_pow : t_δ ^ (2 * k + 1) = c₁ ^ (c₂ / c₁) * A ^ (-c₂ / c₁) := by
    rw [ht_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hc₁ (inv_pos.mpr hA)).le,
      Real.mul_rpow hc₁.le (inv_pos.mpr hA).le, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
    dsimp [c₂]; ring_nf
  have hdiff_exp : (1 : ℝ) + (-c₂ / c₁) = 2 * (d₁ / c₁) := by
    have hnat : 2 * r + 1 = 2 * (r - k) + (2 * k + 1) := by omega
    have hcast : c₁ = 2 * d₁ + c₂ := by dsimp [c₁, d₁, c₂]; exact_mod_cast hnat
    field_simp [hc₁.ne']; linarith
  change δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ,
      ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t =
    (derivOptimalErrorFormula k r δ) ^ 2
  rw [hint_eq, ht_pow]
  have hA_prod : δ ^ 2 * (Real.pi⁻¹ * d₁ / (c₂ * d₂)) = A / c₂ := by
    dsimp [A]; field_simp [Real.pi_ne_zero, hc₂.ne', hd₂.ne']
  have hlhs : δ ^ 2 * (Real.pi⁻¹ * d₁ / (c₂ * d₂) * (c₁ ^ (c₂ / c₁) * A ^ (-c₂ / c₁))) =
      c₁ ^ (c₂ / c₁) / c₂ * A ^ (2 * (d₁ / c₁)) := by
    rw [← mul_assoc, hA_prod]
    calc
      A / c₂ * (c₁ ^ (c₂ / c₁) * A ^ (-c₂ / c₁))
        = c₁ ^ (c₂ / c₁) / c₂ * (A ^ (1 : ℝ) * A ^ (-c₂ / c₁)) := by rw [Real.rpow_one]; ring
      _ = c₁ ^ (c₂ / c₁) / c₂ * A ^ (2 * (d₁ / c₁)) := by rw [← Real.rpow_add hA, hdiff_exp]
  have hrhs : (derivOptimalErrorFormula k r δ) ^ 2 = c₁ ^ (c₂ / c₁) / c₂ * A ^ (2 * (d₁ / c₁)) := by
    rw [derivOptimalErrorFormula_def, mul_pow, div_pow, Real.sq_sqrt hc₂.le]
    change (c₁ ^ (c₂ / (2 * c₁))) ^ 2 / c₂ * (A ^ (d₁ / c₁)) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hc₁.le, ← Real.rpow_mul hA.le]
    rw [show c₂ / (2 * c₁) * (2 : ℕ) = c₂ / c₁ by push_cast; field_simp [hc₁.ne'],
      show d₁ / c₁ * (2 : ℕ) = 2 * (d₁ / c₁) by push_cast; ring]
  exact hlhs.trans hrhs.symm

end ClosedFormFormulas

section MainTheoremAndWitness

/-- Section 3 optimal recovery theorem (`main.tex` lines 446–456, Erratum 3 repaired):
for all `0 ≤ k < r` and `δ > 0`, the optimal recovery error of the $k$-th derivative on the
unit Sobolev ball $W_2^r(\mathbb{R})$ from Fourier data with noise variance at most $\delta^2$
equals `derivOptimalErrorFormula k r δ`, and is attained by `derivOptimalMethod k r δ`. -/
theorem derivative_optimalRecovery_theorem {k r : ℕ} (hkr : k < r) {δ : ℝ} (hδ : 0 < δ) :
    sobolevOptimalRecoveryError k r δ = derivOptimalErrorFormula k r δ ∧
      sobolevMethodError k r δ (derivOptimalMethod k r δ) = sobolevOptimalRecoveryError k r δ := by
  have ht_pos : 0 < derivCutoff k r δ := derivCutoff_pos hkr hδ
  have ht_eq : cutoffObjective (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) =
      (δ ^ 2)⁻¹ := cutoffObjective_derivCutoff hkr hδ
  have hE_gen := optimalRecoveryError_eq_of_cutoff (continuous_sobolevWeightNu r)
    (sobolevWeightNu_ae_pos r) (sobolevWeightNu_even r) (continuous_derivMultiplierMu k)
    (norm_derivMultiplierMu_ae_pos k) (norm_derivMultiplierMu_even k)
    (deriv_ratio_antitoneOn hkr.le) hδ ht_pos ht_eq
  have hm_gen := methodError_eq_optimalRecoveryError_of_cutoff (continuous_sobolevWeightNu r)
    (sobolevWeightNu_ae_pos r) (sobolevWeightNu_even r) (continuous_derivMultiplierMu k)
    (norm_derivMultiplierMu_ae_pos k) (norm_derivMultiplierMu_even k)
    (deriv_ratio_antitoneOn hkr.le) hδ ht_pos ht_eq
  have hint_eq :
      δ * Real.sqrt (∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
        ‖derivMultiplierMu k t‖ ^ 2 *
          optimalMultiplierWeight (derivMultiplierMu k) (sobolevWeightNu r) (derivCutoff k r δ) t) =
        derivOptimalErrorFormula k r δ := by
    have hcongr :
        (∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
          ‖derivMultiplierMu k t‖ ^ 2 *
            optimalMultiplierWeight (derivMultiplierMu k) (sobolevWeightNu r)
              (derivCutoff k r δ) t) =
          ∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
            ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [optimalMultiplierWeight_deriv_eq hkr hδ t]
    have hsq_root :
        δ * Real.sqrt (∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
          ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t) =
        Real.sqrt (δ ^ 2 * ∫ t in Set.Icc (-derivCutoff k r δ) (derivCutoff k r δ),
          ‖derivMultiplierMu k t‖ ^ 2 * derivMultiplierWeight k r δ t) := by
      rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
    rw [hcongr, hsq_root, integral_derivMultiplierWeight_eq hkr hδ,
      Real.sqrt_sq (derivOptimalErrorFormula_nonneg k r δ)]
  have hE : sobolevOptimalRecoveryError k r δ = derivOptimalErrorFormula k r δ := by
    rw [sobolevOptimalRecoveryError_eq hkr.le δ, hE_gen, hint_eq]
  have hm : sobolevMethodError k r δ (derivOptimalMethod k r δ) =
      sobolevOptimalRecoveryError k r δ := by
    rw [sobolevMethodError_eq_methodError hkr.le δ,
      sobolevOptimalRecoveryError_eq hkr.le δ]
    have heq_meth :
        (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) •
          fourierL2 (derivOptimalMethod k r δ z)) =
          optimalMultiplierMethod (derivMultiplierMu k) (sobolevWeightNu r)
            (derivCutoff k r δ) := by
      ext1 z
      exact scaled_fourierL2_derivOptimalMethod hkr hδ z
    rw [heq_meth, hm_gen]
  exact ⟨hE, hm⟩

/-- Joint intended-domain non-vacuity witness for `derivative_optimalRecovery_theorem`:
at `k = 0`, `r = 1`, `δ = 1`, the theorem conclusion holds jointly with a nonzero scaled Gaussian
`u₀ ∈ sobolevBallW2 1` (verified via `memSobolevW2_iff_exists_locallyAC`) and an admissible
Rademacher-shifted Fourier observation `rademacherShiftRandomL2Fun (fourierL2 u₀) 1` of strictly
positive variance on `Set.Icc (-1) 1`. -/
theorem derivative_optimalRecovery_joint_witness :
    sobolevOptimalRecoveryError 0 1 1 = derivOptimalErrorFormula 0 1 1 ∧
      sobolevMethodError 0 1 1 (derivOptimalMethod 0 1 1) =
        sobolevOptimalRecoveryError 0 1 1 ∧
      (∃ u₀ ∈ sobolevBallW2 1, u₀ ≠ 0 ∧
        rademacherShiftRandomL2Fun (fourierL2 u₀) 1 ∈
          admissibleRandomL2Funs (fourierL2 u₀) 1 ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          (0 : ℝ≥0∞) < ∫⁻ ω,
            ‖(rademacherShiftRandomL2Fun (fourierL2 u₀) 1).eval ω t -
              (fourierL2 u₀ : ℝ → ℂ) t‖ₑ ^ 2
            ∂(rademacherShiftRandomL2Fun (fourierL2 u₀) 1).prob) := by
  obtain ⟨hE, hm⟩ := derivative_optimalRecovery_theorem (by omega : 0 < 1) zero_lt_one
  let f : ℝ → ℂ := fun t ↦ ((1 / 4 : ℝ) : ℂ) * ((Real.exp (-(t ^ 2)) : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun t ↦ ((1 / 4 : ℝ) : ℂ) * (((-2 * t * Real.exp (-(t ^ 2))) : ℝ) : ℂ)
  have hf_sq_int : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume := by
    have heq : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t : ℝ ↦ (1 / 16 : ℝ) * Real.exp (-2 * t ^ 2) := by
      ext t; dsimp [f]
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      norm_num
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul (1 / 16 : ℝ)
  have hf₂ : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable f volume)).mpr hf_sq_int
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    have hg : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2))) (-2 * t * Real.exp (-(t ^ 2))) t := by
      simpa [neg_mul, mul_comm] using hsq.exp
    simpa [f, f'] using hg.ofReal_comp.const_mul ((1 / 4 : ℝ) : ℂ)
  have hfderiv : deriv f = f' := funext fun t ↦ (hderiv t).deriv
  have hf'_norm_sq : ∀ t : ℝ, ‖f' t‖ ^ 2 = (1 / 4 : ℝ) * (t ^ 2 * Real.exp (-2 * t ^ 2)) := by
    intro t; dsimp [f']
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul]
    norm_num; ring_nf
  have hf'_sq_int : Integrable (fun t : ℝ ↦ ‖f' t‖ ^ 2) volume := by
    simp_rw [hf'_norm_sq]
    exact ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 2)).const_mul (1 / 4 : ℝ)).congr (.of_forall fun t ↦ by simp)
  have hf'₂ : MemLp (iteratedDeriv 1 f) 2 volume := by
    rw [iteratedDeriv_one, hfderiv]
    exact (memLp_two_iff_integrable_sq_norm
      (by fun_prop : AEStronglyMeasurable f' volume)).mpr hf'_sq_int
  have hcd : ContDiff ℝ ((1 : ℕ) - 1) f := by
    simp only [Nat.cast_one, tsub_self, contDiff_zero]; dsimp [f]; fun_prop
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (1 - 1) f) a b := by
    intro a b _
    rw [Nat.sub_self, iteratedDeriv_zero]
    exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by dsimp [f]; fun_prop) countable_empty (fun t _ ↦ hderiv t)
      (Continuous.intervalIntegrable (by dsimp [f']; fun_prop) a b)
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have hu₀_mem : MemSobolevW2 1 u₀ :=
    (memSobolevW2_iff_exists_locallyAC le_rfl u₀).mpr ⟨f, hf₂.coeFn_toLp, hcd, hac, hf'₂⟩
  have hu₀_deriv : (sobolevDerivLp 1 u₀ : ℝ → ℂ) =ᵐ[volume] f' := by
    have h := coeFn_sobolevDerivLp_ae_eq_iteratedDeriv le_rfl hf₂.coeFn_toLp hcd hac hf'₂ 1 le_rfl
    simpa only [iteratedDeriv_one, hfderiv] using h
  have hnorm_sq : ‖sobolevDerivLp 1 u₀‖ ^ 2 ≤ 1 := by
    have hint_deriv : ∫ t : ℝ, ‖(sobolevDerivLp 1 u₀ : ℝ → ℂ) t‖ ^ 2 = ∫ t : ℝ, ‖f' t‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hu₀_deriv] with t ht; rw [ht])
    rw [lp_norm_sq_eq_integral_norm_sq (sobolevDerivLp 1 u₀), hint_deriv]
    have hpt : ∀ t : ℝ, ‖f' t‖ ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (-1 * t ^ 2) := by
      intro t
      have h2 : t ^ 2 * Real.exp (-(t ^ 2)) ≤ 1 := by
        have hexp : t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
        calc
          t ^ 2 * Real.exp (-(t ^ 2)) ≤ Real.exp (t ^ 2) * Real.exp (-(t ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp (-2 * t ^ 2) = Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hf'_norm_sq t, h3]
      calc
        (1 / 4 : ℝ) * (t ^ 2 * (Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2))))
          = (1 / 4 : ℝ) * (t ^ 2 * Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2))) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 * Real.exp (-(t ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by norm_num)
        _ = (1 / 4 : ℝ) * Real.exp (-1 * t ^ 2) := by ring_nf
    have hint_le : ∫ t : ℝ, ‖f' t‖ ^ 2 ≤ ∫ t : ℝ, (1 / 4 : ℝ) * Real.exp (-1 * t ^ 2) :=
      integral_mono hf'_sq_int
        ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (1 / 4 : ℝ)) hpt
    have hgauss : ∫ t : ℝ, (1 / 4 : ℝ) * Real.exp (-1 * t ^ 2) =
        (1 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [integral_const_mul, integral_gaussian 1, div_one]
    have hsqrt_pi : Real.sqrt Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    linarith [hint_le, hgauss, hsqrt_pi]
  have hu₀_ne : u₀ ≠ 0 := by
    intro hzero
    have hae : f =ᵐ[volume] (0 : ℝ → ℂ) := hf₂.coeFn_toLp.symm.trans (by
      change (⇑u₀ : ℝ → ℂ) =ᵐ[volume] 0; rw [hzero]; exact Lp.coeFn_zero ℂ 2 _)
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {t : ℝ | f t ≠ 0} := fun t _ ↦ by
      simp only [Set.mem_ofPred_eq, f]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    exact (by rw [Real.volume_Icc]; positivity : 0 < volume (Set.Icc (-1 : ℝ) 1)).ne'
      (measure_mono_null hsub (ae_iff.mp hae))
  refine ⟨hE, hm, u₀, (mem_sobolevBallW2_iff_sq 1 u₀).mpr ⟨hu₀_mem, hnorm_sq⟩, hu₀_ne,
    rademacherShiftRandomL2Fun_mem_admissible (fourierL2 u₀) 1, fun t ht ↦ ?_⟩
  rw [rademacherShiftRandomL2Fun_var_on_Icc (fourierL2 u₀) 1 ht]; simp

end MainTheoremAndWitness

end Papers.arxiv_2405_11363
