module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Deterministic Hierarchical Size-Structured Population Model

Formalization of the introductory logistic IVP and deterministic hierarchical size-structured
renewal model from Barril, Calsina, and Farkas, *A stochastic population model with hierarchic
size-structure* (`arXiv:2404.14035`), with complete proofs under standard Lean axioms of the
stationary size-at-age formula, the Fubini--Jacobian integral reduction, existence, uniqueness, and
threshold dichotomy of $\bar{b}$, and the stationary size density.

## Main declarations

- Logistic IVP (`\eqref{IVPlogistic}`): `logisticBirthDeathRHS`, `logisticOrbit`,
  `logisticBirthDeathRHS_eq_logistic`, `logisticOrbit_zero`, `hasDerivAt_logisticOrbit`,
  `tendsto_logisticOrbit_atTop`.
- Renewal model (`\eqref{growthSimple}`, `\eqref{scalar2}`, `\eqref{R0eq}`):
  `hierarchicalGrowthRate`, `birthHistorySlice`, `detRenewalRHS`, `basicReproductionNumber`,
  `basicReproductionNumber_linear`.
- Stationary size & reproduction (`\eqref{rational_size1}`, `\eqref{bbarDet}`, `\eqref{sbarForm}`):
  `detStationarySize`, `detRenewalRHS_const`, `detRenewalRHS_const_eq_self_iff`,
  `detReproductionNumber`, `nonneg_of_antitoneOn_tendsto_zero`, `detReproductionNumber_eq_integral`,
  `detReproductionNumber_eq_div_g_zero`.
- Equilibrium dichotomy & size density (`\eqref{sizeDistDet}`): `antitoneOn_detReproductionNumber`,
  `strictAntiOn_detReproductionNumber_of_strictAntiOn`, `continuousOn_detReproductionNumber`,
  `tendsto_detReproductionNumber_atTop_zero`, `tendsto_detReproductionNumber_nhdsGT_zero`,
  `existsUnique_pos_detStationaryBirthRate`, `not_exists_pos_detStationaryBirthRate_of_lt_one`,
  `not_exists_pos_detStationaryBirthRate_of_le_one`, `detStationaryBirthRate`,
  `detStationaryBirthRate_pos`, `detReproductionNumber_detStationaryBirthRate`,
  `detStationaryBirthRate_unique`, `gt_one_of_lt_detStationaryBirthRate`,
  `lt_one_of_detStationaryBirthRate_lt`, `ageDensity`, `detStationarySizeInv`, `detSizeDensity`,
  `hasDerivAt_detStationarySize`, `strictMonoOn_detStationarySize`,
  `bijOn_detStationarySize_Ici`, `detSizeDensity_eq`,
  `existsUnique_pos_detStationaryBirthRate_bevertonHolt`.

## Source correspondence

`new-arxive-BCF-stochastic.tex`: `\label{sec1}`,
`\label{IVPlogistic}`, `\label{growthSimple}`, `\label{scalar2}`, `\label{R0eq}`,
`\label{rational_size1}`, `\label{rationalbirthrate_ImplicitForm}`, `\label{sizeDistDet}`,
`\label{bbarDet}`, `\label{sbarForm}`, and `\label{numericalSection}`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_14035

/-! ### 1. Introductory Logistic Initial Value Problem -/

/-- Right-hand side $\lambda_0 n - (\mu_0 + \alpha n) n$ of the logistic birth-and-death ODE. -/
def logisticBirthDeathRHS (lam₀ mu₀ alpha n : ℝ) : ℝ := lam₀ * n - (mu₀ + alpha * n) * n
lemma logisticBirthDeathRHS_def (lam₀ mu₀ alpha n : ℝ) :
    logisticBirthDeathRHS lam₀ mu₀ alpha n = lam₀ * n - (mu₀ + alpha * n) * n := rfl

/-- For $\alpha \ne 0$ and $\lambda_0 \ne \mu_0$, the birth-and-death vector field coincides with
$r (1 - n / \kappa) n$ where $r = \lambda_0 - \mu_0$ and $\kappa = (\lambda_0 - \mu_0) / \alpha$. -/
theorem logisticBirthDeathRHS_eq_logistic {lam₀ mu₀ alpha : ℝ} (hAlpha : alpha ≠ 0)
    (hLam : lam₀ ≠ mu₀) (n : ℝ) : logisticBirthDeathRHS lam₀ mu₀ alpha n =
      (lam₀ - mu₀) * (1 - n / ((lam₀ - mu₀) / alpha)) * n := by
  have hκ : (lam₀ - mu₀) / alpha ≠ 0 := div_ne_zero (sub_ne_zero.mpr hLam) hAlpha
  have hFactor : (lam₀ - mu₀) * (1 - n / ((lam₀ - mu₀) / alpha)) = (lam₀ - mu₀) - alpha * n := by
    rw [← div_self hκ, ← sub_div, show (lam₀ - mu₀) * (((lam₀ - mu₀) / alpha - n) /
      ((lam₀ - mu₀) / alpha)) = alpha * (((lam₀ - mu₀) / alpha) * (((lam₀ - mu₀) / alpha - n) /
      ((lam₀ - mu₀) / alpha))) by rw [← mul_assoc, mul_div_cancel₀ _ hAlpha],
      mul_div_cancel₀ _ hκ, mul_sub, mul_div_cancel₀ _ hAlpha]
  rw [logisticBirthDeathRHS_def, hFactor]; ring

/-- Explicit solution orbit $n(t) = \kappa / (1 + ((\kappa - n_0) / n_0) e^{-r t})$ of the logistic
initial value problem with $r = \lambda_0 - \mu_0$ and $\kappa = r / \alpha$. -/
noncomputable def logisticOrbit (lam₀ mu₀ alpha n₀ t : ℝ) : ℝ :=
  let r := lam₀ - mu₀; let κ := r / alpha; κ / (1 + ((κ - n₀) / n₀) * Real.exp (-(r * t)))
lemma logisticOrbit_def (lam₀ mu₀ alpha n₀ t : ℝ) : logisticOrbit lam₀ mu₀ alpha n₀ t =
    (let r := lam₀ - mu₀; let κ := r / alpha
     κ / (1 + ((κ - n₀) / n₀) * Real.exp (-(r * t)))) := rfl

private lemma logisticOrbit_denom_pos {lam₀ mu₀ alpha n₀ t : ℝ} (hMu : mu₀ < lam₀)
    (hAlpha : 0 < alpha) (hN₀ : 0 < n₀) (ht : 0 ≤ t) :
    0 < 1 + (((lam₀ - mu₀) / alpha - n₀) / n₀) * Real.exp (-((lam₀ - mu₀) * t)) := by
  have hr : 0 < lam₀ - mu₀ := sub_pos.mpr hMu
  have hexp_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le ht))
  have hn₀_ne : n₀ ≠ 0 := hN₀.ne'
  refine pos_of_mul_pos_right ?_ hN₀.le
  rw [show n₀ * (1 + (((lam₀ - mu₀) / alpha - n₀) / n₀) * Real.exp (-((lam₀ - mu₀) * t))) =
    n₀ * (1 - Real.exp (-((lam₀ - mu₀) * t))) +
      ((lam₀ - mu₀) / alpha) * Real.exp (-((lam₀ - mu₀) * t)) by field_simp [hn₀_ne]; ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hN₀.le (sub_nonneg.mpr hexp_le))
    (mul_pos (div_pos hr hAlpha) (Real.exp_pos _))

/-- At $t = 0$, the logistic orbit attains the initial density $n_0 > 0$. -/
theorem logisticOrbit_zero {lam₀ mu₀ alpha n₀ : ℝ} (hMu : mu₀ < lam₀) (hAlpha : 0 < alpha)
    (hN₀ : 0 < n₀) : logisticOrbit lam₀ mu₀ alpha n₀ 0 = n₀ := by
  have hκ : (lam₀ - mu₀) / alpha ≠ 0 := (div_pos (sub_pos.mpr hMu) hAlpha).ne'
  rw [logisticOrbit_def]; dsimp only
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, ← div_self hN₀.ne', ← add_div,
    add_sub_cancel, div_div_cancel₀ hκ]

/-- For $\mu_0 < \lambda_0$, $\alpha > 0$, and $n_0 > 0$, the logistic orbit satisfies
$n'(t) = \lambda_0 n(t) - (\mu_0 + \alpha n(t)) n(t)$ at every $t \ge 0$. -/
theorem hasDerivAt_logisticOrbit {lam₀ mu₀ alpha n₀ t : ℝ} (hMu : mu₀ < lam₀)
    (hAlpha : 0 < alpha) (hN₀ : 0 < n₀) (ht : 0 ≤ t) :
    HasDerivAt (logisticOrbit lam₀ mu₀ alpha n₀)
      (logisticBirthDeathRHS lam₀ mu₀ alpha (logisticOrbit lam₀ mu₀ alpha n₀ t)) t := by
  set r := lam₀ - mu₀; set κ := r / alpha; set c := (κ - n₀) / n₀
  have hDenNe : 1 + c * Real.exp (-(r * t)) ≠ 0 := (logisticOrbit_denom_pos hMu hAlpha hN₀ ht).ne'
  have hLin : HasDerivAt (fun s : ℝ ↦ -(r * s)) (-r) t := by
    simpa using ((hasDerivAt_id t).const_mul r).fun_neg
  have hDen : HasDerivAt (fun s : ℝ ↦ 1 + c * Real.exp (-(r * s)))
      (c * (Real.exp (-(r * t)) * (-r))) t := by simpa using (hLin.exp.const_mul c).const_add 1
  refine ((hasDerivAt_const t κ).div hDen hDenNe).congr_deriv ?_
  rw [logisticBirthDeathRHS_eq_logistic hAlpha.ne' hMu.ne', logisticOrbit_def]
  set E := Real.exp (-(r * t))
  have hκ_ne : κ ≠ 0 := (div_pos (sub_pos.mpr hMu) hAlpha).ne'
  change (0 * (1 + c * E) - κ * (c * (E * (-r)))) / (1 + c * E) ^ 2 =
    r * (1 - (κ / (1 + c * E)) / κ) * (κ / (1 + c * E))
  field_simp [hDenNe, hκ_ne]; ring

/-- When $\mu_0 < \lambda_0$, $\alpha > 0$, and $n_0 > 0$, the logistic orbit converges as
$t \to \infty$ to $\kappa = (\lambda_0 - \mu_0) / \alpha$. -/
theorem tendsto_logisticOrbit_atTop {lam₀ mu₀ alpha n₀ : ℝ} (hMu : mu₀ < lam₀)
    (hAlpha : 0 < alpha) (hN₀ : 0 < n₀) :
    Tendsto (logisticOrbit lam₀ mu₀ alpha n₀) atTop (𝓝 ((lam₀ - mu₀) / alpha)) := by
  have hExp : Tendsto (fun t : ℝ ↦ Real.exp (-((lam₀ - mu₀) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (sub_pos.mpr hMu) tendsto_id))
  have hDen : Tendsto
      (fun t : ℝ ↦ alpha * n₀ + ((lam₀ - mu₀) - alpha * n₀) * Real.exp (-((lam₀ - mu₀) * t)))
      atTop (𝓝 (alpha * n₀)) := by
    simpa using (hExp.const_mul ((lam₀ - mu₀) - alpha * n₀)).const_add (alpha * n₀)
  have hQuot : Tendsto (fun t : ℝ ↦ ((lam₀ - mu₀) * n₀) /
      (alpha * n₀ + ((lam₀ - mu₀) - alpha * n₀) * Real.exp (-((lam₀ - mu₀) * t))))
      atTop (𝓝 (((lam₀ - mu₀) * n₀) / (alpha * n₀))) :=
    tendsto_const_nhds.div hDen (mul_pos hAlpha hN₀).ne'
  rw [mul_div_mul_right _ _ hN₀.ne'] at hQuot
  refine hQuot.congr fun t ↦ Eq.symm ?_
  rw [logisticOrbit_def]
  dsimp only
  rw [← mul_div_mul_right _ _ (mul_pos hAlpha hN₀).ne']
  congr 1
  · field_simp [hAlpha.ne']
  · field_simp [hAlpha.ne', hN₀.ne']

/-! ### 2. Deterministic Hierarchical Renewal Model -/

/-- Growth rate $g(\int_x^\infty u(t, y)\,\mathrm{d}y)$ under contest competition. -/
noncomputable def hierarchicalGrowthRate (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  g (∫ y in Ioi x, u t y)
@[simp, grind =] lemma hierarchicalGrowthRate_apply (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    hierarchicalGrowthRate g u t x = g (∫ y in Ioi x, u t y) := rfl

/-- Translated birth-rate history slice $b_t(\theta) := b(t + \theta)$. -/
def birthHistorySlice (b : ℝ → ℝ) (t theta : ℝ) : ℝ := b (t + theta)
@[simp, grind =] lemma birthHistorySlice_apply (b : ℝ → ℝ) (t theta : ℝ) :
    birthHistorySlice b t theta = b (t + theta) := rfl

/-- Right-hand side of the deterministic hierarchical renewal equation for the birth rate. -/
noncomputable def detRenewalRHS (β g : ℝ → ℝ) (mu xₘ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), β (xₘ + ∫ tau in (0 : ℝ)..a,
      g (∫ s in Ioi a, Real.exp (-(mu * (tau - a + s))) * birthHistorySlice b t (-s))) *
    Real.exp (-(mu * a)) * birthHistorySlice b t (-a)
lemma detRenewalRHS_def (β g : ℝ → ℝ) (mu xₘ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    detRenewalRHS β g mu xₘ b t = ∫ a in Ioi (0 : ℝ), β (xₘ + ∫ tau in (0 : ℝ)..a,
        g (∫ s in Ioi a, Real.exp (-(mu * (tau - a + s))) * birthHistorySlice b t (-s))) *
      Real.exp (-(mu * a)) * birthHistorySlice b t (-a) := rfl

/-- Basic reproduction number $R_0 := \int_0^\infty \beta(x_m + g(0) a) e^{-\mu a}\,\mathrm{d}a$. -/
noncomputable def basicReproductionNumber (β g : ℝ → ℝ) (mu xₘ : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), β (xₘ + g 0 * a) * Real.exp (-(mu * a))
lemma basicReproductionNumber_def (β g : ℝ → ℝ) (mu xₘ : ℝ) : basicReproductionNumber β g mu xₘ =
    ∫ a in Ioi (0 : ℝ), β (xₘ + g 0 * a) * Real.exp (-(mu * a)) := rfl

/-- For linear fertility $\beta(x) = \beta_0 x$, zero birth size $x_m = 0$, and mortality $\mu > 0$,
the basic reproduction number evaluates to $R_0 = \beta_0 g(0) / \mu^2$. -/
theorem basicReproductionNumber_linear {β₀ mu : ℝ} (g : ℝ → ℝ) (hMu : 0 < mu) :
    basicReproductionNumber (fun x ↦ β₀ * x) g mu 0 = β₀ * g 0 / mu ^ 2 := by
  have hMu_ne : mu ≠ 0 := hMu.ne'
  have hDeriv : ∀ a ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -((mu * s + 1) / mu ^ 2) * Real.exp (-(mu * s)))
        (a * Real.exp (-(mu * a))) a := fun a _ ↦ by
    have hLin : HasDerivAt (fun s : ℝ ↦ -(mu * s)) (-mu) a := by
      simpa using ((hasDerivAt_id a).const_mul mu).fun_neg
    have hPoly : HasDerivAt (fun s : ℝ ↦ -((mu * s + 1) / mu ^ 2)) (-(mu / mu ^ 2)) a := by
      simpa using (((hasDerivAt_id a).const_mul mu).add_const 1 |>.div_const (mu ^ 2)).fun_neg
    exact (hPoly.mul hLin.exp).congr_deriv (by field_simp [hMu_ne]; ring)
  have hScale : Tendsto (fun a : ℝ ↦ mu * a) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hMu tendsto_id
  have hPow : Tendsto (fun a : ℝ ↦ (mu * a) * Real.exp (-(mu * a))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale
  have hExp0 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hScale)
  have hLim : Tendsto (fun s : ℝ ↦ -((mu * s + 1) / mu ^ 2) * Real.exp (-(mu * s)))
      atTop (𝓝 0) := by
    rw [show (fun s : ℝ ↦ -((mu * s + 1) / mu ^ 2) * Real.exp (-(mu * s))) =
      fun a ↦ -((mu ^ 2)⁻¹) * ((mu * a) * Real.exp (-(mu * a)) + Real.exp (-(mu * a))) by
        ext s; ring]
    simpa using (hPow.add hExp0).const_mul (-((mu ^ 2)⁻¹))
  have hInt : (∫ a in Ioi (0 : ℝ), a * Real.exp (-(mu * a))) = 1 / mu ^ 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hDeriv
      (fun _ hs ↦ mul_nonneg (le_of_lt hs) (Real.exp_pos _).le) hLim]; simp
  rw [basicReproductionNumber_def, show (fun a : ℝ ↦ β₀ * (0 + g 0 * a) * Real.exp (-(mu * a))) =
    fun a : ℝ ↦ (β₀ * g 0) * (a * Real.exp (-(mu * a))) by ext a; ring, integral_const_mul, hInt]
  ring

/-! ### 3. Stationary Size-at-Age and Implicit Birth-Rate Equation -/

/-- Stationary size-at-age $\bar{s}_{\mathrm{det}}(a; b) :=
\int_0^a g((b / \mu) e^{-\mu \tau})\,\mathrm{d}\tau$. -/
noncomputable def detStationarySize (g : ℝ → ℝ) (mu b a : ℝ) : ℝ :=
  ∫ tau in (0 : ℝ)..a, g ((b / mu) * Real.exp (-(mu * tau)))
lemma detStationarySize_def (g : ℝ → ℝ) (mu b a : ℝ) :
    detStationarySize g mu b a = ∫ tau in (0 : ℝ)..a, g ((b / mu) * Real.exp (-(mu * tau))) := rfl
@[simp, grind =] lemma detStationarySize_zero (g : ℝ → ℝ) (mu b : ℝ) :
    detStationarySize g mu b 0 = 0 := by simp [detStationarySize_def]

/-- Evaluating the deterministic renewal operator on a constant birth history $b \equiv \bar{b}$
with $\mu > 0$ factors out $\bar{b}$ and reduces the inner integral to `detStationarySize`. -/
theorem detRenewalRHS_const (β g : ℝ → ℝ) {mu : ℝ} (xₘ bBar t : ℝ) (hMu : 0 < mu) :
    detRenewalRHS β g mu xₘ (fun _ ↦ bBar) t =
      bBar * ∫ a in Ioi (0 : ℝ), β (xₘ + detStationarySize g mu bBar a) * Real.exp (-(mu * a)) := by
  have hMu_ne : mu ≠ 0 := hMu.ne'
  have hInner : ∀ a tau : ℝ, (∫ s in Ioi a, Real.exp (-(mu * (tau - a + s))) * bBar) =
      (bBar / mu) * Real.exp (-(mu * tau)) := fun a tau ↦ by
    rw [show (fun s : ℝ ↦ Real.exp (-(mu * (tau - a + s))) * bBar) =
      fun s ↦ (bBar * Real.exp (-(mu * (tau - a)))) * Real.exp (-mu * s) by
        ext s; rw [show -(mu * (tau - a + s)) = -(mu * (tau - a)) + -mu * s by ring, Real.exp_add]
        ring, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hMu) a,
      show bBar * Real.exp (-(mu * (tau - a))) * (-Real.exp (-mu * a) / -mu) =
        (bBar / mu) * (Real.exp (-(mu * (tau - a))) * Real.exp (-mu * a)) by field_simp [hMu_ne],
      ← Real.exp_add, show -(mu * (tau - a)) + -mu * a = -(mu * tau) by ring]
  rw [detRenewalRHS_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  simp only [birthHistorySlice_apply]; simp_rw [hInner a]; rw [← detStationarySize_def]; ring

/-- For $\bar{b} > 0$ and $\mu > 0$, $b \equiv \bar{b}$ is a fixed point of the renewal equation
iff the expected lifetime offspring equals $1$. -/
theorem detRenewalRHS_const_eq_self_iff {β g : ℝ → ℝ} {mu xₘ bBar : ℝ} (t : ℝ)
    (hbBar : 0 < bBar) (hMu : 0 < mu) : detRenewalRHS β g mu xₘ (fun _ ↦ bBar) t = bBar ↔
      1 = ∫ a in Ioi (0 : ℝ), β (xₘ + detStationarySize g mu bBar a) * Real.exp (-(mu * a)) := by
  rw [detRenewalRHS_const β g xₘ bBar t hMu]
  exact ⟨fun h ↦ mul_left_cancel₀ hbBar.ne' (by linarith), fun h ↦ by rw [← h, mul_one]⟩

/-- Expected lifetime offspring $\beta_0 \int_0^\infty \bar{s}_{\mathrm{det}}(a; b) e^{-\mu a}\,
\mathrm{d}a$ for linear fertility $\beta(x) = \beta_0 x$ and $x_m = 0$. -/
noncomputable def detReproductionNumber (β₀ : ℝ) (g : ℝ → ℝ) (mu b : ℝ) : ℝ :=
  β₀ * ∫ a in Ioi (0 : ℝ), detStationarySize g mu b a * Real.exp (-(mu * a))
lemma detReproductionNumber_def (β₀ : ℝ) (g : ℝ → ℝ) (mu b : ℝ) : detReproductionNumber β₀ g mu b =
    β₀ * ∫ a in Ioi (0 : ℝ), detStationarySize g mu b a * Real.exp (-(mu * a)) := rfl

/-- Any function antitone on $[0, \infty)$ tending to $0$ at $+\infty$ is nonnegative on
$[0, \infty)$. -/
theorem nonneg_of_antitoneOn_tendsto_zero {g : ℝ → ℝ} (hAnti : AntitoneOn g (Ici 0))
    (hLim : Tendsto g atTop (𝓝 0)) : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z := fun z hz ↦
  le_of_tendsto_of_tendsto hLim tendsto_const_nhds
    (eventually_atTop.mpr ⟨z, fun _ hw ↦ hAnti hz (hz.trans hw) hw⟩)

private noncomputable def extendAntitoneZero (g : ℝ → ℝ) (z : ℝ) : ℝ := if 0 ≤ z then g z else g 0

private lemma antitone_extendAntitoneZero {g : ℝ → ℝ} (hAnti : AntitoneOn g (Ici 0)) :
    Antitone (extendAntitoneZero g) := fun x y hxy ↦ by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [extendAntitoneZero, hx, hy, ↓reduceIte]
  · exact hAnti hx hy hxy
  · linarith
  · exact hAnti (le_refl 0) hy hy
  · exact le_refl _

private lemma intervalIntegrable_of_antitoneOn_Ici {g : ℝ → ℝ} (hAnti : AntitoneOn g (Ici 0))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : IntervalIntegrable g volume u v :=
  ((antitone_extendAntitoneZero hAnti).intervalIntegrable (μ := volume)).congr fun _ hx ↦ by
    simp [extendAntitoneZero, (le_min hu hv).trans (uIoc_subset_uIcc hx).1]

private lemma integral_le_mul_of_antitoneOn {g : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hAnti : AntitoneOn g (Ici 0)) : (∫ x in u..v, g x) ≤ (v - u) * g u := by
  simpa [smul_eq_mul] using intervalIntegral.integral_mono_on huv
    (intervalIntegrable_of_antitoneOn_Ici hAnti hu (hu.trans huv)) intervalIntegrable_const
    fun x hx ↦ hAnti hu (hu.trans hx.1) hx.1

private lemma mul_le_integral_of_antitoneOn {g : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hAnti : AntitoneOn g (Ici 0)) : (v - u) * g v ≤ ∫ x in u..v, g x := by
  simpa [smul_eq_mul] using intervalIntegral.integral_mono_on huv intervalIntegrable_const
    (intervalIntegrable_of_antitoneOn_Ici hAnti hu (hu.trans huv))
    fun x hx ↦ hAnti (hu.trans hx.1) (hu.trans huv) hx.2

private lemma integral_Ioo_eq_scaled_exp_Ioi (g : ℝ → ℝ) {mu b : ℝ} (hMu : 0 < mu) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..(b / mu), g x) =
      ∫ tau in Ioi (0 : ℝ),
        (b * Real.exp (-(mu * tau))) * g ((b / mu) * Real.exp (-(mu * tau))) := by
  have hbm : 0 < b / mu := div_pos hb hMu
  have hMu_ne : mu ≠ 0 := hMu.ne'; have hbm_ne : b / mu ≠ 0 := hbm.ne'
  have hImg : (fun tau : ℝ ↦ (b / mu) * Real.exp (-(mu * tau))) '' Ioi 0 = Ioo 0 (b / mu) := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]; refine ⟨?_, ?_⟩
    · rintro ⟨tau, htau, rfl⟩
      exact ⟨mul_pos hbm (Real.exp_pos _),
        by nlinarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hMu htau))]⟩
    · rintro ⟨hx0, hxTop⟩
      refine ⟨-Real.log (x / (b / mu)) / mu,
        div_pos (neg_pos.mpr (Real.log_neg (div_pos hx0 hbm) ((div_lt_one hbm).mpr hxTop))) hMu, ?_⟩
      rw [show -(mu * (-Real.log (x / (b / mu)) / mu)) = Real.log (x / (b / mu)) by
        field_simp [hMu_ne], Real.exp_log (div_pos hx0 hbm)]
      field_simp [hbm_ne]
  rw [intervalIntegral.integral_of_le hbm.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hImg]
  have hDeriv : ∀ tau ∈ Ioi (0 : ℝ), HasDerivWithinAt
      (fun s ↦ (b / mu) * Real.exp (-(mu * s))) (-(b * Real.exp (-(mu * tau)))) (Ioi 0) tau :=
    fun tau _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(mu * s)) (-mu) tau := by
        simpa using ((hasDerivAt_id tau).const_mul mu).fun_neg
      exact ((h1.exp.const_mul (b / mu)).congr_deriv (by field_simp [hMu_ne])).hasDerivWithinAt
  have hInj : InjOn (fun tau : ℝ ↦ (b / mu) * Real.exp (-(mu * tau))) (Ioi 0) := fun _ _ _ _ hEq ↦
    mul_left_cancel₀ hMu_ne (neg_inj.mp (Real.exp_injective (mul_left_cancel₀ hbm_ne hEq)))
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj]
  refine setIntegral_congr_fun measurableSet_Ioi fun tau _ ↦ ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hb (Real.exp_pos _))]

/-- Fubini--Jacobian reduction of the deterministic reproduction functional: for $\mu > 0$, $b > 0$,
and any nonnegative antitone growth rate $g$ on $[0, \infty)$,
$\beta_0 \int_0^\infty \bar{s}_{\mathrm{det}}(a; b) e^{-\mu a}\,\mathrm{d}a =
\frac{\beta_0}{\mu b} \int_0^{b / \mu} g(x)\,\mathrm{d}x$. -/
theorem detReproductionNumber_eq_integral (β₀ : ℝ) {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hb : 0 < b) (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z) :
    detReproductionNumber β₀ g mu b = (β₀ / (mu * b)) * ∫ x in (0 : ℝ)..(b / mu), g x := by
  have hbm : 0 < b / mu := div_pos hb hMu
  let h : ℝ → ℝ := fun tau ↦ extendAntitoneZero g ((b / mu) * Real.exp (-(mu * tau)))
  have hh_mono : Monotone h := fun t₁ t₂ ht ↦ antitone_extendAntitoneZero hAnti
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hbm.le)
  have hh_eq : ∀ tau : ℝ, h tau = g ((b / mu) * Real.exp (-(mu * tau))) := fun tau ↦ by
    simp [h, extendAntitoneZero, (mul_pos hbm (Real.exp_pos _)).le]
  have hh_nn : ∀ tau : ℝ, 0 ≤ h tau := fun tau ↦ by
    rw [hh_eq]; exact hNonneg _ (mul_pos hbm (Real.exp_pos _)).le
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 < p.1 then ENNReal.ofReal (h p.2 * Real.exp (-(mu * p.1))) else 0
  have hF_meas : Measurable F := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (ENNReal.measurable_ofReal.comp ((hh_mono.measurable.comp measurable_snd).mul
      (Real.measurable_exp.comp ((measurable_fst.const_mul mu).neg)))) measurable_const
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hTonelli : (∫⁻ a, ∫⁻ tau, F (a, tau) ∂ν ∂ν) = ∫⁻ tau, ∫⁻ a, F (a, tau) ∂ν ∂ν := by
    rw [← lintegral_prod F hF_meas.aemeasurable, ← lintegral_prod_symm _ hF_meas.aemeasurable]
  have hSizeEq : ∀ a ≥ 0, detStationarySize g mu b a = ∫ tau in Ioo 0 a, h tau := fun a ha ↦ by
    rw [detStationarySize_def, intervalIntegral.integral_of_le ha,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun tau _ ↦ (hh_eq tau).symm
  have hContProd : Continuous (fun a : ℝ ↦ detStationarySize g mu b a * Real.exp (-(mu * a))) :=
    ((intervalIntegral.continuous_primitive
      (fun _ _ ↦ hh_mono.intervalIntegrable (μ := volume)) 0).congr fun a ↦
      intervalIntegral.integral_congr fun tau _ ↦ hh_eq tau).mul (by fun_prop)
  have hLHS : (∫ a in Ioi (0 : ℝ), detStationarySize g mu b a * Real.exp (-(mu * a))) =
      ENNReal.toReal (∫⁻ a, ∫⁻ tau, F (a, tau) ∂ν ∂ν) := by
    rw [integral_eq_lintegral_of_nonneg_ae _ hContProd.aestronglyMeasurable]
    · congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      rw [show (fun tau : ℝ ↦ F (a, tau)) =
        (Iio a).indicator (fun tau ↦ ENNReal.ofReal (h tau * Real.exp (-(mu * a)))) by
          ext tau; by_cases hlt : tau < a <;> simp [F, hlt],
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, hSizeEq a ha.le, ← integral_mul_const]
      exact ofReal_integral_eq_lintegral_ofReal
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
          hh_mono.intervalIntegrable).mul_const _)
        (Eventually.of_forall fun tau ↦ mul_nonneg (hh_nn tau) (Real.exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      rw [Pi.zero_apply, hSizeEq a ha.le]
      exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hh_nn _) (Real.exp_pos _).le
  have hRHS : (∫ tau in Ioi (0 : ℝ), h tau * (Real.exp (-(mu * tau)) / mu)) =
      ENNReal.toReal (∫⁻ tau, ∫⁻ a, F (a, tau) ∂ν ∂ν) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun tau ↦
      mul_nonneg (hh_nn tau) (div_pos (Real.exp_pos _) hMu).le)
      (hh_mono.measurable.mul (by fun_prop)).aestronglyMeasurable]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun tau htau ↦ ?_
    rw [show (fun a : ℝ ↦ F (a, tau)) =
      (Ioi tau).indicator (fun a ↦ ENNReal.ofReal (h tau * Real.exp (-(mu * a)))) by
        ext a; by_cases hlt : tau < a <;> simp [F, hlt],
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi htau.le)]
    have hNeg : -mu < 0 := neg_lt_zero.mpr hMu
    have hRew : (fun a : ℝ ↦ h tau * Real.exp (-(mu * a))) =
        fun a : ℝ ↦ h tau * Real.exp (-mu * a) := by ext a; ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal (hRew ▸ (integrableOn_exp_mul_Ioi hNeg tau).const_mul
      (h tau)) (Eventually.of_forall fun a ↦ mul_nonneg (hh_nn tau) (Real.exp_pos _).le),
      hRew, integral_const_mul, integral_exp_mul_Ioi hNeg tau]
    congr 1; have hMu_ne := hMu.ne'; field_simp [hMu_ne]
  rw [detReproductionNumber_def, hLHS, hTonelli, ← hRHS, integral_Ioo_eq_scaled_exp_Ioi g hMu hb]
  have hFactor : (fun tau : ℝ ↦ h tau * (Real.exp (-(mu * tau)) / mu)) = fun tau : ℝ ↦
      (1 / (mu * b)) * ((b * Real.exp (-(mu * tau))) * g ((b / mu) * Real.exp (-(mu * tau)))) := by
    ext tau; rw [hh_eq]; have hMu_ne := hMu.ne'; have hb_ne := hb.ne'; field_simp [hMu_ne, hb_ne]
  rw [hFactor, integral_const_mul]; ring

/-- Normalized $R_0$-factored form of `detReproductionNumber_eq_integral` when $g(0) \ne 0$. -/
theorem detReproductionNumber_eq_div_g_zero (β₀ : ℝ) {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hb : 0 < b) (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z)
    (hg0 : g 0 ≠ 0) : detReproductionNumber β₀ g mu b =
      (β₀ * g 0 / mu ^ 2) * (1 / (b / mu)) * ∫ x in (0 : ℝ)..(b / mu), g x / g 0 := by
  rw [detReproductionNumber_eq_integral β₀ hMu hb hAnti hNonneg, intervalIntegral.integral_div]
  have hMu_ne := hMu.ne'; have hb_ne := hb.ne'; field_simp [hMu_ne, hb_ne, hg0]

/-! ### 4. Monotonicity, Limits, Existence, and Uniqueness of the Stationary Birth Rate -/

private noncomputable def avgIntegral (g : ℝ → ℝ) (L : ℝ) : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, g x
private lemma mul_avgIntegral (g : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) :
    L * avgIntegral g L = ∫ x in (0 : ℝ)..L, g x := by dsimp [avgIntegral]; field_simp [hL]

private lemma detReproductionNumber_eq_avg (β₀ : ℝ) {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hb : 0 < b) (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z) :
    detReproductionNumber β₀ g mu b = (β₀ / mu ^ 2) * avgIntegral g (b / mu) := by
  rw [detReproductionNumber_eq_integral β₀ hMu hb hAnti hNonneg, avgIntegral]
  have hMu_ne := hMu.ne'; have hb_ne := hb.ne'; field_simp [hMu_ne, hb_ne]

private lemma avgIntegral_bounds {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hAnti : AntitoneOn g (Ici 0)) :
    g L ≤ avgIntegral g L ∧ avgIntegral g L ≤ g 0 :=
  ⟨le_of_mul_le_mul_left (by simpa [sub_zero, mul_avgIntegral g hL.ne'] using
      mul_le_integral_of_antitoneOn le_rfl hL.le hAnti) hL,
   le_of_mul_le_mul_left (by simpa [sub_zero, mul_avgIntegral g hL.ne'] using
      integral_le_mul_of_antitoneOn le_rfl hL.le hAnti) hL⟩

private lemma avgIntegral_antitone {g : ℝ → ℝ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hLe : L₁ ≤ L₂)
    (hAnti : AntitoneOn g (Ici 0)) : avgIntegral g L₂ ≤ avgIntegral g L₁ := by
  have hL₂ : 0 < L₂ := hL₁.trans_le hLe
  refine le_of_mul_le_mul_left ?_ hL₂
  linarith [(intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_antitoneOn_Ici hAnti le_rfl hL₁.le)
      (intervalIntegrable_of_antitoneOn_Ici hAnti hL₁.le hL₂.le)).symm,
    (integral_le_mul_of_antitoneOn hL₁.le hLe hAnti).trans
      (mul_le_mul_of_nonneg_left (avgIntegral_bounds hL₁ hAnti).1 (sub_nonneg.mpr hLe)),
    mul_avgIntegral g hL₁.ne', mul_avgIntegral g hL₂.ne',
    show L₁ * avgIntegral g L₁ + (L₂ - L₁) * avgIntegral g L₁ = L₂ * avgIntegral g L₁ by ring]

/-- For $\beta_0 \ge 0$, $\mu > 0$, and nonnegative antitone $g$ on $[0, \infty)$,
`detReproductionNumber β₀ g mu` is antitone on $(0, \infty)$. -/
theorem antitoneOn_detReproductionNumber {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ} (hβ₀ : 0 ≤ β₀)
    (hMu : 0 < mu) (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z) :
    AntitoneOn (detReproductionNumber β₀ g mu) (Ioi 0) := fun b₁ hb₁ b₂ hb₂ hle ↦ by
  rw [detReproductionNumber_eq_avg β₀ hMu hb₁ hAnti hNonneg,
    detReproductionNumber_eq_avg β₀ hMu hb₂ hAnti hNonneg]
  exact mul_le_mul_of_nonneg_left
    (avgIntegral_antitone (div_pos hb₁ hMu) (div_le_div_of_nonneg_right hle hMu.le) hAnti)
    (div_nonneg hβ₀ (sq_nonneg mu))

/-- For $\beta_0 > 0$, $\mu > 0$, and nonnegative strictly antitone $g$ on $[0, \infty)$ (without
assuming continuity), `detReproductionNumber β₀ g mu` is strictly antitone on $(0, \infty)$. -/
theorem strictAntiOn_detReproductionNumber_of_strictAntiOn {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ}
    (hβ₀ : 0 < β₀) (hMu : 0 < mu) (hStrict : StrictAntiOn g (Ici 0))
    (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z) :
    StrictAntiOn (detReproductionNumber β₀ g mu) (Ioi 0) := by
  have hAnti := hStrict.antitoneOn; intro b₁ hb₁ b₂ hb₂ hlt
  rw [detReproductionNumber_eq_avg β₀ hMu hb₁ hAnti hNonneg,
    detReproductionNumber_eq_avg β₀ hMu hb₂ hAnti hNonneg]
  set L₁ := b₁ / mu; set L₂ := b₂ / mu; set m := (L₁ + L₂) / 2
  have hL₁ : 0 < L₁ := div_pos hb₁ hMu; have hLlt : L₁ < L₂ := div_lt_div_of_pos_right hlt hMu
  have hL₂ : 0 < L₂ := hL₁.trans hLlt; have hm₁ : L₁ < m := by dsimp [m]; linarith
  have hm₂ : m < L₂ := by dsimp [m]; linarith
  have hm0 : 0 < m := hL₁.trans hm₁
  have hInt01 := intervalIntegrable_of_antitoneOn_Ici hAnti le_rfl hL₁.le
  have hInt1m := intervalIntegrable_of_antitoneOn_Ici hAnti hL₁.le hm0.le
  have hIntm2 := intervalIntegrable_of_antitoneOn_Ici hAnti hm0.le hL₂.le
  have hSplit : (∫ x in (0 : ℝ)..L₂, g x) =
      (∫ x in (0 : ℝ)..L₁, g x) + (∫ x in L₁..m, g x) + ∫ x in m..L₂, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt01 (hInt1m.trans hIntm2),
      ← intervalIntegral.integral_add_adjacent_intervals hInt1m hIntm2, add_assoc]
  refine mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left ?_ hL₂.le) (div_pos hβ₀ (sq_pos_of_pos hMu))
  linarith [hSplit, integral_le_mul_of_antitoneOn hL₁.le hm₁.le hAnti,
    integral_le_mul_of_antitoneOn hm0.le hm₂.le hAnti,
    mul_lt_mul_of_pos_left (hStrict hL₁.le hm0.le hm₁) (sub_pos.mpr hm₂),
    mul_le_mul_of_nonneg_left (avgIntegral_bounds hL₁ hAnti).1 (sub_pos.mpr hLlt).le,
    mul_avgIntegral g hL₁.ne', mul_avgIntegral g hL₂.ne',
    show (m - L₁) * g L₁ + (L₂ - m) * g L₁ = (L₂ - L₁) * g L₁ by ring,
    show L₁ * avgIntegral g L₁ + (L₂ - L₁) * avgIntegral g L₁ = L₂ * avgIntegral g L₁ by ring]

/-- For $\mu > 0$ and any nonnegative antitone $g$ on $[0, \infty)$, `detReproductionNumber` is
continuous on $(0, \infty)$. -/
theorem continuousOn_detReproductionNumber (β₀ : ℝ) {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z) :
    ContinuousOn (detReproductionNumber β₀ g mu) (Ioi 0) := by
  let g₁ := extendAntitoneZero g
  have hPrim : Continuous (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, g₁ x) :=
    intervalIntegral.continuous_primitive
      (fun _ _ ↦ (antitone_extendAntitoneZero hAnti).intervalIntegrable (μ := volume)) 0
  have hContF : ContinuousOn (fun b ↦ (β₀ / (mu * b)) * ∫ x in (0 : ℝ)..(b / mu), g₁ x) (Ioi 0) :=
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun b hb ↦ mul_ne_zero hMu.ne' (ne_of_gt hb)).mul
      (hPrim.comp (continuous_id.div_const mu)).continuousOn
  refine hContF.congr fun b hb ↦ ?_
  rw [detReproductionNumber_eq_integral β₀ hMu hb hAnti hNonneg]; congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (div_pos hb hMu).le] at hx; simp [g₁, extendAntitoneZero, hx.1]

/-- When $\mu > 0$, $g$ is antitone on $[0, \infty)$, and $g(z) \to 0$ as $z \to \infty$,
`detReproductionNumber β₀ g mu b` tends to $0$ as $b \to \infty$. -/
theorem tendsto_detReproductionNumber_atTop_zero (β₀ : ℝ) {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hLim : Tendsto g atTop (𝓝 0)) :
    Tendsto (detReproductionNumber β₀ g mu) atTop (𝓝 0) := by
  have hNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim
  have hAvgZero : Tendsto (avgIntegral g) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hLim) (ε / 2) (half_pos hε)
    set M := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
    refine ⟨max (M + 1) ((2 * M * g 0 + 1) / (ε / 2)), fun L hL ↦ ?_⟩
    have hLM : M < L := (lt_add_one M).trans_le ((le_max_left _ _).trans hL)
    have hLPos : 0 < L := hM0.trans_lt hLM
    have hSplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_antitoneOn_Ici hAnti le_rfl hM0)
      (intervalIntegrable_of_antitoneOn_Ici hAnti hM0 hLPos.le)).symm
    have hML : (∫ x in M..L, g x) ≤ (L - M) * (ε / 2) := by
      simpa [smul_eq_mul, mul_div_assoc] using intervalIntegral.integral_mono_on hLM.le
        (intervalIntegrable_of_antitoneOn_Ici hAnti hM0 hLPos.le) intervalIntegrable_const
        fun x hx ↦ by
          have hD := hM₀ x ((le_max_left M₀ 0).trans hx.1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg x (hM0.trans hx.1))] at hD; exact hD.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hNonneg L hLPos.le).trans
      (avgIntegral_bounds hLPos hAnti).1)]
    refine lt_of_mul_lt_mul_left ?_ hLPos.le
    nlinarith [hSplit, show (∫ x in (0 : ℝ)..M, g x) ≤ M * g 0 by
      simpa [sub_zero] using integral_le_mul_of_antitoneOn le_rfl hM0 hAnti, hML,
      (div_le_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans hL), mul_avgIntegral g hLPos.ne',
      mul_nonneg hM0 (hNonneg 0 le_rfl), hM0, hε]
  have hScaled : Tendsto (fun b : ℝ ↦ (β₀ / mu ^ 2) * avgIntegral g (b / mu)) atTop (𝓝 0) := by
    simpa using (hAvgZero.comp (Filter.Tendsto.atTop_div_const hMu tendsto_id)).const_mul
      (β₀ / mu ^ 2)
  exact hScaled.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦
    (detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg).symm)

/-- When $\mu > 0$, $g$ is nonnegative and antitone on $[0, \infty)$, and $g$ is right-continuous
at $0$, `detReproductionNumber β₀ g mu b` tends to $R_0 = \beta_0 g(0) / \mu^2$ as $b \to 0^+$. -/
theorem tendsto_detReproductionNumber_nhdsGT_zero (β₀ : ℝ) {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hNonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ g z)
    (hCont0 : ContinuousWithinAt g (Ici 0) 0) :
    Tendsto (detReproductionNumber β₀ g mu) (𝓝[>] 0) (𝓝 (β₀ * g 0 / mu ^ 2)) := by
  have hLim0 : Tendsto (fun b : ℝ ↦ b / mu) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_div] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      ((continuous_id.div_const mu).tendsto 0)
  have hScale0 : Tendsto (fun b : ℝ ↦ b / mu) (𝓝[>] 0) (𝓝[≥] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hLim0, by filter_upwards [self_mem_nhdsWithin] with b hb; exact (div_pos hb hMu).le⟩
  have hAvgLim : Tendsto (fun b : ℝ ↦ avgIntegral g (b / mu)) (𝓝[>] 0) (𝓝 (g 0)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hCont0.tendsto.comp hScale0) tendsto_const_nhds
      (by filter_upwards [self_mem_nhdsWithin] with b hb
          exact (avgIntegral_bounds (div_pos hb hMu) hAnti).1)
      (by filter_upwards [self_mem_nhdsWithin] with b hb
          exact (avgIntegral_bounds (div_pos hb hMu) hAnti).2)
  have hMulLim : Tendsto (fun b : ℝ ↦ (β₀ / mu ^ 2) * avgIntegral g (b / mu))
      (𝓝[>] 0) (𝓝 (β₀ * g 0 / mu ^ 2)) := by
    rw [show β₀ * g 0 / mu ^ 2 = (β₀ / mu ^ 2) * g 0 by ring]; exact hAvgLim.const_mul (β₀ / mu ^ 2)
  exact hMulLim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg).symm)

private lemma avgIntegral_strict_drop_of_lt_g_zero {g : ℝ → ℝ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hLt : L₁ < L₂) (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hAvgLt : avgIntegral g L₁ < g 0) : avgIntegral g L₂ < avgIntegral g L₁ := by
  have hL₂ : 0 < L₂ := hL₁.trans hLt
  have hgL₁_lt : g L₁ < g 0 := (avgIntegral_bounds hL₁ hAnti).1.trans_lt hAvgLt
  set m := (g 0 + g L₁) / 2
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hCont0 ((g 0 - g L₁) / 2) (by linarith)
  set δ := min (L₁ / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hL₁) (half_pos hr_pos)
  have hδ_lt_L₁ : δ < L₁ := (min_le_left _ _).trans_lt (half_lt_self hL₁)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hInt0δ := intervalIntegrable_of_antitoneOn_Ici hAnti (le_refl 0) hδ_pos.le
  have hIntδL₁ := intervalIntegrable_of_antitoneOn_Ici hAnti hδ_pos.le hL₁.le
  have hPart1 : δ * m ≤ ∫ x in (0 : ℝ)..δ, g x := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
      hInt0δ fun x hx ↦ by
        have hDist := hr hx.1 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hδ_lt_r)
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hDist)).1, show m = (g 0 + g L₁) / 2 from rfl]
  have hgL₁_lt_avg : g L₁ < avgIntegral g L₁ := lt_of_mul_lt_mul_left
    (by linarith [(intervalIntegral.integral_add_adjacent_intervals hInt0δ hIntδL₁).symm, hPart1,
      mul_le_integral_of_antitoneOn hδ_pos.le hδ_lt_L₁.le hAnti,
      mul_lt_mul_of_pos_left (show g L₁ < m by dsimp [m]; linarith) hδ_pos,
      mul_avgIntegral g hL₁.ne', show δ * g L₁ + (L₁ - δ) * g L₁ = L₁ * g L₁ by ring]) hL₁.le
  refine lt_of_mul_lt_mul_left ?_ hL₂.le
  linarith [(intervalIntegral.integral_add_adjacent_intervals (hInt0δ.trans hIntδL₁)
      (intervalIntegrable_of_antitoneOn_Ici hAnti hL₁.le hL₂.le)).symm,
    integral_le_mul_of_antitoneOn hL₁.le hLt.le hAnti,
    mul_lt_mul_of_pos_left hgL₁_lt_avg (sub_pos.mpr hLt), mul_avgIntegral g hL₁.ne',
    mul_avgIntegral g hL₂.ne',
    show L₁ * avgIntegral g L₁ + (L₂ - L₁) * avgIntegral g L₁ = L₂ * avgIntegral g L₁ by ring]

private lemma strict_cmp_at_unit_root {β₀ : ℝ} {g : ℝ → ℝ} {mu bRoot b : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) (hbRoot : 0 < bRoot)
    (hRoot : detReproductionNumber β₀ g mu bRoot = 1) :
    (0 < b → b < bRoot → 1 < detReproductionNumber β₀ g mu b) ∧
      (bRoot < b → detReproductionNumber β₀ g mu b < 1) := by
  have hNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim
  have hMuSq : 0 < mu ^ 2 := sq_pos_of_pos hMu
  have hProdPos : mu ^ 2 < β₀ * g 0 := by linarith [(lt_div_iff₀ hMuSq).mp hR₀]
  have hβ₀_pos : 0 < β₀ := by
    rcases (hNonneg 0 (le_refl 0)).eq_or_lt with hg0_eq | hg0_pos
    · exfalso; rw [← hg0_eq, mul_zero] at hProdPos; linarith
    · exact pos_of_mul_pos_left (hMuSq.trans hProdPos) hg0_pos.le
  have hCoefPos : 0 < β₀ / mu ^ 2 := div_pos hβ₀_pos hMuSq
  have hRootAvgLt : avgIntegral g (bRoot / mu) < g 0 := lt_of_mul_lt_mul_left
    (by linarith [hRoot, detReproductionNumber_eq_avg β₀ hMu hbRoot hAnti hNonneg, hR₀,
      show (β₀ / mu ^ 2) * g 0 = β₀ * g 0 / mu ^ 2 by ring]) hCoefPos.le
  refine ⟨fun hb hLt ↦ ?_, fun hGt ↦ ?_⟩
  · have hLb : 0 < b / mu := div_pos hb hMu
    rcases (avgIntegral_bounds hLb hAnti).2.eq_or_lt with hEqG0 | hLtG0
    · rw [detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg, hEqG0]
      linarith [show (β₀ / mu ^ 2) * g 0 = β₀ * g 0 / mu ^ 2 by ring]
    · rw [← hRoot, detReproductionNumber_eq_avg β₀ hMu hbRoot hAnti hNonneg,
        detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg]
      exact mul_lt_mul_of_pos_left (avgIntegral_strict_drop_of_lt_g_zero hLb
        (div_lt_div_of_pos_right hLt hMu) hAnti hCont0 hLtG0) hCoefPos
  · have hb : 0 < b := hbRoot.trans hGt
    rw [← hRoot, detReproductionNumber_eq_avg β₀ hMu hbRoot hAnti hNonneg,
      detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg]
    exact mul_lt_mul_of_pos_left (avgIntegral_strict_drop_of_lt_g_zero (div_pos hbRoot hMu)
      (div_lt_div_of_pos_right hGt hMu) hAnti hCont0 hRootAvgLt) hCoefPos

/-- Existence and uniqueness of $\bar{b} > 0$ when $R_0 = \beta_0 g(0) / \mu^2 > 1$. -/
theorem existsUnique_pos_detStationaryBirthRate {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) :
    ∃! b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1 := by
  have hNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_detReproductionNumber_nhdsGT_zero β₀ hMu hAnti hNonneg hCont0).eventually
      (Ioi_mem_nhds hR₀)))
  set b₁ := δ / 2; have hb₁_pos : 0 < b₁ := half_pos hδ_pos
  have hb₁_gt : 1 < detReproductionNumber β₀ g mu b₁ :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hb₁_pos]; exact half_lt_self hδ_pos) hb₁_pos
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_detReproductionNumber_atTop_zero β₀ hMu hAnti hLim).eventually
      (Iio_mem_nhds zero_lt_one))
  set b₂ := max (b₁ + 1) B; have hb₁₂ : b₁ ≤ b₂ := (lt_add_one b₁).le.trans (le_max_left _ _)
  obtain ⟨bRoot, hbRootIcc, hRootEq⟩ := intermediate_value_Icc' hb₁₂
    ((continuousOn_detReproductionNumber β₀ hMu hAnti hNonneg).mono
      fun _ hx ↦ hb₁_pos.trans_le hx.1) ⟨(hB b₂ (le_max_right _ _)).le, hb₁_gt.le⟩
  have hbRootPos : 0 < bRoot := hb₁_pos.trans_le hbRootIcc.1
  refine ⟨bRoot, ⟨hbRootPos, hRootEq⟩, fun b ⟨hbPos, hbEq⟩ ↦ ?_⟩
  have hCmp := strict_cmp_at_unit_root (b := b) hMu hAnti hCont0 hLim hR₀ hbRootPos hRootEq
  rcases lt_trichotomy b bRoot with hLt | rfl | hGt
  · linarith [hCmp.1 hbPos hLt]
  · rfl
  · linarith [hCmp.2 hGt]

/-- Subcritical non-existence under weak monotonicity when $R_0 = \beta_0 g(0) / \mu^2 < 1$. -/
theorem not_exists_pos_detStationaryBirthRate_of_lt_one {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ}
    (hMu : 0 < mu) (hAnti : AntitoneOn g (Ici 0)) (hLim : Tendsto g atTop (𝓝 0))
    (hR₀ : β₀ * g 0 / mu ^ 2 < 1) : ¬ ∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1 := by
  have hNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim; rintro ⟨b, hb, hEq⟩
  rw [detReproductionNumber_eq_avg β₀ hMu hb hAnti hNonneg] at hEq
  have hBounds := avgIntegral_bounds (div_pos hb hMu) hAnti
  rcases le_or_gt β₀ 0 with hβ_le | hβ_pos
  · linarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hβ_le (sq_nonneg mu))
      ((hNonneg _ (div_pos hb hMu).le).trans hBounds.1)]
  · linarith [mul_le_mul_of_nonneg_left hBounds.2 (div_pos hβ_pos (sq_pos_of_pos hMu)).le,
      show (β₀ / mu ^ 2) * g 0 = β₀ * g 0 / mu ^ 2 by ring]

/-- Subcritical and critical non-existence under `StrictAntiOn g (Ici 0)` when $R_0 \le 1$. -/
theorem not_exists_pos_detStationaryBirthRate_of_le_one {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ}
    (hMu : 0 < mu) (hStrict : StrictAntiOn g (Ici 0)) (hLim : Tendsto g atTop (𝓝 0))
    (hR₀ : β₀ * g 0 / mu ^ 2 ≤ 1) : ¬ ∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1 := by
  have hAnti := hStrict.antitoneOn; have hNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim
  rcases le_or_gt β₀ 0 with hβ_le | hβ_pos
  · exact not_exists_pos_detStationaryBirthRate_of_lt_one hMu hAnti hLim (lt_of_le_of_lt
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hβ_le (hNonneg 0 le_rfl))
        (sq_nonneg mu)) zero_lt_one)
  · rintro ⟨b, hb, hEq⟩
    have hStrictB := strictAntiOn_detReproductionNumber_of_strictAntiOn hβ_pos hMu hStrict hNonneg
      (show (b / 2) ∈ Ioi 0 from half_pos hb) hb (half_lt_self hb)
    rw [hEq, detReproductionNumber_eq_avg β₀ hMu (half_pos hb) hAnti hNonneg] at hStrictB
    linarith [mul_le_mul_of_nonneg_left (avgIntegral_bounds (div_pos (half_pos hb) hMu) hAnti).2
      (div_pos hβ_pos (sq_pos_of_pos hMu)).le,
      show (β₀ / mu ^ 2) * g 0 = β₀ * g 0 / mu ^ 2 by ring]

/-- Deterministic stationary birth rate $\bar{b}$: the unique positive root of
`detReproductionNumber β₀ g mu b = 1` when one exists, and $0$ otherwise. -/
noncomputable def detStationaryBirthRate (β₀ : ℝ) (g : ℝ → ℝ) (mu : ℝ) : ℝ := by
  classical
  exact if h : ∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1 then Classical.choose h else 0
lemma detStationaryBirthRate_def (β₀ : ℝ) (g : ℝ → ℝ) (mu : ℝ)
    [Decidable (∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1)] :
    detStationaryBirthRate β₀ g mu = if h : ∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1
      then Classical.choose h else 0 := by unfold detStationaryBirthRate; congr!

private lemma detStationaryBirthRate_spec {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) :
    0 < detStationaryBirthRate β₀ g mu ∧
      detReproductionNumber β₀ g mu (detStationaryBirthRate β₀ g mu) = 1 := by
  classical
  have hEx := (existsUnique_pos_detStationaryBirthRate hMu hAnti hCont0 hLim hR₀).exists
  rw [detStationaryBirthRate_def]; simp only [hEx, ↓reduceDIte]; exact Classical.choose_spec hEx

/-- When $R_0 = \beta_0 g(0) / \mu^2 > 1$, `detStationaryBirthRate β₀ g mu` is strictly positive. -/
theorem detStationaryBirthRate_pos {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) :
    0 < detStationaryBirthRate β₀ g mu := (detStationaryBirthRate_spec hMu hAnti hCont0 hLim hR₀).1

/-- When $R_0 > 1$, `detStationaryBirthRate` solves `detReproductionNumber β₀ g mu b = 1`. -/
theorem detReproductionNumber_detStationaryBirthRate {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) :
    detReproductionNumber β₀ g mu (detStationaryBirthRate β₀ g mu) = 1 :=
  (detStationaryBirthRate_spec hMu hAnti hCont0 hLim hR₀).2

/-- When $R_0 > 1$, any $b > 0$ solving `detReproductionNumber β₀ g mu b = 1` equals $\bar{b}$. -/
theorem detStationaryBirthRate_unique {β₀ : ℝ} {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) (hb : 0 < b)
    (hEq : detReproductionNumber β₀ g mu b = 1) : b = detStationaryBirthRate β₀ g mu :=
  (existsUnique_pos_detStationaryBirthRate hMu hAnti hCont0 hLim hR₀).unique ⟨hb, hEq⟩
    (detStationaryBirthRate_spec hMu hAnti hCont0 hLim hR₀)

/-- Below the stationary birth rate ($0 < b < \bar{b}$), the reproduction number exceeds $1$. -/
theorem gt_one_of_lt_detStationaryBirthRate {β₀ : ℝ} {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) (hb : 0 < b)
    (hLt : b < detStationaryBirthRate β₀ g mu) : 1 < detReproductionNumber β₀ g mu b := by
  have hSpec := detStationaryBirthRate_spec hMu hAnti hCont0 hLim hR₀
  exact (strict_cmp_at_unit_root hMu hAnti hCont0 hLim hR₀ hSpec.1 hSpec.2).1 hb hLt

/-- Above the stationary birth rate ($b > \bar{b}$), the reproduction number is less than $1$. -/
theorem lt_one_of_detStationaryBirthRate_lt {β₀ : ℝ} {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu)
    (hAnti : AntitoneOn g (Ici 0)) (hCont0 : ContinuousWithinAt g (Ici 0) 0)
    (hLim : Tendsto g atTop (𝓝 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2)
    (hGt : detStationaryBirthRate β₀ g mu < b) : detReproductionNumber β₀ g mu b < 1 := by
  have hSpec := detStationaryBirthRate_spec hMu hAnti hCont0 hLim hR₀
  exact (strict_cmp_at_unit_root hMu hAnti hCont0 hLim hR₀ hSpec.1 hSpec.2).2 hGt

/-! ### 5. Deterministic Stationary Size Distribution -/

/-- Exponential survival age density $\nu(a) = \mu e^{-\mu a}$ on $[0, \infty)$ ($0$ on
$(-\infty, 0)$). -/
noncomputable def ageDensity (mu a : ℝ) : ℝ := if 0 ≤ a then mu * Real.exp (-(mu * a)) else 0
lemma ageDensity_def (mu a : ℝ) :
    ageDensity mu a = if 0 ≤ a then mu * Real.exp (-(mu * a)) else 0 := rfl
@[simp, grind =] lemma ageDensity_of_nonneg {mu a : ℝ} (ha : 0 ≤ a) :
    ageDensity mu a = mu * Real.exp (-(mu * a)) := by simp [ageDensity_def, ha]
@[simp, grind =] lemma ageDensity_of_neg {mu a : ℝ} (ha : a < 0) : ageDensity mu a = 0 := by
  simp [ageDensity_def, not_le.mpr ha]

/-- Inverse stationary size-at-age map $\bar{s}_{\mathrm{det}}^{-1}(\cdot; b)$ on $[0, \infty)$. -/
noncomputable def detStationarySizeInv (g : ℝ → ℝ) (mu b x : ℝ) : ℝ :=
  Function.invFunOn (detStationarySize g mu b) (Ici 0) x
lemma detStationarySizeInv_def (g : ℝ → ℝ) (mu b x : ℝ) :
    detStationarySizeInv g mu b x = Function.invFunOn (detStationarySize g mu b) (Ici 0) x := rfl

/-- Stationary size density $\bar{u}(x) = (b / \mu) \nu(\bar{s}_{\mathrm{det}}^{-1}(x; b))
(\bar{s}_{\mathrm{det}}^{-1})'(x; b)$. -/
noncomputable def detSizeDensity (g : ℝ → ℝ) (mu b x : ℝ) : ℝ :=
  (b / mu) * ageDensity mu (detStationarySizeInv g mu b x) * deriv (detStationarySizeInv g mu b) x
lemma detSizeDensity_def (g : ℝ → ℝ) (mu b x : ℝ) :
    detSizeDensity g mu b x = (b / mu) * ageDensity mu (detStationarySizeInv g mu b x) *
      deriv (detStationarySizeInv g mu b) x := rfl

/-- When $\mu > 0$, $b > 0$, and $g$ is continuous on $[0, \infty)$, `detStationarySize g mu b` has
derivative $g((b / \mu) e^{-\mu a})$ at every $a \in \mathbb{R}$. -/
theorem hasDerivAt_detStationarySize {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu) (hb : 0 < b)
    (hCont : ContinuousOn g (Ici 0)) (a : ℝ) :
    HasDerivAt (detStationarySize g mu b) (g ((b / mu) * Real.exp (-(mu * a)))) a := by
  have hContF : Continuous (fun tau : ℝ ↦ g ((b / mu) * Real.exp (-(mu * tau)))) :=
    hCont.comp_continuous (by fun_prop) fun tau ↦ (mul_pos (div_pos hb hMu) (Real.exp_pos _)).le
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hContF.intervalIntegrable 0 a)
    hContF.aestronglyMeasurable.stronglyMeasurableAtFilter hContF.continuousAt).hasDerivAt

/-- When $\mu > 0$, $b > 0$, and $g$ is continuous and strictly positive on $[0, \infty)$,
`detStationarySize g mu b` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_detStationarySize {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu) (hb : 0 < b)
    (hCont : ContinuousOn g (Ici 0)) (hPos : ∀ z : ℝ, 0 ≤ z → 0 < g z) :
    StrictMonoOn (detStationarySize g mu b) (Ici 0) := by
  have hDiff : Differentiable ℝ (detStationarySize g mu b) := fun a ↦
    (hasDerivAt_detStationarySize hMu hb hCont a).differentiableAt
  refine (strictMono_of_deriv_pos (f := detStationarySize g mu b) fun a ↦ ?_).strictMonoOn (Ici 0)
  rw [(hasDerivAt_detStationarySize hMu hb hCont a).deriv]
  exact hPos _ (mul_pos (div_pos hb hMu) (Real.exp_pos _)).le

/-- When $\mu > 0$, $b > 0$, and $g$ is continuous, antitone, and strictly positive on
$[0, \infty)$, `detStationarySize g mu b` maps $[0, \infty)$ bijectively onto $[0, \infty)$. -/
theorem bijOn_detStationarySize_Ici {g : ℝ → ℝ} {mu b : ℝ} (hMu : 0 < mu) (hb : 0 < b)
    (hCont : ContinuousOn g (Ici 0)) (hAnti : AntitoneOn g (Ici 0))
    (hPos : ∀ z : ℝ, 0 ≤ z → 0 < g z) : BijOn (detStationarySize g mu b) (Ici 0) (Ici 0) := by
  have hSM := strictMonoOn_detStationarySize hMu hb hCont hPos
  refine ⟨fun a ha ↦ by simpa [detStationarySize_zero] using hSM.monotoneOn (le_refl 0) ha ha,
    hSM.injOn, fun x hx ↦ ?_⟩
  have hbm : 0 < b / mu := div_pos hb hMu; have hg_bm : 0 < g (b / mu) := hPos (b / mu) hbm.le
  set A := x / g (b / mu) + 1; have hA0 : 0 ≤ A := add_nonneg (div_nonneg hx hg_bm.le) zero_le_one
  have hContF : Continuous (fun tau : ℝ ↦ g ((b / mu) * Real.exp (-(mu * tau)))) :=
    hCont.comp_continuous (by fun_prop) fun tau ↦ (mul_pos hbm (Real.exp_pos _)).le
  have hGrow : A * g (b / mu) ≤ detStationarySize g mu b A := by
    rw [detStationarySize_def]
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hA0 intervalIntegrable_const
      (hContF.intervalIntegrable (μ := volume) 0 A) fun tau htau ↦
        hAnti (mul_pos hbm (Real.exp_pos _)).le hbm.le (by
          nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hMu.le htau.1))])
  obtain ⟨a, haIcc, haEq⟩ := intermediate_value_Icc hA0
    (fun a _ ↦ (hasDerivAt_detStationarySize hMu hb hCont a).continuousAt.continuousWithinAt)
    ⟨by simpa [detStationarySize_zero] using hx,
     (by dsimp [A]; rw [add_mul, div_mul_cancel₀ _ hg_bm.ne', one_mul]; linarith :
       x ≤ A * g (b / mu)).trans hGrow⟩
  exact ⟨a, haIcc.1, haEq⟩

/-- Explicit evaluation of the stationary size density for $x > 0$:
$\bar{u}(x) = b e^{-\mu \bar{s}_{\mathrm{det}}^{-1}(x; b)} /
g((b / \mu) e^{-\mu \bar{s}_{\mathrm{det}}^{-1}(x; b)})$. -/
theorem detSizeDensity_eq {g : ℝ → ℝ} {mu b x : ℝ} (hMu : 0 < mu) (hb : 0 < b)
    (hCont : ContinuousOn g (Ici 0)) (hAnti : AntitoneOn g (Ici 0))
    (hPos : ∀ z : ℝ, 0 ≤ z → 0 < g z) (hx : 0 < x) : detSizeDensity g mu b x =
      b * Real.exp (-(mu * detStationarySizeInv g mu b x)) /
        g ((b / mu) * Real.exp (-(mu * detStationarySizeInv g mu b x))) := by
  have hBij := bijOn_detStationarySize_Ici hMu hb hCont hAnti hPos
  have hInv := hBij.invOn_invFunOn; have hSM := strictMonoOn_detStationarySize hMu hb hCont hPos
  set s := detStationarySize g mu b; set sInv := detStationarySizeInv g mu b
  have ha₀_mem : sInv x ∈ Ici (0 : ℝ) := hBij.surjOn.mapsTo_invFunOn hx.le
  have hs_a₀ : s (sInv x) = x := hInv.2 hx.le; have hs0 : s 0 = 0 := detStationarySize_zero g mu b
  have ha₀_pos : 0 < sInv x := by
    rcases (mem_Ici.mp ha₀_mem).eq_or_lt with hEq0 | hPosA
    · exfalso; rw [← hEq0, hs0] at hs_a₀; linarith
    · exact hPosA
  have hContInv : ContinuousAt sInv x := by
    rw [ContinuousAt, tendsto_order]; refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · have hLo : s (max l 0) < x :=
        (hSM (le_max_right l 0) ha₀_mem (max_lt hl ha₀_pos)).trans_eq hs_a₀
      have hLo0 : 0 ≤ s (max l 0) := by
        simpa [hs0] using hSM.monotoneOn (le_refl 0) (le_max_right l 0) (le_max_right l 0)
      filter_upwards [Ioi_mem_nhds hLo] with y hy
      have hy0 : 0 ≤ y := hLo0.trans (le_of_lt hy); refine (le_max_left l 0).trans_lt ?_
      by_contra hNot; push Not at hNot
      linarith [hSM.monotoneOn (hBij.surjOn.mapsTo_invFunOn hy0) (le_max_right l 0) hNot,
        hInv.2 hy0, mem_Ioi.mp hy]
    · filter_upwards [Ioo_mem_nhds hx (hs_a₀.symm.trans_lt (hSM ha₀_mem (ha₀_pos.trans hu).le hu))]
        with y hy
      by_contra hNot; push Not at hNot
      linarith [hSM.monotoneOn (ha₀_pos.trans hu).le (hBij.surjOn.mapsTo_invFunOn hy.1.le) hNot,
        hInv.2 hy.1.le, hy.2]
  have hg_pos : 0 < g ((b / mu) * Real.exp (-(mu * sInv x))) :=
    hPos _ (mul_pos (div_pos hb hMu) (Real.exp_pos _)).le
  have hDerivInv := HasDerivAt.of_local_left_inverse hContInv
    (hasDerivAt_detStationarySize hMu hb hCont (sInv x)) hg_pos.ne'
    (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact hInv.2 (le_of_lt hy))
  rw [detSizeDensity_def, ageDensity_of_nonneg ha₀_pos.le, hDerivInv.deriv]
  have hMu_ne := hMu.ne'; have hg_ne := hg_pos.ne'; field_simp [hMu_ne, hg_ne]

/-- Concrete instantiation on the Beverton--Holt growth rate $g(z) = g_0 / (1 + z / z_0)$ for
$g_0, z_0, \mu > 0$ and $\beta_0 g_0 / \mu^2 > 1$. -/
theorem existsUnique_pos_detStationaryBirthRate_bevertonHolt {β₀ g₀ z₀ mu : ℝ} (hg₀ : 0 < g₀)
    (hz₀ : 0 < z₀) (hMu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) :
    StrictAntiOn (fun z : ℝ ↦ g₀ / (1 + z / z₀)) (Ici 0) ∧
      ContinuousOn (fun z : ℝ ↦ g₀ / (1 + z / z₀)) (Ici 0) ∧ (∀ z ≥ 0, 0 < g₀ / (1 + z / z₀)) ∧
      (∃! b : ℝ, 0 < b ∧ detReproductionNumber β₀ (fun z : ℝ ↦ g₀ / (1 + z / z₀)) mu b = 1) := by
  have hDen : ∀ z : ℝ, 0 ≤ z → 0 < 1 + z / z₀ := fun z hz ↦ by positivity
  have hStrict : StrictAntiOn (fun z : ℝ ↦ g₀ / (1 + z / z₀)) (Ici 0) := fun x hx _ _ hxy ↦
    div_lt_div_of_pos_left hg₀ (hDen x hx) (by linarith [div_lt_div_of_pos_right hxy hz₀])
  have hCont : ContinuousOn (fun z : ℝ ↦ g₀ / (1 + z / z₀)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.div_const z₀))
      fun z hz ↦ (hDen z hz).ne'
  exact ⟨hStrict, hCont, fun z hz ↦ div_pos hg₀ (hDen z hz), existsUnique_pos_detStationaryBirthRate
    hMu hStrict.antitoneOn (hCont 0 le_rfl) (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (Filter.Tendsto.atTop_div_const hz₀ tendsto_id)))
    (by simpa using hR₀)⟩

end Papers.arxiv_2404_14035
