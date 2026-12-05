module

/- Source paper attribution (adapted work):
Title: Time-fractional Allen-Cahn equations versus powers of the mean curvature
Authors: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
Source: arXiv:2402.05250v2 (2024-03-28), https://arxiv.org/abs/2402.05250
Copyright: Copyright (c) 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Standing-Wave Profile, Structural Constants, and Super-Polynomial Scale

Formalization of the bistable nonlinearity $f(u) = u - u^3$, the explicit standing-wave solution
$\gamma(x) = \tanh(x / \sqrt{2})$ of $\gamma'' + f(\gamma) = 0$, the structural integral
constant $c_\alpha = \int_{-\infty}^0 \gamma'(\sigma) |\sigma|^{-\alpha}\,d\sigma$ and speed
constant $C_\alpha = ((n - 1)\gamma'(0) / c_\alpha)^{1/\alpha}$, and the super-polynomially
small error class $\mathcal{R}_\varepsilon = O(\varepsilon^k)$ ($\forall k \in \mathbb{N}$) as
$\varepsilon \to 0^+$.

## Main declarations

- `Papers.arxiv_2402_05250.allenCahnNonlin`: the cubic bistable nonlinearity $f(u) = u - u^3$,
  with `allenCahnNonlin_def`, `allenCahnNonlin_zero`, and `allenCahnNonlin_neg`.
- `Papers.arxiv_2402_05250.standingWave`: the standing wave $\gamma(x) = \tanh(x / \sqrt{2})$,
  with monotonicity, range `(-1, 1)`, limits at `±∞`, smoothness `contDiff_standingWave`,
  derivatives, second-order ODE `standingWave_ode`, and exponential decay bounds
  `deriv_standingWave_le_exp` and `deriv_standingWave_le_exp_div_sqrt`.
- `Papers.arxiv_2402_05250.structuralConstantC`: the structural integral constant $c_\alpha$
  with integrability (`integrableOn_deriv_standingWave_mul_rpow`,
  `integrableOn_deriv_standingWave_div_rpow`) and positivity (`structuralConstantC_pos`) for
  $\alpha < 1$.
- `Papers.arxiv_2402_05250.structuralSpeedConstant`: the speed constant $C_\alpha$ with
  positivity (`structuralSpeedConstant_pos`) and power identity
  (`structuralSpeedConstant_rpow_alpha`).
- `Papers.arxiv_2402_05250.IsSuperPolySmall`: predicate capturing $\mathcal{R}_\varepsilon$
  scales as $\varepsilon \to 0^+$, closure laws, exponential-scale bound
  `isSuperPolySmall_exp_neg_rpow_inv`, and scaled standing-wave derivative estimates
  `standingWave_deriv_at_eq` and `isSuperPolySmall_standingWave_deriv_scale`.

## Source correspondence

* `main.tex` (`arXiv:2402.05250v2`, 2024-03-28):
  - Bistable nonlinearity $f(u) = u - u^3$ (line 131): `allenCahnNonlin`.
  - Standing wave Eqs. (1.2)–(1.3): `standingWave`, `standingWave_zero`,
    `standingWave_strictMono`, `standingWave_mem_Icc`, `tendsto_standingWave_atTop`,
    `tendsto_standingWave_atBot`, `standingWave_ode`.
  - Structural constants Eq. (1.4): `structuralConstantC`, `structuralSpeedConstant`.
  - Super-polynomial remainder Eq. (2.3): `IsSuperPolySmall`, `standingWave_deriv_at_eq`,
    `isSuperPolySmall_standingWave_deriv_scale`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_05250

section NonlinearityAndStandingWave

/-- The cubic bistable Allen-Cahn nonlinearity $f(u) = u - u^3$. -/
def allenCahnNonlin (u : ℝ) : ℝ := u - u ^ 3

/-- Unfolding identity for `Papers.arxiv_2402_05250.allenCahnNonlin`. -/
lemma allenCahnNonlin_def (u : ℝ) : allenCahnNonlin u = u - u ^ 3 := rfl

/-- The nonlinearity vanishes at zero. -/
@[simp, grind =]
lemma allenCahnNonlin_zero : allenCahnNonlin 0 = 0 := by
  rw [allenCahnNonlin_def]
  norm_num

/-- The nonlinearity is odd: $f(-u) = -f(u)$. -/
@[simp, grind =]
lemma allenCahnNonlin_neg (u : ℝ) : allenCahnNonlin (-u) = -allenCahnNonlin u := by
  rw [allenCahnNonlin_def, allenCahnNonlin_def]
  ring

/-- The explicit standing-wave profile $\gamma(x) = \tanh(x / \sqrt{2})$ solving the
one-dimensional Allen-Cahn equation $\gamma'' + f(\gamma) = 0$. -/
noncomputable def standingWave (x : ℝ) : ℝ := Real.tanh (x / Real.sqrt 2)

/-- Unfolding identity for `Papers.arxiv_2402_05250.standingWave`. -/
lemma standingWave_def (x : ℝ) : standingWave x = Real.tanh (x / Real.sqrt 2) := rfl

/-- The standing-wave profile vanishes at zero: $\gamma(0) = 0$. -/
@[simp, grind =]
lemma standingWave_zero : standingWave 0 = 0 := by
  rw [standingWave_def, zero_div, Real.tanh_zero]

/-- The standing-wave profile is odd: $\gamma(-x) = -\gamma(x)$. -/
@[simp, grind =]
lemma standingWave_neg (x : ℝ) : standingWave (-x) = -standingWave x := by
  rw [standingWave_def, standingWave_def, neg_div, Real.tanh_neg]

/-- The standing-wave profile is strictly increasing on $\mathbb{R}$. -/
lemma standingWave_strictMono : StrictMono standingWave := by
  rw [show standingWave = fun x ↦ Real.tanh (x / Real.sqrt 2) from funext standingWave_def]
  exact Real.tanh_strictMono.comp (strictMono_id.div_const (Real.sqrt_pos.mpr zero_lt_two))

/-- The standing-wave profile takes values strictly inside $(-1, 1)$. -/
lemma standingWave_mem_Ioo (x : ℝ) : standingWave x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [standingWave_def]
  exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- The standing-wave profile takes values in $[-1, 1]$. -/
lemma standingWave_mem_Icc (x : ℝ) : standingWave x ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (standingWave_mem_Ioo x)

/-- Asymptotic limit at $+\infty$: $\lim_{x \to +\infty} \gamma(x) = 1$. -/
lemma tendsto_standingWave_atTop :
    Filter.Tendsto standingWave Filter.atTop (nhds 1) := by
  rw [show standingWave = fun x ↦ Real.tanh (x / Real.sqrt 2) from funext standingWave_def]
  exact Real.tendsto_tanh_atTop.comp
    (Filter.tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two))

/-- Asymptotic limit at $-\infty$: $\lim_{x \to -\infty} \gamma(x) = -1$. -/
lemma tendsto_standingWave_atBot :
    Filter.Tendsto standingWave Filter.atBot (nhds (-1)) := by
  rw [show standingWave = fun x ↦ Real.tanh (x / Real.sqrt 2) from funext standingWave_def]
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) Filter.atBot Filter.atBot := by
    simpa [div_eq_mul_inv] using
      Filter.tendsto_id.atBot_mul_const (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  exact Real.tendsto_tanh_atBot.comp hdiv

/-- The standing-wave profile is smooth of every order $n$. -/
@[fun_prop]
lemma contDiff_standingWave {n : WithTop ℕ∞} : ContDiff ℝ n standingWave := by
  rw [show standingWave = fun x ↦ Real.tanh (x / Real.sqrt 2) from funext standingWave_def]
  exact Real.contDiff_tanh.comp (contDiff_id.div_const _)

/-- Derivative of the standing-wave profile at $x$:
$\gamma'(x) = \frac{1}{\sqrt{2}} (1 - \gamma(x)^2)$. -/
lemma hasDerivAt_standingWave (x : ℝ) :
    HasDerivAt standingWave ((Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2)) x := by
  have ht := (Real.hasDerivAt_tanh (x / Real.sqrt 2)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt 2))
  convert ht using 1
  · ext y
    simp [standingWave_def]
  · simp only [standingWave_def, Real.one_sub_tanh_sq, one_div, mul_comm]

/-- First derivative formula in terms of `standingWave`:
$\gamma'(x) = \frac{1}{\sqrt{2}} (1 - \gamma(x)^2)$. -/
lemma deriv_standingWave (x : ℝ) :
    deriv standingWave x = (Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2) :=
  (hasDerivAt_standingWave x).deriv

/-- First derivative formula in hyperbolic cosine form:
$\gamma'(x) = \frac{1}{\sqrt{2} \cosh^2(x / \sqrt{2})}$. -/
lemma deriv_standingWave_eq_cosh (x : ℝ) :
    deriv standingWave x = 1 / (Real.sqrt 2 * Real.cosh (x / Real.sqrt 2) ^ 2) := by
  rw [deriv_standingWave, standingWave_def, Real.one_sub_tanh_sq, ← one_div,
    one_div_mul_one_div]

/-- Value of the first derivative at zero: $\gamma'(0) = 1 / \sqrt{2}$. -/
@[simp, grind =]
lemma deriv_standingWave_zero : deriv standingWave 0 = 1 / Real.sqrt 2 := by
  rw [deriv_standingWave, standingWave_zero]
  norm_num [one_div]

/-- Strict positivity of the first derivative everywhere on $\mathbb{R}$. -/
lemma deriv_standingWave_pos (x : ℝ) : 0 < deriv standingWave x := by
  rw [deriv_standingWave_eq_cosh]
  positivity

/-- Global maximum of $\gamma'$ at $x = 0$: $\gamma'(x) \le \gamma'(0)$ for all
$x \in \mathbb{R}$. -/
lemma deriv_standingWave_le_zero (x : ℝ) : deriv standingWave x ≤ deriv standingWave 0 := by
  rw [deriv_standingWave, deriv_standingWave, standingWave_zero]
  have hsq : 0 ≤ standingWave x ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  nlinarith

/-- Derivative of $\gamma'$ at $x$: $\gamma''(x) = -f(\gamma(x))$. -/
lemma hasDerivAt_deriv_standingWave (x : ℝ) :
    HasDerivAt (deriv standingWave) (-allenCahnNonlin (standingWave x)) x := by
  have hderiv : deriv standingWave = fun y ↦ (Real.sqrt 2)⁻¹ * (1 - standingWave y ^ 2) :=
    funext deriv_standingWave
  have hpow : HasDerivAt (fun y ↦ standingWave y ^ 2)
      (2 * standingWave x ^ 1 * ((Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2))) x :=
    (hasDerivAt_standingWave x).pow 2
  have hfull : HasDerivAt (fun y ↦ (Real.sqrt 2)⁻¹ * (1 - standingWave y ^ 2))
      ((Real.sqrt 2)⁻¹ * (-(2 * standingWave x ^ 1 *
        ((Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2))))) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).sub hpow).const_mul (Real.sqrt 2)⁻¹ using 1
    ring
  rw [← hderiv] at hfull
  convert hfull using 1
  rw [allenCahnNonlin_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp
  rw [hsq2]

/-- Second derivative formula: $\gamma''(x) = -f(\gamma(x))$. -/
lemma deriv_deriv_standingWave (x : ℝ) :
    deriv (deriv standingWave) x = -allenCahnNonlin (standingWave x) :=
  (hasDerivAt_deriv_standingWave x).deriv

/-- The standing-wave profile solves the Allen-Cahn ODE $\gamma''(x) + f(\gamma(x)) = 0$
on $\mathbb{R}$. -/
lemma standingWave_ode (x : ℝ) :
    deriv (deriv standingWave) x + allenCahnNonlin (standingWave x) = 0 := by
  rw [deriv_deriv_standingWave, neg_add_cancel]

/-- Sharp exponential decay bound for the derivative of the standing wave:
$\gamma'(x) \le 2 \sqrt{2} \exp(-\sqrt{2} |x|)$. -/
lemma deriv_standingWave_le_exp (x : ℝ) :
    deriv standingWave x ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |x|) := by
  rw [deriv_standingWave_eq_cosh]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcosh : Real.exp (|x| / Real.sqrt 2) / 2 ≤ Real.cosh (x / Real.sqrt 2) := by
    rw [Real.cosh_eq]
    have hexp : Real.exp (|x / Real.sqrt 2|) ≤
        Real.exp (x / Real.sqrt 2) + Real.exp (-(x / Real.sqrt 2)) := by
      rcases le_total 0 (x / Real.sqrt 2) with h | h
      · rw [abs_of_nonneg h]
        linarith [Real.exp_pos (-(x / Real.sqrt 2))]
      · rw [abs_of_nonpos h]
        linarith [Real.exp_pos (x / Real.sqrt 2)]
    rw [abs_div, abs_of_pos hsqrt] at hexp
    linarith
  have hsq : Real.exp (Real.sqrt 2 * |x|) / 4 ≤ Real.cosh (x / Real.sqrt 2) ^ 2 := by
    have h1 : (Real.exp (|x| / Real.sqrt 2) / 2) ^ 2 ≤ Real.cosh (x / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcosh 2
    have hexp2 : (Real.exp (|x| / Real.sqrt 2) / 2) ^ 2 = Real.exp (Real.sqrt 2 * |x|) / 4 := by
      rw [div_pow, ← Real.exp_nat_mul]
      have harg : ((2 : ℕ) : ℝ) * (|x| / Real.sqrt 2) = Real.sqrt 2 * |x| := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hne : Real.sqrt 2 ≠ 0 := hsqrt.ne'
        field_simp
        rw [hsq2]
        ring
      rw [harg]
      norm_num
    linarith
  have hpos_exp : 0 < Real.exp (Real.sqrt 2 * |x|) := Real.exp_pos _
  have hsq_pos : 0 < Real.sqrt 2 * Real.cosh (x / Real.sqrt 2) ^ 2 := by positivity
  rw [div_le_iff₀ hsq_pos, neg_mul, Real.exp_neg]
  have h4 : (4 : ℝ) * Real.cosh (x / Real.sqrt 2) ^ 2 =
      2 * Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (x / Real.sqrt 2) ^ 2) := by
    calc (4 : ℝ) * Real.cosh (x / Real.sqrt 2) ^ 2
      _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) ^ 2 := by
        rw [Real.mul_self_sqrt zero_le_two]
        ring
      _ = 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (x / Real.sqrt 2) ^ 2) := by ring
  calc (1 : ℝ)
    _ = Real.exp (Real.sqrt 2 * |x|) * (Real.exp (Real.sqrt 2 * |x|))⁻¹ :=
      (mul_inv_cancel₀ hpos_exp.ne').symm
    _ ≤ (4 * Real.cosh (x / Real.sqrt 2) ^ 2) * (Real.exp (Real.sqrt 2 * |x|))⁻¹ := by
      gcongr
      linarith
    _ = 2 * Real.sqrt 2 * (Real.exp (Real.sqrt 2 * |x|))⁻¹ *
          (Real.sqrt 2 * Real.cosh (x / Real.sqrt 2) ^ 2) := by
      rw [h4]
      ring

/-- Coarser exponential decay bound matching the exponent $-|x| / \sqrt{2}$:
$\gamma'(x) \le 2 \sqrt{2} \exp(-|x| / \sqrt{2})$. -/
lemma deriv_standingWave_le_exp_div_sqrt (x : ℝ) :
    deriv standingWave x ≤ 2 * Real.sqrt 2 * Real.exp (-|x| / Real.sqrt 2) := by
  refine (deriv_standingWave_le_exp x).trans ?_
  gcongr
  have hle : 1 / Real.sqrt 2 ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
    norm_num
  calc -Real.sqrt 2 * |x|
    _ = -(Real.sqrt 2 * |x|) := by ring
    _ ≤ -((1 / Real.sqrt 2) * |x|) := neg_le_neg (mul_le_mul_of_nonneg_right hle (abs_nonneg x))
    _ = -|x| / Real.sqrt 2 := by ring

end NonlinearityAndStandingWave

section StructuralConstants

/-- The structural integral constant
$c_\alpha = \int_{-\infty}^0 \frac{\gamma'(\sigma)}{|\sigma|^\alpha}\,d\sigma$. -/
noncomputable def structuralConstantC (α : ℝ) : ℝ :=
  ∫ σ in Set.Iio 0, deriv standingWave σ / |σ| ^ α

/-- Unfolding identity for `Papers.arxiv_2402_05250.structuralConstantC`. -/
lemma structuralConstantC_def (α : ℝ) :
    structuralConstantC α = ∫ σ in Set.Iio 0, deriv standingWave σ / |σ| ^ α :=
  rfl

/-- Equivalence between the `Set.Iio 0` and `Set.Iic 0` formulations of `structuralConstantC`. -/
lemma structuralConstantC_eq_Iic (α : ℝ) :
    structuralConstantC α = ∫ σ in Set.Iic 0, deriv standingWave σ / |σ| ^ α := by
  rw [structuralConstantC_def]
  exact (MeasureTheory.integral_Iic_eq_integral_Iio (x := (0 : ℝ))).symm

private lemma measurable_deriv_standingWave : Measurable (deriv standingWave) := by
  rw [show deriv standingWave = fun x ↦ (Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2) from
    funext deriv_standingWave]
  exact (continuous_const.mul (continuous_const.sub
    ((contDiff_standingWave (n := 0)).continuous.pow 2))).measurable

/-- Integrability of $\sigma \mapsto \gamma'(\sigma) |\sigma|^p$ on $(-\infty, 0)$ for all
$p > -1$. -/
lemma integrableOn_deriv_standingWave_mul_rpow {p : ℝ} (hp : -1 < p) :
    MeasureTheory.IntegrableOn (fun σ ↦ deriv standingWave σ * |σ| ^ p) (Set.Iio 0) := by
  have hmeas : Measurable (fun σ : ℝ ↦ deriv standingWave σ * |σ| ^ p) :=
    measurable_deriv_standingWave.mul (continuous_abs.measurable.pow_const p)
  have hsplit : Set.Iio (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioo (-1) 0 := by
    ext σ
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro hσ
      rcases le_or_gt σ (-1) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hσ⟩
    · rintro (h1 | ⟨_, h2⟩)
      · linarith
      · exact h2
  rw [hsplit]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · let a : ℝ := Real.sqrt 2 / 2
    have ha : 0 < a := by positivity
    have hexp_int : MeasureTheory.IntegrableOn (fun σ ↦ Real.exp (a * σ)) (Set.Iic (-1)) :=
      integrableOn_exp_mul_Iic ha (-1)
    have hK : ∃ K ≥ 0, ∀ σ ∈ Set.Iic (-1 : ℝ),
        ‖deriv standingWave σ * |σ| ^ p‖ ≤ K * Real.exp (a * σ) := by
      rcases le_or_gt p 0 with hp0 | hp0
      · refine ⟨2 * Real.sqrt 2, by positivity, fun σ hσ ↦ ?_⟩
        have hσ_neg : σ ≤ 0 := by linarith [Set.mem_Iic.mp hσ]
        have hσ_ge : 1 ≤ |σ| := by
          rw [abs_of_nonpos hσ_neg]
          linarith [Set.mem_Iic.mp hσ]
        have hrpow_le : |σ| ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hσ_ge hp0
        have hexp_le : Real.exp (-a * |σ|) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [abs_nonneg σ]
        have hder : deriv standingWave σ ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |σ|) :=
          deriv_standingWave_le_exp σ
        have hnonneg : 0 ≤ deriv standingWave σ * |σ| ^ p :=
          mul_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) p)
        rw [Real.norm_of_nonneg hnonneg]
        calc deriv standingWave σ * |σ| ^ p
          _ ≤ (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |σ|)) * 1 :=
            mul_le_mul hder hrpow_le (Real.rpow_nonneg (abs_nonneg σ) p) (by positivity)
          _ = 2 * Real.sqrt 2 * (Real.exp (-a * |σ|) * Real.exp (a * σ)) := by
            rw [mul_one, ← Real.exp_add, abs_of_nonpos hσ_neg]
            congr 2
            dsimp [a]
            ring
          _ ≤ 2 * Real.sqrt 2 * (1 * Real.exp (a * σ)) := by
            gcongr
          _ = 2 * Real.sqrt 2 * Real.exp (a * σ) := by ring
      · let C : ℝ := (p / (a * 1)) ^ (p / 1)
        have hC : 0 ≤ C := by positivity
        refine ⟨2 * Real.sqrt 2 * C, by positivity, fun σ hσ ↦ ?_⟩
        have hσ_neg : σ ≤ 0 := by linarith [Set.mem_Iic.mp hσ]
        have hbound : |σ| ^ p * Real.exp (-a * |σ| ^ (1 : ℝ)) ≤ C :=
          Real.rpow_mul_exp_neg_mul_rpow_le_no_exp ha one_pos hp0 (abs_nonneg σ)
        rw [Real.rpow_one] at hbound
        have hder : deriv standingWave σ ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |σ|) :=
          deriv_standingWave_le_exp σ
        have hnonneg : 0 ≤ deriv standingWave σ * |σ| ^ p :=
          mul_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) p)
        rw [Real.norm_of_nonneg hnonneg]
        calc deriv standingWave σ * |σ| ^ p
          _ ≤ (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |σ|)) * |σ| ^ p :=
            mul_le_mul_of_nonneg_right hder (Real.rpow_nonneg (abs_nonneg σ) p)
          _ = 2 * Real.sqrt 2 * (|σ| ^ p * Real.exp (-a * |σ|)) * Real.exp (a * σ) := by
            have hexp_split : Real.exp (-Real.sqrt 2 * |σ|) =
                Real.exp (-a * |σ|) * Real.exp (a * σ) := by
              rw [← Real.exp_add, abs_of_nonpos hσ_neg]
              congr 1
              dsimp [a]
              ring
            rw [hexp_split]
            ring
          _ ≤ 2 * Real.sqrt 2 * C * Real.exp (a * σ) := by
            gcongr
    rcases hK with ⟨K, _, hK⟩
    refine (hexp_int.const_mul K).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with σ hσ
    exact hK σ hσ
  · have hpos_rpow : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ p) (Set.Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp
    have hpre : (-· : ℝ → ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hneg_rpow : MeasureTheory.IntegrableOn (fun σ : ℝ ↦ (-σ) ^ p) (Set.Ioo (-1) 0) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hpos_rpow
    refine (hneg_rpow.const_mul (deriv standingWave 0)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hnonneg : 0 ≤ deriv standingWave σ * |σ| ^ p :=
      mul_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) p)
    rw [Real.norm_of_nonneg hnonneg, abs_of_neg hσ.2]
    exact mul_le_mul_of_nonneg_right (deriv_standingWave_le_zero σ)
      (Real.rpow_nonneg (neg_pos.mpr hσ.2).le p)

/-- Integrability of $\sigma \mapsto \gamma'(\sigma) / |\sigma|^\alpha$ on $(-\infty, 0)$ for
all $\alpha < 1$. -/
lemma integrableOn_deriv_standingWave_div_rpow {α : ℝ} (hα : α < 1) :
    MeasureTheory.IntegrableOn (fun σ ↦ deriv standingWave σ / |σ| ^ α) (Set.Iio 0) := by
  refine (integrableOn_deriv_standingWave_mul_rpow (p := -α) (by linarith)).congr_fun
    (fun σ _ ↦ ?_) measurableSet_Iio
  dsimp only
  rw [div_eq_mul_inv, Real.rpow_neg (abs_nonneg σ)]

/-- Strict positivity of the structural integral constant $c_\alpha$ for all $\alpha < 1$. -/
lemma structuralConstantC_pos {α : ℝ} (hα : α < 1) : 0 < structuralConstantC α := by
  rw [structuralConstantC_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Iio (0 : ℝ) ⊆
        Function.support (fun σ ↦ deriv standingWave σ / |σ| ^ α) ∩ Set.Iio 0 := by
      intro σ hσ
      refine ⟨?_, hσ⟩
      rw [Function.mem_support]
      exact (div_pos (deriv_standingWave_pos σ)
        (Real.rpow_pos_of_pos (abs_pos.mpr hσ.ne) α)).ne'
    have hvol : (0 : ENNReal) < MeasureTheory.volume (Set.Iio (0 : ℝ)) := by simp
    exact hvol.trans_le (MeasureTheory.measure_mono hsub)
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Iio fun σ _ ↦ ?_
    exact div_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) α)
  · exact integrableOn_deriv_standingWave_div_rpow hα

/-- The structural geometric speed constant
$C_\alpha = \left(\frac{(n - 1) \gamma'(0)}{c_\alpha}\right)^{1 / \alpha}$. -/
noncomputable def structuralSpeedConstant (n : ℕ) (α : ℝ) : ℝ :=
  (((n : ℝ) - 1) * deriv standingWave 0 / structuralConstantC α) ^ (1 / α)

/-- Unfolding identity for `Papers.arxiv_2402_05250.structuralSpeedConstant`. -/
lemma structuralSpeedConstant_def (n : ℕ) (α : ℝ) :
    structuralSpeedConstant n α =
      (((n : ℝ) - 1) * deriv standingWave 0 / structuralConstantC α) ^ (1 / α) :=
  rfl

/-- Strict positivity of the structural speed constant $C_\alpha$ for $n \ge 2$ and $\alpha < 1$. -/
lemma structuralSpeedConstant_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα1 : α < 1) :
    0 < structuralSpeedConstant n α := by
  rw [structuralSpeedConstant_def]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos hn1 (deriv_standingWave_pos 0)) (structuralConstantC_pos hα1)) (1 / α)

/-- Raising the structural speed constant to the power $\alpha$ recovers
$\frac{(n - 1)\gamma'(0)}{c_\alpha}$ for $n \ge 1$ and $\alpha \in (0, 1)$. -/
lemma structuralSpeedConstant_rpow_alpha {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    structuralSpeedConstant n α ^ α =
      ((n : ℝ) - 1) * deriv standingWave 0 / structuralConstantC α := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbase : 0 ≤ ((n : ℝ) - 1) * deriv standingWave 0 / structuralConstantC α :=
    div_nonneg (mul_nonneg hn1 (deriv_standingWave_pos 0).le) (structuralConstantC_pos hα1).le
  rw [structuralSpeedConstant_def, ← Real.rpow_mul hbase, one_div_mul_cancel hα0.ne',
    Real.rpow_one]

end StructuralConstants

section SuperPolynomialScale

/-- Super-polynomially small remainder scale $\mathcal{R}_\varepsilon$: a function
$g : \mathbb{R} \to \mathbb{R}$ is $O(\varepsilon^k)$ as $\varepsilon \to 0^+$ for every
$k \in \mathbb{N}$. -/
def IsSuperPolySmall (g : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, g =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ k)

/-- Definitional equality for `Papers.arxiv_2402_05250.IsSuperPolySmall`. -/
lemma isSuperPolySmall_def (g : ℝ → ℝ) :
    IsSuperPolySmall g = ∀ k : ℕ, g =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ k) :=
  rfl

/-- Characterization of `Papers.arxiv_2402_05250.IsSuperPolySmall`. -/
@[simp, grind =]
lemma isSuperPolySmall_iff (g : ℝ → ℝ) :
    IsSuperPolySmall g ↔ ∀ k : ℕ, g =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ k) :=
  Iff.rfl

/-- The identically zero function is super-polynomially small. -/
lemma isSuperPolySmall_zero : IsSuperPolySmall (fun _ ↦ 0) :=
  fun k ↦ Asymptotics.isBigO_zero (fun ε : ℝ ↦ ε ^ k) (nhdsWithin 0 (Set.Ioi 0))

/-- Sum of two super-polynomially small functions is super-polynomially small. -/
lemma IsSuperPolySmall.add {f g : ℝ → ℝ} (hf : IsSuperPolySmall f) (hg : IsSuperPolySmall g) :
    IsSuperPolySmall (fun ε ↦ f ε + g ε) :=
  fun k ↦ (hf k).add (hg k)

/-- Difference of two super-polynomially small functions is super-polynomially small. -/
lemma IsSuperPolySmall.sub {f g : ℝ → ℝ} (hf : IsSuperPolySmall f) (hg : IsSuperPolySmall g) :
    IsSuperPolySmall (fun ε ↦ f ε - g ε) :=
  fun k ↦ (hf k).sub (hg k)

/-- Negation of a super-polynomially small function is super-polynomially small. -/
lemma IsSuperPolySmall.neg {g : ℝ → ℝ} (hg : IsSuperPolySmall g) :
    IsSuperPolySmall (fun ε ↦ -g ε) :=
  fun k ↦ (hg k).neg_left

/-- Constant scalar multiple of a super-polynomially small function is super-polynomially small. -/
lemma IsSuperPolySmall.const_mul {g : ℝ → ℝ} (hg : IsSuperPolySmall g) (c : ℝ) :
    IsSuperPolySmall (fun ε ↦ c * g ε) :=
  fun k ↦ (hg k).const_mul_left c

/-- Congruence along $\varepsilon \to 0^+$ preserves super-polynomial smallness. -/
lemma IsSuperPolySmall.congr' {f g : ℝ → ℝ} (hf : IsSuperPolySmall f)
    (hfg : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g) :
    IsSuperPolySmall g :=
  fun k ↦ (hf k).congr' hfg Filter.EventuallyEq.rfl

/-- Multiplying a super-polynomially small function by any real power $\varepsilon^p$ yields a
super-polynomially small function. -/
lemma IsSuperPolySmall.rpow_mul {g : ℝ → ℝ} (hg : IsSuperPolySmall g) (p : ℝ) :
    IsSuperPolySmall (fun ε ↦ ε ^ p * g ε) := by
  intro k
  obtain ⟨m, hm⟩ := exists_nat_ge ((k : ℝ) - p)
  have hkm : (k : ℝ) ≤ p + (m : ℝ) := by linarith
  have hpow : (fun ε : ℝ ↦ ε ^ p) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ p) :=
    Asymptotics.isBigO_refl _ _
  have hprod : (fun ε ↦ ε ^ p * g ε) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ p * ε ^ m) :=
    hpow.mul (hg m)
  refine hprod.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hpow_le : ε ^ (p + (m : ℝ)) ≤ ε ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hkm
  have hk_nonneg : 0 ≤ ε ^ k := pow_nonneg hε0.le k
  have hpm_nonneg : 0 ≤ ε ^ p * ε ^ m :=
    mul_nonneg (Real.rpow_nonneg hε0.le p) (pow_nonneg hε0.le m)
  rw [Real.norm_of_nonneg hpm_nonneg, Real.norm_of_nonneg hk_nonneg, one_mul,
    ← Real.rpow_natCast ε m, ← Real.rpow_add hε0]
  simpa [Real.rpow_natCast] using hpow_le

/-- A super-polynomially small function is $O(\varepsilon^p)$ as $\varepsilon \to 0^+$ for every
real exponent $p \in \mathbb{R}$. -/
lemma IsSuperPolySmall.isBigO_rpow {g : ℝ → ℝ} (hg : IsSuperPolySmall g) (p : ℝ) :
    g =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ p) := by
  obtain ⟨k, hk⟩ := exists_nat_ge p
  refine (hg k).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hpow_le : ε ^ (k : ℝ) ≤ ε ^ p := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hk
  rw [Real.norm_of_nonneg (pow_nonneg hε0.le k),
    Real.norm_of_nonneg (Real.rpow_nonneg hε0.le p), one_mul]
  simpa [Real.rpow_natCast] using hpow_le

/-- Domination by a super-polynomially small upper bound as $\varepsilon \to 0^+$ implies
super-polynomial smallness. -/
lemma IsSuperPolySmall.of_norm_le {f g : ℝ → ℝ} (hg : IsSuperPolySmall g)
    (hfg : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ‖f ε‖ ≤ g ε) :
    IsSuperPolySmall f :=
  fun k ↦ (Asymptotics.IsBigO.of_norm_eventuallyLE hfg).trans (hg k)

/-- Exponential decay in $\varepsilon^{-p}$ ($c > 0$, $p > 0$) is super-polynomially small as
$\varepsilon \to 0^+$. -/
lemma isSuperPolySmall_exp_neg_rpow_inv {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    IsSuperPolySmall (fun ε ↦ Real.exp (-c * ε ^ (-p))) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hnonpos : -c * ε ^ (-p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hε.le (-p))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, norm_one, mul_one,
      Real.exp_le_one_iff]
    exact hnonpos
  · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    let C : ℝ := ((k : ℝ) / (c * p * Real.exp 1)) ^ ((k : ℝ) / p)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hbound := Real.rpow_mul_exp_neg_mul_rpow_le hc hp hk_real (inv_nonneg.mpr hε.le)
    have h1 : (ε⁻¹) ^ (k : ℝ) = (ε ^ k)⁻¹ := by
      rw [Real.inv_rpow hε.le, Real.rpow_natCast]
    have h2 : (ε⁻¹) ^ p = ε ^ (-p) := by
      rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
    rw [h1, h2] at hbound
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (pow_pos hε k).le]
    have hmul := mul_le_mul_of_nonneg_right hbound (pow_pos hε k).le
    have hcancel : (ε ^ k)⁻¹ * Real.exp (-c * ε ^ (-p)) * ε ^ k = Real.exp (-c * ε ^ (-p)) := by
      field_simp [(pow_pos hε k).ne']
    rwa [hcancel] at hmul

/-- On the interface $r = a$, the scaled standing-wave derivative takes the constant value
$\gamma'(0)$. -/
lemma standingWave_deriv_at_eq (a ε : ℝ) :
    deriv standingWave ((a - a) / ε) = deriv standingWave 0 := by
  rw [sub_self, zero_div]

/-- Away from the interface ($r \neq a$), the scaled standing-wave derivative
$\varepsilon \mapsto \gamma'((r - a) / \varepsilon)$ is super-polynomially small as
$\varepsilon \to 0^+$. -/
lemma isSuperPolySmall_standingWave_deriv_scale {r a : ℝ} (hra : r ≠ a) :
    IsSuperPolySmall (fun ε ↦ deriv standingWave ((r - a) / ε)) := by
  have hdist : 0 < |r - a| := abs_pos.mpr (sub_ne_zero.mpr hra)
  have hc : 0 < Real.sqrt 2 * |r - a| := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hdist
  have hdom : IsSuperPolySmall
      (fun ε ↦ 2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * |r - a|) * ε ^ (-1 : ℝ))) :=
    (isSuperPolySmall_exp_neg_rpow_inv hc one_pos).const_mul (2 * Real.sqrt 2)
  refine hdom.of_norm_le ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_of_nonneg (deriv_standingWave_pos _).le]
  refine (deriv_standingWave_le_exp ((r - a) / ε)).trans_eq ?_
  rw [abs_div, abs_of_pos hε, Real.rpow_neg_one]
  ring_nf

end SuperPolynomialScale

end Papers.arxiv_2402_05250
