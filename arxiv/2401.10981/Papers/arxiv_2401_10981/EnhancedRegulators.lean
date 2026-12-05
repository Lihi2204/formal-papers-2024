module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.SmoothedAsymptotics

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Enhanced Regulators for Smoothed Asymptotics

This module formalizes Section 2.2 enhanced regulators of Padilla and Smith
(`arXiv:2401.10981v1`, lines 286–300 and 326–333): the trigonometric–exponential family
`\eqref{etaz}`, its special case $e^{-x}\cos x$ together with its full Mellin moment formula and
higher-order enhancedness, Algorithm 1 (power substitution), Algorithm 2 (repeated
differentiation for single orders $z$ and ranges $[r, s]$), and the Laguerre example of order
$[0, s]$. (Algorithm 3 via Schwinger proper time is treated in `SchwingerRegulators.lean` and
`SchwingerProperTime.lean`.)

## Main declarations

- `trigRegulator`, `trigRegulator_isEnhancedOrder_of_pos`, `trigRegulator_zero_isEnhancedOrder`,
  `not_isHalfLineSchwartz_trigRegulator_zero_zero`: the family `\eqref{etaz}` for
  $0 < \theta < \pi/2$ (all $z \ge 0$) and $\theta = 0$ ($z \ge 1$), plus failure of Schwartz
  decay at $(z, \theta) = (0, 0)$.
- `expCosRegulator`, `mellinMoment_expCosRegulator`, `expCosRegulator_isEnhancedOrder_four_mul`,
  `tendsto_sum_pnat_mul_expCosRegulator`, `trigRegulator_zero_isEnhancedOrder_periodic`:
  $\eta_{[1]}(x) = e^{-x}\cos x$, $\lim_{N \to \infty} \sum_{n=1}^\infty n e^{-n/N}\cos(n/N)
  = -1/12$, and periodicity of vanishing Mellin moments.
- `alg1Regulator`, `alg1Regulator_isEnhancedOrder`: Algorithm 1
  ($\eta_{[z]}(x) = \eta_{[0]}(x^{z+1})$).
- `alg2_antiderivative_hasDerivAt`, `mellinMoment_iteratedDeriv`,
  `alg2_single_isEnhancedOrder`, `alg2_range_isEnhancedRange`: Algorithm 2 integration by parts
  and enhancedness of $\chi^{(s+1)}$ on order $[r, s]$.
- `laguerreChi`, `laguerreRegulator`, `laguerreRegulator_eq_iteratedDeriv`,
  `laguerreRegulator_isEnhancedRange`, `tendsto_smoothed_two_pows_laguerre`: Laguerre enhanced
  regulators of order $[0, s]$.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2.2 (`\label{SectTaosmoothasymptotics}`, lines 286–300 and 323–333).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology ContDiff

/-! ### 1. Trigonometric–Exponential Enhanced Regulators `\eqref{etaz}` -/

/-- Trigonometric–exponential enhanced regulator family `\eqref{etaz}`:
$\eta_{[z]}(x) =
e^{-x\cot\left(\frac{\pi/2 - \theta}{z+1}\right)} \frac{\cos(x+\theta)}{\cos\theta}$. -/
noncomputable def trigRegulator (z : ℕ) (θ x : ℝ) : ℝ :=
  Real.exp (-x * Real.cot ((Real.pi / 2 - θ) / (z + 1))) * (Real.cos (x + θ) / Real.cos θ)

/-- Unapplied definitional unfolding of `trigRegulator`. -/
theorem trigRegulator_def :
    trigRegulator = fun (z : ℕ) (θ x : ℝ) ↦
      Real.exp (-x * Real.cot ((Real.pi / 2 - θ) / (z + 1))) *
        (Real.cos (x + θ) / Real.cos θ) := by
  rfl

/-- Evaluation formula for `trigRegulator z θ x`. -/
@[simp]
theorem trigRegulator_apply (z : ℕ) (θ x : ℝ) :
    trigRegulator z θ x =
      Real.exp (-x * Real.cot ((Real.pi / 2 - θ) / (z + 1))) *
        (Real.cos (x + θ) / Real.cos θ) := by
  rfl

/-- Special enhanced regulator $\eta_{[1]}(x) = e^{-x} \cos x$ obtained from `\eqref{etaz}` at
$z = 1, \theta = 0$. -/
noncomputable def expCosRegulator (x : ℝ) : ℝ :=
  Real.exp (-x) * Real.cos x

/-- Unapplied definitional unfolding of `expCosRegulator`. -/
theorem expCosRegulator_def :
    expCosRegulator = fun x : ℝ ↦ Real.exp (-x) * Real.cos x := by
  rfl

/-- Evaluation formula for `expCosRegulator x`. -/
@[simp]
theorem expCosRegulator_apply (x : ℝ) :
    expCosRegulator x = Real.exp (-x) * Real.cos x := by
  rfl

/-- `expCosRegulator` agrees with `trigRegulator 1 0`. -/
theorem expCosRegulator_eq_trigRegulator : expCosRegulator = trigRegulator 1 0 := by
  funext x
  have harg : (Real.pi / 2 - 0) / (((1 : ℕ) : ℝ) + 1) = Real.pi / 4 := by norm_num; ring
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  rw [expCosRegulator_apply, trigRegulator_apply, harg, hcot]
  simp

private lemma iteratedDeriv_exp_neg_mul_cos_sin (a θ : ℝ) :
    ∀ n : ℕ, ∃ A B : ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-a * y) * Real.cos (y + θ)) x =
        Real.exp (-a * x) * (A * Real.cos (x + θ) + B * Real.sin (x + θ))
  | 0 => ⟨1, 0, fun x ↦ by simp⟩
  | n + 1 => by
      obtain ⟨A, B, ih⟩ := iteratedDeriv_exp_neg_mul_cos_sin a θ n
      refine ⟨-a * A + B, -a * B - A, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ, funext ih]
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (-a * Real.exp (-a * x)) x := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (-a * x)).comp x ((hasDerivAt_id x).const_mul (-a))
      have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (y + θ)) (-Real.sin (x + θ)) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (x + θ)).comp x ((hasDerivAt_id x).add_const θ)
      have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (y + θ)) (Real.cos (x + θ)) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (x + θ)).comp x ((hasDerivAt_id x).add_const θ)
      have htrig : HasDerivAt (fun y : ℝ ↦ A * Real.cos (y + θ) + B * Real.sin (y + θ))
          (A * -Real.sin (x + θ) + B * Real.cos (x + θ)) x :=
        (hcos.const_mul A).add (hsin.const_mul B)
      have hprod := hexp.mul htrig
      convert hprod.deriv using 1
      ring

private lemma isHalfLineSchwartz_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    IsHalfLineSchwartz (fun x : ℝ ↦ Real.exp (-a * x) * Real.cos (x + θ)) := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (-a * x) * Real.cos (x + θ)) :=
    (contDiff_const.mul contDiff_id).exp.mul (contDiff_id.add contDiff_const).cos
  refine (isHalfLineSchwartz_def _).mpr ⟨hcd, fun k n ↦ ?_⟩
  obtain ⟨A, B, hderiv⟩ := iteratedDeriv_exp_neg_mul_cos_sin a θ n
  have hexp_hs : IsHalfLineSchwartz (fun x : ℝ ↦ Real.exp (-a * x)) := by
    rw [show (fun x : ℝ ↦ Real.exp (-a * x)) = fun x : ℝ ↦ Real.exp (-(a * x)) from
      funext fun x ↦ congrArg Real.exp (neg_mul a x)]
    exact isHalfLineSchwartz_exp_neg.scale ha
  rcases hexp_hs.decay_val k with ⟨C, hC_pos, hbd⟩
  refine ⟨(|A| + |B|) * C, fun x hx ↦ ?_⟩
  have hexp_bd : x ^ k * Real.exp (-a * x) ≤ C := by
    simpa [abs_of_pos (Real.exp_pos (-a * x))] using hbd x hx
  have htrig_bd : |A * Real.cos (x + θ) + B * Real.sin (x + θ)| ≤ |A| + |B| := by
    calc
      |A * Real.cos (x + θ) + B * Real.sin (x + θ)|
          ≤ |A * Real.cos (x + θ)| + |B * Real.sin (x + θ)| := abs_add_le _ _
      _ = |A| * |Real.cos (x + θ)| + |B| * |Real.sin (x + θ)| := by simp [abs_mul]
      _ ≤ |A| * 1 + |B| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |A| + |B| := by ring
  rw [hderiv x, abs_mul, abs_of_pos (Real.exp_pos (-a * x))]
  calc
    x ^ k * (Real.exp (-a * x) * |A * Real.cos (x + θ) + B * Real.sin (x + θ)|)
        = (x ^ k * Real.exp (-a * x)) * |A * Real.cos (x + θ) + B * Real.sin (x + θ)| := by
          ring
    _ ≤ C * (|A| + |B|) := mul_le_mul hexp_bd htrig_bd (abs_nonneg _) hC_pos.le
    _ = (|A| + |B|) * C := by ring

private lemma integrableOn_pow_mul_cexp (z : ℕ) {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ z * Complex.exp (c * (x : ℂ))) (Ioi (0 : ℝ)) := by
  have ha : 0 < -c.re := neg_pos.mpr hc
  have hhs_real : IsHalfLineSchwartz (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) := by
    rw [show (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) =
        fun x : ℝ ↦ x ^ z * Real.exp (-((-c.re) * x)) from
      funext fun x ↦ congrArg (x ^ z * Real.exp ·) (neg_mul (-c.re) x)]
    exact (isHalfLineSchwartz_exp_neg.scale ha).mul_pow z
  have hint_real : IntegrableOn (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) (Ioi (0 : ℝ)) := by
    simpa using hhs_real.integrableOn_pow_mul 0
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ z * Complex.exp (c * (x : ℂ))) :=
    (Complex.continuous_ofReal.pow z).mul (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal))
  refine hint_real.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  simp [Complex.norm_exp, abs_of_nonneg hx0]

private lemma tendsto_pow_mul_cexp_atTop (z : ℕ) {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ z * Complex.exp (c * (x : ℂ))) atTop (𝓝 0) := by
  have ha : 0 < -c.re := neg_pos.mpr hc
  have hhs_real : IsHalfLineSchwartz (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) := by
    rw [show (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) =
        fun x : ℝ ↦ x ^ z * Real.exp (-((-c.re) * x)) from
      funext fun x ↦ congrArg (x ^ z * Real.exp ·) (neg_mul (-c.re) x)]
    exact (isHalfLineSchwartz_exp_neg.scale ha).mul_pow z
  have ht_real : Tendsto (fun x : ℝ ↦ x ^ z * Real.exp (-(-c.re) * x)) atTop (𝓝 0) :=
    hhs_real.tendsto_atTop
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine ht_real.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [Complex.norm_exp, abs_of_nonneg hx]

private lemma integral_Ioi_pow_mul_cexp (z : ℕ) {c : ℂ} (hc : c.re < 0) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ z * Complex.exp (c * (x : ℂ)) =
      (z.factorial : ℂ) / (-c) ^ (z + 1) := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  induction z with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      rw [integral_exp_mul_complex_Ioi hc 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
  | succ z ih =>
      let F : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ))
      let F' : ℝ → ℂ := fun x ↦
        ((z + 1 : ℕ) : ℂ) * ((x : ℂ) ^ z * Complex.exp (c * (x : ℂ))) +
          c * ((x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ)))
      have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (z + 1))
            (((z + 1 : ℕ) : ℂ) * (x : ℂ) ^ z) x := by
          simpa [Function.comp_def] using
            (hasDerivAt_pow (z + 1) (x : ℂ)).comp_ofReal
        have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
            (c * Complex.exp (c * (x : ℂ))) x := by
          have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
          simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (c * x)).comp x hlin
        have hprod := h1.mul h2
        convert hprod using 1
        dsimp only [F']
        ring
      have hint1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ z * Complex.exp (c * (x : ℂ)))
          (Ioi (0 : ℝ)) :=
        integrableOn_pow_mul_cexp z hc
      have hint2 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ)))
          (Ioi (0 : ℝ)) :=
        integrableOn_pow_mul_cexp (z + 1) hc
      have hintF' : IntegrableOn F' (Ioi (0 : ℝ)) :=
        (hint1.const_mul _).add (hint2.const_mul _)
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF'
        (tendsto_pow_mul_cexp_atTop (z + 1) hc)
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, sub_zero] at hftc
      have hsplit : ∫ x in Ioi (0 : ℝ), F' x =
          ((z + 1 : ℕ) : ℂ) * (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ z * Complex.exp (c * (x : ℂ))) +
            c * (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ))) := by
        dsimp only [F']
        rw [integral_add (hint1.const_mul _) (hint2.const_mul _)]
        exact congrArg₂ (· + ·) (integral_const_mul (((z + 1 : ℕ) : ℂ)) _)
          (integral_const_mul c _)
      rw [hsplit, ih] at hftc
      have heq : c * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ)) =
          -((z + 1 : ℕ) : ℂ) * ((z.factorial : ℂ) / (-c) ^ (z + 1)) := by
        linear_combination hftc
      calc
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ))
            = c⁻¹ * (c * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z + 1) * Complex.exp (c * (x : ℂ))) := by
              rw [inv_mul_cancel_left₀ hc0]
        _ = c⁻¹ * (-((z + 1 : ℕ) : ℂ) * ((z.factorial : ℂ) / (-c) ^ (z + 1))) := by rw [heq]
        _ = ((z + 1).factorial : ℂ) / (-c) ^ (z + 1 + 1) := by
              rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
              have hnc : (-c) ≠ 0 := neg_ne_zero.mpr hc0
              have hncp : (-c) ^ (z + 1) ≠ 0 := pow_ne_zero _ hnc
              field_simp
              ring

private lemma cexp_neg_add_I_re (z : ℕ) (a x θ : ℝ) :
    ((x : ℂ) ^ z * Complex.exp ((-(a : ℂ) + Complex.I) * (x : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re =
      x ^ z * Real.exp (-a * x) * Real.cos (x + θ) := by
  have h1 : (-(a : ℂ) + Complex.I) * (x : ℂ) + (θ : ℂ) * Complex.I =
      ((-a * x : ℝ) : ℂ) + (((x + θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have h2 : Complex.exp ((-(a : ℂ) + Complex.I) * (x : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((-a * x : ℝ) : ℂ)) * Complex.exp (((x + θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, h1]
  rw [mul_assoc, h2, ← Complex.ofReal_pow, ← Complex.ofReal_exp, ← mul_assoc,
    ← Complex.ofReal_mul]
  have hcast : (((x ^ z * Real.exp (-a * x) : ℝ) : ℂ) *
      Complex.exp (((x + θ : ℝ) : ℂ) * Complex.I)).re =
      x ^ z * Real.exp (-a * x) * Real.cos (x + θ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  exact hcast

private lemma integral_Ioi_pow_mul_exp_neg_mul_cos (z : ℕ) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ z * Real.exp (-a * x) * Real.cos (x + θ) =
      ((z.factorial : ℂ) / ((a : ℂ) - Complex.I) ^ (z + 1) *
        Complex.exp ((θ : ℂ) * Complex.I)).re := by
  let c : ℂ := -(a : ℂ) + Complex.I
  have hc : c.re < 0 := by simp [c, ha]
  have hint : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ z * Complex.exp (c * (x : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I)) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_cexp z hc).mul_const _
  have hre :
      (∫ x in Ioi (0 : ℝ),
        ((x : ℂ) ^ z * Complex.exp (c * (x : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re) =
      (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ z * Complex.exp (c * (x : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re :=
    integral_re hint
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ z * Real.exp (-a * x) * Real.cos (x + θ)) =
      (∫ x in Ioi (0 : ℝ),
        ((x : ℂ) ^ z * Complex.exp (c * (x : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    exact (cexp_neg_add_I_re z a x θ).symm
  rw [hcongr, hre, integral_mul_const, integral_Ioi_pow_mul_cexp z hc]
  have hnegc : -c = (a : ℂ) - Complex.I := by simp [c]; ring
  rw [hnegc]

private lemma cot_pos_of_pos_of_lt_pi_div_two {φ : ℝ} (h0 : 0 < φ) (hπ : φ < Real.pi / 2) :
    0 < Real.cot φ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

private lemma trigRegulator_angle_mem_Ioo_of_pos (z : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) :
    (Real.pi / 2 - θ) / (z + 1) ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  exact (div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ z + 1)).trans_lt (by linarith)

private lemma trigRegulator_zero_angle_mem_Ioo {z : ℕ} (hz : 1 ≤ z) :
    (Real.pi / 2 - 0) / (z + 1) ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  refine ⟨div_pos (by linarith [Real.pi_pos]) (by positivity), ?_⟩
  have hz2 : (2 : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ z + 1)
  have hle : (Real.pi / 2 - 0) / (z + 1) ≤ Real.pi / 4 := by
    rw [sub_zero, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

private lemma c_sub_I_of_cot {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    ((Real.cot φ : ℂ) - Complex.I) =
      ((Real.sin φ : ℂ))⁻¹ * Complex.exp (-(φ : ℂ) * Complex.I) := by
  rw [Real.cot_eq_cos_div_sin]
  push_cast
  have hsin_c : Complex.sin (φ : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hsin
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  field_simp [hsin_c]
  ring

/-- Any `trigRegulator z θ` with positive cotangent damping rate is `IsHalfLineSchwartz`. -/
theorem isHalfLineSchwartz_trigRegulator {z : ℕ} {θ : ℝ}
    (hpos : 0 < Real.cot ((Real.pi / 2 - θ) / (z + 1))) :
    IsHalfLineSchwartz (trigRegulator z θ) := by
  have heq : trigRegulator z θ = fun x : ℝ ↦
      (Real.cos θ)⁻¹ * (Real.exp (-Real.cot ((Real.pi / 2 - θ) / (z + 1)) * x) *
        Real.cos (x + θ)) := by
    funext x
    rw [trigRegulator_apply,
      show -x * Real.cot ((Real.pi / 2 - θ) / (z + 1)) =
        -(Real.cot ((Real.pi / 2 - θ) / (z + 1))) * x by ring]
    ring
  rw [heq]
  exact (isHalfLineSchwartz_exp_neg_mul_cos hpos θ).smul (Real.cos θ)⁻¹

/-- For $0 < \theta < \pi / 2$ and every $z \in \mathbb{N}$, `trigRegulator z θ` is a
regulator. -/
theorem isRegulator_trigRegulator_of_pos {z : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    IsRegulator (trigRegulator z θ) := by
  obtain ⟨hφ0, hφπ⟩ := trigRegulator_angle_mem_Ioo_of_pos z hθ0 hθπ
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩).ne'
  refine (isRegulator_iff _).mpr
    ⟨isHalfLineSchwartz_trigRegulator (cot_pos_of_pos_of_lt_pi_div_two hφ0 hφπ), ?_⟩
  simp [trigRegulator_apply, hcos]

/-- For $\theta = 0$ and $z \ge 1$, `trigRegulator z 0` is a regulator. -/
theorem isRegulator_trigRegulator_zero {z : ℕ} (hz : 1 ≤ z) :
    IsRegulator (trigRegulator z 0) := by
  obtain ⟨hφ0, hφπ⟩ := trigRegulator_zero_angle_mem_Ioo hz
  refine (isRegulator_iff _).mpr
    ⟨isHalfLineSchwartz_trigRegulator (cot_pos_of_pos_of_lt_pi_div_two hφ0 hφπ), ?_⟩
  simp [trigRegulator_apply]

private lemma mellinMoment_trigRegulator_of_pos_aux (z k : ℕ) {θ : ℝ}
    (hpos : 0 < Real.cot ((Real.pi / 2 - θ) / (z + 1)))
    (hsin : Real.sin ((Real.pi / 2 - θ) / (z + 1)) ≠ 0) :
    mellinMoment k (trigRegulator z θ) =
      (Real.cos θ)⁻¹ * ((k.factorial : ℝ) *
        (Real.sin ((Real.pi / 2 - θ) / (z + 1))) ^ (k + 1) *
          Real.cos (((k + 1 : ℕ) : ℝ) * ((Real.pi / 2 - θ) / (z + 1)) + θ)) := by
  let φ : ℝ := (Real.pi / 2 - θ) / (z + 1)
  let a : ℝ := Real.cot φ
  rw [mellinMoment_def]
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ k * trigRegulator z θ x) =
      (Real.cos θ)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-a * x) * Real.cos (x + θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [trigRegulator_apply, a, φ]
    rw [show -x * Real.cot ((Real.pi / 2 - θ) / (z + 1)) =
      -(Real.cot ((Real.pi / 2 - θ) / (z + 1))) * x by ring]
    ring
  rw [hcongr, integral_Ioi_pow_mul_exp_neg_mul_cos k hpos θ]
  have hsubI : (a : ℂ) - Complex.I = ((Real.sin φ : ℂ))⁻¹ * Complex.exp (-(φ : ℂ) * Complex.I) :=
    c_sub_I_of_cot hsin
  have hpow :
      (k.factorial : ℂ) / ((a : ℂ) - Complex.I) ^ (k + 1) * Complex.exp ((θ : ℂ) * Complex.I) =
        ((k.factorial : ℝ) * Real.sin φ ^ (k + 1) : ℝ) *
          Complex.exp (((((k + 1 : ℕ) : ℝ) * φ + θ : ℝ) : ℂ) * Complex.I) := by
    rw [hsubI, mul_pow, inv_pow, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_inv, inv_inv,
      ← Complex.exp_neg]
    have harg : -(((k + 1 : ℕ) : ℂ) * (-(φ : ℂ) * Complex.I)) + (θ : ℂ) * Complex.I =
        ((((k + 1 : ℕ) : ℝ) * φ + θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcoeff :
        (k.factorial : ℂ) *
            ((Real.sin φ : ℂ) ^ (k + 1) *
              Complex.exp (-(((k + 1 : ℕ) : ℂ) * (-(φ : ℂ) * Complex.I)))) *
            Complex.exp ((θ : ℂ) * Complex.I) =
          ((k.factorial : ℝ) * Real.sin φ ^ (k + 1) : ℝ) *
            (Complex.exp (-(((k + 1 : ℕ) : ℂ) * (-(φ : ℂ) * Complex.I))) *
              Complex.exp ((θ : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hcoeff, ← Complex.exp_add, harg]
  rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Vanishing of the $z$-th Mellin moment of `trigRegulator z θ` for $0 < \theta < \pi / 2$. -/
theorem mellinMoment_trigRegulator_of_pos (z : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) :
    mellinMoment z (trigRegulator z θ) = 0 := by
  obtain ⟨hφ0, hφπ⟩ := trigRegulator_angle_mem_Ioo_of_pos z hθ0 hθπ
  have hsin : Real.sin ((Real.pi / 2 - θ) / (z + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).ne'
  rw [mellinMoment_trigRegulator_of_pos_aux z z
    (cot_pos_of_pos_of_lt_pi_div_two hφ0 hφπ) hsin]
  have harg : ((z + 1 : ℕ) : ℝ) * ((Real.pi / 2 - θ) / (z + 1)) + θ = Real.pi / 2 := by
    push_cast
    have hz0 : (z : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hz0]; ring
  rw [harg, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- For every $z \in \mathbb{N}$ and $0 < \theta < \pi / 2$, `trigRegulator z θ` is an enhanced
regulator of order $z$ (`\eqref{etaz}`, lines 287–289). -/
theorem trigRegulator_isEnhancedOrder_of_pos (z : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) :
    IsEnhancedOrder z (trigRegulator z θ) :=
  (isEnhancedOrder_iff _ _).mpr
    ⟨isRegulator_trigRegulator_of_pos hθ0 hθπ, mellinMoment_trigRegulator_of_pos z hθ0 hθπ⟩

/-- Vanishing of the $z$-th Mellin moment of `trigRegulator z 0` for $z \ge 1$. -/
theorem mellinMoment_trigRegulator_zero {z : ℕ} (hz : 1 ≤ z) :
    mellinMoment z (trigRegulator z 0) = 0 := by
  obtain ⟨hφ0, hφπ⟩ := trigRegulator_zero_angle_mem_Ioo hz
  have hsin : Real.sin ((Real.pi / 2 - 0) / (z + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).ne'
  rw [mellinMoment_trigRegulator_of_pos_aux z z
    (cot_pos_of_pos_of_lt_pi_div_two hφ0 hφπ) hsin]
  have harg : ((z + 1 : ℕ) : ℝ) * ((Real.pi / 2 - 0) / (z + 1)) + 0 = Real.pi / 2 := by
    push_cast
    have hz0 : (z : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hz0]; ring
  rw [harg, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- For every $z \ge 1$, `trigRegulator z 0` is an enhanced regulator of order $z$ (line 289). -/
theorem trigRegulator_zero_isEnhancedOrder {z : ℕ} (hz : 1 ≤ z) :
    IsEnhancedOrder z (trigRegulator z 0) :=
  (isEnhancedOrder_iff _ _).mpr
    ⟨isRegulator_trigRegulator_zero hz, mellinMoment_trigRegulator_zero hz⟩

/-- Divergence-free monomial convergence using `trigRegulator z θ` for $0 < \theta < \pi / 2$
(line 289). -/
theorem tendsto_smoothed_monomial_trigRegulator_of_pos (z : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (n : ℝ) ^ z * trigRegulator z θ ((n : ℝ) / N))
      atTop (𝓝 (riemannZeta (-(z : ℂ))).re) :=
  tendsto_smoothed_monomial_of_isEnhancedOrder z
    (trigRegulator_isEnhancedOrder_of_pos z hθ0 hθπ)

/-- Divergence-free monomial convergence using `trigRegulator z 0` for $z \ge 1$ (line 289). -/
theorem tendsto_smoothed_monomial_trigRegulator_zero {z : ℕ} (hz : 1 ≤ z) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (n : ℝ) ^ z * trigRegulator z 0 ((n : ℝ) / N))
      atTop (𝓝 (riemannZeta (-(z : ℂ))).re) :=
  tendsto_smoothed_monomial_of_isEnhancedOrder z (trigRegulator_zero_isEnhancedOrder hz)

/-- At $z = 0$ and $\theta = 0$, `\eqref{etaz}` degenerates to $\cos x$. -/
theorem trigRegulator_zero_zero_eq_cos (x : ℝ) :
    trigRegulator 0 0 x = Real.cos x := by
  have hcot : Real.cot (Real.pi / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  simp [trigRegulator_apply, hcot]

/-- Sharpness at $(z, \theta) = (0, 0)$ (line 289): `trigRegulator 0 0` is not half-line Schwartz
because $\cot(\pi / 2) = 0$ leaves $\cos x$ undamped. -/
theorem not_isHalfLineSchwartz_trigRegulator_zero_zero :
    ¬ IsHalfLineSchwartz (trigRegulator 0 0) := by
  intro hhs
  have hlim : Tendsto (fun x : ℝ ↦ Real.cos x) atTop (𝓝 0) :=
    hhs.tendsto_atTop.congr trigRegulator_zero_zero_eq_cos
  rcases ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num)).exists_forall_of_atTop with ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (2 * Real.pi))
  have hlarge : R < 2 * (k : ℝ) * Real.pi := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := (div_lt_iff₀ h2pi).mp hk
    linarith
  have hcos1 : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
    rw [show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
  linarith [hR _ hlarge.le]

/-- Consequently, `trigRegulator 0 0` is not a regulator. -/
theorem not_isRegulator_trigRegulator_zero_zero :
    ¬ IsRegulator (trigRegulator 0 0) :=
  fun hreg ↦ not_isHalfLineSchwartz_trigRegulator_zero_zero hreg.isHalfLineSchwartz

/-- `expCosRegulator` is a regulator. -/
theorem isRegulator_expCosRegulator : IsRegulator expCosRegulator := by
  rw [expCosRegulator_eq_trigRegulator]
  exact isRegulator_trigRegulator_zero le_rfl

/-- General Mellin moment formula for $e^{-x} \cos x$ (Section 2.2, line 292):
$\int_0^\infty x^z e^{-x}\cos x\,dx = 2^{-(1+z)/2} z! \cos\left(\frac{\pi}{4}(z+1)\right)$. -/
theorem mellinMoment_expCosRegulator (z : ℕ) :
    mellinMoment z expCosRegulator =
      (2 : ℝ) ^ (-(1 + (z : ℝ)) / 2) * (z.factorial : ℝ) *
        Real.cos (Real.pi / 4 * ((z : ℝ) + 1)) := by
  rw [expCosRegulator_eq_trigRegulator]
  let φ : ℝ := (Real.pi / 2 - 0) / ((1 : ℕ) + 1)
  have hφ : φ = Real.pi / 4 := by dsimp only [φ]; ring
  have hcot : Real.cot φ = 1 := by
    rw [hφ, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  have hcot1 : Real.cot ((Real.pi / 2 - 0) / ((1 : ℕ) + 1 : ℝ)) = 1 := by
    simpa [φ] using hcot
  have hsin : Real.sin φ ≠ 0 := by rw [hφ, Real.sin_pi_div_four]; positivity
  rw [mellinMoment_trigRegulator_of_pos_aux 1 z (by rw [hcot1]; norm_num) hsin]
  simp only [Real.cos_zero, inv_one, one_mul, add_zero]
  change (z.factorial : ℝ) * Real.sin φ ^ (z + 1) * Real.cos (((z + 1 : ℕ) : ℝ) * φ) = _
  rw [hφ, Real.sin_pi_div_four]
  have hpow2 : (Real.sqrt 2 / 2) ^ (z + 1) = (2 : ℝ) ^ (-(1 + (z : ℝ)) / 2) := by
    have hsq : Real.sqrt 2 / 2 = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = 1 / 2 - 1 by norm_num,
        Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hpow2]
  have hcos_eq : Real.cos (((z + 1 : ℕ) : ℝ) * (Real.pi / 4)) =
      Real.cos (Real.pi / 4 * ((z : ℝ) + 1)) := by
    congr 1; push_cast; ring
  rw [hcos_eq]; ring

/-- `expCosRegulator` is an enhanced regulator of order $1$ (line 289). -/
theorem expCosRegulator_isEnhancedOrder_one : IsEnhancedOrder 1 expCosRegulator := by
  rw [expCosRegulator_eq_trigRegulator]
  exact trigRegulator_zero_isEnhancedOrder le_rfl

/-- `expCosRegulator` is an enhanced regulator of order $4m + 1$ for every $m \in \mathbb{N}$
(Section 2.2, line 292). -/
theorem expCosRegulator_isEnhancedOrder_four_mul (m : ℕ) :
    IsEnhancedOrder (4 * m + 1) expCosRegulator := by
  refine (isEnhancedOrder_iff _ _).mpr ⟨isRegulator_expCosRegulator, ?_⟩
  rw [mellinMoment_expCosRegulator]
  have harg : Real.pi / 4 * (((4 * m + 1 : ℕ) : ℝ) + 1) =
      Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- Convergence of the $e^{-x}\cos x$-smoothed linear divergent series to $-1/12$ (line 290):
$\lim_{N \to \infty} \sum_{n=1}^\infty n e^{-n/N} \cos(n/N) = -1/12$. -/
theorem tendsto_sum_pnat_mul_expCosRegulator :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (n : ℝ) * expCosRegulator ((n : ℝ) / N))
      atTop (𝓝 (-1 / 12)) :=
  tendsto_smoothed_linear_of_isEnhancedOrder expCosRegulator_isEnhancedOrder_one

/-- Periodicity of enhancedness for `\eqref{etaz}` at $\theta = 0$ (line 292): for $z \ge 1$ and
any $m \in \mathbb{N}$, `trigRegulator z 0` is enhanced of order $z + 2(z + 1)m$. -/
theorem trigRegulator_zero_isEnhancedOrder_periodic {z : ℕ} (hz : 1 ≤ z) (m : ℕ) :
    IsEnhancedOrder (z + 2 * (z + 1) * m) (trigRegulator z 0) := by
  refine (isEnhancedOrder_iff _ _).mpr ⟨isRegulator_trigRegulator_zero hz, ?_⟩
  obtain ⟨hφ0, hφπ⟩ := trigRegulator_zero_angle_mem_Ioo hz
  have hsin : Real.sin ((Real.pi / 2 - 0) / (z + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).ne'
  rw [mellinMoment_trigRegulator_of_pos_aux z (z + 2 * (z + 1) * m)
    (cot_pos_of_pos_of_lt_pi_div_two hφ0 hφπ) hsin]
  have hz0 : (z : ℝ) + 1 ≠ 0 := by positivity
  have harg :
      ((z + 2 * (z + 1) * m + 1 : ℕ) : ℝ) * ((Real.pi / 2 - 0) / (z + 1)) + 0 =
        Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast
    field_simp [hz0]
    ring
  rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero, mul_zero]

/-! ### 2. Algorithm 1: Power Substitution $\eta_{[z]}(x) = \eta_{[0]}(x^{z+1})$ -/

/-- Algorithm 1 enhanced regulator construction (line 295):
$\eta_{[z]}(x) = \eta_{[0]}(x^{z+1})$. -/
def alg1Regulator (η₀ : ℝ → ℝ) (z : ℕ) (x : ℝ) : ℝ :=
  η₀ (x ^ (z + 1))

/-- Unapplied definitional unfolding of `alg1Regulator`. -/
theorem alg1Regulator_def (η₀ : ℝ → ℝ) (z : ℕ) :
    alg1Regulator η₀ z = fun x : ℝ ↦ η₀ (x ^ (z + 1)) := by
  rfl

/-- Evaluation formula for `alg1Regulator η₀ z x`. -/
@[simp]
theorem alg1Regulator_apply (η₀ : ℝ → ℝ) (z : ℕ) (x : ℝ) :
    alg1Regulator η₀ z x = η₀ (x ^ (z + 1)) := by
  rfl

/-- `alg1Regulator η₀ z` is a regulator whenever `η₀` is a regulator. -/
theorem isRegulator_alg1Regulator {η₀ : ℝ → ℝ} (hη₀ : IsRegulator η₀) (z : ℕ) :
    IsRegulator (alg1Regulator η₀ z) := by
  refine (isRegulator_iff _).mpr ⟨hη₀.isHalfLineSchwartz.comp_pow_succ z, ?_⟩
  simp [alg1Regulator_apply, hη₀.eval_zero]

/-- Change-of-variables identity for Algorithm 1:
$C_z[\eta_{[0]}(\cdot^{z+1})] = \frac{1}{z+1} C_0[\eta_{[0]}]$. -/
theorem mellinMoment_alg1Regulator (η₀ : ℝ → ℝ) (z : ℕ) :
    mellinMoment z (alg1Regulator η₀ z) = mellinMoment 0 η₀ / ((z : ℝ) + 1) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (z + 1)
  let f' : ℝ → ℝ := fun x ↦ ((z + 1 : ℕ) : ℝ) * x ^ z
  have hf_img : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, f]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ pow_pos hx _, fun hu ↦ ?_⟩
    refine ⟨u ^ ((1 : ℝ) / ((z + 1 : ℕ) : ℝ)), Real.rpow_pos_of_pos hu _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    have hz0 : ((z + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hz0, Real.rpow_one]
  have hf_inj : InjOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) (Nat.succ_ne_zero z)).mp hxy
  have hf_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi (0 : ℝ)) x := fun x _ ↦
    (hasDerivAt_pow (z + 1) x).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hf_deriv hf_inj η₀
  rw [hf_img] at hcov
  have hm0 : mellinMoment 0 η₀ = ∫ u in Ioi (0 : ℝ), η₀ u := by
    simp [mellinMoment_def]
  have hrhs : (∫ x in Ioi (0 : ℝ), |f' x| • η₀ (f x)) =
      ((z : ℝ) + 1) * mellinMoment z (alg1Regulator η₀ z) := by
    rw [mellinMoment_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hf'_nonneg : 0 ≤ f' x := mul_nonneg (by positivity) (pow_nonneg (le_of_lt hx) z)
    rw [smul_eq_mul, abs_of_nonneg hf'_nonneg]
    dsimp only [f, f']
    simp only [alg1Regulator_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [hm0, hcov, hrhs]
  have hz0 : (z : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hz0]

/-- Algorithm 1 theorem (Section 2.2, line 295): if `η₀` is an enhanced regulator of order $0$,
then `alg1Regulator η₀ z` is an enhanced regulator of order $z$. -/
theorem alg1Regulator_isEnhancedOrder {η₀ : ℝ → ℝ} (hη₀ : IsEnhancedOrder 0 η₀) (z : ℕ) :
    IsEnhancedOrder z (alg1Regulator η₀ z) := by
  obtain ⟨hreg, hm0⟩ := (isEnhancedOrder_iff 0 η₀).mp hη₀
  refine (isEnhancedOrder_iff _ _).mpr ⟨isRegulator_alg1Regulator hreg z, ?_⟩
  rw [mellinMoment_alg1Regulator, hm0, zero_div]

/-! ### 3. Algorithm 2: Repeated Differentiation on Single Orders and `[r, s]` -/

private lemma iteratedDeriv_pow_eq (n m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ y ^ n) x = (Nat.descFactorial n m : ℝ) * x ^ (n - m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun y : ℝ ↦ (Nat.descFactorial n m : ℝ) * y ^ (n - m))
          ((Nat.descFactorial n m : ℝ) * ((n - m : ℕ) : ℝ) * x ^ (n - m - 1)) x := by
        convert (hasDerivAt_pow (n - m) x).const_mul (Nat.descFactorial n m : ℝ) using 1
        ring
      rw [hd.deriv, Nat.descFactorial_succ, show n - (m + 1) = n - m - 1 by omega]
      push_cast; ring

private lemma descFactorial_cast_eq_div {z k : ℕ} (hkz : k ≤ z) :
    (Nat.descFactorial z k : ℝ) = (z.factorial : ℝ) / ((z - k).factorial : ℝ) := by
  have hmul : z.descFactorial k * (z - k).factorial = z.factorial := by
    calc
      z.descFactorial k * (z - k).factorial
          = z.choose k * k.factorial * (z - k).factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ = z.factorial := Nat.choose_mul_factorial_mul_factorial hkz
  have hfact : ((z - k).factorial : ℝ) ≠ 0 := by positivity
  have hmul_r : (Nat.descFactorial z k : ℝ) * ((z - k).factorial : ℝ) = (z.factorial : ℝ) := by
    exact_mod_cast hmul
  exact eq_div_of_mul_eq hfact hmul_r

/-- Exact antiderivative identity `\eqref{298}` / `\eqref{328}` for Algorithm 2: for `z ≤ s` and
any `IsHalfLineSchwartz χ`,
$\frac{d}{dx} \sum_{k=0}^z (-1)^k \frac{z!}{(z-k)!} x^{z-k} \chi^{(s-k)}(x)
= x^z \chi^{(s+1)}(x)$. -/
theorem alg2_antiderivative_hasDerivAt {χ : ℝ → ℝ} (hχ : IsHalfLineSchwartz χ) {z s : ℕ}
    (hzs : z ≤ s) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (z + 1),
        (-1 : ℝ) ^ k * ((z.factorial : ℝ) / ((z - k).factorial : ℝ)) *
          t ^ (z - k) * iteratedDeriv (s - k) χ t)
      (x ^ z * iteratedDeriv (s + 1) χ x) x := by
  have hfun_eq :
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (z + 1),
        (-1 : ℝ) ^ k * ((z.factorial : ℝ) / ((z - k).factorial : ℝ)) *
          t ^ (z - k) * iteratedDeriv (s - k) χ t) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (z + 1),
        (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) *
          t ^ (z - k) * iteratedDeriv (s - k) χ t := by
    funext t
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [descFactorial_cast_eq_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hfun_eq]
  let U : ℕ → ℝ := fun k ↦
    if k ≤ z then
      (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) * x ^ (z - k) * iteratedDeriv (s - k + 1) χ x
    else 0
  have hterm : ∀ k ∈ Finset.range (z + 1),
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) *
        t ^ (z - k) * iteratedDeriv (s - k) χ t) (U k - U (k + 1)) x := by
    intro k hk
    have hkz : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hd_chi : HasDerivAt (iteratedDeriv (s - k) χ) (iteratedDeriv (s - k + 1) χ x) x := by
      have hcd1 : DifferentiableAt ℝ (iteratedDeriv (s - k) χ) x :=
        ((hχ.contDiff ((s - k + 1 : ℕ))).differentiable_iteratedDeriv (s - k)
          (WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_add_one (s - k))))).differentiableAt
      rw [iteratedDeriv_succ]
      exact hcd1.hasDerivAt
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (z - k))
        (((z - k : ℕ) : ℝ) * x ^ (z - k - 1)) x :=
      hasDerivAt_pow (z - k) x
    have hprod := (hd_pow.mul hd_chi).const_mul ((-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ))
    have hfn : (fun t : ℝ ↦ (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) *
        t ^ (z - k) * iteratedDeriv (s - k) χ t) =
        fun t : ℝ ↦ ((-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ)) *
          (t ^ (z - k) * iteratedDeriv (s - k) χ t) := by
      funext t; ring
    rw [hfn]
    convert hprod using 1
    by_cases hkz_eq : k = z
    · subst hkz_eq
      simp only [U, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        show ¬ (k + 1 ≤ k) by omega, sub_zero, Nat.cast_zero, zero_mul]
      ring
    · have hkz_lt : k < z := lt_of_le_of_ne hkz hkz_eq
      have hUk : U k = (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) *
          x ^ (z - k) * iteratedDeriv (s - k + 1) χ x := by simp [U, hkz]
      have hUk1 : U (k + 1) = (-1 : ℝ) ^ (k + 1) * (Nat.descFactorial z (k + 1) : ℝ) *
          x ^ (z - (k + 1)) * iteratedDeriv (s - (k + 1) + 1) χ x := by
        simp [U, Nat.succ_le_of_lt hkz_lt]
      rw [hUk, hUk1, Nat.descFactorial_succ, show z - (k + 1) = z - k - 1 by omega,
        show s - (k + 1) + 1 = s - k by omega]
      push_cast
      rw [pow_succ]
      ring
  have hsum := HasDerivAt.sum hterm
  have hteles : (∑ k ∈ Finset.range (z + 1), (U k - U (k + 1))) =
      x ^ z * iteratedDeriv (s + 1) χ x := by
    have hsub := Finset.sum_range_sub' U (z + 1)
    have hU0 : U 0 = x ^ z * iteratedDeriv (s + 1) χ x := by simp [U]
    have hUz1 : U (z + 1) = 0 := by simp [U]
    rw [hsub, hU0, hUz1, sub_zero]
  rw [show (fun t : ℝ ↦ ∑ k ∈ Finset.range (z + 1),
      (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) * t ^ (z - k) * iteratedDeriv (s - k) χ t) =
      ∑ k ∈ Finset.range (z + 1), fun t : ℝ ↦
        (-1 : ℝ) ^ k * (Nat.descFactorial z k : ℝ) * t ^ (z - k) * iteratedDeriv (s - k) χ t from
    by funext t; simp only [Finset.sum_apply]]
  rw [← hteles]
  exact hsum

/-- Closed-form Mellin moment of `iteratedDeriv (s + 1) χ` for `z ≤ s`:
$C_z[\chi^{(s+1)}] = (-1)^{z+1} z!\, \chi^{(s-z)}(0)$. -/
theorem mellinMoment_iteratedDeriv {χ : ℝ → ℝ} (hχ : IsHalfLineSchwartz χ) {z s : ℕ}
    (hzs : z ≤ s) :
    mellinMoment z (iteratedDeriv (s + 1) χ) =
      (-1 : ℝ) ^ (z + 1) * (z.factorial : ℝ) * iteratedDeriv (s - z) χ 0 := by
  let F : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (z + 1),
    (-1 : ℝ) ^ k * ((z.factorial : ℝ) / ((z - k).factorial : ℝ)) *
      t ^ (z - k) * iteratedDeriv (s - k) χ t
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x ^ z * iteratedDeriv (s + 1) χ x) x :=
    fun x _ ↦ alg2_antiderivative_hasDerivAt hχ hzs x
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ z * iteratedDeriv (s + 1) χ x) (Ioi (0 : ℝ)) :=
    (hχ.iteratedDeriv_halfLineSchwartz (s + 1)).integrableOn_pow_mul z
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (z + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (z - k) * iteratedDeriv (s - k) χ t) atTop (𝓝 0) :=
      hχ.tendsto_pow_mul_iteratedDeriv_atTop (z - k) (s - k)
    have hc : Tendsto (fun t : ℝ ↦
        ((-1 : ℝ) ^ k * ((z.factorial : ℝ) / ((z - k).factorial : ℝ))) *
          (t ^ (z - k) * iteratedDeriv (s - k) χ t)) atTop (𝓝 0) := by
      simpa using h1.const_mul _
    exact hc.congr fun t ↦ by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = (-1 : ℝ) ^ z * (z.factorial : ℝ) * iteratedDeriv (s - z) χ 0 := by
    dsimp only [F]
    have hterm : ∀ k ∈ Finset.range (z + 1),
        (-1 : ℝ) ^ k * ((z.factorial : ℝ) / ((z - k).factorial : ℝ)) *
          (0 : ℝ) ^ (z - k) * iteratedDeriv (s - k) χ 0 =
          if k = z then (-1 : ℝ) ^ z * (z.factorial : ℝ) * iteratedDeriv (s - z) χ 0 else 0 := by
      intro k hk
      have hkz : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkeq : k = z
      · subst hkeq; simp
      · have hne : z - k ≠ 0 := by omega
        simp [hkeq, zero_pow hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  rw [mellinMoment_def, hftc, hF0, zero_sub, pow_succ']
  ring

/-- Algorithm 2 (single order, lines 296–300): if `χ` is half-line Schwartz with `χ 0 = 0` and
`iteratedDeriv (z + 1) χ 0 = 1`, then `iteratedDeriv (z + 1) χ` is an enhanced regulator of
order $z$. -/
theorem alg2_single_isEnhancedOrder {χ : ℝ → ℝ} (hχ : IsHalfLineSchwartz χ) (z : ℕ)
    (h0 : χ 0 = 0) (h1 : iteratedDeriv (z + 1) χ 0 = 1) :
    IsEnhancedOrder z (iteratedDeriv (z + 1) χ) := by
  refine (isEnhancedOrder_iff _ _).mpr
    ⟨(isRegulator_iff _).mpr ⟨hχ.iteratedDeriv_halfLineSchwartz (z + 1), h1⟩, ?_⟩
  rw [mellinMoment_iteratedDeriv hχ le_rfl, Nat.sub_self, iteratedDeriv_zero, h0, mul_zero]

/-- Generalized Algorithm 2 (order range $[r, s]$, lines 326–329): if `r ≤ s`, `χ` is half-line
Schwartz, $\chi^{(k)}(0) = 0$ for all $k \in [0, s - r]$, and $\chi^{(s+1)}(0) = 1$, then
$\chi^{(s+1)}$ is an enhanced regulator of order $[r, s]$. -/
theorem alg2_range_isEnhancedRange {χ : ℝ → ℝ} (hχ : IsHalfLineSchwartz χ) {r s : ℕ}
    (hrs : r ≤ s) (h0 : ∀ k ∈ Finset.Icc 0 (s - r), iteratedDeriv k χ 0 = 0)
    (h1 : iteratedDeriv (s + 1) χ 0 = 1) :
    IsEnhancedRange r s (iteratedDeriv (s + 1) χ) := by
  refine (isEnhancedRange_iff _ _ _).mpr
    ⟨(isRegulator_iff _).mpr ⟨hχ.iteratedDeriv_halfLineSchwartz (s + 1), h1⟩, ?_⟩
  intro z hz
  have hzs : z ≤ s := (Finset.mem_Icc.mp hz).2
  have hzr : r ≤ z := (Finset.mem_Icc.mp hz).1
  rw [mellinMoment_iteratedDeriv hχ hzs,
    h0 (s - z) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩), mul_zero]

/-! ### 4. Laguerre Enhanced Regulators of Order `[0, s]` -/

/-- Auxiliary Laguerre generator `\eqref{330}`: $\chi(x) = e^{-x} \frac{x^{s+1}}{(s+1)!}$. -/
noncomputable def laguerreChi (s : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ (s + 1) / ((s + 1).factorial : ℝ)

/-- Unapplied definitional unfolding of `laguerreChi`. -/
theorem laguerreChi_def (s : ℕ) :
    laguerreChi s = fun x : ℝ ↦ Real.exp (-x) * x ^ (s + 1) / ((s + 1).factorial : ℝ) := by
  rfl

/-- Evaluation formula for `laguerreChi s x`. -/
@[simp]
theorem laguerreChi_apply (s : ℕ) (x : ℝ) :
    laguerreChi s x = Real.exp (-x) * x ^ (s + 1) / ((s + 1).factorial : ℝ) := by
  rfl

/-- Laguerre enhanced regulator of order `[0, s]` `\eqref{332}`:
$\eta_{[0, s]}(x) = e^{-x} \sum_{k=0}^{s+1} \binom{s+1}{k} \frac{(-x)^k}{k!}$. -/
noncomputable def laguerreRegulator (s : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ k ∈ Finset.range (s + 2),
    ((s + 1).choose k : ℝ) * (-x) ^ k / (k.factorial : ℝ)

/-- Unapplied definitional unfolding of `laguerreRegulator`. -/
theorem laguerreRegulator_def (s : ℕ) :
    laguerreRegulator s = fun x : ℝ ↦ Real.exp (-x) * ∑ k ∈ Finset.range (s + 2),
      ((s + 1).choose k : ℝ) * (-x) ^ k / (k.factorial : ℝ) := by
  rfl

/-- Evaluation formula for `laguerreRegulator s x`. -/
@[simp]
theorem laguerreRegulator_apply (s : ℕ) (x : ℝ) :
    laguerreRegulator s x = Real.exp (-x) * ∑ k ∈ Finset.range (s + 2),
      ((s + 1).choose k : ℝ) * (-x) ^ k / (k.factorial : ℝ) := by
  rfl

/-- `laguerreChi s` belongs to `IsHalfLineSchwartz`. -/
theorem isHalfLineSchwartz_laguerreChi (s : ℕ) :
    IsHalfLineSchwartz (laguerreChi s) := by
  have hs := (isHalfLineSchwartz_exp_neg.mul_pow (s + 1)).smul (((s + 1).factorial : ℝ)⁻¹)
  convert hs using 2 with x
  simp only [laguerreChi_apply]
  ring

private lemma iteratedDeriv_exp_neg_eq (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ Real.exp (-y)) x = (-1 : ℝ) ^ j * Real.exp (-x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ j * Real.exp (-y))
          ((-1 : ℝ) ^ j * (-Real.exp (-x))) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
        exact h1.const_mul ((-1 : ℝ) ^ j)
      rw [hd.deriv, pow_succ']; ring

/-- All derivatives of `laguerreChi s` up to order `s` vanish at `0`. -/
theorem iteratedDeriv_laguerreChi_zero_of_le {s k : ℕ} (hks : k ≤ s) :
    iteratedDeriv k (laguerreChi s) 0 = 0 := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (-y)
  let g : ℝ → ℝ := fun y ↦ y ^ (s + 1)
  have heq : laguerreChi s = (((s + 1).factorial : ℝ)⁻¹) • (f * g) := by
    funext x; simp [laguerreChi_apply, f, g, smul_eq_mul]; ring
  rw [heq, iteratedDeriv_const_smul_field]
  have hf_cd : ContDiffAt ℝ k f 0 := contDiff_id.neg.exp.contDiffAt
  have hg_cd : ContDiffAt ℝ k g 0 := (contDiff_id.pow (s + 1)).contDiffAt
  rw [iteratedDeriv_mul hf_cd hg_cd]
  have hsum0 : ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (k.choose i : ℝ) * iteratedDeriv i f 0 *
      iteratedDeriv (k - i) (fun y : ℝ ↦ y ^ (s + 1)) 0 = 0
    rw [iteratedDeriv_pow_eq (s + 1) (k - i) 0, zero_pow (by omega : s + 1 - (k - i) ≠ 0)]
    ring
  rw [hsum0, smul_zero]

/-- Exact derivative identity relating `\eqref{330}` and `\eqref{332}`:
$\eta_{[0, s]}(x) = \frac{d^{s+1}}{dx^{s+1}}\left(e^{-x}\frac{x^{s+1}}{(s+1)!}\right)$. -/
theorem laguerreRegulator_eq_iteratedDeriv (s : ℕ) :
    laguerreRegulator s = iteratedDeriv (s + 1) (laguerreChi s) := by
  funext x
  let f : ℝ → ℝ := fun y ↦ Real.exp (-y)
  let g : ℝ → ℝ := fun y ↦ y ^ (s + 1)
  have heq : laguerreChi s = (((s + 1).factorial : ℝ)⁻¹) • (f * g) := by
    funext y; simp [laguerreChi_apply, f, g, smul_eq_mul]; ring
  rw [heq, iteratedDeriv_const_smul_field,
    iteratedDeriv_mul (f := f) (g := g) contDiff_id.neg.exp.contDiffAt
      (contDiff_id.pow (s + 1)).contDiffAt,
    smul_eq_mul, laguerreRegulator_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change Real.exp (-x) * (((s + 1).choose k : ℝ) * (-x) ^ k / (k.factorial : ℝ)) =
    ((s + 1).factorial : ℝ)⁻¹ * ((s + 1).choose k *
      iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y)) x *
      iteratedDeriv (s + 1 - k) (fun y : ℝ ↦ y ^ (s + 1)) x)
  rw [iteratedDeriv_exp_neg_eq k x, iteratedDeriv_pow_eq (s + 1) (s + 1 - k) x,
    show s + 1 - (s + 1 - k) = k by omega,
    descFactorial_cast_eq_div (by omega : s + 1 - k ≤ s + 1),
    show s + 1 - (s + 1 - k) = k by omega]
  have hfact_s : ((s + 1).factorial : ℝ) ≠ 0 := by positivity
  have hfact_k : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [neg_eq_neg_one_mul x, mul_pow]
  field_simp [hfact_s, hfact_k]

/-- Normalization $\eta_{[0, s]}(0) = 1$ for the Laguerre regulator. -/
theorem laguerreRegulator_eval_zero (s : ℕ) : laguerreRegulator s 0 = 1 := by
  rw [laguerreRegulator_apply, neg_zero, Real.exp_zero, one_mul]
  have hterm : ∀ k ∈ Finset.range (s + 2),
      ((s + 1).choose k : ℝ) * (0 : ℝ) ^ k / (k.factorial : ℝ) =
        if k = 0 then 1 else 0 := by
    intro k _
    rcases k with _ | k
    · simp
    · simp [zero_pow (Nat.succ_ne_zero k)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Laguerre regulators `\eqref{332}` are enhanced regulators of order $[0, s]$
(lines 330–333). -/
theorem laguerreRegulator_isEnhancedRange (s : ℕ) :
    IsEnhancedRange 0 s (laguerreRegulator s) := by
  rw [laguerreRegulator_eq_iteratedDeriv]
  refine alg2_range_isEnhancedRange (isHalfLineSchwartz_laguerreChi s) (Nat.zero_le s)
    (fun k hk ↦ ?_) ?_
  · simp only [Nat.sub_zero] at hk
    exact iteratedDeriv_laguerreChi_zero_of_le (Finset.mem_Icc.mp hk).2
  · rw [← laguerreRegulator_eq_iteratedDeriv]
    exact laguerreRegulator_eval_zero s

/-- Divergence-free polynomial summation using the Laguerre enhanced regulator of order
$[0, s]$. -/
theorem tendsto_smoothed_poly_laguerre (s : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun N : ℝ ↦
      ∑' n : ℕ+, (∑ z ∈ Finset.range (s + 1), c z * (n : ℝ) ^ z) *
        laguerreRegulator s ((n : ℝ) / N))
      atTop (𝓝 (∑ z ∈ Finset.range (s + 1), c z * (riemannZeta (-(z : ℂ))).re)) :=
  tendsto_smoothed_poly_of_isEnhancedRange s c (laguerreRegulator_isEnhancedRange s)

/-- Divergence-free convergence of $\sum_{n=1}^\infty (n^{z-1} + n^z)\eta_{[0, z]}(n/N)$ to
$\mathrm{Re}\,\zeta(1-z) + \mathrm{Re}\,\zeta(-z)$ for $z \ge 1$ using the Laguerre regulator
(line 323). -/
theorem tendsto_smoothed_two_pows_laguerre {z : ℕ} (hz : 1 ≤ z) :
    Tendsto (fun N : ℝ ↦
      ∑' n : ℕ+, ((n : ℝ) ^ (z - 1) + (n : ℝ) ^ z) * laguerreRegulator z ((n : ℝ) / N))
      atTop (𝓝 ((riemannZeta (1 - (z : ℂ))).re + (riemannZeta (-(z : ℂ))).re)) :=
  tendsto_smoothed_two_pows_of_isEnhancedRange hz (laguerreRegulator_isEnhancedRange z)

end Papers.arxiv_2401_10981
