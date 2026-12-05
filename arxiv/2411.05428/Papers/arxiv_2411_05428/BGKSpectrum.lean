module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Exact
   Non-Local Hydrodynamics Predict Rarefaction Effects", arXiv:2411.05428 (v1),
   https://arxiv.org/abs/2411.05428. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05428.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Theory of the 1D Linearized BGK Shear Mode

This module formalizes the spectral theory of the one-dimensional linearized BGK shear mode
used in Kogelbauer and Karlin, *Exact Non-Local Hydrodynamics Predict Rarefaction Effects*
(`arXiv:2411.05428v1`, eqs. (2)–(3), (13), (18)–(21), and line 280):

- Full-line integral representation of the plasma dispersion function `Z(ζ) = Z^+(ζ) - Z^+(-ζ)`
  and its imaginary-axis reduction `Z(i y) = i F(y)`.
- Continuity, strict monotonicity, boundary limits (`F(0^+) = √(π/2)`, `F(+∞) = 0`), and
  two-sided algebraic expansion `y⁻¹ - y⁻³ ≤ F(y) ≤ y⁻¹ - y⁻³ + 3 y⁻⁵` of `bgkDispersionFn`.
- Existence and uniqueness of the BGK shear eigenvalue `bgkShearMode` strictly below the
  critical wave number `k_crit = √(π/2) / τ`, its constant extension `-1/τ` for `|k| ≥ k_crit`,
  continuity on `ℝ`, and Chapman–Enskog asymptotics `λ̂(k) = -τ k² + O(k⁴)`.
- The BGK shear eigenfunction `bgkShearEigenfunction`, its unit Maxwellian integral, conjugate
  symmetry, and satisfaction of the 1D linearized BGK eigenvalue equation `bgkShearOp`.
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real
open MeasureTheory Set Filter Topology Asymptotics

/-! ### Helper for Strict Positivity of Integrals on `(0, ∞)` -/

private theorem setIntegral_Ioi_pos_of_continuousOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0)) (hint : IntegrableOn f (Ioi 0))
    (hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) {x₀ : ℝ} (hx₀ : 0 < x₀) (hpos : 0 < f x₀) :
    0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hca : ContinuousAt f x₀ := hcont.continuousAt (Ioi_mem_nhds hx₀)
  have hev : ∀ᶠ x in 𝓝 x₀, f x₀ / 2 < f x := hca.eventually (lt_mem_nhds (half_lt_self hpos))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hball⟩
  set δ := min (r / 2) (x₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hx₀)
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    have h1 : δ ≤ x₀ / 2 := min_le_right _ _
    exact mem_Ioi.mpr (by linarith [hx.1])
  have hlow : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), f x₀ / 2 ≤ f x := by
    intro x hx
    have h1 : δ ≤ r / 2 := min_le_left _ _
    have hdist : dist x x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact (hball hdist).le
  have hconst_int : IntegrableOn (fun _ : ℝ => f x₀ / 2) (Icc (x₀ - δ) (x₀ + δ)) :=
    integrableOn_const (by simp)
  have hmono1 : (∫ _ in Icc (x₀ - δ) (x₀ + δ), f x₀ / 2) ≤
      ∫ x in Icc (x₀ - δ) (x₀ + δ), f x :=
    setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Icc hlow
  have hmono2 : (∫ x in Icc (x₀ - δ) (x₀ + δ), f x) ≤ ∫ x in Ioi (0 : ℝ), f x :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)
      (Eventually.of_forall hsub)
  have hvol : ∫ _ in Icc (x₀ - δ) (x₀ + δ), (f x₀ / 2 : ℝ) = (2 * δ) * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hstrict : 0 < (2 * δ) * (f x₀ / 2) := by positivity
  linarith

/-! ### Plasma Dispersion Integrability and Imaginary-Axis Reduction -/

/-- For `ζ` off the real axis (`ζ.im ≠ 0`), `v ↦ f^{eq}(v) / (v - ζ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_maxwellian_div {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    IntegrableOn (fun v : ℝ => (maxwellian v : ℂ) / ((v : ℂ) - ζ)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => (maxwellian v : ℂ) / ((v : ℂ) - ζ)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div (Complex.continuous_ofReal.comp continuous_maxwellian).continuousOn
      (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
    intro v _ h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.zero_im] at him
    exact hζ him
  refine (integrable_maxwellian.integrableOn.div_const |ζ.im|).mono' hmeas ?_
  filter_upwards with v
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (maxwellian_pos v).le]
  have hden : |ζ.im| ≤ ‖(v : ℂ) - ζ‖ := by
    have h1 := Complex.abs_im_le_norm ((v : ℂ) - ζ)
    simpa [abs_neg] using h1
  exact div_le_div_of_nonneg_left (maxwellian_pos v).le (abs_pos.mpr hζ) hden

private theorem integrable_maxwellian_div {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    Integrable (fun v : ℝ => (maxwellian v : ℂ) / ((v : ℂ) - ζ)) := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => (maxwellian v : ℂ) / ((v : ℂ) - ζ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.div (Complex.continuous_ofReal.comp continuous_maxwellian)
      (Complex.continuous_ofReal.sub continuous_const) ?_
    intro v h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.zero_im] at him
    exact hζ him
  refine (integrable_maxwellian.div_const |ζ.im|).mono' hmeas ?_
  filter_upwards with v
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (maxwellian_pos v).le]
  have hden : |ζ.im| ≤ ‖(v : ℂ) - ζ‖ := by
    have h1 := Complex.abs_im_le_norm ((v : ℂ) - ζ)
    simpa [abs_neg] using h1
  exact div_le_div_of_nonneg_left (maxwellian_pos v).le (abs_pos.mpr hζ) hden

/-- Full-line integral representation `Z(ζ) = (1/√(2π)) ∫_{-∞}^∞ e^{-v²/2} / (v - ζ) dv`
for `ζ ∉ ℝ` (main.tex lines 230–232). -/
theorem plasmaDispersion_eq_full_integral {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    plasmaDispersion ζ = ∫ v : ℝ, (maxwellian v : ℂ) / ((v : ℂ) - ζ) := by
  rw [plasmaDispersion_def, incompletePlasmaDispersion_def, incompletePlasmaDispersion_def]
  have hint := integrable_maxwellian_div hζ
  have hsplit : (∫ v : ℝ, (maxwellian v : ℂ) / ((v : ℂ) - ζ)) =
      (∫ v in Iic (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - ζ)) +
      (∫ v in Ioi (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - ζ)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : (∫ v in Iic (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - ζ)) =
      -∫ v in Ioi (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - (-ζ)) := by
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun v : ℝ => (maxwellian v : ℂ) / ((v : ℂ) - ζ))
    rw [neg_zero] at hcomp
    rw [← hcomp, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [maxwellian_neg, Complex.ofReal_neg, sub_neg_eq_add]
    rw [show -(v : ℂ) - ζ = -((v : ℂ) + ζ) by ring, div_neg]
  rw [hsplit, hneg]
  ring

/-- The real BGK dispersion function
`F(y) = 2 ∫₀^∞ f^{eq}(v) · y / (v² + y²) dv` for `y > 0`. -/
noncomputable def bgkDispersionFn (y : ℝ) : ℝ :=
  2 * ∫ v in Ioi (0 : ℝ), maxwellian v * (y / (v ^ 2 + y ^ 2))

theorem bgkDispersionFn_def (y : ℝ) :
    bgkDispersionFn y = 2 * ∫ v in Ioi (0 : ℝ), maxwellian v * (y / (v ^ 2 + y ^ 2)) := by rfl

private theorem integrableOn_bgkDispersion_integrand {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v : ℝ => maxwellian v * (y / (v ^ 2 + y ^ 2))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => maxwellian v * (y / (v ^ 2 + y ^ 2))) (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_maxwellian.mul (continuous_const.div ?_ (fun v => by positivity))
    fun_prop
  refine (integrable_maxwellian.integrableOn.mul_const y⁻¹).mono' hmeas ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (by have := maxwellian_pos v; positivity)]
  have hle : y / (v ^ 2 + y ^ 2) ≤ y⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy]
    nlinarith
  exact mul_le_mul_of_nonneg_left hle (maxwellian_pos v).le

/-- Imaginary-axis evaluation `Z(i y) = i F(y)` for `y > 0`. -/
theorem plasmaDispersion_imag_eq {y : ℝ} (hy : 0 < y) :
    plasmaDispersion (Complex.I * (y : ℂ)) = Complex.I * (bgkDispersionFn y : ℂ) := by
  rw [plasmaDispersion_def, incompletePlasmaDispersion_def, incompletePlasmaDispersion_def,
    bgkDispersionFn_def]
  have him1 : (Complex.I * (y : ℂ)).im ≠ 0 := by simp [hy.ne']
  have him2 : (-(Complex.I * (y : ℂ))).im ≠ 0 := by simp [hy.ne']
  rw [← integral_sub (integrableOn_Ioi_maxwellian_div him1) (integrableOn_Ioi_maxwellian_div him2)]
  have hcongr : ∀ v ∈ Ioi (0 : ℝ),
      (maxwellian v : ℂ) / ((v : ℂ) - Complex.I * (y : ℂ)) -
      (maxwellian v : ℂ) / ((v : ℂ) - -(Complex.I * (y : ℂ))) =
      (2 * Complex.I) * ((maxwellian v * (y / (v ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
    intro v _
    have h1 : (v : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at him
      exact hy.ne' him
    have h2 : (v : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, one_mul, zero_add, Complex.zero_im] at him
      exact hy.ne' him
    have h3 : (v : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < v ^ 2 + y ^ 2 by positivity).ne'
    simp only [sub_neg_eq_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_pow]
    field_simp [h1, h2, h3]
    ring_nf
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hreal : ∫ v in Ioi (0 : ℝ), ((maxwellian v * (y / (v ^ 2 + y ^ 2)) : ℝ) : ℂ) =
      ((∫ v in Ioi (0 : ℝ), maxwellian v * (y / (v ^ 2 + y ^ 2)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_bgkDispersion_integrand hy)
  rw [hreal]
  ring

private theorem integrableOn_inv_sq_add_one :
    IntegrableOn (fun w : ℝ => (w ^ 2 + 1)⁻¹) (Ioi 0) := by
  have hcont : Continuous (fun w : ℝ => (w ^ 2 + 1)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun w => by positivity)
  have hcont' : Continuous (fun w : ℝ => (1 + w ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun w => by positivity)
  have hle : ∀ w ∈ Ioi (0 : ℝ), ‖(w ^ 2 + 1)⁻¹‖ ≤ (1 + w ^ 2)⁻¹ := by
    intro w _
    rw [Real.norm_of_nonneg (by positivity), add_comm]
  have hmain : IntegrableOn (fun w : ℝ => (1 + w ^ 2)⁻¹) (Ioi 0) := by
    have h1 : IntegrableOn (fun w : ℝ => (1 + w ^ 2)⁻¹) (Ioc 0 1) :=
      hcont'.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun w : ℝ => (1 + w ^ 2)⁻¹) (Ioi 1) := by
      have hp : IntegrableOn (fun w : ℝ => w ^ (-2 : ℝ)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine hp.mono' hcont'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := lt_trans zero_lt_one hw
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hw0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by linarith)
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact h1.union h2
  exact hmain.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi hle)

private theorem integral_Ioi_inv_sq_add_one :
    ∫ w in Ioi (0 : ℝ), (w ^ 2 + 1)⁻¹ = π / 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt Real.arctan (x ^ 2 + 1)⁻¹ x := by
    intro x _
    convert Real.hasDerivAt_arctan x using 1
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_inv_sq_add_one
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  simpa [Real.arctan_zero] using hftc

/-- Rescaled integral form `F(y) = √(2/π) ∫₀^∞ e^{-y² w² / 2} / (w² + 1) dw` for `y > 0`. -/
theorem bgkDispersionFn_eq_rescaled {y : ℝ} (hy : 0 < y) :
    bgkDispersionFn y =
      √(2 / π) * ∫ w in Ioi (0 : ℝ), Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1) := by
  rw [bgkDispersionFn_def]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ => maxwellian v * (y / (v ^ 2 + y ^ 2))) (0 : ℝ) hy
  rw [mul_zero] at hsub
  have hmul : ∫ v in Ioi (0 : ℝ), maxwellian v * (y / (v ^ 2 + y ^ 2)) =
      y * ∫ w in Ioi (0 : ℝ), maxwellian (y * w) * (y / ((y * w) ^ 2 + y ^ 2)) := by
    rw [← smul_eq_mul, hsub, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
  rw [hmul, ← integral_const_mul]
  have hcongr : ∀ w ∈ Ioi (0 : ℝ),
      y * (maxwellian (y * w) * (y / ((y * w) ^ 2 + y ^ 2))) =
      (√(2 * π))⁻¹ * (Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) := by
    intro w _
    rw [maxwellian_def]
    have hden : (y * w) ^ 2 + y ^ 2 = y ^ 2 * (w ^ 2 + 1) := by ring
    have hexp : -((y * w) ^ 2 / 2) = -(y ^ 2 * w ^ 2 / 2) := by ring
    rw [hden, hexp]
    have hw1 : w ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hy.ne', hw1]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : 0 < π := Real.pi_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [Real.sqrt_pos.mpr hpi, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem integrableOn_rescaled (y : ℝ) :
    IntegrableOn (fun w : ℝ => Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) (Ioi 0) := by
  have hcont : Continuous (fun w : ℝ => Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) := by
    refine Continuous.div ?_ ?_ (fun w => by positivity) <;> fun_prop
  refine integrableOn_inv_sq_add_one.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  have hexp : Real.exp (-(y ^ 2 * w ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  calc Real.exp (-(y ^ 2 * w ^ 2 / 2)) * (w ^ 2 + 1)⁻¹
      ≤ 1 * (w ^ 2 + 1)⁻¹ := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (w ^ 2 + 1)⁻¹ := one_mul _

theorem bgkDispersionFn_pos {y : ℝ} (hy : 0 < y) : 0 < bgkDispersionFn y := by
  rw [bgkDispersionFn_eq_rescaled hy]
  refine mul_pos (by positivity) ?_
  have hcont : ContinuousOn
      (fun w : ℝ => Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) (Ioi 0) :=
    (Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)).continuousOn
  exact setIntegral_Ioi_pos_of_continuousOn hcont (integrableOn_rescaled y)
    (fun w _ => by positivity) zero_lt_one (by positivity)

/-- `bgkDispersionFn` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_bgkDispersionFn : StrictAntiOn bgkDispersionFn (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [bgkDispersionFn_eq_rescaled hy₁, bgkDispersionFn_eq_rescaled hy₂]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hdiff_int : IntegrableOn
      (fun w : ℝ => Real.exp (-(y₁ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1) -
        Real.exp (-(y₂ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) (Ioi 0) :=
    (integrableOn_rescaled y₁).sub (integrableOn_rescaled y₂)
  have hpos : 0 < ∫ w in Ioi (0 : ℝ),
      (Real.exp (-(y₁ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1) -
        Real.exp (-(y₂ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) := by
    have hcont : ContinuousOn
        (fun w : ℝ => Real.exp (-(y₁ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1) -
          Real.exp (-(y₂ ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) (Ioi 0) := by
      refine (Continuous.sub ?_ ?_).continuousOn
      · refine Continuous.div ?_ ?_ (fun w => by positivity) <;> fun_prop
      · refine Continuous.div ?_ ?_ (fun w => by positivity) <;> fun_prop
    refine setIntegral_Ioi_pos_of_continuousOn hcont hdiff_int ?_ zero_lt_one ?_
    · intro w _
      have hsq : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith [mem_Ioi.mp hy₁]
      have hexp : Real.exp (-(y₂ ^ 2 * w ^ 2 / 2)) ≤ Real.exp (-(y₁ ^ 2 * w ^ 2 / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg w]
      have := div_le_div_of_nonneg_right hexp (show (0 : ℝ) ≤ w ^ 2 + 1 by positivity)
      linarith
    · have hsq : y₁ ^ 2 < y₂ ^ 2 := by nlinarith [mem_Ioi.mp hy₁]
      have hexp : Real.exp (-(y₂ ^ 2 * (1 : ℝ) ^ 2 / 2)) <
          Real.exp (-(y₁ ^ 2 * (1 : ℝ) ^ 2 / 2)) := by
        apply Real.exp_lt_exp.mpr
        linarith
      have hdiv := div_lt_div_of_pos_right hexp (show (0 : ℝ) < (1 : ℝ) ^ 2 + 1 by norm_num)
      linarith
  rw [integral_sub (integrableOn_rescaled y₁) (integrableOn_rescaled y₂)] at hpos
  linarith

private theorem continuous_bgkDispersionFn_rescaled :
    Continuous (fun y : ℝ => √(2 / π) * ∫ w in Ioi (0 : ℝ),
      Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) := by
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun w : ℝ => (w ^ 2 + 1)⁻¹) ?_ ?_
    integrableOn_inv_sq_add_one ?_
  · intro y
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun w => by positivity)).aestronglyMeasurable
  · intro y
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    have hexp : Real.exp (-(y ^ 2 * w ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    calc Real.exp (-(y ^ 2 * w ^ 2 / 2)) * (w ^ 2 + 1)⁻¹
        ≤ 1 * (w ^ 2 + 1)⁻¹ := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = (w ^ 2 + 1)⁻¹ := one_mul _
  · filter_upwards with w
    refine Continuous.div ?_ continuous_const (fun _ => by positivity)
    fun_prop

theorem continuousOn_bgkDispersionFn : ContinuousOn bgkDispersionFn (Ioi 0) :=
  continuous_bgkDispersionFn_rescaled.continuousOn.congr fun _ hy =>
    bgkDispersionFn_eq_rescaled hy

/-- Right-hand limit `lim_{y → 0⁺} F(y) = √(π/2)`, yielding the critical wave number
`k_crit = √(π/2) / τ` (eq. (21), main.tex line 236). -/
theorem tendsto_bgkDispersionFn_zero_right :
    Tendsto bgkDispersionFn (𝓝[>] 0) (𝓝 √(π / 2)) := by
  have hval : √(2 / π) * ∫ w in Ioi (0 : ℝ),
      Real.exp (-((0 : ℝ) ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1) = √(π / 2) := by
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, neg_zero, Real.exp_zero,
      one_div]
    rw [integral_Ioi_inv_sq_add_one]
    have hpi : 0 < π := Real.pi_pos
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hpi.le]
    field_simp [Real.sqrt_pos.mpr hpi, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hpi.le]
    ring
  have htend : Tendsto
      (fun y : ℝ => √(2 / π) * ∫ w in Ioi (0 : ℝ),
        Real.exp (-(y ^ 2 * w ^ 2 / 2)) / (w ^ 2 + 1)) (𝓝[>] 0) (𝓝 √(π / 2)) := by
    rw [← hval]
    exact (continuous_bgkDispersionFn_rescaled.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (bgkDispersionFn_eq_rescaled hy).symm

/-- Exact two-sided large-`y` algebraic expansion `y⁻¹ - y⁻³ ≤ F(y) ≤ y⁻¹ - y⁻³ + 3 y⁻⁵`
for all `y > 0`. -/
theorem bgkDispersionFn_bounds {y : ℝ} (hy : 0 < y) :
    y⁻¹ - y⁻¹ ^ 3 ≤ bgkDispersionFn y ∧ bgkDispersionFn y ≤ y⁻¹ - y⁻¹ ^ 3 + 3 * y⁻¹ ^ 5 := by
  rw [bgkDispersionFn_def]
  have hid : ∀ v : ℝ, maxwellian v * (y / (v ^ 2 + y ^ 2)) =
      (y⁻¹ * maxwellian v - y⁻¹ ^ 3 * (v ^ 2 * maxwellian v)) +
        maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))) := by
    intro v
    have hden : v ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hy.ne', hden]
    ring
  have hrem_int : IntegrableOn
      (fun v : ℝ => maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)))) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ => maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))))
        (volume.restrict (Ioi 0)) := by
      refine Continuous.aestronglyMeasurable ?_
      refine continuous_maxwellian.mul (Continuous.div (by fun_prop) (by fun_prop)
        (fun v => by positivity))
    refine ((integrableOn_Ioi_pow_mul_maxwellian 4).const_mul (y⁻¹ ^ 5)).mono' hmeas ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by have := maxwellian_pos v; positivity)]
    have hden : y ^ 2 ≤ v ^ 2 + y ^ 2 := by nlinarith
    have hfrac : v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)) ≤ y⁻¹ ^ 5 * v ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : y⁻¹ ^ 5 * v ^ 4 * (y ^ 3 * (v ^ 2 + y ^ 2)) =
          v ^ 4 * ((v ^ 2 + y ^ 2) / y ^ 2) := by field_simp [hy.ne']
      rw [this]
      have h1 : 1 ≤ (v ^ 2 + y ^ 2) / y ^ 2 := by
        rw [one_le_div (by positivity)]; exact hden
      nlinarith [pow_nonneg (sq_nonneg v) 2]
    calc maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)))
        ≤ maxwellian v * (y⁻¹ ^ 5 * v ^ 4) :=
          mul_le_mul_of_nonneg_left hfrac (maxwellian_pos v).le
      _ = y⁻¹ ^ 5 * (v ^ 4 * maxwellian v) := by ring
  have h0 : IntegrableOn (fun v : ℝ => y⁻¹ * maxwellian v) (Ioi 0) :=
    integrable_maxwellian.integrableOn.const_mul y⁻¹
  have h2 : IntegrableOn (fun v : ℝ => y⁻¹ ^ 3 * (v ^ 2 * maxwellian v)) (Ioi 0) :=
    (integrableOn_Ioi_pow_mul_maxwellian 2).const_mul (y⁻¹ ^ 3)
  have h02 : IntegrableOn
      (fun v : ℝ => y⁻¹ * maxwellian v - y⁻¹ ^ 3 * (v ^ 2 * maxwellian v)) (Ioi 0) :=
    h0.sub h2
  have hsplit : ∫ v in Ioi (0 : ℝ), maxwellian v * (y / (v ^ 2 + y ^ 2)) =
      y⁻¹ * (1 / 2) - y⁻¹ ^ 3 * (1 / 2) +
        ∫ v in Ioi (0 : ℝ), maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))) := by
    rw [show (fun v : ℝ => maxwellian v * (y / (v ^ 2 + y ^ 2))) =
        fun v => (y⁻¹ * maxwellian v - y⁻¹ ^ 3 * (v ^ 2 * maxwellian v)) +
          maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))) from funext hid]
    rw [integral_add h02 hrem_int, integral_sub h0 h2,
      integral_const_mul, integral_const_mul,
      integral_Ioi_maxwellian, integral_Ioi_sq_mul_maxwellian]
  have hrem_nonneg : 0 ≤ ∫ v in Ioi (0 : ℝ),
      maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))) :=
    integral_nonneg fun v => by have := maxwellian_pos v; positivity
  have hrem_le : ∫ v in Ioi (0 : ℝ),
      maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2))) ≤ (3 / 2) * y⁻¹ ^ 5 := by
    calc ∫ v in Ioi (0 : ℝ), maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)))
        ≤ ∫ v in Ioi (0 : ℝ), y⁻¹ ^ 5 * (v ^ 4 * maxwellian v) := by
          refine setIntegral_mono_on hrem_int
            ((integrableOn_Ioi_pow_mul_maxwellian 4).const_mul (y⁻¹ ^ 5)) measurableSet_Ioi
            fun v _ => ?_
          have hden : y ^ 2 ≤ v ^ 2 + y ^ 2 := by nlinarith
          have hfrac : v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)) ≤ y⁻¹ ^ 5 * v ^ 4 := by
            rw [div_le_iff₀ (by positivity)]
            have : y⁻¹ ^ 5 * v ^ 4 * (y ^ 3 * (v ^ 2 + y ^ 2)) =
                v ^ 4 * ((v ^ 2 + y ^ 2) / y ^ 2) := by field_simp [hy.ne']
            rw [this]
            have h1 : 1 ≤ (v ^ 2 + y ^ 2) / y ^ 2 := by
              rw [one_le_div (by positivity)]; exact hden
            nlinarith [pow_nonneg (sq_nonneg v) 2]
          calc maxwellian v * (v ^ 4 / (y ^ 3 * (v ^ 2 + y ^ 2)))
              ≤ maxwellian v * (y⁻¹ ^ 5 * v ^ 4) :=
                mul_le_mul_of_nonneg_left hfrac (maxwellian_pos v).le
            _ = y⁻¹ ^ 5 * (v ^ 4 * maxwellian v) := by ring
      _ = y⁻¹ ^ 5 * ∫ v in Ioi (0 : ℝ), v ^ 4 * maxwellian v := integral_const_mul _ _
      _ = (3 / 2) * y⁻¹ ^ 5 := by rw [integral_Ioi_pow_four_mul_maxwellian]; ring
  rw [hsplit]
  constructor <;> linarith

/-- Strict upper bound `F(y) < y⁻¹` for all `y > 0`, ensuring `λ̂(k) < 0` for `k ≠ 0`. -/
theorem bgkDispersionFn_lt_inv {y : ℝ} (hy : 0 < y) : bgkDispersionFn y < y⁻¹ := by
  rw [bgkDispersionFn_def]
  have hint_top : IntegrableOn (fun v : ℝ => y⁻¹ * maxwellian v) (Ioi 0) :=
    integrable_maxwellian.integrableOn.const_mul y⁻¹
  have hdiff_int := hint_top.sub (integrableOn_bgkDispersion_integrand hy)
  have hpos : 0 < ∫ v in Ioi (0 : ℝ),
      (y⁻¹ * maxwellian v - maxwellian v * (y / (v ^ 2 + y ^ 2))) := by
    have hcont : ContinuousOn
        (fun v : ℝ => y⁻¹ * maxwellian v - maxwellian v * (y / (v ^ 2 + y ^ 2))) (Ioi 0) := by
      refine Continuous.continuousOn ?_
      refine (continuous_const.mul continuous_maxwellian).sub ?_
      exact continuous_maxwellian.mul (continuous_const.div (by fun_prop) (fun v => by positivity))
    refine setIntegral_Ioi_pos_of_continuousOn hcont hdiff_int ?_ zero_lt_one ?_
    · intro v _
      have hle : y / (v ^ 2 + y ^ 2) ≤ y⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy]; nlinarith
      have := mul_le_mul_of_nonneg_left hle (maxwellian_pos v).le
      linarith
    · have hlt : y / ((1 : ℝ) ^ 2 + y ^ 2) < y⁻¹ := by
        rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ hy]; nlinarith
      have := mul_lt_mul_of_pos_left hlt (maxwellian_pos 1)
      linarith
  rw [integral_sub hint_top (integrableOn_bgkDispersion_integrand hy),
    integral_const_mul, integral_Ioi_maxwellian] at hpos
  linarith

theorem bgkDispersionFn_le_inv {y : ℝ} (hy : 0 < y) : bgkDispersionFn y ≤ y⁻¹ :=
  (bgkDispersionFn_lt_inv hy).le

theorem tendsto_bgkDispersionFn_atTop : Tendsto bgkDispersionFn atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (bgkDispersionFn_pos hy).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact bgkDispersionFn_le_inv hy

/-! ### Existence, Uniqueness, Critical Wave Number, and BGK Shear Mode -/

private theorem bgkDispersionFn_lt_sqrt_pi_div_two {y : ℝ} (hy : 0 < y) :
    bgkDispersionFn y < √(π / 2) := by
  have hy2 : 0 < y / 2 := half_pos hy
  have hmid : bgkDispersionFn y < bgkDispersionFn (y / 2) :=
    strictAntiOn_bgkDispersionFn hy2 hy (by linarith)
  have hle_mid : bgkDispersionFn (y / 2) ≤ √(π / 2) := by
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), bgkDispersionFn (y / 2) ≤ bgkDispersionFn x := by
      filter_upwards [Ioo_mem_nhdsGT hy2] with x hx
      exact (strictAntiOn_bgkDispersionFn hx.1 hy2 hx.2).le
    exact ge_of_tendsto tendsto_bgkDispersionFn_zero_right h2
  linarith

/-- For `τ > 0` and `k > 0`, the dispersion equation `F(y) = τ k` has a positive root `y > 0`
if and only if `k < k_crit = √(π/2) / τ` (eqs. (19), (21)). -/
theorem existsUnique_bgkDispersion_root {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k) :
    (∃ y > 0, bgkDispersionFn y = τ * k) ↔ k < bgkCriticalWaveNumber τ := by
  rw [bgkCriticalWaveNumber_def, lt_div_iff₀ hτ, mul_comm k τ]
  constructor
  · rintro ⟨y, hy, heq⟩
    linarith [bgkDispersionFn_lt_sqrt_pi_div_two hy]
  · intro hlt
    have h0 : ∃ a > 0, τ * k < bgkDispersionFn a := by
      have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), τ * k < bgkDispersionFn x :=
        tendsto_bgkDispersionFn_zero_right.eventually (lt_mem_nhds hlt)
      rcases (hev.and self_mem_nhdsWithin).exists with ⟨a, ha_gt, ha_pos⟩
      exact ⟨a, ha_pos, ha_gt⟩
    rcases h0 with ⟨a, ha_pos, ha_gt⟩
    have h1 : ∃ b > a, bgkDispersionFn b < τ * k := by
      have hev : ∀ᶠ x in atTop, bgkDispersionFn x < τ * k :=
        tendsto_bgkDispersionFn_atTop.eventually (gt_mem_nhds (mul_pos hτ hk))
      rcases (hev.and (eventually_gt_atTop a)).exists with ⟨b, hb_lt, hb_gt⟩
      exact ⟨b, hb_gt, hb_lt⟩
    rcases h1 with ⟨b, hba, hb_lt⟩
    have hcont : ContinuousOn bgkDispersionFn (Icc a b) :=
      continuousOn_bgkDispersionFn.mono fun x hx => lt_of_lt_of_le ha_pos hx.1
    have hmem : τ * k ∈ Icc (bgkDispersionFn b) (bgkDispersionFn a) := ⟨hb_lt.le, ha_gt.le⟩
    rcases intermediate_value_Icc' hba.le hcont hmem with ⟨y, hy_mem, hy_eq⟩
    exact ⟨y, lt_of_lt_of_le ha_pos hy_mem.1, hy_eq⟩

theorem existsUnique_bgkDispersion_root_of_lt {τ k : ℝ} (hτ : 0 < τ) (hk0 : 0 < k)
    (hk : k < bgkCriticalWaveNumber τ) :
    ∃! y, 0 < y ∧ bgkDispersionFn y = τ * k := by
  rcases (existsUnique_bgkDispersion_root hτ hk0).mpr hk with ⟨y, hy, heq⟩
  refine ⟨y, ⟨hy, heq⟩, ?_⟩
  rintro y' ⟨hy', heq'⟩
  exact strictAntiOn_bgkDispersionFn.injOn hy' hy (heq'.trans heq.symm)

/-- The BGK shear-mode Fourier multiplier `λ̂(k)`, defined as the unique dispersion root for
`0 < |k| < k_crit`, `0` at `k = 0`, and extended by `-1/τ` for `|k| ≥ k_crit`
(eqs. (3) and (19), main.tex lines 103 and 228). -/
noncomputable def bgkShearMode (τ k : ℝ) : ℝ :=
  if h : 0 < τ ∧ 0 < |k| ∧ |k| < bgkCriticalWaveNumber τ then
    |k| * Classical.choose (existsUnique_bgkDispersion_root_of_lt h.1 h.2.1 h.2.2) - τ⁻¹
  else if k = 0 then
    0
  else
    -τ⁻¹

theorem bgkShearMode_zero (τ : ℝ) : bgkShearMode τ 0 = 0 := by
  unfold bgkShearMode
  simp

theorem bgkShearMode_neg (τ k : ℝ) : bgkShearMode τ (-k) = bgkShearMode τ k := by
  unfold bgkShearMode
  simp only [abs_neg, neg_eq_zero]

/-- Supercritical extension `λ̂(k) = -ν = -1/τ` for `|k| ≥ k_crit` (eq. (3), main.tex line 103). -/
theorem bgkShearMode_eq_neg_inv_of_ge {τ k : ℝ} (hτ : 0 < τ)
    (hk : bgkCriticalWaveNumber τ ≤ |k|) :
    bgkShearMode τ k = -τ⁻¹ := by
  have hk_ne : k ≠ 0 := by
    intro h0; subst h0; simp only [abs_zero] at hk
    linarith [bgkCriticalWaveNumber_pos hτ]
  have hnot : ¬ (0 < τ ∧ 0 < |k| ∧ |k| < bgkCriticalWaveNumber τ) :=
    fun h => not_lt_of_ge hk h.2.2
  unfold bgkShearMode
  simp only [hnot, ↓reduceDIte, hk_ne, ↓reduceIte]

/-- Below the critical wave number, `λ̂(k) > -1/τ`, i.e., `1 + τ λ̂(k) > 0`. -/
theorem bgkShearMode_gt_neg_inv {τ k : ℝ} (hτ : 0 < τ)
    (hk : |k| < bgkCriticalWaveNumber τ) :
    -τ⁻¹ < bgkShearMode τ k := by
  by_cases hk0 : k = 0
  · subst hk0; rw [bgkShearMode_zero]; linarith [inv_pos.mpr hτ]
  · have hcond : 0 < τ ∧ 0 < |k| ∧ |k| < bgkCriticalWaveNumber τ :=
      ⟨hτ, abs_pos.mpr hk0, hk⟩
    unfold bgkShearMode
    simp only [hcond, and_self, ↓reduceDIte]
    have hy : 0 < Classical.choose
        (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2) :=
      (Classical.choose_spec
        (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2)).1.1
    have : 0 < |k| * Classical.choose
        (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2) :=
      mul_pos hcond.2.1 hy
    linarith

/-- For every nonzero wave number `k ≠ 0`, the BGK shear mode is strictly dissipative:
`λ̂(k) < 0`. -/
theorem bgkShearMode_lt_zero {τ k : ℝ} (hτ : 0 < τ) (hk0 : k ≠ 0) :
    bgkShearMode τ k < 0 := by
  by_cases hk : |k| < bgkCriticalWaveNumber τ
  · have hcond : 0 < τ ∧ 0 < |k| ∧ |k| < bgkCriticalWaveNumber τ :=
      ⟨hτ, abs_pos.mpr hk0, hk⟩
    unfold bgkShearMode
    simp only [hcond, and_self, ↓reduceDIte]
    set y := Classical.choose
      (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2)
    have hspec := (Classical.choose_spec
      (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2)).1
    have hlt : τ * |k| < y⁻¹ := hspec.2 ▸ bgkDispersionFn_lt_inv hspec.1
    have hmul : τ * |k| * y < 1 := by
      calc τ * |k| * y < y⁻¹ * y := mul_lt_mul_of_pos_right hlt hspec.1
        _ = 1 := inv_mul_cancel₀ hspec.1.ne'
    have hky : |k| * y < τ⁻¹ := by
      have : τ * (|k| * y) < τ * τ⁻¹ := by
        rw [mul_inv_cancel₀ hτ.ne']; linarith
      exact lt_of_mul_lt_mul_left this hτ.le
    linarith
  · push Not at hk
    rw [bgkShearMode_eq_neg_inv_of_ge hτ hk]
    linarith [inv_pos.mpr hτ]

private theorem bgkDispersionFn_param_eq {τ k : ℝ} (hτ : 0 < τ) (hk0 : 0 < k)
    (hk : k < bgkCriticalWaveNumber τ) :
    bgkDispersionFn ((τ * bgkShearMode τ k + 1) / (τ * k)) = τ * k := by
  have hcond : 0 < τ ∧ 0 < |k| ∧ |k| < bgkCriticalWaveNumber τ := by
    rw [abs_of_pos hk0]; exact ⟨hτ, hk0, hk⟩
  unfold bgkShearMode
  simp only [hcond, and_self, ↓reduceDIte]
  set y := Classical.choose
    (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2)
  have hspec := (Classical.choose_spec
    (existsUnique_bgkDispersion_root_of_lt hcond.1 hcond.2.1 hcond.2.2)).1
  have habs : |k| = k := abs_of_pos hk0
  have harg : (τ * (|k| * y - τ⁻¹) + 1) / (τ * k) = y := by
    rw [habs]; field_simp [hτ.ne', hk0.ne']; ring
  rw [harg, hspec.2, habs]

/-- The BGK shear mode satisfies the plasma-dispersion equation
`Z(i (τ λ̂(k) + 1) / (τ k)) = i τ k` for `0 < k < k_crit` (eq. (19), main.tex line 228). -/
theorem bgkShearMode_dispersion {τ k : ℝ} (hτ : 0 < τ) (hk0 : 0 < k)
    (hk : k < bgkCriticalWaveNumber τ) :
    plasmaDispersion (Complex.I * (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) =
      Complex.I * ((τ * k : ℝ) : ℂ) := by
  have hgt : -τ⁻¹ < bgkShearMode τ k := bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk0])
  have hnum : 0 < τ * bgkShearMode τ k + 1 := by
    have : -1 < τ * bgkShearMode τ k := by
      have := mul_lt_mul_of_pos_left hgt hτ
      rwa [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
    linarith
  have hy : 0 < (τ * bgkShearMode τ k + 1) / (τ * k) := div_pos hnum (mul_pos hτ hk0)
  rw [← Complex.ofReal_div, plasmaDispersion_imag_eq hy, bgkDispersionFn_param_eq hτ hk0 hk]

/-- Uniqueness of the BGK shear-mode dispersion root: any `λ > -1/τ` solving eq. (19) for
`k > 0` forces `k < k_crit` and `λ = bgkShearMode τ k`. -/
theorem bgkShearMode_unique_of_dispersion {τ k lam : ℝ} (hτ : 0 < τ) (hk0 : 0 < k)
    (hlam : -τ⁻¹ < lam)
    (heq : plasmaDispersion (Complex.I * (((τ * lam + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) =
      Complex.I * ((τ * k : ℝ) : ℂ)) :
    k < bgkCriticalWaveNumber τ ∧ lam = bgkShearMode τ k := by
  have hnum : 0 < τ * lam + 1 := by
    have := mul_lt_mul_of_pos_left hlam hτ
    rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
    linarith
  have hy : 0 < (τ * lam + 1) / (τ * k) := div_pos hnum (mul_pos hτ hk0)
  rw [← Complex.ofReal_div, plasmaDispersion_imag_eq hy] at heq
  have hF : bgkDispersionFn ((τ * lam + 1) / (τ * k)) = τ * k := by
    have hmul := mul_left_cancel₀ Complex.I_ne_zero heq
    exact_mod_cast hmul
  have hk_lt : k < bgkCriticalWaveNumber τ :=
    (existsUnique_bgkDispersion_root hτ hk0).mp ⟨_, hy, hF⟩
  refine ⟨hk_lt, ?_⟩
  have hF2 := bgkDispersionFn_param_eq hτ hk0 hk_lt
  have hgt2 : -τ⁻¹ < bgkShearMode τ k := bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk0])
  have hy2 : 0 < (τ * bgkShearMode τ k + 1) / (τ * k) := by
    have := mul_lt_mul_of_pos_left hgt2 hτ
    rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
    exact div_pos (by linarith) (mul_pos hτ hk0)
  have hy_eq : (τ * lam + 1) / (τ * k) = (τ * bgkShearMode τ k + 1) / (τ * k) :=
    strictAntiOn_bgkDispersionFn.injOn hy hy2 (hF.trans hF2.symm)
  have hden : τ * k ≠ 0 := (mul_pos hτ hk0).ne'
  have hlin : τ * lam + 1 = τ * bgkShearMode τ k + 1 := by
    have := congr_arg (· * (τ * k)) hy_eq
    rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at this
  exact mul_left_cancel₀ hτ.ne' (by linarith)

/-- Oddness of the plasma dispersion function `Z(-ζ) = -Z(ζ)`. -/
theorem plasmaDispersion_neg (ζ : ℂ) : plasmaDispersion (-ζ) = -plasmaDispersion ζ := by
  simp only [plasmaDispersion_def, neg_neg]
  ring

/-- The BGK shear mode satisfies the plasma-dispersion equation eq. (19) for all nonzero
subcritical wave numbers `0 < |k| < k_crit`. -/
theorem bgkShearMode_dispersion_of_ne_zero {τ k : ℝ} (hτ : 0 < τ) (hk0 : k ≠ 0)
    (hk : |k| < bgkCriticalWaveNumber τ) :
    plasmaDispersion (Complex.I * (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) =
      Complex.I * ((τ * k : ℝ) : ℂ) := by
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hpos' : 0 < -k := neg_pos.mpr hneg
    have hk' : -k < bgkCriticalWaveNumber τ := by rwa [abs_of_neg hneg] at hk
    have hdisp := bgkShearMode_dispersion hτ hpos' hk'
    rw [bgkShearMode_neg] at hdisp
    have harg : Complex.I * (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ)) =
        -(Complex.I * (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ * (-k) : ℝ) : ℂ))) := by
      push_cast; ring
    rw [harg, plasmaDispersion_neg, hdisp]
    push_cast; ring
  · exact bgkShearMode_dispersion hτ hpos (by rwa [abs_of_pos hpos] at hk)

/-- Two-sided uniqueness of the BGK shear-mode dispersion root: for any `k ≠ 0`, any
`λ > -1/τ` solving eq. (19) forces `|k| < k_crit` and `λ = bgkShearMode τ k`. -/
theorem bgkShearMode_unique_of_dispersion_of_ne_zero {τ k lam : ℝ} (hτ : 0 < τ) (hk0 : k ≠ 0)
    (hlam : -τ⁻¹ < lam)
    (heq : plasmaDispersion (Complex.I * (((τ * lam + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) =
      Complex.I * ((τ * k : ℝ) : ℂ)) :
    |k| < bgkCriticalWaveNumber τ ∧ lam = bgkShearMode τ k := by
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hpos' : 0 < -k := neg_pos.mpr hneg
    have heq' : plasmaDispersion (Complex.I * (((τ * lam + 1 : ℝ) : ℂ) / ((τ * (-k) : ℝ) : ℂ))) =
        Complex.I * ((τ * (-k) : ℝ) : ℂ) := by
      have harg : Complex.I * (((τ * lam + 1 : ℝ) : ℂ) / ((τ * (-k) : ℝ) : ℂ)) =
          -(Complex.I * (((τ * lam + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) := by
        push_cast; ring
      rw [harg, plasmaDispersion_neg, heq]
      push_cast; ring
    rcases bgkShearMode_unique_of_dispersion hτ hpos' hlam heq' with ⟨hk', hlam'⟩
    rw [bgkShearMode_neg] at hlam'
    exact ⟨by rwa [abs_of_neg hneg], hlam'⟩
  · rcases bgkShearMode_unique_of_dispersion hτ hpos hlam heq with ⟨hk', hlam'⟩
    exact ⟨by rwa [abs_of_pos hpos], hlam'⟩

/-! ### Continuity and Chapman–Enskog Small-Wave-Number Asymptotics -/

/-- Exact Chapman–Enskog small-wave-number asymptotics `λ̂(k) = -τ k² + O(k⁴)` as `k → 0`
(main.tex line 280). -/
theorem bgkShearMode_isBigO_sub_quad {τ : ℝ} (hτ : 0 < τ) :
    (fun k : ℝ => bgkShearMode τ k + τ * k ^ 2) =O[𝓝 0] (fun k : ℝ => k ^ 4) := by
  have hbound : ∀ k : ℝ, |k| < (4 * τ)⁻¹ →
      |bgkShearMode τ k + τ * k ^ 2| ≤ 72 * τ ^ 3 * k ^ 4 := by
    intro k hk_small
    by_cases hk0 : k = 0
    · subst hk0; simp [bgkShearMode_zero]
    · have habs : 0 < |k| := abs_pos.mpr hk0
      have hτk : τ * |k| < 1 / 4 := by
        have := mul_lt_mul_of_pos_left hk_small hτ
        have hcalc : τ * (4 * τ)⁻¹ = 1 / 4 := by field_simp [hτ.ne']
        linarith
      have hk_crit : |k| < bgkCriticalWaveNumber τ := by
        rw [bgkCriticalWaveNumber_def, lt_div_iff₀ hτ, mul_comm]
        have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
        have hsqrt : (1 / 4 : ℝ) < √(π / 2) := by
          have hsq : (1 / 4 : ℝ) ^ 2 < π / 2 := by linarith
          calc (1 / 4 : ℝ) = √((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ < √(π / 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        linarith
      have heven : bgkShearMode τ k = bgkShearMode τ |k| := by
        rcases le_or_gt 0 k with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, bgkShearMode_neg]
      rw [heven]
      have hgt : -τ⁻¹ < bgkShearMode τ |k| :=
        bgkShearMode_gt_neg_inv hτ (by rwa [abs_abs])
      set y := (τ * bgkShearMode τ |k| + 1) / (τ * |k|)
      have hy : 0 < y := by
        have := mul_lt_mul_of_pos_left hgt hτ
        rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
        exact div_pos (by linarith) (mul_pos hτ habs)
      have hF : bgkDispersionFn y = τ * |k| := bgkDispersionFn_param_eq hτ habs hk_crit
      have hbounds := bgkDispersionFn_bounds hy
      rw [hF] at hbounds
      have hy_gt2 : 2 < y := by
        by_contra hle
        push Not at hle
        have hF2 : (3 / 8 : ℝ) ≤ bgkDispersionFn 2 := by
          have hb2 := (bgkDispersionFn_bounds (by norm_num : (0 : ℝ) < 2)).1
          norm_num at hb2
          linarith
        have hmono : bgkDispersionFn 2 ≤ bgkDispersionFn y := by
          rcases eq_or_lt_of_le hle with hEq | hlt
          · rw [hEq]
          · exact (strictAntiOn_bgkDispersionFn hy (by norm_num) hlt).le
        linarith
      have hτlam : τ * bgkShearMode τ |k| = τ * |k| * y - 1 := by
        have hden : τ * |k| ≠ 0 := (mul_pos hτ habs).ne'
        have : τ * |k| * y = τ * bgkShearMode τ |k| + 1 := by
          dsimp [y]; field_simp [hden]
        linarith
      have hmul_lo : 1 - y⁻¹ ^ 2 ≤ τ * |k| * y := by
        have := mul_le_mul_of_nonneg_right hbounds.1 hy.le
        have hlhs : (y⁻¹ - y⁻¹ ^ 3) * y = 1 - y⁻¹ ^ 2 := by field_simp [hy.ne']
        linarith
      have hmul_hi : τ * |k| * y ≤ 1 - y⁻¹ ^ 2 + 3 * y⁻¹ ^ 4 := by
        have := mul_le_mul_of_nonneg_right hbounds.2 hy.le
        have hrhs : (y⁻¹ - y⁻¹ ^ 3 + 3 * y⁻¹ ^ 5) * y = 1 - y⁻¹ ^ 2 + 3 * y⁻¹ ^ 4 := by
          field_simp [hy.ne']
        linarith
      have hyinv_le : y⁻¹ ≤ 2 * (τ * |k|) := by
        have h1 : (3 / 4 : ℝ) * y⁻¹ ≤ y⁻¹ - y⁻¹ ^ 3 := by
          have hinv : y⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ hy (by norm_num)]; norm_num; linarith
          have : y⁻¹ ^ 2 ≤ 1 / 4 := by nlinarith [inv_pos.mpr hy]
          nlinarith [inv_pos.mpr hy]
        linarith [hbounds.1, mul_pos hτ habs]
      have hyinv_ge : τ * |k| ≤ y⁻¹ := hF ▸ bgkDispersionFn_le_inv hy
      have hgap_sq : 0 ≤ y⁻¹ ^ 2 - (τ * |k|) ^ 2 ∧
          y⁻¹ ^ 2 - (τ * |k|) ^ 2 ≤ 24 * (τ * |k|) ^ 4 := by
        have hpos_y : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
        have hpos_tk : 0 ≤ τ * |k| := (mul_pos hτ habs).le
        constructor
        · nlinarith
        · have hfac : y⁻¹ ^ 2 - (τ * |k|) ^ 2 = (y⁻¹ - τ * |k|) * (y⁻¹ + τ * |k|) := by ring
          rw [hfac]
          have h1 : y⁻¹ - τ * |k| ≤ y⁻¹ ^ 3 := by linarith [hbounds.1]
          have h2 : y⁻¹ + τ * |k| ≤ 3 * (τ * |k|) := by linarith
          have h3 : y⁻¹ ^ 3 ≤ 8 * (τ * |k|) ^ 3 := by
            calc y⁻¹ ^ 3 ≤ (2 * (τ * |k|)) ^ 3 := pow_le_pow_left₀ hpos_y hyinv_le 3
              _ = 8 * (τ * |k|) ^ 3 := by ring
          calc (y⁻¹ - τ * |k|) * (y⁻¹ + τ * |k|)
              ≤ y⁻¹ ^ 3 * (3 * (τ * |k|)) := by gcongr
            _ ≤ (8 * (τ * |k|) ^ 3) * (3 * (τ * |k|)) := by gcongr
            _ = 24 * (τ * |k|) ^ 4 := by ring
      have hfour : 3 * y⁻¹ ^ 4 ≤ 48 * (τ * |k|) ^ 4 := by
        have hpos_y : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
        calc 3 * y⁻¹ ^ 4 ≤ 3 * (2 * (τ * |k|)) ^ 4 := by gcongr
          _ = 48 * (τ * |k|) ^ 4 := by ring
      have hτ_bound : |τ * bgkShearMode τ |k| + (τ * |k|) ^ 2| ≤ 72 * (τ * |k|) ^ 4 := by
        rw [abs_le]
        constructor <;> linarith
      have hsq_abs : |k| ^ 2 = k ^ 2 := sq_abs k
      have hfour_abs : |k| ^ 4 = k ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hfac_lhs : τ * (bgkShearMode τ |k| + τ * k ^ 2) =
          τ * bgkShearMode τ |k| + (τ * |k|) ^ 2 := by
        rw [mul_pow, hsq_abs]; ring
      have hfac_rhs : τ * (72 * τ ^ 3 * k ^ 4) = 72 * (τ * |k|) ^ 4 := by
        rw [mul_pow, hfour_abs]; ring
      have hmul_abs : τ * |bgkShearMode τ |k| + τ * k ^ 2| ≤ τ * (72 * τ ^ 3 * k ^ 4) := by
        rw [← abs_of_pos hτ, ← abs_mul, abs_of_pos hτ, hfac_lhs, hfac_rhs]
        exact hτ_bound
      exact le_of_mul_le_mul_left hmul_abs hτ
  rw [Asymptotics.isBigO_iff]
  refine ⟨72 * τ ^ 3, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < (4 * τ)⁻¹ by positivity)] with k hk
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show (0 : ℝ) ≤ k ^ 4 by positivity)]
  exact hbound k hk

/-- Navier–Stokes quadratic asymptotics `λ̂(k) = O(k²)` as `k → 0` (eq. (2), main.tex line 99). -/
theorem bgkShearMode_isBigO_sq {τ : ℝ} (hτ : 0 < τ) :
    bgkShearMode τ =O[𝓝 0] (fun k : ℝ => k ^ 2) := by
  have h1 := bgkShearMode_isBigO_sub_quad hτ
  have h4 : (fun k : ℝ => k ^ 4) =O[𝓝 0] (fun k : ℝ => k ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with k hk
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ k ^ 4 by positivity),
      Real.norm_of_nonneg (sq_nonneg k), one_mul]
    have hsq : k ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hk]
    nlinarith [sq_nonneg k]
  have hsub : (fun k : ℝ => bgkShearMode τ k + τ * k ^ 2) =O[𝓝 0] (fun k : ℝ => k ^ 2) :=
    h1.trans h4
  have hquad : (fun k : ℝ => -(τ * k ^ 2)) =O[𝓝 0] (fun k : ℝ => k ^ 2) :=
    ((Asymptotics.isBigO_refl (fun k : ℝ => k ^ 2) (𝓝 0)).const_mul_left τ).neg_left
  have hsum := hsub.add hquad
  refine hsum.congr' (Eventually.of_forall fun k => by ring) (Eventually.of_forall fun _ => rfl)

private theorem continuousAt_bgkShearMode_nonneg {τ k₀ : ℝ} (hτ : 0 < τ) (hk₀ : 0 ≤ k₀) :
    ContinuousAt (bgkShearMode τ) k₀ := by
  by_cases h0 : k₀ = 0
  · subst h0
    rw [ContinuousAt, bgkShearMode_zero]
    have hbig := bgkShearMode_isBigO_sq hτ
    have htend : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2 : Continuous fun k : ℝ => k ^ 2).tendsto 0
    exact hbig.trans_tendsto htend
  · have hk₀_pos : 0 < k₀ := lt_of_le_of_ne hk₀ (Ne.symm h0)
    rcases lt_trichotomy k₀ (bgkCriticalWaveNumber τ) with hlt | heq | hgt
    · rw [Metric.continuousAt_iff]
      intro ε hε
      set y₀ := (τ * bgkShearMode τ k₀ + 1) / (τ * k₀)
      have hgt0 : -τ⁻¹ < bgkShearMode τ k₀ :=
        bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk₀_pos])
      have hy₀ : 0 < y₀ := by
        have := mul_lt_mul_of_pos_left hgt0 hτ
        rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
        exact div_pos (by linarith) (mul_pos hτ hk₀_pos)
      have hF0 : bgkDispersionFn y₀ = τ * k₀ := bgkDispersionFn_param_eq hτ hk₀_pos hlt
      set η := min (y₀ / 2) (ε / (2 * (k₀ + 1)))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      have hy_lo_pos : 0 < y₀ - η := by
        have : η ≤ y₀ / 2 := min_le_left _ _
        linarith
      have hFlo : bgkDispersionFn (y₀ + η) < τ * k₀ := by
        rw [← hF0]
        exact strictAntiOn_bgkDispersionFn hy₀ (show (0 : ℝ) < y₀ + η by linarith) (by linarith)
      have hFhi : τ * k₀ < bgkDispersionFn (y₀ - η) := by
        rw [← hF0]
        exact strictAntiOn_bgkDispersionFn hy_lo_pos hy₀ (by linarith)
      set δ := min (min (k₀ / 2) (min (bgkCriticalWaveNumber τ - k₀) 1))
        (min ((τ * k₀ - bgkDispersionFn (y₀ + η)) / τ)
          (min ((bgkDispersionFn (y₀ - η) - τ * k₀) / τ) (ε / (2 * (y₀ + 1)))))
      have hδ_pos : 0 < δ := by
        refine lt_min (lt_min (by positivity) (lt_min (by linarith) zero_lt_one))
          (lt_min (div_pos (by linarith) hτ) (lt_min (div_pos (by linarith) hτ) (by positivity)))
      refine ⟨δ, hδ_pos, fun k hk => ?_⟩
      rw [Real.dist_eq] at hk ⊢
      have hk_lo : k₀ / 2 < k := by
        have h1 : δ ≤ k₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [(abs_lt.mp hk).1]
      have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
      have hk_crit : k < bgkCriticalWaveNumber τ := by
        have h1 : δ ≤ bgkCriticalWaveNumber τ - k₀ :=
          le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith [(abs_lt.mp hk).2]
      have hk_le_add : k ≤ k₀ + 1 := by
        have h1 : δ ≤ 1 :=
          le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith [(abs_lt.mp hk).2]
      set y := (τ * bgkShearMode τ k + 1) / (τ * k)
      have hgt_k : -τ⁻¹ < bgkShearMode τ k :=
        bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk_pos])
      have hy : 0 < y := by
        have := mul_lt_mul_of_pos_left hgt_k hτ
        rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
        exact div_pos (by linarith) (mul_pos hτ hk_pos)
      have hFk : bgkDispersionFn y = τ * k := bgkDispersionFn_param_eq hτ hk_pos hk_crit
      have hFk_lo : bgkDispersionFn (y₀ + η) < bgkDispersionFn y := by
        rw [hFk]
        have h1 : δ ≤ (τ * k₀ - bgkDispersionFn (y₀ + η)) / τ :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : |k - k₀| < (τ * k₀ - bgkDispersionFn (y₀ + η)) / τ := by linarith
        have h3 := (abs_lt.mp h2).1
        have h4 := mul_lt_mul_of_pos_left h3 hτ
        rw [mul_neg, mul_div_cancel₀ _ hτ.ne'] at h4
        linarith
      have hFk_hi : bgkDispersionFn y < bgkDispersionFn (y₀ - η) := by
        rw [hFk]
        have h1 : δ ≤ (bgkDispersionFn (y₀ - η) - τ * k₀) / τ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have h2 : |k - k₀| < (bgkDispersionFn (y₀ - η) - τ * k₀) / τ := by linarith
        have h3 := (abs_lt.mp h2).2
        have h4 := mul_lt_mul_of_pos_left h3 hτ
        rw [mul_div_cancel₀ _ hτ.ne'] at h4
        linarith
      have hy_lt : y < y₀ + η := by
        by_contra hge; push Not at hge
        have : bgkDispersionFn y ≤ bgkDispersionFn (y₀ + η) := by
          rcases eq_or_lt_of_le hge with hEq | h'
          · rw [hEq]
          · exact (strictAntiOn_bgkDispersionFn (show (0 : ℝ) < y₀ + η by linarith) hy h').le
        linarith
      have hy_gt : y₀ - η < y := by
        by_contra hle; push Not at hle
        have : bgkDispersionFn (y₀ - η) ≤ bgkDispersionFn y := by
          rcases eq_or_lt_of_le hle with hEq | h'
          · rw [hEq]
          · exact (strictAntiOn_bgkDispersionFn hy hy_lo_pos h').le
        linarith
      have hy_diff : |y - y₀| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hlamk : bgkShearMode τ k = k * y - τ⁻¹ := by
        have hden : τ * k ≠ 0 := (mul_pos hτ hk_pos).ne'
        have : τ * k * y = τ * bgkShearMode τ k + 1 := by dsimp [y]; field_simp [hden]
        have : τ * (bgkShearMode τ k - (k * y - τ⁻¹)) = 0 := by
          field_simp [hτ.ne']; linarith
        linarith [mul_eq_zero.mp this |>.resolve_left hτ.ne']
      have hlam0 : bgkShearMode τ k₀ = k₀ * y₀ - τ⁻¹ := by
        have hden : τ * k₀ ≠ 0 := (mul_pos hτ hk₀_pos).ne'
        have : τ * k₀ * y₀ = τ * bgkShearMode τ k₀ + 1 := by dsimp [y₀]; field_simp [hden]
        have : τ * (bgkShearMode τ k₀ - (k₀ * y₀ - τ⁻¹)) = 0 := by
          field_simp [hτ.ne']; linarith
        linarith [mul_eq_zero.mp this |>.resolve_left hτ.ne']
      rw [hlamk, hlam0,
        show (k * y - τ⁻¹) - (k₀ * y₀ - τ⁻¹) = k * (y - y₀) + (k - k₀) * y₀ by ring]
      have hterm1 : |k * (y - y₀)| < ε / 2 := by
        rw [abs_mul, abs_of_pos hk_pos]
        have hη_le : η ≤ ε / (2 * (k₀ + 1)) := min_le_right _ _
        calc k * |y - y₀| < (k₀ + 1) * η := by
              calc k * |y - y₀| < k * η := mul_lt_mul_of_pos_left hy_diff hk_pos
                _ ≤ (k₀ + 1) * η := mul_le_mul_of_nonneg_right hk_le_add hη_pos.le
          _ ≤ (k₀ + 1) * (ε / (2 * (k₀ + 1))) := mul_le_mul_of_nonneg_left hη_le (by positivity)
          _ = ε / 2 := by field_simp [show k₀ + 1 ≠ 0 by positivity]
      have hterm2 : |(k - k₀) * y₀| < ε / 2 := by
        rw [abs_mul, abs_of_pos hy₀]
        have hδ_le : δ ≤ ε / (2 * (y₀ + 1)) :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        calc |k - k₀| * y₀ < δ * y₀ := mul_lt_mul_of_pos_right hk hy₀
          _ ≤ (ε / (2 * (y₀ + 1))) * (y₀ + 1) := by
              exact mul_le_mul hδ_le (by linarith) hy₀.le (by positivity)
          _ = ε / 2 := by field_simp [show y₀ + 1 ≠ 0 by positivity]
      calc |k * (y - y₀) + (k - k₀) * y₀| ≤ |k * (y - y₀)| + |(k - k₀) * y₀| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := by ring
    · subst heq
      rw [Metric.continuousAt_iff]
      intro ε hε
      set kc := bgkCriticalWaveNumber τ
      have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
      have hF_lt : bgkDispersionFn (ε / kc) < √(π / 2) :=
        bgkDispersionFn_lt_sqrt_pi_div_two (div_pos hε hkc)
      set δ := min (kc / 2) ((√(π / 2) - bgkDispersionFn (ε / kc)) / τ)
      have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) hτ)
      refine ⟨δ, hδ_pos, fun k hk => ?_⟩
      rw [Real.dist_eq] at hk ⊢
      have hkc_val : bgkShearMode τ kc = -τ⁻¹ :=
        bgkShearMode_eq_neg_inv_of_ge hτ (by rw [abs_of_pos hkc])
      rw [hkc_val]
      have hk_pos : 0 < k := by
        have h1 : δ ≤ kc / 2 := min_le_left _ _
        linarith [(abs_lt.mp hk).1]
      by_cases hge : kc ≤ k
      · rw [bgkShearMode_eq_neg_inv_of_ge hτ (by rwa [abs_of_pos hk_pos]), sub_self, abs_zero]
        exact hε
      · push Not at hge
        set y := (τ * bgkShearMode τ k + 1) / (τ * k)
        have hgt_k : -τ⁻¹ < bgkShearMode τ k :=
          bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk_pos])
        have hy : 0 < y := by
          have := mul_lt_mul_of_pos_left hgt_k hτ
          rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
          exact div_pos (by linarith) (mul_pos hτ hk_pos)
        have hFk : bgkDispersionFn y = τ * k := bgkDispersionFn_param_eq hτ hk_pos hge
        have hτkc : τ * kc = √(π / 2) := by
          dsimp [kc]; rw [bgkCriticalWaveNumber_def]; field_simp [hτ.ne']
        have hFk_gt : bgkDispersionFn (ε / kc) < bgkDispersionFn y := by
          rw [hFk]
          have h1 : δ ≤ (√(π / 2) - bgkDispersionFn (ε / kc)) / τ := min_le_right _ _
          have h2 : |k - kc| < (√(π / 2) - bgkDispersionFn (ε / kc)) / τ := by linarith
          have h3 := (abs_lt.mp h2).1
          have h4 := mul_lt_mul_of_pos_left h3 hτ
          rw [mul_neg, mul_div_cancel₀ _ hτ.ne'] at h4
          linarith
        have hy_lt : y < ε / kc := by
          by_contra hge_y; push Not at hge_y
          have : bgkDispersionFn y ≤ bgkDispersionFn (ε / kc) := by
            rcases eq_or_lt_of_le hge_y with hEq | h'
            · rw [hEq]
            · exact (strictAntiOn_bgkDispersionFn (div_pos hε hkc) hy h').le
          linarith
        have hlamk : bgkShearMode τ k = k * y - τ⁻¹ := by
          have hden : τ * k ≠ 0 := (mul_pos hτ hk_pos).ne'
          have : τ * k * y = τ * bgkShearMode τ k + 1 := by dsimp [y]; field_simp [hden]
          have : τ * (bgkShearMode τ k - (k * y - τ⁻¹)) = 0 := by
            field_simp [hτ.ne']; linarith
          linarith [mul_eq_zero.mp this |>.resolve_left hτ.ne']
        rw [hlamk, show k * y - τ⁻¹ - -τ⁻¹ = k * y by ring, abs_of_pos (mul_pos hk_pos hy)]
        calc k * y < kc * (ε / kc) := mul_lt_mul hge hy_lt.le hy hkc.le
          _ = ε := mul_div_cancel₀ ε hkc.ne'
    · have hev : bgkShearMode τ =ᶠ[𝓝 k₀] fun _ => -τ⁻¹ := by
        filter_upwards [Ioi_mem_nhds hgt] with k hk
        have hk_pos : 0 < k := lt_trans (bgkCriticalWaveNumber_pos hτ) hk
        exact bgkShearMode_eq_neg_inv_of_ge hτ (by rw [abs_of_pos hk_pos]; exact hk.le)
      exact continuousAt_const.congr hev.symm

/-- The BGK shear mode `k ↦ λ̂(k)` is continuous on all of `ℝ`. -/
theorem continuous_bgkShearMode {τ : ℝ} (hτ : 0 < τ) : Continuous (bgkShearMode τ) := by
  rw [continuous_iff_continuousAt]
  intro k
  rcases le_or_gt 0 k with hk | hk
  · exact continuousAt_bgkShearMode_nonneg hτ hk
  · have hneg : ContinuousAt (fun x : ℝ => bgkShearMode τ (-x)) k :=
      (continuousAt_bgkShearMode_nonneg hτ (by linarith)).comp continuous_neg.continuousAt
    exact hneg.congr (Eventually.of_forall fun x => bgkShearMode_neg τ x)

/-! ### BGK Shear-Mode Eigenfunction and 1D BGK Eigenvalue Equation -/

/-- The BGK shear-mode eigenfunction `f_λ(v, k) = 1 / (1 + i τ k v + τ λ̂(k))`
(eq. (18), main.tex line 224). -/
noncomputable def bgkShearEigenfunction (τ v k : ℝ) : ℂ :=
  (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹

theorem bgkShearEigenfunction_def (τ v k : ℝ) :
    bgkShearEigenfunction τ v k =
      (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹ := by rfl

theorem bgkShearEigenfunction_zero (τ v : ℝ) : bgkShearEigenfunction τ v 0 = 1 := by
  simp [bgkShearEigenfunction, bgkShearMode_zero]

/-- Conjugate symmetry in wave number `f_λ(v, -k) = f_λ(v, k)*`
(eq. (13), main.tex line 186). -/
theorem bgkShearEigenfunction_neg_k (τ v k : ℝ) :
    bgkShearEigenfunction τ v (-k) = star (bgkShearEigenfunction τ v k) := by
  unfold bgkShearEigenfunction
  rw [bgkShearMode_neg]
  change ((((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * -k * v : ℝ) : ℂ)))⁻¹ =
      starRingEnd ℂ
        ((((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹)
  rw [map_inv₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  simp only [mul_neg, neg_mul, Complex.ofReal_neg]

/-- Velocity-reflection symmetry `f_λ(-v, k) = f_λ(v, k)*`. -/
theorem bgkShearEigenfunction_neg_v (τ v k : ℝ) :
    bgkShearEigenfunction τ (-v) k = star (bgkShearEigenfunction τ v k) := by
  rw [← bgkShearEigenfunction_neg_k]
  unfold bgkShearEigenfunction
  rw [bgkShearMode_neg]
  congr 2
  ring_nf

/-- Normalization `∫_{-∞}^∞ f^{eq}(v) f_λ(v, k) dv = 1` for `|k| < k_crit`. -/
theorem integral_maxwellian_mul_bgkShearEigenfunction {τ k : ℝ} (hτ : 0 < τ)
    (hk : |k| < bgkCriticalWaveNumber τ) :
    ∫ v : ℝ, (maxwellian v : ℂ) * bgkShearEigenfunction τ v k = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [bgkShearEigenfunction_zero, mul_one]
    have hcomm := Complex.ofRealCLM.integral_comp_comm integrable_maxwellian
    simpa [integral_maxwellian] using hcomm
  · have hpos_case : ∀ k' : ℝ, 0 < k' → k' < bgkCriticalWaveNumber τ →
        ∫ v : ℝ, (maxwellian v : ℂ) * bgkShearEigenfunction τ v k' = 1 := by
      intro k' hk'0 hk'c
      have hgt : -τ⁻¹ < bgkShearMode τ k' :=
        bgkShearMode_gt_neg_inv hτ (by rwa [abs_of_pos hk'0])
      have hnum : 0 < τ * bgkShearMode τ k' + 1 := by
        have := mul_lt_mul_of_pos_left hgt hτ
        rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
        linarith
      set ζ : ℂ := Complex.I * (((τ * bgkShearMode τ k' + 1 : ℝ) : ℂ) / ((τ * k' : ℝ) : ℂ))
      have hζ_eq : ζ = Complex.I * (((τ * bgkShearMode τ k' + 1) / (τ * k') : ℝ) : ℂ) := by
        dsimp [ζ]; rw [Complex.ofReal_div]
      have hζ_im : ζ.im ≠ 0 := by
        rw [hζ_eq]
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add]
        exact (div_pos hnum (mul_pos hτ hk'0)).ne'
      have hdisp := bgkShearMode_dispersion hτ hk'0 hk'c
      rw [plasmaDispersion_eq_full_integral hζ_im] at hdisp
      have hcongr : ∀ v : ℝ, (maxwellian v : ℂ) * bgkShearEigenfunction τ v k' =
          (Complex.I * ((τ * k' : ℝ) : ℂ))⁻¹ * ((maxwellian v : ℂ) / ((v : ℂ) - ζ)) := by
        intro v
        rw [bgkShearEigenfunction_def]
        have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
        have hk'C : (k' : ℂ) ≠ 0 := by exact_mod_cast hk'0.ne'
        have hrel : Complex.I * ((τ * k' : ℝ) : ℂ) * ((v : ℂ) - ζ) =
            ((1 + τ * bgkShearMode τ k' : ℝ) : ℂ) + Complex.I * ((τ * k' * v : ℝ) : ℂ) := by
          dsimp [ζ]
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
          field_simp [hτC, hk'C]
          ring_nf
          simp
          ring
        rw [← hrel, mul_inv, div_eq_mul_inv]
        ring
      simp_rw [hcongr]
      rw [integral_const_mul, hdisp]
      have htk : ((τ * k' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hτ hk'0).ne'
      exact inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero htk)
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · have hk'0 : 0 < -k := neg_pos.mpr hk_neg
      have hk'c : -k < bgkCriticalWaveNumber τ := by rwa [abs_of_neg hk_neg] at hk
      have hpos := hpos_case (-k) hk'0 hk'c
      have hconj : ∫ v : ℝ, (maxwellian v : ℂ) * bgkShearEigenfunction τ v k =
          starRingEnd ℂ (∫ v : ℝ, (maxwellian v : ℂ) * bgkShearEigenfunction τ v (-k)) := by
        rw [← integral_conj]
        congr 1; ext v
        rw [bgkShearEigenfunction_neg_k, map_mul, Complex.conj_ofReal]
        change (maxwellian v : ℂ) * bgkShearEigenfunction τ v k =
          (maxwellian v : ℂ) * starRingEnd ℂ (starRingEnd ℂ (bgkShearEigenfunction τ v k))
        simp
      rw [hconj, hpos, map_one]
    · exact hpos_case k hk_pos (by rwa [abs_of_pos hk_pos] at hk)

/-- The 1D linearized BGK kinetic operator in frequency space
`L_k f(v) = -i k v f(v) - τ⁻¹ (f(v) - ∫ f^{eq}(w) f(w) dw)` (main.tex line 107). -/
noncomputable def bgkShearOp (τ k : ℝ) (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  -Complex.I * (k : ℂ) * (v : ℂ) * f v -
    ((τ⁻¹ : ℝ) : ℂ) * (f v - ∫ w : ℝ, (maxwellian w : ℂ) * f w)

theorem bgkShearOp_def (τ k : ℝ) (f : ℝ → ℂ) (v : ℝ) :
    bgkShearOp τ k f v =
      -Complex.I * (k : ℂ) * (v : ℂ) * f v -
        ((τ⁻¹ : ℝ) : ℂ) * (f v - ∫ w : ℝ, (maxwellian w : ℂ) * f w) := by rfl

/-- Exact 1D linearized BGK eigenvalue equation `L_k f_λ(·, k) = λ̂(k) f_λ(·, k)`
for `|k| < k_crit` (main.tex lines 107–111 and eq. (18)). -/
theorem bgkShearOp_eigenfunction {τ k : ℝ} (hτ : 0 < τ)
    (hk : |k| < bgkCriticalWaveNumber τ) (v : ℝ) :
    bgkShearOp τ k (fun w => bgkShearEigenfunction τ w k) v =
      (bgkShearMode τ k : ℂ) * bgkShearEigenfunction τ v k := by
  rw [bgkShearOp_def, integral_maxwellian_mul_bgkShearEigenfunction hτ hk,
    bgkShearEigenfunction_def]
  have hgt : -τ⁻¹ < bgkShearMode τ k := bgkShearMode_gt_neg_inv hτ hk
  have hnum : 0 < 1 + τ * bgkShearMode τ k := by
    have := mul_lt_mul_of_pos_left hgt hτ
    rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
    linarith
  set d : ℂ :=
    (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))
  have hden : d ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    dsimp [d] at hre
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hre
    linarith
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hd_eq : d = 1 + (τ : ℂ) * (bgkShearMode τ k : ℂ) +
      Complex.I * (τ : ℂ) * (k : ℂ) * (v : ℂ) := by
    dsimp [d]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    ring
  simp only [Complex.ofReal_inv]
  field_simp [hden, hτC]
  rw [hd_eq]
  ring

end Papers.arxiv_2411_05428
