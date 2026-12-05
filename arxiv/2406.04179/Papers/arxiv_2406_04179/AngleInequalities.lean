module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform

/-!
# Angular Integration Lower Bound, Exponential Deviation, and Acute-Angle Perturbation

Foundational complex-analytic and probabilistic angle inequalities for multi-spin partition
functions:
1. The angular expectation lower bound for nowhere-vanishing complex integrable functions on a
   probability space whose values have pairwise angles at most `θ < 2π / 3`, together with
   nonvanishing of the expectation and sharpness at `θ = 2π / 3`.
2. Linear-exponential deviation bounds for `‖Complex.exp z - 1‖`.
3. Acute-angle perturbation bounds under `‖b - a‖ < ‖a‖`.

## Main declarations

* `Papers.arxiv_2406_04179.norm_integral_ge_cos_half_mul_integral_norm`,
  `Papers.arxiv_2406_04179.integral_ne_zero_of_angle_le`,
  `Papers.arxiv_2406_04179.exists_angle_le_two_pi_div_three_integral_eq_zero`: angular
  expectation lower bound, nonvanishing corollary, and sharpness at `θ = 2π / 3`.
* `Papers.arxiv_2406_04179.norm_exp_sub_one_le_two_mul`,
  `Papers.arxiv_2406_04179.norm_exp_sub_one_lt_two_mul`,
  `Papers.arxiv_2406_04179.norm_exp_sub_one_le_mul_exp`: complex exponential deviation bounds.
* `Papers.arxiv_2406_04179.angle_lt_pi_div_two_and_sin_le`: acute-angle perturbation bound.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Lemma (2.1) (lines 177–183): `norm_integral_ge_cos_half_mul_integral_norm`,
  `integral_ne_zero_of_angle_le`, `exists_angle_le_two_pi_div_three_integral_eq_zero`.
* Lemma (2.2)(3) (lines 193–195, 202–207): `norm_exp_sub_one_le_two_mul`,
  `norm_exp_sub_one_lt_two_mul`, `norm_exp_sub_one_le_mul_exp`.
* Section (2.3) acute-angle step (lines 297–298): `angle_lt_pi_div_two_and_sin_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory Set
open scoped Topology

/-! ### Angular Expectation Lower Bound and Sharpness -/

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma exp_arg_mul_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

private lemma abs_arg_sub_le_of_cos_le {α β θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 2 * Real.pi / 3)
    (hα : |α| ≤ θ) (hβ : |β| ≤ θ) (hcos : Real.cos θ ≤ Real.cos (α - β)) : |α - β| ≤ θ := by
  by_contra hlt
  push Not at hlt
  have hbound : |α - β| < 4 * Real.pi / 3 := by
    calc
      |α - β| ≤ |α| + |β| := abs_sub α β
      _ ≤ θ + θ := add_le_add hα hβ
      _ < 4 * Real.pi / 3 := by linarith
  rw [← Real.cos_abs (α - β)] at hcos
  rcases le_or_gt |α - β| Real.pi with hpi | hpi
  · exact not_lt_of_ge hcos (Real.strictAntiOn_cos ⟨hθ₀, by linarith⟩ ⟨abs_nonneg _, hpi⟩ hlt)
  · set t : ℝ := 2 * Real.pi - |α - β|
    have ht_gt : θ < t := by dsimp [t]; linarith
    have ht_le : t ≤ Real.pi := by dsimp [t]; linarith
    have hcos_t : Real.cos t = Real.cos |α - β| := by
      dsimp [t]
      exact Real.cos_two_pi_sub |α - β|
    exact not_lt_of_ge (hcos_t ▸ hcos)
      (Real.strictAntiOn_cos ⟨hθ₀, by linarith⟩ ⟨by linarith, ht_le⟩ ht_gt)

/-- If `f : X → ℂ` is integrable on a probability space `(X, μ)`, never vanishes, and the
unoriented angle between `f x` and `f y` is at most `θ < 2π / 3` for all `x, y : X`, then
`Real.cos (θ / 2) * ∫ x, ‖f x‖ ∂μ ≤ ‖∫ x, f x ∂μ‖`. -/
theorem norm_integral_ge_cos_half_mul_integral_norm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Integrable f μ) (hf_ne : ∀ x, f x ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 2 * Real.pi / 3)
    (hangle : ∀ x y, InnerProductGeometry.angle (f x) (f y) ≤ θ) :
    Real.cos (θ / 2) * ∫ x, ‖f x‖ ∂μ ≤ ‖∫ x, f x ∂μ‖ := by
  obtain ⟨x₁⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  let u : X → ℂ := fun x ↦ (‖f x‖⁻¹ : ℝ) • f x
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x ↦ by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf_ne x))
  have hu_ne : ∀ x, u x ≠ 0 := fun x ↦ norm_ne_zero_iff.mp (by rw [hu_norm x]; exact one_ne_zero)
  let w : X → ℂ := fun x ↦ u x * star (u x₁)
  have hw_div : ∀ x, w x = u x / u x₁ := fun x ↦ by
    change u x * star (u x₁) = u x / u x₁
    rw [star_eq_inv_of_norm_eq_one (hu_norm x₁), div_eq_mul_inv]
  have hw_norm : ∀ x, ‖w x‖ = 1 := fun x ↦ by
    rw [hw_div x, norm_div, hu_norm x, hu_norm x₁, div_one]
  have hu_angle : ∀ x y, InnerProductGeometry.angle (u x) (u y) =
      InnerProductGeometry.angle (f x) (f y) := fun x y ↦ by
    simp only [u]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr (hf_ne x))),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr (hf_ne y)))]
  have hw_arg : ∀ x, |(w x).arg| ≤ θ := fun x ↦ by
    rw [hw_div x, ← Complex.angle_eq_abs_arg (hu_ne x) (hu_ne x₁), hu_angle x x₁]
    exact hangle x x₁
  have hw_cos : ∀ x y, Real.cos θ ≤ Real.cos ((w x).arg - (w y).arg) := fun x y ↦ by
    have hmul : w x * star (w y) = u x / u y := by
      rw [star_eq_inv_of_norm_eq_one (hw_norm y), hw_div x, hw_div y, inv_div,
        div_mul_div_cancel₀ (hu_ne x₁)]
    have hre_exp : (w x * star (w y)).re = Real.cos ((w x).arg - (w y).arg) := by
      have hx_exp := exp_arg_mul_I_of_norm_eq_one (hw_norm x)
      have hy_exp := exp_arg_mul_I_of_norm_eq_one (hw_norm y)
      have hy_star : star (w y) = Complex.exp (-((w y).arg : ℂ) * Complex.I) := by
        rw [star_eq_inv_of_norm_eq_one (hw_norm y)]
        nth_rw 1 [← hy_exp]
        rw [← Complex.exp_neg, neg_mul]
      nth_rw 1 [← hx_exp]
      rw [hy_star, ← Complex.exp_add]
      have harg : ((w x).arg : ℂ) * Complex.I + -((w y).arg : ℂ) * Complex.I =
          (((w x).arg - (w y).arg : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hre_div : (u x / u y).re = Real.cos (InnerProductGeometry.angle (f x) (f y)) := by
      have hdiv_norm : ‖u x / u y‖ = 1 := by
        rw [norm_div, hu_norm x, hu_norm y, div_one]
      have hcos_arg := Complex.cos_arg (div_ne_zero (hu_ne x) (hu_ne y))
      rw [hdiv_norm, div_one] at hcos_arg
      rw [← hcos_arg, ← Real.cos_abs, ← Complex.angle_eq_abs_arg (hu_ne x) (hu_ne y), hu_angle x y]
    rw [← hre_exp, hmul, hre_div]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (by linarith) (hangle x y)
  have harg_diff : ∀ x y, |(w x).arg - (w y).arg| ≤ θ := fun x y ↦
    abs_arg_sub_le_of_cos_le hθ₀ hθ (hw_arg x) (hw_arg y) (hw_cos x y)
  let S : Set ℝ := Set.range (fun x ↦ (w x).arg)
  have hS_ne : S.Nonempty := ⟨_, x₁, rfl⟩
  have hS_above : BddAbove S := ⟨θ, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hw_arg x)⟩
  have hS_below : BddBelow S := ⟨-θ, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hw_arg x)).1⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have hb_sub_a : b - a ≤ θ := by
    have hle_y : ∀ y, b - θ ≤ (w y).arg := fun y ↦ by
      have hb_le : b ≤ (w y).arg + θ := csSup_le hS_ne (by
        rintro _ ⟨x, rfl⟩
        linarith [(abs_le.mp (harg_diff x y)).2])
      linarith
    have hle_a : b - θ ≤ a := le_csInf hS_ne (by rintro _ ⟨y, rfl⟩; exact hle_y y)
    linarith
  let γ : ℝ := (a + b) / 2
  have harg_γ : ∀ x, |(w x).arg - γ| ≤ θ / 2 := fun x ↦ by
    have ha_le : a ≤ (w x).arg := csInf_le hS_below ⟨x, rfl⟩
    have hle_b : (w x).arg ≤ b := le_csSup hS_above ⟨x, rfl⟩
    rw [abs_le]
    constructor <;> dsimp [γ] <;> linarith
  let c : ℂ := Complex.exp (-(γ : ℂ) * Complex.I) * star (u x₁)
  have hc_norm : ‖c‖ = 1 := by
    change ‖Complex.exp (-(γ : ℂ) * Complex.I) * star (u x₁)‖ = 1
    rw [norm_mul, show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_star, hu_norm x₁, mul_one]
  have hpt : ∀ x, Real.cos (θ / 2) * ‖f x‖ ≤ (c * f x).re := fun x ↦ by
    have hcos_x : Real.cos (θ / 2) ≤ Real.cos ((w x).arg - γ) := by
      rw [← Real.cos_abs ((w x).arg - γ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (harg_γ x)
    have hcf : c * f x = (‖f x‖ : ℂ) * Complex.exp ((((w x).arg - γ : ℝ) : ℂ) * Complex.I) := by
      have hf_eq : f x = (‖f x‖ : ℂ) * u x := by
        dsimp [u]
        rw [← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hf_ne x)), Complex.ofReal_one, one_mul]
      conv_lhs => rw [hf_eq]
      have hcw : c * u x = Complex.exp ((((w x).arg - γ : ℝ) : ℂ) * Complex.I) := by
        change (Complex.exp (-(γ : ℂ) * Complex.I) * star (u x₁)) * u x = _
        rw [mul_assoc, mul_comm (star (u x₁)) (u x), show u x * star (u x₁) = w x from rfl]
        nth_rw 1 [← exp_arg_mul_I_of_norm_eq_one (hw_norm x)]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_left_comm, hcw]
    have hre : (c * f x).re = ‖f x‖ * Real.cos ((w x).arg - γ) := by
      rw [hcf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre, mul_comm (Real.cos (θ / 2)) ‖f x‖]
    exact mul_le_mul_of_nonneg_left hcos_x (norm_nonneg (f x))
  have hint_mono :
      ∫ x, Real.cos (θ / 2) * ‖f x‖ ∂μ ≤ ∫ x, (c * f x).re ∂μ :=
    MeasureTheory.integral_mono (hf.norm.const_mul _)
      (Complex.reCLM.integrable_comp (hf.const_mul c)) hpt
  have hlhs : ∫ x, Real.cos (θ / 2) * ‖f x‖ ∂μ = Real.cos (θ / 2) * ∫ x, ‖f x‖ ∂μ :=
    MeasureTheory.integral_const_mul _ _
  have hrhs : ∫ x, (c * f x).re ∂μ = (c * ∫ x, f x ∂μ).re := by
    have h1 := Complex.reCLM.integral_comp_comm (hf.const_mul c)
    simp only [Complex.reCLM_apply] at h1
    rw [h1, MeasureTheory.integral_const_mul]
  calc
    Real.cos (θ / 2) * ∫ x, ‖f x‖ ∂μ = ∫ x, Real.cos (θ / 2) * ‖f x‖ ∂μ := hlhs.symm
    _ ≤ ∫ x, (c * f x).re ∂μ := hint_mono
    _ = (c * ∫ x, f x ∂μ).re := hrhs
    _ ≤ ‖c * ∫ x, f x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x, f x ∂μ‖ := by rw [norm_mul, hc_norm, one_mul]

/-- If `f : X → ℂ` is integrable on a probability space `(X, μ)`, never vanishes, and has pairwise
angles at most `θ < 2π / 3`, then `∫ x, f x ∂μ ≠ 0`. -/
theorem integral_ne_zero_of_angle_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Integrable f μ) (hf_ne : ∀ x, f x ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 2 * Real.pi / 3)
    (hangle : ∀ x y, InnerProductGeometry.angle (f x) (f y) ≤ θ) :
    ∫ x, f x ∂μ ≠ 0 := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hnorm_pos : 0 < ∫ x, ‖f x‖ ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ norm_nonneg (f x)) hf.norm]
    have hsupp : Function.support (fun x ↦ ‖f x‖) = Set.univ := by
      ext x
      simp [norm_ne_zero_iff.mpr (hf_ne x)]
    rw [hsupp, MeasureTheory.measure_univ]
    exact zero_lt_one
  have hle := norm_integral_ge_cos_half_mul_integral_norm hf hf_ne hθ₀ hθ hangle
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le (mul_pos hcos_pos hnorm_pos) hle).ne'

/-- Sharpness of the threshold `θ < 2π / 3`: at `θ = 2π / 3`, the three cube roots of unity under
the uniform probability measure on `Fin 3` have pairwise angles at most `2π / 3`, never vanish,
and satisfy `0 < Real.cos (Real.pi / 3) * ∫ x, ‖f x‖ ∂μ`, yet `∫ x, f x ∂μ = 0`. -/
theorem exists_angle_le_two_pi_div_three_integral_eq_zero :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (f : Fin 3 → ℂ),
      Integrable f μ ∧ (∀ x, f x ≠ 0) ∧
      (∀ x y, InnerProductGeometry.angle (f x) (f y) ≤ 2 * Real.pi / 3) ∧
      0 < Real.cos (Real.pi / 3) * ∫ x, ‖f x‖ ∂μ ∧
      ∫ x, f x ∂μ = 0 := by
  let μ : Measure (Fin 3) := Measure.uniformOfFinset Finset.univ
  have hμ : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let f : Fin 3 → ℂ := fun k ↦ Complex.exp (((2 * Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I)
  refine ⟨μ, hμ, f, Integrable.of_finite, fun x ↦ Complex.exp_ne_zero _, ?_, ?_, ?_⟩
  · intro x y
    dsimp [f]
    rw [Complex.angle_exp_exp]
    have hcase : ∀ d ∈ ({0, 2 * Real.pi / 3, -(2 * Real.pi / 3),
        4 * Real.pi / 3, -(4 * Real.pi / 3)} : Set ℝ),
        |toIocMod Real.two_pi_pos (-Real.pi) d| ≤ 2 * Real.pi / 3 := by
      rintro d (rfl | rfl | rfl | rfl | rfl)
      · rw [(toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_zero]
        positivity
      · rw [(toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_of_nonneg (by positivity)]
      · rw [(toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_neg,
          abs_of_nonneg (by positivity)]
      · rw [← toIocMod_sub_zsmul Real.two_pi_pos (-Real.pi) (4 * Real.pi / 3) 1]
        have hsub : 4 * Real.pi / 3 - (1 : ℤ) • (2 * Real.pi) = -(2 * Real.pi / 3) := by
          simp; ring
        rw [hsub, (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_neg,
          abs_of_nonneg (by positivity)]
      · rw [← toIocMod_sub_zsmul Real.two_pi_pos (-Real.pi) (-(4 * Real.pi / 3)) (-1)]
        have hsub : -(4 * Real.pi / 3) - (-1 : ℤ) • (2 * Real.pi) = 2 * Real.pi / 3 := by
          simp; ring
        rw [hsub, (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_of_nonneg (by positivity)]
    apply hcase
    fin_cases x <;> fin_cases y <;> simp <;> ring_nf <;> tauto
  · have hnorm : ∫ x, ‖f x‖ ∂μ = 1 := by
      have h1 : (fun x ↦ ‖f x‖) = fun _ ↦ (1 : ℝ) := by
        ext x
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h1, MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one]
    rw [hnorm, mul_one, Real.cos_pi_div_three]
    norm_num
  · rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
    have hμ_sing : ∀ x : Fin 3, μ.real {x} = (3 : ℝ)⁻¹ := fun x ↦ by
      rw [MeasureTheory.measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
        (Finset.mem_univ x)]
      simp
    simp only [hμ_sing, ← Finset.smul_sum, Fin.sum_univ_three]
    let ω : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = ω := by simp [f, ω]
    have hf2 : f 2 = ω ^ 2 := by
      dsimp [f, ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hω3 : ω ^ 3 = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      convert Complex.exp_two_pi_mul_I using 2
      push_cast
      ring
    have hω_ne : ω ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      dsimp [ω] at hre
      rw [Complex.exp_ofReal_mul_I_re, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] at hre
      norm_num at hre
    have hsum : f 0 + f 1 + f 2 = 0 := by
      rw [hf0, hf1, hf2]
      apply mul_left_cancel₀ (sub_ne_zero.mpr hω_ne)
      linear_combination hω3
    rw [hsum, smul_zero]

/-! ### Complex Exponential Deviation Bounds -/

/-- For `z : ℂ` with `‖z‖ ≤ 1`, `‖Complex.exp z - 1‖ ≤ 2 * ‖z‖`. -/
theorem norm_exp_sub_one_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ :=
  Complex.norm_exp_sub_one_le hz

/-- Strict exponential deviation bound on the punctured unit disc: for `0 < ‖z‖ ≤ 1`,
`‖Complex.exp z - 1‖ < 2 * ‖z‖`. -/
theorem norm_exp_sub_one_lt_two_mul {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ < 2 * ‖z‖ := by
  have h1 : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  have hconv : Real.exp ‖z‖ ≤ (1 - ‖z‖) * Real.exp 0 + ‖z‖ * Real.exp 1 := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hz1) (norm_nonneg z) (by ring)
    simpa using h
  have h2 : Real.exp ‖z‖ - 1 ≤ (Real.exp 1 - 1) * ‖z‖ := by
    rw [Real.exp_zero] at hconv
    linarith
  have h3 : (Real.exp 1 - 1) * ‖z‖ < 2 * ‖z‖ :=
    mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_three]) hz0
  exact h1.trans_lt (h2.trans_lt h3)

/-- General complex exponential deviation bound: `‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖` for
every `z : ℂ`. -/
theorem norm_exp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

/-! ### Acute-Angle Perturbation Bound -/

/-- If `a ≠ 0` and `‖b - a‖ < ‖a‖`, then `b ≠ 0`, the angle between `a` and `b` is strictly
acute (`< π / 2`), and `Real.sin (InnerProductGeometry.angle a b) ≤ ‖b - a‖ / ‖a‖`. -/
theorem angle_lt_pi_div_two_and_sin_le {a b : ℂ} (ha : a ≠ 0) (hba : ‖b - a‖ < ‖a‖) :
    b ≠ 0 ∧ InnerProductGeometry.angle a b < Real.pi / 2 ∧
      Real.sin (InnerProductGeometry.angle a b) ≤ ‖b - a‖ / ‖a‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_sub, norm_neg] at hba
    exact hba.false
  let w : ℂ := b / a
  have hw : w ≠ 0 := div_ne_zero hb ha
  have hw_sub : ‖w - 1‖ = ‖b - a‖ / ‖a‖ := by
    dsimp [w]
    rw [div_sub_one ha, norm_div]
  have hw_lt : ‖w - 1‖ < 1 := by
    rw [hw_sub, div_lt_one ha_pos]
    exact hba
  have hx_pos : 0 < w.re := by
    have hsq : (w.re - 1) ^ 2 + w.im ^ 2 < 1 := by
      have h1 : ‖w - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1)]
      rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, ← sq, ← sq] at h1
    nlinarith [sq_nonneg w.im]
  have hang_eq : InnerProductGeometry.angle a b = |w.arg| := by
    rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hb ha]
  have hang_lt : InnerProductGeometry.angle a b < Real.pi / 2 := by
    rw [hang_eq]
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos |w.arg| ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.pi_div_two_pos.le) (Complex.abs_arg_le_pi w)
        hge
    have hcos_pos : 0 < Real.cos |w.arg| := by
      rw [Real.cos_abs, Complex.cos_arg hw]
      exact div_pos hx_pos (norm_pos_iff.mpr hw)
    exact (not_le_of_gt hcos_pos) hcos_le
  refine ⟨hb, hang_lt, ?_⟩
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle a b) :=
    InnerProductGeometry.sin_angle_nonneg a b
  have hdiv_nn : 0 ≤ ‖b - a‖ / ‖a‖ := by positivity
  rw [← sq_le_sq₀ hsin_nn hdiv_nn, ← hw_sub]
  have hsin_abs_sq : Real.sin |w.arg| ^ 2 = Real.sin w.arg ^ 2 := by
    rcases abs_cases w.arg with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hsin_sq : Real.sin (InnerProductGeometry.angle a b) ^ 2 =
      w.im ^ 2 / (w.re ^ 2 + w.im ^ 2) := by
    rw [hang_eq, hsin_abs_sq, Complex.sin_arg, div_pow, Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
  have hw1_sq : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, ← sq, ← sq]
  have hw_sq_pos : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
  rw [hsin_sq, hw1_sq, div_le_iff₀ hw_sq_pos]
  have hid : (w.re ^ 2 + w.im ^ 2) * ((w.re - 1) ^ 2 + w.im ^ 2) - w.im ^ 2 =
      (w.re ^ 2 + w.im ^ 2 - w.re) ^ 2 := by ring
  linarith [sq_nonneg (w.re ^ 2 + w.im ^ 2 - w.re)]

end Papers.arxiv_2406_04179
