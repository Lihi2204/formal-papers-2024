module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_07190.Defs
public import Papers.arxiv_2411_07190.StripAlmostPeriodic

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Wiener-Algebra Horizontal Slices and Reciprocal Series for Real-Rooted Dirichlet Series

This module develops the Bohr mean-value coefficient extraction and Gelfand / Wiener `1/f`
horizontal-slice machinery in the discrete convolution algebra `AddLpOneAlgebra ℝ` for absolutely
convergent Dirichlet series `Q` with bounded real frequency support and only real zeros in
S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and
Dirichlet series* (`arXiv:2411.07190`, lines 174–175):

1. **Bohr mean-value extraction and exponential-decay helpers**:
   `bohrMeanValue_tendsto_of_l1` and `tendsto_tsum_mul_exp_neg_two_pi`.
2. **Gelfand–Bohr unit criterion in `AddLpOneAlgebra ℝ` and horizontal slices `Q.slice y`**:
   `isUnit_iff_forall_bohrEvalAlgHom_ne_zero`, `DirichletSeries.isUnit_slice_of_hasOnlyRealZeros`,
   and `DirichletSeries.exists_inv_horiz_l1_of_hasOnlyRealZeros` (showing that `x ↦ (Q(x + i y))⁻¹`
   expands into an absolutely convergent Fourier–Bohr series for every `y ≠ 0`).
3. **Cauchy rectangle independence of `Q'/Q` horizontal-slice coefficients**:
   `DirichletSeries.exists_logDeriv_upperHalfPlane_l1_slice`.

## Main declarations

* `Papers.arxiv_2411_07190.bohrMeanValue_tendsto_of_l1`
* `Papers.arxiv_2411_07190.DirichletSeries.isUnit_slice_of_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.DirichletSeries.exists_inv_horiz_l1_of_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.DirichletSeries.exists_logDeriv_upperHalfPlane_l1_slice`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 174–175 (absolutely convergent Fourier expansion of `1/Q(x + i y)` and `Q'/Q` on horizontal
  lines `Im z = y ≠ 0`): `DirichletSeries.exists_inv_horiz_l1_of_hasOnlyRealZeros`,
  `DirichletSeries.exists_logDeriv_upperHalfPlane_l1_slice`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2411_07190

/-! ### 1. Exponential-Decay and Bohr Mean-Value Helpers -/

/-- Evaluation of the standard additive character `Real.fourierChar (x * ω)` in `ℂ` as
`exp (2 * π * I * ω * x)`. -/
theorem fourierChar_mul_coe_eq_exp (x ω : ℝ) :
    (Real.fourierChar (x * ω) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) := by
  rw [Real.fourierChar_apply]
  push_cast
  congr 1
  ring

/-- Nonpositive-exponent bound `exp (-2 * π * d * y) ≤ 1` for `d ≥ 0` and `y ≥ 0`. -/
theorem exp_neg_two_pi_mul_le_one {d y : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) :
    Real.exp (-2 * Real.pi * d * y) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hprod : 0 ≤ Real.pi * d * y := mul_nonneg (mul_nonneg Real.pi_pos.le hd) hy
  linarith

private lemma norm_two_mul_complex {T : ℝ} (hT : 0 < T) : ‖(2 * T : ℂ)‖ = 2 * T := by
  have hcast : (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma bohrMeanValue_norm_le_of_bound {f : ℝ → ℂ} {T C : ℝ} (hT : 0 < T)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C) :
    ‖((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, f x‖ ≤ C := by
  rw [norm_mul, norm_inv, norm_two_mul_complex hT]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    fun x _ ↦ hf x
  have habs : |T - -T| = 2 * T := by
    rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)]
  rw [habs] at hint
  calc
    (2 * T)⁻¹ * ‖∫ x : ℝ in (-T)..T, f x‖ ≤ (2 * T)⁻¹ * (C * (2 * T)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by field_simp

/-- Dominated-convergence vanishing of `∑' ω, w ω * exp (-2 * π * δ ω * y)` as `y → +∞` for a
nonnegative summable weight `w` and strictly positive decay rates `δ ω > 0` on `supp w`. -/
theorem tendsto_tsum_mul_exp_neg_two_pi {w δ : ℝ → ℝ}
    (hw_nonneg : ∀ ω : ℝ, 0 ≤ w ω) (hw_sum : Summable w)
    (hδ_pos : ∀ ω : ℝ, w ω ≠ 0 → 0 < δ ω) :
    Tendsto (fun y : ℝ ↦ ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * δ ω * y)) atTop (𝓝 0) := by
  have hpoint : ∀ ω : ℝ,
      Tendsto (fun y : ℝ ↦ w ω * Real.exp (-2 * Real.pi * δ ω * y)) atTop (𝓝 0) := by
    intro ω
    by_cases hw0 : w ω = 0
    · simp [hw0]
    · have hpos : 0 < Real.pi * δ ω := mul_pos Real.pi_pos (hδ_pos ω hw0)
      have hneg : -2 * Real.pi * δ ω < 0 := by
        have hlin : -2 * Real.pi * δ ω = -2 * (Real.pi * δ ω) := by ring
        linarith
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).const_mul (w ω)
  have hdom :
      ∀ᶠ y : ℝ in atTop, ∀ ω : ℝ, ‖w ω * Real.exp (-2 * Real.pi * δ ω * y)‖ ≤ w ω := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy ω
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg ω) (Real.exp_pos _).le)]
    by_cases hw0 : w ω = 0
    · simp [hw0]
    · exact mul_le_of_le_one_right (hw_nonneg ω)
        (exp_neg_two_pi_mul_le_one (hδ_pos ω hw0).le hy)
  simpa using tendsto_tsum_of_dominated_convergence hw_sum hpoint hdom

private lemma bohrMeanValue_exp_tendsto (δ : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
        Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)))
      atTop (𝓝 (if δ = 0 then (1 : ℂ) else 0)) := by
  by_cases hδ : δ = 0
  · subst hδ
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only
    have h2T : (2 * T : ℂ) ≠ 0 := by exact_mod_cast (show 2 * T ≠ 0 by linarith)
    have hsub : ((T - -T : ℝ) : ℂ) = (2 * T : ℂ) := by push_cast; ring
    rw [hsub, inv_mul_cancel₀ h2T]
  · simp only [hδ, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (δ : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hδ]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, Complex.exp (c * (x : ℂ))‖ ≤
          (1 / ‖c‖) * T⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [integral_exp_mul_complex hc, norm_mul, norm_inv, norm_div, norm_two_mul_complex hT]
      have hnum : ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
        have hre1 : (c * (T : ℂ)).re = 0 := by simp [c, Complex.mul_re]
        have hre2 : (c * ((-T : ℝ) : ℂ)).re = 0 := by simp [c, Complex.mul_re]
        exact (norm_sub_le _ _).trans_eq
          (by rw [Complex.norm_exp, hre1, Complex.norm_exp, hre2]; norm_num)
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc
        (2 * T)⁻¹ * (‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ / ‖c‖)
            ≤ (2 * T)⁻¹ * (2 / ‖c‖) := by gcongr
        _ = (1 / ‖c‖) * T⁻¹ := by field_simp
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using tendsto_inv_atTop_zero.const_mul (1 / ‖c‖)

/-- Bohr mean-value extraction of Fourier–Bohr coefficients: for any norm-summable family
`a : ℝ → ℂ`, the ergodic average of
`(∑' ω, a ω * exp (2 * π * I * ω * x)) * exp (-2 * π * I * ω₀ * x)`
over `[-T, T]` converges to `a ω₀` as `T → +∞`. -/
theorem bohrMeanValue_tendsto_of_l1 (a : ℝ → ℂ) (ha : Summable fun ω : ℝ ↦ ‖a ω‖) (ω₀ : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
        (∑' ω : ℝ, a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)))
      atTop (𝓝 (a ω₀)) := by
  have hsupp_eq : Function.support a = Function.support fun ω : ℝ ↦ ‖a ω‖ := by
    ext ω
    simp
  have : Countable (Function.support a) := (hsupp_eq ▸ ha.countable_support).to_subtype
  let F : ℝ → ℝ → ℂ := fun ω x ↦
    a ω * Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ))
  have hrewrite : ∀ x : ℝ,
      (∑' ω : ℝ, a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)) = ∑' ω : ℝ, F ω x := by
    intro x
    have hs :
        Summable fun ω : ℝ ↦ a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
      Summable.of_norm <| by simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using ha
    rw [← hs.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hterm_norm : ∀ (ω x : ℝ), ‖F ω x‖ = ‖a ω‖ := fun ω x ↦ by
    have hre : (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hint_swap : ∀ T : ℝ, 0 ≤ T →
      (∫ x : ℝ in (-T)..T, ∑' ω : ℝ, F ω x) = ∑' ω : ℝ, ∫ x : ℝ in (-T)..T, F ω x := by
    intro T hT
    have hsub1 : ∀ x : ℝ, (∑' ω : ℝ, F ω x) = ∑' ω : Function.support a, F ω.1 x := fun x ↦
      (tsum_subtype_eq_of_support_subset fun ω hω ↦ by
        simp only [Function.mem_support, F, ne_eq, mul_eq_zero, Complex.exp_ne_zero,
          or_false] at hω
        exact hω).symm
    have hsub2 : (∑' ω : ℝ, ∫ x : ℝ in (-T)..T, F ω x) =
        ∑' ω : Function.support a, ∫ x : ℝ in (-T)..T, F ω.1 x :=
      (tsum_subtype_eq_of_support_subset fun ω hω ↦ by
        simp only [Function.mem_support, ne_eq] at hω ⊢
        intro ha0
        apply hω
        have hF0 : F ω = fun _ ↦ 0 := by ext x; simp [F, ha0]
        rw [hF0]
        simp).symm
    simp_rw [hsub1]
    rw [hsub2, intervalIntegral.integral_of_le (by linarith)]
    have hres := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T))
      (fun ω : Function.support a ↦
        Continuous.integrableOn_Ioc (a := -T) (b := T) (μ := MeasureTheory.volume)
          (show Continuous (F ω.1) by dsimp only [F]; fun_prop))
      (by simp_rw [hterm_norm, MeasureTheory.setIntegral_const, smul_eq_mul]
          exact (ha.subtype (fun ω ↦ ω ∈ Function.support a)).mul_left _)
    simpa only [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] using hres.symm
  have hpoint : ∀ ω : ℝ,
      Tendsto (fun T : ℝ ↦ ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x)
        atTop (𝓝 (if ω = ω₀ then a ω₀ else 0)) := by
    intro ω
    have hpull : ∀ T : ℝ, ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x =
        a ω * (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ))) := fun T ↦ by
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul]
      ring
    simp_rw [hpull]
    convert (bohrMeanValue_exp_tendsto (ω - ω₀)).const_mul (a ω) using 2
    by_cases hω : ω = ω₀
    · subst hω; simp
    · simp [hω, sub_ne_zero.mpr hω]
  have htsum_lim := tendsto_tsum_of_dominated_convergence ha hpoint
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ω ↦
      bohrMeanValue_norm_le_of_bound hT fun x ↦ (hterm_norm ω x).le)
  rw [tsum_ite_eq] at htsum_lim
  refine htsum_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  simp_rw [hrewrite]
  rw [hint_swap T hT.le, tsum_mul_left]

/-! ### 2. Wiener Algebra `AddLpOneAlgebra ℝ` and Horizontal Slices of `Q` -/

/-- Evaluation `ℂ`-algebra homomorphism on the discrete convolution algebra `AddLpOneAlgebra ℝ`
at a Bohr character `χ : BohrReal`. -/
def bohrEvalAlgHom (χ : BohrReal) : DiscreteConvolution.AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ where
  toFun a := ∑' ω : ℝ, a.ofConv ω * (χ ω : ℂ)
  map_one' := by
    rw [DiscreteConvolution.AddLpOneAlgebra.one_def, tsum_eq_single 0 fun ω hω ↦ by
      rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne 1 hω, zero_mul] ]
    simp
  map_mul' a b := by
    have ha : Summable fun ω : ℝ ↦ ‖a.ofConv ω * (χ ω : ℂ)‖ := by
      simpa [Circle.norm_coe] using a.summable_norm_ofConv
    have hb : Summable fun ω : ℝ ↦ ‖b.ofConv ω * (χ ω : ℂ)‖ := by
      simpa [Circle.norm_coe] using b.summable_norm_ofConv
    refine Eq.trans (tsum_congr fun ω ↦ ?_)
      (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
    refine ((a.summable_ofConv_mul_sub b ω).tsum_mul_right _).symm.trans
      (tsum_congr fun μ ↦ ?_)
    have hχ : (χ μ : ℂ) * (χ (ω - μ) : ℂ) = (χ ω : ℂ) := by
      rw [← Circle.coe_mul, ← χ.map_add, add_sub_cancel]
    rw [← hχ]
    ring
  map_zero' := by simp
  map_add' a b := by
    have ha : Summable fun ω : ℝ ↦ a.ofConv ω * (χ ω : ℂ) :=
      Summable.of_norm <| by simpa [Circle.norm_coe] using a.summable_norm_ofConv
    have hb : Summable fun ω : ℝ ↦ b.ofConv ω * (χ ω : ℂ) :=
      Summable.of_norm <| by simpa [Circle.norm_coe] using b.summable_norm_ofConv
    simp only [DiscreteConvolution.AddLpOneAlgebra.ofConv_add_apply, add_mul]
    exact ha.tsum_add hb
  commutes' c := by
    rw [DiscreteConvolution.AddLpOneAlgebra.algebraMap_eq_single,
      Algebra.algebraMap_self_apply,
      tsum_eq_single 0 fun ω hω ↦ by
        rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne c hω, zero_mul] ]
    simp

/-- Series formula for `bohrEvalAlgHom χ a`. -/
@[simp]
theorem bohrEvalAlgHom_apply (χ : BohrReal) (a : DiscreteConvolution.AddLpOneAlgebra ℝ) :
    bohrEvalAlgHom χ a = ∑' ω : ℝ, a.ofConv ω * (χ ω : ℂ) := by
  rfl

private lemma continuous_bohrEvalAlgHom (a : DiscreteConvolution.AddLpOneAlgebra ℝ) :
    Continuous fun χ : BohrReal ↦ bohrEvalAlgHom χ a :=
  continuous_tsum (fun ω ↦ continuous_const.mul
    (continuous_subtype_val.comp (BohrReal.continuous_eval ω)))
    a.summable_norm_ofConv fun _ _ ↦ by simp [Circle.norm_coe]

private lemma norm_algHom_single_real
    (φ : DiscreteConvolution.AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ) (ω : ℝ) :
    ‖φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1)‖ = 1 := by
  have h1 : ‖φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1)‖ ≤ 1 := by
    simpa using DiscreteConvolution.AddLpOneAlgebra.norm_algHom_le φ
      (DiscreteConvolution.AddLpOneAlgebra.single ω 1)
  have h2 : ‖φ (DiscreteConvolution.AddLpOneAlgebra.single (-ω) 1)‖ ≤ 1 := by
    simpa using DiscreteConvolution.AddLpOneAlgebra.norm_algHom_le φ
      (DiscreteConvolution.AddLpOneAlgebra.single (-ω) 1)
  have hprod : ‖φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1)‖ *
      ‖φ (DiscreteConvolution.AddLpOneAlgebra.single (-ω) 1)‖ = 1 := by
    rw [← norm_mul, ← map_mul, DiscreteConvolution.AddLpOneAlgebra.single_mul_single,
      add_neg_cancel, mul_one, ← DiscreteConvolution.AddLpOneAlgebra.one_def, map_one, norm_one]
  nlinarith [norm_nonneg (φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1)),
    norm_nonneg (φ (DiscreteConvolution.AddLpOneAlgebra.single (-ω) 1))]

private def bohrRealOfAlgHom (φ : DiscreteConvolution.AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ) : BohrReal where
  toFun ω := ⟨φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1),
    mem_sphere_zero_iff_norm.2 (norm_algHom_single_real φ ω)⟩
  map_zero' := Subtype.ext <| by
    change φ (DiscreteConvolution.AddLpOneAlgebra.single 0 1) = 1
    rw [← DiscreteConvolution.AddLpOneAlgebra.one_def, map_one]
  map_add' x y := Subtype.ext <| by
    change φ (DiscreteConvolution.AddLpOneAlgebra.single (x + y) 1) =
      φ (DiscreteConvolution.AddLpOneAlgebra.single x 1) *
        φ (DiscreteConvolution.AddLpOneAlgebra.single y 1)
    rw [← map_mul, DiscreteConvolution.AddLpOneAlgebra.single_mul_single, mul_one]

private lemma algHom_eq_bohrEvalAlgHom (φ : DiscreteConvolution.AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ) :
    φ = bohrEvalAlgHom (bohrRealOfAlgHom φ) := by
  ext a
  let φCLM := φ.toLinearMap.mkContinuous 1 fun b ↦ by
    simpa using DiscreteConvolution.AddLpOneAlgebra.norm_algHom_le φ b
  have hsum := (DiscreteConvolution.AddLpOneAlgebra.hasSum_single a).mapL φCLM
  have hterm : ∀ ω : ℝ, φCLM (DiscreteConvolution.AddLpOneAlgebra.single ω (a.ofConv ω)) =
      a.ofConv ω * (bohrRealOfAlgHom φ ω : ℂ) := fun ω ↦ by
    change φ (DiscreteConvolution.AddLpOneAlgebra.single ω (a.ofConv ω)) =
      a.ofConv ω * φ (DiscreteConvolution.AddLpOneAlgebra.single ω 1)
    rw [show DiscreteConvolution.AddLpOneAlgebra.single ω (a.ofConv ω) =
        a.ofConv ω • DiscreteConvolution.AddLpOneAlgebra.single ω 1 by
      rw [← DiscreteConvolution.AddLpOneAlgebra.single_smul, mul_one],
      AlgHom.map_smul_of_tower, smul_eq_mul]
  simp_rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- Gelfand–Bohr Wiener `1/f` invertibility criterion on `AddLpOneAlgebra ℝ`: an element `a` is
invertible if and only if its Gelfand transform `bohrEvalAlgHom χ a` is nonzero at every
character `χ : BohrReal`. -/
theorem isUnit_iff_forall_bohrEvalAlgHom_ne_zero
    (a : DiscreteConvolution.AddLpOneAlgebra ℝ) :
    IsUnit a ↔ ∀ χ : BohrReal, bohrEvalAlgHom χ a ≠ 0 := by
  refine ⟨fun ha χ ↦ (ha.map (bohrEvalAlgHom χ)).ne_zero, fun hne ↦ ?_⟩
  by_contra ha
  obtain ⟨ψ, hψ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
  have hφ0 : WeakDual.CharacterSpace.equivAlgHom ψ a = 0 := hψ
  rw [algHom_eq_bohrEvalAlgHom (WeakDual.CharacterSpace.equivAlgHom ψ)] at hφ0
  exact hne _ hφ0

/-- Horizontal-slice element in `AddLpOneAlgebra ℝ` associated to a Dirichlet series `Q` at
vertical height `y : ℝ`, with Fourier–Bohr coefficients `Q.coeff ω * exp (-2 * π * ω * y)`. -/
def DirichletSeries.slice (Q : DirichletSeries) (y : ℝ) :
    DiscreteConvolution.AddLpOneAlgebra ℝ :=
  DiscreteConvolution.AddLpOneAlgebra.toConv
    ⟨fun ω : ℝ ↦ Q.coeff ω * Complex.exp (-2 * Real.pi * (ω : ℂ) * (y : ℂ)), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      obtain ⟨M, _, hM⟩ := Q.exists_freq_bound
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_)
        (Q.summable_norm_coeff.mul_right (Real.exp (2 * Real.pi * M * |y|)))
      by_cases hω0 : Q.coeff ω = 0
      · simp [hω0]
      · have hre : (-2 * Real.pi * (ω : ℂ) * (y : ℂ)).re = -2 * Real.pi * ω * y := by
          simp [Complex.mul_re]
        rw [norm_mul, Complex.norm_exp, hre]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hprod : -ω * y ≤ M * |y| := (le_abs_self _).trans
          ((by rw [abs_mul, abs_neg] : |-ω * y| = |ω| * |y|).le.trans
            (mul_le_mul_of_nonneg_right (hM ω hω0) (abs_nonneg y)))
        nlinarith [Real.pi_pos]⟩

/-- Coordinate formula for the horizontal slice `Q.slice y` at frequency `ω : ℝ`. -/
@[simp]
theorem DirichletSeries.ofConv_slice_apply (Q : DirichletSeries) (y ω : ℝ) :
    (Q.slice y).ofConv ω = Q.coeff ω * Complex.exp (-2 * Real.pi * (ω : ℂ) * (y : ℂ)) := by
  rfl

/-- Evaluating `Q.slice y` at the embedded real point `BohrReal.realToBohr x` recovers
`Q (x + y * I)`. -/
theorem DirichletSeries.bohrEvalAlgHom_realToBohr_slice
    (Q : DirichletSeries) (x y : ℝ) :
    bohrEvalAlgHom (BohrReal.realToBohr x) (Q.slice y) = Q ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [bohrEvalAlgHom_apply, DirichletSeries.eval_def]
  refine tsum_congr fun ω ↦ ?_
  rw [Q.ofConv_slice_apply, BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp,
    mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination -(2 * Real.pi * (ω : ℂ) * (y : ℂ)) * Complex.I_sq

/-- If `Q` has only real zeros, then for every `y ≠ 0` its horizontal slice `Q.slice y` is a unit
in the Wiener convolution algebra `AddLpOneAlgebra ℝ`. -/
theorem DirichletSeries.isUnit_slice_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) {y : ℝ} (hy : y ≠ 0) :
    IsUnit (Q.slice y) := by
  rw [isUnit_iff_forall_bohrEvalAlgHom_ne_zero]
  obtain ⟨m, hm, hbound⟩ :=
    Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal (abs_pos.mpr hy) le_rfl
  have hreal_bound :
      ∀ x : ℝ, m ≤ ‖bohrEvalAlgHom (BohrReal.realToBohr x) (Q.slice y)‖ := fun x ↦ by
    rw [Q.bohrEvalAlgHom_realToBohr_slice]
    exact hbound _ (by simp) (by simp)
  intro χ
  exact norm_pos_iff.mp (lt_of_lt_of_le hm (BohrReal.denseRange_realToBohr.induction_on χ
    (isClosed_le continuous_const (continuous_bohrEvalAlgHom (Q.slice y)).norm) hreal_bound))

/-- For every Dirichlet series `Q` with only real zeros and every `y ≠ 0`, the reciprocal
`x ↦ (Q (x + y * I))⁻¹` along the horizontal line `Im z = y` expands into an absolutely
summable Fourier–Bohr exponential series on `ℝ`. -/
theorem DirichletSeries.exists_inv_horiz_l1_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) {y : ℝ} (hy : y ≠ 0) :
    ∃ c : ℝ → ℂ, Summable (fun ω : ℝ ↦ ‖c ω‖) ∧
      ∀ x : ℝ,
        (Q ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹ =
          ∑' ω : ℝ, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) := by
  obtain ⟨u, hu⟩ := Q.isUnit_slice_of_hasOnlyRealZeros hreal hy
  refine ⟨(↑u⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ).ofConv,
    (↑u⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ).summable_norm_ofConv, fun x ↦ ?_⟩
  apply inv_eq_of_mul_eq_one_right
  have hmul :
      Q ((x : ℂ) + (y : ℂ) * Complex.I) *
        bohrEvalAlgHom (BohrReal.realToBohr x)
          (↑u⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ) = 1 := by
    rw [← Q.bohrEvalAlgHom_realToBohr_slice x y, ← hu, ← map_mul, Units.mul_inv, map_one]
  rw [bohrEvalAlgHom_apply] at hmul
  simpa only [BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp] using hmul

/-- Quantitative Neumann-series invertibility of `1 + s` in `AddLpOneAlgebra ℝ` when
`‖s‖ ≤ 1 / 2`, yielding `‖(1 + s)⁻¹‖ ≤ 2`. -/
theorem isUnit_one_add_of_norm_le_half
    {s : DiscreteConvolution.AddLpOneAlgebra ℝ} (hs : ‖s‖ ≤ 1 / 2) :
    ∃ u : (DiscreteConvolution.AddLpOneAlgebra ℝ)ˣ,
      (u : DiscreteConvolution.AddLpOneAlgebra ℝ) = 1 + s ∧
        ‖(↑u⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ)‖ ≤ 2 := by
  have hs_nonneg : 0 ≤ ‖s‖ := norm_nonneg s
  have hgeom : Summable fun n : ℕ ↦ ‖(-s) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_pow_le _ n).trans (by rw [norm_neg]; exact pow_le_pow_left₀ hs_nonneg hs n))
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
  let invS : DiscreteConvolution.AddLpOneAlgebra ℝ := ∑' n : ℕ, (-s) ^ n
  have hinv_norm : ‖invS‖ ≤ 2 := (norm_tsum_le_tsum_norm hgeom).trans
    ((hgeom.tsum_le_tsum (fun n ↦ (norm_pow_le _ n).trans
      (by rw [norm_neg]; exact pow_le_pow_left₀ hs_nonneg hs n))
      (summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1))).trans_eq tsum_geometric_two)
  have hmul : (1 + s) * invS = 1 := by
    have hsum_neg : Summable fun n : ℕ ↦ (-s) ^ n := hgeom.of_norm
    have hsplit := hsum_neg.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero] at hsplit
    have hshift : (∑' i : ℕ, (-s) ^ (i + 1)) = (-s) * invS := by
      rw [show (fun i : ℕ ↦ (-s) ^ (i + 1)) = fun i : ℕ ↦ (-s) * (-s) ^ i from
        funext (pow_succ' (-s)), hsum_neg.tsum_mul_left]
    rw [hshift, neg_mul] at hsplit
    have hinvS : invS = 1 + -(s * invS) := hsplit.symm
    calc
      (1 + s) * invS = invS + s * invS := by ring
      _ = (1 + -(s * invS)) + s * invS := by conv_lhs => arg 1; rw [hinvS]
      _ = 1 := by ring
  refine ⟨⟨1 + s, invS, hmul, by rw [mul_comm, hmul]⟩, rfl, hinv_norm⟩

/-- Two elements of `AddLpOneAlgebra ℝ` whose evaluations agree along `BohrReal.realToBohr x` for
all `x : ℝ` are equal. -/
theorem eq_of_bohrEvalAlgHom_realToBohr_eq
    {a b : DiscreteConvolution.AddLpOneAlgebra ℝ}
    (h : ∀ x : ℝ, bohrEvalAlgHom (BohrReal.realToBohr x) a =
      bohrEvalAlgHom (BohrReal.realToBohr x) b) : a = b := by
  ext ω
  have ha := bohrMeanValue_tendsto_of_l1 a.ofConv a.summable_norm_ofConv ω
  have hb := bohrMeanValue_tendsto_of_l1 b.ofConv b.summable_norm_ofConv ω
  have hfn : ∀ x : ℝ,
      (∑' τ : ℝ, a.ofConv τ * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) =
      (∑' τ : ℝ, b.ofConv τ * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) := fun x ↦ by
    have hev := h x
    simp only [bohrEvalAlgHom_apply, BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp] at hev
    rw [hev]
  simp_rw [hfn] at ha
  exact tendsto_nhds_unique ha hb

/-- For a Dirichlet series `Q` with only real zeros, each upper-half-plane horizontal line
`Im z = y > 0` carries an `AddLpOneAlgebra ℝ` expansion `cOf y` of
`x ↦ Q'(x + y * I) / Q(x + y * I)` whose rescaled coefficients
`(cOf y).ofConv ω * exp (2 * π * ω * y)` are independent of `y > 0`. -/
theorem DirichletSeries.exists_logDeriv_upperHalfPlane_l1_slice
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ cOf : {y : ℝ // 0 < y} → DiscreteConvolution.AddLpOneAlgebra ℝ,
      (∀ (y : {y : ℝ // 0 < y}) (x : ℝ),
        bohrEvalAlgHom (BohrReal.realToBohr x) (cOf y) =
          deriv (Q : ℂ → ℂ) ((x : ℂ) + (y.1 : ℂ) * Complex.I) /
            Q ((x : ℂ) + (y.1 : ℂ) * Complex.I)) ∧
      (∀ (y₁ y₂ : {y : ℝ // 0 < y}) (ω₀ : ℝ),
        (cOf y₁).ofConv ω₀ * Complex.exp (2 * Real.pi * (ω₀ : ℂ) * (y₁.1 : ℂ)) =
          (cOf y₂).ofConv ω₀ * Complex.exp (2 * Real.pi * (ω₀ : ℂ) * (y₂.1 : ℂ))) := by
  let uOf : ∀ y : {y : ℝ // 0 < y}, (DiscreteConvolution.AddLpOneAlgebra ℝ)ˣ := fun y ↦
    Classical.choose (Q.isUnit_slice_of_hasOnlyRealZeros hreal y.2.ne')
  have huOf : ∀ y : {y : ℝ // 0 < y},
      (uOf y : DiscreteConvolution.AddLpOneAlgebra ℝ) = Q.slice y.1 := fun y ↦
    Classical.choose_spec (Q.isUnit_slice_of_hasOnlyRealZeros hreal y.2.ne')
  let cOf : ∀ y : {y : ℝ // 0 < y}, DiscreteConvolution.AddLpOneAlgebra ℝ := fun y ↦
    Q.derivSeries.slice y.1 * (↑(uOf y)⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ)
  have hcOf_eval : ∀ (y : {y : ℝ // 0 < y}) (x : ℝ),
      bohrEvalAlgHom (BohrReal.realToBohr x) (cOf y) =
        deriv (Q : ℂ → ℂ) ((x : ℂ) + (y.1 : ℂ) * Complex.I) /
          Q ((x : ℂ) + (y.1 : ℂ) * Complex.I) := fun y x ↦ by
    dsimp only [cOf]
    rw [map_mul, Q.derivSeries.bohrEvalAlgHom_realToBohr_slice, ← Q.deriv_apply]
    have hinv : bohrEvalAlgHom (BohrReal.realToBohr x)
        (↑(uOf y)⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ) =
        (Q ((x : ℂ) + (y.1 : ℂ) * Complex.I))⁻¹ := by
      rw [eq_comm]
      apply inv_eq_of_mul_eq_one_right
      rw [← Q.bohrEvalAlgHom_realToBohr_slice x y.1, ← huOf y, ← map_mul, Units.mul_inv, map_one]
    rw [hinv, div_eq_mul_inv]
  let Hslice : {y : ℝ // 0 < y} → ℝ → ℂ := fun y ω ↦
    (cOf y).ofConv ω * Complex.exp (2 * Real.pi * (ω : ℂ) * (y.1 : ℂ))
  have hH_indep : ∀ (y₁ y₂ : {y : ℝ // 0 < y}) (ω₀ : ℝ), Hslice y₁ ω₀ = Hslice y₂ ω₀ := by
    suffices hle : ∀ (y₁ y₂ : {y : ℝ // 0 < y}), y₁.1 ≤ y₂.1 → ∀ ω₀ : ℝ,
        Hslice y₁ ω₀ = Hslice y₂ ω₀ by
      intro y₁ y₂ ω₀
      rcases le_total y₁.1 y₂.1 with h12 | h21
      · exact hle y₁ y₂ h12 ω₀
      · exact (hle y₂ y₁ h21 ω₀).symm
    intro y₁ y₂ hy₁₂ ω₀
    rcases eq_or_lt_of_le hy₁₂ with heq | hlt
    · have hy_eq : y₁ = y₂ := Subtype.ext heq
      subst hy_eq
      rfl
    let F : ℂ → ℂ := fun z ↦
      (deriv (Q : ℂ → ℂ) z / Q z) * Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * z)
    have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := fun z hz ↦ by
      have hQz : Q z ≠ 0 := fun h0 ↦ by linarith [hreal z h0, show 0 < z.im from hz]
      exact (((Q.differentiable.analyticAt z).deriv.differentiableAt.div
        Q.differentiable.differentiableAt hQz).mul (by fun_prop)).differentiableWithinAt
    obtain ⟨m, hm_pos, hm⟩ := Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal y₁.2 hy₁₂
    obtain ⟨C, hC0, hC⟩ := Q.norm_deriv_le_on_strip y₂.1
    let M : ℝ := (C / m) * Real.exp (2 * Real.pi * |ω₀| * y₂.1)
    have hF_bound : ∀ z : ℂ, y₁.1 ≤ z.im → z.im ≤ y₂.1 → ‖F z‖ ≤ M := fun z hz1 hz2 ↦ by
      have hzim : |z.im| ≤ y₂.1 := abs_le.mpr ⟨by linarith [y₁.2], hz2⟩
      have hre : (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * z).re = 2 * Real.pi * ω₀ * z.im := by
        simp [Complex.mul_re, Complex.mul_im]
      dsimp only [F]
      rw [norm_mul, norm_div, Complex.norm_exp, hre]
      have hexp_le :
          Real.exp (2 * Real.pi * ω₀ * z.im) ≤ Real.exp (2 * Real.pi * |ω₀| * y₂.1) := by
        refine Real.exp_le_exp.mpr ?_
        have hprod : ω₀ * z.im ≤ |ω₀| * y₂.1 := (le_abs_self _).trans
          ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hzim (abs_nonneg _)))
        nlinarith [Real.pi_pos]
      exact mul_le_mul (div_le_div₀ hC0 (hC z hzim) hm_pos
        (hm z (hz1.trans (le_abs_self z.im)) hzim)) hexp_le (Real.exp_pos _).le (by positivity)
    let sideDiff : ℝ → ℂ := fun T ↦
      ((2 * T : ℂ)⁻¹) * (Complex.I • ∫ y : ℝ in y₁.1..y₂.1, F ((-T : ℝ) + (y : ℂ) * Complex.I)) -
        ((2 * T : ℂ)⁻¹) * (Complex.I • ∫ y : ℝ in y₁.1..y₂.1, F ((T : ℂ) + (y : ℂ) * Complex.I))
    have hrect : ∀ T : ℝ, 0 < T →
        (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₁.1 : ℂ) * Complex.I)) -
        (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₂.1 : ℂ) * Complex.I)) =
        sideDiff T := fun T hT ↦ by
      let z₁ : ℂ := ((-T : ℝ) : ℂ) + (y₁.1 : ℂ) * Complex.I
      let z₂ : ℂ := (T : ℂ) + (y₂.1 : ℂ) * Complex.I
      have hsub : ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
        simp only [z₁, z₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, zero_add, Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : -T ≤ T),
          Set.uIcc_of_le hy₁₂, Set.mem_Icc] at hz
        exact lt_of_lt_of_le y₁.2 hz.2.1
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₁ z₂
        (hF_diff.mono hsub)
      simp only [z₁, z₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add] at hcauchy
      have hlin : (∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₁.1 : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₂.1 : ℂ) * Complex.I)) =
          (Complex.I • ∫ y : ℝ in y₁.1..y₂.1, F ((-T : ℝ) + (y : ℂ) * Complex.I)) -
            (Complex.I • ∫ y : ℝ in y₁.1..y₂.1, F ((T : ℂ) + (y : ℂ) * Complex.I)) := by
        linear_combination hcauchy
      dsimp only [sideDiff]
      calc
        (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₁.1 : ℂ) * Complex.I)) -
            (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₂.1 : ℂ) * Complex.I))
            = ((2 * T : ℂ)⁻¹) * ((∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₁.1 : ℂ) * Complex.I)) -
                (∫ x : ℝ in (-T)..T, F ((x : ℂ) + (y₂.1 : ℂ) * Complex.I))) := by ring
        _ = sideDiff T := by dsimp only [sideDiff]; rw [hlin]; ring
    have hhor_lim : ∀ y : {y : ℝ // 0 < y},
        Tendsto (fun T : ℝ ↦ ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          F ((x : ℂ) + (y.1 : ℂ) * Complex.I)) atTop (𝓝 (Hslice y ω₀)) := fun y ↦ by
      have hterm : ∀ x : ℝ, F ((x : ℂ) + (y.1 : ℂ) * Complex.I) =
          (∑' ω : ℝ, (cOf y).ofConv ω *
            Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * (ω₀ : ℂ) * (y.1 : ℂ)) := fun x ↦ by
        dsimp only [F]
        rw [← hcOf_eval y x, bohrEvalAlgHom_apply]
        have h1 : ∀ ω : ℝ, (cOf y).ofConv ω * (BohrReal.realToBohr x ω : ℂ) =
            (cOf y).ofConv ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
          fun ω ↦ by rw [BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp]
        simp_rw [h1]
        rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]
        congr 2
        linear_combination -(2 * Real.pi * (ω₀ : ℂ) * (y.1 : ℂ)) * Complex.I_sq
      have hpull : ∀ T : ℝ, ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          F ((x : ℂ) + (y.1 : ℂ) * Complex.I) =
            (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
              (∑' ω : ℝ, (cOf y).ofConv ω *
                Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
                Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ))) *
              Complex.exp (2 * Real.pi * (ω₀ : ℂ) * (y.1 : ℂ)) := fun T ↦ by
        simp_rw [hterm]
        rw [intervalIntegral.integral_mul_const]
        ring
      simp_rw [hpull]
      exact (bohrMeanValue_tendsto_of_l1
        (cOf y).ofConv (cOf y).summable_norm_ofConv ω₀).mul_const _
    have hrhs_lim' : Tendsto sideDiff atTop (𝓝 (Hslice y₁ ω₀ - Hslice y₂ ω₀)) :=
      ((hhor_lim y₁).sub (hhor_lim y₂)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ hrect T hT)
    have hrhs_zero : Tendsto sideDiff atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ T : ℝ in atTop, ‖sideDiff T‖ ≤ (M * (y₂.1 - y₁.1)) * T⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hside_b : ∀ x₀ : ℝ, ‖((2 * T : ℂ)⁻¹) * (Complex.I • ∫ y : ℝ in y₁.1..y₂.1,
              F ((x₀ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
                ((M * (y₂.1 - y₁.1)) / 2) * T⁻¹ := fun x₀ ↦ by
          rw [norm_mul, norm_inv, norm_smul, Complex.norm_I, one_mul, norm_two_mul_complex hT]
          have hint : ‖∫ y : ℝ in y₁.1..y₂.1, F ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
              M * |y₂.1 - y₁.1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
              rw [Set.uIoc_of_le hy₁₂] at hy
              exact hF_bound _ (by simp [hy.1.le]) (by simp [hy.2])
          rw [abs_of_pos (by linarith : 0 < y₂.1 - y₁.1)] at hint
          calc
            (2 * T)⁻¹ * ‖∫ y : ℝ in y₁.1..y₂.1, F ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖
                ≤ (2 * T)⁻¹ * (M * (y₂.1 - y₁.1)) :=
                  mul_le_mul_of_nonneg_left hint (by positivity)
            _ = ((M * (y₂.1 - y₁.1)) / 2) * T⁻¹ := by field_simp
        dsimp only [sideDiff]
        exact (norm_sub_le _ _).trans ((add_le_add (hside_b (-T)) (hside_b T)).trans_eq (by ring))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
      simpa using tendsto_inv_atTop_zero.const_mul (M * (y₂.1 - y₁.1))
    exact sub_eq_zero.mp (tendsto_nhds_unique hrhs_lim' hrhs_zero)
  exact ⟨cOf, hcOf_eval, hH_indep⟩

end Papers.arxiv_2411_07190
