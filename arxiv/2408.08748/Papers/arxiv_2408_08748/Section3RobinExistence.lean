module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3HeatDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Section 3 (Part III-B): Abel–Volterra Existence, Robin Heat Solution, Comparison & Estimates

This module establishes the parabolic existence, Phragmén–Lindelöf comparison principles,
representation formulas, Hopf–Cole gradient estimate, conditional semiconcavity, and initial trace
for the general Robin initial-boundary value problem (`main.tex`, Section 3, lines 734–838).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### A. Shared heat-kernel derivatives and Gaussian convolution regularity -/

private lemma kernelPower_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (m d : ℕ) (x : ℝ) {r : ℝ}
    (hr : 0 < r) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹ ^ m * p.1 ^ d * halfLineHeatKernel ε p.1 p.2)
      (((if d = 0 then (0 : ℝ) else
            (d : ℝ) * (r⁻¹ ^ m * x ^ (d - 1) * halfLineHeatKernel ε x r)) -
          (1 / (2 * ε)) * (r⁻¹ ^ (m + 1) * x ^ (d + 1) * halfLineHeatKernel ε x r)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((m : ℝ) + 1 / 2) * (r⁻¹ ^ (m + 1) * x ^ d * halfLineHeatKernel ε x r) +
          (1 / (4 * ε)) * (r⁻¹ ^ (m + 2) * x ^ (d + 2) * halfLineHeatKernel ε x r)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, r) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) :=
    hasFDerivAt_snd
  have hr_inv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹)
      (-(r⁻¹ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) :=
    ((hasDerivAt_inv hr.ne').comp_hasFDerivAt (x, r) hsnd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [inv_pow])
  have hrm : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹ ^ m)
      ((-(m : ℝ) * r⁻¹ ^ (m + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) := by
    refine ((hasDerivAt_pow m r⁻¹).comp_hasFDerivAt (x, r) hr_inv).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
    rcases m with _ | m'
    · simp
    · rw [Nat.add_sub_cancel, pow_succ r⁻¹ (m' + 1), pow_succ r⁻¹ m']; ring
  have hxd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ d)
      ((if d = 0 then (0 : ℝ) else (d : ℝ) * x ^ (d - 1)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (x, r) := by
    refine ((hasDerivAt_pow d x).comp_hasFDerivAt (x, r) hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_fst', Pi.smul_apply, smul_eq_mul]
    rcases d with _ | d' <;> simp
  have hrad_pos : 0 < 4 * Real.pi * ε * r := by positivity
  have hsqrt_inv : HasFDerivAt (fun p : ℝ × ℝ ↦ (Real.sqrt (4 * Real.pi * ε * p.2))⁻¹)
      ((-1 / 2 * r⁻¹ * (Real.sqrt (4 * Real.pi * ε * r))⁻¹) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) := by
    have hsq := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt (x, r) (hsnd.const_mul _)
    have hinv := (hasDerivAt_inv (Real.sqrt_pos.mpr hrad_pos).ne').comp_hasFDerivAt (x, r) hsq
    refine hinv.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
    have hsne : Real.sqrt (4 * Real.pi * ε * r) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp [hsne, hr.ne', hε.ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt hrad_pos.le]
  have hexp_arg : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2 / (4 * ε * p.2))
      ((-x / (2 * ε * r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x ^ 2 / (4 * ε * r ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) := by
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2)
        ((-2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, r) :=
      (((hasDerivAt_pow 2 x).comp_hasFDerivAt (x, r) hfst).neg).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    have hden_inv : HasFDerivAt (fun p : ℝ × ℝ ↦ (4 * ε * p.2)⁻¹)
        ((-(4 * ε) / (4 * ε * r) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) :=
      ((hasDerivAt_inv (by positivity : 4 * ε * r ≠ 0)).comp_hasFDerivAt (x, r)
        (hsnd.const_mul (4 * ε))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; field_simp [hε.ne', hr.ne'])
    refine (by simpa only [div_eq_mul_inv] using hnum.fun_mul hden_inv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2 / (4 * ε * p.2)) _ (x, r)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
    field_simp [hε.ne', hr.ne']; ring
  have hker : HasFDerivAt (fun p : ℝ × ℝ ↦ halfLineHeatKernel ε p.1 p.2)
      (((-x / (2 * ε * r)) * halfLineHeatKernel ε x r) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-1 / 2 * r⁻¹ + x ^ 2 / (4 * ε * r ^ 2)) * halfLineHeatKernel ε x r) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x, r) := by
    rw [show (fun p : ℝ × ℝ ↦ halfLineHeatKernel ε p.1 p.2) = fun p ↦
        (Real.sqrt (4 * Real.pi * ε * p.2))⁻¹ * Real.exp (-p.1 ^ 2 / (4 * ε * p.2))
      from funext fun p ↦ halfLineHeatKernel_def ε p.1 p.2]
    refine (hsqrt_inv.fun_mul ((Real.hasDerivAt_exp _).comp_hasFDerivAt
      (x, r) hexp_arg)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
    rw [halfLineHeatKernel_def]
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Function.comp_def]; ring
  refine ((hrm.fun_mul hxd).fun_mul hker).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
  simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
  rw [pow_succ r⁻¹ m, show r⁻¹ ^ (m + 2) = r⁻¹ ^ m * r⁻¹ ^ 2 by ring,
    pow_succ x d, show x ^ (d + 2) = x ^ d * x ^ 2 by ring]
  simp only [inv_eq_one_div]
  rcases d with _ | d'
  · simp only [↓reduceIte, pow_zero, one_mul, mul_one, zero_mul]
    field_simp [hε.ne', hr.ne']; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    rw [pow_succ x d']
    field_simp [hε.ne', hr.ne']; ring

theorem initialHeatExtension_ratio_le {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (y z : ℝ) :
    initialHeatExtension k j u₀ ε y ≤
      Real.exp (((M₀ + |k|) / (2 * ε)) * |y - z|) * initialHeatExtension k j u₀ ε z := by
  have hpot := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (abs_nonneg z) (abs_nonneg y)
  have h1 : abs (initialPotential k j u₀ |y| - initialPotential k j u₀ |z|) ≤
      (M₀ + |k|) * |y - z| := hpot.trans (mul_le_mul_of_nonneg_left
    (abs_abs_sub_abs_le_abs_sub y z) (add_nonneg hu₀.1 (abs_nonneg k)))
  have hdiff : -initialPotential k j u₀ |y| / (2 * ε) ≤
      ((M₀ + |k|) / (2 * ε)) * |y - z| + (-initialPotential k j u₀ |z| / (2 * ε)) := by
    have h2 := (abs_le.mp h1).1
    have h2ε : 0 < 2 * ε := by positivity
    rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right h2ε]; linarith
  simpa only [initialHeatExtension_def, Real.exp_add] using Real.exp_le_exp.mpr hdiff

theorem initialHeatExtension_le_exp {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    initialHeatExtension k j u₀ ε y ≤ Real.exp (((M₀ + |k|) / (2 * ε)) * |y|) := by
  simpa only [sub_zero, initialHeatExtension_zero, mul_one] using
    initialHeatExtension_ratio_le (k := k) (j := j) hu₀ hε y 0

theorem continuous_initialHeatExtension {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (ε : ℝ) :
    Continuous (initialHeatExtension k j u₀ ε) := by
  rw [show initialHeatExtension k j u₀ ε = fun y ↦ Real.exp (-initialPotential k j u₀ |y| / (2 * ε))
    from funext (initialHeatExtension_def k j u₀ ε)]
  exact continuousOn_univ.mp (Real.continuous_exp.comp_continuousOn
    (((continuousOn_initialPotential hu₀).comp continuous_abs.continuousOn
      fun y _ ↦ abs_nonneg y).neg.div_const (2 * ε)))

private lemma integrable_exp_neg_mul_sq_add_abs {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (-b * z ^ 2 + c * |z|)) volume := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul (Real.exp (c ^ 2 / (2 * b))))
    ((Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_abs))).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (b / 2) * (|z| - c / b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h_id : (b / 2) * (|z| - c / b) ^ 2 = b / 2 * |z| ^ 2 - c * |z| + c ^ 2 / (2 * b) := by
    field_simp [hb.ne']; ring
  rw [sq_abs z] at h_id; linarith

theorem initialNeumannHeatSol_eq_gaussian_integral {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (_hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    initialNeumannHeatSol k j u₀ ε x t =
      ∫ z : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
        initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [initialNeumannHeatSol_of_nonpos le_rfl]
    simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero]
    rw [show (fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
        initialHeatExtension k j u₀ ε x) =
        fun z ↦ ((Real.sqrt Real.pi)⁻¹ * initialHeatExtension k j u₀ ε x) *
          Real.exp (-(1 : ℝ) * z ^ 2) from funext fun _ ↦ by rw [neg_mul, one_mul]; ring,
      integral_const_mul, integral_gaussian (1 : ℝ), div_one]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  · rw [initialNeumannHeatSol_of_pos ht_pos]
    set σ := Real.sqrt (4 * ε * t)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have hshift : (∫ y : ℝ, halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y) =
        ∫ u : ℝ, halfLineHeatKernel ε (-u) t * initialHeatExtension k j u₀ ε (x + u) := by
      rw [← integral_add_left_eq_self
        (fun y ↦ halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y) x]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only; rw [show x - (x + u) =
        -u by ring]
    rw [hshift]
    have hscale := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ halfLineHeatKernel ε (-u) t * initialHeatExtension k j u₀ ε (x + u)) σ
    rw [abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul] at hscale
    rw [show ∫ u : ℝ, halfLineHeatKernel ε (-u) t * initialHeatExtension k j u₀ ε (x + u) =
        ∫ z : ℝ, σ * (halfLineHeatKernel ε (-(σ * z)) t *
          initialHeatExtension k j u₀ ε (x + σ * z)) by
      symm; rw [integral_const_mul, hscale]; field_simp [hσ_pos.ne']]
    congr 1; ext z; rw [halfLineHeatKernel_neg_x, halfLineHeatKernel_def]
    have hsqrt_eq : Real.sqrt (4 * Real.pi * ε * t) = Real.sqrt Real.pi * σ := by
      dsimp only [σ]; rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
    have hexp_eq : -((σ * z) ^ 2) / (4 * ε * t) = -z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hε.ne', ht_pos.ne']
    rw [hsqrt_eq, hexp_eq, mul_inv_rev]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi, hσ_pos.ne']

theorem continuousOn_initialNeumannHeatSol {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (initialNeumannHeatSol k j u₀ ε)) (univ ×ˢ Ici 0) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  let R := |x₀| + 1; let L := (M₀ + |k|) / (2 * ε); let σ_max := Real.sqrt (4 * ε * (t₀ + 1))
  have hL : 0 ≤ L := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  let bound : ℝ → ℝ := fun z ↦
    (Real.sqrt Real.pi)⁻¹ * Real.exp (L * R) * Real.exp (-1 * z ^ 2 + (L * σ_max) * |z|)
  let F : ℝ × ℝ → ℝ → ℝ := fun p z ↦
    (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
      initialHeatExtension k j u₀ ε (p.1 + Real.sqrt (4 * ε * p.2) * z)
  let S := Ioo (x₀ - 1) (x₀ + 1) ×ˢ Ico 0 (t₀ + 1)
  have hmem : (x₀, t₀) ∈ Ioo (x₀ - 1) (x₀ + 1) ×ˢ Iio (t₀ + 1) :=
    ⟨⟨sub_lt_self x₀ zero_lt_one, lt_add_of_pos_right x₀ zero_lt_one⟩,
      lt_add_of_pos_right t₀ zero_lt_one⟩
  have hS_nhds : S ∈ 𝓝[univ ×ˢ Ici (0 : ℝ)] (x₀, t₀) :=
    mem_nhdsWithin.mpr ⟨Ioo (x₀ - 1) (x₀ + 1) ×ˢ Iio (t₀ + 1), isOpen_Ioo.prod isOpen_Iio,
      hmem, fun ⟨_, _⟩ ⟨⟨hx, ht1⟩, ⟨_, ht0⟩⟩ ↦ ⟨hx, ⟨ht0, ht1⟩⟩⟩
  have h_le : ∀ p ∈ S, ∀ z : ℝ, ‖F p z‖ ≤ bound z := by
    intro ⟨x, t⟩ ⟨⟨hx1, hx2⟩, ⟨_, htT⟩⟩ z
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (initialHeatExtension_pos _ _ _ _ _).le)]
    have hx_abs : |x| ≤ R := abs_le.mpr ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    have hσ_le : Real.sqrt (4 * ε * t) ≤ σ_max :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htT.le (by positivity))
    have harg : |x + Real.sqrt (4 * ε * t) * z| ≤ R + σ_max * |z| :=
      (abs_add_le _ _).trans (add_le_add hx_abs (by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr))
    have hφ := (initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hL))
    calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
          initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z)
        ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * Real.exp (L * (R + σ_max * |z|)) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (L * R) *
            Real.exp (-1 * z ^ 2 + L * σ_max * |z|) := by
          rw [mul_add, Real.exp_add, Real.exp_add]; ring_nf
  have hcont_sub : Continuous (fun p : S ↦ ∫ z : ℝ, F p.1 z) :=
    continuous_of_dominated (fun p ↦ ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.pow 2).neg)).mul ((continuous_initialHeatExtension hu₀ ε).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun z ↦ h_le p.1 p.2 z)
      ((integrable_exp_neg_mul_sq_add_abs one_pos (L * σ_max)).const_mul _)
      (ae_of_all _ fun z ↦ (continuous_const.mul ((continuous_initialHeatExtension hu₀ ε).comp
        (continuous_fst.add (((continuous_const.mul continuous_snd).sqrt).mul
          continuous_const)))).comp continuous_subtype_val)
  have heq : ∀ p ∈ S, Function.uncurry (initialNeumannHeatSol k j u₀ ε) p = ∫ z : ℝ, F p z :=
    fun ⟨x, t⟩ ⟨_, ⟨ht0, _⟩⟩ ↦ initialNeumannHeatSol_eq_gaussian_integral hu₀ hε x ht0
  have hx₀t₀ : (x₀, t₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨ht₀, by linarith⟩⟩
  exact ((continuousWithinAt_iff_continuousAt_domRestrict
    (fun p : ℝ × ℝ ↦ ∫ z : ℝ, F p z) hx₀t₀).mpr hcont_sub.continuousAt).congr
    heq (heq (x₀, t₀) hx₀t₀) |>.mono_of_mem_nhdsWithin hS_nhds

theorem initialNeumannHeatSol_exp_growth {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε T : ℝ} (hε : 0 < ε) (_hT : 0 < T) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ x ≥ 0, ∀ t ∈ Icc 0 T,
      |initialNeumannHeatSol k j u₀ ε x t| ≤ C * Real.exp (A * x) := by
  let L := (M₀ + |k|) / (2 * ε); let σ_max := Real.sqrt (4 * ε * T)
  have hL : 0 ≤ L := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  let bound0 : ℝ → ℝ := fun z ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * z ^ 2 + (L * σ_max) * |z|)
  have hbound0_int : Integrable bound0 volume :=
    (integrable_exp_neg_mul_sq_add_abs one_pos (L * σ_max)).const_mul _
  have hI₀_nn : 0 ≤ ∫ z : ℝ, bound0 z := integral_nonneg fun z ↦ by positivity
  refine ⟨(∫ z : ℝ, bound0 z) + 1, L + 1, by positivity, by positivity, fun x hx t ⟨ht0, htT⟩ ↦ ?_⟩
  rw [initialNeumannHeatSol_eq_gaussian_integral hu₀ hε x ht0,
    abs_of_nonneg (integral_nonneg fun z ↦ mul_nonneg (by positivity)
      (initialHeatExtension_pos k j u₀ ε _).le)]
  have h_le : ∀ z : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
      initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z) ≤
      Real.exp (L * x) * bound0 z := by
    intro z
    have hσ_le : Real.sqrt (4 * ε * t) ≤ σ_max :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htT (by positivity))
    have harg : |x + Real.sqrt (4 * ε * t) * z| ≤ x + σ_max * |z| :=
      (abs_add_le _ _).trans (by
        rw [abs_of_nonneg hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr)
    have hφ := (initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hL))
    calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
          initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z)
        ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * Real.exp (L * (x + σ_max * |z|)) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = Real.exp (L * x) * bound0 z := by
          dsimp only [bound0]; rw [mul_add, Real.exp_add, Real.exp_add]; ring_nf
  have hint_f : Integrable (fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
      initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z)) volume :=
    Integrable.mono' (hbound0_int.const_mul (Real.exp (L * x)))
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
        ((continuous_initialHeatExtension hu₀ ε).comp
          (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg
          (mul_nonneg (by positivity) (initialHeatExtension_pos _ _ _ _ _).le)]
        exact h_le z)
  have hmono := integral_mono hint_f (hbound0_int.const_mul (Real.exp (L * x))) h_le
  rw [integral_const_mul] at hmono
  have hexp_le : Real.exp (L * x) ≤ Real.exp ((L + 1) * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith [Real.exp_pos ((L + 1) * x)]

/-- Moment integrand `t⁻¹^m * (x - y)^d * G_ε(x - y, t) * ψ(y)` for Gaussian convolution. -/
def gaussConvIntegrand (ψ : ℝ → ℝ) (ε : ℝ) (m d : ℕ) (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  p.2⁻¹ ^ m * (p.1 - y) ^ d * halfLineHeatKernel ε (p.1 - y) p.2 * ψ y

theorem gaussConvIntegrand_def (ψ : ℝ → ℝ) (ε : ℝ) (m d : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    gaussConvIntegrand ψ ε m d p y =
      p.2⁻¹ ^ m * (p.1 - y) ^ d * halfLineHeatKernel ε (p.1 - y) p.2 * ψ y := by
  unfold gaussConvIntegrand; rfl

/-- Gaussian convolution moment `∫ t⁻¹^m * (x - y)^d * G_ε(x - y, t) * ψ(y) dy`. -/
def gaussConvMoment (ψ : ℝ → ℝ) (ε : ℝ) (m d : ℕ) (x t : ℝ) : ℝ :=
  ∫ y : ℝ, gaussConvIntegrand ψ ε m d (x, t) y

theorem gaussConvMoment_def (ψ : ℝ → ℝ) (ε : ℝ) (m d : ℕ) (x t : ℝ) :
    gaussConvMoment ψ ε m d x t = ∫ y : ℝ, gaussConvIntegrand ψ ε m d (x, t) y := by
  unfold gaussConvMoment; rfl

private lemma gaussConvIntegrand_bound {ψ : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hψ : ∀ y : ℝ, |ψ y| ≤ Real.exp (L * |y|)) {ε a b t₁ t₂ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁)
    (ht₂ : t₁ < t₂) (m d : ℕ) :
    ∃ C > 0, ∀ p ∈ Ioo a b ×ˢ Ioo t₁ t₂, ∀ y : ℝ,
      ‖gaussConvIntegrand ψ ε m d p y‖ ≤
        C * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2 + (L + 1) * |y|) := by
  let R := max |a| |b|
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  let C := t₁⁻¹ ^ m * (d.factorial : ℝ) * Real.exp R *
    (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ * Real.exp (R ^ 2 / (4 * ε * t₂))
  refine ⟨C, by positivity, fun ⟨x, t⟩ ⟨⟨hax, hxb⟩, ⟨ht₁t, htt₂⟩⟩ y ↦ ?_⟩
  have hxR : |x| ≤ R := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have ht_pos : 0 < t := lt_trans ht₁ ht₁t
  have ht₂_pos : 0 < t₂ := lt_trans ht₁ ht₂
  have hm_le : t⁻¹ ^ m ≤ t₁⁻¹ ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) ((inv_le_inv₀ ht_pos ht₁).mpr ht₁t.le) m
  have hxy_le : |x - y| ^ d ≤ (d.factorial : ℝ) * Real.exp R * Real.exp |y| := by
    have h4 : (R + |y|) ^ d ≤ (d.factorial : ℝ) * Real.exp (R + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
        (Real.pow_div_factorial_le_exp (x := R + |y|) (add_nonneg hR (abs_nonneg y)) d)).trans_eq
        (mul_comm _ _)
    rw [Real.exp_add] at h4
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x y).trans (add_le_add hxR le_rfl)) d).trans
      (h4.trans_eq (by ring))
  have hker_le : halfLineHeatKernel ε (x - y) t ≤
      (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ * Real.exp (R ^ 2 / (4 * ε * t₂)) *
        Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) := by
    rw [halfLineHeatKernel_def]
    have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * t))⁻¹ ≤ (Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (by positivity))).mpr
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht₁t.le (by positivity)))
    have hsq_in : y ^ 2 / 2 - R ^ 2 ≤ (x - y) ^ 2 := by
      have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
      nlinarith [sq_nonneg (2 * x - y)]
    have hexp_arg : -(x - y) ^ 2 / (4 * ε * t) ≤
        R ^ 2 / (4 * ε * t₂) + -(8 * ε * t₂)⁻¹ * y ^ 2 := by
      have h1 : -(x - y) ^ 2 / (4 * ε * t) ≤ -(x - y) ^ 2 / (4 * ε * t₂) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left htt₂.le (by positivity))
      have h2 : -(x - y) ^ 2 / (4 * ε * t₂) ≤ -(y ^ 2 / 2 - R ^ 2) / (4 * ε * t₂) :=
        div_le_div_of_nonneg_right (neg_le_neg hsq_in) (by positivity)
      exact h1.trans (h2.trans_eq (by field_simp [hε.ne', ht₂_pos.ne']; ring))
    have hexp_le : Real.exp (-(x - y) ^ 2 / (4 * ε * t)) ≤
        Real.exp (R ^ 2 / (4 * ε * t₂)) * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_add _ _)
    exact (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  dsimp only [gaussConvIntegrand]
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) m),
    norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (halfLineHeatKernel_nonneg hε.le ht_pos.le _), Real.norm_eq_abs]
  have h1 : t⁻¹ ^ m * |x - y| ^ d ≤ t₁⁻¹ ^ m * ((d.factorial : ℝ) * Real.exp R * Real.exp |y|) :=
    mul_le_mul hm_le hxy_le (pow_nonneg (abs_nonneg _) d) (by positivity)
  have h2 : t⁻¹ ^ m * |x - y| ^ d * halfLineHeatKernel ε (x - y) t ≤
      t₁⁻¹ ^ m * ((d.factorial : ℝ) * Real.exp R * Real.exp |y|) *
        ((Real.sqrt (4 * Real.pi * ε * t₁))⁻¹ * Real.exp (R ^ 2 / (4 * ε * t₂)) *
          Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2)) :=
    mul_le_mul h1 hker_le (halfLineHeatKernel_nonneg hε.le ht_pos.le _) (by positivity)
  have hexp_comb : Real.exp |y| * Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2) * Real.exp (L * |y|) =
      Real.exp (-(8 * ε * t₂)⁻¹ * y ^ 2 + (L + 1) * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact (mul_le_mul h2 (hψ y) (abs_nonneg _) (by positivity)).trans_eq
    (by dsimp only [C]; rw [← hexp_comb]; ring)

private lemma gaussConvIntegrand_integrable {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ : ∀ y : ℝ, |ψ y| ≤ Real.exp (L * |y|))
    {ε : ℝ} (hε : 0 < ε) (m d : ℕ) {x t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ gaussConvIntegrand ψ ε m d (x, t) y) volume := by
  obtain ⟨C, _, hC⟩ := gaussConvIntegrand_bound (a := x - 1) (b := x + 1)
    (t₁ := t / 2) (t₂ := t + 1) hL hψ hε (by positivity) (by linarith) m d
  have hdom : Integrable (fun y : ℝ ↦
      C * Real.exp (-(8 * ε * (t + 1))⁻¹ * y ^ 2 + (L + 1) * |y|)) volume :=
    (integrable_exp_neg_mul_sq_add_abs (by positivity : 0 < (8 * ε * (t + 1))⁻¹) _).const_mul C
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun y ↦
    hC (x, t) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ y)
  have hcont_ker : Continuous (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t) := by
    simp only [halfLineHeatKernel_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).pow 2).neg.div_const (4 * ε * t)))
  exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow d)).mul
    hcont_ker).aestronglyMeasurable.mul hψ_meas)

theorem gaussConvMoment_hasFDerivAt {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ : ∀ y : ℝ, |ψ y| ≤ Real.exp (L * |y|))
    {ε : ℝ} (hε : 0 < ε) (m d : ℕ) {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasFDerivAt (Function.uncurry (gaussConvMoment ψ ε m d))
      (((if d = 0 then (0 : ℝ) else (d : ℝ) * gaussConvMoment ψ ε m (d - 1) x₀ t₀) -
          (1 / (2 * ε)) * gaussConvMoment ψ ε (m + 1) (d + 1) x₀ t₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((m : ℝ) + 1 / 2) * gaussConvMoment ψ ε (m + 1) d x₀ t₀ +
          (1 / (4 * ε)) * gaussConvMoment ψ ε (m + 2) (d + 2) x₀ t₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, t₀) := by
  let U : Set (ℝ × ℝ) := Ioo (x₀ - 1) (x₀ + 1) ×ˢ Ioo (t₀ / 2) (t₀ + 1)
  have hU_mem : U ∈ 𝓝 (x₀, t₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let Fx : ℝ × ℝ → ℝ → ℝ := fun p y ↦
    (if d = 0 then (0 : ℝ) else (d : ℝ) * gaussConvIntegrand ψ ε m (d - 1) p y) -
      (1 / (2 * ε)) * gaussConvIntegrand ψ ε (m + 1) (d + 1) p y
  let Ft : ℝ × ℝ → ℝ → ℝ := fun p y ↦
    -((m : ℝ) + 1 / 2) * gaussConvIntegrand ψ ε (m + 1) d p y +
      (1 / (4 * ε)) * gaussConvIntegrand ψ ε (m + 2) (d + 2) p y
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p y ↦
    Fx p y • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p y • ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨C1, _, hC1⟩ := gaussConvIntegrand_bound (a := x₀ - 1) (b := x₀ + 1)
    (t₁ := t₀ / 2) (t₂ := t₀ + 1) hL hψ hε (by positivity) (by linarith) m (d - 1)
  obtain ⟨C2, _, hC2⟩ := gaussConvIntegrand_bound (a := x₀ - 1) (b := x₀ + 1)
    (t₁ := t₀ / 2) (t₂ := t₀ + 1) hL hψ hε (by positivity) (by linarith) (m + 1) (d + 1)
  obtain ⟨C3, _, hC3⟩ := gaussConvIntegrand_bound (a := x₀ - 1) (b := x₀ + 1)
    (t₁ := t₀ / 2) (t₂ := t₀ + 1) hL hψ hε (by positivity) (by linarith) (m + 1) d
  obtain ⟨C4, _, hC4⟩ := gaussConvIntegrand_bound (a := x₀ - 1) (b := x₀ + 1)
    (t₁ := t₀ / 2) (t₂ := t₀ + 1) hL hψ hε (by positivity) (by linarith) (m + 2) (d + 2)
  let C_tot := (d : ℝ) * C1 + (1 / (2 * ε)) * C2 + ((m : ℝ) + 1 / 2) * C3 + (1 / (4 * ε)) * C4
  let bound : ℝ → ℝ := fun y ↦ C_tot * Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|)
  have hFx_int : Integrable (Fx (x₀, t₀)) volume := by
    have h1 : Integrable (fun y ↦ if d = 0 then (0 : ℝ) else
        (d : ℝ) * gaussConvIntegrand ψ ε m (d - 1) (x₀, t₀) y) volume := by
      split_ifs
      · exact integrable_zero _ _ _
      · exact (gaussConvIntegrand_integrable hL hψ_meas hψ hε m (d - 1) ht₀).const_mul _
    exact h1.sub ((gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 1) (d + 1) ht₀).const_mul _)
  have hFt_int : Integrable (Ft (x₀, t₀)) volume :=
    ((gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 1) d ht₀).const_mul _).add
      ((gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 2) (d + 2) ht₀).const_mul _)
  have hF'_int : Integrable (F' (x₀, t₀)) volume :=
    (hFx_int.smul_const _).add (hFt_int.smul_const _)
  have h_le : ∀ᵐ y ∂volume, ∀ p ∈ U, ‖F' p y‖ ≤ bound y := by
    refine ae_of_all _ fun y p hp ↦ ?_
    have hn1 : ‖Fx p y‖ ≤ ((d : ℝ) * C1 + (1 / (2 * ε)) * C2) *
        Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖if d = 0 then (0 : ℝ) else (d : ℝ) * gaussConvIntegrand ψ ε m (d - 1) p y‖ ≤
          (d : ℝ) * C1 * Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
        split_ifs
        · simp only [norm_zero]; positivity
        · rw [norm_mul, Real.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hC1 p hp y) (Nat.cast_nonneg d)
      have hb : ‖(1 / (2 * ε)) * gaussConvIntegrand ψ ε (m + 1) (d + 1) p y‖ ≤
          (1 / (2 * ε)) * C2 * Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC2 p hp y) (by positivity)
      linarith [add_le_add ha hb]
    have hn2 : ‖Ft p y‖ ≤ (((m : ℝ) + 1 / 2) * C3 + (1 / (4 * ε)) * C4) *
        Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
      refine (norm_add_le _ _).trans ?_
      have ha : ‖-((m : ℝ) + 1 / 2) * gaussConvIntegrand ψ ε (m + 1) d p y‖ ≤
          ((m : ℝ) + 1 / 2) * C3 * Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
        rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC3 p hp y) (by positivity)
      have hb : ‖(1 / (4 * ε)) * gaussConvIntegrand ψ ε (m + 2) (d + 2) p y‖ ≤
          (1 / (4 * ε)) * C4 * Real.exp (-(8 * ε * (t₀ + 1))⁻¹ * y ^ 2 + (L + 1) * |y|) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC4 p hp y) (by positivity)
      linarith [add_le_add ha hb]
    calc ‖F' p y‖
        ≤ ‖Fx p y‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖Ft p y‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le (norm_smul _ _).le)
      _ ≤ ‖Fx p y‖ * 1 + ‖Ft p y‖ * 1 := by
          have hfst1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simp [Prod.norm_def]
          have hsnd1 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simp [Prod.norm_def]
          exact add_le_add (mul_le_mul_of_nonneg_left hfst1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsnd1 (norm_nonneg _))
      _ ≤ bound y := by dsimp only [bound, C_tot]; linarith
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hU_mem
    (by filter_upwards [hU_mem] with p hp; exact
      (gaussConvIntegrand_integrable hL hψ_meas hψ hε m d
        (lt_trans (by positivity) hp.2.1)).aestronglyMeasurable)
    (gaussConvIntegrand_integrable hL hψ_meas hψ hε m d ht₀) hF'_int.aestronglyMeasurable
    h_le ((integrable_exp_neg_mul_sq_add_abs (by positivity : 0 < (8 * ε * (t₀ +
      1))⁻¹) _).const_mul _)
    (ae_of_all _ fun y ⟨x, t⟩ ⟨_, ⟨ht1, _⟩⟩ ↦ by
      have hmap : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 - y, p.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, t) :=
        ((hasFDerivAt_fst.sub_const y).prodMk hasFDerivAt_snd).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
      refine (((kernelPower_hasFDerivAt hε m d (x - y) (lt_trans (by positivity) ht1)).comp
        (x, t) hmap).mul_const (ψ y)).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
      dsimp only [F', Fx, Ft, gaussConvIntegrand]
      simp only [ContinuousLinearMap.comp_id, add_apply, FunLike.coe_smul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring)
  have heval : ∫ y : ℝ, F' (x₀, t₀) y =
      ((if d = 0 then (0 : ℝ) else (d : ℝ) * gaussConvMoment ψ ε m (d - 1) x₀ t₀) -
          (1 / (2 * ε)) * gaussConvMoment ψ ε (m + 1) (d + 1) x₀ t₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((m : ℝ) + 1 / 2) * gaussConvMoment ψ ε (m + 1) d x₀ t₀ +
          (1 / (4 * ε)) * gaussConvMoment ψ ε (m + 2) (d + 2) x₀ t₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    dsimp only [F']
    rw [integral_add (hFx_int.smul_const _) (hFt_int.smul_const _),
      integral_smul_const, integral_smul_const]
    congr 2
    · dsimp only [Fx, gaussConvMoment]; rw [integral_sub]
      · congr 1
        · split_ifs; exacts [integral_zero _ _, integral_const_mul _ _]
        · rw [integral_const_mul]
      · split_ifs; exacts [integrable_zero _ _ _,
          (gaussConvIntegrand_integrable hL hψ_meas hψ hε m (d - 1) ht₀).const_mul _]
      · exact (gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 1) (d + 1) ht₀).const_mul _
    · dsimp only [Ft, gaussConvMoment]
      rw [integral_add ((gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 1) d ht₀).const_mul _)
          ((gaussConvIntegrand_integrable hL hψ_meas hψ hε (m + 2) (d + 2) ht₀).const_mul _),
        integral_const_mul, integral_const_mul]
  rw [show Function.uncurry (gaussConvMoment ψ ε m d) = fun p : ℝ × ℝ ↦
      ∫ y : ℝ, gaussConvIntegrand ψ ε m d p y from funext fun ⟨_, _⟩ ↦ rfl, ← heval]
  exact hderiv

theorem gaussConvMoment_contDiffOn {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ : ∀ y : ℝ, |ψ y| ≤ Real.exp (L * |y|))
    {ε : ℝ} (hε : 0 < ε) (n m d : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (gaussConvMoment ψ ε m d)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  induction n generalizing m d with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp ↦ (HasFDerivAt.continuousAt
      (gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε m d hp.2)).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
    refine ⟨fun p hp ↦ (HasFDerivAt.differentiableAt
      (gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε m d hp.2)).differentiableWithinAt, by simp, ?_⟩
    have heq : EqOn
        (fderivWithin ℝ (Function.uncurry (gaussConvMoment ψ ε m d)) (univ ×ˢ Ioi (0 : ℝ)))
        (fun p : ℝ × ℝ ↦
          ((if d = 0 then (0 : ℝ) else
              (d : ℝ) * Function.uncurry (gaussConvMoment ψ ε m (d - 1)) p) -
            (1 / (2 * ε)) * Function.uncurry (gaussConvMoment ψ ε (m + 1) (d + 1)) p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-((m : ℝ) + 1 / 2) * Function.uncurry (gaussConvMoment ψ ε (m + 1) d) p +
            (1 / (4 * ε)) * Function.uncurry (gaussConvMoment ψ ε (m + 2) (d + 2)) p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (univ ×ˢ Ioi (0 : ℝ)) := by
      intro ⟨x, t⟩ hp; rw [fderivWithin_of_isOpen hopen hp]
      exact HasFDerivAt.fderiv (gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε m d hp.2)
    refine ContDiffOn.congr ?_ heq
    have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ if d = 0 then (0 : ℝ) else
        (d : ℝ) * Function.uncurry (gaussConvMoment ψ ε m (d - 1)) p) (univ ×ˢ Ioi (0 : ℝ)) := by
      split_ifs
      · exact contDiffOn_const
      · exact contDiffOn_const.mul (ih m (d - 1))
    exact ((h1.sub (contDiffOn_const.mul (ih (m + 1) (d + 1)))).smul contDiffOn_const).add
      (((contDiffOn_const.mul (ih (m + 1) d)).add
        (contDiffOn_const.mul (ih (m + 2) (d + 2)))).smul contDiffOn_const)

theorem gaussConvMoment_zero_zero_smooth_and_heat {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ : ∀ y : ℝ, |ψ y| ≤ Real.exp (L * |y|))
    {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 4 (Function.uncurry (gaussConvMoment ψ ε 0 0)) (univ ×ˢ Ioi (0 : ℝ)) ∧
    ∀ x : ℝ, ∀ t > 0,
      HasDerivAt (fun s ↦ gaussConvMoment ψ ε 0 0 x s)
        (-(1 / 2) * gaussConvMoment ψ ε 1 0 x t +
          (1 / (4 * ε)) * gaussConvMoment ψ ε 2 2 x t) t ∧
      HasDerivAt (fun z ↦ gaussConvMoment ψ ε 0 0 z t)
        (-(1 / (2 * ε)) * gaussConvMoment ψ ε 1 1 x t) x ∧
      HasDerivAt (fun z ↦ deriv (fun r ↦ gaussConvMoment ψ ε 0 0 r t) z)
        (-(1 / (2 * ε)) * gaussConvMoment ψ ε 1 0 x t +
          (1 / (4 * ε ^ 2)) * gaussConvMoment ψ ε 2 2 x t) x ∧
      deriv (fun s ↦ gaussConvMoment ψ ε 0 0 x s) t =
        ε * deriv (fun z ↦ deriv (fun r ↦ gaussConvMoment ψ ε 0 0 r t) z) x := by
  refine ⟨gaussConvMoment_contDiffOn hL hψ_meas hψ hε 4 0 0, fun x t ht ↦ ?_⟩
  have hd0 := gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε 0 0 ht (x₀ := x)
  have hdt : HasDerivAt (fun s ↦ gaussConvMoment ψ ε 0 0 x s)
      (-(1 / 2) * gaussConvMoment ψ ε 1 0 x t +
        (1 / (4 * ε)) * gaussConvMoment ψ ε 2 2 x t) t := by
    exact (hd0.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).congr_deriv
      (by simp)
  have hdx_all : ∀ z : ℝ, HasDerivAt (fun r ↦ gaussConvMoment ψ ε 0 0 r t)
      (-(1 / (2 * ε)) * gaussConvMoment ψ ε 1 1 z t) z := by
    intro z
    have hc := (gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε 0 0 ht (x₀ := z)).comp_hasDerivAt
      z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))
    exact hc.congr_deriv (by simp)
  have hdxx : HasDerivAt (fun z ↦ deriv (fun r ↦ gaussConvMoment ψ ε 0 0 r t) z)
      (-(1 / (2 * ε)) * gaussConvMoment ψ ε 1 0 x t +
        (1 / (4 * ε ^ 2)) * gaussConvMoment ψ ε 2 2 x t) x := by
    rw [show (fun z ↦ deriv (fun r ↦ gaussConvMoment ψ ε 0 0 r t) z) =
      fun z ↦ -(1 / (2 * ε)) * gaussConvMoment ψ ε 1 1 z t from funext fun z ↦ (hdx_all z).deriv]
    refine (((gaussConvMoment_hasFDerivAt hL hψ_meas hψ hε 1 1 ht (x₀ := x)).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).const_mul (-(1 / (2 * ε)))).congr_deriv ?_
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.sub_self, one_mul, mul_one, mul_zero, add_zero]
    field_simp [hε.ne']; ring
  exact ⟨hdt, hdx_all x, hdxx, by rw [hdt.deriv, hdxx.deriv]; field_simp [hε.ne']⟩

theorem initialNeumannHeatSol_smooth_heat_and_neumann {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 4 (Function.uncurry (initialNeumannHeatSol k j u₀ ε)) (univ ×ˢ Ioi (0 : ℝ)) ∧
    (∀ x : ℝ, ∀ t > 0,
      HasDerivAt (fun s ↦ initialNeumannHeatSol k j u₀ ε x s)
        (-(1 / 2) * gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 0 x t +
          (1 / (4 * ε)) * gaussConvMoment (initialHeatExtension k j u₀ ε) ε 2 2 x t) t ∧
      HasDerivAt (fun z ↦ initialNeumannHeatSol k j u₀ ε z t)
        (-(1 / (2 * ε)) * gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 1 x t) x ∧
      HasDerivAt (fun z ↦ deriv (fun r ↦ initialNeumannHeatSol k j u₀ ε r t) z)
        (-(1 / (2 * ε)) * gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 0 x t +
          (1 / (4 * ε ^ 2)) * gaussConvMoment (initialHeatExtension k j u₀ ε) ε 2 2 x t) x ∧
      deriv (fun s ↦ initialNeumannHeatSol k j u₀ ε x s) t =
        ε * deriv (fun z ↦ deriv (fun r ↦ initialNeumannHeatSol k j u₀ ε r t) z) x) ∧
    (∀ t > 0, deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) 0 = 0) := by
  have hL : 0 ≤ (M₀ + |k|) / (2 * ε) := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  have hφ_m : AEStronglyMeasurable (initialHeatExtension k j u₀ ε) volume :=
    (continuous_initialHeatExtension hu₀ ε).aestronglyMeasurable
  have hφ_b : ∀ y, |initialHeatExtension k j u₀ ε y| ≤
      Real.exp (((M₀ + |k|) / (2 * ε)) * |y|) := fun y ↦ by
    rw [abs_of_pos (initialHeatExtension_pos k j u₀ ε y)]
    exact initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε y
  obtain ⟨hc4, hpde⟩ := gaussConvMoment_zero_zero_smooth_and_heat hL hφ_m hφ_b hε
  have heq : EqOn (Function.uncurry (initialNeumannHeatSol k j u₀ ε))
      (Function.uncurry (gaussConvMoment (initialHeatExtension k j u₀ ε) ε 0 0))
      (univ ×ˢ Ioi (0 : ℝ)) := fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
    simp only [Function.uncurry, initialNeumannHeatSol_of_pos ht, gaussConvMoment,
      gaussConvIntegrand, pow_zero, one_mul]
  have hdx_all : ∀ t > 0, (fun r ↦ initialNeumannHeatSol k j u₀ ε r t) =
      fun r ↦ gaussConvMoment (initialHeatExtension k j u₀ ε) ε 0 0 r t :=
    fun t ht ↦ funext fun r ↦ @heq (r, t) ⟨mem_univ r, ht⟩
  refine ⟨hc4.congr heq, fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hdt, hdx, hdxx, hsol⟩ := hpde x t ht
    have hdt_ev : (fun s ↦ initialNeumannHeatSol k j u₀ ε x s) =ᶠ[𝓝 t]
        (fun s ↦ gaussConvMoment (initialHeatExtension k j u₀ ε) ε 0 0 x s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact @heq (x, s) ⟨mem_univ x, hs⟩
    rw [← hdx_all t ht] at hdx hdxx hsol
    exact ⟨hdt.congr_of_eventuallyEq hdt_ev, hdx, hdxx,
      by rw [(hdt.congr_of_eventuallyEq hdt_ev).deriv, ← hdt.deriv, hsol]⟩
  · rw [hdx_all t ht, (hpde 0 t ht).2.1.deriv]
    have hodd : gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 1 0 t = 0 := by
      dsimp only [gaussConvMoment, gaussConvIntegrand]
      have hneg : (∫ y : ℝ, t⁻¹ ^ 1 * (0 - y) ^ 1 * halfLineHeatKernel ε (0 - y) t *
          initialHeatExtension k j u₀ ε y) =
          -(∫ y : ℝ, t⁻¹ ^ 1 * (0 - y) ^ 1 * halfLineHeatKernel ε (0 - y) t *
            initialHeatExtension k j u₀ ε y) := by
        conv_lhs => rw [← integral_neg_eq_self]
        rw [← integral_neg]; congr 1; ext y
        simp only [sub_neg_eq_add, zero_add, pow_one, initialHeatExtension_neg]
        rw [show (0 : ℝ) - y = -y by ring, halfLineHeatKernel_neg_x]; ring
      linarith
    rw [hodd, mul_zero]

/-! ### B. Causal heat kernel and boundary layer potential -/

/-- Causal heat kernel moment term `if 0 < r then r⁻¹^m * x^d * G_ε(x, r) else 0`. -/
def clampedKernelTerm (ε : ℝ) (m d : ℕ) (x r : ℝ) : ℝ :=
  if 0 < r then r⁻¹ ^ m * x ^ d * halfLineHeatKernel ε x r else 0

theorem clampedKernelTerm_def (ε : ℝ) (m d : ℕ) (x r : ℝ) :
    clampedKernelTerm ε m d x r =
      if 0 < r then r⁻¹ ^ m * x ^ d * halfLineHeatKernel ε x r else 0 := by
  unfold clampedKernelTerm; rfl

private lemma clampedKernelTerm_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (m d : ℕ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (r₀ : ℝ) :
    HasFDerivAt (Function.uncurry (clampedKernelTerm ε m d))
      (((if d = 0 then (0 : ℝ) else (d : ℝ) * clampedKernelTerm ε m (d - 1) x₀ r₀) -
          (1 / (2 * ε)) * clampedKernelTerm ε (m + 1) (d + 1) x₀ r₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((m : ℝ) + 1 / 2) * clampedKernelTerm ε (m + 1) d x₀ r₀ +
          (1 / (4 * ε)) * clampedKernelTerm ε (m + 2) (d + 2) x₀ r₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, r₀) := by
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · have h_ev : Function.uncurry (clampedKernelTerm ε m d) =ᶠ[𝓝 (x₀, r₀)] 0 := by
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ x₀, hr_neg⟩]
        with ⟨x, r⟩ ⟨_, hr⟩
      simp [Function.uncurry, clampedKernelTerm, not_lt.mpr hr.le]
    simpa [clampedKernelTerm, not_lt.mpr hr_neg.le] using
      (hasFDerivAt_const (0 : ℝ) (x₀, r₀)).congr_of_eventuallyEq h_ev
  · simp only [clampedKernelTerm, lt_self_iff_false, ↓reduceIte, mul_zero, ite_self, sub_zero,
      add_zero, zero_smul]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    let a : ℝ := (x₀ / 2) ^ 2 / (4 * ε)
    have ha : 0 < a := by positivity
    let C₀ : ℝ := (3 * x₀ / 2) ^ d * (Real.sqrt (4 * Real.pi * ε))⁻¹ *
      (((m + 3).factorial : ℝ) / a ^ (m + 3))
    have hC₀ : 0 ≤ C₀ := by positivity
    let δ : ℝ := min (x₀ / 2) (min 1 (c / (C₀ + 1)))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (by positivity : 0 < δ)] with ⟨dx, dr⟩ hdr
    rw [mem_ball_zero_iff, Prod.norm_def] at hdr
    have hdx : |dx| < x₀ / 2 := (max_lt_iff.mp (hdr.trans_le (min_le_left _ _))).1
    have hdr_c : |dr| < c / (C₀ + 1) :=
      (le_max_right _ _ |>.trans_lt hdr).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simp only [Prod.fst_add, Prod.snd_add, zero_add, Function.uncurry, sub_zero,
      zero_apply, clampedKernelTerm, lt_self_iff_false, ↓reduceIte, Real.norm_eq_abs]
    rcases le_or_gt dr 0 with hdr0 | hdr_pos
    · simp only [not_lt.mpr hdr0, ↓reduceIte, abs_zero]
      exact mul_nonneg hc.le (norm_nonneg (dx, dr))
    · rw [abs_of_pos hdr_pos] at hdr_c
      have hdr_le1 : dr < 1 := by
        have h := (le_max_right |dx| |dr|).trans_lt hdr |>.trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
        rwa [abs_of_pos hdr_pos] at h
      have hfac_pow : Real.exp (-(x₀ + dx) ^ 2 / (4 * ε * dr)) ≤
          ((m + 3).factorial : ℝ) * (dr / a) ^ (m + 3) := by
        have hexp_le : -(x₀ + dx) ^ 2 / (4 * ε * dr) ≤ -(a / dr) := by
          rw [neg_div, neg_le_neg_iff]; dsimp only [a]; rw [div_div]
          exact div_le_div_of_nonneg_right (by nlinarith [(abs_lt.mp hdx).1]) (by positivity)
        have hpow := Real.pow_div_factorial_le_exp (x := a / dr) (by positivity) (m + 3)
        have hfac_pos : (0 : ℝ) < (m + 3).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hrec := (inv_le_inv₀ (Real.exp_pos _) (by positivity :
          0 < (a / dr) ^ (m + 3) / ((m + 3).factorial : ℝ))).mpr hpow
        refine (Real.exp_le_exp.mpr hexp_le).trans
          ((Real.exp_neg (a / dr)).symm ▸ hrec.trans_eq ?_)
        rw [inv_div, div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
      have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * dr))⁻¹ ≤
          (Real.sqrt (4 * Real.pi * ε))⁻¹ * dr⁻¹ := by
        rw [Real.sqrt_mul (by positivity) dr, mul_inv_rev, mul_comm (Real.sqrt dr)⁻¹]
        have hr_sqrt : dr ≤ Real.sqrt dr :=
          calc dr = Real.sqrt (dr ^ 2) := (Real.sqrt_sq hdr_pos.le).symm
            _ ≤ Real.sqrt dr := Real.sqrt_le_sqrt (by nlinarith)
        have hinv_le : (Real.sqrt dr)⁻¹ ≤ dr⁻¹ :=
          (inv_le_inv₀ (Real.sqrt_pos.mpr hdr_pos) hdr_pos).mpr hr_sqrt
        exact mul_le_mul_of_nonneg_left hinv_le
          (inv_nonneg.mpr (Real.sqrt_nonneg (4 * Real.pi * ε)))
      have hval_le : |if 0 < dr then dr⁻¹ ^ m * (x₀ + dx) ^ d *
          halfLineHeatKernel ε (x₀ + dx) dr else 0| ≤ C₀ * dr ^ 2 := by
        have hx_dx_nn : 0 ≤ x₀ + dx := by linarith [(abs_lt.mp hdx).1]
        simp only [hdr_pos, ↓reduceIte, halfLineHeatKernel_def]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hdr_pos.le) m)
          (pow_nonneg hx_dx_nn d)) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.exp_pos _).le))]
        have h1 : dr⁻¹ ^ m * (x₀ + dx) ^ d ≤ dr⁻¹ ^ m * (3 * x₀ / 2) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_dx_nn
            (by linarith [(abs_lt.mp hdx).2]) d) (by positivity)
        have h2 : (Real.sqrt (4 * Real.pi * ε * dr))⁻¹ * Real.exp (-(x₀ + dx) ^ 2 / (4 * ε * dr)) ≤
            (Real.sqrt (4 * Real.pi * ε))⁻¹ * dr⁻¹ *
              (((m + 3).factorial : ℝ) * (dr / a) ^ (m + 3)) :=
          mul_le_mul hsqrt_le hfac_pow (Real.exp_pos _).le (by positivity)
        refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
        dsimp only [C₀]
        rw [show (dr / a) ^ (m + 3) = dr ^ (m + 3) / a ^ (m + 3) from div_pow dr a (m + 3),
          inv_pow, show dr ^ (m + 3) = dr ^ m * dr * dr ^ 2 by ring]
        field_simp [hdr_pos.ne', ha.ne']
      have hnorm_ge : dr ≤ ‖(dx, dr)‖ := by
        simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hdr_pos, le_max_right]
      have hCdr : C₀ * dr ≤ c := by
        have h1 : (C₀ + 1) * dr < c := (lt_div_iff₀' (by positivity : 0 < C₀ + 1)).mp hdr_c
        nlinarith
      refine hval_le.trans ?_
      rw [show C₀ * dr ^ 2 = (C₀ * dr) * dr by ring]
      exact mul_le_mul hCdr hnorm_ge hdr_pos.le hc.le
  · have h_ev : Function.uncurry (clampedKernelTerm ε m d) =ᶠ[𝓝 (x₀, r₀)]
        fun p : ℝ × ℝ ↦ p.2⁻¹ ^ m * p.1 ^ d * halfLineHeatKernel ε p.1 p.2 := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x₀, hr_pos⟩]
        with ⟨x, r⟩ ⟨_, hr⟩
      simp only [Function.uncurry, clampedKernelTerm, mem_Ioi.mp hr, ↓reduceIte]
    simpa only [clampedKernelTerm, hr_pos, ↓reduceIte] using
      (kernelPower_hasFDerivAt hε m d x₀ hr_pos).congr_of_eventuallyEq h_ev

private lemma clampedKernelTerm_contDiffOn {ε : ℝ} (hε : 0 < ε) (n m d : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (clampedKernelTerm ε m d)) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  induction n generalizing m d with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun ⟨x, r⟩ ⟨hx, _⟩ ↦
      (HasFDerivAt.continuousAt (clampedKernelTerm_hasFDerivAt hε m d hx r)).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
    refine ⟨fun ⟨x, r⟩ ⟨hx, _⟩ ↦ (HasFDerivAt.differentiableAt
      (clampedKernelTerm_hasFDerivAt hε m d hx r)).differentiableWithinAt, by simp, ?_⟩
    have heq : EqOn
        (fderivWithin ℝ (Function.uncurry (clampedKernelTerm ε m d)) (Ioi (0 : ℝ) ×ˢ univ))
        (fun p : ℝ × ℝ ↦
          ((if d = 0 then (0 : ℝ) else
              (d : ℝ) * Function.uncurry (clampedKernelTerm ε m (d - 1)) p) -
            (1 / (2 * ε)) * Function.uncurry (clampedKernelTerm ε (m + 1) (d + 1)) p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-((m : ℝ) + 1 / 2) * Function.uncurry (clampedKernelTerm ε (m + 1) d) p +
            (1 / (4 * ε)) * Function.uncurry (clampedKernelTerm ε (m + 2) (d + 2)) p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (Ioi (0 : ℝ) ×ˢ univ) := by
      intro ⟨x, r⟩ hp; rw [fderivWithin_of_isOpen hopen hp]
      exact HasFDerivAt.fderiv (clampedKernelTerm_hasFDerivAt hε m d hp.1 r)
    refine ContDiffOn.congr ?_ heq
    have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ if d = 0 then (0 : ℝ) else
        (d : ℝ) * Function.uncurry (clampedKernelTerm ε m (d - 1)) p) (Ioi (0 : ℝ) ×ˢ univ) := by
      split_ifs
      · exact contDiffOn_const
      · exact contDiffOn_const.mul (ih m (d - 1))
    exact ((h1.sub (contDiffOn_const.mul (ih (m + 1) (d + 1)))).smul contDiffOn_const).add
      (((contDiffOn_const.mul (ih (m + 1) d)).add
        (contDiffOn_const.mul (ih (m + 2) (d + 2)))).smul contDiffOn_const)

theorem clampedHeatTimeKernel_contDiffOn {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (clampedHeatTimeKernel ε)) (Ioi (0 : ℝ) ×ˢ univ) := by
  have heq : Function.uncurry (clampedHeatTimeKernel ε) =
      Function.uncurry (clampedKernelTerm ε 0 0) := by
    ext ⟨x, r⟩; simp [clampedHeatTimeKernel_def, clampedKernelTerm]
  rw [heq]; exact clampedKernelTerm_contDiffOn hε n 0 0

theorem boundaryLayerPotential_eq_unitInterval (ε : ℝ) (h : ℝ → ℝ) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    boundaryLayerPotential ε h x t = Real.sqrt t * ∫ θ in (0 : ℝ)..1,
      (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
        Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) * h (t * θ) := by
  rw [boundaryLayerPotential_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, Real.sqrt_zero, zero_mul]
  · have hcomp := intervalIntegral.mul_integral_comp_mul_left (c := t) (a := 0) (b := 1)
      (f := fun s ↦ clampedHeatTimeKernel ε x (t - s) * h s)
    simp only [mul_zero, mul_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hθ
    rcases lt_or_eq_of_le hθ.2 with _ | rfl
    · rw [clampedHeatTimeKernel_of_pos (by nlinarith), halfLineHeatKernel_def]
      have hsq : Real.sqrt (4 * Real.pi * ε * (t - t * θ)) =
          Real.sqrt t * Real.sqrt (4 * Real.pi * ε * (1 - θ)) := by
        rw [show 4 * Real.pi * ε * (t - t * θ) = t * (4 * Real.pi * ε * (1 - θ)) by ring,
          Real.sqrt_mul ht_pos.le]
      rw [hsq, mul_inv_rev, show -(x ^ 2) / (4 * ε * (t - t * θ)) =
        -x ^ 2 / (4 * ε * t * (1 - θ)) by ring]
      have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have htr : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
        field_simp [hsqt_ne]; exact (Real.sq_sqrt ht_pos.le).symm
      rw [show t * ((Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ * (Real.sqrt t)⁻¹ *
          Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) * h (t * θ)) = (t * (Real.sqrt t)⁻¹) *
          ((Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
            Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) * h (t * θ)) by ring, htr]
    · simp [clampedHeatTimeKernel_of_nonpos]

private lemma intervalIntegrable_inv_sqrt_four_pi_eps {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹) volume 0 1 := by
  refine ((intervalIntegrable_inv_sqrt_sub zero_le_one).const_mul
    (Real.sqrt (4 * Real.pi * ε))⁻¹).congr fun θ hθ ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hθ
  rw [Real.sqrt_mul (by positivity) (1 - θ), mul_inv_rev, mul_comm]

private lemma unitInterval_layer_integrable_and_bound {ε M T : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) (hM : ∀ s ∈ Icc 0 T, ‖h s‖ ≤ M)
    (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let f : ℝ → ℝ := fun θ ↦ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
      Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) * h (t * θ)
    IntervalIntegrable f volume 0 1 ∧
    |∫ θ in (0 : ℝ)..1, f θ| ≤
      ∫ θ in (0 : ℝ)..1, M * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ := by
  intro f
  have hg_int : IntervalIntegrable (fun θ ↦ M * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹)
      volume 0 1 := (intervalIntegrable_inv_sqrt_four_pi_eps hε).const_mul M
  have hf_cont : ContinuousOn f (Ioo 0 1) := by
    have hsqrt : ContinuousOn (fun θ : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹) (Ioo 0 1) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).sqrt.continuousOn).inv₀
        fun θ hθ ↦ (Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hθ.2))).ne'
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · exact (hsqrt.mul (continuousOn_const (c := h 0))).congr fun θ _ ↦ by simp [f]
    · exact (hsqrt.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun θ hθ ↦ (mul_pos (by positivity) (sub_pos.mpr hθ.2)).ne'))).mul
        (hh.comp (continuous_const.mul continuous_id).continuousOn
          fun θ hθ ↦ mul_nonneg ht0 hθ.1.le)
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1, ‖f θ‖ ≤ M * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ := by
    intro θ hθ
    rcases lt_or_eq_of_le hθ.2 with hθ_lt | rfl
    · dsimp only [f]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
          (mul_nonneg (by positivity) (sub_nonneg.mpr hθ.2)))
      have hh_le := hM (t * θ) ⟨mul_nonneg ht0 hθ.1, by nlinarith [hθ.1, hθ.2]⟩
      calc (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
            Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) * ‖h (t * θ)‖
          ≤ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ * 1 * M := by gcongr
        _ = _ := by ring
    · simp [f]
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 ⟨le_rfl, ht0.trans htT⟩)
  have hbound : ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 1),
      ‖f θ‖ ≤ ‖M * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹‖ :=
    (ae_restrict_mem measurableSet_uIoc).mono fun θ hθ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hM_nn (by positivity))]
      exact hpt θ (Ioc_subset_Icc_self (Set.uIoc_of_le (zero_le_one (α := ℝ)) ▸ hθ))
  have hf_int : IntervalIntegrable f volume 0 1 := hg_int.mono_fun (by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf_cont.aestronglyMeasurable measurableSet_Ioo) hbound
  exact ⟨hf_int, (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hf_int.norm hg_int hpt)⟩

theorem boundaryLayerPotential_bound {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ∃ B ≥ 0, ∀ x : ℝ, ∀ t ∈ Icc 0 T, |boundaryLayerPotential ε h x t| ≤ B := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    ((hh.norm).mono Icc_subset_Ici_self)
  let I₀ := ∫ θ in (0 : ℝ)..1, ‖h s₀‖ * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun θ _ ↦ mul_nonneg (norm_nonneg _) (by positivity))
  refine ⟨Real.sqrt T * I₀, mul_nonneg (Real.sqrt_nonneg _) hI₀_nn, fun x t ⟨ht0, htT⟩ ↦ ?_⟩
  rw [boundaryLayerPotential_eq_unitInterval ε h x ht0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt htT)
    (unitInterval_layer_integrable_and_bound hε hh (fun _ hs ↦ hs₀ hs) x ht0 htT).2
    (abs_nonneg _) (Real.sqrt_nonneg _)

theorem boundaryLayerPotential_continuousOn {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ContinuousOn (Function.uncurry (boundaryLayerPotential ε h)) (Ici 0 ×ˢ Ici 0) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      ((hh.norm).mono Icc_subset_Ici_self)
    let I₀ := ∫ θ in (0 : ℝ)..1, ‖h s₀‖ * (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹
    rw [ContinuousWithinAt, Function.uncurry,
      show boundaryLayerPotential ε h x₀ 0 = 0 by simp [boundaryLayerPotential_def],
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt p.2 * I₀) (𝓝[Ici 0 ×ˢ Ici 0] (x₀, 0)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt p.2 * I₀) :=
        (Real.continuous_sqrt.comp continuous_snd).mul continuous_const
      simpa using (hc.continuousAt.tendsto (x := (x₀, (0 : ℝ)))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    have hS_mem : (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 ∈ 𝓝[Ici 0 ×ˢ Ici 0] (x₀, 0) :=
      mem_nhdsWithin.mpr ⟨(univ : Set ℝ) ×ˢ Iio 1, isOpen_univ.prod isOpen_Iio,
        ⟨mem_univ _, zero_lt_one⟩,
        fun ⟨_, _⟩ ⟨⟨_, ht1⟩, ⟨_, ht0⟩⟩ ↦ ⟨mem_univ _, ⟨ht0, ht1⟩⟩⟩
    filter_upwards [hS_mem] with ⟨x, t⟩ ⟨_, ⟨ht0, ht1⟩⟩
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, boundaryLayerPotential_eq_unitInterval ε h x ht0, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (unitInterval_layer_integrable_and_bound hε hh
      (fun _ hs ↦ hs₀ hs) x ht0 ht1.le).2 (Real.sqrt_nonneg _)
  · obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : 0 ≤ t₀ + 1))
      ((hh.norm).mono Icc_subset_Ici_self)
    let S := (univ : Set ℝ) ×ˢ Ioo (t₀ / 2) (t₀ + 1)
    have hS_mem : (x₀, t₀) ∈ S := ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩
    let F : S → ℝ → ℝ := fun p θ ↦ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
      Real.exp (-p.1.1 ^ 2 / (4 * ε * p.1.2 * (1 - θ))) * h (p.1.2 * θ)
    have hcont_prod : Continuous (fun p : S ↦ Real.sqrt p.1.2 * ∫ θ in (0 : ℝ)..1, F p θ) :=
      (Real.continuous_sqrt.comp (continuous_snd.comp continuous_subtype_val)).mul
        (intervalIntegral.continuous_of_dominated_interval
          (fun ⟨⟨x, t⟩, ⟨_, ⟨ht1, htT⟩⟩⟩ ↦ by
            rw [Set.uIoc_of_le zero_le_one]
            exact (unitInterval_layer_integrable_and_bound hε hh (fun _ hs ↦ hs₀ hs)
              x (lt_trans (by positivity) ht1).le htT.le).1.aestronglyMeasurable)
          (fun ⟨⟨x, t⟩, ⟨_, ⟨ht1, htT⟩⟩⟩ ↦ ae_of_all _ fun θ hθ ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hθ
            rcases lt_or_eq_of_le hθ.2 with _ | rfl
            · have ht_pos : 0 < t := lt_trans (by positivity) ht1
              dsimp only [F]; rw [norm_mul, norm_mul,
                Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                Real.norm_of_nonneg (Real.exp_pos _).le]
              have hexp_le : Real.exp (-x ^ 2 / (4 * ε * t * (1 - θ))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (sq_nonneg x))
                  (mul_nonneg (by positivity) (sub_nonneg.mpr hθ.2)))
              have hh_le : ‖h (t * θ)‖ ≤ ‖h s₀‖ := hs₀ ⟨mul_nonneg ht_pos.le hθ.1.le,
                by nlinarith [hθ.1, hθ.2]⟩
              calc _ ≤ (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ * 1 * ‖h s₀‖ := by gcongr
                _ = _ := by ring
            · simp [F])
          ((intervalIntegrable_inv_sqrt_four_pi_eps hε).const_mul ‖h s₀‖)
          (by
            rw [ae_iff]; refine measure_mono_null (t := ({1} : Set ℝ)) (fun θ hnot ↦ ?_)
              (measure_singleton 1)
            by_contra hne; apply hnot; intro hθ; rw [Set.uIoc_of_le zero_le_one] at hθ
            have hθ_lt : θ < 1 := lt_of_le_of_ne hθ.2 hne
            have hcont_exp : Continuous (fun p : S ↦
                Real.exp (-p.1.1 ^ 2 / (4 * ε * p.1.2 * (1 - θ)))) :=
              Real.continuous_exp.comp (Continuous.div
                ((continuous_fst.comp continuous_subtype_val).pow 2).neg
                ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).mul
                  continuous_const)
                fun ⟨⟨_, t⟩, ⟨_, ⟨ht1, _⟩⟩⟩ ↦
                  (mul_pos (mul_pos (by positivity) (lt_trans (by positivity) ht1))
                    (sub_pos.mpr hθ_lt)).ne')
            exact (continuous_const.mul hcont_exp).mul
              (hh.comp_continuous
                ((continuous_snd.comp continuous_subtype_val).mul continuous_const)
                fun ⟨⟨_, _⟩, ⟨_, ⟨ht1, _⟩⟩⟩ ↦ mul_nonneg (lt_trans (by positivity) ht1).le
                  hθ.1.le)))
    have hcw_sub : ContinuousWithinAt (fun p : ℝ × ℝ ↦ Real.sqrt p.2 * ∫ θ in (0 : ℝ)..1,
        (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
          Real.exp (-p.1 ^ 2 / (4 * ε * p.2 * (1 - θ))) * h (p.2 * θ)) S (x₀, t₀) :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hS_mem).mpr hcont_prod.continuousAt
    have heq : ∀ p ∈ S, Function.uncurry (boundaryLayerPotential ε h) p =
        Real.sqrt p.2 * ∫ θ in (0 : ℝ)..1, (Real.sqrt (4 * Real.pi * ε * (1 - θ)))⁻¹ *
          Real.exp (-p.1 ^ 2 / (4 * ε * p.2 * (1 - θ))) * h (p.2 * θ) :=
      fun ⟨x, t⟩ ⟨_, ⟨ht1, _⟩⟩ ↦
        boundaryLayerPotential_eq_unitInterval ε h x (lt_trans (by positivity) ht1).le
    exact ((hcw_sub.congr heq (heq (x₀, t₀) hS_mem)).continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hS_mem)).continuousWithinAt

/-- Boundary layer moment `∫_0^t clampedKernelTerm ε m d x (t - s) h(s) ds`. -/
def layerKernelMoment (ε : ℝ) (h : ℝ → ℝ) (m d : ℕ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedKernelTerm ε m d x (t - s) * h s

theorem layerKernelMoment_def (ε : ℝ) (h : ℝ → ℝ) (m d : ℕ) (x t : ℝ) :
    layerKernelMoment ε h m d x t =
      ∫ s in (0 : ℝ)..t, clampedKernelTerm ε m d x (t - s) * h s := by
  unfold layerKernelMoment; rfl

private lemma layerKernelMoment_eq_of_le {ε : ℝ} (hε : 0 < ε) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) (m d : ℕ) {x t T : ℝ} (hx : 0 < x)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    layerKernelMoment ε h m d x t =
      ∫ s in (0 : ℝ)..T, clampedKernelTerm ε m d x (t - s) * h s := by
  rw [layerKernelMoment]
  have hcont_prod : ContinuousOn (fun s : ℝ ↦ clampedKernelTerm ε m d x (t - s) * h s) (Icc 0 T) :=
    (((clampedKernelTerm_contDiffOn hε 0 m d).continuousOn.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
      fun s _ ↦ ⟨hx, mem_univ _⟩).congr fun _ _ ↦ rfl).mul (hh.mono Icc_subset_Ici_self)
  have hzero : ∫ s in t..T, clampedKernelTerm ε m d x (t - s) * h s = 0 := by
    rw [intervalIntegral.integral_of_le htT]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [clampedKernelTerm, not_lt.mpr (by linarith [hs.1] : t - s ≤ 0)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := T)
    (hcont_prod.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right htT)).intervalIntegrable
    (hcont_prod.mono (by rw [uIcc_of_le htT]; exact Icc_subset_Icc_left ht0)).intervalIntegrable,
    hzero, add_zero]

theorem layerKernelMoment_smooth_and_hasFDerivAt {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) (m d : ℕ) {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 4 (Function.uncurry (layerKernelMoment ε h m d)) (Ioi 0 ×ˢ Ioo 0 T) ∧
    ∀ x > 0, ∀ t ∈ Ioo 0 T,
      HasFDerivAt (Function.uncurry (layerKernelMoment ε h m d))
        (((if d = 0 then (0 : ℝ) else (d : ℝ) * layerKernelMoment ε h m (d - 1) x t) -
            (1 / (2 * ε)) * layerKernelMoment ε h (m + 1) (d + 1) x t) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-((m : ℝ) + 1 / 2) * layerKernelMoment ε h (m + 1) d x t +
            (1 / (4 * ε)) * layerKernelMoment ε h (m + 2) (d + 2) x t) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
  let α := Icc (0 : ℝ) T
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ₀ : Measure α := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ₀ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Subtype.coe_image_univ]
    exact Real.volume_Icc.symm ▸ ENNReal.ofReal_lt_top⟩
  let g : α → ℝ := fun s ↦ h s.1
  have hg_cont : Continuous g := hh.comp_continuous continuous_subtype_val fun s ↦ s.2.1
  have hg : Integrable g μ₀ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let W : Set ((ℝ × ℝ) × ℝ) := {q : (ℝ × ℝ) × ℝ | 0 < q.1.1}
  have hW_open : IsOpen W := isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Function.uncurry (clampedKernelTerm ε m d) (q.1.1, q.1.2 - q.2)
  have h4 : ((4 : ℕ) : WithTop ℕ∞) = (4 : ℕ∞) := by norm_num
  have hF_c4 : ContDiffOn ℝ (4 : ℕ∞) F W := by
    rw [← h4]
    exact (clampedKernelTerm_contDiffOn hε 4 m d).comp
      ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub
        contDiff_snd)).contDiffOn fun q hq ↦ ⟨hq, mem_univ _⟩
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 T
  have h_eq : EqOn (Function.uncurry (layerKernelMoment ε h m d))
      (fun p : ℝ × ℝ ↦ ∫ s : α, g s • F (p, s.1) ∂μ₀) U := by
    intro ⟨x, t⟩ ⟨hx, ht0, htT⟩
    rw [Function.uncurry, layerKernelMoment_eq_of_le hε hh m d hx ht0.le htT.le,
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [F, g, Function.uncurry]
    rw [smul_eq_mul, mul_comm]
  refine ⟨?_, fun x hx t ht ↦ ?_⟩
  · have h_int := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ₀) hg
      continuous_subtype_val hW_open hF_c4 (U := U) (fun _ hp _ ↦ hp.1)
    have h4' : ((4 : ℕ∞) : WithTop ℕ∞) = 4 := by norm_num
    exact (h4' ▸ h_int).congr h_eq
  have h14 : (1 : WithTop ℕ∞) ≤ (4 : ℕ∞) := by exact_mod_cast (by norm_num : (1 : ℕ∞) ≤ 4)
  have h_fderiv := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ₀) hg
    continuous_subtype_val hW_open (hF_c4.of_le h14) (fun _ ↦ hx)).congr_of_eventuallyEq
    ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds (show (x, t) ∈ U from ⟨hx, ht⟩) |> fun hm ↦
      by filter_upwards [hm] with p hp; exact h_eq hp)
  refine h_fderiv.congr_fderiv ?_
  have hint_fn : ∀ m' d',
      Integrable (fun s : α ↦ g s * clampedKernelTerm ε m' d' x (t - s.1)) μ₀ := fun m' d' ↦
    (hg_cont.mul (((clampedKernelTerm_contDiffOn hε 0 m' d').continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.sub continuous_subtype_val))
      fun s ↦ ⟨hx, mem_univ _⟩).congr fun _ ↦ rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1_eval : ∀ m' d', (∫ s : α, g s * clampedKernelTerm ε m' d' x (t - s.1) ∂μ₀) =
      layerKernelMoment ε h m' d' x t := fun m' d' ↦ by
    rw [layerKernelMoment_eq_of_le hε hh m' d' hx ht.1.le ht.2.le,
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  have heq_fderiv : (fun s : α ↦ g s • fderiv ℝ (fun p : ℝ × ℝ ↦ F (p, s.1)) (x, t)) =
      fun s : α ↦
        (g s * ((if d = 0 then (0 : ℝ) else (d : ℝ) * clampedKernelTerm ε m (d - 1) x (t - s.1)) -
          (1 / (2 * ε)) * clampedKernelTerm ε (m + 1) (d + 1) x (t - s.1))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (g s * (-((m : ℝ) + 1 / 2) * clampedKernelTerm ε (m + 1) d x (t - s.1) +
          (1 / (4 * ε)) * clampedKernelTerm ε (m + 2) (d + 2) x (t - s.1))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext s
    refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
    have hmap : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, p.2 - s.1))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, t) :=
      ((hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const s.1)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp))
    have hc := (clampedKernelTerm_hasFDerivAt hε m d hx (t - s.1)).comp (x, t) hmap
    rw [show fderiv ℝ (fun p : ℝ × ℝ ↦ F (p, s.1)) (x, t) = _ from by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc.fderiv]
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]; ring
  rw [heq_fderiv]
  have hint_x : Integrable (fun s : α ↦ g s * ((if d = 0 then (0 : ℝ) else
      (d : ℝ) * clampedKernelTerm ε m (d - 1) x (t - s.1)) -
      (1 / (2 * ε)) * clampedKernelTerm ε (m + 1) (d + 1) x (t - s.1))) μ₀ := by
    have h1 : Integrable (fun s : α ↦ if d = 0 then (0 : ℝ) else
        (d : ℝ) * (g s * clampedKernelTerm ε m (d - 1) x (t - s.1))) μ₀ := by
      split_ifs; exacts [integrable_zero _ _ _, (hint_fn m (d - 1)).const_mul _]
    exact (h1.sub ((hint_fn (m + 1) (d + 1)).const_mul (1 / (2 * ε)))).congr
      (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; split_ifs <;> ring)
  have hint_t : Integrable (fun s : α ↦ g s * (-((m : ℝ) + 1 / 2) *
      clampedKernelTerm ε (m + 1) d x (t - s.1) +
      (1 / (4 * ε)) * clampedKernelTerm ε (m + 2) (d + 2) x (t - s.1))) μ₀ :=
    (((hint_fn (m + 1) d).const_mul (-((m : ℝ) + 1 / 2))).add
      ((hint_fn (m + 2) (d + 2)).const_mul (1 / (4 * ε)))).congr
      (ae_of_all _ fun s ↦ by dsimp only [Pi.add_apply]; ring)
  rw [integral_add (hint_x.smul_const _) (hint_t.smul_const _), integral_smul_const,
    integral_smul_const]
  congr 2
  · rw [show (fun s : α ↦ g s * ((if d = 0 then (0 : ℝ) else
        (d : ℝ) * clampedKernelTerm ε m (d - 1) x (t - s.1)) -
        (1 / (2 * ε)) * clampedKernelTerm ε (m + 1) (d + 1) x (t - s.1))) =
        fun s : α ↦ (if d = 0 then (0 : ℝ) else
          (d : ℝ) * (g s * clampedKernelTerm ε m (d - 1) x (t - s.1))) -
          (1 / (2 * ε)) * (g s * clampedKernelTerm ε (m + 1) (d + 1) x (t - s.1))
      from funext fun s ↦ by split_ifs <;> ring, integral_sub]
    · congr 1
      · split_ifs; exacts [by simp, by rw [integral_const_mul, h1_eval]]
      · rw [integral_const_mul, h1_eval]
    · split_ifs; exacts [integrable_zero _ _ _, (hint_fn m (d - 1)).const_mul _]
    · exact (hint_fn (m + 1) (d + 1)).const_mul _
  · rw [show (fun s : α ↦ g s * (-((m : ℝ) + 1 / 2) * clampedKernelTerm ε (m + 1) d x (t - s.1) +
        (1 / (4 * ε)) * clampedKernelTerm ε (m + 2) (d + 2) x (t - s.1))) =
        fun s : α ↦ -((m : ℝ) + 1 / 2) * (g s * clampedKernelTerm ε (m + 1) d x (t - s.1)) +
          (1 / (4 * ε)) * (g s * clampedKernelTerm ε (m + 2) (d + 2) x (t - s.1))
      from funext fun s ↦ by ring,
      integral_add ((hint_fn (m + 1) d).const_mul _) ((hint_fn (m + 2) (d + 2)).const_mul _),
      integral_const_mul, integral_const_mul, h1_eval, h1_eval]

theorem boundaryLayerPotential_smooth_and_heat {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ContDiffOn ℝ 4 (Function.uncurry (boundaryLayerPotential ε h)) quarterPlane ∧
    ∀ x > 0, ∀ t > 0,
      HasDerivAt (fun s ↦ boundaryLayerPotential ε h x s)
        (-(1 / 2) * layerKernelMoment ε h 1 0 x t +
          (1 / (4 * ε)) * layerKernelMoment ε h 2 2 x t) t ∧
      HasDerivAt (fun z ↦ boundaryLayerPotential ε h z t)
        (-(1 / (2 * ε)) * layerKernelMoment ε h 1 1 x t) x ∧
      HasDerivAt (fun z ↦ deriv (fun r ↦ boundaryLayerPotential ε h r t) z)
        (-(1 / (2 * ε)) * layerKernelMoment ε h 1 0 x t +
          (1 / (4 * ε ^ 2)) * layerKernelMoment ε h 2 2 x t) x ∧
      deriv (fun s ↦ boundaryLayerPotential ε h x s) t =
        ε * deriv (fun z ↦ deriv (fun r ↦ boundaryLayerPotential ε h r t) z) x := by
  have heq : Function.uncurry (boundaryLayerPotential ε h) =
      Function.uncurry (layerKernelMoment ε h 0 0) := by
    ext ⟨x, t⟩
    simp only [Function.uncurry, boundaryLayerPotential_def, layerKernelMoment,
      clampedHeatTimeKernel_def, clampedKernelTerm, pow_zero, one_mul]
  have hc4 : ContDiffOn ℝ 4 (Function.uncurry (boundaryLayerPotential ε h)) quarterPlane := by
    rw [heq]; exact fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
      ((layerKernelMoment_smooth_and_hasFDerivAt hε hh 0 0 (T := t + 1)
        (by positivity)).1.contDiffAt
        ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hx, ⟨ht, by linarith⟩⟩)).contDiffWithinAt
  refine ⟨hc4, fun x hx t ht ↦ ?_⟩
  have hT := (layerKernelMoment_smooth_and_hasFDerivAt hε hh 0 0 (T := t + 1)
    (by positivity)).2 x hx t ⟨ht, by linarith⟩
  have hdt : HasDerivAt (fun s ↦ boundaryLayerPotential ε h x s)
      (-(1 / 2) * layerKernelMoment ε h 1 0 x t +
        (1 / (4 * ε)) * layerKernelMoment ε h 2 2 x t) t := by
    rw [show (fun s ↦ boundaryLayerPotential ε h x s) = fun s ↦
      Function.uncurry (layerKernelMoment ε h 0 0) (x, s) from funext fun s ↦ congrFun heq (x, s)]
    exact (hT.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).congr_deriv
      (by simp)
  have hdx_all : ∀ z > 0, HasDerivAt (fun r ↦ boundaryLayerPotential ε h r t)
      (-(1 / (2 * ε)) * layerKernelMoment ε h 1 1 z t) z := fun z hz ↦ by
    have hTz := (layerKernelMoment_smooth_and_hasFDerivAt hε hh 0 0 (T := t + 1)
      (by positivity)).2 z hz t ⟨ht, by linarith⟩
    rw [show (fun r ↦ boundaryLayerPotential ε h r t) = fun r ↦
      Function.uncurry (layerKernelMoment ε h 0 0) (r, t) from funext fun r ↦ congrFun heq (r, t)]
    refine (hTz.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))).congr_deriv ?_
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, ↓reduceIte,
      zero_sub, mul_one, mul_zero, add_zero]; ring
  have hdxx_ev : (fun z ↦ deriv (fun r ↦ boundaryLayerPotential ε h r t) z) =ᶠ[𝓝 x]
      fun z ↦ -(1 / (2 * ε)) * layerKernelMoment ε h 1 1 z t := by
    filter_upwards [Ioi_mem_nhds hx] with z hz; exact (hdx_all z hz).deriv
  have hT11 := (layerKernelMoment_smooth_and_hasFDerivAt hε hh 1 1 (T := t + 1)
    (by positivity)).2 x hx t ⟨ht, by linarith⟩
  have hdxx : HasDerivAt (fun z ↦ deriv (fun r ↦ boundaryLayerPotential ε h r t) z)
      (-(1 / (2 * ε)) * layerKernelMoment ε h 1 0 x t +
        (1 / (4 * ε ^ 2)) * layerKernelMoment ε h 2 2 x t) x := by
    refine (((hT11.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).const_mul
      (-(1 / (2 * ε)))).congr_of_eventuallyEq hdxx_ev).congr_deriv ?_
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.sub_self, one_mul, mul_one, mul_zero, add_zero]
    field_simp [hε.ne']; ring
  refine ⟨hdt, hdx_all x hx, hdxx, ?_⟩
  rw [hdt.deriv, hdxx.deriv]; field_simp [hε.ne']

theorem integral_x_div_t_mul_halfLineHeatKernel {ε x t : ℝ}
    (hε : 0 < ε) (hx : 0 < x) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) =
      2 * gaussianQ (x / Real.sqrt (2 * ε * t)) := by
  have hsub : (∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s)) =
      ∫ r in (0 : ℝ)..t, x * clampedKernelTerm ε 1 0 x r := by
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ (x / r) * halfLineHeatKernel ε x r) t,
      sub_self, sub_zero]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
      rw [Set.uIoc_of_le ht.le] at hr
      simp only [clampedKernelTerm, hr.1, ↓reduceIte, pow_one, pow_zero, mul_one]; ring)
  rw [hsub]
  have hcont_k : Continuous (fun r : ℝ ↦ x * clampedKernelTerm ε 1 0 x r) :=
    continuous_const.mul (((clampedKernelTerm_contDiffOn hε 0 1 0).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun r ↦ ⟨hx, mem_univ r⟩).congr fun _ ↦ rfl)
  have hderiv_F : ∀ r > 0, HasDerivAt
      (fun u : ℝ ↦ 2 * gaussianQ (x / Real.sqrt (2 * ε * u)))
      (x * clampedKernelTerm ε 1 0 x r) r := by
    intro r hr
    have h2εr : 0 < 2 * ε * r := by positivity
    set σ := Real.sqrt (2 * ε * r)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h2εr
    have hσ_sq : σ ^ 2 = 2 * ε * r := Real.sq_sqrt h2εr.le
    have hσ_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * ε * u)) (ε / σ) r :=
      ((Real.hasDerivAt_sqrt h2εr.ne').comp r
        ((hasDerivAt_id' r).const_mul (2 * ε))).congr_deriv
        (by dsimp only [σ]; field_simp [hσ_pos.ne'])
    have harg : HasDerivAt (fun u : ℝ ↦ x / Real.sqrt (2 * ε * u))
        (-(x * ε) / (r * 2 * ε * σ)) r := by
      have hm := (hσ_d.inv hσ_pos.ne').const_mul x
      refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
        div_eq_mul_inv x (Real.sqrt (2 * ε * u)))).congr_deriv ?_
      dsimp only [σ]; field_simp [hσ_pos.ne', hε.ne', hr.ne']
      rw [Real.sq_sqrt (by positivity)]
    refine (((hasDerivAt_gaussianQ (x / σ)).comp r harg).const_mul 2).congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [clampedKernelTerm, hr, ↓reduceIte, pow_one, pow_zero, mul_one,
      halfLineHeatKernel_def]
    have hexp_eq : -((x / σ) ^ 2 / 2) = -x ^ 2 / (4 * ε * r) := by
      rw [div_pow, hσ_sq]; field_simp [hε.ne', hr.ne']; ring
    have hsqrt_eq : Real.sqrt (2 * Real.pi) * σ = Real.sqrt (4 * Real.pi * ε * r) := by
      dsimp only [σ]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hexp_eq, ← hsqrt_eq, mul_inv_rev]
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [σ]; field_simp [h2pi_ne, hσ_pos.ne', hε.ne', hr.ne']
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ∫ r in δ..t, x * clampedKernelTerm ε 1 0 x r)
      (𝓝[Ioo 0 t] 0) (𝓝 (∫ r in (0 : ℝ)..t, x * clampedKernelTerm ε 1 0 x r)) := by
    have hprim : Continuous (fun δ : ℝ ↦ ∫ r in (0 : ℝ)..δ, x * clampedKernelTerm ε 1 0 x r) :=
      continuous_iff_continuousAt.mpr fun δ ↦
        (hcont_k.integral_hasStrictDerivAt 0 δ).hasDerivAt.continuousAt
    rw [show (fun δ : ℝ ↦ ∫ r in δ..t, x * clampedKernelTerm ε 1 0 x r) = fun δ ↦
        (∫ r in (0 : ℝ)..t, x * clampedKernelTerm ε 1 0 x r) -
          ∫ r in (0 : ℝ)..δ, x * clampedKernelTerm ε 1 0 x r from funext fun δ ↦ by
      rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hcont_k.intervalIntegrable 0 δ) (hcont_k.intervalIntegrable δ t)]]
    have hc : Tendsto (fun δ : ℝ ↦ (∫ r in (0 : ℝ)..t, x * clampedKernelTerm ε 1 0 x r) -
        ∫ r in (0 : ℝ)..δ, x * clampedKernelTerm ε 1 0 x r) (𝓝 (0 : ℝ))
        (𝓝 (∫ r in (0 : ℝ)..t, x * clampedKernelTerm ε 1 0 x r)) := by
      simpa using tendsto_const_nhds.sub (hprim.continuousAt.tendsto (x := (0 : ℝ)))
    exact hc.mono_left nhdsWithin_le_nhds
  have hlim_q : Tendsto (fun δ : ℝ ↦ 2 * gaussianQ (x / Real.sqrt (2 * ε * t)) -
      2 * gaussianQ (x / Real.sqrt (2 * ε * δ)))
      (𝓝[Ioo 0 t] 0) (𝓝 (2 * gaussianQ (x / Real.sqrt (2 * ε * t)))) := by
    have h_sqrt0 : Tendsto (fun δ : ℝ ↦ Real.sqrt (2 * ε * δ)) (𝓝[Ioo 0 t] 0) (𝓝[>] 0) := by
      have hc : Continuous (fun δ : ℝ ↦ Real.sqrt (2 * ε * δ)) :=
        Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have h0 : Tendsto (fun δ : ℝ ↦ Real.sqrt (2 * ε * δ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, Real.sqrt_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Real.sqrt_pos.mpr (mul_pos (by positivity) hδ.1)
    have hq0 := tendsto_gaussianQ_atTop.comp
      (((Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero).comp h_sqrt0).congr
        fun δ ↦ (div_eq_mul_inv x _).symm)
    simpa using tendsto_const_nhds.sub (hq0.const_mul 2)
  have h_ev : (fun δ : ℝ ↦ ∫ r in δ..t, x * clampedKernelTerm ε 1 0 x r) =ᶠ[𝓝[Ioo 0 t] 0]
      fun δ : ℝ ↦ 2 * gaussianQ (x / Real.sqrt (2 * ε * t)) -
        2 * gaussianQ (x / Real.sqrt (2 * ε * δ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ ⟨_, hδt⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv_F r (by linarith [(Set.uIcc_of_le hδt.le ▸ hr).1]))
      (hcont_k.intervalIntegrable δ t)
  have : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := nhdsWithin_Ioo_eq_nhdsGT ht ▸ inferInstance
  exact tendsto_nhds_unique (hlim_lhs.congr' h_ev) hlim_q

theorem tendsto_dirichletLayer_at_zero {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) :
    Tendsto (fun x : ℝ ↦ ∫ s in (0 : ℝ)..t₀,
        (x / (t₀ - s)) * halfLineHeatKernel ε x (t₀ - s) * h s)
      (𝓝[>] 0) (𝓝 (h t₀)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
    Metric.continuousWithinAt_iff.mp (hh t₀ ht₀.le) (η / 3) (by positivity)
  let δ := min (t₀ / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have ht₀_δ : 0 < t₀ - δ := by dsimp [δ]; linarith [min_le_left (t₀ / 2) (δ₁ / 2)]
  have hQ_lim :
      Tendsto (fun x : ℝ ↦ 2 * gaussianQ (x / Real.sqrt (2 * ε * t₀))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ x / Real.sqrt (2 * ε * t₀)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_id.div_const (Real.sqrt (2 * ε * t₀))).continuousAt.tendsto
        (x := (0 : ℝ))
    have hq := (continuous_gaussianQ.continuousAt.tendsto.comp h0).const_mul 2
    rw [gaussianQ_zero] at hq; norm_num at hq; exact hq.mono_left nhdsWithin_le_nhds
  have h_ev1 : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |h t₀| * |2 * gaussianQ (x / Real.sqrt (2 * ε * t₀)) - 1| < η / 3 :=
    (by simpa using ((hQ_lim.sub_const 1).abs).const_mul |h t₀| :
      Tendsto (fun x ↦ |h t₀| * |2 * gaussianQ (x / Real.sqrt (2 * ε * t₀)) - 1|)
        (𝓝[>] 0) (𝓝 0)).eventually (gt_mem_nhds (by positivity : 0 < η / 3))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₀.le)
    ((hh.norm).mono Icc_subset_Ici_self)
  let M_h := ‖h s₀‖ + |h t₀|
  let C_tail := t₀ * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ * M_h
  have h_ev2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * C_tail < η / 3 := by
    have hc2 : Continuous (fun x : ℝ ↦ x * C_tail) := continuous_id.mul continuous_const
    exact ((by simpa using hc2.continuousAt.tendsto (x := (0 : ℝ)) :
      Tendsto (fun x : ℝ ↦ x * C_tail) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity : 0 < η / 3))
  filter_upwards [self_mem_nhdsWithin, h_ev1, h_ev2] with x hx hx1 hx2
  have hx_pos : 0 < x := hx
  rw [Real.dist_eq]
  let K : ℝ → ℝ := fun s ↦ (x / (t₀ - s)) * halfLineHeatKernel ε x (t₀ - s)
  have hK_cont : ContinuousOn K (Icc 0 t₀) :=
    ((continuous_const (y := x)).continuousOn.mul
      ((clampedKernelTerm_contDiffOn hε 0 1 0).continuousOn.comp
        (continuous_const.prodMk ((continuous_const (y := t₀)).sub continuous_id)).continuousOn
        fun s _ ↦ ⟨hx, mem_univ _⟩)).congr fun s ⟨_, hst⟩ ↦ by
      rcases eq_or_lt_of_le hst with rfl | hlt
      · simp [K, clampedKernelTerm, halfLineHeatKernel_def]
      · simp [K, clampedKernelTerm, sub_pos.mpr hlt]; ring
  have hK_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t₀ → IntervalIntegrable K volume a b :=
    fun a b ha hab hb ↦
    (hK_cont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hK_diff_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t₀ →
      IntervalIntegrable (fun s ↦ K s * (h s - h t₀)) volume a b := fun a b ha hab hb ↦ by
    rw [show (fun s ↦ K s * (h s - h t₀)) = fun s ↦ K s * h s - K s * h t₀ from
      funext fun s ↦ by ring]
    exact (((hK_cont.mul (hh.mono Icc_subset_Ici_self)).mono
      (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable).sub
      ((hK_int a b ha hab hb).mul_const (h t₀))
  have h_int_K := integral_x_div_t_mul_halfLineHeatKernel hε hx ht₀
  have hQ_le1 : 2 * gaussianQ (x / Real.sqrt (2 * ε * t₀)) ≤ 1 := by
    have hq := antitone_gaussianQ (div_nonneg hx_pos.le (Real.sqrt_nonneg (2 * ε * t₀)))
    rw [gaussianQ_zero] at hq; linarith
  have h_eq1 : (∫ s in (0 : ℝ)..t₀, K s * h s) - h t₀ =
      h t₀ * ((∫ s in (0 : ℝ)..t₀, K s) - 1) +
        ((∫ s in (0 : ℝ)..(t₀ - δ), K s * (h s - h t₀)) +
          ∫ s in (t₀ - δ)..t₀, K s * (h s - h t₀)) := by
    have hKh_int : IntervalIntegrable (fun s ↦ K s * h s) volume 0 t₀ :=
      ((hK_cont.mul (hh.mono Icc_subset_Ici_self)).mono
        (by rw [uIcc_of_le ht₀.le])).intervalIntegrable
    have hsub : (∫ s in (0 : ℝ)..t₀, K s * (h s - h t₀)) =
        (∫ s in (0 : ℝ)..t₀, K s * h s) - h t₀ * (∫ s in (0 : ℝ)..t₀, K s) := by
      rw [show (fun s ↦ K s * (h s - h t₀)) = fun s ↦ K s * h s - h t₀ * K s from
        funext fun s ↦ by ring,
        intervalIntegral.integral_sub hKh_int ((hK_int 0 t₀ le_rfl ht₀.le le_rfl).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hK_diff_int 0 (t₀ - δ) le_rfl ht₀_δ.le (by linarith))
      (hK_diff_int (t₀ - δ) t₀ ht₀_δ.le (by linarith) le_rfl)] at hsub
    linarith
  have h_t1 : |h t₀ * ((∫ s in (0 : ℝ)..t₀, K s) - 1)| < η / 3 := by
    rwa [abs_mul, show (∫ s in (0 : ℝ)..t₀, K s) =
      2 * gaussianQ (x / Real.sqrt (2 * ε * t₀)) from h_int_K]
  have h_t2 : |∫ s in (t₀ - δ)..t₀, K s * (h s - h t₀)| ≤ η / 3 := by
    have hle1 : |∫ s in (t₀ - δ)..t₀, K s * (h s - h t₀)| ≤ ∫ s in (t₀ - δ)..t₀, K s * (η / 3) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith)
          (hK_diff_int (t₀ - δ) t₀ ht₀_δ.le (by linarith) le_rfl).norm
          ((hK_int (t₀ - δ) t₀ ht₀_δ.le (by linarith) le_rfl).mul_const _) fun s ⟨hs1, hs2⟩ ↦ ?_)
      have hK_nn : 0 ≤ K s := by
        rcases eq_or_lt_of_le hs2 with rfl | _
        · simp [K, halfLineHeatKernel_def]
        · exact mul_nonneg (div_nonneg hx.le (sub_nonneg.mpr hs2))
            (halfLineHeatKernel_nonneg hε.le (sub_nonneg.mpr hs2) x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      have hdist : dist s t₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right (t₀ / 2) (δ₁ / 2)]
      have hhs := hδ₁_sub (mem_Ici.mpr (le_trans ht₀_δ.le hs1)) hdist
      rw [Real.dist_eq] at hhs
      exact mul_le_mul_of_nonneg_left hhs.le hK_nn
    have hle2 : ∫ s in (t₀ - δ)..t₀, K s * (η / 3) ≤ (η / 3) * (∫ s in (0 : ℝ)..t₀, K s) := by
      rw [intervalIntegral.integral_mul_const, mul_comm _ (η / 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hK_int 0 (t₀ - δ) le_rfl ht₀_δ.le (by linarith))
        (hK_int (t₀ - δ) t₀ ht₀_δ.le (by linarith) le_rfl)]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht₀_δ.le fun s ⟨_, _⟩ ↦
        mul_nonneg (div_nonneg hx.le (by linarith))
          (halfLineHeatKernel_nonneg hε.le (by linarith) x))
    calc _ ≤ (η / 3) * (∫ s in (0 : ℝ)..t₀, K s) := hle1.trans hle2
      _ = (η / 3) * (2 * gaussianQ (x / Real.sqrt (2 * ε * t₀))) := by rw [h_int_K]
      _ ≤ (η / 3) * 1 := mul_le_mul_of_nonneg_left hQ_le1 (by positivity)
      _ = η / 3 := mul_one _
  have h_t3 : |∫ s in (0 : ℝ)..(t₀ - δ), K s * (h s - h t₀)| < η / 3 := by
    have hle1 : |∫ s in (0 : ℝ)..(t₀ - δ), K s * (h s - h t₀)| ≤
        ∫ s in (0 : ℝ)..(t₀ - δ), x * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ * M_h := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht₀_δ.le).trans
        (intervalIntegral.integral_mono_on ht₀_δ.le
          (hK_diff_int 0 (t₀ - δ) le_rfl ht₀_δ.le (by linarith)).norm
          intervalIntegrable_const fun s ⟨hs1, hs2⟩ ↦ ?_)
      have hts_ge : δ ≤ t₀ - s := by linarith
      have hts_pos : 0 < t₀ - s := lt_of_lt_of_le hδ hts_ge
      have hK_nn : 0 ≤ K s := mul_nonneg (div_nonneg hx.le hts_pos.le)
        (halfLineHeatKernel_nonneg hε.le hts_pos.le x)
      have hK_le : K s ≤ x * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ := by
        dsimp only [K]; rw [halfLineHeatKernel_def, div_eq_mul_inv]
        have h1 : (t₀ - s)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ hts_pos hδ).mpr hts_ge
        have h2 : (Real.sqrt (4 * Real.pi * ε * (t₀ - s)))⁻¹ ≤
            (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ := (inv_le_inv₀ (Real.sqrt_pos.mpr
              (by positivity)) (Real.sqrt_pos.mpr (by positivity))).mpr
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hts_ge (by positivity)))
        have h3 : Real.exp (-x ^ 2 / (4 * ε * (t₀ - s))) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hx.le) (mul_le_mul h2 h3
          (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul hK_le ((abs_sub _ _).trans (add_le_add (hs₀ ⟨hs1, by linarith⟩) le_rfl))
        (abs_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
    have hle2 : (t₀ - δ) * (x * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ * M_h) ≤ x * C_tail :=
      (mul_le_mul_of_nonneg_right (show t₀ - δ ≤ t₀ by linarith) (by positivity)).trans_eq
        (by dsimp only [C_tail]; ring)
    exact lt_of_le_of_lt (hle1.trans hle2) hx2
  rw [h_eq1]
  calc _ ≤ |h t₀ * ((∫ s in (0 : ℝ)..t₀, K s) - 1)| +
        (|∫ s in (0 : ℝ)..(t₀ - δ), K s * (h s - h t₀)| +
          |∫ s in (t₀ - δ)..t₀, K s * (h s - h t₀)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < η / 3 + (η / 3 + η / 3) := add_lt_add h_t1 (add_lt_add_of_lt_of_le h_t3 h_t2)
    _ = η := by ring

end Papers.arxiv_2408_08748
