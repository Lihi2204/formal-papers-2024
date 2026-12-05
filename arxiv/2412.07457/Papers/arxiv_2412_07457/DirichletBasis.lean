module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian L Burrows, "Solutions of
   time-dependent Schrodinger equations for model non-Hermitian quantum mechanical systems",
   arXiv:2412.07457 (v1), https://arxiv.org/abs/2412.07457. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Dirichlet Orthonormal Basis and Galerkin Matrix on `(-T/2, T/2)`

This module formalizes the Hilbert space, Dirichlet trigonometric basis, completeness, and exact
Galerkin matrix elements for the PT-symmetric confined operator `H = -d²/dx² + i μ x` on
`(-T/2, T/2)` from Section 3 (equations (16)–(20)) of Burrows (`arXiv:2412.07457v1`).

All results are proved under standard Lean axioms, including the counterexample showing
that off-diagonal Galerkin matrix elements of opposite parity need not vanish away from adjacent
`(2n - 1, 2n)` pairs (e.g., mode `1` vs mode `4` at indices `(0, 3)`).
-/

public section

namespace Papers.arxiv_2412_07457

open MeasureTheory Set intervalIntegral
open scoped Real InnerProductSpace Matrix

/-! ### Normalized Hilbert space on `(-T/2, T/2)` -/

/-- Normalized Lebesgue measure on `(-T/2, T/2]` matching
`⟨χ₁ | χ₂⟩ = (1 / T) ∫_{-T/2}^{T/2} χ₁(x)* χ₂(x) dx`. -/
noncomputable def dirichletMeasure (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))

theorem dirichletMeasure_def (T : ℝ) :
    dirichletMeasure T =
      (ENNReal.ofReal T)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2)) := by rfl

@[simp]
theorem dirichletMeasure_apply (T : ℝ) (s : Set ℝ) :
    dirichletMeasure T s =
      (ENNReal.ofReal T)⁻¹ * MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2)) s := by
  simp [dirichletMeasure_def]

theorem isFiniteMeasure_dirichletMeasure (T : ℝ) : IsFiniteMeasure (dirichletMeasure T) := by
  refine ⟨?_⟩
  by_cases hT : 0 < T
  · rw [dirichletMeasure_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      show T / 2 - -T / 2 = T by ring,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top
  · rw [dirichletMeasure_apply, Set.Ioc_eq_empty_of_le (by linarith : T / 2 ≤ -T / 2)]; simp

theorem dirichletMeasure_univ {T : ℝ} (hT : 0 < T) : dirichletMeasure T Set.univ = 1 := by
  rw [dirichletMeasure_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    show T / 2 - -T / 2 = T by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_dirichletMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (dirichletMeasure T) :=
  ⟨dirichletMeasure_univ hT⟩

theorem continuousOn_memLp_dirichletMeasure {T : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-T / 2) (T / 2))) :
    MemLp f 2 (dirichletMeasure T) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hfin :
        IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))) :=
      isFiniteMeasure_restrict.2 (by simp)
    have hmeas :
        AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))) :=
      (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2)), ‖f x‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Set.Ioc_subset_Icc_self hx)
    rw [dirichletMeasure_def]
    exact (MemLp.of_bound hmeas C hae).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hT).ne')
  · have hzero : dirichletMeasure T = 0 := by
      ext s; rw [dirichletMeasure_apply, Set.Ioc_eq_empty_of_le (by linarith)]; simp
    rw [hzero]
    exact MeasureTheory.memLp_measure_zero

theorem continuous_memLp_dirichletMeasure {T : ℝ} (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (dirichletMeasure T) :=
  continuousOn_memLp_dirichletMeasure hf.continuousOn

theorem memLp_toLp_inner_eq {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (dirichletMeasure T)) (hg : MemLp g 2 (dirichletMeasure T)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ =
      (1 / (T : ℂ)) * ∫ x in (-T / 2)..(T / 2), starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪(hf.toLp f) x, (hg.toLp g) x⟫_ℂ) =ᵐ[dirichletMeasure T]
      (fun x ↦ starRingEnd ℂ (f x) * g x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply']
  rw [integral_congr_ae hcongr, dirichletMeasure_def, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
    ← intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2), Complex.real_smul]
  push_cast; ring

theorem continuous_toLp_inner_eq {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪(continuous_memLp_dirichletMeasure (T := T) f hf).toLp f,
      (continuous_memLp_dirichletMeasure (T := T) g hg).toLp g⟫_ℂ =
      (1 / (T : ℂ)) * ∫ x in (-T / 2)..(T / 2), starRingEnd ℂ (f x) * g x :=
  memLp_toLp_inner_eq hT _ _

/-- Dirichlet endpoint vanishing predicate on `[-T/2, T/2]`. -/
def HasDirichletBoundary (T : ℝ) (f : ℝ → ℂ) : Prop :=
  f (-T / 2) = 0 ∧ f (T / 2) = 0

theorem hasDirichletBoundary_def (T : ℝ) (f : ℝ → ℂ) :
    HasDirichletBoundary T f = (f (-T / 2) = 0 ∧ f (T / 2) = 0) := by rfl

@[simp]
theorem hasDirichletBoundary_iff (T : ℝ) (f : ℝ → ℂ) :
    HasDirichletBoundary T f ↔ f (-T / 2) = 0 ∧ f (T / 2) = 0 := by
  rw [hasDirichletBoundary_def]

/-- The constant function `1` viewed in `Lp ℂ 2 (dirichletMeasure T)`. -/
noncomputable def constOneLp (T : ℝ) : MeasureTheory.Lp ℂ 2 (dirichletMeasure T) :=
  (continuous_memLp_dirichletMeasure (fun _ ↦ (1 : ℂ)) continuous_const).toLp (fun _ ↦ (1 : ℂ))

theorem constOneLp_def (T : ℝ) :
    constOneLp T =
      (continuous_memLp_dirichletMeasure (fun _ ↦ (1 : ℂ)) continuous_const).toLp
        (fun _ ↦ (1 : ℂ)) := by rfl

theorem inner_constOneLp_self {T : ℝ} (hT : 0 < T) : ⟪constOneLp T, constOneLp T⟫_ℂ = 1 := by
  rw [constOneLp_def, continuous_toLp_inner_eq hT continuous_const continuous_const]
  simp only [map_one, one_mul, intervalIntegral.integral_const, Complex.real_smul]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  field_simp [hTc]; ring

theorem norm_constOneLp {T : ℝ} (hT : 0 < T) : ‖constOneLp T‖ = 1 := by
  have hsq : ‖constOneLp T‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (inner_constOneLp_self hT)
    rw [inner_self_eq_norm_sq_to_K] at hre
    norm_cast at hre
  nlinarith [norm_nonneg (constOneLp T)]

theorem const_one_not_hasDirichletBoundary (T : ℝ) :
    ¬ HasDirichletBoundary T (fun _ ↦ (1 : ℂ)) := by simp

/-! ### Dirichlet trigonometric modes -/

/-- Unnormalized `k`-th Dirichlet mode on `[-T/2, T/2]` (`k ≥ 1`): cosine for odd `k` and sine for
even `k`. -/
noncomputable def dirichletMode (T : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if Odd k then Real.cos (k * Real.pi * x / T) else Real.sin (k * Real.pi * x / T)

theorem dirichletMode_def (T : ℝ) (k : ℕ) :
    dirichletMode T k = fun x ↦
      if Odd k then Real.cos (k * Real.pi * x / T) else Real.sin (k * Real.pi * x / T) := by rfl

@[simp]
theorem dirichletMode_apply (T : ℝ) (k : ℕ) (x : ℝ) :
    dirichletMode T k x =
      if Odd k then Real.cos (k * Real.pi * x / T) else Real.sin (k * Real.pi * x / T) := by
  rw [dirichletMode_def]

theorem dirichletMode_of_odd {T : ℝ} {k : ℕ} (hk : Odd k) (x : ℝ) :
    dirichletMode T k x = Real.cos (k * Real.pi * x / T) := by simp [hk]

theorem dirichletMode_of_even {T : ℝ} {k : ℕ} (hk : Even k) (x : ℝ) :
    dirichletMode T k x = Real.sin (k * Real.pi * x / T) := by
  simp [Nat.not_odd_iff_even.mpr hk]

/-- Normalized `k`-th Dirichlet mode on `[-T/2, T/2]`, scaled by `√2` for unit `L²` norm. -/
noncomputable def normDirichletMode (T : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * dirichletMode T k x

theorem normDirichletMode_def (T : ℝ) (k : ℕ) :
    normDirichletMode T k = fun x ↦ Real.sqrt 2 * dirichletMode T k x := by rfl

@[simp]
theorem normDirichletMode_apply (T : ℝ) (k : ℕ) (x : ℝ) :
    normDirichletMode T k x = Real.sqrt 2 * dirichletMode T k x := by
  rw [normDirichletMode_def]

theorem continuous_dirichletMode (T : ℝ) (k : ℕ) : Continuous (dirichletMode T k) := by
  rw [dirichletMode_def]; by_cases hk : Odd k <;> simp only [hk, ↓reduceIte] <;> fun_prop

theorem continuous_normDirichletMode (T : ℝ) (k : ℕ) : Continuous (normDirichletMode T k) :=
  continuous_const.mul (continuous_dirichletMode T k)

theorem dirichletMode_pos_half {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    dirichletMode T k (T / 2) = 0 := by
  by_cases hk : Odd k
  · obtain ⟨m, rfl⟩ := hk
    rw [dirichletMode_of_odd ⟨m, rfl⟩,
      show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (T / 2) / T =
        ((m : ℤ) : ℝ) * Real.pi + Real.pi / 2 by push_cast; field_simp [hT],
      Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hk
    rw [dirichletMode_of_even (Nat.not_odd_iff_even.mp hk), hm,
      show ((m + m : ℕ) : ℝ) * Real.pi * (T / 2) / T = ((m : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hT]; ring,
      Real.sin_int_mul_pi]

theorem dirichletMode_neg_half {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    dirichletMode T k (-T / 2) = 0 := by
  have hneg : (k : ℝ) * Real.pi * (-T / 2) / T = -((k : ℝ) * Real.pi * (T / 2) / T) := by ring
  by_cases hk : Odd k
  · have hp := dirichletMode_pos_half hT k
    rw [dirichletMode_of_odd hk] at hp ⊢
    rw [hneg, Real.cos_neg, hp]
  · have hev := Nat.not_odd_iff_even.mp hk
    have hp := dirichletMode_pos_half hT k
    rw [dirichletMode_of_even hev] at hp ⊢
    rw [hneg, Real.sin_neg, hp, neg_zero]

theorem normDirichletMode_hasDirichletBoundary {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    HasDirichletBoundary T (fun x ↦ (normDirichletMode T k x : ℂ)) := by
  simp only [hasDirichletBoundary_iff, normDirichletMode_apply, dirichletMode_neg_half hT k,
    dirichletMode_pos_half hT k, mul_zero, Complex.ofReal_zero, and_self]

theorem normDirichletMode_sq_endpoints {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    (normDirichletMode T k (-T / 2)) ^ 2 = 0 ∧ (normDirichletMode T k (T / 2)) ^ 2 = 0 := by
  simp only [normDirichletMode_apply, dirichletMode_neg_half hT k, dirichletMode_pos_half hT k,
    mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, and_self]

theorem dirichletMode_neg_eq (T : ℝ) (k : ℕ) (x : ℝ) :
    dirichletMode T k (-x) = if Odd k then dirichletMode T k x else -dirichletMode T k x := by
  by_cases hk : Odd k <;> simp [hk, mul_neg, neg_div]

theorem dirichletMode_eq_mul_sin_shift {T : ℝ} (hT : T ≠ 0) (k : ℕ) (x : ℝ) :
    dirichletMode T k x =
      (-1 : ℝ) ^ (k / 2) *
        Real.sin ((k : ℝ) * Real.pi * (x - (-T / 2)) / (T / 2 - (-T / 2))) := by
  rw [show (k : ℝ) * Real.pi * (x - (-T / 2)) / (T / 2 - (-T / 2)) =
      (k : ℝ) * Real.pi * x / T + (k : ℝ) * Real.pi / 2 by field_simp [hT]; ring]
  by_cases hk : Odd k
  · obtain ⟨m, rfl⟩ := hk
    rw [show (2 * m + 1) / 2 = m by omega, dirichletMode_of_odd ⟨m, rfl⟩,
      show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * x / T + ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 =
        (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x / T + Real.pi / 2) + ((m : ℤ) : ℝ) * Real.pi by
        push_cast; ring,
      Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, Real.sin_add_pi_div_two]
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m : ℤ) = 1 := by
      rw [← zpow_natCast (-1 : ℝ) m, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    linear_combination -Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x / T) * hpow
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hk
    rw [show k / 2 = m by omega, dirichletMode_of_even (Nat.not_odd_iff_even.mp hk), hm,
      show ((m + m : ℕ) : ℝ) * Real.pi * x / T + ((m + m : ℕ) : ℝ) * Real.pi / 2 =
        ((m + m : ℕ) : ℝ) * Real.pi * x / T + ((m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m : ℤ) = 1 := by
      rw [← zpow_natCast (-1 : ℝ) m, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    linear_combination -Real.sin (((m + m : ℕ) : ℝ) * Real.pi * x / T) * hpow

theorem hasDerivAt_dirichletMode (T : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (dirichletMode T k)
      (if Odd k then -((k : ℝ) * Real.pi / T) * Real.sin ((k : ℝ) * Real.pi * x / T)
        else ((k : ℝ) * Real.pi / T) * Real.cos ((k : ℝ) * Real.pi * x / T)) x := by
  have hlin : HasDerivAt (fun y ↦ (k : ℝ) * Real.pi * y / T) ((k : ℝ) * Real.pi / T) x :=
    (((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi / T)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)).congr_deriv (by ring)
  by_cases hk : Odd k
  · simp only [hk, ↓reduceIte]
    rw [show dirichletMode T k = fun y ↦ Real.cos ((k : ℝ) * Real.pi * y / T) from
      funext (dirichletMode_of_odd hk)]
    simpa [mul_comm, mul_assoc, neg_mul] using hlin.cos
  · simp only [hk, ↓reduceIte]
    rw [show dirichletMode T k = fun y ↦ Real.sin ((k : ℝ) * Real.pi * y / T) from
      funext (dirichletMode_of_even (Nat.not_odd_iff_even.mp hk))]
    simpa [mul_comm] using hlin.sin

theorem deriv_dirichletMode (T : ℝ) (k : ℕ) :
    deriv (dirichletMode T k) = fun x ↦
      if Odd k then -((k : ℝ) * Real.pi / T) * Real.sin ((k : ℝ) * Real.pi * x / T)
      else ((k : ℝ) * Real.pi / T) * Real.cos ((k : ℝ) * Real.pi * x / T) :=
  funext fun x ↦ (hasDerivAt_dirichletMode T k x).deriv

theorem hasDerivAt_deriv_dirichletMode (T : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (dirichletMode T k))
      (-((k : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2) * dirichletMode T k x) x := by
  rw [deriv_dirichletMode]
  have hlin : HasDerivAt (fun y ↦ (k : ℝ) * Real.pi * y / T) ((k : ℝ) * Real.pi / T) x :=
    (((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi / T)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)).congr_deriv (by ring)
  by_cases hk : Odd k
  · rw [show (fun y ↦ if Odd k then -((k : ℝ) * Real.pi / T) *
        Real.sin ((k : ℝ) * Real.pi * y / T) else _) =
        fun y ↦ -((k : ℝ) * Real.pi / T) * Real.sin ((k : ℝ) * Real.pi * y / T) from
        funext fun y ↦ by simp [hk], dirichletMode_of_odd hk]
    exact ((hlin.sin).const_mul (-((k : ℝ) * Real.pi / T))).congr_deriv (by ring)
  · rw [show (fun y ↦ if Odd k then _ else ((k : ℝ) * Real.pi / T) *
        Real.cos ((k : ℝ) * Real.pi * y / T)) =
        fun y ↦ ((k : ℝ) * Real.pi / T) * Real.cos ((k : ℝ) * Real.pi * y / T) from
        funext fun y ↦ by simp [hk], dirichletMode_of_even (Nat.not_odd_iff_even.mp hk)]
    exact ((hlin.cos).const_mul ((k : ℝ) * Real.pi / T)).congr_deriv (by ring)

theorem neg_deriv_deriv_dirichletMode (T : ℝ) (k : ℕ) (x : ℝ) :
    -deriv (deriv (dirichletMode T k)) x =
      ((k : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2) * dirichletMode T k x := by
  rw [(hasDerivAt_deriv_dirichletMode T k x).deriv]; ring

theorem normDirichletMode_deriv_ne_zero_endpoints {T : ℝ} (hT : T ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    deriv (normDirichletMode T k) (-T / 2) ≠ 0 ∧
      deriv (normDirichletMode T k) (T / 2) ≠ 0 := by
  have hc0 : (k : ℝ) * Real.pi / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero) hT
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hderiv (x : ℝ) :
      deriv (normDirichletMode T k) x = Real.sqrt 2 * deriv (dirichletMode T k) x := by
    have hd : HasDerivAt (normDirichletMode T k)
        (Real.sqrt 2 * deriv (dirichletMode T k) x) x := by
      rw [normDirichletMode_def, (hasDerivAt_dirichletMode T k x).deriv]
      exact (hasDerivAt_dirichletMode T k x).const_mul (Real.sqrt 2)
    exact hd.deriv
  rw [hderiv, hderiv, deriv_dirichletMode]
  by_cases hodd : Odd k
  · obtain ⟨m, rfl⟩ := hodd
    have hkodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hsinPos : |Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (T / 2) / T)| = 1 := by
      rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (T / 2) / T =
          ((m : ℤ) : ℝ) * Real.pi + Real.pi / 2 by push_cast; field_simp [hT],
        Real.sin_add_pi_div_two, Real.abs_cos_int_mul_pi]
    have hsinNeg : |Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (-T / 2) / T)| = 1 := by
      rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (-T / 2) / T =
        -(((2 * m + 1 : ℕ) : ℝ) * Real.pi * (T / 2) / T) by ring, Real.sin_neg, abs_neg, hsinPos]
    simp only [hkodd, ↓reduceIte]
    exact ⟨mul_ne_zero hsqrt (mul_ne_zero (neg_ne_zero.mpr hc0)
        fun hz ↦ by rw [hz, abs_zero] at hsinNeg; norm_num at hsinNeg),
      mul_ne_zero hsqrt (mul_ne_zero (neg_ne_zero.mpr hc0)
        fun hz ↦ by rw [hz, abs_zero] at hsinPos; norm_num at hsinPos)⟩
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
    have hcosPos : |Real.cos ((k : ℝ) * Real.pi * (T / 2) / T)| = 1 := by
      rw [show (k : ℝ) * Real.pi * (T / 2) / T = ((m : ℤ) : ℝ) * Real.pi by
        rw [hm]; push_cast; field_simp [hT]; ring, Real.abs_cos_int_mul_pi]
    have hcosNeg : |Real.cos ((k : ℝ) * Real.pi * (-T / 2) / T)| = 1 := by
      rw [show (k : ℝ) * Real.pi * (-T / 2) / T = -((k : ℝ) * Real.pi * (T / 2) / T) by ring,
        Real.cos_neg, hcosPos]
    simp only [hodd, ↓reduceIte]
    exact ⟨mul_ne_zero hsqrt (mul_ne_zero hc0
        fun hz ↦ by rw [hz, abs_zero] at hcosNeg; norm_num at hcosNeg),
      mul_ne_zero hsqrt (mul_ne_zero hc0
        fun hz ↦ by rw [hz, abs_zero] at hcosPos; norm_num at hcosPos)⟩

theorem neg_deriv_deriv_complex_normDirichletMode (T : ℝ) (k : ℕ) (x : ℝ) :
    -deriv (deriv (fun y ↦ (normDirichletMode T k y : ℂ))) x =
      (((k : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) * (normDirichletMode T k x : ℂ) := by
  have hd1 (y : ℝ) : HasDerivAt (fun z ↦ (normDirichletMode T k z : ℂ))
      ((Real.sqrt 2 * deriv (dirichletMode T k) y : ℝ) : ℂ) y := by
    rw [normDirichletMode_def, (hasDerivAt_dirichletMode T k y).deriv]
    exact ((hasDerivAt_dirichletMode T k y).const_mul (Real.sqrt 2)).ofReal_comp
  have hd2r : HasDerivAt (fun y ↦ Real.sqrt 2 * deriv (dirichletMode T k) y)
      (Real.sqrt 2 * (-((k : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2) * dirichletMode T k x)) x :=
    (hasDerivAt_deriv_dirichletMode T k x).const_mul (Real.sqrt 2)
  rw [show deriv (fun z ↦ (normDirichletMode T k z : ℂ)) =
      fun y ↦ ((Real.sqrt 2 * deriv (dirichletMode T k) y : ℝ) : ℂ) from
      funext fun y ↦ (hd1 y).deriv, hd2r.ofReal_comp.deriv]
  push_cast; simp only [normDirichletMode_apply]; push_cast; ring

/-! ### Orthogonality, orthonormal basis, and completeness -/

private theorem intervalIntegral_eq_zero_of_odd {f : ℝ → ℝ} (a : ℝ)
    (hf : ∀ x, f (-x) = -f x) : ∫ x in (-a / 2)..(a / 2), f x = 0 := by
  have h1 : ∫ x in (-a / 2)..(a / 2), f (-x) = ∫ x in (-a / 2)..(a / 2), f x := by
    simp [neg_div]
  have h2 : ∫ x in (-a / 2)..(a / 2), f (-x) = -∫ x in (-a / 2)..(a / 2), f x := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private theorem integral_cos_even_mul_pi {T : ℝ} (hT : T ≠ 0) (m : ℤ) :
    ∫ x in (-T / 2)..(T / 2), Real.cos (((2 * m : ℤ) : ℝ) * Real.pi * x / T) =
      if m = 0 then T else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]; ring
  · set α : ℝ := ((2 * m : ℤ) : ℝ) * Real.pi / T
    have hα : α ≠ 0 := div_ne_zero
      (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero) hT
    have hd : ∀ x ∈ Set.uIcc (-T / 2) (T / 2),
        HasDerivAt (fun y ↦ Real.sin (α * y) / α) (Real.cos (α * x)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y ↦ α * y) α x := by simpa using (hasDerivAt_id x).const_mul α
      exact (hlin.sin.div_const α).congr_deriv (by field_simp [hα])
    rw [show (fun x ↦ Real.cos (((2 * m : ℤ) : ℝ) * Real.pi * x / T)) =
          fun x ↦ Real.cos (α * x) from funext fun x ↦ by simp only [α]; ring_nf,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show α * (T / 2) = (m : ℝ) * Real.pi by simp only [α]; push_cast; field_simp [hT],
      show α * (-T / 2) = ((-m : ℤ) : ℝ) * Real.pi by
        simp only [α]; push_cast; field_simp [hT],
      Real.sin_int_mul_pi, Real.sin_int_mul_pi]
    simp [hm]

theorem integral_dirichletMode_mul {T : ℝ} (hT : 0 < T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (1 / T) * ∫ x in (-T / 2)..(T / 2), dirichletMode T j x * dirichletMode T k x =
      if j = k then 1 / 2 else 0 := by
  have hT0 : T ≠ 0 := hT.ne'
  by_cases hp : Odd j ↔ Odd k
  · by_cases hj_odd : Odd j
    · have hk_odd : Odd k := hp.mp hj_odd
      obtain ⟨a, ha⟩ := hj_odd; obtain ⟨b, hb⟩ := hk_odd; subst ha; subst hb
      have hpt : (fun x ↦ dirichletMode T (2 * a + 1) x * dirichletMode T (2 * b + 1) x) =
          fun x ↦ (1 / 2 : ℝ) * (Real.cos (((2 * ((a : ℤ) - b) : ℤ) : ℝ) * Real.pi * x / T) +
            Real.cos (((2 * ((a : ℤ) + b + 1) : ℤ) : ℝ) * Real.pi * x / T)) := by
        ext x; rw [dirichletMode_of_odd ⟨a, rfl⟩, dirichletMode_of_odd ⟨b, rfl⟩]
        have h2 := Real.two_mul_cos_mul_cos (((2 * a + 1 : ℕ) : ℝ) * Real.pi * x / T)
          (((2 * b + 1 : ℕ) : ℝ) * Real.pi * x / T)
        rw [show ((2 * a + 1 : ℕ) : ℝ) * Real.pi * x / T -
            ((2 * b + 1 : ℕ) : ℝ) * Real.pi * x / T =
            ((2 * ((a : ℤ) - b) : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring,
          show ((2 * a + 1 : ℕ) : ℝ) * Real.pi * x / T +
            ((2 * b + 1 : ℕ) : ℝ) * Real.pi * x / T =
            ((2 * ((a : ℤ) + b + 1) : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring] at h2
        linarith
      have hne0 : (a : ℤ) + (b : ℤ) + 1 ≠ 0 := by omega
      rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_even_mul_pi hT0 ((a : ℤ) - b),
        integral_cos_even_mul_pi hT0 ((a : ℤ) + b + 1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      by_cases hab : a = b
      · subst hab; simp; field_simp
      · have hne1 : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        have hne2 : 2 * a + 1 ≠ 2 * b + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]; simp
    · have heven_j := Nat.not_odd_iff_even.mp hj_odd
      have heven_k := Nat.not_odd_iff_even.mp (mt hp.mpr hj_odd)
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mp heven_j
      obtain ⟨b, hb⟩ := even_iff_two_dvd.mp heven_k
      subst ha; subst hb
      have hpt : (fun x ↦ dirichletMode T (2 * a) x * dirichletMode T (2 * b) x) =
          fun x ↦ (1 / 2 : ℝ) * (Real.cos (((2 * ((a : ℤ) - b) : ℤ) : ℝ) * Real.pi * x / T) -
            Real.cos (((2 * ((a : ℤ) + b) : ℤ) : ℝ) * Real.pi * x / T)) := by
        ext x; rw [dirichletMode_of_even heven_j, dirichletMode_of_even heven_k]
        have h2 := Real.two_mul_sin_mul_sin (((2 * a : ℕ) : ℝ) * Real.pi * x / T)
          (((2 * b : ℕ) : ℝ) * Real.pi * x / T)
        rw [show ((2 * a : ℕ) : ℝ) * Real.pi * x / T - ((2 * b : ℕ) : ℝ) * Real.pi * x / T =
            ((2 * ((a : ℤ) - b) : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring,
          show ((2 * a : ℕ) : ℝ) * Real.pi * x / T + ((2 * b : ℕ) : ℝ) * Real.pi * x / T =
            ((2 * ((a : ℤ) + b) : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring] at h2
        linarith
      have hne0 : (a : ℤ) + (b : ℤ) ≠ 0 := by omega
      rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_even_mul_pi hT0 ((a : ℤ) - b),
        integral_cos_even_mul_pi hT0 ((a : ℤ) + b),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      by_cases hab : a = b
      · subst hab; simp; field_simp
      · have hne1 : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        have hne2 : 2 * a ≠ 2 * b := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]; simp
  · have hjne : j ≠ k := fun h ↦ hp (by simp [h])
    have hodd_prod : ∀ x, dirichletMode T j (-x) * dirichletMode T k (-x) =
        -(dirichletMode T j x * dirichletMode T k x) := fun x ↦ by
      rw [dirichletMode_neg_eq, dirichletMode_neg_eq]
      by_cases hj' : Odd j <;> by_cases hk' : Odd k
      · exact absurd (iff_of_true hj' hk') hp
      · simp [hj', hk']
      · simp [hj', hk']
      · exact absurd (iff_of_false hj' hk') hp
    rw [intervalIntegral_eq_zero_of_odd T hodd_prod, mul_zero]; simp [hjne]

theorem integral_normDirichletMode_mul {T : ℝ} (hT : 0 < T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (1 / T) * ∫ x in (-T / 2)..(T / 2), normDirichletMode T j x * normDirichletMode T k x =
      if j = k then 1 else 0 := by
  have hpt : (fun x ↦ normDirichletMode T j x * normDirichletMode T k x) =
      fun x ↦ 2 * (dirichletMode T j x * dirichletMode T k x) := by
    ext x; simp only [normDirichletMode_apply]
    calc Real.sqrt 2 * dirichletMode T j x * (Real.sqrt 2 * dirichletMode T k x) =
          (Real.sqrt 2 * Real.sqrt 2) * (dirichletMode T j x * dirichletMode T k x) := by ring
      _ = 2 * (dirichletMode T j x * dirichletMode T k x) := by
          rw [Real.mul_self_sqrt (by norm_num)]
  rw [hpt, intervalIntegral.integral_const_mul,
    show (1 / T) * (2 * ∫ x in (-T / 2)..(T / 2), dirichletMode T j x * dirichletMode T k x) =
      2 * ((1 / T) * ∫ x in (-T / 2)..(T / 2), dirichletMode T j x * dirichletMode T k x) by ring,
    integral_dirichletMode_mul hT hj hk]
  split_ifs <;> norm_num

/-- The `k`-th normalized Dirichlet basis vector in `Lp ℂ 2 (dirichletMeasure T)` (`k + 1`). -/
noncomputable def dirichletBasisLp (T : ℝ) (k : ℕ) : MeasureTheory.Lp ℂ 2 (dirichletMeasure T) :=
  (continuous_memLp_dirichletMeasure (fun x ↦ (normDirichletMode T (k + 1) x : ℂ))
    (Complex.continuous_ofReal.comp (continuous_normDirichletMode T (k + 1)))).toLp
    (fun x ↦ (normDirichletMode T (k + 1) x : ℂ))

theorem dirichletBasisLp_def (T : ℝ) (k : ℕ) :
    dirichletBasisLp T k =
      (continuous_memLp_dirichletMeasure (fun x ↦ (normDirichletMode T (k + 1) x : ℂ))
        (Complex.continuous_ofReal.comp (continuous_normDirichletMode T (k + 1)))).toLp
        (fun x ↦ (normDirichletMode T (k + 1) x : ℂ)) := by rfl

theorem dirichletBasisLp_inner {T : ℝ} (hT : 0 < T) (j k : ℕ) :
    ⟪dirichletBasisLp T j, dirichletBasisLp T k⟫_ℂ = if j = k then 1 else 0 := by
  rw [dirichletBasisLp_def, dirichletBasisLp_def, memLp_toLp_inner_eq hT]
  rw [show (fun x ↦ starRingEnd ℂ (normDirichletMode T (j + 1) x : ℂ) *
        (normDirichletMode T (k + 1) x : ℂ)) =
      fun x ↦ ((normDirichletMode T (j + 1) x * normDirichletMode T (k + 1) x : ℝ) : ℂ) from
      funext fun x ↦ by simp only [Complex.conj_ofReal, Complex.ofReal_mul],
    intervalIntegral.integral_ofReal,
    show (1 / (T : ℂ)) * ((∫ x in (-T / 2)..(T / 2),
        normDirichletMode T (j + 1) x * normDirichletMode T (k + 1) x : ℝ) : ℂ) =
      (((1 / T) * ∫ x in (-T / 2)..(T / 2),
        normDirichletMode T (j + 1) x * normDirichletMode T (k + 1) x : ℝ) : ℂ) by push_cast; ring,
    integral_normDirichletMode_mul hT (Nat.succ_le_succ (Nat.zero_le j))
      (Nat.succ_le_succ (Nat.zero_le k))]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

theorem dirichletBasisLp_orthonormal {T : ℝ} (hT : 0 < T) :
    Orthonormal ℂ (dirichletBasisLp T) :=
  orthonormal_iff_ite.mpr (dirichletBasisLp_inner hT)

theorem ae_eq_zero_of_forall_integral_mul_dirichletMode_eq_zero {T : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))))
    (h : ∀ k : ℕ, ∫ x in (-T / 2)..(T / 2), g x * dirichletMode T (k + 1) x = 0) :
    g =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))] 0 := by
  by_cases hT : 0 < T
  · refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (hg.integrable one_le_two) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpt : (fun x ↦ g x * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi *
          (x - (-T / 2)) / (T / 2 - (-T / 2)))) =
        fun x ↦ (-1 : ℝ) ^ ((m + 1) / 2) * (g x * dirichletMode T (m + 1) x) := by
      ext x
      have hs := dirichletMode_eq_mul_sin_shift hT.ne' (m + 1) x
      have hsq : (-1 : ℝ) ^ ((m + 1) / 2) * (-1 : ℝ) ^ ((m + 1) / 2) = 1 := by
        rw [← pow_add, ← two_mul]; simp
      calc g x * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi *
              (x - (-T / 2)) / (T / 2 - (-T / 2))) =
            g x * (((-1 : ℝ) ^ ((m + 1) / 2) * (-1 : ℝ) ^ ((m + 1) / 2)) *
              Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi *
                (x - (-T / 2)) / (T / 2 - (-T / 2)))) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ ((m + 1) / 2) * (g x * dirichletMode T (m + 1) x) := by rw [hs]; ring
    rw [Nat.succ_eq_add_one, hpt, intervalIntegral.integral_const_mul, h m, mul_zero]
  · have hemp : Set.Ioc (-T / 2) (T / 2) = ∅ := Set.Ioc_eq_empty_of_le (by linarith)
    rw [hemp, Measure.restrict_empty]
    simp [Filter.EventuallyEq]

theorem eq_zero_of_forall_inner_dirichletBasisLp_eq_zero {T : ℝ} (hT : 0 < T)
    (f : MeasureTheory.Lp ℂ 2 (dirichletMeasure T))
    (h : ∀ k : ℕ, ⟪dirichletBasisLp T k, f⟫_ℂ = 0) : f = 0 := by
  have hf_mem : MemLp (f : ℝ → ℂ) 2 (dirichletMeasure T) := Lp.memLp f
  have hmeas_eq : ENNReal.ofReal T • dirichletMeasure T =
      MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2)) := by
    rw [dirichletMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top, one_smul]
  have hmem_vol : MemLp (f : ℝ → ℂ) 2 (MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))) :=
    hmeas_eq ▸ hf_mem.smul_measure ENNReal.ofReal_ne_top
  have hint_c (k : ℕ) : ∫ x in (-T / 2)..(T / 2), (dirichletMode T (k + 1) x : ℂ) * f x = 0 := by
    have hk := h k
    rw [← Lp.toLp_coeFn f hf_mem, dirichletBasisLp_def, memLp_toLp_inner_eq hT] at hk
    have hmul : ∫ x in (-T / 2)..(T / 2),
        starRingEnd ℂ (normDirichletMode T (k + 1) x : ℂ) * f x = 0 :=
      (mul_eq_zero.mp hk).resolve_left (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'))
    rw [show (fun x ↦ starRingEnd ℂ (normDirichletMode T (k + 1) x : ℂ) * f x) =
        fun x ↦ (Real.sqrt 2 : ℂ) * ((dirichletMode T (k + 1) x : ℂ) * f x) from
        funext fun x ↦ by
          rw [normDirichletMode_apply, Complex.ofReal_mul, map_mul,
            Complex.conj_ofReal, Complex.conj_ofReal]; ring,
      intervalIntegral.integral_const_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  have hint_prod (k : ℕ) : IntervalIntegrable
      (fun x ↦ (dirichletMode T (k + 1) x : ℂ) * f x) volume (-T / 2) (T / 2) := by
    have hfi : IntervalIntegrable (f : ℝ → ℂ) volume (-T / 2) (T / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact hmem_vol.integrable one_le_two
    exact hfi.continuousOn_mul (Complex.continuous_ofReal.comp
      (continuous_dirichletMode T (k + 1))).continuousOn
  have hae_re := ae_eq_zero_of_forall_integral_mul_dirichletMode_eq_zero
    (Complex.reCLM.comp_memLp' hmem_vol) fun k ↦ by
    have hz : Complex.reCLM (∫ x in (-T / 2)..(T / 2),
        (dirichletMode T (k + 1) x : ℂ) * f x) = 0 := by rw [hint_c k]; simp
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hint_prod k)] at hz
    simpa [mul_comm] using hz
  have hae_im := ae_eq_zero_of_forall_integral_mul_dirichletMode_eq_zero
    (Complex.imCLM.comp_memLp' hmem_vol) fun k ↦ by
    have hz : Complex.imCLM (∫ x in (-T / 2)..(T / 2),
        (dirichletMode T (k + 1) x : ℂ) * f x) = 0 := by rw [hint_c k]; simp
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hint_prod k)] at hz
    simpa [mul_comm] using hz
  have hae_vol : (f : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))] 0 := by
    filter_upwards [hae_re, hae_im] with x hx hy; exact Complex.ext hx hy
  have hae_dir : (f : ℝ → ℂ) =ᵐ[dirichletMeasure T] 0 := by
    have hsm : (f : ℝ → ℂ) =ᵐ[(ENNReal.ofReal T)⁻¹ •
        MeasureTheory.volume.restrict (Set.Ioc (-T / 2) (T / 2))] 0 :=
      Measure.ae_smul_measure hae_vol _
    rwa [← dirichletMeasure_def] at hsm
  exact Lp.ext (hae_dir.trans (Lp.coeFn_zero ℂ 2 (dirichletMeasure T)).symm)

theorem span_dirichletBasisLp_orthogonal_eq_bot {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℂ (Set.range (dirichletBasisLp T)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  exact eq_zero_of_forall_inner_dirichletBasisLp_eq_zero hT f fun k ↦
    hf (dirichletBasisLp T k) (Submodule.subset_span ⟨k, rfl⟩)

theorem span_dirichletBasisLp_topologicalClosure_eq_top {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℂ (Set.range (dirichletBasisLp T))).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr (span_dirichletBasisLp_orthogonal_eq_bot hT)

/-- Complete orthonormal Hilbert basis of `Lp ℂ 2 (dirichletMeasure T)` formed by the normalized
Dirichlet modes `dirichletBasisLp T`. -/
noncomputable def dirichletBasisLpHilbertBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis ℕ ℂ (MeasureTheory.Lp ℂ 2 (dirichletMeasure T)) :=
  HilbertBasis.mkOfOrthogonalEqBot (dirichletBasisLp_orthonormal hT)
    (span_dirichletBasisLp_orthogonal_eq_bot hT)

@[simp]
theorem coe_dirichletBasisLpHilbertBasis {T : ℝ} (hT : 0 < T) :
    ⇑(dirichletBasisLpHilbertBasis hT) = dirichletBasisLp T :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem constOneLp_mem_topologicalClosure_span {T : ℝ} (hT : 0 < T) :
    constOneLp T ∈ (Submodule.span ℂ (Set.range (dirichletBasisLp T))).topologicalClosure := by
  rw [span_dirichletBasisLp_topologicalClosure_eq_top hT]
  exact Submodule.mem_top

theorem constOneLp_ne_zero {T : ℝ} (hT : 0 < T) : constOneLp T ≠ 0 := by
  intro h
  have hnorm := norm_constOneLp hT
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

theorem inner_dirichletBasisLp_constOneLp_of_even {T : ℝ} (hT : 0 < T) (a : ℕ) :
    ⟪dirichletBasisLp T (2 * a), constOneLp T⟫_ℂ =
      (((2 * Real.sqrt 2 * (-1 : ℝ) ^ a / ((2 * a + 1 : ℕ) * Real.pi) : ℝ) : ℂ)) := by
  rw [dirichletBasisLp_def, constOneLp_def, memLp_toLp_inner_eq hT]
  set α : ℝ := ((2 * a + 1 : ℕ) : ℝ) * Real.pi / T
  have hα : α ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero) hT.ne'
  have hpt : (fun x ↦ starRingEnd ℂ (normDirichletMode T (2 * a + 1) x : ℂ) * (1 : ℂ)) =
      fun x ↦ ((Real.sqrt 2 * Real.cos (α * x) : ℝ) : ℂ) := by
    ext x
    rw [Complex.conj_ofReal, mul_one, normDirichletMode_apply, dirichletMode_of_odd ⟨a, rfl⟩]
    congr 2; simp only [α]; ring
  have hd : ∀ x ∈ Set.uIcc (-T / 2) (T / 2),
      HasDerivAt (fun y ↦ Real.sin (α * y) / α) (Real.cos (α * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ α * y) α x := by simpa using (hasDerivAt_id x).const_mul α
    exact (hlin.sin.div_const α).congr_deriv (by field_simp [hα])
  have hint : ∫ x in (-T / 2)..(T / 2), Real.cos (α * x) =
      2 * (-1 : ℝ) ^ a / α := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show α * (T / 2) = (a : ℝ) * Real.pi + Real.pi / 2 by
        simp only [α]; push_cast; field_simp [hT.ne'],
      show α * (-T / 2) = -((a : ℝ) * Real.pi + Real.pi / 2) by
        simp only [α]; push_cast; field_simp [hT.ne'],
      Real.sin_neg, Real.sin_add_pi_div_two, show (a : ℝ) = ((a : ℤ) : ℝ) by norm_cast,
      Real.cos_int_mul_pi, zpow_natCast]
    ring
  rw [hpt, intervalIntegral.integral_ofReal,
    show ∫ x in (-T / 2)..(T / 2), Real.sqrt 2 * Real.cos (α * x) =
      Real.sqrt 2 * ∫ x in (-T / 2)..(T / 2), Real.cos (α * x) from
      intervalIntegral.integral_const_mul _ _,
    hint]
  have hreal : (1 / T) * (Real.sqrt 2 * (2 * (-1 : ℝ) ^ a / α)) =
      2 * Real.sqrt 2 * (-1 : ℝ) ^ a / ((2 * a + 1 : ℕ) * Real.pi) := by
    simp only [α]; field_simp [hT.ne', Real.pi_ne_zero]
  rw [← hreal]; push_cast; rfl

theorem inner_dirichletBasisLp_constOneLp_of_odd {T : ℝ} (hT : 0 < T) (a : ℕ) :
    ⟪dirichletBasisLp T (2 * a + 1), constOneLp T⟫_ℂ = 0 := by
  rw [dirichletBasisLp_def, constOneLp_def, memLp_toLp_inner_eq hT]
  have hpt : (fun x ↦ starRingEnd ℂ (normDirichletMode T (2 * a + 1 + 1) x : ℂ) * (1 : ℂ)) =
      fun x ↦ ((Real.sqrt 2 * dirichletMode T (2 * (a + 1)) x : ℝ) : ℂ) := by
    ext x
    rw [Complex.conj_ofReal, mul_one, normDirichletMode_apply,
      show 2 * a + 1 + 1 = 2 * (a + 1) by omega]
  have hodd : ∀ x, Real.sqrt 2 * dirichletMode T (2 * (a + 1)) (-x) =
      -(Real.sqrt 2 * dirichletMode T (2 * (a + 1)) x) := fun x ↦ by
    rw [dirichletMode_neg_eq]
    have hnot : ¬Odd (2 * (a + 1)) := Nat.not_odd_iff_even.mpr ⟨a + 1, by omega⟩
    simp [hnot]
  rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral_eq_zero_of_odd T hodd]
  simp

theorem inner_dirichletBasisLp_constOneLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ⟪dirichletBasisLp T k, constOneLp T⟫_ℂ =
      if k % 2 = 0 then
        (((2 * Real.sqrt 2 * (-1 : ℝ) ^ (k / 2) / ((k + 1 : ℕ) * Real.pi) : ℝ) : ℂ))
      else 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · obtain ⟨a, rfl⟩ : ∃ a, k = 2 * a := ⟨k / 2, by omega⟩
    simp [hk0, inner_dirichletBasisLp_constOneLp_of_even hT a]
  · obtain ⟨a, rfl⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
    simp [inner_dirichletBasisLp_constOneLp_of_odd hT a]

theorem inner_dirichletBasisLp_zero_constOneLp_ne_zero {T : ℝ} (hT : 0 < T) :
    ⟪dirichletBasisLp T 0, constOneLp T⟫_ℂ ≠ 0 := by
  rw [inner_dirichletBasisLp_constOneLp_of_even hT 0]
  norm_num

theorem constOneLp_not_orthogonal_to_dirichletBasisLp {T : ℝ} (hT : 0 < T) :
    ¬ (∀ k : ℕ, ⟪dirichletBasisLp T k, constOneLp T⟫_ℂ = 0) :=
  fun h ↦ inner_dirichletBasisLp_zero_constOneLp_ne_zero hT (h 0)

/-! ### Exact Galerkin matrix elements and off-diagonal cross-parity counterexample -/

/-- `2N × 2N` Galerkin matrix of `H = -d²/dx² + i μ x` in the normalized Dirichlet basis. -/
noncomputable def galerkinMatrix (T μ : ℝ) (N : ℕ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun j k ↦
    (1 / (T : ℂ)) * ∫ x in (-T / 2)..(T / 2),
      (normDirichletMode T (j.1 + 1) x : ℂ) *
        (-deriv (deriv (fun y ↦ (normDirichletMode T (k.1 + 1) y : ℂ))) x +
          Complex.I * (μ : ℂ) * (x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ))

theorem galerkinMatrix_def (T μ : ℝ) (N : ℕ) :
    galerkinMatrix T μ N = Matrix.of fun j k ↦
      (1 / (T : ℂ)) * ∫ x in (-T / 2)..(T / 2),
        (normDirichletMode T (j.1 + 1) x : ℂ) *
          (-deriv (deriv (fun y ↦ (normDirichletMode T (k.1 + 1) y : ℂ))) x +
            Complex.I * (μ : ℂ) * (x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ)) := by rfl

@[simp]
theorem galerkinMatrix_apply (T μ : ℝ) (N : ℕ) (j k : Fin (2 * N)) :
    galerkinMatrix T μ N j k =
      (1 / (T : ℂ)) * ∫ x in (-T / 2)..(T / 2),
        (normDirichletMode T (j.1 + 1) x : ℂ) *
          (-deriv (deriv (fun y ↦ (normDirichletMode T (k.1 + 1) y : ℂ))) x +
            Complex.I * (μ : ℂ) * (x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ)) := by
  rw [galerkinMatrix_def, Matrix.of_apply]

theorem galerkinMatrix_eq_diag_add_potential {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (j k : Fin (2 * N)) :
    galerkinMatrix T μ N j k =
      (if j = k then (((j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) else 0) +
        Complex.I * (μ : ℂ) *
          (((2 / T) * ∫ x in (-T / 2)..(T / 2),
            x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x : ℝ) : ℂ) := by
  rw [galerkinMatrix_apply]
  set c : ℂ := (((k.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ)
  have hpt : (fun x ↦ (normDirichletMode T (j.1 + 1) x : ℂ) *
        (-deriv (deriv (fun y ↦ (normDirichletMode T (k.1 + 1) y : ℂ))) x +
          Complex.I * (μ : ℂ) * (x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ))) =
      fun x ↦ c * ((normDirichletMode T (j.1 + 1) x * normDirichletMode T (k.1 + 1) x : ℝ) : ℂ) +
        (Complex.I * (μ : ℂ) * 2) *
          ((x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x : ℝ) : ℂ) := by
    ext x; rw [neg_deriv_deriv_complex_normDirichletMode T (k.1 + 1) x]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hnorm : (normDirichletMode T (j.1 + 1) x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ) =
        2 * (dirichletMode T (j.1 + 1) x : ℂ) * (dirichletMode T (k.1 + 1) x : ℂ) := by
      simp only [normDirichletMode_apply, Complex.ofReal_mul]
      calc (Real.sqrt 2 : ℂ) * (dirichletMode T (j.1 + 1) x : ℂ) *
            ((Real.sqrt 2 : ℂ) * (dirichletMode T (k.1 + 1) x : ℂ)) =
            ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (dirichletMode T (j.1 + 1) x : ℂ) * (dirichletMode T (k.1 + 1) x : ℂ) := by ring
        _ = _ := by rw [hsq]
    have hc : (((((k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ)) : ℂ) = c := by
      simp only [c]; push_cast; ring
    push_cast at hc ⊢
    rw [hc]
    calc (normDirichletMode T (j.1 + 1) x : ℂ) *
          (c * (normDirichletMode T (k.1 + 1) x : ℂ) +
            Complex.I * (μ : ℂ) * (x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ)) =
          c * ((normDirichletMode T (j.1 + 1) x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ)) +
            Complex.I * (μ : ℂ) * (x : ℂ) *
              ((normDirichletMode T (j.1 + 1) x : ℂ) * (normDirichletMode T (k.1 + 1) x : ℂ)) := by
          ring
      _ = _ := by rw [hnorm]; ring
  have hc1 :
      Continuous (fun x ↦ normDirichletMode T (j.1 + 1) x * normDirichletMode T (k.1 + 1) x) :=
    (continuous_normDirichletMode T (j.1 + 1)).mul (continuous_normDirichletMode T (k.1 + 1))
  have hc2 : Continuous (fun x ↦ x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x) :=
    (continuous_id.mul (continuous_dirichletMode T (j.1 + 1))).mul
      (continuous_dirichletMode T (k.1 + 1))
  have hi1 : IntervalIntegrable (fun x ↦ c * ((normDirichletMode T (j.1 + 1) x *
      normDirichletMode T (k.1 + 1) x : ℝ) : ℂ)) volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc1)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ (Complex.I * (μ : ℂ) * 2) *
      ((x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x : ℝ) : ℂ))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have horth := integral_normDirichletMode_mul hT (Nat.succ_le_succ (Nat.zero_le j.1))
    (Nat.succ_le_succ (Nat.zero_le k.1))
  rw [mul_add,
    show (1 / (T : ℂ)) * (c * ((∫ x in (-T / 2)..(T / 2),
        normDirichletMode T (j.1 + 1) x * normDirichletMode T (k.1 + 1) x : ℝ) : ℂ)) =
      c * (((1 / T) * ∫ x in (-T / 2)..(T / 2),
        normDirichletMode T (j.1 + 1) x * normDirichletMode T (k.1 + 1) x : ℝ) : ℂ) by
      push_cast; ring,
    show (1 / (T : ℂ)) * ((Complex.I * (μ : ℂ) * 2) * ((∫ x in (-T / 2)..(T / 2),
        x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x : ℝ) : ℂ)) =
      Complex.I * (μ : ℂ) * (((2 / T) * ∫ x in (-T / 2)..(T / 2),
        x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x : ℝ) : ℂ) by
      push_cast; ring, horth]
  by_cases hjk : j = k
  · subst hjk; simp [c]
  · simp [hjk, Fin.val_ne_of_ne hjk]

theorem galerkinMatrix_eq_zero_of_same_parity {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} (hne : j ≠ k) (hp : j.1 % 2 = k.1 % 2) :
    galerkinMatrix T μ N j k = 0 := by
  rw [galerkinMatrix_eq_diag_add_potential hT,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  have hp' : Odd (j.1 + 1) ↔ Odd (k.1 + 1) := by simp only [Nat.odd_iff]; omega
  have hodd : ∀ x, (-x) * dirichletMode T (j.1 + 1) (-x) * dirichletMode T (k.1 + 1) (-x) =
      -(x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x) := fun x ↦ by
    rw [dirichletMode_neg_eq, dirichletMode_neg_eq]
    by_cases hj : Odd (j.1 + 1)
    · simp [hj, hp'.mp hj]
    · simp [hj, mt hp'.mpr hj]
  rw [intervalIntegral_eq_zero_of_odd T hodd]; simp

theorem galerkinMatrix_diag {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) (j : Fin (2 * N)) :
    galerkinMatrix T μ N j j = (((j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) := by
  rw [galerkinMatrix_eq_diag_add_potential hT]
  have hodd : ∀ x, (-x) * dirichletMode T (j.1 + 1) (-x) * dirichletMode T (j.1 + 1) (-x) =
      -(x * dirichletMode T (j.1 + 1) x * dirichletMode T (j.1 + 1) x) := fun x ↦ by
    rw [dirichletMode_neg_eq]; by_cases hj : Odd (j.1 + 1) <;> simp [hj]
  rw [intervalIntegral_eq_zero_of_odd T hodd]; simp

theorem galerkinMatrix_symm {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) (j k : Fin (2 * N)) :
    galerkinMatrix T μ N j k = galerkinMatrix T μ N k j := by
  rw [galerkinMatrix_eq_diag_add_potential hT, galerkinMatrix_eq_diag_add_potential hT]
  have h1 : (if j = k then (((j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) else 0) =
      (if k = j then (((k.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) else 0) := by
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  have h2 : (fun x ↦ x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x) =
      fun x ↦ x * dirichletMode T (k.1 + 1) x * dirichletMode T (j.1 + 1) x :=
    funext fun _ ↦ by ring
  rw [h1, h2]

private theorem integral_x_mul_sin_odd_mul_pi {T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    ∫ x in (-T / 2)..(T / 2), x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x / T) =
      2 * T ^ 2 / (((2 * k + 1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2) * (-1 : ℝ) ^ k := by
  set r : ℝ := ((2 * k + 1 : ℤ) : ℝ)
  have hr : r ≠ 0 := fun hz ↦ by have hzi : (2 * k + 1 : ℤ) = 0 := Int.cast_eq_zero.mp hz; omega
  set α : ℝ := r * Real.pi / T
  have hα : α ≠ 0 := div_ne_zero (mul_ne_zero hr Real.pi_ne_zero) hT
  have hd : ∀ x ∈ Set.uIcc (-T / 2) (T / 2),
      HasDerivAt (fun y ↦ -y * Real.cos (α * y) / α + Real.sin (α * y) / α ^ 2)
        (x * Real.sin (α * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ α * y) α x := by simpa using (hasDerivAt_id x).const_mul α
    have hd0 := (((hasDerivAt_id x).neg.mul hlin.cos).div_const α).add
      (hlin.sin.div_const (α ^ 2))
    exact hd0.congr_deriv (by dsimp; field_simp [hα]; ring)
  rw [show (fun x ↦ x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x / T)) =
        fun x ↦ x * Real.sin (α * x) from funext fun x ↦ by simp only [α, r]; ring_nf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpos : α * (T / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by
    simp only [α, r]; push_cast; field_simp [hT]
  have hneg : α * (-T / 2) = -(α * (T / 2)) := by ring
  have hcos_pos : Real.cos (α * (T / 2)) = 0 := by
    rw [hpos, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hsin_pos : Real.sin (α * (T / 2)) = (-1 : ℝ) ^ k := by
    rw [hpos, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  rw [hneg, Real.cos_neg, Real.sin_neg, hcos_pos, hsin_pos]
  have hα2 : α ^ 2 = r ^ 2 * Real.pi ^ 2 / T ^ 2 := by simp only [α]; ring
  field_simp [hα]; rw [hα2]; field_simp [hr, Real.pi_ne_zero, hT]; ring

theorem integral_x_mul_cos_mul_sin {T : ℝ} (hT : T ≠ 0) {n m : ℕ} (hn : 1 ≤ n) :
    (1 / T) * ∫ x in (-T / 2)..(T / 2),
        x * Real.cos ((2 * (n : ℝ) - 1) * Real.pi * x / T) *
          Real.sin ((2 * (m : ℝ)) * Real.pi * x / T) =
      (T / Real.pi ^ 2) *
        ((-1 : ℝ) ^ (n + m - 1) / (2 * (n : ℝ) + 2 * (m : ℝ) - 1) ^ 2 +
          (-1 : ℝ) ^ ((m : ℤ) - (n : ℤ)) /
            ((2 * (m : ℤ) - 2 * (n : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
  have hpt : (fun x ↦ x * Real.cos ((2 * (n : ℝ) - 1) * Real.pi * x / T) *
        Real.sin ((2 * (m : ℝ)) * Real.pi * x / T)) =
      fun x ↦ (1 / 2 : ℝ) *
        (x * Real.sin (((2 * ((n : ℤ) + (m : ℤ) - 1) + 1 : ℤ) : ℝ) * Real.pi * x / T) +
          x * Real.sin (((2 * ((m : ℤ) - (n : ℤ)) + 1 : ℤ) : ℝ) * Real.pi * x / T)) := by
    ext x
    have h2 := Real.two_mul_sin_mul_cos
      ((2 * (m : ℝ)) * Real.pi * x / T) ((2 * (n : ℝ) - 1) * Real.pi * x / T)
    rw [show (2 * (m : ℝ)) * Real.pi * x / T - (2 * (n : ℝ) - 1) * Real.pi * x / T =
          ((2 * ((m : ℤ) - (n : ℤ)) + 1 : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring,
      show (2 * (m : ℝ)) * Real.pi * x / T + (2 * (n : ℝ) - 1) * Real.pi * x / T =
          ((2 * ((n : ℤ) + (m : ℤ) - 1) + 1 : ℤ) : ℝ) * Real.pi * x / T by push_cast; ring] at h2
    calc x * Real.cos ((2 * (n : ℝ) - 1) * Real.pi * x / T) *
          Real.sin ((2 * (m : ℝ)) * Real.pi * x / T) =
          (x / 2) * (2 * Real.sin ((2 * (m : ℝ)) * Real.pi * x / T) *
            Real.cos ((2 * (n : ℝ) - 1) * Real.pi * x / T)) := by ring
      _ = (x / 2) * (Real.sin (((2 * ((m : ℤ) - (n : ℤ)) + 1 : ℤ) : ℝ) * Real.pi * x / T) +
            Real.sin (((2 * ((n : ℤ) + (m : ℤ) - 1) + 1 : ℤ) : ℝ) * Real.pi * x / T)) := by rw [h2]
      _ = _ := by ring
  rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_x_mul_sin_odd_mul_pi hT ((n : ℤ) + (m : ℤ) - 1),
    integral_x_mul_sin_odd_mul_pi hT ((m : ℤ) - (n : ℤ))]
  have hpow : (-1 : ℝ) ^ ((n : ℤ) + (m : ℤ) - 1) = (-1 : ℝ) ^ (n + m - 1) := by
    have hnat : ((n + m - 1 : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) - 1 := by omega
    rw [← hnat, zpow_natCast]
  rw [hpow, show ((2 * ((n : ℤ) + (m : ℤ) - 1) + 1 : ℤ) : ℝ) =
      2 * (n : ℝ) + 2 * (m : ℝ) - 1 by push_cast; ring]
  push_cast; field_simp [hT, Real.pi_ne_zero]

theorem galerkinMatrix_cross_parity {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} {a b : ℕ} (hj : j.1 = 2 * a) (hk : k.1 = 2 * b + 1) :
    galerkinMatrix T μ N j k =
      Complex.I * (μ : ℂ) *
        (((2 * T / Real.pi ^ 2) *
          ((-1 : ℝ) ^ (a + b + 1) / ((2 * a + 2 * b + 3 : ℕ) : ℝ) ^ 2 +
            (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) /
              ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hne : j ≠ k := fun h ↦ by omega
  rw [galerkinMatrix_eq_diag_add_potential hT,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  have hpt : (fun x ↦ x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x) =
      fun x ↦ x * Real.cos ((2 * ((a + 1 : ℕ) : ℝ) - 1) * Real.pi * x / T) *
        Real.sin ((2 * ((b + 1 : ℕ) : ℝ)) * Real.pi * x / T) := by
    ext x
    rw [dirichletMode_of_odd ⟨a, by omega⟩, dirichletMode_of_even ⟨b + 1, by omega⟩, hj, hk]
    push_cast; ring_nf
  rw [hpt, show (2 / T) * ∫ x in (-T / 2)..(T / 2),
      x * Real.cos ((2 * ((a + 1 : ℕ) : ℝ) - 1) * Real.pi * x / T) *
        Real.sin ((2 * ((b + 1 : ℕ) : ℝ)) * Real.pi * x / T) =
      2 * ((1 / T) * ∫ x in (-T / 2)..(T / 2),
        x * Real.cos ((2 * ((a + 1 : ℕ) : ℝ) - 1) * Real.pi * x / T) *
          Real.sin ((2 * ((b + 1 : ℕ) : ℝ)) * Real.pi * x / T)) by ring,
    integral_x_mul_cos_mul_sin hT.ne' (n := a + 1) (m := b + 1) (by omega),
    show (-1 : ℝ) ^ (a + 1 + (b + 1) - 1) = (-1 : ℝ) ^ (a + b + 1) by congr 1; omega,
    show ((b + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) by omega,
    show 2 * ((a + 1 : ℕ) : ℝ) + 2 * ((b + 1 : ℕ) : ℝ) - 1 =
      ((2 * a + 2 * b + 3 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * ((b + 1 : ℕ) : ℤ) - 2 * ((a + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) =
      ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring]
  congr 2; ring

theorem galerkinMatrix_cross_parity_symm {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} {a b : ℕ} (hj : j.1 = 2 * b + 1) (hk : k.1 = 2 * a) :
    galerkinMatrix T μ N j k =
      Complex.I * (μ : ℂ) *
        (((2 * T / Real.pi ^ 2) *
          ((-1 : ℝ) ^ (a + b + 1) / ((2 * a + 2 * b + 3 : ℕ) : ℝ) ^ 2 +
            (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) /
              ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [galerkinMatrix_symm hT, galerkinMatrix_cross_parity hT μ N hk hj]

theorem galerkinMatrix_cross_parity_ne_zero {T : ℝ} (hT : 0 < T) {μ : ℝ} (hμ : μ ≠ 0) (N : ℕ)
    {j k : Fin (2 * N)} (hp : j.1 % 2 ≠ k.1 % 2) :
    galerkinMatrix T μ N j k ≠ 0 := by
  have hcross : ∀ a b : ℕ, ∀ j' k' : Fin (2 * N), j'.1 = 2 * a → k'.1 = 2 * b + 1 →
      galerkinMatrix T μ N j' k' ≠ 0 := by
    intro a b j' k' hj' hk'
    rw [galerkinMatrix_cross_parity hT μ N hj' hk']
    have hsign : (-1 : ℝ) ^ (a + b + 1) = -((-1 : ℝ) ^ ((b : ℤ) - (a : ℤ))) := by
      have hexp : ((a + b + 1 : ℕ) : ℤ) = ((b : ℤ) - (a : ℤ)) + (2 * (a : ℤ) + 1) := by omega
      rw [← zpow_natCast (-1 : ℝ), hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
        zpow_mul]
      norm_num
    set d1 : ℝ := ((2 * a + 2 * b + 3 : ℕ) : ℝ)
    set d2 : ℝ := ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ)
    have hd2_sq_lt : d2 ^ 2 < d1 ^ 2 := by
      have hdiff : d1 ^ 2 - d2 ^ 2 = (4 * (a : ℝ) + 2) * (4 * (b : ℝ) + 4) := by
        simp only [d1, d2]; push_cast; ring
      linarith [show 0 < (4 * (a : ℝ) + 2) * (4 * (b : ℝ) + 4) by positivity]
    have hd2_ne : d2 ≠ 0 := fun hz ↦ by
      have hzi : (2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) = 0 := Int.cast_eq_zero.mp hz; omega
    have hdiff_ne : (-1 : ℝ) ^ (a + b + 1) / d1 ^ 2 +
        (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) / d2 ^ 2 ≠ 0 := by
      rw [hsign, show -((-1 : ℝ) ^ ((b : ℤ) - (a : ℤ))) / d1 ^ 2 +
          (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) / d2 ^ 2 =
          (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) * (1 / d2 ^ 2 - 1 / d1 ^ 2) by ring]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num))
        (sub_ne_zero.mpr (one_div_lt_one_div_of_lt (sq_pos_of_ne_zero hd2_ne) hd2_sq_lt).ne')
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ))
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (div_ne_zero (mul_ne_zero two_ne_zero hT.ne') (pow_ne_zero 2 Real.pi_ne_zero)) hdiff_ne))
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
  · exact hcross (j.1 / 2) (k.1 / 2) j k (by omega) (by omega)
  · rw [galerkinMatrix_symm hT]; exact hcross (k.1 / 2) (j.1 / 2) k j (by omega) (by omega)

/-- Counterexample (integral form, Eq. (19)): mode `1` and mode `4` have a nonzero `x`-weighted
cross-parity integral for all `T > 0`. -/
theorem integral_x_dirichletMode_1_4 {T : ℝ} (hT : 0 < T) :
    (1 / T) * ∫ x in (-T / 2)..(T / 2), x * dirichletMode T 1 x * dirichletMode T 4 x =
      -16 * T / (225 * Real.pi ^ 2) := by
  rw [show (fun x ↦ x * dirichletMode T 1 x * dirichletMode T 4 x) =
      fun x ↦ x * Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) * Real.pi * x / T) *
        Real.sin ((2 * ((2 : ℕ) : ℝ)) * Real.pi * x / T) from funext fun x ↦ by
      rw [dirichletMode_of_odd (by decide), dirichletMode_of_even (by decide)]; norm_num,
    integral_x_mul_cos_mul_sin hT.ne' (n := 1) (m := 2) le_rfl]
  norm_num; ring

theorem integral_x_dirichletMode_1_4_ne_zero {T : ℝ} (hT : 0 < T) :
    (1 / T) * ∫ x in (-T / 2)..(T / 2), x * dirichletMode T 1 x * dirichletMode T 4 x ≠ 0 := by
  rw [integral_x_dirichletMode_1_4 hT]
  exact div_ne_zero (mul_ne_zero (by norm_num) hT.ne')
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))

/-- Counterexample (matrix entry form, Eq. (19)): `galerkinMatrix T μ 2 0 3` (non-adjacent modes
`1` and `4`) is nonzero whenever `T > 0` and `μ ≠ 0`. -/
theorem galerkinMatrix_0_3_eq {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    galerkinMatrix T μ 2 0 3 =
      Complex.I * (μ : ℂ) * (((-32 * T / (225 * Real.pi ^ 2) : ℝ)) : ℂ) := by
  rw [galerkinMatrix_cross_parity hT μ 2 (a := 0) (b := 1) rfl rfl]; norm_num; ring

theorem galerkinMatrix_0_3_ne_zero {T : ℝ} (hT : 0 < T) {μ : ℝ} (hμ : μ ≠ 0) :
    galerkinMatrix T μ 2 0 3 ≠ 0 := by
  rw [galerkinMatrix_0_3_eq hT μ]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hT.ne')
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))))

theorem galerkinMatrix_isSymm {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    (galerkinMatrix T μ N).IsSymm :=
  Matrix.IsSymm.ext fun j k ↦ galerkinMatrix_symm hT μ N k j

/-- Diagonal parity matrix `diag((-1)^j)` separating even-mode (cosine) and odd-mode (sine)
sectors of the `2N × 2N` Dirichlet Galerkin truncation. -/
noncomputable def galerkinParityMatrix (N : ℕ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.diagonal fun j : Fin (2 * N) ↦ if j.1 % 2 = 0 then (1 : ℂ) else -1

theorem galerkinParityMatrix_def (N : ℕ) :
    galerkinParityMatrix N =
      Matrix.diagonal fun j : Fin (2 * N) ↦ if j.1 % 2 = 0 then (1 : ℂ) else -1 := by rfl

@[simp]
theorem galerkinParityMatrix_apply (N : ℕ) (j k : Fin (2 * N)) :
    galerkinParityMatrix N j k =
      Matrix.diagonal (fun i : Fin (2 * N) ↦ if i.1 % 2 = 0 then (1 : ℂ) else -1) j k := by
  rw [galerkinParityMatrix_def]

theorem galerkinParityMatrix_isHermitian (N : ℕ) :
    (galerkinParityMatrix N).IsHermitian := by
  rw [galerkinParityMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  split_ifs <;> simp [IsSelfAdjoint]

theorem galerkinParityMatrix_sq_eq_one (N : ℕ) :
    galerkinParityMatrix N * galerkinParityMatrix N = 1 := by
  rw [galerkinParityMatrix_def, Matrix.diagonal_mul_diagonal]
  have hsq : (fun j : Fin (2 * N) ↦
      (if j.1 % 2 = 0 then (1 : ℂ) else -1) * (if j.1 % 2 = 0 then (1 : ℂ) else -1)) =
      fun _ ↦ (1 : ℂ) := by
    ext j; split_ifs <;> norm_num
  rw [hsq, Matrix.diagonal_one]

theorem galerkinParityMatrix_isUnit (N : ℕ) : IsUnit (galerkinParityMatrix N) := by
  refine isUnit_iff_exists.mpr ⟨galerkinParityMatrix N, ?_, ?_⟩ <;>
    exact galerkinParityMatrix_sq_eq_one N

theorem galerkinMatrix_entry_conj {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (j k : Fin (2 * N)) :
    star (galerkinMatrix T μ N j k) =
      (if j.1 % 2 = k.1 % 2 then (1 : ℂ) else -1) * galerkinMatrix T μ N j k := by
  rw [galerkinMatrix_eq_diag_add_potential hT]
  by_cases hp : j.1 % 2 = k.1 % 2
  · have hsame : (if j.1 % 2 = k.1 % 2 then (1 : ℂ) else -1) = 1 := by simp [hp]
    rw [hsame, one_mul]
    by_cases hjk : j = k
    · subst hjk
      have hodd : ∀ x, (-x) * dirichletMode T (j.1 + 1) (-x) * dirichletMode T (j.1 + 1) (-x) =
          -(x * dirichletMode T (j.1 + 1) x * dirichletMode T (j.1 + 1) x) := fun x ↦ by
        rw [dirichletMode_neg_eq]; by_cases hj : Odd (j.1 + 1) <;> simp [hj]
      rw [intervalIntegral_eq_zero_of_odd T hodd]
      simp
    · have hp' : Odd (j.1 + 1) ↔ Odd (k.1 + 1) := by simp only [Nat.odd_iff]; omega
      have hodd : ∀ x, (-x) * dirichletMode T (j.1 + 1) (-x) * dirichletMode T (k.1 + 1) (-x) =
          -(x * dirichletMode T (j.1 + 1) x * dirichletMode T (k.1 + 1) x) := fun x ↦ by
        rw [dirichletMode_neg_eq, dirichletMode_neg_eq]
        by_cases hj : Odd (j.1 + 1)
        · simp [hj, hp'.mp hj]
        · simp [hj, mt hp'.mpr hj]
      rw [intervalIntegral_eq_zero_of_odd T hodd, ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
      simp
  · have hdiff : (if j.1 % 2 = k.1 % 2 then (1 : ℂ) else -1) = -1 := by simp [hp]
    have hne : j ≠ k := fun h ↦ hp (by simp [h])
    rw [hdiff, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring

theorem galerkinMatrix_conjTranspose_mul_parity {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    (galerkinMatrix T μ N)ᴴ * galerkinParityMatrix N =
      galerkinParityMatrix N * galerkinMatrix T μ N := by
  ext j k
  rw [galerkinParityMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, galerkinMatrix_symm hT μ N k j, galerkinMatrix_entry_conj hT]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk <;>
    simp [hj, hk]

theorem galerkinParityMatrix_conj_eq_map_star {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    galerkinParityMatrix N * galerkinMatrix T μ N * galerkinParityMatrix N =
      (galerkinMatrix T μ N).map (starRingEnd ℂ) := by
  ext j k
  rw [galerkinParityMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.map_apply, ← Complex.star_def, galerkinMatrix_entry_conj hT]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk <;>
    simp [hj, hk]

end Papers.arxiv_2412_07457
