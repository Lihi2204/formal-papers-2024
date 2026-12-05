module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# The Green Kernel Operator, Continuous Sine Basis, and Semi-Discrete SVD

Continuous forward operator, Dirichlet sine spectral decomposition, and general semi-discrete
singular value decomposition from Griebel and Jahn (2025) (`arXiv:2401.16250`).

## Main declarations

- `deriv2Kernel`, `deriv2KernelL2`, `deriv2Op`, `isCompactOperator_deriv2Op`,
  `isSelfAdjoint_deriv2Op`
- `deriv2Integral`, `deriv2IntegralDeriv`, `continuous_deriv2Integral`,
  `hasDerivAt_deriv2Integral`
- `sinBasisFun`, `sinBasisL2`, `deriv2SingularValue`, `deriv2Op_sinBasisL2`
- `kernelSliceL2`, `semiDiscreteOp`, `designMatrix`, `semiDiscrete_svd_of_designMatrix_eig`,
  `semiDiscrete_estimator_eq_sum_kernelSliceL2`
- `adjointSemiDiscreteOp`, `adjointDesignMatrix`,
  `adjointSemiDiscrete_svd_of_adjointDesignMatrix_eig`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e0}`, `\eqref{s1:e1}`, `\eqref{s1:e1a}`, `\eqref{s1:e2:a}`,
  `\eqref{s1:e2b}`): `deriv2Kernel`, `deriv2Op`, `deriv2Integral`, `semiDiscreteOp`, `designMatrix`
- `\label{prop0}` and `\eqref{disc:est}`: `semiDiscrete_svd_of_designMatrix_eig`,
  `semiDiscrete_estimator_eq_sum_kernelSliceL2`
- `\label{lem0}` (continuous part): `sinBasisL2`, `deriv2SingularValue`, `deriv2Op_sinBasisL2`
- `\label{prop0mod}` (`\eqref{disc:adj}`, `\eqref{designmat}`): `adjointSemiDiscreteOp`,
  `adjointDesignMatrix`, `adjointSemiDiscrete_svd_of_adjointDesignMatrix_eig`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory
open scoped InnerProductSpace Real Matrix Topology

/-! ### Unit-Interval `L²` and Interval-Integral Helpers -/

section UnitIccHelpers

/-- `unitIccMeasure` agrees with Lebesgue measure restricted to `Set.Ioc 0 1`. -/
theorem unitIccMeasure_eq_Ioc : unitIccMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Integration against `unitIccMeasure` equals the interval integral on `0..1`. -/
theorem integral_unitIccMeasure_eq_intervalIntegral (g : ℝ → ℝ) :
    (∫ y, g y ∂unitIccMeasure) = ∫ y in (0 : ℝ)..1, g y := by
  rw [unitIccMeasure_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Any function continuous on `[0, 1]` belongs to `MemLp · 2 unitIccMeasure`. -/
theorem memLp_unitIccMeasure_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    MemLp g 2 unitIccMeasure := by
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by simp⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    hg.norm
  refine MemLp.of_bound ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure le_rfl) ‖g y‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hy ht

/-- Every `f : Lp ℝ 2 unitIccMeasure` is interval integrable on `0..1`. -/
theorem intervalIntegrable_of_Lp_unitIcc (f : Lp ℝ 2 unitIccMeasure) :
    IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  change Integrable (f : ℝ → ℝ) (volume.restrict (Set.Ioc (0 : ℝ) 1))
  rw [← unitIccMeasure_eq_Ioc]; exact (Lp.memLp f).integrable one_le_two

/-- Product of a continuous function on `[0, 1]` and `f ∈ L²([0, 1])` is interval integrable. -/
theorem intervalIntegrable_mul_of_Lp_unitIcc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (f : Lp ℝ 2 unitIccMeasure) : IntervalIntegrable (fun y ↦ g y * f y) volume 0 1 := by
  exact (intervalIntegrable_of_Lp_unitIcc f).continuousOn_mul (by rwa [Set.uIcc_of_le zero_le_one])

/-- Almost-everywhere congruence on `unitIccMeasure` for multiplied interval integrals on `0..1`. -/
theorem intervalIntegral_mul_ae_eq {g f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[unitIccMeasure] f₂) :
    ∫ y in (0 : ℝ)..1, g y * f₁ y = ∫ y in (0 : ℝ)..1, g y * f₂ y := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one, unitIccMeasure_eq_Ioc] at *
  filter_upwards [ae_imp_of_ae_restrict hf] with y hy hy_mem using by rw [hy hy_mem]

/-- Inner product in `Lp ℝ 2 unitIccMeasure` with `hg.toLp g` as an interval integral on `0..1`. -/
theorem inner_toLp_unitIccMeasure {g : ℝ → ℝ} (hg : MemLp g 2 unitIccMeasure)
    (f : Lp ℝ 2 unitIccMeasure) : ⟪hg.toLp g, f⟫_ℝ = ∫ y in (0 : ℝ)..1, g y * f y := by
  rw [L2.inner_def, integral_unitIccMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one]
  have hcoe : hg.toLp g =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g := by
    rw [← unitIccMeasure_eq_Ioc]; exact hg.coeFn_toLp
  filter_upwards [ae_imp_of_ae_restrict hcoe] with y hy hy_mem using by simp [hy hy_mem, mul_comm]

end UnitIccHelpers

/-! ### Green Kernel and Integral Operator -/

section Deriv2KernelAndOperator

/-- The symmetric Green kernel `κ(x, y) = min (x * (1 - y)) (y * (1 - x))` on `ℝ²`. -/
def deriv2Kernel (x y : ℝ) : ℝ := min (x * (1 - y)) (y * (1 - x))
theorem deriv2Kernel_def (x y : ℝ) :
    deriv2Kernel x y = min (x * (1 - y)) (y * (1 - x)) := by rfl
/-- Symmetry of `deriv2Kernel`. -/
@[grind =]
theorem deriv2Kernel_comm (x y : ℝ) : deriv2Kernel x y = deriv2Kernel y x := by exact min_comm _ _
/-- Joint continuity of `deriv2Kernel` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_deriv2Kernel : Continuous (Function.uncurry deriv2Kernel) := by
  change Continuous fun p : ℝ × ℝ ↦ min (p.1 * (1 - p.2)) (p.2 * (1 - p.1)); fun_prop
/-- Continuity of `y ↦ deriv2Kernel x y`. -/
@[fun_prop]
theorem continuous_deriv2Kernel_left (x : ℝ) : Continuous (deriv2Kernel x) := by
  exact continuous_deriv2Kernel.comp (continuous_const.prodMk continuous_id)
/-- Continuity of `x ↦ deriv2Kernel x y`. -/
@[fun_prop]
theorem continuous_deriv2Kernel_right (y : ℝ) : Continuous (fun x ↦ deriv2Kernel x y) := by
  exact continuous_deriv2Kernel.comp (continuous_id.prodMk continuous_const)
/-- Formula `deriv2Kernel x y = x * (1 - y)` when `x ≤ y`. -/
theorem deriv2Kernel_eq_of_le {x y : ℝ} (hxy : x ≤ y) : deriv2Kernel x y = x * (1 - y) := by
  exact min_eq_left (by nlinarith)
/-- Formula `deriv2Kernel x y = y * (1 - x)` when `y ≤ x`. -/
theorem deriv2Kernel_eq_of_ge {x y : ℝ} (hyx : y ≤ x) : deriv2Kernel x y = y * (1 - x) := by
  exact min_eq_right (by nlinarith)
/-- Boundary vanishing `deriv2Kernel 0 y = 0` for `0 ≤ y`. -/
theorem deriv2Kernel_zero_left {y : ℝ} (hy : 0 ≤ y) : deriv2Kernel 0 y = 0 := by
  rw [deriv2Kernel_eq_of_le hy, zero_mul]
/-- Boundary vanishing `deriv2Kernel x 0 = 0` for `0 ≤ x`. -/
theorem deriv2Kernel_zero_right {x : ℝ} (hx : 0 ≤ x) : deriv2Kernel x 0 = 0 := by
  rw [deriv2Kernel_comm, deriv2Kernel_zero_left hx]
/-- Boundary vanishing `deriv2Kernel 1 y = 0` for `y ≤ 1`. -/
theorem deriv2Kernel_one_left {y : ℝ} (hy : y ≤ 1) : deriv2Kernel 1 y = 0 := by
  rw [deriv2Kernel_eq_of_ge hy, sub_self, mul_zero]
/-- Boundary vanishing `deriv2Kernel x 1 = 0` for `x ≤ 1`. -/
theorem deriv2Kernel_one_right {x : ℝ} (hx : x ≤ 1) : deriv2Kernel x 1 = 0 := by
  rw [deriv2Kernel_comm, deriv2Kernel_one_left hx]
/-- Nonnegativity of `deriv2Kernel` on `[0, 1] × [0, 1]`. -/
theorem deriv2Kernel_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ deriv2Kernel x y := by
  exact le_min (mul_nonneg hx.1 (sub_nonneg.2 hy.2)) (mul_nonneg hy.1 (sub_nonneg.2 hx.2))
/-- Sharp upper bound `deriv2Kernel x y ≤ 1 / 4` on `[0, 1] × [0, 1]`. -/
theorem deriv2Kernel_le_quarter {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    deriv2Kernel x y ≤ 1 / 4 := by
  rcases le_total x y with hxy | hyx
  · rw [deriv2Kernel_eq_of_le hxy]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - y ≤ 1 - x) hx.1, sq_nonneg (x - 1 / 2)]
  · rw [deriv2Kernel_eq_of_ge hyx]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - x ≤ 1 - y) hy.1, sq_nonneg (y - 1 / 2)]
/-- Bound `deriv2Kernel x y ≤ 1` on `[0, 1] × [0, 1]`. -/
theorem deriv2Kernel_le_one {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    deriv2Kernel x y ≤ 1 := by exact (deriv2Kernel_le_quarter hx hy).trans (by norm_num)
/-- `1`-Lipschitz continuity of `x ↦ deriv2Kernel x y` for `y ∈ [0, 1]`. -/
theorem abs_deriv2Kernel_sub_le {x₁ x₂ : ℝ} {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |deriv2Kernel x₁ y - deriv2Kernel x₂ y| ≤ |x₁ - x₂| := by
  have ha : |x₁ * (1 - y) - x₂ * (1 - y)| ≤ |x₁ - x₂| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hy.2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hy.1])
  have hb : |y * (1 - x₁) - y * (1 - x₂)| ≤ |x₁ - x₂| := by
    rw [show y * (1 - x₁) - y * (1 - x₂) = -y * (x₁ - x₂) by ring, abs_mul, abs_neg,
      abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hy.2
  rw [deriv2Kernel_def, deriv2Kernel_def, abs_sub_le_iff]
  refine ⟨sub_le_comm.1 (le_min ?_ ?_), sub_le_comm.1 (le_min ?_ ?_)⟩
  · linarith [(abs_sub_le_iff.1 ha).1, min_le_left (x₁ * (1 - y)) (y * (1 - x₁))]
  · linarith [(abs_sub_le_iff.1 hb).1, min_le_right (x₁ * (1 - y)) (y * (1 - x₁))]
  · linarith [(abs_sub_le_iff.1 ha).2, min_le_left (x₂ * (1 - y)) (y * (1 - x₂))]
  · linarith [(abs_sub_le_iff.1 hb).2, min_le_right (x₂ * (1 - y)) (y * (1 - x₂))]

/-- The Green kernel `deriv2Kernel` as an element of `L²([0, 1]²)`. -/
def deriv2KernelL2 : Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure) :=
  (MemLp.of_bound continuous_deriv2Kernel.aestronglyMeasurable (1 : ℝ) <| by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Icc)] with p hx hy
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (deriv2Kernel_nonneg hx hy)]
    exact deriv2Kernel_le_one hx hy).toLp (Function.uncurry deriv2Kernel)
/-- Almost-everywhere representative of `deriv2KernelL2`. -/
theorem coeFn_deriv2KernelL2 :
    (deriv2KernelL2 : ℝ × ℝ → ℝ) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      Function.uncurry deriv2Kernel := by exact MemLp.coeFn_toLp _

/-- The Green integral operator `K : L²([0, 1]) →L[ℝ] L²([0, 1])`. -/
def deriv2Op : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  hilbertSchmidtIntegralCLM deriv2KernelL2
theorem deriv2Op_def : deriv2Op = hilbertSchmidtIntegralCLM deriv2KernelL2 := by rfl
/-- Compactness of `deriv2Op`. -/
theorem isCompactOperator_deriv2Op : IsCompactOperator deriv2Op := by
  exact isCompactOperator_hilbertSchmidtIntegralCLM deriv2KernelL2
/-- Self-adjointness of `deriv2Op`. -/
theorem isSelfAdjoint_deriv2Op : IsSelfAdjoint deriv2Op := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq (adjointKernelL2_eq_iff.2 ?_)
  have hswap := (Measure.measurePreserving_swap (μ := unitIccMeasure)
    (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp coeFn_deriv2KernelL2
  filter_upwards [hswap, coeFn_deriv2KernelL2] with q hq1 hq2
  change deriv2KernelL2 q.swap = deriv2KernelL2 q
  rw [show deriv2KernelL2 q.swap = (deriv2KernelL2 ∘ Prod.swap) q from rfl, hq1, hq2]
  rcases q with ⟨x, y⟩; simp [deriv2Kernel_comm]

/-- Continuous pointwise representative `(Kf)(x) = ∫ y in 0..1, κ(x, y) * f(y)` for `f ∈ L²`. -/
def deriv2Integral (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, deriv2Kernel x y * f y
theorem deriv2Integral_def (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2Integral f x = ∫ y in (0 : ℝ)..1, deriv2Kernel x y * f y := by rfl
theorem deriv2Integral_apply (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2Integral f x = ∫ y in (0 : ℝ)..1, deriv2Kernel x y * f y := by rfl
/-- `deriv2Op f` agrees almost everywhere on `[0, 1]` with `deriv2Integral f`. -/
theorem coeFn_deriv2Op (f : Lp ℝ 2 unitIccMeasure) :
    (deriv2Op f : ℝ → ℝ) =ᵐ[unitIccMeasure] deriv2Integral f := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM deriv2KernelL2 f,
    Measure.ae_ae_of_ae_prod coeFn_deriv2KernelL2] with x hx hkx
  rw [deriv2Op_def, hx, deriv2Integral_def, ← integral_unitIccMeasure_eq_intervalIntegral]
  exact integral_congr_ae (hkx.mono fun y hy ↦ by simp [hy])
@[simp]
theorem deriv2Integral_zero (f : Lp ℝ 2 unitIccMeasure) : deriv2Integral f 0 = 0 := by
  rw [deriv2Integral_def]
  have h0 : (∫ y in (0 : ℝ)..1, deriv2Kernel 0 y * f y) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hy; rw [deriv2Kernel_zero_left hy.1.le, zero_mul])
  rw [h0, intervalIntegral.integral_zero]
@[simp]
theorem deriv2Integral_one (f : Lp ℝ 2 unitIccMeasure) : deriv2Integral f 1 = 0 := by
  rw [deriv2Integral_def]
  have h0 : (∫ y in (0 : ℝ)..1, deriv2Kernel 1 y * f y) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hy; rw [deriv2Kernel_one_left hy.2, zero_mul])
  rw [h0, intervalIntegral.integral_zero]
/-- Continuity of `deriv2Integral f` on `ℝ`. -/
theorem continuous_deriv2Integral (f : Lp ℝ 2 unitIccMeasure) : Continuous (deriv2Integral f) := by
  set L : ℝ := ∫ y in (0 : ℝ)..1, |f y|
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hL : ∀ x₁ x₂, |deriv2Integral f x₁ - deriv2Integral f x₂| ≤ L * |x₁ - x₂| := fun x₁ x₂ ↦ by
    have hi₁ :=
      intervalIntegrable_mul_of_Lp_unitIcc (continuous_deriv2Kernel_left x₁).continuousOn f
    have hi₂ :=
      intervalIntegrable_mul_of_Lp_unitIcc (continuous_deriv2Kernel_left x₂).continuousOn f
    rw [deriv2Integral_def, deriv2Integral_def, ← intervalIntegral.integral_sub hi₁ hi₂]
    refine (intervalIntegral.abs_integral_le_integral_abs (a := 0) (b := 1) (μ := volume)
      zero_le_one).trans ((intervalIntegral.integral_mono_ae_restrict zero_le_one (hi₁.sub hi₂).abs
        ((intervalIntegrable_of_Lp_unitIcc f).abs.const_mul |x₁ - x₂|) ?_).trans_eq (by
          rw [intervalIntegral.integral_const_mul, mul_comm]))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_deriv2Kernel_sub_le hy) (abs_nonneg _)
  refine continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε / (L + 1), div_pos hε (by linarith), fun {x'} hx' ↦ ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  calc |deriv2Integral f x' - deriv2Integral f x| ≤ L * |x' - x| := hL x' x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hx'.le hL0
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- First derivative `g'(x) = ∫_x^1 (1 - y) f(y) dy - ∫_0^x y f(y) dy` of `g = Kf`. -/
def deriv2IntegralDeriv (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  (∫ y in x..1, (1 - y) * f y) - (∫ y in (0 : ℝ)..x, y * f y)
theorem deriv2IntegralDeriv_def (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2IntegralDeriv f x = (∫ y in x..1, (1 - y) * f y) - (∫ y in (0 : ℝ)..x, y * f y) := by rfl

private theorem intervalIntegrable_sub_mul_of_Lp (f : Lp ℝ 2 unitIccMeasure) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ (1 - y) * f y) volume a b ∧
      IntervalIntegrable (fun y ↦ y * f y) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact Set.uIcc_subset_Icc ha hb
  have hf01 := (intervalIntegrable_of_Lp_unitIcc f).mono_set hsub
  exact ⟨hf01.continuousOn_mul ((by fun_prop : Continuous fun y : ℝ ↦ 1 - y).continuousOn),
    hf01.continuousOn_mul continuous_id.continuousOn⟩

/-- Primitive representation of `deriv2IntegralDeriv f` on `[0, 1]`. -/
theorem deriv2IntegralDeriv_eq_sub_primitive (f : Lp ℝ 2 unitIccMeasure) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv2IntegralDeriv f x = (∫ y in (0 : ℝ)..1, (1 - y) * f y) - ∫ y in (0 : ℝ)..x, f y := by
  have h1 := (intervalIntegrable_sub_mul_of_Lp f ⟨le_rfl, zero_le_one⟩ hx).1
  have h2 := (intervalIntegrable_sub_mul_of_Lp f hx ⟨zero_le_one, le_rfl⟩).1
  have h3 := (intervalIntegrable_sub_mul_of_Lp f ⟨le_rfl, zero_le_one⟩ hx).2
  rw [deriv2IntegralDeriv_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsub : (∫ y in (0 : ℝ)..x, (1 - y) * f y) + (∫ y in (0 : ℝ)..x, y * f y) =
      ∫ y in (0 : ℝ)..x, f y := by
    rw [← intervalIntegral.integral_add h1 h3]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  linarith

/-- Continuity of `deriv2IntegralDeriv f` on `[0, 1]`. -/
theorem continuousOn_deriv2IntegralDeriv (f : Lp ℝ 2 unitIccMeasure) :
    ContinuousOn (deriv2IntegralDeriv f) (Set.Icc 0 1) := by
  have hprim : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_Lp_unitIcc f) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le zero_le_one] at h
  exact ((continuousOn_const (c := ∫ y in (0 : ℝ)..1, (1 - y) * f y)).sub hprim).congr
    fun _ hx ↦ deriv2IntegralDeriv_eq_sub_primitive f hx

/-- Fundamental-theorem identity `∫ t in 0..x, deriv2IntegralDeriv f t = deriv2Integral f x`. -/
theorem integral_deriv2IntegralDeriv_eq (f : Lp ℝ 2 unitIccMeasure) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, deriv2IntegralDeriv f t = deriv2Integral f x := by
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
  have heq : ∫ t in (0 : ℝ)..x, deriv2IntegralDeriv f t =
      ∫ t in (0 : ℝ)..x, ((∫ y in (0 : ℝ)..1, (1 - y) * f y) - ∫ y in (0 : ℝ)..t, f y) :=
    intervalIntegral.integral_congr fun t ht ↦ deriv2IntegralDeriv_eq_sub_primitive f (hsub ht)
  have hprim_cont : ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..t, f y) (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_Lp_unitIcc f) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦ ∫ y in (0 : ℝ)..1, (1 - y) * f y) volume 0 x :=
    continuousOn_const.intervalIntegrable
  rw [heq, intervalIntegral.integral_sub hc_int (hprim_cont.mono hsub).intervalIntegrable,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  let μx : Measure ℝ := volume.restrict (Set.Ioc 0 x)
  have hf_int : Integrable (f : ℝ → ℝ) μx := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1
    ((intervalIntegrable_of_Lp_unitIcc f).mono_set (by rw [Set.uIcc_of_le zero_le_one]; exact hsub))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hF_int : Integrable (Function.uncurry fun t y ↦ S.indicator (fun q ↦ (f : ℝ → ℝ) q.2) (t, y))
      (μx.prod μx) :=
    (hf_int.comp_snd (μ := μx)).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := integral_integral_swap hF_int
  have hLHS : ∫ t, ∫ y, S.indicator (fun q ↦ (f : ℝ → ℝ) q.2) (t, y) ∂μx ∂μx =
      ∫ t in (0 : ℝ)..x, ∫ y in (0 : ℝ)..t, f y := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le,
      show (fun y ↦ S.indicator (fun q ↦ (f : ℝ → ℝ) q.2) (t, y)) =
        (Set.Iic t).indicator (f : ℝ → ℝ) from funext fun y ↦ by by_cases h : y ≤ t <;> simp [S, h],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioc_of_le ht.2]
  have hRHS : ∫ y, ∫ t, S.indicator (fun q ↦ (f : ℝ → ℝ) q.2) (t, y) ∂μx ∂μx =
      ∫ y in (0 : ℝ)..x, (x - y) * f y := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have h_ind : (fun t ↦ S.indicator (fun q ↦ (f : ℝ → ℝ) q.2) (t, y)) =
        (Set.Ici y).indicator (fun _ ↦ (f : ℝ → ℝ) y) := funext fun t ↦ by
      by_cases h : y ≤ t <;> simp [S, h]
    have hinter : Set.Ici y ∩ Set.Ioc 0 x = Set.Icc y x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans_le h1, h2⟩⟩
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ici, integral_const,
      Measure.real, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ici,
      hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hy.2), smul_eq_mul]
  rw [← hLHS, hswap, hRHS]
  have h01 := (intervalIntegrable_sub_mul_of_Lp f ⟨le_rfl, zero_le_one⟩ hx).1
  have hx1 := (intervalIntegrable_sub_mul_of_Lp f hx ⟨zero_le_one, le_rfl⟩).1
  have h0x_xy : IntervalIntegrable (fun y ↦ (x - y) * f y) volume 0 x :=
    ((intervalIntegrable_of_Lp_unitIcc f).mono_set
      (by rw [Set.uIcc_of_le zero_le_one]; exact hsub)).continuousOn_mul
      ((by fun_prop : Continuous fun y : ℝ ↦ x - y).continuousOn)
  have hk_01 := intervalIntegrable_mul_of_Lp_unitIcc (continuous_deriv2Kernel_left x).continuousOn f
  have hk_0x : IntervalIntegrable (fun y ↦ deriv2Kernel x y * f y) volume 0 x :=
    hk_01.mono_set (by rw [Set.uIcc_of_le zero_le_one]; exact hsub)
  have hk_x1 : IntervalIntegrable (fun y ↦ deriv2Kernel x y * f y) volume x 1 := hk_01.mono_set
    (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.2]; exact Set.Icc_subset_Icc_left hx.1)
  have hsplit_k : deriv2Integral f x =
      (∫ y in (0 : ℝ)..x, y * (1 - x) * f y) + ∫ y in x..1, x * (1 - y) * f y := by
    rw [deriv2Integral_def, ← intervalIntegral.integral_add_adjacent_intervals hk_0x hk_x1]
    exact congrArg₂ (· + ·)
      (intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx.1] at hy; rw [deriv2Kernel_eq_of_ge hy.2, mul_assoc])
      (intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx.2] at hy; rw [deriv2Kernel_eq_of_le hy.1, mul_assoc])
  have h_sub_0x : x * (∫ y in (0 : ℝ)..x, (1 - y) * f y) - ∫ y in (0 : ℝ)..x, (x - y) * f y =
      ∫ y in (0 : ℝ)..x, y * (1 - x) * f y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h01.const_mul x)
      h0x_xy]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have h_x1 : x * ∫ y in x..1, (1 - y) * f y = ∫ y in x..1, x * (1 - y) * f y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hsplit_k, ← intervalIntegral.integral_add_adjacent_intervals h01 hx1, mul_add]; linarith

/-- Differentiability of `deriv2Integral f` on `(0, 1)` with derivative `deriv2IntegralDeriv f`. -/
theorem hasDerivAt_deriv2Integral (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv2Integral f) (deriv2IntegralDeriv f x) x := by
  have hint : IntervalIntegrable (deriv2IntegralDeriv f) volume 0 x :=
    ((continuousOn_deriv2IntegralDeriv f).mono (by
      rw [Set.uIcc_of_le hx.1.le]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (deriv2IntegralDeriv f) (𝓝 x) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      ((continuousOn_deriv2IntegralDeriv f).mono Set.Ioo_subset_Icc_self) x hx
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((continuousOn_deriv2IntegralDeriv f).continuousAt (Icc_mem_nhds hx.1 hx.2))
  exact hFTC.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
    (integral_deriv2IntegralDeriv_eq f (Set.Ioo_subset_Icc_self ht)).symm)

end Deriv2KernelAndOperator

/-! ### Continuous Dirichlet Sine Spectral Decomposition -/

section ContinuousSpectralDecomposition

/-- Normalized Dirichlet sine basis functions `v_j(x) = √2 sin((j + 1) π x)` (`0`-indexed). -/
def sinBasisFun (j : ℕ) (x : ℝ) : ℝ := Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * x)
theorem sinBasisFun_def (j : ℕ) (x : ℝ) :
    sinBasisFun j x = Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * x) := by rfl
/-- Continuity of `sinBasisFun j` on `ℝ`. -/
@[fun_prop]
theorem continuous_sinBasisFun (j : ℕ) : Continuous (sinBasisFun j) := by
  change Continuous fun x ↦ Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * x); fun_prop
/-- Membership of `sinBasisFun j` in `L²([0, 1])`. -/
theorem memLp_sinBasisFun (j : ℕ) : MemLp (sinBasisFun j) 2 unitIccMeasure := by
  exact memLp_unitIccMeasure_of_continuousOn (continuous_sinBasisFun j).continuousOn
/-- `sinBasisFun j` embedded in `Lp ℝ 2 unitIccMeasure`. -/
def sinBasisFunL2 (j : ℕ) : Lp ℝ 2 unitIccMeasure := (memLp_sinBasisFun j).toLp (sinBasisFun j)
theorem sinBasisFunL2_def (j : ℕ) :
    sinBasisFunL2 j = (memLp_sinBasisFun j).toLp (sinBasisFun j) := by rfl
/-- Almost-everywhere representative of `sinBasisFunL2 j`. -/
theorem coeFn_sinBasisFunL2 (j : ℕ) :
    (sinBasisFunL2 j : ℝ → ℝ) =ᵐ[unitIccMeasure] sinBasisFun j := by
  exact MemLp.coeFn_toLp (memLp_sinBasisFun j)

private theorem integral_cos_int_mul_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (m * Real.pi * x) = 0 := by
  have hm_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (m * Real.pi * t) / (m * Real.pi))
        (Real.cos (m * Real.pi * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    exact (((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x hd).div_const
      ((m : ℝ) * Real.pi)).congr_deriv (by field_simp [hm_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ Real.cos (m * Real.pi * x)).intervalIntegrable 0 1)]
  simp [Real.sin_int_mul_pi]

/-- Orthonormality of `sinBasisFunL2` in `L²([0, 1])`. -/
theorem orthonormal_sinBasisFunL2 : Orthonormal ℝ sinBasisFunL2 := by
  rw [orthonormal_iff_ite]; intro i j
  rw [sinBasisFunL2, inner_toLp_unitIccMeasure (memLp_sinBasisFun i),
    intervalIntegral_mul_ae_eq (coeFn_sinBasisFunL2 j)]
  have hprod : ∀ y : ℝ, sinBasisFun i y * sinBasisFun j y =
      Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y) -
        Real.cos ((((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * y) := fun y ↦ by
    rw [sinBasisFun_def, sinBasisFun_def]
    have ha : ((i + 1 : ℕ) : ℝ) * Real.pi * y - ((j + 1 : ℕ) : ℝ) * Real.pi * y =
        (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    have hb : ((i + 1 : ℕ) : ℝ) * Real.pi * y + ((j + 1 : ℕ) : ℝ) * Real.pi * y =
        (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    have hcos : Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y) -
        Real.cos ((((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * y) =
        2 * Real.sin ((i + 1 : ℕ) * Real.pi * y) * Real.sin ((j + 1 : ℕ) * Real.pi * y) := by
      rw [← ha, ← hb, Real.cos_sub, Real.cos_add]; ring
    rw [hcos, show Real.sqrt 2 * Real.sin ((i + 1 : ℕ) * Real.pi * y) *
        (Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * y)) =
        (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sin ((i + 1 : ℕ) * Real.pi * y) * Real.sin ((j + 1 : ℕ) * Real.pi * y)) by ring,
      Real.mul_self_sqrt (by norm_num)]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    integral_cos_int_mul_pi (by omega : (i : ℤ) + (j : ℤ) + 2 ≠ 0), sub_zero]
  by_cases hij : i = j
  · subst hij; simp
  · rw [integral_cos_int_mul_pi (by omega : (i : ℤ) - (j : ℤ) ≠ 0), ite_eq_right_iff.2 (by tauto)]

/-- Interval-integral orthonormality of `sinBasisFun`. -/
theorem integral_sinBasisFun_mul_sinBasisFun (i j : ℕ) :
    ∫ y in (0 : ℝ)..1, sinBasisFun i y * sinBasisFun j y = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 orthonormal_sinBasisFunL2 i j
  rwa [sinBasisFunL2_def, inner_toLp_unitIccMeasure (memLp_sinBasisFun i),
    intervalIntegral_mul_ae_eq (coeFn_sinBasisFunL2 j)] at h

/-- Density / trivial orthogonal complement of the span of `sinBasisFunL2` in `L²([0, 1])`. -/
theorem orthogonal_span_sinBasisFunL2_eq_bot :
    (Submodule.span ℝ (Set.range sinBasisFunL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg
  have h_orth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..1, g x * Real.sin (k * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hinner : ⟪sinBasisFunL2 j, g⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).1 hg _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [sinBasisFunL2, inner_toLp_unitIccMeasure (memLp_sinBasisFun j)] at hinner
    have hfactor : ∫ y in (0 : ℝ)..1, sinBasisFun j y * g y =
        Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
          g y * Real.sin ((j.succ : ℕ) * Real.pi * (y - 0) / (1 - 0)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        rw [sinBasisFun_def, sub_zero, sub_zero, div_one]; ring
    rw [hfactor, mul_eq_zero] at hinner
    exact hinner.resolve_left (Real.sqrt_ne_zero'.2 (by norm_num))
  have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioc 0 1)) := by
    rw [← unitIccMeasure_eq_Ioc]; exact Lp.memLp g
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (hg_mem.integrable one_le_two) h_orth
  rw [← unitIccMeasure_eq_Ioc] at hae
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 unitIccMeasure).symm)

/-- Complete orthonormal Dirichlet sine Hilbert basis of `L²([0, 1])`. -/
def sinBasisL2 : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIccMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sinBasisFunL2 orthogonal_span_sinBasisFunL2_eq_bot
@[simp]
theorem coe_sinBasisL2 : ⇑sinBasisL2 = sinBasisFunL2 := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot
    orthonormal_sinBasisFunL2 orthogonal_span_sinBasisFunL2_eq_bot
/-- Almost-everywhere representative of `sinBasisL2 j`. -/
theorem coeFn_sinBasisL2 (j : ℕ) : (sinBasisL2 j : ℝ → ℝ) =ᵐ[unitIccMeasure] sinBasisFun j := by
  rw [coe_sinBasisL2]; exact coeFn_sinBasisFunL2 j
/-- Inner product with `sinBasisL2 j` as an interval integral on `0..1`. -/
theorem inner_sinBasisL2_left (j : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    ⟪sinBasisL2 j, f⟫_ℝ = ∫ y in (0 : ℝ)..1, sinBasisFun j y * f y := by
  rw [coe_sinBasisL2, sinBasisFunL2_def, inner_toLp_unitIccMeasure (memLp_sinBasisFun j)]

/-- Continuous singular values `σ_j = ((j + 1) π)^{-2}` (`0`-indexed) of `deriv2Op`. -/
def deriv2SingularValue (j : ℕ) : ℝ := (((j + 1 : ℕ) * Real.pi) ^ 2)⁻¹
theorem deriv2SingularValue_def (j : ℕ) :
    deriv2SingularValue j = (((j + 1 : ℕ) * Real.pi) ^ 2)⁻¹ := by rfl
/-- Strict positivity of `deriv2SingularValue j`. -/
theorem deriv2SingularValue_pos (j : ℕ) : 0 < deriv2SingularValue j := by
  rw [deriv2SingularValue_def]; positivity

private theorem integral_deriv2Kernel_mul_sin (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∫ y in (0 : ℝ)..1, deriv2Kernel x y * Real.sin ((j + 1 : ℕ) * Real.pi * y) =
      deriv2SingularValue j * Real.sin ((j + 1 : ℕ) * Real.pi * x) := by
  set a : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi
  have ha_ne : a ≠ 0 := by positivity
  let F₁ : ℝ → ℝ := fun y ↦ Real.sin (a * y) / a ^ 2 - y * Real.cos (a * y) / a
  let F₂ : ℝ → ℝ := fun y ↦ -Real.sin (a * y) / a ^ 2 - (1 - y) * Real.cos (a * y) / a
  have hF₁ : ∀ y ∈ Set.uIcc 0 x, HasDerivAt F₁ (y * Real.sin (a * y)) y := fun y _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ a * t) a y := by simpa using (hasDerivAt_id y).const_mul a
    have hsin : HasDerivAt (fun t ↦ Real.sin (a * t) / a ^ 2) (Real.cos (a * y) / a) y :=
      (((Real.hasDerivAt_sin (a * y)).comp y hd).div_const (a ^ 2)).congr_deriv (by field_simp)
    have hcos : HasDerivAt (fun t ↦ t * Real.cos (a * t) / a)
        (Real.cos (a * y) / a - y * Real.sin (a * y)) y := by
      have h := ((hasDerivAt_id y).fun_mul ((Real.hasDerivAt_cos (a * y)).comp y hd)).div_const a
      refine h.congr_deriv ?_; dsimp only [Function.comp_def, id_eq]; field_simp [ha_ne]; ring
    exact (hsin.fun_sub hcos).congr_deriv (by ring)
  have hF₂ : ∀ y ∈ Set.uIcc x 1, HasDerivAt F₂ ((1 - y) * Real.sin (a * y)) y := fun y _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ a * t) a y := by simpa using (hasDerivAt_id y).const_mul a
    have hsin : HasDerivAt (fun t ↦ -Real.sin (a * t) / a ^ 2) (-Real.cos (a * y) / a) y :=
      ((((Real.hasDerivAt_sin (a * y)).comp y hd).neg).div_const (a ^ 2)).congr_deriv
        (by field_simp [ha_ne])
    have hcos : HasDerivAt (fun t ↦ (1 - t) * Real.cos (a * t) / a)
        (-Real.cos (a * y) / a - (1 - y) * Real.sin (a * y)) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa [Pi.sub_def] using (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
      have h := (h1.mul ((Real.hasDerivAt_cos (a * y)).comp y hd)).div_const a
      refine h.congr_deriv ?_; dsimp only [Function.comp_def]; field_simp [ha_ne]; ring
    exact (hsin.fun_sub hcos).congr_deriv (by ring)
  have hsplit : ∫ y in (0 : ℝ)..1, deriv2Kernel x y * Real.sin (a * y) =
      (∫ y in (0 : ℝ)..x, deriv2Kernel x y * Real.sin (a * y)) +
        ∫ y in x..1, deriv2Kernel x y * Real.sin (a * y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 x)
      ((by fun_prop : Continuous _).intervalIntegrable x 1)).symm
  have hL : ∫ y in (0 : ℝ)..x, deriv2Kernel x y * Real.sin (a * y) =
      (1 - x) * ∫ y in (0 : ℝ)..x, y * Real.sin (a * y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1] at hy; rw [deriv2Kernel_eq_of_ge hy.2]; ring
  have hR : ∫ y in x..1, deriv2Kernel x y * Real.sin (a * y) =
      x * ∫ y in x..1, (1 - y) * Real.sin (a * y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.2] at hy; rw [deriv2Kernel_eq_of_le hy.1]; ring
  have hF₂1 : F₂ 1 = 0 := by
    simp [F₂, show Real.sin a = 0 by simpa [a] using Real.sin_nat_mul_pi (j + 1)]
  rw [hsplit, hL, hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁
      ((by fun_prop : Continuous _).intervalIntegrable 0 x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂
      ((by fun_prop : Continuous _).intervalIntegrable x 1),
    show F₁ 0 = 0 by simp [F₁], hF₂1, deriv2SingularValue_def]
  simp only [F₁, F₂, sub_zero, zero_sub]; field_simp [ha_ne]; ring

/-- Pointwise eigenfunction identity `(K v_j)(x) = σ_j v_j(x)` on `[0, 1]`. -/
theorem deriv2Integral_sinBasisL2 (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    deriv2Integral (sinBasisL2 j) x = deriv2SingularValue j * sinBasisFun j x := by
  rw [deriv2Integral_def, intervalIntegral_mul_ae_eq (coeFn_sinBasisL2 j)]
  have hfactor : ∫ y in (0 : ℝ)..1, deriv2Kernel x y * sinBasisFun j y =
      Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
        deriv2Kernel x y * Real.sin ((j + 1 : ℕ) * Real.pi * y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [sinBasisFun_def]; ring
  rw [hfactor, integral_deriv2Kernel_mul_sin j hx, sinBasisFun_def]; ring

/-- Eigenfunction identity `deriv2Op (sinBasisL2 j) = deriv2SingularValue j • sinBasisL2 j`. -/
theorem deriv2Op_sinBasisL2 (j : ℕ) :
    deriv2Op (sinBasisL2 j) = deriv2SingularValue j • sinBasisL2 j := by
  refine Lp.ext ?_
  filter_upwards [coeFn_deriv2Op (sinBasisL2 j),
    Lp.coeFn_smul (deriv2SingularValue j) (sinBasisL2 j),
    coeFn_sinBasisL2 j, ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, deriv2Integral_sinBasisL2 j hx]

/-- Exact continuous singular values of `deriv2Op` (Lemma `\ref{lem0}`, `\eqref{s1:e0}`):
`((deriv2Op).singularValue n : ℝ) = ((n + 1) π)⁻²`. -/
theorem singularValue_deriv2Op (n : ℕ) :
    ((deriv2Op).singularValue n : ℝ) = deriv2SingularValue n := by
  have hpair : Pairwise fun i j : ℕ ↦ ⟪deriv2Op (sinBasisL2 i), deriv2Op (sinBasisL2 j)⟫_ℝ = 0 := by
    intro i j hij
    rw [deriv2Op_sinBasisL2 i, deriv2Op_sinBasisL2 j, inner_smul_left, inner_smul_right,
      conj_trivial, sinBasisL2.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm : ∀ m : ℕ, ‖deriv2Op (sinBasisL2 m)‖ = deriv2SingularValue m := fun m ↦ by
    rw [deriv2Op_sinBasisL2 m, norm_smul, Real.norm_eq_abs,
      abs_of_pos (deriv2SingularValue_pos m), sinBasisL2.orthonormal.1 m, mul_one]
  have hanti : Antitone deriv2SingularValue := fun i j hij ↦ by
    rw [deriv2SingularValue_def, deriv2SingularValue_def]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hij 1))
      Real.pi_nonneg
  refine le_antisymm ?_ ?_
  · exact NNReal.coe_le_coe.mpr (sinBasisL2.singularValue_le_of_pairwise_inner_eq_zero hpair
      (s := Finset.range n) (Finset.card_range n).le
      (c := ⟨deriv2SingularValue n, (deriv2SingularValue_pos n).le⟩) fun i hi ↦ by
        rw [hnorm i]
        exact hanti (by by_contra! hlt; exact hi (Finset.mem_range.mpr hlt)))
  · exact sinBasisL2.le_singularValue_of_pairwise_inner_eq_zero hpair
      (s := Finset.range (n + 1)) (by rw [Finset.card_range]; omega) fun i hi ↦ by
        rw [hnorm i]
        exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end ContinuousSpectralDecomposition

/-! ### General Semi-Discrete Operators and Design-Matrix SVD -/

section SemiDiscreteGeneral

/-- The kernel slice `y ↦ κ(x, y)` embedded in `L²([0, 1])`. -/
def kernelSliceL2 (κ : ℝ → ℝ → ℝ) (x : ℝ) (hx : ContinuousOn (κ x) (Set.Icc 0 1)) :
    Lp ℝ 2 unitIccMeasure :=
  (memLp_unitIccMeasure_of_continuousOn hx).toLp (κ x)
theorem kernelSliceL2_def (κ : ℝ → ℝ → ℝ) (x : ℝ) (hx : ContinuousOn (κ x) (Set.Icc 0 1)) :
    kernelSliceL2 κ x hx = (memLp_unitIccMeasure_of_continuousOn hx).toLp (κ x) := by rfl
/-- Almost-everywhere representative of `kernelSliceL2 κ x hx`. -/
theorem coeFn_kernelSliceL2 (κ : ℝ → ℝ → ℝ) (x : ℝ) (hx : ContinuousOn (κ x) (Set.Icc 0 1)) :
    (kernelSliceL2 κ x hx : ℝ → ℝ) =ᵐ[unitIccMeasure] κ x := by
  exact MemLp.coeFn_toLp (memLp_unitIccMeasure_of_continuousOn hx)
/-- Riesz representation identity `⟪kernelSliceL2 κ x hx, f⟫_ℝ = ∫ y in 0..1, κ x y * f y`. -/
theorem inner_kernelSliceL2_left (κ : ℝ → ℝ → ℝ) (x : ℝ) (hx : ContinuousOn (κ x) (Set.Icc 0 1))
    (f : Lp ℝ 2 unitIccMeasure) : ⟪kernelSliceL2 κ x hx, f⟫_ℝ = ∫ y in (0 : ℝ)..1, κ x y * f y := by
  exact inner_toLp_unitIccMeasure (memLp_unitIccMeasure_of_continuousOn hx) f

/-- General scaled semi-discrete operator `K_m : L²([0, 1]) →L[ℝ] ℝ^m` on evaluation grid `ξ`. -/
def semiDiscreteOp (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ)
    (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1)) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun l ↦ scale • innerSL ℝ (kernelSliceL2 κ (ξ l) (hκ l)))
/-- Coordinate evaluation of `semiDiscreteOp`. -/
theorem semiDiscreteOp_apply (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ)
    (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1))
    (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    semiDiscreteOp κ ξ scale hκ f l = scale * ∫ y in (0 : ℝ)..1, κ (ξ l) y * f y := by
  change (scale • innerSL ℝ (kernelSliceL2 κ (ξ l) (hκ l))) f = _
  rw [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_kernelSliceL2_left]
/-- Explicit formula for the Hilbert adjoint `(semiDiscreteOp κ ξ scale hκ).adjoint`. -/
theorem semiDiscreteOp_adjoint (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ)
    (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1))
    (w : EuclideanSpace ℝ (Fin m)) :
    (semiDiscreteOp κ ξ scale hκ).adjoint w =
      scale • ∑ l : Fin m, w l • kernelSliceL2 κ (ξ l) (hκ l) := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    inner_smul_right, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_trivial, semiDiscreteOp_apply, inner_smul_right, real_inner_comm,
    inner_kernelSliceL2_left]; ring

/-- Scaled kernel Gram / design matrix `(T_m)_{ij} = scale^2 ∫_0^1 κ(ξ_i, y) κ(ξ_j, y) dy`. -/
def designMatrix (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ scale ^ 2 * ∫ y in (0 : ℝ)..1, κ (ξ i) y * κ (ξ j) y
theorem designMatrix_def (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ) :
    designMatrix κ ξ scale =
      Matrix.of fun i j ↦ scale ^ 2 * ∫ y in (0 : ℝ)..1, κ (ξ i) y * κ (ξ j) y := by rfl
@[simp] theorem designMatrix_apply (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ)
    (i j : Fin m) :
    designMatrix κ ξ scale i j = scale ^ 2 * ∫ y in (0 : ℝ)..1, κ (ξ i) y * κ (ξ j) y := by rfl
/-- Symmetry `(designMatrix κ ξ scale)ᵀ = designMatrix κ ξ scale`. -/
theorem designMatrix_transpose (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ) :
    (designMatrix κ ξ scale)ᵀ = designMatrix κ ξ scale := by
  ext i j; simp [designMatrix_apply, mul_comm]
/-- `designMatrix κ ξ scale` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_designMatrix (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (scale : ℝ) :
    (designMatrix κ ξ scale).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact designMatrix_transpose κ ξ scale

private theorem inner_kernelSliceL2_kernelSliceL2 (κ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ)
    (hx₁ : ContinuousOn (κ x₁) (Set.Icc 0 1)) (hx₂ : ContinuousOn (κ x₂) (Set.Icc 0 1)) :
    ⟪kernelSliceL2 κ x₁ hx₁, kernelSliceL2 κ x₂ hx₂⟫_ℝ = ∫ y in (0 : ℝ)..1, κ x₁ y * κ x₂ y := by
  rw [inner_kernelSliceL2_left, intervalIntegral_mul_ae_eq (coeFn_kernelSliceL2 κ x₂ hx₂)]

/-- Operator identity `K_m ∘ K_m^* = T_m` on `EuclideanSpace ℝ (Fin m)`. -/
theorem semiDiscreteOp_comp_adjoint_eq_designMatrix (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (scale : ℝ) (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1)) :
    (semiDiscreteOp κ ξ scale hκ).comp (semiDiscreteOp κ ξ scale hκ).adjoint =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (designMatrix κ ξ scale) := by
  ext w i
  rw [ContinuousLinearMap.comp_apply, semiDiscreteOp_adjoint,
    show (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (designMatrix κ ξ scale) w) i =
      (designMatrix κ ξ scale *ᵥ w.ofLp) i from rfl, Matrix.mulVec, dotProduct]
  have h_eval : semiDiscreteOp κ ξ scale hκ
      (scale • ∑ j : Fin m, w j • kernelSliceL2 κ (ξ j) (hκ j)) i =
      scale * ⟪kernelSliceL2 κ (ξ i) (hκ i),
        scale • ∑ j : Fin m, w j • kernelSliceL2 κ (ξ j) (hκ j)⟫_ℝ := by
    rw [semiDiscreteOp_apply, inner_kernelSliceL2_left]
  rw [h_eval]
  simp_rw [inner_smul_right, inner_sum, inner_smul_right, inner_kernelSliceL2_kernelSliceL2,
    designMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Singular value decomposition of `semiDiscreteOp` induced by a strictly positive orthonormal
eigenbasis `(lam, w)` of `designMatrix`, including `(ker K_m)ᗮ = span(v)` and its orthogonal
projection expansion. -/
theorem semiDiscrete_svd_of_designMatrix_eig (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (scale : ℝ) (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1))
    (w : Fin m → EuclideanSpace ℝ (Fin m)) (hw : Orthonormal ℝ w)
    (lam : Fin m → ℝ) (hlam : ∀ j, 0 < lam j)
    (heig : ∀ j, designMatrix κ ξ scale *ᵥ (w j).ofLp = lam j • (w j).ofLp) :
    let K_m := semiDiscreteOp κ ξ scale hκ
    let σ := fun j ↦ Real.sqrt (lam j)
    let v := fun j ↦ (σ j)⁻¹ • K_m.adjoint (w j)
    Orthonormal ℝ v ∧ (∀ j, K_m (v j) = σ j • w j) ∧ (∀ j, K_m.adjoint (w j) = σ j • v j) ∧
      Submodule.span ℝ (Set.range v) =
        (LinearMap.ker (K_m : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ ∧
      (∀ f : Lp ℝ 2 unitIccMeasure,
        (LinearMap.ker (K_m : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ.starProjection
          f = ∑ j : Fin m, ⟪f, v j⟫_ℝ • v j) := by
  intro K_m σ v
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ Real.sqrt_pos.2 (hlam j)
  have hσ_sq : ∀ j, σ j * σ j = lam j := fun j ↦ Real.mul_self_sqrt (hlam j).le
  have h_adj_apply : ∀ j, K_m.adjoint (w j) = σ j • v j := fun j ↦ by
    simp only [v, smul_smul, mul_inv_cancel₀ (hσ_pos j).ne', one_smul]
  have h_km_adj : ∀ j, K_m (K_m.adjoint (w j)) = lam j • w j := fun j ↦ by
    have hcomp := DFunLike.congr_fun
      (semiDiscreteOp_comp_adjoint_eq_designMatrix κ ξ scale hκ) (w j)
    rw [ContinuousLinearMap.comp_apply] at hcomp; rw [hcomp]; ext l
    change (designMatrix κ ξ scale *ᵥ (w j).ofLp) l = _; rw [heig j]; rfl
  have h_km_v : ∀ j, K_m (v j) = σ j • w j := fun j ↦ by
    simp only [v, map_smul, h_km_adj j, smul_smul]
    rw [show (σ j)⁻¹ * lam j = σ j by rw [← hσ_sq j]; field_simp [(hσ_pos j).ne']]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [v, inner_smul_left, inner_smul_right]
    rw [ContinuousLinearMap.adjoint_inner_right, h_km_adj i, inner_smul_left,
      orthonormal_iff_ite.1 hw i j]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one, map_inv₀, conj_trivial]
      rw [← hσ_sq i]; field_simp [(hσ_pos i).ne']
    · simp [hij]
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
  have h_ker_eq :
      LinearMap.ker (K_m : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
        (Submodule.span ℝ (Set.range v))ᗮ := by
    ext f; rw [LinearMap.mem_ker, Submodule.mem_orthogonal']
    refine ⟨fun hf u hu ↦ Submodule.span_induction (by
        rintro _ ⟨j, rfl⟩
        rw [show v j = (σ j)⁻¹ • K_m.adjoint (w j) from rfl, inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, show K_m f = 0 from hf, inner_zero_left,
          mul_zero]) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu, fun h ↦ ?_⟩
    have h_orth_w : ∀ y ∈ Submodule.span ℝ (Set.range w), ⟪K_m f, y⟫_ℝ = 0 := fun y hy ↦
      Submodule.span_induction (by
        rintro _ ⟨j, rfl⟩
        have hvj := h (v j) (Submodule.subset_span ⟨j, rfl⟩)
        simp only [v, inner_smul_right, ContinuousLinearMap.adjoint_inner_right] at hvj
        exact (mul_eq_zero.1 hvj).resolve_left (inv_ne_zero (hσ_pos j).ne'))
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun a _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    exact inner_self_eq_zero.1 (h_orth_w (K_m f) (hw_span ▸ trivial))
  have h_span_eq : Submodule.span ℝ (Set.range v) =
      (LinearMap.ker (K_m : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have : CompleteSpace (Submodule.span ℝ (Set.range v)) := FiniteDimensional.completeSpace ℝ _
    rw [h_ker_eq, Submodule.orthogonal_orthogonal]
  have h_proj : ∀ f : Lp ℝ 2 unitIccMeasure,
      (LinearMap.ker (K_m : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ.starProjection
        f = ∑ j : Fin m, ⟪f, v j⟫_ℝ • v j := fun f ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [← h_span_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro y hy; rw [← h_span_eq] at hy; rw [inner_sub_left, sub_eq_zero]
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [inner_add_right, inner_add_right, ha, hb]) (fun a _ _ ha ↦ by
        rw [inner_smul_right, inner_smul_right, ha]) hy
      rintro _ ⟨i, rfl⟩; rw [sum_inner]
      simp only [inner_smul_left, orthonormal_iff_ite.1 hv_ortho _ i, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, conj_trivial]
  exact ⟨hv_ortho, h_km_v, h_adj_apply, h_span_eq, h_proj⟩

/-- Expansion of a spectral cut-off sum `∑ j ∈ s, (⟪g, w j⟫ / σ_j) • v_j` in the Riesz representer
basis `{kernelSliceL2 κ (ξ l) _}` with coefficients `α_l = ∑ j ∈ s, (⟪g, w j⟫ / lam j) * w j l`. -/
theorem semiDiscrete_estimator_eq_sum_kernelSliceL2 (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (scale : ℝ) (hκ : ∀ l : Fin m, ContinuousOn (κ (ξ l)) (Set.Icc 0 1))
    (w : Fin m → EuclideanSpace ℝ (Fin m)) (lam : Fin m → ℝ)
    (hlam : ∀ j, 0 < lam j) (s : Finset (Fin m)) (g : EuclideanSpace ℝ (Fin m)) :
    let K_m := semiDiscreteOp κ ξ scale hκ
    let σ := fun j ↦ Real.sqrt (lam j)
    let v := fun j ↦ (σ j)⁻¹ • K_m.adjoint (w j)
    ∑ j ∈ s, (⟪g, w j⟫_ℝ / σ j) • v j =
      scale • ∑ l : Fin m,
        (∑ j ∈ s, (⟪g, w j⟫_ℝ / lam j) * w j l) • kernelSliceL2 κ (ξ l) (hκ l) := by
  intro K_m σ v
  have hterm : ∀ j : Fin m, (⟪g, w j⟫_ℝ / σ j) • v j =
      scale • ∑ l : Fin m, ((⟪g, w j⟫_ℝ / lam j) * w j l) • kernelSliceL2 κ (ξ l) (hκ l) := by
    intro j; have hσ_sq : σ j * σ j = lam j := Real.mul_self_sqrt (hlam j).le
    rw [show v j = (σ j)⁻¹ • K_m.adjoint (w j) from rfl, semiDiscreteOp_adjoint,
      smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, ← hσ_sq]; ring
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_comm (s := s) (t := Finset.univ)]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_smul]

/-- Normalized adjoint semi-discrete operator `Q_m : L²([0, 1]) →L[ℝ] ℝ^m`. -/
def adjointSemiDiscreteOp (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (hκ : ∀ l : Fin m, ContinuousOn (fun x ↦ κ x (ξ l)) (Set.Icc 0 1)) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  semiDiscreteOp (fun x y ↦ κ y x) ξ (Real.sqrt (m : ℝ))⁻¹ hκ
/-- Coordinate evaluation of `adjointSemiDiscreteOp`. -/
theorem adjointSemiDiscreteOp_apply (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (hκ : ∀ l : Fin m, ContinuousOn (fun x ↦ κ x (ξ l)) (Set.Icc 0 1))
    (g : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    adjointSemiDiscreteOp κ ξ hκ g l =
      (Real.sqrt (m : ℝ))⁻¹ * ∫ x in (0 : ℝ)..1, κ x (ξ l) * g x := by
  exact semiDiscreteOp_apply (fun x y ↦ κ y x) ξ (Real.sqrt (m : ℝ))⁻¹ hκ g l

/-- Normalized adjoint design matrix `(S_m)_{ij} = m⁻¹ ∫_0^1 κ(x, ξ_i) κ(x, ξ_j) dx`. -/
def adjointDesignMatrix (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  designMatrix (fun x y ↦ κ y x) ξ (Real.sqrt (m : ℝ))⁻¹
/-- Matrix-entry formula for `adjointDesignMatrix`. -/
theorem adjointDesignMatrix_apply (κ : ℝ → ℝ → ℝ) {m : ℕ} (ξ : Fin m → ℝ) (i j : Fin m) :
    adjointDesignMatrix κ ξ i j = (m : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, κ x (ξ i) * κ x (ξ j) := by
  rw [adjointDesignMatrix, designMatrix_apply, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Operator identity `Q_m ∘ Q_m^* = S_m`. -/
theorem adjointSemiDiscreteOp_comp_adjoint_eq_adjointDesignMatrix (κ : ℝ → ℝ → ℝ) {m : ℕ}
    (ξ : Fin m → ℝ) (hκ : ∀ l : Fin m, ContinuousOn (fun x ↦ κ x (ξ l)) (Set.Icc 0 1)) :
    (adjointSemiDiscreteOp κ ξ hκ).comp (adjointSemiDiscreteOp κ ξ hκ).adjoint =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (adjointDesignMatrix κ ξ) := by
  exact semiDiscreteOp_comp_adjoint_eq_designMatrix (fun x y ↦ κ y x) ξ (Real.sqrt (m : ℝ))⁻¹ hκ

/-- Singular value decomposition of `adjointSemiDiscreteOp` induced by a strictly positive
orthonormal eigenbasis `(rho, w)` of `adjointDesignMatrix`. -/
theorem adjointSemiDiscrete_svd_of_adjointDesignMatrix_eig (κ : ℝ → ℝ → ℝ) {m : ℕ}
    (ξ : Fin m → ℝ) (hκ : ∀ l : Fin m, ContinuousOn (fun x ↦ κ x (ξ l)) (Set.Icc 0 1))
    (w : Fin m → EuclideanSpace ℝ (Fin m)) (hw : Orthonormal ℝ w)
    (rho : Fin m → ℝ) (hrho : ∀ j, 0 < rho j)
    (heig : ∀ j, adjointDesignMatrix κ ξ *ᵥ (w j).ofLp = rho j • (w j).ofLp) :
    let Q_m := adjointSemiDiscreteOp κ ξ hκ
    let σ' := fun j ↦ Real.sqrt (rho j)
    let v' := fun j ↦ (σ' j)⁻¹ • Q_m.adjoint (w j)
    Orthonormal ℝ v' ∧ (∀ j, Q_m (v' j) = σ' j • w j) ∧ (∀ j, Q_m.adjoint (w j) = σ' j • v' j) := by
  have h := semiDiscrete_svd_of_designMatrix_eig (fun x y ↦ κ y x) ξ (Real.sqrt (m : ℝ))⁻¹ hκ
    w hw rho hrho heig
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end SemiDiscreteGeneral

end Papers.arxiv_2401_16250
