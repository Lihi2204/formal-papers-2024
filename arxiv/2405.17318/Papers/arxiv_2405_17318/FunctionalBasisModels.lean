module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BanachRegularVariation.PolarRepresentation
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functional Basis Models, Power Transform, and Extremal Chi Measures

Formalizes the auxiliary analytical models and dependence measures of `arXiv:2405.17318` (under
standard Lean axioms):

1. The sinusoidal orthonormal basis `φ_k(t) = √2 * sin ((k + 1 / 2) * π * t)` on `L^2([0, 1])`.
2. The discrete uniform-grid inner product and norm on `[0, 1]`.
3. The radial power tail-equivalence transformation `g(x) = ‖x‖^(α₀/α - 1) • x` on normed spaces,
   proving norm scaling, direction preservation, continuity, measurability, scalar survival-tail
   index transformation, and full Banach-space regular variation with preserved angular measure.
4. Phase-shifted sinusoidal curves vanishing on `[0, 0.3]`, establishing strict norm reduction
   and strict Cauchy–Schwarz separation from `φ_0`.
5. The scalar extremal dependence functions `χ(q)` and `χ̄(q)` and their properties under
   self-dependence and independence.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_17318

/-! ### 1. Sinusoidal orthonormal basis on `L^2([0, 1])` -/

section SinBasis

/-- The `k`-th sinusoidal basis function on `[0, 1]` (zero-indexed, matching `j = k + 1`). -/
def sinBasisFun (k : ℕ) (t : ℝ) : ℝ :=
  √2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t)

/-- Definitional unfolding of `sinBasisFun`. -/
theorem sinBasisFun_def (k : ℕ) :
    sinBasisFun k = fun t : ℝ ↦ √2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t) := by
  rfl

/-- Pointwise evaluation of `sinBasisFun`. -/
@[simp]
theorem sinBasisFun_apply (k : ℕ) (t : ℝ) :
    sinBasisFun k t = √2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t) := by
  rfl

private lemma continuous_sinBasisFun (k : ℕ) : Continuous (sinBasisFun k) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma abs_sinBasisFun_le (k : ℕ) (t : ℝ) : ‖sinBasisFun k t‖ ≤ √2 := by
  rw [sinBasisFun_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- Each sinusoidal basis function belongs to `L^2([0, 1])`. -/
theorem memLp_sinBasisFun (k : ℕ) :
    MemLp (sinBasisFun k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact MemLp.of_bound (continuous_sinBasisFun k).aestronglyMeasurable (√2)
    (ae_of_all _ (abs_sinBasisFun_le k))

/-- The `k`-th sinusoidal basis element in `Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def sinBasisLp (k : ℕ) : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_sinBasisFun k).toLp (sinBasisFun k)

/-- Definitional unfolding of `sinBasisLp`. -/
theorem sinBasisLp_def (k : ℕ) :
    sinBasisLp k = (memLp_sinBasisFun k).toLp (sinBasisFun k) := by
  rfl

private lemma coeFn_sinBasisLp (k : ℕ) :
    (sinBasisLp k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] sinBasisFun k :=
  (memLp_sinBasisFun k).coeFn_toLp

private lemma integral_cos_int_mul_pi_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = 0 := by
  let c : ℝ := (m : ℝ) * Real.pi
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using h1.sin.div_const c
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [c, Real.sin_int_mul_pi]

/-- Exact inner product of the sinusoidal basis elements in `L^2([0, 1])`. -/
theorem inner_sinBasisLp (j k : ℕ) :
    ⟪sinBasisLp j, sinBasisLp k⟫ = if j = k then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪(sinBasisLp j : ℝ → ℝ) t, (sinBasisLp k : ℝ → ℝ) t⟫) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ sinBasisFun j t * sinBasisFun k t := by
    filter_upwards [coeFn_sinBasisLp j, coeFn_sinBasisLp k] with t hjt hkt
    rw [hjt, hkt, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  let a : ℝ := ((j : ℝ) + 1 / 2) * Real.pi
  let b : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hprod : (fun t : ℝ ↦ sinBasisFun j t * sinBasisFun k t) =
      fun t : ℝ ↦ Real.cos ((a - b) * t) - Real.cos ((a + b) * t) := by
    ext t
    simp only [sinBasisFun_apply, a, b]
    calc
      √2 * Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
          (√2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t))
        = (√2 * √2) * Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t) := by ring
      _ = 2 * Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.cos ((((j : ℝ) + 1 / 2) * Real.pi - ((k : ℝ) + 1 / 2) * Real.pi) * t) -
            Real.cos ((((j : ℝ) + 1 / 2) * Real.pi + ((k : ℝ) + 1 / 2) * Real.pi) * t) := by
          rw [Real.two_mul_sin_mul_sin]; ring_nf
  rw [hprod]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((a - b) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((a + b) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hi1 hi2]
  have hsum : a + b = (((j : ℤ) + k + 1 : ℤ) : ℝ) * Real.pi := by
    simp only [a, b, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
  have hne_sum : (j : ℤ) + k + 1 ≠ 0 := by omega
  have hI2 : ∫ t in (0 : ℝ)..1, Real.cos ((a + b) * t) = 0 := by
    rw [hsum]; exact integral_cos_int_mul_pi_eq_zero hne_sum
  rw [hI2, sub_zero]
  by_cases hjk : j = k
  · simp [hjk, a, b]
  · have hdiff : a - b = (((j : ℤ) - k : ℤ) : ℝ) * Real.pi := by
      simp only [a, b, Int.cast_sub, Int.cast_natCast]; ring
    have hne_diff : (j : ℤ) - k ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hjk)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, hdiff]
    exact integral_cos_int_mul_pi_eq_zero hne_diff

/-- The sinusoidal sequence `sinBasisLp` is orthonormal in `L^2([0, 1])`. -/
theorem orthonormal_sinBasisLp : Orthonormal ℝ sinBasisLp :=
  orthonormal_iff_ite.mpr inner_sinBasisLp

/-- Parseval identity on finite linear combinations of `sinBasisLp`. -/
theorem norm_sum_smul_sinBasisLp (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ j ∈ s, c j • sinBasisLp j‖ ^ 2 = ∑ j ∈ s, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sinBasisLp, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, sq]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

end SinBasis

/-! ### 2. Discrete uniform-grid inner product and norm -/

section GridInner

/-- Discrete uniform-grid approximation to the `L^2([0, 1])` inner product on `{j / J}`. -/
def gridInner (J : ℕ) (x y : ℝ → ℝ) : ℝ :=
  if J = 0 then 0 else
    (J : ℝ)⁻¹ * ∑ j : Fin J,
      x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) * y ((((j : ℕ) : ℝ) + 1) / (J : ℝ))

/-- Definitional unfolding of `gridInner`. -/
theorem gridInner_def (J : ℕ) (x y : ℝ → ℝ) :
    gridInner J x y = if J = 0 then 0 else
      (J : ℝ)⁻¹ * ∑ j : Fin J,
        x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) * y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) := by
  rfl

/-- At grid size `0`, `gridInner` vanishes. -/
@[simp]
theorem gridInner_zero (x y : ℝ → ℝ) : gridInner 0 x y = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Formula for `gridInner` at positive grid size `J > 0`. -/
theorem gridInner_pos {J : ℕ} (hJ : 0 < J) (x y : ℝ → ℝ) :
    gridInner J x y = (J : ℝ)⁻¹ * ∑ j : Fin J,
      x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) * y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hJ.ne'

/-- Symmetry of `gridInner`. -/
theorem gridInner_symm (J : ℕ) (x y : ℝ → ℝ) : gridInner J x y = gridInner J y x := by
  by_cases hJ : J = 0
  · simp [hJ]
  · simp only [gridInner_pos (Nat.pos_of_ne_zero hJ)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Nonnegativity of `gridInner J x x`. -/
theorem gridInner_self_nonneg (J : ℕ) (x : ℝ → ℝ) : 0 ≤ gridInner J x x := by
  by_cases hJ : J = 0
  · simp [hJ]
  · rw [gridInner_pos (Nat.pos_of_ne_zero hJ)]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
      (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)

/-- Discrete uniform-grid `L^2([0, 1])` norm. -/
def gridNorm (J : ℕ) (x : ℝ → ℝ) : ℝ :=
  √(gridInner J x x)

/-- Definitional unfolding of `gridNorm`. -/
theorem gridNorm_def (J : ℕ) (x : ℝ → ℝ) : gridNorm J x = √(gridInner J x x) := by
  rfl

/-- At grid size `0`, `gridNorm` vanishes. -/
@[simp]
theorem gridNorm_zero (x : ℝ → ℝ) : gridNorm 0 x = 0 := by
  simp [gridNorm_def]

/-- Nonnegativity of `gridNorm`. -/
theorem gridNorm_nonneg (J : ℕ) (x : ℝ → ℝ) : 0 ≤ gridNorm J x :=
  Real.sqrt_nonneg _

/-- Squared `gridNorm` equals `gridInner J x x`. -/
theorem gridNorm_sq (J : ℕ) (x : ℝ → ℝ) : gridNorm J x ^ 2 = gridInner J x x :=
  Real.sq_sqrt (gridInner_self_nonneg J x)

/-- Cauchy–Schwarz inequality for `gridInner` and `gridNorm`. -/
theorem abs_gridInner_le_mul_gridNorm (J : ℕ) (x y : ℝ → ℝ) :
    |gridInner J x y| ≤ gridNorm J x * gridNorm J y := by
  by_cases hJ : J = 0
  · simp [hJ]
  · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J))
      (fun j : Fin J ↦ x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)))
      (fun j : Fin J ↦ y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)))
    have hsq : gridInner J x y ^ 2 ≤ (gridNorm J x * gridNorm J y) ^ 2 := by
      rw [mul_pow, gridNorm_sq, gridNorm_sq, gridInner_pos hJpos, gridInner_pos hJpos,
        gridInner_pos hJpos, mul_pow]
      calc
        ((J : ℝ)⁻¹) ^ 2 * (∑ j : Fin J,
            x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) * y ((((j : ℕ) : ℝ) + 1) / (J : ℝ))) ^ 2
          ≤ ((J : ℝ)⁻¹) ^ 2 * ((∑ j : Fin J, x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) ^ 2) *
              (∑ j : Fin J, y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by simpa only [sq] using hcs) (sq_nonneg _)
        _ = (J : ℝ)⁻¹ * (∑ j : Fin J, x ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) *
              x ((((j : ℕ) : ℝ) + 1) / (J : ℝ))) * ((J : ℝ)⁻¹ *
              (∑ j : Fin J, y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)) *
              y ((((j : ℕ) : ℝ) + 1) / (J : ℝ)))) := by
            simp only [sq]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (gridNorm_nonneg J x) (gridNorm_nonneg J y)))

end GridInner

/-! ### 3. Radial power tail-equivalence transformation -/

section PowerTransform

/-- Radial power transformation `g(x) = ‖x‖^(α₀/α - 1) • x` mapping tail index `-α₀` to `-α`
while preserving radial unit directions. -/
def powerTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₀ α : ℝ) (x : E) : E :=
  if ‖x‖ = 0 then 0 else ‖x‖ ^ (α₀ / α - 1) • x

/-- Definitional unfolding of `powerTransform`. -/
theorem powerTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₀ α : ℝ) :
    powerTransform (E := E) α₀ α = fun x : E ↦
      if ‖x‖ = 0 then 0 else ‖x‖ ^ (α₀ / α - 1) • x := by
  rfl

/-- `powerTransform` fixes `0`. -/
@[simp]
theorem powerTransform_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α₀ α : ℝ) :
    powerTransform α₀ α (0 : E) = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd norm_zero h

/-- Formula for `powerTransform` on nonzero vectors. -/
theorem powerTransform_apply_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₀ α : ℝ) {x : E} (hx : x ≠ 0) :
    powerTransform α₀ α x = ‖x‖ ^ (α₀ / α - 1) • x := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd (norm_eq_zero.mp h) hx

/-- Norm scaling of `powerTransform` for positive indices `0 < α₀` and `0 < α`. -/
theorem norm_powerTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : 0 < α) (x : E) :
    ‖powerTransform α₀ α x‖ = ‖x‖ ^ (α₀ / α) := by
  by_cases hx : x = 0
  · rw [hx, powerTransform_zero, norm_zero, Real.zero_rpow (div_pos hα₀ hα).ne']
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [powerTransform_apply_ne α₀ α hx, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_add_one hnx.ne',
      sub_add_cancel]

/-- `powerTransform` preserves the radial unit direction of every nonzero element. -/
theorem dir_powerTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₀ α : ℝ) {x : E} (hx : x ≠ 0) :
    ‖powerTransform α₀ α x‖⁻¹ • powerTransform α₀ α x = ‖x‖⁻¹ • x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖powerTransform α₀ α x‖ = ‖x‖ ^ (α₀ / α) := by
    rw [powerTransform_apply_ne α₀ α hx, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_add_one hnx.ne',
      sub_add_cancel]
  rw [hnorm, powerTransform_apply_ne α₀ α hx, smul_smul, ← Real.rpow_neg hnx.le,
    ← Real.rpow_add hnx, show -(α₀ / α) + (α₀ / α - 1) = -1 by ring, Real.rpow_neg_one]

/-- Continuity of `powerTransform` on `E` when `0 < α₀` and `0 < α`. -/
theorem continuous_powerTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : 0 < α) :
    Continuous (powerTransform (E := E) α₀ α) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, powerTransform_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [norm_powerTransform hα₀ hα]
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ (α₀ / α)) 0 :=
      Real.continuousAt_rpow_const 0 (α₀ / α) (Or.inr (div_pos hα₀ hα).le)
    rw [ContinuousAt, Real.zero_rpow (div_pos hα₀ hα).ne'] at hcont
    have hnorm0 : Tendsto (fun y : E ↦ ‖y‖) (𝓝 (0 : E)) (𝓝 0) := by
      simpa only [ContinuousAt, norm_zero] using (continuous_norm (E := E)).continuousAt (x := 0)
    exact hcont.comp hnorm0
  · have hopen : {y : E | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
    have hcont_at : ContinuousAt (fun y : E ↦ ‖y‖ ^ (α₀ / α - 1) • y) x :=
      ((Real.continuousAt_rpow_const ‖x‖ (α₀ / α - 1)
        (Or.inl (norm_pos_iff.mpr hx).ne')).comp continuous_norm.continuousAt).smul
        continuousAt_id
    exact hcont_at.congr (Eventually.mono hopen fun y hy ↦ (powerTransform_apply_ne α₀ α hy).symm)

/-- Borel measurability of `powerTransform`. -/
theorem measurable_powerTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α₀ α : ℝ) :
    Measurable (powerTransform (E := E) α₀ α) := by
  rw [powerTransform_def]
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage continuous_norm.measurable)
    measurable_const ((continuous_norm.measurable.pow_const _).smul measurable_id)

private lemma isProbabilityMeasure_map_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- If `‖X‖` has a regularly varying survival function of index `-α₀`, then
`‖powerTransform α₀ α ∘ X‖` has a regularly varying survival function of index `-α`. -/
theorem survivalFun_norm_powerTransform_isRegularlyVarying
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {α₀ α : ℝ}
    (hα₀ : 0 < α₀) (hα : 0 < α)
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map fun ω ↦ ‖X ω‖)) (-α₀)) :
    Asymptotics.IsRegularlyVarying
      (survivalFun (P.map fun ω ↦ ‖powerTransform α₀ α (X ω)‖)) (-α) := by
  have h_ae : AEMeasurable (fun ω ↦ ‖X ω‖) P := by
    by_contra hnot
    have hmap : P.map (fun ω ↦ ‖X ω‖) = Measure.dirac Classical.ofNonempty :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
    obtain ⟨t, ht0, hpos⟩ :=
      (hRV.eventually_pos.and (eventually_ge_atTop (Classical.ofNonempty : ℝ))).exists
    rw [hmap, survivalFun_dirac, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.not_gt] at ht0
    exact lt_irrefl 0 ht0
  have h_ae' : AEMeasurable (fun ω ↦ ‖powerTransform α₀ α (X ω)‖) P := by
    have hfun : (fun ω ↦ ‖powerTransform α₀ α (X ω)‖) = fun ω ↦ ‖X ω‖ ^ (α₀ / α) :=
      funext fun ω ↦ norm_powerTransform hα₀ hα (X ω)
    rw [hfun]
    exact (measurable_id.pow_const _).comp_aemeasurable h_ae
  have : IsProbabilityMeasure (P.map fun ω ↦ ‖X ω‖) :=
    isProbabilityMeasure_map_aemeasurable h_ae
  have : IsProbabilityMeasure (P.map fun ω ↦ ‖powerTransform α₀ α (X ω)‖) :=
    isProbabilityMeasure_map_aemeasurable h_ae'
  have h_eq : ∀ t : ℝ, 0 < t →
      survivalFun (P.map fun ω ↦ ‖powerTransform α₀ α (X ω)‖) t =
        survivalFun (P.map fun ω ↦ ‖X ω‖) (t ^ (α / α₀)) := fun t ht ↦ by
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
      Measure.real, Measure.map_apply_of_aemeasurable h_ae' measurableSet_Ioi,
      Measure.real, Measure.map_apply_of_aemeasurable h_ae measurableSet_Ioi]
    congr 2
    ext ω
    simp only [mem_preimage, mem_Ioi, norm_powerTransform hα₀ hα]
    have hp : 0 < α₀ / α := div_pos hα₀ hα
    constructor
    · intro h
      have h1 := Real.rpow_lt_rpow ht.le h (inv_pos.mpr hp)
      rwa [← Real.rpow_mul (norm_nonneg _), inv_div,
        show (α₀ / α) * (α / α₀) = 1 by field_simp [hα₀.ne', hα.ne'], Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg ht.le _) h hp
      rwa [← Real.rpow_mul ht.le,
        show (α / α₀) * (α₀ / α) = 1 by field_simp [hα₀.ne', hα.ne'], Real.rpow_one] at h1
  refine Asymptotics.isRegularlyVarying_iff.mpr ⟨?_, fun c hc ↦ ?_⟩
  · have htend : Tendsto (fun t : ℝ ↦ t ^ (α / α₀)) atTop atTop :=
      tendsto_rpow_atTop (div_pos hα hα₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      htend.eventually hRV.eventually_pos] with t ht hpos
    rwa [h_eq t ht]
  · have htend : Tendsto (fun t : ℝ ↦ t ^ (α / α₀)) atTop atTop :=
      tendsto_rpow_atTop (div_pos hα hα₀)
    have hc_pow : 0 < c ^ (α / α₀) := Real.rpow_pos_of_pos hc _
    have hlim := (hRV.tendsto_div hc_pow).comp htend
    have hpow_eq : (c ^ (α / α₀)) ^ (-α₀) = c ^ (-α) := by
      rw [← Real.rpow_mul hc.le]
      congr 1; field_simp [hα₀.ne']
    rw [hpow_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [comp_apply]
    rw [h_eq (c * t) (mul_pos hc ht), h_eq t ht, Real.mul_rpow hc.le ht.le]

/-- `powerTransform` preserves regular variation along `(b, μ)`, transforming the tail index
to `-α`, rescaling `b n` to `(b n)^(α₀/α)`, and preserving the exact angular measure. -/
theorem isRegularlyVaryingAlong_powerTransform
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α₀ α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (h : IsRegularlyVaryingAlong P X α₀ b μ) (hα : 0 < α) :
    IsRegularlyVaryingAlong P (fun ω ↦ powerTransform α₀ α (X ω)) α
      (fun n ↦ (b n) ^ (α₀ / α))
      (polarLimitMeasure α (μ.real {x : E | 1 < ‖x‖}) (angularMeasure μ)) := by
  have hα₀ : 0 < α₀ := h.alpha_pos
  have hX : AEMeasurable X P := by
    obtain ⟨n, hn_inv, hbn⟩ := (h.aemeasurable_inv_smul.and
      (h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)))).exists
    have hfun : X = fun ω ↦ b n • ((b n)⁻¹ • X ω) :=
      funext fun ω ↦ (smul_inv_smul₀ hbn.ne' (X ω)).symm
    rw [hfun]
    exact (measurable_const_smul (b n)).comp_aemeasurable hn_inv
  have hX' : AEMeasurable (fun ω ↦ powerTransform α₀ α (X ω)) P :=
    (measurable_powerTransform α₀ α).comp_aemeasurable hX
  have hc_pos : 0 < μ.real {x : E | 1 < ‖x‖} := ENNReal.toReal_pos
    (h.isHomogeneousAwayFromZero_limit.measure_gt_one_pos h.limit_ne_zero
      h.isFiniteAwayFromZero_limit).ne'
    h.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne
  have hb' : Tendsto (fun n ↦ (b n) ^ (α₀ / α)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hα₀ hα)).comp h.tendsto_scale
  rw [← h.toMeasure_angularProbabilityMeasure]
  refine isRegularlyVaryingAlong_polarLimitMeasure_of_tendsto_polarTailFiniteMeasure
    h.angularProbabilityMeasure hα hc_pos hb' fun z hz ↦ ?_
  have hz' : 0 < z ^ (α / α₀) := Real.rpow_pos_of_pos hz _
  have hpol := h.tendsto_polarTailFiniteMeasure hz'
  have hpow_eq : (z ^ (α / α₀)) ^ (-α₀) = z ^ (-α) := by
    rw [← Real.rpow_mul hz.le]; congr 1; field_simp [hα₀.ne']
  rw [hpow_eq] at hpol
  refine hpol.congr' ?_
  filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hbn
  apply FiniteMeasure.toMeasure_injective
  rw [toMeasure_polarTailFiniteMeasure, toMeasure_polarTailFiniteMeasure]
  ext A hA
  have hr1 : 0 ≤ b n * z ^ (α / α₀) := (mul_pos hbn hz').le
  have hr2 : 0 ≤ (b n) ^ (α₀ / α) * z := (mul_pos (Real.rpow_pos_of_pos hbn _) hz).le
  rw [polarTailMeasure_apply hX ((n : ℝ≥0) : ℝ≥0∞) hr1 hA,
    polarTailMeasure_apply hX' ((n : ℝ≥0) : ℝ≥0∞) hr2 hA]
  congr 2
  ext ω
  simp only [mem_ofPred_eq]
  have hp : 0 < α₀ / α := div_pos hα₀ hα
  have hnorm_iff : b n * z ^ (α / α₀) < ‖X ω‖ ↔
      (b n) ^ (α₀ / α) * z < ‖powerTransform α₀ α (X ω)‖ := by
    rw [norm_powerTransform hα₀ hα]
    constructor
    · intro hlt
      have h1 := Real.rpow_lt_rpow (mul_pos hbn hz').le hlt hp
      rwa [Real.mul_rpow hbn.le hz'.le, ← Real.rpow_mul hz.le,
        show (α / α₀) * (α₀ / α) = 1 by field_simp [hα₀.ne', hα.ne'], Real.rpow_one] at h1
    · intro hlt
      have h1 := Real.rpow_lt_rpow (mul_pos (Real.rpow_pos_of_pos hbn _) hz).le hlt
        (inv_pos.mpr hp)
      rwa [inv_div, ← Real.rpow_mul (norm_nonneg _),
        show (α₀ / α) * (α / α₀) = 1 by field_simp [hα₀.ne', hα.ne'], Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hbn.le _) hz.le, ← Real.rpow_mul hbn.le,
        show (α₀ / α) * (α / α₀) = 1 by field_simp [hα₀.ne', hα.ne'], Real.rpow_one] at h1
  rw [hnorm_iff, and_congr_right_iff]
  intro hgt
  have hx0 : X ω ≠ 0 := by
    have hlt := hnorm_iff.mpr hgt
    exact norm_pos_iff.mp ((mul_pos hbn hz').trans hlt)
  rw [dir_powerTransform α₀ α hx0]

/-- `powerTransform` sends any regularly varying random element of index `-α₀` to a regularly
varying random element of index `-α` when `0 < α`. -/
theorem isRegularlyVarying_powerTransform
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α₀ α : ℝ}
    (h : IsRegularlyVarying P X α₀) (hα : 0 < α) :
    IsRegularlyVarying P (fun ω ↦ powerTransform α₀ α (X ω)) α := by
  obtain ⟨b, μ, hAlong⟩ := isRegularlyVarying_iff.mp h
  exact (isRegularlyVaryingAlong_powerTransform hAlong hα).isRegularlyVarying

end PowerTransform

/-! ### 4. Phase-shift sinusoidal curves -/

section PhaseShift

/-- Phase-shifted `k`-th sinusoidal curve vanishing on `[0, 3 / 10]`. -/
def phaseShiftFun (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 3 / 10 then 0 else sinBasisFun k (t - 3 / 10)

/-- Definitional unfolding of `phaseShiftFun`. -/
theorem phaseShiftFun_def (k : ℕ) :
    phaseShiftFun k = fun t : ℝ ↦ if t ≤ 3 / 10 then 0 else sinBasisFun k (t - 3 / 10) := by
  rfl

/-- Pointwise evaluation of `phaseShiftFun`. -/
@[simp]
theorem phaseShiftFun_apply (k : ℕ) (t : ℝ) :
    phaseShiftFun k t = if t ≤ 3 / 10 then 0 else sinBasisFun k (t - 3 / 10) := by
  rfl

/-- Each phase-shifted sinusoidal curve belongs to `L^2([0, 1])`. -/
theorem memLp_phaseShiftFun (k : ℕ) :
    MemLp (phaseShiftFun k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hmeas : Measurable (phaseShiftFun k) :=
    Measurable.ite measurableSet_Iic measurable_const
      ((continuous_sinBasisFun k).measurable.comp (measurable_id.sub_const _))
  refine MemLp.of_bound hmeas.aestronglyMeasurable (√2) (ae_of_all _ fun t ↦ ?_)
  rw [phaseShiftFun_apply]
  split_ifs
  · simp
  · exact abs_sinBasisFun_le k (t - 3 / 10)

/-- The `k`-th phase-shifted curve in `Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def phaseShiftLp (k : ℕ) : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_phaseShiftFun k).toLp (phaseShiftFun k)

/-- Definitional unfolding of `phaseShiftLp`. -/
theorem phaseShiftLp_def (k : ℕ) :
    phaseShiftLp k = (memLp_phaseShiftFun k).toLp (phaseShiftFun k) := by
  rfl

private lemma coeFn_phaseShiftLp (k : ℕ) :
    (phaseShiftLp k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] phaseShiftFun k :=
  (memLp_phaseShiftFun k).coeFn_toLp

private lemma norm_sq_phaseShiftLp (k : ℕ) :
    ‖phaseShiftLp k‖ ^ 2 = ∫ u in (0 : ℝ)..(7 / 10 : ℝ), sinBasisFun k u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪(phaseShiftLp k : ℝ → ℝ) t, (phaseShiftLp k : ℝ → ℝ) t⟫) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ phaseShiftFun k t ^ 2 := by
    filter_upwards [coeFn_phaseShiftLp k] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi_tot : IntervalIntegrable (fun t : ℝ ↦ phaseShiftFun k t ^ 2) volume 0 1 := by
    have hmem : IntegrableOn (fun t ↦ phaseShiftFun k t ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
      (memLp_phaseShiftFun k).integrable_sq
    rwa [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmem
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ phaseShiftFun k t ^ 2) volume 0 (3 / 10) :=
    hi_tot.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ phaseShiftFun k t ^ 2) volume (3 / 10) 1 :=
    hi_tot.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h0 : ∫ t in (0 : ℝ)..(3 / 10 : ℝ), phaseShiftFun k t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ ?_ :
      Set.EqOn (fun t ↦ phaseShiftFun k t ^ 2) 0 (Set.uIcc 0 (3 / 10)))]
    · simp
    · rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [phaseShiftFun_apply, ht.2]
  have hshift : ∫ t in (3 / 10 : ℝ)..1, phaseShiftFun k t ^ 2 =
      ∫ t in (3 / 10 : ℝ)..1, sinBasisFun k (t - 3 / 10) ^ 2 := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [phaseShiftFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1)]
  rw [h0, zero_add, hshift, intervalIntegral.integral_comp_sub_right
    (fun u ↦ sinBasisFun k u ^ 2) (3 / 10)]
  norm_num

private lemma integral_sq_sinBasisFun_unit (k : ℕ) :
    ∫ u in (0 : ℝ)..1, sinBasisFun k u ^ 2 = 1 := by
  have h1 := inner_sinBasisLp k k
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, L2.inner_def] at h1
  have hae : (fun t : ℝ ↦ ⟪(sinBasisLp k : ℝ → ℝ) t, (sinBasisLp k : ℝ → ℝ) t⟫) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ sinBasisFun k t ^ 2 := by
    filter_upwards [coeFn_sinBasisLp k] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  rwa [integral_congr_ae hae, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one] at h1

/-- Every phase-shifted sinusoidal basis element has `L^2([0, 1])` norm strictly less than `1`. -/
theorem phaseShiftLp_norm_lt_one (k : ℕ) : ‖phaseShiftLp k‖ < 1 := by
  have hcont : Continuous (fun u : ℝ ↦ sinBasisFun k u ^ 2) :=
    (continuous_sinBasisFun k).pow 2
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ sinBasisFun k u ^ 2) volume 0 (7 / 10) :=
    hcont.intervalIntegrable 0 (7 / 10)
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ sinBasisFun k u ^ 2) volume (7 / 10) 1 :=
    hcont.intervalIntegrable (7 / 10) 1
  have hsum : (∫ u in (0 : ℝ)..(7 / 10 : ℝ), sinBasisFun k u ^ 2) +
      (∫ u in (7 / 10 : ℝ)..1, sinBasisFun k u ^ 2) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2, integral_sq_sinBasisFun_unit k]
  have htail_pos : 0 < ∫ u in (7 / 10 : ℝ)..1, sinBasisFun k u ^ 2 := by
    refine intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun u _ ↦ sq_nonneg _) ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [sinBasisFun_apply, show ((k : ℝ) + 1 / 2) * Real.pi * 1 =
      (k : ℝ) * Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have hcos : Real.cos ((k : ℝ) * Real.pi) ^ 2 = 1 := by
      rw [Real.cos_nat_mul_pi, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    rw [mul_pow, Real.sq_sqrt (by norm_num), hcos, mul_one]
    norm_num
  have hsq_lt : ‖phaseShiftLp k‖ ^ 2 < 1 := by
    rw [norm_sq_phaseShiftLp k]
    linarith
  nlinarith [norm_nonneg (phaseShiftLp k)]

/-- The `0`-th phase-shifted curve has strictly positive `L^2([0, 1])` norm. -/
theorem phaseShiftLp_zero_norm_pos : 0 < ‖phaseShiftLp 0‖ := by
  have hcont : Continuous (fun u : ℝ ↦ sinBasisFun 0 u ^ 2) :=
    (continuous_sinBasisFun 0).pow 2
  have hpos_sq : 0 < ‖phaseShiftLp 0‖ ^ 2 := by
    rw [norm_sq_phaseShiftLp 0]
    refine intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun u _ ↦ sq_nonneg _) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hval : sinBasisFun 0 (1 / 2) = 1 := by
      rw [sinBasisFun_apply, Nat.cast_zero, zero_add,
        show (1 / 2 : ℝ) * Real.pi * (1 / 2) = Real.pi / 4 by ring,
        Real.sin_pi_div_four, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num),
        div_self two_ne_zero]
    rw [hval]; norm_num
  exact (sq_pos_iff.mp hpos_sq) |> fun hne ↦ lt_of_le_of_ne (norm_nonneg _) hne.symm

/-- Strict Cauchy–Schwarz inequality between `sinBasisLp 0` and `phaseShiftLp 0`. -/
theorem abs_inner_sinBasisLp_phaseShiftLp_lt :
    |⟪sinBasisLp 0, phaseShiftLp 0⟫| < ‖sinBasisLp 0‖ * ‖phaseShiftLp 0‖ := by
  refine lt_of_le_of_ne (abs_real_inner_le_norm _ _) ?_
  intro heq
  let u := sinBasisLp 0
  let v := phaseShiftLp 0
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; exact inner_sinBasisLp 0 0
  have hu1 : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hv_pos : 0 < ‖v‖ := phaseShiftLp_zero_norm_pos
  let s : ℝ := if 0 ≤ ⟪u, v⟫ then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs0 : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hsv : s * ⟪u, v⟫ = ‖u‖ * ‖v‖ := by
    dsimp [s]
    split_ifs with h
    · rw [one_mul, ← abs_of_nonneg h]; exact heq
    · rw [neg_one_mul, ← abs_of_neg (not_le.mp h)]; exact heq
  have hcomm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have hzero_sq : ‖(s * ‖v‖) • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcomm]
    calc
      (s * ‖v‖) * ((s * ‖v‖) * ‖u‖ ^ 2) - (s * ‖v‖) * (‖u‖ * ⟪u, v⟫) -
          (‖u‖ * ((s * ‖v‖) * ⟪u, v⟫) - ‖u‖ * (‖u‖ * ‖v‖ ^ 2))
        = s ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * (s * ⟪u, v⟫) + ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ = 1 * ‖v‖ ^ 2 * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * (‖u‖ * ‖v‖) + ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          rw [hs2, hsv]
      _ = 0 := by ring
  have hcol : (s * ‖v‖) • u = ‖u‖ • v :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq))
  rw [hu1, one_smul] at hcol
  have hcol' : phaseShiftLp 0 = (s * ‖v‖) • u := hcol.symm
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (s * ‖v‖) * sinBasisFun 0 t = phaseShiftFun 0 t := by
    filter_upwards [(coeFn_sinBasisLp 0), (coeFn_phaseShiftLp 0),
      Lp.coeFn_smul (s * ‖v‖) u] with t htu htv hsmul
    rw [← htu, ← htv, hcol', hsmul, Pi.smul_apply, smul_eq_mul]
  have hpos_meas : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) (3 / 10)) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (by norm_num))),
      Real.volume_Ioo]
    simp
  have : NeZero ((volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Ioo (0 : ℝ) (3 / 10))) :=
    ⟨mt Measure.restrict_eq_zero.mp hpos_meas⟩
  have hae_Ioo : ∀ᵐ t ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).restrict
      (Set.Ioo (0 : ℝ) (3 / 10))),
      t ∈ Set.Ioo (0 : ℝ) (3 / 10) ∧ (s * ‖v‖) * sinBasisFun 0 t = phaseShiftFun 0 t :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae)
  obtain ⟨t, ht, heqt⟩ := hae_Ioo.exists
  have hphi_pos : 0 < sinBasisFun 0 t := by
    rw [sinBasisFun_apply, Nat.cast_zero, zero_add]
    refine mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · exact mul_pos (mul_pos (by norm_num) Real.pi_pos) ht.1
    · calc
        (1 / 2 : ℝ) * Real.pi * t < (1 / 2 : ℝ) * Real.pi * (3 / 10) :=
          mul_lt_mul_of_pos_left ht.2 (mul_pos (by norm_num) Real.pi_pos)
        _ < Real.pi := by nlinarith [Real.pi_pos]
  rw [phaseShiftFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h] at heqt
  exact (mul_ne_zero (mul_ne_zero hs0 hv_pos.ne') hphi_pos.ne') heqt

end PhaseShift

/-! ### 5. Extremal dependence measures `χ` and `χ̄` -/

section ChiMeasures

/-- Tail-dependence function `χ(q) = P(F_U(U) > q | F_V(V) > q)`. -/
def chiFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) (q : ℝ) : ℝ :=
  P.real {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)} /
    P.real {ω | q < cdf (P.map V) (V ω)}

/-- Definitional unfolding of `chiFun`. -/
theorem chiFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) :
    chiFun P U V = fun q ↦ P.real {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)} /
      P.real {ω | q < cdf (P.map V) (V ω)} := by
  rfl

/-- Complementary tail-dependence function `χ̄(q)`. -/
def chiBarFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) (q : ℝ) : ℝ :=
  2 * Real.log (P.real {ω | q < cdf (P.map U) (U ω)}) /
    Real.log (P.real {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)}) - 1

/-- Definitional unfolding of `chiBarFun`. -/
theorem chiBarFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) :
    chiBarFun P U V = fun q ↦ 2 * Real.log (P.real {ω | q < cdf (P.map U) (U ω)}) /
      Real.log (P.real {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)}) - 1 := by
  rfl

/-- `chiFun` is nonnegative. -/
theorem chiFun_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) (q : ℝ) :
    0 ≤ chiFun P U V q :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- `chiFun` is bounded above by `1`. -/
theorem chiFun_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ) (q : ℝ) :
    chiFun P U V q ≤ 1 := by
  dsimp only [chiFun]
  by_cases htop : P {ω | q < cdf (P.map V) (V ω)} = ⊤
  · simp [Measure.real, htop]
  · exact div_le_one_of_le₀ (measureReal_mono (fun _ h ↦ h.2) htop) measureReal_nonneg

/-- For identical variables with `0 < P(F_U(U) > q)`, `chiFun` equals `1`. -/
theorem chiFun_self_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {q : ℝ}
    (hpos : 0 < P.real {ω | q < cdf (P.map U) (U ω)}) :
    chiFun P U U q = 1 := by
  dsimp only [chiFun]
  have hset : {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map U) (U ω)} =
      {ω | q < cdf (P.map U) (U ω)} := by ext; simp
  rw [hset, div_self hpos.ne']

/-- For identical variables with `0 < P(F_U(U) > q) < 1`, `chiBarFun` equals `1`. -/
theorem chiBarFun_self_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {q : ℝ}
    (hpos : 0 < P.real {ω | q < cdf (P.map U) (U ω)})
    (hlt : P.real {ω | q < cdf (P.map U) (U ω)} < 1) :
    chiBarFun P U U q = 1 := by
  dsimp only [chiBarFun]
  have hset : {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map U) (U ω)} =
      {ω | q < cdf (P.map U) (U ω)} := by ext; simp
  have hlog_ne : Real.log (P.real {ω | q < cdf (P.map U) (U ω)}) ≠ 0 :=
    (Real.log_neg hpos hlt).ne
  rw [hset, mul_div_cancel_right₀ 2 hlog_ne]
  norm_num

/-- Under independence of `U` and `V` (with `0 < P(F_V(V) > q)`), `chiFun P U V q` equals the
marginal exceedance probability `P(F_U(U) > q)`. -/
theorem chiFun_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ} {q : ℝ}
    (hindep : IndepFun U V P)
    (hV : 0 < P.real {ω | q < cdf (P.map V) (V ω)}) :
    chiFun P U V q = P.real {ω | q < cdf (P.map U) (U ω)} := by
  let A : Set ℝ := {x : ℝ | q < cdf (P.map U) x}
  let B : Set ℝ := {y : ℝ | q < cdf (P.map V) y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (cdf (P.map U)).mono.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const (cdf (P.map V)).mono.measurable
  have hinter : {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)} =
      U ⁻¹' A ∩ V ⁻¹' B := rfl
  have hU_set : {ω | q < cdf (P.map U) (U ω)} = U ⁻¹' A := rfl
  have hV_set : {ω | q < cdf (P.map V) (V ω)} = V ⁻¹' B := rfl
  have hmul : P (U ⁻¹' A ∩ V ⁻¹' B) = P (U ⁻¹' A) * P (V ⁻¹' B) :=
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep) A B hA hB
  dsimp only [chiFun]
  rw [hinter, hV_set, Measure.real, hmul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    ← hV_set, ← hU_set, mul_div_cancel_right₀ _ hV.ne']

/-- For a probability measure `μ` on `ℝ` with continuous `cdf μ`,
`μ.real {x | q < cdf μ x} = 1 - q` whenever `0 < q < 1`. -/
theorem measureReal_cdf_gt_eq_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    μ.real {x : ℝ | q < cdf μ x} = 1 - q := by
  let S : Set ℝ := {x : ℝ | cdf μ x ≤ q}
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hq0)).exists
    exact ⟨x, hx.le⟩
  have hSbdd : BddAbove S := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hq1))
    refine ⟨M, fun x hx ↦ ?_⟩
    by_contra hlt
    exact (hM x (not_le.mp hlt).le).not_ge hx
  let s : ℝ := sSup S
  have hs_le : cdf μ s ≤ q := by
    have hlt_le : ∀ x < s, cdf μ x ≤ q := fun x hx ↦ by
      obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hSne hx
      exact ((cdf μ).mono hxy.le).trans hyS
    have htend : Tendsto (cdf μ) (𝓝[<] s) (𝓝 (cdf μ s)) :=
      hc.continuousAt.continuousWithinAt
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun x (hx : x < s) ↦ hlt_le x hx)
  have hle_s : q ≤ cdf μ s := by
    have hs_lt : ∀ x : ℝ, s < x → q ≤ cdf μ x := fun x hx ↦
      (not_le.mp fun hxS ↦ (le_csSup hSbdd hxS).not_gt hx).le
    have htend : Tendsto (cdf μ) (𝓝[>] s) (𝓝 (cdf μ s)) :=
      hc.continuousAt.continuousWithinAt
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x (hx : s < x) ↦ hs_lt x hx)
  have hcs : cdf μ s = q := le_antisymm hs_le hle_s
  have hset : {x : ℝ | q < cdf μ x} = Set.Ioi s := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · intro hq
      by_contra hle
      exact hq.not_ge (((cdf μ).mono (not_lt.mp hle)).trans_eq hcs)
    · intro hx
      exact not_le.mp fun hxS ↦ (le_csSup hSbdd hxS).not_gt hx
  rw [hset, ← survivalFun_eq_measureReal_Ioi, survivalFun_def, hcs]

/-- Under independence and continuous marginal CDFs, `chiFun P U V q = 1 - q` for `0 < q < 1`. -/
theorem chiFun_indep_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hcU : Continuous (cdf (P.map U))) (hcV : Continuous (cdf (P.map V)))
    (hindep : IndepFun U V P) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    chiFun P U V q = 1 - q := by
  have : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_aemeasurable hU
  have : IsProbabilityMeasure (P.map V) := isProbabilityMeasure_map_aemeasurable hV
  have hmeasU : MeasurableSet {x : ℝ | q < cdf (P.map U) x} :=
    measurableSet_lt measurable_const (cdf (P.map U)).mono.measurable
  have hmeasV : MeasurableSet {x : ℝ | q < cdf (P.map V) x} :=
    measurableSet_lt measurable_const (cdf (P.map V)).mono.measurable
  have hPU : P.real {ω | q < cdf (P.map U) (U ω)} = 1 - q := by
    change P.real (U ⁻¹' {x : ℝ | q < cdf (P.map U) x}) = 1 - q
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hU hmeasU, ← Measure.real]
    exact measureReal_cdf_gt_eq_one_sub hcU hq0 hq1
  have hPV : P.real {ω | q < cdf (P.map V) (V ω)} = 1 - q := by
    change P.real (V ⁻¹' {x : ℝ | q < cdf (P.map V) x}) = 1 - q
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hV hmeasV, ← Measure.real]
    exact measureReal_cdf_gt_eq_one_sub hcV hq0 hq1
  rw [chiFun_indep_eq hindep (by rw [hPV]; linarith), hPU]

/-- Under independence and continuous marginal CDFs, `chiFun P U V q → 0` as `q → 1⁻`. -/
theorem tendsto_chiFun_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hcU : Continuous (cdf (P.map U))) (hcV : Continuous (cdf (P.map V)))
    (hindep : IndepFun U V P) :
    Tendsto (chiFun P U V) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have htend : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_id'.mpr nhdsWithin_le_nhds)
    rwa [sub_self] at h
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with q hq
  exact (chiFun_indep_eq_one_sub hU hV hcU hcV hindep hq.1 hq.2).symm

/-- Under independence and continuous marginal CDFs, `chiBarFun P U V q = 0` for `0 < q < 1`. -/
theorem chiBarFun_indep_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hcU : Continuous (cdf (P.map U))) (hcV : Continuous (cdf (P.map V)))
    (hindep : IndepFun U V P) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    chiBarFun P U V q = 0 := by
  have : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_aemeasurable hU
  have : IsProbabilityMeasure (P.map V) := isProbabilityMeasure_map_aemeasurable hV
  let A : Set ℝ := {x : ℝ | q < cdf (P.map U) x}
  let B : Set ℝ := {y : ℝ | q < cdf (P.map V) y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (cdf (P.map U)).mono.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const (cdf (P.map V)).mono.measurable
  have hPU : P.real (U ⁻¹' A) = 1 - q := by
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hU hA, ← Measure.real]
    exact measureReal_cdf_gt_eq_one_sub hcU hq0 hq1
  have hPV : P.real (V ⁻¹' B) = 1 - q := by
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hV hB, ← Measure.real]
    exact measureReal_cdf_gt_eq_one_sub hcV hq0 hq1
  have hPUV : P.real (U ⁻¹' A ∩ V ⁻¹' B) = (1 - q) * (1 - q) := by
    rw [Measure.real, (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep) A B hA hB,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, hPU, hPV]
  have hlog_ne : Real.log (1 - q) ≠ 0 :=
    (Real.log_neg (sub_pos.mpr hq1) (sub_lt_self 1 hq0)).ne
  dsimp only [chiBarFun]
  change 2 * Real.log (P.real (U ⁻¹' A)) / Real.log (P.real (U ⁻¹' A ∩ V ⁻¹' B)) - 1 = 0
  rw [hPU, hPUV, Real.log_mul (sub_pos.mpr hq1).ne' (sub_pos.mpr hq1).ne', ← two_mul,
    div_self (mul_ne_zero two_ne_zero hlog_ne), sub_self]

/-- Under independence and continuous marginal CDFs, `chiBarFun P U V q → 0` as `q → 1⁻`. -/
theorem tendsto_chiBarFun_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hcU : Continuous (cdf (P.map U))) (hcV : Continuous (cdf (P.map V)))
    (hindep : IndepFun U V P) :
    Tendsto (chiBarFun P U V) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with q hq
  exact (chiBarFun_indep_eq_zero hU hV hcU hcV hindep hq.1 hq.2).symm

end ChiMeasures

end Papers.arxiv_2405_17318
