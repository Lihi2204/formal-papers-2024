module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Herglotz
public import Papers.arxiv_2410_12094.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Carathéodory and Half-Integer Kernels on the Unit Circle

Under standard Lean axioms, this module formalizes integer and half-integer circle moments,
interior and exterior series expansions for `MeasureTheory.Measure.herglotzTransform` and the
half-integer Carathéodory kernel `halfCaratheodoryFun`, and conjugate-reciprocal anti-symmetry of
`herglotzTransform` under `sharp`.

## Main declarations

* Circle moments: `circleMoment`, `circleMoment_zero`, `circleMoment_zero_prob`,
  `conj_circleMoment`, `norm_circleMoment_le`, `norm_circleMoment_le_one`, `halfCircleMoment`,
  `halfCircleMoment_two_mul`, `conj_halfCircleMoment`, `norm_halfCircleMoment_le`,
  `norm_halfCircleMoment_le_one`.
* Carathéodory / Herglotz transform series and reversal:
  `caratheodoryKernel_eq_tsum_of_norm_lt_one`, `caratheodoryKernel_eq_tsum_of_one_lt_norm`,
  `herglotzTransform_eq_tsum_of_norm_lt_one`, `herglotzTransform_prob_eq_tsum_of_norm_lt_one`,
  `herglotzTransform_eq_tsum_of_one_lt_norm`, `herglotzTransform_prob_eq_tsum_of_one_lt_norm`,
  `sharp_herglotzTransform`.
* Half-integer Carathéodory kernel: `halfCaratheodoryFun`, `halfCaratheodoryFun_zero`,
  `halfCaratheodoryKernel_eq_tsum_of_norm_lt_one`, `halfCaratheodoryKernel_eq_tsum_of_one_lt_norm`,
  `halfCaratheodoryFun_eq_tsum_of_norm_lt_one`, `halfCaratheodoryFun_eq_tsum_of_one_lt_norm`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Sections 1, 6.1, 6.3):
* `\label{eq:caratheodory function}`, `\label{eq:kernel}`: `circleMoment`,
  `caratheodoryKernel_eq_tsum_of_norm_lt_one`, `caratheodoryKernel_eq_tsum_of_one_lt_norm`,
  `herglotzTransform_prob_eq_tsum_of_norm_lt_one`, `herglotzTransform_prob_eq_tsum_of_one_lt_norm`,
  `sharp_herglotzTransform`.
* `\label{eq:G}`, `\label{eq:Ginf}`: `halfCircleMoment`, `halfCaratheodoryFun`,
  `halfCaratheodoryKernel_eq_tsum_of_norm_lt_one`, `halfCaratheodoryKernel_eq_tsum_of_one_lt_norm`,
  `halfCaratheodoryFun_eq_tsum_of_norm_lt_one`, `halfCaratheodoryFun_eq_tsum_of_one_lt_norm`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Complex Filter Finset MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Moments, Carathéodory Kernel Series, and Reversal Anti-Symmetry -/

/-- Integer moment `c_k(μ) = ∫ z^{-k} dμ(z)` of a Borel measure `μ` on `Circle`. -/
def circleMoment (μ : Measure Circle) (k : ℤ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ (-k) ∂μ

theorem circleMoment_def (μ : Measure Circle) (k : ℤ) :
    circleMoment μ k = ∫ z : Circle, (z : ℂ) ^ (-k) ∂μ := rfl

/-- Evaluation of the zeroth moment `circleMoment μ 0 = μ.real univ`. -/
theorem circleMoment_zero (μ : Measure Circle) :
    circleMoment μ 0 = ((μ.real Set.univ : ℝ) : ℂ) := by
  simp [circleMoment]

/-- For a probability measure `μ` on `Circle`, the zeroth moment `circleMoment μ 0` equals `1`. -/
@[simp, grind =]
theorem circleMoment_zero_prob (μ : Measure Circle) [IsProbabilityMeasure μ] :
    circleMoment μ 0 = 1 := by
  simp [circleMoment_zero]

/-- Complex conjugation negates the index of `circleMoment`. -/
theorem conj_circleMoment (μ : Measure Circle) (k : ℤ) :
    starRingEnd ℂ (circleMoment μ k) = circleMoment μ (-k) := by
  rw [circleMoment, circleMoment, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hconj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.mul_conj', Circle.norm_coe]
    norm_num
  rw [map_zpow₀, hconj, inv_zpow, ← zpow_neg]

/-- Norm bound `‖circleMoment μ k‖ ≤ μ.real Set.univ` for any finite measure `μ` on `Circle`. -/
theorem norm_circleMoment_le (μ : Measure Circle) [IsFiniteMeasure μ] (k : ℤ) :
    ‖circleMoment μ k‖ ≤ μ.real Set.univ := by
  simpa [circleMoment] using
    (norm_integral_le_of_norm_le_const (μ := μ) (C := 1) <|
      Filter.Eventually.of_forall fun z : Circle ↦ by simp [norm_zpow, Circle.norm_coe])

/-- For a probability measure `μ` on `Circle`, every integer moment has norm at most `1`. -/
theorem norm_circleMoment_le_one (μ : Measure Circle) [IsProbabilityMeasure μ] (k : ℤ) :
    ‖circleMoment μ k‖ ≤ 1 := by
  simpa using norm_circleMoment_le μ k

/-- Half-integer moment `c_{m/2}(μ) = ∫ z^{-m/2} dμ(z)` with respect to the `[t₀, t₀ + 2π)`
square-root branch. -/
def halfCircleMoment (t₀ : ℝ) (μ : Measure Circle) (m : ℤ) : ℂ :=
  ∫ z : Circle, halfPow t₀ (z : ℂ) (-m) ∂μ

theorem halfCircleMoment_def (t₀ : ℝ) (μ : Measure Circle) (m : ℤ) :
    halfCircleMoment t₀ μ m = ∫ z : Circle, halfPow t₀ (z : ℂ) (-m) ∂μ := rfl

/-- Even half-integer moments `halfCircleMoment t₀ μ (2 * k)` agree with `circleMoment μ k`,
independently of the branch cut `t₀`. -/
@[simp, grind =]
theorem halfCircleMoment_two_mul (t₀ : ℝ) (μ : Measure Circle) (k : ℤ) :
    halfCircleMoment t₀ μ (2 * k) = circleMoment μ k := by
  simp only [halfCircleMoment, circleMoment]
  congr with z
  have hexp : -(2 * k) = 2 * (-k) := by ring
  rw [hexp, halfPow_two_mul]

/-- Evaluation of `halfCircleMoment t₀ μ 0`. -/
theorem halfCircleMoment_zero (t₀ : ℝ) (μ : Measure Circle) :
    halfCircleMoment t₀ μ 0 = circleMoment μ 0 := by
  simpa using halfCircleMoment_two_mul t₀ μ 0

/-- Complex conjugation negates the index of `halfCircleMoment`. -/
theorem conj_halfCircleMoment (t₀ : ℝ) (μ : Measure Circle) (m : ℤ) :
    starRingEnd ℂ (halfCircleMoment t₀ μ m) = halfCircleMoment t₀ μ (-m) := by
  rw [halfCircleMoment, halfCircleMoment, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [conj_halfPow_circle, neg_neg]

/-- Norm bound `‖halfCircleMoment t₀ μ m‖ ≤ μ.real Set.univ` for any finite measure `μ`. -/
theorem norm_halfCircleMoment_le (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    ‖halfCircleMoment t₀ μ m‖ ≤ μ.real Set.univ := by
  simpa [halfCircleMoment] using
    (norm_integral_le_of_norm_le_const (μ := μ) (C := 1) <|
      Filter.Eventually.of_forall fun z : Circle ↦ by simp)

/-- For a probability measure `μ` on `Circle`, every half-integer moment has norm at most `1`. -/
theorem norm_halfCircleMoment_le_one (t₀ : ℝ) (μ : Measure Circle) [IsProbabilityMeasure μ]
    (m : ℤ) : ‖halfCircleMoment t₀ μ m‖ ≤ 1 := by
  simpa using norm_halfCircleMoment_le t₀ μ m

private lemma circle_coe_sub_ne_zero_of_norm_ne_one {z : ℂ} (hz : ‖z‖ ≠ 1) (w : Circle) :
    (w : ℂ) - z ≠ 0 := by
  intro h
  exact hz (by rw [← sub_eq_zero.mp h, Circle.norm_coe])

private lemma continuous_circle_coe_local : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

private lemma integrable_and_integral_tsum_of_uniform_bound (μ : Measure Circle)
    [IsFiniteMeasure μ] {F : ℕ → Circle → ℂ} {B : ℕ → ℝ}
    (hmeas : ∀ k, AEStronglyMeasurable (F k) μ)
    (hbound : ∀ k w, ‖F k w‖ ≤ B k) (hsum : Summable B) :
    Integrable (fun w ↦ ∑' k, F k w) μ ∧
      (∫ w, (∑' k, F k w) ∂μ) = ∑' k, ∫ w, F k w ∂μ := by
  have hB_nonneg : ∀ k, 0 ≤ B k := fun k ↦ (norm_nonneg (F k 1)).trans (hbound k 1)
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
    Integrable.of_bound (hmeas k) (B k) (Filter.Eventually.of_forall (hbound k))
  have htsum_int : Integrable (fun w ↦ ∑' k, F k w) μ :=
    Integrable.of_bound (.tsum hmeas) (∑' k, B k) <|
      Filter.Eventually.of_forall fun w ↦
        (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ hbound k w))).trans (Summable.tsum_le_tsum (fun k ↦ hbound k w)
            (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k w)) hsum)
  have hnorm_sum : Summable (fun k ↦ ∫ w, ‖F k w‖ ∂μ) :=
    (hsum.mul_right (μ.real Set.univ)).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun k ↦ (integral_mono (hF_int k).norm (integrable_const (B k)) (hbound k)).trans_eq
        (by simp [mul_comm])
  exact ⟨htsum_int, (integral_tsum_of_summable_integral_norm hF_int hnorm_sum).symm⟩

/-- Interior geometric-series expansion of the Carathéodory kernel `(w + z) / (w - z)` for
`w : Circle` and `‖z‖ < 1`. -/
theorem caratheodoryKernel_eq_tsum_of_norm_lt_one (w : Circle) {z : ℂ} (hz : ‖z‖ < 1) :
    ((w : ℂ) + z) / ((w : ℂ) - z) =
      1 + 2 * ∑' k : ℕ, z ^ (k + 1) * (w : ℂ) ^ (-((k : ℤ) + 1)) := by
  set q : ℂ := z * (w : ℂ)⁻¹
  have hq : ‖q‖ < 1 := by simpa [q, Circle.norm_coe] using hz
  have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  have hwz : (w : ℂ) - z ≠ 0 := circle_coe_sub_ne_zero_of_norm_ne_one hz.ne w
  have hterm : ∀ k : ℕ, z ^ (k + 1) * (w : ℂ) ^ (-((k : ℤ) + 1)) = q * q ^ k := fun k ↦ by
    have hexp : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, pow_succ']
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have hq_def : q = z / (w : ℂ) := rfl
  rw [hq_def]
  field_simp [hw0, hwz]
  ring

/-- Exterior geometric-series expansion of the Carathéodory kernel `(w + z) / (w - z)` for
`w : Circle` and `1 < ‖z‖`. -/
theorem caratheodoryKernel_eq_tsum_of_one_lt_norm (w : Circle) {z : ℂ} (hz : 1 < ‖z‖) :
    ((w : ℂ) + z) / ((w : ℂ) - z) =
      -1 - 2 * ∑' k : ℕ, z ^ (-((k : ℤ) + 1)) * (w : ℂ) ^ ((k : ℤ) + 1) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  set q : ℂ := (w : ℂ) * z⁻¹
  have hq : ‖q‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hwz : (w : ℂ) - z ≠ 0 := circle_coe_sub_ne_zero_of_norm_ne_one hz.ne' w
  have hzsub : z - (w : ℂ) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hwz).symm
  have hterm : ∀ k : ℕ, z ^ (-((k : ℤ) + 1)) * (w : ℂ) ^ ((k : ℤ) + 1) = q * q ^ k := fun k ↦ by
    have hexp1 : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    have hexp2 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hexp1, hexp2, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow, mul_comm,
      pow_succ']
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have hq_def : q = (w : ℂ) / z := rfl
  rw [hq_def, inv_eq_one_div]
  field_simp [hz0, hwz, hzsub]
  ring

/-- Interior power-series expansion of `μ.herglotzTransform z` on `‖z‖ < 1` for a finite Borel
measure `μ` on `Circle`. -/
theorem herglotzTransform_eq_tsum_of_norm_lt_one (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z =
      circleMoment μ 0 + 2 * ∑' k : ℕ, circleMoment μ ((k : ℤ) + 1) * z ^ (k + 1) := by
  rw [Measure.herglotzTransform_def]
  have hcongr : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z)) =
      fun w : Circle ↦ 1 + 2 * ∑' k : ℕ, z ^ (k + 1) * (w : ℂ) ^ (-((k : ℤ) + 1)) :=
    funext fun w ↦ caratheodoryKernel_eq_tsum_of_norm_lt_one w hz
  obtain ⟨htsum_int, htsum_eq⟩ := integrable_and_integral_tsum_of_uniform_bound μ
    (F := fun k w ↦ z ^ (k + 1) * (w : ℂ) ^ (-((k : ℤ) + 1)))
    (B := fun k ↦ ‖z‖ ^ (k + 1))
    (fun k ↦ (continuous_const.mul (continuous_circle_coe_local.zpow₀ _ fun w ↦
      Or.inl (Circle.coe_ne_zero w))).aestronglyMeasurable)
    (fun k w ↦ by simp [norm_pow, norm_zpow, Circle.norm_coe])
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective (add_left_injective 1))
  rw [hcongr, integral_add (integrable_const _) (htsum_int.const_mul 2), integral_const,
    integral_const_mul, circleMoment_zero, Complex.real_smul, mul_one, htsum_eq]
  congr 2
  refine tsum_congr fun k ↦ ?_
  rw [integral_const_mul, circleMoment_def, mul_comm]

/-- Interior power-series expansion of `μ.herglotzTransform z` on `‖z‖ < 1` for a probability
measure `μ` on `Circle`. -/
theorem herglotzTransform_prob_eq_tsum_of_norm_lt_one (μ : Measure Circle)
    [IsProbabilityMeasure μ] {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z =
      1 + 2 * ∑' k : ℕ, circleMoment μ ((k : ℤ) + 1) * z ^ (k + 1) := by
  rw [herglotzTransform_eq_tsum_of_norm_lt_one μ hz, circleMoment_zero_prob]

/-- Exterior Laurent-series expansion of `μ.herglotzTransform z` on `1 < ‖z‖` for a finite Borel
measure `μ` on `Circle`. -/
theorem herglotzTransform_eq_tsum_of_one_lt_norm (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 1 < ‖z‖) :
    μ.herglotzTransform z =
      -circleMoment μ 0 -
        2 * ∑' k : ℕ, circleMoment μ (-((k : ℤ) + 1)) * z ^ (-((k : ℤ) + 1)) := by
  have hz_inv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  rw [Measure.herglotzTransform_def]
  have hcongr : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z)) =
      fun w : Circle ↦ -1 - 2 * ∑' k : ℕ, z ^ (-((k : ℤ) + 1)) * (w : ℂ) ^ ((k : ℤ) + 1) :=
    funext fun w ↦ caratheodoryKernel_eq_tsum_of_one_lt_norm w hz
  obtain ⟨htsum_int, htsum_eq⟩ := integrable_and_integral_tsum_of_uniform_bound μ
    (F := fun k w ↦ z ^ (-((k : ℤ) + 1)) * (w : ℂ) ^ ((k : ℤ) + 1))
    (B := fun k ↦ ‖z⁻¹‖ ^ (k + 1))
    (fun k ↦ (continuous_const.mul (continuous_circle_coe_local.zpow₀ _ fun w ↦
      Or.inl (Circle.coe_ne_zero w))).aestronglyMeasurable)
    (fun k w ↦ by
      have hexp : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [norm_mul, hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_zpow, Circle.norm_coe,
        one_zpow, mul_one, ← inv_pow, norm_inv])
    ((summable_geometric_of_lt_one (norm_nonneg _) hz_inv).comp_injective (add_left_injective 1))
  rw [hcongr, integral_sub (integrable_const _) (htsum_int.const_mul 2), integral_const,
    integral_const_mul, circleMoment_zero, Complex.real_smul, mul_neg_one, htsum_eq]
  congr 2
  refine tsum_congr fun k ↦ ?_
  rw [integral_const_mul, circleMoment_def, neg_neg, mul_comm]

/-- Exterior Laurent-series expansion of `μ.herglotzTransform z` on `1 < ‖z‖` for a probability
measure `μ` on `Circle`. -/
theorem herglotzTransform_prob_eq_tsum_of_one_lt_norm (μ : Measure Circle)
    [IsProbabilityMeasure μ] {z : ℂ} (hz : 1 < ‖z‖) :
    μ.herglotzTransform z =
      -1 - 2 * ∑' k : ℕ, circleMoment μ (-((k : ℤ) + 1)) * z ^ (-((k : ℤ) + 1)) := by
  rw [herglotzTransform_eq_tsum_of_one_lt_norm μ hz, circleMoment_zero_prob]

/-- Conjugate-reciprocal anti-symmetry `(μ.herglotzTransform)^\sharp(z) = -μ.herglotzTransform(z)`
for every Borel measure `μ` on `Circle` and every `z ≠ 0`. -/
theorem sharp_herglotzTransform (μ : Measure Circle) {z : ℂ} (hz : z ≠ 0) :
    sharp μ.herglotzTransform z = -μ.herglotzTransform z := by
  rw [sharp_apply, Measure.herglotzTransform_def, Measure.herglotzTransform_def, ← integral_conj,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  have hconj_w : starRingEnd ℂ (w : ℂ) = (w : ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.mul_conj', Circle.norm_coe]
    norm_num
  rw [map_div₀, map_add, map_sub, map_inv₀, Complex.conj_conj, hconj_w]
  have hwz_ne : (w : ℂ) * z ≠ 0 := mul_ne_zero hw0 hz
  rw [← mul_div_mul_right ((w : ℂ)⁻¹ + z⁻¹) ((w : ℂ)⁻¹ - z⁻¹) hwz_ne]
  have hnum : ((w : ℂ)⁻¹ + z⁻¹) * ((w : ℂ) * z) = (w : ℂ) + z := by
    rw [add_mul, inv_mul_cancel_left₀ hw0, mul_comm (w : ℂ) z, inv_mul_cancel_left₀ hz, add_comm]
  have hden : ((w : ℂ)⁻¹ - z⁻¹) * ((w : ℂ) * z) = -((w : ℂ) - z) := by
    rw [sub_mul, inv_mul_cancel_left₀ hw0, mul_comm (w : ℂ) z, inv_mul_cancel_left₀ hz, neg_sub]
  rw [hnum, hden, div_neg]

/-! ### Section 2: Half-Integer Carathéodory Kernel `halfCaratheodoryFun` -/

/-- Half-integer Carathéodory transform
`G(z) = ∫ branchSqrt t₀ w * branchSqrt t₀ z / (w - z) dμ(w)` associated with branch cut `t₀`. -/
def halfCaratheodoryFun (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) : ℂ :=
  ∫ w : Circle, branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) ∂μ

theorem halfCaratheodoryFun_def (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) :
    halfCaratheodoryFun t₀ μ z =
      ∫ w : Circle, branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) ∂μ := rfl

@[simp, grind =]
theorem halfCaratheodoryFun_zero (t₀ : ℝ) (μ : Measure Circle) :
    halfCaratheodoryFun t₀ μ 0 = 0 := by
  simp [halfCaratheodoryFun]

private lemma branchSqrt_mul_pow_eq_halfPow (t₀ : ℝ) (z : ℂ) (k : ℕ) :
    branchSqrt t₀ z * z ^ k = halfPow t₀ z (2 * (k : ℤ) + 1) := by
  have hexp : (2 * (k : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [halfPow_def, hexp, zpow_natCast, pow_succ, pow_mul, branchSqrt_sq, mul_comm]

private lemma branchSqrt_circle_div_coe (t₀ : ℝ) (w : Circle) :
    branchSqrt t₀ (w : ℂ) * (w : ℂ)⁻¹ = halfPow t₀ (w : ℂ) (-1) := by
  have hw : (w : ℂ)⁻¹ = halfPow t₀ (w : ℂ) (-2) := by
    have h2 : halfPow t₀ (w : ℂ) (-2) = halfPow t₀ (w : ℂ) (2 * (-1)) := by norm_num
    rw [h2, halfPow_two_mul, zpow_neg_one]
  rw [← halfPow_one t₀ (w : ℂ), hw, ← halfPow_add_circle]
  norm_num

/-- Interior half-power series expansion of `branchSqrt t₀ w * branchSqrt t₀ z / (w - z)` for
`w : Circle` and `‖z‖ < 1`. -/
theorem halfCaratheodoryKernel_eq_tsum_of_norm_lt_one (t₀ : ℝ) (w : Circle) {z : ℂ}
    (hz : ‖z‖ < 1) :
    branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) =
      ∑' k : ℕ, halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (2 * (k : ℤ) + 1) := by
  set q : ℂ := z * (w : ℂ)⁻¹
  have hq : ‖q‖ < 1 := by simpa [q, Circle.norm_coe] using hz
  have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  have hwz : (w : ℂ) - z ≠ 0 := circle_coe_sub_ne_zero_of_norm_ne_one hz.ne w
  have hterm : ∀ k : ℕ,
      halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (2 * (k : ℤ) + 1) =
        (branchSqrt t₀ (w : ℂ) * (w : ℂ)⁻¹ * branchSqrt t₀ z) * q ^ k := fun k ↦ by
    rw [← branchSqrt_mul_pow_eq_halfPow, mul_pow, inv_pow, ← zpow_natCast (w : ℂ) k,
      ← zpow_neg, ← halfPow_two_mul t₀ (w : ℂ) (-(k : ℤ)), branchSqrt_circle_div_coe]
    have hadd : halfPow t₀ (w : ℂ) (-1) * halfPow t₀ (w : ℂ) (2 * -(k : ℤ)) =
        halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) := by
      rw [← halfPow_add_circle]; congr 1; ring
    calc
      halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * (branchSqrt t₀ z * z ^ k)
          = (halfPow t₀ (w : ℂ) (-1) * halfPow t₀ (w : ℂ) (2 * -(k : ℤ))) *
              (branchSqrt t₀ z * z ^ k) := by rw [hadd]
      _ = halfPow t₀ (w : ℂ) (-1) * branchSqrt t₀ z *
            (z ^ k * halfPow t₀ (w : ℂ) (2 * -(k : ℤ))) := by ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have hq_def : q = z / (w : ℂ) := rfl
  rw [hq_def]
  field_simp [hw0, hwz]

/-- Exterior half-power series expansion of `branchSqrt t₀ w * branchSqrt t₀ z / (w - z)` for
`w : Circle` and `1 < ‖z‖`. -/
theorem halfCaratheodoryKernel_eq_tsum_of_one_lt_norm (t₀ : ℝ) (w : Circle) {z : ℂ}
    (hz : 1 < ‖z‖) :
    branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) =
      -∑' k : ℕ, halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  set q : ℂ := (w : ℂ) * z⁻¹
  have hq : ‖q‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hwz : (w : ℂ) - z ≠ 0 := circle_coe_sub_ne_zero_of_norm_ne_one hz.ne' w
  have hzsub : z - (w : ℂ) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hwz).symm
  have hterm : ∀ k : ℕ,
      halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) =
        (branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z * z⁻¹) * q ^ k := fun k ↦ by
    rw [← branchSqrt_mul_pow_eq_halfPow t₀ (w : ℂ) k, halfPow_neg,
      ← branchSqrt_mul_pow_eq_halfPow t₀ z k, mul_inv]
    have hsqrt_z : (branchSqrt t₀ z)⁻¹ = branchSqrt t₀ z * z⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_assoc, ← sq, branchSqrt_sq, mul_inv_cancel₀ hz0]
    rw [hsqrt_z, ← inv_pow, mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have hq_def : q = (w : ℂ) / z := rfl
  rw [hq_def]
  simp only [inv_eq_one_div]
  field_simp [hz0, hwz, hzsub]
  ring

/-- Interior half-power series expansion of `halfCaratheodoryFun t₀ μ z` on `‖z‖ < 1` for any
finite Borel measure `μ` on `Circle`. -/
theorem halfCaratheodoryFun_eq_tsum_of_norm_lt_one (t₀ : ℝ) (μ : Measure Circle)
    [IsFiniteMeasure μ] {z : ℂ} (hz : ‖z‖ < 1) :
    halfCaratheodoryFun t₀ μ z =
      ∑' k : ℕ, halfCircleMoment t₀ μ (2 * (k : ℤ) + 1) * halfPow t₀ z (2 * (k : ℤ) + 1) := by
  rw [halfCaratheodoryFun_def]
  have hcongr : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z)) =
      fun w : Circle ↦
        ∑' k : ℕ, halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (2 * (k : ℤ) + 1) :=
    funext fun w ↦ halfCaratheodoryKernel_eq_tsum_of_norm_lt_one t₀ w hz
  obtain ⟨_, htsum_eq⟩ := integrable_and_integral_tsum_of_uniform_bound μ
    (F := fun k w ↦ halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (2 * (k : ℤ) + 1))
    (B := fun k ↦ Real.sqrt ‖z‖ * ‖z‖ ^ k)
    (fun k ↦ ((integrable_halfPow_circle t₀ μ _).mul_const _).aestronglyMeasurable)
    (fun k w ↦ by
      rw [norm_mul, norm_halfPow_circle, one_mul, ← branchSqrt_mul_pow_eq_halfPow, norm_mul,
        norm_branchSqrt, norm_pow])
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)
  rw [hcongr, htsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [integral_mul_const, halfCircleMoment_def]

/-- Exterior half-power series expansion of `halfCaratheodoryFun t₀ μ z` on `1 < ‖z‖` for any
finite Borel measure `μ` on `Circle`. -/
theorem halfCaratheodoryFun_eq_tsum_of_one_lt_norm (t₀ : ℝ) (μ : Measure Circle)
    [IsFiniteMeasure μ] {z : ℂ} (hz : 1 < ‖z‖) :
    halfCaratheodoryFun t₀ μ z =
      -∑' k : ℕ,
        halfCircleMoment t₀ μ (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) := by
  have hz_inv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  rw [halfCaratheodoryFun_def]
  have hcongr : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z)) =
      fun w : Circle ↦
        -∑' k : ℕ, halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) :=
    funext fun w ↦ halfCaratheodoryKernel_eq_tsum_of_one_lt_norm t₀ w hz
  obtain ⟨_, htsum_eq⟩ := integrable_and_integral_tsum_of_uniform_bound μ
    (F := fun k w ↦ halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) * halfPow t₀ z (-(2 * (k : ℤ) + 1)))
    (B := fun k ↦ (Real.sqrt ‖z‖)⁻¹ * ‖z⁻¹‖ ^ k)
    (fun k ↦ ((integrable_halfPow_circle t₀ μ _).mul_const _).aestronglyMeasurable)
    (fun k w ↦ by
      rw [norm_mul, norm_halfPow_circle, one_mul, halfPow_neg, norm_inv,
        ← branchSqrt_mul_pow_eq_halfPow, norm_mul, norm_branchSqrt, norm_pow, mul_inv, ← inv_pow,
        norm_inv])
    ((summable_geometric_of_lt_one (norm_nonneg _) hz_inv).mul_left _)
  rw [hcongr, integral_neg, htsum_eq]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [integral_mul_const, halfCircleMoment_def, neg_neg]

end Papers.arxiv_2410_12094
