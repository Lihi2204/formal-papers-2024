module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2404_13492.FiniteToda
public import Papers.arxiv_2404_13492.HungryToda

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Matrix-Weight Benchmark and Non-Commutativity Counterexamples

This module constructs an explicit compactly supported piecewise-constant symmetric
positive-definite `2 × 2` real matrix weight on `[1, 4]` satisfying all standing assumptions of
`arXiv:2404.13492v1` (`∫_ℝ W(x) dx = I_2`, Bochner-integrable `ℤ`-moments, and invertible moment
matrices), and uses it to establish both non-commutative factor-order counterexamples documented in
`README.md#formalization-notes`:

1. **Normalized positive-definite `2 × 2` matrix weight on `[1, 4]`**: `benchmarkMatrixWeight`,
   symmetry and positive definiteness on `[1, 4]`, support inside `[1, 4]`, normalization
   `∫ x, benchmarkMatrixWeight x = 1`, Bochner-integrable `ℤ`-moments, closed-form rational moments
   for `k : ℕ`, and all-order `θ = 1` moment-matrix invertibility (`α : ℤ`, `k : ℕ`).
2. **Recurrence-coefficient transpose counterexample (`\eqref{recurrenceq}`)**:
   `benchmark_recurrenceEll_transpose_ne` proves that at `p = 2, θ = 1, α = 1, n = 0, j = 0`, the
   unique monic recurrence coefficient `ℓ` satisfying `X * Q 0 = Q 1 + C ℓ * Q 0` satisfies
   `ℓᵀ ≠ ⟨P 0, X * Q 0⟩_1^(1) * (H 0)⁻¹`.
3. **Non-commutative `τ`-equation outer-factor counterexample (`\eqref{be}`)**:
   `quasiDetNormH_benchmark_two_zero_two_eq_tau` and `benchmark_tau_bilinear_ne_paper_order` prove
   that at `p = 2, θ = 2, α = 0`, all required `θ = 2` deformed moment matrices (`0 ≤ α ≤ 3`,
   `k ≤ 3`) are invertible, `H_2^(0)` satisfies the repaired outer-factor order
   `H_1^(3) + H_1^(1) ((H_0^(3))⁻¹ - (H_1^(0))⁻¹) H_1^(2)`, and `H_2^(0)` is strictly unequal to
   the printed reversed outer-factor expression
   `H_1^(3) + H_1^(2) ((H_0^(3))⁻¹ - (H_1^(0))⁻¹) H_1^(1)`.

## Main declarations

* `benchmarkMatA1`, `benchmarkMatA2`, `benchmarkMatA3`, `benchmarkMatrixWeight`,
  `benchmarkMatrixWeight_eq_zero_of_notMem`, `benchmarkMatrixWeight_posDef`,
  `hasIntegrableZMoments_benchmarkMatrixWeight`, `matrixMoment_benchmarkMatrixWeight_nat`,
  `integral_benchmarkMatrixWeight`, `isUnit_deformedMomentMatrix_benchmark_one`.
* `benchmark_recurrenceEll_transpose_ne`,
  `isUnit_deformedMomentMatrix_benchmark_two_le_three`,
  `quasiDetNormH_benchmark_two_zero_two_eq_tau`,
  `benchmark_tau_bilinear_ne_paper_order`.

## Source correspondence

* Section 2.2 (`\eqref{moments}`), Section 3.1 (`\eqref{recurrenceq}`), and Section 3.2
  (`\eqref{be}`): `benchmarkMatrixWeight`, `isUnit_deformedMomentMatrix_benchmark_one`,
  `benchmark_recurrenceEll_transpose_ne`, `quasiDetNormH_benchmark_two_zero_two_eq_tau`,
  `benchmark_tau_bilinear_ne_paper_order`.

## Formalization notes

* Section 3.1, Proposition 3.1, eq. (3.8) (`arXiv:2404.13492v1`): disproved for the
  printed right-inverse order by `benchmark_recurrenceEll_transpose_ne`.
* Section 3.2, Remark 3.4, eq. (3.17) (`arXiv:2404.13492v1`): disproved for the printed
  outer-factor order by `benchmark_tau_bilinear_ne_paper_order`.
-/

public section

namespace Papers.arxiv_2404_13492

open Matrix Polynomial MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Compactly supported positive-definite `2 × 2` matrix weight on `[1, 4]` -/

section BenchmarkWeight

/-- First symmetric positive-definite `2 × 2` block `[[2, 0], [0, 1/2]]` of
`benchmarkMatrixWeight`. -/
noncomputable def benchmarkMatA1 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, (1 : ℝ) / 2]

/-- Definitional expansion of `benchmarkMatA1`. -/
theorem benchmarkMatA1_def : benchmarkMatA1 = !![2, 0; 0, (1 : ℝ) / 2] := by rfl

/-- Second symmetric positive-definite `2 × 2` block `[[1/2, 1/2], [1/2, 1]]` of
`benchmarkMatrixWeight`. -/
noncomputable def benchmarkMatA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 2, (1 : ℝ) / 2; (1 : ℝ) / 2, 1]

/-- Definitional expansion of `benchmarkMatA2`. -/
theorem benchmarkMatA2_def :
    benchmarkMatA2 = !![(1 : ℝ) / 2, (1 : ℝ) / 2; (1 : ℝ) / 2, 1] := by rfl

/-- Third symmetric positive-definite `2 × 2` block `[[1/2, -1/2], [-1/2, 3/2]]` of
`benchmarkMatrixWeight`. -/
noncomputable def benchmarkMatA3 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 2, -((1 : ℝ) / 2); -((1 : ℝ) / 2), (3 : ℝ) / 2]

/-- Definitional expansion of `benchmarkMatA3`. -/
theorem benchmarkMatA3_def :
    benchmarkMatA3 = !![(1 : ℝ) / 2, -((1 : ℝ) / 2); -((1 : ℝ) / 2), (3 : ℝ) / 2] := by rfl

/-- Piecewise-constant symmetric positive-definite `2 × 2` real matrix weight on `[1, 4]` equal to
`(1 / 3) • A₁` on `[1, 2)`, `(1 / 3) • A₂` on `[2, 3)`, `(1 / 3) • A₃` on `[3, 4]`, and `0`
outside `[1, 4]`. -/
noncomputable def benchmarkMatrixWeight (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA1) x +
    (Set.Ico (2 : ℝ) 3).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA2) x +
    (Set.Icc (3 : ℝ) 4).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA3) x

/-- Definitional expansion of `benchmarkMatrixWeight`. -/
theorem benchmarkMatrixWeight_def (x : ℝ) :
    benchmarkMatrixWeight x =
      (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA1) x +
        (Set.Ico (2 : ℝ) 3).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA2) x +
        (Set.Icc (3 : ℝ) 4).indicator (fun _ ↦ ((1 : ℝ) / 3) • benchmarkMatA3) x := by rfl

/-- `benchmarkMatrixWeight` vanishes identically outside the compact interval `[1, 4]`. -/
theorem benchmarkMatrixWeight_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (1 : ℝ) 4) :
    benchmarkMatrixWeight x = 0 := by
  rw [benchmarkMatrixWeight_def]
  have h1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx ⟨h.1, le_trans (le_of_lt h.2) (by norm_num)⟩
  have h2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦
    hx ⟨le_trans (by norm_num) h.1, le_trans (le_of_lt h.2) (by norm_num)⟩
  have h3 : x ∉ Set.Icc (3 : ℝ) 4 := fun h ↦ hx ⟨le_trans (by norm_num) h.1, h.2⟩
  simp [Set.indicator_of_notMem, h1, h2, h3]

private lemma posDef_fin2_of {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; apply hv; ext i
    fin_cases i <;> [exact not_not.mp (not_or.mp h).1; exact not_not.mp (not_or.mp h).2]
  have hsum : v.sum (fun i xi ↦ v.sum (fun j xj ↦ star xi * (!![a, b; b, d] i j) * xj)) =
      a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + d * (v 1) ^ 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp only [Fin.sum_univ_two]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial, of_apply, cons_val_zero, cons_val_one]; ring
  rw [hsum]
  suffices hmul : 0 < 4 * a * (a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + d * (v 1) ^ 2) by nlinarith
  rw [show 4 * a * (a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + d * (v 1) ^ 2) =
      (2 * a * v 0 + 2 * b * v 1) ^ 2 + 4 * (a * d - b ^ 2) * (v 1) ^ 2 by ring]
  by_cases hv1 : v 1 = 0
  · rcases hv01 with hv0 | hv1'
    · rw [hv1]
      have hpos : 0 < (2 * a * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) hv0)
      linarith
    · exact absurd hv1 hv1'
  · have hsq1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
    have hsq0 : 0 ≤ (2 * a * v 0 + 2 * b * v 1) ^ 2 := sq_nonneg _
    nlinarith

/-- On `[1, 4]`, `benchmarkMatrixWeight x` is everywhere symmetric positive definite. -/
theorem benchmarkMatrixWeight_posDef {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 4) :
    (benchmarkMatrixWeight x).PosDef := by
  rcases hx with ⟨hx1, hx4⟩
  rw [benchmarkMatrixWeight_def]
  by_cases hx2 : x < 2
  · have hm1 : x ∈ Set.Ico (1 : ℝ) 2 := ⟨hx1, hx2⟩
    have hm2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [h.1]
    have hm3 : x ∉ Set.Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
    simp only [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
      add_zero]
    rw [show ((1 : ℝ) / 3) • benchmarkMatA1 = !![(2 : ℝ) / 3, 0; 0, (1 : ℝ) / 6] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkMatA1_def] <;> norm_num]
    exact posDef_fin2_of (by norm_num) (by norm_num)
  · by_cases hx3 : x < 3
    · have hm1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx2 h.2
      have hm2 : x ∈ Set.Ico (2 : ℝ) 3 := ⟨not_lt.mp hx2, hx3⟩
      have hm3 : x ∉ Set.Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3,
        zero_add, add_zero]
      rw [show ((1 : ℝ) / 3) • benchmarkMatA2 =
          !![(1 : ℝ) / 6, (1 : ℝ) / 6; (1 : ℝ) / 6, (1 : ℝ) / 3] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkMatA2_def] <;> norm_num]
      exact posDef_fin2_of (by norm_num) (by norm_num)
    · have hm1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx2 h.2
      have hm2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ hx3 h.2
      have hm3 : x ∈ Set.Icc (3 : ℝ) 4 := ⟨not_lt.mp hx3, hx4⟩
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3,
        zero_add]
      have hEq : ((1 : ℝ) / 3) • benchmarkMatA3 =
          !![(1 : ℝ) / 6, -((1 : ℝ) / 6); -((1 : ℝ) / 6), (1 : ℝ) / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkMatA3_def] <;> norm_num
      rw [hEq]
      exact posDef_fin2_of (by norm_num) (by norm_num)

private lemma smul_benchmark_eq_sum (f : ℝ → ℝ) (x : ℝ) :
    f x • benchmarkMatrixWeight x =
      (Set.Ico (1 : ℝ) 2).indicator (fun t ↦ (f t * ((1 : ℝ) / 3)) • benchmarkMatA1) x +
        (Set.Ico (2 : ℝ) 3).indicator (fun t ↦ (f t * ((1 : ℝ) / 3)) • benchmarkMatA2) x +
        (Set.Icc (3 : ℝ) 4).indicator (fun t ↦ (f t * ((1 : ℝ) / 3)) • benchmarkMatA3) x := by
  rw [benchmarkMatrixWeight_def, smul_add, smul_add]
  congr 1
  · congr 1
    · by_cases h : x ∈ Set.Ico (1 : ℝ) 2 <;> simp [h, smul_smul]
    · by_cases h : x ∈ Set.Ico (2 : ℝ) 3 <;> simp [h, smul_smul]
  · by_cases h : x ∈ Set.Icc (3 : ℝ) 4 <;> simp [h, smul_smul]

/-- `benchmarkMatrixWeight` has Bochner-integrable `x^k` moments for all integer exponents
`k : ℤ`. -/
theorem hasIntegrableZMoments_benchmarkMatrixWeight :
    HasIntegrableZMoments benchmarkMatrixWeight := by
  intro k
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ k * ((1 : ℝ) / 3)) (Set.Icc (1 : ℝ) 4) :=
    (continuousOn_id.zpow₀ k
      fun x hx ↦ Or.inl (fun h0 ↦ by change x = 0 at h0; linarith [hx.1])).mul
      continuousOn_const
  have hintIcc : IntegrableOn (fun x : ℝ ↦ x ^ k * ((1 : ℝ) / 3)) (Set.Icc (1 : ℝ) 4) :=
    hcont.integrableOn_Icc
  have hsub1 : Set.Ico (1 : ℝ) 2 ⊆ Set.Icc 1 4 :=
    fun _ hx ↦ ⟨hx.1, le_trans (le_of_lt hx.2) (by norm_num)⟩
  have hsub2 : Set.Ico (2 : ℝ) 3 ⊆ Set.Icc 1 4 :=
    fun _ hx ↦ ⟨le_trans (by norm_num) hx.1, le_trans (le_of_lt hx.2) (by norm_num)⟩
  have hsub3 : Set.Icc (3 : ℝ) 4 ⊆ Set.Icc 1 4 :=
    fun _ hx ↦ ⟨le_trans (by norm_num) hx.1, hx.2⟩
  have hint1 : Integrable ((Set.Ico (1 : ℝ) 2).indicator
      (fun t : ℝ ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA1)) := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact Integrable.smul_const (hintIcc.mono_set hsub1) benchmarkMatA1
  have hint2 : Integrable ((Set.Ico (2 : ℝ) 3).indicator
      (fun t : ℝ ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA2)) := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact Integrable.smul_const (hintIcc.mono_set hsub2) benchmarkMatA2
  have hint3 : Integrable ((Set.Icc (3 : ℝ) 4).indicator
      (fun t : ℝ ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA3)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact Integrable.smul_const (hintIcc.mono_set hsub3) benchmarkMatA3
  have hEq : (fun x : ℝ ↦ (x ^ k) • benchmarkMatrixWeight x) =
      fun x : ℝ ↦
        (Set.Ico (1 : ℝ) 2).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA1) x +
          (Set.Ico (2 : ℝ) 3).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA2) x +
          (Set.Icc (3 : ℝ) 4).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA3) x :=
    _root_.funext (smul_benchmark_eq_sum (fun x ↦ x ^ k))
  rw [hEq]
  exact (hint1.add hint2).add hint3

/-- Closed-form rational formula for all nonnegative integer moments
`matrixMoment benchmarkMatrixWeight (k : ℕ)`. -/
theorem matrixMoment_benchmarkMatrixWeight_nat (k : ℕ) :
    matrixMoment benchmarkMatrixWeight (k : ℤ) =
      (1 / (3 * ((k : ℝ) + 1))) •
        (((2 : ℝ) ^ (k + 1) - 1) • benchmarkMatA1 +
          ((3 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) • benchmarkMatA2 +
          ((4 : ℝ) ^ (k + 1) - (3 : ℝ) ^ (k + 1)) • benchmarkMatA3) := by
  rw [matrixMoment_def]
  let f1 := (Set.Ico (1 : ℝ) 2).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA1)
  let f2 := (Set.Ico (2 : ℝ) 3).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA2)
  let f3 := (Set.Icc (3 : ℝ) 4).indicator (fun t ↦ (t ^ k * ((1 : ℝ) / 3)) • benchmarkMatA3)
  have hpow : (fun x : ℝ ↦ (x ^ (k : ℤ)) • benchmarkMatrixWeight x) = (f1 + f2) + f3 := by
    ext x : 1
    simp only [Pi.add_apply, f1, f2, f3]
    rw [zpow_natCast]
    exact smul_benchmark_eq_sum (fun t ↦ t ^ k) x
  have hintPow : ∀ a b : ℝ, IntegrableOn (fun t : ℝ ↦ t ^ k * ((1 : ℝ) / 3)) (Set.Icc a b) :=
    fun a b ↦ ((continuous_pow k).mul continuous_const).continuousOn.integrableOn_Icc
  have hint1 : Integrable f1 := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact Integrable.smul_const ((hintPow 1 2).mono_set Set.Ico_subset_Icc_self) _
  have hint2 : Integrable f2 := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact Integrable.smul_const ((hintPow 2 3).mono_set Set.Ico_subset_Icc_self) _
  have hint3 : Integrable f3 := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact Integrable.smul_const (hintPow 3 4) _
  have hIntAdd : (∫ x : ℝ, ((f1 + f2) + f3) x) =
      (∫ x : ℝ, f1 x) + (∫ x : ℝ, f2 x) + (∫ x : ℝ, f3 x) :=
    (integral_add (hint1.add hint2) hint3).trans (congrArg (· + ∫ x : ℝ, f3 x)
      (integral_add hint1 hint2))
  rw [hpow, hIntAdd]
  dsimp only [f1, f2, f3]
  rw [integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc, integral_Ico_eq_integral_Ioc,
    integral_Ico_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_smul_const, integral_smul_const, integral_smul_const,
    integral_mul_const, integral_mul_const, integral_mul_const,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
    ← intervalIntegral.integral_of_le (by norm_num : (3 : ℝ) ≤ 4),
    integral_pow, integral_pow, integral_pow, one_pow]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  · congr 1
    · congr 1; field_simp [hk1]
    · congr 1; field_simp [hk1]
  · congr 1; field_simp [hk1]

/-- Normalization `∫ x : ℝ, benchmarkMatrixWeight x = 1` (`m_0 = I_2`). -/
theorem integral_benchmarkMatrixWeight :
    (∫ x : ℝ, benchmarkMatrixWeight x) = 1 := by
  have h0 := matrixMoment_benchmarkMatrixWeight_nat 0
  rw [matrixMoment_def] at h0
  simp only [Nat.cast_zero, zpow_zero, one_smul] at h0
  rw [h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [benchmarkMatA1_def, benchmarkMatA2_def, benchmarkMatA3_def]
      norm_num

private noncomputable def entryCLM {p : ℕ} (a b : Fin p) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integral_matrix_apply {p : ℕ} {F : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hF : Integrable F) (a b : Fin p) :
    (∫ x : ℝ, F x) a b = ∫ x : ℝ, F x a b :=
  ((entryCLM a b).integral_comp_comm hF).symm

private lemma benchmarkWeight_quad_lower {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 4) (u : Fin 2 → ℝ) :
    ((1 : ℝ) / 20) * ((u 0) ^ 2 + (u 1) ^ 2) ≤
      ∑ a : Fin 2, ∑ b : Fin 2, u a * benchmarkMatrixWeight x a b * u b := by
  rcases hx with ⟨hx1, hx4⟩
  simp only [Fin.sum_univ_two, benchmarkMatrixWeight_def]
  by_cases hx2 : x < 2
  · have hm1 : x ∈ Set.Ico (1 : ℝ) 2 := ⟨hx1, hx2⟩
    have hm2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [h.1]
    have hm3 : x ∉ Set.Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
    simp only [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
      add_zero, benchmarkMatA1_def]
    change (1 : ℝ) / 20 * ((u 0) ^ 2 + (u 1) ^ 2) ≤
      u 0 * ((1 / 3) * 2) * u 0 + u 0 * ((1 / 3) * 0) * u 1 +
        (u 1 * ((1 / 3) * 0) * u 0 + u 1 * ((1 / 3) * (1 / 2)) * u 1)
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · by_cases hx3 : x < 3
    · have hm1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx2 h.2
      have hm2 : x ∈ Set.Ico (2 : ℝ) 3 := ⟨not_lt.mp hx2, hx3⟩
      have hm3 : x ∉ Set.Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3,
        zero_add, add_zero, benchmarkMatA2_def]
      change (1 : ℝ) / 20 * ((u 0) ^ 2 + (u 1) ^ 2) ≤
        u 0 * ((1 / 3) * (1 / 2)) * u 0 + u 0 * ((1 / 3) * (1 / 2)) * u 1 +
          (u 1 * ((1 / 3) * (1 / 2)) * u 0 + u 1 * ((1 / 3) * 1) * u 1)
      nlinarith [sq_nonneg (7 * u 0 + 10 * u 1), sq_nonneg (u 0), sq_nonneg (u 1)]
    · have hm1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx2 h.2
      have hm2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ hx3 h.2
      have hm3 : x ∈ Set.Icc (3 : ℝ) 4 := ⟨not_lt.mp hx3, hx4⟩
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
        Set.indicator_of_mem hm3, zero_add, benchmarkMatA3_def]
      change (1 : ℝ) / 20 * ((u 0) ^ 2 + (u 1) ^ 2) ≤
        u 0 * ((1 / 3) * (1 / 2)) * u 0 + u 0 * ((1 / 3) * -(1 / 2)) * u 1 +
          (u 1 * ((1 / 3) * -(1 / 2)) * u 0 + u 1 * ((1 / 3) * (3 / 2)) * u 1)
      nlinarith [sq_nonneg (7 * u 0 - 10 * u 1), sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma benchmarkWeight_quad_nonneg (α : ℤ) (x : ℝ) (u : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      u a * ((x ^ α) • benchmarkMatrixWeight x) a b * u b := by
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 4
  · have hxpos : 0 ≤ x ^ α := zpow_nonneg (by linarith [hx.1]) α
    have hlow := benchmarkWeight_quad_lower hx u
    have hsum_eq : ∑ a : Fin 2, ∑ b : Fin 2, u a * ((x ^ α) • benchmarkMatrixWeight x) a b * u b =
        x ^ α * ∑ a : Fin 2, ∑ b : Fin 2, u a * benchmarkMatrixWeight x a b * u b := by
      simp only [Fin.sum_univ_two]
      change u 0 * (x ^ α * benchmarkMatrixWeight x 0 0) * u 0 +
          u 0 * (x ^ α * benchmarkMatrixWeight x 0 1) * u 1 +
          (u 1 * (x ^ α * benchmarkMatrixWeight x 1 0) * u 0 +
            u 1 * (x ^ α * benchmarkMatrixWeight x 1 1) * u 1) = _
      ring
    rw [hsum_eq]
    refine mul_nonneg hxpos (le_trans ?_ hlow)
    positivity
  · simp [benchmarkMatrixWeight_eq_zero_of_notMem hx]

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) : (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_sum_coeff_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma finset_sum_eval_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x : ℝ ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- At `θ = 1`, every shifted Hankel moment matrix
`deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 1 α k` (`α : ℤ`, `k : ℕ`) is invertible
over `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_deformedMomentMatrix_benchmark_one (α : ℤ) (k : ℕ) :
    IsUnit (deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 1 α k) := by
  let M := deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 1 α k
  let φ := blockToFlatAlgEquiv k 2 ℝ
  suffices hFlat : IsUnit (φ M) by
    rcases hFlat with ⟨u, hu⟩
    refine ⟨⟨φ.symm u.val, φ.symm u.inv, ?_, ?_⟩, by dsimp only; rw [hu, φ.symm_apply_apply]⟩
    · rw [← map_mul, u.val_inv, map_one]
    · rw [← map_mul, u.inv_val, map_one]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let F : ℝ → Fin 2 → ℝ := fun x a ↦ ∑ i : Fin k, v (finProdFinEquiv (i, a)) * x ^ i.val
  let q : ℝ → ℝ := fun x ↦
    ∑ a : Fin 2, ∑ b : Fin 2, F x a * ((x ^ α) • benchmarkMatrixWeight x) a b * F x b
  have hMomEntry : ∀ (m : ℤ) (a b : Fin 2),
      matrixMoment benchmarkMatrixWeight m a b =
        ∫ x : ℝ, ((x ^ m) • benchmarkMatrixWeight x) a b := fun m a b ↦ by
    rw [matrixMoment_def]
    exact integral_matrix_apply (hasIntegrableZMoments_benchmarkMatrixWeight m) a b
  have hTermInt : ∀ (r s : Fin (k * 2)),
      Integrable (fun x : ℝ ↦
        v r * (((x ^ (α + ((finProdFinEquiv.symm r).1.val : ℤ) +
          ((finProdFinEquiv.symm s).1.val : ℤ))) • benchmarkMatrixWeight x)
          (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2) * v s) := by
    intro r s
    have hm := (entryCLM (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2).integrable_comp
      (hasIntegrableZMoments_benchmarkMatrixWeight
        (α + ((finProdFinEquiv.symm r).1.val : ℤ) + ((finProdFinEquiv.symm s).1.val : ℤ)))
    exact (hm.const_mul (v r)).mul_const (v s)
  have hQuadEq : ∀ x : ℝ, x ≠ 0 →
      q x = ∑ r : Fin (k * 2), ∑ s : Fin (k * 2),
        v r * (((x ^ (α + ((finProdFinEquiv.symm r).1.val : ℤ) +
          ((finProdFinEquiv.symm s).1.val : ℤ))) • benchmarkMatrixWeight x)
          (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2) * v s := by
    intro x hx0
    rw [← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
    have hInner : ∀ i : Fin k, ∀ a : Fin 2,
        (∑ s : Fin (k * 2),
          v (finProdFinEquiv (i, a)) *
            (((x ^ (α + (i.val : ℤ) + ((finProdFinEquiv.symm s).1.val : ℤ))) •
              benchmarkMatrixWeight x) a (finProdFinEquiv.symm s).2) * v s) =
        ∑ j : Fin k, ∑ b : Fin 2,
          v (finProdFinEquiv (i, a)) *
            (((x ^ (α + (i.val : ℤ) + (j.val : ℤ))) • benchmarkMatrixWeight x) a b) *
            v (finProdFinEquiv (j, b)) := fun i a ↦ by
      rw [← finProdFinEquiv.sum_comp]; simp [Fintype.sum_prod_type]
    simp_rw [hInner]
    have hRHS : (∑ x_1 : Fin k, ∑ x_2 : Fin 2, ∑ j : Fin k, ∑ b : Fin 2,
        v (finProdFinEquiv (x_1, x_2)) *
          (((x ^ (α + (x_1.val : ℤ) + (j.val : ℤ))) • benchmarkMatrixWeight x) x_2 b) *
          v (finProdFinEquiv (j, b))) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin k, ∑ j : Fin k,
          v (finProdFinEquiv (i, a)) *
            (((x ^ (α + (i.val : ℤ) + (j.val : ℤ))) • benchmarkMatrixWeight x) a b) *
            v (finProdFinEquiv (j, b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hSwap : ∀ i : Fin k,
          (∑ j : Fin k, ∑ b : Fin 2,
            v (finProdFinEquiv (i, a)) *
              (((x ^ (α + (i.val : ℤ) + (j.val : ℤ))) • benchmarkMatrixWeight x) a b) *
              v (finProdFinEquiv (j, b))) =
          ∑ b : Fin 2, ∑ j : Fin k,
            v (finProdFinEquiv (i, a)) *
              (((x ^ (α + (i.val : ℤ) + (j.val : ℤ))) • benchmarkMatrixWeight x) a b) *
              v (finProdFinEquiv (j, b)) := fun _ ↦ Finset.sum_comm
      simp_rw [hSwap]; exact Finset.sum_comm
    rw [hRHS]; dsimp only [q, F]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v (finProdFinEquiv (i, a)) * x ^ i.val *
        (x ^ α * benchmarkMatrixWeight x a b) * (v (finProdFinEquiv (j, b)) * x ^ j.val) =
      v (finProdFinEquiv (i, a)) *
        (x ^ (α + (i.val : ℤ) + (j.val : ℤ)) * benchmarkMatrixWeight x a b) *
        v (finProdFinEquiv (j, b))
    rw [zpow_add₀ hx0, zpow_add₀ hx0, zpow_natCast, zpow_natCast]; ring
  have hSumInt : Integrable (fun x : ℝ ↦ ∑ r : Fin (k * 2), ∑ s : Fin (k * 2),
      v r * (((x ^ (α + ((finProdFinEquiv.symm r).1.val : ℤ) +
        ((finProdFinEquiv.symm s).1.val : ℤ))) • benchmarkMatrixWeight x)
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2) * v s) :=
    integrable_finset_sum_real _ fun r _ ↦ integrable_finset_sum_real _ fun s _ ↦ hTermInt r s
  have hqAE : (fun x : ℝ ↦ ∑ r : Fin (k * 2), ∑ s : Fin (k * 2),
      v r * (((x ^ (α + ((finProdFinEquiv.symm r).1.val : ℤ) +
        ((finProdFinEquiv.symm s).1.val : ℤ))) • benchmarkMatrixWeight x)
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2) * v s) =ᵐ[volume] q := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    exact (hQuadEq x hx).symm
  have hqInt : Integrable q := hSumInt.congr hqAE
  have hIntZero : (∫ x : ℝ, q x) = 0 := by
    rw [← integral_congr_ae hqAE,
      integral_finset_sum_real _ fun r _ ↦ integrable_finset_sum_real _ fun s _ ↦ hTermInt r s]
    have hEval : ∀ r : Fin (k * 2),
        (∫ x : ℝ, ∑ s : Fin (k * 2),
          v r * (((x ^ (α + ((finProdFinEquiv.symm r).1.val : ℤ) +
            ((finProdFinEquiv.symm s).1.val : ℤ))) • benchmarkMatrixWeight x)
            (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2) * v s) =
        v r * (φ M *ᵥ v) r := fun r ↦ by
      rw [integral_finset_sum_real _ fun s _ ↦ hTermInt r s]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, ← hMomEntry]
      have hφ_apply : φ M r s =
          M (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
            (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 := by
        simpa only [φ, Prod.mk.eta, Equiv.apply_symm_apply] using
          blockToFlatAlgEquiv_apply k 2 ℝ M (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
            (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2
      rw [hφ_apply]; simp only [M, deformedMomentMatrix_apply, Nat.cast_one, mul_one]; ring
    simp_rw [hEval, hv0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  obtain ⟨r₀, hr₀⟩ : ∃ r, v r ≠ 0 := by
    by_contra h
    exact hv_ne (_root_.funext fun r ↦ not_not.mp (forall_not_of_not_exists h r))
  let i₀ := (finProdFinEquiv.symm r₀).1
  let a₀ := (finProdFinEquiv.symm r₀).2
  let P₀ : ℝ[X] := ∑ i : Fin k, monomial i.val (v (finProdFinEquiv (i, a₀)))
  have hP₀_eval : ∀ x : ℝ, P₀.eval x = F x a₀ := fun x ↦ by
    simp only [P₀, F, finset_sum_eval_real, Polynomial.eval_monomial]
  have hP₀_coeff : P₀.coeff i₀.val = v r₀ := by
    rw [finset_sum_coeff_real, Finset.sum_eq_single i₀]
    · rw [Polynomial.coeff_monomial_same]
      have hpair : (i₀, a₀) = finProdFinEquiv.symm r₀ := Prod.mk.eta
      rw [hpair, Equiv.apply_symm_apply]
    · intro j _ hji; rw [Polynomial.coeff_monomial_of_ne _ (Fin.val_ne_of_ne hji).symm]
    · simp
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hr₀ (by rw [← hP₀_coeff, h0, coeff_zero])
  have hRootsFin : {x : ℝ | P₀.eval x = 0}.Finite := by
    refine Set.Finite.subset P₀.roots.toFinset.finite_toSet fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simpa [Polynomial.mem_roots hP₀_ne] using hx
  obtain ⟨x₀, hx₀Ioo, hx₀Nmem⟩ :=
    ((Set.Ioo_infinite (by norm_num : (1 : ℝ) < 4)).sdiff hRootsFin).nonempty
  simp only [Set.mem_ofPred_eq, hP₀_eval] at hx₀Nmem
  have hx₀Icc : x₀ ∈ Set.Icc (1 : ℝ) 4 := Set.Ioo_subset_Icc_self hx₀Ioo
  let g : ℝ → ℝ := fun x ↦ ((1 : ℝ) / 20) * x ^ α * ((F x 0) ^ 2 + (F x 1) ^ 2)
  have hgCont : ContinuousOn g (Set.Icc (1 : ℝ) 4) := by
    have hFcont : ∀ a : Fin 2, ContinuousOn (fun x ↦ F x a) (Set.Icc (1 : ℝ) 4) := fun a ↦
      continuousOn_finset_sum_real _ fun i _ ↦
        continuousOn_const.mul ((continuous_pow i.val).continuousOn)
    have hzCont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc (1 : ℝ) 4) :=
      continuousOn_id.zpow₀ α fun x hx ↦ Or.inl (fun h0 ↦ by change x = 0 at h0; linarith [hx.1])
    exact (continuousOn_const.mul hzCont).mul (((hFcont 0).pow 2).add ((hFcont 1).pow 2))
  have hgNonneg : ∀ x ∈ Set.Ioc (1 : ℝ) 4, 0 ≤ g x := fun x hx ↦ by
    dsimp only [g]
    have hxpos : 0 ≤ x ^ α := zpow_nonneg (by linarith [hx.1]) α
    have hsq : 0 ≤ (F x 0) ^ 2 + (F x 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    positivity
  have hgPosAt : 0 < g x₀ := by
    dsimp only [g]
    have hxpos : 0 < x₀ ^ α := zpow_pos (by linarith [hx₀Icc.1]) α
    have hsq : 0 < (F x₀ 0) ^ 2 + (F x₀ 1) ^ 2 := by
      by_cases ha : a₀ = 0
      · rw [ha] at hx₀Nmem
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₀Nmem) (sq_nonneg _)
      · have ha1 : a₀ = 1 := by omega
        rw [ha1] at hx₀Nmem
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx₀Nmem)
    positivity
  have hIntGPos : 0 < ∫ x in (1 : ℝ)..4, g x :=
    intervalIntegral.integral_pos (by norm_num) hgCont hgNonneg ⟨x₀, hx₀Icc, hgPosAt⟩
  have hgLeQ : ∀ x ∈ Set.Ioc (1 : ℝ) 4, g x ≤ q x := fun x hx ↦ by
    have hxIcc : x ∈ Set.Icc (1 : ℝ) 4 := Set.Ioc_subset_Icc_self hx
    have hxpos : 0 ≤ x ^ α := zpow_nonneg (by linarith [hxIcc.1]) α
    have hlow := benchmarkWeight_quad_lower hxIcc (F x)
    have hsum_eq : q x =
        x ^ α * ∑ a : Fin 2, ∑ b : Fin 2, F x a * benchmarkMatrixWeight x a b * F x b := by
      dsimp only [q]; simp only [Fin.sum_univ_two]
      change F x 0 * (x ^ α * benchmarkMatrixWeight x 0 0) * F x 0 +
          F x 0 * (x ^ α * benchmarkMatrixWeight x 0 1) * F x 1 +
          (F x 1 * (x ^ α * benchmarkMatrixWeight x 1 0) * F x 0 +
            F x 1 * (x ^ α * benchmarkMatrixWeight x 1 1) * F x 1) = _
      ring
    rw [hsum_eq]
    have hm := mul_le_mul_of_nonneg_left hlow hxpos
    dsimp only [g]; linarith
  have hSetLe : (∫ x in Set.Ioc (1 : ℝ) 4, g x) ≤ ∫ x in Set.Ioc (1 : ℝ) 4, q x :=
    setIntegral_mono_on (hgCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      hqInt.integrableOn measurableSet_Ioc hgLeQ
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hIntGPos
  have hSetLeAll : (∫ x in Set.Ioc (1 : ℝ) 4, q x) ≤ ∫ x : ℝ, q x := by
    have hqNonneg : ∀ x, 0 ≤ q x := fun x ↦ benchmarkWeight_quad_nonneg α x (F x)
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_mono (hqInt.integrableOn.integrable_indicator measurableSet_Ioc) hqInt
      fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioc (1 : ℝ) 4 <;> simp [hx, hqNonneg x]
  linarith

/-! ### Non-commutativity counterexamples on `benchmarkMatrixWeight` -/

private lemma quasiDetNormH_zero {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) :
    quasiDetNormH m θ α 0 = m α := by
  rw [quasiDetNormH_def, quasiDet_fin_last]
  simp [deformedMomentMatrix_apply]

/-- Counterexample to the printed transpose recurrence formula: at `θ = 1, α = 1, n = 0, j = 0`,
`benchmarkMatrixWeight` has invertible moment matrices of all orders, and the unique recurrence
coefficient `ℓ` satisfying `X * Q 0 = Q 1 + C ℓ * Q 0` satisfies
`ℓᵀ ≠ ⟨P 0, X * Q 0⟩_1^(1) * Ring.inverse (H 0)`. -/
theorem benchmark_recurrenceEll_transpose_ne :
    let m := matrixMoment benchmarkMatrixWeight
    let P := quasiDetPolyP m 1 1
    let Q := quasiDetPolyQ m 1 1
    let H := quasiDetNormH m 1 1
    let ℓ := recurrenceEll benchmarkMatrixWeight 1
      (quasiDetPolyP m 1) (quasiDetPolyQ m 1) (quasiDetNormH m 1) 1 0 0
    X * Q 0 = Q 1 + C ℓ * Q 0 ∧
      ℓᵀ ≠ adjacentThetaBilinearForm benchmarkMatrixWeight 1 1 (P 0) (X * Q 0) *
        Ring.inverse (H 0) := by
  dsimp only
  set m := matrixMoment benchmarkMatrixWeight
  have hW := hasIntegrableZMoments_benchmarkMatrixWeight
  have hUnit := isUnit_deformedMomentMatrix_benchmark_one
  have hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight benchmarkMatrixWeight α) 1
      (quasiDetPolyP m 1 α) (quasiDetPolyQ m 1 α) (quasiDetNormH m 1 α) :=
    fun α ↦ isThetaBiorthogonal_adjacent_quasiDet
      (hW.hasIntegrableMoments_adjacentWeight α) 1 (hUnit α)
  have hPmon : ∀ α n, (quasiDetPolyP m 1 α n).Monic :=
    fun α n ↦ monic_quasiDetPolyP m 1 α n (hUnit α n)
  have hQmon : ∀ α n, (quasiDetPolyQ m 1 α n).Monic :=
    fun α n ↦ monic_quasiDetPolyQ m 1 α n (hUnit α n)
  refine ⟨by
    simpa using recurrence_Q (hW.hasIntegrableMoments_adjacentWeight 1) 1
      (hPQ 1) (hPmon 1) (hQmon 1) 0, ?_⟩
  rw [transpose_recurrenceEll]
  have hP0 : ∀ α : ℤ, quasiDetPolyP m 1 α 0 = 1 := fun α ↦ by
    rw [quasiDetPolyP_eq_monomial_sub_sum m 1 α 0 (hUnit α 0)]; simp
  have hQ0 : ∀ α : ℤ, quasiDetPolyQ m 1 α 0 = 1 := fun α ↦ by
    rw [quasiDetPolyQ_eq_monomial_sub_sum m 1 α 0 (hUnit α 0)]; simp
  have hH0 : quasiDetNormH m 1 1 0 = m 1 := quasiDetNormH_zero m 1 1
  have hBilin : adjacentThetaBilinearForm benchmarkMatrixWeight 1 1
      (quasiDetPolyP m 1 1 0) (X * quasiDetPolyQ m 1 1 0) = m 2 := by
    rw [adjacentThetaBilinearForm_shift_right, hP0 1, hQ0 1,
      show (1 : ℤ) + (1 : ℕ) = 2 by norm_num, adjacentThetaBilinearForm_def]
    nth_rw 1 [← hP0 2]; rw [← hQ0 2]
    have hPair := (hPQ 2).2.2 0 0
    simp only [↓reduceIte] at hPair
    exact hPair.trans (quasiDetNormH_zero m 1 2)
  rw [hH0, hBilin]
  have hm1Unit : IsUnit (m 1) := hH0 ▸ (hPQ 1).2.1 0
  intro hEq
  have hComm : m 2 = m 1 * m 2 * Ring.inverse (m 1) := by
    simpa only [← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hm1Unit, one_mul] using
      congrArg (m 1 * ·) hEq
  have hComm' : m 2 * m 1 = m 1 * m 2 := by
    simpa only [Matrix.mul_assoc, Ring.inverse_mul_cancel _ hm1Unit, mul_one] using
      congrArg (· * m 1) hComm
  have hm1Val : m 1 = !![2, -((1 : ℝ) / 6); -((1 : ℝ) / 6), (17 : ℝ) / 6] := by
    have h1 := matrixMoment_benchmarkMatrixWeight_nat 1
    change m 1 = _ at h1; rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [benchmarkMatA1_def, benchmarkMatA2_def, benchmarkMatA3_def]; norm_num
  have hm2Val : m 2 = !![(14 : ℝ) / 3, -1; -1, (26 : ℝ) / 3] := by
    have h2 := matrixMoment_benchmarkMatrixWeight_nat 2
    change m 2 = _ at h2; rw [h2]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [benchmarkMatA1_def, benchmarkMatA2_def, benchmarkMatA3_def]; norm_num
  rw [hm1Val, hm2Val] at hComm'
  have h01 := congrFun (congrFun hComm' 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one] at h01
  norm_num at h01

private lemma ringInverse_fin2_real {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    IsUnit !![a, b; c, d] ∧
      Ring.inverse !![a, b; c, d] =
        !![d / (a * d - b * c), -b / (a * d - b * c);
           -c / (a * d - b * c), a / (a * d - b * c)] := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![d / (a * d - b * c), -b / (a * d - b * c); -c / (a * d - b * c), a / (a * d - b * c)]
  have h1 : !![a, b; c, d] * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · change a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) = 1
      rw [mul_div_assoc', mul_div_assoc', ← add_div, show a * d + b * -c = a * d - b * c by ring,
        div_self hdet]
    · change a * (-b / (a * d - b * c)) + b * (a / (a * d - b * c)) = 0
      rw [mul_div_assoc', mul_div_assoc', ← add_div, show a * -b + b * a = 0 by ring, zero_div]
    · change c * (d / (a * d - b * c)) + d * (-c / (a * d - b * c)) = 0
      rw [mul_div_assoc', mul_div_assoc', ← add_div, show c * d + d * -c = 0 by ring, zero_div]
    · change c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c)) = 1
      rw [mul_div_assoc', mul_div_assoc', ← add_div, show c * -b + d * a = a * d - b * c by ring,
        div_self hdet]
  have h2 : B * !![a, b; c, d] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · change (d / (a * d - b * c)) * a + (-b / (a * d - b * c)) * c = 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show d * a + -b * c = a * d - b * c by ring, div_self hdet]
    · change (d / (a * d - b * c)) * b + (-b / (a * d - b * c)) * d = 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show d * b + -b * d = 0 by ring, zero_div]
    · change (-c / (a * d - b * c)) * a + (a / (a * d - b * c)) * c = 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show -c * a + a * c = 0 by ring, zero_div]
    · change (-c / (a * d - b * c)) * b + (a / (a * d - b * c)) * d = 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show -c * b + a * d = a * d - b * c by ring, div_self hdet]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨!![a, b; c, d], B, h1, h2⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private lemma ringInverse_fin2_block {R : Type*} [Ring R] {A B C D : R}
    (hA : IsUnit A) (hS : IsUnit (D - C * Ring.inverse A * B)) :
    Ring.inverse (Matrix.of ![![A, B], ![C, D]]) =
      Matrix.of ![![Ring.inverse A +
          Ring.inverse A * B * Ring.inverse (D - C * Ring.inverse A * B) * C * Ring.inverse A,
        -(Ring.inverse A * B * Ring.inverse (D - C * Ring.inverse A * B))],
        ![-(Ring.inverse (D - C * Ring.inverse A * B) * C * Ring.inverse A),
          Ring.inverse (D - C * Ring.inverse A * B)]] := by
  set S := D - C * Ring.inverse A * B
  set Ainv := Ring.inverse A
  set Sinv := Ring.inverse S
  let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![A, B], ![C, D]]
  let N : Matrix (Fin 2) (Fin 2) R := Matrix.of
    ![![Ainv + Ainv * B * Sinv * C * Ainv, -(Ainv * B * Sinv)], ![-(Sinv * C * Ainv), Sinv]]
  have hA1 : A * Ainv = 1 := Ring.mul_inverse_cancel A hA
  have hA2 : Ainv * A = 1 := Ring.inverse_mul_cancel A hA
  have hS1 : S * Sinv = 1 := Ring.mul_inverse_cancel S hS
  have hS2 : Sinv * S = 1 := Ring.inverse_mul_cancel S hS
  have hDC : C * Ainv * B + S = D := by dsimp only [S]; abel
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · change A * (Ainv + Ainv * B * Sinv * C * Ainv) + B * -(Sinv * C * Ainv) = 1
      have h : A * (Ainv + Ainv * B * Sinv * C * Ainv) + B * -(Sinv * C * Ainv) =
          (A * Ainv) + ((A * Ainv) * B * Sinv * C * Ainv - B * Sinv * C * Ainv) := by
        simp only [mul_add, mul_neg, mul_assoc]; abel
      rw [h, hA1, one_mul, sub_self, add_zero]
    · change A * -(Ainv * B * Sinv) + B * Sinv = 0
      have h : A * -(Ainv * B * Sinv) + B * Sinv = -((A * Ainv) * B * Sinv) + B * Sinv := by
        simp only [mul_neg, mul_assoc]
      rw [h, hA1, one_mul, neg_add_cancel]
    · change C * (Ainv + Ainv * B * Sinv * C * Ainv) + D * -(Sinv * C * Ainv) = 0
      rw [← hDC]
      have h : C * (Ainv + Ainv * B * Sinv * C * Ainv) + (C * Ainv * B + S) * -(Sinv * C * Ainv) =
          C * Ainv - (S * Sinv) * C * Ainv +
            (C * Ainv * B * Sinv * C * Ainv - C * Ainv * B * Sinv * C * Ainv) := by
        simp only [mul_add, add_mul, mul_neg, mul_assoc]; abel
      rw [h, hS1, one_mul, sub_self, sub_self, add_zero]
    · change C * -(Ainv * B * Sinv) + D * Sinv = 1
      rw [← hDC]
      have h : C * -(Ainv * B * Sinv) + (C * Ainv * B + S) * Sinv =
          (-(C * Ainv * B * Sinv) + C * Ainv * B * Sinv) + S * Sinv := by
        simp only [add_mul, mul_neg, mul_assoc]; abel
      rw [h, neg_add_cancel, zero_add, hS1]
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · change (Ainv + Ainv * B * Sinv * C * Ainv) * A + -(Ainv * B * Sinv) * C = 1
      have h : (Ainv + Ainv * B * Sinv * C * Ainv) * A + -(Ainv * B * Sinv) * C =
          Ainv * A + (Ainv * B * Sinv * C * (Ainv * A) - Ainv * B * Sinv * C) := by
        simp only [add_mul, neg_mul, mul_assoc]; abel
      rw [h, hA2, mul_one, sub_self, add_zero]
    · change (Ainv + Ainv * B * Sinv * C * Ainv) * B + -(Ainv * B * Sinv) * D = 0
      rw [← hDC]
      have h : (Ainv + Ainv * B * Sinv * C * Ainv) * B + -(Ainv * B * Sinv) * (C * Ainv * B + S) =
          Ainv * B - Ainv * B * (Sinv * S) +
            (Ainv * B * Sinv * C * Ainv * B - Ainv * B * Sinv * C * Ainv * B) := by
        simp only [add_mul, mul_add, neg_mul, mul_assoc]; abel
      rw [h, hS2, mul_one, sub_self, sub_self, add_zero]
    · change -(Sinv * C * Ainv) * A + Sinv * C = 0
      have h : -(Sinv * C * Ainv) * A + Sinv * C = -(Sinv * C * (Ainv * A)) + Sinv * C := by
        simp only [neg_mul, mul_assoc]
      rw [h, hA2, mul_one, neg_add_cancel]
    · change -(Sinv * C * Ainv) * B + Sinv * D = 1
      rw [← hDC]
      have h : -(Sinv * C * Ainv) * B + Sinv * (C * Ainv * B + S) =
          (-(Sinv * C * Ainv * B) + Sinv * C * Ainv * B) + Sinv * S := by
        simp only [mul_add, neg_mul, mul_assoc]; abel
      rw [h, neg_add_cancel, zero_add, hS2]
  exact Ring.inverse_unit ⟨M, N, hMN, hNM⟩

private lemma quasiDetNormH_one_eq {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) :
    quasiDetNormH m θ α 1 =
      m (α + 1 + (θ : ℤ)) - m (α + 1) * Ring.inverse (m α) * m (α + (θ : ℤ)) := by
  rw [quasiDetNormH_def, quasiDet_fin_last]
  have hSub : (deformedMomentMatrix m θ α 2).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun _ _ : Fin 1 ↦ m α) := by
    ext i j; fin_cases i; fin_cases j; simp [deformedMomentMatrix_apply]
  have hInv : Ring.inverse (Matrix.of (fun _ _ : Fin 1 ↦ m α)) =
      Matrix.of (fun _ _ : Fin 1 ↦ Ring.inverse (m α)) := by
    by_cases hu : IsUnit (m α)
    · rcases hu with ⟨u, huEq⟩
      let u1 : (Matrix (Fin 1) (Fin 1) (Matrix (Fin p) (Fin p) 𝕜))ˣ :=
        ⟨Matrix.of (fun _ _ ↦ u.val), Matrix.of (fun _ _ ↦ u.inv),
          by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
          by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩
      rw [← huEq]
      change Ring.inverse u1.val = Matrix.of (fun _ _ ↦ Ring.inverse u.val)
      rw [Ring.inverse_unit u1, Ring.inverse_unit u]; rfl
    · have hu1 : ¬ IsUnit (Matrix.of (fun _ _ : Fin 1 ↦ m α)) := by
        rintro ⟨u, hu'⟩
        have hv : u.val 0 0 = m α := by rw [hu']; rfl
        refine hu ⟨⟨m α, u.inv 0 0, ?_, ?_⟩, rfl⟩
        · simpa [Matrix.mul_apply, hv] using congrArg (fun M ↦ M 0 0) u.val_inv
        · simpa [Matrix.mul_apply, hv] using congrArg (fun M ↦ M 0 0) u.inv_val
      rw [Ring.inverse_non_unit _ hu1, Ring.inverse_non_unit _ hu]
      ext i j; fin_cases i; fin_cases j; rfl
  rw [hSub, hInv]
  simp [Matrix.mul_apply, deformedMomentMatrix_apply]

private lemma quasiDetNormH_two_eq {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (hm0 : IsUnit (m α)) (hH1 : IsUnit (quasiDetNormH m θ α 1)) :
    let Ainv := Ring.inverse (m α)
    let Sinv := Ring.inverse (quasiDetNormH m θ α 1)
    let B := m (α + (θ : ℤ))
    let C := m (α + 1)
    let r0 := m (α + 2)
    let r1 := m (α + 2 + (θ : ℤ))
    let c0 := m (α + 2 * (θ : ℤ))
    let c1 := m (α + 1 + 2 * (θ : ℤ))
    quasiDetNormH m θ α 2 =
      m (α + 2 + 2 * (θ : ℤ)) -
        (r0 * ((Ainv + Ainv * B * Sinv * C * Ainv) * c0 - Ainv * B * Sinv * c1) +
         r1 * (-(Sinv * C * Ainv) * c0 + Sinv * c1)) := by
  dsimp only
  rw [quasiDetNormH_def, quasiDet_fin_last]
  have hSub : (deformedMomentMatrix m θ α 3).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of ![![m α, m (α + (θ : ℤ))], ![m (α + 1), m (α + 1 + (θ : ℤ))]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [deformedMomentMatrix_apply]
  have hS : IsUnit (m (α + 1 + (θ : ℤ)) - m (α + 1) * Ring.inverse (m α) * m (α + (θ : ℤ))) := by
    rwa [← quasiDetNormH_one_eq]
  rw [hSub, ringInverse_fin2_block hm0 hS, ← quasiDetNormH_one_eq]
  have hDiag : deformedMomentMatrix m θ α 3 (Fin.last 2) (Fin.last 2) =
      m (α + 2 + 2 * (θ : ℤ)) := by simp [deformedMomentMatrix_apply]
  rw [hDiag]
  congr 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
    deformedMomentMatrix_apply, Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show α + 0 + 2 * (θ : ℤ) = α + 2 * (θ : ℤ) by ring,
    show α + 2 + 0 * (θ : ℤ) = α + 2 by ring,
    show α + 2 + 1 * (θ : ℤ) = α + 2 + (θ : ℤ) by ring]
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, Matrix.mul_assoc]
  abel

private lemma benchmark_moment_eval {k : ℕ} {z : ℤ} {a b c d : ℝ} (hkz : (k : ℤ) = z)
    (h00 : (1 / (3 * ((k : ℝ) + 1))) *
      (((2 : ℝ) ^ (k + 1) - 1) * 2 + ((3 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) * (1 / 2) +
       ((4 : ℝ) ^ (k + 1) - (3 : ℝ) ^ (k + 1)) * (1 / 2)) = a)
    (h01 : (1 / (3 * ((k : ℝ) + 1))) *
      (((2 : ℝ) ^ (k + 1) - 1) * 0 + ((3 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) * (1 / 2) +
       ((4 : ℝ) ^ (k + 1) - (3 : ℝ) ^ (k + 1)) * -(1 / 2)) = b)
    (h10 : (1 / (3 * ((k : ℝ) + 1))) *
      (((2 : ℝ) ^ (k + 1) - 1) * 0 + ((3 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) * (1 / 2) +
       ((4 : ℝ) ^ (k + 1) - (3 : ℝ) ^ (k + 1)) * -(1 / 2)) = c)
    (h11 : (1 / (3 * ((k : ℝ) + 1))) *
      (((2 : ℝ) ^ (k + 1) - 1) * (1 / 2) + ((3 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) * 1 +
       ((4 : ℝ) ^ (k + 1) - (3 : ℝ) ^ (k + 1)) * (3 / 2)) = d) :
    matrixMoment benchmarkMatrixWeight z = !![a, b; c, d] := by
  rw [← hkz, matrixMoment_benchmarkMatrixWeight_nat k, benchmarkMatA1_def, benchmarkMatA2_def,
    benchmarkMatA3_def]
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma benchmark_m_vals :
    let m := matrixMoment benchmarkMatrixWeight
    m 0 = !![1, 0; 0, 1] ∧
    m 1 = !![2, -((1 : ℝ) / 6); -((1 : ℝ) / 6), (17 : ℝ) / 6] ∧
    m 2 = !![(14 : ℝ) / 3, -1; -1, (26 : ℝ) / 3] ∧
    m 3 = !![(25 : ℝ) / 2, -((55 : ℝ) / 12); -((55 : ℝ) / 12), (335 : ℝ) / 12] ∧
    m 4 = !![(186 : ℝ) / 5, -19; -19, (466 : ℝ) / 5] ∧
    m 5 = !![119, -((1351 : ℝ) / 18); -((1351 : ℝ) / 18), (5747 : ℝ) / 18] ∧
    m 6 = !![(2794 : ℝ) / 7, -289; -289, (7806 : ℝ) / 7] ∧
    m 7 = !![(5525 : ℝ) / 4, -((26335 : ℝ) / 24); -((26335 : ℝ) / 24), (94895 : ℝ) / 24] ∧
    m 8 = !![(43946 : ℝ) / 9, -4135; -4135, (127706 : ℝ) / 9] ∧
    m 9 = !![(87637 : ℝ) / 5, -((465751 : ℝ) / 30);
             -((465751 : ℝ) / 30), (1542827 : ℝ) / 30] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact benchmark_moment_eval (k := 0) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 1) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 2) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 3) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 4) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 5) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 6) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 7) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact benchmark_moment_eval (k := 9) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma benchmark_H1_vals :
    let H := quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2
    (IsUnit (H 0 0) ∧ H 0 0 = !![1, 0; 0, 1]) ∧
    (IsUnit (H 1 0) ∧ H 1 0 = !![2, -((1 : ℝ) / 6); -((1 : ℝ) / 6), (17 : ℝ) / 6]) ∧
    (IsUnit (H 2 0) ∧ H 2 0 = !![(14 : ℝ) / 3, -1; -1, (26 : ℝ) / 3]) ∧
    (IsUnit (H 3 0) ∧
      H 3 0 = !![(25 : ℝ) / 2, -((55 : ℝ) / 12); -((55 : ℝ) / 12), (335 : ℝ) / 12]) ∧
    (IsUnit (H 0 1) ∧ H 0 1 = !![3, -((41 : ℝ) / 36); -((35 : ℝ) / 36), (115 : ℝ) / 36]) ∧
    (IsUnit (H 1 1) ∧
      H 1 1 = !![(22124 : ℝ) / 3045, -((949 : ℝ) / 406);
                 -((799 : ℝ) / 406), (21569 : ℝ) / 3045]) ∧
    (IsUnit (H 2 1) ∧
      H 2 1 = !![(11979 : ℝ) / 710, -((52109 : ℝ) / 12780);
                 -((8629 : ℝ) / 2556), (42425 : ℝ) / 2556]) ∧
    (IsUnit (H 3 1) ∧
      H 3 1 = !![(12753366 : ℝ) / 330575, -((170833 : ℝ) / 28335);
                 -((685829 : ℝ) / 141675), (41756374 : ℝ) / 991725]) := by
  dsimp only
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, _, _, _⟩ := benchmark_m_vals
  have hi0 := ringInverse_fin2_real (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)
  have hi1 := ringInverse_fin2_real (a := 2) (b := -((1 : ℝ) / 6))
    (c := -((1 : ℝ) / 6)) (d := (17 : ℝ) / 6) (by norm_num)
  have hi2 := ringInverse_fin2_real (a := (14 : ℝ) / 3) (b := -1)
    (c := -1) (d := (26 : ℝ) / 3) (by norm_num)
  have hi3 := ringInverse_fin2_real (a := (25 : ℝ) / 2) (b := -((55 : ℝ) / 12))
    (c := -((55 : ℝ) / 12)) (d := (335 : ℝ) / 12) (by norm_num)
  have hh01 : quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 0 1 =
      !![3, -((41 : ℝ) / 36); -((35 : ℝ) / 36), (115 : ℝ) / 36] := by
    rw [quasiDetNormH_one_eq, show (0 : ℤ) + 1 + (2 : ℕ) = 3 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) + (2 : ℕ) = 2 by norm_num,
      hm0, hm1, hm2, hm3, hi0.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; rw [Fin.sum_univ_two]; norm_num
  have hh11 : quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 1 1 =
      !![(22124 : ℝ) / 3045, -((949 : ℝ) / 406);
         -((799 : ℝ) / 406), (21569 : ℝ) / 3045] := by
    rw [quasiDetNormH_one_eq, show (1 : ℤ) + 1 + (2 : ℕ) = 4 by norm_num,
      show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + (2 : ℕ) = 3 by norm_num,
      hm1, hm2, hm3, hm4, hi1.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; rw [Fin.sum_univ_two]; norm_num
  have hh21 : quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 2 1 =
      !![(11979 : ℝ) / 710, -((52109 : ℝ) / 12780);
         -((8629 : ℝ) / 2556), (42425 : ℝ) / 2556] := by
    rw [quasiDetNormH_one_eq, show (2 : ℤ) + 1 + (2 : ℕ) = 5 by norm_num,
      show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) + (2 : ℕ) = 4 by norm_num,
      hm2, hm3, hm4, hm5, hi2.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; rw [Fin.sum_univ_two]; norm_num
  have hh31 : quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 3 1 =
      !![(12753366 : ℝ) / 330575, -((170833 : ℝ) / 28335);
         -((685829 : ℝ) / 141675), (41756374 : ℝ) / 991725] := by
    rw [quasiDetNormH_one_eq, show (3 : ℤ) + 1 + (2 : ℕ) = 6 by norm_num,
      show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) + (2 : ℕ) = 5 by norm_num,
      hm3, hm4, hm5, hm6, hi3.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; rw [Fin.sum_univ_two]; norm_num
  refine ⟨⟨by rw [quasiDetNormH_zero, hm0]; exact hi0.1, (quasiDetNormH_zero _ 2 0).trans hm0⟩,
    ⟨by rw [quasiDetNormH_zero, hm1]; exact hi1.1, (quasiDetNormH_zero _ 2 1).trans hm1⟩,
    ⟨by rw [quasiDetNormH_zero, hm2]; exact hi2.1, (quasiDetNormH_zero _ 2 2).trans hm2⟩,
    ⟨by rw [quasiDetNormH_zero, hm3]; exact hi3.1, (quasiDetNormH_zero _ 2 3).trans hm3⟩,
    ⟨hh01 ▸ (ringInverse_fin2_real (by norm_num)).1, hh01⟩,
    ⟨hh11 ▸ (ringInverse_fin2_real (by norm_num)).1, hh11⟩,
    ⟨hh21 ▸ (ringInverse_fin2_real (by norm_num)).1, hh21⟩,
    ⟨hh31 ▸ (ringInverse_fin2_real (by norm_num)).1, hh31⟩⟩

private lemma eval_fin2_schur {a0 b0 c0 d0 a1 b1 c1 d1 : ℝ}
    (B C r0 r1 k0 k1 : Matrix (Fin 2) (Fin 2) ℝ) :
    let Ainv := !![d0 / (a0 * d0 - b0 * c0), -b0 / (a0 * d0 - b0 * c0);
                   -c0 / (a0 * d0 - b0 * c0), a0 / (a0 * d0 - b0 * c0)]
    let Sinv := !![d1 / (a1 * d1 - b1 * c1), -b1 / (a1 * d1 - b1 * c1);
                   -c1 / (a1 * d1 - b1 * c1), a1 / (a1 * d1 - b1 * c1)]
    r0 * ((Ainv + Ainv * B * Sinv * C * Ainv) * k0 - Ainv * B * Sinv * k1) +
      r1 * (-(Sinv * C * Ainv) * k0 + Sinv * k1) =
    let q0 := -(Sinv * (C * (Ainv * k0))) + Sinv * k1
    r0 * (Ainv * k0 - Ainv * (B * q0)) + r1 * q0 := by
  dsimp only
  simp only [sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_neg, neg_add_rev, neg_neg,
    Matrix.mul_assoc]; abel

private lemma benchmark_H2_units :
    let H := quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2
    (IsUnit (H 0 2) ∧
      H 0 2 = !![(125397197 : ℝ) / 17301375, -((503759 : ℝ) / 823875);
                 -((361619 : ℝ) / 823875), (163906073 : ℝ) / 17301375]) ∧
    IsUnit (H 1 2) ∧ IsUnit (H 2 2) ∧ IsUnit (H 3 2) := by
  dsimp only
  let m := matrixMoment benchmarkMatrixWeight
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ := benchmark_m_vals
  obtain ⟨⟨hu00, _⟩, ⟨hu10, _⟩, ⟨hu20, _⟩, ⟨hu30, _⟩,
    ⟨hu01, hh01⟩, ⟨hu11, hh11⟩, ⟨hu21, hh21⟩, ⟨hu31, hh31⟩⟩ := benchmark_H1_vals
  have hm0u : IsUnit (m 0) := by rwa [quasiDetNormH_zero m 2 0] at hu00
  have hm1u : IsUnit (m 1) := by rwa [quasiDetNormH_zero m 2 1] at hu10
  have hm2u : IsUnit (m 2) := by rwa [quasiDetNormH_zero m 2 2] at hu20
  have hm3u : IsUnit (m 3) := by rwa [quasiDetNormH_zero m 2 3] at hu30
  have hi00 := (ringInverse_fin2_real (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)).2
  have hi10 := (ringInverse_fin2_real (a := 2) (b := -((1 : ℝ) / 6))
    (c := -((1 : ℝ) / 6)) (d := (17 : ℝ) / 6) (by norm_num)).2
  have hi20 := (ringInverse_fin2_real (a := (14 : ℝ) / 3) (b := -1)
    (c := -1) (d := (26 : ℝ) / 3) (by norm_num)).2
  have hi30 := (ringInverse_fin2_real (a := (25 : ℝ) / 2) (b := -((55 : ℝ) / 12))
    (c := -((55 : ℝ) / 12)) (d := (335 : ℝ) / 12) (by norm_num)).2
  have hi01 := (ringInverse_fin2_real (a := 3) (b := -((41 : ℝ) / 36))
    (c := -((35 : ℝ) / 36)) (d := (115 : ℝ) / 36) (by norm_num)).2
  have hi11 := (ringInverse_fin2_real (a := (22124 : ℝ) / 3045) (b := -((949 : ℝ) / 406))
    (c := -((799 : ℝ) / 406)) (d := (21569 : ℝ) / 3045) (by norm_num)).2
  have hi21 := (ringInverse_fin2_real (a := (11979 : ℝ) / 710) (b := -((52109 : ℝ) / 12780))
    (c := -((8629 : ℝ) / 2556)) (d := (42425 : ℝ) / 2556) (by norm_num)).2
  have hi31 := (ringInverse_fin2_real (a := (12753366 : ℝ) / 330575) (b := -((170833 : ℝ) / 28335))
    (c := -((685829 : ℝ) / 141675)) (d := (41756374 : ℝ) / 991725) (by norm_num)).2
  have hh02 : quasiDetNormH m 2 0 2 =
      !![(125397197 : ℝ) / 17301375, -((503759 : ℝ) / 823875);
         -((361619 : ℝ) / 823875), (163906073 : ℝ) / 17301375] := by
    rw [quasiDetNormH_two_eq m 2 0 hm0u hu01]; simp only [Nat.cast_ofNat, zero_add]; norm_num only
    dsimp only [m]; rw [hm0, hm1, hm2, hm4, hm5, hm6, hh01, hi00, hi01, eval_fin2_schur]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; norm_num
  have hh12 : quasiDetNormH m 2 1 2 =
      !![(37567488635 : ℝ) / 2157720516, -((31847777105 : ℝ) / 12946323096);
         -((24899994185 : ℝ) / 12946323096), (42001904335 : ℝ) / 1849474728] := by
    rw [quasiDetNormH_two_eq m 2 1 hm1u hu11]; simp only [Nat.cast_ofNat]; norm_num only
    dsimp only [m]; rw [hm1, hm2, hm3, hm5, hm6, hm7, hh11, hi10, hi11, eval_fin2_schur]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; norm_num
  have hh22 : quasiDetNormH m 2 2 2 =
      !![(11748736864454 : ℝ) / 270131593095, -((285985936984 : ℝ) / 30014621455);
         -((232807075024 : ℝ) / 30014621455), (14542640079158 : ℝ) / 270131593095] := by
    rw [quasiDetNormH_two_eq m 2 2 hm2u hu21]; simp only [Nat.cast_ofNat]; norm_num only
    dsimp only [m]; rw [hm2, hm3, hm4, hm6, hm7, hm8, hh21, hi20, hi21, eval_fin2_schur]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; norm_num
  have hh32 : quasiDetNormH m 2 3 2 =
      !![(298550990996684033 : ℝ) / 2690963589292920,
         -((56036365920808351 : ℝ) / 1793975726195280);
         -((46344168426878351 : ℝ) / 1793975726195280),
         (687135836302777081 : ℝ) / 5381927178585840] := by
    rw [quasiDetNormH_two_eq m 2 3 hm3u hu31]; simp only [Nat.cast_ofNat]; norm_num only
    dsimp only [m]; rw [hm3, hm4, hm5, hm7, hm8, hm9, hh31, hi30, hi31, eval_fin2_schur]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; norm_num
  exact ⟨⟨hh02 ▸ (ringInverse_fin2_real (by norm_num)).1, hh02⟩,
    hh12 ▸ (ringInverse_fin2_real (by norm_num)).1,
    hh22 ▸ (ringInverse_fin2_real (by norm_num)).1,
    hh32 ▸ (ringInverse_fin2_real (by norm_num)).1⟩

/-- At `θ = 2`, the deformed moment matrices
`deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 2 α k` are invertible over
`Matrix (Fin 2) (Fin 2) ℝ` for all shifts `0 ≤ α ≤ 3` and sizes `k ≤ 3`. -/
theorem isUnit_deformedMomentMatrix_benchmark_two_le_three {α : ℤ}
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3) {k : ℕ} (hk : k ≤ 3) :
    IsUnit (deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 2 α k) := by
  let m := matrixMoment benchmarkMatrixWeight
  obtain ⟨⟨hu00, _⟩, ⟨hu10, _⟩, ⟨hu20, _⟩, ⟨hu30, _⟩,
    ⟨hu01, _⟩, ⟨hu11, _⟩, ⟨hu21, _⟩, ⟨hu31, _⟩⟩ := benchmark_H1_vals
  obtain ⟨⟨hu02, _⟩, hu12, hu22, hu32⟩ := benchmark_H2_units
  have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by omega
  have hStep : ∀ {n : ℕ}, IsUnit (deformedMomentMatrix m 2 α n) →
      IsUnit (quasiDetNormH m 2 α n) → IsUnit (deformedMomentMatrix m 2 α (n + 1)) :=
    fun {n} hn hHn ↦ (isUnit_and_ringInverse_apply_eq_quasiDet (deformedMomentMatrix m 2 α (n + 1))
      (i := Fin.last n) (j := Fin.last n)
      (by
        rw [isUnit_deletedSubmatrix_fin_last_iff]
        convert hn using 1; ext i j; simp [deformedMomentMatrix_apply])
      (by rwa [← quasiDetNormH_def])).1
  have hk0 : IsUnit (deformedMomentMatrix m 2 α 0) := by
    rw [show deformedMomentMatrix m 2 α 0 = 1 by ext i j; exact Fin.elim0 i]; exact isUnit_one
  have hk1 := hStep hk0 (by rcases hα with rfl | rfl | rfl | rfl <;> assumption)
  have hk2 := hStep hk1 (by rcases hα with rfl | rfl | rfl | rfl <;> assumption)
  have hk3 := hStep hk2 (by rcases hα with rfl | rfl | rfl | rfl <;> assumption)
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> assumption

/-- At `p = 2, θ = 2, α = 0`, the quasi-determinant normalization
`quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 0 2` satisfies the repaired non-commutative
bilinear `τ`-identity with outer factors `H 1 1` on the left and `H 2 1` on the right. -/
theorem quasiDetNormH_benchmark_two_zero_two_eq_tau :
    let H := quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2
    H 0 2 = H 3 1 + H 1 1 * (Ring.inverse (H 3 0) - Ring.inverse (H 0 1)) * H 2 1 := by
  dsimp only
  obtain ⟨_, _, _, ⟨_, hh30⟩, ⟨_, hh01⟩, ⟨_, hh11⟩, ⟨_, hh21⟩, ⟨_, hh31⟩⟩ := benchmark_H1_vals
  obtain ⟨⟨_, hh02⟩, _, _, _⟩ := benchmark_H2_units
  have hi30 := (ringInverse_fin2_real (a := (25 : ℝ) / 2) (b := -((55 : ℝ) / 12))
    (c := -((55 : ℝ) / 12)) (d := (335 : ℝ) / 12) (by norm_num)).2
  have hi01 := (ringInverse_fin2_real (a := 3) (b := -((41 : ℝ) / 36))
    (c := -((35 : ℝ) / 36)) (d := (115 : ℝ) / 36) (by norm_num)).2
  rw [hh02, hh31, hh11, hh30, hh01, hh21, hi30, hi01]
  ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; norm_num

/-- Counterexample to the printed outer factor order in the non-commutative `τ`-equation: at
`p = 2, θ = 2, α = 0` on `benchmarkMatrixWeight`, all required deformed moment matrices of order
`k ≤ 3` are invertible, and `quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2 0 2` is strictly
unequal to `H 3 1 + H 2 1 * (Ring.inverse (H 3 0) - Ring.inverse (H 0 1)) * H 1 1`. -/
theorem benchmark_tau_bilinear_ne_paper_order :
    let H := quasiDetNormH (matrixMoment benchmarkMatrixWeight) 2
    (∀ α : ℤ, 0 ≤ α → α ≤ 3 → ∀ k : ℕ, k ≤ 3 →
      IsUnit (deformedMomentMatrix (matrixMoment benchmarkMatrixWeight) 2 α k)) ∧
    H 0 2 ≠ H 3 1 + H 2 1 * (Ring.inverse (H 3 0) - Ring.inverse (H 0 1)) * H 1 1 := by
  dsimp only
  refine ⟨fun _ hα0 hα3 _ hk ↦ isUnit_deformedMomentMatrix_benchmark_two_le_three hα0 hα3 hk, ?_⟩
  obtain ⟨_, _, _, ⟨_, hh30⟩, ⟨_, hh01⟩, ⟨_, hh11⟩, ⟨_, hh21⟩, ⟨_, hh31⟩⟩ := benchmark_H1_vals
  obtain ⟨⟨_, hh02⟩, _, _, _⟩ := benchmark_H2_units
  have hi30 := (ringInverse_fin2_real (a := (25 : ℝ) / 2) (b := -((55 : ℝ) / 12))
    (c := -((55 : ℝ) / 12)) (d := (335 : ℝ) / 12) (by norm_num)).2
  have hi01 := (ringInverse_fin2_real (a := 3) (b := -((41 : ℝ) / 36))
    (c := -((35 : ℝ) / 36)) (d := (115 : ℝ) / 36) (by norm_num)).2
  rw [hh02, hh31, hh21, hh30, hh01, hh11, hi30, hi01]
  intro hEq
  have h01 := congrFun (congrFun hEq 0) 1
  dsimp [Matrix.mul_apply] at h01
  simp only [Fin.sum_univ_two] at h01
  norm_num at h01

end BenchmarkWeight

end Papers.arxiv_2404_13492
