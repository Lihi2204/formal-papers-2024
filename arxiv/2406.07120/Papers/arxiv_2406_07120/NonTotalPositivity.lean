module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Quasi-Riordan Arrays", arXiv:2406.07120 (v1), https://arxiv.org/abs/2406.07120.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2406_07120.SpecialCases

/-!
# Total Positivity of Quasi-Riordan Arrays: Section 4.1 Non-TP Families and Ellipse Criterion

This module formalizes Subsection 4.1 and Figure 1 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), proving the `2 × 2` minor
obstruction for `[(1 - α t)⁻¹, f(t)]`, the explicit rational Pólya-frequency counterexamples,
the universal existence of a non-totally-nonnegative parameter `α > 0` for every order-`1`
Pólya frequency series `f`, and the two-pole minor and rotated-ellipse analysis for
`[((1 - α t)(1 - β t))⁻¹, f(t)]`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_07120.invOneSubSmulX_minor_det`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt'`.
- `Papers.arxiv_2406_07120.example42F`, `Papers.arxiv_2406_07120.coeff_example42F`,
  `Papers.arxiv_2406_07120.isPolyaFreq_example42F`,
  `Papers.arxiv_2406_07120.example42_minor_34_01`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_example42`.
- `Papers.arxiv_2406_07120.invOneSubSmulXQuasiArray`,
  `Papers.arxiv_2406_07120.exists_pos_not_isTotallyNonneg_invOneSubSmulX`,
  `Papers.arxiv_2406_07120.exists_pos_not_isTotallyNonneg_invOneSubSmulX_quasiArray`.
- `Papers.arxiv_2406_07120.example44F`, `Papers.arxiv_2406_07120.coeff_one_example44F`,
  `Papers.arxiv_2406_07120.coeff_add_two_example44F`,
  `Papers.arxiv_2406_07120.isPolyaFreq_example44F`,
  `Papers.arxiv_2406_07120.coeff_two_div_coeff_one_example44F`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_example44`.
- `Papers.arxiv_2406_07120.twoPoleG`, `Papers.arxiv_2406_07120.isPolyaFreq_twoPoleG`,
  `Papers.arxiv_2406_07120.coeff_twoPoleG`, `Papers.arxiv_2406_07120.twoPole_minor_12_01`,
  `Papers.arxiv_2406_07120.twoPole_minor_12_01_neg_iff_div_lt`,
  `Papers.arxiv_2406_07120.twoPole_minor_12_01_neg_iff_quadratic_pos`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_twoPole_of_quadratic_pos`,
  `Papers.arxiv_2406_07120.twoPole_explicit_witness`,
  `Papers.arxiv_2406_07120.twoPole_rotated_ellipse_eq`,
  `Papers.arxiv_2406_07120.twoPole_quadratic_pos_iff_exterior_ellipse`,
  `Papers.arxiv_2406_07120.twoPole_quadratic_pos_iff_exterior_ellipse_two`,
  `Papers.arxiv_2406_07120.exists_inside_ellipse_not_isTotallyNonneg`.

## Source correspondence

- Proposition 4.1 (`TP_of_quasi-Riordan_arrays.tex`, L510–521): `invOneSubSmulX_minor_det`,
  `not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt`,
  `not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt'`.
- Example 4.2 (`TP_of_quasi-Riordan_arrays.tex`, L523–553): `example42F`,
  `coeff_example42F`, `isPolyaFreq_example42F`, `example42_minor_34_01`,
  `not_isTotallyNonneg_example42`.
- Corollary 4.3 (`TP_of_quasi-Riordan_arrays.tex`, L557–567):
  `invOneSubSmulXQuasiArray`, `exists_pos_not_isTotallyNonneg_invOneSubSmulX`,
  `exists_pos_not_isTotallyNonneg_invOneSubSmulX_quasiArray`.
- Example 4.4 (`TP_of_quasi-Riordan_arrays.tex`, L569–584): `example44F`,
  `coeff_one_example44F`, `coeff_add_two_example44F`, `isPolyaFreq_example44F`,
  `coeff_two_div_coeff_one_example44F`, `not_isTotallyNonneg_example44`.
- Example 4.5 and Figure 1 (`TP_of_quasi-Riordan_arrays.tex`,
  L589–624): `twoPoleG`, `isPolyaFreq_twoPoleG`, `coeff_twoPoleG`, `coeff_one_twoPoleG`,
  `coeff_two_twoPoleG`, `twoPole_minor_12_01`, `twoPole_minor_12_01_neg_iff_div_lt`,
  `twoPole_minor_12_01_neg_iff_quadratic_pos`, `not_isTotallyNonneg_twoPole_of_quadratic_pos`,
  `twoPole_explicit_witness`, `twoPole_rotated_ellipse_eq`,
  `twoPole_quadratic_pos_iff_exterior_ellipse`,
  `twoPole_quadratic_pos_iff_exterior_ellipse_two`,
  `exists_inside_ellipse_not_isTotallyNonneg`.

## Formalization notes

In the proof display Eq. (24) (L565) the index shift `+ 1` from Proposition 4.1 is omitted, and
the intermediate root display in Example 4.4 (L576) inverts `f_{k₁ - n} / f_{k₂ - n}` before
evaluating the correct threshold `α > f₂ / f₁ = 3` at L581; in Example 4.5 (L599–615), `f₀` and
`f₁` denote the shifted column-`1` entries `[X¹] f` and `[X²] f`.
-/

public section

namespace Papers.arxiv_2406_07120

open PaperLib Combinatorics
open scoped PowerSeries Polynomial Matrix BigOperators

private lemma strictMono_pair {a b : ℕ} (hab : a < b) :
    StrictMono (![a, b] : Fin 2 → ℕ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### 1. Single-Pole Minor Identity and Non-TP Criterion -/

/-- Exact `2 × 2` minor of `[(1 - α X)⁻¹, f]` on rows `(k₁, k₂)` and columns `(0, n)` for
`k₁ < k₂`, `1 ≤ n`, and `n ≤ k₁ + 1`. -/
theorem invOneSubSmulX_minor_det (α : ℝ) (f : ℝ⟦X⟧) {k₁ k₂ n : ℕ}
    (hk : k₁ < k₂) (hn1 : 1 ≤ n) (hnk : n ≤ k₁ + 1) :
    ((quasiRiordanMatrix (invOneSubSmulX α) f).submatrix ![k₁, k₂] ![0, n]).det =
      α ^ k₁ * PowerSeries.coeff (k₂ + 1 - n) f -
        α ^ k₂ * PowerSeries.coeff (k₁ + 1 - n) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    quasiRiordanMatrix_apply_zero, coeff_invOneSubSmulX, quasiRiordanMatrix_apply_succ,
    PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ k₁) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ k₂) h),
    show k₁ + 1 - (m + 1) = k₁ - m by omega, show k₂ + 1 - (m + 1) = k₂ - m by omega]
  ring

/-- Single-pole non-total-positivity criterion: if `k₁ < k₂`, `0 < α`, `1 ≤ n`, `n ≤ k₁ + 1`,
and `[X^{k₂ + 1 - n}] f < α^{k₂ - k₁} [X^{k₁ + 1 - n}] f`, then `(1 - α X)⁻¹` is Pólya frequency
while `[(1 - α X)⁻¹, f]` is not totally nonnegative. -/
theorem not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt {α : ℝ} {f : ℝ⟦X⟧} {k₁ k₂ n : ℕ}
    (hk : k₁ < k₂) (hα : 0 < α) (hn1 : 1 ≤ n) (hnk : n ≤ k₁ + 1)
    (hgt : PowerSeries.coeff (k₂ + 1 - n) f <
      α ^ (k₂ - k₁) * PowerSeries.coeff (k₁ + 1 - n) f) :
    IsPolyaFreq (fun m ↦ PowerSeries.coeff m (invOneSubSmulX α)) ∧
      ¬ (quasiRiordanMatrix (invOneSubSmulX α) f).IsTotallyNonneg := by
  refine ⟨isPolyaFreq_coeff_invOneSubSmulX hα.le, fun htp ↦ ?_⟩
  have hdet := htp (strictMono_pair hk) (strictMono_pair (by omega : 0 < n))
  rw [invOneSubSmulX_minor_det α f hk hn1 hnk] at hdet
  have hmul : α ^ k₁ * PowerSeries.coeff (k₂ + 1 - n) f <
      α ^ k₂ * PowerSeries.coeff (k₁ + 1 - n) f := by
    rw [show α ^ k₂ = α ^ k₁ * α ^ (k₂ - k₁) by rw [← pow_add, Nat.add_sub_of_le hk.le],
      mul_assoc]
    exact mul_lt_mul_of_pos_left hgt (pow_pos hα k₁)
  linarith

/-- Specialization of `not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt` to `n ≤ k₁` written
with indices `k₁ - n + 1` and `k₂ - n + 1`. -/
theorem not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt' {α : ℝ} {f : ℝ⟦X⟧} {k₁ k₂ n : ℕ}
    (hk : k₁ < k₂) (hα : 0 < α) (hn1 : 1 ≤ n) (hnk : n ≤ k₁)
    (hgt : PowerSeries.coeff (k₂ - n + 1) f <
      α ^ (k₂ - k₁) * PowerSeries.coeff (k₁ - n + 1) f) :
    IsPolyaFreq (fun m ↦ PowerSeries.coeff m (invOneSubSmulX α)) ∧
      ¬ (quasiRiordanMatrix (invOneSubSmulX α) f).IsTotallyNonneg := by
  rw [show k₁ - n + 1 = k₁ + 1 - n by omega, show k₂ - n + 1 = k₂ + 1 - n by omega] at hgt
  exact not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt hk hα hn1 (by omega) hgt

/-! ### 2. Rational Counterexample `[(1 - 3 t)⁻¹, t / (1 - 2 t)²]` -/

/-- Rational formal power series `f(t) = t / (1 - 2 t)² ∈ ℝ⟦X⟧`. -/
noncomputable def example42F : ℝ⟦X⟧ := PowerSeries.X * invOneSubSmulX 2 ^ 2

/-- Unfolding formula for `example42F`. -/
theorem example42F_def : example42F = PowerSeries.X * invOneSubSmulX 2 ^ 2 := by rfl

/-- Constant coefficient `example42F(0) = 0`. -/
@[simp, grind =]
theorem constantCoeff_example42F : PowerSeries.constantCoeff example42F = 0 := by
  simp [example42F_def]

/-- Positive-degree coefficient formula `[X^{m + 1}] (t / (1 - 2 t)²) = (m + 1) 2^m`. -/
theorem coeff_example42F (m : ℕ) :
    PowerSeries.coeff (m + 1) example42F = (m + 1 : ℝ) * 2 ^ m := by
  rw [example42F_def, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
  have hsum : ∀ p ∈ Finset.antidiagonal m,
      PowerSeries.coeff p.1 (invOneSubSmulX 2) * PowerSeries.coeff p.2 (invOneSubSmulX 2) =
        (2 : ℝ) ^ m := fun p hp ↦ by
    rw [coeff_invOneSubSmulX, coeff_invOneSubSmulX, ← pow_add, Finset.mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast; ring

/-- Degree-`1` coefficient `[X¹] example42F = 1`. -/
@[simp, grind =]
theorem coeff_one_example42F : PowerSeries.coeff 1 example42F = 1 := by
  simpa using coeff_example42F 0

/-- `example42F = t / (1 - 2 t)²` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_example42F : IsPolyaFreq (fun m ↦ PowerSeries.coeff m example42F) := by
  rw [show example42F = geomShiftSeries 2 * invOneSubSmulX 2 by
    rw [example42F_def, geomShiftSeries_def, sq, mul_assoc]]
  exact isPolyaFreq_coeff_mul (isPolyaFreq_coeff_geomShiftSeries (by norm_num))
    (isPolyaFreq_coeff_invOneSubSmulX (by norm_num))

/-- The `2 × 2` minor of `[(1 - 3 t)⁻¹, t / (1 - 2 t)²]` on rows `(3, 4)` and columns `(0, 1)`
equals `-108`. -/
theorem example42_minor_34_01 :
    ((quasiRiordanMatrix (invOneSubSmulX 3) example42F).submatrix ![3, 4] ![0, 1]).det =
      -108 := by
  rw [invOneSubSmulX_minor_det 3 example42F (by omega) (by omega) (by omega)]
  have hc3 := coeff_example42F 2; have hc4 := coeff_example42F 3
  norm_num at hc3 hc4 ⊢; linarith

/-- The quasi-Riordan matrix `[(1 - 3 t)⁻¹, t / (1 - 2 t)²]` is not totally nonnegative, even
though both generating series are Pólya frequency series. -/
theorem not_isTotallyNonneg_example42 :
    ¬ (quasiRiordanMatrix (invOneSubSmulX 3) example42F).IsTotallyNonneg := fun htp ↦ by
  have hdet := htp (strictMono_pair (by omega : 3 < 4)) (strictMono_pair (by omega : 0 < 1))
  linarith [example42_minor_34_01]

/-! ### 3. Universal Single-Pole Non-TP Corollary -/

/-- Proper quasi-Riordan array `[(1 - α t)⁻¹, f(t)]` associated to any `α ∈ ℝ` and any formal
power series `f ∈ ℝ⟦X⟧` of order `1`. -/
noncomputable def invOneSubSmulXQuasiArray (α : ℝ) {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    QuasiRiordanArray ℝ :=
  ⟨invOneSubSmulX α, f, by simp, hf0, isUnit_iff_ne_zero.mpr hf1⟩

/-- First generating series of `invOneSubSmulXQuasiArray`. -/
@[simp, grind =]
theorem invOneSubSmulXQuasiArray_g (α : ℝ) {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    (invOneSubSmulXQuasiArray α hf0 hf1).g = invOneSubSmulX α := by rfl

/-- Second generating series of `invOneSubSmulXQuasiArray`. -/
@[simp, grind =]
theorem invOneSubSmulXQuasiArray_f (α : ℝ) {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    (invOneSubSmulXQuasiArray α hf0 hf1).f = f := by rfl

/-- Matrix of `invOneSubSmulXQuasiArray`. -/
theorem invOneSubSmulXQuasiArray_toMatrix (α : ℝ) {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    (invOneSubSmulXQuasiArray α hf0 hf1).toMatrix =
      quasiRiordanMatrix (invOneSubSmulX α) f := by
  rw [QuasiRiordanArray.toMatrix_def, invOneSubSmulXQuasiArray_g, invOneSubSmulXQuasiArray_f]

/-- For every Pólya frequency formal power series `f ∈ ℝ⟦X⟧` with `[X¹] f ≠ 0`, there exists a
constant `α > 0` such that `(1 - α X)⁻¹` is Pólya frequency while `[(1 - α X)⁻¹, f]` is not
totally nonnegative. -/
theorem exists_pos_not_isTotallyNonneg_invOneSubSmulX {f : ℝ⟦X⟧}
    (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : IsPolyaFreq (fun m ↦ PowerSeries.coeff m f)) :
    ∃ α : ℝ, 0 < α ∧ IsPolyaFreq (fun m ↦ PowerSeries.coeff m (invOneSubSmulX α)) ∧
      ¬ (quasiRiordanMatrix (invOneSubSmulX α) f).IsTotallyNonneg := by
  have hf1_pos : 0 < PowerSeries.coeff 1 f := lt_of_le_of_ne (hf.nonneg 1) (Ne.symm hf1)
  let α : ℝ := PowerSeries.coeff 2 f / PowerSeries.coeff 1 f + 1
  have hα : 0 < α := add_pos_of_nonneg_of_pos (div_nonneg (hf.nonneg 2) hf1_pos.le) zero_lt_one
  have hgt : PowerSeries.coeff (2 + 1 - 1) f <
      α ^ (2 - 1) * PowerSeries.coeff (1 + 1 - 1) f := by
    change PowerSeries.coeff 2 f < α ^ 1 * PowerSeries.coeff 1 f
    have hmul : α * PowerSeries.coeff 1 f = PowerSeries.coeff 2 f + PowerSeries.coeff 1 f := by
      dsimp only [α]; rw [add_mul, div_mul_cancel₀ _ hf1, one_mul]
    rw [pow_one]; linarith
  obtain ⟨hg, hnot⟩ :=
    not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt (k₁ := 1) (k₂ := 2) (n := 1)
      (by omega) hα (by omega) (by omega) hgt
  exact ⟨α, hα, hg, hnot⟩

/-- Proper `QuasiRiordanArray` formulation of `exists_pos_not_isTotallyNonneg_invOneSubSmulX`:
for every order-`1` Pólya frequency series `f ∈ ℝ⟦X⟧`, there exists `α > 0` such that
`(1 - α X)⁻¹` is Pólya frequency and `((1 - α X)⁻¹, f)` is totally nonnegative, yet the proper
quasi-Riordan array `[(1 - α X)⁻¹, f]` is not totally nonnegative. -/
theorem exists_pos_not_isTotallyNonneg_invOneSubSmulX_quasiArray {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : IsPolyaFreq (fun m ↦ PowerSeries.coeff m f)) :
    ∃ α : ℝ, 0 < α ∧
      IsPolyaFreq (fun m ↦ PowerSeries.coeff m (invOneSubSmulX α)) ∧
      (invOneSubSmulXQuasiArray α hf0 hf1).toRiordanArray.toMatrix.IsTotallyNonneg ∧
      ¬ (invOneSubSmulXQuasiArray α hf0 hf1).toMatrix.IsTotallyNonneg := by
  obtain ⟨α, hα, hg, hnot⟩ := exists_pos_not_isTotallyNonneg_invOneSubSmulX hf1 hf
  refine ⟨α, hα, hg, ?_, by rwa [invOneSubSmulXQuasiArray_toMatrix]⟩
  refine RiordanArray.isTotallyNonneg_of_isPolyaFreq
    (invOneSubSmulXQuasiArray α hf0 hf1).toRiordanArray ?_ ?_
  · simpa using hg
  · simpa using hf

/-! ### 4. Threshold Example `[(1 - α t)⁻¹, t(t + 1) / (1 - 2 t)]` -/

private theorem isPolyaFreq_coeff_one_add_X :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X : ℝ⟦X⟧)) := by
  have heq : (fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X : ℝ⟦X⟧)) =
      (Polynomial.X + 1 : ℝ[X]).coeff := by
    ext n
    rcases n with _ | _ | k <;>
      simp [PowerSeries.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X]
  rw [heq]; exact isPolyaFreq_coeff_X_add_one

/-- Formal power series `f(t) = t(t + 1) / (1 - 2 t) ∈ ℝ⟦X⟧`. -/
noncomputable def example44F : ℝ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X) * invOneSubSmulX 2

/-- Unfolding formula for `example44F`. -/
theorem example44F_def :
    example44F = PowerSeries.X * (1 + PowerSeries.X) * invOneSubSmulX 2 := by rfl

private theorem example44F_eq_geomShift_add :
    example44F = geomShiftSeries 2 + PowerSeries.X * geomShiftSeries 2 := by
  rw [example44F_def, geomShiftSeries_def]; ring

/-- Constant coefficient `example44F(0) = 0`. -/
@[simp, grind =]
theorem constantCoeff_example44F : PowerSeries.constantCoeff example44F = 0 := by
  simp [example44F_def]

/-- Degree-`1` coefficient `[X¹] (t(t + 1) / (1 - 2 t)) = 1`. -/
@[simp, grind =]
theorem coeff_one_example44F : PowerSeries.coeff 1 example44F = 1 := by
  rw [example44F_eq_geomShift_add, map_add]
  have h1 : PowerSeries.coeff 1 (geomShiftSeries 2) = 1 := by simp
  have h2 : PowerSeries.coeff 1 (PowerSeries.X * geomShiftSeries 2) = 0 := by
    rw [PowerSeries.coeff_succ_X_mul, coeff_zero_geomShiftSeries]
  linarith

/-- Higher-degree coefficient formula `[X^{m + 2}] (t(t + 1) / (1 - 2 t)) = 2^m + 2^{m + 1}`. -/
theorem coeff_add_two_example44F (m : ℕ) :
    PowerSeries.coeff (m + 2) example44F = 2 ^ m + 2 ^ (m + 1) := by
  rw [example44F_eq_geomShift_add, map_add]
  have h2 : PowerSeries.coeff (m + 2) (PowerSeries.X * geomShiftSeries 2) = (2 : ℝ) ^ m := by
    change PowerSeries.coeff ((m + 1) + 1) (PowerSeries.X * geomShiftSeries 2) = (2 : ℝ) ^ m
    rw [PowerSeries.coeff_succ_X_mul, coeff_succ_geomShiftSeries]
  rw [coeff_succ_geomShiftSeries 2 (m + 1), h2, add_comm]

/-- `example44F = t(t + 1) / (1 - 2 t)` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_example44F : IsPolyaFreq (fun m ↦ PowerSeries.coeff m example44F) := by
  rw [show example44F = (1 + PowerSeries.X) * geomShiftSeries 2 by
    rw [example44F_def, geomShiftSeries_def]; ring]
  exact isPolyaFreq_coeff_mul isPolyaFreq_coeff_one_add_X
    (isPolyaFreq_coeff_geomShiftSeries (by norm_num))

/-- Consecutive coefficient ratio `[X²] example44F / [X¹] example44F = 3`. -/
theorem coeff_two_div_coeff_one_example44F :
    PowerSeries.coeff 2 example44F / PowerSeries.coeff 1 example44F = 3 := by
  have hc2 := coeff_add_two_example44F 0
  norm_num at hc2; rw [hc2, coeff_one_example44F]; norm_num

/-- For every `α > 3`, `[(1 - α t)⁻¹, t(t + 1) / (1 - 2 t)]` is not totally nonnegative. -/
theorem not_isTotallyNonneg_example44 {α : ℝ} (hα : 3 < α) :
    ¬ (quasiRiordanMatrix (invOneSubSmulX α) example44F).IsTotallyNonneg := by
  have hc2 := coeff_add_two_example44F 0
  norm_num at hc2
  have hgt : PowerSeries.coeff (2 + 1 - 1) example44F <
      α ^ (2 - 1) * PowerSeries.coeff (1 + 1 - 1) example44F := by
    change PowerSeries.coeff 2 example44F < α ^ 1 * PowerSeries.coeff 1 example44F
    rw [hc2, coeff_one_example44F, pow_one, mul_one]; exact hα
  exact (not_isTotallyNonneg_invOneSubSmulX_of_pow_mul_gt (k₁ := 1) (k₂ := 2) (n := 1)
    (by omega) (by linarith) (by omega) (by omega) hgt).2

/-! ### 5. Two-Pole Generating Series and Rotated-Ellipse Region -/

/-- Two-pole geometric formal power series `g(t) = ((1 - α t)(1 - β t))⁻¹ ∈ ℝ⟦X⟧`. -/
noncomputable def twoPoleG (α β : ℝ) : ℝ⟦X⟧ := invOneSubSmulX α * invOneSubSmulX β

/-- Unfolding formula for `twoPoleG`. -/
theorem twoPoleG_def (α β : ℝ) : twoPoleG α β = invOneSubSmulX α * invOneSubSmulX β := by rfl

/-- Constant coefficient `twoPoleG α β (0) = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoPoleG (α β : ℝ) : PowerSeries.constantCoeff (twoPoleG α β) = 1 := by
  simp [twoPoleG_def]

/-- For `0 ≤ α` and `0 ≤ β`, `twoPoleG α β` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_twoPoleG {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoPoleG α β)) := by
  rw [twoPoleG_def]
  exact isPolyaFreq_coeff_mul (isPolyaFreq_coeff_invOneSubSmulX hα)
    (isPolyaFreq_coeff_invOneSubSmulX hβ)

private theorem sub_mul_coeff_twoPoleG (α β : ℝ) (n : ℕ) :
    (β - α) * PowerSeries.coeff n (twoPoleG α β) = β ^ (n + 1) - α ^ (n + 1) := by
  have hdiff : (β - α) • (PowerSeries.X : ℝ⟦X⟧) =
      (1 - α • PowerSeries.X) - (1 - β • PowerSeries.X) := by rw [sub_smul]; abel
  have hid : (β - α) • (PowerSeries.X * twoPoleG α β) =
      invOneSubSmulX β - invOneSubSmulX α := by
    rw [← smul_mul_assoc, hdiff, twoPoleG_def,
      show ((1 - α • PowerSeries.X) - (1 - β • PowerSeries.X)) *
          (invOneSubSmulX α * invOneSubSmulX β) =
        ((1 - α • PowerSeries.X) * invOneSubSmulX α) * invOneSubSmulX β -
          invOneSubSmulX α * ((1 - β • PowerSeries.X) * invOneSubSmulX β) by ring,
      one_sub_smul_X_mul_invOneSubSmulX, one_sub_smul_X_mul_invOneSubSmulX, one_mul, mul_one]
  simpa [PowerSeries.coeff_succ_X_mul, smul_eq_mul] using
    congrArg (PowerSeries.coeff (n + 1)) hid

private theorem coeff_succ_twoPoleG (α β : ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (twoPoleG α β) =
      α * PowerSeries.coeff n (twoPoleG α β) + β ^ (n + 1) := by
  have hid : (1 - α • PowerSeries.X) * twoPoleG α β = invOneSubSmulX β := by
    rw [twoPoleG_def, ← mul_assoc, one_sub_smul_X_mul_invOneSubSmulX, one_mul]
  have hc := congrArg (PowerSeries.coeff (n + 1)) hid
  rw [sub_mul, one_mul, smul_mul_assoc, map_sub, PowerSeries.coeff_smul,
    PowerSeries.coeff_succ_X_mul, smul_eq_mul, coeff_invOneSubSmulX] at hc
  linarith

/-- Divided-difference coefficient formula
`[Xⁿ] twoPoleG α β = (β^{n + 1} - α^{n + 1}) / (β - α)` whenever `α ≠ β`. -/
theorem coeff_twoPoleG {α β : ℝ} (hne : α ≠ β) (n : ℕ) :
    PowerSeries.coeff n (twoPoleG α β) = (β ^ (n + 1) - α ^ (n + 1)) / (β - α) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne.symm), mul_comm]; exact sub_mul_coeff_twoPoleG α β n

/-- Linear coefficient `[X¹] twoPoleG α β = α + β`. -/
@[simp, grind =]
theorem coeff_one_twoPoleG (α β : ℝ) : PowerSeries.coeff 1 (twoPoleG α β) = α + β := by
  have h0 : PowerSeries.coeff 0 (twoPoleG α β) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_twoPoleG]
  simpa [h0] using coeff_succ_twoPoleG α β 0

/-- Quadratic coefficient `[X²] twoPoleG α β = α² + α β + β²`. -/
@[simp, grind =]
theorem coeff_two_twoPoleG (α β : ℝ) :
    PowerSeries.coeff 2 (twoPoleG α β) = α ^ 2 + α * β + β ^ 2 := by
  have h := coeff_succ_twoPoleG α β 1
  rw [coeff_one_twoPoleG] at h
  change PowerSeries.coeff 2 (twoPoleG α β) = α * (α + β) + β ^ 2 at h
  rw [h]; ring

private theorem coeff_three_twoPoleG (α β : ℝ) :
    PowerSeries.coeff 3 (twoPoleG α β) = α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3 := by
  have h := coeff_succ_twoPoleG α β 2
  rw [coeff_two_twoPoleG] at h
  change PowerSeries.coeff 3 (twoPoleG α β) = α * (α ^ 2 + α * β + β ^ 2) + β ^ 3 at h
  rw [h]; ring

/-- The `2 × 2` minor of `[twoPoleG α β, f]` on rows `(1, 2)` and columns `(0, 1)` equals
`(α + β) [X²] f - (α² + α β + β²) [X¹] f`. -/
theorem twoPole_minor_12_01 (α β : ℝ) (f : ℝ⟦X⟧) :
    ((quasiRiordanMatrix (twoPoleG α β) f).submatrix ![1, 2] ![0, 1]).det =
      (α + β) * PowerSeries.coeff 2 f -
        (α ^ 2 + α * β + β ^ 2) * PowerSeries.coeff 1 f := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    quasiRiordanMatrix_apply_zero, coeff_one_twoPoleG, coeff_two_twoPoleG,
    quasiRiordanMatrix_apply_succ, pow_zero, one_mul]
  ring

/-- Ratio characterization of negativity of the `(1, 2) × (0, 1)` minor when `0 < α + β` and
`0 < [X¹] f`. -/
theorem twoPole_minor_12_01_neg_iff_div_lt {α β : ℝ} {f : ℝ⟦X⟧}
    (hαβ : 0 < α + β) (hf1 : 0 < PowerSeries.coeff 1 f) :
    ((quasiRiordanMatrix (twoPoleG α β) f).submatrix ![1, 2] ![0, 1]).det < 0 ↔
      PowerSeries.coeff 2 f / PowerSeries.coeff 1 f <
        (α ^ 2 + α * β + β ^ 2) / (α + β) := by
  rw [twoPole_minor_12_01, div_lt_div_iff₀ hf1 hαβ]
  constructor <;> intro h <;> linarith

/-- Quadratic-form characterization of negativity of the `(1, 2) × (0, 1)` minor when
`0 < [X¹] f`. -/
theorem twoPole_minor_12_01_neg_iff_quadratic_pos {α β : ℝ} {f : ℝ⟦X⟧}
    (hf1 : 0 < PowerSeries.coeff 1 f) :
    ((quasiRiordanMatrix (twoPoleG α β) f).submatrix ![1, 2] ![0, 1]).det < 0 ↔
      0 < α ^ 2 + β ^ 2 + α * β -
        (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * α -
        (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * β := by
  rw [twoPole_minor_12_01]
  have hmul : PowerSeries.coeff 1 f *
      (α ^ 2 + β ^ 2 + α * β -
        (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * α -
        (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * β) =
      (α ^ 2 + α * β + β ^ 2) * PowerSeries.coeff 1 f -
        (α + β) * PowerSeries.coeff 2 f := by
    have hne : PowerSeries.coeff 1 f ≠ 0 := ne_of_gt hf1
    field_simp [hne]; ring
  exact ⟨fun hneg ↦ (mul_pos_iff_of_pos_left hf1).mp (by linarith),
    fun hpos ↦ by linarith [mul_pos hf1 hpos]⟩

/-- Whenever `0 < [X¹] f` and `(α, β)` lies in the positive quadratic region
`0 < α² + β² + α β - r α - r β` (`r = [X²] f / [X¹] f`), `[twoPoleG α β, f]` is not totally
nonnegative. -/
theorem not_isTotallyNonneg_twoPole_of_quadratic_pos {α β : ℝ} {f : ℝ⟦X⟧}
    (hf1 : 0 < PowerSeries.coeff 1 f)
    (hquad : 0 < α ^ 2 + β ^ 2 + α * β -
      (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * α -
      (PowerSeries.coeff 2 f / PowerSeries.coeff 1 f) * β) :
    ¬ (quasiRiordanMatrix (twoPoleG α β) f).IsTotallyNonneg := fun htp ↦ by
  have hdet := htp (strictMono_pair (by omega : 1 < 2)) (strictMono_pair (by omega : 0 < 1))
  linarith [(twoPole_minor_12_01_neg_iff_quadratic_pos hf1).mpr hquad]

/-- Explicit witness `α = r / 2, β = r` (`r = [X²] f / [X¹] f`) when `0 < [X¹] f` and
`0 < [X²] f`: `0 < α < β`, `twoPoleG α β` is Pólya frequency, and `[twoPoleG α β, f]` is not
totally nonnegative. -/
theorem twoPole_explicit_witness {f : ℝ⟦X⟧}
    (hf1 : 0 < PowerSeries.coeff 1 f) (hf2 : 0 < PowerSeries.coeff 2 f) :
    let r := PowerSeries.coeff 2 f / PowerSeries.coeff 1 f
    0 < r / 2 ∧ r / 2 < r ∧
      IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoPoleG (r / 2) r)) ∧
      ¬ (quasiRiordanMatrix (twoPoleG (r / 2) r) f).IsTotallyNonneg := by
  dsimp only
  set r := PowerSeries.coeff 2 f / PowerSeries.coeff 1 f
  have hr : 0 < r := div_pos hf2 hf1
  refine ⟨by linarith, by linarith, isPolyaFreq_twoPoleG (by linarith) hr.le, ?_⟩
  refine not_isTotallyNonneg_twoPole_of_quadratic_pos hf1 ?_
  rw [show (r / 2) ^ 2 + r ^ 2 + r / 2 * r - r * (r / 2) - r * r = r ^ 2 / 4 by ring]
  positivity

/-- Exact rotated-coordinate identity under `(x, y) = ((α + β) / √2, (β - α) / √2)` (rotation
by `-π / 4`) for any nonzero ratio `r`. -/
theorem twoPole_rotated_ellipse_eq {r : ℝ} (hr : r ≠ 0) (α β : ℝ) :
    (((α + β) / Real.sqrt 2 - Real.sqrt 2 * r / 3) ^ 2) / (2 * r ^ 2 / 9) +
        (((β - α) / Real.sqrt 2) ^ 2) / (2 * r ^ 2 / 3) =
      1 + 3 / r ^ 2 * (α ^ 2 + β ^ 2 + α * β - r * α - r * β) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hr, hs0]; rw [hs2]; ring

/-- Rotated-ellipse characterization: for `r ≠ 0` and `(x, y) = ((α + β) / √2, (β - α) / √2)`,
`(α, β)` satisfies `0 < α² + β² + α β - r α - r β` if and only if `(x, y)` lies strictly
outside the ellipse `(x - √2 r / 3)² / (2 r² / 9) + y² / (2 r² / 3) = 1`. -/
theorem twoPole_quadratic_pos_iff_exterior_ellipse {r : ℝ} (hr : r ≠ 0) (α β : ℝ) :
    0 < α ^ 2 + β ^ 2 + α * β - r * α - r * β ↔
      1 < (((α + β) / Real.sqrt 2 - Real.sqrt 2 * r / 3) ^ 2) / (2 * r ^ 2 / 9) +
        (((β - α) / Real.sqrt 2) ^ 2) / (2 * r ^ 2 / 3) := by
  rw [twoPole_rotated_ellipse_eq hr α β]
  have hpos : 0 < 3 / r ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hr)
  exact ⟨fun h ↦ by linarith [mul_pos hpos h],
    fun h ↦ (mul_pos_iff_of_pos_left hpos).mp (by linarith)⟩

/-- Specialization of `twoPole_quadratic_pos_iff_exterior_ellipse` to the ratio `r = 2`. -/
theorem twoPole_quadratic_pos_iff_exterior_ellipse_two (α β : ℝ) :
    0 < α ^ 2 + β ^ 2 + α * β - 2 * α - 2 * β ↔
      1 < (((α + β) / Real.sqrt 2 - Real.sqrt 2 * 2 / 3) ^ 2) / (8 / 9) +
        (((β - α) / Real.sqrt 2) ^ 2) / (8 / 3) := by
  simpa [show (2 : ℝ) * 2 ^ 2 / 9 = 8 / 9 by norm_num,
    show (2 : ℝ) * 2 ^ 2 / 3 = 8 / 3 by norm_num] using
    twoPole_quadratic_pos_iff_exterior_ellipse (by norm_num : (2 : ℝ) ≠ 0) α β

/-- Interior-of-ellipse non-total-positivity witness: for `f(t) = t + 2 t² ∈ ℝ⟦X⟧` (which is
Pólya frequency of order `1` with `[X²] f / [X¹] f = 2`), the pair `(α, β) = (1/2, 1)` lies
strictly inside the rotated ellipse (`α² + β² + α β - 2 α - 2 β = -5/4 < 0`), yet
`[twoPoleG (1/2) 1, f]` has negative `(2, 3) × (0, 1)` minor `-15/4` and is not totally
nonnegative. -/
theorem exists_inside_ellipse_not_isTotallyNonneg :
    ∃ (f : ℝ⟦X⟧) (α β : ℝ),
      PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f ≠ 0 ∧
        IsPolyaFreq (fun m ↦ PowerSeries.coeff m f) ∧
        PowerSeries.coeff 2 f / PowerSeries.coeff 1 f = 2 ∧ 0 < α ∧ α < β ∧
        IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoPoleG α β)) ∧
        α ^ 2 + β ^ 2 + α * β - 2 * α - 2 * β < 0 ∧
        (((α + β) / Real.sqrt 2 - Real.sqrt 2 * 2 / 3) ^ 2) / (8 / 9) +
          (((β - α) / Real.sqrt 2) ^ 2) / (8 / 3) < 1 ∧
        ((quasiRiordanMatrix (twoPoleG α β) f).submatrix ![2, 3] ![0, 1]).det < 0 ∧
        ¬ (quasiRiordanMatrix (twoPoleG α β) f).IsTotallyNonneg := by
  let f : ℝ⟦X⟧ := (1 : ℝ) • PowerSeries.X + (2 : ℝ) • PowerSeries.X ^ 2
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hf1_eq : PowerSeries.coeff 1 f = 1 := by simp [f, PowerSeries.coeff_X]
  have hf2_eq : PowerSeries.coeff 2 f = 2 := by
    simp [f, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hf3_eq : PowerSeries.coeff 3 f = 0 := by
    simp [f, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hf_pf : IsPolyaFreq (fun m ↦ PowerSeries.coeff m f) :=
    isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix hf0
      ((isTotallyNonneg_linear_quadratic_iff 0 1 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩)
  have hminor : ((quasiRiordanMatrix (twoPoleG (1 / 2) 1) f).submatrix ![2, 3] ![0, 1]).det =
      -15 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      quasiRiordanMatrix_apply_zero, coeff_two_twoPoleG, coeff_three_twoPoleG,
      quasiRiordanMatrix_apply_succ, pow_zero, one_mul, hf2_eq, hf3_eq]; norm_num
  refine ⟨f, 1 / 2, 1, hf0, by linarith, hf_pf, by rw [hf2_eq, hf1_eq]; norm_num,
    by norm_num, by norm_num, isPolyaFreq_twoPoleG (by norm_num) (by norm_num),
    by norm_num, ?_, by linarith, fun htp ↦ ?_⟩
  · have hel := twoPole_rotated_ellipse_eq (by norm_num : (2 : ℝ) ≠ 0) (1 / 2) 1
    norm_num at hel; linarith
  · linarith [htp (strictMono_pair (by omega : 2 < 3)) (strictMono_pair (by omega : 0 < 1))]

end Papers.arxiv_2406_07120
