module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08850.Conditions

import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Simultaneous Approximation Sequences and Bounded-Height Recurrences

Sequence properties `(1.1)–(1.7)`, `(2.6)`, Proposition 1.1, and Lemma 1.2 from Bernard de Mathan,
*Simultaneous Diophantine approximation with a divisibility condition* (`arXiv:2402.08850`).

## Main declarations

- `(1.1)–(1.7)` & `(2.6)`: `HasApproxErrorBound`, `HasBoundedRatio`, `HasGeometricGrowth`,
  `tripleMatrix`, `tripleDet`, `HasNonzeroTripleDet`, `SatisfiesThreeTermRecurrence`,
  `exists_bound_abs_tripleDet`.
- Proposition 1.1: `exists_seq_of_isSimultaneouslyBadlyApproximable`,
  `isSimultaneouslyBadlyApproximable_of_seq`.
- Lemma 1.2: `exists_boundedHeight_recurrence_of_seq`, `finite_range_coeffWord_of_boundedHeight`.

## Source correspondence & errata

`main.tex`, Section 1 (lines 110–128) and Section 2 (lines 198–200).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2402_08850

open Matrix MeasureTheory Module Set Submodule
open scoped Pointwise

/-! ### 1. Sequence properties and triple determinant bounds -/

/-- Bound `q_n ^ (1 / 2) |q_n α - r_n| ≤ C` and `q_n ^ (1 / 2) |q_n β - s_n| ≤ C`. -/
def HasApproxErrorBound (α β : ℝ) (q r s : ℕ → ℤ) : Prop :=
  ∃ C > (0 : ℝ), ∀ n : ℕ,
    (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C ∧
    (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C

/-- Definitional equality for `HasApproxErrorBound`. -/
theorem hasApproxErrorBound_def (α β : ℝ) (q r s : ℕ → ℤ) : HasApproxErrorBound α β q r s =
    (∃ C > (0 : ℝ), ∀ n : ℕ, (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C) := by rfl

/-- Unfolding equivalence for `HasApproxErrorBound`. -/
@[simp, grind =] theorem hasApproxErrorBound_iff {α β : ℝ} {q r s : ℕ → ℤ} :
    HasApproxErrorBound α β q r s ↔ ∃ C > (0 : ℝ), ∀ n : ℕ,
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C := by rfl

/-- Bounded consecutive denominator ratio `C₁ q_n ≤ q_{n+1} ≤ C₂ q_n` with `0 < C₁ ≤ C₂`. -/
def HasBoundedRatio (q : ℕ → ℤ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ n : ℕ, C₁ * q n ≤ q (n + 1) ∧ (q (n + 1) : ℝ) ≤ C₂ * q n

/-- Definitional equality for `HasBoundedRatio`. -/
theorem hasBoundedRatio_def (q : ℕ → ℤ) : HasBoundedRatio q = (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
    ∀ n : ℕ, C₁ * q n ≤ q (n + 1) ∧ (q (n + 1) : ℝ) ≤ C₂ * q n) := by rfl

/-- Unfolding equivalence for `HasBoundedRatio`. -/
@[simp, grind =] theorem hasBoundedRatio_iff {q : ℕ → ℤ} : HasBoundedRatio q ↔
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ n : ℕ, C₁ * q n ≤ q (n + 1) ∧ (q (n + 1) : ℝ) ≤ C₂ * q n := by rfl

/-- Iterated lower and upper bounds `C₁ ^ m * q n ≤ q (n + m) ≤ C₂ ^ m * q n`. -/
theorem HasBoundedRatio.pow_mul_bounds {q : ℕ → ℤ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ k : ℕ, C₁ * q k ≤ q (k + 1) ∧ (q (k + 1) : ℝ) ≤ C₂ * q k) (n m : ℕ) :
    C₁ ^ m * q n ≤ q (n + m) ∧ (q (n + m) : ℝ) ≤ C₂ ^ m * q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := hstep (n + m); rw [← Nat.add_assoc]
    refine ⟨?_, ?_⟩
    · calc C₁ ^ (m + 1) * q n = C₁ * (C₁ ^ m * q n) := by ring
        _ ≤ C₁ * q (n + m) := mul_le_mul_of_nonneg_left ih.1 hC₁
        _ ≤ q (n + m + 1) := hm.1
    · calc (q (n + m + 1) : ℝ) ≤ C₂ * q (n + m) := hm.2
        _ ≤ C₂ * (C₂ ^ m * q n) := mul_le_mul_of_nonneg_left ih.2 hC₂
        _ = C₂ ^ (m + 1) * q n := by ring

/-- Multi-step bounds `C₁ ^ m * q n ≤ q (n + m) ≤ C₂ ^ m * q n` from `HasBoundedRatio`. -/
theorem HasBoundedRatio.exists_pow_bounds {q : ℕ → ℤ} (h : HasBoundedRatio q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ n m : ℕ, C₁ ^ m * q n ≤ q (n + m) ∧ (q (n + m) : ℝ) ≤ C₂ ^ m * q n := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hstep⟩ := h
  exact ⟨C₁, C₂, hC₁, hC₁₂, HasBoundedRatio.pow_mul_bounds hC₁.le (hC₁.le.trans hC₁₂) hstep⟩

/-- Geometric growth condition `K * q n ≤ q (n + χ)` with `0 < χ` and `1 < K`. -/
def HasGeometricGrowth (q : ℕ → ℤ) : Prop :=
  ∃ (χ : ℕ) (K : ℝ), 0 < χ ∧ 1 < K ∧ ∀ n : ℕ, K * q n ≤ q (n + χ)

/-- Definitional equality for `HasGeometricGrowth`. -/
theorem hasGeometricGrowth_def (q : ℕ → ℤ) : HasGeometricGrowth q =
    (∃ (χ : ℕ) (K : ℝ), 0 < χ ∧ 1 < K ∧ ∀ n : ℕ, K * q n ≤ q (n + χ)) := by rfl

/-- Unfolding equivalence for `HasGeometricGrowth`. -/
@[simp, grind =] theorem hasGeometricGrowth_iff {q : ℕ → ℤ} : HasGeometricGrowth q ↔
    ∃ (χ : ℕ) (K : ℝ), 0 < χ ∧ 1 < K ∧ ∀ n : ℕ, K * q n ≤ q (n + χ) := by rfl

/-- The `3 × 3` integer matrix with rows `(q (n - i), r (n - i), s (n - i))` for `i = 0, 1, 2`. -/
def tripleMatrix (q r s : ℕ → ℤ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
  match j with | 0 => q (n - (i : ℕ)) | 1 => r (n - (i : ℕ)) | 2 => s (n - (i : ℕ))

/-- Definitional equality for `tripleMatrix`. -/
theorem tripleMatrix_def (q r s : ℕ → ℤ) (n : ℕ) : tripleMatrix q r s n = Matrix.of fun i j ↦
    match j with | 0 => q (n - (i : ℕ)) | 1 => r (n - (i : ℕ)) | 2 => s (n - (i : ℕ)) := by rfl

/-- Column `0` of `tripleMatrix q r s n` holds `q (n - i)`. -/
@[simp, grind =] theorem tripleMatrix_apply_zero (q r s : ℕ → ℤ) (n : ℕ) (i : Fin 3) :
    tripleMatrix q r s n i 0 = q (n - (i : ℕ)) := by rfl

/-- Column `1` of `tripleMatrix q r s n` holds `r (n - i)`. -/
@[simp, grind =] theorem tripleMatrix_apply_one (q r s : ℕ → ℤ) (n : ℕ) (i : Fin 3) :
    tripleMatrix q r s n i 1 = r (n - (i : ℕ)) := by rfl

/-- Column `2` of `tripleMatrix q r s n` holds `s (n - i)`. -/
@[simp, grind =] theorem tripleMatrix_apply_two (q r s : ℕ → ℤ) (n : ℕ) (i : Fin 3) :
    tripleMatrix q r s n i 2 = s (n - (i : ℕ)) := by rfl

/-- The triple determinant `Δ_n = det (tripleMatrix q r s n)`. -/
def tripleDet (q r s : ℕ → ℤ) (n : ℕ) : ℤ := (tripleMatrix q r s n).det

/-- Definitional equality for `tripleDet`. -/
theorem tripleDet_def (q r s : ℕ → ℤ) (n : ℕ) :
    tripleDet q r s n = (tripleMatrix q r s n).det := by rfl

/-- Nonvanishing of all triple determinants `tripleDet q r s n ≠ 0` for `n ≥ 2`. -/
def HasNonzeroTripleDet (q r s : ℕ → ℤ) : Prop := ∀ n : ℕ, 2 ≤ n → tripleDet q r s n ≠ 0

/-- Definitional equality for `HasNonzeroTripleDet`. -/
theorem hasNonzeroTripleDet_def (q r s : ℕ → ℤ) :
    HasNonzeroTripleDet q r s = (∀ n : ℕ, 2 ≤ n → tripleDet q r s n ≠ 0) := by rfl

/-- Unfolding equivalence for `HasNonzeroTripleDet`. -/
@[simp, grind =] theorem hasNonzeroTripleDet_iff {q r s : ℕ → ℤ} :
    HasNonzeroTripleDet q r s ↔ ∀ n : ℕ, 2 ≤ n → tripleDet q r s n ≠ 0 := by rfl

/-- The three-term rational recurrence relation for `(q, r, s)` with coefficients `(a, b, c)`. -/
def SatisfiesThreeTermRecurrence (q r s : ℕ → ℤ) (a b c : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (q (n + 1) : ℚ) = a (n + 1) * q n + b (n + 1) * q (n - 1) + c (n + 1) * q (n - 2) ∧
    (r (n + 1) : ℚ) = a (n + 1) * r n + b (n + 1) * r (n - 1) + c (n + 1) * r (n - 2) ∧
    (s (n + 1) : ℚ) = a (n + 1) * s n + b (n + 1) * s (n - 1) + c (n + 1) * s (n - 2)

/-- Definitional equality for `SatisfiesThreeTermRecurrence`. -/
theorem satisfiesThreeTermRecurrence_def (q r s : ℕ → ℤ) (a b c : ℕ → ℚ) :
    SatisfiesThreeTermRecurrence q r s a b c = (∀ n : ℕ, 2 ≤ n →
      (q (n + 1) : ℚ) = a (n + 1) * q n + b (n + 1) * q (n - 1) + c (n + 1) * q (n - 2) ∧
      (r (n + 1) : ℚ) = a (n + 1) * r n + b (n + 1) * r (n - 1) + c (n + 1) * r (n - 2) ∧
      (s (n + 1) : ℚ) = a (n + 1) * s n + b (n + 1) * s (n - 1) + c (n + 1) * s (n - 2)) := by rfl

/-- Unfolding equivalence for `SatisfiesThreeTermRecurrence`. -/
@[simp, grind =] theorem satisfiesThreeTermRecurrence_iff {q r s : ℕ → ℤ} {a b c : ℕ → ℚ} :
    SatisfiesThreeTermRecurrence q r s a b c ↔ ∀ n : ℕ, 2 ≤ n →
      (q (n + 1) : ℚ) = a (n + 1) * q n + b (n + 1) * q (n - 1) + c (n + 1) * q (n - 2) ∧
      (r (n + 1) : ℚ) = a (n + 1) * r n + b (n + 1) * r (n - 1) + c (n + 1) * r (n - 2) ∧
      (s (n + 1) : ℚ) = a (n + 1) * s n + b (n + 1) * s (n - 1) + c (n + 1) * s (n - 2) := by rfl

private lemma abs_err_div_sqrt_of_hasApproxErrorBound {α β C : ℝ} {q r s : ℕ → ℤ}
    (hq : ∀ n, 0 < q n)
    (herr : ∀ n : ℕ, (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C) (n : ℕ) :
    |(q n : ℝ) * α - r n| ≤ C / Real.sqrt (q n) ∧
    |(q n : ℝ) * β - s n| ≤ C / Real.sqrt (q n) := by
  have hsq : 0 < Real.sqrt (q n) := Real.sqrt_pos.mpr (Int.cast_pos.mpr (hq n))
  have hr := (herr n).1; have hs := (herr n).2; rw [← Real.sqrt_eq_rpow] at hr hs
  exact ⟨(le_div_iff₀' hsq).mpr hr, (le_div_iff₀' hsq).mpr hs⟩

private lemma abs_det_triple_le_of_bounds {α β C_err A B Q : ℝ} {q r s : ℕ → ℤ}
    (hq : ∀ n, 0 < q n) (hC : 0 ≤ C_err) (hA : 0 < A) (hQ : 0 < Q)
    (herr : ∀ n : ℕ, (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C_err ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C_err)
    (k : Fin 3 → ℕ) (hk : ∀ i, A * Q ≤ (q (k i) : ℝ) ∧ (q (k i) : ℝ) ≤ B * Q) :
    |(Matrix.of fun i j : Fin 3 ↦ match j with
        | 0 => (q (k i) : ℝ) | 1 => (r (k i) : ℝ) | 2 => (s (k i) : ℝ)).det| ≤
      6 * B * C_err ^ 2 / A := by
  let αe (i : Fin 3) : ℝ := (q (k i) : ℝ) * α - r (k i)
  let βe (i : Fin 3) : ℝ := (q (k i) : ℝ) * β - s (k i)
  have heq : (Matrix.of fun i j : Fin 3 ↦ match j with
        | 0 => (q (k i) : ℝ) | 1 => (r (k i) : ℝ) | 2 => (s (k i) : ℝ)).det =
      (Matrix.of fun i j : Fin 3 ↦ match j with
        | 0 => (q (k i) : ℝ) | 1 => αe i | 2 => βe i).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, αe, βe]; ring
  rw [heq, Matrix.det_fin_three]; simp only [Matrix.of_apply]
  have hterm (i₀ i₁ i₂ : Fin 3) : |(q (k i₀) : ℝ) * αe i₁ * βe i₂| ≤ B * C_err ^ 2 / A := by
    have hq0 : |(q (k i₀) : ℝ)| ≤ B * Q :=
      (abs_of_pos (Int.cast_pos (R := ℝ).mpr (hq (k i₀)))).symm ▸ (hk i₀).2
    have hAQ : 0 < Real.sqrt (A * Q) := Real.sqrt_pos.mpr (mul_pos hA hQ)
    have h1' := (abs_err_div_sqrt_of_hasApproxErrorBound hq herr (k i₁)).1.trans
      (div_le_div_of_nonneg_left hC hAQ (Real.sqrt_le_sqrt (hk i₁).1))
    have h2' := (abs_err_div_sqrt_of_hasApproxErrorBound hq herr (k i₂)).2.trans
      (div_le_div_of_nonneg_left hC hAQ (Real.sqrt_le_sqrt (hk i₂).1))
    have hB : 0 ≤ B * Q := (abs_nonneg _).trans hq0; rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hq0 h1' (abs_nonneg _) hB) h2' (abs_nonneg _)
      (mul_nonneg hB (div_nonneg hC hAQ.le))).trans_eq (by
        have hQ0 : Q ≠ 0 := hQ.ne'
        rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (mul_pos hA hQ).le]; field_simp)
  have h6 : ∀ x0 x1 x2 x3 x4 x5 : ℝ, |x0| ≤ B * C_err ^ 2 / A → |x1| ≤ B * C_err ^ 2 / A →
      |x2| ≤ B * C_err ^ 2 / A → |x3| ≤ B * C_err ^ 2 / A → |x4| ≤ B * C_err ^ 2 / A →
      |x5| ≤ B * C_err ^ 2 / A → |x0 - x1 - x2 + x3 + x4 - x5| ≤ 6 * B * C_err ^ 2 / A :=
    fun x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5 ↦
    (by grw [abs_sub, abs_add_le, abs_add_le, abs_sub, abs_sub] :
      |x0 - x1 - x2 + x3 + x4 - x5| ≤ |x0| + |x1| + |x2| + |x3| + |x4| + |x5|).trans
      ((by linarith : _ ≤ 6 * (B * C_err ^ 2 / A)).trans_eq (by ring))
  exact (le_of_eq (congrArg abs (by ring))).trans (h6 _ _ _ _ _ _ (hterm 0 1 2) (hterm 0 2 1)
    (hterm 1 0 2) (hterm 2 0 1) (hterm 1 2 0) (hterm 2 1 0))

private lemma boundedRatio_window_bounds {q : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (hbr : HasBoundedRatio q) : ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ n m : ℕ, 2 ≤ n → n - 2 ≤ m →
      m ≤ n + 1 → A * q (n - 2) ≤ q m ∧ (q m : ℝ) ≤ B * q (n - 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hpow⟩ := hbr.exists_pow_bounds
  refine ⟨(min 1 C₁) ^ 3, (max 1 C₂) ^ 3, by positivity,
    pow_le_pow_left₀ (by positivity) ((min_le_left 1 C₁).trans (le_max_left 1 C₂)) 3,
    fun n m hn hm_lo hm_hi ↦ ?_⟩
  have hstep_n (k : ℕ) : (min 1 C₁) * q k ≤ q (k + 1) ∧ (q (k + 1) : ℝ) ≤ (max 1 C₂) * q k := by
    obtain ⟨hlo, hhi⟩ := hpow k 1; simp only [pow_one] at hlo hhi
    have hqk : (0 : ℝ) ≤ q k := Int.cast_nonneg (hq k).le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right 1 C₁) hqk).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₂) hqk)⟩
  have hpow' := HasBoundedRatio.pow_mul_bounds (q := q)
    (le_min zero_le_one hC₁.le) (le_max_of_le_left zero_le_one) hstep_n (n - 2) (m - (n - 2))
  rw [show (n - 2) + (m - (n - 2)) = m by omega] at hpow'
  have hq_pos : (0 : ℝ) ≤ q (n - 2) := Int.cast_nonneg (hq (n - 2)).le
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_min zero_le_one hC₁.le)
      (min_le_left 1 C₁) (by omega)) hq_pos).trans hpow'.1,
    hpow'.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 C₂)
      (by omega)) hq_pos)⟩

/-- Uniform two-sided bound `1 ≤ |tripleDet q r s n| ≤ C` for `n ≥ 2`. -/
theorem exists_bound_abs_tripleDet {α β : ℝ} {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hdet : HasNonzeroTripleDet q r s) :
    ∃ C > (0 : ℝ), ∀ n ≥ 2,
      (1 : ℝ) ≤ |(tripleDet q r s n : ℝ)| ∧ |(tripleDet q r s n : ℝ)| ≤ C := by
  obtain ⟨C_err, hC_err, herr'⟩ := herr; obtain ⟨A, B, hA, -, hwin⟩ :=
    boundedRatio_window_bounds hq hbr
  refine ⟨max 1 (6 * B * C_err ^ 2 / A), by positivity, fun n hn ↦
    ⟨by exact_mod_cast Int.one_le_abs (hdet n hn), ?_⟩⟩
  have hcast : (tripleDet q r s n : ℝ) = (Matrix.of fun i j : Fin 3 ↦ match j with
      | 0 => (q (n - (i : ℕ)) : ℝ) | 1 => (r (n - (i : ℕ)) : ℝ)
      | 2 => (s (n - (i : ℕ)) : ℝ)).det := by
    have hmap := (Int.castRingHom ℝ).map_det (tripleMatrix q r s n)
    simp only [tripleDet_def, Int.coe_castRingHom] at hmap ⊢
    rw [hmap]; congr 1; ext i j; fin_cases j <;> simp
  exact hcast ▸ (abs_det_triple_le_of_bounds hq hC_err.le hA (Int.cast_pos.mpr (hq (n - 2)))
    herr' (fun i : Fin 3 ↦ n - (i : ℕ)) (fun i ↦ hwin n (n - (i : ℕ)) hn (by omega)
      (by omega))).trans (le_max_right _ _)

/-! ### 2. Forward construction from `(Bad2)` via Minkowski's second theorem -/

private lemma bad2_abs_of_ne_zero {α β : ℝ} (h : IsSimultaneouslyBadlyApproximable α β) :
    ∃ c₀ > (0 : ℝ), ∀ q r s : ℤ, q ≠ 0 →
      c₀ ≤ Real.sqrt |(q : ℝ)| * max |(q : ℝ) * α - r| |(q : ℝ) * β - s| := by
  rw [isSimultaneouslyBadlyApproximable_iff] at h; obtain ⟨c₀, hc₀, hbd⟩ := h
  refine ⟨c₀, hc₀, fun q r s hq0 ↦ ?_⟩
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · have h1 := hbd (-q) (-r) (-s) (neg_pos.mpr hneg); rw [← Real.sqrt_eq_rpow] at h1
    have hflip (x y : ℤ) (γ : ℝ) : |((-x : ℤ) : ℝ) * γ - ((-y : ℤ) : ℝ)| = |(x : ℝ) * γ - y| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    have hq : ((-q : ℤ) : ℝ) = |(q : ℝ)| := by
      push_cast; exact (abs_of_neg (Int.cast_lt_zero.mpr hneg)).symm
    rwa [hflip q r α, hflip q s β, hq] at h1
  · have h1 := hbd q r s hpos; rw [← Real.sqrt_eq_rpow] at h1
    convert h1 using 3; exact abs_of_pos (Int.cast_pos.mpr hpos)

private noncomputable def shearMap (α β : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, v 0 * α - v 1, v 0 * β - v 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private noncomputable def shearBoxRadius (T : ℝ) := ![T, (Real.sqrt T)⁻¹, (Real.sqrt T)⁻¹]

private noncomputable def shearBox (α β T : ℝ) (hT : 0 < T) : ConvexBody (Fin 3 → ℝ) where
  carrier := shearMap α β ⁻¹' Set.Icc (-shearBoxRadius T) (shearBoxRadius T)
  convex' := (convex_Icc _ _).linear_preimage (shearMap α β)
  isCompact' := by
    have hinv (v) : shearMap α β (shearMap α β v) = v := by ext i; fin_cases i <;> simp [shearMap]
    rw [show shearMap α β ⁻¹' Set.Icc (-shearBoxRadius T) (shearBoxRadius T) =
        shearMap α β '' Set.Icc (-shearBoxRadius T) (shearBoxRadius T) from by
      ext x; refine ⟨fun hx ↦ ⟨shearMap α β x, hx, hinv x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩; simpa [Set.mem_preimage, hinv y] using hy]
    exact isCompact_Icc.image (shearMap α β).continuous_of_finiteDimensional
  nonempty' := ⟨0, fun i ↦ by fin_cases i <;> simp [shearBoxRadius, hT.le],
    fun i ↦ by fin_cases i <;> simp [shearBoxRadius, hT.le]⟩

private lemma zero_mem_interior_shearBox (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    (0 : Fin 3 → ℝ) ∈ interior (shearBox α β T hT : Set (Fin 3 → ℝ)) := by
  let U : Set (Fin 3 → ℝ) :=
    shearMap α β ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (-shearBoxRadius T i) (shearBoxRadius T i))
  have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (shearMap α β).continuous_of_finiteDimensional
  have hU_sub : U ⊆ (shearBox α β T hT : Set (Fin 3 → ℝ)) :=
    fun _ hx ↦ ⟨fun i ↦ (hx i (Set.mem_univ i)).1.le, fun i ↦ (hx i (Set.mem_univ i)).2.le⟩
  have h0U : (0 : Fin 3 → ℝ) ∈ U := fun i _ ↦ by
    have hpos : 0 < shearBoxRadius T i := by
      fin_cases i <;> simp [shearBoxRadius, hT, Real.sqrt_pos.mpr hT]
    simp [hpos]
  exact interior_maximal hU_sub hU_open h0U

private lemma two_pow_le_volume_shearBox (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    2 ^ Module.finrank ℝ (Fin 3 → ℝ) ≤ volume (shearBox α β T hT : Set (Fin 3 → ℝ)) := by
  have hdet : |LinearMap.det (shearMap α β)| = 1 := by
    have hcomp : shearMap α β ∘ₗ shearMap α β = LinearMap.id :=
      LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [shearMap]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 <| by
      rw [sq_abs, sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  change 2 ^ Module.finrank ℝ (Fin 3 → ℝ) ≤
    volume (shearMap α β ⁻¹' Set.Icc (-shearBoxRadius T) (shearBoxRadius T))
  rw [Measure.addHaar_preimage_linearMap _ (by simp [← abs_ne_zero, hdet]), abs_inv, hdet,
    inv_one, ENNReal.ofReal_one, one_mul, Real.volume_Icc_pi, Fin.prod_univ_three, finrank_fin_fun]
  simp only [shearBoxRadius, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.neg_apply, sub_neg_eq_add]
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have h8 : (T + T) * (((Real.sqrt T)⁻¹ + (Real.sqrt T)⁻¹) *
      ((Real.sqrt T)⁻¹ + (Real.sqrt T)⁻¹)) = 8 := by
    calc _ = 8 * ((Real.sqrt T * Real.sqrt T) * ((Real.sqrt T)⁻¹ * (Real.sqrt T)⁻¹)) := by
          rw [Real.mul_self_sqrt hT.le]; ring
      _ = 8 := by
          rw [show (Real.sqrt T * Real.sqrt T) * ((Real.sqrt T)⁻¹ * (Real.sqrt T)⁻¹) =
            (Real.sqrt T * (Real.sqrt T)⁻¹) * (Real.sqrt T * (Real.sqrt T)⁻¹) by ring,
            mul_inv_cancel₀ hsqrt_pos.ne', mul_one, mul_one]
  rw [h8]; norm_num

private lemma gauge_shearBox_le_iff (α β : ℝ) {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    (v : Fin 3 → ℝ) :
    gauge (shearBox α β T hT : Set (Fin 3 → ℝ)) v ≤ t ↔
      |v 0| ≤ t * T ∧ |v 0 * α - v 1| ≤ t / Real.sqrt T ∧
        |v 0 * β - v 2| ≤ t / Real.sqrt T := by
  rw [ConvexBody.gauge_le_iff_mem_smul (zero_mem_interior_shearBox α β hT) ht,
    Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  change (∀ i : Fin 3, -(shearBoxRadius T i) ≤ shearMap α β (t⁻¹ • v) i) ∧
      (∀ i : Fin 3, shearMap α β (t⁻¹ • v) i ≤ shearBoxRadius T i) ↔ _
  simp_rw [← forall_and, ← abs_le, hfin3]
  have hscale (x R : ℝ) : |t⁻¹ * x| ≤ R ↔ |x| ≤ t * R := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  rw [show |shearMap α β (t⁻¹ • v) 0| ≤ shearBoxRadius T 0 ↔ |v 0| ≤ t * T by
      simpa [shearMap, shearBoxRadius] using hscale (v 0) T,
    show |shearMap α β (t⁻¹ • v) 1| ≤ shearBoxRadius T 1 ↔ |v 0 * α - v 1| ≤ t / Real.sqrt T by
      rw [show shearMap α β (t⁻¹ • v) 1 = t⁻¹ * (v 0 * α - v 1) by simp [shearMap],
        show shearBoxRadius T 1 = (Real.sqrt T)⁻¹ from rfl, hscale, div_eq_mul_inv],
    show |shearMap α β (t⁻¹ • v) 2| ≤ shearBoxRadius T 2 ↔ |v 0 * β - v 2| ≤ t / Real.sqrt T by
      rw [show shearMap α β (t⁻¹ • v) 2 = t⁻¹ * (v 0 * β - v 2) by simp [shearMap],
        show shearBoxRadius T 2 = (Real.sqrt T)⁻¹ from rfl, hscale, div_eq_mul_inv]]

private lemma sqrt_le_gauge_shearBox_of_zero (α β : ℝ) {T : ℝ} (hT : 0 < T)
    {z : Fin 3 → ℤ} (hz : z ≠ 0) (hz0 : z 0 = 0) :
    Real.sqrt T ≤ gauge (shearBox α β T hT : Set (Fin 3 → ℝ)) (fun j ↦ (z j : ℝ)) := by
  set v : Fin 3 → ℝ := fun j ↦ (z j : ℝ)
  have hv0 : v ≠ 0 := fun h0 ↦ hz (funext fun j ↦ by
    have := congrFun h0 j; simp only [v, Pi.zero_apply] at this; exact_mod_cast this)
  have hmem := (gauge_shearBox_le_iff α β hT
    ((ConvexBody.gauge_pos_iff (zero_mem_interior_shearBox α β hT)).2 hv0) v).1 le_rfl
  have h12 : (1 : ℝ) ≤ max |v 1| |v 2| := by
    by_cases hz1 : z 1 = 0
    · have hz2 : z 2 ≠ 0 := fun h2 ↦ hz (funext fun j ↦ by fin_cases j <;> simp [hz0, hz1, h2])
      exact (by simp only [v]; exact_mod_cast Int.one_le_abs hz2 : (1 : ℝ) ≤ |v 2|).trans
        (le_max_right _ _)
    · exact (by simp only [v]; exact_mod_cast Int.one_le_abs hz1 : (1 : ℝ) ≤ |v 1|).trans
        (le_max_left _ _)
  exact (one_le_div (Real.sqrt_pos.mpr hT)).mp (h12.trans (max_le
    (by simpa [v, hz0] using hmem.2.1) (by simpa [v, hz0] using hmem.2.2)))

private lemma exists_independent_approx_triples_at_scale {α β c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbad : ∀ q r s : ℤ, q ≠ 0 →
      c₀ ≤ Real.sqrt |(q : ℝ)| * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|)
    {T : ℝ} (hT : (min 1 c₀)⁻¹ ^ 3 + 1 ≤ T) :
    let δ := min 1 c₀
    ∃ z : Fin 3 → (Fin 3 → ℤ), LinearIndependent ℝ (fun i j ↦ (z i j : ℝ)) ∧
      ∀ i : Fin 3, c₀ ^ 2 * δ ^ 4 * T ≤ (z i 0 : ℝ) ∧ (z i 0 : ℝ) ≤ (δ⁻¹) ^ 2 * T ∧
        |(z i 0 : ℝ) * α - z i 1| ≤ (δ⁻¹) ^ 2 / Real.sqrt T ∧
        |(z i 0 : ℝ) * β - z i 2| ≤ (δ⁻¹) ^ 2 / Real.sqrt T := by
  classical
  set δ := min 1 c₀; have hδ_pos : 0 < δ := lt_min zero_lt_one hc₀
  have hδ_le1 : δ ≤ 1 := min_le_left 1 c₀
  have hδinv_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_le1
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hT1 : 1 ≤ T := le_trans (by have := one_le_pow₀ hδinv_ge1 (n := 3); linarith) hT
  set e := Pi.basisFun ℝ (Fin 3); set L : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ (Set.range e)
  have hcov : ZLattice.covolume L volume = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
        (ZSpan.isAddFundamentalDomain e volume),
      ZSpan.volume_real_fundamentalDomain, ← Pi.basisFun_det_apply, Basis.det_self, abs_one]
  set K := shearBox α β T hT_pos; have hK0 := zero_mem_interior_shearBox α β hT_pos
  have hprod : ∏ i : Fin (finrank ℝ (Fin 3 → ℝ)), ZLattice.successiveMin L K i ≤ 1 :=
    hcov ▸ ZLattice.prod_successiveMin_le_covolume_of_two_pow_finrank_le L volume (fun _ hx ↦
      show shearMap α β (-_) ∈ Set.Icc _ _ by
        rw [map_neg]; exact ⟨fun i ↦ neg_le_neg (hx.2 i),
          fun i ↦ by simpa using neg_le_neg (hx.1 i)⟩) (two_pow_le_volume_shearBox α β hT_pos)
  obtain ⟨b, hbL, hbg, -, -⟩ := ZLattice.exists_basis_gauge_eq_successiveMin L hK0
  let edim : Fin 3 ≃ Fin (finrank ℝ (Fin 3 → ℝ)) := finCongr (finrank_fin_fun ℝ).symm
  let lam : Fin 3 → ℝ := fun i ↦ ZLattice.successiveMin L K (edim i)
  have hlam_pos (i) : 0 < lam i := ZLattice.successiveMin_pos L hK0 (edim i)
  have hlam_mono : Monotone lam := fun _ _ hij ↦
    ZLattice.monotone_successiveMin L hK0 (by simpa [edim] using hij)
  have hprod3 : lam 0 * lam 1 * lam 2 ≤ 1 := by
    rw [← Fintype.prod_equiv edim lam (fun j ↦ ZLattice.successiveMin L K j) (fun _ ↦ rfl),
      Fin.prod_univ_three] at hprod
    exact hprod
  have hvec_int (i : Fin 3) : ∃ w : Fin 3 → ℤ, w ≠ 0 ∧ (fun j ↦ (w j : ℝ)) = b (edim i) := by
    choose w hw using fun k ↦ by
      simpa [e] using (e.mem_span_iff_repr_mem ℤ (b (edim i))).1 (hbL (edim i)) k
    exact ⟨w, fun h0 ↦ b.ne_zero (edim i) (by rw [← funext hw]; ext j; simp [h0]), funext hw⟩
  choose w hw0 hweq using hvec_int
  have hlam0_lb : δ ^ 2 ≤ lam 0 ^ 3 := by
    by_cases hz0 : w 0 0 = 0
    · have hsqrt := sqrt_le_gauge_shearBox_of_zero α β hT_pos (hw0 0) hz0
      rw [hweq 0, hbg (edim 0)] at hsqrt
      exact (pow_le_one₀ hδ_pos.le hδ_le1).trans
        (one_le_pow₀ ((Real.one_le_sqrt.mpr hT1).trans hsqrt))
    · have hmem := (gauge_shearBox_le_iff α β hT_pos (hlam_pos 0) (b (edim 0))).1 (hbg (edim 0)).le
      rw [← hweq 0] at hmem
      have hc_le : c₀ ≤ Real.sqrt (lam 0) * lam 0 :=
        (hbad (w 0 0) (w 0 1) (w 0 2) hz0).trans (mul_le_mul (Real.sqrt_le_sqrt hmem.1)
          (max_le hmem.2.1 hmem.2.2) (by positivity) (Real.sqrt_nonneg _)) |>.trans_eq (by
          rw [Real.sqrt_mul (hlam_pos 0).le]
          have hsne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'; field_simp)
      exact (pow_le_pow_left₀ hδ_pos.le (min_le_right 1 c₀) 2).trans <|
        (pow_le_pow_left₀ hc₀.le hc_le 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (hlam_pos 0).le]; ring)
  have hlam2_cube : lam 2 ^ 3 ≤ (δ⁻¹) ^ 4 := by
    have h012 : lam 0 ^ 2 * lam 2 ≤ 1 := by
      have h01 := hlam_mono (by omega : (0 : Fin 3) ≤ 1)
      have hl0 := (hlam_pos 0).le; have hl2 := (hlam_pos 2).le
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h01 hl2) hl0).trans_eq'
        (by ring) |>.trans (by linarith [hprod3])
    have hδ4_lam2 : δ ^ 4 * lam 2 ^ 3 ≤ 1 :=
      ((by ring : δ ^ 4 * lam 2 ^ 3 = (δ ^ 2) ^ 2 * lam 2 ^ 3) ▸
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hlam0_lb 2)
          (pow_nonneg (hlam_pos 2).le 3)).trans_eq (by ring) |>.trans <|
        (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (hlam_pos 2).le) h012 3).trans_eq (one_pow 3)
    have hδne : δ ≠ 0 := hδ_pos.ne'
    exact (by rw [inv_pow]; field_simp : lam 2 ^ 3 = (δ⁻¹) ^ 4 * (δ ^ 4 * lam 2 ^ 3)) ▸
      (mul_le_mul_of_nonneg_left hδ4_lam2 (by positivity)).trans_eq (mul_one _)
  have hlam2_sq : lam 2 ^ 2 ≤ (δ⁻¹) ^ 4 := by
    rcases le_or_gt (lam 2) 1 with hle1 | hgt1
    · exact (pow_le_one₀ (hlam_pos 2).le hle1).trans (one_le_pow₀ hδinv_ge1)
    · exact (pow_le_pow_right₀ hgt1.le (by omega)).trans hlam2_cube
  have hlam2_le : lam 2 ≤ (δ⁻¹) ^ 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by simpa [← pow_mul] using hlam2_sq)
  have hw0_ne (i : Fin 3) : w i 0 ≠ 0 := fun hi0 ↦ by
    have hsqrt := sqrt_le_gauge_shearBox_of_zero α β hT_pos (hw0 i) hi0
    rw [hweq i, hbg (edim i)] at hsqrt
    have hT_le_sq : T ≤ lam 2 ^ 2 := Real.sq_sqrt hT_pos.le ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt.trans (hlam_mono (Fin.le_last i))) 2
    have hT3_le : T ^ 3 ≤ (δ⁻¹) ^ 8 := (pow_le_pow_left₀ hT_pos.le hT_le_sq 3).trans <|
      (by ring : (lam 2 ^ 2) ^ 3 = (lam 2 ^ 3) ^ 2) ▸
        (pow_le_pow_left₀ (pow_nonneg (hlam_pos 2).le 3) hlam2_cube 2).trans_eq (by ring)
    have hpow9_lt : (δ⁻¹) ^ 9 < T ^ 3 := (by ring : (δ⁻¹) ^ 9 = ((δ⁻¹) ^ 3) ^ 3) ▸
      pow_lt_pow_left₀ (by linarith) (by positivity) three_ne_zero
    linarith [pow_le_pow_right₀ hδinv_ge1 (by omega : 8 ≤ 9)]
  let z : Fin 3 → (Fin 3 → ℤ) := fun i ↦ if 0 < w i 0 then w i else -w i
  let sgn : Fin 3 → ℝ := fun i ↦ if 0 < w i 0 then 1 else -1
  have hz_smul (i : Fin 3) : (fun j ↦ (z i j : ℝ)) = sgn i • b (edim i) := by
    ext j; rw [← hweq i]; by_cases hpos : 0 < w i 0 <;> simp [z, sgn, hpos]
  refine ⟨z, ?_, fun i ↦ ?_⟩
  · have hli_b := b.linearIndependent.comp edim edim.injective
    rw [Fintype.linearIndependent_iff] at hli_b ⊢; intro g hg i
    have hg' : ∑ k : Fin 3, (g k * sgn k) • b (edim k) = 0 := by
      convert hg using 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hz_smul k, smul_smul]
    exact (mul_eq_zero.mp (hli_b _ hg' i)).resolve_right
      (by by_cases hpos : 0 < w i 0 <;> simp [sgn, hpos])
  · have hz0_pos : 0 < z i 0 := by
      by_cases hpos : 0 < w i 0
      · simp [z, hpos]
      · have hneg := lt_of_le_of_ne (not_lt.mp hpos) (hw0_ne i); simp [z, hpos, hneg]
    have hsgn_abs : |sgn i| = 1 := by by_cases hpos : 0 < w i 0 <;> simp [sgn, hpos]
    have hz_abs : (z i 0 : ℝ) = |b (edim i) 0| := by
      rw [← abs_of_pos (Int.cast_pos.mpr hz0_pos), congrFun (hz_smul i) 0, Pi.smul_apply,
        smul_eq_mul, abs_mul, hsgn_abs, one_mul]
    have hflip (γ : ℝ) (k : Fin 3) :
        |(z i 0 : ℝ) * γ - z i k| = |b (edim i) 0 * γ - b (edim i) k| := by
      have h0 := congrFun (hz_smul i) 0; have hk := congrFun (hz_smul i) k
      dsimp only [Pi.smul_apply, smul_eq_mul] at h0 hk
      rw [h0, hk, show sgn i * b (edim i) 0 * γ - sgn i * b (edim i) k =
        sgn i * (b (edim i) 0 * γ - b (edim i) k) by ring, abs_mul, hsgn_abs, one_mul]
    have hmem := (gauge_shearBox_le_iff α β hT_pos (hlam_pos i) (b (edim i))).1 (hbg (edim i)).le
    have hlam_i_le : lam i ≤ (δ⁻¹) ^ 2 := (hlam_mono (Fin.le_last i)).trans hlam2_le
    refine ⟨?_, hz_abs ▸ hmem.1.trans (mul_le_mul_of_nonneg_right hlam_i_le hT_pos.le),
      (hflip α 1).symm ▸ hmem.2.1.trans (div_le_div_of_nonneg_right hlam_i_le (Real.sqrt_nonneg _)),
      (hflip β 2).symm ▸ hmem.2.2.trans (div_le_div_of_nonneg_right hlam_i_le (Real.sqrt_nonneg _))⟩
    have hmax : max |(z i 0 : ℝ) * α - z i 1| |(z i 0 : ℝ) * β - z i 2| ≤ lam 2 / Real.sqrt T := by
      rw [hflip α 1, hflip β 2]
      have hli2 := div_le_div_of_nonneg_right (hlam_mono (Fin.le_last i)) (Real.sqrt_nonneg T)
      exact max_le (hmem.2.1.trans hli2) (hmem.2.2.trans hli2)
    have hsq : c₀ ^ 2 ≤ (z i 0 : ℝ) * (lam 2 ^ 2 / T) := by
      have hbad_i := hbad (z i 0) (z i 1) (z i 2) hz0_pos.ne'
      rw [abs_of_pos (Int.cast_pos.mpr hz0_pos)] at hbad_i
      exact (pow_le_pow_left₀ hc₀.le
        (hbad_i.trans (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _))) 2).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (Int.cast_nonneg hz0_pos.le), div_pow, Real.sq_sqrt hT_pos.le])
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hsq2 : c₀ ^ 2 ≤ (z i 0 : ℝ) * ((δ⁻¹) ^ 4 / T) := hsq.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlam2_sq hT_pos.le) (Int.cast_nonneg hz0_pos.le))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 (by positivity))
      hT_pos.le).trans_eq (by rw [show (z i 0 : ℝ) * ((δ⁻¹) ^ 4 / T) * δ ^ 4 * T = (z i 0 : ℝ) *
        ((δ⁻¹ ^ 4 * δ ^ 4) * (T / T)) by ring, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 hδne),
        div_self hT_pos.ne', mul_one, mul_one])

private lemma exists_perm_independent_extension {u w : Fin 3 → (Fin 3 → ℝ)}
    (hu : LinearIndependent ℝ u) (hw : LinearIndependent ℝ w) :
    ∃ σ : Equiv.Perm (Fin 3), LinearIndependent ℝ ![u 1, u 2, w (σ 0)] ∧
      LinearIndependent ℝ ![u 2, w (σ 0), w (σ 1)] := by
  have hpick (x₀ x₁ : Fin 3 → ℝ) (hx : LinearIndependent ℝ ![x₀, x₁]) :
      ∃ i : Fin 3, w i ∉ Submodule.span ℝ {x₀, x₁} ∧ LinearIndependent ℝ ![x₀, x₁, w i] := by
    have hnot : ∃ i : Fin 3, w i ∉ Submodule.span ℝ {x₀, x₁} := by
      by_contra! hall
      have hfr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = 3 := by
        rw [finrank_span_eq_card hw, Fintype.card_fin]
      have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({x₀, x₁} : Set (Fin 3 → ℝ))) ≤ 2 :=
        (finrank_span_le_card _).trans (by
          simp only [Set.toFinset_insert, Set.toFinset_singleton]
          exact (Finset.card_insert_le _ _).trans (by simp))
      have hmono := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall))
      omega
    obtain ⟨i, hi⟩ := hnot
    have his : w i ∉ Submodule.span ℝ (Set.range ![x₀, x₁]) := by
      rwa [show Set.range ![x₀, x₁] = {x₀, x₁} by ext v; simp [or_comm]]
    exact ⟨i, hi, by convert hx.finSnoc his; ext j; fin_cases j <;> rfl⟩
  obtain ⟨a, _, ha_li⟩ := hpick (u 1) (u 2) (by
    convert hu.comp (Fin.succ : Fin 2 → Fin 3) (@Fin.succ_injective 2); ext j; fin_cases j <;> rfl)
  obtain ⟨b, hb_not, hb_li⟩ := hpick (u 2) (w a) (by
    convert ha_li.comp (Fin.succ : Fin 2 → Fin 3) (@Fin.succ_injective 2)
    ext j; fin_cases j <;> rfl)
  have hba : b ≠ a := by rintro rfl; exact hb_not (Submodule.subset_span (by simp))
  exact ⟨{ toFun := ![a, b, -(a + b)]
           invFun := fun i ↦ if i = a then 0 else if i = b then 1 else 2
           left_inv := fun i ↦ by fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all +decide
           right_inv := fun i ↦ by
             fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all +decide },
    ha_li, hb_li⟩

/-- Forward direction of the approximation-sequence characterization: every simultaneously badly
approximable pair `(α, β)` admits a sequence of positive-denominator integer triples
`(q_n, r_n, s_n)` satisfying `(1.1)`, `(1.2)`, `(1.3)`, and `(1.4)`. -/
theorem exists_seq_of_isSimultaneouslyBadlyApproximable {α β : ℝ}
    (h : IsSimultaneouslyBadlyApproximable α β) :
    ∃ q r s : ℕ → ℤ, (∀ n, 0 < q n) ∧ HasApproxErrorBound α β q r s ∧
      HasBoundedRatio q ∧ HasGeometricGrowth q ∧ HasNonzeroTripleDet q r s := by
  classical
  obtain ⟨c₀, hc₀, hbad⟩ := bad2_abs_of_ne_zero h; set δ := min 1 c₀
  set A : ℝ := c₀ ^ 2 * δ ^ 4; set B : ℝ := (δ⁻¹) ^ 2; set T₀ : ℝ := (δ⁻¹) ^ 3 + 1
  have hδ_pos : 0 < δ := lt_min zero_lt_one hc₀
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hT₀_pos : 0 < T₀ := by positivity
  let Good (m : ℕ) : Type := { z : Fin 3 → (Fin 3 → ℤ) //
    LinearIndependent ℝ (fun i j ↦ (z i j : ℝ)) ∧ ∀ i : Fin 3,
      A * (2 ^ m * T₀) ≤ (z i 0 : ℝ) ∧ (z i 0 : ℝ) ≤ B * (2 ^ m * T₀) ∧
      |(z i 0 : ℝ) * α - z i 1| ≤ B / Real.sqrt (2 ^ m * T₀) ∧
      |(z i 0 : ℝ) * β - z i 2| ≤ B / Real.sqrt (2 ^ m * T₀) }
  let mkGood (m : ℕ) : Good m :=
    let hex := exists_independent_approx_triples_at_scale hc₀ hbad
      (le_mul_of_one_le_left hT₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let realVec (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun j ↦ (v j : ℝ)
  let stepFn (m : ℕ) (cur : Good m) : { nxt : Good (m + 1) //
      LinearIndependent ℝ ![realVec (cur.1 1), realVec (cur.1 2), realVec (nxt.1 0)] ∧
      LinearIndependent ℝ ![realVec (cur.1 2), realVec (nxt.1 0), realVec (nxt.1 1)] } :=
    let w := mkGood (m + 1); let hσ := exists_perm_independent_extension cur.2.1 w.2.1
    let σ := Classical.choose hσ
    ⟨⟨fun i ↦ w.1 (σ i), w.2.1.comp σ σ.injective, fun i ↦ w.2.2 (σ i)⟩,
      (Classical.choose_spec hσ).1, (Classical.choose_spec hσ).2⟩
  let seqBlock : ∀ m : ℕ, Good m := Nat.rec (mkGood 0) (fun m cur ↦ (stepFn m cur).1)
  let idxFin (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by omega)⟩
  let q : ℕ → ℤ := fun n ↦ (seqBlock (n / 3)).1 (idxFin n) 0
  let r : ℕ → ℤ := fun n ↦ (seqBlock (n / 3)).1 (idxFin n) 1
  let s : ℕ → ℤ := fun n ↦ (seqBlock (n / 3)).1 (idxFin n) 2
  have hTm_pos (m : ℕ) : (0 : ℝ) < 2 ^ m * T₀ := by positivity
  have hq_bounds : ∀ n : ℕ, A * (2 ^ (n / 3) * T₀) ≤ (q n : ℝ) ∧
      (q n : ℝ) ≤ B * (2 ^ (n / 3) * T₀) ∧
      |(q n : ℝ) * α - r n| ≤ B / Real.sqrt (2 ^ (n / 3) * T₀) ∧
      |(q n : ℝ) * β - s n| ≤ B / Real.sqrt (2 ^ (n / 3) * T₀) :=
    fun n ↦ (seqBlock (n / 3)).2.2 (idxFin n)
  refine ⟨q, r, s, fun n ↦ by exact_mod_cast
      (mul_pos hA_pos (hTm_pos (n / 3))).trans_le (hq_bounds n).1, ?_, ?_, ?_, ?_⟩
  · refine ⟨B * Real.sqrt B, by positivity, fun n ↦ ?_⟩
    have hsqrt_le : Real.sqrt (q n : ℝ) ≤ Real.sqrt B * Real.sqrt (2 ^ (n / 3) * T₀) := by
      rw [← Real.sqrt_mul hB_pos.le]; exact Real.sqrt_le_sqrt (hq_bounds n).2.1
    have hmul (e : ℝ) (he : |e| ≤ B / Real.sqrt (2 ^ (n / 3) * T₀)) :
        (q n : ℝ) ^ (1 / 2 : ℝ) * |e| ≤ B * Real.sqrt B := by
      have hst : 0 < Real.sqrt (2 ^ (n / 3) * T₀) := Real.sqrt_pos.mpr (hTm_pos (n / 3))
      rw [← Real.sqrt_eq_rpow]
      exact (mul_le_mul hsqrt_le he (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
    exact ⟨hmul _ (hq_bounds n).2.2.1, hmul _ (hq_bounds n).2.2.2⟩
  · refine ⟨A / B, 2 * B / A, by positivity, ?_, fun n ↦ ?_⟩
    · rw [div_le_div_iff₀ hB_pos hA_pos]
      have h0 := (mkGood 0).2.2 0; have hAB : A ≤ B := le_of_mul_le_mul_right (by linarith) hT₀_pos
      nlinarith [mul_self_nonneg B, mul_self_nonneg A]
    · have hTn := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : n / 3 ≤ (n + 1) / 3)) hT₀_pos.le
      have hTn2 : (2 : ℝ) ^ ((n + 1) / 3) * T₀ ≤ 2 * (2 ^ (n / 3) * T₀) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (by omega : (n + 1) / 3 ≤ n / 3 + 1)) hT₀_pos.le).trans_eq (by rw [pow_succ]; ring)
      refine ⟨(mul_le_mul_of_nonneg_left (hq_bounds n).2.1 (by positivity)).trans_eq
          (by field_simp) |>.trans (mul_le_mul_of_nonneg_left hTn hA_pos.le) |>.trans
            (hq_bounds (n + 1)).1,
        (hq_bounds (n + 1)).2.1.trans (mul_le_mul_of_nonneg_left hTn2 hB_pos.le) |>.trans_eq
          (by field_simp) |>.trans (mul_le_mul_of_nonneg_left (hq_bounds n).1 (by positivity))⟩
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * B / A) (by norm_num : (1 : ℝ) < 2)
    refine ⟨3 * (k + 1), 2, by omega, by norm_num, fun n ↦ ?_⟩
    have hbnk := hq_bounds (n + 3 * (k + 1))
    rw [show (n + 3 * (k + 1)) / 3 = n / 3 + (k + 1) by omega] at hbnk
    have hpow2 : 2 * B ≤ A * 2 ^ (k + 1) := by
      have hk1 := hk.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k))
      rw [div_lt_iff₀ hA_pos, Nat.succ_eq_add_one] at hk1; linarith
    exact (by linarith [(hq_bounds n).2.1] : (2 : ℝ) * q n ≤ (2 * B) * (2 ^ (n / 3) * T₀)).trans <|
      (mul_le_mul_of_nonneg_right hpow2 (hTm_pos (n / 3)).le).trans_eq
        (by rw [pow_add (2 : ℝ) (n / 3) (k + 1)]; ring) |>.trans hbnk.1
  · intro n hn
    suffices hne : ((tripleDet q r s n : ℤ) : ℝ) ≠ 0 from Int.cast_ne_zero.mp hne
    have hmap := (Int.castRingHom ℝ).map_det (tripleMatrix q r s n)
    simp only [tripleDet_def, Int.coe_castRingHom] at hmap ⊢
    rw [hmap, ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
    let rowVec (k : ℕ) : Fin 3 → ℝ := realVec ((seqBlock (k / 3)).1 (idxFin k))
    have hrow_eq' : ((Int.castRingHom ℝ).mapMatrix (tripleMatrix q r s n)).row =
        fun i : Fin 3 ↦ rowVec (n - (i : ℕ)) := by
      ext i j; fin_cases j <;> simp [Matrix.row, RingHom.mapMatrix_apply, rowVec, realVec, q, r, s]
    have htri_li (d₀ d₁ d₂ : ℕ) (r₀ r₁ r₂ : Fin 3)
        (hli : LinearIndependent ℝ ![realVec ((seqBlock d₂).1 r₂),
          realVec ((seqBlock d₁).1 r₁), realVec ((seqBlock d₀).1 r₀)])
        (hd₀ : n / 3 = d₀) (hr₀ : n % 3 = (r₀ : ℕ)) (hd₁ : (n - 1) / 3 = d₁)
        (hr₁ : (n - 1) % 3 = (r₁ : ℕ)) (hd₂ : (n - 2) / 3 = d₂) (hr₂ : (n - 2) % 3 = (r₂ : ℕ)) :
        LinearIndependent ℝ (fun i : Fin 3 ↦ rowVec (n - (i : ℕ))) := by
      have hfun : (fun i : Fin 3 ↦ rowVec (n - (i : ℕ))) = ![realVec ((seqBlock d₀).1 r₀),
          realVec ((seqBlock d₁).1 r₁), realVec ((seqBlock d₂).1 r₂)] := by
        funext i; fin_cases i <;> dsimp [rowVec]
        · rw [hd₀, show idxFin n = r₀ from Fin.ext hr₀]
        · rw [hd₁, show idxFin (n - 1) = r₁ from Fin.ext hr₁]
        · rw [hd₂, show idxFin (n - 2) = r₂ from Fin.ext hr₂]
      rw [hfun]; convert hli.comp (Equiv.swap (0 : Fin 3) 2) (Equiv.injective _) using 1
      funext i; fin_cases i <;> rfl
    rw [hrow_eq']; have hdiv_mod := Nat.div_add_mod n 3
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm0 | hm1 | hm2
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n / 3 ≠ 0)
      have hn_eq : n = 3 * (m + 1) := by rw [Nat.succ_eq_add_one] at hm_eq; omega
      exact htri_li (m + 1) m m 0 2 1 (stepFn m (seqBlock m)).2.1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n / 3 ≠ 0)
      have hn_eq : n = 3 * (m + 1) + 1 := by rw [Nat.succ_eq_add_one] at hm_eq; omega
      exact htri_li (m + 1) (m + 1) m 1 0 2 (stepFn m (seqBlock m)).2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hn_eq : n = 3 * (n / 3) + 2 := by omega
      exact htri_li (n / 3) (n / 3) (n / 3) 2 1 0
        (by convert (seqBlock (n / 3)).2.1 using 1; ext i; fin_cases i <;> rfl)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 3. Converse direction from sequence properties to `(Bad2)` -/

private def queryTripleMatrix (q r s : ℕ → ℤ) (q' r' s' : ℤ) (a b : ℕ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q' | 0, 1 => r' | 0, 2 => s'
    | 1, 0 => q a | 1, 1 => r a | 1, 2 => s a
    | 2, 0 => q b | 2, 1 => r b | 2, 2 => s b

private lemma exists_independent_pair_of_tripleDet_ne_zero {q r s : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hdet : tripleDet q r s n ≠ 0) {q' r' s' : ℤ} (hq' : 0 < q') :
    ∃ a b : ℕ, n - 2 ≤ a ∧ a ≤ n ∧ n - 2 ≤ b ∧ b ≤ n ∧
      (queryTripleMatrix q r s q' r' s' a b).det ≠ 0 := by
  let v : Fin 3 → (Fin 3 → ℝ) := fun i j ↦ match j with
    | 0 => (q (n - (i : ℕ)) : ℝ) | 1 => (r (n - (i : ℕ)) : ℝ) | 2 => (s (n - (i : ℕ)) : ℝ)
  have hM_ne : (Matrix.of v).det ≠ 0 := by
    have heq : Matrix.of v = (tripleMatrix q r s n).map (Int.castRingHom ℝ) := by
      ext i j; fin_cases j <;> simp [v]
    have hmap := (Int.castRingHom ℝ).map_det (tripleMatrix q r s n)
    simp only [tripleDet_def, Int.coe_castRingHom] at hdet hmap
    rw [heq]; change ((Int.castRingHom ℝ).mapMatrix (tripleMatrix q r s n)).det ≠ 0
    rw [← hmap]; exact_mod_cast hdet
  have hv_li : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero hM_ne
  let bv := basisOfLinearIndependentOfCardEqFinrank' v hv_li (by simp)
  have hbv : ⇑bv = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hv_li _
  let w : Fin 3 → ℝ := fun j ↦ match j with | 0 => (q' : ℝ) | 1 => (r' : ℝ) | 2 => (s' : ℝ)
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have hq0 := congrFun h0 (0 : Fin 3); simp only [w, Pi.zero_apply] at hq0
    linarith [Int.cast_pos (R := ℝ).mpr hq']
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, bv.repr w k ≠ 0 := by
    by_contra! hall; apply hw0; rw [← bv.sum_repr w]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  let a := n - ((k + 1 : Fin 3) : ℕ); let b := n - ((k + 2 : Fin 3) : ℕ)
  refine ⟨a, b, by omega, Nat.sub_le _ _, by omega, Nat.sub_le _ _, ?_⟩
  have hli_rows : LinearIndependent ℝ ![w, v (k + 1), v (k + 2)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hrep (j : Fin 3) : g 0 * bv.repr w j + g 1 * (if k + 1 = j then 1 else 0) +
        g 2 * (if k + 2 = j then 1 else 0) = 0 := by
      simpa [Fin.sum_univ_three, ← hbv, bv.repr_self, Finsupp.single_apply, add_assoc] using
        congrArg (fun x ↦ bv.repr x j) hg
    have h0 : g 0 = 0 := (mul_eq_zero.mp (by
      simpa [show k + 1 ≠ k by fin_cases k <;> decide,
        show k + 2 ≠ k by fin_cases k <;> decide] using hrep k)).resolve_right hk
    have h1 : g 1 = 0 := by
      simpa [h0, show k + 1 ≠ k + 2 by fin_cases k <;> decide] using hrep (k + 1)
    have h2 : g 2 = 0 := by
      simpa [h0, show k + 2 ≠ k + 1 by fin_cases k <;> decide] using hrep (k + 2)
    intro i; fin_cases i <;> assumption
  have hcast : ((queryTripleMatrix q r s q' r' s' a b).det : ℝ) ≠ 0 := by
    have heq : (Int.castRingHom ℝ).mapMatrix (queryTripleMatrix q r s q' r' s' a b) =
        Matrix.of ![w, v (k + 1), v (k + 2)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [queryTripleMatrix, w, v, a, b]
    have hmap := (Int.castRingHom ℝ).map_det (queryTripleMatrix q r s q' r' s' a b)
    simp only [Int.coe_castRingHom] at hmap
    rw [hmap, heq, ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
    exact hli_rows
  exact_mod_cast hcast

private lemma one_le_query_det_bound {α β C_err A B : ℝ} {q r s : ℕ → ℤ}
    (hq : ∀ n, 0 < q n) (hC : 0 ≤ C_err) (hA : 0 < A) (hAB : A ≤ B)
    (herr : ∀ n : ℕ, (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C_err ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C_err)
    (hwin : ∀ n m : ℕ, 2 ≤ n → n - 2 ≤ m → m ≤ n + 1 →
      A * q (n - 2) ≤ q m ∧ (q m : ℝ) ≤ B * q (n - 2))
    {n : ℕ} (hn : 2 ≤ n) (hdet_n : tripleDet q r s n ≠ 0) {q' r' s' : ℤ} (hq' : 0 < q') :
    let q_lo := (A / B) * (q n : ℝ); let q_hi := (B / A) * (q n : ℝ)
    (1 : ℝ) ≤ (q' : ℝ) * (2 * C_err ^ 2 / q_lo) +
      (|(q' : ℝ) * α - r'| + |(q' : ℝ) * β - s'|) * (2 * q_hi * C_err / Real.sqrt q_lo) := by
  intro q_lo q_hi
  have hB : 0 < B := hA.trans_le hAB; have hqn_pos : (0 : ℝ) < q n := Int.cast_pos.mpr (hq n)
  have hlo : 0 < q_lo := mul_pos (div_pos hA hB) hqn_pos; have hsq_lo := Real.sqrt_pos.mpr hlo
  obtain ⟨a, b, ha_lo, _, hb_lo, _, hD_ne⟩ :=
    exists_independent_pair_of_tripleDet_ne_zero hn hdet_n hq'
  have hwn := hwin n n hn (by omega) (by omega)
  have hbd_q (t : ℕ) (ht_lo : n - 2 ≤ t) (ht_hi : t ≤ n + 1) : |(q t : ℝ)| ≤ q_hi ∧
      |(q t : ℝ) * α - r t| ≤ C_err / Real.sqrt q_lo ∧
      |(q t : ℝ) * β - s t| ≤ C_err / Real.sqrt q_lo := by
    have ht := hwin n t hn ht_lo ht_hi
    have hlo_t : q_lo ≤ q t :=
      (mul_le_mul_of_nonneg_left hwn.2 (by positivity)).trans_eq (by field_simp) |>.trans ht.1
    have hhi_t : (q t : ℝ) ≤ q_hi := ht.2.trans <|
      (by field_simp : B * q (n - 2) = (B / A) * (A * q (n - 2))) ▸
        mul_le_mul_of_nonneg_left hwn.1 (by positivity)
    have hte := abs_err_div_sqrt_of_hasApproxErrorBound hq herr t
    exact ⟨(abs_of_pos (Int.cast_pos (R := ℝ).mpr (hq t))).symm ▸ hhi_t,
      hte.1.trans (div_le_div_of_nonneg_left hC hsq_lo (Real.sqrt_le_sqrt hlo_t)),
      hte.2.trans (div_le_div_of_nonneg_left hC hsq_lo (Real.sqrt_le_sqrt hlo_t))⟩
  obtain ⟨hqa_abs, ha1, ha2⟩ := hbd_q a ha_lo (by omega)
  obtain ⟨hqb_abs, hb1, hb2⟩ := hbd_q b hb_lo (by omega)
  have heq : ((queryTripleMatrix q r s q' r' s' a b).det : ℝ) =
      (q' : ℝ) * (((q a : ℝ) * α - r a) * ((q b : ℝ) * β - s b) -
        ((q a : ℝ) * β - s a) * ((q b : ℝ) * α - r b)) -
      ((q' : ℝ) * α - r') * ((q a : ℝ) * ((q b : ℝ) * β - s b) - ((q a : ℝ) * β - s a) * q b) +
      ((q' : ℝ) * β - s') * ((q a : ℝ) * ((q b : ℝ) * α - r b) - ((q a : ℝ) * α - r a) * q b) := by
    have hmap := (Int.castRingHom ℝ).map_det (queryTripleMatrix q r s q' r' s' a b)
    simp only [Int.coe_castRingHom] at hmap; rw [hmap, Matrix.det_fin_three]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      queryTripleMatrix, Matrix.of_apply]; ring
  have hm (x y : ℝ) (hx : |x| ≤ C_err / Real.sqrt q_lo) (hy : |y| ≤ C_err / Real.sqrt q_lo) :
      |x * y| ≤ C_err ^ 2 / q_lo := (abs_mul x y).symm ▸
    (mul_le_mul hx hy (abs_nonneg _) (div_nonneg hC hsq_lo.le)).trans_eq
      (by rw [div_mul_div_comm, Real.mul_self_sqrt hlo.le, sq])
  have h1 : |((q a : ℝ) * α - r a) * ((q b : ℝ) * β - s b) -
      ((q a : ℝ) * β - s a) * ((q b : ℝ) * α - r b)| ≤ 2 * C_err ^ 2 / q_lo := by
    grw [abs_sub]; exact (add_le_add (hm _ _ ha1 hb2) (hm _ _ ha2 hb1)).trans_eq (by ring)
  have h23 (u₁ v₂ : ℝ) (hu₁ : |u₁| ≤ C_err / Real.sqrt q_lo) (hv₂ : |v₂| ≤ C_err / Real.sqrt q_lo) :
      |(q a : ℝ) * v₂ - u₁ * (q b : ℝ)| ≤ 2 * q_hi * C_err / Real.sqrt q_lo := by
    have hL : |(q a : ℝ) * v₂| ≤ q_hi * C_err / Real.sqrt q_lo := by
      rw [abs_mul, show q_hi * C_err / Real.sqrt q_lo = q_hi * (C_err / Real.sqrt q_lo) by ring]
      exact mul_le_mul hqa_abs hv₂ (abs_nonneg _) ((abs_nonneg _).trans hqa_abs)
    have hR : |u₁ * (q b : ℝ)| ≤ q_hi * C_err / Real.sqrt q_lo := by
      rw [abs_mul, show q_hi * C_err / Real.sqrt q_lo = (C_err / Real.sqrt q_lo) * q_hi by ring]
      exact mul_le_mul hu₁ hqb_abs (abs_nonneg _) (div_nonneg hC hsq_lo.le)
    grw [abs_sub]; exact (add_le_add hL hR).trans_eq (by ring)
  refine (by exact_mod_cast Int.one_le_abs hD_ne :
    (1 : ℝ) ≤ |((queryTripleMatrix q r s q' r' s' a b).det : ℝ)|).trans ?_
  rw [heq]
  calc |(q' : ℝ) * _ - ((q' : ℝ) * α - r') * _ + ((q' : ℝ) * β - s') * _|
      ≤ |(q' : ℝ)| * |_ * _ - _ * _| + |(q' : ℝ) * α - r'| * |_ - _| +
          |(q' : ℝ) * β - s'| * |_ - _| := by
        grw [abs_add_le, abs_sub, abs_mul, abs_mul, abs_mul]
    _ ≤ (q' : ℝ) * (2 * C_err ^ 2 / q_lo) +
          |(q' : ℝ) * α - r'| * (2 * q_hi * C_err / Real.sqrt q_lo) +
          |(q' : ℝ) * β - s'| * (2 * q_hi * C_err / Real.sqrt q_lo) := by
        rw [abs_of_pos (Int.cast_pos.mpr hq')]; gcongr
        · exact h23 _ _ ha2 hb2
        · exact h23 _ _ ha1 hb1
    _ = _ := by ring

/-- Converse direction of the approximation-sequence characterization: an unbounded-denominator
integer sequence satisfying `(1.1)`, `(1.2)`, and `(1.4)` witnesses that `(α, β)` is
simultaneously badly approximable. -/
theorem isSimultaneouslyBadlyApproximable_of_seq {α β : ℝ} {q r s : ℕ → ℤ}
    (hq : ∀ n, 0 < q n) (hunb : ¬ BddAbove (Set.range q))
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hdet : HasNonzeroTripleDet q r s) :
    IsSimultaneouslyBadlyApproximable α β := by
  classical
  obtain ⟨C_err, hC_err, herr'⟩ := herr
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hstep⟩ := hbr; have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  obtain ⟨A, B, hA, hAB, hwin⟩ := boundedRatio_window_bounds hq ⟨C₁, C₂, hC₁, hC₁₂, hstep⟩
  have hB : 0 < B := hA.trans_le hAB
  set M : ℝ := 4 * (B / A) * C_err ^ 2
  have hM : 0 < M := by positivity
  have hex_ge (R : ℝ) : ∃ n : ℕ, R ≤ (q n : ℝ) := by
    by_contra! hlt
    exact hunb ⟨⌈R⌉, by rintro _ ⟨n, rfl⟩; exact_mod_cast (hlt n).le.trans (Int.le_ceil R)⟩
  have hex_ge2 (R : ℝ) : ∃ n : ℕ, 2 ≤ n ∧ R ≤ (q n : ℝ) := by
    obtain ⟨n, hn⟩ := hex_ge (max R (max (q 0 : ℝ) (q 1 : ℝ) + 1))
    refine ⟨n, ?_, (le_max_left _ _).trans hn⟩
    by_contra! hlt; interval_cases n <;> linarith [le_max_right R (max (q 0 : ℝ) (q 1 : ℝ) + 1),
      le_max_left (q 0 : ℝ) (q 1 : ℝ), le_max_right (q 0 : ℝ) (q 1 : ℝ)]
  set K_const : ℝ := (B / A) * C₂ * M; set c_large : ℝ := 1 / (4 * K_const)
  have hc_large : 0 < c_large := by positivity
  obtain ⟨q₀_nat, hq₀_gt⟩ := exists_nat_gt (max (q 0 : ℝ) (q 1 : ℝ) / M)
  set q₀ : ℤ := (q₀_nat : ℤ) + 1
  let f : ℤ → ℝ := fun q' ↦ Real.sqrt (q' : ℝ) * max |(q' : ℝ) * α - round ((q' : ℝ) * α)|
    |(q' : ℝ) * β - round ((q' : ℝ) * β)|
  have hlo_half (n : ℕ) (q' : ℤ) (hq' : 0 < q') (hqn : M * (q' : ℝ) ≤ (q n : ℝ)) :
      4 * C_err ^ 2 * (q' : ℝ) ≤ (A / B) * (q n : ℝ) ∧
      (q' : ℝ) * (2 * C_err ^ 2 / ((A / B) * (q n : ℝ))) ≤ 1 / 2 := by
    have hq_lo : 4 * C_err ^ 2 * (q' : ℝ) ≤ (A / B) * (q n : ℝ) :=
      (by simp only [M]; field_simp : 4 * C_err ^ 2 * (q' : ℝ) = (A / B) * (M * (q' : ℝ))) ▸
        mul_le_mul_of_nonneg_left hqn (by positivity)
    exact ⟨hq_lo, (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hq_lo) (Int.cast_pos.mpr hq').le).trans_eq (by
        have hC0 : C_err ≠ 0 := hC_err.ne'; field_simp; ring)⟩
  have hf_pos (q' : ℤ) (hq' : 0 < q') : 0 < f q' := by
    set r' : ℤ := round ((q' : ℝ) * α); set s' : ℤ := round ((q' : ℝ) * β)
    have hne : |(q' : ℝ) * α - r'| ≠ 0 ∨ |(q' : ℝ) * β - s'| ≠ 0 := by
      by_contra! hzero; obtain ⟨n, hn2, hqn⟩ := hex_ge2 (M * (q' : ℝ))
      have h1 := one_le_query_det_bound hq hC_err.le hA hAB herr' hwin hn2 (hdet n hn2)
        hq' (r' := r') (s' := s')
      dsimp only at h1; rw [hzero.1, hzero.2, add_zero, zero_mul, add_zero] at h1
      linarith [(hlo_half n q' hq' hqn).2]
    exact mul_pos (Real.sqrt_pos.mpr (Int.cast_pos.mpr hq')) <| hne.elim
      (fun h1 ↦ ((abs_nonneg _).lt_of_ne' h1).trans_le (le_max_left _ _))
      (fun h2 ↦ ((abs_nonneg _).lt_of_ne' h2).trans_le (le_max_right _ _))
  have hf_large (q' : ℤ) (hq' : q₀ ≤ q') : c_large ≤ f q' := by
    have hq'_pos : 0 < q' := by omega
    set q'_R : ℝ := (q' : ℝ); have hq'_R : 0 < q'_R := Int.cast_pos.mpr hq'_pos
    have hex_n : ∃ n : ℕ, M * q'_R ≤ (q n : ℝ) := hex_ge (M * q'_R)
    let n := Nat.find hex_n; have hqn : M * q'_R ≤ (q n : ℝ) := Nat.find_spec hex_n
    have hmax01 : max (q 0 : ℝ) (q 1 : ℝ) < M * q'_R := by
      have h1 := hq₀_gt.trans_le (by exact_mod_cast (by omega : (q₀_nat : ℤ) ≤ q') :
        ((q₀_nat : ℤ) : ℝ) ≤ (q' : ℝ))
      change max (q 0 : ℝ) (q 1 : ℝ) / M < q'_R at h1; rw [div_lt_iff₀ hM] at h1; linarith
    have hn2 : 2 ≤ n := by
      by_contra! hlt; interval_cases n <;>
        linarith [le_max_left (q 0 : ℝ) (q 1 : ℝ), le_max_right (q 0 : ℝ) (q 1 : ℝ)]
    have hprev : (q (n - 1) : ℝ) < M * q'_R :=
      not_le.mp (Nat.find_min hex_n (Nat.sub_lt (by omega : 0 < Nat.find hex_n) Nat.zero_lt_one))
    have hqn_ub : (q n : ℝ) ≤ C₂ * (M * q'_R) := by
      have hstep_n := (hstep (n - 1)).2; rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep_n
      exact hstep_n.trans (mul_le_mul_of_nonneg_left hprev.le hC₂.le)
    set r' : ℤ := round (q'_R * α); set s' : ℤ := round (q'_R * β)
    have h1 := one_le_query_det_bound hq hC_err.le hA hAB herr' hwin hn2 (hdet n hn2)
      hq'_pos (r' := r') (s' := s')
    dsimp only at h1; set q_lo : ℝ := (A / B) * (q n : ℝ); set q_hi : ℝ := (B / A) * (q n : ℝ)
    obtain ⟨hq_lo_bd, hterm1⟩ := hlo_half n q' hq'_pos hqn
    have hq_hi_bd : q_hi ≤ K_const * q'_R :=
      (mul_le_mul_of_nonneg_left hqn_ub (by positivity)).trans_eq (by simp only [K_const]; ring)
    have hsq_lo_bd : 2 * C_err * Real.sqrt q'_R ≤ Real.sqrt q_lo :=
      (by rw [Real.sqrt_mul (by positivity), show (4 * C_err ^ 2 : ℝ) = (2 * C_err) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] :
        2 * C_err * Real.sqrt q'_R = Real.sqrt (4 * C_err ^ 2 * q'_R)) ▸ Real.sqrt_le_sqrt hq_lo_bd
    have hterm23 : 2 * q_hi * C_err / Real.sqrt q_lo ≤ K_const * Real.sqrt q'_R := by
      have hsq_eq : Real.sqrt q'_R * Real.sqrt q'_R = q'_R := Real.mul_self_sqrt hq'_R.le
      have hsq0 : Real.sqrt q'_R ≠ 0 := (Real.sqrt_pos.mpr hq'_R).ne'
      calc 2 * q_hi * C_err / Real.sqrt q_lo
          ≤ 2 * (K_const * q'_R) * C_err / (2 * C_err * Real.sqrt q'_R) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hsq_lo_bd
        _ = K_const * (Real.sqrt q'_R * Real.sqrt q'_R) / Real.sqrt q'_R := by
            rw [hsq_eq]; have hC0 : C_err ≠ 0 := hC_err.ne'; field_simp
        _ = K_const * Real.sqrt q'_R := by field_simp
    have hsum_err : |q'_R * α - r'| + |q'_R * β - s'| ≤ 2 * max |q'_R * α - r'| |q'_R * β - s'| :=
      by linarith [le_max_left |q'_R * α - r'| |q'_R * β - s'|,
        le_max_right |q'_R * α - r'| |q'_R * β - s'|]
    have hhalf_le : 1 / 2 ≤ 2 * K_const * f q' :=
      (by linarith : 1 / 2 ≤ (|q'_R * α - r'| + |q'_R * β - s'|) *
        (2 * q_hi * C_err / Real.sqrt q_lo)).trans <|
        (mul_le_mul hsum_err hterm23
          (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (div_nonneg hB.le hA.le) (Int.cast_nonneg (hq n).le))) hC_err.le)
            (Real.sqrt_nonneg _))
          (mul_nonneg zero_le_two ((abs_nonneg _).trans (le_max_left _ _)))).trans_eq
          (by simp only [f, q'_R]; ring)
    rw [show c_large = (1 / 2) / (2 * K_const) by simp only [c_large]; ring,
      div_le_iff₀ (by positivity)]; linarith
  let S_vals : Finset ℝ := insert c_large ((Finset.Ico (1 : ℤ) q₀).image f)
  have hc_final : 0 < S_vals.min' (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_vals, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico] at hx
    exact hx.elim (fun heq ↦ heq ▸ hc_large) (fun ⟨q', hq', heq⟩ ↦ heq ▸ hf_pos q' (by omega))
  rw [isSimultaneouslyBadlyApproximable_iff]; refine ⟨_, hc_final, fun q' r' s' hq' ↦ ?_⟩
  have hround : f q' ≤ (q' : ℝ) ^ (1 / 2 : ℝ) * max |(q' : ℝ) * α - r'| |(q' : ℝ) * β - s'| :=
    Real.sqrt_eq_rpow _ ▸ mul_le_mul_of_nonneg_left (max_le_max (round_le _ r') (round_le _ s'))
      (Real.sqrt_nonneg _)
  refine le_trans ?_ hround
  by_cases hbig : q₀ ≤ q'
  · exact (Finset.min'_le S_vals c_large (Finset.mem_insert_self _ _)).trans (hf_large q' hbig)
  · push Not at hbig
    exact Finset.min'_le S_vals (f q') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
      (Finset.mem_Ico.mpr ⟨hq', hbig⟩)))

/-! ### 4. Bounded-height three-term recurrences and finite coefficient alphabets -/

private lemma rat_num_den_le_of_div {x y : ℤ} (hy : y ≠ 0) :
    ((x : ℚ) / (y : ℚ)).num.natAbs ≤ x.natAbs ∧ ((x : ℚ) / (y : ℚ)).den ≤ y.natAbs := by
  have hdiv : (x : ℚ) / (y : ℚ) = Rat.divInt x y := Rat.intCast_div_eq_divInt x y
  refine ⟨?_, Nat.le_of_dvd (Int.natAbs_pos.mpr hy) ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hx)
        (Int.natAbs_dvd_natAbs.mpr (hdiv ▸ Rat.num_dvd x hy))
  · have hd : (((x : ℚ) / (y : ℚ)).den : ℤ) ∣ y := hdiv ▸ Rat.den_dvd x y
    simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

/-- Uniformly bounded-height three-term recurrence for `(q, r, s)`. -/
theorem exists_boundedHeight_recurrence_of_seq {α β : ℝ} {q r s : ℕ → ℤ}
    (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s)
    (hbr : HasBoundedRatio q) (hdet : HasNonzeroTripleDet q r s) :
    ∃ a b c : ℕ → ℚ, SatisfiesThreeTermRecurrence q r s a b c ∧
      ∃ H : ℕ, ∀ n ≥ 3, (a n).num.natAbs ≤ H ∧ (a n).den ≤ H ∧
        (b n).num.natAbs ≤ H ∧ (b n).den ≤ H ∧ (c n).num.natAbs ≤ H ∧ (c n).den ≤ H := by
  let coeff (i : Fin 3) (m : ℕ) : ℚ := if 3 ≤ m then
    (((tripleMatrix q r s (m - 1))ᵀ.cramer ![q m, r m, s m] i : ℤ) : ℚ) /
      (tripleDet q r s (m - 1) : ℚ) else 0
  refine ⟨coeff 0, coeff 1, coeff 2, fun n hn ↦ ?_, ?_⟩
  · have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hΔ_ne : (tripleDet q r s n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hdet n hn)
    have hcramer := Matrix.mulVec_cramer (tripleMatrix q r s n)ᵀ ![q (n + 1), r (n + 1), s (n + 1)]
    rw [Matrix.det_transpose] at hcramer
    have hsolve (j : Fin 3) : (![q (n + 1), r (n + 1), s (n + 1)] j : ℚ) =
        coeff 0 (n + 1) * (tripleMatrix q r s n 0 j : ℚ) +
        coeff 1 (n + 1) * (tripleMatrix q r s n 1 j : ℚ) +
        coeff 2 (n + 1) * (tripleMatrix q r s n 2 j : ℚ) := by
      have hj := congrArg (Int.cast : ℤ → ℚ) (congrFun hcramer j)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at hj
      simp only [coeff, (by omega : 3 ≤ n + 1), ite_true, hsub]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← mul_div_right_comm,
        ← add_div, ← add_div, eq_div_iff hΔ_ne]
      exact (mul_comm _ (tripleDet q r s n : ℚ)).trans (by rw [tripleDet_def, ← hj]; ring)
    exact ⟨by simpa [tripleMatrix] using hsolve 0, by simpa [tripleMatrix] using hsolve 1,
      by simpa [tripleMatrix] using hsolve 2⟩
  · obtain ⟨C_Δ, -, hΔ⟩ := exists_bound_abs_tripleDet hq herr hbr hdet
    obtain ⟨C_err, hC_err, herr'⟩ := herr; obtain ⟨A, B, hA, -, hwin⟩ :=
      boundedRatio_window_bounds hq hbr
    set C_u : ℝ := 6 * B * C_err ^ 2 / A; set H : ℕ := Nat.ceil (max C_Δ C_u)
    have hnat_abs_cast (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_abs (R := ℝ), Int.abs_eq_natAbs, Int.cast_natCast]
    refine ⟨H, fun m hm ↦ ?_⟩
    set n := m - 1; have hn2 : 2 ≤ n := by omega
    have hΔ_ne : tripleDet q r s n ≠ 0 := hdet n hn2
    have hΔ_bd : (tripleDet q r s n).natAbs ≤ H := by
      have h1 : ((tripleDet q r s n).natAbs : ℝ) ≤ max C_Δ C_u :=
        (hnat_abs_cast _).trans_le ((hΔ n hn2).2.trans (le_max_left _ _))
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hu_bd (i : Fin 3) : ((tripleMatrix q r s n)ᵀ.cramer ![q m, r m, s m] i).natAbs ≤ H := by
      have hcr := Matrix.cramer_transpose_apply (tripleMatrix q r s n) ![q m, r m, s m] i
      let k : Fin 3 → ℕ := Function.update (fun j : Fin 3 ↦ n - (j : ℕ)) i m
      have hcast : (((tripleMatrix q r s n)ᵀ.cramer ![q m, r m, s m] i : ℤ) : ℝ) =
          (Matrix.of fun r_idx c_idx : Fin 3 ↦ match c_idx with
            | 0 => (q (k r_idx) : ℝ) | 1 => (r (k r_idx) : ℝ) | 2 => (s (k r_idx) : ℝ)).det := by
        have hmap :=
          (Int.castRingHom ℝ).map_det ((tripleMatrix q r s n).updateRow i ![q m, r m, s m])
        simp only [Int.coe_castRingHom] at hmap; rw [hcr, hmap]; congr 1; ext r_idx c_idx
        by_cases hr : r_idx = i <;> fin_cases c_idx <;> simp [k, hr, Matrix.updateRow_apply]
      have hk_bd (j : Fin 3) : A * q (n - 2) ≤ q (k j) ∧ (q (k j) : ℝ) ≤ B * q (n - 2) := by
        by_cases hj : j = i
        · subst hj; simp only [k, Function.update_self]; exact hwin n m hn2 (by omega) (by omega)
        · simp only [k, Function.update_of_ne hj]
          exact hwin n (n - (j : ℕ)) hn2 (by omega) (by omega)
      have hnat : (((tripleMatrix q r s n)ᵀ.cramer ![q m, r m, s m] i).natAbs : ℝ) ≤
          max C_Δ C_u := (hnat_abs_cast _).trans_le ((hcast ▸ abs_det_triple_le_of_bounds hq
            hC_err.le hA (Int.cast_pos.mpr (hq (n - 2))) herr' k hk_bd).trans (le_max_right _ _))
      exact_mod_cast hnat.trans (Nat.le_ceil _)
    have hbd (i : Fin 3) := rat_num_den_le_of_div hΔ_ne
      (x := (tripleMatrix q r s n)ᵀ.cramer ![q m, r m, s m] i)
    simp only [coeff, hm, ite_true]
    exact ⟨(hbd 0).1.trans (hu_bd 0), (hbd 0).2.trans hΔ_bd, (hbd 1).1.trans (hu_bd 1),
      (hbd 1).2.trans hΔ_bd, (hbd 2).1.trans (hu_bd 2), (hbd 2).2.trans hΔ_bd⟩

/-- Finiteness of the range of bounded-height rational coefficient triples `(a_n, b_n, c_n)`. -/
theorem finite_range_coeffWord_of_boundedHeight {a b c : ℕ → ℚ}
    (hH : ∃ H : ℕ, ∀ n ≥ 3, (a n).num.natAbs ≤ H ∧ (a n).den ≤ H ∧
      (b n).num.natAbs ≤ H ∧ (b n).den ≤ H ∧ (c n).num.natAbs ≤ H ∧ (c n).den ≤ H) :
    (Set.range (fun n : ℕ ↦ (a (n + 3), b (n + 3), c (n + 3)))).Finite := by
  obtain ⟨H, hH⟩ := hH
  let S : Set ℚ :=
    (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ)) '' (Set.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Set.Icc 0 H)
  have hS : S.Finite := ((Set.finite_Icc (-(H : ℤ)) (H : ℤ)).prod (Set.finite_Icc 0 H)).image _
  have hmem (x : ℚ) (hx1 : x.num.natAbs ≤ H) (hx2 : x.den ≤ H) : x ∈ S :=
    ⟨(x.num, x.den), ⟨⟨by have := Int.natAbs_eq x.num; omega,
      by have := Int.natAbs_eq x.num; omega⟩, Nat.zero_le _, hx2⟩, Rat.num_div_den x⟩
  refine (hS.prod (hS.prod hS)).subset ?_; rintro _ ⟨n, rfl⟩; have hn := hH (n + 3) (by omega)
  exact ⟨hmem _ hn.1 hn.2.1, hmem _ hn.2.2.1 hn.2.2.2.1, hmem _ hn.2.2.2.2.1 hn.2.2.2.2.2⟩

end Papers.arxiv_2402_08850
