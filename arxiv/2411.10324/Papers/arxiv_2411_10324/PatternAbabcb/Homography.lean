module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import PaperLib.Algebra.Polynomial.RealCubic

import PaperLib.Algebra.Polynomial.SturmInterval

/-!
# Homography Coefficients, Sylvester Resultants, and Fixed-Point Elimination for `ababcb`

Exact homography coefficients, fixed-point and Vieta relations, Möbius derivative formula,
general `3 × 3`, `4 × 4`, and `5 × 5` Sylvester resultant theorems, resultant eliminations modulo
the characteristic polynomial `ababcbCp64`, and the fixed-point cubic `ababcbFixedPtK` for the
asymmetric `ababcb` pattern, all proved under standard Lean axioms.

## Source correspondence

`asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`),
`\eqref{eq:expressions for abcd}` and Steps 1–2 and 4 (lines 53–69, 110–248, 296–314).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

/-! ### Homography coefficients, fixed points, Vieta relations, and derivative -/

section HomographyFixedPoints

/-- Coefficient `a(r, λ)` in the `ababcb` position homography `f(x) = (a x + b)/(c x + d)`. -/
noncomputable def ababcbA (r lam : ℝ) : ℝ :=
  -64 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 1024 * r ^ 6
theorem ababcbA_def : ababcbA = fun r lam : ℝ ↦
    -64 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 1024 * r ^ 6 := by rfl
@[simp, grind =] theorem ababcbA_apply (r lam : ℝ) : ababcbA r lam =
    -64 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 1024 * r ^ 6 := by rfl

/-- Coefficient `b(r, λ)` in the `ababcb` position homography `f(x) = (a x + b)/(c x + d)`. -/
noncomputable def ababcbB (r lam : ℝ) : ℝ :=
  256 * r ^ 2 * (r ^ 2 - 6 * r + 1) * lam ^ 2 -
    4 * r ^ 2 * (r - 1) ^ 2 * (r - 3) ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam +
    64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5)
theorem ababcbB_def : ababcbB = fun r lam : ℝ ↦
    256 * r ^ 2 * (r ^ 2 - 6 * r + 1) * lam ^ 2 -
      4 * r ^ 2 * (r - 1) ^ 2 * (r - 3) ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam +
      64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5) := by rfl
@[simp, grind =] theorem ababcbB_apply (r lam : ℝ) : ababcbB r lam =
    256 * r ^ 2 * (r ^ 2 - 6 * r + 1) * lam ^ 2 -
      4 * r ^ 2 * (r - 1) ^ 2 * (r - 3) ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam +
      64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5) := by rfl

/-- Coefficient `c(r, λ)` in the `ababcb` position homography `f(x) = (a x + b)/(c x + d)`. -/
noncomputable def ababcbC (r lam : ℝ) : ℝ :=
  16 * (r - 1) ^ 2 * (r + 1) ^ 2 * (r ^ 2 - 10 * r + 1) * lam
theorem ababcbC_def : ababcbC = fun r lam : ℝ ↦
    16 * (r - 1) ^ 2 * (r + 1) ^ 2 * (r ^ 2 - 10 * r + 1) * lam := by rfl
@[simp, grind =] theorem ababcbC_apply (r lam : ℝ) : ababcbC r lam =
    16 * (r - 1) ^ 2 * (r + 1) ^ 2 * (r ^ 2 - 10 * r + 1) * lam := by rfl

/-- Coefficient `d(r, λ)` in the `ababcb` position homography `f(x) = (a x + b)/(c x + d)`. -/
noncomputable def ababcbD (r lam : ℝ) : ℝ :=
  -64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam ^ 2 +
    (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
      594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9) * lam
theorem ababcbD_def : ababcbD = fun r lam : ℝ ↦
    -64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam ^ 2 +
      (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
        594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9) * lam := by rfl
@[simp, grind =] theorem ababcbD_apply (r lam : ℝ) : ababcbD r lam =
    -64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam ^ 2 +
      (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
        594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9) * lam := by rfl

/-- Fixed-point quadratic discriminant `(a - d)^2 + 4 b c` for `ababcb`. -/
noncomputable def ababcbDiscF (r lam : ℝ) : ℝ :=
  (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam
theorem ababcbDiscF_def : ababcbDiscF = fun r lam : ℝ ↦
    (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam := by rfl
@[simp, grind =] theorem ababcbDiscF_apply (r lam : ℝ) : ababcbDiscF r lam =
    (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam := by rfl

/-- Positive-branch fixed point `x_+ = (a - d + √Δ) / (2 c)` of the homography `f`. -/
noncomputable def ababcbFixedPtPlus (r lam : ℝ) : ℝ :=
  (ababcbA r lam - ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) / (2 * ababcbC r lam)
theorem ababcbFixedPtPlus_def : ababcbFixedPtPlus = fun r lam : ℝ ↦
    (ababcbA r lam - ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) /
      (2 * ababcbC r lam) := by rfl
@[simp, grind =] theorem ababcbFixedPtPlus_apply (r lam : ℝ) : ababcbFixedPtPlus r lam =
    (ababcbA r lam - ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) /
      (2 * ababcbC r lam) := by rfl

/-- Negative-branch fixed point `x_- = (a - d - √Δ) / (2 c)` of the homography `f`. -/
noncomputable def ababcbFixedPtMinus (r lam : ℝ) : ℝ :=
  (ababcbA r lam - ababcbD r lam - Real.sqrt (ababcbDiscF r lam)) / (2 * ababcbC r lam)
theorem ababcbFixedPtMinus_def : ababcbFixedPtMinus = fun r lam : ℝ ↦
    (ababcbA r lam - ababcbD r lam - Real.sqrt (ababcbDiscF r lam)) /
      (2 * ababcbC r lam) := by rfl
@[simp, grind =] theorem ababcbFixedPtMinus_apply (r lam : ℝ) : ababcbFixedPtMinus r lam =
    (ababcbA r lam - ababcbD r lam - Real.sqrt (ababcbDiscF r lam)) /
      (2 * ababcbC r lam) := by rfl

/-- Position homography `f(x) = (a x + b) / (c x + d)` for the `ababcb` pattern. -/
noncomputable def ababcbFixedPtMap (r lam x : ℝ) : ℝ :=
  (ababcbA r lam * x + ababcbB r lam) / (ababcbC r lam * x + ababcbD r lam)
theorem ababcbFixedPtMap_def : ababcbFixedPtMap = fun r lam x : ℝ ↦
    (ababcbA r lam * x + ababcbB r lam) / (ababcbC r lam * x + ababcbD r lam) := by rfl
@[simp, grind =] theorem ababcbFixedPtMap_apply (r lam x : ℝ) : ababcbFixedPtMap r lam x =
    (ababcbA r lam * x + ababcbB r lam) / (ababcbC r lam * x + ababcbD r lam) := by rfl

/-- Fixed-point characterization `f(x) = x ↔ c x^2 + (d - a) x - b = 0`. -/
theorem ababcbFixedPtMap_eq_self_iff {r lam x : ℝ}
    (hden : ababcbC r lam * x + ababcbD r lam ≠ 0) :
    ababcbFixedPtMap r lam x = x ↔
      ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam = 0 := by
  rw [ababcbFixedPtMap_apply, div_eq_iff hden]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Quadratic solution characterization when `c ≠ 0` and `0 ≤ ababcbDiscF r lam`. -/
theorem ababcbFixedPt_quad_eq_zero_iff {r lam x : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam = 0 ↔
      x = ababcbFixedPtPlus r lam ∨ x = ababcbFixedPtMinus r lam := by
  have hs : Real.sqrt (ababcbDiscF r lam) ^ 2 =
      (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam := by
    simpa [ababcbDiscF_apply] using Real.sq_sqrt hΔ
  have hfac : 4 * ababcbC r lam *
        (ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam) =
      (2 * ababcbC r lam * x - (ababcbA r lam - ababcbD r lam) -
          Real.sqrt (ababcbDiscF r lam)) *
        (2 * ababcbC r lam * x - (ababcbA r lam - ababcbD r lam) +
          Real.sqrt (ababcbDiscF r lam)) := by linear_combination hs
  have h4c : 4 * ababcbC r lam ≠ 0 := mul_ne_zero (by norm_num) hc
  have h2c : 2 * ababcbC r lam ≠ 0 := mul_ne_zero two_ne_zero hc
  rw [← mul_eq_zero_iff_left h4c, hfac, mul_eq_zero]
  simp only [ababcbFixedPtPlus_apply, ababcbFixedPtMinus_apply]
  constructor
  · rintro (h | h)
    · exact Or.inl ((eq_div_iff h2c).mpr (by linear_combination h))
    · exact Or.inr ((eq_div_iff h2c).mpr (by linear_combination h))
  · rintro (rfl | rfl)
    · exact Or.inl (by field_simp [hc]; ring)
    · exact Or.inr (by field_simp [hc]; ring)

/-- `ababcbFixedPtPlus` solves the fixed-point quadratic whenever `c ≠ 0` and `0 ≤ Δ`. -/
theorem ababcbFixedPtPlus_quad {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    ababcbC r lam * ababcbFixedPtPlus r lam ^ 2 +
        (ababcbD r lam - ababcbA r lam) * ababcbFixedPtPlus r lam - ababcbB r lam = 0 :=
  (ababcbFixedPt_quad_eq_zero_iff hc hΔ).mpr (Or.inl rfl)

/-- `ababcbFixedPtMinus` solves the fixed-point quadratic whenever `c ≠ 0` and `0 ≤ Δ`. -/
theorem ababcbFixedPtMinus_quad {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    ababcbC r lam * ababcbFixedPtMinus r lam ^ 2 +
        (ababcbD r lam - ababcbA r lam) * ababcbFixedPtMinus r lam - ababcbB r lam = 0 :=
  (ababcbFixedPt_quad_eq_zero_iff hc hΔ).mpr (Or.inr rfl)

/-- `ababcbFixedPtPlus` is a fixed point of `ababcbFixedPtMap` when the denominator is nonzero. -/
theorem ababcbFixedPtMap_fixedPtPlus {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam)
    (hden : ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam ≠ 0) :
    ababcbFixedPtMap r lam (ababcbFixedPtPlus r lam) = ababcbFixedPtPlus r lam :=
  (ababcbFixedPtMap_eq_self_iff hden).mpr (ababcbFixedPtPlus_quad hc hΔ)

/-- `ababcbFixedPtMinus` is a fixed point of `ababcbFixedPtMap` when the denominator is
nonzero. -/
theorem ababcbFixedPtMap_fixedPtMinus {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam)
    (hden : ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam ≠ 0) :
    ababcbFixedPtMap r lam (ababcbFixedPtMinus r lam) = ababcbFixedPtMinus r lam :=
  (ababcbFixedPtMap_eq_self_iff hden).mpr (ababcbFixedPtMinus_quad hc hΔ)

/-- Vieta sum of fixed points: `x_+ + x_- = (a - d) / c`. -/
theorem ababcbFixedPtPlus_add_fixedPtMinus {r lam : ℝ} (hc : ababcbC r lam ≠ 0) :
    ababcbFixedPtPlus r lam + ababcbFixedPtMinus r lam =
      (ababcbA r lam - ababcbD r lam) / ababcbC r lam := by
  simp only [ababcbFixedPtPlus_apply, ababcbFixedPtMinus_apply]; field_simp [hc]; ring

/-- Vieta product of fixed points: `x_+ * x_- = -b / c`. -/
theorem ababcbFixedPtPlus_mul_fixedPtMinus {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    ababcbFixedPtPlus r lam * ababcbFixedPtMinus r lam =
      -ababcbB r lam / ababcbC r lam := by
  have hs : Real.sqrt (ababcbDiscF r lam) ^ 2 =
      (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam := by
    simpa [ababcbDiscF_apply] using Real.sq_sqrt hΔ
  simp only [ababcbFixedPtPlus_apply, ababcbFixedPtMinus_apply]
  field_simp [hc]; linear_combination -hs

/-- Denominator product identity `(c x_+ + d)(c x_- + d) = a d - b c`. -/
theorem ababcb_cx_add_d_mul {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) *
        (ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam) =
      ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam := by
  have hs : Real.sqrt (ababcbDiscF r lam) ^ 2 =
      (ababcbA r lam - ababcbD r lam) ^ 2 + 4 * ababcbB r lam * ababcbC r lam := by
    simpa [ababcbDiscF_apply] using Real.sq_sqrt hΔ
  simp only [ababcbFixedPtPlus_apply, ababcbFixedPtMinus_apply]
  field_simp [hc]; linear_combination -hs

/-- Exact identity `2 (c x_+ + d) = a + d + √Δ`. -/
theorem two_mul_cx_plus_add_d {r lam : ℝ} (hc : ababcbC r lam ≠ 0) :
    2 * (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) =
      ababcbA r lam + ababcbD r lam + Real.sqrt (ababcbDiscF r lam) := by
  simp only [ababcbFixedPtPlus_apply]; field_simp [hc]; ring

/-- Exact identity `2 (c x_- + d) = a + d - √Δ`. -/
theorem two_mul_cx_minus_add_d {r lam : ℝ} (hc : ababcbC r lam ≠ 0) :
    2 * (ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam) =
      ababcbA r lam + ababcbD r lam - Real.sqrt (ababcbDiscF r lam) := by
  simp only [ababcbFixedPtMinus_apply]; field_simp [hc]; ring

/-- Exact difference identity for the Möbius map `ababcbFixedPtMap`. -/
theorem ababcbFixedPtMap_sub {r lam x y : ℝ}
    (hx : ababcbC r lam * x + ababcbD r lam ≠ 0)
    (hy : ababcbC r lam * y + ababcbD r lam ≠ 0) :
    ababcbFixedPtMap r lam y - ababcbFixedPtMap r lam x =
      (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) * (y - x) /
        ((ababcbC r lam * y + ababcbD r lam) * (ababcbC r lam * x + ababcbD r lam)) := by
  simp only [ababcbFixedPtMap_apply]; rw [div_sub_div _ _ hy hx]; congr 1; ring

/-- Exact relation between `f'(x_+)` and the reciprocal of the paper's multiplier `q`. -/
theorem deriv_eq_q_inv {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam)
    (hp : ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam ≠ 0)
    (hm : ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam ≠ 0) :
    (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 =
      (ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ∧
    (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 =
      ((ababcbA r lam + ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) /
        (ababcbA r lam + ababcbD r lam - Real.sqrt (ababcbDiscF r lam)))⁻¹ := by
  have h1 : (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 =
      (ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) := by
    rw [← ababcb_cx_add_d_mul hc hΔ]; field_simp [hp]
  have h2 : (ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam) /
      (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) =
      ((ababcbA r lam + ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) /
        (ababcbA r lam + ababcbD r lam - Real.sqrt (ababcbDiscF r lam)))⁻¹ := by
    rw [inv_div, ← two_mul_cx_plus_add_d hc, ← two_mul_cx_minus_add_d hc]; field_simp [hp, hm]
  exact ⟨h1, h1.trans h2⟩

/-- Identity `(a + d)^2 - discF = 4 (a d - b c)`. -/
theorem ababcb_a_add_d_sq_sub_discF (r lam : ℝ) :
    (ababcbA r lam + ababcbD r lam) ^ 2 - ababcbDiscF r lam =
      4 * (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) := by
  simp only [ababcbDiscF_apply]; ring

/-- Instability of `x_+` when `0 < Δ`, `0 < a d - b c`, and `a + d < 0`: `1 < f'(x_+)`. -/
theorem ababcbFixedPtMap_deriv_gt_one_of_add_neg {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 < ababcbDiscF r lam)
    (hdet : 0 < ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam)
    (hadd : ababcbA r lam + ababcbD r lam < 0) :
    1 < (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 := by
  set s := Real.sqrt (ababcbDiscF r lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = ababcbDiscF r lam := Real.sq_sqrt hΔ.le
  have hdiff := ababcb_a_add_d_sq_sub_discF r lam
  have hlt : ababcbA r lam + ababcbD r lam + s < 0 := by
    by_contra hge; push Not at hge
    nlinarith [sq_nonneg (ababcbA r lam + ababcbD r lam + s)]
  have hm_lt : ababcbA r lam + ababcbD r lam - s < ababcbA r lam + ababcbD r lam + s := by
    linarith
  have hp : ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam ≠ 0 := fun h0 ↦ by
    have := two_mul_cx_plus_add_d hc; rw [h0, mul_zero] at this; linarith
  have hm : ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam ≠ 0 := fun h0 ↦ by
    have := two_mul_cx_minus_add_d hc; rw [h0, mul_zero] at this; linarith
  rw [(deriv_eq_q_inv hc hΔ.le hp hm).2, inv_div]
  exact (one_lt_div_of_neg hlt).mpr hm_lt

/-- Stability of `x_+` in the position variable when `0 < Δ`, `0 < a d - b c`, and `0 < a + d`:
`0 < f'(x_+) < 1`. -/
theorem ababcbFixedPtMap_deriv_lt_one_of_add_pos {r lam : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 < ababcbDiscF r lam)
    (hdet : 0 < ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam)
    (hadd : 0 < ababcbA r lam + ababcbD r lam) :
    0 < (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 ∧
      (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        (ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam) ^ 2 < 1 := by
  set s := Real.sqrt (ababcbDiscF r lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = ababcbDiscF r lam := Real.sq_sqrt hΔ.le
  have hdiff := ababcb_a_add_d_sq_sub_discF r lam
  have hpos_m : 0 < ababcbA r lam + ababcbD r lam - s := by
    by_contra hle; push Not at hle; nlinarith
  have hpos_p : 0 < ababcbA r lam + ababcbD r lam + s := by linarith
  have hp : ababcbC r lam * ababcbFixedPtPlus r lam + ababcbD r lam ≠ 0 := fun h0 ↦ by
    have := two_mul_cx_plus_add_d hc; rw [h0, mul_zero] at this; linarith
  have hm : ababcbC r lam * ababcbFixedPtMinus r lam + ababcbD r lam ≠ 0 := fun h0 ↦ by
    have := two_mul_cx_minus_add_d hc; rw [h0, mul_zero] at this; linarith
  rw [(deriv_eq_q_inv hc hΔ.le hp hm).2, inv_div]
  exact ⟨div_pos hpos_m hpos_p, (div_lt_one hpos_p).mpr (by linarith)⟩

/-- When `c > 0`, `a - d > 0`, and `b > 0`, `x_+ > 0` is the unique nonnegative fixed-point root
while `x_- < 0`. -/
theorem ababcbFixedPtPlus_pos_of_pos {r lam : ℝ} (hc : 0 < ababcbC r lam)
    (had : 0 < ababcbA r lam - ababcbD r lam) (hb : 0 < ababcbB r lam) :
    0 < ababcbDiscF r lam ∧ 0 < ababcbFixedPtPlus r lam ∧ ababcbFixedPtMinus r lam < 0 := by
  have h4bc : 0 < 4 * ababcbB r lam * ababcbC r lam := by positivity
  have hΔ : 0 < ababcbDiscF r lam := by
    rw [ababcbDiscF_apply]; linarith [sq_nonneg (ababcbA r lam - ababcbD r lam)]
  have hs_pos : 0 < Real.sqrt (ababcbDiscF r lam) := Real.sqrt_pos.mpr hΔ
  have hs_gt : ababcbA r lam - ababcbD r lam < Real.sqrt (ababcbDiscF r lam) := by
    have hsq : Real.sqrt (ababcbDiscF r lam) ^ 2 = ababcbDiscF r lam := Real.sq_sqrt hΔ.le
    have hdisc := ababcbDiscF_apply r lam
    by_contra hle; push Not at hle; nlinarith
  exact ⟨hΔ, div_pos (by linarith) (by linarith),
    div_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- No nonnegative fixed-point root exists when `c > 0`, `a - d < 0`, and `b < 0`
(the middle branch on `(0, r_crit)`). -/
theorem ababcbFixedPt_quad_ne_zero_of_neg_signs {r lam x : ℝ} (hc : 0 < ababcbC r lam)
    (had : ababcbA r lam - ababcbD r lam < 0) (hb : ababcbB r lam < 0) (hx : 0 ≤ x) :
    ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam ≠ 0 := by
  have h1 : 0 ≤ ababcbC r lam * x ^ 2 := mul_nonneg hc.le (sq_nonneg x)
  have h2 : 0 ≤ (ababcbD r lam - ababcbA r lam) * x := mul_nonneg (by linarith) hx
  linarith

/-- No nonnegative fixed-point root exists when `c < 0`, `a - d > 0`, and `b > 0`. -/
theorem ababcbFixedPt_quad_ne_zero_of_c_neg {r lam x : ℝ} (hc : ababcbC r lam < 0)
    (had : 0 < ababcbA r lam - ababcbD r lam) (hb : 0 < ababcbB r lam) (hx : 0 ≤ x) :
    ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam ≠ 0 := by
  have h1 : ababcbC r lam * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg x)
  have h2 : (ababcbD r lam - ababcbA r lam) * x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
  linarith

end HomographyFixedPoints

/-! ### General Sylvester resultant lemmas -/

section SylvesterResultants

/-- Quadratic-linear Sylvester resultant elimination (`3 × 3`) over a commutative ring. -/
theorem sylvester21_eq_zero {R : Type*} [CommRing R] {b₂ b₁ b₀ c₁ c₀ x : R}
    (hq : b₂ * x ^ 2 + b₁ * x + b₀ = 0) (hl : c₁ * x + c₀ = 0) :
    b₂ * c₀ ^ 2 - b₁ * c₁ * c₀ + b₀ * c₁ ^ 2 = 0 := by
  linear_combination c₁ ^ 2 * hq - (b₂ * c₁ * x + b₁ * c₁ - b₂ * c₀) * hl

/-- Explicit `4 × 4` Sylvester matrix for a cubic and a linear polynomial. -/
def sylvester31Matrix {R : Type*} [Zero R] (a₃ a₂ a₁ a₀ b₁ b₀ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![a₃, a₂, a₁, a₀], ![b₁, b₀, 0, 0], ![0, b₁, b₀, 0], ![0, 0, b₁, b₀]]

/-- Determinant formula for the `4 × 4` cubic-linear Sylvester matrix. -/
theorem sylvester31Matrix_det {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ b₁ b₀ : R) :
    (sylvester31Matrix a₃ a₂ a₁ a₀ b₁ b₀).det =
      a₃ * b₀ ^ 3 - a₂ * b₁ * b₀ ^ 2 + a₁ * b₁ ^ 2 * b₀ - a₀ * b₁ ^ 3 := by
  rw [sylvester31Matrix, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; ring

/-- Cubic-linear Sylvester resultant elimination (`4 × 4`) over a commutative ring. -/
theorem sylvester31_eq_zero {R : Type*} [CommRing R] {a₃ a₂ a₁ a₀ b₁ b₀ y : R}
    (hc : a₃ * y ^ 3 + a₂ * y ^ 2 + a₁ * y + a₀ = 0) (hl : b₁ * y + b₀ = 0) :
    a₃ * b₀ ^ 3 - a₂ * b₁ * b₀ ^ 2 + a₁ * b₁ ^ 2 * b₀ - a₀ * b₁ ^ 3 = 0 := by
  linear_combination -b₁ ^ 3 * hc +
    (a₃ * b₁ ^ 2 * y ^ 2 + (a₂ * b₁ ^ 2 - a₃ * b₁ * b₀) * y +
      a₁ * b₁ ^ 2 - a₂ * b₁ * b₀ + a₃ * b₀ ^ 2) * hl

/-- Explicit `4 × 4` Sylvester matrix for two quadratic polynomials. -/
def sylvester22Matrix {R : Type*} [Zero R] (a₂ a₁ a₀ b₂ b₁ b₀ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![a₂, a₁, a₀, 0], ![0, a₂, a₁, a₀], ![b₂, b₁, b₀, 0], ![0, b₂, b₁, b₀]]

/-- Explicit `4 × 4` quadratic-quadratic Sylvester resultant polynomial. -/
def sylvester22Poly {R : Type*} [CommRing R] (a₂ a₁ a₀ b₂ b₁ b₀ : R) : R :=
  (a₂ * b₀ - a₀ * b₂) ^ 2 - (a₂ * b₁ - a₁ * b₂) * (a₁ * b₀ - a₀ * b₁)

theorem sylvester22Poly_def {R : Type*} [CommRing R] (a₂ a₁ a₀ b₂ b₁ b₀ : R) :
    sylvester22Poly a₂ a₁ a₀ b₂ b₁ b₀ =
      (a₂ * b₀ - a₀ * b₂) ^ 2 - (a₂ * b₁ - a₁ * b₂) * (a₁ * b₀ - a₀ * b₁) := by rfl

/-- Determinant formula for the `4 × 4` quadratic-quadratic Sylvester matrix. -/
theorem sylvester22Matrix_det {R : Type*} [CommRing R] (a₂ a₁ a₀ b₂ b₁ b₀ : R) :
    (sylvester22Matrix a₂ a₁ a₀ b₂ b₁ b₀).det = sylvester22Poly a₂ a₁ a₀ b₂ b₁ b₀ := by
  rw [sylvester22Matrix, sylvester22Poly_def, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; ring

/-- Quadratic-quadratic Sylvester resultant elimination (`4 × 4`) via `M.adjugate * M`. -/
theorem sylvester22_eq_zero {R : Type*} [CommRing R] {a₂ a₁ a₀ b₂ b₁ b₀ x : R}
    (ha : a₂ * x ^ 2 + a₁ * x + a₀ = 0) (hb : b₂ * x ^ 2 + b₁ * x + b₀ = 0) :
    sylvester22Poly a₂ a₁ a₀ b₂ b₁ b₀ = 0 := by
  let M := sylvester22Matrix a₂ a₁ a₀ b₂ b₁ b₀
  let v : Fin 4 → R := ![x ^ 3, x ^ 2, x, 1]
  have hMv : M.mulVec v = 0 := by
    ext i; fin_cases i <;>
      simp [M, sylvester22Matrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination x * ha
    · linear_combination ha
    · linear_combination x * hb
    · linear_combination hb
  have h0 : M.det • v = 0 := by
    rw [← Matrix.one_mulVec v, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul M,
      ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  have hMdet : M.det = 0 := by simpa [v] using congrFun h0 3
  rwa [← sylvester22Matrix_det]

/-- Explicit `5 × 5` Sylvester matrix for a cubic and a quadratic polynomial. -/
def sylvester32Matrix {R : Type*} [Zero R] (a₃ a₂ a₁ a₀ b₂ b₁ b₀ : R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![![a₃, a₂, a₁, a₀, 0], ![0, a₃, a₂, a₁, a₀], ![b₂, b₁, b₀, 0, 0],
    ![0, b₂, b₁, b₀, 0], ![0, 0, b₂, b₁, b₀]]

/-- Explicit `5 × 5` cubic-quadratic Sylvester resultant polynomial. -/
def sylvester32Poly {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ b₂ b₁ b₀ : R) : R :=
  a₀ ^ 2 * b₂ ^ 3 - a₀ * a₁ * b₁ * b₂ ^ 2 - 2 * a₀ * a₂ * b₀ * b₂ ^ 2 +
    a₀ * a₂ * b₁ ^ 2 * b₂ + 3 * a₀ * a₃ * b₀ * b₁ * b₂ - a₀ * a₃ * b₁ ^ 3 +
    a₁ ^ 2 * b₀ * b₂ ^ 2 - a₁ * a₂ * b₀ * b₁ * b₂ - 2 * a₁ * a₃ * b₀ ^ 2 * b₂ +
    a₁ * a₃ * b₀ * b₁ ^ 2 + a₂ ^ 2 * b₀ ^ 2 * b₂ - a₂ * a₃ * b₀ ^ 2 * b₁ + a₃ ^ 2 * b₀ ^ 3

theorem sylvester32Poly_def {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ b₂ b₁ b₀ : R) :
    sylvester32Poly a₃ a₂ a₁ a₀ b₂ b₁ b₀ =
      a₀ ^ 2 * b₂ ^ 3 - a₀ * a₁ * b₁ * b₂ ^ 2 - 2 * a₀ * a₂ * b₀ * b₂ ^ 2 +
        a₀ * a₂ * b₁ ^ 2 * b₂ + 3 * a₀ * a₃ * b₀ * b₁ * b₂ - a₀ * a₃ * b₁ ^ 3 +
        a₁ ^ 2 * b₀ * b₂ ^ 2 - a₁ * a₂ * b₀ * b₁ * b₂ - 2 * a₁ * a₃ * b₀ ^ 2 * b₂ +
        a₁ * a₃ * b₀ * b₁ ^ 2 + a₂ ^ 2 * b₀ ^ 2 * b₂ - a₂ * a₃ * b₀ ^ 2 * b₁ +
        a₃ ^ 2 * b₀ ^ 3 := by rfl

/-- Determinant formula for the `5 × 5` cubic-quadratic Sylvester matrix. -/
theorem sylvester32Matrix_det {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ b₂ b₁ b₀ : R) :
    (sylvester32Matrix a₃ a₂ a₁ a₀ b₂ b₁ b₀).det = sylvester32Poly a₃ a₂ a₁ a₀ b₂ b₁ b₀ := by
  rw [sylvester32Matrix, sylvester32Poly_def, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [Fin.succAbove]; ring

/-- Cubic-quadratic Sylvester resultant elimination (`5 × 5`) via `M.adjugate * M`. -/
theorem sylvester32_eq_zero {R : Type*} [CommRing R] {a₃ a₂ a₁ a₀ b₂ b₁ b₀ y : R}
    (ha : a₃ * y ^ 3 + a₂ * y ^ 2 + a₁ * y + a₀ = 0)
    (hb : b₂ * y ^ 2 + b₁ * y + b₀ = 0) :
    sylvester32Poly a₃ a₂ a₁ a₀ b₂ b₁ b₀ = 0 := by
  let M := sylvester32Matrix a₃ a₂ a₁ a₀ b₂ b₁ b₀
  let v : Fin 5 → R := ![y ^ 4, y ^ 3, y ^ 2, y, 1]
  have hMv : M.mulVec v = 0 := by
    ext i; fin_cases i <;>
      simp [M, sylvester32Matrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · linear_combination y * ha
    · linear_combination ha
    · linear_combination y ^ 2 * hb
    · linear_combination y * hb
    · linear_combination hb
  have h0 : M.det • v = 0 := by
    rw [← Matrix.one_mulVec v, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul M,
      ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  have hMdet : M.det = 0 := by simpa [v] using congrFun h0 4
  rwa [← sylvester32Matrix_det]

end SylvesterResultants

/-! ### Characteristic polynomial and resultant eliminations -/

section CharacteristicPolyAndResultants

/-- Scaled characteristic polynomial `64 * cp(M)(λ)` for `M = B C B A B A`. -/
noncomputable def ababcbCp64 (r lam : ℝ) : ℝ :=
  64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6
theorem ababcbCp64_def : ababcbCp64 = fun r lam : ℝ ↦
    64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6 := by rfl
@[simp, grind =] theorem ababcbCp64_apply (r lam : ℝ) : ababcbCp64 r lam =
    64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6 := by rfl

/-- Exact agreement between `64 * det(λ I - B C B A B A)` and `ababcbCp64 r lam`. -/
theorem sixty_four_mul_det_sub_collisionProd (r lam : ℝ) :
    64 * (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        collisionMatrixB r * collisionMatrixC r * collisionMatrixB r *
          collisionMatrixA r * collisionMatrixB r * collisionMatrixA r).det =
      ababcbCp64 r lam := by
  rw [Matrix.det_fin_three]
  simp [collisionMatrixA_def, collisionMatrixB_def, collisionMatrixC_def,
    ababcbCp64_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; ring

/-- Any root of `ababcbCp64 r` with `r ≠ 0` is nonzero. -/
theorem lam_ne_zero_of_ababcbCp64_eq_zero {r lam : ℝ} (hr : r ≠ 0)
    (hcp : ababcbCp64 r lam = 0) : lam ≠ 0 := by
  rintro rfl
  simp only [ababcbCp64_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_add] at hcp
  exact hr ((pow_eq_zero_iff (n := 6) (by decide)).mp (by linarith))

/-- Every real root of `ababcbCp64 r` for `r ∈ (0, ababcbCritR]` is strictly positive. -/
theorem lam_pos_of_mem_Ioc_crit {r lam : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR)
    (hcp : ababcbCp64 r lam = 0) : 0 < lam := by
  have hle : r ≤ 119 / 1000 := hr.2.trans (by linarith [ababcbCritR_bounds.2])
  have hT : -ababcbTraceNum r ≤ 0 :=
    neg_nonpos.mpr (ababcbTraceNum_pos_of_mem_Icc ⟨hr.1.le, by linarith⟩).le
  have hQ : 0 ≤ ababcbQuadNum r := (ababcbQuadNum_pos_of_mem_Icc ⟨hr.1.le, hle⟩).le
  have h6 : -64 * r ^ 6 < 0 := by have := pow_pos hr.1 6; linarith
  exact Polynomial.pos_of_mem_cubicRootSet_of_alternating (a := 64) (by norm_num) hT hQ h6
    (Polynomial.mem_cubicRootSet_iff.mpr <| by
      rw [ababcbCp64_apply] at hcp; linear_combination hcp)

/-- Cubic-linear Sylvester resultant specialization against `ababcbCp64 r lam = 0`. -/
theorem ababcbCp64_sylvester31 {r lam b₁ b₀ : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hb : b₁ * lam + b₀ = 0) :
    64 * b₀ ^ 3 - (-ababcbTraceNum r) * b₁ * b₀ ^ 2 + ababcbQuadNum r * b₁ ^ 2 * b₀ -
      (-64 * r ^ 6) * b₁ ^ 3 = 0 := by
  have hcp' : 64 * lam ^ 3 + (-ababcbTraceNum r) * lam ^ 2 + ababcbQuadNum r * lam +
      (-64 * r ^ 6) = 0 := by rw [ababcbCp64_apply] at hcp; linear_combination hcp
  exact sylvester31_eq_zero hcp' hb

/-- Cubic-quadratic Sylvester resultant specialization against `ababcbCp64 r lam = 0`. -/
theorem ababcbCp64_sylvester32 {r lam b₂ b₁ b₀ : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hb : b₂ * lam ^ 2 + b₁ * lam + b₀ = 0) :
    sylvester32Poly 64 (-ababcbTraceNum r) (ababcbQuadNum r) (-64 * r ^ 6) b₂ b₁ b₀ = 0 := by
  have hcp' : 64 * lam ^ 3 + (-ababcbTraceNum r) * lam ^ 2 + ababcbQuadNum r * lam +
      (-64 * r ^ 6) = 0 := by rw [ababcbCp64_apply] at hcp; linear_combination hcp
  exact sylvester32_eq_zero hcp' hb

/-- Common roots of `ababcbCp64` and `a - d` force the resultant factor with `ababcbP1`. -/
theorem ababcbCp64_a_sub_d_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (had : ababcbA r lam - ababcbD r lam = 0) :
    r ^ 6 * (r - 1) ^ 7 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) * ababcbP1 r = 0 := by
  have hres := ababcbCp64_sylvester32 hcp
    (b₂ := 64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1))
    (b₁ := -64 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) -
      (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
        594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9))
    (b₀ := 1024 * r ^ 6)
    (by simp only [ababcbA_apply, ababcbD_apply] at had; linear_combination had)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply,
    ababcbP1_apply] at hres ⊢
  linear_combination hres / 65536

/-- Common roots of `ababcbCp64` and `b` force the resultant factor. -/
theorem ababcbCp64_b_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hb : ababcbB r lam = 0) :
    r ^ 10 * (r - 1) ^ 6 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) *
        (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5) ^ 2 = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := 256 * r ^ 2 * (r ^ 2 - 6 * r + 1))
    (b₁ := -4 * r ^ 2 * (r - 1) ^ 2 * (r - 3) ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1))
    (b₀ := 64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5))
    (by rw [ababcbB_apply] at hb; linear_combination hb)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply] at hres ⊢
  linear_combination hres / (-1048576)

/-- Common roots of `ababcbCp64` and `a + d` force the resultant factor with `P_2` and `P_3`. -/
theorem ababcbCp64_a_add_d_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (had : ababcbA r lam + ababcbD r lam = 0) :
    r ^ 6 * (r - 1) ^ 8 * (r + 1) ^ 3 * (r ^ 2 - 10 * r + 1) *
        ababcbP2 r * ababcbP3 r = 0 := by
  have hres := ababcbCp64_sylvester32 hcp
    (b₂ := -64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1))
    (b₁ := -64 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) +
      (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
        594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9))
    (b₀ := 1024 * r ^ 6)
    (by simp only [ababcbA_apply, ababcbD_apply] at had; linear_combination had)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply,
    ababcbP2_apply, ababcbP3_apply] at hres ⊢
  linear_combination hres / (-65536)

/-- Quadratic-in-`λ` reduction of `a d - b c` modulo `ababcbCp64`. -/
noncomputable def ababcbDetHomogRed (r lam : ℝ) : ℝ :=
  (4 * r ^ 6 - 40 * r ^ 5 + 60 * r ^ 4 + 80 * r ^ 3 + 124 * r ^ 2 - 40 * r + 68) * lam ^ 2 +
    (r ^ 8 - 16 * r ^ 7 - 40 * r ^ 6 + 312 * r ^ 5 + 74 * r ^ 4 + 192 * r ^ 3 -
      32 * r ^ 2 + 24 * r - 3) * lam + 256 * r ^ 6
theorem ababcbDetHomogRed_def : ababcbDetHomogRed = fun r lam : ℝ ↦
    (4 * r ^ 6 - 40 * r ^ 5 + 60 * r ^ 4 + 80 * r ^ 3 + 124 * r ^ 2 - 40 * r + 68) * lam ^ 2 +
      (r ^ 8 - 16 * r ^ 7 - 40 * r ^ 6 + 312 * r ^ 5 + 74 * r ^ 4 + 192 * r ^ 3 -
        32 * r ^ 2 + 24 * r - 3) * lam + 256 * r ^ 6 := by rfl
@[simp, grind =] theorem ababcbDetHomogRed_apply (r lam : ℝ) : ababcbDetHomogRed r lam =
    (4 * r ^ 6 - 40 * r ^ 5 + 60 * r ^ 4 + 80 * r ^ 3 + 124 * r ^ 2 - 40 * r + 68) * lam ^ 2 +
      (r ^ 8 - 16 * r ^ 7 - 40 * r ^ 6 + 312 * r ^ 5 + 74 * r ^ 4 + 192 * r ^ 3 -
        32 * r ^ 2 + 24 * r - 3) * lam + 256 * r ^ 6 := by rfl

/-- Reduction of `a d - b c` modulo `ababcbCp64`. -/
theorem ababcb_det_homog_mod_cp64 (r lam : ℝ) :
    ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam -
        16384 * r ^ 6 * ababcbCp64 r lam = 4096 * r ^ 6 * ababcbDetHomogRed r lam := by
  simp only [ababcbA_apply, ababcbB_apply, ababcbC_apply, ababcbD_apply, ababcbCp64_apply,
    ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbDetHomogRed_apply]; ring

/-- Common roots of `ababcbCp64` and `a d - b c` force the resultant factor with `P_3`. -/
theorem ababcbCp64_det_homog_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hdet : ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam = 0) :
    r ^ 24 * (r - 1) ^ 8 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) ^ 2 * ababcbP3 r ^ 2 = 0 := by
  have hred : 4096 * r ^ 6 * ababcbDetHomogRed r lam = 0 := by
    rw [← ababcb_det_homog_mod_cp64, hdet, hcp]; ring
  rcases mul_eq_zero.mp hred with hr0 | hquad
  · have hr : r = 0 :=
      (pow_eq_zero_iff (n := 6) (by decide)).mp ((mul_eq_zero.mp hr0).resolve_left (by norm_num))
    subst hr; simp
  · have hres := ababcbCp64_sylvester32 hcp (b₂ := 4 * r ^ 6 - 40 * r ^ 5 + 60 * r ^ 4 +
        80 * r ^ 3 + 124 * r ^ 2 - 40 * r + 68)
      (b₁ := r ^ 8 - 16 * r ^ 7 - 40 * r ^ 6 + 312 * r ^ 5 + 74 * r ^ 4 + 192 * r ^ 3 -
        32 * r ^ 2 + 24 * r - 3)
      (b₀ := 256 * r ^ 6) (by rw [ababcbDetHomogRed_apply] at hquad; linear_combination hquad)
    simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply] at hres
    have hcore : r ^ 6 * (r - 1) ^ 8 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) ^ 2 *
        ababcbP3 r ^ 2 = 0 := by
      simp only [ababcbP3_apply]; linear_combination hres / 256
    simp only [ababcbP3_apply] at hcore ⊢; linear_combination r ^ 18 * hcore

/-- Common roots of `ababcbCp64` and `ababcbDiscF` force the resultant factor with `P_3` and
`P_0`. -/
theorem ababcbCp64_discF_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hdisc : ababcbDiscF r lam = 0) :
    r ^ 12 * (r - 1) ^ 12 * (r + 1) ^ 12 * (r ^ 2 - 10 * r + 1) ^ 2 *
        (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP3 r ^ 2 * ababcbP0 r = 0 := by
  let q1 := 64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) ^ 2
  let q0 := -r ^ 14 + 26 * r ^ 13 - 243 * r ^ 12 + 996 * r ^ 11 - 1273 * r ^ 10 -
    4858 * r ^ 9 + 13437 * r ^ 8 + 3832 * r ^ 7 - 37915 * r ^ 6 + 2694 * r ^ 5 +
    9071 * r ^ 4 - 2588 * r ^ 3 + 533 * r ^ 2 - 102 * r + 7
  let b2 := -64 * (25 * r ^ 10 - 474 * r ^ 9 + 1273 * r ^ 8 - 712 * r ^ 7 - 1182 * r ^ 6 +
    8532 * r ^ 5 - 4374 * r ^ 4 + 1304 * r ^ 3 - 347 * r ^ 2 + 54 * r - 3)
  let b1 := (r - 1) ^ 2 * (25 * r ^ 14 - 674 * r ^ 13 + 6691 * r ^ 12 - 30708 * r ^ 11 +
    60385 * r ^ 10 + 26818 * r ^ 9 - 189917 * r ^ 8 + 33064 * r ^ 7 - 116349 * r ^ 6 +
    110850 * r ^ 5 - 37951 * r ^ 4 + 7948 * r ^ 3 - 1405 * r ^ 2 + 158 * r - 7)
  let b0 := -64 * r ^ 6 * (r ^ 10 - 26 * r ^ 9 + 245 * r ^ 8 - 1048 * r ^ 7 + 1762 * r ^ 6 +
    2788 * r ^ 5 - 10158 * r ^ 4 + 2792 * r ^ 3 - 547 * r ^ 2 + 102 * r - 7)
  have hrem : (r - 1) ^ 2 * (r + 1) ^ 2 * (b2 * lam ^ 2 + b1 * lam + b0) = 0 := by
    have hid : ababcbDiscF r lam - (q1 * lam + q0) * ababcbCp64 r lam =
        (r - 1) ^ 2 * (r + 1) ^ 2 * (b2 * lam ^ 2 + b1 * lam + b0) := by
      simp only [q1, q0, b2, b1, b0, ababcbDiscF_apply, ababcbA_apply, ababcbB_apply,
        ababcbC_apply, ababcbD_apply, ababcbCp64_apply, ababcbTraceNum_apply,
        ababcbQuadNum_apply]; ring
    linear_combination hdisc - (q1 * lam + q0) * hcp - hid
  rcases mul_eq_zero.mp hrem with hfac | hquad
  · rcases mul_eq_zero.mp hfac with hr1 | hrn1
    · rw [show r - 1 = 0 by simpa using hr1]; simp
    · rw [show r + 1 = 0 by simpa using hrn1]; simp
  · have hres := ababcbCp64_sylvester32 hcp hquad
    simp only [b2, b1, b0, sylvester32Poly_def, ababcbTraceNum_apply,
      ababcbQuadNum_apply] at hres
    have hcore : r ^ 12 * (r - 1) ^ 6 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) ^ 2 *
        (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP3 r ^ 2 * ababcbP0 r = 0 := by
      simp only [ababcbP3_apply, ababcbP0_apply]; linear_combination hres / 1048576
    simp only [ababcbP3_apply, ababcbP0_apply] at hcore ⊢
    linear_combination (r - 1) ^ 6 * (r + 1) ^ 6 * hcore

/-- Common roots of `ababcbCp64` and its derivative `192 λ^2 - 2 T λ + Q` force `Δ_cp = 0`. -/
theorem ababcbCp64_deriv_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hder : 192 * lam ^ 2 - 2 * ababcbTraceNum r * lam + ababcbQuadNum r = 0) :
    (r - 1) ^ 4 * (r + 1) ^ 6 * (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP0 r = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := 192) (b₁ := -2 * ababcbTraceNum r)
    (b₀ := ababcbQuadNum r) (by linear_combination hder)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply,
    ababcbP0_apply] at hres ⊢
  linear_combination hres / (-64)

/-- Discriminant of the scaled characteristic cubic `ababcbCp64 r`. -/
theorem ababcbCp64_cubicDisc_eq (r : ℝ) :
    Polynomial.cubicDisc 64 (-ababcbTraceNum r) (ababcbQuadNum r) (-64 * r ^ 6) =
      (r - 1) ^ 4 * (r + 1) ^ 6 * (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP0 r := by
  rw [Polynomial.cubicDisc_def]
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbP0_apply]; ring

/-- Nonvanishing of `a - d`, `b`, `c`, `a + d`, `a d - b c`, and `discF` on `(0, r_crit)`. -/
theorem ababcb_homog_ne_zero_of_mem_Ioo_crit {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR)
    (hcp : ababcbCp64 r lam = 0) :
    ababcbA r lam - ababcbD r lam ≠ 0 ∧ ababcbB r lam ≠ 0 ∧ ababcbC r lam ≠ 0 ∧
      ababcbA r lam + ababcbD r lam ≠ 0 ∧
      ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam ≠ 0 ∧
      ababcbDiscF r lam ≠ 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hq : r ^ 2 - 10 * r + 1 ≠ 0 := ((quadCrit_pos_iff hr01).mpr hr.2).ne'
  have hP1 : ababcbP1 r ≠ 0 :=
    (ababcbP1_pos_of_mem_Ioo ⟨hr.1, hr.2.trans (ababcbCritR_lt_ababcbSpecSplitR.trans
      ababcbSpecSplitR_lt_ababcbAdRootR)⟩).ne'
  have h5 : 5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5 ≠ 0 :=
    (five_mul_r_pow_four_sub_pos r).ne'
  have hP2 : ababcbP2 r ≠ 0 := (ababcbP2_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have hP3 : ababcbP3 r ≠ 0 := (ababcbP3_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have hP0 : ababcbP0 r ≠ 0 := (ababcbP0_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have hdbl : 3 * r ^ 2 - 14 * r + 3 ≠ 0 := fun h0 ↦ by
    have := (three_mul_sq_sub_fourteen_add_three_eq_zero_iff hr01).mp h0
    linarith [ababcbCritR_bounds.2, ababcbDoubleRootR_bounds.1, hr.2]
  have hlam : lam ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr_ne hcp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ababcbCp64_a_sub_d_resultant hcp h
    simp [-ababcbP1_apply, hr_ne, hr1, hrn1, hq, hP1] at this
  · have := ababcbCp64_b_resultant hcp h
    simp [hr_ne, hr1, hrn1, hq, h5] at this
  · rw [ababcbC_apply]
    simp [hr1, hrn1, hq, hlam]
  · have := ababcbCp64_a_add_d_resultant hcp h
    simp [-ababcbP2_apply, -ababcbP3_apply, hr_ne, hr1, hrn1, hq, hP2, hP3] at this
  · have := ababcbCp64_det_homog_resultant hcp h
    simp [-ababcbP3_apply, hr_ne, hr1, hrn1, hq, hP3] at this
  · have := ababcbCp64_discF_resultant hcp h
    simp [-ababcbP3_apply, -ababcbP0_apply, hr_ne, hr1, hrn1, hq, hdbl, hP3, hP0] at this

end CharacteristicPolyAndResultants

/-! ### Fixed-point cubic `ababcbFixedPtK` and non-positivity for `r ≥ 5 - 2 √6` -/

section FixedPointEliminationK

/-- Cubic elimination polynomial `K(r, x)` arising from `cp64(r, λ) = 0` and the fixed-point
equation `c x^2 + (d - a) x - b = 0`. -/
noncomputable def ababcbFixedPtK (r x : ℝ) : ℝ :=
  16 * (r ^ 2 - 10 * r + 1) * x ^ 3 +
    (r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7) * x ^ 2 +
    (-17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5) * x -
    4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5)
theorem ababcbFixedPtK_def : ababcbFixedPtK = fun r x : ℝ ↦
    16 * (r ^ 2 - 10 * r + 1) * x ^ 3 +
      (r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7) * x ^ 2 +
      (-17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5) * x -
      4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5) := by rfl
@[simp, grind =] theorem ababcbFixedPtK_apply (r x : ℝ) : ababcbFixedPtK r x =
    16 * (r ^ 2 - 10 * r + 1) * x ^ 3 +
      (r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7) * x ^ 2 +
      (-17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5) * x -
      4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5) := by rfl

/-- Quadratic-in-`λ` leading coefficient of `c x^2 + (d - a) x - b`. -/
noncomputable def ababcbFixALam (r x : ℝ) : ℝ :=
  -64 * (r ^ 4 * x + 4 * r ^ 4 - 8 * r ^ 3 * x - 24 * r ^ 3 -
    2 * r ^ 2 * x + 4 * r ^ 2 - 8 * r * x + x)
theorem ababcbFixALam_def : ababcbFixALam = fun r x : ℝ ↦
    -64 * (r ^ 4 * x + 4 * r ^ 4 - 8 * r ^ 3 * x - 24 * r ^ 3 -
      2 * r ^ 2 * x + 4 * r ^ 2 - 8 * r * x + x) := by rfl
@[simp, grind =] theorem ababcbFixALam_apply (r x : ℝ) : ababcbFixALam r x =
    -64 * (r ^ 4 * x + 4 * r ^ 4 - 8 * r ^ 3 * x - 24 * r ^ 3 -
      2 * r ^ 2 * x + 4 * r ^ 2 - 8 * r * x + x) := by rfl

/-- Linear-in-`λ` coefficient of `c x^2 + (d - a) x - b`. -/
noncomputable def ababcbFixBLam (r x : ℝ) : ℝ :=
  (r - 1) ^ 2 * (r ^ 8 * x + 4 * r ^ 8 - 16 * r ^ 7 * x - 56 * r ^ 7 +
    68 * r ^ 6 * x + 220 * r ^ 6 - 64 * r ^ 5 * x - 272 * r ^ 5 + 16 * r ^ 4 * x ^ 2 -
    66 * r ^ 4 * x + 124 * r ^ 4 - 128 * r ^ 3 * x ^ 2 - 208 * r ^ 3 * x - 312 * r ^ 3 -
    288 * r ^ 2 * x ^ 2 + 116 * r ^ 2 * x + 36 * r ^ 2 - 128 * r * x ^ 2 - 96 * r * x +
    16 * x ^ 2 + 9 * x)
theorem ababcbFixBLam_def : ababcbFixBLam = fun r x : ℝ ↦
    (r - 1) ^ 2 * (r ^ 8 * x + 4 * r ^ 8 - 16 * r ^ 7 * x - 56 * r ^ 7 +
      68 * r ^ 6 * x + 220 * r ^ 6 - 64 * r ^ 5 * x - 272 * r ^ 5 + 16 * r ^ 4 * x ^ 2 -
      66 * r ^ 4 * x + 124 * r ^ 4 - 128 * r ^ 3 * x ^ 2 - 208 * r ^ 3 * x - 312 * r ^ 3 -
      288 * r ^ 2 * x ^ 2 + 116 * r ^ 2 * x + 36 * r ^ 2 - 128 * r * x ^ 2 - 96 * r * x +
      16 * x ^ 2 + 9 * x) := by rfl
@[simp, grind =] theorem ababcbFixBLam_apply (r x : ℝ) : ababcbFixBLam r x =
    (r - 1) ^ 2 * (r ^ 8 * x + 4 * r ^ 8 - 16 * r ^ 7 * x - 56 * r ^ 7 +
      68 * r ^ 6 * x + 220 * r ^ 6 - 64 * r ^ 5 * x - 272 * r ^ 5 + 16 * r ^ 4 * x ^ 2 -
      66 * r ^ 4 * x + 124 * r ^ 4 - 128 * r ^ 3 * x ^ 2 - 208 * r ^ 3 * x - 312 * r ^ 3 -
      288 * r ^ 2 * x ^ 2 + 116 * r ^ 2 * x + 36 * r ^ 2 - 128 * r * x ^ 2 - 96 * r * x +
      16 * x ^ 2 + 9 * x) := by rfl

/-- Constant-in-`λ` coefficient of `c x^2 + (d - a) x - b`. -/
noncomputable def ababcbFixCLam (r x : ℝ) : ℝ :=
  -64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 16 * x + 5)
theorem ababcbFixCLam_def : ababcbFixCLam = fun r x : ℝ ↦
    -64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 16 * x + 5) := by rfl
@[simp, grind =] theorem ababcbFixCLam_apply (r x : ℝ) : ababcbFixCLam r x =
    -64 * r ^ 6 * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 16 * x + 5) := by rfl

/-- Decomposition of the fixed-point equation `c x^2 + (d - a) x - b` as a quadratic in `λ`. -/
theorem ababcbFix_lam_decomp (r lam x : ℝ) :
    ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam =
      ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x := by
  simp only [ababcbA_apply, ababcbB_apply, ababcbC_apply, ababcbD_apply,
    ababcbFixALam_apply, ababcbFixBLam_apply, ababcbFixCLam_apply]; ring

/-- Resultant elimination of `λ` between `ababcbCp64 r lam = 0` and
`c x^2 + (d - a) x - b = 0`. -/
theorem ababcbCp64_fixedPt_resultant {r lam x : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0) :
    r ^ 6 * (r - 1) ^ 6 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) *
      ababcbFixedPtK r x ^ 2 = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := ababcbFixALam r x)
    (b₁ := ababcbFixBLam r x) (b₀ := ababcbFixCLam r x)
    (by rw [← ababcbFix_lam_decomp]; exact hfix)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbFixedPtK_apply,
    ababcbFixALam_apply, ababcbFixBLam_apply, ababcbFixCLam_apply] at hres ⊢
  linear_combination hres / 65536

/-- Clean fixed-point cubic elimination `(r^2 - 10 r + 1) * ababcbFixedPtK r x = 0` for
`r ∈ (0, 1)`. -/
theorem ababcbFixedPtK_eq_zero_of_mem_Ioo {r lam x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hcp : ababcbCp64 r lam = 0)
    (hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0) :
    (r ^ 2 - 10 * r + 1) * ababcbFixedPtK r x = 0 := by
  have hres := ababcbCp64_fixedPt_resultant hcp hfix
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  simp only [mul_eq_zero, pow_eq_zero_iff', ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
    and_true, hr_ne, hr1, hrn1, false_or] at hres
  rcases hres with hq | hk
  · rw [hq, zero_mul]
  · rw [hk, mul_zero]

private lemma neg_on_Icc_101_12 (cs : List ℚ) (f : ℝ → ℝ)
    (heval : ∀ t : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval t = f t)
    (hbool : Polynomial.polyNegOnIccBool cs (Rat.divInt 101 1000) (Rat.divInt 12 100) = true)
    {r : ℝ} (hr : r ∈ Set.Icc ((101 : ℝ) / 1000) (12 / 100)) : f r < 0 := by
  simpa only [heval] using (Polynomial.polyNegOnIccBool_eq_true_iff
    cs (Rat.divInt 101 1000) (Rat.divInt 12 100)).mp hbool r
    (by simp only [Set.mem_Icc, Rat.cast_divInt] at hr ⊢; norm_num at hr ⊢; exact hr)

/-- On `(ababcbCritR, 12 / 100]`, all four coefficients of `ababcbFixedPtK r` are strictly
negative. -/
theorem ababcbFixedPtK_coeffs_neg_of_mem_Ioc_crit {r : ℝ}
    (hr : r ∈ Set.Ioc ababcbCritR (12 / 100)) :
    16 * (r ^ 2 - 10 * r + 1) < 0 ∧
      r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7 < 0 ∧
      -17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5 < 0 ∧
      -4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5) < 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbCritR_pos.trans hr.1, hr.2.trans_lt (by norm_num)⟩
  have hcc : r ∈ Set.Icc ((101 : ℝ) / 1000) (12 / 100) :=
    ⟨(ababcbCritR_bounds.1.trans hr.1).le, hr.2⟩
  refine ⟨by linarith [(quadCrit_neg_iff hr01).mpr hr.1],
    neg_on_Icc_101_12 [-7, 46, -1, -252, 103, -18, 1]
      (fun t : ℝ ↦ t ^ 6 - 18 * t ^ 5 + 103 * t ^ 4 - 252 * t ^ 3 - t ^ 2 + 46 * t - 7)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc,
    neg_on_Icc_101_12 [-5, 50, -135, 252, -419, 146, -17]
      (fun t : ℝ ↦ -17 * t ^ 6 + 146 * t ^ 5 - 419 * t ^ 4 + 252 * t ^ 3 - 135 * t ^ 2 +
        50 * t - 5)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc, ?_⟩
  have h5 := five_mul_r_pow_four_sub_pos r
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr01.1
  nlinarith

/-- On `(ababcbCritR, 12 / 100]`, `ababcbFixedPtK r x < 0` for every `x ≥ 0`. -/
theorem ababcbFixedPtK_neg_of_mem_Ioc_crit_of_nonneg {r x : ℝ}
    (hr : r ∈ Set.Ioc ababcbCritR (12 / 100)) (hx : 0 ≤ x) : ababcbFixedPtK r x < 0 := by
  obtain ⟨hc3, hc2, hc1, hc0⟩ := ababcbFixedPtK_coeffs_neg_of_mem_Ioc_crit hr
  have h3 : 16 * (r ^ 2 - 10 * r + 1) * x ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc3.le (pow_nonneg hx 3)
  have h2 : (r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7) * x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc2.le (sq_nonneg x)
  have h1 : (-17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 +
      50 * r - 5) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc1.le hx
  rw [ababcbFixedPtK_apply]; linarith

/-- Cubic discriminant of `ababcbFixedPtK r` equals `(3 r^2 - 14 r + 3)^2 P_3(r)^2 P_0(r)`. -/
theorem ababcbFixedPtK_cubicDisc_eq (r : ℝ) :
    Polynomial.cubicDisc
        (16 * (r ^ 2 - 10 * r + 1))
        (r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7)
        (-17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5)
        (-4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5)) =
      (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP3 r ^ 2 * ababcbP0 r := by
  rw [Polynomial.cubicDisc_def]; simp only [ababcbP3_apply, ababcbP0_apply]; ring

/-- On `(12 / 100, 1) \ {ababcbDoubleRootR}`, `ababcbFixedPtK r` has negative discriminant, so
every real root satisfies `x < 0`. -/
theorem ababcbFixedPtK_lt_zero_of_mem_Ioo {r x : ℝ} (hr : r ∈ Set.Ioo ((12 : ℝ) / 100) 1)
    (hdbl : r ≠ ababcbDoubleRootR) (hk : ababcbFixedPtK r x = 0) : x < 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hrcrit : ababcbCritR < r := ababcbCritR_bounds.2.trans (by linarith [hr.1])
  set a3 := 16 * (r ^ 2 - 10 * r + 1)
  set a2 := r ^ 6 - 18 * r ^ 5 + 103 * r ^ 4 - 252 * r ^ 3 - r ^ 2 + 46 * r - 7
  set a1 := -17 * r ^ 6 + 146 * r ^ 5 - 419 * r ^ 4 + 252 * r ^ 3 - 135 * r ^ 2 + 50 * r - 5
  set a0 := -4 * r ^ 2 * (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5)
  have ha3 : 0 < -a3 := by linarith [(quadCrit_neg_iff hr01).mpr hrcrit]
  have ha0 : a0 < 0 := by
    have h5 := five_mul_r_pow_four_sub_pos r
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr01.1
    nlinarith
  have hdbl0 : 3 * r ^ 2 - 14 * r + 3 ≠ 0 :=
    mt (three_mul_sq_sub_fourteen_add_three_eq_zero_iff hr01).mp hdbl
  have hP3 : ababcbP3 r < 0 := ababcbP3_neg_of_mem_Icc ⟨by linarith [hr.1], hr.2.le⟩
  have hP0 : ababcbP0 r < 0 := ababcbP0_neg_of_mem_Icc ⟨by linarith [hr.1], hr.2.le⟩
  have hdisc_neg : Polynomial.cubicDisc (-a3) a2 (-a1) a0 < 0 := by
    have hsym : Polynomial.cubicDisc (-a3) a2 (-a1) a0 = Polynomial.cubicDisc a3 a2 a1 a0 := by
      rw [Polynomial.cubicDisc_def, Polynomial.cubicDisc_def]; ring
    rw [hsym, ababcbFixedPtK_cubicDisc_eq]
    nlinarith [mul_pos (sq_pos_of_ne_zero hdbl0) (sq_pos_of_ne_zero hP3.ne)]
  have hmem : -x ∈ Polynomial.cubicRootSet (-a3) a2 (-a1) a0 := by
    rw [Polynomial.mem_cubicRootSet_iff]
    have heq : -a3 * (-x) ^ 3 + a2 * (-x) ^ 2 + -a1 * (-x) + a0 = ababcbFixedPtK r x := by
      simp only [a3, a2, a1, a0, ababcbFixedPtK_apply]; ring
    rwa [heq]
  linarith [Polynomial.pos_of_mem_cubicRootSet_of_cubicDisc_neg ha3 ha0 hdisc_neg hmem]

/-- Explicit double-root factorization of `ababcbFixedPtK` at `r = ababcbDoubleRootR`. -/
theorem ababcbFixedPtK_at_doubleRootR_factor (x : ℝ) :
    243 * ababcbFixedPtK ababcbDoubleRootR x =
      256 * (x - (Real.sqrt 10 - 3)) ^ 2 *
        (-81 * ababcbDoubleRootR * x - 130 * ababcbDoubleRootR + 24) := by
  set r := ababcbDoubleRootR
  have hlin : 2 * x + 3 * r - 1 = 2 * (x - (Real.sqrt 10 - 3)) := by
    rw [show r = (7 - 2 * Real.sqrt 10) / 3 from ababcbDoubleRootR_def]; ring
  have hid : 243 * ababcbFixedPtK r x - 64 * (2 * x + 3 * r - 1) ^ 2 *
        (-81 * r * x - 130 * r + 24) =
      (3 * r ^ 2 - 14 * r + 3) *
        (r ^ 4 * (81 * x ^ 2 - 1377 * x - 1620) +
          r ^ 3 * (-1080 * x ^ 2 + 5400 * x + 5400) +
          r ^ 2 * (3222 * x ^ 2 - 7362 * x - 6228) +
          r * (-4296 * x ^ 2 - 3792 * x + 3456) +
          1296 * x ^ 3 - 2615 * x ^ 2 + 1643 * x - 512) := by
    rw [ababcbFixedPtK_apply]; ring
  have hzero : 243 * ababcbFixedPtK r x =
      64 * (2 * x + 3 * r - 1) ^ 2 * (-81 * r * x - 130 * r + 24) := by
    linear_combination hid + three_mul_ababcbDoubleRootR_sq *
      (r ^ 4 * (81 * x ^ 2 - 1377 * x - 1620) + r ^ 3 * (-1080 * x ^ 2 + 5400 * x + 5400) +
        r ^ 2 * (3222 * x ^ 2 - 7362 * x - 6228) + r * (-4296 * x ^ 2 - 3792 * x + 3456) +
        1296 * x ^ 3 - 2615 * x ^ 2 + 1643 * x - 512)
  rw [hzero, hlin]; ring

/-- At `r = ababcbDoubleRootR`, `x = √10 - 3 > 0` is the unique nonnegative root of
`ababcbFixedPtK ababcbDoubleRootR x = 0`. -/
theorem ababcbFixedPtK_at_doubleRootR_nonneg_iff {x : ℝ} (hx : 0 ≤ x) :
    ababcbFixedPtK ababcbDoubleRootR x = 0 ↔ x = Real.sqrt 10 - 3 := by
  have hfac := ababcbFixedPtK_at_doubleRootR_factor x
  have hr_pos : 0 < ababcbDoubleRootR := by linarith [ababcbDoubleRootR_bounds.1]
  have hneg : -81 * ababcbDoubleRootR * x - 130 * ababcbDoubleRootR + 24 < 0 := by
    have h1 : -81 * ababcbDoubleRootR * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
    linarith [ababcbDoubleRootR_bounds.1]
  constructor
  · intro hk; rw [hk, mul_zero] at hfac
    have hmul := (mul_eq_zero.mp hfac.symm).resolve_right hneg.ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (by norm_num)))
  · intro hxeq; have h0 : 243 * ababcbFixedPtK ababcbDoubleRootR x = 0 := by rw [hfac, hxeq]; simp
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

end FixedPointEliminationK

end Papers.arxiv_2411_10324
