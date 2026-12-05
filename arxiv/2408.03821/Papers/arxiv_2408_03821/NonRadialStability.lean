module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2408_03821.ChenStability
public import Papers.arxiv_2408_03821.NonRadialCurve

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Leading Minors and Strong Vector Monotonicity on Non-Radial Branches

Formalization of Section 6.2 (lines 2121–2165) of `arXiv:2408.03821v1`:

1. **Leading principal minors `m₁, m₂` on two-equal-stretch points `![λ₁, λ₁, λ₂]`**:
   universal positivity of `biotMinor1`, exact factored formula for `biotMinor2`, and exact
   sign characterization `0 < biotMinor2 M ![λ₁, λ₁, λ₂(λ₁)] ↔ λ* < λ₁` on the non-radial
   curve, together with the repaired algebraic equivalences for
   `(2 - 3 M) λ₁⁴ λ₂² + 3 M + 6 λ₁² + 4`.
2. **Analytic third minor `m₃`, quadratic form decomposition, and vector monotonicity**:
   exact identity `((A + B) * D - 2 * C^2) = (D - C) * deriv (nonRadialLoad M) λ₁` and
   `D - C = (λ₁ - λ₂) * (3 M + 3 λ₁ λ₂ + 4) / (3 λ₁ λ₂^2)` along the non-radial curve,
   yielding an analytic characterization of `PosDef`, `PosSemidef`, and
   `IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M)`: strong monotonicity holds on the entire
   upper (green) branch `λ₁ > λ^♭` and fails everywhere on the lower (red) branch `λ₁ ≤ λ^♭`.

(Energetic stability `\eqref{snr}` and tensor vs. vector monotonicity on non-radial branches are
formalized in `NonRadialEnergetic`.)

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 6.2
  (lines 2121–2165).

## Formalization notes

- In `arXiv:2408.03821v1`, line 2137 places a stray leading minus sign before the fraction for
  `(2 - 3 M) λ₁⁴ λ₂² + 3 M + 6 λ₁² + 4`, and line 2139 writes `4 - 3 M` instead of `-4 - 3 M`
  and reverses `λ₁⁴ ≤ 3 / (3 M - 2)` to `λ₁⁴ ≥ 3 / (3 M - 2)`.
-/

public section

namespace Papers.arxiv_2408_03821

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Leading Minors `m₁, m₂` on Two-Equal-Stretch Configurations -/
section NonRadialMinors

/-- Exact formula for `biotMinor1 M ![lam1, lam1, lam2]` (`lam1 ≠ 0`). -/
theorem biotMinor1_two_equal (M : ℝ) {lam1 lam2 : ℝ} (h1 : lam1 ≠ 0) :
    biotMinor1 M ![lam1, lam1, lam2] =
      ((M / 4 - 1 / 6) * (2 * lam1 ^ 2 * lam2 ^ 2 + 2 / lam1 ^ 2) + 1 / lam1 ^ 2 + 1) := by
  rw [biotMinor1_def]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h1]; ring

/-- For `M > 2 / 3` and any `lam1, lam2 > 0`, `0 < biotMinor1 M ![lam1, lam1, lam2]`. -/
theorem biotMinor1_two_equal_pos {M : ℝ} (hM : 2 / 3 < M) {lam1 lam2 : ℝ} (h1 : 0 < lam1)
    (h2 : 0 < lam2) : 0 < biotMinor1 M ![lam1, lam1, lam2] := by
  rw [biotMinor1_two_equal M h1.ne']
  have hM' : 0 < M / 4 - 1 / 6 := by linarith
  have := h2
  positivity

/-- Difference of the first two symmetric entries `A - B` of
`cgPrincipalBiotJac M ![lam1, lam1, lam2]`. -/
theorem cgPrincipalBiotJac_two_equal_sub (M : ℝ) {lam1 lam2 : ℝ} (h1 : lam1 ≠ 0) :
    cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 - cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 =
      ((2 - 3 * M) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4) / (6 * lam1 ^ 2) := by
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h1]; ring

/-- Sum of the first two symmetric entries `A + B` of `cgPrincipalBiotJac M ![lam1, lam1, lam2]`. -/
theorem cgPrincipalBiotJac_two_equal_add (M : ℝ) {lam1 lam2 : ℝ} (h1 : lam1 ≠ 0) :
    cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 + cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 =
      (3 * (3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4) / (6 * lam1 ^ 2) := by
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h1]; ring

/-- For `M > 2 / 3` and `lam1 > 0`, `A + B > 0`. -/
theorem cgPrincipalBiotJac_two_equal_add_pos {M : ℝ} (hM : 2 / 3 < M) {lam1 : ℝ} (h1 : 0 < lam1)
    (lam2 : ℝ) : 0 < cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 +
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 := by
  rw [cgPrincipalBiotJac_two_equal_add M h1.ne']
  have h3M : 0 < 3 * M - 2 := by linarith
  have h3M4 : 0 < 3 * M + 4 := by linarith
  positivity

/-- Exact factored formula for `biotMinor2 M ![lam1, lam1, lam2]` (`lam1 ≠ 0`). -/
theorem biotMinor2_two_equal (M : ℝ) {lam1 lam2 : ℝ} (h1 : lam1 ≠ 0) :
    biotMinor2 M ![lam1, lam1, lam2] =
      -(((3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 - 3 * M - 6 * lam1 ^ 2 - 4) *
          (3 * (3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4)) /
        (36 * lam1 ^ 4) := by
  rw [biotMinor2_def]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h1]; ring

/-- Sign equivalence for `biotMinor2 M ![lam1, lam1, lam2]` when `M > 2 / 3` and `lam1 > 0`. -/
theorem biotMinor2_two_equal_pos_iff {M : ℝ} (hM : 2 / 3 < M) {lam1 : ℝ} (h1 : 0 < lam1)
    (lam2 : ℝ) :
    0 < biotMinor2 M ![lam1, lam1, lam2] ↔
      0 < (2 - 3 * M) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4 := by
  have hA : cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 1 =
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 := by
    simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hB : cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 0 =
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 := by
    rw [cgPrincipalBiotJac_def]; rfl
  have hm2 : biotMinor2 M ![lam1, lam1, lam2] =
      (cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 -
          cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1) *
        (cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 +
          cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1) := by
    rw [biotMinor2_def, hA, hB]; ring
  rw [hm2, mul_pos_iff_of_pos_right (cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2),
    cgPrincipalBiotJac_two_equal_sub M h1.ne', div_pos_iff_of_pos_right (by positivity)]

/-- Along `lam2 = nonRadialStretch2 M lam1`, `A - B = (lam1 - lam2) / lam1`. -/
theorem cgPrincipalBiotJac_nonRadialCurve_sub {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    cgPrincipalBiotJac M ![lam1, lam1, nonRadialStretch2 M lam1] 0 0 -
        cgPrincipalBiotJac M ![lam1, lam1, nonRadialStretch2 M lam1] 0 1 =
      (lam1 - nonRadialStretch2 M lam1) / lam1 := by
  set lam2 := nonRadialStretch2 M lam1
  have hq : (3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 - 6 * lam1 * lam2 - (3 * M + 4) = 0 :=
    nonRadialStretch2_quad hM h1.ne'
  rw [cgPrincipalBiotJac_two_equal_sub M h1.ne']
  have hnum : (2 - 3 * M) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4 =
      6 * lam1 * (lam1 - lam2) := by linear_combination -hq
  rw [hnum]; field_simp [h1.ne']

/-- Exact square-root identity on the non-radial curve (correcting the sign in line 2137). -/
theorem nonRadialCurve_m2_factor_eq {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    (2 - 3 * M) * lam1 ^ 4 * nonRadialStretch2 M lam1 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4 =
      6 * ((3 * M - 2) * lam1 ^ 4 - 3 - Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9)) /
        ((3 * M - 2) * lam1 ^ 2) := by
  have hAB := cgPrincipalBiotJac_nonRadialCurve_sub hM h1
  rw [cgPrincipalBiotJac_two_equal_sub M h1.ne'] at hAB
  have hmul := congrArg (· * (6 * lam1 ^ 2)) hAB
  simp only [div_mul_cancel₀ _ (show 6 * lam1 ^ 2 ≠ 0 by positivity)] at hmul
  rw [hmul, nonRadialStretch2_def]
  set R := Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9)
  have h3M : 0 < 3 * M - 2 := by linarith
  have hd1 : (3 * M - 2) * lam1 ^ 3 ≠ 0 := by positivity
  have hd2 : (3 * M - 2) * lam1 ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hd2]
  have hlam : lam1 ^ 2 * lam1⁻¹ = lam1 := by
    rw [sq, mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]
  calc (lam1 - (R + 3) / ((3 * M - 2) * lam1 ^ 3)) / lam1 * (6 * lam1 ^ 2) *
        ((3 * M - 2) * lam1 ^ 2)
      = 6 * (lam1 ^ 2 * lam1⁻¹) *
          (lam1 * ((3 * M - 2) * lam1 ^ 2) -
            (R + 3) * (((3 * M - 2) * lam1 ^ 3)⁻¹ * ((3 * M - 2) * lam1 ^ 2))) := by
          simp only [div_eq_mul_inv]; ring
    _ = 6 * lam1 *
          ((3 * M - 2) * lam1 ^ 3 -
            ((R + 3) * (((3 * M - 2) * lam1 ^ 3)⁻¹ * ((3 * M - 2) * lam1 ^ 3) * lam1⁻¹))) := by
          rw [hlam]
          have hd_eq : ((3 * M - 2) * lam1 ^ 3)⁻¹ * ((3 * M - 2) * lam1 ^ 2) =
              ((3 * M - 2) * lam1 ^ 3)⁻¹ * ((3 * M - 2) * lam1 ^ 3) * lam1⁻¹ := by
            field_simp [h1.ne', h3M.ne']
          rw [hd_eq]; ring
    _ = 6 * lam1 * ((3 * M - 2) * lam1 ^ 3 - (R + 3) * lam1⁻¹) := by
          rw [inv_mul_cancel₀ hd1, one_mul]
    _ = 6 * ((3 * M - 2) * lam1 ^ 4 - (R + 3) * (lam1 * lam1⁻¹)) := by ring
    _ = 6 * ((3 * M - 2) * lam1 ^ 4 - 3 - R) := by
          rw [mul_inv_cancel₀ h1.ne', mul_one]; ring

private lemma nonRadialCurve_pos_rad_diff_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    0 < (3 * M - 2) * lam1 ^ 4 - 3 - Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9) ↔
      3 / (3 * M - 2) < lam1 ^ 4 ∧ 0 < -4 - 3 * M - 6 * lam1 ^ 2 + (3 * M - 2) * lam1 ^ 6 := by
  set a := 3 * M - 2; set R := Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9)
  have ha : 0 < a := by dsimp [a]; linarith
  have h4 : 0 < 3 * M + 4 := by linarith
  have hrad_pos : 0 < (9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9 := by
    rw [show (9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9 = a * (3 * M + 4) * lam1 ^ 2 + 9 by
      dsimp [a]; ring]
    positivity
  have hrad : 0 ≤ (9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9 := hrad_pos.le
  have hRpos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hRsq : R ^ 2 = (9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9 := Real.sq_sqrt hrad
  have hpoly_id : (a * lam1 ^ 4 - 3) ^ 2 - R ^ 2 =
      a * lam1 ^ 2 * (-4 - 3 * M - 6 * lam1 ^ 2 + a * lam1 ^ 6) := by
    rw [hRsq]; dsimp [a]; ring
  constructor
  · intro hgt
    have h1' : 0 < a * lam1 ^ 4 - 3 := by linarith
    have hlam4 : 3 / a < lam1 ^ 4 := (div_lt_iff₀ ha).mpr (by linarith)
    have hsq : R ^ 2 < (a * lam1 ^ 4 - 3) ^ 2 := by nlinarith
    have hmul : 0 < a * lam1 ^ 2 * (-4 - 3 * M - 6 * lam1 ^ 2 + a * lam1 ^ 6) := by
      linarith [hpoly_id]
    exact ⟨hlam4, (mul_pos_iff_of_pos_left (by positivity)).mp hmul⟩
  · rintro ⟨hlam4, hpoly⟩
    have h1' : 0 < a * lam1 ^ 4 - 3 := by
      have := (div_lt_iff₀ ha).mp hlam4; linarith
    have hsq : R ^ 2 < (a * lam1 ^ 4 - 3) ^ 2 := by
      have : 0 < a * lam1 ^ 2 * (-4 - 3 * M - 6 * lam1 ^ 2 + a * lam1 ^ 6) := by positivity
      linarith [hpoly_id]
    nlinarith

/-- Repaired algebraic equivalence from line 2137 for the `m_2` positivity factor along the curve.
-/
theorem nonRadialCurve_m2_factor_pos_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    0 < (2 - 3 * M) * lam1 ^ 4 * nonRadialStretch2 M lam1 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4 ↔
      3 / (3 * M - 2) < lam1 ^ 4 ∧
        0 < -4 - 3 * M - 6 * lam1 ^ 2 + (3 * M - 2) * lam1 ^ 6 := by
  rw [nonRadialCurve_m2_factor_eq hM h1]
  have h3M : 0 < 3 * M - 2 := by linarith
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by norm_num)]
  exact nonRadialCurve_pos_rad_diff_iff hM h1

/-- Repaired implication from line 2139: `-4 - 3 M - 6 λ₁² + (3 M - 2) λ₁⁶ > 0` alone already
forces `λ₁⁴ > 3 / (3 M - 2)` (and hence `critRadialStretch M < λ₁`). -/
theorem lt_pow_four_of_neg_critPoly {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1)
    (hpoly : 0 < -4 - 3 * M - 6 * lam1 ^ 2 + (3 * M - 2) * lam1 ^ 6) :
    3 / (3 * M - 2) < lam1 ^ 4 := by
  have h3M : 0 < 3 * M - 2 := by linarith
  by_contra hle; push Not at hle
  have hmul : (3 * M - 2) * lam1 ^ 4 ≤ 3 := by
    have := mul_le_mul_of_nonneg_left hle h3M.le
    rwa [mul_div_cancel₀ _ h3M.ne'] at this
  have hmul2 : (3 * M - 2) * lam1 ^ 6 ≤ 3 * lam1 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul (sq_nonneg lam1)
    linarith [show (3 * M - 2) * lam1 ^ 4 * lam1 ^ 2 = (3 * M - 2) * lam1 ^ 6 by ring]
  have hM0 : 0 < M := by linarith
  linarith [sq_pos_of_pos h1]

/-- Sign characterization of `biotMinor2` on the non-radial curve:
`0 < biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] ↔ critRadialStretch M < lam1`. -/
theorem biotMinor2_nonRadialCurve_pos_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    0 < biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] ↔ critRadialStretch M < lam1 := by
  rw [biotMinor2_two_equal_pos_iff hM h1, nonRadialCurve_m2_factor_pos_iff hM h1]
  refine ⟨fun ⟨_, hp⟩ ↦ (critPoly_sq_neg_iff hM h1).mp ?_, fun hlt ↦ ?_⟩
  · rw [critPoly_def]; linarith [show (lam1 ^ 2) ^ 3 = lam1 ^ 6 by ring]
  · have hcp : 0 < -4 - 3 * M - 6 * lam1 ^ 2 + (3 * M - 2) * lam1 ^ 6 := by
      have := (critPoly_sq_neg_iff hM h1).mpr hlt
      rw [critPoly_def] at this; linarith [show (lam1 ^ 2) ^ 3 = lam1 ^ 6 by ring]
    exact ⟨lt_pow_four_of_neg_critPoly hM h1 hcp, hcp⟩

/-- Zero locus of `biotMinor2` on the non-radial curve:
`biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] = 0 ↔ lam1 = critRadialStretch M`. -/
theorem biotMinor2_nonRadialCurve_eq_zero_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] = 0 ↔ lam1 = critRadialStretch M := by
  set lam2 := nonRadialStretch2 M lam1
  have hA : cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 1 =
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 := by
    simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hB : cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 0 =
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 := by
    rw [cgPrincipalBiotJac_def]; rfl
  have hm2 : biotMinor2 M ![lam1, lam1, lam2] =
      (cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 -
          cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1) *
        (cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 +
          cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1) := by
    rw [biotMinor2_def, hA, hB]; ring
  rw [hm2, mul_eq_zero, or_iff_left (cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2).ne',
    cgPrincipalBiotJac_nonRadialCurve_sub hM h1, div_eq_zero_iff, or_iff_left h1.ne', sub_eq_zero,
    eq_comm, nonRadialStretch2_eq_self_iff hM h1]

/-- Negativity locus of `biotMinor2` on the non-radial curve:
`biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] < 0 ↔ lam1 < critRadialStretch M`. -/
theorem biotMinor2_nonRadialCurve_neg_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] < 0 ↔ lam1 < critRadialStretch M := by
  rcases lt_trichotomy lam1 (critRadialStretch M) with hlt | heq | hgt
  · constructor
    · intro _; exact hlt
    · intro _
      have hnp : ¬ 0 < biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] := by
        rw [biotMinor2_nonRadialCurve_pos_iff hM h1]; exact not_lt.mpr hlt.le
      have hnz : biotMinor2 M ![lam1, lam1, nonRadialStretch2 M lam1] ≠ 0 :=
        mt (biotMinor2_nonRadialCurve_eq_zero_iff hM h1).mp hlt.ne
      exact lt_of_le_of_ne (not_lt.mp hnp) hnz
  · constructor
    · intro hneg
      have hz := (biotMinor2_nonRadialCurve_eq_zero_iff hM h1).mpr heq
      linarith
    · intro hlt; exact absurd heq hlt.ne
  · constructor
    · intro hneg
      have hp := (biotMinor2_nonRadialCurve_pos_iff hM h1).mpr hgt
      linarith
    · intro hlt; exact absurd hlt (not_lt.mpr hgt.le)

/-- Necessity of `critRadialStretch M < lam1` for positive definiteness of `D T̂` (and local strong
vector monotonicity of `cgPrincipalBiot M`) along the non-radial curve. -/
theorem critRadialStretch_lt_of_posDef_nonRadialCurve {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1)
    (hpd : (cgPrincipalBiotJac M ![lam1, lam1, nonRadialStretch2 M lam1]).PosDef) :
    critRadialStretch M < lam1 := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff] at hpd
  exact (biotMinor2_nonRadialCurve_pos_iff hM h1).mp
    (by simpa only [biotMinor2_def] using hpd.2.2.1)

end NonRadialMinors

/-! ### Section 2: Third Minor `m₃`, Schur Complement Identity, and Strong Monotonicity -/
section ThirdMinorAndMonotonicity

private lemma cgPrincipalBiotJac_two_equal_entries (M lam1 lam2 : ℝ) :
    cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 0 =
        cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 ∧
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 1 =
        cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 ∧
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 1 2 =
        cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 2 ∧
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 2 0 =
        cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 2 ∧
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 2 1 =
        cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

/-- Exact orthogonal quadratic-form decomposition of `cgPrincipalBiotJac M ![lam1, lam1, lam2]` for
any positive two-equal-stretch vector `![lam1, lam1, lam2]`. -/
theorem cgPrincipalBiotJac_two_equal_quadForm {M : ℝ} (hM : 2 / 3 < M) {lam1 : ℝ} (h1 : 0 < lam1)
    (lam2 : ℝ) (x : Fin 3 → ℝ) :
    let J := cgPrincipalBiotJac M ![lam1, lam1, lam2]
    let A := J 0 0; let B := J 0 1; let C := J 0 2; let D := J 2 2
    x ⬝ᵥ (J *ᵥ x) =
      ((A - B) / 2) * (x 0 - x 1) ^ 2 +
        ((A + B) / 2) * (x 0 + x 1 + (2 * C / (A + B)) * x 2) ^ 2 +
        (((A + B) * D - 2 * C ^ 2) / (A + B)) * x 2 ^ 2 := by
  dsimp only
  have hAB : cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 0 +
      cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 1 ≠ 0 :=
    (cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2).ne'
  obtain ⟨hJ10, hJ11, hJ12, hJ20, hJ21⟩ := cgPrincipalBiotJac_two_equal_entries M lam1 lam2
  simp only [dotProduct, mulVec, Fin.sum_univ_three, hJ10, hJ11, hJ12, hJ20, hJ21]
  field_simp [hAB]; ring

/-- Exact factorization `m₃^Biot = (A - B) * ((A + B) * D - 2 * C^2)` on `![lam1, lam1, lam2]`. -/
theorem biotMinor3_two_equal_eq (M lam1 lam2 : ℝ) :
    let J := cgPrincipalBiotJac M ![lam1, lam1, lam2]
    biotMinor3 M ![lam1, lam1, lam2] =
      (J 0 0 - J 0 1) * ((J 0 0 + J 0 1) * J 2 2 - 2 * J 0 2 ^ 2) := by
  dsimp only
  obtain ⟨hJ10, hJ11, hJ12, hJ20, hJ21⟩ := cgPrincipalBiotJac_two_equal_entries M lam1 lam2
  rw [biotMinor3_def, det_fin_three, hJ10, hJ11, hJ12, hJ20, hJ21]; ring

/-- Along `lam2 = nonRadialStretch2 M lam1`,
`D - C = (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 * lam2 ^ 2)`. -/
theorem cgPrincipalBiotJac_nonRadialCurve_sub_DC {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    let lam2 := nonRadialStretch2 M lam1
    let J := cgPrincipalBiotJac M ![lam1, lam1, lam2]
    J 2 2 - J 0 2 =
      (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 * lam2 ^ 2) := by
  dsimp only
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hq : (3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 - 6 * lam1 * lam2 - (3 * M + 4) = 0 :=
    nonRadialStretch2_quad hM h1.ne'
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h1.ne', h2.ne']
  linear_combination (lam1 - 2 * lam2) * hq

/-- Differentiation along the non-radial curve yields
`((A + B) * D - 2 * C^2) = (D - C) * deriv (nonRadialLoad M) lam1`. -/
theorem cgPrincipalBiotJac_nonRadialCurve_schur_eq {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    let lam2 := nonRadialStretch2 M lam1
    let J := cgPrincipalBiotJac M ![lam1, lam1, lam2]
    (J 0 0 + J 0 1) * J 2 2 - 2 * J 0 2 ^ 2 =
      (J 2 2 - J 0 2) * deriv (nonRadialLoad M) lam1 := by
  dsimp only
  set lam2 := nonRadialStretch2 M lam1
  set d2 := -(9 / lam1 ^ 4 + (2 * (9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 27) /
      (lam1 ^ 4 * Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * lam1 ^ 2 + 9))) / (3 * M - 2)
  have hd2 : HasDerivAt (nonRadialStretch2 M) d2 lam1 := hasDerivAt_nonRadialStretch2 hM h1
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![t, t, nonRadialStretch2 M t]
  have hγd : HasDerivAt γ ![1, 1, d2] lam1 := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']; intro i; fin_cases i
    · exact (hasDerivAt_id lam1).hasFDerivAt.congr_fderiv (by ext; simp)
    · exact (hasDerivAt_id lam1).hasFDerivAt.congr_fderiv (by ext; simp)
    · exact hd2.hasFDerivAt.congr_fderiv (by ext; simp)
  have hγpos : ∀ i : Fin 3, 0 < γ lam1 i := fun i ↦ by
    fin_cases i <;> first | exact h1 | exact nonRadialStretch2_pos hM h1
  have hcomp := (hasFDerivAt_cgPrincipalBiot M hγpos).comp_hasDerivAt lam1 hγd
  have hT_eq : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 3,
      cgPrincipalBiot M (γ t) i = nonRadialLoad M t := fun _ ht i ↦
    cgPrincipalBiot_nonRadialCurve_eq hM ht i
  have hT0 : HasDerivAt (fun t ↦ cgPrincipalBiot M (γ t) 0) (deriv (nonRadialLoad M) lam1) lam1 :=
    (hasDerivAt_nonRadialLoad hM h1).deriv ▸ (hasDerivAt_nonRadialLoad hM h1).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds h1] with t ht using hT_eq t ht 0)
  have hT2 : HasDerivAt (fun t ↦ cgPrincipalBiot M (γ t) 2) (deriv (nonRadialLoad M) lam1) lam1 :=
    (hasDerivAt_nonRadialLoad hM h1).deriv ▸ (hasDerivAt_nonRadialLoad hM h1).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds h1] with t ht using hT_eq t ht 2)
  have hc0 : HasDerivAt (fun t ↦ cgPrincipalBiot M (γ t) 0)
      ((cgPrincipalBiotJac M (γ lam1) *ᵥ ![1, 1, d2]) 0) lam1 := by
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        lam1 hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using hp
  have hc2 : HasDerivAt (fun t ↦ cgPrincipalBiot M (γ t) 2)
      ((cgPrincipalBiotJac M (γ lam1) *ᵥ ![1, 1, d2]) 2) lam1 := by
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt
        lam1 hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using hp
  have heq0 := hc0.unique hT0
  have heq2 := hc2.unique hT2
  obtain ⟨_, _, _, hJ20, hJ21⟩ := cgPrincipalBiotJac_two_equal_entries M lam1 lam2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at heq0 heq2
  dsimp only [γ] at heq0 heq2
  rw [hJ20, hJ21] at heq2
  linear_combination cgPrincipalBiotJac M ![lam1, lam1, lam2] 2 2 * heq0 -
    cgPrincipalBiotJac M ![lam1, lam1, lam2] 0 2 * heq2

/-- Exact analytic formula for the third principal minor `biotMinor3` along the non-radial curve:
`m₃^Biot(λ₁, λ₁, λ₂) = ((λ₁ - λ₂)^2 * (3 M + 3 λ₁ λ₂ + 4) / (3 λ₁^2 λ₂^2)) * ℓ'(λ₁)`. -/
theorem biotMinor3_nonRadialCurve_eq {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    let lam2 := nonRadialStretch2 M lam1
    biotMinor3 M ![lam1, lam1, lam2] =
      ((lam1 - lam2) ^ 2 * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 ^ 2 * lam2 ^ 2)) *
        deriv (nonRadialLoad M) lam1 := by
  dsimp only
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  rw [biotMinor3_two_equal_eq, cgPrincipalBiotJac_nonRadialCurve_schur_eq hM h1,
    cgPrincipalBiotJac_nonRadialCurve_sub hM h1, cgPrincipalBiotJac_nonRadialCurve_sub_DC hM h1]
  dsimp only [lam2]
  field_simp [h1.ne', h2.ne']

/-- Sign equivalence for `biotMinor3` along the non-radial curve:
`0 < m₃^Biot(λ₁, λ₁, λ₂) ↔ λ^♭ < λ₁`. -/
theorem biotMinor3_nonRadialCurve_pos_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    0 < biotMinor3 M ![lam1, lam1, nonRadialStretch2 M lam1] ↔ nonRadialMinStretch M < lam1 := by
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hM0 : 0 < M := by linarith
  have h3M4 : 0 < 3 * M + 3 * lam1 * lam2 + 4 := by positivity
  rw [biotMinor3_nonRadialCurve_eq hM h1]
  have hd_iff : 0 < deriv (nonRadialLoad M) lam1 ↔ nonRadialMinStretch M < lam1 := by
    rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
    exact (strictMonoOn_deriv_nonRadialLoad hM).lt_iff_lt (nonRadialMinStretch_pos M) h1
  constructor
  · intro hp
    have hne : lam1 - lam2 ≠ 0 := fun hz ↦ by
      dsimp only [lam2] at hz
      rw [hz] at hp
      simp at hp
    have hcoeff : 0 < (lam1 - lam2) ^ 2 * (3 * M + 3 * lam1 * lam2 + 4) /
        (3 * lam1 ^ 2 * lam2 ^ 2) :=
      div_pos (mul_pos (sq_pos_of_ne_zero hne) h3M4) (by positivity)
    exact hd_iff.mp ((mul_pos_iff_of_pos_left hcoeff).mp hp)
  · intro hgt
    have hlt_star : critRadialStretch M < lam1 :=
      (critRadialStretch_lt_nonRadialMinStretch hM).trans hgt
    have hlam2_lt : lam2 < lam1 := (nonRadialStretch2_lt_iff hM h1).mpr hlt_star
    have hcoeff : 0 < (lam1 - lam2) ^ 2 * (3 * M + 3 * lam1 * lam2 + 4) /
        (3 * lam1 ^ 2 * lam2 ^ 2) :=
      div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hlam2_lt.ne')) h3M4) (by positivity)
    exact mul_pos hcoeff (hd_iff.mpr hgt)

/-- Zero locus of `biotMinor3` along the non-radial curve (`lam1 = critRadialStretch M ∨
lam1 = nonRadialMinStretch M`). -/
theorem biotMinor3_nonRadialCurve_eq_zero_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    biotMinor3 M ![lam1, lam1, nonRadialStretch2 M lam1] = 0 ↔
      lam1 = critRadialStretch M ∨ lam1 = nonRadialMinStretch M := by
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hM0 : 0 < M := by linarith
  have h3M4 : 3 * M + 3 * lam1 * lam2 + 4 ≠ 0 := by positivity
  rw [biotMinor3_nonRadialCurve_eq hM h1, mul_eq_zero, div_eq_zero_iff,
    or_iff_left (by positivity : 3 * lam1 ^ 2 * lam2 ^ 2 ≠ 0), mul_eq_zero,
    or_iff_left h3M4, sq_eq_zero_iff, sub_eq_zero, eq_comm,
    nonRadialStretch2_eq_self_iff hM h1]
  refine or_congr_right ?_
  rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
  exact ⟨fun hz ↦ (strictMonoOn_deriv_nonRadialLoad hM).injOn h1 (nonRadialMinStretch_pos M) hz,
    fun heq ↦ congrArg _ heq⟩

/-- Negativity locus of `biotMinor3` along the non-radial curve:
`m₃^Biot(λ₁, λ₁, λ₂) < 0 ↔ λ₁ < λ^♭ ∧ λ₁ ≠ λ*`. -/
theorem biotMinor3_nonRadialCurve_neg_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    biotMinor3 M ![lam1, lam1, nonRadialStretch2 M lam1] < 0 ↔
      lam1 < nonRadialMinStretch M ∧ lam1 ≠ critRadialStretch M := by
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hM0 : 0 < M := by linarith
  have h3M4 : 0 < 3 * M + 3 * lam1 * lam2 + 4 := by positivity
  rw [biotMinor3_nonRadialCurve_eq hM h1, mul_neg_iff]
  have hd_iff : deriv (nonRadialLoad M) lam1 < 0 ↔ lam1 < nonRadialMinStretch M := by
    rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
    exact (strictMonoOn_deriv_nonRadialLoad hM).lt_iff_lt h1 (nonRadialMinStretch_pos M)
  have hnn : 0 ≤ (lam1 - lam2) ^ 2 * (3 * M + 3 * lam1 * lam2 + 4) /
      (3 * lam1 ^ 2 * lam2 ^ 2) := by positivity
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, _⟩)
    · have hne : lam1 ≠ lam2 := fun h ↦ by
        have hz : lam1 - lam2 = 0 := sub_eq_zero.mpr h
        rw [hz] at hpos
        norm_num at hpos
      exact ⟨hd_iff.mp hneg, fun hc ↦ hne ((nonRadialStretch2_eq_self_iff hM h1).mpr hc).symm⟩
    · linarith
  · rintro ⟨hlt, hne⟩
    have hne2 : lam1 - lam2 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne ((nonRadialStretch2_eq_self_iff hM h1).mp h.symm)
    exact Or.inl ⟨div_pos (mul_pos (sq_pos_of_ne_zero hne2) h3M4) (by positivity), hd_iff.mpr hlt⟩

/-- **Positive definiteness characterization along the non-radial curve**: `D T̂(λ₁, λ₁, λ₂)` is
positive definite if and only if `nonRadialMinStretch M < λ₁` (strictly on the green branch). -/
theorem posDef_cgPrincipalBiotJac_nonRadialCurve_iff {M lam1 : ℝ} (hM : 2 / 3 < M)
    (h1 : 0 < lam1) :
    (cgPrincipalBiotJac M ![lam1, lam1, nonRadialStretch2 M lam1]).PosDef ↔
      nonRadialMinStretch M < lam1 := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  constructor
  · rintro ⟨_, _, _, h3⟩
    exact (biotMinor3_nonRadialCurve_pos_iff hM h1).mp (by simpa only [biotMinor3_def] using h3)
  · intro hgt
    have hlt_star : critRadialStretch M < lam1 :=
      (critRadialStretch_lt_nonRadialMinStretch hM).trans hgt
    exact ⟨cgPrincipalBiotJac_isSymm M _,
      by rw [← biotMinor1_def]; exact biotMinor1_two_equal_pos hM h1 (nonRadialStretch2_pos hM h1),
      by rw [← biotMinor2_def]; exact (biotMinor2_nonRadialCurve_pos_iff hM h1).mpr hlt_star,
      by rw [← biotMinor3_def]; exact (biotMinor3_nonRadialCurve_pos_iff hM h1).mpr hgt⟩

/-- **Positive semidefiniteness characterization along the non-radial curve**: `D T̂(λ₁, λ₁, λ₂)`
is positive semidefinite iff `nonRadialMinStretch M ≤ λ₁ ∨ λ₁ = critRadialStretch M`. -/
theorem posSemidef_cgPrincipalBiotJac_nonRadialCurve_iff {M lam1 : ℝ} (hM : 2 / 3 < M)
    (h1 : 0 < lam1) :
    (cgPrincipalBiotJac M ![lam1, lam1, nonRadialStretch2 M lam1]).PosSemidef ↔
      nonRadialMinStretch M ≤ lam1 ∨ lam1 = critRadialStretch M := by
  set lam2 := nonRadialStretch2 M lam1
  set J := cgPrincipalBiotJac M ![lam1, lam1, lam2]
  have hAB : 0 < J 0 0 + J 0 1 := cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hlt, hne⟩
    rcases lt_trichotomy lam1 (critRadialStretch M) with hl | rfl | hg
    · have hlam_lt : lam1 < lam2 := (lt_nonRadialStretch2_iff hM h1).mpr hl
      have hq := hquad ![1, -1, 0]
      simp only [star_trivial] at hq
      rw [cgPrincipalBiotJac_two_equal_quadForm hM h1 lam2 ![1, -1, 0],
        cgPrincipalBiotJac_nonRadialCurve_sub hM h1] at hq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hq
      have hz : (1 : ℝ) + (-1) + 2 * J 0 2 / (J 0 0 + J 0 1) * 0 = 0 := by ring
      rw [hz] at hq
      have hneg : (lam1 - lam2) / lam1 / 2 * (1 - (-1)) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos
          (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hlam_lt) h1) two_pos)
          (by norm_num)
      linarith
    · exact absurd rfl hne
    · let w : Fin 3 → ℝ := ![-J 0 2, -J 0 2, J 0 0 + J 0 1]
      have hq := hquad w
      simp only [star_trivial] at hq
      rw [cgPrincipalBiotJac_two_equal_quadForm hM h1 lam2 w,
        cgPrincipalBiotJac_nonRadialCurve_schur_eq hM h1,
        cgPrincipalBiotJac_nonRadialCurve_sub_DC hM h1] at hq
      have hwmid : w 0 + w 1 + 2 * J 0 2 / (J 0 0 + J 0 1) * w 2 = 0 := by
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hAB.ne']; ring
      have hw01 : w 0 - w 1 = 0 := by simp [w]
      have hw2 : w 2 = J 0 0 + J 0 1 := rfl
      have hq' : 0 ≤ (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 * lam2 ^ 2) *
          deriv (nonRadialLoad M) lam1 / (J 0 0 + J 0 1) * (J 0 0 + J 0 1) ^ 2 := by
        change 0 ≤ (J 0 0 - J 0 1) / 2 * (w 0 - w 1) ^ 2 +
            (J 0 0 + J 0 1) / 2 * (w 0 + w 1 + 2 * J 0 2 / (J 0 0 + J 0 1) * w 2) ^ 2 +
            (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 * lam2 ^ 2) *
              deriv (nonRadialLoad M) lam1 / (J 0 0 + J 0 1) * w 2 ^ 2 at hq
        rw [hw01, hwmid, hw2] at hq
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] using hq
      have hlam_gt : lam2 < lam1 := (nonRadialStretch2_lt_iff hM h1).mpr hg
      have h2 := nonRadialStretch2_pos hM h1
      have hM0 : 0 < M := by linarith
      have h3M4 : 0 < 3 * M + 3 * lam1 * lam2 + 4 := by positivity
      have hDC : 0 < (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) / (3 * lam1 * lam2 ^ 2) :=
        div_pos (mul_pos (sub_pos.mpr hlam_gt) h3M4) (by positivity)
      have hdl : deriv (nonRadialLoad M) lam1 < 0 := by
        rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
        exact strictMonoOn_deriv_nonRadialLoad hM h1 (nonRadialMinStretch_pos M) hlt
      have hschur_neg : (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) /
          (3 * lam1 * lam2 ^ 2) * deriv (nonRadialLoad M) lam1 / (J 0 0 + J 0 1) *
          (J 0 0 + J 0 1) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hDC hdl) hAB)
          (sq_pos_of_pos hAB)
      linarith [hq', hschur_neg]
  · rintro (hle | rfl)
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr (cgPrincipalBiotJac_isSymm M _), fun x ↦ ?_⟩
      simp only [star_trivial]
      rw [cgPrincipalBiotJac_two_equal_quadForm hM h1 lam2 x,
        cgPrincipalBiotJac_nonRadialCurve_sub hM h1,
        cgPrincipalBiotJac_nonRadialCurve_schur_eq hM h1,
        cgPrincipalBiotJac_nonRadialCurve_sub_DC hM h1]
      have hstar : 0 < critRadialStretch M := critRadialStretch_pos M
      have hgt_star : critRadialStretch M < lam1 :=
        (critRadialStretch_lt_nonRadialMinStretch hM).trans_le hle
      have hlam_gt : lam2 < lam1 := (nonRadialStretch2_lt_iff hM h1).mpr hgt_star
      have h2 := nonRadialStretch2_pos hM h1
      have hM0 : 0 < M := by linarith
      have h3M4 : 0 < 3 * M + 3 * lam1 * lam2 + 4 := by positivity
      have hdl : 0 ≤ deriv (nonRadialLoad M) lam1 := by
        rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
        exact (strictMonoOn_deriv_nonRadialLoad hM).monotoneOn (nonRadialMinStretch_pos M) h1 hle
      have hAB_nn : 0 ≤ (lam1 - lam2) / lam1 := div_nonneg (sub_nonneg.mpr hlam_gt.le) h1.le
      have hDC_nn : 0 ≤ (lam1 - lam2) * (3 * M + 3 * lam1 * lam2 + 4) /
          (3 * lam1 * lam2 ^ 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hlam_gt.le) h3M4.le) (by positivity)
      positivity
    · change (cgPrincipalBiotJac M ![critRadialStretch M, critRadialStretch M,
          nonRadialStretch2 M (critRadialStretch M)]).IsHermitian ∧
        ∀ x : Fin 3 → ℝ, 0 ≤ star x ⬝ᵥ
          (cgPrincipalBiotJac M ![critRadialStretch M, critRadialStretch M,
            nonRadialStretch2 M (critRadialStretch M)] *ᵥ x)
      rw [nonRadialStretch2_critRadialStretch hM, ← Matrix.posSemidef_iff_dotProduct_mulVec]
      exact (posSemidef_cgPrincipalBiotJac_radial_iff hM h1).mpr le_rfl

private lemma posDef_cgPrincipalBiotJac_of_isLocallyStronglyVecMonotoneAt {M : ℝ}
    {v0 : Fin 3 → ℝ} (hv0 : ∀ i, 0 < v0 i)
    (hmono : IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) v0) :
    (cgPrincipalBiotJac M v0).PosDef := by
  obtain ⟨c, hc, ε, hε, hbound⟩ := hmono
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (cgPrincipalBiotJac_isSymm M v0), fun dir hdir ↦ ?_⟩
  have hdir_pos : 0 < dir ⬝ᵥ dir := dotProduct_self_fin3_pos_of_ne_zero hdir
  have hdir_norm_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir
  have hv_min : ∃ m > 0, ∀ i : Fin 3, m ≤ v0 i :=
    ⟨min (v0 0) (min (v0 1) (v0 2)), lt_min (hv0 0) (lt_min (hv0 1) (hv0 2)), fun i ↦ by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hv_min
  have hfd_at : HasFDerivAt (cgPrincipalBiot M)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (cgPrincipalBiotJac M v0)))
      (v0 + (0 : ℝ) • dir) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_cgPrincipalBiot M hv0
  have hfd := hfd_at.comp_hasDerivAt 0 (show HasDerivAt (fun t : ℝ ↦ v0 + t • dir) dir 0 by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add v0)
  let dotDir : (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u ⬝ᵥ dir, map_add' := fun a b ↦ add_dotProduct a b dir
      map_smul' := fun r a ↦ smul_dotProduct r a dir }
  have htend : Tendsto (fun t : ℝ ↦
      (t⁻¹ • (cgPrincipalBiot M (v0 + t • dir) - cgPrincipalBiot M v0)) ⬝ᵥ dir)
      (𝓝[≠] 0) (𝓝 ((LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (cgPrincipalBiotJac M v0)) dir) ⬝ᵥ dir)) := by
    refine ((dotDir.continuous.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hfd)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [dotDir, slope_def_module, zero_smul]
  have hev_ge : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      c * (dir ⬝ᵥ dir) ≤
        (t⁻¹ • (cgPrincipalBiot M (v0 + t • dir) - cgPrincipalBiot M v0)) ⬝ᵥ dir := by
    have hlt_ball : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        |t| < min (m / (2 * ‖dir‖)) (ε / (2 * ‖dir‖)) := by
      have hm1 : Set.Iio (min (m / (2 * ‖dir‖)) (ε / (2 * ‖dir‖))) ∈ 𝓝 (|(0 : ℝ)|) := by
        rw [abs_zero]; exact Iio_mem_nhds (lt_min (by positivity) (by positivity))
      exact (continuous_abs.continuousAt.eventually hm1).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt_ball, self_mem_nhdsWithin] with t ht ht0
    have htm : |t| * ‖dir‖ < m / 2 := by
      have := lt_of_lt_of_le ht (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have htε : |t| * ‖dir‖ < ε / 2 := by
      have := lt_of_lt_of_le ht (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hw_pos : ∀ i : Fin 3, 0 < (v0 + t • dir) i := fun i ↦ by
      have hbi : |t * dir i| ≤ |t| * ‖dir‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm dir i) (abs_nonneg t)
      have := (abs_lt.mp (lt_of_le_of_lt hbi htm)).1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hm_le i]
    have hw_ne : v0 + t • dir ≠ v0 := fun heq ↦ hdir <| by
      have : t • dir = 0 := by simpa using congrArg (· - v0) heq
      exact (smul_eq_zero.mp this).resolve_left ht0
    have hw_norm : ‖(v0 + t • dir) - v0‖ < ε := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; linarith [hε]
    have hstrict := hbound (v0 + t • dir) hw_pos hw_ne hw_norm
    rw [add_sub_cancel_left] at hstrict
    have hdot_dir : (t • dir) ⬝ᵥ (t • dir) = t ^ 2 * (dir ⬝ᵥ dir) := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    have hdot_f : (cgPrincipalBiot M (v0 + t • dir) - cgPrincipalBiot M v0) ⬝ᵥ (t • dir) =
        t ^ 2 * ((t⁻¹ • (cgPrincipalBiot M (v0 + t • dir) - cgPrincipalBiot M v0)) ⬝ᵥ dir) := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; field_simp [ht0]
    rw [hdot_dir, hdot_f] at hstrict
    have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    nlinarith
  have hlim_le : c * (dir ⬝ᵥ dir) ≤
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (cgPrincipalBiotJac M v0)) dir) ⬝ᵥ dir :=
    ge_of_tendsto htend hev_ge
  have hlhs : 0 < c * (dir ⬝ᵥ dir) := mul_pos hc hdir_pos
  simpa only [star_trivial, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
    dotProduct_comm] using hlhs.trans_le hlim_le

/-- **Local strong vector monotonicity along the non-radial curve**:
`IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) ![λ₁, λ₁, λ₂(λ₁)] ↔ λ^♭ < λ₁`. -/
theorem isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_nonRadialCurve_iff {M lam1 : ℝ}
    (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) ![lam1, lam1, nonRadialStretch2 M lam1] ↔
      nonRadialMinStretch M < lam1 := by
  set lam2 := nonRadialStretch2 M lam1
  set v0 : Fin 3 → ℝ := ![lam1, lam1, lam2]
  have hv0 : ∀ i : Fin 3, 0 < v0 i := fun i ↦ by
    fin_cases i <;> first | exact h1 | exact nonRadialStretch2_pos hM h1
  constructor
  · intro hmono
    exact (posDef_cgPrincipalBiotJac_nonRadialCurve_iff hM h1).mp
      (posDef_cgPrincipalBiotJac_of_isLocallyStronglyVecMonotoneAt hv0 hmono)
  · intro hgt
    set J := cgPrincipalBiotJac M v0
    set A := J 0 0; set B := J 0 1; set C := J 0 2; set D := J 2 2
    have hlt_star : critRadialStretch M < lam1 :=
      (critRadialStretch_lt_nonRadialMinStretch hM).trans hgt
    have hlam2_lt : lam2 < lam1 := (nonRadialStretch2_lt_iff hM h1).mpr hlt_star
    have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
    have hM0 : 0 < M := by linarith
    have h3M4 : 0 < 3 * M + 3 * lam1 * lam2 + 4 := by positivity
    have hdl : 0 < deriv (nonRadialLoad M) lam1 := by
      rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
      exact strictMonoOn_deriv_nonRadialLoad hM (nonRadialMinStretch_pos M) h1 hgt
    have ha1 : 0 < (A - B) / 2 := by
      have hsub : A - B = (lam1 - lam2) / lam1 := cgPrincipalBiotJac_nonRadialCurve_sub hM h1
      rw [hsub]; exact div_pos (div_pos (sub_pos.mpr hlam2_lt) h1) two_pos
    have ha2 : 0 < (A + B) / 2 :=
      div_pos (cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2) two_pos
    have hAB_pos : 0 < A + B := cgPrincipalBiotJac_two_equal_add_pos hM h1 lam2
    set v3 := ((A + B) * D - 2 * C ^ 2) / (A + B)
    have ha3 : 0 < v3 := by
      dsimp only [v3]
      rw [cgPrincipalBiotJac_nonRadialCurve_schur_eq hM h1,
        cgPrincipalBiotJac_nonRadialCurve_sub_DC hM h1]
      exact div_pos (mul_pos (div_pos (mul_pos (sub_pos.mpr hlam2_lt) h3M4) (by positivity)) hdl)
        hAB_pos
    set c0 := 2 * C / (A + B)
    set δ := min ((A + B) / 4) (v3 / (2 * (2 * c0 ^ 2 + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos ha3 (by positivity))
    set μ0 := min (2 * ((A - B) / 2)) δ
    have hμ0_pos : 0 < μ0 := lt_min (by linarith) hδ_pos
    have hquad_lower : ∀ h : Fin 3 → ℝ, μ0 * (h ⬝ᵥ h) ≤ h ⬝ᵥ (J *ᵥ h) := fun h ↦ by
      rw [cgPrincipalBiotJac_two_equal_quadForm hM h1 lam2 h]
      set s := h 0 + h 1 + c0 * h 2
      have hs : (h 0 + h 1) ^ 2 + h 2 ^ 2 ≤ 2 * s ^ 2 + (2 * c0 ^ 2 + 1) * h 2 ^ 2 := by
        have hsq : (s - c0 * h 2) ^ 2 ≤ 2 * s ^ 2 + 2 * (c0 * h 2) ^ 2 := by
          linarith [sq_nonneg (s + c0 * h 2)]
        have heq : h 0 + h 1 = s - c0 * h 2 := by dsimp [s]; ring
        rw [heq]; linarith [show (c0 * h 2) ^ 2 = c0 ^ 2 * h 2 ^ 2 by ring]
      have hδ1 : δ * 2 ≤ (A + B) / 2 := by
        linarith [min_le_left ((A + B) / 4) (v3 / (2 * (2 * c0 ^ 2 + 1)))]
      have hδ2 : δ * (2 * c0 ^ 2 + 1) ≤ v3 := by
        have hle := min_le_right ((A + B) / 4) (v3 / (2 * (2 * c0 ^ 2 + 1)))
        have hp : 0 < 2 * c0 ^ 2 + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hle hp.le
        have heq : v3 / (2 * (2 * c0 ^ 2 + 1)) * (2 * c0 ^ 2 + 1) = v3 / 2 := by
          field_simp [hp.ne']
        linarith
      have hs_nn : 0 ≤ s ^ 2 := sq_nonneg s
      have h2_nn : 0 ≤ h 2 ^ 2 := sq_nonneg (h 2)
      have hsub_nn : 0 ≤ (h 0 - h 1) ^ 2 / 2 := by positivity
      have hsum_nn : 0 ≤ (h 0 + h 1) ^ 2 / 2 := by positivity
      have hδ_step : δ * ((h 0 + h 1) ^ 2 + h 2 ^ 2) ≤
          ((A + B) / 2) * s ^ 2 + v3 * h 2 ^ 2 := by
        calc δ * ((h 0 + h 1) ^ 2 + h 2 ^ 2)
            ≤ δ * (2 * s ^ 2 + (2 * c0 ^ 2 + 1) * h 2 ^ 2) := mul_le_mul_of_nonneg_left hs hδ_pos.le
          _ = (δ * 2) * s ^ 2 + (δ * (2 * c0 ^ 2 + 1)) * h 2 ^ 2 := by ring
          _ ≤ ((A + B) / 2) * s ^ 2 + v3 * h 2 ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hδ1 hs_nn)
                (mul_le_mul_of_nonneg_right hδ2 h2_nn)
      have hdot_id : h ⬝ᵥ h = ((h 0 - h 1) ^ 2 + (h 0 + h 1) ^ 2) / 2 + h 2 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      have hμ1 : μ0 / 2 ≤ (A - B) / 2 := by
        have := min_le_left (2 * ((A - B) / 2)) δ; linarith
      have hμ2 : μ0 ≤ δ := min_le_right _ _
      calc μ0 * (h ⬝ᵥ h)
          ≤ μ0 * ((h 0 - h 1) ^ 2 / 2) + μ0 * ((h 0 + h 1) ^ 2 + h 2 ^ 2) := by
              rw [hdot_id]; nlinarith [hsum_nn, hμ0_pos]
        _ ≤ ((A - B) / 2) * (h 0 - h 1) ^ 2 + δ * ((h 0 + h 1) ^ 2 + h 2 ^ 2) := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_right hμ2 (by positivity))
              nlinarith [sq_nonneg (h 0 - h 1)]
        _ ≤ ((A - B) / 2) * (h 0 - h 1) ^ 2 +
              (((A + B) / 2) * s ^ 2 + (((A + B) * D - 2 * C ^ 2) / (A + B)) * h 2 ^ 2) :=
            add_le_add le_rfl hδ_step
        _ = _ := by dsimp [s, c0]; ring
    have hfd := hasFDerivAt_cgPrincipalBiot M hv0
    have ho := Asymptotics.isLittleO_iff.mp hfd.isLittleO (show 0 < μ0 / 12 by positivity)
    obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp ho
    refine ⟨μ0 / 2, half_pos hμ0_pos, ε, hε, fun w _ hw_ne hw_dist ↦ ?_⟩
    set h := w - v0
    have hh_dot_pos : 0 < h ⬝ᵥ h := dotProduct_self_fin3_pos_of_ne_zero (sub_ne_zero.mpr hw_ne)
    have hrem_norm : ‖cgPrincipalBiot M w - cgPrincipalBiot M v0 - (J *ᵥ h)‖ ≤ (μ0 / 12) * ‖h‖ := by
      simpa only [J, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using
        hε_prop (by simpa [dist_eq_norm] using hw_dist)
    set r := cgPrincipalBiot M w - cgPrincipalBiot M v0 - (J *ᵥ h)
    have hrem_dot : |r ⬝ᵥ h| ≤ (μ0 / 4) * (h ⬝ᵥ h) := by
      have h1' := dotProduct_le_three_mul_norm_mul_dotProduct r h
      have h2' : ‖h‖ ≤ Real.sqrt (h ⬝ᵥ h) :=
        Real.le_sqrt_of_sq_le (norm_sq_le_dotProduct_self_fin3 h)
      have h3' : 3 * ‖r‖ * Real.sqrt (h ⬝ᵥ h) ≤ 3 * (μ0 / 12 * ‖h‖) * Real.sqrt (h ⬝ᵥ h) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrem_norm (by norm_num)) (Real.sqrt_nonneg _)
      have h4' : 3 * (μ0 / 12 * ‖h‖) * Real.sqrt (h ⬝ᵥ h) ≤
          3 * (μ0 / 12 * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ μ0 / 12)) (by norm_num))
          (Real.sqrt_nonneg _)
      have h5' : 3 * ((μ0 / 12) * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h) =
          (μ0 / 4) * (h ⬝ᵥ h) := by
        calc 3 * ((μ0 / 12) * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h)
            = (μ0 / 4) * (Real.sqrt (h ⬝ᵥ h) * Real.sqrt (h ⬝ᵥ h)) := by ring
          _ = (μ0 / 4) * (h ⬝ᵥ h) := by rw [Real.mul_self_sqrt hh_dot_pos.le]
      exact h1'.trans (h3'.trans (h4'.trans_eq h5'))
    have hdecomp : (cgPrincipalBiot M w - cgPrincipalBiot M v0) ⬝ᵥ h =
        h ⬝ᵥ (J *ᵥ h) + r ⬝ᵥ h := by
      have hw_diff : cgPrincipalBiot M w - cgPrincipalBiot M v0 = (J *ᵥ h) + r := by simp [r]
      rw [hw_diff, add_dotProduct, dotProduct_comm (J *ᵥ h) h]
    have hneg_r : -(μ0 / 4) * (h ⬝ᵥ h) ≤ r ⬝ᵥ h := by linarith [(abs_le.mp hrem_dot).1]
    rw [hdecomp]
    nlinarith [hquad_lower h]

/-- Along the upper (green) branch (`α > α^♭`), `D T̂` is positive definite and
`cgPrincipalBiot M` is locally strongly vector monotone. -/
theorem nonRadialBranchUpper_strongVecMonotone {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M < α) :
    let lam1 := nonRadialBranchUpper M α
    let v := ![lam1, lam1, nonRadialStretch2 M lam1]
    (cgPrincipalBiotJac M v).PosDef ∧ IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) v := by
  dsimp only
  have hmem := nonRadialBranchUpper_mem_Ici hM hα.le
  have hgt : nonRadialMinStretch M < nonRadialBranchUpper M α :=
    lt_of_le_of_ne hmem fun heq ↦ hα.ne (by
      rw [← nonRadialLoad_nonRadialBranchUpper hM hα.le, ← heq, nonRadialMinLoad_def])
  have h1 : 0 < nonRadialBranchUpper M α := (nonRadialMinStretch_pos M).trans hgt
  exact ⟨(posDef_cgPrincipalBiotJac_nonRadialCurve_iff hM h1).mpr hgt,
    (isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_nonRadialCurve_iff hM h1).mpr hgt⟩

/-- Along the lower (red) branch (`α ≥ α^♭`), `D T̂` is never positive definite, `cgPrincipalBiot M`
is never locally strongly vector monotone, and `D T̂` is positive semidefinite if and only if
`α = α^♭ ∨ α = α*` (in particular, it fails for every `α > α^♭` with `α ≠ α*`). -/
theorem nonRadialBranchLower_not_strongVecMonotone {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M ≤ α) :
    let lam1 := nonRadialBranchLower M α
    let v := ![lam1, lam1, nonRadialStretch2 M lam1]
    ¬ (cgPrincipalBiotJac M v).PosDef ∧ ¬ IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) v ∧
      ((cgPrincipalBiotJac M v).PosSemidef ↔ α = nonRadialMinLoad M ∨ α = critLoad M) ∧
      (nonRadialMinLoad M < α → α ≠ critLoad M → ¬ (cgPrincipalBiotJac M v).PosSemidef) := by
  dsimp only
  have hmem := nonRadialBranchLower_mem_Ioc hM hα
  have hpsd_iff :
      (cgPrincipalBiotJac M
          ![nonRadialBranchLower M α, nonRadialBranchLower M α,
            nonRadialStretch2 M (nonRadialBranchLower M α)]).PosSemidef ↔
        α = nonRadialMinLoad M ∨ α = critLoad M := by
    rw [posSemidef_cgPrincipalBiotJac_nonRadialCurve_iff hM hmem.1]
    have hmin_iff : nonRadialMinStretch M ≤ nonRadialBranchLower M α ↔
        α = nonRadialMinLoad M := by
      rw [show (nonRadialMinStretch M ≤ nonRadialBranchLower M α ↔
          nonRadialBranchLower M α = nonRadialMinStretch M) from
          ⟨fun h ↦ le_antisymm hmem.2 h, fun h ↦ h.ge⟩,
        nonRadialBranchLower_eq_iff hM hα ⟨nonRadialMinStretch_pos M, le_rfl⟩,
        nonRadialMinLoad_def, eq_comm]
    have hcrit_mem : critRadialStretch M ∈ Set.Ioc 0 (nonRadialMinStretch M) :=
      ⟨critRadialStretch_pos M, (critRadialStretch_lt_nonRadialMinStretch hM).le⟩
    have hcrit_iff : nonRadialBranchLower M α = critRadialStretch M ↔ α = critLoad M := by
      rw [nonRadialBranchLower_eq_iff hM hα hcrit_mem, nonRadialLoad_critRadialStretch hM, eq_comm]
    exact or_congr hmin_iff hcrit_iff
  refine ⟨?_, ?_, hpsd_iff, fun hlt hne hpsd ↦ ?_⟩
  · rw [posDef_cgPrincipalBiotJac_nonRadialCurve_iff hM hmem.1]; exact not_lt.mpr hmem.2
  · rw [isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_nonRadialCurve_iff hM hmem.1]
    exact not_lt.mpr hmem.2
  · rcases hpsd_iff.mp hpsd with rfl | rfl
    · exact hlt.ne rfl
    · exact hne rfl

end ThirdMinorAndMonotonicity

end Papers.arxiv_2408_03821
