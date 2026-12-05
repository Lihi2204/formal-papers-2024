module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.RecurrenceBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Envelope `H`, Disjoint-Depth Optimization, and Theorem 1 Constants

This module completes Section 5 (`sections/non-monotone.tex`: `prop:H`, `prop:L-sol-open`,
`lem:Lwdo`, and the optimization in `pess-nonmonotone-ntran`) and the explicit numerical
inequalities of Theorem 1 and its Corollary (`sections/monotone.tex:312, 323`).

## Main definitions

* `Papers.arxiv_2403_09134.H1`, `H2`, `H3`, `H4`, `H5`, `H`: the five-regime envelope functions.

## Main results

* `Papers.arxiv_2403_09134.H_eq_H1`..`H_eq_H5`, `L_le_H`, `L_le_mPrimeFormula`, `L_le_piecewise`.
* `Papers.arxiv_2403_09134.pow_three_mul_mPrimeReal_le`,
  `pow_three_mul_L_le_monotone_bound`.
* `Papers.arxiv_2403_09134.monotone_bound_case2_numeric`, `monotone_bound_case3_numeric`,
  `monotone_bound_at_half_exact`, `enum3_half_base_bounds`, `two_div_enum3_half_base_gt`.
-/

public section

namespace Papers.arxiv_2403_09134

/-! ### Upper bound on `L(w, d, y)` via `H_1, ..., H_5` (`sections/non-monotone.tex:535-701`) -/

/-- Branch `H_1(w, d, y)` (`non-monotone.tex:538`). -/
noncomputable def H1 (_w d y : ℤ) : ℝ := (2 + lam) ^ y * (2 + lam ^ 2) ^ (d - y)
/-- Branch `H_2(w, d, y)` (`non-monotone.tex:539`). -/
noncomputable def H2 (w d y : ℤ) : ℝ :=
  (2 + lam) ^ (y - (w - d)) * (1 + 2 * lam) ^ (w - d) * (2 + lam ^ 2) ^ (d - y)
/-- Branch `H_3(w, d, y)` (`non-monotone.tex:540`). -/
noncomputable def H3 (w d y : ℤ) : ℝ :=
  (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d - y)
/-- Branch `H_4(w, d, y)` (`non-monotone.tex:541`). -/
noncomputable def H4 (w d y : ℤ) : ℝ :=
  (1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) * (1 + lam + lam ^ 2) ^ (d - y)
/-- Branch `H_5(w, d, y)` (`non-monotone.tex:542`). -/
noncomputable def H5 (w d y : ℤ) : ℝ :=
  (3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d - y)

/-- Envelope `H(w, d, y) = min {H_1, H_2, H_3, H_4, H_5}` (restoring `H_1` omitted in the print typo
at `non-monotone.tex:543`). -/
noncomputable def H (w d y : ℤ) : ℝ :=
  min (H1 w d y) (min (H2 w d y) (min (H3 w d y) (min (H4 w d y) (H5 w d y))))

theorem H1_pos (w d y : ℤ) : 0 < H1 w d y :=
  mul_pos (zpow_pos two_add_lam_pos _) (zpow_pos two_add_lam_sq_pos _)
theorem H2_pos (w d y : ℤ) : 0 < H2 w d y :=
  mul_pos (mul_pos (zpow_pos two_add_lam_pos _) (zpow_pos one_add_two_lam_pos _))
    (zpow_pos two_add_lam_sq_pos _)
theorem H3_pos (w d y : ℤ) : 0 < H3 w d y :=
  mul_pos (mul_pos (zpow_pos one_add_two_lam_pos _) (zpow_pos two_add_lam_sq_pos _))
    (zpow_pos one_add_lam_add_lam_sq_pos _)
theorem H4_pos (w d y : ℤ) : 0 < H4 w d y :=
  mul_pos (mul_pos (zpow_pos one_add_two_lam_pos _) (zpow_pos three_lam_pos _))
    (zpow_pos one_add_lam_add_lam_sq_pos _)
theorem H5_pos (w d y : ℤ) : 0 < H5 w d y :=
  mul_pos (mul_pos (zpow_pos three_lam_pos _) (zpow_pos one_add_lam_add_lam_sq_pos _))
    (zpow_pos two_lam_add_lam_sq_pos _)

theorem H1_div_H2 (w d y : ℤ) :
    H1 w d y / H2 w d y = ((2 + lam) / (1 + 2 * lam)) ^ (w - d) := by
  unfold H1 H2
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h3 : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have e1 : (2 + lam) ^ y / (2 + lam) ^ (y - (w - d)) = (2 + lam) ^ (w - d) := by
    rw [← zpow_sub₀ h1]; congr 1; omega
  have hcalc : (2 + lam) ^ y * (2 + lam ^ 2) ^ (d - y) /
      ((2 + lam) ^ (y - (w - d)) * (1 + 2 * lam) ^ (w - d) * (2 + lam ^ 2) ^ (d - y)) =
      ((2 + lam) ^ y / (2 + lam) ^ (y - (w - d))) / (1 + 2 * lam) ^ (w - d) := by
    have hne : (2 + lam ^ 2) ^ (d - y) ≠ 0 := zpow_ne_zero _ h3
    field_simp
  rw [hcalc, e1, div_zpow]

theorem H2_div_H3 (w d y : ℤ) :
    H2 w d y / H3 w d y =
      (((1 + 2 * lam) * (2 + lam ^ 2)) / ((2 + lam) * (1 + lam + lam ^ 2))) ^ (w - d - y) := by
  unfold H2 H3
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have h4 : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have e1 : (2 + lam) ^ (y - (w - d)) = ((2 + lam) ^ (w - d - y))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have e2 : (1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ y = (1 + 2 * lam) ^ (w - d - y) := by
    rw [← zpow_sub₀ h2]
  have e3 : (2 + lam ^ 2) ^ (d - y) / (2 + lam ^ 2) ^ (2 * d - w) =
      (2 + lam ^ 2) ^ (w - d - y) := by
    rw [← zpow_sub₀ h3]; congr 1; omega
  have hcalc : (2 + lam) ^ (y - (w - d)) * (1 + 2 * lam) ^ (w - d) * (2 + lam ^ 2) ^ (d - y) /
      ((1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d - y)) =
      (2 + lam) ^ (y - (w - d)) * ((1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ y) *
        ((2 + lam ^ 2) ^ (d - y) / (2 + lam ^ 2) ^ (2 * d - w)) /
          (1 + lam + lam ^ 2) ^ (w - d - y) := by ring
  rw [hcalc, e1, e2, e3, div_zpow, mul_zpow (1 + 2 * lam) (2 + lam ^ 2),
    mul_zpow (2 + lam) (1 + lam + lam ^ 2)]
  field_simp

theorem H3_div_H4 (w d y : ℤ) :
    H3 w d y / H4 w d y =
      (((1 + 2 * lam) * (1 + lam + lam ^ 2)) / ((2 + lam ^ 2) * (3 * lam))) ^ (w - 2 * d) := by
  unfold H3 H4
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have h4 : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have e1 : (1 + 2 * lam) ^ y / (1 + 2 * lam) ^ (y - (w - 2 * d)) =
      (1 + 2 * lam) ^ (w - 2 * d) := by
    rw [← zpow_sub₀ h2]; congr 1; omega
  have e2 : (2 + lam ^ 2) ^ (2 * d - w) = ((2 + lam ^ 2) ^ (w - 2 * d))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have e3 : (1 + lam + lam ^ 2) ^ (w - d - y) / (1 + lam + lam ^ 2) ^ (d - y) =
      (1 + lam + lam ^ 2) ^ (w - 2 * d) := by
    rw [← zpow_sub₀ h4]; congr 1; omega
  have hcalc : (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w) *
      (1 + lam + lam ^ 2) ^ (w - d - y) /
      ((1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) *
        (1 + lam + lam ^ 2) ^ (d - y)) =
      ((1 + 2 * lam) ^ y / (1 + 2 * lam) ^ (y - (w - 2 * d))) *
        (2 + lam ^ 2) ^ (2 * d - w) *
        ((1 + lam + lam ^ 2) ^ (w - d - y) / (1 + lam + lam ^ 2) ^ (d - y)) /
          (3 * lam) ^ (w - 2 * d) := by ring
  rw [hcalc, e1, e2, e3, div_zpow, mul_zpow (1 + 2 * lam) (1 + lam + lam ^ 2),
    mul_zpow (2 + lam ^ 2) (3 * lam)]
  field_simp

theorem H4_div_H5 (w d y : ℤ) :
    H4 w d y / H5 w d y =
      (((3 * lam) * (1 + lam + lam ^ 2)) /
        ((1 + 2 * lam) * (2 * lam + lam ^ 2))) ^ (w - 2 * d - y) := by
  unfold H4 H5
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h4 : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have h5 : (3 * lam) ≠ 0 := three_lam_pos.ne'
  have e1 : (1 + 2 * lam) ^ (y - (w - 2 * d)) = ((1 + 2 * lam) ^ (w - 2 * d - y))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have e2 : (3 * lam) ^ (w - 2 * d) / (3 * lam) ^ y = (3 * lam) ^ (w - 2 * d - y) := by
    rw [← zpow_sub₀ h5]
  have e3 : (1 + lam + lam ^ 2) ^ (d - y) / (1 + lam + lam ^ 2) ^ (3 * d - w) =
      (1 + lam + lam ^ 2) ^ (w - 2 * d - y) := by
    rw [← zpow_sub₀ h4]; congr 1; omega
  have hcalc : (1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) *
      (1 + lam + lam ^ 2) ^ (d - y) /
      ((3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w) *
        (2 * lam + lam ^ 2) ^ (w - 2 * d - y)) =
      (1 + 2 * lam) ^ (y - (w - 2 * d)) * ((3 * lam) ^ (w - 2 * d) / (3 * lam) ^ y) *
        ((1 + lam + lam ^ 2) ^ (d - y) / (1 + lam + lam ^ 2) ^ (3 * d - w)) /
          (2 * lam + lam ^ 2) ^ (w - 2 * d - y) := by ring
  rw [hcalc, e1, e2, e3, div_zpow, mul_zpow (3 * lam) (1 + lam + lam ^ 2),
    mul_zpow (1 + 2 * lam) (2 * lam + lam ^ 2)]
  field_simp

/-- **Claim `claim:H-sol-1` (`sections/non-monotone.tex:575-578`)**. -/
theorem H1_le_H2_iff (w d y : ℤ) : H1 w d y ≤ H2 w d y ↔ w ≤ d := by
  rw [← div_le_one_iff_le (H2_pos w d y), H1_div_H2]
  have hbase : 1 < (2 + lam) / (1 + 2 * lam) :=
    (one_lt_div one_add_two_lam_pos).mpr two_add_lam_gt_one_add_two_lam
  rw [zpow_le_one_iff_nonpos hbase]; omega

/-- **Claim `claim:H-sol-2` (`sections/non-monotone.tex:580-583`)**. -/
theorem H2_le_H3_iff (w d y : ℤ) : H2 w d y ≤ H3 w d y ↔ w ≤ d + y := by
  rw [← div_le_one_iff_le (H3_pos w d y), H2_div_H3]
  have hbase : 1 < ((1 + 2 * lam) * (2 + lam ^ 2)) / ((2 + lam) * (1 + lam + lam ^ 2)) :=
    (one_lt_div (mul_pos two_add_lam_pos one_add_lam_add_lam_sq_pos)).mpr ratio_H_23
  rw [zpow_le_one_iff_nonpos hbase]; omega

/-- **Claim `claim:H-sol-3` (`sections/non-monotone.tex:585-588`)**. -/
theorem H3_le_H4_iff (w d y : ℤ) : H3 w d y ≤ H4 w d y ↔ w ≤ 2 * d := by
  rw [← div_le_one_iff_le (H4_pos w d y), H3_div_H4]
  have hbase : 1 < ((1 + 2 * lam) * (1 + lam + lam ^ 2)) / ((2 + lam ^ 2) * (3 * lam)) :=
    (one_lt_div (mul_pos two_add_lam_sq_pos three_lam_pos)).mpr ratio_H_34
  rw [zpow_le_one_iff_nonpos hbase]; omega

/-- **Claim `claim:H-sol-4` (`sections/non-monotone.tex:590-593`)**. -/
theorem H4_le_H5_iff (w d y : ℤ) : H4 w d y ≤ H5 w d y ↔ w ≤ 2 * d + y := by
  rw [← div_le_one_iff_le (H5_pos w d y), H4_div_H5]
  have hbase : 1 < ((3 * lam) * (1 + lam + lam ^ 2)) / ((1 + 2 * lam) * (2 * lam + lam ^ 2)) :=
    (one_lt_div (mul_pos one_add_two_lam_pos two_lam_add_lam_sq_pos)).mpr ratio_H_45
  rw [zpow_le_one_iff_nonpos hbase]; omega

private lemma H1_ge_H2_of_ge {w d : ℤ} (y : ℤ) (h : d ≤ w) : H2 w d y ≤ H1 w d y := by
  by_cases heq : w = d
  · subst heq
    exact ((div_eq_one_iff_eq (H2_pos _ _ _).ne').mp (by rw [H1_div_H2, sub_self, zpow_zero])).ge
  · exact le_of_not_ge fun h' ↦ heq (le_antisymm ((H1_le_H2_iff w d y).mp h') h)

private lemma H2_ge_H3_of_ge {w d y : ℤ} (h : d + y ≤ w) : H3 w d y ≤ H2 w d y := by
  by_cases heq : w = d + y
  · subst heq
    exact ((div_eq_one_iff_eq (H3_pos _ _ _).ne').mp
      (by rw [H2_div_H3, show d + y - d - y = 0 by omega, zpow_zero])).ge
  · exact le_of_not_ge fun h' ↦ heq (le_antisymm ((H2_le_H3_iff w d y).mp h') h)

private lemma H3_ge_H4_of_ge {w d : ℤ} (y : ℤ) (h : 2 * d ≤ w) : H4 w d y ≤ H3 w d y := by
  by_cases heq : w = 2 * d
  · subst heq
    exact ((div_eq_one_iff_eq (H4_pos _ _ _).ne').mp (by rw [H3_div_H4, sub_self, zpow_zero])).ge
  · exact le_of_not_ge fun h' ↦ heq (le_antisymm ((H3_le_H4_iff w d y).mp h') h)

private lemma H4_ge_H5_of_ge {w d y : ℤ} (h : 2 * d + y ≤ w) : H5 w d y ≤ H4 w d y := by
  by_cases heq : w = 2 * d + y
  · subst heq
    exact ((div_eq_one_iff_eq (H5_pos _ _ _).ne').mp
      (by rw [H4_div_H5, show 2 * d + y - 2 * d - y = 0 by omega, zpow_zero])).ge
  · exact le_of_not_ge fun h' ↦ heq (le_antisymm ((H4_le_H5_iff w d y).mp h') h)

/-- **Proposition `prop:H` (`sections/non-monotone.tex:558-561`)**, Region `Q_1 = {w ≤ d}`. -/
theorem H_eq_H1 {w d y : ℤ} (hy0 : 0 ≤ y) (hyd : y ≤ d) (hw : w ≤ d) : H w d y = H1 w d y := by
  unfold H
  rw [min_eq_left ((H4_le_H5_iff w d y).mpr (by omega)),
    min_eq_left ((H3_le_H4_iff w d y).mpr (by omega)),
    min_eq_left ((H2_le_H3_iff w d y).mpr (by omega)),
    min_eq_left ((H1_le_H2_iff w d y).mpr hw)]

/-- **Proposition `prop:H`**, Region `Q_2 = {d ≤ w ≤ d + y}`. -/
theorem H_eq_H2 {w d y : ℤ} (hyd : y ≤ d) (h1 : d ≤ w) (h2 : w ≤ d + y) :
    H w d y = H2 w d y := by
  unfold H
  have hhy : 0 ≤ y := by omega
  rw [min_eq_left ((H4_le_H5_iff w d y).mpr (by omega)),
    min_eq_left ((H3_le_H4_iff w d y).mpr (by omega)),
    min_eq_left ((H2_le_H3_iff w d y).mpr h2),
    min_eq_right (H1_ge_H2_of_ge y h1)]

/-- **Proposition `prop:H`**, Region `Q_3 = {d + y ≤ w ≤ 2d}`. -/
theorem H_eq_H3 {w d y : ℤ} (_hy0 : 0 ≤ y) (h1 : d + y ≤ w) (h2 : w ≤ 2 * d) :
    H w d y = H3 w d y := by
  unfold H
  have h32 := H2_ge_H3_of_ge h1
  have h21 := H1_ge_H2_of_ge y (by omega : d ≤ w)
  rw [min_eq_left ((H4_le_H5_iff w d y).mpr (by omega)),
    min_eq_left ((H3_le_H4_iff w d y).mpr h2),
    min_eq_right h32,
    min_eq_right (h32.trans h21)]

/-- **Proposition `prop:H`**, Region `Q_4 = {2d ≤ w ≤ 2d + y}`. -/
theorem H_eq_H4 {w d y : ℤ} (_hy0 : 0 ≤ y) (hyd : y ≤ d) (h1 : 2 * d ≤ w) (h2 : w ≤ 2 * d + y) :
    H w d y = H4 w d y := by
  unfold H
  have h43 := H3_ge_H4_of_ge y h1
  have h32 := H2_ge_H3_of_ge (by omega : d + y ≤ w)
  have h21 := H1_ge_H2_of_ge y (by omega : d ≤ w)
  rw [min_eq_left ((H4_le_H5_iff w d y).mpr h2),
    min_eq_right h43,
    min_eq_right (h43.trans h32),
    min_eq_right ((h43.trans h32).trans h21)]

/-- **Proposition `prop:H`**, Region `Q_5 = {2d + y ≤ w}`. -/
theorem H_eq_H5 {w d y : ℤ} (hy0 : 0 ≤ y) (hyd : y ≤ d) (h1 : 2 * d + y ≤ w) :
    H w d y = H5 w d y := by
  unfold H
  have h54 := H4_ge_H5_of_ge h1
  have h43 := H3_ge_H4_of_ge y (by omega : 2 * d ≤ w)
  have h32 := H2_ge_H3_of_ge (by omega : d + y ≤ w)
  have h21 := H1_ge_H2_of_ge y (by omega : d ≤ w)
  rw [min_eq_right h54,
    min_eq_right (h54.trans h43),
    min_eq_right ((h54.trans h43).trans h32),
    min_eq_right (((h54.trans h43).trans h32).trans h21)]

theorem H_zero_eq_G (w d : ℤ) (hd : 0 ≤ d) : H w d 0 = G w d := by
  by_cases h1 : w ≤ d
  · rw [H_eq_H1 le_rfl hd h1, G_eq_G1 hd h1, G1_eq_pow]; unfold H1; simp
  · by_cases h2 : w ≤ 2 * d
    · rw [H_eq_H3 le_rfl (by omega) h2, G_eq_G2 (by omega) h2, G2_eq_mul]; unfold H3; simp
    · rw [H_eq_H5 le_rfl hd (by omega), G_eq_G3 hd (by omega), G3_eq_mul]; unfold H5; simp

private lemma H_antitone_w {w₁ w₂ d y : ℤ} (h : w₁ ≤ w₂) : H w₂ d y ≤ H w₁ d y := by
  have h1 : H1 w₂ d y ≤ H1 w₁ d y := le_rfl
  have h2 : H2 w₂ d y ≤ H2 w₁ d y := by
    rw [← div_le_one_iff_le (H2_pos w₁ d y)]
    unfold H2
    have ha : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
    have hb : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
    have hc : (2 + lam ^ 2) ^ (d - y) ≠ 0 := zpow_ne_zero _ two_add_lam_sq_pos.ne'
    have heq : (2 + lam) ^ (y - (w₂ - d)) * (1 + 2 * lam) ^ (w₂ - d) * (2 + lam ^ 2) ^ (d - y) /
        ((2 + lam) ^ (y - (w₁ - d)) * (1 + 2 * lam) ^ (w₁ - d) * (2 + lam ^ 2) ^ (d - y)) =
        ((2 + lam) / (1 + 2 * lam)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (2 + lam) ^ (y - (w₂ - d)) / (2 + lam) ^ (y - (w₁ - d)) =
          (2 + lam) ^ (w₁ - w₂) := by rw [← zpow_sub₀ ha]; congr 1; omega
      have e2 : (1 + 2 * lam) ^ (w₂ - d) / (1 + 2 * lam) ^ (w₁ - d) =
          ((1 + 2 * lam) ^ (w₁ - w₂))⁻¹ := by rw [← zpow_sub₀ hb, ← zpow_neg]; congr 1; omega
      have hsub : (2 + lam) ^ (y - (w₂ - d)) * (1 + 2 * lam) ^ (w₂ - d) * (2 + lam ^ 2) ^ (d - y) /
          ((2 + lam) ^ (y - (w₁ - d)) * (1 + 2 * lam) ^ (w₁ - d) * (2 + lam ^ 2) ^ (d - y)) =
          ((2 + lam) ^ (y - (w₂ - d)) / (2 + lam) ^ (y - (w₁ - d))) *
            ((1 + 2 * lam) ^ (w₂ - d) / (1 + 2 * lam) ^ (w₁ - d)) := by field_simp
      rw [hsub, e1, e2]; ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div one_add_two_lam_pos).mpr two_add_lam_gt_one_add_two_lam.le) (by omega)
  have h3 : H3 w₂ d y ≤ H3 w₁ d y := by
    rw [← div_le_one_iff_le (H3_pos w₁ d y)]
    unfold H3
    have ha : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
    have hb : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
    have hc : (1 + 2 * lam) ^ y ≠ 0 := zpow_ne_zero _ one_add_two_lam_pos.ne'
    have heq : (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w₂) *
        (1 + lam + lam ^ 2) ^ (w₂ - d - y) /
        ((1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w₁) *
          (1 + lam + lam ^ 2) ^ (w₁ - d - y)) =
        ((2 + lam ^ 2) / (1 + lam + lam ^ 2)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (2 + lam ^ 2) ^ (2 * d - w₂) / (2 + lam ^ 2) ^ (2 * d - w₁) =
          (2 + lam ^ 2) ^ (w₁ - w₂) := by rw [← zpow_sub₀ ha]; congr 1; omega
      have e2 : (1 + lam + lam ^ 2) ^ (w₂ - d - y) / (1 + lam + lam ^ 2) ^ (w₁ - d - y) =
          ((1 + lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by
        rw [← zpow_sub₀ hb, ← zpow_neg]; congr 1; omega
      have hsub : (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w₂) *
          (1 + lam + lam ^ 2) ^ (w₂ - d - y) /
          ((1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w₁) *
            (1 + lam + lam ^ 2) ^ (w₁ - d - y)) =
          ((2 + lam ^ 2) ^ (2 * d - w₂) / (2 + lam ^ 2) ^ (2 * d - w₁)) *
            ((1 + lam + lam ^ 2) ^ (w₂ - d - y) / (1 + lam + lam ^ 2) ^ (w₁ - d - y)) := by
        field_simp
      rw [hsub, e1, e2]; ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div one_add_lam_add_lam_sq_pos).mpr
        two_add_lam_sq_gt_one_add_lam_add_lam_sq.le) (by omega)
  have h4 : H4 w₂ d y ≤ H4 w₁ d y := by
    rw [← div_le_one_iff_le (H4_pos w₁ d y)]
    unfold H4
    have ha : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
    have hb : (3 * lam) ≠ 0 := three_lam_pos.ne'
    have hc : (1 + lam + lam ^ 2) ^ (d - y) ≠ 0 := zpow_ne_zero _ one_add_lam_add_lam_sq_pos.ne'
    have heq : (1 + 2 * lam) ^ (y - (w₂ - 2 * d)) * (3 * lam) ^ (w₂ - 2 * d) *
        (1 + lam + lam ^ 2) ^ (d - y) /
        ((1 + 2 * lam) ^ (y - (w₁ - 2 * d)) * (3 * lam) ^ (w₁ - 2 * d) *
          (1 + lam + lam ^ 2) ^ (d - y)) =
        ((1 + 2 * lam) / (3 * lam)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (1 + 2 * lam) ^ (y - (w₂ - 2 * d)) / (1 + 2 * lam) ^ (y - (w₁ - 2 * d)) =
          (1 + 2 * lam) ^ (w₁ - w₂) := by rw [← zpow_sub₀ ha]; congr 1; omega
      have e2 : (3 * lam) ^ (w₂ - 2 * d) / (3 * lam) ^ (w₁ - 2 * d) =
          ((3 * lam) ^ (w₁ - w₂))⁻¹ := by rw [← zpow_sub₀ hb, ← zpow_neg]; congr 1; omega
      have hsub : (1 + 2 * lam) ^ (y - (w₂ - 2 * d)) * (3 * lam) ^ (w₂ - 2 * d) *
          (1 + lam + lam ^ 2) ^ (d - y) /
          ((1 + 2 * lam) ^ (y - (w₁ - 2 * d)) * (3 * lam) ^ (w₁ - 2 * d) *
            (1 + lam + lam ^ 2) ^ (d - y)) =
          ((1 + 2 * lam) ^ (y - (w₂ - 2 * d)) / (1 + 2 * lam) ^ (y - (w₁ - 2 * d))) *
            ((3 * lam) ^ (w₂ - 2 * d) / (3 * lam) ^ (w₁ - 2 * d)) := by field_simp
      rw [hsub, e1, e2]; ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div three_lam_pos).mpr one_add_two_lam_gt_three_lam.le) (by omega)
  have h5 : H5 w₂ d y ≤ H5 w₁ d y := by
    rw [← div_le_one_iff_le (H5_pos w₁ d y)]
    unfold H5
    have ha : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
    have hb : (2 * lam + lam ^ 2) ≠ 0 := two_lam_add_lam_sq_pos.ne'
    have hc : (3 * lam) ^ y ≠ 0 := zpow_ne_zero _ three_lam_pos.ne'
    have heq : (3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w₂) *
        (2 * lam + lam ^ 2) ^ (w₂ - 2 * d - y) /
        ((3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w₁) *
          (2 * lam + lam ^ 2) ^ (w₁ - 2 * d - y)) =
        ((1 + lam + lam ^ 2) / (2 * lam + lam ^ 2)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (1 + lam + lam ^ 2) ^ (3 * d - w₂) / (1 + lam + lam ^ 2) ^ (3 * d - w₁) =
          (1 + lam + lam ^ 2) ^ (w₁ - w₂) := by rw [← zpow_sub₀ ha]; congr 1; omega
      have e2 : (2 * lam + lam ^ 2) ^ (w₂ - 2 * d - y) /
          (2 * lam + lam ^ 2) ^ (w₁ - 2 * d - y) =
          ((2 * lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by
        rw [← zpow_sub₀ hb, ← zpow_neg]; congr 1; omega
      have hsub : (3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w₂) *
          (2 * lam + lam ^ 2) ^ (w₂ - 2 * d - y) /
          ((3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w₁) *
            (2 * lam + lam ^ 2) ^ (w₁ - 2 * d - y)) =
          ((1 + lam + lam ^ 2) ^ (3 * d - w₂) / (1 + lam + lam ^ 2) ^ (3 * d - w₁)) *
            ((2 * lam + lam ^ 2) ^ (w₂ - 2 * d - y) /
              (2 * lam + lam ^ 2) ^ (w₁ - 2 * d - y)) := by field_simp
      rw [hsub, e1, e2]; ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div two_lam_add_lam_sq_pos).mpr
        one_add_lam_add_lam_sq_gt_two_lam_add_lam_sq.le) (by omega)
  unfold H
  exact min_le_min h1 (min_le_min h2 (min_le_min h3 (min_le_min h4 h5)))

private noncomputable def stepCoeffH : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 + lam
  | ⟨1, _⟩ => 1 + 2 * lam
  | ⟨2, _⟩ => 3 * lam

private lemma H_step_le (w d y : ℤ) (j : Fin 3) :
    stepCoeffH j * H (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H w d y := by
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (3 * lam) ≠ 0 := three_lam_pos.ne'
  have h4 : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have h5 : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have h6 : (2 * lam + lam ^ 2) ≠ 0 := two_lam_add_lam_sq_pos.ne'
  have sH1 : stepCoeffH j * H1 (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H1 w d y := by
    have ed : (d - 1) - (y - 1) = d - y := by omega
    rcases j with ⟨j, hj⟩
    unfold H1
    rw [ed, zpow_sub_one₀ h1]
    match j, hj with
    | 0, _ => simp only [stepCoeffH]; exact le_of_eq (by field_simp [h1])
    | 1, _ =>
      simp only [stepCoeffH]
      have hmul : (1 + 2 * lam) * ((2 + lam) ^ y * (2 + lam)⁻¹ * (2 + lam ^ 2) ^ (d - y)) =
          H1 w d y * ((1 + 2 * lam) / (2 + lam)) := by unfold H1; field_simp [h1]
      rw [hmul]
      exact mul_le_of_le_one_right (H1_pos _ _ _).le
        ((div_le_one two_add_lam_pos).mpr two_add_lam_gt_one_add_two_lam.le)
    | 2, _ =>
      simp only [stepCoeffH]
      have hmul : (3 * lam) * ((2 + lam) ^ y * (2 + lam)⁻¹ * (2 + lam ^ 2) ^ (d - y)) =
          H1 w d y * ((3 * lam) / (2 + lam)) := by unfold H1; field_simp [h1]
      rw [hmul]
      exact mul_le_of_le_one_right (H1_pos _ _ _).le
        ((div_le_one two_add_lam_pos).mpr
          (one_add_two_lam_gt_three_lam.trans two_add_lam_gt_one_add_two_lam).le)
  have sH2 : stepCoeffH j * H2 (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H2 w d y := by
    have ed : (d - 1) - (y - 1) = d - y := by omega
    rcases j with ⟨j, hj⟩
    unfold H2
    rw [ed]
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((0 + 1 : ℕ) : ℤ) - (d - 1)) = (y - (w - d)) - 1 := by simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - (d - 1) = w - d := by simp
      rw [e1, e2, zpow_sub_one₀ h1]
      exact le_of_eq (by field_simp [h1])
    | 1, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((1 + 1 : ℕ) : ℤ) - (d - 1)) = y - (w - d) := by simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - (d - 1) = (w - d) - 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h2]
      exact le_of_eq (by field_simp [h2])
    | 2, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((2 + 1 : ℕ) : ℤ) - (d - 1)) = (y - (w - d)) + 1 := by simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - (d - 1) = (w - d) - 2 := by simp; omega
      rw [e1, e2, zpow_add_one₀ h1, zpow_sub₀ h2, zpow_ofNat]
      have hmul : (3 * lam) * ((2 + lam) ^ (y - (w - d)) * (2 + lam) *
          ((1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ 2) * (2 + lam ^ 2) ^ (d - y)) =
          H2 w d y * ((3 * lam * (2 + lam)) / (1 + 2 * lam) ^ 2) := by unfold H2; ring
      rw [hmul]
      exact mul_le_of_le_one_right (H2_pos _ _ _).le
        ((div_le_one (sq_pos_of_pos one_add_two_lam_pos)).mpr ratio_M_23.le)
  have sH3 : stepCoeffH j * H3 (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H3 w d y := by
    rcases j with ⟨j, hj⟩
    unfold H3
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffH]
      have e1 : 2 * (d - 1) - (w - ((0 + 1 : ℕ) : ℤ)) = (2 * d - w) - 1 := by simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - (d - 1) - (y - 1) = (w - d - y) + 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h2, zpow_sub_one₀ h4, zpow_add_one₀ h5]
      have hmul : (2 + lam) * ((1 + 2 * lam) ^ y * (1 + 2 * lam)⁻¹ *
          ((2 + lam ^ 2) ^ (2 * d - w) * (2 + lam ^ 2)⁻¹) *
          ((1 + lam + lam ^ 2) ^ (w - d - y) * (1 + lam + lam ^ 2))) =
          H3 w d y * (((2 + lam) * (1 + lam + lam ^ 2)) / ((1 + 2 * lam) * (2 + lam ^ 2))) := by
        unfold H3; field_simp [h2, h4]
      rw [hmul]
      exact mul_le_of_le_one_right (H3_pos _ _ _).le
        ((div_le_one (mul_pos one_add_two_lam_pos two_add_lam_sq_pos)).mpr ratio_H_23.le)
    | 1, _ =>
      simp only [stepCoeffH]
      have e1 : 2 * (d - 1) - (w - ((1 + 1 : ℕ) : ℤ)) = 2 * d - w := by simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - (d - 1) - (y - 1) = w - d - y := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h2]
      exact le_of_eq (by field_simp [h2])
    | 2, _ =>
      simp only [stepCoeffH]
      have e1 : 2 * (d - 1) - (w - ((2 + 1 : ℕ) : ℤ)) = (2 * d - w) + 1 := by simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - (d - 1) - (y - 1) = (w - d - y) - 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h2, zpow_add_one₀ h4, zpow_sub_one₀ h5]
      have hmul : (3 * lam) * ((1 + 2 * lam) ^ y * (1 + 2 * lam)⁻¹ *
          ((2 + lam ^ 2) ^ (2 * d - w) * (2 + lam ^ 2)) *
          ((1 + lam + lam ^ 2) ^ (w - d - y) * (1 + lam + lam ^ 2)⁻¹)) =
          H3 w d y * (((2 + lam ^ 2) * (3 * lam)) / ((1 + 2 * lam) * (1 + lam + lam ^ 2))) := by
        unfold H3; field_simp [h2, h5]
      rw [hmul]
      exact mul_le_of_le_one_right (H3_pos _ _ _).le
        ((div_le_one (mul_pos one_add_two_lam_pos one_add_lam_add_lam_sq_pos)).mpr ratio_H_34.le)
  have sH4 : stepCoeffH j * H4 (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H4 w d y := by
    have ed : (d - 1) - (y - 1) = d - y := by omega
    rcases j with ⟨j, hj⟩
    unfold H4
    rw [ed]
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((0 + 1 : ℕ) : ℤ) - 2 * (d - 1)) = (y - (w - 2 * d)) - 2 := by
        simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - 2 * (d - 1) = (w - 2 * d) + 1 := by simp; omega
      rw [e1, e2, zpow_sub₀ h2, zpow_ofNat, zpow_add_one₀ h3]
      have hmul : (2 + lam) * ((1 + 2 * lam) ^ (y - (w - 2 * d)) / (1 + 2 * lam) ^ 2 *
          ((3 * lam) ^ (w - 2 * d) * (3 * lam)) * (1 + lam + lam ^ 2) ^ (d - y)) =
          H4 w d y * ((3 * lam * (2 + lam)) / (1 + 2 * lam) ^ 2) := by unfold H4; ring
      rw [hmul]
      exact mul_le_of_le_one_right (H4_pos _ _ _).le
        ((div_le_one (sq_pos_of_pos one_add_two_lam_pos)).mpr ratio_M_23.le)
    | 1, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((1 + 1 : ℕ) : ℤ) - 2 * (d - 1)) = (y - (w - 2 * d)) - 1 := by
        simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - 2 * (d - 1) = w - 2 * d := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h2]
      exact le_of_eq (by field_simp [h2])
    | 2, _ =>
      simp only [stepCoeffH]
      have e1 : (y - 1) - (w - ((2 + 1 : ℕ) : ℤ) - 2 * (d - 1)) = y - (w - 2 * d) := by
        simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - 2 * (d - 1) = (w - 2 * d) - 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h3]
      exact le_of_eq (by
        have hmul : (3 * lam) * ((1 + 2 * lam) ^ (y - (w - 2 * d)) *
            ((3 * lam) ^ (w - 2 * d) * (3 * lam)⁻¹) * (1 + lam + lam ^ 2) ^ (d - y)) =
            ((1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) *
              (1 + lam + lam ^ 2) ^ (d - y)) * ((3 * lam) * (3 * lam)⁻¹) := by ring
        rw [hmul, mul_inv_cancel₀ h3, mul_one])
  have sH5 : stepCoeffH j * H5 (w - (j.val + 1 : ℕ)) (d - 1) (y - 1) ≤ H5 w d y := by
    rcases j with ⟨j, hj⟩
    unfold H5
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffH]
      have e1 : 3 * (d - 1) - (w - ((0 + 1 : ℕ) : ℤ)) = (3 * d - w) - 2 := by simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - 2 * (d - 1) - (y - 1) = (w - 2 * d - y) + 2 := by
        simp; omega
      rw [e1, e2, zpow_sub_one₀ h3, zpow_sub₀ h5, zpow_ofNat, zpow_add₀ h6, zpow_ofNat]
      have hmul : (2 + lam) * ((3 * lam) ^ y * (3 * lam)⁻¹ *
          ((1 + lam + lam ^ 2) ^ (3 * d - w) / (1 + lam + lam ^ 2) ^ 2) *
          ((2 * lam + lam ^ 2) ^ (w - 2 * d - y) * (2 * lam + lam ^ 2) ^ 2)) =
          H5 w d y * (((2 + lam) * (2 * lam + lam ^ 2) ^ 2) /
            ((3 * lam) * (1 + lam + lam ^ 2) ^ 2)) := by unfold H5; field_simp [h3]
      rw [hmul]
      refine mul_le_of_le_one_right (H5_pos _ _ _).le
        ((div_le_one (mul_pos three_lam_pos (sq_pos_of_pos one_add_lam_add_lam_sq_pos))).mpr ?_)
      rw [lam_sq]; nlinarith [lam_sq, lam_gt, lam_lt]
    | 1, _ =>
      simp only [stepCoeffH]
      have e1 : 3 * (d - 1) - (w - ((1 + 1 : ℕ) : ℤ)) = (3 * d - w) - 1 := by simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - 2 * (d - 1) - (y - 1) = (w - 2 * d - y) + 1 := by
        simp; omega
      rw [e1, e2, zpow_sub_one₀ h3, zpow_sub_one₀ h5, zpow_add_one₀ h6]
      have hmul : (1 + 2 * lam) * ((3 * lam) ^ y * (3 * lam)⁻¹ *
          ((1 + lam + lam ^ 2) ^ (3 * d - w) * (1 + lam + lam ^ 2)⁻¹) *
          ((2 * lam + lam ^ 2) ^ (w - 2 * d - y) * (2 * lam + lam ^ 2))) =
          H5 w d y * (((1 + 2 * lam) * (2 * lam + lam ^ 2)) /
            ((3 * lam) * (1 + lam + lam ^ 2))) := by unfold H5; field_simp [h3, h5]
      rw [hmul]
      exact mul_le_of_le_one_right (H5_pos _ _ _).le
        ((div_le_one (mul_pos three_lam_pos one_add_lam_add_lam_sq_pos)).mpr ratio_H_45.le)
    | 2, _ =>
      simp only [stepCoeffH]
      have e1 : 3 * (d - 1) - (w - ((2 + 1 : ℕ) : ℤ)) = 3 * d - w := by simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - 2 * (d - 1) - (y - 1) = w - 2 * d - y := by simp; omega
      rw [e1, e2, zpow_sub_one₀ h3]
      exact le_of_eq (by
        have hmul : (3 * lam) * ((3 * lam) ^ y * (3 * lam)⁻¹ *
            (1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d - y)) =
            ((3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w) *
              (2 * lam + lam ^ 2) ^ (w - 2 * d - y)) * ((3 * lam) * (3 * lam)⁻¹) := by ring
        rw [hmul, mul_inv_cancel₀ h3, mul_one])
  have hc0 : 0 ≤ stepCoeffH j := by
    rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact two_add_lam_pos.le
    | 1, _ => exact one_add_two_lam_pos.le
    | 2, _ => exact three_lam_pos.le
  unfold H
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc0).trans sH1)
    (le_min
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc0).trans sH2)
      (le_min
        ((mul_le_mul_of_nonneg_left
          (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hc0).trans sH3)
        (le_min
          ((mul_le_mul_of_nonneg_left
            ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
              (min_le_left _ _)) hc0).trans sH4)
          ((mul_le_mul_of_nonneg_left
            ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
              (min_le_right _ _)) hc0).trans sH5))))

/-- **Proposition `prop:L-sol-open` (`sections/non-monotone.tex:564-567, 630-699`)**:
For all `w, d, y : ℕ` with `y ≤ d`, `L(w, d, y) ≤ H(w, d, y)`. -/
theorem L_le_H {w d y : ℕ} (hyd : y ≤ d) : L w d y ≤ H (w : ℤ) (d : ℤ) (y : ℤ) := by
  induction d generalizing w y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    rw [Nat.cast_zero, H_zero_eq_G _ 0 le_rfl]
    exact L_zero_le_G w 0
  | succ d ih =>
    cases y with
    | zero =>
      rw [Nat.cast_zero, H_zero_eq_G _ _ (Nat.cast_nonneg _)]
      exact L_zero_le_G w (d + 1)
    | succ y =>
      have hy' : y ≤ d := by omega
      rw [L_succ_succ]
      have hsub (j : Fin 3) (hc0 : 0 ≤ stepCoeffH j) :
          stepCoeffH j * L (w - (j.val + 1)) d y ≤ H (w : ℤ) ((d : ℤ) + 1) ((y : ℤ) + 1) := by
        have h1 := ih (w := w - (j.val + 1)) hy'
        have h2 : H ((w - (j.val + 1) : ℕ) : ℤ) (d : ℤ) (y : ℤ) ≤
            H ((w : ℤ) - (j.val + 1 : ℕ)) (d : ℤ) (y : ℤ) := H_antitone_w (by omega)
        have h3 := H_step_le (w : ℤ) ((d : ℤ) + 1) ((y : ℤ) + 1) j
        simp only [add_sub_cancel_right] at h3
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) hc0).trans h3
      rw [Nat.cast_succ, Nat.cast_succ]
      exact max_le (hsub ⟨0, by omega⟩ two_add_lam_pos.le)
        (max_le (hsub ⟨1, by omega⟩ one_add_two_lam_pos.le)
          (hsub ⟨2, by omega⟩ three_lam_pos.le))

/-- Second part of **Lemma `lem:Lwdo` (`sections/non-monotone.tex:319-324`)**:
for all `w, d, y : ℕ`, `L(w, d, y) ≤ FMin(w, d)`. -/
theorem L_le_FMin (w d y : ℕ) : L w d y ≤ FMin (w : ℤ) (d : ℤ) := by
  induction d generalizing w y with
  | zero =>
    rw [L_zero, Nat.cast_zero]
    by_cases hw : w = 0
    · subst hw; rw [Nat.cast_zero, FMin_zero_zero]; simp
    · simp only [hw, ↓reduceIte]
      exact (FMin_pos _ _).le
  | succ d ih =>
    have hstep (k : Fin 4) (c : ℝ) (hc0 : 0 ≤ c)
        (hcle : c ≤ (3 - (k.val : ℝ)) + (k.val : ℝ) * lam) (y' : ℕ) :
        c * L (w - k.val) d y' ≤ FMin (w : ℤ) ((d : ℤ) + 1) := by
      have h1 := (ih (w - k.val) y').trans (FMin_antitone_w (w₁ := (w : ℤ) - k.val) (by omega))
      have h2 := FMin_step_le (w : ℤ) ((d : ℤ) + 1) k
      simp only [add_sub_cancel_right] at h2
      exact (mul_le_mul hcle h1 (L_nonneg _ _ _) (hc0.trans hcle)).trans h2
    rw [Nat.cast_succ]
    cases y with
    | zero =>
      rw [L_succ_zero]
      have c1 : 2 + lam ^ 2 ≤ (3 - ((1 : ℕ) : ℝ)) + ((1 : ℕ) : ℝ) * lam := by
        rw [lam_sq]; norm_num; linarith [lam_gt]
      have c2 : 1 + lam + lam ^ 2 ≤ (3 - ((2 : ℕ) : ℝ)) + ((2 : ℕ) : ℝ) * lam := by
        rw [lam_sq]; norm_num; linarith [lam_gt]
      have c3 : 2 * lam + lam ^ 2 ≤ (3 - ((3 : ℕ) : ℝ)) + ((3 : ℕ) : ℝ) * lam := by
        rw [lam_sq]; norm_num; linarith [lam_gt]
      exact max_le (hstep ⟨1, by omega⟩ _ two_add_lam_sq_pos.le c1 0)
        (max_le (hstep ⟨2, by omega⟩ _ one_add_lam_add_lam_sq_pos.le c2 0)
          (hstep ⟨3, by omega⟩ _ two_lam_add_lam_sq_pos.le c3 0))
    | succ y =>
      rw [L_succ_succ]
      exact max_le (hstep ⟨1, by omega⟩ _ two_add_lam_pos.le (by norm_num) y)
        (max_le (hstep ⟨2, by omega⟩ _ one_add_two_lam_pos.le (by norm_num) y)
          (hstep ⟨3, by omega⟩ _ three_lam_pos.le (by norm_num) y))

/-- **Lemma `lem:Lwdo`, `y ≥ d` clause (`sections/non-monotone.tex:319-324`)**:
for `w ≤ 3 * d`, `L(w, d, y) ≤ mPrimeFormula w d`. -/
theorem L_le_mPrimeFormula {w d y : ℕ} (hw : w ≤ 3 * d) :
    L w d y ≤ mPrimeFormula w d :=
  (L_le_FMin w d y).trans_eq (FMin_eq_mPrimeFormula hw)

/-- **Lemma `lem:Lwdo`, 5-piece clause (`sections/non-monotone.tex:301-318`)**:
for `w ≤ 3 * d` and `y ≤ d`, `L(w, d, y)` satisfies the 5-piece closed-form bound. -/
theorem L_le_piecewise {w d y : ℕ} (hw : w ≤ 3 * d) (hyd : y ≤ d) :
    L w d y ≤
      if w ≤ d then
        (2 + lam) ^ y * (2 + lam ^ 2) ^ (d - y)
      else if w ≤ d + y then
        (2 + lam) ^ (y - (w - d)) * (1 + 2 * lam) ^ (w - d) * (2 + lam ^ 2) ^ (d - y)
      else if w ≤ 2 * d then
        (1 + 2 * lam) ^ y * (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d - y)
      else if w ≤ 2 * d + y then
        (1 + 2 * lam) ^ (y - (w - 2 * d)) * (3 * lam) ^ (w - 2 * d) *
          (1 + lam + lam ^ 2) ^ (d - y)
      else
        (3 * lam) ^ y * (1 + lam + lam ^ 2) ^ (3 * d - w) *
          (2 * lam + lam ^ 2) ^ (w - 2 * d - y) := by
  refine (L_le_H hyd).trans_eq ?_
  have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
  have hydz : (y : ℤ) ≤ d := by exact_mod_cast hyd
  by_cases h1 : w ≤ d
  · simp only [h1, ↓reduceIte]
    rw [H_eq_H1 hy0 hydz (by exact_mod_cast h1), H1]
    have s : (d : ℤ) - (y : ℤ) = ((d - y : ℕ) : ℤ) := by omega
    rw [s, zpow_natCast, zpow_natCast]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w ≤ d + y
    · simp only [h2, ↓reduceIte]
      rw [H_eq_H2 hydz (by omega) (by exact_mod_cast h2), H2]
      have s1 : (y : ℤ) - ((w : ℤ) - (d : ℤ)) = ((y - (w - d) : ℕ) : ℤ) := by omega
      have s2 : (w : ℤ) - (d : ℤ) = ((w - d : ℕ) : ℤ) := by omega
      have s3 : (d : ℤ) - (y : ℤ) = ((d - y : ℕ) : ℤ) := by omega
      rw [s1, s2, s3, zpow_natCast, zpow_natCast, zpow_natCast]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : w ≤ 2 * d
      · simp only [h3, ↓reduceIte]
        rw [H_eq_H3 hy0 (by omega) (by exact_mod_cast h3), H3]
        have s1 : 2 * (d : ℤ) - (w : ℤ) = ((2 * d - w : ℕ) : ℤ) := by omega
        have s2 : (w : ℤ) - (d : ℤ) - (y : ℤ) = ((w - d - y : ℕ) : ℤ) := by omega
        rw [s1, s2, zpow_natCast, zpow_natCast, zpow_natCast]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : w ≤ 2 * d + y
        · simp only [h4, ↓reduceIte]
          rw [H_eq_H4 hy0 hydz (by omega) (by exact_mod_cast h4), H4]
          have s1 : (y : ℤ) - ((w : ℤ) - 2 * (d : ℤ)) = ((y - (w - 2 * d) : ℕ) : ℤ) := by omega
          have s2 : (w : ℤ) - 2 * (d : ℤ) = ((w - 2 * d : ℕ) : ℤ) := by omega
          have s3 : (d : ℤ) - (y : ℤ) = ((d - y : ℕ) : ℤ) := by omega
          rw [s1, s2, s3, zpow_natCast, zpow_natCast, zpow_natCast]
        · simp only [h4, ↓reduceIte]
          rw [H_eq_H5 hy0 hydz (by omega), H5]
          have s1 : 3 * (d : ℤ) - (w : ℤ) = ((3 * d - w : ℕ) : ℤ) := by omega
          have s2 : (w : ℤ) - 2 * (d : ℤ) - (y : ℤ) = ((w - 2 * d - y : ℕ) : ℤ) := by omega
          rw [s1, s2, zpow_natCast, zpow_natCast, zpow_natCast]

/-! ### Continuous optimization over `m` (`pess-nonmonotone-ntran`, `non-monotone.tex:190-246`) -/

private lemma rpow_le_rpow_of_base_gt_one {a x y : ℝ} (ha : 1 ≤ a) (hxy : x ≤ y) :
    a ^ x ≤ a ^ y :=
  Real.rpow_le_rpow_of_exponent_le ha hxy

/-- Monotonicity of `3^m * mPrimeReal w (t - m)` for `m ≥ t / 3`:
for `t / 3 ≤ m` and `w ≤ 3 * (t - m)`,
`3^m * mPrimeReal w (t - m) ≤ 3^(t/3) * mPrimeReal w (2t/3)`. -/
theorem pow_three_mul_mPrimeReal_le {w t m : ℝ} (hw0 : 0 ≤ w) (hm_lo : t / 3 ≤ m)
    (hw_hi : w ≤ 3 * (t - m)) :
    (3 : ℝ) ^ m * mPrimeReal w (t - m) ≤ (3 : ℝ) ^ (t / 3) * mPrimeReal w (2 * t / 3) := by
  have h1p : 0 < 2 + lam := two_add_lam_pos
  have h2p : 0 < 1 + 2 * lam := one_add_two_lam_pos
  have h3p : 0 < 3 * lam := three_lam_pos
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hF1_anti : ∀ m₁ m₂ : ℝ, m₁ ≤ m₂ →
      (3 : ℝ) ^ m₂ * ((2 + lam) ^ w * (3 : ℝ) ^ (t - m₂ - w)) ≤
        (3 : ℝ) ^ m₁ * ((2 + lam) ^ w * (3 : ℝ) ^ (t - m₁ - w)) := by
    intro m₁ m₂ _
    have heq : ∀ x : ℝ, (3 : ℝ) ^ x * ((2 + lam) ^ w * (3 : ℝ) ^ (t - x - w)) =
        (2 + lam) ^ w * (3 : ℝ) ^ (t - w) := by
      intro x
      rw [mul_left_comm, ← Real.rpow_add h30]
      congr 2; ring
    rw [heq, heq]
  have hF2_anti : ∀ m₁ m₂ : ℝ, m₁ ≤ m₂ →
      (3 : ℝ) ^ m₂ * ((1 + 2 * lam) ^ (w - (t - m₂)) * (2 + lam) ^ (2 * (t - m₂) - w)) ≤
        (3 : ℝ) ^ m₁ * ((1 + 2 * lam) ^ (w - (t - m₁)) * (2 + lam) ^ (2 * (t - m₁) - w)) := by
    intro m₁ m₂ hm
    have hrewrite : ∀ x : ℝ,
        (3 : ℝ) ^ x * ((1 + 2 * lam) ^ (w - (t - x)) * (2 + lam) ^ (2 * (t - x) - w)) =
          ((1 + 2 * lam) ^ (w - t) * (2 + lam) ^ (2 * t - w)) *
            ((3 * (1 + 2 * lam) / (2 + lam) ^ 2) ^ x) := by
      intro x
      rw [show w - (t - x) = (w - t) + x by ring, Real.rpow_add h2p,
        show 2 * (t - x) - w = (2 * t - w) - 2 * x by ring, Real.rpow_sub h1p,
        Real.rpow_mul h1p.le, Real.rpow_two,
        Real.div_rpow (mul_pos h30 h2p).le (sq_pos_of_pos h1p).le,
        Real.mul_rpow h30.le h2p.le]
      ring
    rw [hrewrite m₂, hrewrite m₁]
    have hcoeff_pos : 0 ≤ (1 + 2 * lam) ^ (w - t) * (2 + lam) ^ (2 * t - w) :=
      mul_nonneg (Real.rpow_nonneg h2p.le _) (Real.rpow_nonneg h1p.le _)
    have hbase_le : 3 * (1 + 2 * lam) / (2 + lam) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos h1p)).mpr ratio_M_12.le
    have hbase_pos : 0 < 3 * (1 + 2 * lam) / (2 + lam) ^ 2 :=
      div_pos (mul_pos h30 h2p) (sq_pos_of_pos h1p)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hm) hcoeff_pos
  have hF3_anti : ∀ m₁ m₂ : ℝ, m₁ ≤ m₂ →
      (3 : ℝ) ^ m₂ * ((3 * lam) ^ (w - 2 * (t - m₂)) * (1 + 2 * lam) ^ (3 * (t - m₂) - w)) ≤
        (3 : ℝ) ^ m₁ * ((3 * lam) ^ (w - 2 * (t - m₁)) * (1 + 2 * lam) ^ (3 * (t - m₁) - w)) := by
    intro m₁ m₂ hm
    have hrewrite : ∀ x : ℝ,
        (3 : ℝ) ^ x * ((3 * lam) ^ (w - 2 * (t - x)) * (1 + 2 * lam) ^ (3 * (t - x) - w)) =
          ((3 * lam) ^ (w - 2 * t) * (1 + 2 * lam) ^ (3 * t - w)) *
            ((3 * (3 * lam) ^ 2 / (1 + 2 * lam) ^ 3) ^ x) := by
      intro x
      have hpow3 : (1 + 2 * lam) ^ (3 * x) = ((1 + 2 * lam) ^ (3 : ℕ)) ^ x := by
        rw [← Real.rpow_natCast (1 + 2 * lam) 3, ← Real.rpow_mul h2p.le]
        norm_num
      rw [show w - 2 * (t - x) = (w - 2 * t) + 2 * x by ring, Real.rpow_add h3p,
        Real.rpow_mul h3p.le, Real.rpow_two,
        show 3 * (t - x) - w = (3 * t - w) - 3 * x by ring, Real.rpow_sub h2p, hpow3,
        Real.div_rpow (mul_pos h30 (sq_pos_of_pos h3p)).le (pow_pos h2p 3).le,
        Real.mul_rpow h30.le (sq_pos_of_pos h3p).le]
      ring
    rw [hrewrite m₂, hrewrite m₁]
    have hcoeff_pos : 0 ≤ (3 * lam) ^ (w - 2 * t) * (1 + 2 * lam) ^ (3 * t - w) :=
      mul_nonneg (Real.rpow_nonneg h3p.le _) (Real.rpow_nonneg h2p.le _)
    have hnum_le : 3 * (3 * lam) ^ 2 ≤ (1 + 2 * lam) ^ 3 := by
      have : 3 * (3 * lam) ^ 2 = 27 * lam ^ 2 := by ring
      rw [this, lam_sq]; nlinarith [lam_sq, lam_gt]
    have hbase_le : 3 * (3 * lam) ^ 2 / (1 + 2 * lam) ^ 3 ≤ 1 :=
      (div_le_one (pow_pos h2p 3)).mpr hnum_le
    have hbase_pos : 0 < 3 * (3 * lam) ^ 2 / (1 + 2 * lam) ^ 3 :=
      div_pos (mul_pos h30 (sq_pos_of_pos h3p)) (pow_pos h2p 3)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hm) hcoeff_pos
  have hm_eq_min : ∀ d : ℝ, 0 ≤ d →
      mPrimeReal w d =
        min ((2 + lam) ^ w * (3 : ℝ) ^ (d - w))
          (min ((1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w))
            ((3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w))) := by
    intro d hd
    have h12 : (2 + lam) ^ w * (3 : ℝ) ^ (d - w) ≤
        (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) ↔ w ≤ d := by
      have hr : (2 + lam) ^ w * (3 : ℝ) ^ (d - w) /
          ((1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)) =
          ((2 + lam) ^ 2 / (3 * (1 + 2 * lam))) ^ (w - d) := by
        have e1 : (2 + lam) ^ w / (2 + lam) ^ (2 * d - w) = ((2 + lam) ^ 2) ^ (w - d) := by
          rw [← Real.rpow_sub h1p, ← Real.rpow_natCast (2 + lam) 2, ← Real.rpow_mul h1p.le]
          congr 1; norm_num; ring
        have e2 : (3 : ℝ) ^ (d - w) = ((3 : ℝ) ^ (w - d))⁻¹ := by
          rw [← Real.rpow_neg h30.le]; congr 1; ring
        have hcalc : (2 + lam) ^ w * (3 : ℝ) ^ (d - w) /
            ((1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)) =
            ((2 + lam) ^ w / (2 + lam) ^ (2 * d - w)) * (3 : ℝ) ^ (d - w) /
              (1 + 2 * lam) ^ (w - d) := by ring
        rw [hcalc, e1, e2, Real.div_rpow (sq_pos_of_pos h1p).le (mul_pos h30 h2p).le,
          Real.mul_rpow h30.le h2p.le]
        have h3ne : (3 : ℝ) ^ (w - d) ≠ 0 := (Real.rpow_pos_of_pos h30 _).ne'
        have h2ne : (1 + 2 * lam) ^ (w - d) ≠ 0 := (Real.rpow_pos_of_pos h2p _).ne'
        field_simp
      rw [← div_le_one (mul_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h1p _)), hr]
      have hb : 1 < (2 + lam) ^ 2 / (3 * (1 + 2 * lam)) :=
        (one_lt_div (mul_pos h30 h2p)).mpr ratio_M_12
      constructor
      · intro h; by_contra hgt; push Not at hgt
        have := Real.one_lt_rpow hb (by linarith : 0 < w - d)
        linarith
      · intro h; exact Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)
    have h23 : (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) ≤
        (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) ↔ w ≤ 2 * d := by
      have hr : (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) /
          ((3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)) =
          ((1 + 2 * lam) ^ 2 / ((3 * lam) * (2 + lam))) ^ (w - 2 * d) := by
        have e1 : (1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ (3 * d - w) =
            ((1 + 2 * lam) ^ 2) ^ (w - 2 * d) := by
          rw [← Real.rpow_sub h2p, ← Real.rpow_natCast (1 + 2 * lam) 2, ← Real.rpow_mul h2p.le]
          congr 1; norm_num; ring
        have e2 : (2 + lam) ^ (2 * d - w) = ((2 + lam) ^ (w - 2 * d))⁻¹ := by
          rw [← Real.rpow_neg h1p.le]; congr 1; ring
        have hcalc : (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) /
            ((3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)) =
            ((1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ (3 * d - w)) * (2 + lam) ^ (2 * d - w) /
              (3 * lam) ^ (w - 2 * d) := by ring
        rw [hcalc, e1, e2, Real.div_rpow (sq_pos_of_pos h2p).le (mul_pos h3p h1p).le,
          Real.mul_rpow h3p.le h1p.le]
        have h1ne : (2 + lam) ^ (w - 2 * d) ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
        have h3ne : (3 * lam) ^ (w - 2 * d) ≠ 0 := (Real.rpow_pos_of_pos h3p _).ne'
        field_simp
      rw [← div_le_one (mul_pos (Real.rpow_pos_of_pos h3p _) (Real.rpow_pos_of_pos h2p _)), hr]
      have hb : 1 < (1 + 2 * lam) ^ 2 / ((3 * lam) * (2 + lam)) :=
        (one_lt_div (mul_pos h3p h1p)).mpr ratio_M_23
      constructor
      · intro h; by_contra hgt; push Not at hgt
        have := Real.one_lt_rpow hb (by linarith : 0 < w - 2 * d)
        linarith
      · intro h; exact Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)
    by_cases hw1 : w ≤ d
    · rw [mPrimeReal_of_le hw1, min_eq_left (h23.mpr (by linarith)), min_eq_left (h12.mpr hw1)]
    · have h21 : (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) ≤
          (2 + lam) ^ w * (3 : ℝ) ^ (d - w) := le_of_not_ge fun h ↦ hw1 (h12.mp h)
      by_cases hw2 : w ≤ 2 * d
      · rw [mPrimeReal_of_gt_le hw1 hw2, min_eq_left (h23.mpr hw2), min_eq_right h21]
      · have h32 : (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) ≤
            (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) :=
          le_of_not_ge fun h ↦ hw2 (h23.mp h)
        rw [mPrimeReal_of_gt hw1 hw2, min_eq_right h32, min_eq_right (h32.trans h21)]
  have htm_nonneg : 0 ≤ t - m := by linarith
  have h2t3_nonneg : 0 ≤ 2 * t / 3 := by linarith
  have hsub_t3 : t - t / 3 = 2 * t / 3 := by ring
  rw [hm_eq_min (t - m) htm_nonneg, hm_eq_min (2 * t / 3) h2t3_nonneg,
    mul_min_of_nonneg _ _ (Real.rpow_nonneg h30.le _),
    mul_min_of_nonneg _ _ (Real.rpow_nonneg h30.le _),
    mul_min_of_nonneg _ _ (Real.rpow_nonneg h30.le _),
    mul_min_of_nonneg _ _ (Real.rpow_nonneg h30.le _), ← hsub_t3]
  exact min_le_min (hF1_anti (t / 3) m hm_lo)
    (min_le_min (hF2_anti (t / 3) m hm_lo) (hF3_anti (t / 3) m hm_lo))

/-- **Core optimization in Lemma `pess-nonmonotone-ntran` (`sections/non-monotone.tex:190-246`)**:
For every `n, t, m : ℕ` with `n ≤ 3 * t`, `2 * t ≤ n`, `3 * m ≤ n`, and `m ≤ t`,
`3 ^ m * L (3 * t - n) (t - m) (2 * m) ≤ 3 ^ (t / 3) * mPrimeReal (3 * t - n) (2 * t / 3)`. -/
theorem pow_three_mul_L_le_monotone_bound {n t m : ℕ} (ht_lo : n ≤ 3 * t) (ht_hi : 2 * t ≤ n)
    (hm_n : 3 * m ≤ n) (hm_t : m ≤ t) :
    (3 : ℝ) ^ m * L (3 * t - n) (t - m) (2 * m) ≤
      (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) := by
  have hw_le_3d : 3 * t - n ≤ 3 * (t - m) := by omega
  by_cases hm3 : t ≤ 3 * m
  · calc
      (3 : ℝ) ^ m * L (3 * t - n) (t - m) (2 * m)
        ≤ (3 : ℝ) ^ m * mPrimeFormula (3 * t - n) (t - m) := by
          gcongr; exact L_le_mPrimeFormula hw_le_3d
      _ = (3 : ℝ) ^ (m : ℝ) * mPrimeReal ((3 * t - n : ℕ) : ℝ) ((t : ℝ) - (m : ℝ)) := by
          rw [mPrimeFormula_eq_mPrimeReal hw_le_3d, Real.rpow_natCast, Nat.cast_sub hm_t]
      _ ≤ (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) := by
          refine pow_three_mul_mPrimeReal_le (Nat.cast_nonneg _) ?_ ?_
          · have : (t : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm3
            linarith
          · rw [← Nat.cast_sub hm_t]; exact_mod_cast hw_le_3d
  · have hyd : 2 * m ≤ t - m := by omega
    have hw_le_dy : 3 * t - n ≤ (t - m) + 2 * m := by omega
    have h30 : (0 : ℝ) < 3 := by norm_num
    have h1p : 0 < 2 + lam := two_add_lam_pos
    have h2p : 0 < 1 + 2 * lam := one_add_two_lam_pos
    have h4p : 0 < 2 + lam ^ 2 := two_add_lam_sq_pos
    have hcase1_eq : ∀ x : ℝ,
        (3 : ℝ) ^ x * ((2 + lam) ^ (2 * x) * (2 + lam ^ 2) ^ ((t : ℝ) - 3 * x)) =
          (2 + lam ^ 2) ^ (t : ℝ) * ((3 * (2 + lam) ^ 2 / (2 + lam ^ 2) ^ 3) ^ x) := by
      intro x
      have hp2 : (2 + lam) ^ (2 * x) = ((2 + lam) ^ (2 : ℕ)) ^ x := by
        rw [← Real.rpow_natCast (2 + lam) 2, ← Real.rpow_mul h1p.le]
        norm_num
      have hp3 : (2 + lam ^ 2) ^ (3 * x) = ((2 + lam ^ 2) ^ (3 : ℕ)) ^ x := by
        rw [← Real.rpow_natCast (2 + lam ^ 2) 3, ← Real.rpow_mul h4p.le]
        norm_num
      rw [hp2, Real.rpow_sub h4p, hp3,
        Real.div_rpow (mul_pos h30 (sq_pos_of_pos h1p)).le (pow_pos h4p 3).le,
        Real.mul_rpow h30.le (sq_pos_of_pos h1p).le]
      ring
    have hcase2_eq : ∀ x : ℝ,
        (3 : ℝ) ^ x * ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + x) *
          (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + x) * (2 + lam ^ 2) ^ ((t : ℝ) - 3 * x)) =
          ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ)) * (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ)) *
            (2 + lam ^ 2) ^ (t : ℝ)) *
            ((3 * (2 + lam) * (1 + 2 * lam) / (2 + lam ^ 2) ^ 3) ^ x) := by
      intro x
      have hp3 : (2 + lam ^ 2) ^ (3 * x) = ((2 + lam ^ 2) ^ (3 : ℕ)) ^ x := by
        rw [← Real.rpow_natCast (2 + lam ^ 2) 3, ← Real.rpow_mul h4p.le]
        norm_num
      rw [Real.rpow_add h1p, Real.rpow_add h2p, Real.rpow_sub h4p, hp3,
        Real.div_rpow (mul_pos (mul_pos h30 h1p) h2p).le (pow_pos h4p 3).le,
        Real.mul_rpow (mul_pos h30 h1p).le h2p.le, Real.mul_rpow h30.le h1p.le]
      ring
    have hr1_ge : 1 ≤ 3 * (2 + lam) ^ 2 / (2 + lam ^ 2) ^ 3 :=
      (one_le_div (pow_pos h4p 3)).mpr ratio_pess_case1.le
    have hr2_ge : 1 ≤ 3 * (2 + lam) * (1 + 2 * lam) / (2 + lam ^ 2) ^ 3 :=
      (one_le_div (pow_pos h4p 3)).mpr ratio_pess_case2.le
    have hwcast : ((3 * t - n : ℕ) : ℝ) = 3 * (t : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub ht_lo, Nat.cast_mul, Nat.cast_ofNat]
    have hcase2_at_t3 :
        (3 : ℝ) ^ ((t : ℝ) / 3) * ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + (t : ℝ) / 3) *
          (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + (t : ℝ) / 3) *
            (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((t : ℝ) / 3))) =
          (3 : ℝ) ^ ((t : ℝ) / 3) *
            ((1 + 2 * lam) ^ (((3 * t - n : ℕ) : ℝ) - 2 * (t : ℝ) / 3) *
              (2 + lam) ^ (2 * (2 * (t : ℝ) / 3) - ((3 * t - n : ℕ) : ℝ))) := by
      rw [hwcast, show (t : ℝ) - 3 * ((t : ℝ) / 3) = 0 by ring, Real.rpow_zero, mul_one]
      congr 1; rw [mul_comm]
      congr 1 <;> (congr 1; ring)
    have hcase1_at_t3 :
        (3 : ℝ) ^ ((t : ℝ) / 3) * ((2 + lam) ^ (2 * ((t : ℝ) / 3)) *
          (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((t : ℝ) / 3))) =
          (3 : ℝ) ^ ((t : ℝ) / 3) * (2 + lam) ^ (2 * (t : ℝ) / 3) := by
      rw [show (t : ℝ) - 3 * ((t : ℝ) / 3) = 0 by ring, Real.rpow_zero, mul_one]
      congr 2; ring
    by_cases hw_le_d : 3 * t - n ≤ t - m
    · have hL1 : (3 : ℝ) ^ m * L (3 * t - n) (t - m) (2 * m) ≤
          (3 : ℝ) ^ (m : ℝ) * ((2 + lam) ^ (2 * (m : ℝ)) *
            (2 + lam ^ 2) ^ ((t : ℝ) - 3 * (m : ℝ))) := by
        have hstep := (L_le_H hyd).trans (by
          rw [H_eq_H1 (Nat.cast_nonneg _) (by exact_mod_cast hyd) (by exact_mod_cast hw_le_d)])
        refine (mul_le_mul_of_nonneg_left hstep (pow_nonneg h30.le m)).trans_eq ?_
        unfold H1
        have hs : ((t - m : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) = ((t - 3 * m : ℕ) : ℤ) := by omega
        rw [hs, zpow_natCast, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (by omega : 3 * m ≤ t), Nat.cast_mul, Nat.cast_ofNat]
      by_cases hw_2t3 : 3 * (3 * t - n) ≤ 2 * t
      · have hm_le_t3 : (m : ℝ) ≤ (t : ℝ) / 3 := by
          have : 3 * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 3 * m ≤ t)
          linarith
        have hmono : (3 : ℝ) ^ (m : ℝ) * ((2 + lam) ^ (2 * (m : ℝ)) *
            (2 + lam ^ 2) ^ ((t : ℝ) - 3 * (m : ℝ))) ≤
            (3 : ℝ) ^ ((t : ℝ) / 3) * (2 + lam) ^ (2 * (t : ℝ) / 3) := by
          rw [← hcase1_at_t3, hcase1_eq (m : ℝ), hcase1_eq ((t : ℝ) / 3)]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_base_gt_one hr1_ge hm_le_t3)
            (Real.rpow_nonneg h4p.le _)
        refine (hL1.trans hmono).trans ?_
        have hw_le_2t3r : ((3 * t - n : ℕ) : ℝ) ≤ 2 * (t : ℝ) / 3 := by
          have : 3 * ((3 * t - n : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hw_2t3
          linarith
        rw [mPrimeReal_of_le hw_le_2t3r]
        have hsplit : (2 + lam) ^ (2 * (t : ℝ) / 3) =
            (2 + lam) ^ ((3 * t - n : ℕ) : ℝ) *
              (2 + lam) ^ (2 * (t : ℝ) / 3 - ((3 * t - n : ℕ) : ℝ)) := by
          rw [← Real.rpow_add h1p]; congr 1; ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow h1p.le (by linarith [lam_lt_one]) (by linarith))
            (Real.rpow_nonneg h1p.le _))
          (Real.rpow_nonneg h30.le _)
      · have hm_le_m0 : (m : ℝ) ≤ (n : ℝ) - 2 * (t : ℝ) := by
          have : m + 2 * t ≤ n := by omega
          have h' : (m : ℝ) + 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hgt_2t3 : 2 * (t : ℝ) / 3 < 3 * (t : ℝ) - (n : ℝ) := by
          have : 2 * t < 3 * (3 * t - n) := by omega
          have h' : 2 * (t : ℝ) < 3 * ((3 * t - n : ℕ) : ℝ) := by exact_mod_cast this
          rw [hwcast] at h'; linarith
        have hm0_le_t3 : (n : ℝ) - 2 * (t : ℝ) ≤ (t : ℝ) / 3 := by linarith
        have h1_to_m0 :
            (3 : ℝ) ^ (m : ℝ) * ((2 + lam) ^ (2 * (m : ℝ)) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * (m : ℝ))) ≤
            (3 : ℝ) ^ ((n : ℝ) - 2 * (t : ℝ)) * ((2 + lam) ^ (2 * ((n : ℝ) - 2 * (t : ℝ))) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((n : ℝ) - 2 * (t : ℝ)))) := by
          rw [hcase1_eq (m : ℝ), hcase1_eq ((n : ℝ) - 2 * (t : ℝ))]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_base_gt_one hr1_ge hm_le_m0)
            (Real.rpow_nonneg h4p.le _)
        have hjoin :
            (3 : ℝ) ^ ((n : ℝ) - 2 * (t : ℝ)) * ((2 + lam) ^ (2 * ((n : ℝ) - 2 * (t : ℝ))) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((n : ℝ) - 2 * (t : ℝ)))) =
            (3 : ℝ) ^ ((n : ℝ) - 2 * (t : ℝ)) *
              ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + ((n : ℝ) - 2 * (t : ℝ))) *
                (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + ((n : ℝ) - 2 * (t : ℝ))) *
                  (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((n : ℝ) - 2 * (t : ℝ)))) := by
          rw [show 2 * (t : ℝ) - (n : ℝ) + ((n : ℝ) - 2 * (t : ℝ)) = 0 by ring,
            Real.rpow_zero, mul_one,
            show (n : ℝ) - 2 * (t : ℝ) + ((n : ℝ) - 2 * (t : ℝ)) =
              2 * ((n : ℝ) - 2 * (t : ℝ)) by ring]
        have hm0_to_t3 :
            (3 : ℝ) ^ ((n : ℝ) - 2 * (t : ℝ)) *
              ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + ((n : ℝ) - 2 * (t : ℝ))) *
                (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + ((n : ℝ) - 2 * (t : ℝ))) *
                  (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((n : ℝ) - 2 * (t : ℝ)))) ≤
            (3 : ℝ) ^ ((t : ℝ) / 3) *
              ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + (t : ℝ) / 3) *
                (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + (t : ℝ) / 3) *
                  (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((t : ℝ) / 3))) := by
          rw [hcase2_eq ((n : ℝ) - 2 * (t : ℝ)), hcase2_eq ((t : ℝ) / 3)]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_base_gt_one hr2_ge hm0_le_t3)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1p.le _) (Real.rpow_nonneg h2p.le _))
              (Real.rpow_nonneg h4p.le _))
        refine (hL1.trans (h1_to_m0.trans (hjoin.le.trans hm0_to_t3))).trans_eq ?_
        rw [hcase2_at_t3]
        have hgt : ¬ (((3 * t - n : ℕ) : ℝ) ≤ 2 * (t : ℝ) / 3) := by rw [hwcast]; linarith
        have hle2 : ((3 * t - n : ℕ) : ℝ) ≤ 2 * (2 * (t : ℝ) / 3) := by
          rw [hwcast]
          have : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_hi
          linarith
        rw [mPrimeReal_of_gt_le hgt hle2]
    · have hL2 : (3 : ℝ) ^ m * L (3 * t - n) (t - m) (2 * m) ≤
          (3 : ℝ) ^ (m : ℝ) * ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + (m : ℝ)) *
            (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + (m : ℝ)) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * (m : ℝ))) := by
        have hstep := (L_le_H hyd).trans (by
          rw [H_eq_H2 (by exact_mod_cast hyd)
            (by exact_mod_cast (by omega : t - m ≤ 3 * t - n)) (by exact_mod_cast hw_le_dy)])
        refine (mul_le_mul_of_nonneg_left hstep (pow_nonneg h30.le m)).trans_eq ?_
        unfold H2
        have s1 : ((2 * m : ℕ) : ℤ) - (((3 * t - n : ℕ) : ℤ) - ((t - m : ℕ) : ℤ)) =
            ((n - 2 * t + m : ℕ) : ℤ) := by omega
        have s2 : ((3 * t - n : ℕ) : ℤ) - ((t - m : ℕ) : ℤ) =
            ((2 * t + m - n : ℕ) : ℤ) := by omega
        have s3 : ((t - m : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) = ((t - 3 * m : ℕ) : ℤ) := by omega
        rw [s1, s2, s3, zpow_natCast, zpow_natCast, zpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast]
        have c1 : ((n - 2 * t + m : ℕ) : ℝ) = (n : ℝ) - 2 * (t : ℝ) + (m : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub ht_hi, Nat.cast_mul, Nat.cast_ofNat]
        have c2 : ((2 * t + m - n : ℕ) : ℝ) = 2 * (t : ℝ) - (n : ℝ) + (m : ℝ) := by
          have : n ≤ 2 * t + m := by omega
          rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
        have c3 : ((t - 3 * m : ℕ) : ℝ) = (t : ℝ) - 3 * (m : ℝ) := by
          rw [Nat.cast_sub (by omega : 3 * m ≤ t), Nat.cast_mul, Nat.cast_ofNat]
        rw [c1, c2, c3]
      have hm_le_t3 : (m : ℝ) ≤ (t : ℝ) / 3 := by
        have : 3 * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 3 * m ≤ t)
        linarith
      have hinc :
          (3 : ℝ) ^ (m : ℝ) * ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + (m : ℝ)) *
            (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + (m : ℝ)) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * (m : ℝ))) ≤
          (3 : ℝ) ^ ((t : ℝ) / 3) * ((2 + lam) ^ ((n : ℝ) - 2 * (t : ℝ) + (t : ℝ) / 3) *
            (1 + 2 * lam) ^ (2 * (t : ℝ) - (n : ℝ) + (t : ℝ) / 3) *
              (2 + lam ^ 2) ^ ((t : ℝ) - 3 * ((t : ℝ) / 3))) := by
        rw [hcase2_eq (m : ℝ), hcase2_eq ((t : ℝ) / 3)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_base_gt_one hr2_ge hm_le_t3)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1p.le _) (Real.rpow_nonneg h2p.le _))
            (Real.rpow_nonneg h4p.le _))
      refine (hL2.trans hinc).trans_eq ?_
      rw [hcase2_at_t3]
      have hgt : ¬ (((3 * t - n : ℕ) : ℝ) ≤ 2 * (t : ℝ) / 3) := by
        have : t - m < 3 * t - n := by omega
        have h1 : (t : ℝ) - (m : ℝ) < ((3 * t - n : ℕ) : ℝ) := by
          rw [← Nat.cast_sub hm_t]; exact_mod_cast this
        linarith
      have hle2 : ((3 * t - n : ℕ) : ℝ) ≤ 2 * (2 * (t : ℝ) / 3) := by
        rw [hwcast]
        have : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_hi
        linarith
      rw [mPrimeReal_of_gt_le hgt hle2]

/-! ### Explicit numerical inequalities for Theorem 1 (`sections/monotone.tex:312, 323`) -/

/-- Exact closed form and numerical bound for Case 2 (`n / 3 < t ≤ 3 * n / 7`) of Theorem 1
(`sections/monotone.tex:312`). -/
theorem monotone_bound_case2_numeric {n t : ℕ} (ht_lo : n ≤ 3 * t) (ht_hi : 7 * t ≤ 3 * n) :
    (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) ≤
      (1.164 : ℝ) ^ n * (1.9023 : ℝ) ^ t := by
  have h1p : 0 < 2 + lam := two_add_lam_pos
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hwcast : ((3 * t - n : ℕ) : ℝ) = 3 * (t : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub ht_lo, Nat.cast_mul, Nat.cast_ofNat]
  have hw_le : ((3 * t - n : ℕ) : ℝ) ≤ 2 * (t : ℝ) / 3 := by
    rw [hwcast]
    have : 7 * (t : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast ht_hi
    linarith
  have hexact :
      (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) =
        (3 / (2 + lam)) ^ n * ((2 + lam) ^ 3 / 9) ^ t := by
    rw [mPrimeReal_of_le hw_le, hwcast]
    have h1 : (2 + lam) ^ (3 * (t : ℝ) - (n : ℝ)) =
        ((2 + lam) ^ 3) ^ t / (2 + lam) ^ n := by
      rw [Real.rpow_sub h1p, Real.rpow_natCast, Real.rpow_mul h1p.le]
      have h3t : ((2 + lam) ^ (3 : ℝ)) ^ (t : ℝ) = ((2 + lam) ^ (3 : ℕ)) ^ t := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      rw [h3t]
    have h2 : (3 : ℝ) ^ ((t : ℝ) / 3) * (3 : ℝ) ^ (2 * (t : ℝ) / 3 - (3 * (t : ℝ) - (n : ℝ))) =
        (3 : ℝ) ^ n / (9 : ℝ) ^ t := by
      rw [← Real.rpow_add h30,
        show (t : ℝ) / 3 + (2 * (t : ℝ) / 3 - (3 * (t : ℝ) - (n : ℝ))) = (n : ℝ) - 2 * (t : ℝ) by
          ring,
        Real.rpow_sub h30, Real.rpow_natCast, Real.rpow_mul h30.le, Real.rpow_two,
        Real.rpow_natCast]
      norm_num
    rw [div_pow, div_pow, ← mul_assoc, mul_comm ((3 : ℝ) ^ ((t : ℝ) / 3)), mul_assoc, h2, h1]
    ring
  rw [hexact]
  have hb1 : 3 / (2 + lam) ≤ 1.164 := by
    rw [div_le_iff₀ h1p]; linarith [lam_gt]
  have hb2 : (2 + lam) ^ 3 / 9 ≤ 1.9023 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9)]
    nlinarith [lam_sq, lam_lt]
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg h30.le h1p.le) hb1 n)
    (pow_le_pow_left₀ (div_nonneg (pow_nonneg h1p.le 3) (by norm_num)) hb2 t)
    (pow_nonneg (div_nonneg (pow_nonneg h1p.le 3) (by norm_num)) t)
    (pow_nonneg (by norm_num) n)

/-- Exact closed form and numerical bound for Case 3 (`3 * n / 7 < t ≤ n / 2`) of Theorem 1
(`sections/monotone.tex:323`). -/
theorem monotone_bound_case3_numeric {n t : ℕ} (ht_lo : 3 * n ≤ 7 * t) (ht_hi : 2 * t ≤ n) :
    (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) ≤
      (1.1962 : ℝ) ^ n * (1.7851 : ℝ) ^ t := by
  have h1p : 0 < 2 + lam := two_add_lam_pos
  have h2p : 0 < 1 + 2 * lam := one_add_two_lam_pos
  have h30 : (0 : ℝ) < 3 := by norm_num
  have ht_ge_n3 : n ≤ 3 * t := by omega
  have hwcast : ((3 * t - n : ℕ) : ℝ) = 3 * (t : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub ht_ge_n3, Nat.cast_mul, Nat.cast_ofNat]
  have hcase3_eq :
      (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) =
        ((2 + lam) / (1 + 2 * lam)) ^ n *
          (((3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5) ^ ((1 : ℝ) / 3)) ^ t) := by
    have hbody :
        (3 : ℝ) ^ ((t : ℝ) / 3) *
          ((1 + 2 * lam) ^ ((3 * (t : ℝ) - (n : ℝ)) - 2 * (t : ℝ) / 3) *
            (2 + lam) ^ (2 * (2 * (t : ℝ) / 3) - (3 * (t : ℝ) - (n : ℝ)))) =
        ((2 + lam) / (1 + 2 * lam)) ^ n *
          (((3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5) ^ ((1 : ℝ) / 3)) ^ t) := by
      have ha : (1 + 2 * lam) ^ ((3 * (t : ℝ) - (n : ℝ)) - 2 * (t : ℝ) / 3) =
          (1 + 2 * lam) ^ (7 * (t : ℝ) / 3) / (1 + 2 * lam) ^ n := by
        rw [show (3 * (t : ℝ) - (n : ℝ)) - 2 * (t : ℝ) / 3 = 7 * (t : ℝ) / 3 - (n : ℝ) by ring,
          Real.rpow_sub h2p, Real.rpow_natCast]
      have hb : (2 + lam) ^ (2 * (2 * (t : ℝ) / 3) - (3 * (t : ℝ) - (n : ℝ))) =
          (2 + lam) ^ n / (2 + lam) ^ (5 * (t : ℝ) / 3) := by
        rw [show 2 * (2 * (t : ℝ) / 3) - (3 * (t : ℝ) - (n : ℝ)) = (n : ℝ) - 5 * (t : ℝ) / 3 by
            ring,
          Real.rpow_sub h1p, Real.rpow_natCast]
      have hc : ((3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5) ^ ((1 : ℝ) / 3)) ^ t =
          (3 : ℝ) ^ ((t : ℝ) / 3) * (1 + 2 * lam) ^ (7 * (t : ℝ) / 3) /
            (2 + lam) ^ (5 * (t : ℝ) / 3) := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (div_nonneg (mul_nonneg h30.le (pow_nonneg h2p.le 7))
            (pow_nonneg h1p.le 5)),
          Real.div_rpow (mul_nonneg h30.le (pow_nonneg h2p.le 7)) (pow_nonneg h1p.le 5),
          Real.mul_rpow h30.le (pow_nonneg h2p.le 7),
          ← Real.rpow_natCast (1 + 2 * lam) 7, ← Real.rpow_mul h2p.le,
          ← Real.rpow_natCast (2 + lam) 5, ← Real.rpow_mul h1p.le]
        congr 1
        · congr 1
          · congr 1; ring
          · congr 1; norm_num; ring
        · congr 1; norm_num; ring
      rw [ha, hb, hc, div_pow]
      ring
    rw [hwcast]
    by_cases heq : 3 * (t : ℝ) - (n : ℝ) ≤ 2 * (t : ℝ) / 3
    · have h7t : 3 * (n : ℝ) ≤ 7 * (t : ℝ) := by exact_mod_cast ht_lo
      have htie : 3 * (t : ℝ) - (n : ℝ) = 2 * (t : ℝ) / 3 := by linarith
      rw [mPrimeReal_of_le heq, ← hbody, htie]
      simp [show 2 * (2 * (t : ℝ) / 3) - 2 * (t : ℝ) / 3 = 2 * (t : ℝ) / 3 by ring]
    · have hle2 : 3 * (t : ℝ) - (n : ℝ) ≤ 2 * (2 * (t : ℝ) / 3) := by
        have : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_hi
        linarith
      rw [mPrimeReal_of_gt_le heq hle2]
      exact hbody
  rw [hcase3_eq]
  have hb1 : (2 + lam) / (1 + 2 * lam) ≤ 1.1962 := by
    rw [div_le_iff₀ h2p]; linarith [lam_gt, lam_lt]
  have hb2_cubed : 3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5 ≤ (1.7851 : ℝ) ^ 3 := by
    rw [div_le_iff₀ (pow_pos h1p 5)]
    have hpow7 : (1 + 2 * lam) ^ 7 ≤ (2.1547006 : ℝ) ^ 7 :=
      pow_le_pow_left₀ h2p.le (by linarith [lam_lt]) 7
    have hpow5 : (2.5773502 : ℝ) ^ 5 ≤ (2 + lam) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [lam_gt]) 5
    linarith [show 3 * (2.1547006 : ℝ) ^ 7 ≤ (1.7851 : ℝ) ^ 3 * (2.5773502 : ℝ) ^ 5 by norm_num]
  have hb2 : (3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5) ^ ((1 : ℝ) / 3) ≤ 1.7851 := by
    have hnonneg : 0 ≤ 3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5 :=
      div_nonneg (mul_nonneg h30.le (pow_nonneg h2p.le 7)) (pow_nonneg h1p.le 5)
    calc
      (3 * (1 + 2 * lam) ^ 7 / (2 + lam) ^ 5) ^ ((1 : ℝ) / 3)
        ≤ ((1.7851 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hnonneg hb2_cubed (by norm_num)
      _ = 1.7851 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg h1p.le h2p.le) hb1 n)
    (pow_le_pow_left₀ (Real.rpow_nonneg
      (div_nonneg (mul_nonneg h30.le (pow_nonneg h2p.le 7)) (pow_nonneg h1p.le 5)) _) hb2 t)
    (pow_nonneg (Real.rpow_nonneg
      (div_nonneg (mul_nonneg h30.le (pow_nonneg h2p.le 7)) (pow_nonneg h1p.le 5)) _) t)
    (pow_nonneg (by norm_num) n)

/-- Exact evaluation of the Theorem 1 bound at `t = m`, `n = 2 * m`:
`3^(m/3) * mPrimeReal m (2m/3) = ((8 + 5 * √3)^(1/6))^(2m)`. -/
theorem monotone_bound_at_half_exact (m : ℕ) :
    (3 : ℝ) ^ ((m : ℝ) / 3) * mPrimeReal (m : ℝ) (2 * (m : ℝ) / 3) =
      ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (2 * m) := by
  have h1p : 0 < 2 + lam := two_add_lam_pos
  have h2p : 0 < 1 + 2 * lam := one_add_two_lam_pos
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hprod : 3 * (1 + 2 * lam) * (2 + lam) = 8 + 5 * Real.sqrt 3 := by
    have hmul : 3 * (1 + 2 * lam) * (2 + lam) = 6 + 6 * lam ^ 2 + 15 * lam := by ring
    rw [hmul, lam_sq, lam_eq_inv_sqrt_three]
    have hsq : 15 * (1 / Real.sqrt 3) = 5 * Real.sqrt 3 := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hbase_pos : 0 < 8 + 5 * Real.sqrt 3 := by positivity
  by_cases hm0 : m = 0
  · subst hm0; simp [mPrimeReal_zero_zero]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hgt : ¬ ((m : ℝ) ≤ 2 * (m : ℝ) / 3) := by linarith
    have hle2 : (m : ℝ) ≤ 2 * (2 * (m : ℝ) / 3) := by linarith
    rw [mPrimeReal_of_gt_le hgt hle2]
    have e1 : (m : ℝ) - 2 * (m : ℝ) / 3 = (m : ℝ) / 3 := by ring
    have e2 : 2 * (2 * (m : ℝ) / 3) - (m : ℝ) = (m : ℝ) / 3 := by ring
    rw [e1, e2, ← mul_assoc, ← Real.mul_rpow h30.le h2p.le,
      ← Real.mul_rpow (mul_pos h30 h2p).le h1p.le, hprod,
      ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    congr 1; push_cast; ring

/-- The exact half-weight base `(8 + 5 * √3)^(1/6)` lies strictly between `1.598` and `1.5982`. -/
theorem enum3_half_base_bounds :
    (1.598 : ℝ) < (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6) ∧
      (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6) < (1.5982 : ℝ) := by
  have hbase_pos : 0 < 8 + 5 * Real.sqrt 3 := by positivity
  have hlo : (1.598 : ℝ) ^ (6 : ℕ) < 8 + 5 * Real.sqrt 3 := by
    have h1 : (1.598 : ℝ) ^ (6 : ℕ) < 16.652 := by norm_num
    nlinarith [sqrt_three_gt]
  have hhi : 8 + 5 * Real.sqrt 3 < (1.5982 : ℝ) ^ (6 : ℕ) := by
    have h1 : (16.664 : ℝ) < (1.5982 : ℝ) ^ (6 : ℕ) := by norm_num
    nlinarith [sqrt_three_lt]
  constructor
  · calc
      (1.598 : ℝ) = ((1.598 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ < (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (by positivity) hlo (by norm_num)
  · calc
      (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)
        < ((1.5982 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_lt_rpow hbase_pos.le hhi (by norm_num)
      _ = 1.5982 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- And `2 / (8 + 5 * √3)^(1/6) > 1.251`, establishing the `1.251^{n - o(n)}` Majority lower bound
in the Corollary (`sections/introduction.tex:182-184`). -/
theorem two_div_enum3_half_base_gt :
    (1.251 : ℝ) < 2 / (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6) := by
  have hpos : 0 < (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6) := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith [enum3_half_base_bounds.2]

end Papers.arxiv_2403_09134
