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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence and Closed-Form Bounds for Non-Monotone Transversal Trees

This module formalizes the recurrence `L(w, d, y)` and its closed-form upper bounds `G`, `H`, and
`M'` from Section 4 (`sections/monotone.tex`) and Section 5 (`sections/non-monotone.tex`) of
`arXiv:2403.09134`, together with the continuous optimization over the disjoint depth `m` and the
explicit numerical constants appearing in Theorem 1.

## Main definitions

* `Papers.arxiv_2403_09134.lam`: the edge-marking attenuation factor `λ = 1 / √3`.
* `Papers.arxiv_2403_09134.mPrimeReal`, `mPrimeFormula`: closed-form monotone bound `M'(w, d)`.
* `Papers.arxiv_2403_09134.L`: the three-parameter recurrence `L(w, d, y)` (`def:Lwdo`).
* `Papers.arxiv_2403_09134.G1`, `G2`, `G3`, `G`: the `y = 0` envelope functions (`prop:G`).
* `Papers.arxiv_2403_09134.H1`, `H2`, `H3`, `H4`, `H5`, `H`: the five-regime envelope functions
  for `0 ≤ y ≤ d` (`prop:H`).

## Main results

* `Papers.arxiv_2403_09134.G_eq_G1`, `G_eq_G2`, `G_eq_G3` (`prop:G`, `claim:G-sol-1`,
  `claim:G-sol-2`), `L_zero_le_G` (`prop:L-sol-open-0`, `lem:Lwdo-0`).
* `Papers.arxiv_2403_09134.H_eq_H1`..`H_eq_H5` (`prop:H`, `claim:H-sol-1`..`4`), `L_le_H`
  (`prop:L-sol-open`), `L_le_mPrimeFormula` (`lem:Lwdo`).
* `Papers.arxiv_2403_09134.pow_three_mul_L_le_monotone_bound`: optimization over `m ∈ [0, n/3]`
  recovering `3 ^ (t / 3) * mPrimeReal (3 * t - n) (2 * t / 3)` (`pess-nonmonotone-ntran`).
* `Papers.arxiv_2403_09134.monotone_bound_case2_numeric`, `monotone_bound_case3_numeric`,
  `monotone_bound_at_half_exact`, `enum3_half_base_bounds`: explicit bounds for Theorem 1.
-/

public section

namespace Papers.arxiv_2403_09134

/-! ### The constant `λ = 1 / √3` and basic inequalities -/

/-- The geometric-mean marking attenuation factor `λ = 1 / √3` (`sections/monotone.tex:216`). -/
noncomputable def lam : ℝ :=
  1 / Real.sqrt 3

theorem lam_eq_inv_sqrt_three : lam = 1 / Real.sqrt 3 := by rfl

private lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := by positivity

theorem lam_pos : 0 < lam := by
  rw [lam]; positivity

theorem lam_sq : lam ^ 2 = 1 / 3 := by
  rw [lam, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem lam_mul_lam : lam * lam = 1 / 3 := by
  rw [← sq, lam_sq]

theorem sqrt_three_gt : (1.7320508 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7320508)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt_three_lt : Real.sqrt 3 < (1.7320509 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7320509)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem lam_gt : (0.5773502 : ℝ) < lam := by
  rw [lam, lt_div_iff₀ sqrt_three_pos]
  nlinarith [sqrt_three_lt]

theorem lam_lt : lam < (0.5773503 : ℝ) := by
  rw [lam, div_lt_iff₀ sqrt_three_pos]
  nlinarith [sqrt_three_gt]

theorem lam_lt_one : lam < 1 := by linarith [lam_lt]

theorem two_add_lam_pos : 0 < 2 + lam := by linarith [lam_pos]
theorem one_add_two_lam_pos : 0 < 1 + 2 * lam := by linarith [lam_pos]
theorem three_lam_pos : 0 < 3 * lam := by linarith [lam_pos]
theorem two_add_lam_sq_pos : 0 < 2 + lam ^ 2 := by rw [lam_sq]; norm_num
theorem one_add_lam_add_lam_sq_pos : 0 < 1 + lam + lam ^ 2 := by
  rw [lam_sq]; linarith [lam_pos]
theorem two_lam_add_lam_sq_pos : 0 < 2 * lam + lam ^ 2 := by
  rw [lam_sq]; linarith [lam_pos]

/-! ### Fundamental rational/radical ratio inequalities -/

theorem two_add_lam_gt_one_add_two_lam : 1 + 2 * lam < 2 + lam := by linarith [lam_lt_one]
theorem one_add_two_lam_gt_three_lam : 3 * lam < 1 + 2 * lam := by linarith [lam_lt_one]
theorem two_add_lam_sq_gt_one_add_lam_add_lam_sq :
    1 + lam + lam ^ 2 < 2 + lam ^ 2 := by linarith [lam_lt_one]
theorem one_add_lam_add_lam_sq_gt_two_lam_add_lam_sq :
    2 * lam + lam ^ 2 < 1 + lam + lam ^ 2 := by linarith [lam_lt_one]
theorem one_lt_two_lam_add_lam_sq : 1 < 2 * lam + lam ^ 2 := by rw [lam_sq]; linarith [lam_gt]
theorem one_lt_three_lam : 1 < 3 * lam := by linarith [lam_gt]

theorem ratio_M_12 : 3 * (1 + 2 * lam) < (2 + lam) ^ 2 := by nlinarith [lam_sq, lam_gt]
theorem ratio_M_23 : 3 * lam * (2 + lam) < (1 + 2 * lam) ^ 2 := by nlinarith [lam_sq, lam_gt]
theorem ratio_G_23 : (2 * lam + lam ^ 2) * (2 + lam ^ 2) < (1 + lam + lam ^ 2) ^ 2 := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt, lam_lt]
theorem ratio_H_23 :
    (2 + lam) * (1 + lam + lam ^ 2) < (1 + 2 * lam) * (2 + lam ^ 2) := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt, lam_lt]
theorem ratio_H_34 :
    (2 + lam ^ 2) * (3 * lam) < (1 + 2 * lam) * (1 + lam + lam ^ 2) := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt, lam_lt]
theorem ratio_H_45 :
    (1 + 2 * lam) * (2 * lam + lam ^ 2) < (3 * lam) * (1 + lam + lam ^ 2) := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt, lam_lt]
theorem ratio_pess_case1 : (2 + lam ^ 2) ^ 3 < 3 * (2 + lam) ^ 2 := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt]
theorem ratio_pess_case2 : (2 + lam ^ 2) ^ 3 < 3 * (2 + lam) * (1 + 2 * lam) := by
  rw [lam_sq]; nlinarith [lam_sq, lam_gt]

/-! ### Closed-form `M'` formulas (`sections/monotone.tex:273-278`) -/

/-- Continuous real-valued version of the monotone 3-piece formula `M'(w, d)` for `0 ≤ w ≤ 3d`. -/
noncomputable def mPrimeReal (w d : ℝ) : ℝ :=
  if w ≤ d then
    (2 + lam) ^ w * (3 : ℝ) ^ (d - w)
  else if w ≤ 2 * d then
    (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)
  else
    (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)

theorem mPrimeReal_of_le {w d : ℝ} (h : w ≤ d) :
    mPrimeReal w d = (2 + lam) ^ w * (3 : ℝ) ^ (d - w) := by
  unfold mPrimeReal; simp only [h, ↓reduceIte]

theorem mPrimeReal_of_gt_le {w d : ℝ} (h1 : ¬ w ≤ d) (h2 : w ≤ 2 * d) :
    mPrimeReal w d = (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) := by
  unfold mPrimeReal; simp only [h1, h2, ↓reduceIte]

theorem mPrimeReal_of_gt {w d : ℝ} (h1 : ¬ w ≤ d) (h2 : ¬ w ≤ 2 * d) :
    mPrimeReal w d = (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) := by
  unfold mPrimeReal; simp only [h1, h2, ↓reduceIte]

theorem mPrimeReal_zero_zero : mPrimeReal 0 0 = 1 := by
  rw [mPrimeReal_of_le le_rfl]; simp

/-- Integer-exponent version of the monotone 3-piece formula `M'(w, d)` (`thm:Mwd`). -/
noncomputable def mPrimeFormula (w d : ℕ) : ℝ :=
  if w ≤ d then
    (2 + lam) ^ w * (3 : ℝ) ^ (d - w)
  else if w ≤ 2 * d then
    (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)
  else
    (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)

theorem mPrimeFormula_eq_mPrimeReal {w d : ℕ} (hw : w ≤ 3 * d) :
    mPrimeFormula w d = mPrimeReal (w : ℝ) (d : ℝ) := by
  unfold mPrimeFormula mPrimeReal
  by_cases h1 : w ≤ d
  · have h1r : (w : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
    simp only [h1, h1r, ↓reduceIte, Real.rpow_natCast]
    rw [← Nat.cast_sub h1, Real.rpow_natCast]
  · have h1r : ¬ ((w : ℝ) ≤ (d : ℝ)) := by exact_mod_cast h1
    simp only [h1, h1r, ↓reduceIte]
    by_cases h2 : w ≤ 2 * d
    · have h2r : (w : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast h2
      simp only [h2, h2r, ↓reduceIte]
      have hsub1 : ((w - d : ℕ) : ℝ) = (w : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
      have hsub2 : ((2 * d - w : ℕ) : ℝ) = 2 * (d : ℝ) - (w : ℝ) := by
        rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hsub1, ← hsub2, Real.rpow_natCast, Real.rpow_natCast]
    · have h2r : ¬ ((w : ℝ) ≤ 2 * (d : ℝ)) := by exact_mod_cast h2
      simp only [h2, h2r, ↓reduceIte]
      have hsub1 : ((w - 2 * d : ℕ) : ℝ) = (w : ℝ) - 2 * (d : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hsub2 : ((3 * d - w : ℕ) : ℝ) = 3 * (d : ℝ) - (w : ℝ) := by
        rw [Nat.cast_sub hw, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hsub1, ← hsub2, Real.rpow_natCast, Real.rpow_natCast]

/-- First branch `F_1` for `M'(w, d)` with integer exponents. -/
noncomputable def F1 (w d : ℤ) : ℝ := (2 + lam) ^ w * (3 : ℝ) ^ (d - w)
/-- Second branch `F_2` for `M'(w, d)`. -/
noncomputable def F2 (w d : ℤ) : ℝ := (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)
/-- Third branch `F_3` for `M'(w, d)`. -/
noncomputable def F3 (w d : ℤ) : ℝ := (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)

/-- Pointwise minimum `FMin(w, d) = min(F_1, F_2, F_3)`. -/
noncomputable def FMin (w d : ℤ) : ℝ := min (F1 w d) (min (F2 w d) (F3 w d))

theorem F1_pos (w d : ℤ) : 0 < F1 w d := by
  unfold F1; exact mul_pos (zpow_pos two_add_lam_pos _) (zpow_pos (by norm_num) _)

theorem F2_pos (w d : ℤ) : 0 < F2 w d := by
  unfold F2; exact mul_pos (zpow_pos one_add_two_lam_pos _) (zpow_pos two_add_lam_pos _)

theorem F3_pos (w d : ℤ) : 0 < F3 w d := by
  unfold F3; exact mul_pos (zpow_pos three_lam_pos _) (zpow_pos one_add_two_lam_pos _)

theorem FMin_pos (w d : ℤ) : 0 < FMin w d := by
  unfold FMin; exact lt_min (F1_pos w d) (lt_min (F2_pos w d) (F3_pos w d))

theorem FMin_zero_zero : FMin 0 0 = 1 := by
  unfold FMin F1 F2 F3; simp

theorem zpow_le_one_iff_nonpos {a : ℝ} (ha : 1 < a) (k : ℤ) :
    a ^ k ≤ 1 ↔ k ≤ 0 := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hgt : (1 : ℝ) < a ^ k := one_lt_zpow₀ ha hk
    linarith
  · intro hk
    exact zpow_le_one_of_nonpos₀ ha.le hk

theorem div_le_one_iff_le {x y : ℝ} (hy : 0 < y) : x / y ≤ 1 ↔ x ≤ y :=
  div_le_one hy

theorem F1_div_F2 (w d : ℤ) :
    F1 w d / F2 w d = ((2 + lam) ^ 2 / (3 * (1 + 2 * lam))) ^ (w - d) := by
  unfold F1 F2
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have e1 : (2 + lam) ^ w / (2 + lam) ^ (2 * d - w) = ((2 + lam) ^ 2) ^ (w - d) := by
    rw [← zpow_sub₀ h1, ← zpow_natCast (2 + lam) 2, ← zpow_mul]; congr 1; omega
  have e2 : (3 : ℝ) ^ (d - w) = ((3 : ℝ) ^ (w - d))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have hcalc : (2 + lam) ^ w * (3 : ℝ) ^ (d - w) /
      ((1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w)) =
      ((2 + lam) ^ w / (2 + lam) ^ (2 * d - w)) * (3 : ℝ) ^ (d - w) /
        (1 + 2 * lam) ^ (w - d) := by ring
  rw [hcalc, e1, e2, div_zpow, mul_zpow]
  field_simp

theorem F2_div_F3 (w d : ℤ) :
    F2 w d / F3 w d = ((1 + 2 * lam) ^ 2 / ((3 * lam) * (2 + lam))) ^ (w - 2 * d) := by
  unfold F2 F3
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (3 * lam) ≠ 0 := three_lam_pos.ne'
  have e1 : (1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ (3 * d - w) =
      ((1 + 2 * lam) ^ 2) ^ (w - 2 * d) := by
    rw [← zpow_sub₀ h2, ← zpow_natCast (1 + 2 * lam) 2, ← zpow_mul]; congr 1; omega
  have e2 : (2 + lam) ^ (2 * d - w) = ((2 + lam) ^ (w - 2 * d))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have hcalc : (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) /
      ((3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)) =
      ((1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ (3 * d - w)) * (2 + lam) ^ (2 * d - w) /
        (3 * lam) ^ (w - 2 * d) := by ring
  rw [hcalc, e1, e2, div_zpow, mul_zpow (3 * lam) (2 + lam)]
  field_simp

theorem F1_le_F2_iff (w d : ℤ) : F1 w d ≤ F2 w d ↔ w ≤ d := by
  rw [← div_le_one_iff_le (F2_pos w d), F1_div_F2]
  have hbase : 1 < (2 + lam) ^ 2 / (3 * (1 + 2 * lam)) :=
    (one_lt_div (mul_pos (by norm_num) one_add_two_lam_pos)).mpr ratio_M_12
  rw [zpow_le_one_iff_nonpos hbase]; omega

theorem F2_le_F3_iff (w d : ℤ) : F2 w d ≤ F3 w d ↔ w ≤ 2 * d := by
  rw [← div_le_one_iff_le (F3_pos w d), F2_div_F3]
  have hbase : 1 < (1 + 2 * lam) ^ 2 / ((3 * lam) * (2 + lam)) :=
    (one_lt_div (mul_pos three_lam_pos two_add_lam_pos)).mpr ratio_M_23
  rw [zpow_le_one_iff_nonpos hbase]; omega

theorem FMin_eq_mPrimeFormula {w d : ℕ} (hw : w ≤ 3 * d) :
    FMin (w : ℤ) (d : ℤ) = mPrimeFormula w d := by
  unfold FMin mPrimeFormula
  have h12 := F1_le_F2_iff (w : ℤ) (d : ℤ)
  have h23 := F2_le_F3_iff (w : ℤ) (d : ℤ)
  by_cases h1 : w ≤ d
  · have h1z : (w : ℤ) ≤ (d : ℤ) := by exact_mod_cast h1
    have h2z : (w : ℤ) ≤ 2 * (d : ℤ) := by omega
    simp only [h1, ↓reduceIte]
    rw [min_eq_left (h23.mpr h2z), min_eq_left (h12.mpr h1z)]
    unfold F1
    rw [zpow_natCast, ← Nat.cast_sub h1, zpow_natCast]
  · simp only [h1, ↓reduceIte]
    have h1z : ¬ ((w : ℤ) ≤ (d : ℤ)) := by exact_mod_cast h1
    have h21 : F2 (w : ℤ) (d : ℤ) ≤ F1 (w : ℤ) (d : ℤ) :=
      le_of_not_ge fun h ↦ h1z (h12.mp h)
    by_cases h2 : w ≤ 2 * d
    · have h2z : (w : ℤ) ≤ 2 * (d : ℤ) := by exact_mod_cast h2
      simp only [h2, ↓reduceIte]
      rw [min_eq_left (h23.mpr h2z), min_eq_right h21]
      unfold F2
      have s1 : (w : ℤ) - (d : ℤ) = ((w - d : ℕ) : ℤ) := by omega
      have s2 : 2 * (d : ℤ) - (w : ℤ) = ((2 * d - w : ℕ) : ℤ) := by omega
      rw [s1, s2, zpow_natCast, zpow_natCast]
    · have h2z : ¬ ((w : ℤ) ≤ 2 * (d : ℤ)) := by exact_mod_cast h2
      have h32 : F3 (w : ℤ) (d : ℤ) ≤ F2 (w : ℤ) (d : ℤ) :=
        le_of_not_ge fun h ↦ h2z (h23.mp h)
      simp only [h2, ↓reduceIte]
      rw [min_eq_right h32, min_eq_right (h32.trans h21)]
      unfold F3
      have s1 : (w : ℤ) - 2 * (d : ℤ) = ((w - 2 * d : ℕ) : ℤ) := by omega
      have s2 : 3 * (d : ℤ) - (w : ℤ) = ((3 * d - w : ℕ) : ℤ) := by omega
      rw [s1, s2, zpow_natCast, zpow_natCast]

theorem F1_antitone_w {w₁ w₂ d : ℤ} (h : w₁ ≤ w₂) : F1 w₂ d ≤ F1 w₁ d := by
  rw [← div_le_one_iff_le (F1_pos w₁ d)]
  unfold F1
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have heq : (2 + lam) ^ w₂ * (3 : ℝ) ^ (d - w₂) / ((2 + lam) ^ w₁ * (3 : ℝ) ^ (d - w₁)) =
      ((3 : ℝ) / (2 + lam)) ^ (w₁ - w₂) := by
    rw [div_zpow]
    have e1 : (2 + lam) ^ w₂ / (2 + lam) ^ w₁ = ((2 + lam) ^ (w₁ - w₂))⁻¹ := by
      rw [← zpow_sub₀ h1, ← zpow_neg]; congr 1; omega
    have e2 : (3 : ℝ) ^ (d - w₂) / (3 : ℝ) ^ (d - w₁) = (3 : ℝ) ^ (w₁ - w₂) := by
      rw [← zpow_sub₀ h3]; congr 1; omega
    calc
      (2 + lam) ^ w₂ * (3 : ℝ) ^ (d - w₂) / ((2 + lam) ^ w₁ * (3 : ℝ) ^ (d - w₁))
        = ((2 + lam) ^ w₂ / (2 + lam) ^ w₁) * ((3 : ℝ) ^ (d - w₂) / (3 : ℝ) ^ (d - w₁)) := by ring
      _ = ((2 + lam) ^ (w₁ - w₂))⁻¹ * (3 : ℝ) ^ (w₁ - w₂) := by rw [e1, e2]
      _ = (3 : ℝ) ^ (w₁ - w₂) / (2 + lam) ^ (w₁ - w₂) := by ring
  rw [heq]
  exact zpow_le_one_of_nonpos₀
    (by rw [le_div_iff₀ two_add_lam_pos]; linarith [lam_lt_one]) (by omega)

theorem F2_antitone_w {w₁ w₂ d : ℤ} (h : w₁ ≤ w₂) : F2 w₂ d ≤ F2 w₁ d := by
  rw [← div_le_one_iff_le (F2_pos w₁ d)]
  unfold F2
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have heq : (1 + 2 * lam) ^ (w₂ - d) * (2 + lam) ^ (2 * d - w₂) /
      ((1 + 2 * lam) ^ (w₁ - d) * (2 + lam) ^ (2 * d - w₁)) =
      ((2 + lam) / (1 + 2 * lam)) ^ (w₁ - w₂) := by
    rw [div_zpow]
    have e1 : (1 + 2 * lam) ^ (w₂ - d) / (1 + 2 * lam) ^ (w₁ - d) =
        ((1 + 2 * lam) ^ (w₁ - w₂))⁻¹ := by
      rw [← zpow_sub₀ h2, ← zpow_neg]; congr 1; omega
    have e2 : (2 + lam) ^ (2 * d - w₂) / (2 + lam) ^ (2 * d - w₁) =
        (2 + lam) ^ (w₁ - w₂) := by
      rw [← zpow_sub₀ h1]; congr 1; omega
    calc
      (1 + 2 * lam) ^ (w₂ - d) * (2 + lam) ^ (2 * d - w₂) /
          ((1 + 2 * lam) ^ (w₁ - d) * (2 + lam) ^ (2 * d - w₁))
        = ((1 + 2 * lam) ^ (w₂ - d) / (1 + 2 * lam) ^ (w₁ - d)) *
            ((2 + lam) ^ (2 * d - w₂) / (2 + lam) ^ (2 * d - w₁)) := by ring
      _ = ((1 + 2 * lam) ^ (w₁ - w₂))⁻¹ * (2 + lam) ^ (w₁ - w₂) := by rw [e1, e2]
      _ = (2 + lam) ^ (w₁ - w₂) / (1 + 2 * lam) ^ (w₁ - w₂) := by ring
  rw [heq]
  exact zpow_le_one_of_nonpos₀
    (by rw [le_div_iff₀ one_add_two_lam_pos]; linarith [two_add_lam_gt_one_add_two_lam]) (by omega)

theorem F3_antitone_w {w₁ w₂ d : ℤ} (h : w₁ ≤ w₂) : F3 w₂ d ≤ F3 w₁ d := by
  rw [← div_le_one_iff_le (F3_pos w₁ d)]
  unfold F3
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (3 * lam) ≠ 0 := three_lam_pos.ne'
  have heq : (3 * lam) ^ (w₂ - 2 * d) * (1 + 2 * lam) ^ (3 * d - w₂) /
      ((3 * lam) ^ (w₁ - 2 * d) * (1 + 2 * lam) ^ (3 * d - w₁)) =
      ((1 + 2 * lam) / (3 * lam)) ^ (w₁ - w₂) := by
    rw [div_zpow]
    have e1 : (3 * lam) ^ (w₂ - 2 * d) / (3 * lam) ^ (w₁ - 2 * d) =
        ((3 * lam) ^ (w₁ - w₂))⁻¹ := by
      rw [← zpow_sub₀ h3, ← zpow_neg]; congr 1; omega
    have e2 : (1 + 2 * lam) ^ (3 * d - w₂) / (1 + 2 * lam) ^ (3 * d - w₁) =
        (1 + 2 * lam) ^ (w₁ - w₂) := by
      rw [← zpow_sub₀ h2]; congr 1; omega
    calc
      (3 * lam) ^ (w₂ - 2 * d) * (1 + 2 * lam) ^ (3 * d - w₂) /
          ((3 * lam) ^ (w₁ - 2 * d) * (1 + 2 * lam) ^ (3 * d - w₁))
        = ((3 * lam) ^ (w₂ - 2 * d) / (3 * lam) ^ (w₁ - 2 * d)) *
            ((1 + 2 * lam) ^ (3 * d - w₂) / (1 + 2 * lam) ^ (3 * d - w₁)) := by ring
      _ = ((3 * lam) ^ (w₁ - w₂))⁻¹ * (1 + 2 * lam) ^ (w₁ - w₂) := by rw [e1, e2]
      _ = (1 + 2 * lam) ^ (w₁ - w₂) / (3 * lam) ^ (w₁ - w₂) := by ring
  rw [heq]
  exact zpow_le_one_of_nonpos₀
    (by rw [le_div_iff₀ three_lam_pos]; linarith [one_add_two_lam_gt_three_lam]) (by omega)

theorem FMin_antitone_w {w₁ w₂ d : ℤ} (h : w₁ ≤ w₂) : FMin w₂ d ≤ FMin w₁ d := by
  unfold FMin
  exact min_le_min (F1_antitone_w h) (min_le_min (F2_antitone_w h) (F3_antitone_w h))

private lemma F1_step_le (w d : ℤ) (j : Fin 4) :
    ((3 - (j.val : ℝ)) + (j.val : ℝ) * lam) * F1 (w - j.val) (d - 1) ≤ F1 w d := by
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h30 : (3 : ℝ) ≠ 0 := by norm_num
  rcases j with ⟨j, hj⟩
  unfold F1
  match j, hj with
  | 0, _ =>
    have e1 : d - 1 - (w - ((0 : ℕ) : ℤ)) = (d - w) - 1 := by simp; omega
    simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
    rw [show d - 1 - w = (d - w) - 1 by omega, zpow_sub_one₀ h30]
    exact le_of_eq (by field_simp [h30])
  | 1, _ =>
    simp only [Nat.cast_one, one_mul]
    rw [show d - 1 - (w - 1) = d - w by omega, zpow_sub_one₀ h1]
    exact le_of_eq (by field_simp [h1]; ring)
  | 2, _ =>
    simp only [Nat.cast_ofNat]
    rw [show d - 1 - (w - 2) = (d - w) + 1 by omega, zpow_sub₀ h1, zpow_add_one₀ h30, zpow_ofNat]
    have hmul : (3 - 2 + 2 * lam) * ((2 + lam) ^ w / (2 + lam) ^ 2 * ((3 : ℝ) ^ (d - w) * 3)) =
        (2 + lam) ^ w * (3 : ℝ) ^ (d - w) * ((3 * (1 + 2 * lam)) / (2 + lam) ^ 2) := by ring
    rw [hmul]
    exact mul_le_of_le_one_right (F1_pos w d).le
      ((div_le_one (sq_pos_of_pos two_add_lam_pos)).mpr ratio_M_12.le)
  | 3, _ =>
    simp only [Nat.cast_ofNat]
    rw [show d - 1 - (w - 3) = (d - w) + 2 by omega, zpow_sub₀ h1, zpow_add₀ h30, zpow_ofNat,
      zpow_ofNat]
    have hmul : (3 - 3 + 3 * lam) * ((2 + lam) ^ w / (2 + lam) ^ 3 *
        ((3 : ℝ) ^ (d - w) * (3 : ℝ) ^ 2)) =
        (2 + lam) ^ w * (3 : ℝ) ^ (d - w) * ((27 * lam) / (2 + lam) ^ 3) := by ring
    rw [hmul]
    refine mul_le_of_le_one_right (F1_pos w d).le
      ((div_le_one (pow_pos two_add_lam_pos 3)).mpr ?_)
    nlinarith [lam_sq, lam_gt, lam_lt]

private lemma F2_step_le (w d : ℤ) (j : Fin 4) :
    ((3 - (j.val : ℝ)) + (j.val : ℝ) * lam) * F2 (w - j.val) (d - 1) ≤ F2 w d := by
  have h1 : (2 + lam) ≠ 0 := two_add_lam_pos.ne'
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  rcases j with ⟨j, hj⟩
  unfold F2
  match j, hj with
  | 0, _ =>
    simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
    rw [show w - (d - 1) = (w - d) + 1 by omega,
      show 2 * (d - 1) - w = (2 * d - w) - 2 by omega, zpow_add_one₀ h2, zpow_sub₀ h1, zpow_ofNat]
    have hmul : 3 * ((1 + 2 * lam) ^ (w - d) * (1 + 2 * lam) *
        ((2 + lam) ^ (2 * d - w) / (2 + lam) ^ 2)) =
        (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) *
          ((3 * (1 + 2 * lam)) / (2 + lam) ^ 2) := by ring
    rw [hmul]
    exact mul_le_of_le_one_right (F2_pos w d).le
      ((div_le_one (sq_pos_of_pos two_add_lam_pos)).mpr ratio_M_12.le)
  | 1, _ =>
    simp only [Nat.cast_one, one_mul]
    rw [show w - 1 - (d - 1) = w - d by omega,
      show 2 * (d - 1) - (w - 1) = (2 * d - w) - 1 by omega, zpow_sub_one₀ h1]
    exact le_of_eq (by field_simp [h1]; ring)
  | 2, _ =>
    simp only [Nat.cast_ofNat]
    rw [show w - 2 - (d - 1) = (w - d) - 1 by omega,
      show 2 * (d - 1) - (w - 2) = 2 * d - w by omega, zpow_sub_one₀ h2]
    exact le_of_eq (by field_simp [h2]; ring)
  | 3, _ =>
    simp only [Nat.cast_ofNat]
    rw [show w - 3 - (d - 1) = (w - d) - 2 by omega,
      show 2 * (d - 1) - (w - 3) = (2 * d - w) + 1 by omega, zpow_sub₀ h2, zpow_add_one₀ h1,
      zpow_ofNat]
    have hmul : (3 - 3 + 3 * lam) * ((1 + 2 * lam) ^ (w - d) / (1 + 2 * lam) ^ 2 *
        ((2 + lam) ^ (2 * d - w) * (2 + lam))) =
        (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) *
          ((3 * lam * (2 + lam)) / (1 + 2 * lam) ^ 2) := by ring
    rw [hmul]
    exact mul_le_of_le_one_right (F2_pos w d).le
      ((div_le_one (sq_pos_of_pos one_add_two_lam_pos)).mpr ratio_M_23.le)

private lemma F3_step_le (w d : ℤ) (j : Fin 4) :
    ((3 - (j.val : ℝ)) + (j.val : ℝ) * lam) * F3 (w - j.val) (d - 1) ≤ F3 w d := by
  have h2 : (1 + 2 * lam) ≠ 0 := one_add_two_lam_pos.ne'
  have h3 : (3 * lam) ≠ 0 := three_lam_pos.ne'
  rcases j with ⟨j, hj⟩
  unfold F3
  match j, hj with
  | 0, _ =>
    simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero]
    rw [show w - 2 * (d - 1) = (w - 2 * d) + 2 by omega,
      show 3 * (d - 1) - w = (3 * d - w) - 3 by omega, zpow_add₀ h3, zpow_sub₀ h2,
      zpow_ofNat, zpow_ofNat]
    have hmul : 3 * ((3 * lam) ^ (w - 2 * d) * (3 * lam) ^ 2 *
        ((1 + 2 * lam) ^ (3 * d - w) / (1 + 2 * lam) ^ 3)) =
        (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) *
          ((27 * lam ^ 2) / (1 + 2 * lam) ^ 3) := by ring
    rw [hmul]
    refine mul_le_of_le_one_right (F3_pos w d).le
      ((div_le_one (pow_pos one_add_two_lam_pos 3)).mpr ?_)
    rw [lam_sq]; nlinarith [lam_sq, lam_gt]
  | 1, _ =>
    simp only [Nat.cast_one, one_mul]
    rw [show w - 1 - 2 * (d - 1) = (w - 2 * d) + 1 by omega,
      show 3 * (d - 1) - (w - 1) = (3 * d - w) - 2 by omega, zpow_add_one₀ h3, zpow_sub₀ h2,
      zpow_ofNat]
    have hmul : (3 - 1 + lam) * ((3 * lam) ^ (w - 2 * d) * (3 * lam) *
        ((1 + 2 * lam) ^ (3 * d - w) / (1 + 2 * lam) ^ 2)) =
        (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) *
          ((3 * lam * (2 + lam)) / (1 + 2 * lam) ^ 2) := by ring
    rw [hmul]
    exact mul_le_of_le_one_right (F3_pos w d).le
      ((div_le_one (sq_pos_of_pos one_add_two_lam_pos)).mpr ratio_M_23.le)
  | 2, _ =>
    simp only [Nat.cast_ofNat]
    rw [show w - 2 - 2 * (d - 1) = w - 2 * d by omega,
      show 3 * (d - 1) - (w - 2) = (3 * d - w) - 1 by omega, zpow_sub_one₀ h2]
    exact le_of_eq (by field_simp [h2]; ring)
  | 3, _ =>
    simp only [Nat.cast_ofNat]
    rw [show w - 3 - 2 * (d - 1) = (w - 2 * d) - 1 by omega,
      show 3 * (d - 1) - (w - 3) = 3 * d - w by omega, zpow_sub_one₀ h3]
    exact le_of_eq (by
      have hmul : (3 - 3 + 3 * lam) * ((3 * lam) ^ (w - 2 * d) * (3 * lam)⁻¹ *
          (1 + 2 * lam) ^ (3 * d - w)) =
          ((3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w)) *
            ((3 * lam) * (3 * lam)⁻¹) := by ring
      rw [hmul, mul_inv_cancel₀ h3, mul_one])

/-- One-step dominance of `FMin` over the ternary marking recurrence. -/
theorem FMin_step_le (w d : ℤ) (j : Fin 4) :
    ((3 - (j.val : ℝ)) + (j.val : ℝ) * lam) * FMin (w - j.val) (d - 1) ≤ FMin w d := by
  have hc_nonneg : 0 ≤ (3 - (j.val : ℝ)) + (j.val : ℝ) * lam := by
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : j.val ≤ 3)
    nlinarith [lam_pos]
  unfold FMin
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc_nonneg).trans (F1_step_le w d j))
    (le_min
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        hc_nonneg).trans (F2_step_le w d j))
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hc_nonneg).trans (F3_step_le w d j)))

/-! ### The recurrence `L(w, d, y)` (`sections/non-monotone.tex`, Definition `def:Lwdo`) -/

/-- Recursive upper-bound function `L(w, d, y)` from `sections/non-monotone.tex:261-289`.
For `d = 0`, `L(w, 0, y) = 1` if `w = 0` and `0` if `w > 0`; truncated `ℕ` subtraction `w - j`
matches clamping negative weights to `0` (`L(w, d, y) = L(0, d, y)` for `w ≤ 0`). -/
noncomputable def L : ℕ → ℕ → ℕ → ℝ
  | w, 0, _ => if w = 0 then 1 else 0
  | w, d + 1, 0 =>
    max ((2 + lam ^ 2) * L (w - 1) d 0)
      (max ((1 + lam + lam ^ 2) * L (w - 2) d 0)
        ((2 * lam + lam ^ 2) * L (w - 3) d 0))
  | w, d + 1, y + 1 =>
    max ((2 + lam) * L (w - 1) d y)
      (max ((1 + 2 * lam) * L (w - 2) d y)
        ((3 * lam) * L (w - 3) d y))

theorem L_zero (w y : ℕ) : L w 0 y = if w = 0 then 1 else 0 := by rfl

theorem L_succ_zero (w d : ℕ) :
    L w (d + 1) 0 =
      max ((2 + lam ^ 2) * L (w - 1) d 0)
        (max ((1 + lam + lam ^ 2) * L (w - 2) d 0)
          ((2 * lam + lam ^ 2) * L (w - 3) d 0)) := by rfl

theorem L_succ_succ (w d y : ℕ) :
    L w (d + 1) (y + 1) =
      max ((2 + lam) * L (w - 1) d y)
        (max ((1 + 2 * lam) * L (w - 2) d y)
          ((3 * lam) * L (w - 3) d y)) := by rfl

theorem L_nonneg (w d y : ℕ) : 0 ≤ L w d y := by
  induction d generalizing w y with
  | zero => unfold L; split_ifs <;> norm_num
  | succ d ih =>
    cases y with
    | zero =>
      unfold L
      exact le_max_of_le_left (mul_nonneg two_add_lam_sq_pos.le (ih _ _))
    | succ y =>
      unfold L
      exact le_max_of_le_left (mul_nonneg two_add_lam_pos.le (ih _ _))

/-- `L(w, d, y)` is antitone in the weight parameter `w`. -/
theorem L_antitone_w {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (d y : ℕ) : L w₂ d y ≤ L w₁ d y := by
  induction d generalizing w₁ w₂ y with
  | zero =>
    unfold L
    by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0 <;> simp [h1, h2]
    omega
  | succ d ih =>
    cases y with
    | zero =>
      unfold L
      exact max_le_max
        (mul_le_mul_of_nonneg_left (ih (by omega) 0) two_add_lam_sq_pos.le)
        (max_le_max
          (mul_le_mul_of_nonneg_left (ih (by omega) 0) one_add_lam_add_lam_sq_pos.le)
          (mul_le_mul_of_nonneg_left (ih (by omega) 0) two_lam_add_lam_sq_pos.le))
    | succ y =>
      unfold L
      exact max_le_max
        (mul_le_mul_of_nonneg_left (ih (by omega) y) two_add_lam_pos.le)
        (max_le_max
          (mul_le_mul_of_nonneg_left (ih (by omega) y) one_add_two_lam_pos.le)
          (mul_le_mul_of_nonneg_left (ih (by omega) y) three_lam_pos.le))

/-- `L(w, d, y)` is monotone in the fullness budget `y`. -/
theorem L_monotone_y (w d : ℕ) {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) : L w d y₁ ≤ L w d y₂ := by
  induction d generalizing w y₁ y₂ with
  | zero => simp [L]
  | succ d ih =>
    cases y₁ with
    | zero =>
      cases y₂ with
      | zero => exact le_rfl
      | succ y₂ =>
        unfold L
        have h1 : 2 + lam ^ 2 ≤ 2 + lam := by rw [lam_sq]; linarith [lam_gt]
        have h2 : 1 + lam + lam ^ 2 ≤ 1 + 2 * lam := by rw [lam_sq]; linarith [lam_gt]
        have h3 : 2 * lam + lam ^ 2 ≤ 3 * lam := by rw [lam_sq]; linarith [lam_gt]
        exact max_le_max
          (mul_le_mul h1 (ih _ (Nat.zero_le _)) (L_nonneg _ _ _) two_add_lam_pos.le)
          (max_le_max
            (mul_le_mul h2 (ih _ (Nat.zero_le _)) (L_nonneg _ _ _) one_add_two_lam_pos.le)
            (mul_le_mul h3 (ih _ (Nat.zero_le _)) (L_nonneg _ _ _) three_lam_pos.le))
    | succ y₁ =>
      cases y₂ with
      | zero => omega
      | succ y₂ =>
        unfold L
        have hy' : y₁ ≤ y₂ := by omega
        exact max_le_max
          (mul_le_mul_of_nonneg_left (ih _ hy') two_add_lam_pos.le)
          (max_le_max
            (mul_le_mul_of_nonneg_left (ih _ hy') one_add_two_lam_pos.le)
            (mul_le_mul_of_nonneg_left (ih _ hy') three_lam_pos.le))

/-- Whenever `w ≤ 3 * d`, `L(w, d, y) ≥ 1` (needed to absorb early invalid leaves). -/
theorem one_le_L {w d y : ℕ} (hw : w ≤ 3 * d) : 1 ≤ L w d y := by
  induction d generalizing w y with
  | zero =>
    have hw0 : w = 0 := by omega
    simp [L, hw0]
  | succ d ih =>
    have hw' : w - 3 ≤ 3 * d := by omega
    cases y with
    | zero =>
      unfold L
      refine le_max_of_le_right (le_max_of_le_right ?_)
      have hih := ih hw' (y := 0)
      nlinarith [one_lt_two_lam_add_lam_sq]
    | succ y =>
      unfold L
      refine le_max_of_le_right (le_max_of_le_right ?_)
      have hih := ih hw' (y := y)
      nlinarith [one_lt_three_lam]

/-! ### Upper bound on `L(w, d, 0)` via `G_1, G_2, G_3` (`sections/non-monotone.tex:388-505`) -/

/-- First branch `G_1(w, d) = (2 + λ^2)^d` (`non-monotone.tex:407`). -/
noncomputable def G1 (_w d : ℤ) : ℝ := (2 + lam ^ 2) ^ d
/-- Second branch `G_2(w, d) = (2 + λ^2)^(2d - w) (1 + λ + λ^2)^(w - d)`. -/
noncomputable def G2 (w d : ℤ) : ℝ := (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d)
/-- Third branch `G_3(w, d) = (1 + λ + λ^2)^(3d - w) (2λ + λ^2)^(w - 2d)`. -/
noncomputable def G3 (w d : ℤ) : ℝ :=
  (1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d)
/-- Envelope `G(w, d) = min {G_1, G_2, G_3}` (`non-monotone.tex:410`). -/
noncomputable def G (w d : ℤ) : ℝ := min (G1 w d) (min (G2 w d) (G3 w d))

theorem G1_pos (w d : ℤ) : 0 < G1 w d := zpow_pos two_add_lam_sq_pos _
theorem G2_pos (w d : ℤ) : 0 < G2 w d :=
  mul_pos (zpow_pos two_add_lam_sq_pos _) (zpow_pos one_add_lam_add_lam_sq_pos _)
theorem G3_pos (w d : ℤ) : 0 < G3 w d :=
  mul_pos (zpow_pos one_add_lam_add_lam_sq_pos _) (zpow_pos two_lam_add_lam_sq_pos _)

theorem G1_eq_pow (w d : ℤ) : G1 w d = (2 + lam ^ 2) ^ d := by rfl

theorem G2_eq_mul (w d : ℤ) :
    G2 w d = (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d) := by rfl

theorem G3_eq_mul (w d : ℤ) :
    G3 w d = (1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d) := by rfl

theorem G1_div_G2 (w d : ℤ) :
    G1 w d / G2 w d = ((2 + lam ^ 2) / (1 + lam + lam ^ 2)) ^ (w - d) := by
  unfold G1 G2
  have ha : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  rw [div_zpow]
  have e1 : (2 + lam ^ 2) ^ d / (2 + lam ^ 2) ^ (2 * d - w) = (2 + lam ^ 2) ^ (w - d) := by
    rw [← zpow_sub₀ ha]; congr 1; omega
  calc
    (2 + lam ^ 2) ^ d / ((2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d))
      = ((2 + lam ^ 2) ^ d / (2 + lam ^ 2) ^ (2 * d - w)) / (1 + lam + lam ^ 2) ^ (w - d) := by
          ring
    _ = (2 + lam ^ 2) ^ (w - d) / (1 + lam + lam ^ 2) ^ (w - d) := by rw [e1]

theorem G2_div_G3 (w d : ℤ) :
    G2 w d / G3 w d =
      ((1 + lam + lam ^ 2) ^ 2 / ((2 * lam + lam ^ 2) * (2 + lam ^ 2))) ^ (w - 2 * d) := by
  unfold G2 G3
  have ha : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have hb : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have hc : (2 * lam + lam ^ 2) ≠ 0 := two_lam_add_lam_sq_pos.ne'
  have e1 : (1 + lam + lam ^ 2) ^ (w - d) / (1 + lam + lam ^ 2) ^ (3 * d - w) =
      ((1 + lam + lam ^ 2) ^ 2) ^ (w - 2 * d) := by
    rw [← zpow_sub₀ hb, ← zpow_natCast (1 + lam + lam ^ 2) 2, ← zpow_mul]; congr 1; omega
  have e2 : (2 + lam ^ 2) ^ (2 * d - w) = ((2 + lam ^ 2) ^ (w - 2 * d))⁻¹ := by
    rw [← zpow_neg]; congr 1; omega
  have hcalc : (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d) /
      ((1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d)) =
      ((1 + lam + lam ^ 2) ^ (w - d) / (1 + lam + lam ^ 2) ^ (3 * d - w)) *
        (2 + lam ^ 2) ^ (2 * d - w) / (2 * lam + lam ^ 2) ^ (w - 2 * d) := by ring
  rw [hcalc, e1, e2, div_zpow, mul_zpow (2 * lam + lam ^ 2) (2 + lam ^ 2)]
  field_simp

/-- **Claim `claim:G-sol-1` (`sections/non-monotone.tex:429-432`)**:
`G_1(w, d) ≤ G_2(w, d) ↔ w ≤ d`, with equality at `w = d`. -/
theorem G1_le_G2_iff (w d : ℤ) : G1 w d ≤ G2 w d ↔ w ≤ d := by
  rw [← div_le_one_iff_le (G2_pos w d), G1_div_G2]
  have hbase : 1 < (2 + lam ^ 2) / (1 + lam + lam ^ 2) :=
    (one_lt_div one_add_lam_add_lam_sq_pos).mpr two_add_lam_sq_gt_one_add_lam_add_lam_sq
  rw [zpow_le_one_iff_nonpos hbase]; omega

theorem G1_eq_G2_of_eq (d : ℤ) : G1 d d = G2 d d :=
  (div_eq_one_iff_eq (G2_pos d d).ne').mp (by rw [G1_div_G2, sub_self, zpow_zero])

/-- **Claim `claim:G-sol-2` (`sections/non-monotone.tex:434-437`)**:
`G_2(w, d) ≤ G_3(w, d) ↔ w ≤ 2d`, with equality at `w = 2d`. -/
theorem G2_le_G3_iff (w d : ℤ) : G2 w d ≤ G3 w d ↔ w ≤ 2 * d := by
  rw [← div_le_one_iff_le (G3_pos w d), G2_div_G3]
  have hbase : 1 < (1 + lam + lam ^ 2) ^ 2 / ((2 * lam + lam ^ 2) * (2 + lam ^ 2)) :=
    (one_lt_div (mul_pos two_lam_add_lam_sq_pos two_add_lam_sq_pos)).mpr ratio_G_23
  rw [zpow_le_one_iff_nonpos hbase]; omega

theorem G2_eq_G3_of_eq (d : ℤ) : G2 (2 * d) d = G3 (2 * d) d :=
  (div_eq_one_iff_eq (G3_pos (2 * d) d).ne').mp (by rw [G2_div_G3, sub_self, zpow_zero])

/-- **Proposition `prop:G` (`sections/non-monotone.tex:415-418`)**:
On `P_1 = {w ≤ d}`, `G(w, d) = G_1(w, d)`. -/
theorem G_eq_G1 {w d : ℤ} (hd : 0 ≤ d) (hw : w ≤ d) : G w d = G1 w d := by
  unfold G
  rw [min_eq_left ((G2_le_G3_iff w d).mpr (by omega)),
    min_eq_left ((G1_le_G2_iff w d).mpr hw)]

/-- On `P_2 = {d ≤ w ≤ 2d}`, `G(w, d) = G_2(w, d)`. -/
theorem G_eq_G2 {w d : ℤ} (h1 : d ≤ w) (h2 : w ≤ 2 * d) : G w d = G2 w d := by
  unfold G
  have hle21 : G2 w d ≤ G1 w d := by
    by_cases heq : w = d
    · rw [heq, G1_eq_G2_of_eq]
    · exact le_of_not_ge fun h ↦ heq (le_antisymm ((G1_le_G2_iff w d).mp h) h1)
  rw [min_eq_left ((G2_le_G3_iff w d).mpr h2), min_eq_right hle21]

/-- On `P_3 = {2d ≤ w}`, `G(w, d) = G_3(w, d)`. -/
theorem G_eq_G3 {w d : ℤ} (hd : 0 ≤ d) (h2 : 2 * d ≤ w) : G w d = G3 w d := by
  unfold G
  have hle32 : G3 w d ≤ G2 w d := by
    by_cases heq : w = 2 * d
    · rw [heq, G2_eq_G3_of_eq]
    · exact le_of_not_ge fun h ↦ heq (le_antisymm ((G2_le_G3_iff w d).mp h) h2)
  have hle21 : G2 w d ≤ G1 w d := by
    by_cases heq : w = d
    · rw [heq, G1_eq_G2_of_eq]
    · exact le_of_not_ge fun h ↦ heq (le_antisymm ((G1_le_G2_iff w d).mp h) (by omega))
  rw [min_eq_right hle32, min_eq_right (hle32.trans hle21)]

private lemma G_antitone_w {w₁ w₂ d : ℤ} (h : w₁ ≤ w₂) : G w₂ d ≤ G w₁ d := by
  have h1 : G1 w₂ d ≤ G1 w₁ d := le_rfl
  have h2 : G2 w₂ d ≤ G2 w₁ d := by
    rw [← div_le_one_iff_le (G2_pos w₁ d)]
    unfold G2
    have ha : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
    have hb : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
    have heq : (2 + lam ^ 2) ^ (2 * d - w₂) * (1 + lam + lam ^ 2) ^ (w₂ - d) /
        ((2 + lam ^ 2) ^ (2 * d - w₁) * (1 + lam + lam ^ 2) ^ (w₁ - d)) =
        ((2 + lam ^ 2) / (1 + lam + lam ^ 2)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (2 + lam ^ 2) ^ (2 * d - w₂) / (2 + lam ^ 2) ^ (2 * d - w₁) =
          (2 + lam ^ 2) ^ (w₁ - w₂) := by rw [← zpow_sub₀ ha]; congr 1; omega
      have e2 : (1 + lam + lam ^ 2) ^ (w₂ - d) / (1 + lam + lam ^ 2) ^ (w₁ - d) =
          ((1 + lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by
        rw [← zpow_sub₀ hb, ← zpow_neg]; congr 1; omega
      calc
        _ = ((2 + lam ^ 2) ^ (2 * d - w₂) / (2 + lam ^ 2) ^ (2 * d - w₁)) *
              ((1 + lam + lam ^ 2) ^ (w₂ - d) / (1 + lam + lam ^ 2) ^ (w₁ - d)) := by ring
        _ = (2 + lam ^ 2) ^ (w₁ - w₂) * ((1 + lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by rw [e1, e2]
        _ = (2 + lam ^ 2) ^ (w₁ - w₂) / (1 + lam + lam ^ 2) ^ (w₁ - w₂) := by ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div one_add_lam_add_lam_sq_pos).mpr
        two_add_lam_sq_gt_one_add_lam_add_lam_sq.le) (by omega)
  have h3 : G3 w₂ d ≤ G3 w₁ d := by
    rw [← div_le_one_iff_le (G3_pos w₁ d)]
    unfold G3
    have hb : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
    have hc : (2 * lam + lam ^ 2) ≠ 0 := two_lam_add_lam_sq_pos.ne'
    have heq : (1 + lam + lam ^ 2) ^ (3 * d - w₂) * (2 * lam + lam ^ 2) ^ (w₂ - 2 * d) /
        ((1 + lam + lam ^ 2) ^ (3 * d - w₁) * (2 * lam + lam ^ 2) ^ (w₁ - 2 * d)) =
        ((1 + lam + lam ^ 2) / (2 * lam + lam ^ 2)) ^ (w₁ - w₂) := by
      rw [div_zpow]
      have e1 : (1 + lam + lam ^ 2) ^ (3 * d - w₂) / (1 + lam + lam ^ 2) ^ (3 * d - w₁) =
          (1 + lam + lam ^ 2) ^ (w₁ - w₂) := by rw [← zpow_sub₀ hb]; congr 1; omega
      have e2 : (2 * lam + lam ^ 2) ^ (w₂ - 2 * d) / (2 * lam + lam ^ 2) ^ (w₁ - 2 * d) =
          ((2 * lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by
        rw [← zpow_sub₀ hc, ← zpow_neg]; congr 1; omega
      calc
        _ = ((1 + lam + lam ^ 2) ^ (3 * d - w₂) / (1 + lam + lam ^ 2) ^ (3 * d - w₁)) *
              ((2 * lam + lam ^ 2) ^ (w₂ - 2 * d) / (2 * lam + lam ^ 2) ^ (w₁ - 2 * d)) := by ring
        _ = (1 + lam + lam ^ 2) ^ (w₁ - w₂) * ((2 * lam + lam ^ 2) ^ (w₁ - w₂))⁻¹ := by rw [e1, e2]
        _ = (1 + lam + lam ^ 2) ^ (w₁ - w₂) / (2 * lam + lam ^ 2) ^ (w₁ - w₂) := by ring
    rw [heq]
    exact zpow_le_one_of_nonpos₀
      ((one_le_div two_lam_add_lam_sq_pos).mpr
        one_add_lam_add_lam_sq_gt_two_lam_add_lam_sq.le) (by omega)
  unfold G
  exact min_le_min h1 (min_le_min h2 h3)

private noncomputable def stepCoeffG : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 + lam ^ 2
  | ⟨1, _⟩ => 1 + lam + lam ^ 2
  | ⟨2, _⟩ => 2 * lam + lam ^ 2

private lemma G_step_le (w d : ℤ) (j : Fin 3) :
    stepCoeffG j * G (w - (j.val + 1 : ℕ)) d ≤ G w (d + 1) := by
  have ha : (2 + lam ^ 2) ≠ 0 := two_add_lam_sq_pos.ne'
  have hb : (1 + lam + lam ^ 2) ≠ 0 := one_add_lam_add_lam_sq_pos.ne'
  have hc : (2 * lam + lam ^ 2) ≠ 0 := two_lam_add_lam_sq_pos.ne'
  have hG1 : stepCoeffG j * G1 (w - (j.val + 1 : ℕ)) d ≤ G1 w (d + 1) := by
    rcases j with ⟨j, hj⟩
    unfold G1
    rw [zpow_add_one₀ ha]
    match j, hj with
    | 0, _ => simp only [stepCoeffG]; linarith
    | 1, _ =>
      simp only [stepCoeffG]
      exact (mul_le_mul_of_nonneg_left two_add_lam_sq_gt_one_add_lam_add_lam_sq.le
        (zpow_pos two_add_lam_sq_pos _).le).trans_eq (mul_comm _ _) |> fun h ↦ by linarith
    | 2, _ =>
      simp only [stepCoeffG]
      have hlt := one_add_lam_add_lam_sq_gt_two_lam_add_lam_sq.trans
        two_add_lam_sq_gt_one_add_lam_add_lam_sq
      have h := mul_le_mul_of_nonneg_left hlt.le (zpow_pos two_add_lam_sq_pos d).le
      linarith
  have hG2 : stepCoeffG j * G2 (w - (j.val + 1 : ℕ)) d ≤ G2 w (d + 1) := by
    rcases j with ⟨j, hj⟩
    unfold G2
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffG]
      have e1 : 2 * d - (w - ((0 + 1 : ℕ) : ℤ)) = (2 * (d + 1) - w) - 1 := by simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - d = w - (d + 1) := by simp; omega
      rw [e1, e2, zpow_sub_one₀ ha]
      exact le_of_eq (by field_simp [ha])
    | 1, _ =>
      simp only [stepCoeffG]
      have e1 : 2 * d - (w - ((1 + 1 : ℕ) : ℤ)) = 2 * (d + 1) - w := by simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - d = (w - (d + 1)) - 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ hb]
      exact le_of_eq (by field_simp [hb])
    | 2, _ =>
      simp only [stepCoeffG]
      have e1 : 2 * d - (w - ((2 + 1 : ℕ) : ℤ)) = (2 * (d + 1) - w) + 1 := by simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - d = (w - (d + 1)) - 2 := by simp; omega
      rw [e1, e2, zpow_add_one₀ ha, zpow_sub₀ hb, zpow_ofNat]
      have hmul : (2 * lam + lam ^ 2) *
          ((2 + lam ^ 2) ^ (2 * (d + 1) - w) * (2 + lam ^ 2) *
            ((1 + lam + lam ^ 2) ^ (w - (d + 1)) / (1 + lam + lam ^ 2) ^ 2)) =
          G2 w (d + 1) * (((2 * lam + lam ^ 2) * (2 + lam ^ 2)) / (1 + lam + lam ^ 2) ^ 2) := by
        unfold G2; ring
      rw [hmul]
      exact mul_le_of_le_one_right (G2_pos _ _).le
        ((div_le_one (sq_pos_of_pos one_add_lam_add_lam_sq_pos)).mpr ratio_G_23.le)
  have hG3 : stepCoeffG j * G3 (w - (j.val + 1 : ℕ)) d ≤ G3 w (d + 1) := by
    rcases j with ⟨j, hj⟩
    unfold G3
    match j, hj with
    | 0, _ =>
      simp only [stepCoeffG]
      have e1 : 3 * d - (w - ((0 + 1 : ℕ) : ℤ)) = (3 * (d + 1) - w) - 2 := by simp; omega
      have e2 : w - ((0 + 1 : ℕ) : ℤ) - 2 * d = (w - 2 * (d + 1)) + 1 := by simp; omega
      rw [e1, e2, zpow_sub₀ hb, zpow_ofNat, zpow_add_one₀ hc]
      have hmul : (2 + lam ^ 2) *
          ((1 + lam + lam ^ 2) ^ (3 * (d + 1) - w) / (1 + lam + lam ^ 2) ^ 2 *
            ((2 * lam + lam ^ 2) ^ (w - 2 * (d + 1)) * (2 * lam + lam ^ 2))) =
          G3 w (d + 1) * (((2 * lam + lam ^ 2) * (2 + lam ^ 2)) / (1 + lam + lam ^ 2) ^ 2) := by
        unfold G3; ring
      rw [hmul]
      exact mul_le_of_le_one_right (G3_pos _ _).le
        ((div_le_one (sq_pos_of_pos one_add_lam_add_lam_sq_pos)).mpr ratio_G_23.le)
    | 1, _ =>
      simp only [stepCoeffG]
      have e1 : 3 * d - (w - ((1 + 1 : ℕ) : ℤ)) = (3 * (d + 1) - w) - 1 := by simp; omega
      have e2 : w - ((1 + 1 : ℕ) : ℤ) - 2 * d = w - 2 * (d + 1) := by simp; omega
      rw [e1, e2, zpow_sub_one₀ hb]
      exact le_of_eq (by field_simp [hb])
    | 2, _ =>
      simp only [stepCoeffG]
      have e1 : 3 * d - (w - ((2 + 1 : ℕ) : ℤ)) = 3 * (d + 1) - w := by simp; omega
      have e2 : w - ((2 + 1 : ℕ) : ℤ) - 2 * d = (w - 2 * (d + 1)) - 1 := by simp; omega
      rw [e1, e2, zpow_sub_one₀ hc]
      exact le_of_eq (by
        have hmul : (2 * lam + lam ^ 2) * ((1 + lam + lam ^ 2) ^ (3 * (d + 1) - w) *
            ((2 * lam + lam ^ 2) ^ (w - 2 * (d + 1)) * (2 * lam + lam ^ 2)⁻¹)) =
            ((1 + lam + lam ^ 2) ^ (3 * (d + 1) - w) *
              (2 * lam + lam ^ 2) ^ (w - 2 * (d + 1))) *
              ((2 * lam + lam ^ 2) * (2 * lam + lam ^ 2)⁻¹) := by ring
        rw [hmul, mul_inv_cancel₀ hc, mul_one])
  have hc0 : 0 ≤ stepCoeffG j := by
    rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact two_add_lam_sq_pos.le
    | 1, _ => exact one_add_lam_add_lam_sq_pos.le
    | 2, _ => exact two_lam_add_lam_sq_pos.le
  unfold G
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc0).trans hG1)
    (le_min
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc0).trans hG2)
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc0).trans hG3))

/-- **Proposition `prop:L-sol-open-0` (`sections/non-monotone.tex:420-503`)**:
For all `w, d : ℕ`, `L(w, d, 0) ≤ G(w, d)`. -/
theorem L_zero_le_G (w d : ℕ) : L w d 0 ≤ G (w : ℤ) (d : ℤ) := by
  induction d generalizing w with
  | zero =>
    unfold L G G1 G2 G3
    by_cases hw : w = 0
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      exact le_min (zpow_pos two_add_lam_sq_pos _).le
        (le_min (mul_pos (zpow_pos two_add_lam_sq_pos _)
          (zpow_pos one_add_lam_add_lam_sq_pos _)).le
          (mul_pos (zpow_pos one_add_lam_add_lam_sq_pos _)
            (zpow_pos two_lam_add_lam_sq_pos _)).le)
  | succ d ih =>
    unfold L
    have hstep (j : Fin 3) (hc0 : 0 ≤ stepCoeffG j) :
        stepCoeffG j * L (w - (j.val + 1)) d 0 ≤ G (w : ℤ) ((d : ℤ) + 1) := by
      have h1 := ih (w - (j.val + 1))
      have h2 : G ((w - (j.val + 1) : ℕ) : ℤ) (d : ℤ) ≤ G ((w : ℤ) - (j.val + 1 : ℕ)) (d : ℤ) :=
        G_antitone_w (by omega)
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) hc0).trans (G_step_le (w : ℤ) (d : ℤ) j)
    rw [Nat.cast_succ]
    exact max_le (hstep ⟨0, by omega⟩ two_add_lam_sq_pos.le)
      (max_le (hstep ⟨1, by omega⟩ one_add_lam_add_lam_sq_pos.le)
        (hstep ⟨2, by omega⟩ two_lam_add_lam_sq_pos.le))

/-- **Lemma `lem:Lwdo-0` (`sections/non-monotone.tex:388-399`)**: piecewise closed-form upper
bound on `L(w, d, 0)`. -/
theorem L_zero_le_piecewise {w d : ℕ} (hw : w ≤ 3 * d) :
    L w d 0 ≤
      if w ≤ d then (2 + lam ^ 2) ^ d
      else if w ≤ 2 * d then (2 + lam ^ 2) ^ (2 * d - w) * (1 + lam + lam ^ 2) ^ (w - d)
      else (1 + lam + lam ^ 2) ^ (3 * d - w) * (2 * lam + lam ^ 2) ^ (w - 2 * d) := by
  refine (L_zero_le_G w d).trans_eq ?_
  by_cases h1 : w ≤ d
  · simp only [h1, ↓reduceIte]
    rw [G_eq_G1 (Nat.cast_nonneg d) (by exact_mod_cast h1), G1, zpow_natCast]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w ≤ 2 * d
    · simp only [h2, ↓reduceIte]
      rw [G_eq_G2 (by omega) (by exact_mod_cast h2), G2]
      have s1 : 2 * (d : ℤ) - (w : ℤ) = ((2 * d - w : ℕ) : ℤ) := by omega
      have s2 : (w : ℤ) - (d : ℤ) = ((w - d : ℕ) : ℤ) := by omega
      rw [s1, s2, zpow_natCast, zpow_natCast]
    · simp only [h2, ↓reduceIte]
      rw [G_eq_G3 (Nat.cast_nonneg d) (by omega), G3]
      have s1 : 3 * (d : ℤ) - (w : ℤ) = ((3 * d - w : ℕ) : ℤ) := by omega
      have s2 : (w : ℤ) - 2 * (d : ℤ) = ((w - 2 * d : ℕ) : ℤ) := by omega
      rw [s1, s2, zpow_natCast, zpow_natCast]


end Papers.arxiv_2403_09134
