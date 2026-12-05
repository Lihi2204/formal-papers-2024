module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v1),
   https://arxiv.org/abs/2404.05733v1, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Trigonometric-Polynomial Positivity Proofs (`arXiv:2404.05733v1`, Appendices A1–A7)

This module defines the seven mixed trigonometric-polynomial (MTP) numerator functions
`fA1` through `fA7` from Appendices A1–A7 of Banjac–Malešević–Mićović–Mihailović–Savatović
(`arXiv:2404.05733v1`), along with `_def` and `@[simp]` `_apply` API lemmas and complete proofs
that each function is strictly positive on its target subinterval of `(0, π / 2]`.

Every proof follows the four-stage MTP scheme using canonical alternating Maclaurin bounds
(`Real.sinMaclaurin_le_sin`, `Real.sin_le_sinMaclaurin`, `Real.cosMaclaurin_le_cos`,
`Real.cos_le_cosMaclaurin`) and elementary algebraic positivity certificates (interval bounds and
Bernstein expansions). All results depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2404_05733

public section

open Real

/-! ### Shared Maclaurin-polynomial expansions and radius bounds -/

private lemma sq_lt_five_halves {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) : x ^ 2 < 5 / 2 := by
  have hxlt : x < 1.5708 := lt_of_le_of_lt hxpi (by linarith [Real.pi_lt_d4])
  nlinarith

private lemma sq_le_ninety_of_Ioc {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) : x ^ 2 ≤ 90 := by
  linarith [sq_lt_five_halves hx0 hxpi]

private lemma two_mul_sq_le_ninety {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) :
    (2 * x) ^ 2 ≤ 90 := by
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]

private lemma three_mul_sq_le_ninety {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) :
    (3 * x) ^ 2 ≤ 90 := by
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  linarith [show (3 * x) ^ 2 = 9 * x ^ 2 by ring]

private lemma sinMaclaurin_le_sin_of_sq_le {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 90) : sinMaclaurinPoly k t ≤ sin t := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hrad : t ^ 2 ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by nlinarith
  exact sinMaclaurin_le_sin hk ht0 hrad

private lemma sin_le_sinMaclaurin_of_sq_le {k : ℕ} (hk : Odd k) (hk4 : 4 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 90) : sin t ≤ sinMaclaurinPoly k t := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hrad : t ^ 2 ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by nlinarith
  exact sin_le_sinMaclaurin hk ht0 hrad

private lemma cosMaclaurin_le_cos_of_sq_le {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {t : ℝ}
    (ht : t ^ 2 ≤ 90) : cosMaclaurinPoly k t ≤ cos t := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hrad : t ^ 2 ≤ (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by nlinarith
  exact cosMaclaurin_le_cos hk hrad

private lemma cos_le_cosMaclaurin_of_sq_le {k : ℕ} (hk : Odd k) (hk4 : 4 ≤ k) {t : ℝ}
    (ht : t ^ 2 ≤ 90) : cos t ≤ cosMaclaurinPoly k t := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hrad : t ^ 2 ≤ (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by nlinarith
  exact cos_le_cosMaclaurin hk hrad

private lemma mul_sinMaclaurin_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : k % 2 = 0)
    (hk4 : 4 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 90) :
    c * sinMaclaurinPoly k t ≤ c * sin t :=
  mul_le_mul_of_nonneg_left (sinMaclaurin_le_sin_of_sq_le (Nat.even_iff.mpr hk) hk4 ht0 ht) hc

private lemma neg_mul_sinMaclaurin_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : k % 2 = 1)
    (hk4 : 4 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 90) :
    -c * sinMaclaurinPoly k t ≤ -c * sin t := by
  have h := mul_le_mul_of_nonneg_left
    (sin_le_sinMaclaurin_of_sq_le (Nat.odd_iff.mpr hk) hk4 ht0 ht) hc
  linarith

private lemma mul_cosMaclaurin_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : k % 2 = 0)
    (hk4 : 4 ≤ k) {t : ℝ} (ht : t ^ 2 ≤ 90) : c * cosMaclaurinPoly k t ≤ c * cos t :=
  mul_le_mul_of_nonneg_left (cosMaclaurin_le_cos_of_sq_le (Nat.even_iff.mpr hk) hk4 ht) hc

private lemma neg_mul_cosMaclaurin_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : k % 2 = 1)
    (hk4 : 4 ≤ k) {t : ℝ} (ht : t ^ 2 ≤ 90) : -c * cosMaclaurinPoly k t ≤ -c * cos t := by
  have h := mul_le_mul_of_nonneg_left
    (cos_le_cosMaclaurin_of_sq_le (Nat.odd_iff.mpr hk) hk4 ht) hc
  linarith

private lemma sinMaclaurinPoly_five (t : ℝ) :
    sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_four]
  have hfac : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_six (t : ℝ) :
    sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_five]
  have hfac : ((2 * 5 + 1).factorial : ℝ) = 39916800 := by
    rw [show 2 * 5 + 1 = 11 by rfl,
      show Nat.factorial 11 = 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_seven (t : ℝ) :
    sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_six]
  have hfac : ((2 * 6 + 1).factorial : ℝ) = 6227020800 := by
    rw [show 2 * 6 + 1 = 13 by rfl,
      show Nat.factorial 13 = 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_eight (t : ℝ) :
    sinMaclaurinPoly 8 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 := by
  conv_lhs => rw [show (8 : ℕ) = 7 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_seven]
  have hfac : ((2 * 7 + 1).factorial : ℝ) = 1307674368000 := by
    rw [show 2 * 7 + 1 = 15 by rfl,
      show Nat.factorial 15 = 15 * 14 * 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_nine (t : ℝ) :
    sinMaclaurinPoly 9 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 +
        t ^ 17 / 355687428096000 := by
  conv_lhs => rw [show (9 : ℕ) = 8 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_eight]
  have hfac : ((2 * 8 + 1).factorial : ℝ) = 355687428096000 := by
    rw [show 2 * 8 + 1 = 17 by rfl,
      show Nat.factorial 17 =
        17 * 16 * 15 * 14 * 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_five (t : ℝ) :
    cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_four]
  have hfac : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_six (t : ℝ) :
    cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_five]
  have hfac : ((2 * 5).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_seven (t : ℝ) :
    cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_six]
  have hfac : ((2 * 6).factorial : ℝ) = 479001600 := by
    rw [show 2 * 6 = 12 by rfl,
      show Nat.factorial 12 = 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_eight (t : ℝ) :
    cosMaclaurinPoly 8 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 := by
  conv_lhs => rw [show (8 : ℕ) = 7 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_seven]
  have hfac : ((2 * 7).factorial : ℝ) = 87178291200 := by
    rw [show 2 * 7 = 14 by rfl,
      show Nat.factorial 14 = 14 * 13 * 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_nine (t : ℝ) :
    cosMaclaurinPoly 9 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 +
        t ^ 16 / 20922789888000 := by
  conv_lhs => rw [show (9 : ℕ) = 8 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_eight]
  have hfac : ((2 * 8).factorial : ℝ) = 20922789888000 := by
    rw [show 2 * 8 = 16 by rfl,
      show Nat.factorial 16 = 16 * 15 * 14 * 13 * 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_ten (t : ℝ) :
    cosMaclaurinPoly 10 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 +
        t ^ 16 / 20922789888000 - t ^ 18 / 6402373705728000 := by
  conv_lhs => rw [show (10 : ℕ) = 9 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_nine]
  have hfac : ((2 * 9).factorial : ℝ) = 6402373705728000 := by
    rw [show 2 * 9 = 18 by rfl,
      show Nat.factorial 18 =
        18 * 17 * 16 * 15 * 14 * 13 * 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

/-! ### Appendix A1 -/

/-- Mixed trigonometric-polynomial numerator `fA1` on `(0, π / 2)`. -/
noncomputable def fA1 (x : ℝ) : ℝ :=
  2 * x ^ 7 - 45 * x * cos x ^ 3 + 135 * cos x ^ 2 * sin x +
    (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x - 135 * sin x

/-- Unapplied definitional identity for `fA1`. -/
theorem fA1_def :
    fA1 = fun x ↦
      2 * x ^ 7 - 45 * x * cos x ^ 3 + 135 * cos x ^ 2 * sin x +
        (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x - 135 * sin x := by
  rfl

/-- Evaluation formula for `fA1`. -/
@[simp]
theorem fA1_apply (x : ℝ) :
    fA1 x =
      2 * x ^ 7 - 45 * x * cos x ^ 3 + 135 * cos x ^ 2 * sin x +
        (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x - 135 * sin x := by
  rfl

private lemma fA1_split (x : ℝ) :
    fA1 x =
      (135 / 4 * sin (3 * x) + (90 * x ^ 3 + 45 / 4 * x) * cos x +
          15 * x ^ 4 * sin x + 2 * x ^ 7) +
        (-(405 / 4) * sin x - (45 / 4 * x) * cos (3 * x)) := by
  rw [fA1_apply, sin_three_mul, cos_three_mul]
  have hsc : sin x ^ 2 = 1 - cos x ^ 2 := sin_sq x
  calc
    2 * x ^ 7 - 45 * x * cos x ^ 3 + 135 * cos x ^ 2 * sin x +
        (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x - 135 * sin x
      = 2 * x ^ 7 - 45 * x * cos x ^ 3 - 135 * sin x * (1 - cos x ^ 2) +
          (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x := by ring
    _ = 2 * x ^ 7 - 45 * x * cos x ^ 3 - 135 * sin x * sin x ^ 2 +
          (90 * x ^ 3 + 45 * x) * cos x + 15 * x ^ 4 * sin x := by rw [hsc]
    _ = _ := by ring

private lemma pA1_eq (x : ℝ) :
    (135 / 4 * sinMaclaurinPoly 6 (3 * x) + (90 * x ^ 3 + 45 / 4 * x) * cosMaclaurinPoly 6 x +
        15 * x ^ 4 * sinMaclaurinPoly 4 x + 2 * x ^ 7) +
      (-(405 / 4) * sinMaclaurinPoly 5 x - (45 / 4 * x) * cosMaclaurinPoly 7 (3 * x)) =
      x ^ 11 * (115447 / 3548160 - 25357 / 2027520 * x ^ 2) := by
  simp only [sinMaclaurinPoly_six, cosMaclaurinPoly_six, sinMaclaurinPoly_four,
    sinMaclaurinPoly_five, cosMaclaurinPoly_seven]
  ring

/-- Positivity of `fA1` on `(0, π / 2)`. -/
theorem fA1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < fA1 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.le
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have h3sq : (3 * x) ^ 2 ≤ 90 := three_mul_sq_le_ninety hx0 hxpi
  have hb1 := mul_sinMaclaurin_le (by norm_num : (0 : ℝ) ≤ 135 / 4) 6 rfl (by omega)
    (by linarith) h3sq
  have hb2 := mul_cosMaclaurin_le (by positivity : 0 ≤ 90 * x ^ 3 + 45 / 4 * x) 6 rfl
    (by omega) h1sq
  have hb3 := mul_sinMaclaurin_le (by positivity : 0 ≤ 15 * x ^ 4) 4 rfl (by omega)
    hx0 h1sq
  have hb4 := neg_mul_sinMaclaurin_le (by norm_num : (0 : ℝ) ≤ 405 / 4) 5 rfl (by omega)
    hx0 h1sq
  have hb5 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 45 / 4 * x) 7 rfl (by omega) h3sq
  have hle : x ^ 11 * (115447 / 3548160 - 25357 / 2027520 * x ^ 2) ≤ fA1 x := by
    rw [← pA1_eq x, fA1_split x]
    linarith
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  have hfac : 0 < 115447 / 3548160 - 25357 / 2027520 * x ^ 2 := by linarith
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 11) hfac) hle

/-! ### Appendix A2 -/

/-- Mixed trigonometric-polynomial numerator `fA2` on `(0, 1]`. -/
noncomputable def fA2 (x : ℝ) : ℝ :=
  (2187 * x ^ 7 - 61236 * x ^ 5 + 340200 * x ^ 3 - 423360 * x) * cos x ^ 3 +
    (-15309 * x ^ 6 + 170100 * x ^ 4 - 476280 * x ^ 2 + 181440) * sin x * cos x ^ 2 +
    (-1641 * x ^ 7 + 46116 * x ^ 5 - 264600 * x ^ 3 + 423360 * x) * cos x +
    (-x ^ 10 + 3843 * x ^ 6 - 44100 * x ^ 4 + 158760 * x ^ 2 - 181440) * sin x

/-- Unapplied definitional identity for `fA2`. -/
theorem fA2_def :
    fA2 = fun x ↦
      (2187 * x ^ 7 - 61236 * x ^ 5 + 340200 * x ^ 3 - 423360 * x) * cos x ^ 3 +
        (-15309 * x ^ 6 + 170100 * x ^ 4 - 476280 * x ^ 2 + 181440) * sin x * cos x ^ 2 +
        (-1641 * x ^ 7 + 46116 * x ^ 5 - 264600 * x ^ 3 + 423360 * x) * cos x +
        (-x ^ 10 + 3843 * x ^ 6 - 44100 * x ^ 4 + 158760 * x ^ 2 - 181440) * sin x := by
  rfl

/-- Evaluation formula for `fA2`. -/
@[simp]
theorem fA2_apply (x : ℝ) :
    fA2 x =
      (2187 * x ^ 7 - 61236 * x ^ 5 + 340200 * x ^ 3 - 423360 * x) * cos x ^ 3 +
        (-15309 * x ^ 6 + 170100 * x ^ 4 - 476280 * x ^ 2 + 181440) * sin x * cos x ^ 2 +
        (-1641 * x ^ 7 + 46116 * x ^ 5 - 264600 * x ^ 3 + 423360 * x) * cos x +
        (-x ^ 10 + 3843 * x ^ 6 - 44100 * x ^ 4 + 158760 * x ^ 2 - 181440) * sin x := by
  rfl

private lemma fA2_split (x : ℝ) :
    fA2 x =
      ((42525 * x ^ 4 + 45360) * sin (3 * x) + (189 * x ^ 5 + 105840 * x) * cos x +
          (63 / 4 * x ^ 6 + 39690 * x ^ 2) * sin x +
          (2187 / 4 * x ^ 7 + 85050 * x ^ 3) * cos (3 * x)) +
        (-(x ^ 10 + 1575 * x ^ 4 + 136080) * sin x +
          -(15309 * x ^ 5 + 105840 * x) * cos (3 * x) +
          -(15309 / 4 * x ^ 6 + 119070 * x ^ 2) * sin (3 * x) +
          -(3 / 4 * x ^ 7 + 9450 * x ^ 3) * cos x) := by
  rw [fA2_apply, sin_three_mul, cos_three_mul]
  have hsc : sin x ^ 2 = 1 - cos x ^ 2 := sin_sq x
  have hc3 :
      (-15309 * x ^ 6 + 170100 * x ^ 4 - 476280 * x ^ 2 + 181440) * sin x * cos x ^ 2 =
        (-15309 * x ^ 6 + 170100 * x ^ 4 - 476280 * x ^ 2 + 181440) * sin x *
          (1 - sin x ^ 2) := by
    rw [hsc]; ring
  rw [hc3]
  ring

private lemma pA2_eq (x : ℝ) :
    ((42525 * x ^ 4 + 45360) * sinMaclaurinPoly 8 (3 * x) +
          (189 * x ^ 5 + 105840 * x) * cosMaclaurinPoly 8 x +
          (63 / 4 * x ^ 6 + 39690 * x ^ 2) * sinMaclaurinPoly 8 x +
          (2187 / 4 * x ^ 7 + 85050 * x ^ 3) * cosMaclaurinPoly 8 (3 * x)) +
        (-(x ^ 10 + 1575 * x ^ 4 + 136080) * sinMaclaurinPoly 7 x +
          -(15309 * x ^ 5 + 105840 * x) * cosMaclaurinPoly 7 (3 * x) +
          -(15309 / 4 * x ^ 6 + 119070 * x ^ 2) * sinMaclaurinPoly 7 (3 * x) +
          -(3 / 4 * x ^ 7 + 9450 * x ^ 3) * cosMaclaurinPoly 7 x) =
      x ^ 11 * (-1 / 6227020800 * x ^ 12 - 12417313 / 413952000 * x ^ 10 -
        581132641 / 691891200 * x ^ 8 - 4449211 / 1663200 * x ^ 6 +
        21361 / 4160 * x ^ 4 - 424 / 11 * x ^ 2 + 656 / 15) := by
  simp only [sinMaclaurinPoly_eight, cosMaclaurinPoly_eight, sinMaclaurinPoly_seven,
    cosMaclaurinPoly_seven]
  ring

/-- Positivity of `fA2` on `(0, 1]`. -/
theorem fA2_pos {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < fA2 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.trans (by linarith [Real.pi_gt_three])
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have h3sq : (3 * x) ^ 2 ≤ 90 := three_mul_sq_le_ninety hx0 hxpi
  have hb1 := mul_sinMaclaurin_le (by positivity : 0 ≤ 42525 * x ^ 4 + 45360) 8 rfl (by omega)
    (by linarith) h3sq
  have hb2 := mul_cosMaclaurin_le (by positivity : 0 ≤ 189 * x ^ 5 + 105840 * x) 8 rfl
    (by omega) h1sq
  have hb3 := mul_sinMaclaurin_le (by positivity : 0 ≤ 63 / 4 * x ^ 6 + 39690 * x ^ 2) 8 rfl
    (by omega) hx0 h1sq
  have hb4 := mul_cosMaclaurin_le (by positivity : 0 ≤ 2187 / 4 * x ^ 7 + 85050 * x ^ 3) 8 rfl
    (by omega) h3sq
  have hb5 := neg_mul_sinMaclaurin_le (by positivity : 0 ≤ x ^ 10 + 1575 * x ^ 4 + 136080) 7
    rfl (by omega) hx0 h1sq
  have hb6 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 15309 * x ^ 5 + 105840 * x) 7 rfl
    (by omega) h3sq
  have hb7 := neg_mul_sinMaclaurin_le
    (by positivity : 0 ≤ 15309 / 4 * x ^ 6 + 119070 * x ^ 2) 7 rfl (by omega)
    (by linarith) h3sq
  have hb8 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 3 / 4 * x ^ 7 + 9450 * x ^ 3) 7 rfl
    (by omega) h1sq
  have hle :
      x ^ 11 * (-1 / 6227020800 * x ^ 12 - 12417313 / 413952000 * x ^ 10 -
          581132641 / 691891200 * x ^ 8 - 4449211 / 1663200 * x ^ 6 +
          21361 / 4160 * x ^ 4 - 424 / 11 * x ^ 2 + 656 / 15) ≤ fA2 x := by
    rw [← pA2_eq x, fA2_split x]
    linarith
  have hx12 : x ^ 12 ≤ 1 := pow_le_one₀ hx0 hx.2
  have hx10 : x ^ 10 ≤ 1 := pow_le_one₀ hx0 hx.2
  have hx8 : x ^ 8 ≤ 1 := pow_le_one₀ hx0 hx.2
  have hx6 : x ^ 6 ≤ 1 := pow_le_one₀ hx0 hx.2
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx.2
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hfac :
      0 < -1 / 6227020800 * x ^ 12 - 12417313 / 413952000 * x ^ 10 -
        581132641 / 691891200 * x ^ 8 - 4449211 / 1663200 * x ^ 6 +
        21361 / 4160 * x ^ 4 - 424 / 11 * x ^ 2 + 656 / 15 := by
    linarith
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 11) hfac) hle

/-! ### Appendix A3 -/

/-- Mixed trigonometric-polynomial numerator `fA3` on `[1, π / 2]`. -/
noncomputable def fA3 (x : ℝ) : ℝ :=
  (52488 * x ^ 7 - 816480 * x ^ 5 + 3810240 * x ^ 3 - 4354560 * x) * cos x ^ 3 +
    (6561 * x ^ 8 - 244944 * x ^ 6 + 2041200 * x ^ 4 - 5080320 * x ^ 2 + 1814400) *
      sin x * cos x ^ 2 +
    (x ^ 11 - 39384 * x ^ 7 + 614880 * x ^ 5 - 2963520 * x ^ 3 + 4354560 * x) * cos x +
    (-1641 * x ^ 8 + 61488 * x ^ 6 - 529200 * x ^ 4 + 1693440 * x ^ 2 - 1814400) * sin x

/-- Unapplied definitional identity for `fA3`. -/
theorem fA3_def :
    fA3 = fun x ↦
      (52488 * x ^ 7 - 816480 * x ^ 5 + 3810240 * x ^ 3 - 4354560 * x) * cos x ^ 3 +
        (6561 * x ^ 8 - 244944 * x ^ 6 + 2041200 * x ^ 4 - 5080320 * x ^ 2 + 1814400) *
          sin x * cos x ^ 2 +
        (x ^ 11 - 39384 * x ^ 7 + 614880 * x ^ 5 - 2963520 * x ^ 3 + 4354560 * x) * cos x +
        (-1641 * x ^ 8 + 61488 * x ^ 6 - 529200 * x ^ 4 + 1693440 * x ^ 2 - 1814400) * sin x := by
  rfl

/-- Evaluation formula for `fA3`. -/
@[simp]
theorem fA3_apply (x : ℝ) :
    fA3 x =
      (52488 * x ^ 7 - 816480 * x ^ 5 + 3810240 * x ^ 3 - 4354560 * x) * cos x ^ 3 +
        (6561 * x ^ 8 - 244944 * x ^ 6 + 2041200 * x ^ 4 - 5080320 * x ^ 2 + 1814400) *
          sin x * cos x ^ 2 +
        (x ^ 11 - 39384 * x ^ 7 + 614880 * x ^ 5 - 2963520 * x ^ 3 + 4354560 * x) * cos x +
        (-1641 * x ^ 8 + 61488 * x ^ 6 - 529200 * x ^ 4 + 1693440 * x ^ 2 - 1814400) * sin x := by
  rfl

private lemma fA3_split (x : ℝ) :
    fA3 x =
      ((6561 / 4 * x ^ 8 + 510300 * x ^ 4 + 453600) * sin (3 * x) +
          (13122 * x ^ 7 + 952560 * x ^ 3) * cos (3 * x) +
          (252 * x ^ 6 + 423360 * x ^ 2) * sin x +
          (x ^ 11 + 2520 * x ^ 5 + 1088640 * x) * cos x) +
        (-(61236 * x ^ 6 + 1270080 * x ^ 2) * sin (3 * x) +
          -(204120 * x ^ 5 + 1088640 * x) * cos (3 * x) +
          -(3 / 4 * x ^ 8 + 18900 * x ^ 4 + 1360800) * sin x +
          -(18 * x ^ 7 + 105840 * x ^ 3) * cos x) := by
  rw [fA3_apply, sin_three_mul, cos_three_mul]
  have hsc : sin x ^ 2 = 1 - cos x ^ 2 := sin_sq x
  have hc3 :
      (6561 * x ^ 8 - 244944 * x ^ 6 + 2041200 * x ^ 4 - 5080320 * x ^ 2 + 1814400) *
          sin x * cos x ^ 2 =
        (6561 * x ^ 8 - 244944 * x ^ 6 + 2041200 * x ^ 4 - 5080320 * x ^ 2 + 1814400) *
          sin x * (1 - sin x ^ 2) := by
    rw [hsc]; ring
  rw [hc3]
  ring

private noncomputable def qA3 (t : ℝ) : ℝ :=
  -387420489 / 487911424000 * t ^ 7 - 129140163 / 9758228480 * t ^ 6 -
    521856760043 / 4940103168000 * t ^ 5 - 10201878397 / 7841433600 * t ^ 4 +
    936145883 / 86486400 * t ^ 3 - 2048321 / 37440 * t ^ 2 +
    1587173 / 13728 * t - 19771 / 440

private lemma pA3_eq (x : ℝ) :
    ((6561 / 4 * x ^ 8 + 510300 * x ^ 4 + 453600) * sinMaclaurinPoly 8 (3 * x) +
          (13122 * x ^ 7 + 952560 * x ^ 3) * cosMaclaurinPoly 10 (3 * x) +
          (252 * x ^ 6 + 423360 * x ^ 2) * sinMaclaurinPoly 4 x +
          (x ^ 11 + 2520 * x ^ 5 + 1088640 * x) * cosMaclaurinPoly 6 x) +
        (-(61236 * x ^ 6 + 1270080 * x ^ 2) * sinMaclaurinPoly 9 (3 * x) +
          -(204120 * x ^ 5 + 1088640 * x) * cosMaclaurinPoly 9 (3 * x) +
          -(3 / 4 * x ^ 8 + 18900 * x ^ 4 + 1360800) * sinMaclaurinPoly 5 x +
          -(18 * x ^ 7 + 105840 * x ^ 3) * cosMaclaurinPoly 5 x) =
      x ^ 11 * qA3 (x ^ 2) := by
  simp only [qA3, sinMaclaurinPoly_eight, cosMaclaurinPoly_ten, sinMaclaurinPoly_four,
    cosMaclaurinPoly_six, sinMaclaurinPoly_nine, cosMaclaurinPoly_nine,
    sinMaclaurinPoly_five, cosMaclaurinPoly_five]
  ring

private lemma qA3_bernstein (t : ℝ) :
    (3 / 2 : ℝ) ^ 7 * qA3 t =
      1002870195459497 / 39520825344000 * (5 / 2 - t) ^ 7 +
        17935226862758269 / 79041650688000 * (t - 1) * (5 / 2 - t) ^ 6 +
        39947814854751203 / 52694433792000 * (t - 1) ^ 2 * (5 / 2 - t) ^ 5 +
        81536439985984609 / 63233320550400 * (t - 1) ^ 3 * (5 / 2 - t) ^ 4 +
        153833748590568071 / 126466641100800 * (t - 1) ^ 4 * (5 / 2 - t) ^ 3 +
        952305893319719 / 1532928983040 * (t - 1) ^ 5 * (5 / 2 - t) ^ 2 +
        122580053042197 / 850195906560 * (t - 1) ^ 6 * (5 / 2 - t) +
        1304442954839623 / 202346625761280 * (t - 1) ^ 7 := by
  rw [qA3]
  ring

/-- Positivity of `fA3` on `[1, π / 2]`. -/
theorem fA3_pos {x : ℝ} (hx : x ∈ Set.Icc 1 (π / 2)) : 0 < fA3 x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hx0 : 0 ≤ x := hxpos.le
  have hxpi : x ≤ π / 2 := hx.2
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have h3sq : (3 * x) ^ 2 ≤ 90 := three_mul_sq_le_ninety hx0 hxpi
  have hb1 := mul_sinMaclaurin_le
    (by positivity : 0 ≤ 6561 / 4 * x ^ 8 + 510300 * x ^ 4 + 453600)
    8 rfl (by omega) (by linarith) h3sq
  have hb2 := mul_cosMaclaurin_le (by positivity : 0 ≤ 13122 * x ^ 7 + 952560 * x ^ 3)
    10 rfl (by omega) h3sq
  have hb3 := mul_sinMaclaurin_le (by positivity : 0 ≤ 252 * x ^ 6 + 423360 * x ^ 2)
    4 rfl (by omega) hx0 h1sq
  have hb4 := mul_cosMaclaurin_le
    (by positivity : 0 ≤ x ^ 11 + 2520 * x ^ 5 + 1088640 * x) 6 rfl (by omega) h1sq
  have hb5 := neg_mul_sinMaclaurin_le (by positivity : 0 ≤ 61236 * x ^ 6 + 1270080 * x ^ 2)
    9 rfl (by omega) (by linarith) h3sq
  have hb6 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 204120 * x ^ 5 + 1088640 * x)
    9 rfl (by omega) h3sq
  have hb7 := neg_mul_sinMaclaurin_le
    (by positivity : 0 ≤ 3 / 4 * x ^ 8 + 18900 * x ^ 4 + 1360800) 5 rfl (by omega) hx0 h1sq
  have hb8 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 18 * x ^ 7 + 105840 * x ^ 3)
    5 rfl (by omega) h1sq
  have hle : x ^ 11 * qA3 (x ^ 2) ≤ fA3 x := by
    rw [← pA3_eq x, fA3_split x]
    linarith
  have hu : 0 ≤ x ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ x := hx.1
    nlinarith
  have hv : 0 < 5 / 2 - x ^ 2 := sub_pos.mpr (sq_lt_five_halves hx0 hxpi)
  have hbern : 0 < (3 / 2 : ℝ) ^ 7 * qA3 (x ^ 2) := by
    rw [qA3_bernstein]
    positivity
  have hq : 0 < qA3 (x ^ 2) := (mul_pos_iff_of_pos_left (by norm_num)).mp hbern
  exact lt_of_lt_of_le (mul_pos (pow_pos hxpos 11) hq) hle

/-! ### Appendix A4 -/

/-- Mixed trigonometric-polynomial numerator `fA4` on `(0, π / 2)`. -/
noncomputable def fA4 (x : ℝ) : ℝ :=
  x ^ 5 - 360 * x - 270 * x * cos x - 30 * x ^ 2 * sin x + 630 * sin x

/-- Unapplied definitional identity for `fA4`. -/
theorem fA4_def :
    fA4 = fun x ↦
      x ^ 5 - 360 * x - 270 * x * cos x - 30 * x ^ 2 * sin x + 630 * sin x := by
  rfl

/-- Evaluation formula for `fA4`. -/
@[simp]
theorem fA4_apply (x : ℝ) :
    fA4 x = x ^ 5 - 360 * x - 270 * x * cos x - 30 * x ^ 2 * sin x + 630 * sin x := by
  rfl

private lemma fA4_split (x : ℝ) :
    fA4 x = (630 * sin x + x ^ 5) + (-360 * x - (270 * x) * cos x - (30 * x ^ 2) * sin x) := by
  rw [fA4_apply]
  ring

private lemma pA4_eq (x : ℝ) :
    (630 * sinMaclaurinPoly 6 x + x ^ 5) +
      (-360 * x - (270 * x) * cosMaclaurinPoly 5 x - (30 * x ^ 2) * sinMaclaurinPoly 5 x) =
      x ^ 9 * (1 / 1008 - 131 / 1330560 * x ^ 2) := by
  simp only [sinMaclaurinPoly_six, cosMaclaurinPoly_five, sinMaclaurinPoly_five]
  ring

/-- Positivity of `fA4` on `(0, π / 2)`. -/
theorem fA4_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < fA4 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.le
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have hb1 := mul_sinMaclaurin_le (by norm_num : (0 : ℝ) ≤ 630) 6 rfl (by omega) hx0 h1sq
  have hb2 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 270 * x) 5 rfl (by omega) h1sq
  have hb3 := neg_mul_sinMaclaurin_le (by positivity : 0 ≤ 30 * x ^ 2) 5 rfl (by omega) hx0 h1sq
  have hle : x ^ 9 * (1 / 1008 - 131 / 1330560 * x ^ 2) ≤ fA4 x := by
    rw [← pA4_eq x, fA4_split x]
    linarith
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  have hfac : 0 < 1 / 1008 - 131 / 1330560 * x ^ 2 := by linarith
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 9) hfac) hle

/-! ### Appendix A5 -/

/-- Mixed trigonometric-polynomial numerator `fA5` on `(0, π / 2)`. -/
noncomputable def fA5 (x : ℝ) : ℝ :=
  (x ^ 8 - 21 * x ^ 6 + 630 * x ^ 4 - 7560 * x ^ 2 + 15120) * sin x +
    3 * x * (x ^ 6 - 42 * x ^ 4 + 840 * x ^ 2 - 5040) * cos x

/-- Unapplied definitional identity for `fA5`. -/
theorem fA5_def :
    fA5 = fun x ↦
      (x ^ 8 - 21 * x ^ 6 + 630 * x ^ 4 - 7560 * x ^ 2 + 15120) * sin x +
        3 * x * (x ^ 6 - 42 * x ^ 4 + 840 * x ^ 2 - 5040) * cos x := by
  rfl

/-- Evaluation formula for `fA5`. -/
@[simp]
theorem fA5_apply (x : ℝ) :
    fA5 x =
      (x ^ 8 - 21 * x ^ 6 + 630 * x ^ 4 - 7560 * x ^ 2 + 15120) * sin x +
        3 * x * (x ^ 6 - 42 * x ^ 4 + 840 * x ^ 2 - 5040) * cos x := by
  rfl

private lemma fA5_split (x : ℝ) :
    fA5 x =
      ((x ^ 8 + 630 * x ^ 4 + 15120) * sin x + (3 * x ^ 7 + 2520 * x ^ 3) * cos x) +
        (-(126 * x ^ 5 + 15120 * x) * cos x + -(21 * x ^ 6 + 7560 * x ^ 2) * sin x) := by
  rw [fA5_apply]
  ring

private lemma pA5_eq (x : ℝ) :
    ((x ^ 8 + 630 * x ^ 4 + 15120) * sinMaclaurinPoly 4 x +
          (3 * x ^ 7 + 2520 * x ^ 3) * cosMaclaurinPoly 4 x) +
        (-(126 * x ^ 5 + 15120 * x) * cosMaclaurinPoly 5 x +
          -(21 * x ^ 6 + 7560 * x ^ 2) * sinMaclaurinPoly 5 x) =
      x ^ 9 * (5 / 8 - 3 / 16 * x ^ 2 + 1 / 192 * x ^ 4 - 31 / 120960 * x ^ 6) := by
  simp only [sinMaclaurinPoly_four, cosMaclaurinPoly_four, cosMaclaurinPoly_five,
    sinMaclaurinPoly_five]
  ring

/-- Positivity of `fA5` on `(0, π / 2)`. -/
theorem fA5_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < fA5 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.le
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have hb1 := mul_sinMaclaurin_le (by positivity : 0 ≤ x ^ 8 + 630 * x ^ 4 + 15120) 4 rfl
    (by omega) hx0 h1sq
  have hb2 := mul_cosMaclaurin_le (by positivity : 0 ≤ 3 * x ^ 7 + 2520 * x ^ 3) 4 rfl
    (by omega) h1sq
  have hb3 := neg_mul_cosMaclaurin_le (by positivity : 0 ≤ 126 * x ^ 5 + 15120 * x) 5 rfl
    (by omega) h1sq
  have hb4 := neg_mul_sinMaclaurin_le (by positivity : 0 ≤ 21 * x ^ 6 + 7560 * x ^ 2) 5 rfl
    (by omega) hx0 h1sq
  have hle :
      x ^ 9 * (5 / 8 - 3 / 16 * x ^ 2 + 1 / 192 * x ^ 4 - 31 / 120960 * x ^ 6) ≤ fA5 x := by
    rw [← pA5_eq x, fA5_split x]
    linarith
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  have hsq3 : x ^ 6 < 125 / 8 := by
    have hp : (x ^ 2) ^ 3 < (5 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hsq (sq_nonneg x) (by decide)
    linarith [show x ^ 6 = (x ^ 2) ^ 3 by ring]
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hfac : 0 < 5 / 8 - 3 / 16 * x ^ 2 + 1 / 192 * x ^ 4 - 31 / 120960 * x ^ 6 := by linarith
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 9) hfac) hle

/-! ### Appendix A6 -/

/-- Mixed trigonometric-polynomial numerator `fA6` on `(0, π / 2)`. -/
noncomputable def fA6 (x : ℝ) : ℝ :=
  40 * x * cos x ^ 2 + 190 * x * cos x - 140 * sin x * cos x +
    (30 * x ^ 2 - 70) * sin x + 3 * x ^ 5 - 20 * x

/-- Unapplied definitional identity for `fA6`. -/
theorem fA6_def :
    fA6 = fun x ↦
      40 * x * cos x ^ 2 + 190 * x * cos x - 140 * sin x * cos x +
        (30 * x ^ 2 - 70) * sin x + 3 * x ^ 5 - 20 * x := by
  rfl

/-- Evaluation formula for `fA6`. -/
@[simp]
theorem fA6_apply (x : ℝ) :
    fA6 x =
      40 * x * cos x ^ 2 + 190 * x * cos x - 140 * sin x * cos x +
        (30 * x ^ 2 - 70) * sin x + 3 * x ^ 5 - 20 * x := by
  rfl

private lemma fA6_split (x : ℝ) :
    fA6 x =
      ((190 * x) * cos x + (20 * x) * cos (2 * x) + (30 * x ^ 2) * sin x + 3 * x ^ 5) +
        (-70 * sin x - 70 * sin (2 * x)) := by
  rw [fA6_apply, sin_two_mul, cos_two_mul]
  ring

private lemma pA6_eq (x : ℝ) :
    ((190 * x) * cosMaclaurinPoly 4 x + (20 * x) * cosMaclaurinPoly 6 (2 * x) +
          (30 * x ^ 2) * sinMaclaurinPoly 4 x + 3 * x ^ 5) +
        (-70 * sinMaclaurinPoly 5 x - 70 * sinMaclaurinPoly 5 (2 * x)) =
      x ^ 9 * (89 / 4032 - 16 / 2835 * x ^ 2) := by
  simp only [cosMaclaurinPoly_four, cosMaclaurinPoly_six, sinMaclaurinPoly_four,
    sinMaclaurinPoly_five]
  ring

/-- Positivity of `fA6` on `(0, π / 2)`. -/
theorem fA6_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < fA6 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.le
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have h2sq : (2 * x) ^ 2 ≤ 90 := two_mul_sq_le_ninety hx0 hxpi
  have hb1 := mul_cosMaclaurin_le (by positivity : 0 ≤ 190 * x) 4 rfl (by omega) h1sq
  have hb2 := mul_cosMaclaurin_le (by positivity : 0 ≤ 20 * x) 6 rfl (by omega) h2sq
  have hb3 := mul_sinMaclaurin_le (by positivity : 0 ≤ 30 * x ^ 2) 4 rfl (by omega) hx0 h1sq
  have hb4 := neg_mul_sinMaclaurin_le (by norm_num : (0 : ℝ) ≤ 70) 5 rfl (by omega) hx0 h1sq
  have hb5 := neg_mul_sinMaclaurin_le (by norm_num : (0 : ℝ) ≤ 70) 5 rfl (by omega)
    (by linarith) h2sq
  have hle : x ^ 9 * (89 / 4032 - 16 / 2835 * x ^ 2) ≤ fA6 x := by
    rw [← pA6_eq x, fA6_split x]
    linarith
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves hx0 hxpi
  have hfac : 0 < 89 / 4032 - 16 / 2835 * x ^ 2 := by linarith
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 9) hfac) hle

/-! ### Appendix A7 -/

/-- Mixed trigonometric-polynomial numerator `fA7` on `(0, π / 2)`. -/
noncomputable def fA7 (x : ℝ) : ℝ :=
  360 * cos x ^ 3 + 135 * x * sin x * cos x ^ 2 + (585 * x ^ 2 - 360) * cos x +
    (90 * x ^ 3 - 360 * x) * sin x + 16 * x ^ 6

/-- Unapplied definitional identity for `fA7`. -/
theorem fA7_def :
    fA7 = fun x ↦
      360 * cos x ^ 3 + 135 * x * sin x * cos x ^ 2 + (585 * x ^ 2 - 360) * cos x +
        (90 * x ^ 3 - 360 * x) * sin x + 16 * x ^ 6 := by
  rfl

/-- Evaluation formula for `fA7`. -/
@[simp]
theorem fA7_apply (x : ℝ) :
    fA7 x =
      360 * cos x ^ 3 + 135 * x * sin x * cos x ^ 2 + (585 * x ^ 2 - 360) * cos x +
        (90 * x ^ 3 - 360 * x) * sin x + 16 * x ^ 6 := by
  rfl

private lemma fA7_split (x : ℝ) :
    fA7 x =
      (90 * cos (3 * x) + (135 / 4 * x) * sin (3 * x) + (585 * x ^ 2) * cos x +
          (90 * x ^ 3) * sin x + 16 * x ^ 6) +
        (-90 * cos x - (1305 / 4 * x) * sin x) := by
  rw [fA7_apply, sin_three_mul, cos_three_mul]
  have hsc : sin x ^ 2 = 1 - cos x ^ 2 := sin_sq x
  have hc3 : 135 * x * sin x * cos x ^ 2 = 135 * x * sin x * (1 - sin x ^ 2) := by
    rw [hsc]; ring
  rw [hc3]
  ring

private noncomputable def qA7 (t : ℝ) : ℝ :=
  7003 / 20160 - 59049 / 394240 * t + 177147 / 20500480 * t ^ 2 -
    531441 / 1435033600 * t ^ 3

private lemma pA7_eq (x : ℝ) :
    (90 * cosMaclaurinPoly 6 (3 * x) + (135 / 4 * x) * sinMaclaurinPoly 8 (3 * x) +
          (585 * x ^ 2) * cosMaclaurinPoly 4 x + (90 * x ^ 3) * sinMaclaurinPoly 4 x +
          16 * x ^ 6) +
        (-90 * cosMaclaurinPoly 5 x - (1305 / 4 * x) * sinMaclaurinPoly 5 x) =
      x ^ 10 * qA7 (x ^ 2) := by
  simp only [qA7, cosMaclaurinPoly_six, sinMaclaurinPoly_eight, cosMaclaurinPoly_four,
    sinMaclaurinPoly_four, cosMaclaurinPoly_five, sinMaclaurinPoly_five]
  ring

private lemma qA7_bernstein (t : ℝ) :
    (5 / 2 : ℝ) ^ 3 * qA7 t =
      436913987 / 20664483840 * t ^ 3 + 85418969 / 246005760 * t ^ 2 * (5 / 2 - t) +
        1579321 / 2365440 * t * (5 / 2 - t) ^ 2 + 7003 / 20160 * (5 / 2 - t) ^ 3 := by
  rw [qA7]
  ring

/-- Positivity of `fA7` on `(0, π / 2)`. -/
theorem fA7_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < fA7 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have hxpi : x ≤ π / 2 := hx.2.le
  have h1sq : x ^ 2 ≤ 90 := sq_le_ninety_of_Ioc hx0 hxpi
  have h3sq : (3 * x) ^ 2 ≤ 90 := three_mul_sq_le_ninety hx0 hxpi
  have hb1 := mul_cosMaclaurin_le (by norm_num : (0 : ℝ) ≤ 90) 6 rfl (by omega) h3sq
  have hb2 := mul_sinMaclaurin_le (by positivity : 0 ≤ 135 / 4 * x) 8 rfl (by omega)
    (by linarith) h3sq
  have hb3 := mul_cosMaclaurin_le (by positivity : 0 ≤ 585 * x ^ 2) 4 rfl (by omega) h1sq
  have hb4 := mul_sinMaclaurin_le (by positivity : 0 ≤ 90 * x ^ 3) 4 rfl (by omega) hx0 h1sq
  have hb5 := neg_mul_cosMaclaurin_le (by norm_num : (0 : ℝ) ≤ 90) 5 rfl (by omega) h1sq
  have hb6 := neg_mul_sinMaclaurin_le (by positivity : 0 ≤ 1305 / 4 * x) 5 rfl (by omega)
    hx0 h1sq
  have hle : x ^ 10 * qA7 (x ^ 2) ≤ fA7 x := by
    rw [← pA7_eq x, fA7_split x]
    linarith
  have htpos : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have hvpos : 0 < 5 / 2 - x ^ 2 := sub_pos.mpr (sq_lt_five_halves hx0 hxpi)
  have hbern : 0 < (5 / 2 : ℝ) ^ 3 * qA7 (x ^ 2) := by
    rw [qA7_bernstein]
    positivity
  have hq : 0 < qA7 (x ^ 2) := (mul_pos_iff_of_pos_left (by norm_num)).mp hbern
  exact lt_of_lt_of_le (mul_pos (pow_pos hx.1 10) hq) hle

end

end Papers.arxiv_2404_05733
