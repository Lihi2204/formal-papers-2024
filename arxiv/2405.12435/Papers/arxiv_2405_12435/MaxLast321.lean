module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12435.MaxLast321Rec

import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Generating Function for Catalan Words Avoiding `3-21`

This module formalizes the analytic generating function, distribution polynomials, bivariate
functional equation, and kernel method for the `3-21` case in Section 2.2 of Toufik Mansour and
Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved
under standard Lean axioms:

- **Convergent real generating function on `|t| < 1 / 16`** (`v321RealDenom`, `th321RealTerm`,
  `hasSum_th321RealTerm`, `c12_321_real_gf_eq`).
- **Distribution polynomials, bivariate functional equation, and kernel method** (`v321RowPoly`,
  `v321DistPoly`, `v321Bivar`, `v321Bivar_func_eq`, `v321Bivar_kernel_eq`,
  `hasSum_v321Bivar_zero`, `v321Bivar_explicit_eq`).

## Source correspondence

- `main.tex`, Section 2.2 (lines 285–334): Theorem 2.7
  (`\label{th3-21}`, `\eqref{th3-21e1m}`), including `\eqref{fneqn3-21}`, `\eqref{v(t;0,y)}`,
  `\eqref{v(t,0,y)2}`, and `\eqref{vtxyform}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

private noncomputable abbrev Xq : ℚ⟦X⟧ := PowerSeries.X
private noncomputable abbrev rSeries : ℚ⟦X⟧ := Xq * Ring.inverse (1 - Xq)

private lemma isUnit_one_sub_X : IsUnit (1 - Xq) :=
  (PowerSeries.isUnit_iff_constantCoeff).mpr (by simp)
private lemma isUnit_one_sub_two_X : IsUnit (1 - 2 * Xq) :=
  (PowerSeries.isUnit_iff_constantCoeff).mpr (by simp)
private lemma r_mul_one_sub_X_pow (d : ℕ) : rSeries ^ d * (1 - Xq) ^ d = Xq ^ d := by
  rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ isUnit_one_sub_X, mul_one]

private lemma sum_Icc_pred_add_last {R : Type*} [AddCommMonoid R] (F : ℕ → R) (hF0 : F 0 = 0) :
    ∀ L : ℕ, ∑ a ∈ Icc 1 (L + 1), F (a - 1) + F (L + 1) = ∑ a ∈ Icc 1 (L + 1), F a
  | 0 => by simp [hF0]
  | L' + 1 => by
    rw [show L' + 1 + 1 = (L' + 1) + 1 from rfl, sum_Icc_succ_top (by omega : 1 ≤ L' + 1 + 1),
      sum_Icc_succ_top (by omega : 1 ≤ L' + 1 + 1), Nat.add_sub_cancel,
      ← sum_Icc_pred_add_last F hF0 L']

/-! ### Convergent real generating function on `|t| < 1 / 16` -/

private noncomputable def sNorm (F : ℚ⟦X⟧) (t : ℝ) : ℝ :=
  ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n|
private noncomputable def absSeries (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ |PowerSeries.coeff (R := ℚ) n F|
private lemma sNorm_nonneg (F : ℚ⟦X⟧) (t : ℝ) : 0 ≤ sNorm F t := tsum_nonneg fun _ ↦ abs_nonneg _
private lemma sNorm_C (q : ℚ) (t : ℝ) : sNorm (PowerSeries.C q) t = |(q : ℝ)| := by
  rw [sNorm, tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_C, hn]]; simp
private lemma sNorm_one (t : ℝ) : sNorm 1 t = 1 := by simpa using sNorm_C 1 t
private lemma sNorm_X_pow (k : ℕ) (t : ℝ) : sNorm (Xq ^ k) t = |t| ^ k := by
  rw [sNorm, tsum_eq_single k fun n hn ↦ by simp [PowerSeries.coeff_X_pow, hn]]
  simp [PowerSeries.coeff_X_pow, abs_pow]
private lemma sNorm_X (t : ℝ) : sNorm Xq t = |t| := by simpa using sNorm_X_pow 1 t
private lemma sNorm_add_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t)
    (hG : AbsSummableAt G t) : sNorm (F + G) t ≤ sNorm F t + sNorm G t := by
  have hFs := (absSummableAt_def F t).mp hF; have hGs := (absSummableAt_def G t).mp hG
  exact (((absSummableAt_def (F + G) t).mp (hF.add hG)).tsum_le_tsum (fun n ↦ by
    rw [map_add, Rat.cast_add, add_mul]; exact abs_add_le _ _) (hFs.add hGs)).trans_eq
    (hFs.tsum_add hGs)
private lemma sNorm_sub_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t)
    (hG : AbsSummableAt G t) : sNorm (F - G) t ≤ sNorm F t + sNorm G t := by
  rw [sub_eq_add_neg]; exact (sNorm_add_le hF hG.neg).trans_eq (by simp [sNorm, neg_mul, abs_neg])
private lemma sNorm_mul_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t)
    (hG : AbsSummableAt G t) : sNorm (F * G) t ≤ sNorm F t * sNorm G t := by
  have ha : ∀ H : ℚ⟦X⟧, AbsSummableAt H t →
      AbsSummableAt (absSeries H) |t| ∧ evalAt (absSeries H) |t| = sNorm H t := fun H hH ↦
    ⟨by simpa [absSummableAt_def, absSeries, abs_mul, abs_pow] using hH,
      by simp [evalAt_def, sNorm, absSeries, abs_mul, abs_pow]⟩
  obtain ⟨haF, heF⟩ := ha F hF; obtain ⟨haG, heG⟩ := ha G hG
  rw [← heF, ← heG, ← evalAt_mul haF haG, evalAt_def]
  refine ((absSummableAt_def (F * G) t).mp (hF.mul hG)).tsum_le_tsum (fun n ↦ ?_)
    (haF.mul haG).summable
  rw [abs_mul, abs_pow]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) n)
  rw [← Rat.cast_abs]; norm_cast; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ by simp [absSeries, abs_mul])
private lemma sNorm_pow_le {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    ∀ k : ℕ, sNorm (F ^ k) t ≤ sNorm F t ^ k
  | 0 => by simp [sNorm_one]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (sNorm_mul_le (hF.pow k) hF).trans
      (mul_le_mul_of_nonneg_right (sNorm_pow_le hF k) (sNorm_nonneg F t))
private lemma sNorm_sum_le {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) : sNorm (∑ i ∈ s, F i) t ≤ ∑ i ∈ s, sNorm (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sNorm]
  | insert a s ha ih =>
    have hs' := fun i hi ↦ hF i (mem_insert_of_mem hi); rw [sum_insert ha, sum_insert ha]
    exact (sNorm_add_le (hF a (mem_insert_self a s)) (absSummableAt_sum s hs')).trans
      (by linarith [ih hs'])
private lemma sNorm_prod_le {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) : sNorm (∏ i ∈ s, F i) t ≤ ∏ i ∈ s, sNorm (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sNorm_one]
  | insert a s ha ih =>
    have hs' := fun i hi ↦ hF i (mem_insert_of_mem hi); rw [prod_insert ha, prod_insert ha]
    exact (sNorm_mul_le (hF a (mem_insert_self a s)) (absSummableAt_prod s hs')).trans
      (mul_le_mul_of_nonneg_left (ih hs') (sNorm_nonneg (F a) t))

private lemma absSummableAt_inverse_one_sub {W : ℚ⟦X⟧} {t : ℝ}
    (hW0 : PowerSeries.constantCoeff W = 0) (hW : AbsSummableAt W t) (hnorm : sNorm W t ≤ 1 / 2) :
    IsUnit (1 - W) ∧ AbsSummableAt (Ring.inverse (1 - W)) t ∧
      sNorm (Ring.inverse (1 - W)) t ≤ 2 := by
  have hu : IsUnit (1 - W) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hW0, sub_zero]; exact isUnit_one
  have hpow_lt : ∀ k n : ℕ, n < k → PowerSeries.coeff n (W ^ k) = 0 := fun k ↦ by
    induction k with | zero => intro _ hn; omega | succ k ih =>
      intro n hn; rw [pow_succ, PowerSeries.coeff_mul]; refine sum_eq_zero fun p hp ↦ ?_
      have := mem_antidiagonal.mp hp; rcases eq_zero_or_pos p.2 with h0 | _
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hW0, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  have hgeom : ∀ N : ℕ, (1 - W) * ∑ k ∈ range N, W ^ k = 1 - W ^ N := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  have hformal : HasSum (fun k : ℕ ↦ W ^ k) (Ring.inverse (1 - W)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
    have hm := congr_arg (Ring.inverse (1 - W) * ·) (hgeom (n + 1))
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul, mul_sub, mul_one] at hm
    have hc := congr_arg (PowerSeries.coeff n) hm; rw [map_sum, map_sub] at hc
    have hrem : PowerSeries.coeff n (Ring.inverse (1 - W) * W ^ (n + 1)) = 0 := by
      rw [PowerSeries.coeff_mul]; exact sum_eq_zero fun p hp ↦ by
        rw [hpow_lt (n + 1) p.2 (by have := mem_antidiagonal.mp hp; omega), mul_zero]
    rw [hrem, sub_zero] at hc
    simpa [← hc] using hasSum_sum_of_ne_finset_zero fun k hk ↦
      hpow_lt k n (by rw [mem_range, not_lt] at hk; omega)
  have hInv := (hasSum_evalAt_of_summable_norm hformal (fun k ↦ hW.pow k)
    (Summable.of_nonneg_of_le (fun _ ↦ sNorm_nonneg _ _) (fun k ↦ (sNorm_pow_le hW k).trans
      (pow_le_pow_left₀ (sNorm_nonneg W t) hnorm k))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))).1
  have h1 : sNorm (Ring.inverse (1 - W)) t ≤ 1 + sNorm W t * sNorm (Ring.inverse (1 - W)) t := by
    conv_lhs => rw [show Ring.inverse (1 - W) = 1 + W * Ring.inverse (1 - W) by
      linear_combination Ring.mul_inverse_cancel (1 - W) hu]
    linarith [sNorm_add_le (absSummableAt_one t) (hW.mul hInv), sNorm_mul_le hW hInv, sNorm_one t]
  have := mul_le_mul_of_nonneg_right hnorm (sNorm_nonneg (Ring.inverse (1 - W)) t)
  exact ⟨hu, hInv, by linarith⟩

private lemma ofNat_mul_X_props (k : ℕ) [k.AtLeastTwo] (t : ℝ) :
    AbsSummableAt ((OfNat.ofNat k : ℚ⟦X⟧) * Xq) t ∧
      sNorm ((OfNat.ofNat k : ℚ⟦X⟧) * Xq) t ≤ (k : ℝ) * |t| ∧
      evalAt ((OfNat.ofNat k : ℚ⟦X⟧) * Xq) t = (k : ℝ) * t := by
  have hk : (OfNat.ofNat k : ℚ⟦X⟧) = PowerSeries.C (k : ℚ) := (map_ofNat PowerSeries.C k).symm
  rw [hk]; refine ⟨(absSummableAt_C (k : ℚ) t).mul (absSummableAt_X t),
    (sNorm_mul_le (absSummableAt_C (k : ℚ) t) (absSummableAt_X t)).trans_eq (by
      rw [sNorm_C, sNorm_X, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]),
    by rw [evalAt_mul (absSummableAt_C (k : ℚ) t) (absSummableAt_X t), evalAt_C, evalAt_X,
      Rat.cast_natCast]⟩

/-- Real denominator factor `(1 - 3t + t^2)(1 - t)^{j-1} - (1 - 2t) t^j`. -/
def v321RealDenom (t : ℝ) (j : ℕ) : ℝ :=
  (1 - 3 * t + t ^ 2) * (1 - t) ^ (j - 1) - (1 - 2 * t) * t ^ j
theorem v321RealDenom_def (t : ℝ) (j : ℕ) :
    v321RealDenom t j = (1 - 3 * t + t ^ 2) * (1 - t) ^ (j - 1) - (1 - 2 * t) * t ^ j := by
  unfold v321RealDenom; rfl

/-- Real `i`-th series term in the generating function formula for `c_n(3-21)`. -/
noncomputable def th321RealTerm (t : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * t ^ (2 * i) * (1 - t) ^ (Nat.choose i 2) * (1 - 2 * t) *
    (∑ j ∈ Icc 1 i, t ^ j / v321RealDenom t j) / ∏ j ∈ Icc 1 i, v321RealDenom t j
theorem th321RealTerm_def (t : ℝ) (i : ℕ) : th321RealTerm t i =
    (-1 : ℝ) ^ i * t ^ (2 * i) * (1 - t) ^ (Nat.choose i 2) * (1 - 2 * t) *
      (∑ j ∈ Icc 1 i, t ^ j / v321RealDenom t j) / ∏ j ∈ Icc 1 i, v321RealDenom t j := by
  unfold th321RealTerm; rfl

private noncomputable def w321 (j : ℕ) : ℚ⟦X⟧ :=
  (3 * Xq - Xq ^ 2) + (1 - 2 * Xq) * Xq * rSeries ^ (j - 1)

private lemma w321_props {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : |t| < 1 / 16) :
    Ring.inverse (v321Denom j) = Ring.inverse (1 - Xq) ^ (j - 1) * Ring.inverse (1 - w321 j) ∧
    AbsSummableAt (v321Denom j) t ∧ AbsSummableAt (Ring.inverse (v321Denom j)) t ∧
    AbsSummableAt (Ring.inverse (1 - w321 j)) t ∧ sNorm (Ring.inverse (1 - w321 j)) t ≤ 2 ∧
    AbsSummableAt (Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) t ∧
    sNorm (Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) t ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨h2X_abs, h2X_n, _⟩ := ofNat_mul_X_props 2 t
  obtain ⟨h3X_abs, h3X_n, _⟩ := ofNat_mul_X_props 3 t; norm_num at h2X_n h3X_n
  have h1m2X_abs := (absSummableAt_one t).sub h2X_abs
  have h1mX_abs := (absSummableAt_one t).sub (absSummableAt_X t)
  have ⟨_, hInv1mX, hN1mX⟩ := absSummableAt_inverse_one_sub (W := Xq) (by simp)
    (absSummableAt_X t) (by rw [sNorm_X]; linarith [abs_nonneg t])
  have hr_abs := (absSummableAt_X t).mul hInv1mX
  have hrk_n : sNorm (rSeries ^ k) t ≤ 1 := (sNorm_pow_le hr_abs k).trans (pow_le_one₀
    (sNorm_nonneg _ _) (by
      have := sNorm_mul_le (absSummableAt_X t) hInv1mX; rw [sNorm_X] at this
      linarith [mul_le_mul_of_nonneg_left hN1mX (abs_nonneg t)]))
  have hA_abs := h3X_abs.sub (absSummableAt_X_pow 2 t)
  have hB_abs := (h1m2X_abs.mul (absSummableAt_X t)).mul (hr_abs.pow k)
  have hA_n : sNorm (3 * Xq - Xq ^ 2) t ≤ 49 / 256 := by
    have := sNorm_sub_le h3X_abs (absSummableAt_X_pow 2 t); rw [sNorm_X_pow] at this
    nlinarith [abs_nonneg t]
  have hB_n : sNorm ((1 - 2 * Xq) * Xq * rSeries ^ k) t ≤ 1 / 8 := by
    have h1m2X_n : sNorm (1 - 2 * Xq) t ≤ 2 := by
      linarith [sNorm_sub_le (absSummableAt_one t) h2X_abs, sNorm_one t]
    have h1 : sNorm ((1 - 2 * Xq) * Xq) t ≤ 1 / 8 := by
      have := sNorm_mul_le h1m2X_abs (absSummableAt_X t); rw [sNorm_X] at this
      nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_right h1m2X_n (abs_nonneg t)]
    exact (sNorm_mul_le (h1m2X_abs.mul (absSummableAt_X t)) (hr_abs.pow k)).trans
      ((mul_le_mul h1 hrk_n (sNorm_nonneg _ _) (by norm_num)).trans (by norm_num))
  obtain ⟨_, hInvW, hNW⟩ := absSummableAt_inverse_one_sub (W := w321 (k + 1)) (by simp [w321])
    (by rw [w321, Nat.add_sub_cancel]; exact hA_abs.add hB_abs)
    (by rw [w321, Nat.add_sub_cancel]; linarith [sNorm_add_le hA_abs hB_abs])
  have hfac : v321Denom (k + 1) = (1 - Xq) ^ k * (1 - w321 (k + 1)) := by
    rw [v321Denom_def, w321, Nat.add_sub_cancel,
      show (1 - 3 * Xq + Xq ^ 2) * (1 - Xq) ^ k - (1 - 2 * Xq) * Xq ^ (k + 1) =
        (1 - 3 * Xq + Xq ^ 2) * (1 - Xq) ^ k - (1 - 2 * Xq) * Xq * (rSeries ^ k * (1 - Xq) ^ k)
        by rw [r_mul_one_sub_X_pow k, pow_succ]; ring]; ring
  have hinv_eq : Ring.inverse (v321Denom (k + 1)) =
      Ring.inverse (1 - Xq) ^ k * Ring.inverse (1 - w321 (k + 1)) := by
    rw [hfac, Ring.mul_inverse_rev, mul_comm, (Ring.inverse_pow (1 - Xq) k).symm]
  have hXr_n : sNorm (Xq * rSeries ^ k * Ring.inverse (1 - w321 (k + 1))) t ≤ 1 := by
    have h1 : sNorm (Xq * rSeries ^ k) t ≤ 1 / 16 := by
      have := sNorm_mul_le (absSummableAt_X t) (hr_abs.pow k); rw [sNorm_X] at this
      nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left hrk_n (abs_nonneg t)]
    exact (sNorm_mul_le ((absSummableAt_X t).mul (hr_abs.pow k)) hInvW).trans
      ((mul_le_mul h1 hNW (sNorm_nonneg _ _) (by norm_num)).trans (by norm_num))
  have hD_abs : AbsSummableAt (v321Denom (k + 1)) t := by
    rw [v321Denom_def, Nat.add_sub_cancel]
    exact ((((absSummableAt_one t).sub h3X_abs).add
      (absSummableAt_X_pow 2 t)).mul (h1mX_abs.pow k)).sub
      (h1m2X_abs.mul (absSummableAt_X_pow (k + 1) t))
  simpa only [Nat.add_sub_cancel] using ⟨hinv_eq, hD_abs,
    hinv_eq ▸ (hInv1mX.pow k).mul hInvW, hInvW, hNW,
    ((absSummableAt_X t).mul (hr_abs.pow k)).mul hInvW, hXr_n⟩

private lemma th321Term_cancelled_eq (i : ℕ) {t : ℝ} (ht : |t| < 1 / 16) :
    th321Term i = PowerSeries.C ((-1 : ℚ) ^ i) * Xq ^ (2 * i) * (1 - 2 * Xq) *
      (∑ j ∈ Icc 1 i, Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) *
      ∏ j ∈ Icc 1 i, Ring.inverse (1 - w321 j) := by
  have hsum_eq : ∑ j ∈ Icc 1 i, Xq ^ j * Ring.inverse (v321Denom j) =
      ∑ j ∈ Icc 1 i, Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j) :=
    sum_congr rfl fun j hj ↦ by
      have hj1 := (mem_Icc.mp hj).1
      rw [(w321_props hj1 ht).1, show Xq ^ j = Xq * Xq ^ (j - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hj1], mul_pow]; ring
  have hprod_eq : ∀ m : ℕ, (1 - Xq) ^ Nat.choose m 2 * Ring.inverse (∏ j ∈ Icc 1 m, v321Denom j) =
      ∏ j ∈ Icc 1 m, Ring.inverse (1 - w321 j) := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      have hinv := (w321_props (by omega : 1 ≤ m + 1) ht).1; simp only [Nat.add_sub_cancel] at hinv
      have hrm : (1 - Xq) ^ m * Ring.inverse (v321Denom (m + 1)) =
          Ring.inverse (1 - w321 (m + 1)) := by
        rw [hinv, ← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ isUnit_one_sub_X, one_pow,
          one_mul]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm m, pow_add,
        prod_Icc_succ_top (by omega), Ring.mul_inverse_rev, prod_Icc_succ_top (by omega),
        show (1 - Xq) ^ Nat.choose m 2 * (1 - Xq) ^ m *
          (Ring.inverse (v321Denom (m + 1)) * Ring.inverse (∏ x ∈ Icc 1 m, v321Denom x)) =
          ((1 - Xq) ^ Nat.choose m 2 * Ring.inverse (∏ x ∈ Icc 1 m, v321Denom x)) *
            ((1 - Xq) ^ m * Ring.inverse (v321Denom (m + 1))) by ring, ih, hrm]
  rw [th321Term_def, hsum_eq, map_pow, map_neg, map_one,
    show (-1 : ℚ⟦X⟧) ^ i * Xq ^ (2 * i) * (1 - Xq) ^ Nat.choose i 2 * (1 - 2 * Xq) *
        (∑ j ∈ Icc 1 i, Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) *
        Ring.inverse (∏ j ∈ Icc 1 i, v321Denom j) =
      (-1 : ℚ⟦X⟧) ^ i * Xq ^ (2 * i) * (1 - 2 * Xq) *
        (∑ j ∈ Icc 1 i, Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) *
        ((1 - Xq) ^ Nat.choose i 2 * Ring.inverse (∏ j ∈ Icc 1 i, v321Denom j)) by ring, hprod_eq i]

private lemma evalAt_v321Denom_eq (t : ℝ) (j : ℕ) :
    evalAt (v321Denom j) t = v321RealDenom t j := by
  obtain ⟨h2X_abs, _, h2X_ev⟩ := ofNat_mul_X_props 2 t
  obtain ⟨h3X_abs, _, h3X_ev⟩ := ofNat_mul_X_props 3 t
  have h1m2X_abs := (absSummableAt_one t).sub h2X_abs
  have h1mX_abs := (absSummableAt_one t).sub (absSummableAt_X t)
  have hquad_abs := ((absSummableAt_one t).sub h3X_abs).add (absSummableAt_X_pow 2 t)
  have h1m2X_ev : evalAt (1 - 2 * Xq) t = 1 - 2 * t := by
    rw [evalAt_sub (absSummableAt_one t) h2X_abs, evalAt_one, h2X_ev]; norm_num
  have h1mX_ev : evalAt (1 - Xq) t = 1 - t := by
    rw [evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X]
  rw [v321Denom_def, v321RealDenom_def,
    evalAt_sub (hquad_abs.mul (h1mX_abs.pow (j - 1))) (h1m2X_abs.mul (absSummableAt_X_pow j t)),
    evalAt_mul hquad_abs (h1mX_abs.pow (j - 1)), evalAt_pow h1mX_abs (j - 1),
    evalAt_add ((absSummableAt_one t).sub h3X_abs) (absSummableAt_X_pow 2 t),
    evalAt_sub (absSummableAt_one t) h3X_abs, evalAt_one, h3X_ev, evalAt_X_pow, h1mX_ev,
    evalAt_mul h1m2X_abs (absSummableAt_X_pow j t), h1m2X_ev, evalAt_X_pow]; norm_num

/-- Convergent real `HasSum` decomposition of `evalAt (catalanAvoid12Series ℚ 3 2 1) t`
for `|t| < 1 / 16`. -/
theorem hasSum_th321RealTerm {t : ℝ} (ht : |t| < 1 / 16) :
    HasSum (fun i : ℕ ↦ -th321RealTerm t (i + 1))
      (evalAt (catalanAvoid12Series ℚ 3 2 1) t - t / (1 - 2 * t)) := by
  obtain ⟨h2X_abs, h2X_n, h2X_ev⟩ := ofNat_mul_X_props 2 t
  have h1m2X_abs := (absSummableAt_one t).sub h2X_abs
  have h1mX_abs := (absSummableAt_one t).sub (absSummableAt_X t)
  have h1m2X_norm : sNorm (1 - 2 * Xq) t ≤ 2 := by
    norm_num at h2X_n
    linarith [sNorm_sub_le (absSummableAt_one t) h2X_abs, sNorm_one t, abs_nonneg t]
  have hterm_abs_norm : ∀ i : ℕ, AbsSummableAt (-th321Term (i + 1)) t ∧
      sNorm (-th321Term (i + 1)) t ≤ 2 * (1 / 64 : ℝ) ^ (i + 1) := fun i ↦ by
    set m := i + 1; have hw := fun j (hj : j ∈ Icc 1 m) ↦ w321_props (mem_Icc.mp hj).1 ht
    have hsum_abs := absSummableAt_sum (Icc 1 m) fun j hj ↦ (hw j hj).2.2.2.2.2.1
    have hprod_abs := absSummableAt_prod (Icc 1 m) fun j hj ↦ (hw j hj).2.2.2.1
    have hA_abs := ((absSummableAt_C ((-1 : ℚ) ^ m) t).mul
      (absSummableAt_X_pow (2 * m) t)).mul h1m2X_abs
    refine ⟨by rw [th321Term_cancelled_eq m ht]; exact ((hA_abs.mul hsum_abs).mul hprod_abs).neg,
      ?_⟩
    rw [show sNorm (-th321Term m) t = sNorm (th321Term m) t by simp [sNorm, neg_mul, abs_neg],
      th321Term_cancelled_eq m ht]
    have hsum_n : sNorm (∑ j ∈ Icc 1 m, Xq * rSeries ^ (j - 1) * Ring.inverse (1 - w321 j)) t ≤
        2 ^ m := (sNorm_sum_le _ fun j hj ↦ (hw j hj).2.2.2.2.2.1).trans
      ((sum_le_sum fun j hj ↦ (hw j hj).2.2.2.2.2.2).trans (by
        simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.lt_two_pow_self.le))
    have hprod_n : sNorm (∏ j ∈ Icc 1 m, Ring.inverse (1 - w321 j)) t ≤ 2 ^ m :=
      (sNorm_prod_le _ fun j hj ↦ (hw j hj).2.2.2.1).trans
        ((prod_le_prod₀ (fun _ _ ↦ sNorm_nonneg _ _) (g := fun _ ↦ (2 : ℝ))
          fun j hj ↦ (hw j hj).2.2.2.2.1).trans_eq (by simp))
    have hC1 : sNorm (PowerSeries.C ((-1 : ℚ) ^ m)) t = 1 := by
      simpa using sNorm_C ((-1 : ℚ) ^ m) t
    have hx2 : sNorm (Xq ^ (2 * m)) t ≤ (1 / 256 : ℝ) ^ m := by
      rw [sNorm_X_pow, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg |t|) (by nlinarith [abs_nonneg t]) m
    have hCX_n : sNorm (PowerSeries.C ((-1 : ℚ) ^ m) * Xq ^ (2 * m)) t ≤ (1 / 256 : ℝ) ^ m := by
      have h := sNorm_mul_le (absSummableAt_C ((-1 : ℚ) ^ m) t) (absSummableAt_X_pow (2 * m) t)
      rw [hC1, one_mul] at h; exact h.trans hx2
    have hA_n : sNorm (PowerSeries.C ((-1 : ℚ) ^ m) * Xq ^ (2 * m) * (1 - 2 * Xq)) t ≤
        2 * (1 / 256 : ℝ) ^ m :=
      (sNorm_mul_le ((absSummableAt_C _ t).mul (absSummableAt_X_pow (2 * m) t)) h1m2X_abs).trans
        ((mul_le_mul hCX_n h1m2X_norm (sNorm_nonneg _ _) (by positivity)).trans_eq (by ring))
    exact ((sNorm_mul_le (hA_abs.mul hsum_abs) hprod_abs).trans
      (mul_le_mul ((sNorm_mul_le hA_abs hsum_abs).trans
        (mul_le_mul hA_n hsum_n (sNorm_nonneg _ _) (by positivity)))
        hprod_n (sNorm_nonneg _ _) (by positivity))).trans_eq (by
      rw [show (2 : ℝ) * (1 / 256) ^ m * 2 ^ m * 2 ^ m =
        2 * (((1 / 256) ^ m * 2 ^ m) * 2 ^ m) by ring, ← mul_pow, ← mul_pow]; norm_num)
  have ⟨_, hreal_sum⟩ := hasSum_evalAt_of_summable_norm hasSum_catalanAvoid12Series_321_sub
    (fun i ↦ (hterm_abs_norm i).1) (Summable.of_nonneg_of_le (fun _ ↦ sNorm_nonneg _ _)
      (fun i ↦ (hterm_abs_norm i).2) (((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 64 : ℝ) < 1)).comp_injective (add_left_injective 1)).mul_left 2))
  have h1m2X_ev : evalAt (1 - 2 * Xq) t = 1 - 2 * t := by
    rw [evalAt_sub (absSummableAt_one t) h2X_abs, evalAt_one, h2X_ev]; norm_num
  have h1mX_ev : evalAt (1 - Xq) t = 1 - t := by
    rw [evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X]
  have heval_rhs : evalAt (catalanAvoid12Series ℚ 3 2 1 - Xq * Ring.inverse (1 - 2 * Xq)) t =
      evalAt (catalanAvoid12Series ℚ 3 2 1) t - t / (1 - 2 * t) := by
    have ⟨_, hInv2X, _⟩ := absSummableAt_inverse_one_sub (W := 2 * Xq) (by simp) h2X_abs
      (by norm_num at h2X_n; linarith [abs_nonneg t])
    rw [evalAt_sub (absSummableAt_catalanAvoid12Series 3 2 1 (by linarith))
        ((absSummableAt_X t).mul hInv2X), evalAt_mul (absSummableAt_X t) hInv2X, evalAt_X,
      (evalAt_inverse isUnit_one_sub_two_X h1m2X_abs hInv2X).2, h1m2X_ev, div_eq_mul_inv]
  have heval_term : ∀ i : ℕ, evalAt (-th321Term (i + 1)) t = -th321RealTerm t (i + 1) := by
    intro i; set m := i + 1; rw [evalAt_neg]; congr 1
    have hw := fun j (hj : j ∈ Icc 1 m) ↦ w321_props (mem_Icc.mp hj).1 ht
    have hinvD : ∀ j ∈ Icc 1 m, evalAt (Ring.inverse (v321Denom j)) t =
        (v321RealDenom t j)⁻¹ := fun j hj ↦ by
      rw [(evalAt_inverse (isUnit_v321Denom (mem_Icc.mp hj).1)
        (hw j hj).2.1 (hw j hj).2.2.1).2, evalAt_v321Denom_eq]
    have hsum_abs : ∀ j ∈ Icc 1 m, AbsSummableAt (Xq ^ j * Ring.inverse (v321Denom j)) t :=
      fun j hj ↦ (absSummableAt_X_pow j t).mul (hw j hj).2.2.1
    have hrev : ∀ L : ℕ, Ring.inverse (∏ j ∈ Icc 1 L, v321Denom j) =
        ∏ j ∈ Icc 1 L, Ring.inverse (v321Denom j) := by
      intro L; induction L with
      | zero => simp
      | succ k ih =>
        rw [prod_Icc_succ_top (by omega), Ring.mul_inverse_rev, prod_Icc_succ_top (by omega),
          ih, mul_comm]
    have hInv_prod_abs : AbsSummableAt (Ring.inverse (∏ j ∈ Icc 1 m, v321Denom j)) t :=
      hrev m ▸ absSummableAt_prod _ fun j hj ↦ (hw j hj).2.2.1
    have hneg1 : (-1 : ℚ⟦X⟧) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) := by simp
    have hf1 := (hneg1 ▸ absSummableAt_C _ t).mul (absSummableAt_X_pow (2 * m) t)
    have hf2 := hf1.mul (h1mX_abs.pow (Nat.choose m 2))
    rw [th321Term_def, th321RealTerm_def,
      evalAt_mul ((hf2.mul h1m2X_abs).mul (absSummableAt_sum _ hsum_abs)) hInv_prod_abs, hrev m,
      evalAt_prod _ (fun j hj ↦ (hw j hj).2.2.1), prod_congr rfl hinvD, prod_inv_distrib,
      evalAt_mul (hf2.mul h1m2X_abs) (absSummableAt_sum _ hsum_abs), evalAt_mul hf2 h1m2X_abs,
      evalAt_mul hf1 (h1mX_abs.pow (Nat.choose m 2)), evalAt_pow h1mX_abs (Nat.choose m 2),
      h1mX_ev, evalAt_mul (hneg1 ▸ absSummableAt_C _ t) (absSummableAt_X_pow (2 * m) t),
      hneg1, evalAt_C, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, evalAt_X_pow, h1m2X_ev,
      evalAt_sum _ hsum_abs, ← div_eq_mul_inv]
    congr 2; exact sum_congr rfl fun j hj ↦ by
      rw [evalAt_mul (absSummableAt_X_pow j t) (hw j hj).2.2.1, evalAt_X_pow, hinvD j hj,
        div_eq_mul_inv]
  simpa only [heval_rhs, heval_term] using hreal_sum

/-- Real generating function formula for `3-21`-avoiding Catalan words on `|t| < 1 / 16`. -/
theorem c12_321_real_gf_eq {t : ℝ} (ht : |t| < 1 / 16) :
    HasSum (fun n : ℕ ↦ (c12 3 2 1 (n + 1) : ℝ) * t ^ (n + 1))
      (t / (1 - 2 * t) - ∑' i : ℕ, th321RealTerm t (i + 1)) ∧
    (∑' n : ℕ, (c12 3 2 1 (n + 1) : ℝ) * t ^ (n + 1)) =
      t / (1 - 2 * t) - ∑' i : ℕ, th321RealTerm t (i + 1) := by
  have hc := hasSum_catalanAvoid12Series_real 3 2 1 (by linarith : |t| < 1 / 4)
  have htsum : (∑' i : ℕ, th321RealTerm t (i + 1)) =
      t / (1 - 2 * t) - evalAt (catalanAvoid12Series ℚ 3 2 1) t := by
    simpa [neg_sub] using (hasSum_th321RealTerm ht).neg.tsum_eq
  rw [show evalAt (catalanAvoid12Series ℚ 3 2 1) t =
    t / (1 - 2 * t) - ∑' i : ℕ, th321RealTerm t (i + 1) by linarith] at hc
  exact ⟨hc, hc.tsum_eq⟩

/-! ### Distribution polynomials, bivariate functional equation, and kernel iteration -/

/-- Row distribution polynomial `v_n(m; x) = ∑_{a=1}^m v_n(m, a) x^{m - a}`. -/
def v321RowPoly (n m : ℕ) (x : ℝ) : ℝ := ∑ a ∈ Icc 1 m, (v321 n m a : ℝ) * x ^ (m - a)
theorem v321RowPoly_def (n m : ℕ) (x : ℝ) :
    v321RowPoly n m x = ∑ a ∈ Icc 1 m, (v321 n m a : ℝ) * x ^ (m - a) := by
  unfold v321RowPoly; rfl
theorem v321RowPoly_at_zero {n m : ℕ} (hm : 1 ≤ m) : v321RowPoly n m 0 = (v321 n m m : ℝ) := by
  rw [v321RowPoly_def, sum_eq_single m (fun a ha _ ↦ by
    have := (mem_Icc.mp ha).2; rw [zero_pow (by omega), mul_zero])
    (fun h ↦ (h (mem_Icc.mpr ⟨hm, le_refl m⟩)).elim)]; simp
theorem v321RowPoly_of_lt {n m : ℕ} (h : n < m) (x : ℝ) : v321RowPoly n m x = 0 := by
  rw [v321RowPoly_def]; exact sum_eq_zero fun a _ ↦ by simp [v321_eq_zero_of_length_lt h]
theorem v321RowPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : v321RowPoly n 1 x = 1 := by
  simp [v321RowPoly_def, v321_one_one hn]
theorem v321RowPoly_two_two (x : ℝ) : v321RowPoly 2 2 x = 1 := by
  rw [v321RowPoly_def, show (2 : ℕ) = 1 + 1 from rfl, sum_Icc_succ_top (by omega)]; simp

private lemma sum_Icc_pow_sub_eq {x : ℝ} (hx1 : x ≠ 1) :
    ∀ L : ℕ, ∑ a ∈ Icc 1 (L + 1), x ^ (L + 2 - a) = (x - x ^ (L + 2)) / (1 - x)
  | 0 => by have : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm; simp; field_simp
  | L' + 1 => by
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hmul : ∑ a ∈ Icc 1 (L' + 1), x ^ (L' + 3 - a) =
        x * ∑ a ∈ Icc 1 (L' + 1), x ^ (L' + 2 - a) := by
      rw [mul_sum]; refine sum_congr rfl fun a ha ↦ ?_
      rw [show L' + 3 - a = (L' + 2 - a) + 1 by have := (mem_Icc.mp ha).2; omega, pow_succ]; ring
    rw [show L' + 1 + 1 = (L' + 1) + 1 from rfl, sum_Icc_succ_top (by omega),
      show L' + 1 + 2 = L' + 3 by omega, show L' + 3 - (L' + 2) = 1 by omega, pow_one, hmul,
      sum_Icc_pow_sub_eq hx1 L']; field_simp; ring

/-- Row-polynomial recurrence for `n ≥ 3`, `m ≥ 2`, and `x ≠ 0, 1`. -/
theorem v321RowPoly_rec {n m : ℕ} {x : ℝ} (hn : 3 ≤ n) (hm : 2 ≤ m) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    v321RowPoly n m x = (v321RowPoly (n - 1) m x - v321RowPoly (n - 1) m 0) / x +
      v321RowPoly (n - 1) m x - v321RowPoly (n - 1) m 0 +
      (1 - x ^ m) / (1 - x) * v321RowPoly (n - 1) m 0 + v321RowPoly (n - 1) (m - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hsplit : ∀ n' : ℕ, v321RowPoly n' (k + 2) x =
      (∑ a ∈ Icc 1 (k + 1), (v321 n' (k + 2) a : ℝ) * x ^ (k + 2 - a)) +
        (v321 n' (k + 2) (k + 2) : ℝ) := fun n' ↦ by
    rw [v321RowPoly_def, show k + 2 = (k + 1) + 1 from rfl, sum_Icc_succ_top (by omega)]; simp
  let F : ℕ → ℝ := fun b ↦ (v321 (n - 1) (k + 2) b : ℝ) * x ^ (k + 2 - b)
  have hpred : (∑ a ∈ Icc 1 (k + 1), (v321 (n - 1) (k + 2) (a - 1) : ℝ) * x ^ (k + 2 - a)) +
        (v321 (n - 1) (k + 2) (k + 1) : ℝ) =
      (v321RowPoly (n - 1) (k + 2) x - v321RowPoly (n - 1) (k + 2) 0) / x := by
    apply mul_left_cancel₀ hx0
    rw [mul_add, mul_sum, show x * (v321 (n - 1) (k + 2) (k + 1) : ℝ) = F (k + 1) by
        simp only [F, show k + 2 - (k + 1) = 1 by omega, pow_one]; ring,
      show ∑ a ∈ Icc 1 (k + 1), x * ((v321 (n - 1) (k + 2) (a - 1) : ℝ) * x ^ (k + 2 - a)) =
        ∑ a ∈ Icc 1 (k + 1), F (a - 1) from sum_congr rfl fun a ha ↦ by
        rcases eq_or_lt_of_le (mem_Icc.mp ha).1 with rfl | _; · simp [F]
        · simp only [F]; rw [show k + 2 - (a - 1) = (k + 2 - a) + 1 by
            have := (mem_Icc.mp ha).2; omega, pow_succ]; ring,
      sum_Icc_pred_add_last F (by simp [F]) k, hsplit (n - 1), v321RowPoly_at_zero (by omega)]
    field_simp; ring
  have hsub : ∑ a ∈ Icc 1 (k + 1), (v321 n (k + 2) a : ℝ) * x ^ (k + 2 - a) =
      (∑ a ∈ Icc 1 (k + 1), (v321 (n - 1) (k + 2) (a - 1) : ℝ) * x ^ (k + 2 - a)) +
      (∑ a ∈ Icc 1 (k + 1), (v321 (n - 1) (k + 2) a : ℝ) * x ^ (k + 2 - a)) +
      (∑ a ∈ Icc 1 (k + 1), x ^ (k + 2 - a)) * (v321 (n - 1) (k + 2) (k + 2) : ℝ) := by
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun a ha ↦ ?_
    rw [v321_rec_lt hn (by omega) (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)]
    push_cast; ring
  rw [hsplit n, show k + 2 - 1 = k + 1 by omega, hsub, sum_Icc_pow_sub_eq hx1 k, ← hpred,
    v321RowPoly_at_zero (n := n - 1) (m := k + 2) (by omega),
    v321RowPoly_at_zero (n := n - 1) (m := k + 1) (by omega),
    hsplit (n - 1), v321_rec_diag hn (by omega), show k + 2 - 1 = k + 1 by omega]
  push_cast; field_simp; ring

/-- Bivariate distribution polynomial `ṽ_n(x, y) = ∑_{m=1}^n v_n(m; x) y^m`. -/
def v321DistPoly (n : ℕ) (x y : ℝ) : ℝ := ∑ m ∈ Icc 1 n, v321RowPoly n m x * y ^ m
theorem v321DistPoly_def (n : ℕ) (x y : ℝ) :
    v321DistPoly n x y = ∑ m ∈ Icc 1 n, v321RowPoly n m x * y ^ m := by
  unfold v321DistPoly; rfl
@[simp] theorem v321DistPoly_zero_left (x y : ℝ) : v321DistPoly 0 x y = 0 := by
  simp [v321DistPoly_def]
theorem v321DistPoly_one (x y : ℝ) : v321DistPoly 1 x y = y := by
  simp [v321DistPoly_def, v321RowPoly_one (le_refl 1)]
theorem v321DistPoly_two (x y : ℝ) : v321DistPoly 2 x y = y + y ^ 2 := by
  rw [v321DistPoly_def, show (2 : ℕ) = 1 + 1 from rfl, sum_Icc_succ_top (by omega)]
  simp [v321RowPoly_one (by omega : 1 ≤ 2), v321RowPoly_two_two]
theorem v321DistPoly_one_one {n : ℕ} (hn : 1 ≤ n) : v321DistPoly n 1 1 = (c12 3 2 1 n : ℝ) := by
  simp [v321DistPoly_def, v321RowPoly_def, c12_321_eq_sum_v321 hn]

private lemma sum_Icc_one_succ {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∀ M : ℕ, ∑ m ∈ Icc 1 (M + 1), f m = f 1 + ∑ j ∈ Icc 1 M, f (j + 1)
  | 0 => by simp
  | M + 1 => by
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1), sum_Icc_one_succ f M,
      sum_Icc_succ_top (by omega : 1 ≤ M + 1), add_assoc]

/-- Distribution-polynomial recurrence for `n ≥ 2` and `x ≠ 0, 1`. -/
theorem v321DistPoly_rec {n : ℕ} {x y : ℝ} (hn : 2 ≤ n) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    v321DistPoly n x y = (v321DistPoly (n - 1) x y - v321DistPoly (n - 1) 0 y) / x +
      v321DistPoly (n - 1) x y - v321DistPoly (n - 1) 0 y +
      1 / (1 - x) * (v321DistPoly (n - 1) 0 y - v321DistPoly (n - 1) 0 (x * y)) +
      y * v321DistPoly (n - 1) 0 y := by
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rcases eq_or_lt_of_le hn with rfl | _
  · simp only [show 2 - 1 = 1 by omega, v321DistPoly_two, v321DistPoly_one]; field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hext1 : ∀ z w : ℝ, v321DistPoly (k + 2) z w =
        w + ∑ j ∈ Icc 1 (k + 2), v321RowPoly (k + 2) (j + 1) z * w ^ (j + 1) := fun z w ↦ by
      rw [← show ∑ m ∈ Icc 1 (k + 3), v321RowPoly (k + 2) m z * w ^ m = v321DistPoly (k + 2) z w
          by rw [show k + 3 = (k + 2) + 1 from rfl, sum_Icc_succ_top (by omega),
            v321RowPoly_of_lt (by omega), zero_mul, add_zero, v321DistPoly_def],
        show k + 3 = (k + 2) + 1 from rfl, sum_Icc_one_succ, v321RowPoly_one (by omega),
        pow_one, one_mul]
    rw [show k + 3 - 1 = k + 2 by omega,
      show v321DistPoly (k + 3) x y =
        y + ∑ j ∈ Icc 1 (k + 2), v321RowPoly (k + 3) (j + 1) x * y ^ (j + 1) by
        rw [v321DistPoly_def, show k + 3 = (k + 2) + 1 from rfl, sum_Icc_one_succ,
          v321RowPoly_one (by omega), pow_one, one_mul],
      show y * v321DistPoly (k + 2) 0 y =
        ∑ j ∈ Icc 1 (k + 2), v321RowPoly (k + 2) j 0 * y ^ (j + 1) by
        rw [v321DistPoly_def, mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring,
      hext1 x y, hext1 0 y, hext1 0 (x * y)]
    set Rx : ℕ → ℝ := fun j ↦ v321RowPoly (k + 2) (j + 1) x * y ^ (j + 1)
    set R0 : ℕ → ℝ := fun j ↦ v321RowPoly (k + 2) (j + 1) 0 * y ^ (j + 1)
    set Rxy : ℕ → ℝ := fun j ↦ v321RowPoly (k + 2) (j + 1) 0 * (x * y) ^ (j + 1)
    set D : ℕ → ℝ := fun j ↦ v321RowPoly (k + 2) j 0 * y ^ (j + 1)
    have hsum : ∑ j ∈ Icc 1 (k + 2), v321RowPoly (k + 3) (j + 1) x * y ^ (j + 1) =
        ((∑ j ∈ Icc 1 (k + 2), Rx j) - ∑ j ∈ Icc 1 (k + 2), R0 j) / x +
        ((∑ j ∈ Icc 1 (k + 2), Rx j) - ∑ j ∈ Icc 1 (k + 2), R0 j) +
        1 / (1 - x) * ((∑ j ∈ Icc 1 (k + 2), R0 j) - ∑ j ∈ Icc 1 (k + 2), Rxy j) +
        ∑ j ∈ Icc 1 (k + 2), D j := by
      rw [div_eq_mul_inv, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_; have hj1 := (mem_Icc.mp hj).1
      rw [v321RowPoly_rec (n := k + 3) (m := j + 1) (by omega) (by omega) hx0 hx1]
      simp only [Rx, R0, Rxy, D, show k + 3 - 1 = k + 2 by omega, Nat.add_sub_cancel, mul_pow]
      field_simp; ring
    rw [hsum]; field_simp; ring

/-- Bivariate generating function `v(t; x, y) = ∑_{n ≥ 1} ṽ_n(x, y) t^n`. -/
noncomputable def v321Bivar (t x y : ℝ) : ℝ := ∑' n : ℕ, v321DistPoly n x y * t ^ n
theorem v321Bivar_def (t x y : ℝ) :
    v321Bivar t x y = ∑' n : ℕ, v321DistPoly n x y * t ^ n := by
  unfold v321Bivar; rfl

private lemma abs_v321DistPoly_mul_pow_le (n : ℕ) (t x y : ℝ) (hn : 1 ≤ n) :
    |v321DistPoly n x y * t ^ n| ≤ (4 * max 1 |x| * max 1 |y| * |t|) ^ n := by
  set X := max (1 : ℝ) |x|; set Y := max (1 : ℝ) |y|
  have hX0 : 0 ≤ X := zero_le_one.trans (le_max_left 1 |x|)
  have hY0 : 0 ≤ Y := zero_le_one.trans (le_max_left 1 |y|)
  rw [abs_mul, abs_pow, mul_pow, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) n)
  rw [v321DistPoly_def]; refine (abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ m ∈ Icc 1 n, |v321RowPoly n m x * y ^ m| ≤
      (∑ a ∈ Icc 1 m, (v321 n m a : ℝ)) * (X ^ n * Y ^ n) := fun m hm ↦ by
    have hmn := (mem_Icc.mp hm).2; rw [abs_mul, abs_pow, v321RowPoly_def]
    have hym := (pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) m).trans
      (pow_le_pow_right₀ (le_max_left 1 |y|) hmn)
    have hsum_x : |∑ a ∈ Icc 1 m, (v321 n m a : ℝ) * x ^ (m - a)| ≤
        (∑ a ∈ Icc 1 m, (v321 n m a : ℝ)) * X ^ n := by
      rw [sum_mul]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg x) (le_max_right 1 |x|)
        (m - a)).trans (pow_le_pow_right₀ (le_max_left 1 |x|) (by omega))) (Nat.cast_nonneg _)
    exact (mul_le_mul hsum_x hym (pow_nonneg (abs_nonneg y) m) (mul_nonneg
      (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hX0 n))).trans_eq (mul_assoc _ _ _)
  refine (sum_le_sum hrow).trans ?_; rw [← sum_mul, ← mul_assoc]
  rw [show (∑ m ∈ Icc 1 n, ∑ a ∈ Icc 1 m, (v321 n m a : ℝ)) = (c12 3 2 1 n : ℝ) by
    rw [c12_321_eq_sum_v321 hn]; push_cast; rfl]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast c12_le_four_pow 3 2 1 n) (pow_nonneg hX0 n)) (pow_nonneg hY0 n)

theorem summable_v321Bivar {t x y : ℝ} (ht : 4 * max 1 |x| * max 1 |y| * |t| < 1) :
    Summable fun n : ℕ ↦ ‖v321DistPoly n x y * t ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) ht)
  cases n with | zero => simp [pow_zero] | succ k =>
    simpa [Real.norm_eq_abs] using abs_v321DistPoly_mul_pow_le (k + 1) t x y (by omega)

private lemma abs_v321Bivar_le {t x y : ℝ} (ht : 4 * max 1 |x| * max 1 |y| * |t| ≤ 1 / 2) :
    |v321Bivar t x y| ≤ 1 := by
  set q := 4 * max 1 |x| * max 1 |y| * |t|; have hq0 : 0 ≤ q := by positivity
  have hs := summable_v321Bivar (x := x) (y := y) (t := t) (by linarith)
  rw [v321Bivar_def, ← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [(hs.sum_add_tsum_nat_add 1).symm]
  simp only [range_one, sum_singleton, v321DistPoly_zero_left, zero_mul, norm_zero, zero_add]
  have hle : (∑' k : ℕ, ‖v321DistPoly (k + 1) x y * t ^ (k + 1)‖) ≤ ∑' k : ℕ, q ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun k ↦ by
      simpa [Real.norm_eq_abs] using abs_v321DistPoly_mul_pow_le (k + 1) t x y (by omega))
      ((summable_geometric_of_lt_one hq0 (by linarith)).comp_injective (add_left_injective 1))
  have hts : (∑' k : ℕ, q ^ (k + 1)) = q * (1 - q)⁻¹ := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [← inv_inv (2 : ℝ)]; exact inv_anti₀ (by norm_num) (by linarith)
  nlinarith [hts]

/-- Bivariate functional equation for `v(t; x, y)`. -/
theorem v321Bivar_func_eq {t x y : ℝ}
    (ht : 4 * max 1 |x| * max 1 |y| * |t| < 1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    v321Bivar t x y = y * t + t / x * (v321Bivar t x y - v321Bivar t 0 y) +
      t * v321Bivar t x y - t * v321Bivar t 0 y +
      t / (1 - x) * (v321Bivar t 0 y - v321Bivar t 0 (x * y)) + y * t * v321Bivar t 0 y := by
  have h0y : 4 * max 1 |0| * max 1 |y| * |t| < 1 := lt_of_le_of_lt (by
    rw [show max (1 : ℝ) |0| = 1 by simp]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (1 : ℝ) |x|])
        (zero_le_one.trans (le_max_left 1 |y|))) (abs_nonneg t)) ht
  have h0xy : 4 * max 1 |0| * max 1 |x * y| * |t| < 1 := by
    have hxy : max 1 |x * y| ≤ max 1 |x| * max 1 |y| := max_le
      (by nlinarith [le_max_left (1 : ℝ) |x|, le_max_left (1 : ℝ) |y|])
      (by
        rw [abs_mul]
        exact mul_le_mul (le_max_right 1 |x|) (le_max_right 1 |y|)
          (abs_nonneg y) (zero_le_one.trans (le_max_left 1 |x|)))
    rw [show max (1 : ℝ) |0| = 1 by simp, mul_one]
    have h1 := mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg t); linarith
  have s_xy := (summable_v321Bivar ht).of_norm; have s_0y := (summable_v321Bivar h0y).of_norm
  have s_0xy := (summable_v321Bivar h0xy).of_norm
  have hshift : ∀ z w : ℝ, Summable (fun n : ℕ ↦ v321DistPoly n z w * t ^ n) →
      Summable (fun k : ℕ ↦ v321DistPoly (k + 1) z w * t ^ (k + 2)) ∧
      (∑' k : ℕ, v321DistPoly (k + 1) z w * t ^ (k + 2)) = t * v321Bivar t z w := fun z w hs ↦
    ⟨(((summable_nat_add_iff 1).mpr hs).mul_left t).congr fun k ↦ by rw [pow_succ]; ring, by
      have h1 : v321Bivar t z w = ∑' k : ℕ, v321DistPoly (k + 1) z w * t ^ (k + 1) := by
        rw [v321Bivar_def, (hs.sum_add_tsum_nat_add 1).symm]; simp
      rw [h1, ← tsum_mul_left]; congr 1; ext k; rw [pow_succ]; ring⟩
  obtain ⟨hs1_xy, hsh_xy⟩ := hshift x y s_xy; obtain ⟨hs1_0y, hsh_0y⟩ := hshift 0 y s_0y
  obtain ⟨hs1_0xy, hsh_0xy⟩ := hshift 0 (x * y) s_0xy
  conv_lhs => rw [v321Bivar_def, (s_xy.sum_add_tsum_nat_add 2).symm]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, v321DistPoly_zero_left, zero_mul,
    v321DistPoly_one, pow_one]
  rw [show (fun k : ℕ ↦ v321DistPoly (k + 2) x y * t ^ (k + 2)) = fun k : ℕ ↦
      (1 / x) * (v321DistPoly (k + 1) x y * t ^ (k + 2) - v321DistPoly (k + 1) 0 y * t ^ (k + 2))
      + (v321DistPoly (k + 1) x y * t ^ (k + 2) - v321DistPoly (k + 1) 0 y * t ^ (k + 2)) +
      (1 / (1 - x)) * (v321DistPoly (k + 1) 0 y * t ^ (k + 2) -
        v321DistPoly (k + 1) 0 (x * y) * t ^ (k + 2)) +
      y * (v321DistPoly (k + 1) 0 y * t ^ (k + 2)) from funext fun k ↦ by
    rw [v321DistPoly_rec (n := k + 2) (by omega) hx0 hx1, show k + 2 - 1 = k + 1 by omega]; ring]
  have hA := (hs1_xy.sub hs1_0y).mul_left (1 / x); have hB := hs1_xy.sub hs1_0y
  have hC := (hs1_0y.sub hs1_0xy).mul_left (1 / (1 - x)); have hD := hs1_0y.mul_left y
  rw [((hA.add hB).add hC).tsum_add hD, (hA.add hB).tsum_add hC, hA.tsum_add hB, tsum_mul_left,
    hs1_xy.tsum_sub hs1_0y, tsum_mul_left, hs1_0y.tsum_sub hs1_0xy, tsum_mul_left,
    hsh_xy, hsh_0y, hsh_0xy]; ring

/-- Kernel equation for `v(t; 0, y)` obtained by substituting `x = t / (1 - t)`. -/
theorem v321Bivar_kernel_eq {t y : ℝ} (ht : |t| < 1 / 16) (hy : |y| ≤ 4) :
    v321Bivar t 0 y =
      y * t * (1 - 2 * t) / (1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t)) -
      t * (1 - t) / (1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t)) *
        v321Bivar t 0 (y * t / (1 - t)) := by
  have h1mt_pos : 0 < 1 - t := by linarith [abs_lt.mp ht]
  have h1mt := h1mt_pos.ne'; have h1m2t : 1 - 2 * t ≠ 0 := by linarith [abs_lt.mp ht]
  have hden_pos : 0 < 1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t) := by
    have h1 : |1 - 2 * t| ≤ 9 / 8 := by rw [abs_le]; constructor <;> linarith [abs_lt.mp ht]
    have hp : |y * t * (1 - 2 * t)| ≤ 4 * (1 / 16) * (9 / 8) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hy ht.le (abs_nonneg t) (by norm_num))
        h1 (abs_nonneg _) (by norm_num)
    nlinarith [le_abs_self (y * t * (1 - 2 * t)), sq_nonneg t, abs_lt.mp ht]
  by_cases ht0 : t = 0
  · subst ht0; rw [v321Bivar_def]
    simp_rw [show ∀ n : ℕ, v321DistPoly n 0 y * (0 : ℝ) ^ n = 0 from fun n ↦ by cases n <;> simp]
    simp [hasSum_zero.tsum_eq]
  · set x := t / (1 - t)
    have hx_abs : |x| ≤ 1 := by
      rw [abs_div, abs_of_pos h1mt_pos, div_le_one h1mt_pos]; linarith [abs_lt.mp ht]
    have hdom : 4 * max 1 |x| * max 1 |y| * |t| < 1 := by
      rw [max_eq_left hx_abs]; have := max_le (by norm_num : (1 : ℝ) ≤ 4) hy
      nlinarith [abs_nonneg t]
    have hfe := v321Bivar_func_eq hdom (div_ne_zero ht0 h1mt)
      (fun h ↦ h1m2t (by have := (div_eq_iff h1mt).mp h; linarith))
    rw [show t / x = 1 - t by simp only [x]; field_simp [ht0, h1mt],
      show t / (1 - x) = t * (1 - t) / (1 - 2 * t) by
        simp only [x]; field_simp [h1mt, h1m2t]; ring,
      show x * y = y * t / (1 - t) by simp only [x]; ring] at hfe
    set V1 := v321Bivar t 0 (y * t / (1 - t))
    have hclear := congr_arg ((1 - 2 * t) * ·) hfe; field_simp [h1m2t] at hclear
    rw [show y * t * (1 - 2 * t) / (1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t)) -
          t * (1 - t) / (1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t)) * V1 =
        (y * t * (1 - 2 * t) - t * (1 - t) * V1) / (1 - 3 * t + t ^ 2 - y * t * (1 - 2 * t))
          by ring, eq_div_iff hden_pos.ne']; linarith

/-- Convergent iterated kernel expansion for `v(t; 0, y)` on `|t| < 1 / 16` and `|y| ≤ 4`. -/
theorem hasSum_v321Bivar_zero {t y : ℝ} (ht : |t| < 1 / 16) (hy : |y| ≤ 4) :
    HasSum (fun i : ℕ ↦
      y * t * (1 - 2 * t) * ((-1 : ℝ) ^ i * t ^ (2 * i) /
        ∏ j ∈ range (i + 1),
          (1 - 3 * t + t ^ 2 - y * t ^ (j + 1) * (1 - 2 * t) / (1 - t) ^ j)))
      (v321Bivar t 0 y) := by
  let e : ℕ → ℝ := fun j ↦ 1 - 3 * t + t ^ 2 - y * t ^ (j + 1) * (1 - 2 * t) / (1 - t) ^ j
  let g : ℕ → ℝ := fun i ↦
    y * t * (1 - 2 * t) * ((-1 : ℝ) ^ i * t ^ (2 * i) / ∏ j ∈ range (i + 1), e j)
  let yk : ℕ → ℝ := fun k ↦ y * (t / (1 - t)) ^ k
  have h1mt_pos : 0 < 1 - t := by linarith [abs_lt.mp ht]
  have h1mt := h1mt_pos.ne'
  have hratio_le : |t / (1 - t)| ≤ 1 / 15 := by
    rw [abs_div, abs_of_pos h1mt_pos, div_le_iff₀ h1mt_pos]; linarith [abs_lt.mp ht]
  have hyk_le : ∀ k : ℕ, |yk k| ≤ 4 := fun k ↦ by
    have hp : |t / (1 - t)| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
    rw [abs_mul, abs_pow]; nlinarith [abs_nonneg y]
  have he_props : ∀ j : ℕ, e j ≠ 0 ∧ |(e j)⁻¹| ≤ 2 ∧ |-t * (1 - t) / e j| ≤ 1 / 2 := fun j ↦ by
    have he_yk : e j = 1 - 3 * t + t ^ 2 - yk j * t * (1 - 2 * t) := by
      simp only [e, yk, div_pow, pow_succ]; ring
    have h1 : |1 - 2 * t| ≤ 9 / 8 := by rw [abs_le]; constructor <;> linarith [abs_lt.mp ht]
    have hp : |yk j * t * (1 - 2 * t)| ≤ 4 * (1 / 16) * (9 / 8) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hyk_le j) ht.le (abs_nonneg t)
        (by norm_num)) h1 (abs_nonneg _) (by norm_num)
    have he_pos : (2 : ℝ)⁻¹ ≤ e j := by
      rw [he_yk]; nlinarith [le_abs_self (yk j * t * (1 - 2 * t)), sq_nonneg t, abs_lt.mp ht]
    have hinv_le : |(e j)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), ← inv_inv (2 : ℝ)]
      exact inv_anti₀ (by norm_num) he_pos
    refine ⟨by linarith, hinv_le, ?_⟩
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_neg, abs_of_pos h1mt_pos]
    have ht1 : |t| * (1 - t) ≤ (1 / 16) * (17 / 16) :=
      mul_le_mul ht.le (by linarith [abs_lt.mp ht]) h1mt_pos.le (by norm_num)
    linarith [mul_le_mul ht1 hinv_le (abs_nonneg _) (by norm_num)]
  have hprod_step : ∀ N : ℕ, ∏ j ∈ range N, (-t * (1 - t) / e j) =
      (-1 : ℝ) ^ N * t ^ N * (1 - t) ^ N / ∏ j ∈ range N, e j := fun N ↦ by
    induction N with | zero => simp | succ k ih =>
      rw [prod_range_succ, prod_range_succ, ih, pow_succ (-1 : ℝ), pow_succ t, pow_succ (1 - t)]
      field_simp [(he_props k).1, prod_ne_zero_iff.mpr fun j _ ↦ (he_props j).1]
  have htel : ∀ N : ℕ, v321Bivar t 0 y = (∑ i ∈ range N, g i) +
      (∏ j ∈ range N, (-t * (1 - t) / e j)) * v321Bivar t 0 (yk N) := fun N ↦ by
    induction N with | zero => simp [yk] | succ k ih =>
      have hk_eq := v321Bivar_kernel_eq ht (hyk_le k)
      rw [show yk k * t / (1 - t) = yk (k + 1) by simp only [yk, pow_succ]; ring,
        show 1 - 3 * t + t ^ 2 - yk k * t * (1 - 2 * t) = e k by
          simp only [e, yk, div_pow, pow_succ]; ring] at hk_eq
      have hg_k : (∏ j ∈ range k, (-t * (1 - t) / e j)) *
            (yk k * t * (1 - 2 * t) / e k) = g k := by
        rw [hprod_step k]; simp only [g, yk, div_pow, prod_range_succ]
        field_simp [pow_ne_zero k h1mt, (he_props k).1,
          prod_ne_zero_iff.mpr fun j _ ↦ (he_props j).1]
        rw [show 2 * k = k + k by ring, pow_add t k k]; ring
      rw [ih, hk_eq, sum_range_succ, prod_range_succ, mul_sub, hg_k]; ring
  have hg_norm : Summable fun i : ℕ ↦ ‖g i‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 128 : ℝ) < 1)).mul_left 2)
    rw [Real.norm_eq_abs]; simp only [g, div_eq_mul_inv, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have h1 : |1 - 2 * t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_lt.mp ht]
    have hfront : |y| * |t| * |1 - 2 * t| ≤ 1 := by
      have := mul_le_mul (mul_le_mul hy ht.le (abs_nonneg t) (by norm_num)) h1
        (abs_nonneg _) (by norm_num)
      linarith
    have ht2 : |t| ^ (2 * i) ≤ (1 / 256 : ℝ) ^ i := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg |t|) (by nlinarith [abs_nonneg t]) i
    have hinv_prod : |(∏ j ∈ range (i + 1), e j)⁻¹| ≤ 2 ^ (i + 1) := by
      rw [← prod_inv_distrib, abs_prod]
      exact (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (g := fun _ ↦ (2 : ℝ))
        fun j _ ↦ (he_props j).2.1).trans_eq (by simp)
    exact (mul_le_mul hfront (mul_le_mul ht2 hinv_prod (abs_nonneg _) (by positivity))
      (by positivity) zero_le_one).trans_eq (by
        rw [one_mul, pow_succ 2 i, ← mul_assoc, ← mul_pow, mul_comm _ 2]; norm_num)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hg_norm]
  have hrem_zero : Filter.Tendsto
      (fun N : ℕ ↦ (∏ j ∈ range N, (-t * (1 - t) / e j)) * v321Bivar t 0 (yk N))
      Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)))
    rw [Real.norm_eq_abs, abs_mul, abs_prod]
    have hp : ∏ j ∈ range (N + 1), |-t * (1 - t) / e j| ≤ (1 / 2 : ℝ) ^ (N + 1) :=
      (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (g := fun _ ↦ (1 / 2 : ℝ))
        fun j _ ↦ (he_props j).2.2).trans_eq (by simp)
    have hyk1 : |yk (N + 1)| ≤ 1 := by
      simp only [yk, pow_succ, abs_mul, abs_pow]
      have hp1 : |t / (1 - t)| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
      have h1 : |y| * |t / (1 - t)| ≤ 4 * (1 / 15) :=
        mul_le_mul hy hratio_le (abs_nonneg _) (by norm_num)
      nlinarith [pow_nonneg (abs_nonneg (t / (1 - t))) N]
    have hub : |v321Bivar t 0 (yk (N + 1))| ≤ 1 := abs_v321Bivar_le (by
      rw [show max (1 : ℝ) |0| = 1 by simp, max_eq_left hyk1]; linarith)
    exact (mul_le_mul hp hub (abs_nonneg _)
      (pow_nonneg (by norm_num) (N + 1))).trans_eq (mul_one _)
  have hconv := tendsto_const_nhds (x := v321Bivar t 0 y).sub hrem_zero
  rw [sub_zero] at hconv; exact hconv.congr fun N ↦ by linarith [htel N]

/-- Explicit series representation of `v(t; x, y)` on `|t| < 1 / 16`, `|x| ≤ 2`, `|y| ≤ 2`
away from `x = 1` and `x - t - x * t = 0`. -/
theorem v321Bivar_explicit_eq {t x y : ℝ}
    (ht : |t| < 1 / 16) (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hx1 : x ≠ 1) (hker : x - t - x * t ≠ 0) :
    v321Bivar t x y =
      x * y * t / (x - t - x * t) -
      y * t ^ 2 * (1 - 2 * t) * ((1 - x) * (1 - x * y) - x ^ 2) / ((1 - x) * (x - t - x * t)) *
        (∑' i : ℕ, (-1 : ℝ) ^ i * t ^ (2 * i) /
          ∏ j ∈ range (i + 1),
            (1 - 3 * t + t ^ 2 - y * t ^ (j + 1) * (1 - 2 * t) / (1 - t) ^ j)) -
      x ^ 2 * y * t ^ 2 * (1 - 2 * t) / ((1 - x) * (x - t - x * t)) *
        (∑' i : ℕ, (-1 : ℝ) ^ i * t ^ (2 * i) /
          ∏ j ∈ range (i + 1),
            (1 - 3 * t + t ^ 2 - x * y * t ^ (j + 1) * (1 - 2 * t) / (1 - t) ^ j)) := by
  have hv_sum : ∀ z : ℝ, |z| ≤ 4 → v321Bivar t 0 z = z * t * (1 - 2 * t) *
      ∑' i : ℕ, (-1 : ℝ) ^ i * t ^ (2 * i) / ∏ j ∈ range (i + 1),
        (1 - 3 * t + t ^ 2 - z * t ^ (j + 1) * (1 - 2 * t) / (1 - t) ^ j) := fun z hz ↦ by
    rw [← tsum_mul_left]; exact (hasSum_v321Bivar_zero ht hz).tsum_eq.symm
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hsolve : v321Bivar t x y =
      x * y * t / (x - t - x * t) -
      t * ((1 - x) * (1 - x * y) - x ^ 2) / ((1 - x) * (x - t - x * t)) * v321Bivar t 0 y -
      x * t / ((1 - x) * (x - t - x * t)) * v321Bivar t 0 (x * y) := by
    by_cases hx0 : x = 0
    · subst hx0; have ht0 : t ≠ 0 := fun h ↦ hker (by simp [h]); field_simp [ht0]; ring
    · have hprod : max 1 |x| * max 1 |y| ≤ 4 :=
        (mul_le_mul (max_le (by norm_num) hx) (max_le (by norm_num) hy) (by positivity)
          (by norm_num)).trans_eq (by norm_num)
      have hlt : 4 * max 1 |x| * max 1 |y| * |t| < 1 := by
        have hpos : 0 < max (1 : ℝ) |x| * max 1 |y| := by positivity
        have := mul_lt_mul_of_pos_left ht hpos; nlinarith
      have hclear := congr_arg ((x * (1 - x)) * ·) (v321Bivar_func_eq hlt hx0 hx1)
      field_simp [hx0, h1mx] at hclear
      have hlin : (1 - x) * (x - t - x * t) * v321Bivar t x y =
          x * y * t * (1 - x) - t * ((1 - x) * (1 - x * y) - x ^ 2) * v321Bivar t 0 y -
          x * t * v321Bivar t 0 (x * y) := by linarith
      apply mul_left_cancel₀ (mul_ne_zero h1mx hker); rw [hlin]; field_simp [h1mx, hker]
  rw [hsolve, hv_sum y (by linarith),
    hv_sum (x * y) (by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y])]; ring

end Papers.arxiv_2405_12435
