module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, John Urschel, "On the
   Frobenius norm of the inverse of a non-negative matrix", arXiv:2409.04354 (v1),
   https://arxiv.org/abs/2409.04354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_04354.EvenStructure

import Mathlib.Tactic.Positivity

/-!
# Large Even-Dimension Row Selection and Binary Submatrix Reduction (`arXiv:2409.04354`)

Formalization under standard Lean axioms of the first two reduction steps in Section 3 of Elsa
Frankel and John Urschel, *On the Frobenius Norm of the Inverse of a Non-Negative Matrix*
(`arXiv:2409.04354v1`). Given an even-dimensional nonnegative nonsingular
matrix `B` with `‖B‖_max ≤ 1` and `‖B⁻¹‖_F ≤ 2n / (n + 1)`:

1. When `3 ≤ t` and `2 * t ≤ n`, rounding `B` entrywise to `C = round(B)` produces at least
   `t + 1` rows whose rounded row sum equals `n / 2`, whose `H(B)` column `L²` norm squared is
   strictly below `(4 * (n - t))⁻¹`, whose `L¹` rounding error is strictly below
   `(4 * (n - t) - 2)⁻¹`, and whose row-sum deviation `drnovsekRowDev B` has absolute value at
   most `(2 * (n - 2))⁻¹ + (4 * (n - t) - 2)⁻¹`.
2. When `4 ≤ t` and `4 * t ≤ n`, restricting `C` to those `t + 1` rows and pairing with
   `(-1) ^ (n / 2 + 1)` times the last selected column of `H(B)` yields a `{0, 1}`-matrix `C_hat`
   satisfying `C_hat * C_hatᵀ = ⌈n / 4⌉ • 1 + ⌊n / 4⌋ • vecMulVec 1 1` and a small-norm vector `y`
   whose image `C_hat *ᵥ y` concentrates near `1 / 4` on the first `t` coordinates and near `0` on
   the last coordinate.

## Main declarations

* `exists_good_rows_of_even_ge_two_mul`: existence of `t + 1` well-behaved rows of `B` and
  `C = round(B)` for even `n ≥ 2 * t` with `3 ≤ t`.
* `exists_binary_submatrix_and_vec_of_even_ge_four_mul`: existence of the `{0, 1}`
  `(t + 1) × n` submatrix `C_hat` and vector `y : Fin n → ℝ` for even `n ≥ 4 * t` with `4 ≤ t`.

## Source correspondence

* `arXiv:2409.04354v1`:
  - Section 3, Lemma 3.1 (lines 233--253):
    `exists_good_rows_of_even_ge_two_mul`. Note two benign strengthenings established by the
    source proof itself and used directly in Lemma 3.2: the `L¹` rounding bound is proved in
    its strict form `< (4 * (n - t) - 2)⁻¹` (which immediately implies `≤`), and the row-deviation
    bound is proved on `|drnovsekRowDev B (idx k)|` (strictly stronger than the upper bound on
    `drnovsekRowDev B (idx k)` printed in the statement and used via `\max_i |r_i|` at line 268).
  - Section 3, Lemma 3.2 (lines 255--293):
    `exists_binary_submatrix_and_vec_of_even_ge_four_mul`.
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Row-selection and rounding helpers -/

section GoodRows

private noncomputable def roundMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (round (B i j) : ℝ)

private lemma eq_of_intCast_abs_sub_lt_one {a b : ℤ} (h : |(a : ℝ) - (b : ℝ)| < 1) :
    (a : ℝ) = (b : ℝ) := by
  have hlt := abs_sub_lt_iff.mp h
  have h1 : (a : ℝ) < ((b + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2 : ((b - 1 : ℤ) : ℝ) < (a : ℝ) := by push_cast; linarith
  have hab : a = b := by
    have h1Z := Int.cast_lt.mp h1
    have h2Z := Int.cast_lt.mp h2
    omega
  rw [hab]

private lemma entry_bounds_of_nonneg_maxNorm_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1) (i j : Fin n) :
    0 ≤ B i j ∧ B i j ≤ 1 :=
  ⟨hB_nn i j,
    (le_abs_self (B i j)).trans ((Matrix.abs_apply_le_maxNorm B i j).trans hB_max)⟩

private lemma round_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((round x : ℝ) = 0 ∨ (round x : ℝ) = 1) ∧
      |x - (round x : ℝ)| ≤ 1 / 2 ∧
      x * (1 - x) = |x - (round x : ℝ)| * (1 - |x - (round x : ℝ)|) := by
  rcases lt_or_ge x (1 / 2) with hlt | hge
  · have hr : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith, hlt⟩
    rw [hr, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
    exact ⟨Or.inl rfl, hlt.le, rfl⟩
  · have hr : round x = 1 := round_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hr, Int.cast_one, abs_of_nonpos (show x - 1 ≤ 0 by linarith)]
    refine ⟨Or.inr rfl, by linarith, by ring⟩

private lemma roundMatrix_bin_and_abs {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1) (i j : Fin n) :
    (roundMatrix B i j = 0 ∨ roundMatrix B i j = 1) ∧ |roundMatrix B i j| ≤ 1 := by
  obtain ⟨h0, h1⟩ := entry_bounds_of_nonneg_maxNorm_le_one hB_nn hB_max i j
  have hbin : roundMatrix B i j = 0 ∨ roundMatrix B i j = 1 := (round_unit_interval h0 h1).1
  refine ⟨hbin, ?_⟩
  rcases hbin with h | h <;> simp [h]

private lemma sum_abs_sub_round_lt {n : ℕ} {s : ℝ} (hs : 3 ≤ s) {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hsum : ∑ j : Fin n, x j * (1 - x j) < (4 * s)⁻¹) :
    ∑ j : Fin n, |x j - (round (x j) : ℝ)| < (4 * s - 2)⁻¹ := by
  set d : Fin n → ℝ := fun j ↦ |x j - (round (x j) : ℝ)|
  have hd_prop : ∀ j : Fin n,
      0 ≤ d j ∧ d j ≤ 1 / 2 ∧ x j * (1 - x j) = d j * (1 - d j) := fun j ↦ by
    obtain ⟨_, hhalf, hid⟩ := round_unit_interval (hx j).1 (hx j).2
    exact ⟨abs_nonneg _, hhalf, hid⟩
  have hsum_coarse : ∑ j : Fin n, d j < (2 * s)⁻¹ := by
    have hle : ∑ j : Fin n, d j ≤ 2 * ∑ j : Fin n, x j * (1 - x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        obtain ⟨hd0, hd12, hid⟩ := hd_prop j
        nlinarith
    have h2 : 2 * (4 * s)⁻¹ = (2 * s)⁻¹ := by
      have hs_ne : s ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hd_le_inv : ∀ j : Fin n, d j ≤ (2 * s)⁻¹ := fun j ↦
    (Finset.single_le_sum (fun k _ ↦ (hd_prop k).1) (Finset.mem_univ j)).trans hsum_coarse.le
  have hboot : (1 - (2 * s)⁻¹) * ∑ j : Fin n, d j < (4 * s)⁻¹ := by
    have hle : (1 - (2 * s)⁻¹) * ∑ j : Fin n, d j ≤ ∑ j : Fin n, x j * (1 - x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hd0, _, hid⟩ := hd_prop j
      calc
        (1 - (2 * s)⁻¹) * d j
          ≤ (1 - d j) * d j := mul_le_mul_of_nonneg_right (by linarith [hd_le_inv j]) hd0
        _ = x j * (1 - x j) := by rw [hid]; ring
    exact hle.trans_lt hsum
  have hs_pos : 0 < 4 * s := by linarith
  have hs2_pos : 0 < 4 * s - 2 := by linarith
  have hmul : (4 * s - 2) * ∑ j : Fin n, d j < 1 := by
    have hs_ne : s ≠ 0 := by linarith
    have hm := mul_lt_mul_of_pos_left hboot hs_pos
    have hl : 4 * s * ((1 - (2 * s)⁻¹) * ∑ j : Fin n, d j) = (4 * s - 2) * ∑ j : Fin n, d j := by
      field_simp; ring
    have hr : 4 * s * (4 * s)⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
    linarith
  have hm2 := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hs2_pos)
  rwa [← mul_assoc, inv_mul_cancel₀ hs2_pos.ne', one_mul, mul_one] at hm2

private noncomputable def drnovsekRowScore {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  (4 / (n : ℝ)) * drnovsekRowDev B i ^ 2 +
    (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
      (∑ j : Fin n, B i j * (1 - B i j)) +
    (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
      (∑ j : Fin n, drnovsekH B j i ^ 2)

private lemma drnovsekRowScore_nonneg {n : ℕ} (hn_gt : 2 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1) (i : Fin n) :
    0 ≤ drnovsekRowScore B i := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hbin_nn : 0 ≤ ∑ j : Fin n, B i j * (1 - B i j) := Finset.sum_nonneg fun j _ ↦ by
    obtain ⟨h0, h1⟩ := entry_bounds_of_nonneg_maxNorm_le_one hB_nn hB_max i j
    exact mul_nonneg h0 (sub_nonneg.mpr h1)
  have hH_nn : 0 ≤ ∑ j : Fin n, drnovsekH B j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only [drnovsekRowScore]
  positivity

private lemma sum_drnovsekRowScore_lt_one {n : ℕ} (hn6 : 6 ≤ n) (hn_even : Even n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1) (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    ∑ i : Fin n, drnovsekRowScore B i < 1 := by
  have hn_gt : 2 < n := by omega
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn_add1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  obtain ⟨_, _, hprop1, hprop2, _⟩ :=
    drnovsek_even_properties n hn_gt hn_even B hB_nn hB_unit hB_max hB_inv
  rw [EuclideanSpace.real_norm_sq_eq] at hprop1
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm] at hprop2
  have hsum_eq :
      ∑ i : Fin n, drnovsekRowScore B i =
        (4 / (n : ℝ)) * (∑ i : Fin n, drnovsekRowDev B i ^ 2) +
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
            (∑ i : Fin n, ∑ j : Fin n, B i j * (1 - B i j)) +
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
            (∑ i : Fin n, ∑ j : Fin n, drnovsekH B j i ^ 2) := by
    simp only [drnovsekRowScore, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp1_scaled :
      (4 / (n : ℝ)) * (∑ i : Fin n, drnovsekRowDev B i ^ 2) +
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
            (∑ i : Fin n, ∑ j : Fin n, B i j * (1 - B i j)) =
        drnovsekGap B + 1 / ((n : ℝ) - 2) ^ 2 := by
    have hm := congrArg ((4 / (n : ℝ)) * ·) hprop1
    dsimp only at hm
    have hl : (4 / (n : ℝ)) *
        ((∑ i : Fin n, drnovsekRowDev B i ^ 2) +
          ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) * ∑ i : Fin n, ∑ j : Fin n, B i j * (1 - B i j)) =
        (4 / (n : ℝ)) * (∑ i : Fin n, drnovsekRowDev B i ^ 2) +
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
            (∑ i : Fin n, ∑ j : Fin n, B i j * (1 - B i j)) := by field_simp
    have hr : (4 / (n : ℝ)) *
        (drnovsekGap B * (n : ℝ) / 4 + (n : ℝ) / (4 * ((n : ℝ) - 2) ^ 2)) =
        drnovsekGap B + 1 / ((n : ℝ) - 2) ^ 2 := by field_simp
    linarith
  have hp2_scaled :
      (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
          (∑ i : Fin n, ∑ j : Fin n, drnovsekH B j i ^ 2) ≤
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          drnovsekGap B := by
    have hm := mul_le_mul_of_nonneg_left hprop2
      (show 0 ≤ 4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2)) by positivity)
    have hr : (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
        (((n : ℝ) * ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1) ^ 2)) *
          ((n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
            drnovsekGap B)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          drnovsekGap B := by field_simp
    linarith
  have hgap_id :
      1 - (1 / ((n : ℝ) - 2) ^ 2 +
          (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2)) =
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 4) + 2 * (n : ℝ) * ((n : ℝ) - 1) + 3) /
          (((n : ℝ) - 2) ^ 2 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
  have hgap_pos :
      0 < (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 4) + 2 * (n : ℝ) * ((n : ℝ) - 1) + 3) /
        (((n : ℝ) - 2) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    have hn4 : 0 < (n : ℝ) - 4 := by linarith
    positivity
  linarith

private lemma exists_embedding_of_sum_lt_one {n t : ℕ} (ht_pos : 0 < t) (hn_ge : 2 * t ≤ n)
    {f : Fin n → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : ∑ i : Fin n, f i < 1) :
    ∃ idx : Fin (t + 1) ↪ Fin n, ∀ k : Fin (t + 1), f (idx k) < ((n : ℝ) - t)⁻¹ := by
  classical
  have ht_lt : t < n := by omega
  have hs_pos : 0 < (n : ℝ) - t := by
    have hltR : (t : ℝ) < n := by exact_mod_cast ht_lt
    linarith
  let bad : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ((n : ℝ) - t)⁻¹ ≤ f i
  have hbad_mul : (bad.card : ℝ) * ((n : ℝ) - t)⁻¹ < 1 := by
    calc
      (bad.card : ℝ) * ((n : ℝ) - t)⁻¹
        = ∑ _i ∈ bad, ((n : ℝ) - t)⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, f i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, f i := Finset.sum_le_univ_sum_of_nonneg hf_nn
      _ < 1 := hf_sum
  have hbad_lt : bad.card < n - t := by
    refine Nat.cast_lt (α := ℝ).mp ?_
    rw [Nat.cast_sub ht_lt.le]
    have hm := mul_lt_mul_of_pos_right hbad_mul hs_pos
    rwa [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one, one_mul] at hm
  let good : Finset (Fin n) := Finset.univ \ bad
  have hgood_card : t + 1 ≤ good.card := by
    have hsub : good.card = n - bad.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let idx : Fin (t + 1) ↪ Fin n :=
    (Fin.castLEEmb hgood_card).trans (good.orderEmbOfFin rfl).toEmbedding
  refine ⟨idx, fun k ↦ ?_⟩
  have hmem : idx k ∈ good := Finset.orderEmbOfFin_mem good rfl (Fin.castLEEmb hgood_card k)
  have hnot_bad : idx k ∉ bad := (Finset.mem_sdiff.mp hmem).2
  exact lt_of_not_ge fun hle ↦ hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)

private lemma good_row_rounded_sum_and_dev {n t : ℕ} (ht_ge : 3 ≤ t) (hn_ge : 2 * t ≤ n)
    (hn_even : Even n) {B : Matrix (Fin n) (Fin n) ℝ} (i : Fin n)
    (hBC_lt : (∑ j : Fin n, |B i j - roundMatrix B i j|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_coarse : |drnovsekRowDev B i| < 71 / 100) :
    (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i = (n : ℝ) / 2 ∧
      |drnovsekRowDev B i| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹ := by
  have hn6 : 6 ≤ n := by omega
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hn_two_t : 2 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hshift_eq :
      ((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2)) - (n : ℝ) / 2 = (2 * ((n : ℝ) - 2))⁻¹ := by
    field_simp; ring
  have hC1_eq : (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i = (n : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := hn_even
    have hn_2m : (n : ℝ) = 2 * (m : ℝ) := by
      have hZ : (n : ℤ) = 2 * (m : ℤ) := by omega
      exact_mod_cast hZ
    let S_Z : ℤ := ∑ j : Fin n, round (B i j)
    have hC1_cast : (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i = (S_Z : ℝ) := by
      simp [roundMatrix, S_Z, Matrix.mulVec, dotProduct]
    have hm_cast : (n : ℝ) / 2 = ((m : ℤ) : ℝ) := by rw [hn_2m, Int.cast_natCast]; ring
    have hdecomp :
        (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i - (n : ℝ) / 2 =
          (∑ j : Fin n, (roundMatrix B i j - B i j)) +
            drnovsekRowDev B i + (2 * ((n : ℝ) - 2))⁻¹ := by
      have hCB : (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i - ∑ j : Fin n, B i j =
          ∑ j : Fin n, (roundMatrix B i j - B i j) := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
      rw [drnovsekRowDev_apply, ← hshift_eq]
      linarith
    have hCB_abs : |∑ j : Fin n, (roundMatrix B i j - B i j)| < (4 * ((n : ℝ) - t) - 2)⁻¹ := by
      calc
        |∑ j : Fin n, (roundMatrix B i j - B i j)|
          ≤ ∑ j : Fin n, |roundMatrix B i j - B i j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |B i j - roundMatrix B i j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
        _ < (4 * ((n : ℝ) - t) - 2)⁻¹ := hBC_lt
    have hinv1 : (4 * ((n : ℝ) - t) - 2)⁻¹ ≤ 1 / 10 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hinv2 : (2 * ((n : ℝ) - 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have habs_lt_one : |(S_Z : ℝ) - ((m : ℤ) : ℝ)| < 1 := by
      rw [← hC1_cast, ← hm_cast, hdecomp]
      have htri1 := abs_add_le (∑ j : Fin n, (roundMatrix B i j - B i j)) (drnovsekRowDev B i)
      have htri2 := abs_add_le
        ((∑ j : Fin n, (roundMatrix B i j - B i j)) + drnovsekRowDev B i) (2 * ((n : ℝ) - 2))⁻¹
      have hpos2 : |(2 * ((n : ℝ) - 2))⁻¹| = (2 * ((n : ℝ) - 2))⁻¹ := abs_of_pos (by positivity)
      linarith
    rw [hC1_cast, hm_cast, eq_of_intCast_abs_sub_lt_one habs_lt_one]
  refine ⟨hC1_eq, ?_⟩
  have hC_sum : ∑ j : Fin n, roundMatrix B i j = (n : ℝ) / 2 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using hC1_eq
  have hdev_id :
      drnovsekRowDev B i = (∑ j : Fin n, (B i j - roundMatrix B i j)) - (2 * ((n : ℝ) - 2))⁻¹ := by
    rw [drnovsekRowDev_apply, Finset.sum_sub_distrib, hC_sum]
    linarith [hshift_eq]
  rw [hdev_id]
  calc
    |(∑ j : Fin n, (B i j - roundMatrix B i j)) - (2 * ((n : ℝ) - 2))⁻¹|
      ≤ |∑ j : Fin n, (B i j - roundMatrix B i j)| + |(2 * ((n : ℝ) - 2))⁻¹| := abs_sub _ _
    _ ≤ (∑ j : Fin n, |B i j - roundMatrix B i j|) + (2 * ((n : ℝ) - 2))⁻¹ := by
        gcongr
        · exact Finset.abs_sum_le_sum_abs _ _
        · exact (abs_of_pos (by positivity)).le
    _ ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹ := by linarith

private lemma good_row_properties {n t : ℕ} (ht_ge : 3 ≤ t) (hn_ge : 2 * t ≤ n)
    (hn_even : Even n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1)
    (i : Fin n) (hscore : drnovsekRowScore B i < ((n : ℝ) - t)⁻¹) :
    (roundMatrix B *ᵥ (1 : Fin n → ℝ)) i = (n : ℝ) / 2 ∧
      (∑ j : Fin n, drnovsekH B j i ^ 2) < (4 * ((n : ℝ) - t))⁻¹ ∧
      (∑ j : Fin n, |B i j - roundMatrix B i j|) < (4 * ((n : ℝ) - t) - 2)⁻¹ ∧
      |drnovsekRowDev B i| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹ := by
  have hn6 : 6 ≤ n := by omega
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hn_two_t : 2 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hs3 : 3 ≤ (n : ℝ) - t := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hs_pos : 0 < (n : ℝ) - t := by linarith
  have hrow_bounds : ∀ j : Fin n, 0 ≤ B i j ∧ B i j ≤ 1 :=
    entry_bounds_of_nonneg_maxNorm_le_one hB_nn hB_max i
  have hbin_nn : 0 ≤ ∑ j : Fin n, B i j * (1 - B i j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrow_bounds j).1 (sub_nonneg.mpr (hrow_bounds j).2)
  have hH_nn : 0 ≤ ∑ j : Fin n, drnovsekH B j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoeff_ge : 4 ≤ 4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h0_nn : 0 ≤ (4 / (n : ℝ)) * drnovsekRowDev B i ^ 2 := by positivity
  have h1_nn : 0 ≤ (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
      (∑ j : Fin n, B i j * (1 - B i j)) := by positivity
  have h2_nn : 0 ≤ (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
      (∑ j : Fin n, drnovsekH B j i ^ 2) := by positivity
  dsimp only [drnovsekRowScore] at hscore
  have hquarter_inv : (1 / 4 : ℝ) * ((n : ℝ) - t)⁻¹ = (4 * ((n : ℝ) - t))⁻¹ := by field_simp
  have hH_lt : (∑ j : Fin n, drnovsekH B j i ^ 2) < (4 * ((n : ℝ) - t))⁻¹ := by
    have h4 : 4 * ∑ j : Fin n, drnovsekH B j i ^ 2 < ((n : ℝ) - t)⁻¹ := by
      linarith [mul_le_mul_of_nonneg_right hcoeff_ge hH_nn]
    linarith [mul_lt_mul_of_pos_left h4 (by norm_num : (0 : ℝ) < 1 / 4)]
  have hbin_lt : (∑ j : Fin n, B i j * (1 - B i j)) < (4 * ((n : ℝ) - t))⁻¹ := by
    have h4 : 4 * ∑ j : Fin n, B i j * (1 - B i j) < ((n : ℝ) - t)⁻¹ := by
      linarith [mul_le_mul_of_nonneg_right hcoeff_ge hbin_nn]
    linarith [mul_lt_mul_of_pos_left h4 (by norm_num : (0 : ℝ) < 1 / 4)]
  have hBC_lt : (∑ j : Fin n, |B i j - roundMatrix B i j|) < (4 * ((n : ℝ) - t) - 2)⁻¹ :=
    sum_abs_sub_round_lt hs3 hrow_bounds hbin_lt
  have hdev_abs_coarse : |drnovsekRowDev B i| < 71 / 100 := by
    have hdev_term : (4 / (n : ℝ)) * drnovsekRowDev B i ^ 2 < ((n : ℝ) - t)⁻¹ := by linarith
    have hm := mul_lt_mul_of_pos_left hdev_term (show 0 < (n : ℝ) / 4 by positivity)
    have hl : ((n : ℝ) / 4) * ((4 / (n : ℝ)) * drnovsekRowDev B i ^ 2) =
        drnovsekRowDev B i ^ 2 := by field_simp
    have hr : ((n : ℝ) / 4) * ((n : ℝ) - t)⁻¹ = (n : ℝ) / (4 * ((n : ℝ) - t)) := by field_simp
    have hquot_le : (n : ℝ) / (4 * ((n : ℝ) - t)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsq_71 : |drnovsekRowDev B i| ^ 2 < (71 / 100 : ℝ) ^ 2 := by
      rw [sq_abs]; linarith [show (1 / 2 : ℝ) < (71 / 100 : ℝ) ^ 2 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_71
  obtain ⟨hC1_eq, hdev_fine⟩ :=
    good_row_rounded_sum_and_dev ht_ge hn_ge hn_even i hBC_lt hdev_abs_coarse
  exact ⟨hC1_eq, hH_lt, hBC_lt, hdev_fine⟩

/-- For even `n ≥ 2 * t` with `3 ≤ t` and an `n × n` nonnegative nonsingular matrix `B` satisfying
`‖B‖_max ≤ 1` and `‖B⁻¹‖_F ≤ 2n / (n + 1)`, rounding `B` entrywise to `C = round(B)` admits `t + 1`
distinct row indices `idx : Fin (t + 1) ↪ Fin n` such that each selected row has rounded sum
`n / 2`, squared `L²` norm `< (4 * (n - t))⁻¹` on the corresponding column of `drnovsekH B`, `L¹`
rounding error `< (4 * (n - t) - 2)⁻¹`, and absolute row-sum deviation `|drnovsekRowDev B (idx k)|`
at most `(2 * (n - 2))⁻¹ + (4 * (n - t) - 2)⁻¹`. -/
theorem exists_good_rows_of_even_ge_two_mul
    (n t : ℕ) (ht_ge : 3 ≤ t) (hn_ge : 2 * t ≤ n) (hn_even : Even n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1)
    (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (round (B i j) : ℝ)
    ∃ idx : Fin (t + 1) ↪ Fin n, ∀ k : Fin (t + 1),
      (C *ᵥ (1 : Fin n → ℝ)) (idx k) = (n : ℝ) / 2 ∧
      (∑ j : Fin n, drnovsekH B j (idx k) ^ 2) < (4 * ((n : ℝ) - t))⁻¹ ∧
      (∑ j : Fin n, |B (idx k) j - C (idx k) j|) < (4 * ((n : ℝ) - t) - 2)⁻¹ ∧
      |drnovsekRowDev B (idx k)| ≤
        (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹ := by
  intro C
  have hn6 : 6 ≤ n := by omega
  have hn_gt : 2 < n := by omega
  have ht_pos : 0 < t := by omega
  obtain ⟨idx, hidx⟩ := exists_embedding_of_sum_lt_one ht_pos hn_ge
    (drnovsekRowScore_nonneg hn_gt hB_nn hB_max)
    (sum_drnovsekRowScore_lt_one hn6 hn_even hB_nn hB_unit hB_max hB_inv)
  exact ⟨idx, fun k ↦
    good_row_properties ht_ge hn_ge hn_even hB_nn hB_max (idx k) (hidx k)⟩

end GoodRows

/-! ### Binary submatrix and vector construction for `n ≥ 4 * t` -/

section BinarySubmatrix

private lemma abs_sum_mul_le_of_abs_le_one {n : ℕ} (u v : Fin n → ℝ) (hv : ∀ m, |v m| ≤ 1) :
    |∑ m : Fin n, u m * v m| ≤ ∑ m : Fin n, |u m| := by
  calc
    |∑ m : Fin n, u m * v m|
      ≤ ∑ m : Fin n, |u m * v m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin n, |u m| * |v m| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ m : Fin n, |u m| * 1 :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hv m) (abs_nonneg _)
    _ = ∑ m : Fin n, |u m| := by simp only [mul_one]

private lemma row_dev_bilinear_abs_le {n : ℕ} (hn_gt : 2 < n) {a b M : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hM : M ≤ 1) :
    |(((n : ℝ) - 1) / (2 * n)) * (a + b) + (((n : ℝ) - 2) / (n * (n - 1))) * (a * b)| ≤ M := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hM_nn : 0 ≤ M := (abs_nonneg a).trans ha
  have hab_sum : |a + b| ≤ 2 * M := (abs_add_le a b).trans (by linarith)
  have hab_mul : |a * b| ≤ M := by
    rw [abs_mul]
    calc
      |a| * |b| ≤ M * M := mul_le_mul ha hb (abs_nonneg b) hM_nn
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hM hM_nn
      _ = M := mul_one M
  have hc1 : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by positivity
  have hc2 : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
  have hcoeff_le :
      (((n : ℝ) - 1) / (2 * (n : ℝ))) * 2 +
        ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    have hid :
        1 - ((((n : ℝ) - 1) / (2 * (n : ℝ))) * 2 +
          ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) =
          1 / ((n : ℝ) * ((n : ℝ) - 1)) := by field_simp; ring
    have hpos : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    linarith
  calc
    |(((n : ℝ) - 1) / (2 * (n : ℝ))) * (a + b) +
        (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * (a * b)|
      ≤ |(((n : ℝ) - 1) / (2 * (n : ℝ))) * (a + b)| +
          |(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * (a * b)| := abs_add_le _ _
    _ = (((n : ℝ) - 1) / (2 * (n : ℝ))) * |a + b| +
          (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * |a * b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
    _ ≤ (((n : ℝ) - 1) / (2 * (n : ℝ))) * (2 * M) +
          (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * M := by gcongr
    _ = ((((n : ℝ) - 1) / (2 * (n : ℝ))) * 2 +
          ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * M := by ring
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hcoeff_le hM_nn
    _ = M := one_mul M

private lemma three_inv_sum_le_five_div_four {n t : ℕ} (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n) :
    (2 * ((n : ℝ) - t) - 1)⁻¹ + (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹ ≤
      5 / (4 * ((n : ℝ) - t)) := by
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hnR : 4 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  set s : ℝ := (n : ℝ) - t
  have hs12 : 12 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < 2 * s - 1 := by linarith
  have hs2_pos : 0 < s + 2 := by linarith
  have hmid : (2 * ((n : ℝ) - 2))⁻¹ ≤ (2 * (s + 2))⁻¹ :=
    inv_anti₀ (by positivity) (by dsimp only [s]; linarith)
  set u : ℝ := 2 * s - 1
  have hu_pos : 0 < u := hs1_pos
  suffices h : 1 / u + 1 / (2 * (s + 2)) + 1 / (2 * u) ≤ 5 / (4 * s) by
    have h4s2 : 4 * s - 2 = 2 * u := by dsimp only [u]; ring
    simp only [one_div] at h
    rw [h4s2]
    linarith
  have hdiff :
      5 / (4 * s) - (1 / u + 1 / (2 * (s + 2)) + 1 / (2 * u)) =
        (5 * u * (s + 2) - 6 * s * (s + 2) - 2 * s * u) / (4 * s * u * (s + 2)) := by
    field_simp
    ring
  have hnum_eq : 5 * u * (s + 2) - 6 * s * (s + 2) - 2 * s * u = 5 * (s - 2) := by
    dsimp only [u]; ring
  have hnn : 0 ≤ (5 * u * (s + 2) - 6 * s * (s + 2) - 2 * s * u) / (4 * s * u * (s + 2)) := by
    rw [hnum_eq]
    have hs2 : 0 ≤ s - 2 := by linarith
    positivity
  linarith

private lemma five_div_four_add_half_sqrt_lt {n t : ℕ} (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n) :
    5 / (4 * ((n : ℝ) - t)) + (1 / 2) * Real.sqrt ((n : ℝ) / ((n : ℝ) - t)) < 7 / 10 := by
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hnR : 4 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  set s : ℝ := (n : ℝ) - t
  have hs12 : 12 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hterm1 : 5 / (4 * s) ≤ 5 / 48 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hquot_le : (n : ℝ) / s ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num)]; dsimp only [s]; linarith
  have hsqrt_lt : Real.sqrt ((n : ℝ) / s) < 29 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [show (4 / 3 : ℝ) < (29 / 25 : ℝ) ^ 2 by norm_num]
  linarith

private lemma even_quarter_identities {n : ℕ} (hn_ge : 16 ≤ n) (hn_even : Even n) :
    (⌈(n : ℝ) / 4⌉ : ℝ) + (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 2 ∧
      ((n : ℝ) - 1) ^ 3 / (4 * n * (n - 2)) - (⌊(n : ℝ) / 4⌋ : ℝ) =
        (-1 : ℝ) ^ (n / 2 + 1) / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * n) ∧
      |((n : ℝ) - 1) ^ 3 / (4 * n * (n - 2)) - (⌊(n : ℝ) / 4⌋ : ℝ)| < 3 / 10 := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hcube :
      ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) =
        (n : ℝ) / 4 - 1 / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) := by
    field_simp; ring
  have hcf_and_pow :
      (⌈(n : ℝ) / 4⌉ : ℝ) + (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 2 ∧
        (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 4 - (1 + (-1 : ℝ) ^ (n / 2 + 1)) / 4 := by
    obtain ⟨m, rfl⟩ := hn_even
    rw [show (m + m) / 2 = m by omega]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hdiv4 : ((q + q + (q + q) : ℕ) : ℝ) / 4 = (q : ℝ) := by push_cast; ring
      rw [hdiv4, Odd.neg_one_pow ⟨q, by ring⟩]
      simp only [Int.ceil_natCast, Int.floor_natCast, Int.cast_natCast]
      constructor <;> push_cast <;> ring
    · have hdiv4 : ((2 * q + 1 + (2 * q + 1) : ℕ) : ℝ) / 4 = (q : ℝ) + 1 / 2 := by
        push_cast; ring
      have hcZ : ⌈(q : ℝ) + 1 / 2⌉ = (q : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hfZ : ⌊(q : ℝ) + 1 / 2⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hc : (⌈(q : ℝ) + 1 / 2⌉ : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hcZ
      have hf : (⌊(q : ℝ) + 1 / 2⌋ : ℝ) = (q : ℝ) := by exact_mod_cast hfZ
      rw [hdiv4, Even.neg_one_pow ⟨q + 1, by ring⟩, hc, hf]
      constructor <;> push_cast <;> ring
  obtain ⟨hcf, hfloor⟩ := hcf_and_pow
  have hexact :
      ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) - (⌊(n : ℝ) / 4⌋ : ℝ) =
        (-1 : ℝ) ^ (n / 2 + 1) / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) := by
    rw [hcube, hfloor]; ring
  refine ⟨hcf, hexact, ?_⟩
  rw [hexact]
  have hpow_abs : |(-1 : ℝ) ^ (n / 2 + 1) / 4| = 1 / 4 := by
    rw [abs_div, abs_neg_one_pow, abs_of_pos (by norm_num)]
  have hrem_nn : 0 ≤ ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  have hrem_lt : ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) < 1 / 20 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc
    |(-1 : ℝ) ^ (n / 2 + 1) / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ))|
      ≤ |(-1 : ℝ) ^ (n / 2 + 1) / 4| +
          |((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ))| := abs_add_le _ _
    _ = 1 / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) := by
        rw [hpow_abs, abs_of_nonneg hrem_nn]
    _ < 3 / 10 := by linarith

private noncomputable def drnovsekTargetEntry (n : ℕ) (i j : Fin n) : ℝ :=
  (if i = j then (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) else 0) +
    ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2))

private lemma drnovsekTargetEntry_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    drnovsekTargetEntry n i j = ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) := by
  simp [drnovsekTargetEntry, hij]

private lemma drnovsekTargetEntry_self {n : ℕ} (i : Fin n) :
    drnovsekTargetEntry n i i =
      (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) +
        ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) := by
  simp [drnovsekTargetEntry]

private noncomputable def drnovsekRowErr {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  (((n : ℝ) - 1) / (2 * (n : ℝ))) * (drnovsekRowDev B i + drnovsekRowDev B j) +
    (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * (drnovsekRowDev B i * drnovsekRowDev B j)

private lemma mul_transpose_add_drnovsekH_apply {n : ℕ} (hn_gt : 2 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_unit : IsUnit B)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1)
    (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) (hn_even : Even n) (i j : Fin n) :
    (B * (Bᵀ + drnovsekH B)) i j = drnovsekTargetEntry n i j + drnovsekRowErr B i j := by
  have hprod := (drnovsek_even_properties n hn_gt hn_even B hB_nn hB_unit hB_max hB_inv).2.2.2.2
  have hij := congrFun (congrFun hprod i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul,
    drnovsekTargetEntry, drnovsekRowErr] at hij ⊢
  linarith

private lemma base_perturbation_abs_lt {n t : ℕ} (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1)
    {i j : Fin n}
    (hBC_i : (∑ m : Fin n, |B i m - roundMatrix B i m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hBC_j : (∑ m : Fin n, |B j m - roundMatrix B j m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_i : |drnovsekRowDev B i| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_j : |drnovsekRowDev B j| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹) :
    |drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j -
        (B * (B - roundMatrix B)ᵀ) i j| < 5 / (4 * ((n : ℝ) - t)) := by
  have hn_gt : 2 < n := by omega
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hnR : 4 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  set M : ℝ := (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹
  have hM_le_one : M ≤ 1 := by
    have h1 : (2 * ((n : ℝ) - 2))⁻¹ ≤ 1 / 28 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have h2 : (4 * ((n : ℝ) - t) - 2)⁻¹ ≤ 1 / 46 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    dsimp only [M]; linarith
  have herr_le : |drnovsekRowErr B i j| ≤ M :=
    row_dev_bilinear_abs_le hn_gt hdev_i hdev_j hM_le_one
  have hterm1 : |((B - roundMatrix B) * (roundMatrix B)ᵀ) i j| < (4 * ((n : ℝ) - t) - 2)⁻¹ := by
    have hle := abs_sum_mul_le_of_abs_le_one (fun m ↦ B i m - roundMatrix B i m)
      (fun m ↦ roundMatrix B j m) fun m ↦ (roundMatrix_bin_and_abs hB_nn hB_max j m).2
    simpa only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply] using
      hle.trans_lt hBC_i
  have hterm2 : |(B * (B - roundMatrix B)ᵀ) i j| < (4 * ((n : ℝ) - t) - 2)⁻¹ := by
    have hle := abs_sum_mul_le_of_abs_le_one (fun m ↦ B j m - roundMatrix B j m)
      (fun m ↦ B i m) fun m ↦ (Matrix.abs_apply_le_maxNorm B i m).trans hB_max
    have hcomm : (B * (B - roundMatrix B)ᵀ) i j =
        ∑ m : Fin n, (B j m - roundMatrix B j m) * B i m := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    exact hle.trans_lt hBC_j
  have htwo_eq : 2 * (4 * ((n : ℝ) - t) - 2)⁻¹ = (2 * ((n : ℝ) - t) - 1)⁻¹ := by
    rw [show 4 * ((n : ℝ) - t) - 2 = 2 * (2 * ((n : ℝ) - t) - 1) by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  have hthree_le := three_inv_sum_le_five_div_four ht_ge hn_ge
  have htri1 := abs_sub (drnovsekRowErr B i j) (((B - roundMatrix B) * (roundMatrix B)ᵀ) i j)
  have htri2 := abs_sub
    (drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j)
    ((B * (B - roundMatrix B)ᵀ) i j)
  dsimp only [M] at herr_le
  linarith

private lemma offdiag_round_gram_eq_floor {n t : ℕ} (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n)
    (hn_even : Even n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1) (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1))
    {i j : Fin n} (hij_ne : i ≠ j)
    (hH_j : (∑ m : Fin n, drnovsekH B m j ^ 2) < (4 * ((n : ℝ) - t))⁻¹)
    (hBC_i : (∑ m : Fin n, |B i m - roundMatrix B i m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hBC_j : (∑ m : Fin n, |B j m - roundMatrix B j m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_i : |drnovsekRowDev B i| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_j : |drnovsekRowDev B j| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹) :
    (roundMatrix B * (roundMatrix B)ᵀ) i j = (⌊(n : ℝ) / 4⌋ : ℝ) := by
  have hn16 : 16 ≤ n := by omega
  have hn_gt : 2 < n := by omega
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hn4tR : 4 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hs_pos : 0 < (n : ℝ) - t := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hbase := base_perturbation_abs_lt ht_ge hn_ge hB_nn hB_max hBC_i hBC_j hdev_i hdev_j
  have hBH_le : |(B * drnovsekH B) i j| ≤ (1 / 2) * Real.sqrt ((n : ℝ) / ((n : ℝ) - t)) := by
    have hcs : ((B * drnovsekH B) i j) ^ 2 ≤
        (∑ m : Fin n, B i m ^ 2) * (∑ m : Fin n, drnovsekH B m j ^ 2) := by
      simpa only [Matrix.mul_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) (fun m ↦ drnovsekH B m j)
    have hB_sq_sum : ∑ m : Fin n, B i m ^ 2 ≤ n := by
      calc
        ∑ m : Fin n, B i m ^ 2
          ≤ ∑ _m : Fin n, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
              have h := entry_bounds_of_nonneg_maxNorm_le_one hB_nn hB_max i m
              nlinarith
        _ = n := by simp
    have hprod_le : ((B * drnovsekH B) i j) ^ 2 ≤
        ((1 / 2) * Real.sqrt ((n : ℝ) / ((n : ℝ) - t))) ^ 2 := by
      calc
        ((B * drnovsekH B) i j) ^ 2
          ≤ (∑ m : Fin n, B i m ^ 2) * (∑ m : Fin n, drnovsekH B m j ^ 2) := hcs
        _ ≤ (n : ℝ) * (4 * ((n : ℝ) - t))⁻¹ :=
            mul_le_mul hB_sq_sum hH_j.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn0.le
        _ = ((1 / 2) * Real.sqrt ((n : ℝ) / ((n : ℝ) - t))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [← sq_abs] at hprod_le
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hprod_le
  have hsplit : B * (Bᵀ + drnovsekH B) - roundMatrix B * (roundMatrix B)ᵀ =
      (B - roundMatrix B) * (roundMatrix B)ᵀ + B * (B - roundMatrix B)ᵀ + B * drnovsekH B := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have hCC_id :
      (roundMatrix B * (roundMatrix B)ᵀ) i j -
          ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) =
        (drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j -
          (B * (B - roundMatrix B)ᵀ) i j) - (B * drnovsekH B) i j := by
    have h1 := congrFun (congrFun hsplit i) j
    have h2 := mul_transpose_add_drnovsekH_apply hn_gt hB_unit hB_nn hB_max hB_inv hn_even i j
    rw [drnovsekTargetEntry_of_ne hij_ne] at h2
    simp only [Matrix.sub_apply, Matrix.add_apply] at h1
    linarith
  have hCC_lt_710 :
      |(roundMatrix B * (roundMatrix B)ᵀ) i j -
        ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2))| < 7 / 10 := by
    rw [hCC_id]
    have htri := abs_sub
      (drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j -
        (B * (B - roundMatrix B)ᵀ) i j)
      ((B * drnovsekH B) i j)
    linarith [five_div_four_add_half_sqrt_lt ht_ge hn_ge]
  obtain ⟨_, _, hfloor_lt⟩ := even_quarter_identities hn16 hn_even
  let Z_ij : ℤ := ∑ m : Fin n, round (B i m) * round (B j m)
  have hZ_cast : (roundMatrix B * (roundMatrix B)ᵀ) i j = (Z_ij : ℝ) := by
    simp [roundMatrix, Z_ij, Matrix.mul_apply]
  have habs_lt_one : |(Z_ij : ℝ) - (⌊(n : ℝ) / 4⌋ : ℝ)| < 1 := by
    rw [← hZ_cast]
    have htri := abs_add_le
      ((roundMatrix B * (roundMatrix B)ᵀ) i j -
        ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)))
      (((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) - (⌊(n : ℝ) / 4⌋ : ℝ))
    have hsum_eq :
        ((roundMatrix B * (roundMatrix B)ᵀ) i j -
            ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2))) +
          (((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) - (⌊(n : ℝ) / 4⌋ : ℝ)) =
        (roundMatrix B * (roundMatrix B)ᵀ) i j - (⌊(n : ℝ) / 4⌋ : ℝ) := by ring
    rw [hsum_eq] at htri
    linarith
  rw [hZ_cast, eq_of_intCast_abs_sub_lt_one habs_lt_one]

private lemma round_mul_add_drnovsekH_approx {n t : ℕ} (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n)
    (hn_even : Even n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1) (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1))
    (i j : Fin n)
    (hH_j : (∑ m : Fin n, drnovsekH B m j ^ 2) < (4 * ((n : ℝ) - t))⁻¹)
    (hBC_i : (∑ m : Fin n, |B i m - roundMatrix B i m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hBC_j : (∑ m : Fin n, |B j m - roundMatrix B j m|) < (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_i : |drnovsekRowDev B i| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹)
    (hdev_j : |drnovsekRowDev B j| ≤ (2 * ((n : ℝ) - 2))⁻¹ + (4 * ((n : ℝ) - t) - 2)⁻¹) :
    |(roundMatrix B * ((roundMatrix B)ᵀ + drnovsekH B)) i j - drnovsekTargetEntry n i j| <
      5 / (4 * ((n : ℝ) - t)) + 1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := by
  have hn_gt : 2 < n := by omega
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have hn4tR : 4 * (t : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hs_pos : 0 < (n : ℝ) - t := by linarith
  have hbase := base_perturbation_abs_lt ht_ge hn_ge hB_nn hB_max hBC_i hBC_j hdev_i hdev_j
  have hH_entry : ∀ m : Fin n, |drnovsekH B m j| ≤ (2 * Real.sqrt ((n : ℝ) - t))⁻¹ := fun m ↦ by
    have hsq : |drnovsekH B m j| ^ 2 ≤ ((2 * Real.sqrt ((n : ℝ) - t))⁻¹) ^ 2 := by
      rw [sq_abs, inv_pow, mul_pow, Real.sq_sqrt hs_pos.le]
      have hsingle : drnovsekH B m j ^ 2 ≤ ∑ m' : Fin n, drnovsekH B m' j ^ 2 :=
        Finset.single_le_sum (f := fun m' : Fin n ↦ drnovsekH B m' j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      rw [show ((2 : ℝ) ^ 2 * ((n : ℝ) - t))⁻¹ = (4 * ((n : ℝ) - t))⁻¹ by norm_num]
      exact hsingle.trans hH_j.le
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hBCH_le : |((B - roundMatrix B) * drnovsekH B) i j| ≤
      1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := by
    calc
      |((B - roundMatrix B) * drnovsekH B) i j|
        = |∑ m : Fin n, (B i m - roundMatrix B i m) * drnovsekH B m j| := by
            simp only [Matrix.mul_apply, Matrix.sub_apply]
      _ ≤ ∑ m : Fin n, |(B i m - roundMatrix B i m) * drnovsekH B m j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin n, |B i m - roundMatrix B i m| * |drnovsekH B m j| :=
            Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ m : Fin n, |B i m - roundMatrix B i m| * (2 * Real.sqrt ((n : ℝ) - t))⁻¹ :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hH_entry m) (abs_nonneg _)
      _ = (∑ m : Fin n, |B i m - roundMatrix B i m|) * (2 * Real.sqrt ((n : ℝ) - t))⁻¹ := by
            rw [← Finset.sum_mul]
      _ ≤ (4 * ((n : ℝ) - t) - 2)⁻¹ * (2 * Real.sqrt ((n : ℝ) - t))⁻¹ :=
            mul_le_mul_of_nonneg_right hBC_i.le (by positivity)
      _ = 1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := by
            rw [← mul_inv, one_div]; congr 1; ring
  have hsplit : B * (Bᵀ + drnovsekH B) - roundMatrix B * ((roundMatrix B)ᵀ + drnovsekH B) =
      (B - roundMatrix B) * (roundMatrix B)ᵀ + B * (B - roundMatrix B)ᵀ +
        (B - roundMatrix B) * drnovsekH B := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have hCCH_id :
      (roundMatrix B * ((roundMatrix B)ᵀ + drnovsekH B)) i j - drnovsekTargetEntry n i j =
        (drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j -
          (B * (B - roundMatrix B)ᵀ) i j) - ((B - roundMatrix B) * drnovsekH B) i j := by
    have h1 := congrFun (congrFun hsplit i) j
    have h2 := mul_transpose_add_drnovsekH_apply hn_gt hB_unit hB_nn hB_max hB_inv hn_even i j
    simp only [Matrix.sub_apply, Matrix.add_apply] at h1
    linarith
  rw [hCCH_id]
  have htri := abs_sub
    (drnovsekRowErr B i j - ((B - roundMatrix B) * (roundMatrix B)ᵀ) i j -
      (B * (B - roundMatrix B)ᵀ) i j)
    (((B - roundMatrix B) * drnovsekH B) i j)
  linarith

/-- For even `n ≥ 4 * t` with `4 ≤ t` and an `n × n` nonnegative nonsingular matrix `B` satisfying
`‖B‖_max ≤ 1` and `‖B⁻¹‖_F ≤ 2n / (n + 1)`, there exist a `{0, 1}`-valued `(t + 1) × n` matrix
`C_hat` and a vector `y : Fin n → ℝ` satisfying
`C_hat * C_hatᵀ = ⌈n / 4⌉ • 1 + ⌊n / 4⌋ • vecMulVec 1 1`,
`‖WithLp.toLp 2 y‖ ^ 2 ≤ (4 * (n - t))⁻¹`, `|(C_hat *ᵥ y) j.castSucc - 1 / 4|` strictly below
`(n - 1) / (4 * (n - 2) * n) + 5 / (4 * (n - t)) + 1 / ((8 * (n - t) - 4) * √(n - t))` for every
`j : Fin t`, and `|(C_hat *ᵥ y) (Fin.last t)|` strictly below
`(2 * n ^ 2 - 4 * n + 1) / (4 * (n - 2) * (n - 1) * n) + 5 / (4 * (n - t)) +
1 / ((8 * (n - t) - 4) * √(n - t))`. -/
theorem exists_binary_submatrix_and_vec_of_even_ge_four_mul
    (n t : ℕ) (ht_ge : 4 ≤ t) (hn_ge : 4 * t ≤ n) (hn_even : Even n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1)
    (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    ∃ (C_hat : Matrix (Fin (t + 1)) (Fin n) ℝ) (y : Fin n → ℝ),
      (∀ i j, C_hat i j = 0 ∨ C_hat i j = 1) ∧
      C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) +
        (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin (t + 1) → ℝ) 1 ∧
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (4 * ((n : ℝ) - t))⁻¹ ∧
      (∀ j : Fin t,
        |(C_hat *ᵥ y) j.castSucc - 1 / 4| <
          (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) + 5 / (4 * ((n : ℝ) - t)) +
            1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t))) ∧
      |(C_hat *ᵥ y) (Fin.last t)| <
        (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) +
          5 / (4 * ((n : ℝ) - t)) +
          1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := by
  have hn16 : 16 ≤ n := by omega
  have ht3 : 3 ≤ t := by omega
  have hn2t : 2 * t ≤ n := by omega
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  let C : Matrix (Fin n) (Fin n) ℝ := roundMatrix B
  obtain ⟨idx, hgood⟩ := exists_good_rows_of_even_ge_two_mul n t ht3 hn2t hn_even B
    hB_nn hB_unit hB_max hB_inv
  have hC_bin : ∀ i m, C i m = 0 ∨ C i m = 1 := fun i m ↦
    (roundMatrix_bin_and_abs hB_nn hB_max i m).1
  obtain ⟨hcf_sum, hfloor_exact, _⟩ := even_quarter_identities hn16 hn_even
  have hCC_offdiag : ∀ k l : Fin (t + 1), k ≠ l →
      (C * Cᵀ) (idx k) (idx l) = (⌊(n : ℝ) / 4⌋ : ℝ) := fun k l hkl ↦
    offdiag_round_gram_eq_floor ht_ge hn_ge hn_even hB_nn hB_unit hB_max hB_inv
      (fun h ↦ hkl (idx.injective h)) (hgood l).2.1 (hgood k).2.2.1 (hgood l).2.2.1
      (hgood k).2.2.2 (hgood l).2.2.2
  have hCCH_approx : ∀ k l : Fin (t + 1),
      |(C * (Cᵀ + drnovsekH B)) (idx k) (idx l) - drnovsekTargetEntry n (idx k) (idx l)| <
        5 / (4 * ((n : ℝ) - t)) + 1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) :=
    fun k l ↦ round_mul_add_drnovsekH_approx ht_ge hn_ge hn_even hB_nn hB_unit hB_max hB_inv
      (idx k) (idx l) (hgood l).2.1 (hgood k).2.2.1 (hgood l).2.2.1
      (hgood k).2.2.2 (hgood l).2.2.2
  let C_hat : Matrix (Fin (t + 1)) (Fin n) ℝ := Matrix.of fun k m ↦ C (idx k) m
  let sgn : ℝ := (-1 : ℝ) ^ (n / 2 + 1)
  let y : Fin n → ℝ := fun m ↦ sgn * drnovsekH B m (idx (Fin.last t))
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsgn_abs : |sgn| = 1 := abs_neg_one_pow (n / 2 + 1)
  have hCC_diag : ∀ k : Fin (t + 1), (C * Cᵀ) (idx k) (idx k) = (n : ℝ) / 2 := fun k ↦ by
    have hsq : ∀ m : Fin n, C (idx k) m * C (idx k) m = C (idx k) m := fun m ↦ by
      rcases hC_bin (idx k) m with h | h <;> simp [h]
    calc
      (C * Cᵀ) (idx k) (idx k)
        = ∑ m : Fin n, C (idx k) m := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun m _ ↦ hsq m
      _ = (n : ℝ) / 2 := by
            simpa only [C, roundMatrix, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
              (hgood k).1
  have hChat_gram :
      C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) +
        (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin (t + 1) → ℝ) 1 := by
    ext k l
    change (∑ m : Fin n, C (idx k) m * C (idx l) m) = _
    rw [show (∑ m : Fin n, C (idx k) m * C (idx l) m) = (C * Cᵀ) (idx k) (idx l) by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    by_cases hkl : k = l
    · subst hkl; rw [hCC_diag k, Matrix.one_apply_eq, mul_one, hcf_sum]
    · rw [hCC_offdiag k l hkl, Matrix.one_apply_ne hkl, mul_zero, zero_add]
  have hy_norm : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (4 * ((n : ℝ) - t))⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ m : Fin n, y m ^ 2 = ∑ m : Fin n, drnovsekH B m (idx (Fin.last t)) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; rw [mul_pow, hsgn_sq, one_mul]
    exact hsum ▸ (hgood (Fin.last t)).2.1.le
  have hCy_eq : ∀ k : Fin (t + 1),
      (C_hat *ᵥ y) k =
        sgn * ((C * (Cᵀ + drnovsekH B)) (idx k) (idx (Fin.last t)) -
          (C * Cᵀ) (idx k) (idx (Fin.last t))) := fun k ↦ by
    rw [Matrix.mul_add, Matrix.add_apply, add_sub_cancel_left]
    simp only [C_hat, y, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hhead : ∀ j : Fin t,
      |(C_hat *ᵥ y) j.castSucc - 1 / 4| <
        (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) + 5 / (4 * ((n : ℝ) - t)) +
          1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := fun j ↦ by
    have hne : j.castSucc ≠ Fin.last t := Fin.castSucc_ne_last j
    have hij_ne : idx j.castSucc ≠ idx (Fin.last t) := fun h ↦ hne (idx.injective h)
    set E : ℝ := (C * (Cᵀ + drnovsekH B)) (idx j.castSucc) (idx (Fin.last t)) -
      drnovsekTargetEntry n (idx j.castSucc) (idx (Fin.last t))
    have hE_lt := hCCH_approx j.castSucc (Fin.last t)
    have hval :
        (C_hat *ᵥ y) j.castSucc - 1 / 4 =
          sgn * (((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) + E) := by
      rw [hCy_eq j.castSucc, hCC_offdiag j.castSucc (Fin.last t) hne]
      have hsub :
          (C * (Cᵀ + drnovsekH B)) (idx j.castSucc) (idx (Fin.last t)) - (⌊(n : ℝ) / 4⌋ : ℝ) =
            sgn / 4 + ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) + E := by
        dsimp only [E, sgn]
        rw [drnovsekTargetEntry_of_ne hij_ne]
        linarith [hfloor_exact]
      rw [hsub]
      linear_combination (1 / 4 : ℝ) * hsgn_sq
    rw [hval, abs_mul, hsgn_abs, one_mul]
    have hrem_nn : 0 ≤ ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ)) := by positivity
    linarith [abs_add_le (((n : ℝ) - 1) / (4 * ((n : ℝ) - 2) * (n : ℝ))) E,
      abs_of_nonneg hrem_nn]
  have hlast :
      |(C_hat *ᵥ y) (Fin.last t)| <
        (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) +
          5 / (4 * ((n : ℝ) - t)) +
          1 / ((8 * ((n : ℝ) - t) - 4) * Real.sqrt ((n : ℝ) - t)) := by
    set E_last : ℝ := (C * (Cᵀ + drnovsekH B)) (idx (Fin.last t)) (idx (Fin.last t)) -
      drnovsekTargetEntry n (idx (Fin.last t)) (idx (Fin.last t))
    have hE_lt := hCCH_approx (Fin.last t) (Fin.last t)
    have hdiag_diff :
        drnovsekTargetEntry n (idx (Fin.last t)) (idx (Fin.last t)) - (n : ℝ) / 2 =
          (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) /
            (4 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) := by
      rw [drnovsekTargetEntry_self]; field_simp; ring
    have hval :
        (C_hat *ᵥ y) (Fin.last t) =
          sgn * ((2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) /
            (4 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) + E_last) := by
      rw [hCy_eq (Fin.last t), hCC_diag (Fin.last t)]
      congr 1; dsimp only [E_last]; linarith [hdiag_diff]
    rw [hval, abs_mul, hsgn_abs, one_mul]
    have hrem_nn : 0 ≤ (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) /
        (4 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) := by
      have hnum : 0 ≤ 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1 := by nlinarith
      positivity
    linarith [abs_add_le ((2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) /
      (4 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ))) E_last, abs_of_nonneg hrem_nn]
  exact ⟨C_hat, y, fun k m ↦ hC_bin (idx k) m, hChat_gram, hy_norm, hhead, hlast⟩

end BinarySubmatrix

end Papers.arxiv_2409_04354
