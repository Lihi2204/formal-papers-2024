module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Leeuw, "Majorizing Stress Formula
   Two", arXiv:2407.18313, https://arxiv.org/abs/2407.18313. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.18313/README.md.
-/

public import Papers.arxiv_2407_18313.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stress Comparison Ratio, De Leeuw–Stoop One-Dimensional Bound, and Degeneracies

Formalization of Section 2 (`\label{problem}`) of `arXiv:2407.18313`:
* The stress comparison ratio `\sigma_1(X) / \sigma_2(X) = \eta_2^2(X) / \eta_1^2(X)`.
* The De Leeuw–Stoop (1984) one-dimensional equal-weight lower bound
  `\sigma_1(X) \ge \frac{1}{3}\frac{n-2}{n}\sigma_2(X)` (`n \ge 3`, `p = 1`) together with explicit
  equality attainment at equally spaced points on the line.
* Regular-simplex degeneracy (`\eta_2^2(X) = 0`) and the exact analysis of constant
  dissimilarities `\delta_{ij} = \delta > 0`, showing `\sigma_2(X) \ge 1` with minimum `1`
  attained whenever `\overline{d}(X) = \delta` and `\eta_2^2(X) > 0`.

## Main declarations

* `sigma1_mul_eta1Sq_eq_sigma2_mul_eta2Sq`, `sigma1_div_sigma2_eq_eta2Sq_div_eta1Sq`: ratio
  identity `(5)`.
* `equalWeights`, `isMDSWeights_equalWeights`: normalized uniform off-diagonal weights.
* `deLeeuwStoop_oneDim_eta2Sq_bound`, `deLeeuwStoop_oneDim_sigma1_ge`,
  `deLeeuwStoop_oneDim_eq_attained`: De Leeuw–Stoop (1984) 1D bound `(6)` and sharpness.
* `eta2Sq_eq_zero_of_equidistant`: degeneracy on equidistant (regular simplex) configurations.
* `rawStress_eq_eta2Sq_add_sq_of_const_dissim`, `sigma2_eq_one_add_of_const_dissim`,
  `exists_sigma2_eq_one_of_const_dissim`: constant-dissimilarity decomposition and attainment.

## Source correspondence

* Equation `(5)` (`\label{eq:compa}`): `sigma1_div_sigma2_eq_eta2Sq_div_eta1Sq`.
* Equation `(6)` (`\label{eq:bound}`): `deLeeuwStoop_oneDim_sigma1_ge`,
  `deLeeuwStoop_oneDim_eq_attained`.
* Section 2 degeneracy remarks (`stress2.tex`, lines 328–331): `eta2Sq_eq_zero_of_equidistant`,
  `sigma2_eq_one_add_of_const_dissim`, `exists_sigma2_eq_one_of_const_dissim`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18313

open Matrix Finset

/-! ### 1. Stress Comparison Ratio -/

/-- Cross-multiplication identity `\sigma_1(X) \eta_1^2(X) = \sigma_2(X) \eta_2^2(X)`. -/
theorem sigma1_mul_eta1Sq_eq_sigma2_mul_eta2Sq {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X : Matrix (Fin n) (Fin p) ℝ} (heta2 : 0 < eta2Sq W X) :
    sigma1 W Delta X * eta1Sq W X = sigma2 W Delta X * eta2Sq W X := by
  have heta1 : 0 < eta1Sq W X := lt_of_lt_of_le heta2 (eta2Sq_le_eta1Sq hsum X)
  rw [sigma1_def, sigma2_def, div_mul_cancel₀ _ heta1.ne', div_mul_cancel₀ _ heta2.ne']

/-- Stress comparison ratio `\sigma_1(X) / \sigma_2(X) = \eta_2^2(X) / \eta_1^2(X)` whenever
`\eta_2^2(X) > 0` and `\sigma_R(X) > 0`. -/
theorem sigma1_div_sigma2_eq_eta2Sq_div_eta1Sq {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X : Matrix (Fin n) (Fin p) ℝ} (heta2 : 0 < eta2Sq W X)
    (hraw : 0 < rawStress W Delta X) :
    sigma1 W Delta X / sigma2 W Delta X = eta2Sq W X / eta1Sq W X := by
  have heta1 : 0 < eta1Sq W X := lt_of_lt_of_le heta2 (eta2Sq_le_eta1Sq hsum X)
  rw [sigma1_def, sigma2_def]
  field_simp [heta1.ne', heta2.ne', hraw.ne']

/-! ### 2. Equal Weights and De Leeuw–Stoop (1984) One-Dimensional Bound -/

/-- Uniform off-diagonal MDS weight matrix `w_{ij} = \binom{n}{2}^{-1}` (`i ≠ j`), `w_{ii} = 0`. -/
noncomputable def equalWeights (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹

theorem equalWeights_def (n : ℕ) :
    equalWeights n = Matrix.of fun i j ↦ if i = j then 0 else ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹ := rfl

private lemma card_strict_lower_pairs (n : ℕ) :
    (∑ i : Fin n, (univ.filter (· < i)).card) = n * (n - 1) / 2 := by
  have hcard : ∀ i : Fin n, (univ.filter (· < i)).card = i.val := fun i ↦ by
    have heq : univ.filter (· < i) = Finset.Iio i := by ext j; simp
    rw [heq, Fin.card_Iio]
  simp_rw [hcard]
  exact (Fin.sum_univ_eq_sum_range (fun k ↦ k) n).trans (Finset.sum_range_id n)

/-- For `2 ≤ n`, `equalWeights n` satisfies all standing MDS weight assumptions. -/
theorem isMDSWeights_equalWeights {n : ℕ} (hn : 2 ≤ n) : IsMDSWeights (equalWeights n) := by
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ by simp [equalWeights_def], ?_⟩
  · simp only [equalWeights_def, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · ext i j
    simp only [equalWeights_def, transpose_apply, Matrix.of_apply, eq_comm]
  · have hpos : (0 : ℝ) < (n * (n - 1) / 2 : ℕ) := by
      have h1 : 1 ≤ n * (n - 1) / 2 := by
        have hmul : 2 ≤ n * (n - 1) := by
          calc 2 = 2 * 1 := by ring
            _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
        omega
      exact Nat.cast_pos.mpr h1
    have hterm : ∀ i : Fin n,
        (∑ j ∈ univ.filter (· < i), equalWeights n i j) =
        ((univ.filter (· < i)).card : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹ := fun i ↦ by
      have hne : ∀ j ∈ univ.filter (· < i), equalWeights n i j =
          ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹ := fun j hj ↦ by
        have hlt : j < i := (mem_filter.mp hj).2
        simp [equalWeights_def, hlt.ne']
      rw [sum_congr rfl hne, sum_const, nsmul_eq_mul]
    simp_rw [hterm]
    rw [← sum_mul, ← Nat.cast_sum, card_strict_lower_pairs, mul_inv_cancel₀ hpos.ne']

private lemma sum_strict_lower_of_symm_diag_zero {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, f i i = 0) (hsymm : ∀ i j, f i j = f j i) :
    2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), f i j = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hpt : ∀ i j : Fin n,
      f i j = (if j < i then f i j else 0) + (if i < j then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji, lt_asymm hji]
    · simp [hdiag]
    · simp [hij, lt_asymm hij]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hsymm j i]
  calc 2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), f i j
      = 2 * ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by simp_rw [sum_filter]
    _ = (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by rw [hswap, two_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if j < i then f i j else 0) + (if i < j then f i j else 0)) := by
          simp_rw [sum_add_distrib]
    _ = ∑ i : Fin n, ∑ j : Fin n, f i j :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ (hpt i j).symm

private lemma sum_strict_lower_diff_eq {n : ℕ} (z : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (z i - z j)) =
      ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : (∑ j ∈ univ.filter (· < Fin.last m), (z (Fin.last m) - z j)) =
        (m : ℝ) * z (Fin.last m) - ∑ j : Fin m, z j.castSucc := by
      have hfilt : univ.filter (· < Fin.last m) = univ.map Fin.castSuccEmb := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨k, rfl⟩
        exact k.isLt
      rw [hfilt, sum_map, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    have hcast : ∀ i : Fin m,
        (∑ j ∈ univ.filter (· < i.castSucc), (z i.castSucc - z j)) =
        ∑ j ∈ univ.filter (· < i), (z i.castSucc - z j.castSucc) := fun i ↦ by
      have hfilt : univ.filter (· < i.castSucc) = (univ.filter (· < i)).map Fin.castSuccEmb := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun hx ↦ ⟨⟨x.val, lt_trans hx i.isLt⟩, hx, Fin.ext rfl⟩, ?_⟩
        rintro ⟨k, hk, rfl⟩
        exact hk
      rw [hfilt, sum_map]
      rfl
    simp_rw [hcast]
    rw [ih (fun i ↦ z i.castSucc), hlast, Fin.val_last, Nat.cast_succ]
    have hsplit : ∑ i : Fin m, (2 * ((i.castSucc).val : ℝ) + 1 - ((m : ℝ) + 1)) * z i.castSucc =
        (∑ i : Fin m, (2 * (i.val : ℝ) + 1 - (m : ℝ)) * z i.castSucc) -
          ∑ i : Fin m, z i.castSucc := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc]
      ring
    rw [hsplit]
    ring

private lemma sum_strict_lower_sq_diff_eq {n : ℕ} (z : Fin n → ℝ) (hz : ∑ i : Fin n, z i = 0) :
    (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (z i - z j) ^ 2) =
      (n : ℝ) * ∑ i : Fin n, z i ^ 2 := by
  have h2 := sum_strict_lower_of_symm_diag_zero (fun i j : Fin n ↦ (z i - z j) ^ 2)
    (fun i ↦ by simp) (fun i j ↦ by ring)
  have hfull : (∑ i : Fin n, ∑ j : Fin n, (z i - z j) ^ 2) =
      2 * ((n : ℝ) * ∑ i : Fin n, z i ^ 2) := by
    have hexp : ∀ i j : Fin n, (z i - z j) ^ 2 = z i ^ 2 - 2 * z i * z j + z j ^ 2 := fun i j ↦ by
      ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
    have ht1 : ∑ _i : Fin n, ∑ j : Fin n, z j ^ 2 = (n : ℝ) * ∑ i : Fin n, z i ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ht2 : ∑ i : Fin n, ∑ _j : Fin n, z i ^ 2 = (n : ℝ) * ∑ i : Fin n, z i ^ 2 := by
      rw [Finset.sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ht3 : ∑ i : Fin n, ∑ j : Fin n, 2 * z i * z j = 0 := by
      have hm : ∀ i : Fin n, ∑ j : Fin n, 2 * z i * z j = (2 * z i) * ∑ j : Fin n, z j := fun i ↦ by
        rw [mul_sum]
      simp_rw [hm, hz, mul_zero, sum_const_zero]
    rw [ht1, ht2, ht3]
    ring
  linarith

private lemma sum_lin_weights_zero (n : ℕ) :
    (∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ))) = 0 := by
  have hd := sum_strict_lower_diff_eq (fun _ : Fin n ↦ (1 : ℝ))
  simp only [sub_self, sum_const_zero, mul_one] at hd
  exact hd.symm

private lemma sum_lin_weights_sq (n : ℕ) :
    (∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) ^ 2) =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.cast_succ]
    have hsplit : ∑ i : Fin m, (2 * ((i.castSucc).val : ℝ) + 1 - ((m : ℝ) + 1)) ^ 2 =
        (∑ i : Fin m, (2 * (i.val : ℝ) + 1 - (m : ℝ)) ^ 2) -
          2 * (∑ i : Fin m, (2 * (i.val : ℝ) + 1 - (m : ℝ))) + (m : ℝ) := by
      have hpt : ∀ i : Fin m,
          (2 * ((i.castSucc).val : ℝ) + 1 - ((m : ℝ) + 1)) ^ 2 =
          (2 * (i.val : ℝ) + 1 - (m : ℝ)) ^ 2 - 2 * (2 * (i.val : ℝ) + 1 - (m : ℝ)) + 1 :=
        fun i ↦ by simp only [Fin.val_castSucc]; ring
      calc ∑ i : Fin m, (2 * ((i.castSucc).val : ℝ) + 1 - ((m : ℝ) + 1)) ^ 2
          = ∑ i : Fin m,
              ((2 * (i.val : ℝ) + 1 - (m : ℝ)) ^ 2 - 2 * (2 * (i.val : ℝ) + 1 - (m : ℝ)) + 1) :=
            sum_congr rfl fun i _ ↦ hpt i
        _ = (∑ i : Fin m, (2 * (i.val : ℝ) + 1 - (m : ℝ)) ^ 2) -
              2 * (∑ i : Fin m, (2 * (i.val : ℝ) + 1 - (m : ℝ))) + (m : ℝ) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsplit, ih, sum_lin_weights_zero]
    ring

private lemma two_dvd_mul_pred (n : ℕ) : (2 : ℕ) ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
  · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _

/-- De Leeuw–Stoop (1984) variance bound for `p = 1` and equal weights (`n ≥ 3`):
`\frac{1}{3}\frac{n - 2}{n} \eta_1^2(X) \le \eta_2^2(X)`. -/
theorem deLeeuwStoop_oneDim_eta2Sq_bound {n : ℕ} (hn : 3 ≤ n)
    (X : Matrix (Fin n) (Fin 1) ℝ) :
    ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * eta1Sq (equalWeights n) X ≤
      eta2Sq (equalWeights n) X := by
  have hW := isMDSWeights_equalWeights (by omega : 2 ≤ n)
  rw [eta2Sq_eq_eta1Sq_sub_dbar_sq hW.2.2.2]
  set c : ℝ := ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹
  have hc_val : c = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.cast_div (two_dvd_mul_pred n) (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, Nat.cast_ofNat]
    simp only [c, hcast, inv_div]
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n ↦ X i 0)
  let y : Fin n → ℝ := fun i ↦ X (σ i) 0
  have hy_mono : Monotone y := Tuple.monotone_sort (fun i : Fin n ↦ X i 0)
  have hdbar_eq : dbar (equalWeights n) X =
      c * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) := by
    have h2 : 2 * dbar (equalWeights n) X =
        c * ∑ i : Fin n, ∑ j : Fin n, |y i - y j| := by
      have hsym : 2 * dbar (equalWeights n) X =
          ∑ i : Fin n, ∑ j : Fin n, equalWeights n i j * pairDist i j X := by
        rw [dbar_def]
        exact sum_strict_lower_of_symm_diag_zero _
          (fun i ↦ by simp) (fun i j ↦ by rw [hW.2.1.apply, pairDist_symm])
      rw [hsym]
      have hperm : ∑ i : Fin n, ∑ j : Fin n, equalWeights n i j * pairDist i j X =
          ∑ i : Fin n, ∑ j : Fin n, equalWeights n (σ i) (σ j) * pairDist (σ i) (σ j) X := by
        rw [← Equiv.sum_comp σ]
        exact sum_congr rfl fun i _ ↦ (Equiv.sum_comp σ _).symm
      rw [hperm, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [equalWeights_def]
      · have hsij : σ i ≠ σ j := σ.injective.ne hij
        have hdist : pairDist (σ i) (σ j) X = |y i - y j| := by
          simp [pairDist_def, Real.sqrt_sq_eq_abs, y]
        simp [equalWeights_def, hsij, c, hdist]
    have hsymy : 2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) =
        ∑ i : Fin n, ∑ j : Fin n, |y i - y j| := by
      have hlt : ∀ i (j : Fin n), j < i → y i - y j = |y i - y j| := fun i j hji ↦
        (abs_of_nonneg (sub_nonneg.mpr (hy_mono hji.le))).symm
      have hcongr : ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) =
          ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), |y i - y j| :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ hlt i j (mem_filter.mp hj).2
      rw [hcongr]
      exact sum_strict_lower_of_symm_diag_zero (fun i j ↦ |y i - y j|)
        (fun i ↦ by simp) (fun i j ↦ abs_sub_comm _ _)
    calc dbar (equalWeights n) X
        = (2 * dbar (equalWeights n) X) / 2 := by ring
      _ = (c * (2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j))) / 2 := by
            rw [h2, ← hsymy]
      _ = c * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) := by ring
  have heta1_eq : eta1Sq (equalWeights n) X =
      c * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) ^ 2 := by
    have h2 : 2 * eta1Sq (equalWeights n) X =
        c * ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 := by
      have hsym : 2 * eta1Sq (equalWeights n) X =
          ∑ i : Fin n, ∑ j : Fin n, equalWeights n i j * pairDist i j X ^ 2 := by
        rw [eta1Sq_def]
        exact sum_strict_lower_of_symm_diag_zero _
          (fun i ↦ by simp) (fun i j ↦ by rw [hW.2.1.apply, pairDist_symm])
      rw [hsym]
      have hperm : ∑ i : Fin n, ∑ j : Fin n, equalWeights n i j * pairDist i j X ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, equalWeights n (σ i) (σ j) * pairDist (σ i) (σ j) X ^ 2 := by
        rw [← Equiv.sum_comp σ]
        exact sum_congr rfl fun i _ ↦ (Equiv.sum_comp σ _).symm
      rw [hperm, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [equalWeights_def]
      · have hsij : σ i ≠ σ j := σ.injective.ne hij
        have hdist : pairDist (σ i) (σ j) X ^ 2 = (y i - y j) ^ 2 := by
          simp [pairDist_sq, y]
        simp [equalWeights_def, hsij, c, hdist]
    have hsymy := sum_strict_lower_of_symm_diag_zero (fun i j : Fin n ↦ (y i - y j) ^ 2)
      (fun i ↦ by simp) (fun i j ↦ by ring)
    calc eta1Sq (equalWeights n) X
        = (2 * eta1Sq (equalWeights n) X) / 2 := by ring
      _ = (c * (2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) ^ 2)) / 2 := by
            rw [h2, ← hsymy]
      _ = c * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (y i - y j) ^ 2 := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let z : Fin n → ℝ := fun i ↦ y i - (∑ k : Fin n, y k) / (n : ℝ)
  have hz_sum : ∑ i : Fin n, z i = 0 := by
    simp only [z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hz_diff : ∀ i j : Fin n, y i - y j = z i - z j := fun i j ↦ by simp [z]
  simp_rw [hz_diff] at hdbar_eq heta1_eq
  rw [hdbar_eq, heta1_eq, sum_strict_lower_diff_eq, sum_strict_lower_sq_diff_eq z hz_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n ↦ 2 * (i.val : ℝ) + 1 - (n : ℝ)) z
  rw [sum_lin_weights_sq] at hcs
  have hratio : c ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3) ≤
      (2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * (c * (n : ℝ)) := by
    rw [hc_val]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have heq : (2 / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3) =
        (2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * ((2 / ((n : ℝ) * ((n : ℝ) - 1))) * (n : ℝ)) := by
      field_simp [hn_pos.ne', hn1]
      ring
    exact heq.le
  have hdbar_bound : (c * ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i) ^ 2 ≤
      (2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * (c * ((n : ℝ) * ∑ i : Fin n, z i ^ 2)) := by
    calc (c * ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i) ^ 2
        = c ^ 2 * (∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i) ^ 2 := by ring
      _ ≤ c ^ 2 * (((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3) * ∑ i : Fin n, z i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      _ = (c ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3)) * ∑ i : Fin n, z i ^ 2 := by ring
      _ ≤ ((2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * (c * (n : ℝ))) * ∑ i : Fin n, z i ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * (c * ((n : ℝ) * ∑ i : Fin n, z i ^ 2)) := by
          ring
  have h1sub : 1 - 2 * ((n : ℝ) + 1) / (3 * (n : ℝ)) =
      (1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  set E1 : ℝ := c * ((n : ℝ) * ∑ i : Fin n, z i ^ 2)
  have hrewrite : ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * E1 =
      E1 - (2 * ((n : ℝ) + 1) / (3 * (n : ℝ))) * E1 := by
    rw [← h1sub]; ring
  linarith

/-- De Leeuw–Stoop (1984) one-dimensional lower bound
`\sigma_1(X) \ge \frac{1}{3}\frac{n-2}{n}\sigma_2(X)` (`n \ge 3`, `p = 1`, equal weights). -/
theorem deLeeuwStoop_oneDim_sigma1_ge {n : ℕ} (hn : 3 ≤ n)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin 1) ℝ}
    (heta2 : 0 < eta2Sq (equalWeights n) X) :
    ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * sigma2 (equalWeights n) Delta X ≤
      sigma1 (equalWeights n) Delta X := by
  have hW := isMDSWeights_equalWeights (by omega : 2 ≤ n)
  have heta1 : 0 < eta1Sq (equalWeights n) X :=
    lt_of_lt_of_le heta2 (eta2Sq_le_eta1Sq hW.2.2.2 X)
  have hraw : 0 ≤ rawStress (equalWeights n) Delta X := rawStress_nonneg hW.1 Delta X
  have hb := deLeeuwStoop_oneDim_eta2Sq_bound hn X
  have hdiv : ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) / eta2Sq (equalWeights n) X ≤
      1 / eta1Sq (equalWeights n) X := by
    rw [div_le_div_iff₀ heta2 heta1, one_mul]
    exact hb
  rw [sigma1_def, sigma2_def]
  calc ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) *
          (rawStress (equalWeights n) Delta X / eta2Sq (equalWeights n) X)
      = rawStress (equalWeights n) Delta X *
          (((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) / eta2Sq (equalWeights n) X) := by ring
    _ ≤ rawStress (equalWeights n) Delta X * (1 / eta1Sq (equalWeights n) X) :=
        mul_le_mul_of_nonneg_left hdiv hraw
    _ = rawStress (equalWeights n) Delta X / eta1Sq (equalWeights n) X := by ring

/-- Equality in the De Leeuw–Stoop (1984) one-dimensional bound is attained at equally spaced
points `X_{i,0} = i` (`n \ge 3`). -/
theorem deLeeuwStoop_oneDim_eq_attained {n : ℕ} (hn : 3 ≤ n)
    (Delta : Matrix (Fin n) (Fin n) ℝ) :
    let Xeq : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i.val : ℝ)
    0 < eta2Sq (equalWeights n) Xeq ∧
      eta2Sq (equalWeights n) Xeq =
        ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * eta1Sq (equalWeights n) Xeq ∧
      sigma1 (equalWeights n) Delta Xeq =
        ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * sigma2 (equalWeights n) Delta Xeq := by
  intro Xeq
  have hW := isMDSWeights_equalWeights (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set c : ℝ := ((n * (n - 1) / 2 : ℕ) : ℝ)⁻¹
  have hc_val : c = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.cast_div (two_dvd_mul_pred n) (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, Nat.cast_ofNat]
    simp only [c, hcast, inv_div]
  let z : Fin n → ℝ := fun i ↦ (i.val : ℝ) - ((n : ℝ) - 1) / 2
  have hz_eq : ∀ i : Fin n, z i = (1 / 2 : ℝ) * (2 * (i.val : ℝ) + 1 - (n : ℝ)) := fun i ↦ by
    simp only [z]; ring
  have hz_sum : ∑ i : Fin n, z i = 0 := by
    simp_rw [hz_eq, ← mul_sum]
    rw [sum_lin_weights_zero, mul_zero]
  have hdbar_eq : dbar (equalWeights n) Xeq =
      c * ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i := by
    rw [← sum_strict_lower_diff_eq z, dbar_def, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := (mem_filter.mp hj).2
    have hdist : pairDist i j Xeq = z i - z j := by
      have hnonneg : 0 ≤ (i.val : ℝ) - (j.val : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hji.le)
      simp only [pairDist_def, Fin.sum_univ_one, Xeq, Matrix.of_apply, Real.sqrt_sq hnonneg, z]
      ring
    simp [equalWeights_def, hji.ne', c, hdist]
  have heta1_eq : eta1Sq (equalWeights n) Xeq =
      c * ((n : ℝ) * ∑ i : Fin n, z i ^ 2) := by
    rw [← sum_strict_lower_sq_diff_eq z hz_sum, eta1Sq_def, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := (mem_filter.mp hj).2
    have hdist : pairDist i j Xeq ^ 2 = (z i - z j) ^ 2 := by
      simp only [pairDist_sq, Fin.sum_univ_one, Xeq, Matrix.of_apply, z]
      ring
    simp [equalWeights_def, hji.ne', c, hdist]
  have hsum_z2 : ∑ i : Fin n, z i ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    have hpt : ∀ i : Fin n, z i ^ 2 = (1 / 4 : ℝ) * (2 * (i.val : ℝ) + 1 - (n : ℝ)) ^ 2 :=
      fun i ↦ by rw [hz_eq]; ring
    simp_rw [hpt, ← mul_sum, sum_lin_weights_sq]
    ring
  have hsum_wz : ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 := by
    have hpt : ∀ i : Fin n,
        (2 * (i.val : ℝ) + 1 - (n : ℝ)) * z i =
        (1 / 2 : ℝ) * (2 * (i.val : ℝ) + 1 - (n : ℝ)) ^ 2 := fun i ↦ by rw [hz_eq]; ring
    simp_rw [hpt, ← mul_sum, sum_lin_weights_sq]
    ring
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have heta1_val : eta1Sq (equalWeights n) Xeq = (n : ℝ) * ((n : ℝ) + 1) / 6 := by
    rw [heta1_eq, hsum_z2, hc_val]
    field_simp [hn_pos.ne', hn1]
    ring
  have hdbar_val : dbar (equalWeights n) Xeq = ((n : ℝ) + 1) / 3 := by
    rw [hdbar_eq, hsum_wz, hc_val]
    field_simp [hn_pos.ne', hn1]
    ring
  have heta2_val : eta2Sq (equalWeights n) Xeq =
      ((1 / 3 : ℝ) * (((n : ℝ) - 2) / (n : ℝ))) * eta1Sq (equalWeights n) Xeq := by
    rw [eta2Sq_eq_eta1Sq_sub_dbar_sq hW.2.2.2, heta1_val, hdbar_val]
    field_simp [hn_pos.ne']
    ring
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have heta1_pos : 0 < eta1Sq (equalWeights n) Xeq := by
    rw [heta1_val]; positivity
  have heta2_pos : 0 < eta2Sq (equalWeights n) Xeq := by
    rw [heta2_val]
    positivity
  refine ⟨heta2_pos, heta2_val, ?_⟩
  rw [sigma1_def, sigma2_def, heta2_val]
  field_simp [heta1_pos.ne', hn_pos.ne', hn2_pos.ne']

/-! ### 3. Regular Simplex Degeneracy and Constant Dissimilarities -/

/-- If all distinct pairs `(i, j)` have equal distance `d_{ij}(X) = c` (such as a regular simplex
in `n - 1` dimensions), then `\eta_2^2(X) = 0`, so `\sigma_2(X)` has vanishing denominator. -/
theorem eta2Sq_eq_zero_of_equidistant {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X : Matrix (Fin n) (Fin p) ℝ} {c : ℝ}
    (heq : ∀ i j, i ≠ j → pairDist i j X = c) :
    eta2Sq W X = 0 := by
  have hdbar : dbar W X = c := by
    have hpt : ∀ i (j : Fin n), j < i → W i j * pairDist i j X = W i j * c := fun i j hji ↦ by
      rw [heq i j hji.ne']
    have hs : ∀ i : Fin n,
        ∑ j ∈ univ.filter (· < i), W i j * c = (∑ j ∈ univ.filter (· < i), W i j) * c :=
      fun i ↦ (sum_mul _ _ _).symm
    calc dbar W X = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * c :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ hpt i j (mem_filter.mp hj).2
      _ = ∑ i : Fin n, (∑ j ∈ univ.filter (· < i), W i j) * c := sum_congr rfl fun i _ ↦ hs i
      _ = (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) * c := (sum_mul _ _ _).symm
      _ = c := by rw [hsum, one_mul]
  rw [eta2Sq_def, hdbar]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ ?_
  have hji : j < i := (mem_filter.mp hj).2
  simp [heq i j hji.ne']

/-- When all dissimilarities on `i > j` equal a constant `\delta`, raw stress decomposes
orthogonally as `\sigma_R(X) = \eta_2^2(X) + (\overline{d}(X) - \delta)^2`. -/
theorem rawStress_eq_eta2Sq_add_sq_of_const_dissim {n p : ℕ}
    {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1) {δ : ℝ}
    (hconst : ∀ i j, j < i → Delta i j = δ) (X : Matrix (Fin n) (Fin p) ℝ) :
    rawStress W Delta X = eta2Sq W X + (dbar W X - δ) ^ 2 := by
  rw [rawStress_def, eta2Sq_def]
  have hpt : ∀ i (j : Fin n), j < i →
      W i j * (Delta i j - pairDist i j X) ^ 2 =
        W i j * (pairDist i j X - dbar W X) ^ 2 +
          2 * (dbar W X - δ) * (W i j * pairDist i j X - W i j * dbar W X) +
          (dbar W X - δ) ^ 2 * W i j := fun i j hji ↦ by
    rw [hconst i j hji]
    ring
  have h1 : rawStress W Delta X =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        (W i j * (pairDist i j X - dbar W X) ^ 2 +
          2 * (dbar W X - δ) * (W i j * pairDist i j X - W i j * dbar W X) +
          (dbar W X - δ) ^ 2 * W i j) :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ hpt i j (mem_filter.mp hj).2
  rw [rawStress_def] at h1
  rw [h1]
  simp only [sum_add_distrib]
  have hm1 : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      2 * (dbar W X - δ) * (W i j * pairDist i j X - W i j * dbar W X)) =
      2 * (dbar W X - δ) * (dbar W X - dbar W X *
        (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j)) := by
    calc (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
          2 * (dbar W X - δ) * (W i j * pairDist i j X - W i j * dbar W X))
        = 2 * (dbar W X - δ) * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
            (W i j * pairDist i j X - W i j * dbar W X) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
      _ = 2 * (dbar W X - δ) * (dbar W X - dbar W X *
            (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j)) := by
          congr 1
          simp only [sum_sub_distrib, ← sum_mul, mul_comm (dbar W X)]
          rfl
  have hm2 : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), (dbar W X - δ) ^ 2 * W i j) =
      (dbar W X - δ) ^ 2 * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
  rw [hm1, hm2, hsum]
  ring

/-- When all dissimilarities on `i > j` equal `\delta` and `\eta_2^2(X) > 0`, we have
`\sigma_2(X) = 1 + (\overline{d}(X) - \delta)^2 / \eta_2^2(X) \ge 1`. -/
theorem sigma2_eq_one_add_of_const_dissim {n p : ℕ}
    {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1) {δ : ℝ}
    (hconst : ∀ i j, j < i → Delta i j = δ) {X : Matrix (Fin n) (Fin p) ℝ}
    (heta2 : 0 < eta2Sq W X) :
    sigma2 W Delta X = 1 + (dbar W X - δ) ^ 2 / eta2Sq W X ∧ 1 ≤ sigma2 W Delta X := by
  have heq : sigma2 W Delta X = 1 + (dbar W X - δ) ^ 2 / eta2Sq W X := by
    rw [sigma2_def, rawStress_eq_eta2Sq_add_sq_of_const_dissim hsum hconst X,
      add_div, div_self heta2.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) heta2.le)

private noncomputable def bumpConfig (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i s ↦ if i.val = 0 ∧ s.val = 0 then 1 else 0

private lemma pairDist_bumpConfig_one_zero {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) :
    pairDist ⟨1, by omega⟩ ⟨0, by omega⟩ (bumpConfig n p) = 1 := by
  have hsum : (∑ s : Fin p,
      (bumpConfig n p ⟨1, by omega⟩ s - bumpConfig n p ⟨0, by omega⟩ s) ^ 2) = 1 := by
    have hterm : ∀ s : Fin p,
        (bumpConfig n p ⟨1, by omega⟩ s - bumpConfig n p ⟨0, by omega⟩ s) ^ 2 =
        if s = ⟨0, hp⟩ then (1 : ℝ) else 0 := fun s ↦ by
      by_cases hs : s = ⟨0, hp⟩
      · subst hs; simp [bumpConfig]
      · have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
        simp [bumpConfig, hs, hs0]
    simp_rw [hterm]
    simp
  rw [pairDist_def, hsum, Real.sqrt_one]

private lemma pairDist_bumpConfig_two_one {n p : ℕ} (hn : 3 ≤ n) :
    pairDist ⟨2, by omega⟩ ⟨1, by omega⟩ (bumpConfig n p) = 0 := by
  rw [pairDist_def, Real.sqrt_eq_zero']
  refine sum_nonpos fun s _ ↦ ?_
  have h1 : bumpConfig n p ⟨2, by omega⟩ s = 0 := by simp [bumpConfig]
  have h2 : bumpConfig n p ⟨1, by omega⟩ s = 0 := by simp [bumpConfig]
  rw [h1, h2]
  norm_num

/-- For `n \ge 3`, `p \ge 1`, equal weights, and constant positive dissimilarities `\delta > 0`,
the global infimum `1` of `\sigma_2` on `\{\eta_2^2 > 0\}` is attained. -/
theorem exists_sigma2_eq_one_of_const_dissim {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p)
    {δ : ℝ} (hδ : 0 < δ) :
    let Delta : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = j then 0 else δ
    ∃ X : Matrix (Fin n) (Fin p) ℝ,
      0 < eta2Sq (equalWeights n) X ∧ sigma2 (equalWeights n) Delta X = 1 := by
  intro Delta
  have hW := isMDSWeights_equalWeights (by omega : 2 ≤ n)
  let X0 : Matrix (Fin n) (Fin p) ℝ := bumpConfig n p
  have h1_lt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have h2_lt : (⟨1, by omega⟩ : Fin n) < ⟨2, by omega⟩ := Fin.mk_lt_mk.mpr Nat.one_lt_two
  have hcard1 : 1 ≤ n * (n - 1) / 2 := by
    have hmul : 6 ≤ n * (n - 1) := by
      calc 6 = 3 * 2 := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hdbar0 : 0 < dbar (equalWeights n) X0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i : Fin n ↦
        ∑ j ∈ univ.filter (· < i), equalWeights n i j * pairDist i j X0)
      (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (pairDist_nonneg i j X0))
      (mem_univ ⟨1, by omega⟩))
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j : Fin n ↦
        equalWeights n ⟨1, by omega⟩ j * pairDist ⟨1, by omega⟩ j X0)
      (fun j _ ↦ mul_nonneg (hW.1 _ j) (pairDist_nonneg _ j X0))
      (mem_filter.mpr ⟨mem_univ ⟨0, by omega⟩, h1_lt⟩))
    have hw : 0 < equalWeights n ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      simp only [equalWeights_def, Matrix.of_apply, Fin.mk.injEq, one_ne_zero, ite_false]
      exact inv_pos.mpr (Nat.cast_pos.mpr hcard1)
    have hd : pairDist ⟨1, by omega⟩ ⟨0, by omega⟩ X0 = 1 := pairDist_bumpConfig_one_zero hn hp
    rw [hd, mul_one]
    exact hw
  have heta2_0 : 0 < eta2Sq (equalWeights n) X0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i : Fin n ↦
        ∑ j ∈ univ.filter (· < i),
          equalWeights n i j * (pairDist i j X0 - dbar (equalWeights n) X0) ^ 2)
      (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (sq_nonneg _))
      (mem_univ ⟨2, by omega⟩))
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j : Fin n ↦
        equalWeights n ⟨2, by omega⟩ j *
          (pairDist ⟨2, by omega⟩ j X0 - dbar (equalWeights n) X0) ^ 2)
      (fun j _ ↦ mul_nonneg (hW.1 _ j) (sq_nonneg _))
      (mem_filter.mpr ⟨mem_univ ⟨1, by omega⟩, h2_lt⟩))
    have hw : 0 < equalWeights n ⟨2, by omega⟩ ⟨1, by omega⟩ := by
      simp only [equalWeights_def, Matrix.of_apply, Fin.mk.injEq, OfNat.ofNat_ne_one, ite_false]
      exact inv_pos.mpr (Nat.cast_pos.mpr hcard1)
    have hd0 : pairDist ⟨2, by omega⟩ ⟨1, by omega⟩ X0 = 0 := pairDist_bumpConfig_two_one hn
    rw [hd0, zero_sub, neg_sq]
    exact mul_pos hw (sq_pos_of_pos hdbar0)
  let α : ℝ := δ / dbar (equalWeights n) X0
  have hα : 0 < α := div_pos hδ hdbar0
  refine ⟨α • X0, ?_, ?_⟩
  · rw [eta2Sq_smul_of_pos hα]
    exact mul_pos (sq_pos_of_pos hα) heta2_0
  · have hconst : ∀ i j : Fin n, j < i → Delta i j = δ := fun i j hji ↦ by
      simp [Delta, hji.ne']
    have heta2_pos : 0 < eta2Sq (equalWeights n) (α • X0) := by
      rw [eta2Sq_smul_of_pos hα]
      exact mul_pos (sq_pos_of_pos hα) heta2_0
    rw [(sigma2_eq_one_add_of_const_dissim hW.2.2.2 hconst heta2_pos).1,
      dbar_smul_of_pos hα]
    have hd_eq : α * dbar (equalWeights n) X0 = δ := div_mul_cancel₀ δ hdbar0.ne'
    rw [hd_eq, sub_self, sq, zero_mul, zero_div, add_zero]

end Papers.arxiv_2407_18313
