module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import Papers.arxiv_2406_11032.HankelMinors
public import Papers.arxiv_2406_11032.SchwarzMatrix
public import Papers.arxiv_2406_11032.BesselLikeJacobiPoly

/-!
# Exact Hankel Minors, Canonical $a$-Potent Schwarz Matrix, Uniqueness, and Jordan Chain

This module completes Section 2 and the eigenvector/Jordan-chain
characterization of Section 3.2 (lines 1389–1391) of Alexander Dyachenko, Carlos M. da Fonseca,
and Mikhail Tyaglov, *$a$-potent Schwarz matrices and Bessel-like Jacobi polynomials*
(`arXiv:2406.11032`):

1. **Exact Hankel determinants and recurrence ratios** (`Theorem.Hankel.minors.exact`,
   `\eqref{Hankel.determinants.3}`, `Corollary.b_k`, `\eqref{coeff.k.2}`): `schwarzHankelDet_eq`,
   `schwarzHankelDet_ne_zero`, and `schwarzHankelDet_b_k`.
2. **Canonical $a$-potent Schwarz matrix and scaled variant** (`\eqref{binomial.matrix}`,
   `\tilde{J}_n` line 886): `aPotentParam`, `aPotentSchwarzMatrix`,
   `charpoly_aPotentSchwarzMatrix`, and `charpoly_schwarzTildeMatrix`.
3. **Uniqueness of $a$-potent Schwarz parameters** (line 869):
   `eq_aPotentParam_of_charpoly_eq_X_sub_C_pow`, proved via the continuant identity
   `P_{k+1} - X * Q_k = C (b 1) * Q_{k-1}` and downward polynomial coefficient extraction.
4. **Eigenvector and Jordan chain of generalized eigenvectors** (lines 1389–1391):
   `schwarzEigenVec` (`u_0 = u(a)`) and `schwarzGenEigenVec` (`u_k = d^k u(z)/dz^k |_{z=a}`).

## Main declarations

* `schwarzHankelDet_eq`, `schwarzHankelDet_ne_zero`, `schwarzHankelDet_b_k`
* `aPotentParam`, `aPotentParam_def`, `aPotentParam_zero`, `aPotentParam_succ`,
  `aPotentParam_eq_besselLikeCoeff`, `aPotentParam_ne_zero`, `aPotentSchwarzMatrix`,
  `aPotentSchwarzMatrix_def`, `charpoly_schwarzTildeMatrix_eq_charpoly_aPotent`,
  `charpoly_aPotentSchwarzMatrix`, `charpoly_schwarzTildeMatrix`
* `eq_aPotentParam_of_charpoly_eq_X_sub_C_pow`
* `schwarzEigenVec`, `schwarzGenEigenVec`, `mulVec_schwarzEigenVec`,
  `sub_diagonal_mulVec_schwarzGenEigenVec`

## Source correspondence

* Section 2:
  - `Theorem.Hankel.minors.exact` (`\eqref{Hankel.determinants.3}`) -> `schwarzHankelDet_eq`,
    `schwarzHankelDet_ne_zero`
  - `Corollary.b_k` (`\eqref{coeff.b_k}`, `\eqref{coeff.k.2}`) -> `schwarzHankelDet_b_k`
  - `\eqref{binomial.matrix}` -> `aPotentParam`, `aPotentSchwarzMatrix`
  - Uniqueness of `J_n` (line 869) -> `eq_aPotentParam_of_charpoly_eq_X_sub_C_pow`
  - `\tilde{J}_n` (line 886) -> `charpoly_schwarzTildeMatrix_eq_charpoly_aPotent`
* Section 3.2 (lines 1389–1391):
  - `\mathbf{u}_0`, `\mathbf{u}_k` -> `schwarzEigenVec`, `schwarzGenEigenVec`,
    `mulVec_schwarzEigenVec`, `sub_diagonal_mulVec_schwarzGenEigenVec`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

open Finset Matrix Polynomial
open scoped Matrix Polynomial

/-! ### 1. Exact Hankel determinants and recurrence parameters -/

section ExactHankel

private lemma sum_fin_val (m : ℕ) : ∑ i : Fin m, i.1 = m * (m - 1) / 2 := by
  suffices h2 : 2 * ∑ i : Fin m, i.1 = m * (m - 1) by
    exact Nat.eq_div_of_mul_eq_right two_ne_zero h2
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ i.1)]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma half_mul_add_eq (m : ℕ) : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
  apply Nat.mul_left_cancel zero_lt_two
  have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have : m * (m + 1) = (m + 1) * (m + 1 - 1) := by rw [Nat.add_sub_cancel, mul_comm]
    rw [this]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  rw [mul_add, h1, h2]
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma det_alphaHankelMatrix_eq_binom {K : Type*} [CommRing K] (n : ℕ) (a : K) (m : ℕ) :
    (alphaHankelMatrix n a m).det =
      (-1 : K) ^ m * (2 : K) ^ (m * (m - 1)) * a ^ (m ^ 2) * (binomHankelMatrix K n m).det := by
  have hmat : alphaHankelMatrix n a m =
      Matrix.of (fun i j : Fin m ↦
        (-a * (2 * a) ^ i.1) * ((2 * a) ^ j.1 * binomHankelMatrix K n m i j)) := by
    ext i j
    rw [alphaHankelMatrix_apply, Matrix.of_apply, binomHankelMatrix_apply,
      alphaCoeff_eq_neg_mul_of_one_le n a (by omega)]
    rw [show i.1 + j.1 + 1 - 1 = i.1 + j.1 by omega, mul_pow, mul_pow, pow_add, pow_add,
      pow_succ]
    ring
  let B : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j ↦ (2 * a) ^ j.1 * binomHankelMatrix K n m i j
  have hmat2 : alphaHankelMatrix n a m =
      Matrix.of fun i j : Fin m ↦ (-a * (2 * a) ^ i.1) * B i j := hmat
  rw [hmat2, Matrix.det_mul_column, show B.det = (∏ j : Fin m, (2 * a) ^ j.1) *
      (binomHankelMatrix K n m).det from Matrix.det_mul_row _ _,
    prod_mul_distrib, prod_const, card_fin]
  have hsum_val : (∏ i : Fin m, (2 * a) ^ i.1) = (2 * a) ^ (m * (m - 1) / 2) := by
    rw [prod_pow_eq_pow_sum, sum_fin_val]
  rw [hsum_val]
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hsq : m + m * (m - 1) = m ^ 2 := by
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, sq]
      ring
  calc ((-a) ^ m * (2 * a) ^ (m * (m - 1) / 2)) *
          ((2 * a) ^ (m * (m - 1) / 2) * (binomHankelMatrix K n m).det)
      = (-1 * a) ^ m * ((2 * a) ^ (m * (m - 1) / 2) * (2 * a) ^ (m * (m - 1) / 2)) *
          (binomHankelMatrix K n m).det := by ring
    _ = (-1 : K) ^ m * a ^ m * (2 * a) ^ (2 * (m * (m - 1) / 2)) *
          (binomHankelMatrix K n m).det := by rw [mul_pow, ← pow_add, ← two_mul]
    _ = (-1 : K) ^ m * a ^ m * ((2 : K) ^ (m * (m - 1)) * a ^ (m * (m - 1))) *
          (binomHankelMatrix K n m).det := by rw [heven, mul_pow]
    _ = (-1 : K) ^ m * (2 : K) ^ (m * (m - 1)) * (a ^ m * a ^ (m * (m - 1))) *
          (binomHankelMatrix K n m).det := by ring
    _ = (-1 : K) ^ m * (2 : K) ^ (m * (m - 1)) * a ^ (m ^ 2) *
          (binomHankelMatrix K n m).det := by rw [← pow_add, hsq]

/-- **Exact formula for the Hankel determinants**
(`Theorem.Hankel.minors.exact`, `\eqref{Hankel.determinants.3}`): for `1 ≤ m ≤ n`,
`schwarzHankelDet n a m =`
`(-1) ^ (m * (m + 1) / 2) * a ^ (m ^ 2) * 2 ^ (m * (m - 1)) * (n.choose m : K) *`
`∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)`. -/
theorem schwarzHankelDet_eq {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : K) :
    schwarzHankelDet n a m =
      (-1 : K) ^ (m * (m + 1) / 2) * a ^ (m ^ 2) * (2 : K) ^ (m * (m - 1)) *
        (n.choose m : K) *
        ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K) := by
  rw [det_schwarzHankelMatrix_eq_det_alphaHankelMatrix, det_alphaHankelMatrix_eq_binom,
    det_binomHankelMatrix hm hmn]
  have hsign : m + m * (m - 1) / 2 = m * (m + 1) / 2 := half_mul_add_eq m
  calc (-1 : K) ^ m * (2 : K) ^ (m * (m - 1)) * a ^ (m ^ 2) *
          ((-1 : K) ^ (m * (m - 1) / 2) * (n.choose m : K) *
            ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K))
      = ((-1 : K) ^ m * (-1 : K) ^ (m * (m - 1) / 2)) * a ^ (m ^ 2) * (2 : K) ^ (m * (m - 1)) *
          (n.choose m : K) *
          ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K) := by ring
    _ = _ := by rw [← pow_add, hsign]

/-- Nonvanishing of `schwarzHankelDet n a m` for `a ≠ 0` and `1 ≤ m ≤ n`. -/
theorem schwarzHankelDet_ne_zero {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {a : K} (ha : a ≠ 0) :
    schwarzHankelDet n a m ≠ 0 := by
  rw [schwarzHankelDet_eq hm hmn]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ ha
  · exact pow_ne_zero _ (by norm_num)
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmn))
  · refine prod_ne_zero_iff.mpr fun k hk ↦ div_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    · have hkm : k < m := mem_range.mp hk
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))

private lemma schwarzHankelDet_succ_div {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hmn : m < n) {a : K} (ha : a ≠ 0) :
    schwarzHankelDet n a (m + 1) / schwarzHankelDet n a m =
      (-1 : K) ^ (m + 1) * (4 : K) ^ m * a ^ (2 * m + 1) *
        (((n : K) - (m : K)) / ((2 * m + 1).factorial : K)) *
        ((n + m).choose (n - m) : K) * ((m.factorial : K) ^ 2) := by
  cases m with
  | zero =>
    rw [schwarzHankelDet_zero, div_one, schwarzHankelDet_eq (by omega) (by omega)]
    simp
  | succ m' =>
    set m := m' + 1
    have hm1 : 1 ≤ m := Nat.succ_pos m'
    have hm_le : m ≤ n := hmn.le
    rw [schwarzHankelDet_eq (by omega) hmn, schwarzHankelDet_eq hm1 hm_le]
    have hsign : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h := (half_mul_add_eq (m + 1)).symm
      rw [Nat.add_sub_cancel, mul_comm (m + 1) m] at h
      rw [h, add_comm]
    have ha_exp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    have h2_exp : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      simp only [m, Nat.add_sub_cancel]
      ring
    have h4 : (2 : K) ^ (2 * m) = (4 : K) ^ m := by
      rw [pow_mul]
      norm_num
    have hprod_num :
        ∏ k ∈ range (m + 1), ((n + k).choose (n - k) : K) / ((m + 1 + k).choose (m + 1 - k) : K) =
          (((n + m).choose (n - m) : K) / ((2 * m + 1 : ℕ) : K)) *
            ∏ k ∈ range m, ((n + k).choose (n - k) : K) /
              ((m + 1 + k).choose (m + 1 - k) : K) := by
      rw [prod_range_succ, mul_comm]
      congr 1
      have hsub : m + 1 - m = 1 := by omega
      have hadd : m + 1 + m = 2 * m + 1 := by omega
      rw [hsub, hadd, Nat.choose_one_right]
    have hprod_ratio :
        (∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + 1 + k).choose (m + 1 - k) : K)) /
            (∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)) =
          ∏ k ∈ range m, ((m + 1 - k : ℕ) : K) / ((m + 1 + k : ℕ) : K) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun k hk ↦ ?_
      have hkm : k < m := mem_range.mp hk
      have hnk_ne : ((n + k).choose (n - k) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hm1_ne : ((m + 1 + k).choose (m + 1 - k) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hm_ne : ((m + k).choose (m - k) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hnat : (m + k).choose (m - k) * (m + 1 + k) =
          (m + 1 + k).choose (m + 1 - k) * (m + 1 - k) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m - k ≤ m + k)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 - k ≤ m + 1 + k)
        have hsub1 : m + k - (m - k) = 2 * k := by omega
        have hsub2 : m + 1 + k - (m + 1 - k) = 2 * k := by omega
        rw [hsub1] at h1
        rw [hsub2] at h2
        have hpos : 0 < (m - k).factorial * (2 * k).factorial := by positivity
        apply Nat.mul_right_cancel hpos
        calc (m + k).choose (m - k) * (m + 1 + k) * ((m - k).factorial * (2 * k).factorial)
            = ((m + k).choose (m - k) * (m - k).factorial * (2 * k).factorial) *
                (m + 1 + k) := by ring
          _ = (m + k).factorial * (m + 1 + k) := by rw [h1]
          _ = (m + 1 + k).factorial := by
              rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ, mul_comm]
          _ = (m + 1 + k).choose (m + 1 - k) * (m + 1 - k).factorial * (2 * k).factorial := h2.symm
          _ = (m + 1 + k).choose (m + 1 - k) * (m + 1 - k) *
                ((m - k).factorial * (2 * k).factorial) := by
              rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
              ring
      have hnatK : ((m + k).choose (m - k) : K) * ((m + 1 + k : ℕ) : K) =
          ((m + 1 + k).choose (m + 1 - k) : K) * ((m + 1 - k : ℕ) : K) := by
        exact_mod_cast hnat
      have hden1 : ((m + 1 + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnk_ne, hm1_ne, hm_ne, hden1]
      exact hnatK
    have hprod_m :
        ∏ k ∈ range m, ((m + 1 - k : ℕ) : K) / ((m + 1 + k : ℕ) : K) =
          ((m + 1).factorial : K) * (m.factorial : K) / ((2 * m).factorial : K) := by
      rw [prod_div_distrib]
      have hnum : ∏ k ∈ range m, ((m + 1 - k : ℕ) : K) = ((m + 1).factorial : K) := by
        have hnat : ∏ k ∈ range m, (m + 1 - k) = (m + 1).factorial := by
          have href : ∏ k ∈ range m, (m + 1 - k) = ∏ t ∈ Ico 2 (m + 2), t := by
            refine prod_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
            · intro k hk
              rw [mem_range] at hk
              rw [mem_Ico]
              omega
            · intro a₁ ha₁ a₂ ha₂ heq
              rw [mem_range] at ha₁ ha₂
              omega
            · intro t ht
              rw [mem_Ico] at ht
              exact ⟨m + 1 - t, mem_range.mpr (by omega), by omega⟩
            · intro k _
              rfl
          rw [href]
          have hbot := Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < m + 2) (fun t : ℕ ↦ t)
          rw [show (1 + 1 : ℕ) = 2 by rfl, one_mul] at hbot
          rw [← hbot, prod_Ico_id_eq_factorial]
        exact_mod_cast hnat
      have hden : ∏ k ∈ range m, ((m + 1 + k : ℕ) : K) =
          ((2 * m).factorial : K) / (m.factorial : K) := by
        have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [eq_div_iff hfac_m]
        have hnat : (∏ k ∈ range m, (m + 1 + k)) * m.factorial = (2 * m).factorial := by
          rw [mul_comm, ← prod_Ico_id_eq_factorial m,
            show ∏ k ∈ range m, (m + 1 + k) = ∏ t ∈ Ico (m + 1) (2 * m + 1), t by
              rw [← Nat.Ico_zero_eq_range, Finset.prod_Ico_add (fun t ↦ t) 0 m (m + 1), zero_add,
                show m + (m + 1) = 2 * m + 1 by omega]]
          rw [prod_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1),
            prod_Ico_id_eq_factorial]
        exact_mod_cast hnat
      have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_2m : ((2 * m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hnum, hden]
      field_simp [hfac_m, hfac_2m]
    have hch_ratio : ((n.choose (m + 1) : K) / (n.choose m : K)) =
        ((n : K) - (m : K)) / ((m + 1 : ℕ) : K) := by
      have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcm_ne : (n.choose m : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hm_le))
      rw [div_eq_div_iff hcm_ne hm1_ne]
      have hnat : n.choose (m + 1) * (m + 1) = (n - m) * n.choose m := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n m
      have hz := congrArg (Nat.cast : ℕ → K) hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm_le] at hz
      exact hz
    have h2m1_ne : ((2 * m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2m1_fac_ne : ((2 * m + 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac_2m1 : ((2 * m + 1).factorial : K) =
        ((2 * m + 1 : ℕ) : K) * ((2 * m).factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_m1 : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hsign, ha_exp, h2_exp, hprod_num]
    calc (((-1 : K) ^ (m * (m + 1) / 2 + (m + 1)) * a ^ (m ^ 2 + (2 * m + 1)) *
              (2 : K) ^ (m * (m - 1) + 2 * m) * (n.choose (m + 1) : K) *
              (((n + m).choose (n - m) : K) / ((2 * m + 1 : ℕ) : K) *
                ∏ k ∈ range m, ((n + k).choose (n - k) : K) /
                  ((m + 1 + k).choose (m + 1 - k) : K))) /
            ((-1 : K) ^ (m * (m + 1) / 2) * a ^ (m ^ 2) * (2 : K) ^ (m * (m - 1)) *
              (n.choose m : K) *
              ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)))
        = (-1 : K) ^ (m + 1) * (4 : K) ^ m * a ^ (2 * m + 1) *
            ((n.choose (m + 1) : K) / (n.choose m : K)) *
            (((n + m).choose (n - m) : K) / ((2 * m + 1 : ℕ) : K)) *
            ((∏ k ∈ range m, ((n + k).choose (n - k) : K) /
                ((m + 1 + k).choose (m + 1 - k) : K)) /
              (∏ k ∈ range m, ((n + k).choose (n - k) : K) /
                ((m + k).choose (m - k) : K))) := by
          rw [pow_add (-1 : K), pow_add a, pow_add (2 : K), h4]
          have hs_ne : (-1 : K) ^ (m * (m + 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
          have ha_ne : a ^ (m ^ 2) ≠ 0 := pow_ne_zero _ ha
          have h2_ne : (2 : K) ^ (m * (m - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hc_ne : (n.choose m : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hm_le))
          have hp_ne :
              (∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)) ≠ 0 :=
            prod_ne_zero_iff.mpr fun k hk ↦ div_ne_zero
              (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))
              (Nat.cast_ne_zero.mpr (Nat.ne_of_gt
                (Nat.choose_pos (by have := mem_range.mp hk; omega))))
          field_simp [hs_ne, ha_ne, h2_ne, hc_ne, hp_ne]
      _ = (-1 : K) ^ (m + 1) * (4 : K) ^ m * a ^ (2 * m + 1) *
            (((n : K) - (m : K)) / ((m + 1 : ℕ) : K)) *
            (((n + m).choose (n - m) : K) / ((2 * m + 1 : ℕ) : K)) *
            (((m + 1).factorial : K) * (m.factorial : K) / ((2 * m).factorial : K)) := by
          rw [hch_ratio, hprod_ratio, hprod_m]
      _ = _ := by
          rw [hfac_2m1, hfac_m1]
          field_simp [hm1_ne, h2m1_ne, h2m1_fac_ne]

/-- **Corollary `Corol.b_k` (`\eqref{coeff.b_k}`, `\eqref{coeff.k.2}`)**:
for `1 ≤ m < n` and `a ≠ 0`,
`-(schwarzHankelDet n a (m - 1) * schwarzHankelDet n a (m + 1)) / (schwarzHankelDet n a m) ^ 2 =`
`a ^ 2 * ((n : K) ^ 2 - (m : K) ^ 2) / (4 * (m : K) ^ 2 - 1)`. -/
theorem schwarzHankelDet_b_k {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {a : K} (ha : a ≠ 0) :
    -(schwarzHankelDet n a (m - 1) * schwarzHankelDet n a (m + 1)) /
        (schwarzHankelDet n a m) ^ 2 =
      a ^ 2 * ((n : K) ^ 2 - (m : K) ^ 2) / (4 * (m : K) ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_sub_one]
  rw [Nat.succ_eq_add_one] at hm hmn ⊢
  have hDm_ne : schwarzHankelDet n a (k + 1) ≠ 0 := schwarzHankelDet_ne_zero hm hmn.le ha
  have hDk_ne : schwarzHankelDet n a k ≠ 0 := by
    cases k with
    | zero => simp
    | succ k' => exact schwarzHankelDet_ne_zero (Nat.succ_pos k') (by omega) ha
  have hratio_eq :
      -(schwarzHankelDet n a k * schwarzHankelDet n a (k + 1 + 1)) /
          (schwarzHankelDet n a (k + 1)) ^ 2 =
        -(schwarzHankelDet n a (k + 1 + 1) / schwarzHankelDet n a (k + 1)) /
          (schwarzHankelDet n a (k + 1) / schwarzHankelDet n a k) := by
    field_simp [hDm_ne, hDk_ne]
  have hr1 := schwarzHankelDet_succ_div hmn ha
  have hr2 := schwarzHankelDet_succ_div (show k < n by omega) ha
  rw [hr1, hr2] at hratio_eq
  rw [hratio_eq]
  have hch_ratio :
      ((n + (k + 1)).choose (n - (k + 1)) : K) / ((n + k).choose (n - k) : K) =
        ((n : K) + ((k + 1 : ℕ) : K)) * ((n : K) - (k : K)) /
          ((2 * ((k + 1 : ℕ) : K)) * (2 * (k : K) + 1)) := by
    have h1_ne : ((n + k).choose (n - k) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have h2m_ne : (2 * ((k + 1 : ℕ) : K)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have h2k1_ne : (2 * (k : K) + 1) ≠ 0 := by
      have : (2 * (k : K) + 1) = ((2 * k + 1 : ℕ) : K) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [div_eq_div_iff h1_ne (mul_ne_zero h2m_ne h2k1_ne)]
    have hsub1 : (n + (k + 1)) - (n - (k + 1)) = 2 * k + 2 := by omega
    have hsub2 : (n + k) - (n - k) = 2 * k := by omega
    have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : n - (k + 1) ≤ n + (k + 1))
    have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ n + k)
    rw [hsub1] at hf1
    rw [hsub2] at hf2
    have hnat :
        (n + (k + 1)).choose (n - (k + 1)) * ((2 * (k + 1)) * (2 * k + 1)) =
          (n + k).choose (n - k) * ((n + (k + 1)) * (n - k)) := by
      have hpos : 0 < (n - (k + 1)).factorial * (2 * k).factorial := by positivity
      apply Nat.mul_right_cancel hpos
      have hfac_n : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ,
          show n - (k + 1) + 1 = n - k by omega]
      have hfac_m : (2 * k + 2).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      have hfac_add : (n + (k + 1)).factorial = (n + (k + 1)) * (n + k).factorial := by
        rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
      calc (n + (k + 1)).choose (n - (k + 1)) * ((2 * (k + 1)) * (2 * k + 1)) *
              ((n - (k + 1)).factorial * (2 * k).factorial)
          = (n + (k + 1)).choose (n - (k + 1)) * (n - (k + 1)).factorial *
              (2 * (k + 1) * (2 * k + 1) * (2 * k).factorial) := by ring
        _ = (n + (k + 1)).choose (n - (k + 1)) * (n - (k + 1)).factorial *
              (2 * k + 2).factorial := by rw [← hfac_m]
        _ = (n + (k + 1)).factorial := hf1
        _ = (n + (k + 1)) * (n + k).factorial := hfac_add
        _ = (n + (k + 1)) * ((n + k).choose (n - k) * (n - k).factorial * (2 * k).factorial) := by
            rw [← hf2]
        _ = (n + k).choose (n - k) * ((n + (k + 1)) * (n - k)) *
              ((n - (k + 1)).factorial * (2 * k).factorial) := by
            rw [hfac_n]
            ring
    have hz := congrArg (Nat.cast : ℕ → K) hnat
    push_cast [Nat.cast_sub (by omega : k ≤ n)] at hz ⊢
    rw [mul_comm (((n + k).choose (n - k) : K))] at hz
    exact hz
  have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2k1_ne : ((2 * k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2k3_ne : ((2 * (k + 1) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2k2_ne : ((2 * (k + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hfac_m : ((k + 1).factorial : K) = ((k + 1 : ℕ) : K) * (k.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_2m1 : ((2 * (k + 1) + 1).factorial : K) =
      ((2 * (k + 1) + 1 : ℕ) : K) * ((2 * (k + 1) : ℕ) : K) * ((2 * k + 1).factorial : K) := by
    rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega, Nat.factorial_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hnk_ne : (n : K) - (k : K) ≠ 0 := by
    rw [← Nat.cast_sub (by omega : k ≤ n)]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hfac_k_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_2k1_ne : ((2 * k + 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_den_ne : ((n + k).choose (n - k) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hsign_ne : (-1 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4_ne : (4 : K) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha_ne : a ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ ha
  have hmain :
      -((-1 : K) ^ (k + 1 + 1) * (4 : K) ^ (k + 1) * a ^ (2 * (k + 1) + 1) *
              (((n : K) - ((k + 1 : ℕ) : K)) / ((2 * (k + 1) + 1).factorial : K)) *
              ((n + (k + 1)).choose (n - (k + 1)) : K) * ((k + 1).factorial : K) ^ 2) /
          ((-1 : K) ^ (k + 1) * (4 : K) ^ k * a ^ (2 * k + 1) *
            (((n : K) - (k : K)) / ((2 * k + 1).factorial : K)) *
            ((n + k).choose (n - k) : K) * (k.factorial : K) ^ 2) =
        4 * a ^ 2 * ((n : K) - ((k + 1 : ℕ) : K)) * ((k + 1 : ℕ) : K) ^ 2 /
          (((2 * (k + 1) + 1 : ℕ) : K) * ((2 * (k + 1) : ℕ) : K) * ((n : K) - (k : K))) *
          (((n + (k + 1)).choose (n - (k + 1)) : K) / ((n + k).choose (n - k) : K)) := by
    rw [pow_succ (-1 : K), pow_succ (4 : K), hfac_m, hfac_2m1,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add a]
    field_simp [hsign_ne, h4_ne, ha_ne, hnk_ne, hfac_k_ne, hfac_2k1_ne, hch_den_ne,
      h2k2_ne, h2k3_ne]
  rw [hmain, hch_ratio]
  have h2k1_cast : 2 * (k : K) + 1 = ((2 * k + 1 : ℕ) : K) := by push_cast; ring
  have h4m2_fac : 4 * ((k + 1 : ℕ) : K) ^ 2 - 1 =
      ((2 * k + 1 : ℕ) : K) * ((2 * (k + 1) + 1 : ℕ) : K) := by push_cast; ring
  rw [h2k1_cast, h4m2_fac]
  push_cast at hk1_ne h2k1_ne h2k3_ne h2k2_ne ⊢
  field_simp [hk1_ne, h2k1_ne, h2k3_ne, h2k2_ne, hnk_ne]
  ring

end ExactHankel

/-! ### 2. Canonical $a$-potent Schwarz matrix, scaled variant, and uniqueness -/

section CanonicalMatrix

/-- The canonical $a$-potent Schwarz parameter sequence (`\eqref{coeff.0}`, `\eqref{coeff.k.2}`):
`b 0 = -a * n` and `b m = a ^ 2 * (n ^ 2 - m ^ 2) / (4 * m ^ 2 - 1)` for `m ≥ 1`. -/
noncomputable def aPotentParam {K : Type*} [Field K] (a : K) (n : ℕ) : ℕ → K
  | 0 => -a * (n : K)
  | m + 1 =>
      a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)

/-- Definitional equation for `aPotentParam`. -/
theorem aPotentParam_def {K : Type*} [Field K] (a : K) (n k : ℕ) :
    aPotentParam a n k = match k with
      | 0 => -a * (n : K)
      | m + 1 =>
          a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1) :=
  match k with | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem aPotentParam_zero {K : Type*} [Field K] (a : K) (n : ℕ) :
    aPotentParam a n 0 = -a * (n : K) := rfl

@[simp, grind =]
theorem aPotentParam_succ {K : Type*} [Field K] (a : K) (n m : ℕ) :
    aPotentParam a n (m + 1) =
      a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1) := rfl

/-- Nonvanishing of `aPotentParam a n m` for `1 ≤ m < n` and `a ≠ 0` over a `CharZero` field. -/
theorem aPotentParam_ne_zero {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    aPotentParam a n m ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_eq_add_one] at hm hmn ⊢
  rw [aPotentParam_succ]
  have hnum_diff : (n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2 =
      ((n - (k + 1) : ℕ) : K) * ((n + (k + 1) : ℕ) : K) := by
    push_cast [Nat.cast_sub hmn.le]
    ring
  have hden_fac : 4 * ((k + 1 : ℕ) : K) ^ 2 - 1 =
      ((2 * k + 1 : ℕ) : K) * ((2 * k + 3 : ℕ) : K) := by
    push_cast
    ring
  rw [hnum_diff, hden_fac]
  refine div_ne_zero ?_ ?_
  · refine mul_ne_zero (pow_ne_zero 2 ha) (mul_ne_zero ?_ ?_)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact Nat.cast_ne_zero.mpr (by omega)
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))

/-- The canonical $n \times n$ $a$-potent Schwarz matrix `J_n` (`\eqref{binomial.matrix}`). -/
noncomputable def aPotentSchwarzMatrix {K : Type*} [Field K] (a : K) (n : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  schwarzMatrix (aPotentParam a n) n

/-- Definitional equation for `aPotentSchwarzMatrix`. -/
theorem aPotentSchwarzMatrix_def {K : Type*} [Field K] (a : K) (n : ℕ) :
    aPotentSchwarzMatrix a n = schwarzMatrix (aPotentParam a n) n := rfl

/-- The scaled tridiagonal matrix `\tilde{J}_n` (line 886) has the exact same characteristic
polynomial as `aPotentSchwarzMatrix a n` over any characteristic-zero field. -/
theorem charpoly_schwarzTildeMatrix_eq_charpoly_aPotent {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) :
    (schwarzTildeMatrix a n).charpoly = (aPotentSchwarzMatrix a n).charpoly := by
  rw [charpoly, charpoly, aPotentSchwarzMatrix_def]
  have htilde : (schwarzTildeMatrix a n).charmatrix =
      tridiagonalMatrix
        (fun j ↦ C (a * ((n + 1 + j : ℕ) : K) / (2 * (j : K) + 3)))
        (fun i ↦ if i = 0 then X - C (a * (n : K)) else X)
        (fun i ↦ C (-a * ((n : K) - 1 - (i : K)) / (2 * (i : K) + 1)))
        n := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, schwarzTildeMatrix_apply, tridiagonalMatrix_apply]
      simp only [↓reduceIte]
      split_ifs <;> simp
    · have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      rw [charmatrix_apply_ne _ _ _ hij, schwarzTildeMatrix_apply, tridiagonalMatrix_apply,
        ite_eq_right hij']
      split_ifs <;> simp [neg_div]
  have hmat : (schwarzMatrix (aPotentParam a n) n).charmatrix =
      tridiagonalMatrix
        (fun j ↦ C (aPotentParam a n (j + 1)))
        (fun i ↦ if i = 0 then X - C (a * (n : K)) else X)
        (fun _ ↦ (-1 : K[X]))
        n := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, schwarzMatrix_apply, tridiagonalMatrix_apply]
      simp only [↓reduceIte]
      split_ifs <;> simp [sub_eq_add_neg]
    · have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      rw [charmatrix_apply_ne _ _ _ hij, schwarzMatrix_apply, tridiagonalMatrix_apply,
        ite_eq_right hij']
      split_ifs <;> simp
  rw [htilde, hmat]
  let u : ℕ → K[X] := fun k ↦
    (tridiagonalMatrix
      (fun j ↦ C (aPotentParam a n (j + 1)))
      (fun i ↦ if i = 0 then X - C (a * (n : K)) else X)
      (fun _ ↦ (-1 : K[X])) k).det
  refine det_tridiagonalMatrix_eq_of_threeTerm (u := u)
    (det_tridiagonalMatrix_zero _ _ _) (fun _ ↦ det_tridiagonalMatrix_one _ _ _) ?_
  intro k hk
  dsimp only [u]
  rw [det_tridiagonalMatrix_add_two]
  congr 1
  congr 1
  rw [← C_1, ← C_neg, ← map_mul, ← map_mul]
  congr 1
  have h2k1 : (2 * (k : K) + 1) ≠ 0 := by
    have : 2 * (k : K) + 1 = ((2 * k + 1 : ℕ) : K) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h2k3 : (2 * (k : K) + 3) ≠ 0 := by
    have : 2 * (k : K) + 3 = ((2 * k + 3 : ℕ) : K) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hden : 4 * ((k + 1 : ℕ) : K) ^ 2 - 1 = (2 * (k : K) + 1) * (2 * (k : K) + 3) := by
    push_cast
    ring
  rw [aPotentParam_succ, hden]
  push_cast
  field_simp [h2k1, h2k3]
  ring

/-- Identification of `aPotentParam a n` with `besselLikeCoeff a n`. -/
theorem aPotentParam_eq_besselLikeCoeff {K : Type*} [Field K] (a : K) (n : ℕ) :
    aPotentParam a n = besselLikeCoeff a n := by
  ext i
  cases i with
  | zero => rw [aPotentParam_zero]; rfl
  | succ j => rw [aPotentParam_succ]; rfl

/-- Identification of `schwarzRecPoly (aPotentParam a n) k` with `besselLikePoly a n k`. -/
theorem schwarzRecPoly_aPotentParam_eq_besselLikePoly {K : Type*} [Field K] (a : K) (n k : ℕ) :
    schwarzRecPoly (aPotentParam a n) k = besselLikePoly a n k := by
  rw [aPotentParam_eq_besselLikeCoeff, besselLikePoly_eq_schwarzRecPoly]

/-- **Existence of $a$-potent Schwarz matrices** (`\eqref{binomial.matrix}`, line 872): over any
characteristic-zero field `K`, `(aPotentSchwarzMatrix a n).charpoly = (X - C a) ^ n`. -/
theorem charpoly_aPotentSchwarzMatrix {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (aPotentSchwarzMatrix a n).charpoly = (X - C a) ^ n := by
  rw [aPotentSchwarzMatrix_def, charpoly_schwarzMatrix_eq_schwarzRecPoly,
    schwarzRecPoly_aPotentParam_eq_besselLikePoly, besselLikePoly_self]

/-- The scaled tridiagonal matrix `\tilde{J}_n` (line 886) has characteristic polynomial
`(X - C a) ^ n` over any characteristic-zero field. -/
theorem charpoly_schwarzTildeMatrix {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (schwarzTildeMatrix a n).charpoly = (X - C a) ^ n := by
  rw [charpoly_schwarzTildeMatrix_eq_charpoly_aPotent, charpoly_aPotentSchwarzMatrix]

/-! ### 3. Uniqueness of the $a$-potent Schwarz matrix -/

section Uniqueness

private lemma shifted_continuant_step {R : Type*} [CommRing R] (b : ℕ → R) (k s : ℕ) :
    schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + s)) (k + 2) -
        X * schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + (s + 1))) (k + 1) =
      C (b (s + 1)) * schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + (s + 2))) k := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero =>
    simp [schwarzRecPoly_add_two, schwarzRecPoly_one, schwarzRecPoly_zero, Nat.add_comm 1 s]
  | one =>
    simp [schwarzRecPoly_add_two, schwarzRecPoly_one, schwarzRecPoly_zero,
      Nat.add_comm 1 s, Nat.add_comm 2 s, show 1 + (s + 1) = s + 2 by omega]
    ring
  | more m ih0 ih1 =>
    rw [schwarzRecPoly_add_two (fun i ↦ if i = 0 then 0 else b (i + s)) (m + 2),
      schwarzRecPoly_add_two (fun i ↦ if i = 0 then 0 else b (i + (s + 1))) (m + 1),
      schwarzRecPoly_add_two (fun i ↦ if i = 0 then 0 else b (i + (s + 2))) m]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h2 : m + 1 + 1 = m + 2 := by omega
    have h3 : m + 1 + 1 + 1 = m + 3 := by omega
    have ih0s := ih0 s
    have ih1s := ih1 s
    rw [h3, h2] at ih1s ⊢
    have hb2 : m + 2 + (s + 1) = m + 3 + s := by omega
    have hb3 : m + 1 + (s + 2) = m + 3 + s := by omega
    rw [hb2, hb3]
    linear_combination X * ih1s + C (b (m + 3 + s)) * ih0s

private lemma tail_recPoly_eq_by_shift {K : Type*} [Field K] {b₁ b₂ : ℕ → K} {r : ℕ}
    (hP : schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ i) (r + 1) =
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ i) (r + 1))
    (hQ : schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + 1)) r =
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + 1)) r)
    (hb2 : ∀ j, 1 ≤ j → j ≤ r → b₂ j ≠ 0) :
    ∀ s : ℕ, s ≤ r →
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + s)) (r + 1 - s) =
        schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + s)) (r + 1 - s) ∧
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 1))) (r - s) =
        schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 1))) (r - s) ∧
      (1 ≤ s → b₁ s = b₂ s) := by
  intro s hs
  induction s with
  | zero =>
    refine ⟨?_, ?_, fun h ↦ by omega⟩
    · simpa using hP
    · simpa using hQ
  | succ s ih =>
    have ih' := ih (by omega)
    obtain ⟨hhi, hmid, _⟩ := ih'
    set k := r - (s + 1)
    have hhi_idx : r + 1 - s = k + 2 := by omega
    have hmid_idx : r - s = k + 1 := by omega
    have hnext_idx : r + 1 - (s + 1) = k + 1 := by omega
    rw [hhi_idx] at hhi
    rw [hmid_idx] at hmid
    rw [hnext_idx]
    have hcont₁ := shifted_continuant_step b₁ k s
    have hcont₂ := shifted_continuant_step b₂ k s
    rw [hhi, hmid] at hcont₁
    have hmul : C (b₁ (s + 1)) *
          schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 2))) k =
        C (b₂ (s + 1)) *
          schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 2))) k :=
      hcont₁.symm.trans hcont₂
    have hbs : b₁ (s + 1) = b₂ (s + 1) := by
      have hcoeff := congrArg (fun p : K[X] ↦ p.coeff k) hmul
      simp only [coeff_C_mul] at hcoeff
      have hmon₁ :
          (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 2))) k).coeff k = 1 := by
        have hdeg := natDegree_schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 2))) k
        have hlc :
            (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 2))) k).coeff
              (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₁ (i + (s + 2))) k).natDegree = 1 :=
          (monic_schwarzRecPoly _ k).leadingCoeff
        rwa [hdeg] at hlc
      have hmon₂ :
          (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 2))) k).coeff k = 1 := by
        have hdeg := natDegree_schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 2))) k
        have hlc :
            (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 2))) k).coeff
              (schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + (s + 2))) k).natDegree = 1 :=
          (monic_schwarzRecPoly _ k).leadingCoeff
        rwa [hdeg] at hlc
      rw [hmon₁, hmon₂, mul_one, mul_one] at hcoeff
      exact hcoeff
    refine ⟨hmid, ?_, fun _ ↦ hbs⟩
    rw [hbs] at hmul
    have hC_ne : (C (b₂ (s + 1)) : K[X]) ≠ 0 := C_ne_zero.mpr (hb2 (s + 1) (by omega) hs)
    simpa [k, show s + 1 + 1 = s + 2 by omega] using mul_left_cancel₀ hC_ne hmul

/-- **Uniqueness of $a$-potent Schwarz matrices** (Section 2, line 869): over any
characteristic-zero field `K`, if `1 ≤ n`, `a ≠ 0`, and `schwarzMatrix b n` has characteristic
polynomial `(X - C a) ^ n`, then `b m = aPotentParam a n m` for every `m < n`. -/
theorem eq_aPotentParam_of_charpoly_eq_X_sub_C_pow {K : Type*} [Field K] [CharZero K]
    {b : ℕ → K} {n : ℕ} (hn : 1 ≤ n) {a : K} (ha : a ≠ 0)
    (hb : (schwarzMatrix b n).charpoly = (X - C a) ^ n) :
    ∀ m < n, b m = aPotentParam a n m := by
  have hcanon := charpoly_aPotentSchwarzMatrix a n
  set b₂ := aPotentParam a n
  have hb0 : b 0 = b₂ 0 := by
    dsimp only [b₂]
    rw [b_zero_eq_neg_mul_natCast hn hb, aPotentParam_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htwo_ne : (C (2 : K) : K[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  have hq_eq : schwarzqPart b (r + 1) = schwarzqPart b₂ (r + 1) := by
    apply mul_left_cancel₀ htwo_ne
    rw [two_mul_schwarzqPart_eq b (by omega), two_mul_schwarzqPart_eq b₂ (by omega),
      hb, ← aPotentSchwarzMatrix_def, hcanon]
  have hP_eq : schwarzRecPoly (fun i ↦ if i = 0 then 0 else b i) (r + 1) =
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ i) (r + 1) := by
    have hadd₁ := charpoly_schwarzMatrix_eq_add b (by omega : 1 ≤ r + 1)
    have hadd₂ := charpoly_schwarzMatrix_eq_add b₂ (by omega : 1 ≤ r + 1)
    rw [hb, schwarzQPart_eq_schwarzRecPoly, hq_eq] at hadd₁
    rw [← aPotentSchwarzMatrix_def, hcanon, schwarzQPart_eq_schwarzRecPoly] at hadd₂
    exact add_right_cancel (hadd₁.symm.trans hadd₂)
  have hb0_ne : (C (b₂ 0) : K[X]) ≠ 0 := by
    apply C_ne_zero.mpr
    dsimp only [b₂]
    rw [aPotentParam_zero, neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero ha (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)))
  have hQr_eq : schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + 1)) r =
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b₂ (i + 1)) r := by
    rw [schwarzqPart_succ_eq_schwarzRecPoly, schwarzqPart_succ_eq_schwarzRecPoly, hb0] at hq_eq
    exact mul_left_cancel₀ hb0_ne hq_eq
  have hshift := tail_recPoly_eq_by_shift hP_eq hQr_eq
    (fun j hj1 hj2 ↦ aPotentParam_ne_zero ha hj1 (by omega))
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · exact hb0
  · exact (hshift m (by omega)).2.2 (by omega)

end Uniqueness

/-! ### 4. Eigenvector and Jordan chain of generalized eigenvectors -/

section JordanChain

/-- The normalized polynomial vector `u(z) = (P_0(z), P_1(z), ..., P_{n-1}(z))^T` evaluated at
`z` (Section 3.2, line 1390). -/
noncomputable def schwarzEigenVec {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ) (z : R) :
    Fin n → R :=
  fun i ↦ (schwarzRecPoly b i).eval z

/-- The `k`-th derivative vector `u_k = d^k u(z) / dz^k |_{z = a}` (Section 3.2, line 1391). -/
noncomputable def schwarzGenEigenVec {R : Type*} [CommRing R] (b : ℕ → R) (n k : ℕ) (z : R) :
    Fin n → R :=
  fun i ↦ (derivative^[k] (schwarzRecPoly b i)).eval z

@[simp]
theorem schwarzEigenVec_zero_apply {R : Type*} [CommRing R] (b : ℕ → R) {n : ℕ} (hn : 0 < n)
    (z : R) :
    schwarzEigenVec b n z ⟨0, hn⟩ = 1 := by
  simp [schwarzEigenVec]

@[simp]
theorem schwarzGenEigenVec_zero {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ) (z : R) :
    schwarzGenEigenVec b n 0 z = schwarzEigenVec b n z := by
  ext i
  simp [schwarzGenEigenVec, schwarzEigenVec]

private lemma mulVec_schwarzRecPoly_poly {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ) (i : Fin n) :
    ((schwarzMatrix b n).map C).mulVec (fun j : Fin n ↦ schwarzRecPoly b j) i =
      X * schwarzRecPoly b i -
        if (i : ℕ) + 1 = n then schwarzRecPoly b n else 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, schwarzMatrix_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · by_cases hn1 : n = 1
    · subst hn1
      have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      simp [schwarzRecPoly_one, schwarzRecPoly_zero, sub_eq_add_neg, add_comm]
    · have h1lt : 1 < n := by omega
      have hsplit : ∑ j : Fin n,
          (C (if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 then -b 0 else 0)
            else if (i : ℕ) + 1 = (j : ℕ) then 1
            else if (i : ℕ) = (j : ℕ) + 1 then -b ((j : ℕ) + 1)
            else 0)) * schwarzRecPoly b j =
          C (-b 0) * schwarzRecPoly b 0 + C (1 : R) * schwarzRecPoly b 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨1, h1lt⟩ : Fin n)⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase (⟨1, h1lt⟩ : Fin n),
            (C (if (i : ℕ) = (x : ℕ) then (if (i : ℕ) = 0 then -b 0 else 0)
              else if (i : ℕ) + 1 = (x : ℕ) then 1
              else if (i : ℕ) = (x : ℕ) + 1 then -b ((x : ℕ) + 1)
              else 0)) * schwarzRecPoly b x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : x ≠ ⟨1, h1lt⟩ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hx_ne0 : (0 : ℕ) ≠ (x : ℕ) := fun h ↦ hx0 (Fin.ext h.symm)
          have hx_ne1 : (1 : ℕ) ≠ (x : ℕ) := fun h ↦ hx1 (Fin.ext h.symm)
          rw [hi0, zero_add, ite_eq_right hx_ne0, ite_eq_right hx_ne1,
            ite_eq_right (Nat.succ_ne_zero _).symm]
          simp
        rw [hrest, add_zero, add_comm]
        simp [hi0]
      rw [hsplit, ite_eq_right (by omega : (i : ℕ) + 1 ≠ n), hi0]
      simp [schwarzRecPoly_one, schwarzRecPoly_zero, sub_eq_add_neg, add_comm]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    rw [Nat.succ_eq_add_one] at hm
    by_cases hlast : m + 2 = n
    · have hsum : ∑ j : Fin n,
          (C (if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 then -b 0 else 0)
            else if (i : ℕ) + 1 = (j : ℕ) then 1
            else if (i : ℕ) = (j : ℕ) + 1 then -b ((j : ℕ) + 1)
            else 0)) * schwarzRecPoly b j =
          C (-b (m + 1)) * schwarzRecPoly b m := by
        rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
        · rw [hm, ite_eq_right (by omega : m + 1 ≠ m), ite_eq_right (by omega : m + 1 + 1 ≠ m),
            ite_eq_left rfl]
        · intro x _ hx
          rcases x with ⟨xv, hxv⟩
          have hxv_ne : xv ≠ m := fun h ↦ hx (by subst h; rfl)
          by_cases hxi : (i : ℕ) = xv
          · rw [hxi] at hm
            simp [hxi, hm]
          · have hxi1 : (i : ℕ) + 1 ≠ xv := by simp only [hm]; omega
            have hxi2 : (i : ℕ) ≠ xv + 1 := by simp only [hm]; omega
            rw [ite_eq_right hxi, ite_eq_right hxi1, ite_eq_right hxi2]
            simp
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hrec : schwarzRecPoly b n = schwarzRecPoly b (m + 2) :=
        congrArg (schwarzRecPoly b) hlast.symm
      rw [hsum, ite_eq_left (by omega : (i : ℕ) + 1 = n), hrec, schwarzRecPoly_add_two, hm]
      simp
    · have hm2lt : m + 2 < n := by omega
      have hsum : ∑ j : Fin n,
          (C (if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 then -b 0 else 0)
            else if (i : ℕ) + 1 = (j : ℕ) then 1
            else if (i : ℕ) = (j : ℕ) + 1 then -b ((j : ℕ) + 1)
            else 0)) * schwarzRecPoly b j =
          C (-b (m + 1)) * schwarzRecPoly b m + C (1 : R) * schwarzRecPoly b (m + 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin n)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr
              ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨m + 2, hm2lt⟩ : Fin n)⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase (⟨m, by omega⟩ : Fin n)).erase
            (⟨m + 2, hm2lt⟩ : Fin n),
            (C (if (i : ℕ) = (x : ℕ) then (if (i : ℕ) = 0 then -b 0 else 0)
              else if (i : ℕ) + 1 = (x : ℕ) then 1
              else if (i : ℕ) = (x : ℕ) + 1 then -b ((x : ℕ) + 1)
              else 0)) * schwarzRecPoly b x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxm2 : x.1 ≠ m + 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
          have hxm : x.1 ≠ m :=
            Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          by_cases hxm1 : x.1 = m + 1
          · rw [hm, hxm1, ite_eq_left rfl, ite_eq_right (by omega : m + 1 ≠ 0)]
            simp
          · have hxi : i.1 ≠ x.1 := by rw [hm]; omega
            have hxi1 : i.1 + 1 ≠ x.1 := by rw [hm]; omega
            have hxi2 : i.1 ≠ x.1 + 1 := by rw [hm]; omega
            rw [ite_eq_right hxi, ite_eq_right hxi1, ite_eq_right hxi2]
            simp
        rw [hrest, add_zero, add_comm]
        simp [hm, ite_eq_right (by omega : m + 1 + 1 ≠ m)]
      rw [hsum, ite_eq_right (by omega : (i : ℕ) + 1 ≠ n), hm, schwarzRecPoly_add_two]
      simp [add_comm]

private lemma iterate_derivative_X_mul {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) :
    derivative^[k + 1] (X * p) =
      X * derivative^[k + 1] p + C ((k + 1 : ℕ) : R) * derivative^[k] p := by
  induction k with
  | zero =>
    simp [derivative_mul, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative (k + 1) (X * p), ih, derivative_add,
      derivative_mul, derivative_X, one_mul, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative (k + 1) p,
      ← Function.iterate_succ_apply' derivative k p]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (k : ℕ) (a : R) (p : R[X]) :
    derivative^[k] (C a * p) = C a * derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative k (C a * p), ih, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative k p]

private lemma iterate_derivative_sub {R : Type*} [CommRing R] (k : ℕ) (p q : R[X]) :
    derivative^[k] (p - q) = derivative^[k] p - derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative k (p - q), ih, derivative_sub,
      ← Function.iterate_succ_apply' derivative k p,
      ← Function.iterate_succ_apply' derivative k q]

private lemma iterate_derivative_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (k : ℕ) (f : ι → R[X]) :
    derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative k (∑ i ∈ s, f i), ih, derivative_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Function.iterate_succ_apply' derivative k (f i)]

private lemma eval_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (a : R) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (evalRingHom a) f s

/-- **Eigenvector identity** (Section 3.2, line 1390): whenever `a` is a root of
`schwarzRecPoly b n`, `schwarzEigenVec b n a` is a right eigenvector of `schwarzMatrix b n`
with eigenvalue `a`. -/
theorem mulVec_schwarzEigenVec {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ) {a : R}
    (ha : (schwarzRecPoly b n).eval a = 0) :
    (schwarzMatrix b n).mulVec (schwarzEigenVec b n a) = a • schwarzEigenVec b n a := by
  ext i
  have hpoly := congrArg (eval a) (mulVec_schwarzRecPoly_poly b n i)
  simp only [mulVec, dotProduct, Matrix.map_apply, eval_sum_poly, eval_sub, eval_mul, eval_C,
    eval_X] at hpoly
  have htail : (if (i : ℕ) + 1 = n then schwarzRecPoly b n else 0).eval a = 0 := by
    split_ifs <;> simp [ha]
  rw [htail, sub_zero] at hpoly
  simpa [mulVec, dotProduct, schwarzEigenVec, Pi.smul_apply, smul_eq_mul] using hpoly

/-- **Jordan chain for generalized eigenvectors** (Section 3.2, line 1391): for `1 ≤ k`,
whenever `(derivative^[k] (schwarzRecPoly b n)).eval a = 0` (in particular for
`1 ≤ k < n` when `schwarzRecPoly b n = (X - C a) ^ n`),
`(schwarzMatrix b n - a • 1).mulVec (schwarzGenEigenVec b n k a) =`
`(k : R) • schwarzGenEigenVec b n (k - 1) a`. -/
theorem sub_diagonal_mulVec_schwarzGenEigenVec {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) {a : R}
    (ha : (derivative^[k] (schwarzRecPoly b n)).eval a = 0) :
    (schwarzMatrix b n - a • 1).mulVec (schwarzGenEigenVec b n k a) =
      (k : R) • schwarzGenEigenVec b n (k - 1) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_sub_one]
  ext i
  have hderiv := congrArg (fun p : R[X] ↦ (derivative^[m + 1] p).eval a)
    (mulVec_schwarzRecPoly_poly b n i)
  have hLHS :
      (derivative^[m + 1]
        (((schwarzMatrix b n).map C).mulVec (fun j : Fin n ↦ schwarzRecPoly b j) i)).eval a =
      (schwarzMatrix b n).mulVec (schwarzGenEigenVec b n (m + 1) a) i := by
    simp only [mulVec, dotProduct, Matrix.map_apply, iterate_derivative_sum,
      iterate_derivative_C_mul, eval_sum_poly, eval_mul, eval_C, schwarzGenEigenVec]
  rw [hLHS, iterate_derivative_sub, iterate_derivative_X_mul, eval_sub, eval_add, eval_mul,
    eval_X, eval_mul, eval_C] at hderiv
  have htail :
      (derivative^[m + 1] (if (i : ℕ) + 1 = n then schwarzRecPoly b n else 0)).eval a =
        0 := by
    split_ifs
    · simpa [Nat.succ_eq_add_one] using ha
    · simp
  rw [htail, sub_zero] at hderiv
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    schwarzGenEigenVec] at hderiv ⊢
  linear_combination hderiv

end JordanChain

end CanonicalMatrix

end Papers.arxiv_2406_11032
