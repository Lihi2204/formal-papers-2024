module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia yaning, Shengyong Pan, "The Smith
   normal form of the Q-walk matrix of the Dynkin graph $A_n$", arXiv:2411.17737,
   https://arxiv.org/abs/2411.17737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Trigonometric Product Formulas and Cosine Vandermonde Determinant

Supporting trigonometric identities, permutation sign evaluations for row reversal, and Lemma 3.4
(the cosine Vandermonde determinant) for the formalization of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`).

## Main declarations

- **Permutation sign and parity identities**:
  `neg_one_pow_choose_two_eq_half`, `prod_neg_one_pow_fin`, `prod_neg_cos_nat_mul_pi`,
  `prod_cos_fin_mul_pi`, `sign_fin_revPerm`.
- **Trigonometric products**:
  `sin_nat_mul_eq_two_pow_mul_prod_sin`, `prod_sin_odd_pi_div_two_mul`,
  `prod_cos_pi_div_two_mul_add_one`, `prod_cos_fin_div_two_mul_sub_one`.
- **Cosine Vandermonde determinant (`Lemma 3.4`)**:
  `natDegree_chebyshev_C`, `monic_chebyshev_C`, `det_cosine_vandermonde`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open Real Matrix

/-! ### 1. Permutation Sign of Row Reversal and Parity Identities -/

section ParityAndSign

/-- Parity identity `(-1)^(r * (r - 1) / 2) = (-1)^(r / 2)` in any ring. -/
theorem neg_one_pow_choose_two_eq_half {R : Type*} [Ring R] (r : ℕ) :
    (-1 : R) ^ (r * (r - 1) / 2) = (-1 : R) ^ (r / 2) := by
  have hmod : r * (r - 1) / 2 % 2 = r / 2 % 2 := by
    have hcases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k := ⟨r / 4, by omega⟩
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (4 * (k + 1)) * (4 * (k + 1) - 1) =
            2 * (2 * ((k + 1) * (4 * k + 3))) := by
          have : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
          rw [this]; ring
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k + 1 := ⟨r / 4, by omega⟩
      have h1 : (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * (k * (4 * k + 1))) := by
        have : 4 * k + 1 - 1 = 4 * k := by omega
        rw [this]; ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k + 2 := ⟨r / 4, by omega⟩
      have h1 : (4 * k + 2) * (4 * k + 2 - 1) = 2 * (2 * (k * (4 * k + 3)) + 1) := by
        have : 4 * k + 2 - 1 = 4 * k + 1 := by omega
        rw [this]; ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k + 3 := ⟨r / 4, by omega⟩
      have h1 : (4 * k + 3) * (4 * k + 3 - 1) =
          2 * (2 * (4 * k * k + 5 * k + 1) + 1) := by
        have : 4 * k + 3 - 1 = 4 * k + 2 := by omega
        rw [this]; ring
      omega
  have h1 : (-1 : R) ^ (r * (r - 1) / 2) = (-1 : R) ^ (r * (r - 1) / 2 % 2) := by
    conv_lhs => rw [← Nat.div_add_mod (r * (r - 1) / 2) 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have h2 : (-1 : R) ^ (r / 2) = (-1 : R) ^ (r / 2 % 2) := by
    conv_lhs => rw [← Nat.div_add_mod (r / 2) 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [h1, h2, hmod]

private theorem two_mul_sum_range_nat (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

/-- Product of `(-1)^k` for `k ∈ Fin r` equals `(-1)^(r / 2)`. -/
theorem prod_neg_one_pow_fin {R : Type*} [CommRing R] (r : ℕ) :
    (∏ k : Fin r, (-1 : R) ^ (k : ℕ)) = (-1 : R) ^ (r / 2) := by
  have hsum : (∑ k : Fin r, (k : ℕ)) = r * (r - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) r]
    have h2 := two_mul_sum_range_nat r
    omega
  rw [Finset.prod_pow_eq_pow_sum, hsum, neg_one_pow_choose_two_eq_half]

/-- Product of `-cos ((k + 1) * π)` for `k ∈ range r` equals `(-1)^(r / 2)` (Lemma 3.2). -/
theorem prod_neg_cos_nat_mul_pi (r : ℕ) :
    (∏ k ∈ Finset.range r, (-Real.cos (((k + 1 : ℕ) : ℝ) * π))) = (-1 : ℝ) ^ (r / 2) := by
  have hterm (k : ℕ) : -Real.cos (((k + 1 : ℕ) : ℝ) * π) = (-1 : ℝ) ^ k := by
    rw [Real.cos_nat_mul_pi]
    ring
  simp_rw [hterm, ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (-1 : ℝ) ^ k)]
  exact prod_neg_one_pow_fin r

/-- Product of `cos (k * π)` for `k ∈ Fin r` equals `(-1)^(r / 2)` (Lemma 3.8). -/
theorem prod_cos_fin_mul_pi (r : ℕ) :
    (∏ k : Fin r, Real.cos ((k : ℕ) * π)) = (-1 : ℝ) ^ (r / 2) := by
  simp_rw [Real.cos_nat_mul_pi]
  exact prod_neg_one_pow_fin r

private theorem det_revPerm_matrix (r : ℕ) :
    ((1 : Matrix (Fin r) (Fin r) ℤ).submatrix Fin.revPerm id).det = (-1 : ℤ) ^ (r / 2) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Matrix.det_unique]
    simp [Matrix.one_apply]
  | more r ih1 _ =>
    let M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
      (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ).submatrix Fin.revPerm id
    change M.det = (-1 : ℤ) ^ ((r + 2) / 2)
    have hrow0 : ∀ j : Fin (r + 2),
        M 0 j = if j = Fin.last (r + 1) then 1 else 0 := fun j ↦ by
      simp only [M, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply]
      by_cases hj : j = Fin.last (r + 1)
      · subst hj
        simp
      · have hne : (0 : Fin (r + 2)).rev ≠ j := by
          intro h
          apply hj
          rw [← h]
          ext
          simp
        rw [ite_eq_right hne, ite_eq_right hj]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last (r + 1))]
    · rw [hrow0 (Fin.last (r + 1)), ite_eq_left rfl, Fin.val_last, mul_one]
      let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
        M.submatrix Fin.succ (Fin.last (r + 1)).succAbove
      change (-1 : ℤ) ^ (r + 1) * N.det = _
      have hcol0 : ∀ i : Fin (r + 1), N i 0 = if i = Fin.last r then 1 else 0 := fun i ↦ by
        simp only [N, M, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply,
          Fin.succAbove_last, Fin.castSucc_zero]
        by_cases hi : i = Fin.last r
        · subst hi
          simp
        · have hne : i.succ.rev ≠ (0 : Fin (r + 2)) := by
            intro h
            apply hi
            have hval := congrArg Fin.val h
            simp only [Fin.val_rev, Fin.val_succ, Fin.val_zero] at hval
            ext
            simp only [Fin.val_last]
            omega
          rw [ite_eq_right hne, ite_eq_right hi]
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last r)]
      · have hsub : N.submatrix (Fin.last r).succAbove Fin.succ =
            (1 : Matrix (Fin r) (Fin r) ℤ).submatrix Fin.revPerm id := by
          ext i j
          simp only [N, M, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply,
            Fin.succAbove_last, Fin.ext_iff, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
        rw [hcol0 (Fin.last r), ite_eq_left rfl, Fin.val_last, mul_one, hsub, ih1,
          ← mul_assoc, ← pow_add, show (r + 1) + r = 2 * r + 1 by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
        have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
        rw [hdiv, pow_succ, mul_neg_one]
      · intro i _ hi
        rw [hcol0 i, ite_eq_right hi, mul_zero, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      rw [hrow0 j, ite_eq_right hj, mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- The sign of the index-reversal permutation `Fin.revPerm : Equiv.Perm (Fin r)` equals
`(-1) ^ (r / 2)`. -/
theorem sign_fin_revPerm (r : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) = (-1 : ℤˣ) ^ (r / 2) := by
  have hdet := det_revPerm_matrix r
  rw [Matrix.det_permute, Matrix.det_one] at hdet
  exact Units.ext (by simpa using hdet)

end ParityAndSign

/-! ### 2. Trigonometric Product Formulas -/

section TrigProducts

private theorem sum_range_nat_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, k = n * (n - 1) / 2 := by
  have h2 := two_mul_sum_range_nat n
  omega

private theorem X_pow_sub_one_eq_prod_roots {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Polynomial.X ^ n - 1 : Polynomial ℂ) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [Polynomial.X_pow_sub_one_eq_prod hn hζ]
  have hset : Polynomial.nthRootsFinset n (1 : ℂ) = (Finset.range n).image (fun k ↦ ζ ^ k) := by
    ext μ
    simp only [Polynomial.mem_nthRootsFinset hn, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hμ
      exact hζ.eq_pow_of_pow_eq_one hμ
    · rintro ⟨k, _, rfl⟩
      rw [← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hset, Finset.prod_image]
  intro a ha b hb hab
  exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab

/-- Finite sine product formula:
`sin (n * θ) = 2 ^ (n - 1) * ∏ k ∈ Finset.range n, sin (θ + k * π / n)` for `1 ≤ n`. -/
theorem sin_nat_mul_eq_two_pow_mul_prod_sin {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Real.sin (n * θ) =
      (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.range n, Real.sin (θ + (k : ℝ) * π / n) := by
  have hn0 : 0 < n := hn
  let ζ : ℂ := Complex.exp (-(2 * (π : ℂ) * Complex.I / n))
  have hζ0 : IsPrimitiveRoot (Complex.exp (2 * (π : ℂ) * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζ : IsPrimitiveRoot ζ n := by
    simpa [ζ, Complex.exp_neg] using hζ0.inv
  have hpoly := congrArg (Polynomial.eval (Complex.exp (2 * Complex.I * (θ : ℂ))))
    (X_pow_sub_one_eq_prod_roots hn0 hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hpoly
  have hpow : Complex.exp (2 * Complex.I * (θ : ℂ)) ^ n =
      Complex.exp (2 * Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow] at hpoly
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hfactor (k : ℕ) :
      Complex.exp (2 * Complex.I * (θ : ℂ)) - ζ ^ k =
        (2 * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
          Complex.sin (((θ : ℝ) + (k : ℝ) * π / (n : ℝ) : ℝ) : ℂ) := by
    have hζk : ζ ^ k = Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hζk, Complex.sin]
    push_cast
    calc
      Complex.exp (2 * Complex.I * (θ : ℂ)) -
          Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))
          = Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
              (Complex.exp (((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I) -
                Complex.exp (-((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I)) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            · congr 1; ring
            · congr 1; ring
      _ = (2 * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
            ((Complex.exp (-((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I) -
              Complex.exp (((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I)) *
              Complex.I / 2) := by
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          calc
            Complex.exp (Complex.I * (θ : ℂ)) *
                Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
                (Complex.exp (((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I) -
                  Complex.exp (-((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I))
                = (-(Complex.I * Complex.I)) *
                    (Complex.exp (Complex.I * (θ : ℂ)) *
                      Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
                      (Complex.exp (((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I) -
                        Complex.exp (-((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I))) := by
                  rw [hI2]; ring
            _ = (2 * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) *
                  Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I)) *
                  ((Complex.exp (-((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I) -
                    Complex.exp (((θ : ℂ) + (k : ℂ) * (π : ℂ) / (n : ℂ)) * Complex.I)) *
                    Complex.I / 2) := by ring
  have hprod :
      (∏ k ∈ Finset.range n, (Complex.exp (2 * Complex.I * (θ : ℂ)) - ζ ^ k)) =
        (2 * Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)) *
          ∏ k ∈ Finset.range n, Complex.sin (((θ : ℝ) + (k : ℝ) * π / (n : ℝ) : ℝ) : ℂ) := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) ^ n =
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hexp2 : (∏ k ∈ Finset.range n,
        Complex.exp (-((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I))) =
        Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)) := by
      rw [← Complex.exp_sum]
      congr 1
      have hsum : ∑ k ∈ Finset.range n, -((k : ℂ) * (π : ℂ) / (n : ℂ) * Complex.I) =
          -((∑ k ∈ Finset.range n, (k : ℂ)) * ((π : ℂ) / (n : ℂ) * Complex.I)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      have hsum_nat : (∑ k ∈ Finset.range n, (k : ℂ)) =
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) / 2 := by
        have hnat : ∑ k ∈ Finset.range n, k = n * (n - 1) / 2 := sum_range_nat_eq n
        have hcast : ((∑ k ∈ Finset.range n, k : ℕ) : ℂ) = ((n * (n - 1) / 2 : ℕ) : ℂ) :=
          congrArg Nat.cast hnat
        have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
        have hdiv : ((n * (n - 1) / 2 : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) / 2 := by
          rw [eq_div_iff two_ne_zero]
          norm_cast
          exact Nat.div_mul_cancel hdvd
        simpa [Nat.cast_sum, Nat.cast_mul, hdiv] using hcast
      rw [hsum_nat]
      field_simp [hnC]
    rw [hexp1, hexp2]
    ring
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsinC : Complex.sin ((n : ℂ) * (θ : ℂ)) =
      Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) / (2 * Complex.I) *
        (Complex.exp (2 * Complex.I * (n : ℂ) * (θ : ℂ)) - 1) := by
    rw [Complex.sin, div_mul_eq_mul_div, eq_div_iff h2I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Complex.exp (-(↑n * ↑θ) * Complex.I) - Complex.exp (↑n * ↑θ * Complex.I)) *
          Complex.I / 2 * (2 * Complex.I)
          = (Complex.exp (-(↑n * ↑θ) * Complex.I) - Complex.exp (↑n * ↑θ * Complex.I)) *
              (Complex.I * Complex.I) := by ring
      _ = Complex.exp (↑n * ↑θ * Complex.I) - Complex.exp (-(↑n * ↑θ) * Complex.I) := by
          rw [hI2]; ring
      _ = Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) *
            (Complex.exp (2 * Complex.I * (n : ℂ) * (θ : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 1 <;> · congr 1; ring
  have hC : Complex.sin ((n : ℂ) * (θ : ℂ)) =
      (2 : ℂ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Complex.sin (((θ : ℝ) + (k : ℝ) * π / (n : ℝ) : ℝ) : ℂ) := by
    rw [hsinC, hpoly, hprod]
    have hpow2 : (2 * Complex.I : ℂ) ^ n =
        (2 * Complex.I) * (2 : ℂ) ^ (n - 1) * Complex.I ^ (n - 1) := by
      have hmul : (2 * Complex.I : ℂ) ^ n = (2 * Complex.I) * (2 * Complex.I) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ']
      rw [hmul, mul_pow, ← mul_assoc]
    have hIpow : Complex.I ^ (n - 1) *
        Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)) = 1 := by
      have hI : Complex.I ^ (n - 1) =
          Complex.exp (((n - 1 : ℕ) : ℂ) * ((π : ℂ) / 2 * Complex.I)) := by
        conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
      rw [hI, ← Complex.exp_add]
      have h0 : ((n - 1 : ℕ) : ℂ) * ((π : ℂ) / 2 * Complex.I) +
          -(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hexp_cancel : Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    set P : ℂ := ∏ k ∈ Finset.range n, Complex.sin (((θ : ℝ) + (k : ℝ) * π / (n : ℝ) : ℝ) : ℂ)
    have hpre : Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) / (2 * Complex.I) *
        ((2 * Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I))) =
        (2 : ℂ) ^ (n - 1) := by
      calc
        Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) / (2 * Complex.I) *
            ((2 * Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
              Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)))
            = (2 : ℂ) ^ (n - 1) *
                ((Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) *
                    Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) *
                  (Complex.I ^ (n - 1) *
                    Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)))) := by
              rw [hpow2]
              field_simp [h2I]
        _ = (2 : ℂ) ^ (n - 1) := by rw [hexp_cancel, hIpow, mul_one, mul_one]
    calc
      Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) / (2 * Complex.I) *
          ((2 * Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)) * P)
          = (Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) / (2 * Complex.I) *
              ((2 * Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
                Complex.exp (-(((n - 1 : ℕ) : ℂ) * (π : ℂ) / 2 * Complex.I)))) * P := by ring
      _ = (2 : ℂ) ^ (n - 1) * P := by rw [hpre]
  exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sin] using hC)

/-- Specialization of `sin_nat_mul_eq_two_pow_mul_prod_sin` to `α_k = (2k + 1)π / (2r)`
(`0 ≤ k < r`, Lemma 3.2):
`∏ k : Fin r, sin ((2k + 1) * π / (2 * r)) = (1 / 2) ^ (r - 1)`. -/
theorem prod_sin_odd_pi_div_two_mul {r : ℕ} (hr : 1 ≤ r) :
    (∏ k : Fin r, Real.sin (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * π / (2 * (r : ℝ)))) =
      ((1 / 2 : ℝ) ^ (r - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel]
  have hr_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsin := sin_nat_mul_eq_two_pow_mul_prod_sin hr (-(π / (2 * ((m + 1 : ℕ) : ℝ))))
  simp only [Nat.add_sub_cancel] at hsin
  have hlhs : Real.sin (((m + 1 : ℕ) : ℝ) * (-(π / (2 * ((m + 1 : ℕ) : ℝ))))) = -1 := by
    have heq : ((m + 1 : ℕ) : ℝ) * (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) = -(π / 2) := by
      field_simp [hr_pos.ne']
    rw [heq, Real.sin_neg, Real.sin_pi_div_two]
  have hshift :
      ∏ k ∈ Finset.range (m + 1),
          Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ))) + (k : ℝ) * π / ((m + 1 : ℕ) : ℝ)) =
        Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) *
          ∏ k ∈ Finset.Ico 1 (m + 1),
            Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ))) + (k : ℝ) * π / ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hr]
    simp
  have hprod_rel :
      (∏ k : Fin (m + 1), Real.sin (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ)))) =
        (∏ k ∈ Finset.Ico 1 (m + 1),
            Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ))) + (k : ℝ) * π / ((m + 1 : ℕ) : ℝ))) *
          Real.sin (((2 * m + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ))) := by
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ)))),
      Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 k, by
          have := Finset.mem_range.mp hk; omega⟩)
        (fun a _ b _ hab ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; omega), by
          rcases Finset.mem_Ico.mp hk with ⟨h1, _⟩; omega⟩)
        (fun k _ ↦ ?_)
      push_cast
      congr 1
      field_simp [hr_pos.ne']
      ring
  have hlast :
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ))) =
        -Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) := by
    have heq : ((2 * m + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ)) =
        π - π / (2 * ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hr_pos.ne']
      ring
    rw [heq, Real.sin_pi_sub, Real.sin_neg, neg_neg]
  have hs0 : Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) < 0 := by
    rw [Real.sin_neg, neg_lt_zero]
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h2r : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hr
        linarith
      exact div_lt_self Real.pi_pos (by linarith)
  rw [hlhs, hshift] at hsin
  rw [hprod_rel, hlast]
  have hs0' : Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) ≠ 0 := hs0.ne
  have hpow2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  set Q : ℝ := ∏ k ∈ Finset.Ico 1 (m + 1),
    Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ))) + (k : ℝ) * π / ((m + 1 : ℕ) : ℝ))
  have hQ : Q = -1 / ((2 : ℝ) ^ m * Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ))))) := by
    rw [eq_div_iff (mul_ne_zero hpow2 hs0')]
    linarith [hsin]
  rw [hQ]
  have hcancel :
      (-1 / ((2 : ℝ) ^ m * Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))))) *
        -Real.sin (-(π / (2 * ((m + 1 : ℕ) : ℝ)))) = ((2 : ℝ) ^ m)⁻¹ := by
    field_simp [hpow2, hs0']
  rw [hcancel, one_div, inv_pow]

/-- Cosine product formula (Lemma 3.8):
`∏ k ∈ Finset.Icc 1 m, cos (k * π / (2 * m + 1)) = 1 / 2 ^ m`. -/
theorem prod_cos_pi_div_two_mul_add_one (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1))) = 1 / (2 : ℝ) ^ m := by
  let n := 2 * m + 1
  have hn0 : 0 < n := by omega
  let ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hpoly := congrArg (Polynomial.eval (-1 : ℂ)) (X_pow_sub_one_eq_prod_roots hn0 hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hpoly
  have hlhs : (-1 : ℂ) ^ n - 1 = -2 := by
    have hodd : Odd n := ⟨m, by omega⟩
    rw [hodd.neg_one_pow]
    ring
  have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (2 * m)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit2 : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  have hpair :
      ∏ k ∈ Finset.Icc (m + 1) (2 * m), ((-1 : ℂ) - ζ ^ k) =
        ∏ k ∈ Finset.Icc 1 m, ((-1 : ℂ) - ζ ^ (n - k)) := by
    refine Finset.prod_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_Icc.mpr (by
        have := Finset.mem_Icc.mp hk; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega)
      (fun k hk ↦ ⟨n - k, Finset.mem_Icc.mpr (by
        have := Finset.mem_Icc.mp hk; omega), by
        have := Finset.mem_Icc.mp hk; omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        congr 2
        omega)
  have hzero_notMem : (0 : ℕ) ∉ Finset.Icc 1 (2 * m) := by simp
  rw [hlhs, hsplit, Finset.prod_insert hzero_notMem, hsplit2, Finset.prod_union hdisj, hpair,
    ← Finset.prod_mul_distrib] at hpoly
  have hquad (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      ((-1 : ℂ) - ζ ^ k) * ((-1 : ℂ) - ζ ^ (n - k)) =
        (4 : ℂ) * (Complex.cos (((k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ)) ^ 2 := by
    have hk_le : k ≤ n := by
      have := Finset.mem_Icc.mp hk; omega
    have hinv : ζ ^ (n - k) = Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) := by
      have hmul_eq : ζ ^ (n - k) * ζ ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hk_le, hζ.pow_eq_one]
      have hzk : ζ ^ k = Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) := by
        simp only [ζ, ← Complex.exp_nat_mul]
        congr 1
        ring
      have hinv2 : ζ ^ (n - k) = (ζ ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hmul_eq
      rw [hinv2, hzk, ← Complex.exp_neg]
    have hzk : ζ ^ k = Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hzk, hinv]
    have hcos : 2 * Complex.cos ((2 * (k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ) =
        Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) +
          Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) := by
      rw [Complex.cos]
      push_cast [n]
      ring_nf
    have heq_mul :
        ((-1 : ℂ) - Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) *
          ((-1 : ℂ) - Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n))) =
        2 + 2 * Complex.cos ((2 * (k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ) := by
      have hexp1 : Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) *
          Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc
        ((-1 : ℂ) - Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) *
            ((-1 : ℂ) - Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n)))
            = 1 + (Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) +
                Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n))) +
                Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / n) *
                  Complex.exp (-(2 * (π : ℂ) * Complex.I * (k : ℂ) / n)) := by ring
        _ = 2 + 2 * Complex.cos ((2 * (k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ) := by
            rw [hexp1, hcos]; ring
    rw [heq_mul]
    have h2angle : Complex.cos ((2 * (k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ) =
        2 * (Complex.cos (((k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ)) ^ 2 - 1 := by
      have hr : Real.cos (2 * ((k : ℝ) * π / (2 * (m : ℝ) + 1))) =
          2 * Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1)) ^ 2 - 1 := Real.cos_two_mul _
      have hr' : Real.cos (2 * (k : ℝ) * π / (2 * (m : ℝ) + 1)) =
          2 * Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1)) ^ 2 - 1 := by
        convert hr using 2
        ring
      exact_mod_cast hr'
    rw [h2angle]
    ring
  have hprod_C :
      (∏ k ∈ Finset.Icc 1 m, ((-1 : ℂ) - ζ ^ k) * ((-1 : ℂ) - ζ ^ (n - k))) =
        (4 : ℂ) ^ m *
          (∏ k ∈ Finset.Icc 1 m,
            Complex.cos (((k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ)) ^ 2 := by
    rw [Finset.prod_congr rfl hquad, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Finset.prod_pow]
    simp
  have hz0 : (-1 : ℂ) - ζ ^ 0 = -2 := by simp; norm_num
  rw [hz0, hprod_C] at hpoly
  set P : ℂ := ∏ k ∈ Finset.Icc 1 m, Complex.cos (((k : ℝ) * π / (2 * (m : ℝ) + 1) : ℝ) : ℂ)
  have h4 : (4 : ℂ) ^ m = ((2 : ℂ) ^ m) ^ 2 := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
  have hm_ne : ((2 : ℂ) ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  have heq1 : ((2 : ℂ) ^ m) ^ 2 * P ^ 2 = 1 := by
    have hpoly' : (-2 : ℂ) * (((2 : ℂ) ^ m) ^ 2 * P ^ 2) = (-2 : ℂ) * 1 := by
      rw [← h4, mul_one]
      exact hpoly.symm
    exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hpoly'
  have hsqC : P ^ 2 = (1 / (2 : ℂ) ^ m) ^ 2 := by
    calc
      P ^ 2 = (((2 : ℂ) ^ m) ^ 2)⁻¹ * (((2 : ℂ) ^ m) ^ 2 * P ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      _ = (((2 : ℂ) ^ m) ^ 2)⁻¹ := by rw [heq1, mul_one]
      _ = (1 / (2 : ℂ) ^ m) ^ 2 := by rw [one_div, inv_pow]
  have hsqR :
      (∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1))) ^ 2 =
        (1 / (2 : ℝ) ^ m) ^ 2 := by
    have hcast :
        ((∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1)) : ℝ) : ℂ) ^ 2 =
          ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) ^ 2 := by
      simpa [P, Complex.ofReal_cos] using hsqC
    exact_mod_cast hcast
  have hpos : 0 < ∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1)) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hlt : -(π / 2) < 0 := by linarith [Real.pi_pos]
      have hnn : (0 : ℝ) ≤ (k : ℝ) * π / (2 * (m : ℝ) + 1) := by positivity
      linarith
    · have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk'.2
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hden two_pos]
      nlinarith [Real.pi_pos]
  have hrhs_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
  exact (sq_eq_sq₀ hpos.le hrhs_pos.le).mp hsqR

/-- `Fin r` form of `prod_cos_pi_div_two_mul_add_one` (Lemma 3.8):
`∏ k : Fin r, cos (k * π / (2 * r - 1)) = (1 / 2) ^ (r - 1)` for `1 ≤ r`. -/
theorem prod_cos_fin_div_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    (∏ k : Fin r, Real.cos ((k : ℕ) * π / (2 * (r : ℝ) - 1))) = (1 / 2 : ℝ) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel]
  rw [Fin.prod_univ_eq_prod_range
      (fun k : ℕ ↦ Real.cos ((k : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ) - 1))),
    Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
  have hr_eq : (2 * ((m + 1 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  have hrange :
      (∏ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ) - 1))) =
        ∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * π / (2 * (m : ℝ) + 1)) := by
    refine Finset.prod_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, by
        have := Finset.mem_range.mp hk; omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega), by
        rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; omega⟩)
      (fun k _ ↦ by rw [hr_eq])
  rw [hrange, prod_cos_pi_div_two_mul_add_one m, one_div_pow]

end TrigProducts

/-! ### 3. Chebyshev Polynomials `C` and Cosine Vandermonde Determinant (Lemma 3.4) -/

section CosineVandermonde

/-- For `1 ≤ k`, the rescaled Chebyshev polynomial `Polynomial.Chebyshev.C R k` is monic of
`natDegree = k` over any nontrivial commutative ring `R`. -/
theorem natDegree_and_monic_chebyshev_C {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ {k : ℕ}, 1 ≤ k →
      (Polynomial.Chebyshev.C R (k : ℤ)).natDegree = k ∧ (Polynomial.Chebyshev.C R (k : ℤ)).Monic
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simp only [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.natDegree_X,
      Polynomial.monic_X, and_self]
  | 2, _ => by
    have h2 : Polynomial.Chebyshev.C R ((2 : ℕ) : ℤ) = Polynomial.X ^ 2 - 2 := by
      simpa using Polynomial.Chebyshev.C_two R
    rw [h2]
    refine ⟨?_, ?_⟩
    · rw [← Polynomial.C_ofNat]
      exact Polynomial.natDegree_X_pow_sub_C (R := R) (n := 2) 2
    · rw [← Polynomial.C_ofNat]
      exact Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  | m + 3, _ => by
    have ih1 := natDegree_and_monic_chebyshev_C (R := R) (k := m + 1) (by omega)
    have ih2 := natDegree_and_monic_chebyshev_C (R := R) (k := m + 2) (by omega)
    have hrec : Polynomial.Chebyshev.C R ((m + 3 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.C R ((m + 2 : ℕ) : ℤ) -
          Polynomial.Chebyshev.C R ((m + 1 : ℕ) : ℤ) := by
      push_cast
      simpa [add_assoc] using Polynomial.Chebyshev.C_add_two R (m + 1)
    have hmul_monic : (Polynomial.X * Polynomial.Chebyshev.C R ((m + 2 : ℕ) : ℤ)).Monic :=
      Polynomial.monic_X.mul ih2.2
    have hmul_deg : (Polynomial.X * Polynomial.Chebyshev.C R ((m + 2 : ℕ) : ℤ)).natDegree =
        m + 3 := by
      rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X ih2.2, Polynomial.natDegree_X, ih2.1]
      omega
    have hdeg_lt : (Polynomial.Chebyshev.C R ((m + 1 : ℕ) : ℤ)).degree <
        (Polynomial.X * Polynomial.Chebyshev.C R ((m + 2 : ℕ) : ℤ)).degree := by
      rw [Polynomial.degree_eq_natDegree ih1.2.ne_zero,
        Polynomial.degree_eq_natDegree hmul_monic.ne_zero, ih1.1, hmul_deg]
      norm_cast
      omega
    rw [hrec]
    refine ⟨?_, ?_⟩
    · exact Polynomial.natDegree_eq_of_degree_eq_some
        ((Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt).trans
          ((Polynomial.degree_eq_natDegree hmul_monic.ne_zero).trans (congrArg Nat.cast hmul_deg)))
    · exact hmul_monic.sub_of_left hdeg_lt

theorem natDegree_chebyshev_C {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.Chebyshev.C R (k : ℤ)).natDegree = k :=
  (natDegree_and_monic_chebyshev_C hk).1

theorem monic_chebyshev_C {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.Chebyshev.C R (k : ℤ)).Monic :=
  (natDegree_and_monic_chebyshev_C hk).2

/-- **Lemma 3.4** (`arXiv:2411.17737`): cosine Vandermonde determinant identity
`det [1; 2 cos θ_j; ...; 2 cos ((q - 1) θ_j)] = ∏_{1 ≤ j < i ≤ q} (2 cos θ_i - 2 cos θ_j)`. -/
theorem det_cosine_vandermonde (q : ℕ) (θ : Fin q → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin q ↦
        if (i : ℕ) = 0 then (1 : ℝ) else 2 * Real.cos ((i : ℕ) * θ j)) =
      ∏ j : Fin q, ∏ i ∈ Finset.Ioi j, (2 * Real.cos (θ i) - 2 * Real.cos (θ j)) := by
  let p : Fin q → Polynomial ℝ := fun i ↦
    if (i : ℕ) = 0 then 1 else Polynomial.Chebyshev.C ℝ ((i : ℕ) : ℤ)
  have hp_deg : ∀ i : Fin q, (p i).natDegree = (i : ℕ) := fun i ↦ by
    by_cases hi : (i : ℕ) = 0
    · simp only [p, hi, ↓reduceIte, Polynomial.natDegree_one]
    · simp only [p, hi, ↓reduceIte]
      exact natDegree_chebyshev_C (Nat.pos_of_ne_zero hi)
  have hp_monic : ∀ i : Fin q, (p i).Monic := fun i ↦ by
    by_cases hi : (i : ℕ) = 0
    · simp only [p, hi, ↓reduceIte, Polynomial.monic_one]
    · simp only [p, hi, ↓reduceIte]
      exact monic_chebyshev_C (Nat.pos_of_ne_zero hi)
  have heval : Matrix.of (fun i j : Fin q ↦ (p i).eval (2 * Real.cos (θ j))) =
      Matrix.of fun i j : Fin q ↦
        if (i : ℕ) = 0 then (1 : ℝ) else 2 * Real.cos ((i : ℕ) * θ j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases hi : (i : ℕ) = 0
    · simp only [p, hi, ↓reduceIte, Polynomial.eval_one]
    · simp only [p, hi, ↓reduceIte, Polynomial.Chebyshev.C_two_mul_real_cos]
      push_cast
      rfl
  rw [← heval, ← Matrix.det_transpose]
  have hT : (Matrix.of (fun i j : Fin q ↦ (p i).eval (2 * Real.cos (θ j))))ᵀ =
      Matrix.of (fun i j : Fin q ↦ (p j).eval (2 * Real.cos (θ i))) := by
    ext i j; rfl
  rw [hT, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i ↦ 2 * Real.cos (θ i)) p hp_deg hp_monic, Matrix.det_vandermonde]

end CosineVandermonde

end Papers.arxiv_2411_17737
