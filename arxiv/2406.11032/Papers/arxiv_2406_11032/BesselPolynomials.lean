module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Monic Bessel Polynomials, Complex Orthogonality, and Stability

Standalone formalization of the monic Bessel polynomials `B_n` and their analytic and matrix
properties (Section 3.3 of Dyachenko--da Fonseca--Tyaglov):

1. **Three-term recurrence and algebraic properties**: `besselMonicPoly` over any
   characteristic-zero field `K`, with `_def`, `@[simp, grind =]` recurrence equations, monicity,
   degree, ring-homomorphism naturality (`map_besselMonicPoly`), explicit closed-form coefficient
   expansion, and the Bessel ordinary differential equation.
2. **Complex orthogonality and residue moments**: contour orthogonality of `B_n` and `B_m`
   (`m ≠ n`) with weight `exp (-2 / z)` on every origin-enclosing circle `C(c, r)` (`‖c‖ < r`),
   together with unnormalized and normalized residue moments.
3. **Bessel Schwarz matrix and Hurwitz stability**: `besselSchwarzMatrix` as a tridiagonal
   Schwarz matrix whose characteristic polynomial equals `besselMonicPoly`, and a direct weighted
   inner-product proof that every complex root of `besselMonicPoly ℂ n` lies in the open left
   half-plane `{z : ℂ | z.re < 0}`.
4. **Inverse Fourier series and `Complex.besselI` identity**: unconditional convergence (`HasSum`)
   of both the unnormalized (`2 ^ (k + 1)`) and normalized (`2 ^ k`) inverse Fourier series and
   exact identification with `Complex.besselI 1 (Complex.sqrt (8 * Complex.I * t))` for `t ≠ 0`.

## Main declarations

* `besselMonicPoly`, `besselMonicPoly_def`, `besselMonicPoly_zero`, `besselMonicPoly_one`,
  `besselMonicPoly_add_two`, `monic_besselMonicPoly`, `natDegree_besselMonicPoly`,
  `besselMonicPoly_ne_zero`, `map_besselMonicPoly`, `besselMonicPoly_eq_sum`,
  `coeff_besselMonicPoly`, `besselMonicPoly_ode`.
* `circleIntegral_besselMonicPoly_mul_exp_eq_zero`,
  `circleIntegral_besselMonicPoly_mul_exp_zero_eq_zero`,
  `two_pi_I_inv_mul_circleIntegral_pow_mul_exp`,
  `two_pi_I_inv_mul_circleIntegral_pow_mul_exp_zero`,
  `normalized_circleIntegral_pow_mul_exp`.
* `besselSchwarzMatrix`, `besselSchwarzMatrix_def`, `besselSchwarzMatrix_apply`,
  `isTridiagonal_besselSchwarzMatrix`, `isUpperHessenberg_besselSchwarzMatrix`,
  `submatrix_castLE_besselSchwarzMatrix`, `map_besselSchwarzMatrix`,
  `charpoly_besselSchwarzMatrix`, `re_lt_zero_of_eval_besselMonicPoly_eq_zero`.
* `summable_besselInverseFourier_normalized`, `summable_besselInverseFourier`,
  `hasSum_besselInverseFourier_normalized`, `hasSum_besselInverseFourier`,
  `hasSum_besselInverseFourier_normalized_eq_besselI`, `hasSum_besselInverseFourier_eq_besselI`,
  `besselInverseFourier_normalized_eq_besselI`, `besselInverseFourier_eq_besselI`,
  `besselInverseFourier_paper_discrepancy`.

## Source correspondence

* Section `\label{section:Bessel}`
  (`DyachFonsTyagl_SchwarzMatrices.tex`):
  - `\eqref{orthogonal.polynomials.Bessel}` -> `besselMonicPoly`, `besselMonicPoly_zero`,
    `besselMonicPoly_one`, `besselMonicPoly_add_two`.
  - Bessel ODE (unnumbered display) -> `besselMonicPoly_ode`.
  - Complex orthogonality (unnumbered display) ->
    `circleIntegral_besselMonicPoly_mul_exp_eq_zero`,
    `circleIntegral_besselMonicPoly_mul_exp_zero_eq_zero`.
  - Schwarz matrix and stability -> `besselSchwarzMatrix`, `charpoly_besselSchwarzMatrix`,
    `re_lt_zero_of_eval_besselMonicPoly_eq_zero`.
  - Inverse Fourier transform (unnumbered display) -> `hasSum_besselInverseFourier`,
    `besselInverseFourier_eq_besselI`, `hasSum_besselInverseFourier_normalized`,
    `besselInverseFourier_normalized_eq_besselI`.

## Formalization Notes

* In Section `\label{section:Bessel}`, the unnumbered inverse Fourier transform formula equates
  `-(1 / (2 * \pi)) * \sum_{k=0}^\infty 2^{k+1} (it)^k / (k!(k+1)!)` with
  `-I_1(\sqrt{8it}) / (\pi \sqrt{8it})`. Since
  `I_1(\sqrt{8it}) / \sqrt{8it} = (1 / 2) * \sum_{k=0}^\infty 2^k (it)^k / (k!(k+1)!)`, the two
  sides differ by a factor of `2` for `t \ne 0` (`besselInverseFourier_eq_besselI` and
  `besselInverseFourier_paper_discrepancy`), while normalizing the numerator to `2^k` recovers
  `I_1(\sqrt{8it}) / (\pi \sqrt{8it})` (`besselInverseFourier_normalized_eq_besselI`).
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Complex Polynomial Matrix
open scoped Matrix Polynomial Topology

/-! ### 1. Monic Bessel Polynomials: Recurrence, Closed Form, and Bessel ODE -/

section Recurrence

/-- The `n`-th monic Bessel polynomial `B_n` over a characteristic-zero field `K`, defined by
`B_0 = 1`, `B_1 = X + 1`, and
`B_{k + 2} = X * B_{k + 1} + C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * B_k`. -/
def besselMonicPoly (K : Type*) [Field K] [CharZero K] : ℕ → K[X]
  | 0 => 1
  | 1 => X + 1
  | k + 2 =>
      X * besselMonicPoly K (k + 1) +
        C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * besselMonicPoly K k

variable (K : Type*) [Field K] [CharZero K]

/-- Recursive unfolding equation for `Polynomial.besselMonicPoly`. -/
theorem besselMonicPoly_def (n : ℕ) :
    besselMonicPoly K n = match n with
      | 0 => 1
      | 1 => X + 1
      | k + 2 =>
          X * besselMonicPoly K (k + 1) +
            C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * besselMonicPoly K k := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `B_0 = 1`. -/
@[simp, grind =]
theorem besselMonicPoly_zero : besselMonicPoly K 0 = 1 := rfl

/-- Base case `B_1 = X + 1`. -/
@[simp, grind =]
theorem besselMonicPoly_one : besselMonicPoly K 1 = X + 1 := rfl

/-- Three-term recurrence `B_{k + 2} = X * B_{k + 1} + (4 * (k + 1)^2 - 1)⁻¹ * B_k`. -/
@[simp, grind =]
theorem besselMonicPoly_add_two (k : ℕ) :
    besselMonicPoly K (k + 2) =
      X * besselMonicPoly K (k + 1) +
        C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * besselMonicPoly K k := rfl

private lemma monic_and_natDegree_besselMonicPoly (n : ℕ) :
    (besselMonicPoly K n).Monic ∧ (besselMonicPoly K n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [besselMonicPoly_one, ← C_1]
    exact ⟨monic_X_add_C 1, natDegree_X_add_C 1⟩
  | more k ih0 ih1 =>
    rw [besselMonicPoly_add_two]
    have hX : (X * besselMonicPoly K (k + 1)).Monic := monic_X.mul ih1.1
    have hdegX : (X * besselMonicPoly K (k + 1)).natDegree = k + 2 := by
      rw [natDegree_X_mul ih1.1.ne_zero, ih1.2]
    by_cases hC0 : C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * besselMonicPoly K k = 0
    · rw [hC0, add_zero]
      exact ⟨hX, hdegX⟩
    · have hlt_nat :
          (C ((4 * ((k + 1 : K)) ^ 2 - 1)⁻¹) * besselMonicPoly K k).natDegree <
            (X * besselMonicPoly K (k + 1)).natDegree := by
        have hle := natDegree_C_mul_le (4 * ((k + 1 : K)) ^ 2 - 1)⁻¹ (besselMonicPoly K k)
        omega
      have hlt := degree_lt_degree hlt_nat
      refine ⟨?_, ?_⟩
      · rw [Monic, add_comm, leadingCoeff_add_of_degree_lt hlt]; exact hX
      · rw [natDegree_add_eq_left_of_degree_lt hlt, hdegX]

/-- Every `besselMonicPoly K n` is monic. -/
theorem monic_besselMonicPoly (n : ℕ) : (besselMonicPoly K n).Monic :=
  (monic_and_natDegree_besselMonicPoly K n).1

/-- Every `besselMonicPoly K n` has degree `n`. -/
@[simp, grind =]
theorem natDegree_besselMonicPoly (n : ℕ) : (besselMonicPoly K n).natDegree = n :=
  (monic_and_natDegree_besselMonicPoly K n).2

/-- Every `besselMonicPoly K n` is nonzero. -/
@[simp]
theorem besselMonicPoly_ne_zero (n : ℕ) : besselMonicPoly K n ≠ 0 :=
  (monic_besselMonicPoly K n).ne_zero

/-- Ring-homomorphism naturality of `Polynomial.besselMonicPoly`. -/
@[simp, grind =]
theorem map_besselMonicPoly {L : Type*} [Field L] [CharZero L] (f : K →+* L) (n : ℕ) :
    (besselMonicPoly K n).map f = besselMonicPoly L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp [besselMonicPoly_add_two, ih0, ih1, map_ofNat]

end Recurrence

section ClosedFormAndODE

private def besselCoeff (K : Type*) [Field K] (n k : ℕ) : K :=
  (((n + k).factorial : K) * (n.factorial : K) * (2 : K) ^ (n - k)) /
    (((2 * n).factorial : K) * ((n - k).factorial : K) * (k.factorial : K))

private lemma coeff_besselSum (K : Type*) [Field K] (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), C (besselCoeff K n j) * X ^ j).coeff k =
      if k ≤ n then besselCoeff K n k else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; exact ite_eq_right hj.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot
  · exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right (by have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)

variable (K : Type*) [Field K] [CharZero K]

private lemma besselCoeff_self (n : ℕ) : besselCoeff K n n = 1 := by
  simp only [besselCoeff, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    show n + n = 2 * n by omega]
  have hfac : (((2 * n).factorial : K) * (n.factorial : K)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact div_self hfac

private lemma besselCoeff_pred (n : ℕ) : besselCoeff K (n + 1) n = 1 := by
  simp only [besselCoeff, Nat.add_sub_cancel_left, pow_one, Nat.factorial_one, Nat.cast_one]
  have h1 : (n + 1 + n).factorial = (2 * n + 1) * (2 * n).factorial := by
    rw [show n + 1 + n = (2 * n) + 1 by omega, Nat.factorial_succ]
  have h2 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have h3 : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [h1, h2, h3]
  push_cast
  have hne1 : 2 * (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have hne2 : ((2 * n).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  field_simp

private lemma besselCoeff_zero_rec (n : ℕ) :
    besselCoeff K (n + 2) 0 = (4 * ((n + 1 : K)) ^ 2 - 1)⁻¹ * besselCoeff K n 0 := by
  simp only [besselCoeff, add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one]
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf2n : ((2 * n).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hn2 : (n : K) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have h2n1 : 2 * (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have h2n3 : 2 * (n : K) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
  have h4 : 4 * ((n + 1 : K)) ^ 2 - 1 = (2 * (n : K) + 1) * (2 * (n : K) + 3) := by ring
  have hfn2 : (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf2n4 : (2 * (n + 2)).factorial =
      2 * (n + 2) * (2 * n + 3) * (2 * (n + 1)) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 2) = 2 * n + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hfn2, hf2n4, pow_add]
  push_cast
  rw [h4]
  field_simp

private lemma besselCoeff_rec {n k : ℕ} (hk : k + 1 ≤ n) :
    besselCoeff K (n + 2) (k + 1) =
      besselCoeff K (n + 1) k +
        (4 * ((n + 1 : K)) ^ 2 - 1)⁻¹ * besselCoeff K n (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [besselCoeff]
  have hsub1 : (k + 1 + m + 2) - (k + 1) = m + 2 := by omega
  have hsub2 : (k + 1 + m + 1) - k = m + 2 := by omega
  have hsub3 : (k + 1 + m) - (k + 1) = m := by omega
  rw [hsub1, hsub2, hsub3]
  set s := k + 1 + m + k + 1
  have hs0 : k + 1 + m + 2 + (k + 1) = s + 2 := by omega
  have hs1 : k + 1 + m + 1 + k = s := by omega
  have hs2 : k + 1 + m + (k + 1) = s := by omega
  rw [hs0, hs1, hs2]
  have hfs : (s + 2).factorial = (s + 2) * (s + 1) * s.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hfm : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfn1 : (k + 1 + m + 1).factorial = (k + 1 + m + 1) * (k + 1 + m).factorial :=
    Nat.factorial_succ _
  have hfn2 : (k + 1 + m + 2).factorial =
      (k + 1 + m + 2) * (k + 1 + m + 1) * (k + 1 + m).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf2n2 : (2 * (k + 1 + m + 1)).factorial =
      2 * (k + 1 + m + 1) * (2 * (k + 1 + m) + 1) * (2 * (k + 1 + m)).factorial := by
    rw [show 2 * (k + 1 + m + 1) = 2 * (k + 1 + m) + 2 by omega, Nat.factorial_succ,
      Nat.factorial_succ]; ring
  have hf2n4 : (2 * (k + 1 + m + 2)).factorial =
      2 * (k + 1 + m + 2) * (2 * (k + 1 + m) + 3) * (2 * (k + 1 + m + 1)) *
        (2 * (k + 1 + m) + 1) * (2 * (k + 1 + m)).factorial := by
    rw [show 2 * (k + 1 + m + 2) = 2 * (k + 1 + m) + 4 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  have h4 : 4 * ((k : K) + 1 + (m : K) + 1) ^ 2 - 1 =
      (2 * ((k : K) + 1 + (m : K)) + 1) * (2 * ((k : K) + 1 + (m : K)) + 3) := by ring
  rw [hfs, hfm, hfk, hfn1, hfn2, hf2n2, hf2n4, show (2 : K) ^ (m + 2) = 4 * (2 : K) ^ m by
    rw [pow_add]; ring]
  have hne_s : (s.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hne_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne_k : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne_fn : ((k + 1 + m).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_f2n : ((2 * (k + 1 + m)).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_m1 : (m : K) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hne_m2 : (m : K) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hne_k1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hne_n1 : (k : K) + 1 + (m : K) + 1 ≠ 0 := by
    exact_mod_cast (by omega : k + 1 + m + 1 ≠ 0)
  have hne_n2 : (k : K) + 1 + (m : K) + 2 ≠ 0 := by
    exact_mod_cast (by omega : k + 1 + m + 2 ≠ 0)
  have hne_2n1 : 2 * ((k : K) + 1 + (m : K)) + 1 ≠ 0 := by
    exact_mod_cast (by omega : 2 * (k + 1 + m) + 1 ≠ 0)
  have hne_2n3 : 2 * ((k : K) + 1 + (m : K)) + 3 ≠ 0 := by
    exact_mod_cast (by omega : 2 * (k + 1 + m) + 3 ≠ 0)
  have hs_eq : (s : K) = 2 * (k : K) + (m : K) + 2 := by dsimp [s]; push_cast; ring
  push_cast
  rw [h4]
  field_simp
  rw [hs_eq]
  ring

/-- Explicit closed-form expansion of the `n`-th monic Bessel polynomial `besselMonicPoly K n`. -/
theorem besselMonicPoly_eq_sum (n : ℕ) :
    besselMonicPoly K n =
      ∑ k ∈ Finset.range (n + 1),
        C ((((n + k).factorial : K) * (n.factorial : K) * (2 : K) ^ (n - k)) /
          (((2 * n).factorial : K) * ((n - k).factorial : K) * (k.factorial : K))) * X ^ k := by
  change besselMonicPoly K n = ∑ k ∈ Finset.range (n + 1), C (besselCoeff K n k) * X ^ k
  induction n using Nat.twoStepInduction with
  | zero => simp [besselCoeff_self]
  | one =>
    rw [besselMonicPoly_one, Finset.sum_range_succ, Finset.sum_range_one]
    have h10 : besselCoeff K 1 0 = 1 := by simp [besselCoeff]
    have h11 : besselCoeff K 1 1 = 1 := besselCoeff_self K 1
    simp [h10, h11, add_comm]
  | more m ih0 ih1 =>
    rw [besselMonicPoly_add_two, ih0, ih1]
    ext k
    simp only [coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, coeff_besselSum, coeff_besselSum]
      simp only [Nat.zero_le, ↓reduceIte, zero_add]
      exact (besselCoeff_zero_rec K m).symm
    | succ j =>
      rw [coeff_X_mul, coeff_besselSum, coeff_besselSum, coeff_besselSum]
      by_cases h1 : j + 1 ≤ m
      · have h2 : j + 1 ≤ m + 2 := by omega
        have h3 : j ≤ m + 1 := by omega
        simp only [h2, h3, h1, ↓reduceIte]
        exact (besselCoeff_rec K h1).symm
      · by_cases hjm : j = m
        · rcases hjm.symm with rfl
          simp only [show m + 1 ≤ m + 2 by omega, Nat.le_succ m, show ¬ m + 1 ≤ m by omega,
            ↓reduceIte, mul_zero, add_zero]
          rw [besselCoeff_pred, besselCoeff_pred]
        · by_cases hjm1 : j = m + 1
          · rcases hjm1.symm with rfl
            simp only [le_rfl, show ¬ m + 1 + 1 ≤ m by omega, ↓reduceIte, mul_zero, add_zero]
            rw [besselCoeff_self, besselCoeff_self]
          · have h2 : ¬ j + 1 ≤ m + 2 := by omega
            have h3 : ¬ j ≤ m + 1 := by omega
            simp only [h2, h3, h1, ↓reduceIte, mul_zero, add_zero]

/-- Coefficient formula for `besselMonicPoly K n` at degree `k`. -/
theorem coeff_besselMonicPoly (n k : ℕ) :
    (besselMonicPoly K n).coeff k =
      if k ≤ n then
        (((n + k).factorial : K) * (n.factorial : K) * (2 : K) ^ (n - k)) /
          (((2 * n).factorial : K) * ((n - k).factorial : K) * (k.factorial : K))
      else 0 := by
  rw [besselMonicPoly_eq_sum]
  exact coeff_besselSum K n k

private lemma besselCoeff_succ_k {n k : ℕ} (hk : k < n) :
    2 * ((k : K) + 1) * besselCoeff K n (k + 1) =
      ((n : K) + (k : K) + 1) * ((n : K) - (k : K)) * besselCoeff K n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  simp only [besselCoeff]
  have hsub1 : (k + 1 + m) - (k + 1) = m := by omega
  have hsub2 : (k + 1 + m) - k = m + 1 := by omega
  have hadd : k + 1 + m + (k + 1) = (k + 1 + m + k) + 1 := by omega
  rw [hsub1, hsub2, hadd, Nat.factorial_succ, Nat.factorial_succ k, Nat.factorial_succ m]
  have hne1 : ((2 * (k + 1 + m)).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne3 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne4 : (m : K) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hne5 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  rw [show (2 : K) ^ (m + 1) = 2 * (2 : K) ^ m by rw [pow_succ]; ring]
  push_cast
  field_simp
  ring

private lemma coeff_ode_lhs (p : K[X]) (k : ℕ) :
    (X ^ 2 * p.derivative.derivative + (C 2 * X + C 2) * p.derivative).coeff k =
      p.coeff k * ((k : K) * ((k : K) + 1)) + 2 * ((k : K) + 1) * p.coeff (k + 1) := by
  rw [coeff_add, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  cases k with
  | zero =>
    simp [coeff_derivative]
  | succ j =>
    rw [coeff_X_mul]
    cases j with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, Nat.cast_one, coeff_derivative]
      ring
    | succ r =>
      simp only [Nat.le_add_left, ↓reduceIte, coeff_derivative]
      push_cast
      ring

/-- **Bessel ordinary differential equation** satisfied by the monic Bessel polynomials:
`X ^ 2 * B_n'' + (2 * X + 2) * B_n' = n * (n + 1) * B_n`. -/
theorem besselMonicPoly_ode (n : ℕ) :
    X ^ 2 * (besselMonicPoly K n).derivative.derivative +
      (C 2 * X + C 2) * (besselMonicPoly K n).derivative =
      C ((n : K) * ((n : K) + 1)) * besselMonicPoly K n := by
  ext k
  rw [coeff_ode_lhs, coeff_C_mul]
  have hc (j : ℕ) : (besselMonicPoly K n).coeff j = if j ≤ n then besselCoeff K n j else 0 :=
    coeff_besselMonicPoly K n j
  rw [hc k, hc (k + 1)]
  by_cases hkn : k < n
  · have h1 : k ≤ n := hkn.le
    have h2 : k + 1 ≤ n := hkn
    simp only [h1, h2, ↓reduceIte]
    have hstep := besselCoeff_succ_k K hkn
    calc besselCoeff K n k * ((k : K) * ((k : K) + 1)) +
          2 * ((k : K) + 1) * besselCoeff K n (k + 1)
        = besselCoeff K n k * ((k : K) * ((k : K) + 1)) +
            ((n : K) + (k : K) + 1) * ((n : K) - (k : K)) * besselCoeff K n k := by
          rw [hstep]
      _ = (n : K) * ((n : K) + 1) * besselCoeff K n k := by ring
  · by_cases heq : k = n
    · subst heq
      simp only [le_rfl, Nat.not_succ_le_self, ↓reduceIte, mul_zero, add_zero]
      ring
    · have h1 : ¬ k ≤ n := by omega
      have h2 : ¬ k + 1 ≤ n := by omega
      simp [h1, h2]

end ClosedFormAndODE

/-! ### 2. Complex Orthogonality on Origin-Enclosing Circles and Residue Moments -/

section OrthogonalityAndMoments

private lemma circleMap_ne_zero_of_norm_lt {c : ℂ} {r : ℝ} (hr : ‖c‖ < r) {z : ℂ}
    (hz : z ∈ Metric.sphere c r) : z ≠ 0 := by
  intro h0
  rw [Metric.mem_sphere, h0, dist_zero_left] at hz
  linarith

/-- **Complex orthogonality of monic Bessel polynomials**: for distinct `m ≠ n` and any circle
`C(c, r)` enclosing the origin (`‖c‖ < r`),
`∮ z in C(c, r), B_n(z) * B_m(z) * exp (-2 / z) = 0`. -/
theorem circleIntegral_besselMonicPoly_mul_exp_eq_zero {c : ℂ} {r : ℝ} (hr : ‖c‖ < r)
    {m n : ℕ} (hmn : m ≠ n) :
    (∮ z in C(c, r),
        (besselMonicPoly ℂ n).eval z *
          (besselMonicPoly ℂ m).eval z * exp (-2 / z)) = 0 := by
  let Pn := besselMonicPoly ℂ n
  let Pm := besselMonicPoly ℂ m
  let F : ℂ → ℂ := fun z ↦
    z ^ 2 * (Pn.derivative.eval z * Pm.eval z - Pn.eval z * Pm.derivative.eval z) * exp (-2 / z)
  let Knm : ℂ := (n : ℂ) * ((n : ℂ) + 1) - (m : ℂ) * ((m : ℂ) + 1)
  have hderiv : ∀ z : ℂ, z ≠ 0 →
      HasDerivAt F (Knm * (Pn.eval z * Pm.eval z * exp (-2 / z))) z := by
    intro z hz
    have hz2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have hPn := Pn.hasDerivAt z
    have hPn' := Pn.derivative.hasDerivAt z
    have hPm := Pm.hasDerivAt z
    have hPm' := Pm.derivative.hasDerivAt z
    have hW : HasDerivAt
        (fun w : ℂ ↦ Pn.derivative.eval w * Pm.eval w - Pn.eval w * Pm.derivative.eval w)
        (Pn.derivative.derivative.eval z * Pm.eval z -
          Pn.eval z * Pm.derivative.derivative.eval z) z := by
      exact ((hPn'.mul hPm).sub (hPn.mul hPm')).congr_deriv (by ring)
    have harg : HasDerivAt (fun w : ℂ ↦ -2 / w) (2 / z ^ 2) z := by
      have hinv : HasDerivAt (fun w : ℂ ↦ -2 * w⁻¹) (2 / z ^ 2) z :=
        ((hasDerivAt_inv hz).const_mul (-2 : ℂ)).congr_deriv (by rw [div_eq_mul_inv]; ring)
      simpa only [← div_eq_mul_inv] using hinv
    have hexp : HasDerivAt (fun w : ℂ ↦ exp (-2 / w)) (exp (-2 / z) * (2 / z ^ 2)) z :=
      (hasDerivAt_exp (-2 / z)).comp z harg
    have hode_n := congrArg (fun p : ℂ[X] ↦ p.eval z) (besselMonicPoly_ode ℂ n)
    have hode_m := congrArg (fun p : ℂ[X] ↦ p.eval z) (besselMonicPoly_ode ℂ m)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hode_n hode_m
    refine ((hz2.mul hW).mul hexp).congr_deriv ?_
    dsimp only [Knm, Pi.mul_apply]
    have halg :
        (2 * z * (Pn.derivative.eval z * Pm.eval z - Pn.eval z * Pm.derivative.eval z) +
          z ^ 2 * (Pn.derivative.derivative.eval z * Pm.eval z -
            Pn.eval z * Pm.derivative.derivative.eval z)) * exp (-2 / z) +
          z ^ 2 * (Pn.derivative.eval z * Pm.eval z - Pn.eval z * Pm.derivative.eval z) *
            (exp (-2 / z) * (2 / z ^ 2)) =
          ((z ^ 2 * Pn.derivative.derivative.eval z + (2 * z + 2) * Pn.derivative.eval z) *
              Pm.eval z -
            Pn.eval z *
              (z ^ 2 * Pm.derivative.derivative.eval z + (2 * z + 2) * Pm.derivative.eval z)) *
            exp (-2 / z) := by
      field_simp [hz]
      ring
    rw [halg, hode_n, hode_m]
    ring
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg c) hr
  have hint :
      (∮ z in C(c, r), Knm * (Pn.eval z * Pm.eval z * exp (-2 / z))) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr_pos.le fun z hz ↦
      (hderiv z (circleMap_ne_zero_of_norm_lt hr hz)).hasDerivWithinAt
  rw [circleIntegral.integral_const_mul] at hint
  have hK_ne : Knm ≠ 0 := by
    have hz_eq : Knm = ((((n : ℤ) - m) * ((n : ℤ) + m + 1) : ℤ) : ℂ) := by
      dsimp only [Knm]; push_cast; ring
    rw [hz_eq, Int.cast_ne_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (mt Int.ofNat.inj hmn.symm)) (by omega)
  exact (mul_eq_zero.mp hint).resolve_left hK_ne

/-- Complex orthogonality of monic Bessel polynomials on centered circles `C(0, r)` (`0 < r`). -/
theorem circleIntegral_besselMonicPoly_mul_exp_zero_eq_zero {r : ℝ} (hr : 0 < r)
    {m n : ℕ} (hmn : m ≠ n) :
    (∮ z in C(0, r),
        (besselMonicPoly ℂ n).eval z *
          (besselMonicPoly ℂ m).eval z * exp (-2 / z)) = 0 :=
  circleIntegral_besselMonicPoly_mul_exp_eq_zero (by simpa using hr) hmn

/-- **Residue moments** of `exp (-2 / z)` over any origin-enclosing circle `C(c, r)`
(`‖c‖ < r`):
`(1 / (2 * π * I)) * ∮ z in C(c, r), z ^ m * exp (-2 / z) = (-2) ^ (m + 1) / (m + 1)!`. -/
theorem two_pi_I_inv_mul_circleIntegral_pow_mul_exp {c : ℂ} {r : ℝ} (hr : ‖c‖ < r) (m : ℕ) :
    (1 / (2 * Real.pi * I)) * (∮ z in C(c, r), z ^ m * exp (-2 / z)) =
      (-2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg c) hr
  have hδ_pos : 0 < r - ‖c‖ := sub_pos.mpr hr
  let g : ℕ → ℂ → ℂ := fun k z ↦ z ^ m * ((-2 / z) ^ k / (k.factorial : ℂ))
  have hsum_eq : ∀ z : ℂ, z ^ m * exp (-2 / z) = ∑' k : ℕ, g k z := by
    intro z
    rw [exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  have hbound : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.sphere c r →
      ‖g k z‖ ≤ (r + ‖c‖) ^ m * ((2 / (r - ‖c‖)) ^ k / (k.factorial : ℝ)) := by
    intro k z hz
    have hdist : ‖z - c‖ = r := by rwa [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_lo : r - ‖c‖ ≤ ‖z‖ := by
      have htri := norm_sub_le c z
      rw [norm_sub_rev] at htri
      linarith [hdist]
    have hz_hi : ‖z‖ ≤ r + ‖c‖ := by
      have htri := norm_add_le (z - c) c
      rw [sub_add_cancel] at htri
      linarith [hdist]
    have hdiv_le : ‖-2 / z‖ ≤ 2 / (r - ‖c‖) := by
      rw [norm_div, norm_neg, norm_ofNat]
      exact div_le_div₀ (by norm_num) le_rfl hδ_pos hz_lo
    rw [show g k z = z ^ m * ((-2 / z) ^ k / (k.factorial : ℂ)) from rfl, norm_mul, norm_pow,
      norm_div, norm_pow, Complex.norm_natCast]
    gcongr
  have hu : Summable fun k : ℕ ↦ (r + ‖c‖) ^ m * ((2 / (r - ‖c‖)) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 / (r - ‖c‖))).mul_left _
  have htend_unif :
      TendstoUniformlyOn (fun N z ↦ ∑ k ∈ range N, g k z) (fun z ↦ z ^ m * exp (-2 / z))
        Filter.atTop (Metric.sphere c r) := by
    simpa only [← hsum_eq] using tendstoUniformlyOn_tsum_nat hu hbound
  have hcont_g (k : ℕ) : ContinuousOn (g k) (Metric.sphere c r) := by
    intro z hz
    have hz0 := circleMap_ne_zero_of_norm_lt hr hz
    refine (((continuous_pow m).continuousAt).mul (((continuousAt_const.div continuousAt_id hz0).pow
      k).div_const _)).continuousWithinAt
  have hcont_partial : ∀ᶠ N in Filter.atTop,
      ContinuousOn (fun z ↦ ∑ k ∈ range N, g k z) (Metric.sphere c r) :=
    Filter.Eventually.of_forall fun N ↦ continuousOn_finsetSum _ fun k _ ↦ hcont_g k
  have htend_int :
      Filter.Tendsto (fun N ↦ ∮ z in C(c, r), ∑ k ∈ range N, g k z) Filter.atTop
        (𝓝 (∮ z in C(c, r), z ^ m * exp (-2 / z))) :=
    TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn hr_pos.le hcont_partial htend_unif
  have hterm_int (k : ℕ) :
      (∮ z in C(c, r), g k z) =
        if k = m + 1 then ((-2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) * (2 * Real.pi * I)
        else 0 := by
    have hcongr :
        (∮ z in C(c, r), g k z) =
          ∮ z in C(c, r), ((-2 : ℂ) ^ k / (k.factorial : ℂ)) * (z - 0) ^ ((m : ℤ) - (k : ℤ)) := by
      refine circleIntegral.integral_congr hr_pos.le fun z hz ↦ ?_
      have hz0 := circleMap_ne_zero_of_norm_lt hr hz
      dsimp only [g]
      rw [sub_zero, div_pow, zpow_sub₀ hz0, zpow_natCast, zpow_natCast]
      ring
    rw [hcongr, circleIntegral.integral_const_mul]
    split_ifs with hkm
    · subst hkm
      rw [show (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
      simp_rw [_root_.zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hr)]
    · have hne : (m : ℤ) - (k : ℤ) ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hne c 0 r, mul_zero]
  have hpartial_eq : ∀ᶠ N in Filter.atTop,
      (∮ z in C(c, r), ∑ k ∈ range N, g k z) =
        ((-2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) * (2 * Real.pi * I) := by
    filter_upwards [Filter.eventually_ge_atTop (m + 2)] with N hN
    rw [circleIntegral.integral_fun_sum fun k _ ↦ (hcont_g k).circleIntegrable hr_pos.le]
    simp_rw [hterm_int]
    rw [Finset.sum_ite_eq']
    simp [Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 1)) hN]
  have hint_eq :
      (∮ z in C(c, r), z ^ m * exp (-2 / z)) =
        ((-2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) * (2 * Real.pi * I) :=
    tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' (hpartial_eq.mono fun _ h ↦ h.symm))
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hint_eq]
  field_simp [h2piI]

/-- Residue moments of `exp (-2 / z)` on centered circles `C(0, r)` (`0 < r`). -/
theorem two_pi_I_inv_mul_circleIntegral_pow_mul_exp_zero {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (1 / (2 * Real.pi * I)) * (∮ z in C(0, r), z ^ m * exp (-2 / z)) =
      (-2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) :=
  two_pi_I_inv_mul_circleIntegral_pow_mul_exp (by simpa using hr) m

/-- Normalized residue moments of `exp (-2 / z)` on `C(0, r)` (`0 < r`):
`-(1 / (4 * π * I)) * ∮ z in C(0, r), z ^ m * exp (-2 / z) = (-1) ^ m * 2 ^ m / (m + 1)!`. -/
theorem normalized_circleIntegral_pow_mul_exp {r : ℝ} (hr : 0 < r) (m : ℕ) :
    -(1 / (4 * Real.pi * I)) * (∮ z in C(0, r), z ^ m * exp (-2 / z)) =
      (((-1 : ℝ) ^ m * (2 : ℝ) ^ m / ((m + 1).factorial : ℝ) : ℝ) : ℂ) := by
  have h := two_pi_I_inv_mul_circleIntegral_pow_mul_exp_zero hr m
  have h4 : -(1 / (4 * (Real.pi : ℂ) * I)) = -(1 / 2 : ℂ) * (1 / (2 * (Real.pi : ℂ) * I)) := by
    ring
  rw [h4, mul_assoc, h]
  push_cast
  rw [pow_succ (-2 : ℂ) m, show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow]
  ring

end OrthogonalityAndMoments

/-! ### 3. Bessel Schwarz Matrix and Hurwitz Stability -/

section BesselSchwarz

/-- The `k × k` Bessel Schwarz matrix `J_k`, a tridiagonal matrix with diagonal `(-1, 0, ..., 0)`,
subdiagonal `-((4 * (j + 1) ^ 2 - 1)⁻¹)` at `(j + 1, j)`, and superdiagonal `1` at `(i, i + 1)`.
-/
def besselSchwarzMatrix (K : Type*) [Field K] (k : ℕ) : Matrix (Fin k) (Fin k) K :=
  tridiagonalMatrix
    (fun j ↦ -((4 * ((j + 1 : K)) ^ 2 - 1)⁻¹))
    (fun i ↦ if i = 0 then -1 else 0)
    (fun _ ↦ 1)
    k

variable (K : Type*) [Field K]

/-- Definitional equation for `besselSchwarzMatrix`. -/
theorem besselSchwarzMatrix_def (k : ℕ) :
    besselSchwarzMatrix K k =
      tridiagonalMatrix
        (fun j ↦ -((4 * ((j + 1 : K)) ^ 2 - 1)⁻¹))
        (fun i ↦ if i = 0 then -1 else 0)
        (fun _ ↦ 1)
        k := rfl

/-- Entrywise evaluation of `besselSchwarzMatrix`. -/
@[simp, grind =]
theorem besselSchwarzMatrix_apply {k : ℕ} (i j : Fin k) :
    besselSchwarzMatrix K k i j =
      if (i : ℕ) = j then (if (i : ℕ) = 0 then -1 else 0)
      else if (i : ℕ) + 1 = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then -((4 * ((j + 1 : K)) ^ 2 - 1)⁻¹)
      else 0 := rfl

/-- Every `besselSchwarzMatrix` is tridiagonal. -/
@[simp]
theorem isTridiagonal_besselSchwarzMatrix (k : ℕ) : (besselSchwarzMatrix K k).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ k

/-- Every `besselSchwarzMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_besselSchwarzMatrix (k : ℕ) :
    (besselSchwarzMatrix K k).IsUpperHessenberg :=
  isUpperHessenberg_tridiagonalMatrix _ _ _ k

/-- Leading principal submatrix stability for `besselSchwarzMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_besselSchwarzMatrix {r k : ℕ} (h : r ≤ k) :
    (besselSchwarzMatrix K k).submatrix (Fin.castLE h) (Fin.castLE h) =
      besselSchwarzMatrix K r :=
  submatrix_castLE_tridiagonalMatrix _ _ _ h

/-- Ring-homomorphism naturality of `besselSchwarzMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_besselSchwarzMatrix {L : Type*} [Field L] (f : K →+* L) (k : ℕ) :
    (besselSchwarzMatrix K k).map f = besselSchwarzMatrix L k := by
  rw [besselSchwarzMatrix_def, map_tridiagonalMatrix, besselSchwarzMatrix_def]
  congr 1
  · ext j; simp [map_ofNat]
  · ext i; split_ifs <;> simp
  · ext i; simp

/-- The characteristic polynomial of the `k × k` Bessel Schwarz matrix equals the `k`-th monic
Bessel polynomial `besselMonicPoly K k`. -/
theorem charpoly_besselSchwarzMatrix [CharZero K] (k : ℕ) :
    (besselSchwarzMatrix K k).charpoly = besselMonicPoly K k := by
  let a' : ℕ → K[X] := fun j ↦ Polynomial.C ((4 * ((j + 1 : K)) ^ 2 - 1)⁻¹)
  let b' : ℕ → K[X] := fun i ↦ if i = 0 then Polynomial.X + 1 else Polynomial.X
  let c' : ℕ → K[X] := fun _ ↦ -1
  have hchar : (besselSchwarzMatrix K k).charmatrix = tridiagonalMatrix a' b' c' k := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, tridiagonalMatrix_apply, besselSchwarzMatrix_apply]
      simp only [ite_true]
      by_cases hi0 : (i : ℕ) = 0 <;> simp [b', hi0, sub_eq_add_neg]
    · have hij_val : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      rw [charmatrix_apply_ne _ _ _ hij, tridiagonalMatrix_apply, besselSchwarzMatrix_apply]
      simp only [hij_val, ite_false]
      split_ifs <;> simp [a', c']
  rw [charpoly, hchar]
  refine det_tridiagonalMatrix_eq_of_threeTerm (u := besselMonicPoly K) ?_ ?_
    fun m _ ↦ ?_
  · exact besselMonicPoly_zero K
  · intro _; simp [b']
  · simp only [besselMonicPoly_add_two, a', b', c', Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    ring

end BesselSchwarz

private def besselSchwarzWeight : ℕ → ℝ
  | 0 => 1
  | j + 1 => (4 * ((j + 1 : ℝ)) ^ 2 - 1) * besselSchwarzWeight j

private lemma besselSchwarzWeight_pos (j : ℕ) : 0 < besselSchwarzWeight j := by
  induction j with
  | zero => simp [besselSchwarzWeight]
  | succ k ih =>
    have hfac : 0 < 4 * ((k + 1 : ℝ)) ^ 2 - 1 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact mul_pos hfac ih

private lemma besselSchwarzWeight_mul_inv (j : ℕ) :
    (besselSchwarzWeight (j + 1) : ℂ) * ((4 * ((j + 1 : ℂ)) ^ 2 - 1)⁻¹) =
      (besselSchwarzWeight j : ℂ) := by
  have hne : 4 * ((j + 1 : ℂ)) ^ 2 - 1 ≠ 0 := by
    have hpos : 0 < 4 * ((j + 1 : ℝ)) ^ 2 - 1 := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have hcast : ((4 * ((j + 1 : ℝ)) ^ 2 - 1 : ℝ) : ℂ) = 4 * ((j + 1 : ℂ)) ^ 2 - 1 := by
      push_cast; ring
    rw [← hcast, Complex.ofReal_ne_zero]
    exact hpos.ne'
  rw [besselSchwarzWeight, Complex.ofReal_mul]
  push_cast
  field_simp [hne]

/-- **Hurwitz stability of monic Bessel polynomials**: every complex root `z` of
`Polynomial.besselMonicPoly ℂ n` has strictly negative real part `z.re < 0`. -/
theorem re_lt_zero_of_eval_besselMonicPoly_eq_zero {n : ℕ} {z : ℂ}
    (hz : (besselMonicPoly ℂ n).eval z = 0) : z.re < 0 := by
  cases n with
  | zero => simp at hz
  | succ m =>
    rw [← charpoly_besselSchwarzMatrix ℂ (m + 1), Matrix.eval_charpoly] at hz
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hmv : besselSchwarzMatrix ℂ (m + 1) *ᵥ v = z • v := by
      ext i
      have hi := congrFun hv_eq i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, sub_eq_zero] at hi
      exact hi.symm
    let S : ℂ := ∑ i : Fin (m + 1), (besselSchwarzWeight i : ℂ) * star (v i) *
      (besselSchwarzMatrix ℂ (m + 1) *ᵥ v) i
    let E : ℝ := ∑ i : Fin (m + 1), besselSchwarzWeight i * ‖v i‖ ^ 2
    have hS_lhs : S = z * (E : ℂ) := by
      dsimp only [S, E]
      rw [hmv, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul,
        show (besselSchwarzWeight i : ℂ) * star (v i) * (z * v i) =
          z * ((besselSchwarzWeight i : ℂ) * (star (v i) * v i)) by ring,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    have hE_pos : 0 < E := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hterm_pos : 0 < besselSchwarzWeight i₀ * ‖v i₀‖ ^ 2 :=
        mul_pos (besselSchwarzWeight_pos i₀) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀))
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (besselSchwarzWeight_pos i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    have hM_split (i j : Fin (m + 1)) :
        besselSchwarzMatrix ℂ (m + 1) i j =
          (if (i : ℕ) = j then (if (i : ℕ) = 0 then (-1 : ℂ) else 0) else 0) +
          (if (i : ℕ) + 1 = j then (1 : ℂ) else 0) +
          (if (i : ℕ) = (j : ℕ) + 1 then -((4 * ((j + 1 : ℂ)) ^ 2 - 1)⁻¹) else 0) := by
      rw [besselSchwarzMatrix_apply]
      by_cases h1 : (i : ℕ) = j
      · have h2 : (i : ℕ) + 1 ≠ j := by omega
        have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero]
      · by_cases h2 : (i : ℕ) + 1 = j
        · have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
          simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
        · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add]
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
    have hS_expand : S =
        -(‖v 0‖ ^ 2 : ℂ) +
          ∑ k : Fin m, (besselSchwarzWeight k : ℂ) *
            (star (v k.castSucc) * v k.succ - star (v k.succ) * v k.castSucc) := by
      have hS1 : S =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) = j then (if (i : ℕ) = 0 then (-1 : ℂ) else 0) else 0) * v j)) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) + 1 = j then (1 : ℂ) else 0) * v j)) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) = (j : ℕ) + 1 then -((4 * ((j + 1 : ℂ)) ^ 2 - 1)⁻¹) else 0) *
                v j)) := by
        dsimp only [S]
        simp_rw [Matrix.mulVec, dotProduct, hM_split, Finset.mul_sum]
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      have hdiag :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) = j then (if (i : ℕ) = 0 then (-1 : ℂ) else 0) else 0) * v j)) =
            -(‖v 0‖ ^ 2 : ℂ) := by
        have hinner (i : Fin (m + 1)) :
            (∑ j : Fin (m + 1), (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) = j then (if (i : ℕ) = 0 then (-1 : ℂ) else 0) else 0) * v j)) =
              if i = 0 then -(‖v 0‖ ^ 2 : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hi0 : i = 0
            · subst hi0; simp [besselSchwarzWeight, Complex.conj_mul']
            · have hi_val : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              simp [hi0, hi_val]
          · intro j _ hji
            have hij_val : (i : ℕ) ≠ j := fun h ↦ hji (Fin.ext h).symm
            simp [hij_val]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        simp_rw [hinner]
        simp
      have hsup :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) + 1 = j then (1 : ℂ) else 0) * v j)) =
            ∑ k : Fin m, (besselSchwarzWeight k : ℂ) * star (v k.castSucc) * v k.succ := by
        rw [Fin.sum_univ_castSucc]
        have hlast :
            (∑ j : Fin (m + 1),
              (besselSchwarzWeight (Fin.last m) : ℂ) * star (v (Fin.last m)) *
                ((if (Fin.last m : ℕ) + 1 = j then (1 : ℂ) else 0) * v j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hne : m + 1 ≠ (j : ℕ) := by omega
            simp [hne]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k.succ]
        · simp [Fin.val_castSucc]
        · intro j _ hjk
          have hne : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext (by simpa using h.symm))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k.succ) hmem
      have hsub :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (besselSchwarzWeight i : ℂ) * star (v i) *
              ((if (i : ℕ) = (j : ℕ) + 1 then -((4 * ((j + 1 : ℂ)) ^ 2 - 1)⁻¹) else 0) *
                v j)) =
            ∑ k : Fin m, -((besselSchwarzWeight k : ℂ) * star (v k.succ) * v k.castSucc) := by
        rw [Finset.sum_comm, Fin.sum_univ_castSucc]
        have hlast :
            (∑ i : Fin (m + 1),
              (besselSchwarzWeight i : ℂ) * star (v i) *
                ((if (i : ℕ) = (Fin.last m : ℕ) + 1 then
                  -((4 * (((Fin.last m : ℕ) + 1 : ℂ)) ^ 2 - 1)⁻¹) else 0) *
                  v (Fin.last m))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hne : (i : ℕ) ≠ m + 1 := by omega
            simp [hne]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k.succ]
        · simp only [Fin.val_succ, Fin.val_castSucc, ite_true]
          have hw := besselSchwarzWeight_mul_inv k
          calc (besselSchwarzWeight (k + 1) : ℂ) * star (v k.succ) *
                (-((4 * ((k + 1 : ℂ)) ^ 2 - 1)⁻¹) * v k.castSucc)
              = -(((besselSchwarzWeight (k + 1) : ℂ) * ((4 * ((k + 1 : ℂ)) ^ 2 - 1)⁻¹)) *
                  star (v k.succ) * v k.castSucc) := by ring
            _ = -((besselSchwarzWeight k : ℂ) * star (v k.succ) * v k.castSucc) := by rw [hw]
        · intro i _ hik
          have hne : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hik (Fin.ext (by simpa using h))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k.succ) hmem
      rw [hS1, hdiag, hsup, hsub, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hre_skew (a b : ℂ) (w : ℝ) : ((w : ℂ) * (star a * b - star b * a)).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hS_re : S.re = -(‖v 0‖ ^ 2) := by
      rw [hS_expand, Complex.add_re, Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.re_sum]
      simp_rw [hre_skew]
      simp
    have hz_re_mul : z.re * E = -(‖v 0‖ ^ 2) := by
      have h := congrArg Complex.re hS_lhs
      rw [hS_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
      exact h.symm
    have hz_le : z.re ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < z.re * E := mul_pos hgt hE_pos
      have hnonpos : -(‖v 0‖ ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
      linarith
    by_contra hnot
    have hz0 : z.re = 0 := le_antisymm hz_le (not_lt.mp hnot)
    have hv0_norm : ‖v 0‖ = 0 := by
      rw [hz0, zero_mul] at hz_re_mul
      nlinarith [sq_nonneg ‖v 0‖]
    have hv0 : v 0 = 0 := norm_eq_zero.mp hv0_norm
    have hzero : ∀ (k : ℕ) (hk : k < m + 1), v ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => intro _; exact hv0
      | one =>
        intro hk1
        have hrow := congrFun hmv ⟨0, Nat.succ_pos m⟩
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
        have hsum : (∑ j : Fin (m + 1), besselSchwarzMatrix ℂ (m + 1) ⟨0, Nat.succ_pos m⟩ j *
            v j) = v ⟨1, hk1⟩ := by
          rw [Finset.sum_eq_single ⟨1, hk1⟩]
          · simp [besselSchwarzMatrix_apply]
          · intro j _ hj1
            by_cases hj0 : j = 0
            · subst hj0; simp [hv0]
            · have hne0 : (0 : ℕ) ≠ j := fun h ↦ hj0 (Fin.ext h.symm)
              have hne1 : 1 ≠ (j : ℕ) := fun h ↦ hj1 (Fin.ext h.symm)
              rw [besselSchwarzMatrix_apply]
              simp [hne0, hne1]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hv0' : v ⟨0, Nat.succ_pos m⟩ = 0 := hv0
        rw [hsum, hv0', mul_zero] at hrow
        exact hrow
      | more r ihr0 ihr1 =>
        intro hk2
        have hr0 : r < m + 1 := by omega
        have hr1 : r + 1 < m + 1 := by omega
        have hvr0 : v ⟨r, hr0⟩ = 0 := ihr0 hr0
        have hvr1 : v ⟨r + 1, hr1⟩ = 0 := ihr1 hr1
        have hrow := congrFun hmv ⟨r + 1, hr1⟩
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
        have hsum : (∑ j : Fin (m + 1), besselSchwarzMatrix ℂ (m + 1) ⟨r + 1, hr1⟩ j *
            v j) = v ⟨r + 2, hk2⟩ := by
          rw [Finset.sum_eq_single ⟨r + 2, hk2⟩]
          · rw [besselSchwarzMatrix_apply]
            simp
          · intro j _ hj2
            by_cases hj0 : j = ⟨r, hr0⟩
            · subst hj0; simp [hvr0]
            · by_cases hj1 : j = ⟨r + 1, hr1⟩
              · subst hj1; simp [hvr1]
              · have hne_eq : r + 1 ≠ (j : ℕ) := fun h ↦ hj1 (Fin.ext h.symm)
                have hne_sup : r + 1 + 1 ≠ (j : ℕ) := fun h ↦ hj2 (Fin.ext h.symm)
                have hne_sub : r ≠ (j : ℕ) := fun h ↦ hj0 (Fin.ext h.symm)
                rw [besselSchwarzMatrix_apply]
                simp [hne_eq, hne_sup, hne_sub]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, hvr1, mul_zero] at hrow
        exact hrow
    apply hv_ne
    ext ⟨k, hk⟩
    exact hzero k hk

/-! ### 4. Bessel Inverse Fourier Series and `Complex.besselI` Identity -/

section InverseFourier

private lemma hasSum_besselFourier_core (t : ℂ) :
    HasSum
      (fun k : ℕ ↦ ((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial))
      (regularizedHGFun 0 {(2 : ℂ)} (2 * I * t)) := by
  refine (hasSum_regularizedHGFun (a := 0) (b := {(2 : ℂ)}) (by simp) (2 * I * t)).congr_fun
    fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton, show (2 : ℂ) + k = ((k + 1 : ℕ) : ℂ) + 1 by
    push_cast; ring, Gamma_nat_eq_factorial, mul_pow, mul_pow]
  ring

/-- Summability of the normalized Bessel inverse Fourier series for all `t : ℂ`. -/
theorem summable_besselInverseFourier_normalized (t : ℂ) :
    Summable fun k : ℕ ↦
      (1 / (2 * Real.pi : ℂ)) * (((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) :=
  (hasSum_besselFourier_core t).summable.mul_left _

/-- Summability of the unnormalized Bessel inverse Fourier series for all `t : ℂ`. -/
theorem summable_besselInverseFourier (t : ℂ) :
    Summable fun k : ℕ ↦
      -(1 / (2 * Real.pi : ℂ)) *
        (((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) := by
  have h := (hasSum_besselFourier_core t).summable.mul_left (-(1 / (Real.pi : ℂ)))
  refine h.congr fun k ↦ ?_
  rw [pow_succ]
  ring

/-- `HasSum` for the normalized Bessel inverse Fourier series for all `t : ℂ`. -/
theorem hasSum_besselInverseFourier_normalized (t : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) *
          (((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial)))
      ((1 / (2 * Real.pi : ℂ)) *
        ∑' k : ℕ, ((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) := by
  rw [(hasSum_besselFourier_core t).tsum_eq]
  exact (hasSum_besselFourier_core t).mul_left _

/-- `HasSum` for the unnormalized Bessel inverse Fourier series for all `t : ℂ`. -/
theorem hasSum_besselInverseFourier (t : ℂ) :
    HasSum
      (fun k : ℕ ↦
        -(1 / (2 * Real.pi : ℂ)) *
          (((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial)))
      (-(1 / (2 * Real.pi : ℂ)) *
        ∑' k : ℕ, ((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) := by
  have hsum :
      Summable fun k : ℕ ↦
        ((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial) := by
    refine ((hasSum_besselFourier_core t).summable.mul_left (2 : ℂ)).congr fun k ↦ ?_
    rw [pow_succ]
    ring
  exact hsum.hasSum.mul_left _

private lemma sqrt_sq_eq_self (a : ℂ) : (sqrt a) ^ 2 = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [sqrt, sq, ← cpow_add _ _ ha]
    norm_num

private lemma besselI_one_sqrt_div (t : ℂ) (ht : t ≠ 0) :
    besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t)) =
      (1 / (2 * Real.pi : ℂ)) * regularizedHGFun 0 {(2 : ℂ)} (2 * I * t) := by
  set w : ℂ := sqrt (8 * I * t)
  have h8t : 8 * I * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) ht
  have hw2 : w ^ 2 = 8 * I * t := sqrt_sq_eq_self (8 * I * t)
  have hw0 : w ≠ 0 := by
    intro hw
    rw [hw, zero_pow two_ne_zero] at hw2
    exact h8t hw2.symm
  rw [besselI_def, show (1 : ℂ) + 1 = 2 by norm_num, cpow_one,
    show (w / 2) ^ 2 = 2 * I * t by linear_combination hw2 / 4]
  field_simp [hw0]

/-- `HasSum` identification of the normalized Bessel inverse Fourier series with
`besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t))` for `t ≠ 0`. -/
theorem hasSum_besselInverseFourier_normalized_eq_besselI {t : ℂ} (ht : t ≠ 0) :
    HasSum
      (fun k : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) *
          (((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial)))
      (besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t))) := by
  rw [besselI_one_sqrt_div t ht]
  exact (hasSum_besselFourier_core t).mul_left _

/-- `HasSum` identification of the unnormalized Bessel inverse Fourier series with
`-2 * besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t))` for `t ≠ 0`. -/
theorem hasSum_besselInverseFourier_eq_besselI {t : ℂ} (ht : t ≠ 0) :
    HasSum
      (fun k : ℕ ↦
        -(1 / (2 * Real.pi : ℂ)) *
          (((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial)))
      (-(2 : ℂ) * besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t))) := by
  rw [show -(2 : ℂ) * besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t)) =
      -(2 : ℂ) * (besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t))) by ring]
  refine ((hasSum_besselInverseFourier_normalized_eq_besselI ht).mul_left (-(2 : ℂ))).congr_fun
    fun k ↦ ?_
  rw [pow_succ]
  ring

/-- Normalized Bessel inverse Fourier series identity: for `t ≠ 0`,
`(1 / (2 * π)) * ∑' k, (2 ^ k * (I * t) ^ k) / (k! * (k + 1)!) = I_1(√(8it)) / (π √(8it))`. -/
theorem besselInverseFourier_normalized_eq_besselI {t : ℂ} (ht : t ≠ 0) :
    (1 / (2 * Real.pi : ℂ)) *
        (∑' k : ℕ, ((2 : ℂ) ^ k * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) =
      besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t)) :=
  (hasSum_besselInverseFourier_normalized t).unique
    (hasSum_besselInverseFourier_normalized_eq_besselI ht)

/-- Unnormalized Bessel inverse Fourier series identity: for `t ≠ 0`,
`-(1 / (2 * π)) * ∑' k, (2 ^ (k + 1) * (I * t) ^ k) / (k! * (k + 1)!) =
-2 * I_1(√(8it)) / (π √(8it))`. -/
theorem besselInverseFourier_eq_besselI {t : ℂ} (ht : t ≠ 0) :
    -(1 / (2 * Real.pi : ℂ)) *
        (∑' k : ℕ, ((2 : ℂ) ^ (k + 1) * (I * t) ^ k) / (k.factorial * (k + 1).factorial)) =
      -(2 : ℂ) * besselI 1 (sqrt (8 * I * t)) / (Real.pi * sqrt (8 * I * t)) :=
  (hasSum_besselInverseFourier t).unique (hasSum_besselInverseFourier_eq_besselI ht)

/-- Concrete discrepancy witness at `t = -I` for the factor-of-2 mismatch in the inverse Fourier
series display of Section `\label{section:Bessel}`: the series with `2 ^ (k + 1)` does not equal
`-I_1(\sqrt{8it}) / (\pi \sqrt{8it})`. -/
theorem besselInverseFourier_paper_discrepancy :
    -(1 / (2 * Real.pi : ℂ)) *
        (∑' k : ℕ, ((2 : ℂ) ^ (k + 1) * (I * (-I)) ^ k) / (k.factorial * (k + 1).factorial)) ≠
      -(besselI 1 (sqrt (8 * I * (-I))) / (Real.pi * sqrt (8 * I * (-I)))) := by
  have ht : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  rw [besselInverseFourier_eq_besselI ht]
  have h8 : 8 * I * (-I) = (8 : ℂ) := by
    calc 8 * I * (-I) = -8 * (I * I) := by ring
      _ = 8 := by rw [I_mul_I]; ring
  have hsqrt : sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by
    rw [← ofReal_ofNat, sqrt_eq_real_add_ite]
    simp
  have hpos_sqrt : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hb_pos : 0 < Real.besselI 1 (Real.sqrt 8) :=
    Real.besselI_pos (by norm_num) hpos_sqrt
  have hb_real :
      besselI (1 : ℂ) (Real.sqrt 8 : ℂ) = ((Real.besselI 1 (Real.sqrt 8) : ℝ) : ℂ) := by
    simpa using (Real.ofReal_besselI_of_nonneg 1 hpos_sqrt.le).symm
  have hb_ne : besselI 1 (sqrt (8 * I * (-I))) ≠ 0 := by
    rw [h8, hsqrt, hb_real, ofReal_ne_zero]
    exact hb_pos.ne'
  have hden : (Real.pi : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ofReal_ne_zero.mpr hpos_sqrt.ne')
  intro heq
  rw [h8, hsqrt] at heq
  have hmul := congrArg (fun z : ℂ ↦ z * ((Real.pi : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ))) heq
  field_simp [hden] at hmul
  apply hb_ne
  rw [h8, hsqrt]
  linear_combination -hmul

end InverseFourier

end

end Papers.arxiv_2406_11032
