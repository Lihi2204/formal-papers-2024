/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Ignacio Zurrián, "The
   Pascal matrix, commuting tridiagonal operators and Fourier algebras", arXiv:2407.21680,
   https://arxiv.org/abs/2407.21680, DOI: https://doi.org/10.1016/j.laa.2025.09.023. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21680.Bispectrality
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.LinearAlgebra.Determinant.ShiftedBinomial
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Structure of the Pascal Fourier Algebras and Alternating Binomial Identities

Formalization of integer-indexed binomial coefficients, alternating binomial orthogonality,
coefficient-inversion formulas for intertwined difference operators on `pascalKernel`, the
combinatorial expansion of `(y + (y + 1) δ_y)^n` and its alternating binomial sum identity,
generator and polynomial characterizations of `𝓕_x(ψ)` and `𝓕_y(ψ)` via Helou–Sellers'
shifted-binomial determinant, and finite-bandwidth matrix intertwining classification for `Ψ`.

## Main declarations

* `intBinom`, `hasSum_alternating_choose_mul_choose`, `tsum_alternating_choose_mul_choose`,
  `hasSum_alternating_add_choose_mul_choose`, `tsum_alternating_add_choose_mul_choose`,
  `not_literal_orthogonal_finset`, `not_literal_orthogonal_tsum`.
* `diffOpCoeff_left_eq_sum`, `diffOpCoeff_right_eq_sum`, `diffOpCoeff_left_eq_tsum`,
  `diffOpCoeff_right_eq_tsum`, `not_literal_coeff_inversion_left`,
  `not_literal_coeff_inversion_right`.
* `fubarIndexFinset`, `fubarBoundIdx`, `fubarTerm`, `coordDiffOp_add_mul_shiftDiffOp_pow`,
  `pascalFourierMap_coordDiffOp_pow`, `sum_alternating_pow_choose_mul_choose`,
  `tsum_alternating_pow_choose_mul_choose`, `not_literal_fubar_finset`, `not_literal_fubar_tsum`.
* `coordDiffOp_pow`, `aeval_coordDiffOp`, `coordDiffOp_mul_adjShiftDiffOp_pow`,
  `mem_leftFourierSubalgebra_iff_exists_poly`, `leftFourierSubalgebra_eq_adjoin`,
  `rightFourierSubalgebra_eq_adjoin`, `eq_pascalFourierAlgEquiv_of_generators`,
  `fourierAlgebra_pascalKernel_main`, `fourierAlgebra_pascalKernel_real`,
  `semiInfMul_lowerPascalInf_classification`, `binomial_linear_relation_mem_adjoin`,
  `adjShiftDiffOp_not_mem_leftFourierSubalgebra_of_isDomain`,
  `adjShiftDiffOp_not_mem_leftFourierSubalgebra`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 546–618) and
Section 1 (lines 342–350): `\label{orthogonal}` (`hasSum_alternating_choose_mul_choose`,
`tsum_alternating_choose_mul_choose`, `not_literal_orthogonal_*`), `\label{kung foo}`
(`diffOpCoeff_{left,right}_eq_{sum,tsum}`, `not_literal_coeff_inversion_*`), power expansion and
`\label{fubar}` (`coordDiffOp_add_mul_shiftDiffOp_pow`, `sum_alternating_pow_choose_mul_choose`,
`tsum_alternating_pow_choose_mul_choose`, `not_literal_fubar_*`), Theorem 2.5
(`\label{tthm:Fourier}`, `leftFourierSubalgebra_eq_adjoin`, `rightFourierSubalgebra_eq_adjoin`,
`mem_leftFourierSubalgebra_iff_exists_poly`, `eq_pascalFourierAlgEquiv_of_generators`,
`fourierAlgebra_pascalKernel_main`, `fourierAlgebra_pascalKernel_real`,
`adjShiftDiffOp_not_mem_leftFourierSubalgebra*`), and Section 1 intertwining classification
(`semiInfMul_lowerPascalInf_classification`, `binomial_linear_relation_mem_adjoin`).
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix Polynomial

/-! ### 1. Integer-indexed binomial coefficients and alternating orthogonality -/

@[expose] public section

section IntBinomExplicitR
variable (R : Type*) [Semiring R]
/-- Signed integer-indexed binomial coefficient valued in `R`, agreeing with `Nat.choose` on
nonnegative integers and vanishing whenever either argument is negative. -/
def intBinom (x y : ℤ) : R :=
  if 0 ≤ x ∧ 0 ≤ y then (Nat.choose x.toNat y.toNat : R) else 0
theorem intBinom_def (x y : ℤ) :
    intBinom R x y = if 0 ≤ x ∧ 0 ≤ y then (Nat.choose x.toNat y.toNat : R) else 0 := rfl
end IntBinomExplicitR

section IntBinomLemmas
variable {R : Type*} [Semiring R]
@[simp, grind =] theorem intBinom_natCast (x y : ℕ) :
    intBinom R (x : ℤ) (y : ℤ) = (Nat.choose x y : R) := by simp [intBinom_def]
@[simp, grind =] theorem intBinom_of_neg_left {x : ℤ} (hx : x < 0) (y : ℤ) :
    intBinom R x y = 0 := by simp [intBinom_def, not_le.mpr hx]
@[simp, grind =] theorem intBinom_of_neg_right (x : ℤ) {y : ℤ} (hy : y < 0) :
    intBinom R x y = 0 := by simp [intBinom_def, not_le.mpr hy]
theorem intBinom_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intBinom R x y = (Nat.choose x.toNat y.toNat : R) := by simp [intBinom_def, hx, hy]
theorem intBinom_eq_zero_of_lt {x y : ℤ} (hxy : x < y) (hy : 0 ≤ y) : intBinom R x y = 0 := by
  by_cases hx : 0 ≤ x
  · rw [intBinom_of_nonneg hx hy, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · exact intBinom_of_neg_left (not_le.mp hx) y
end IntBinomLemmas

section ExtendZeroPascal
variable {R : Type*} [CommRing R]
theorem extendZeroSeq_pascalKernel_left (z : ℤ) (y : ℕ) :
    extendZeroSeq (fun x' ↦ pascalKernel R x' y) z = intBinom R z (y : ℤ) := by
  by_cases hz : 0 ≤ z
  · rw [extendZeroSeq_of_nonneg hz, pascalKernel_apply,
      intBinom_of_nonneg hz (Int.natCast_nonneg y), Int.toNat_natCast]
  · rw [extendZeroSeq_of_neg (not_le.mp hz), intBinom_of_neg_left (not_le.mp hz)]
theorem extendZeroSeq_pascalKernel_right (x : ℕ) (z : ℤ) :
    extendZeroSeq (fun y' ↦ pascalKernel R x y') z = intBinom R (x : ℤ) z := by
  by_cases hz : 0 ≤ z
  · rw [extendZeroSeq_of_nonneg hz, pascalKernel_apply,
      intBinom_of_nonneg (Int.natCast_nonneg x) hz, Int.toNat_natCast]
  · rw [extendZeroSeq_of_neg (not_le.mp hz), intBinom_of_neg_right _ (not_le.mp hz)]
end ExtendZeroPascal

end

public section

section OrthogonalityReal
/-- `HasSum` form of alternating binomial orthogonality over `ℝ`. -/
theorem hasSum_alternating_choose_mul_choose (x x' : ℕ) :
    HasSum (fun y : ℕ ↦ (-1 : ℝ) ^ y * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ))
      (if x = x' then (-1 : ℝ) ^ x else 0) := by
  rw [← Nat.sum_alternating_choose_mul_choose (R := ℝ) x x']
  exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy)))]
/-- Repaired infinite-sum alternating binomial orthogonality over `ℝ`. -/
theorem tsum_alternating_choose_mul_choose (x x' : ℕ) :
    (∑' y : ℕ, (-1 : ℝ) ^ y * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ)) =
      if x = x' then (-1 : ℝ) ^ x else 0 :=
  (hasSum_alternating_choose_mul_choose x x').tsum_eq
/-- `HasSum` form of shifted-sign alternating binomial orthogonality over `ℝ`. -/
theorem hasSum_alternating_add_choose_mul_choose (x x' : ℕ) :
    HasSum (fun y : ℕ ↦ (-1 : ℝ) ^ (y + x') * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ))
      (if x = x' then 1 else 0) := by
  rw [← Nat.sum_alternating_add_choose_mul_choose (R := ℝ) x x']
  exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy)))]
/-- Infinite-sum shifted-sign alternating binomial orthogonality over `ℝ`. -/
theorem tsum_alternating_add_choose_mul_choose (x x' : ℕ) :
    (∑' y : ℕ, (-1 : ℝ) ^ (y + x') * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ)) =
      if x = x' then 1 else 0 :=
  (hasSum_alternating_add_choose_mul_choose x x').tsum_eq
/-- Disproof of the finite-sum literal orthogonality formula without `(-1)^x` (`x = x' = 1`). -/
theorem not_literal_orthogonal_finset :
    ¬ ∀ x x' : ℕ, (∑ y ∈ Finset.range (x + 1),
      (-1 : ℝ) ^ y * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ)) =
      if x = x' then 1 else 0 := fun h ↦ by
  have h1 := h 1 1; rw [Nat.sum_alternating_choose_mul_choose] at h1; norm_num at h1
/-- Disproof of the infinite-sum literal orthogonality formula without `(-1)^x` (`x = x' = 1`). -/
theorem not_literal_orthogonal_tsum :
    ¬ ∀ x x' : ℕ, (∑' y : ℕ, (-1 : ℝ) ^ y * (Nat.choose x y : ℝ) * (Nat.choose y x' : ℝ)) =
      if x = x' then 1 else 0 := fun h ↦ by
  have h1 := h 1 1; rw [tsum_alternating_choose_mul_choose] at h1; norm_num at h1
end OrthogonalityReal

/-! ### 2. Coefficient-inversion formulas for intertwined difference operators -/

section CoefficientInversion
variable {R : Type*} [CommRing R]

/-- Expansion of `actLeftKernel L (pascalKernel R) x y` via `diffOpCoeff L` and `intBinom`. -/
theorem actLeftKernel_pascalKernel_eq_sum {L : differenceSubalgebra R} {m : ℕ}
    (hm : ∀ j : ℤ, m < j.natAbs → diffOpCoeff L j = 0) (x y : ℕ) :
    actLeftKernel L (pascalKernel R) x y =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, diffOpCoeff L j x * intBinom R ((x : ℤ) + j) (y : ℤ) := by
  rw [actLeftKernel_apply, diffOp_apply_eq_sum_diffOpCoeff hm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendZeroSeq_pascalKernel_left]
/-- Expansion of `actRightKernel M (pascalKernel R) x y` via `diffOpCoeff M` and `intBinom`. -/
theorem actRightKernel_pascalKernel_eq_sum {M : differenceSubalgebra R} {n : ℕ}
    (hn : ∀ k : ℤ, n < k.natAbs → diffOpCoeff M k = 0) (x y : ℕ) :
    actRightKernel M (pascalKernel R) x y =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, diffOpCoeff M k y * intBinom R (x : ℤ) ((y : ℤ) + k) := by
  rw [actRightKernel_apply, diffOp_apply_eq_sum_diffOpCoeff hn]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendZeroSeq_pascalKernel_right]

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma sum_alternating_intBinom_mul_intBinom (N : ℕ) (a b : ℤ) (haN : a ≤ (N : ℤ)) :
    (∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * intBinom R a (y : ℤ) * intBinom R (y : ℤ) b) =
      if 0 ≤ a ∧ a = b then (-1 : R) ^ a.toNat else 0 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [← Finset.sum_subset (Finset.range_mono (show a.toNat + 1 ≤ N + 1 by omega))]
      · have hrew : (∑ y ∈ Finset.range (a.toNat + 1),
            (-1 : R) ^ y * intBinom R a (y : ℤ) * intBinom R (y : ℤ) b) =
            ∑ y ∈ Finset.range (a.toNat + 1),
              (-1 : R) ^ y * (Nat.choose a.toNat y : R) * (Nat.choose y b.toNat : R) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [intBinom_of_nonneg ha (Int.natCast_nonneg y),
              intBinom_of_nonneg (Int.natCast_nonneg y) hb, Int.toNat_natCast]
        rw [hrew, Nat.sum_alternating_choose_mul_choose]
        by_cases hab : a = b
        · subst hab; simp [ha]
        · simp [hab, show a.toNat ≠ b.toNat by omega]
      · intro y _ hy
        have hlt : a.toNat < y := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy))
        rw [intBinom_eq_zero_of_lt (by omega) (Int.natCast_nonneg y), mul_zero, zero_mul]
    · simp only [show ¬ (0 ≤ a ∧ a = b) by omega, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [intBinom_of_neg_right _ (not_le.mp hb), mul_zero]
  · simp only [ha, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [intBinom_of_neg_left (not_le.mp ha), mul_zero, zero_mul]

private lemma sum_Icc_coeff_ite {L : differenceSubalgebra R} {m : ℕ}
    (hm : ∀ j : ℤ, m < j.natAbs → diffOpCoeff L j = 0) (ℓ : ℤ) (x : ℕ) (c : R) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) m, diffOpCoeff L j x * if j = ℓ then c else 0) =
      c * diffOpCoeff L ℓ x := by
  by_cases hmem : ℓ ∈ Finset.Icc (-(m : ℤ)) m
  · rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hmem h)]; simp [mul_comm]
  · have hzero : diffOpCoeff L ℓ x = 0 := by
      have hgt : m < ℓ.natAbs := by simp only [Finset.mem_Icc] at hmem; omega
      simpa only [Pi.zero_apply] using congr_fun (hm ℓ hgt) x
    rw [hzero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ ℓ from fun h ↦ hmem (h ▸ hj)]

/-- Repaired finite-sum left coefficient-inversion formula over any commutative ring `R`. -/
theorem diffOpCoeff_left_eq_sum {L M : differenceSubalgebra R} {n : ℕ}
    (hLM : actLeftKernel L (pascalKernel R) = actRightKernel M (pascalKernel R))
    (hn : ∀ k : ℤ, n < k.natAbs → diffOpCoeff M k = 0) (ℓ : ℤ) (x : ℕ) :
    diffOpCoeff L ℓ x =
      (-1 : R) ^ ((x : ℤ) + ℓ).toNat *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ y ∈ Finset.range (x + n + 1),
          (-1 : R) ^ y * diffOpCoeff M k y * intBinom R (y : ℤ) ((x : ℤ) + ℓ) *
            intBinom R (x : ℤ) ((y : ℤ) + k) := by
  by_cases hxℓ : 0 ≤ (x : ℤ) + ℓ
  · obtain ⟨m, hm⟩ := exists_bandwidth_diffOpCoeff L
    set N := max (x + m) (x + n)
    have hLsum : (∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y *
        actLeftKernel L (pascalKernel R) x y * intBinom R (y : ℤ) ((x : ℤ) + ℓ)) =
        (-1 : R) ^ ((x : ℤ) + ℓ).toNat * diffOpCoeff L ℓ x := by
      simp_rw [actLeftKernel_pascalKernel_eq_sum hm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← sum_Icc_coeff_ite hm ℓ x]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Finset.mem_Icc.mp hj
      have hfac : (∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (diffOpCoeff L j x *
          intBinom R ((x : ℤ) + j) (y : ℤ)) * intBinom R (y : ℤ) ((x : ℤ) + ℓ)) =
          diffOpCoeff L j x * ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y *
            intBinom R ((x : ℤ) + j) (y : ℤ) * intBinom R (y : ℤ) ((x : ℤ) + ℓ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, sum_alternating_intBinom_mul_intBinom N ((x : ℤ) + j) ((x : ℤ) + ℓ) (by omega)]
      by_cases hjℓ : j = ℓ
      · subst hjℓ; simp [hxℓ]
      · simp [hjℓ, show (x : ℤ) + j ≠ (x : ℤ) + ℓ by omega]
    have hRsum : (∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y *
        actRightKernel M (pascalKernel R) x y * intBinom R (y : ℤ) ((x : ℤ) + ℓ)) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ y ∈ Finset.range (x + n + 1), (-1 : R) ^ y *
          diffOpCoeff M k y * intBinom R (y : ℤ) ((x : ℤ) + ℓ) *
            intBinom R (x : ℤ) ((y : ℤ) + k) := by
      simp_rw [actRightKernel_pascalKernel_eq_sum hn, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn := Finset.mem_Icc.mp hk
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right (x + m) (x + n))))]
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro y _ hy
        have hgt : x + n < y := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy))
        simp only [show intBinom R (x : ℤ) ((y : ℤ) + k) = 0 from
          intBinom_eq_zero_of_lt (by omega) (by omega), mul_zero, zero_mul]
    rw [← hRsum, ← hLM, hLsum, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  · rw [show diffOpCoeff L ℓ x = 0 by rw [diffOpCoeff_def]; simp [hxℓ],
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [intBinom_of_neg_right _ (not_le.mp hxℓ), mul_zero, zero_mul], mul_zero]

/-- Repaired finite-sum right coefficient-inversion formula over any commutative ring `R`. -/
theorem diffOpCoeff_right_eq_sum {L M : differenceSubalgebra R} {m : ℕ}
    (hLM : actLeftKernel L (pascalKernel R) = actRightKernel M (pascalKernel R))
    (hm : ∀ j : ℤ, m < j.natAbs → diffOpCoeff L j = 0) (ℓ : ℤ) (y : ℕ) :
    diffOpCoeff M ℓ y =
      (-1 : R) ^ ((y : ℤ) + ℓ).toNat *
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ∑ x ∈ Finset.range (((y : ℤ) + ℓ).toNat + 1),
          (-1 : R) ^ x * diffOpCoeff L j x * intBinom R ((y : ℤ) + ℓ) (x : ℤ) *
            intBinom R ((x : ℤ) + j) (y : ℤ) := by
  by_cases hyℓ : 0 ≤ (y : ℤ) + ℓ
  · obtain ⟨n, hn⟩ := exists_bandwidth_diffOpCoeff M
    set u := ((y : ℤ) + ℓ).toNat
    have hRsum : (∑ x ∈ Finset.range (u + 1), (-1 : R) ^ x * intBinom R ((y : ℤ) + ℓ) (x : ℤ) *
        actRightKernel M (pascalKernel R) x y) = (-1 : R) ^ u * diffOpCoeff M ℓ y := by
      simp_rw [actRightKernel_pascalKernel_eq_sum hn, Finset.mul_sum]
      rw [Finset.sum_comm, ← sum_Icc_coeff_ite hn ℓ y]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfac : (∑ x ∈ Finset.range (u + 1), (-1 : R) ^ x * intBinom R ((y : ℤ) + ℓ) (x : ℤ) *
          (diffOpCoeff M k y * intBinom R (x : ℤ) ((y : ℤ) + k))) =
          diffOpCoeff M k y * ∑ x ∈ Finset.range (u + 1), (-1 : R) ^ x *
            intBinom R ((y : ℤ) + ℓ) (x : ℤ) * intBinom R (x : ℤ) ((y : ℤ) + k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, sum_alternating_intBinom_mul_intBinom u ((y : ℤ) + ℓ) ((y : ℤ) + k) (by omega)]
      by_cases hkℓ : k = ℓ
      · subst hkℓ; simp [hyℓ, u]
      · simp [hkℓ, show (y : ℤ) + ℓ ≠ (y : ℤ) + k by omega]
    have hLsum : (∑ x ∈ Finset.range (u + 1), (-1 : R) ^ x * intBinom R ((y : ℤ) + ℓ) (x : ℤ) *
        actLeftKernel L (pascalKernel R) x y) =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ∑ x ∈ Finset.range (u + 1), (-1 : R) ^ x *
          diffOpCoeff L j x * intBinom R ((y : ℤ) + ℓ) (x : ℤ) *
            intBinom R ((x : ℤ) + j) (y : ℤ) := by
      simp_rw [actLeftKernel_pascalKernel_eq_sum hm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hLsum, hLM, hRsum, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  · rw [show diffOpCoeff M ℓ y = 0 by rw [diffOpCoeff_def]; simp [hyℓ],
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [intBinom_of_neg_left (not_le.mp hyℓ), mul_zero, zero_mul], mul_zero]

end CoefficientInversion

section CoefficientInversionReal

/-- Repaired infinite-sum left coefficient-inversion formula over `ℝ`. -/
theorem diffOpCoeff_left_eq_tsum {L M : differenceSubalgebra ℝ} {n : ℕ}
    (hLM : actLeftKernel L (pascalKernel ℝ) = actRightKernel M (pascalKernel ℝ))
    (hn : ∀ k : ℤ, n < k.natAbs → diffOpCoeff M k = 0) (ℓ : ℤ) (x : ℕ) :
    diffOpCoeff L ℓ x =
      (-1 : ℝ) ^ ((x : ℤ) + ℓ).toNat *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑' y : ℕ,
          (-1 : ℝ) ^ y * diffOpCoeff M k y * intBinom ℝ (y : ℤ) ((x : ℤ) + ℓ) *
            intBinom ℝ (x : ℤ) ((y : ℤ) + k) := by
  rw [diffOpCoeff_left_eq_sum hLM hn ℓ x]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ (tsum_eq_sum fun y hy ↦ ?_).symm
  have hkn := Finset.mem_Icc.mp hk
  have hgt : x + n < y := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy))
  rw [show intBinom ℝ (x : ℤ) ((y : ℤ) + k) = 0 from intBinom_eq_zero_of_lt (by omega) (by omega),
    mul_zero]

/-- Repaired infinite-sum right coefficient-inversion formula over `ℝ`. -/
theorem diffOpCoeff_right_eq_tsum {L M : differenceSubalgebra ℝ} {m : ℕ}
    (hLM : actLeftKernel L (pascalKernel ℝ) = actRightKernel M (pascalKernel ℝ))
    (hm : ∀ j : ℤ, m < j.natAbs → diffOpCoeff L j = 0) (ℓ : ℤ) (y : ℕ) :
    diffOpCoeff M ℓ y =
      (-1 : ℝ) ^ ((y : ℤ) + ℓ).toNat *
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ∑' x : ℕ,
          (-1 : ℝ) ^ x * diffOpCoeff L j x * intBinom ℝ ((y : ℤ) + ℓ) (x : ℤ) *
            intBinom ℝ ((x : ℤ) + j) (y : ℤ) := by
  rw [diffOpCoeff_right_eq_sum hLM hm ℓ y]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ (tsum_eq_sum fun x hx ↦ ?_).symm
  have hgt : ((y : ℤ) + ℓ).toNat < x := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hx))
  have h0 : intBinom ℝ ((y : ℤ) + ℓ) (x : ℤ) = 0 := by
    by_cases hyℓ : 0 ≤ (y : ℤ) + ℓ
    · exact intBinom_eq_zero_of_lt (by omega) (Int.natCast_nonneg x)
    · exact intBinom_of_neg_left (not_le.mp hyℓ) _
  rw [h0, mul_zero, zero_mul]

private lemma diffOpCoeff_one_zero_of_pos (k : ℤ) (hk : 0 < k.natAbs) :
    diffOpCoeff (1 : differenceSubalgebra ℝ) k = 0 := funext fun x ↦ by
  rw [diffOpCoeff_def, Pi.zero_apply]
  split_ifs with hnn
  · rw [diffOpMatrix_one, Matrix.one_apply_ne (by omega)]
  · rfl

/-- Disproof of the literal left coefficient-inversion formula without `(-1)^(x + ℓ)`. -/
theorem not_literal_coeff_inversion_left :
    ¬ ∀ (L M : differenceSubalgebra ℝ) (n : ℕ),
      actLeftKernel L (pascalKernel ℝ) = actRightKernel M (pascalKernel ℝ) →
      (∀ k : ℤ, n < k.natAbs → diffOpCoeff M k = 0) → ∀ (ℓ : ℤ) (x : ℕ),
        diffOpCoeff L ℓ x = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑' y : ℕ,
          (-1 : ℝ) ^ y * diffOpCoeff M k y * intBinom ℝ (y : ℤ) ((x : ℤ) + ℓ) *
            intBinom ℝ (x : ℤ) ((y : ℤ) + k) := fun h ↦ by
  have hgood := diffOpCoeff_left_eq_tsum (L := (1 : differenceSubalgebra ℝ)) (M := 1) (n := 0)
    rfl diffOpCoeff_one_zero_of_pos 0 1
  rw [← h 1 1 0 rfl diffOpCoeff_one_zero_of_pos 0 1,
    show diffOpCoeff (1 : differenceSubalgebra ℝ) 0 1 = 1 by simp [diffOpCoeff_def]] at hgood
  norm_num at hgood

/-- Disproof of the literal right coefficient-inversion formula without `(-1)^(y + ℓ)`. -/
theorem not_literal_coeff_inversion_right :
    ¬ ∀ (L M : differenceSubalgebra ℝ) (m : ℕ),
      actLeftKernel L (pascalKernel ℝ) = actRightKernel M (pascalKernel ℝ) →
      (∀ j : ℤ, m < j.natAbs → diffOpCoeff L j = 0) → ∀ (ℓ : ℤ) (y : ℕ),
        diffOpCoeff M ℓ y = ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ∑' x : ℕ,
          (-1 : ℝ) ^ x * diffOpCoeff L j x * intBinom ℝ ((y : ℤ) + ℓ) (x : ℤ) *
            intBinom ℝ ((x : ℤ) + j) (y : ℤ) := fun h ↦ by
  have hgood := diffOpCoeff_right_eq_tsum (L := (1 : differenceSubalgebra ℝ)) (M := 1) (m := 0)
    rfl diffOpCoeff_one_zero_of_pos 0 1
  rw [← h 1 1 0 rfl diffOpCoeff_one_zero_of_pos 0 1,
    show diffOpCoeff (1 : differenceSubalgebra ℝ) 0 1 = 1 by simp [diffOpCoeff_def]] at hgood
  norm_num at hgood

end CoefficientInversionReal

end

/-! ### 3. Power expansion of `y + (y + 1) δ_y` and combinatorial alternating sum identity -/

@[expose] public section

section FubarDefs
/-- The finite set of weakly increasing index tuples `i : Fin ℓ → ℕ` with `i j ≤ n - ℓ`,
defined to be empty whenever `n < ℓ`. -/
def fubarIndexFinset (n ℓ : ℕ) : Finset (Fin ℓ → ℕ) :=
  if ℓ ≤ n then (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (n - ℓ + 1)).filter Monotone else ∅
theorem fubarIndexFinset_def (n ℓ : ℕ) :
    fubarIndexFinset n ℓ = if ℓ ≤ n then
      (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (n - ℓ + 1)).filter Monotone else ∅ := rfl
theorem mem_fubarIndexFinset_iff {n ℓ : ℕ} {i : Fin ℓ → ℕ} :
    i ∈ fubarIndexFinset n ℓ ↔ ℓ ≤ n ∧ Monotone i ∧ ∀ j : Fin ℓ, i j ≤ n - ℓ := by
  rw [fubarIndexFinset_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, h,
      true_and, and_comm]
  · simp [h]
theorem fubarIndexFinset_eq_empty_of_lt {n ℓ : ℕ} (h : n < ℓ) : fubarIndexFinset n ℓ = ∅ := by
  simp [fubarIndexFinset_def, not_le.mpr h]
/-- Extended boundary index sequence `(i_0, i_1, ..., i_ℓ, i_{ℓ+1})` in `ℤ` for `i : Fin ℓ → ℕ`,
with `i_0 = 1`, `i_{j+1} = i j` for `j : Fin ℓ`, and `i_{ℓ+1} = n - ℓ`. -/
def fubarBoundIdx (n ℓ : ℕ) (i : Fin ℓ → ℕ) (k : Fin (ℓ + 2)) : ℤ :=
  if k.val = 0 then 1
  else if hlt : k.val - 1 < ℓ then (i ⟨k.val - 1, hlt⟩ : ℤ)
  else (n : ℤ) - (ℓ : ℤ)
theorem fubarBoundIdx_def (n ℓ : ℕ) (i : Fin ℓ → ℕ) (k : Fin (ℓ + 2)) :
    fubarBoundIdx n ℓ i k = if k.val = 0 then 1
      else if hlt : k.val - 1 < ℓ then (i ⟨k.val - 1, hlt⟩ : ℤ) else (n : ℤ) - (ℓ : ℤ) := rfl
/-- Product summand `∏ j : Fin (ℓ + 1), (y + j) ^ (i_{j+1} - i_j + 1)` with `i_0 = 1` and
`i_{ℓ+1} = n - ℓ`. -/
def fubarTerm (R : Type*) [CommRing R] (n ℓ y : ℕ) (i : Fin ℓ → ℕ) : R :=
  ∏ j : Fin (ℓ + 1), ((y : R) + (j.val : R)) ^
    (fubarBoundIdx n ℓ i j.succ - fubarBoundIdx n ℓ i j.castSucc + 1).toNat
theorem fubarTerm_def (R : Type*) [CommRing R] (n ℓ y : ℕ) (i : Fin ℓ → ℕ) :
    fubarTerm R n ℓ y i = ∏ j : Fin (ℓ + 1), ((y : R) + (j.val : R)) ^
      (fubarBoundIdx n ℓ i j.succ - fubarBoundIdx n ℓ i j.castSucc + 1).toNat := rfl
end FubarDefs

end

public section

section FubarExpansion
variable {R : Type*} [CommRing R]
/-- Powers of the coordinate multiplication operator `coordDiffOp R`. -/
theorem coordDiffOp_pow (n : ℕ) :
    coordDiffOp R ^ n = mulDiffOp fun x : ℕ ↦ (x : R) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact (mulDiffOp_one (R := R)).symm
  | succ n ih =>
    rw [pow_succ, ih, coordDiffOp_def, ← mulDiffOp_mul]
    congr 1; funext x; rw [Pi.mul_apply, pow_succ]
/-- Commutation law `δ^ℓ a(x) = a(x + ℓ) δ^ℓ` in `differenceSubalgebra R`. -/
theorem shiftDiffOp_pow_mul_mulDiffOp (ℓ : ℕ) (a : ℕ → R) :
    shiftDiffOp R ^ ℓ * mulDiffOp a = mulDiffOp (fun x ↦ a (x + ℓ)) * shiftDiffOp R ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, shiftDiffOp_mul_mulDiffOp, mul_assoc, ← pow_succ']
    congr 2; funext x; rw [show x + 1 + ℓ = x + (ℓ + 1) by omega]
/-- Coordinate commutation law `δ^ℓ x = (x + ℓ) δ^ℓ` in `differenceSubalgebra R`. -/
theorem shiftDiffOp_pow_mul_coordDiffOp (ℓ : ℕ) :
    shiftDiffOp R ^ ℓ * coordDiffOp R =
      mulDiffOp (fun y ↦ (y : R) + (ℓ : R)) * shiftDiffOp R ^ ℓ := by
  rw [coordDiffOp_def, shiftDiffOp_pow_mul_mulDiffOp]; simp only [Nat.cast_add]

private lemma fubarSum_zero_right (n y : ℕ) :
    (∑ i ∈ fubarIndexFinset n 0, fubarTerm R n 0 y i) = (y : R) ^ n := by
  have hset : fubarIndexFinset n 0 = {Fin.elim0} := by
    ext i; rw [mem_fubarIndexFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun j ↦ Fin.elim0 j,
      fun h ↦ h ▸ ⟨Nat.zero_le n, fun a ↦ Fin.elim0 a, fun j ↦ Fin.elim0 j⟩⟩
  rw [hset, Finset.sum_singleton, fubarTerm_def, Fin.prod_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, fubarBoundIdx_def, Fin.val_succ,
    Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.sub_self, not_lt_zero, ↓reduceDIte, sub_zero]
  rw [show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, Int.toNat_natCast]

private lemma fubarTerm_succ_n_of_le {n ℓ : ℕ} (hℓn : ℓ ≤ n) (y : ℕ) {i : Fin ℓ → ℕ}
    (hi : ∀ j : Fin ℓ, i j ≤ n - ℓ) :
    fubarTerm R (n + 1) ℓ y i = fubarTerm R n ℓ y i * ((y : R) + (ℓ : R)) := by
  rw [fubarTerm_def, fubarTerm_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show fubarBoundIdx (n + 1) ℓ i j.castSucc.succ = fubarBoundIdx n ℓ i j.castSucc.succ by
      simp only [fubarBoundIdx_def, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, j.isLt, ↓reduceDIte]]
    rw [show fubarBoundIdx (n + 1) ℓ i j.castSucc.castSucc =
        fubarBoundIdx n ℓ i j.castSucc.castSucc by
      simp only [fubarBoundIdx_def, Fin.val_castSucc]
      split_ifs with h0 hlt <;> [rfl; rfl; exact absurd (by omega : j.val - 1 < ℓ) hlt]]
  · simp only [Fin.val_last, ← pow_succ]; congr 1
    rw [show fubarBoundIdx n ℓ i (Fin.last ℓ).succ = (n : ℤ) - (ℓ : ℤ) by simp [fubarBoundIdx_def],
      show fubarBoundIdx (n + 1) ℓ i (Fin.last ℓ).succ = ((n + 1 : ℕ) : ℤ) - (ℓ : ℤ) by
        simp [fubarBoundIdx_def]]
    cases ℓ with
    | zero =>
      rw [show fubarBoundIdx (n + 1) 0 i (Fin.last 0).castSucc = 1 by simp [fubarBoundIdx_def],
        show fubarBoundIdx n 0 i (Fin.last 0).castSucc = 1 by simp [fubarBoundIdx_def]]; omega
    | succ k =>
      have hlast := hi (Fin.last k)
      rw [show fubarBoundIdx (n + 1) (k + 1) i (Fin.last (k + 1)).castSucc = (i (Fin.last k) : ℤ) by
          simp [fubarBoundIdx_def, Fin.last],
        show fubarBoundIdx n (k + 1) i (Fin.last (k + 1)).castSucc = (i (Fin.last k) : ℤ) by
          simp [fubarBoundIdx_def, Fin.last]]; omega

private lemma fubarBoundIdx_succ_succ_snoc_castSucc {n k : ℕ} (hkn : k ≤ n) (i : Fin k → ℕ)
    (m : Fin (k + 2)) :
    fubarBoundIdx (n + 1) (k + 1) (Fin.snoc i (n - k)) m.castSucc = fubarBoundIdx n k i m := by
  rw [fubarBoundIdx_def, fubarBoundIdx_def]; simp only [Fin.val_castSucc]
  by_cases hm0 : m.val = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    by_cases hlt : m.val - 1 < k
    · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte]
      exact congr_arg Int.ofNat (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (n - k) i ⟨m.val - 1, hlt⟩)
    · have hlt' : m.val - 1 < k + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      rw [show (⟨m.val - 1, hlt'⟩ : Fin (k + 1)) = Fin.last k from
        Fin.ext (by simp only [Fin.val_last]; omega), Fin.snoc_last]; omega

private lemma fubarTerm_succ_succ_snoc {n k : ℕ} (hkn : k ≤ n) (y : ℕ) (i : Fin k → ℕ) :
    fubarTerm R (n + 1) (k + 1) y (Fin.snoc i (n - k)) =
      fubarTerm R n k y i * ((y : R) + ((k + 1 : ℕ) : R)) := by
  rw [fubarTerm_def, fubarTerm_def, Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show j.castSucc.succ = j.succ.castSucc from rfl,
      fubarBoundIdx_succ_succ_snoc_castSucc hkn, fubarBoundIdx_succ_succ_snoc_castSucc hkn,
      Fin.val_castSucc]
  · simp only [Fin.val_last]
    have hc : fubarBoundIdx (n + 1) (k + 1) (Fin.snoc i (n - k)) (Fin.last (k + 1)).castSucc =
        (n : ℤ) - (k : ℤ) :=
      (fubarBoundIdx_succ_succ_snoc_castSucc hkn i (Fin.last (k + 1))).trans
        (by simp [fubarBoundIdx_def])
    have hs : fubarBoundIdx (n + 1) (k + 1) (Fin.snoc i (n - k)) (Fin.last (k + 1)).succ =
        (n : ℤ) - (k : ℤ) := by
      simp only [fubarBoundIdx_def, Fin.val_succ, Fin.val_last, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte]
      omega
    rw [hc, hs]; simp

private lemma fubarSum_succ_succ (n k y : ℕ) :
    (∑ i ∈ fubarIndexFinset (n + 1) (k + 1), fubarTerm R (n + 1) (k + 1) y i) =
      (∑ i ∈ fubarIndexFinset n (k + 1), fubarTerm R n (k + 1) y i) *
          ((y : R) + ((k + 1 : ℕ) : R)) +
        (∑ i ∈ fubarIndexFinset n k, fubarTerm R n k y i) * ((y : R) + ((k + 1 : ℕ) : R)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (fubarIndexFinset (n + 1) (k + 1))
    (fun i ↦ i (Fin.last k) = n - k), add_comm]; congr 1
  · have hfilt : (fubarIndexFinset (n + 1) (k + 1)).filter (fun i ↦ ¬ i (Fin.last k) = n - k) =
        fubarIndexFinset n (k + 1) := by
      ext i; simp only [Finset.mem_filter, mem_fubarIndexFinset_iff]
      exact ⟨fun ⟨⟨hle, hmono, hbd⟩, hne⟩ ↦
          ⟨by have := hbd (Fin.last k); omega, hmono,
            fun j ↦ by have := hbd (Fin.last k); have := hmono (Fin.le_last j); omega⟩,
        fun ⟨hkn, hmono, hbd⟩ ↦
          ⟨⟨Nat.le_succ_of_le hkn, hmono, fun j ↦ by have := hbd j; omega⟩,
            by have := hbd (Fin.last k); omega⟩⟩
    rw [hfilt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦
      let ⟨hkn, _, hbd⟩ := mem_fubarIndexFinset_iff.mp hi; fubarTerm_succ_n_of_le hkn y hbd
  · rw [Finset.sum_mul]; symm
    refine Finset.sum_bij (fun i _ ↦ Fin.snoc i (n - k)) ?_
      (fun _ _ _ _ h ↦ funext fun j ↦ by
        simpa only [Fin.snoc_castSucc] using congr_fun h j.castSucc)
      ?_ (fun i hi ↦ (fubarTerm_succ_succ_snoc (mem_fubarIndexFinset_iff.mp hi).1 y i).symm)
    · intro i hi
      obtain ⟨hkn, hmono, hbd⟩ := mem_fubarIndexFinset_iff.mp hi
      rw [Finset.mem_filter, mem_fubarIndexFinset_iff]
      refine ⟨⟨Nat.succ_le_succ hkn, fun a b hab ↦ ?_, fun j ↦ ?_⟩, Fin.snoc_last _ _⟩
      · induction a using Fin.lastCases with
        | last => rw [le_antisymm (Fin.le_last b) hab]
        | cast a' =>
          induction b using Fin.lastCases with
          | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hbd a'
          | cast b' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_le_castSucc_iff.mp hab)
      · induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; omega
        | cast j' => rw [Fin.snoc_castSucc]; have := hbd j'; omega
    · intro i hi
      rw [Finset.mem_filter, mem_fubarIndexFinset_iff] at hi
      obtain ⟨⟨hle, hmono, hbd⟩, hlast⟩ := hi
      refine ⟨fun j : Fin k ↦ i j.castSucc, mem_fubarIndexFinset_iff.mpr
        ⟨Nat.le_of_succ_le_succ hle, fun _ _ hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab),
          fun j ↦ by have := hbd j.castSucc; omega⟩, funext fun j ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, hlast]
      | cast _ => rw [Fin.snoc_castSucc]

/-- Explicit combinatorial expansion of `(y + (y + 1) δ_y)^n` in `differenceSubalgebra R`. -/
theorem coordDiffOp_add_mul_shiftDiffOp_pow (n : ℕ) :
    (coordDiffOp R + (coordDiffOp R + 1) * shiftDiffOp R) ^ n =
      ∑ ℓ ∈ Finset.range (n + 1),
        mulDiffOp (fun y ↦ ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i) *
          shiftDiffOp R ^ ℓ := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      show (fun y : ℕ ↦ ∑ i ∈ fubarIndexFinset 0 0, fubarTerm R 0 0 y i) = 1 from
        funext fun y ↦ by rw [fubarSum_zero_right, pow_zero]; rfl, mulDiffOp_one]
  | succ n ih =>
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ ℓ ∈ Finset.range (n + 1), mulDiffOp (fun y ↦ ∑ i ∈ fubarIndexFinset n ℓ,
        fubarTerm R n ℓ y i) * shiftDiffOp R ^ ℓ * coordDiffOp R) =
        ∑ ℓ ∈ Finset.range (n + 2), mulDiffOp (fun y ↦
          (∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i) * ((y : R) + (ℓ : R))) *
          shiftDiffOp R ^ ℓ := by
      rw [Finset.sum_range_succ _ (n + 1), fubarIndexFinset_eq_empty_of_lt (Nat.lt_succ_self n)]
      have htail : mulDiffOp (fun y : ℕ ↦ (∑ i ∈ (∅ : Finset (Fin (n + 1) → ℕ)),
          fubarTerm R n (n + 1) y i) * ((y : R) + ((n + 1 : ℕ) : R))) *
          shiftDiffOp R ^ (n + 1) = 0 := by
        simp only [Finset.sum_empty, zero_mul]
        change mulDiffOp (0 : ℕ → R) * shiftDiffOp R ^ (n + 1) = 0; rw [mulDiffOp_zero, zero_mul]
      rw [htail, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_assoc, shiftDiffOp_pow_mul_coordDiffOp, ← mul_assoc, ← mulDiffOp_mul]; rfl
    have h2 : (∑ ℓ ∈ Finset.range (n + 1), mulDiffOp (fun y ↦ ∑ i ∈ fubarIndexFinset n ℓ,
        fubarTerm R n ℓ y i) * shiftDiffOp R ^ ℓ * ((coordDiffOp R + 1) * shiftDiffOp R)) =
        ∑ ℓ ∈ Finset.range (n + 1), mulDiffOp (fun y ↦
          (∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i) * ((y : R) + ((ℓ + 1 : ℕ) : R))) *
          shiftDiffOp R ^ (ℓ + 1) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [coordDiffOp_add_one, mul_assoc _ (shiftDiffOp R ^ ℓ), ← mul_assoc (shiftDiffOp R ^ ℓ),
          shiftDiffOp_pow_mul_mulDiffOp, mul_assoc _ (shiftDiffOp R ^ ℓ), ← pow_succ, ← mul_assoc,
          ← mulDiffOp_mul]
        congr 2; funext y; simp only [Pi.mul_apply, Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h1, h2, Finset.sum_range_succ' _ (n + 1), add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, ← mulDiffOp_add]; congr 2; funext y; exact (fubarSum_succ_succ n k y).symm
    · congr 2; funext y
      rw [fubarSum_zero_right, fubarSum_zero_right, Nat.cast_zero, add_zero, pow_succ]

/-- Generalized Fourier image of `x^n` in `differenceSubalgebra R`. -/
theorem pascalFourierMap_coordDiffOp_pow (n : ℕ) :
    (pascalFourierMap (⟨coordDiffOp R, coordDiffOp_mem_leftFourierSubalgebra R⟩ ^ n)).1 =
      ∑ ℓ ∈ Finset.range (n + 1),
        mulDiffOp (fun y ↦ ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i) *
          shiftDiffOp R ^ ℓ := by
  rw [pascalFourierMap_pow, SubmonoidClass.coe_pow, pascalFourierMap_coordDiffOp,
    coordDiffOp_add_mul_shiftDiffOp_pow]

/-- Repaired finite-sum combinatorial alternating binomial identity over any commutative ring `R`.
-/
theorem sum_alternating_pow_choose_mul_choose (n ℓ y : ℕ) :
    (-1 : R) ^ (y + ℓ) *
        ∑ x ∈ Finset.range (y + ℓ + 1),
          (-1 : R) ^ x * (x : R) ^ n * (Nat.choose (y + ℓ) x : R) * (Nat.choose x y : R) =
      ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i := by
  let L : leftFourierSubalgebra (pascalKernel R) :=
    ⟨coordDiffOp R, coordDiffOp_mem_leftFourierSubalgebra R⟩ ^ n
  have hLval : L.1 = mulDiffOp fun x : ℕ ↦ (x : R) ^ n := by
    simpa only [L, SubmonoidClass.coe_pow] using coordDiffOp_pow (R := R) n
  have hLband : ∀ j : ℤ, 0 < j.natAbs → diffOpCoeff L.1 j = 0 := fun j hj ↦ funext fun x ↦ by
    rw [hLval, Pi.zero_apply]
    have h0 := diffOpCoeff_mulDiffOp_mul_shiftDiffOp_pow (fun x : ℕ ↦ (x : R) ^ n) 0 j x
    rw [pow_zero, mul_one] at h0; rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hinv := diffOpCoeff_right_eq_sum (L := L.1) (M := (pascalFourierMap L).1) (m := 0)
    (actRightKernel_pascalFourierMap L).symm hLband (ℓ : ℤ) y
  have hLHS : diffOpCoeff (pascalFourierMap L).1 (ℓ : ℤ) y =
      ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm R n ℓ y i := by
    rw [pascalFourierMap_coordDiffOp_pow, diffOpCoeff_sum]
    simp_rw [diffOpCoeff_mulDiffOp_mul_shiftDiffOp_pow]
    by_cases hℓn : ℓ ≤ n
    · rw [Finset.sum_eq_single ℓ (fun k _ hk ↦ by simp [show (ℓ : ℤ) ≠ (k : ℤ) by omega])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓn)) h)]; simp
    · rw [fubarIndexFinset_eq_empty_of_lt (not_le.mp hℓn), Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; simp [show (ℓ : ℤ) ≠ (k : ℤ) by omega]
  rw [hLHS, show ((y : ℤ) + (ℓ : ℤ)).toNat = y + ℓ by omega, Nat.cast_zero,
    show Finset.Icc (-(0 : ℤ)) (0 : ℤ) = {0} by decide, Finset.sum_singleton] at hinv
  rw [hinv]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h0 := diffOpCoeff_mulDiffOp_mul_shiftDiffOp_pow (fun x : ℕ ↦ (x : R) ^ n) 0 0 x
  rw [show diffOpCoeff L.1 0 x = (x : R) ^ n by
      rw [hLval]; simpa only [pow_zero, mul_one, Nat.cast_zero, ↓reduceIte] using h0,
    add_zero, show (y : ℤ) + (ℓ : ℤ) = ((y + ℓ : ℕ) : ℤ) by omega,
    intBinom_natCast, intBinom_natCast]

end FubarExpansion

section FubarReal

/-- Repaired infinite-sum combinatorial alternating binomial identity over `ℝ`. -/
theorem tsum_alternating_pow_choose_mul_choose (n ℓ y : ℕ) :
    (-1 : ℝ) ^ (y + ℓ) *
        (∑' x : ℕ,
          (-1 : ℝ) ^ x * (x : ℝ) ^ n * (Nat.choose (y + ℓ) x : ℝ) * (Nat.choose x y : ℝ)) =
      ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm ℝ n ℓ y i := by
  rw [← sum_alternating_pow_choose_mul_choose (R := ℝ) n ℓ y]; congr 1
  exact tsum_eq_sum fun x hx ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hx)))]

/-- Disproof of the finite-sum literal combinatorial identity without `(-1)^(y + ℓ)`. -/
theorem not_literal_fubar_finset :
    ¬ ∀ n ℓ y : ℕ, (∑ x ∈ Finset.range (y + ℓ + 1),
        (-1 : ℝ) ^ x * (x : ℝ) ^ n * (Nat.choose (y + ℓ) x : ℝ) * (Nat.choose x y : ℝ)) =
      ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm ℝ n ℓ y i := fun h ↦ by
  have hgood := sum_alternating_pow_choose_mul_choose (R := ℝ) 0 0 1
  rw [h 0 0 1, fubarSum_zero_right] at hgood; norm_num at hgood

/-- Disproof of the infinite-sum literal combinatorial identity without `(-1)^(y + ℓ)`. -/
theorem not_literal_fubar_tsum :
    ¬ ∀ n ℓ y : ℕ, (∑' x : ℕ,
        (-1 : ℝ) ^ x * (x : ℝ) ^ n * (Nat.choose (y + ℓ) x : ℝ) * (Nat.choose x y : ℝ)) =
      ∑ i ∈ fubarIndexFinset n ℓ, fubarTerm ℝ n ℓ y i := fun h ↦ by
  have hgood := tsum_alternating_pow_choose_mul_choose 0 0 1
  rw [h 0 0 1, fubarSum_zero_right] at hgood; norm_num at hgood

end FubarReal

/-! ### 4. Structure of the Pascal Fourier algebras and matrix classification -/

section PolynomialDiffOps
variable {R : Type*} [CommRing R]

/-- Polynomial evaluation at `coordDiffOp R` equals pointwise multiplication by `x ↦ P.eval x`. -/
theorem aeval_coordDiffOp (P : R[X]) :
    Polynomial.aeval (coordDiffOp R) P = mulDiffOp fun x : ℕ ↦ P.eval (x : R) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ihp ihq => rw [map_add, ihp, ihq, ← mulDiffOp_add]; congr 1; funext x; simp
  | monomial n c =>
    rw [Polynomial.aeval_monomial, coordDiffOp_pow, ← mulDiffOp_const c, ← mulDiffOp_mul]
    congr 1; funext x; simp [Pi.mul_apply]

/-- Falling-factorial formula for powers of `x δ_x^*` in `differenceSubalgebra R`. -/
theorem coordDiffOp_mul_adjShiftDiffOp_pow (r : ℕ) :
    (coordDiffOp R * adjShiftDiffOp R) ^ r =
      mulDiffOp (fun x : ℕ ↦ ∏ i ∈ Finset.range r, ((x : R) - (i : R))) *
        adjShiftDiffOp R ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]; simp only [Finset.range_zero, Finset.prod_empty]
    exact (mulDiffOp_one (R := R)).symm
  | succ r ih =>
    apply Subtype.ext; ext f x
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, ih]
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, mul_apply_eq_comp, coordDiffOp_apply,
      coe_mulDiffOp, coe_adjShiftDiffOp, mulSeqEnd_apply, adjShiftSeqEnd_pow_apply]
    cases x with
    | zero => simp
    | succ m =>
      simp only [adjShiftSeqEnd_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, mulSeqEnd_apply, adjShiftSeqEnd_pow_apply]
      by_cases hmr : m < r
      · simp [hmr, Nat.succ_lt_succ hmr]
      · have hmr' : ¬ m + 1 < r + 1 := fun h ↦ hmr (Nat.lt_of_succ_lt_succ h)
        simp only [hmr, hmr', ↓reduceIte, Nat.succ_sub_succ_eq_sub]
        rw [← mul_assoc]; congr 1; symm
        rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring

end PolynomialDiffOps

section FourierAlgebraTheorem

attribute [local instance] TauCeti.moduleNNRat

private lemma exists_poly_mul_falling_of_vanish {K : Type*} [CommRing K] [Algebra ℚ K] :
    ∀ (r : ℕ) (P : K[X]), (∀ i : ℕ, i < r → P.eval (i : K) = 0) →
      ∃ Q : K[X], P = Q * ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : K))
  | 0, P, _ => ⟨P, by simp⟩
  | r + 1, P, hP => by
    obtain ⟨Q, hQ⟩ := exists_poly_mul_falling_of_vanish r P fun i hi ↦ hP i (Nat.lt_succ_of_lt hi)
    have hPr : P.eval (r : K) = 0 := hP r (Nat.lt_succ_self r)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hPr
    have hunit : IsUnit (∏ i ∈ Finset.range r, ((r : K) - (i : K))) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i hi ↦ by
        have hir : i < r := Finset.mem_range.mp hi
        have hpos : ((r - i : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt hir))
        rw [← Nat.cast_sub (le_of_lt hir)]
        exact isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ K ((r - i : ℕ) : ℚ)⁻¹, by
          rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ hpos, map_one]⟩
    have hQr : Q.IsRoot (r : K) := by
      have hpe : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : K)).eval (r : K)) =
          ∏ i ∈ Finset.range r, ((r : K) - (i : K)) := Finset.prod_congr rfl fun _ _ ↦ by simp
      rw [hpe] at hPr; exact hunit.mul_left_eq_zero.mp hPr
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQr
    exact ⟨Q', by rw [hQ, hQ', Finset.prod_range_succ]; ring⟩

private lemma aeval_mem_leftAdjoin {K : Type*} [CommRing K] (P : K[X]) :
    Polynomial.aeval (coordDiffOp K) P ∈ Algebra.adjoin K
      ({coordDiffOp K, shiftDiffOp K, coordDiffOp K * adjShiftDiffOp K} :
        Set (differenceSubalgebra K)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ihp ihq => rw [map_add]; exact Subalgebra.add_mem _ ihp ihq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n)

private lemma mem_leftAdjoin_of_exists_poly {K : Type*} [CommRing K] [Algebra ℚ K]
    {L : differenceSubalgebra K}
    (hpoly : ∀ k : ℤ, ∃ P : K[X], ∀ x : ℕ, diffOpCoeff L k x = P.eval (x : K)) :
    L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K, coordDiffOp K * adjShiftDiffOp K} :
        Set (differenceSubalgebra K)) := by
  let S := Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K, coordDiffOp K * adjShiftDiffOp K} :
    Set (differenceSubalgebra K))
  obtain ⟨m, hL⟩ := exists_eq_sum_diffOpCoeff L; rw [hL]
  refine Subalgebra.add_mem S (Subalgebra.sum_mem S fun k _ ↦ ?_)
    (Subalgebra.sum_mem S fun k hk ↦ ?_)
  · obtain ⟨P, hP⟩ := hpoly k
    rw [show mulDiffOp (diffOpCoeff L k) = Polynomial.aeval (coordDiffOp K) P by
      rw [aeval_coordDiffOp]; congr 1; funext x; exact hP x]
    exact Subalgebra.mul_mem S (aeval_mem_leftAdjoin P)
      (Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) k.toNat)
  · have hk0 : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    obtain ⟨P, hP⟩ := hpoly (-k)
    obtain ⟨Q, hQ⟩ := exists_poly_mul_falling_of_vanish k.toNat P fun i hi ↦ by
      rw [← hP i, show -k = -(k.toNat : ℤ) by omega, diffOpCoeff_neg_of_lt L hi]
    rw [show mulDiffOp (diffOpCoeff L (-k)) * adjShiftDiffOp K ^ k.toNat =
        Polynomial.aeval (coordDiffOp K) Q * (coordDiffOp K * adjShiftDiffOp K) ^ k.toNat by
      rw [aeval_coordDiffOp, coordDiffOp_mul_adjShiftDiffOp_pow, ← mul_assoc, ← mulDiffOp_mul]
      congr 2; funext x; rw [hP x, hQ, Polynomial.eval_mul, Polynomial.eval_prod]
      simp [Pi.mul_apply]]
    exact Subalgebra.mul_mem S (aeval_mem_leftAdjoin Q)
      (Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) k.toNat)

private lemma exists_poly_of_mem_leftFourierSubalgebra {K : Type*} [CommRing K] [Algebra ℚ K]
    {L : differenceSubalgebra K} (hL : L ∈ leftFourierSubalgebra (pascalKernel K)) :
    ∀ k : ℤ, ∃ P : K[X], ∀ x : ℕ, diffOpCoeff L k x = P.eval (x : K) := by
  obtain ⟨M, hLM⟩ := mem_leftFourierSubalgebra_iff.mp hL
  obtain ⟨m, hm⟩ := exists_bandwidth_diffOpCoeff L
  obtain ⟨n, hn⟩ := exists_bandwidth_diffOpCoeff M
  let a : Fin (2 * m + 1) → ℕ → K := fun j x ↦ diffOpCoeff L ((j.val : ℤ) - (m : ℤ)) x
  let p : Fin (2 * m + 1) → K[X] := fun i ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    Polynomial.C (diffOpCoeff M k i.val) *
      if 0 ≤ (i.val : ℤ) + k then Ring.choose (Polynomial.X : K[X]) ((i.val : ℤ) + k).toNat else 0
  have hsys : ∀ (i : Fin (2 * m + 1)) (x : ℕ),
      ∑ j : Fin (2 * m + 1), a j x * Ring.choose ((x : K) + -(m : K) + (j : K)) (i : ℕ) =
        (p i).eval (x : K) := fun i x ↦ by
    have hact := congr_fun (congr_fun hLM x) i.val
    rw [actLeftKernel_pascalKernel_eq_sum hm, actRightKernel_pascalKernel_eq_sum hn] at hact
    have hLHS : (∑ j : Fin (2 * m + 1), a j x * Ring.choose ((x : K) + -(m : K) + (j : K)) (i : ℕ))
        = ∑ j ∈ Finset.Icc (-(m : ℤ)) m, diffOpCoeff L j x * intBinom K ((x : ℤ) + j) (i.val : ℤ) :=
      Finset.sum_bij (fun (j : Fin (2 * m + 1)) _ ↦ (j.val : ℤ) - (m : ℤ))
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun z hz ↦ ⟨⟨(z + (m : ℤ)).toNat, by simp only [Finset.mem_Icc] at hz; omega⟩,
          Finset.mem_univ _, by dsimp only; simp only [Finset.mem_Icc] at hz; omega⟩) fun j _ ↦ by
        dsimp only [a]
        by_cases hnn : 0 ≤ (x : ℤ) + ((j.val : ℤ) - (m : ℤ))
        · set u := ((x : ℤ) + ((j.val : ℤ) - (m : ℤ))).toNat
          have huK := congr_arg (Int.cast : ℤ → K) (Int.toNat_of_nonneg hnn); push_cast at huK
          rw [show (x : K) + -(m : K) + (j : K) = (u : K) by rw [huK]; ring, Ring.choose_natCast,
            intBinom_of_nonneg hnn (Int.natCast_nonneg i.val), Int.toNat_natCast]
        · rw [show diffOpCoeff L ((j.val : ℤ) - (m : ℤ)) x = 0 by rw [diffOpCoeff_def]; simp [hnn],
            zero_mul, zero_mul]
    have hRHS : (p i).eval (x : K) = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        diffOpCoeff M k i.val * intBinom K (x : ℤ) ((i.val : ℤ) + k) := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hnn
      · have hmap := Ring.map_choose (Polynomial.evalRingHom (x : K))
          (Polynomial.X : K[X]) ((i.val : ℤ) + k).toNat
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Ring.choose_natCast] at hmap
        rw [hmap, intBinom_of_nonneg (Int.natCast_nonneg x) hnn, Int.toNat_natCast]
      · rw [Polynomial.eval_zero, intBinom_of_neg_right _ (not_le.mp hnn)]
    rw [hLHS, hact, hRHS]
  obtain ⟨P, hP⟩ := Polynomial.exists_poly_of_sum_mul_choose_eq (-(m : K)) a p hsys
  intro k
  by_cases hk : k.natAbs ≤ m
  · let j : Fin (2 * m + 1) := ⟨(k + (m : ℤ)).toNat, by omega⟩
    exact ⟨P j, fun x ↦ by
      simpa only [a, show (j.val : ℤ) - (m : ℤ) = k by dsimp [j]; omega] using hP j x⟩
  · exact ⟨0, fun x ↦ by
      simpa only [Polynomial.eval_zero, Pi.zero_apply] using congr_fun (hm k (not_le.mp hk)) x⟩

/-- Polynomial-coefficient and boundary-vanishing characterization of `leftFourierSubalgebra`. -/
theorem mem_leftFourierSubalgebra_iff_exists_poly {K : Type*} [CommRing K] [Algebra ℚ K]
    {L : differenceSubalgebra K} :
    L ∈ leftFourierSubalgebra (pascalKernel K) ↔
      ∀ k : ℤ, ∃ P : K[X],
        (∀ x : ℕ, diffOpCoeff L k x = P.eval (x : K)) ∧
          (k < 0 → ∀ x : ℕ, x < k.natAbs → P.eval (x : K) = 0) :=
  ⟨fun hL k ↦ let ⟨P, hP⟩ := exists_poly_of_mem_leftFourierSubalgebra hL k
    ⟨P, hP, fun hk x hx ↦ by
      rw [← hP x, show k = -(k.natAbs : ℤ) by omega, diffOpCoeff_neg_of_lt L hx]⟩,
   fun h ↦ adjoin_le_leftFourierSubalgebra K
    (mem_leftAdjoin_of_exists_poly fun k ↦ let ⟨P, hP, _⟩ := h k; ⟨P, hP⟩)⟩

/-- Generator characterization `𝓕_x(ψ) = K[x, δ_x, x δ_x^*]` over any commutative `ℚ`-algebra `K`.
-/
theorem leftFourierSubalgebra_eq_adjoin (K : Type*) [CommRing K] [Algebra ℚ K] :
    leftFourierSubalgebra (pascalKernel K) =
      Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K, coordDiffOp K * adjShiftDiffOp K} :
        Set (differenceSubalgebra K)) :=
  le_antisymm
    (fun _ hL ↦ mem_leftAdjoin_of_exists_poly (exists_poly_of_mem_leftFourierSubalgebra hL))
    (adjoin_le_leftFourierSubalgebra K)

/-- Generator characterization `𝓕_y(ψ) = K[y, δ_y^*, (y + 1) δ_y]` over any commutative
`ℚ`-algebra `K`. -/
theorem rightFourierSubalgebra_eq_adjoin (K : Type*) [CommRing K] [Algebra ℚ K] :
    rightFourierSubalgebra (pascalKernel K) =
      Algebra.adjoin K ({coordDiffOp K, adjShiftDiffOp K, (coordDiffOp K + 1) * shiftDiffOp K} :
        Set (differenceSubalgebra K)) := by
  refine le_antisymm ?_ (adjoin_le_rightFourierSubalgebra K)
  let SR := Algebra.adjoin K ({coordDiffOp K, adjShiftDiffOp K,
    (coordDiffOp K + 1) * shiftDiffOp K} : Set (differenceSubalgebra K))
  have himg : ∀ L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
        coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K)),
      ∀ hL : L ∈ leftFourierSubalgebra (pascalKernel K), (pascalFourierMap ⟨L, hL⟩).1 ∈ SR := by
    refine fun L hLadj ↦ Algebra.adjoin_induction ?_ ?_ ?_ ?_ hLadj
    · rintro L (rfl | rfl | rfl) _
      · rw [pascalFourierMap_coordDiffOp]
        exact Subalgebra.add_mem SR (Algebra.subset_adjoin (by simp))
          (Algebra.subset_adjoin (by simp))
      · rw [pascalFourierMap_shiftDiffOp]
        exact Subalgebra.add_mem SR (Algebra.subset_adjoin (by simp)) (Subalgebra.one_mem SR)
      · rw [pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp]; exact Algebra.subset_adjoin (by simp)
    · intro c _; change (pascalFourierMap (algebraMap K _ c)).1 ∈ SR
      rw [pascalFourierMap_algebraMap]; exact Subalgebra.algebraMap_mem SR c
    · intro L₁ L₂ h₁ h₂ ih₁ ih₂ _
      have hL₁ := adjoin_le_leftFourierSubalgebra K h₁
      have hL₂ := adjoin_le_leftFourierSubalgebra K h₂
      change (pascalFourierMap (⟨L₁, hL₁⟩ + ⟨L₂, hL₂⟩)).1 ∈ SR
      rw [pascalFourierMap_add, Subalgebra.coe_add]; exact Subalgebra.add_mem SR (ih₁ hL₁) (ih₂ hL₂)
    · intro L₁ L₂ h₁ h₂ ih₁ ih₂ _
      have hL₁ := adjoin_le_leftFourierSubalgebra K h₁
      have hL₂ := adjoin_le_leftFourierSubalgebra K h₂
      change (pascalFourierMap (⟨L₁, hL₁⟩ * ⟨L₂, hL₂⟩)).1 ∈ SR
      rw [pascalFourierMap_mul, Subalgebra.coe_mul]; exact Subalgebra.mul_mem SR (ih₂ hL₂) (ih₁ hL₁)
  intro M hM; obtain ⟨L, hL⟩ := bijective_pascalFourierMap.surjective ⟨M, hM⟩
  simpa only [hL] using himg L.1 (by rw [← leftFourierSubalgebra_eq_adjoin K]; exact L.2) L.2

/-- Uniqueness of `pascalFourierAlgEquiv K` on the three generators `x`, `δ_x`, and `x δ_x^*`. -/
theorem eq_pascalFourierAlgEquiv_of_generators {K : Type*} [CommRing K] [Algebra ℚ K]
    (φ : leftFourierSubalgebra (pascalKernel K) →ₐ[K] (rightFourierSubalgebra (pascalKernel K))ᵐᵒᵖ)
    (hx : (MulOpposite.unop (φ ⟨coordDiffOp K, coordDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
      coordDiffOp K + (coordDiffOp K + 1) * shiftDiffOp K)
    (hδ : (MulOpposite.unop (φ ⟨shiftDiffOp K, shiftDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
      adjShiftDiffOp K + 1)
    (hxδ : (MulOpposite.unop (φ ⟨coordDiffOp K * adjShiftDiffOp K,
        coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
      (coordDiffOp K + 1) * shiftDiffOp K) :
    φ = (pascalFourierAlgEquiv K).toAlgHom := by
  have heq : ∀ L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
        coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K)),
      ∀ hL : L ∈ leftFourierSubalgebra (pascalKernel K),
        φ ⟨L, hL⟩ = pascalFourierAlgEquiv K ⟨L, hL⟩ := by
    refine fun L hLadj ↦ Algebra.adjoin_induction ?_ ?_ ?_ ?_ hLadj
    · rintro L (rfl | rfl | rfl) _
      · exact MulOpposite.unop_injective <| Subtype.ext <| by
          rw [hx, unop_pascalFourierAlgEquiv_apply, pascalFourierMap_coordDiffOp]
      · exact MulOpposite.unop_injective <| Subtype.ext <| by
          rw [hδ, unop_pascalFourierAlgEquiv_apply, pascalFourierMap_shiftDiffOp]
      · exact MulOpposite.unop_injective <| Subtype.ext <| by
          rw [hxδ, unop_pascalFourierAlgEquiv_apply,
            pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp]
    · intro c _; change φ (algebraMap K _ c) = pascalFourierAlgEquiv K (algebraMap K _ c)
      rw [φ.commutes, (pascalFourierAlgEquiv K).commutes]
    · intro L₁ L₂ h₁ h₂ ih₁ ih₂ _
      have hL₁ := adjoin_le_leftFourierSubalgebra K h₁
      have hL₂ := adjoin_le_leftFourierSubalgebra K h₂
      refine (φ.map_add' ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩).trans ?_
      change φ ⟨L₁, hL₁⟩ + φ ⟨L₂, hL₂⟩ = pascalFourierAlgEquiv K (⟨L₁, hL₁⟩ + ⟨L₂, hL₂⟩)
      rw [ih₁ hL₁, ih₂ hL₂]; exact ((pascalFourierAlgEquiv K).map_add' _ _).symm
    · intro L₁ L₂ h₁ h₂ ih₁ ih₂ _
      have hL₁ := adjoin_le_leftFourierSubalgebra K h₁
      have hL₂ := adjoin_le_leftFourierSubalgebra K h₂
      refine (φ.map_mul' ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩).trans ?_
      change φ ⟨L₁, hL₁⟩ * φ ⟨L₂, hL₂⟩ = pascalFourierAlgEquiv K (⟨L₁, hL₁⟩ * ⟨L₂, hL₂⟩)
      rw [ih₁ hL₁, ih₂ hL₂]; exact ((pascalFourierAlgEquiv K).map_mul' _ _).symm
  ext L; exact heq L.1 (by rw [← leftFourierSubalgebra_eq_adjoin K]; exact L.2) L.2

/-- Complete structure theorem for the left and right Fourier algebras of the Pascal kernel over
any commutative `ℚ`-algebra `K`. -/
theorem fourierAlgebra_pascalKernel_main (K : Type*) [CommRing K] [Algebra ℚ K] :
    leftFourierSubalgebra (pascalKernel K) = Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
        coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K)) ∧
      rightFourierSubalgebra (pascalKernel K) = Algebra.adjoin K ({coordDiffOp K, adjShiftDiffOp K,
        (coordDiffOp K + 1) * shiftDiffOp K} : Set (differenceSubalgebra K)) ∧
      (pascalFourierMap ⟨coordDiffOp K, coordDiffOp_mem_leftFourierSubalgebra K⟩).1 =
        coordDiffOp K + (coordDiffOp K + 1) * shiftDiffOp K ∧
      (pascalFourierMap ⟨shiftDiffOp K, shiftDiffOp_mem_leftFourierSubalgebra K⟩).1 =
        adjShiftDiffOp K + 1 ∧
      (pascalFourierMap ⟨coordDiffOp K * adjShiftDiffOp K,
          coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra K⟩).1 =
        (coordDiffOp K + 1) * shiftDiffOp K ∧
      ∀ φ : leftFourierSubalgebra (pascalKernel K) →ₐ[K]
          (rightFourierSubalgebra (pascalKernel K))ᵐᵒᵖ,
        (MulOpposite.unop (φ ⟨coordDiffOp K, coordDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
          coordDiffOp K + (coordDiffOp K + 1) * shiftDiffOp K →
        (MulOpposite.unop (φ ⟨shiftDiffOp K, shiftDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
          adjShiftDiffOp K + 1 →
        (MulOpposite.unop (φ ⟨coordDiffOp K * adjShiftDiffOp K,
            coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra K⟩)).1 =
          (coordDiffOp K + 1) * shiftDiffOp K →
        φ = (pascalFourierAlgEquiv K).toAlgHom :=
  ⟨leftFourierSubalgebra_eq_adjoin K, rightFourierSubalgebra_eq_adjoin K,
    pascalFourierMap_coordDiffOp K, pascalFourierMap_shiftDiffOp K,
    pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp K,
    fun φ hx hδ hxδ ↦ eq_pascalFourierAlgEquiv_of_generators φ hx hδ hxδ⟩

/-- Real specialization of the Pascal Fourier algebra generator theorem. -/
theorem fourierAlgebra_pascalKernel_real :
    leftFourierSubalgebra (pascalKernel ℝ) = Algebra.adjoin ℝ ({coordDiffOp ℝ, shiftDiffOp ℝ,
        coordDiffOp ℝ * adjShiftDiffOp ℝ} : Set (differenceSubalgebra ℝ)) ∧
      rightFourierSubalgebra (pascalKernel ℝ) = Algebra.adjoin ℝ ({coordDiffOp ℝ, adjShiftDiffOp ℝ,
        (coordDiffOp ℝ + 1) * shiftDiffOp ℝ} : Set (differenceSubalgebra ℝ)) :=
  ⟨leftFourierSubalgebra_eq_adjoin ℝ, rightFourierSubalgebra_eq_adjoin ℝ⟩

/-- Classification of finite-bandwidth semi-infinite matrix pairs `(A, B)` intertwining the lower
triangular Pascal matrix `Ψ` (`A ⋆ Ψ = Ψ ⋆ B`) over any commutative `ℚ`-algebra `K`. -/
theorem semiInfMul_lowerPascalInf_classification {K : Type*} [CommRing K] [Algebra ℚ K]
    (A B : Matrix.finiteBandwidthSubalgebra K) :
    Matrix.semiInfMul A.1.entry (Matrix.lowerPascalInf K) =
        Matrix.semiInfMul (Matrix.lowerPascalInf K) B.1.entry ↔
      ∃ (L : differenceSubalgebra K)
        (hL : L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
          coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K))),
        A.1.entry = diffOpMatrix L ∧ B.1.entry =
          (diffOpMatrix (pascalFourierMap ⟨L, adjoin_le_leftFourierSubalgebra K hL⟩).1)ᵀ := by
  constructor
  · intro hAB
    let L := (diffOpRcfAlgEquiv K).symm A
    let Bt : Matrix.finiteBandwidthSubalgebra K :=
      ⟨B.1.transpose, Matrix.transpose_mem_finiteBandwidthSubalgebra K B.2⟩
    let M := (diffOpRcfAlgEquiv K).symm Bt
    have hA : diffOpMatrix L = A.1.entry := diffOpMatrix_symm_diffOpRcfAlgEquiv A
    have hB : (diffOpMatrix M)ᵀ = B.1.entry := Matrix.ext fun i j ↦ by
      rw [Matrix.transpose_apply, diffOpMatrix_symm_diffOpRcfAlgEquiv Bt]
      exact Matrix.RcfMatrix.entry_transpose B.1 j i
    have hact : actLeftKernel L (pascalKernel K) = actRightKernel M (pascalKernel K) := by
      rw [actLeftKernel_eq_actRightKernel_iff_semiInfMul, hA, hB]; exact hAB
    have hLadj : L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
        coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K)) := by
      rw [← leftFourierSubalgebra_eq_adjoin K]; exact ⟨M, hact⟩
    exact ⟨L, hLadj, hA.symm, by rw [coe_pascalFourierMap_eq_iff.mpr hact, hB]⟩
  · rintro ⟨L, hL, hA, hB⟩; rw [hA, hB]
    exact semiInfMul_diffOpMatrix_pascalFourierMap ⟨L, adjoin_le_leftFourierSubalgebra K hL⟩

private lemma coe_sum_diffOp_eq {K : Type*} [CommRing K] (m : ℕ) (a : ℤ → ℕ → K) :
    (∑ j ∈ Finset.Icc (0 : ℤ) m, mulDiffOp (a j) * shiftDiffOp K ^ j.toNat +
      ∑ j ∈ Finset.Icc (1 : ℤ) m, mulDiffOp (a (-j)) * adjShiftDiffOp K ^ j.toNat).1 =
      ∑ j ∈ Finset.Icc (0 : ℤ) m, mulSeqEnd (a j) * shiftSeqEnd K ^ j.toNat +
        ∑ j ∈ Finset.Icc (1 : ℤ) m, mulSeqEnd (a (-j)) * adjShiftSeqEnd K ^ j.toNat := by
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
    SubmonoidClass.coe_pow, coe_mulDiffOp, coe_shiftDiffOp, coe_adjShiftDiffOp]

/-- Every finite-order linear relation among binomial coefficients over a commutative `ℚ`-algebra
`K` arises from operators in `K[x, δ_x, x δ_x^*]` and `K[y, δ_y^*, (y + 1) δ_y]`. -/
theorem binomial_linear_relation_mem_adjoin {K : Type*} [CommRing K] [Algebra ℚ K]
    {m n : ℕ} (a b : ℤ → ℕ → K)
    (hrel : ∀ x y : ℕ,
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, a j x * intBinom K ((x : ℤ) + j) (y : ℤ) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, b k y * intBinom K (x : ℤ) ((y : ℤ) + k)) :
    let L : differenceSubalgebra K :=
      ∑ j ∈ Finset.Icc (0 : ℤ) m, mulDiffOp (a j) * shiftDiffOp K ^ j.toNat +
        ∑ j ∈ Finset.Icc (1 : ℤ) m, mulDiffOp (a (-j)) * adjShiftDiffOp K ^ j.toNat
    let M : differenceSubalgebra K :=
      ∑ k ∈ Finset.Icc (0 : ℤ) n, mulDiffOp (b k) * shiftDiffOp K ^ k.toNat +
        ∑ k ∈ Finset.Icc (1 : ℤ) n, mulDiffOp (b (-k)) * adjShiftDiffOp K ^ k.toNat
    L ∈ Algebra.adjoin K ({coordDiffOp K, shiftDiffOp K,
          coordDiffOp K * adjShiftDiffOp K} : Set (differenceSubalgebra K)) ∧
      M ∈ Algebra.adjoin K ({coordDiffOp K, adjShiftDiffOp K,
          (coordDiffOp K + 1) * shiftDiffOp K} : Set (differenceSubalgebra K)) := by
  intro L M
  have hact : actLeftKernel L (pascalKernel K) = actRightKernel M (pascalKernel K) := by
    ext x y
    rw [actLeftKernel_apply, coe_sum_diffOp_eq, sum_shiftSeqEnd_add_adjShiftSeqEnd_apply,
      actRightKernel_apply, coe_sum_diffOp_eq, sum_shiftSeqEnd_add_adjShiftSeqEnd_apply]
    simp_rw [extendZeroSeq_pascalKernel_left, extendZeroSeq_pascalKernel_right]
    exact hrel x y
  rw [← leftFourierSubalgebra_eq_adjoin K, ← rightFourierSubalgebra_eq_adjoin K]
  exact ⟨⟨M, hact⟩, ⟨L, hact⟩⟩

/-- Negative sharpness witness over any integral-domain `ℚ`-algebra `K`: `δ^* ∉ 𝓕_x(ψ)`. -/
theorem adjShiftDiffOp_not_mem_leftFourierSubalgebra_of_isDomain {K : Type*} [CommRing K]
    [IsDomain K] [Algebra ℚ K] : adjShiftDiffOp K ∉ leftFourierSubalgebra (pascalKernel K) := by
  intro hmem
  obtain ⟨P, hP, _⟩ := (mem_leftFourierSubalgebra_iff_exists_poly.mp hmem) (-1)
  have h0 : P.eval (0 : K) = 0 := by
    have hc := hP 0
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by omega, diffOpCoeff_neg_of_lt _ Nat.zero_lt_one] at hc
    simpa using hc.symm
  have h1 : ∀ m : ℕ, P.eval ((m + 1 : ℕ) : K) = 1 := fun m ↦ by
    have hc := hP (m + 1)
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by omega, diffOpCoeff_neg_of_le _ (Nat.le_add_left 1 m),
      Nat.add_sub_cancel, diffOpMatrix_adjShiftDiffOp_apply] at hc
    simpa using hc.symm
  have hchar : CharZero K := algebraRat.charZero K
  have hPeq : P = 1 := Polynomial.eq_of_infinite_eval_eq P 1 <|
    (Set.infinite_range_of_injective fun _ _ hab ↦ Nat.succ.inj (Nat.cast_injective hab)).mono <| by
      rintro _ ⟨m, rfl⟩; rw [Set.mem_ofPred_eq, h1 m, Polynomial.eval_one]
  rw [hPeq, Polynomial.eval_one] at h0; exact one_ne_zero h0

/-- Concrete rational sharpness witness: `δ^* ∉ 𝓕_x(ψ)` over `ℚ`. -/
theorem adjShiftDiffOp_not_mem_leftFourierSubalgebra :
    adjShiftDiffOp ℚ ∉ leftFourierSubalgebra (pascalKernel ℚ) :=
  adjShiftDiffOp_not_mem_leftFourierSubalgebra_of_isDomain

end FourierAlgebraTheorem

end

end Papers.arxiv_2407_21680
