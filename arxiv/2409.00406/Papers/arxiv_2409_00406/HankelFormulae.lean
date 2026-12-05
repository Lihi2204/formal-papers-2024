module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hankel Determinant Formulae for Somos-5 Sequences

Formalizes the first part of Section 5 ("Hankel determinant formulae") of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`), under standard
Lean axioms. Example 5.1, Proposition 5.3, the explicit
dual formulas for `k_1, k_2`, and the two dual Hankel examples are formalized in
`DualHankelExamples`.

## Main declarations

* `hankelMoment`, `hankelDetSeq`: the quadratic-convolution moment sequence `(s_j)` and the
  sequence of Hankel determinants `(Δ_n)` expressed via `NumberWall.hankelDet`, together with
  ring-homomorphism naturality (`map_hankelMoment`, `map_hankelDetSeq`).
* `somos5RatioW`, `somos5RatioW_recurrence`, `somos5InvariantJ_eq_somos5RatioW`,
  `hankelParam_c1_eq`, `hankelParam_c2_eq`, `hankelParam_srec_coeffs`: the Section 5 ratio
  substitution `w_n = x_n x_{n+3} / (x_{n+1} x_{n+2})`, its QRT/Volterra recurrence, biquadratic
  expression for `J`, and the parameter relations for `c_1, c_2, k_1, k_2`.
* `hankelDetSeq_somos5`, `hankelDetSeq_somos5InvariantJ_one`, `hankelDetSeq_somos5InvariantJ`,
  `hankelDetSeq_prop_hankg1`: Proposition 5.2, proved over any commutative
  ring `R` via a Stieltjes–Dyck LDU factorization over `FractionRing (MvPolynomial (Fin 4) ℤ)`
  and ring-homomorphism specialization.

## Source correspondence

* `S5shadows.tex` `\label{hdets}`, and `\label{hankg1}`
  (`S5shadows.tex:890–956`).

## Formalization Notes

* In `S5shadows.tex:903` (`arXiv:2409.00406v1`), the final equality for `c_2` prints
  `12 \tilde{\mu} \tilde{\lambda}`, omitting the square on `\tilde{\mu}`; from
  `\label{SolutionConstants}` (`\tilde{\lambda} = (J^2 / 4 + \alpha) / (3 \tilde{\mu}^2)`), the
  exact identity is `c_2 = 4 \alpha + J^2 = 12 \tilde{\mu}^2 \tilde{\lambda}`, formalized in
  `hankelParam_c2_eq`.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt
open scoped Matrix

/-! ### 1. Moment recursion and Hankel determinant sequence -/

section MomentsAndHankel

variable {R S : Type*}

/-- Recursive moment sequence `(s_j)_{j ≥ 1}` (with `s_0 = 0`) determined by parameters `k₁, k₂`
and initial moments `s₁, s₂` via
`s_j = k₁ s_{j-1} + ∑_{i=1}^{j-1} s_i s_{j-i} + k₂ ∑_{i=1}^{j-2} s_i s_{j-i-1}` for `j ≥ 3`. -/
def hankelMoment [CommRing R] (k₁ k₂ s₁ s₂ : R) : ℕ → R
  | 0 => 0
  | 1 => s₁
  | 2 => s₂
  | m + 3 =>
      let j := m + 3
      k₁ * hankelMoment k₁ k₂ s₁ s₂ (m + 2) +
        (Finset.Icc 1 (m + 2)).attach.sum (fun ⟨i, hi⟩ ↦
          have : i < m + 3 := by
            rw [Finset.mem_Icc] at hi; omega
          have : j - i < m + 3 := by
            rw [Finset.mem_Icc] at hi; dsimp [j]; omega
          hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (j - i)) +
        k₂ * (Finset.Icc 1 (m + 1)).attach.sum (fun ⟨i, hi⟩ ↦
          have : i < m + 3 := by
            rw [Finset.mem_Icc] at hi; omega
          have : j - i - 1 < m + 3 := by
            rw [Finset.mem_Icc] at hi; dsimp [j]; omega
          hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (j - i - 1))

@[simp, grind =]
theorem hankelMoment_zero [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelMoment k₁ k₂ s₁ s₂ 0 = 0 := by
  rw [hankelMoment]

@[simp, grind =]
theorem hankelMoment_one [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelMoment k₁ k₂ s₁ s₂ 1 = s₁ := by
  rw [hankelMoment]

@[simp, grind =]
theorem hankelMoment_two [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelMoment k₁ k₂ s₁ s₂ 2 = s₂ := by
  rw [hankelMoment]

/-- Evaluation of `hankelMoment` for `3 ≤ j`. -/
theorem hankelMoment_ge_three [CommRing R] (k₁ k₂ s₁ s₂ : R) {j : ℕ} (hj : 3 ≤ j) :
    hankelMoment k₁ k₂ s₁ s₂ j =
      k₁ * hankelMoment k₁ k₂ s₁ s₂ (j - 1) +
        (∑ i ∈ Finset.Icc 1 (j - 1),
          hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (j - i)) +
        k₂ * (∑ i ∈ Finset.Icc 1 (j - 2),
          hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (j - i - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  conv_lhs => rw [hankelMoment]
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 2))
      (fun i ↦ hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (m + 3 - i)),
    Finset.sum_attach (Finset.Icc 1 (m + 1))
      (fun i ↦ hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (m + 3 - i - 1))]

/-- Ring-homomorphism naturality of `hankelMoment`. -/
theorem map_hankelMoment [CommRing R] [CommRing S] (φ : R →+* S) (k₁ k₂ s₁ s₂ : R) (j : ℕ) :
    φ (hankelMoment k₁ k₂ s₁ s₂ j) = hankelMoment (φ k₁) (φ k₂) (φ s₁) (φ s₂) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | m
    · simp
    · simp
    · simp
    · rw [hankelMoment_ge_three k₁ k₂ s₁ s₂ (j := m + 3) (by omega),
        hankelMoment_ge_three (φ k₁) (φ k₂) (φ s₁) (φ s₂) (j := m + 3) (by omega)]
      simp only [map_add, map_mul, map_sum, show m + 3 - 1 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega]
      congr 1
      · congr 1
        · exact congrArg (φ k₁ * ·) (ih (m + 2) (by omega))
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [ih i (by omega), ih (m + 3 - i) (by omega)]
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [ih i (by omega), ih (m + 3 - i - 1) (by omega)]

/-- Sequence of Hankel determinants `(Δ_n)` defined via `NumberWall.hankelDet` on
`hankelMoment k₁ k₂ s₁ s₂`: `Δ_{-2} = Δ_{-1} = Δ_0 = 1`, `Δ_{2k-1} = det(s_{i+j-1})_{1 ≤ i,j ≤ k}`,
and `Δ_{2k} = det(s_{i+j})_{1 ≤ i,j ≤ k}` for `k ≥ 1` (extended by `0` for `n < -2`). -/
def hankelDetSeq [CommRing R] (k₁ k₂ s₁ s₂ : R) (n : ℤ) : R :=
  if n < -2 then 0
  else if n % 2 = 0 then
    NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) (n.toNat / 2) 2
  else
    NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) ((n.toNat + 1) / 2) 1

theorem hankelDetSeq_def [CommRing R] (k₁ k₂ s₁ s₂ : R) (n : ℤ) :
    hankelDetSeq k₁ k₂ s₁ s₂ n =
      if n < -2 then 0
      else if n % 2 = 0 then
        NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) (n.toNat / 2) 2
      else
        NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) ((n.toNat + 1) / 2) 1 := by
  rfl

@[simp, grind =]
theorem hankelDetSeq_lt_neg_two [CommRing R] (k₁ k₂ s₁ s₂ : R) {n : ℤ} (hn : n < -2) :
    hankelDetSeq k₁ k₂ s₁ s₂ n = 0 := by
  rw [hankelDetSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

@[simp, grind =]
theorem hankelDetSeq_neg_two [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelDetSeq k₁ k₂ s₁ s₂ (-2) = 1 := by
  simp [hankelDetSeq_def]

@[simp, grind =]
theorem hankelDetSeq_neg_one [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelDetSeq k₁ k₂ s₁ s₂ (-1) = 1 := by
  simp [hankelDetSeq_def]

@[simp, grind =]
theorem hankelDetSeq_zero [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelDetSeq k₁ k₂ s₁ s₂ 0 = 1 := by
  simp [hankelDetSeq_def]

/-- Odd-index Hankel determinant `Δ_{2k-1} = NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) k 1`
for `1 ≤ k`. -/
theorem hankelDetSeq_two_mul_sub_one [CommRing R] (k₁ k₂ s₁ s₂ : R) {k : ℕ} (hk : 1 ≤ k) :
    hankelDetSeq k₁ k₂ s₁ s₂ (2 * (k : ℤ) - 1) =
      NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) k 1 := by
  rw [hankelDetSeq_def]
  split_ifs with h1 h2
  · omega
  · omega
  · congr 1
    omega

/-- Even-index Hankel determinant `Δ_{2k} = NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) k 2`
for all `k : ℕ`. -/
theorem hankelDetSeq_two_mul [CommRing R] (k₁ k₂ s₁ s₂ : R) (k : ℕ) :
    hankelDetSeq k₁ k₂ s₁ s₂ (2 * (k : ℤ)) =
      NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) k 2 := by
  rw [hankelDetSeq_def]
  split_ifs with h1 h2
  · omega
  · congr 1
    omega
  · omega

@[simp, grind =]
theorem hankelDetSeq_one [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelDetSeq k₁ k₂ s₁ s₂ 1 = s₁ := by
  have h := hankelDetSeq_two_mul_sub_one k₁ k₂ s₁ s₂ (k := 1) le_rfl
  norm_num at h
  rw [h, NumberWall.hankelDet_def, Matrix.det_fin_one]
  simp

@[simp, grind =]
theorem hankelDetSeq_two [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelDetSeq k₁ k₂ s₁ s₂ 2 = s₂ := by
  have h := hankelDetSeq_two_mul k₁ k₂ s₁ s₂ 1
  norm_num at h
  rw [h, NumberWall.hankelDet_def, Matrix.det_fin_one]
  simp

private theorem map_hankelDet [CommRing R] [CommRing S] (φ : R →+* S) (b : ℕ → R) (m offset : ℕ) :
    φ (NumberWall.hankelDet b m offset) = NumberWall.hankelDet (fun j ↦ φ (b j)) m offset := by
  rw [NumberWall.hankelDet_def, RingHom.map_det, NumberWall.hankelDet_def]
  congr 1

/-- Ring-homomorphism naturality of `hankelDetSeq`. -/
theorem map_hankelDetSeq [CommRing R] [CommRing S] (φ : R →+* S) (k₁ k₂ s₁ s₂ : R) (n : ℤ) :
    φ (hankelDetSeq k₁ k₂ s₁ s₂ n) = hankelDetSeq (φ k₁) (φ k₂) (φ s₁) (φ s₂) n := by
  rw [hankelDetSeq_def, hankelDetSeq_def]
  split_ifs
  · exact map_zero φ
  · rw [map_hankelDet]
    congr 1; ext j; exact map_hankelMoment φ k₁ k₂ s₁ s₂ j
  · rw [map_hankelDet]
    congr 1; ext j; exact map_hankelMoment φ k₁ k₂ s₁ s₂ j

end MomentsAndHankel

/-! ### 2. Ratio substitution `w_n` and parameter relations for `c_1, c_2, k_1, k_2` -/

section RatioAndParameters

variable {R : Type*}

/-- The Somos-5 cross-ratio `w_n = x_n x_{n+3} / (x_{n+1} x_{n+2})` over any commutative ring `R`,
defined via `Ring.inverse`. -/
noncomputable def somos5RatioW [CommRing R] (x : ℤ → R) (n : ℤ) : R :=
  x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2))

theorem somos5RatioW_def [CommRing R] (x : ℤ → R) (n : ℤ) :
    somos5RatioW x n = x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) := by
  rfl

@[simp, grind =]
theorem somos5RatioW_apply [CommRing R] (x : ℤ → R) (n : ℤ) :
    somos5RatioW x n = x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) := by
  rfl

/-- If every `x m` is a unit, then `somos5RatioW x n` is a unit. -/
theorem isUnit_somos5RatioW [CommRing R] {x : ℤ → R} (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    IsUnit (somos5RatioW x n) := by
  have hnum : IsUnit (x n * x (n + 3)) := (hu n).mul (hu (n + 3))
  have hden : IsUnit (x (n + 1) * x (n + 2)) := (hu (n + 1)).mul (hu (n + 2))
  exact hnum.mul hden.ringInverse

private lemma ringInverse_somos5RatioW [CommRing R] {x : ℤ → R} (hu : ∀ m : ℤ, IsUnit (x m))
    (n : ℤ) :
    Ring.inverse (somos5RatioW x n) =
      x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3)) := by
  have hnum : IsUnit (x n * x (n + 3)) := (hu n).mul (hu (n + 3))
  have hden : IsUnit (x (n + 1) * x (n + 2)) := (hu (n + 1)).mul (hu (n + 2))
  have hw : IsUnit (somos5RatioW x n) := isUnit_somos5RatioW hu n
  apply hw.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hw]
  symm
  calc
    somos5RatioW x n * (x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3)))
        = (x n * x (n + 3) * Ring.inverse (x n * x (n + 3))) *
            ((x (n + 1) * x (n + 2)) * Ring.inverse (x (n + 1) * x (n + 2))) := by
            rw [somos5RatioW_def]; ring
    _ = 1 := by rw [Ring.mul_inverse_cancel _ hnum, Ring.mul_inverse_cancel _ hden, mul_one]

/-- Along any unit-valued Somos-5 sequence `x`, `w := somos5RatioW x` satisfies the QRT/Volterra
map recurrence `w (n - 1) * w n * w (n + 1) = α * w n + β`. -/
theorem somos5RatioW_recurrence [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    somos5RatioW x (n - 1) * somos5RatioW x n * somos5RatioW x (n + 1) =
      α * somos5RatioW x n + β := by
  have hd1 : IsUnit (x n * x (n + 1)) := (hu n).mul (hu (n + 1))
  have hd2 : IsUnit (x (n + 1) * x (n + 2)) := (hu (n + 1)).mul (hu (n + 2))
  have hd3 : IsUnit (x (n + 2) * x (n + 3)) := (hu (n + 2)).mul (hu (n + 3))
  apply ((hd1.mul hd2).mul hd3).mul_right_cancel
  have heq : x (n - 1) * x (n + 4) = α * x n * x (n + 3) + β * x (n + 1) * x (n + 2) := by
    simpa [show n - 1 + 5 = n + 4 by ring, show n - 1 + 1 = n by ring,
      show n - 1 + 4 = n + 3 by ring, show n - 1 + 2 = n + 1 by ring,
      show n - 1 + 3 = n + 2 by ring] using hx (n - 1)
  have hw1 : somos5RatioW x (n - 1) * (x n * x (n + 1)) = x (n - 1) * x (n + 2) := by
    rw [somos5RatioW_def, show n - 1 + 3 = n + 2 by ring, show n - 1 + 1 = n by ring,
      show n - 1 + 2 = n + 1 by ring, mul_assoc, Ring.inverse_mul_cancel _ hd1, mul_one]
  have hw2 : somos5RatioW x n * (x (n + 1) * x (n + 2)) = x n * x (n + 3) := by
    rw [somos5RatioW_def, mul_assoc, Ring.inverse_mul_cancel _ hd2, mul_one]
  have hw3 : somos5RatioW x (n + 1) * (x (n + 2) * x (n + 3)) = x (n + 1) * x (n + 4) := by
    rw [somos5RatioW_def, show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
      show n + 1 + 2 = n + 3 by ring, mul_assoc, Ring.inverse_mul_cancel _ hd3, mul_one]
  calc
    somos5RatioW x (n - 1) * somos5RatioW x n * somos5RatioW x (n + 1) *
        (x n * x (n + 1) * (x (n + 1) * x (n + 2)) * (x (n + 2) * x (n + 3)))
        = (somos5RatioW x (n - 1) * (x n * x (n + 1))) *
            (somos5RatioW x n * (x (n + 1) * x (n + 2))) *
            (somos5RatioW x (n + 1) * (x (n + 2) * x (n + 3))) := by ring
    _ = (x (n - 1) * x (n + 2)) * (x n * x (n + 3)) * (x (n + 1) * x (n + 4)) := by
          rw [hw1, hw2, hw3]
    _ = (α * (x n * x (n + 3)) + β * (x (n + 1) * x (n + 2))) *
          (x n * x (n + 1)) * (x (n + 2) * x (n + 3)) := by
          linear_combination (x n * x (n + 1) * x (n + 2) * x (n + 3)) * heq
    _ = (α * (somos5RatioW x n * (x (n + 1) * x (n + 2))) + β * (x (n + 1) * x (n + 2))) *
          (x n * x (n + 1)) * (x (n + 2) * x (n + 3)) := by rw [hw2]
    _ = (α * somos5RatioW x n + β) *
          (x n * x (n + 1) * (x (n + 1) * x (n + 2)) * (x (n + 2) * x (n + 3))) := by ring

/-- Algebraic identity expressing `somos5InvariantJ α β x n` in terms of `w n` and `w (n + 1)`
for any unit-valued sequence `x`. -/
theorem somos5InvariantJ_eq_somos5RatioW_succ [CommRing R] (α β : R) {x : ℤ → R}
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    let w := somos5RatioW x
    somos5InvariantJ α β x n =
      w n + w (n + 1) + α * (Ring.inverse (w n) + Ring.inverse (w (n + 1))) +
        β * Ring.inverse (w n * w (n + 1)) := by
  intro w
  have h5p : IsUnit (fiveProd x n) :=
    ((((hu n).mul (hu (n + 1))).mul (hu (n + 2))).mul (hu (n + 3))).mul (hu (n + 4))
  have hwn : IsUnit (w n) := isUnit_somos5RatioW hu n
  have hwn1 : IsUnit (w (n + 1)) := isUnit_somos5RatioW hu (n + 1)
  have hmul_inv :
      Ring.inverse (w n * w (n + 1)) = Ring.inverse (w n) * Ring.inverse (w (n + 1)) := by
    apply (hwn.mul hwn1).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (hwn.mul hwn1)]
    symm
    calc w n * w (n + 1) * (Ring.inverse (w n) * Ring.inverse (w (n + 1)))
        = (w n * Ring.inverse (w n)) * (w (n + 1) * Ring.inverse (w (n + 1))) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hwn, Ring.mul_inverse_cancel _ hwn1, mul_one]
  apply h5p.mul_right_cancel
  rw [somos5InvariantJ_def, mul_assoc, Ring.inverse_mul_cancel _ h5p, mul_one, hmul_inv]
  have t1 : w n * fiveProd x n = x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) := by
    have hd : IsUnit (x (n + 1) * x (n + 2)) := (hu (n + 1)).mul (hu (n + 2))
    calc w n * fiveProd x n
        = x n * x (n + 3) * ((x (n + 1) * x (n + 2)) * Ring.inverse (x (n + 1) * x (n + 2))) *
            (x n * x (n + 3) * x (n + 4)) := by
            dsimp only [w]; rw [somos5RatioW_def, fiveProd_def]; ring
      _ = x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) := by
            rw [Ring.mul_inverse_cancel _ hd]; ring
  have t2 : w (n + 1) * fiveProd x n = x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 := by
    have hd : IsUnit (x (n + 2) * x (n + 3)) := (hu (n + 2)).mul (hu (n + 3))
    calc w (n + 1) * fiveProd x n
        = x (n + 1) * x (n + 4) *
            ((x (n + 2) * x (n + 3)) * Ring.inverse (x (n + 2) * x (n + 3))) *
            (x n * x (n + 1) * x (n + 4)) := by
            dsimp only [w]; rw [somos5RatioW_def, fiveProd_def,
              show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
              show n + 1 + 2 = n + 3 by ring]; ring
      _ = x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 := by
            rw [Ring.mul_inverse_cancel _ hd]; ring
  have t3 : Ring.inverse (w n) * fiveProd x n = x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) := by
    have hd : IsUnit (x n * x (n + 3)) := (hu n).mul (hu (n + 3))
    calc Ring.inverse (w n) * fiveProd x n
        = x (n + 1) * x (n + 2) * ((x n * x (n + 3)) * Ring.inverse (x n * x (n + 3))) *
            (x (n + 1) * x (n + 2) * x (n + 4)) := by
            dsimp only [w]; rw [ringInverse_somos5RatioW hu n, fiveProd_def]; ring
      _ = x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) := by
            rw [Ring.mul_inverse_cancel _ hd]; ring
  have t4 : Ring.inverse (w (n + 1)) * fiveProd x n = x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 := by
    have hd : IsUnit (x (n + 1) * x (n + 4)) := (hu (n + 1)).mul (hu (n + 4))
    calc Ring.inverse (w (n + 1)) * fiveProd x n
        = x (n + 2) * x (n + 3) *
            ((x (n + 1) * x (n + 4)) * Ring.inverse (x (n + 1) * x (n + 4))) *
            (x n * x (n + 2) * x (n + 3)) := by
            dsimp only [w]; rw [ringInverse_somos5RatioW hu (n + 1), fiveProd_def,
              show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
              show n + 1 + 2 = n + 3 by ring]; ring
      _ = x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 := by
            rw [Ring.mul_inverse_cancel _ hd]; ring
  have t5 : Ring.inverse (w n) * Ring.inverse (w (n + 1)) * fiveProd x n =
      x (n + 1) * x (n + 2) ^ 3 * x (n + 3) := by
    have hd1 : IsUnit (x n * x (n + 3)) := (hu n).mul (hu (n + 3))
    have hd2 : IsUnit (x (n + 1) * x (n + 4)) := (hu (n + 1)).mul (hu (n + 4))
    calc Ring.inverse (w n) * Ring.inverse (w (n + 1)) * fiveProd x n
        = x (n + 1) * x (n + 2) ^ 3 * x (n + 3) *
            ((x n * x (n + 3)) * Ring.inverse (x n * x (n + 3))) *
            ((x (n + 1) * x (n + 4)) * Ring.inverse (x (n + 1) * x (n + 4))) := by
            dsimp only [w]; rw [ringInverse_somos5RatioW hu n, ringInverse_somos5RatioW hu (n + 1),
              fiveProd_def, show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
              show n + 1 + 2 = n + 3 by ring]; ring
      _ = x (n + 1) * x (n + 2) ^ 3 * x (n + 3) := by
            rw [Ring.mul_inverse_cancel _ hd1, Ring.mul_inverse_cancel _ hd2]; ring
  calc invariantJNum α β x n
      = w n * fiveProd x n + w (n + 1) * fiveProd x n +
          α * (Ring.inverse (w n) * fiveProd x n + Ring.inverse (w (n + 1)) * fiveProd x n) +
          β * (Ring.inverse (w n) * Ring.inverse (w (n + 1)) * fiveProd x n) := by
          rw [t1, t2, t3, t4, t5, invariantJNum_def]; ring
    _ = (w n + w (n + 1) + α * (Ring.inverse (w n) + Ring.inverse (w (n + 1))) +
          β * (Ring.inverse (w n) * Ring.inverse (w (n + 1)))) * fiveProd x n := by ring

/-- Biquadratic invariant formula for `J` in terms of `w (n - 1)` and `w n` along any unit-valued
Somos-5 sequence `x`. -/
theorem somos5InvariantJ_eq_somos5RatioW [CommRing R] {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    let w := somos5RatioW x
    somos5InvariantJ α β x n =
      w (n - 1) + w n + α * (Ring.inverse (w (n - 1)) + Ring.inverse (w n)) +
        β * Ring.inverse (w (n - 1) * w n) := by
  intro w
  rw [somos5InvariantJ_eq hx hu n (n - 1), somos5InvariantJ_eq_somos5RatioW_succ α β hu (n - 1),
    show n - 1 + 1 = n by ring]

/-- Along any unit-valued Somos-5 sequence `x`, `J = w (n - 1) + w n + w (n + 1) + α / w n`. -/
theorem somos5InvariantJ_eq_sum_three_somos5RatioW [CommRing R] {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    let w := somos5RatioW x
    somos5InvariantJ α β x n = w (n - 1) + w n + w (n + 1) + α * Ring.inverse (w n) := by
  intro w
  have hw_prev : IsUnit (w (n - 1)) := isUnit_somos5RatioW hu (n - 1)
  have hw_cur : IsUnit (w n) := isUnit_somos5RatioW hu n
  have hrec := somos5RatioW_recurrence hx hu n
  rw [somos5InvariantJ_eq_somos5RatioW hx hu n]
  apply (hw_prev.mul hw_cur).mul_right_cancel
  have h1 : Ring.inverse (w (n - 1)) * (w (n - 1) * w n) = w n := by
    calc Ring.inverse (w (n - 1)) * (w (n - 1) * w n)
        = (Ring.inverse (w (n - 1)) * w (n - 1)) * w n := by ring
      _ = w n := by rw [Ring.inverse_mul_cancel _ hw_prev, one_mul]
  have h2 : Ring.inverse (w n) * (w (n - 1) * w n) = w (n - 1) := by
    calc Ring.inverse (w n) * (w (n - 1) * w n)
        = w (n - 1) * (Ring.inverse (w n) * w n) := by ring
      _ = w (n - 1) := by rw [Ring.inverse_mul_cancel _ hw_cur, mul_one]
  have h3 : Ring.inverse (w (n - 1) * w n) * (w (n - 1) * w n) = 1 :=
    Ring.inverse_mul_cancel _ (hw_prev.mul hw_cur)
  calc
    (w (n - 1) + w n + α * (Ring.inverse (w (n - 1)) + Ring.inverse (w n)) +
        β * Ring.inverse (w (n - 1) * w n)) * (w (n - 1) * w n)
        = (w (n - 1) + w n) * (w (n - 1) * w n) +
            α * (Ring.inverse (w (n - 1)) * (w (n - 1) * w n) +
              Ring.inverse (w n) * (w (n - 1) * w n)) +
            β * (Ring.inverse (w (n - 1) * w n) * (w (n - 1) * w n)) := by ring
    _ = (w (n - 1) + w n) * (w (n - 1) * w n) + α * (w n + w (n - 1)) + β * 1 := by
          rw [h1, h2, h3]
    _ = (w (n - 1) + w n + w (n + 1)) * (w (n - 1) * w n) + α * w (n - 1) := by
          dsimp only [w] at hrec ⊢
          linear_combination -hrec
    _ = (w (n - 1) + w n + w (n + 1)) * (w (n - 1) * w n) +
          α * (Ring.inverse (w n) * (w (n - 1) * w n)) := by rw [h2]
    _ = (w (n - 1) + w n + w (n + 1) + α * Ring.inverse (w n)) * (w (n - 1) * w n) := by ring

/-- Parameter relation `c₁ = -2 * (α / w_0 + w_1 + w_0 + w_{-1}) = -2 * J` along any unit-valued
Somos-5 sequence `x`. -/
theorem hankelParam_c1_eq [CommRing R] {α β : R} {x : ℤ → R}
    (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, IsUnit (x m)) :
    let w := somos5RatioW x;
    -2 * (α * Ring.inverse (w 0) + w 1 + w 0 + w (-1)) = -2 * somos5InvariantJ α β x 0 := by
  intro w
  have h := somos5InvariantJ_eq_sum_three_somos5RatioW hx hu 0
  dsimp only [w] at h ⊢
  rw [show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring] at h
  rw [h]
  ring

/-- Repaired elliptic parameter relation for `c₂`: when `c₁ = -2 * J`, `c₂ = 4 * α + c₁ ^ 2 / 4`,
and `tla = (J ^ 2 / 4 + α) / (3 * tmu ^ 2)` over a field of characteristic not `2` or `3`
with `tmu ≠ 0`, one has `c₂ = 4 * α + J ^ 2` and `c₂ = 12 * tmu ^ 2 * tla`. -/
theorem hankelParam_c2_eq {F : Type*} [Field F] {α J tmu : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hμ : tmu ≠ 0) :
    let c₁ := -2 * J
    let c₂ := 4 * α + c₁ ^ 2 / 4
    let tla := (J ^ 2 / 4 + α) / (3 * tmu ^ 2)
    c₂ = 4 * α + J ^ 2 ∧ c₂ = 12 * tmu ^ 2 * tla := by
  intro c₁ c₂ tla
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  refine ⟨?_, ?_⟩
  · dsimp [c₁, c₂]
    field_simp
    ring
  · dsimp [c₁, c₂, tla]
    field_simp
    ring

/-- Compatibility of the moment-recursion coefficients `k₁ = -2 w₁ - c₁ / 2 = J - 2 w₁` and
`k₂ = ((c₁^2 / 4 - c₂) / (4 w₁)) - w₂ = w₁ + w₀ - J`, together with inverse recovery of `α` and
`β` from `(k₁, k₂, s₁, s₂)` when `s₁ = w₁` and `s₂ = w₁ * w₂`. -/
theorem hankelParam_srec_coeffs {F : Type*} [Field F] {α β : F} {x : ℤ → F}
    (h2 : (2 : F) ≠ 0) (hx : IsSomos5 α β x) (hu : ∀ m : ℤ, x m ≠ 0) :
    let w := somos5RatioW x
    let J := somos5InvariantJ α β x 0
    let c₁ := -2 * J
    let c₂ := 4 * α + c₁ ^ 2 / 4
    let k₁ := J - 2 * w 1
    let k₂ := w 1 + w 0 - J
    let s₁ := w 1
    let s₂ := w 1 * w 2
    (-2 * w 1 - c₁ / 2 = k₁) ∧
      ((c₁ ^ 2 / 4 - c₂) / (4 * w 1) - w 2 = k₂) ∧
      (-k₂ * s₁ - s₂ = α) ∧
      (k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂ = β) := by
  intro w J c₁ c₂ k₁ k₂ s₁ s₂
  have hu' : ∀ m : ℤ, IsUnit (x m) := fun m ↦ (hu m).isUnit
  have hw1_unit : IsUnit (w 1) := isUnit_somos5RatioW hu' 1
  have hw1 : w 1 ≠ 0 := hw1_unit.ne_zero
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hJ1 : J = w 0 + w 1 + w 2 + α * (w 1)⁻¹ := by
    have h := somos5InvariantJ_eq_sum_three_somos5RatioW hx hu' 1
    dsimp only at h
    rw [somos5InvariantJ_eq hx hu' 1 0, show (1 : ℤ) - 1 = 0 by ring,
      show (1 : ℤ) + 1 = 2 by ring, Ring.inverse_eq_inv] at h
    exact h
  have hrec1 : w 0 * w 1 * w 2 = α * w 1 + β := by
    simpa [w, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] using
      somos5RatioW_recurrence hx hu' 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [c₁, k₁]
    field_simp
    ring
  · dsimp [c₁, c₂, k₂]
    rw [hJ1]
    field_simp
    ring
  · dsimp [k₂, s₁, s₂]
    rw [hJ1]
    field_simp
    ring
  · dsimp [k₁, k₂, s₁, s₂]
    rw [hJ1]
    field_simp
    linear_combination hrec1

end RatioAndParameters

/-! ### 3. Stieltjes–Dyck LDU factorization and Proposition 5.2 (`hankg1`) -/

section StieltjesAndHankg1

private def dyck {R : Type*} [CommRing R] (w : ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, 0 => w 2 * dyck w t 1
  | t + 1, h + 1 => dyck w t h + w (h + 3) * dyck w t (h + 2)

private lemma dyck_eq_zero_of_gt {R : Type*} [CommRing R] (w : ℕ → R) :
    ∀ t h : ℕ, t < h → dyck w t h = 0
  | 0, 0, hlt => absurd hlt (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, hlt => by omega
  | t + 1, h + 1, hlt => by
      simp [dyck, dyck_eq_zero_of_gt w t h (by omega),
        dyck_eq_zero_of_gt w t (h + 2) (by omega)]

private lemma dyck_diag {R : Type*} [CommRing R] (w : ℕ → R) :
    ∀ t : ℕ, dyck w t t = 1
  | 0 => rfl
  | t + 1 => by simp [dyck, dyck_diag w t, dyck_eq_zero_of_gt w t (t + 2) (by omega)]

private lemma dyck_parity_zero {R : Type*} [CommRing R] (w : ℕ → R) :
    ∀ t h : ℕ, (t + h) % 2 = 1 → dyck w t h = 0
  | 0, 0, hp => by omega
  | 0, _ + 1, _ => rfl
  | t + 1, 0, hp => by simp [dyck, dyck_parity_zero w t 1 (by omega)]
  | t + 1, h + 1, hp => by
      simp [dyck, dyck_parity_zero w t h (by omega),
        dyck_parity_zero w t (h + 2) (by omega)]

private lemma dyck_last_return {R : Type*} [CommRing R] (w : ℕ → R) :
    ∀ n h : ℕ,
      dyck w (n + 1) (h + 1) =
        ∑ t ∈ Finset.range (n + 1), dyck w t 0 * dyck (fun i ↦ w (i + 1)) (n - t) h
  | 0, 0 => by simp [dyck]
  | 0, _ + 1 => by simp [dyck]
  | n + 1, 0 => by
      conv_lhs => rw [dyck]
      rw [Finset.sum_range_succ, Nat.sub_self, show dyck (fun i ↦ w (i + 1)) 0 0 = 1 from rfl,
        mul_one, dyck_last_return w n 1, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [show n + 1 - t = (n - t) + 1 by omega, dyck]
      ring
  | n + 1, h + 1 => by
      conv_lhs => rw [dyck]
      rw [Finset.sum_range_succ, Nat.sub_self,
        show dyck (fun i ↦ w (i + 1)) 0 (h + 1) = 0 from rfl, mul_zero, add_zero,
        dyck_last_return w n h, dyck_last_return w n (h + 2), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [show n + 1 - t = (n - t) + 1 by omega, dyck]
      ring

private def stieltjesDiag {R : Type*} [CommRing R] (w : ℕ → R) (h : ℕ) : R :=
  ∏ i ∈ Finset.Icc 1 (h + 1), w i

private lemma stieltjesDiag_zero {R : Type*} [CommRing R] (w : ℕ → R) :
    stieltjesDiag w 0 = w 1 := by
  simp [stieltjesDiag]

private lemma stieltjesDiag_succ {R : Type*} [CommRing R] (w : ℕ → R) (h : ℕ) :
    stieltjesDiag w (h + 1) = stieltjesDiag w h * w (h + 2) := by
  rw [stieltjesDiag, stieltjesDiag, Finset.prod_Icc_succ_top (by omega)]

private lemma dyck_step_symm {R : Type*} [CommRing R] (w : ℕ → R) (a b M : ℕ)
    (ha : a < M) (hb : b < M) :
    ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w (a + 1) h * dyck w b h =
      ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w a h * dyck w (b + 1) h := by
  have expand : ∀ u v : ℕ, u < M →
      ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w (u + 1) h * dyck w v h =
        ∑ k ∈ Finset.range M,
          stieltjesDiag w k * w (k + 2) *
            (dyck w u k * dyck w v (k + 1) + dyck w u (k + 1) * dyck w v k) := by
    intro u v hu
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [dyck, mul_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (M' + 1),
        stieltjesDiag w (k + 1) * dyck w u k * dyck w v (k + 1) =
      ∑ k ∈ Finset.range (M' + 1),
        stieltjesDiag w k * w (k + 2) * (dyck w u k * dyck w v (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [stieltjesDiag_succ]; ring
    have htop : stieltjesDiag w (M' + 1) * (w (M' + 3) * dyck w u (M' + 2)) *
        dyck w v (M' + 1) = 0 := by
      rw [dyck_eq_zero_of_gt w u (M' + 2) (by omega), mul_zero, mul_zero, zero_mul]
    have h2 : (∑ k ∈ Finset.range (M' + 1),
          stieltjesDiag w (k + 1) * (w (k + 3) * dyck w u (k + 2)) * dyck w v (k + 1)) +
        stieltjesDiag w 0 * (w 2 * dyck w u 1) * dyck w v 0 =
      ∑ k ∈ Finset.range (M' + 1),
        stieltjesDiag w k * w (k + 2) * (dyck w u (k + 1) * dyck w v k) := by
      rw [Finset.sum_range_succ, htop, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · ring
    rw [add_assoc, h1, h2]
  rw [expand a b ha]
  have hcomm : ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w a h * dyck w (b + 1) h =
      ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w (b + 1) h * dyck w a h :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm, expand b a hb]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dyck_inner_eq {R : Type*} [CommRing R] (w : ℕ → R) (a b M : ℕ) (hM : a + b ≤ M) :
    w 1 * dyck w (a + b) 0 =
      ∑ h ∈ Finset.range (M + 1), stieltjesDiag w h * dyck w a h * dyck w b h := by
  induction a generalizing b with
  | zero =>
    rw [zero_add, Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range M,
        stieltjesDiag w (k + 1) * dyck w 0 (k + 1) * dyck w b (k + 1) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [dyck]
    rw [h0, zero_add, stieltjesDiag_zero, dyck]
    ring
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega, ih (b + 1) (by omega),
      ← dyck_step_symm w a b M (by omega) (by omega)]

private def stieltjesMoment {R : Type*} [CommRing R] (w : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => w 1 * dyck w (2 * j) 0

private lemma sum_range_two_mul_add_one_even {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (hodd : ∀ k : ℕ, f (2 * k + 1) = 0) :
    ∀ m : ℕ, ∑ t ∈ Finset.range (2 * m + 1), f t = ∑ a ∈ Finset.range (m + 1), f (2 * a)
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, hodd m, add_zero, sum_range_two_mul_add_one_even f hodd m]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma sum_range_two_mul_odd {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (heven : ∀ k : ℕ, f (2 * k) = 0) :
    ∀ m : ℕ, ∑ t ∈ Finset.range (2 * m), f t = ∑ a ∈ Finset.range m, f (2 * a + 1)
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, heven m, add_zero, sum_range_two_mul_odd f heven m]
      conv_rhs => rw [Finset.sum_range_succ]

private lemma stieltjesMoment_conv {R : Type*} [CommRing R] (w : ℕ → R) {j : ℕ} (hj : 2 ≤ j) :
    stieltjesMoment w j =
      ∑ i ∈ Finset.Icc 1 (j - 1),
        stieltjesMoment w i * stieltjesMoment (fun r ↦ w (r + 1)) (j - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  change w 1 * dyck w (2 * (m + 1)) 0 = _
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, dyck, dyck_last_return w (2 * m) 0,
    sum_range_two_mul_add_one_even (fun t ↦ dyck w t 0 * dyck (fun i ↦ w (i + 1)) (2 * m - t) 0)
      (fun k ↦ by rw [dyck_parity_zero w (2 * k + 1) 0 (by omega), zero_mul])]
  rw [show m + 2 - 1 = m + 1 by omega]
  have hbij : ∑ a ∈ Finset.range (m + 1),
        w 1 * (w 2 * (dyck w (2 * a) 0 * dyck (fun i ↦ w (i + 1)) (2 * m - 2 * a) 0)) =
      ∑ i ∈ Finset.Icc 1 (m + 1),
        stieltjesMoment w i * stieltjesMoment (fun r ↦ w (r + 1)) (m + 2 - i) := by
    refine Finset.sum_bij (fun a _ ↦ a + 1)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at ha; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun a ha ↦ ?_)
    rw [Finset.mem_range] at ha
    rw [show m + 2 - (a + 1) = (m - a) + 1 by omega, stieltjesMoment, stieltjesMoment,
      show 2 * m - 2 * a = 2 * (m - a) by omega]
    ring
  rw [← hbij, Finset.mul_sum, Finset.mul_sum]

private lemma stieltjesMoment_hankelDet_one {R : Type*} [CommRing R] (w : ℕ → R) (k : ℕ) :
    NumberWall.hankelDet (stieltjesMoment w) k 1 =
      ∏ r : Fin k, stieltjesDiag w (2 * r.val) := by
  let L : Matrix (Fin k) (Fin k) R := Matrix.of fun p r ↦ dyck w (2 * p.val) (2 * r.val)
  let d : Fin k → R := fun r ↦ stieltjesDiag w (2 * r.val)
  have hfac : NumberWall.hankelMatrix (stieltjesMoment w) k 1 = L * Matrix.diagonal d * Lᵀ := by
    ext p q
    simp only [NumberWall.hankelMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, d, Matrix.of_apply]
    have hp := p.isLt
    have hq := q.isLt
    rw [show 1 + p.val + q.val = (p.val + q.val) + 1 by omega, stieltjesMoment,
      show 2 * (p.val + q.val) = 2 * p.val + 2 * q.val by omega,
      dyck_inner_eq w (2 * p.val) (2 * q.val) (2 * (2 * k)) (by omega),
      sum_range_two_mul_add_one_even
        (fun h ↦ stieltjesDiag w h * dyck w (2 * p.val) h * dyck w (2 * q.val) h)
        (fun r ↦ by rw [dyck_parity_zero w (2 * p.val) (2 * r + 1) (by omega), mul_zero, zero_mul])]
    rw [← Finset.sum_subset (Finset.range_mono (show k ≤ 2 * k + 1 by omega))
      (fun r _ hrk ↦ by
        rw [Finset.mem_range, not_lt] at hrk
        rw [dyck_eq_zero_of_gt w (2 * p.val) (2 * r) (by omega), mul_zero, zero_mul]),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [NumberWall.hankelDet_def, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun p r hlt ↦
      dyck_eq_zero_of_gt w (2 * p.val) (2 * r.val)
        (by have := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hlt); omega))]
    exact Finset.prod_eq_one fun r _ ↦ dyck_diag w (2 * r.val)
  rw [hL, one_mul, mul_one]

private lemma stieltjesMoment_hankelDet_two {R : Type*} [CommRing R] (w : ℕ → R) (k : ℕ) :
    NumberWall.hankelDet (stieltjesMoment w) k 2 =
      ∏ r : Fin k, stieltjesDiag w (2 * r.val + 1) := by
  let L : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun p r ↦ dyck w (2 * p.val + 1) (2 * r.val + 1)
  let d : Fin k → R := fun r ↦ stieltjesDiag w (2 * r.val + 1)
  have hfac : NumberWall.hankelMatrix (stieltjesMoment w) k 2 = L * Matrix.diagonal d * Lᵀ := by
    ext p q
    simp only [NumberWall.hankelMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, d, Matrix.of_apply]
    have hp := p.isLt
    have hq := q.isLt
    rw [show 2 + p.val + q.val = (p.val + q.val + 1) + 1 by omega, stieltjesMoment,
      show 2 * (p.val + q.val + 1) = (2 * p.val + 1) + (2 * q.val + 1) by omega,
      dyck_inner_eq w (2 * p.val + 1) (2 * q.val + 1) (2 * (2 * k)) (by omega),
      Finset.sum_range_succ,
      dyck_eq_zero_of_gt w (2 * p.val + 1) (2 * (2 * k)) (by omega),
      mul_zero, zero_mul, add_zero,
      sum_range_two_mul_odd
        (fun h ↦ stieltjesDiag w h * dyck w (2 * p.val + 1) h * dyck w (2 * q.val + 1) h)
        (fun r ↦ by
          rw [dyck_parity_zero w (2 * p.val + 1) (2 * r) (by omega), mul_zero, zero_mul])]
    rw [← Finset.sum_subset (Finset.range_mono (show k ≤ 2 * k by omega))
      (fun r _ hrk ↦ by
        rw [Finset.mem_range, not_lt] at hrk
        rw [dyck_eq_zero_of_gt w (2 * p.val + 1) (2 * r + 1) (by omega), mul_zero, zero_mul]),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [NumberWall.hankelDet_def, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun p r hlt ↦
      dyck_eq_zero_of_gt w (2 * p.val + 1) (2 * r.val + 1)
        (by have := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hlt); omega))]
    exact Finset.prod_eq_one fun r _ ↦ dyck_diag w (2 * r.val + 1)
  rw [hL, one_mul, mul_one]

/-- Formal power series `S_r(X) = ∑_{j ≥ 1} stieltjesMoment (w · + r - 1) j * X^j`. -/
private noncomputable def stieltjesSeries {R : Type*} [CommRing R] (w : ℕ → R) (r : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun j ↦ stieltjesMoment (fun i ↦ w (i + r - 1)) j

private lemma coeff_stieltjesSeries {R : Type*} [CommRing R] (w : ℕ → R) (r j : ℕ) :
    PowerSeries.coeff j (stieltjesSeries w r) = stieltjesMoment (fun i ↦ w (i + r - 1)) j :=
  PowerSeries.coeff_mk j _

private lemma stieltjesSeries_eq {R : Type*} [CommRing R] (w : ℕ → R) {r : ℕ} (hr : 1 ≤ r) :
    stieltjesSeries w r =
      PowerSeries.C (w r) * PowerSeries.X + stieltjesSeries w r * stieltjesSeries w (r + 1) := by
  ext j
  rcases j with _ | _ | m
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    simp [coeff_stieltjesSeries, stieltjesMoment]
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (stieltjesSeries w r) *
          PowerSeries.coeff b (stieltjesSeries w (r + 1)))]
    simp [Finset.sum_range_succ, coeff_stieltjesSeries, stieltjesMoment, dyck,
      show 1 + r - 1 = r by omega]
  · change PowerSeries.coeff (m + 2) (stieltjesSeries w r) =
      PowerSeries.coeff (m + 2)
        (PowerSeries.C (w r) * PowerSeries.X + stieltjesSeries w r * stieltjesSeries w (r + 1))
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero,
      ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (stieltjesSeries w r) *
          PowerSeries.coeff b (stieltjesSeries w (r + 1))),
      coeff_stieltjesSeries, stieltjesMoment_conv (fun i ↦ w (i + r - 1)) (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [coeff_stieltjesSeries, Nat.sub_self]
    have hz1 : stieltjesMoment (fun i ↦ w (i + (r + 1) - 1)) 0 = 0 := rfl
    have hz2 : stieltjesMoment (fun i ↦ w (i + r - 1)) 0 = 0 := rfl
    rw [hz1, hz2, mul_zero, zero_mul, add_zero, add_zero]
    symm
    refine Finset.sum_bij (fun a _ ↦ a + 1)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at ha; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun a _ ↦ ?_)
    have hfn : (fun t ↦ w (t + 1 + r - 1)) = (fun t ↦ w (t + (r + 1) - 1)) := by
      ext t; congr 1; omega
    rw [hfn]

/-- If `w : ℕ → F` (over a field `F`) is everywhere nonzero and satisfies the QRT recurrence
`w m * w (m + 1) * w (m + 2) = α * w (m + 1) + β` with `w 0 = k₁ + k₂ + s₁`, `w 1 = s₁`,
`w 2 = s₂ / s₁`, then `stieltjesMoment w = hankelMoment k₁ k₂ s₁ s₂`. -/
private lemma stieltjesMoment_eq_hankelMoment {F : Type*} [Field F] {k₁ k₂ s₁ s₂ : F}
    {w : ℕ → F} (hwne : ∀ m : ℕ, w m ≠ 0)
    (hw0 : w 0 = k₁ + k₂ + s₁) (hw1 : w 1 = s₁) (hw2 : w 2 = s₂ / s₁)
    (hrec : ∀ m : ℕ,
      w m * w (m + 1) * w (m + 2) =
        (-k₂ * s₁ - s₂) * w (m + 1) + (k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂)) :
    ∀ j : ℕ, stieltjesMoment w j = hankelMoment k₁ k₂ s₁ s₂ j := by
  set α : F := -k₂ * s₁ - s₂
  set β : F := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
  set J : F := k₁ + 2 * s₁
  have hJstep : ∀ m : ℕ, w m + w (m + 1) + w (m + 2) + α * (w (m + 1))⁻¹ = J := by
    intro m
    induction m with
    | zero =>
      have hs1 : s₁ ≠ 0 := by rw [← hw1]; exact hwne 1
      rw [hw0, hw1, hw2]
      dsimp [α, J]
      field_simp
      ring
    | succ m ih =>
      have hm := hrec m
      have hm1 := hrec (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at hm1 ⊢
      have hwm1 : w (m + 1) ≠ 0 := hwne (m + 1)
      have hwm2 : w (m + 2) ≠ 0 := hwne (m + 2)
      rw [← ih]
      field_simp
      dsimp only [α, β] at hm hm1 ⊢
      linear_combination hm1 - hm
  have hquad_const : ∀ r : ℕ, 1 ≤ r →
      w r * (w (r - 1) + w r - J) = w (r + 1) * (w (r + 1) + w (r + 2) - J) := by
    intro r hr
    have h1 := hJstep (r - 1)
    have h2 := hJstep r
    rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at h1
    have hwr : w r ≠ 0 := hwne r
    have hwr1 : w (r + 1) ≠ 0 := hwne (r + 1)
    have e1 : w r * (w (r - 1) + w r - J) = -w r * w (r + 1) - α := by
      rw [← h1]; field_simp; ring
    have e2 : w (r + 1) * (w (r + 1) + w (r + 2) - J) = -w r * w (r + 1) - α := by
      rw [← h2]; field_simp; ring
    rw [e1, e2]
  let A : ℕ → PowerSeries F := fun r ↦ 1 + PowerSeries.C (w (r - 1) + w r - J) * PowerSeries.X
  let B : ℕ → PowerSeries F := fun r ↦ -1 + PowerSeries.C (J - 2 * w r) * PowerSeries.X
  let E : ℕ → PowerSeries F := fun r ↦
    A r * stieltjesSeries w r ^ 2 + B r * stieltjesSeries w r +
      PowerSeries.C (w r) * PowerSeries.X * A (r + 1)
  have hEstep : ∀ r : ℕ, 1 ≤ r →
      (1 - stieltjesSeries w (r + 1)) * E r = stieltjesSeries w r * E (r + 1) := by
    intro r hr
    have hS : stieltjesSeries w r * (1 - stieltjesSeries w (r + 1)) =
        PowerSeries.C (w r) * PowerSeries.X := by
      have hs := stieltjesSeries_eq w hr
      linear_combination hs
    have hB : -B r - 2 * A (r + 1) = B (r + 1) := by
      dsimp only [A, B]
      rw [show r + 1 - 1 = r by omega]
      calc -(-1 + PowerSeries.C (J - 2 * w r) * PowerSeries.X) -
              2 * (1 + PowerSeries.C (w r + w (r + 1) - J) * PowerSeries.X)
          = -1 + (PowerSeries.C (-(J - 2 * w r)) +
              PowerSeries.C (-2 * (w r + w (r + 1) - J))) * PowerSeries.X := by
              simp only [map_neg, map_mul, map_ofNat]; ring
        _ = -1 + PowerSeries.C (J - 2 * w (r + 1)) * PowerSeries.X := by
              rw [← map_add]
              congr 2
              ring_nf
    have hC : PowerSeries.C (w r) * PowerSeries.X * A r + B r + A (r + 1) =
        PowerSeries.C (w (r + 1)) * PowerSeries.X * A (r + 2) := by
      dsimp only [A, B]
      rw [show r + 1 - 1 = r by omega, show r + 2 - 1 = r + 1 by omega]
      have hq := congrArg (PowerSeries.C (R := F)) (hquad_const r hr)
      simp only [map_mul] at hq
      have hlin : PowerSeries.C (J - 2 * w r) + PowerSeries.C (w r + w (r + 1) - J) +
          PowerSeries.C (w r) = PowerSeries.C (w (r + 1)) := by
        rw [← map_add, ← map_add]
        congr 1
        ring
      linear_combination PowerSeries.X * hlin + PowerSeries.X ^ 2 * hq
    calc (1 - stieltjesSeries w (r + 1)) * E r
        = (1 - stieltjesSeries w (r + 1)) *
            (A r * stieltjesSeries w r ^ 2 + B r * stieltjesSeries w r +
              stieltjesSeries w r * (1 - stieltjesSeries w (r + 1)) * A (r + 1)) := by
            dsimp only [E]; rw [← hS]
      _ = stieltjesSeries w r *
            (A r * (stieltjesSeries w r * (1 - stieltjesSeries w (r + 1))) +
              (1 - stieltjesSeries w (r + 1)) * B r +
              (1 - stieltjesSeries w (r + 1)) ^ 2 * A (r + 1)) := by ring
      _ = stieltjesSeries w r *
            (A r * (PowerSeries.C (w r) * PowerSeries.X) +
              (1 - stieltjesSeries w (r + 1)) * B r +
              (1 - stieltjesSeries w (r + 1)) ^ 2 * A (r + 1)) := by rw [hS]
      _ = stieltjesSeries w r *
            (A (r + 1) * stieltjesSeries w (r + 1) ^ 2 +
              (-B r - 2 * A (r + 1)) * stieltjesSeries w (r + 1) +
              (PowerSeries.C (w r) * PowerSeries.X * A r + B r + A (r + 1))) := by ring
      _ = stieltjesSeries w r * E (r + 1) := by rw [hB, hC]
  have hc0 : ∀ s : ℕ, PowerSeries.constantCoeff (stieltjesSeries w s) = 0 := fun s ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_stieltjesSeries, stieltjesMoment]
  have hEzero : ∀ n : ℕ, ∀ r : ℕ, 1 ≤ r → PowerSeries.coeff n (E r) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      rcases n with _ | m
      · simp [E, hc0]
      · have hEq := congrArg (PowerSeries.coeff (m + 1)) (hEstep r hr)
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hEq
        have hRHS : ∑ x ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff x.1 (stieltjesSeries w r) *
              PowerSeries.coeff x.2 (E (r + 1)) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
          · rw [h0, coeff_stieltjesSeries, stieltjesMoment, zero_mul]
          · rw [ih x.2 (by omega) (r + 1) (by omega), mul_zero]
        have hLHS : ∑ x ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff x.1 (1 - stieltjesSeries w (r + 1)) *
              PowerSeries.coeff x.2 (E r) = PowerSeries.coeff (m + 1) (E r) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a (1 - stieltjesSeries w (r + 1)) *
              PowerSeries.coeff b (E r))]
          rw [Finset.sum_range_succ']
          have hrest : ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) (1 - stieltjesSeries w (r + 1)) *
                PowerSeries.coeff (m + 1 - (k + 1)) (E r) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [ih (m + 1 - (k + 1)) (by omega) r hr, mul_zero]
          rw [hrest, zero_add, Nat.sub_zero]
          simp [hc0]
        rw [hLHS, hRHS] at hEq
        exact hEq
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | m
    · simp [stieltjesMoment]
    · simp [stieltjesMoment, dyck, hw1]
    · have hs1 : s₁ ≠ 0 := by rw [← hw1]; exact hwne 1
      change stieltjesMoment w 2 = hankelMoment k₁ k₂ s₁ s₂ 2
      simp [stieltjesMoment, dyck, hw1, hw2, mul_div_cancel₀ s₂ hs1]
    · change stieltjesMoment w (m + 3) = hankelMoment k₁ k₂ s₁ s₂ (m + 3)
      have h0 := hEzero (m + 3) 1 le_rfl
      have hS1 : stieltjesSeries w 1 = PowerSeries.mk (stieltjesMoment w) := by
        ext t; simp [coeff_stieltjesSeries]
      have hA1 : A 1 = 1 + PowerSeries.C k₂ * PowerSeries.X := by
        dsimp only [A]
        congr 2
        rw [Nat.sub_self, hw0, hw1]; dsimp [J]; ring_nf
      have hB1 : B 1 = -1 + PowerSeries.C k₁ * PowerSeries.X := by
        dsimp only [B]
        congr 2
        rw [hw1]; dsimp [J]; ring_nf
      dsimp only [E] at h0
      rw [hS1, hA1, hB1] at h0
      have hX2 : PowerSeries.coeff (m + 3) (PowerSeries.C (w 1) * PowerSeries.X * A 2) = 0 := by
        dsimp only [A]
        rw [mul_add, mul_one, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero, zero_add]
        have h2 : PowerSeries.C (w 1) * PowerSeries.X *
            (PowerSeries.C (w (2 - 1) + w 2 - J) * PowerSeries.X) =
            PowerSeries.C (w 1 * (w (2 - 1) + w 2 - J)) * PowerSeries.X ^ 2 := by
          rw [map_mul, sq]; ring
        rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]
      rw [map_add, map_add, hX2, add_zero] at h0
      have hsq : ∀ n : ℕ, 1 ≤ n →
          PowerSeries.coeff n (PowerSeries.mk (stieltjesMoment w) ^ 2) =
            ∑ i ∈ Finset.Icc 1 (n - 1), stieltjesMoment w i * stieltjesMoment w (n - i) := by
        intro n hn
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a (PowerSeries.mk (stieltjesMoment w)) *
            PowerSeries.coeff b (PowerSeries.mk (stieltjesMoment w)))]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [PowerSeries.coeff_mk, stieltjesMoment, Nat.sub_self, zero_mul, mul_zero,
          add_zero, Nat.add_sub_cancel]
        exact Finset.sum_bij (fun a _ ↦ a + 1)
          (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at ha; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
            by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun _ _ ↦ rfl)
      have hterm1 : PowerSeries.coeff (m + 3)
            ((1 + PowerSeries.C k₂ * PowerSeries.X) * PowerSeries.mk (stieltjesMoment w) ^ 2) =
          (∑ i ∈ Finset.Icc 1 (m + 2), stieltjesMoment w i * stieltjesMoment w (m + 3 - i)) +
            k₂ * (∑ i ∈ Finset.Icc 1 (m + 1),
              stieltjesMoment w i * stieltjesMoment w (m + 2 - i)) := by
        rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, hsq (m + 3) (by omega), hsq (m + 2) (by omega)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
      have hterm2 : PowerSeries.coeff (m + 3)
            ((-1 + PowerSeries.C k₁ * PowerSeries.X) * PowerSeries.mk (stieltjesMoment w)) =
          -stieltjesMoment w (m + 3) + k₁ * stieltjesMoment w (m + 2) := by
        rw [add_mul, neg_one_mul, map_add, map_neg, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rw [hterm1, hterm2] at h0
      rw [hankelMoment_ge_three k₁ k₂ s₁ s₂ (j := m + 3) (by omega)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      have hih1 : stieltjesMoment w (m + 2) = hankelMoment k₁ k₂ s₁ s₂ (m + 2) :=
        ih (m + 2) (by omega)
      have hih2 : ∑ i ∈ Finset.Icc 1 (m + 2), stieltjesMoment w i * stieltjesMoment w (m + 3 - i) =
          ∑ i ∈ Finset.Icc 1 (m + 2),
            hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (m + 3 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; rw [ih i (by omega), ih (m + 3 - i) (by omega)]
      have hih3 : ∑ i ∈ Finset.Icc 1 (m + 1), stieltjesMoment w i * stieltjesMoment w (m + 2 - i) =
          ∑ i ∈ Finset.Icc 1 (m + 1),
            hankelMoment k₁ k₂ s₁ s₂ i * hankelMoment k₁ k₂ s₁ s₂ (m + 3 - i - 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          rw [show m + 3 - i - 1 = m + 2 - i by omega, ih i (by omega), ih (m + 2 - i) (by omega)]
      rw [← hih1, ← hih2, ← hih3]
      linear_combination -h0

/-- Universal polynomial numerator/denominator pair over `MvPolynomial (Fin 4) ℤ` generating the
sequence `w m` for the universal `(k₁, k₂, s₁, s₂) = (X 0, X 1, X 2, X 3)`. -/
private noncomputable def univWPair : ℕ → MvPolynomial (Fin 4) ℤ × MvPolynomial (Fin 4) ℤ
  | 0 => (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2, 1)
  | 1 => (MvPolynomial.X 2, 1)
  | 2 => (MvPolynomial.X 3, MvPolynomial.X 2)
  | m + 3 =>
      let αP : MvPolynomial (Fin 4) ℤ := -MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3
      let βP : MvPolynomial (Fin 4) ℤ :=
        MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + 2 * MvPolynomial.X 2 * MvPolynomial.X 3
      let p1 := univWPair (m + 1)
      let p2 := univWPair (m + 2)
      ((αP * p2.1 + βP * p2.2) * p1.2, p1.1 * p2.1)

private lemma univWPair_eval_one (m : ℕ) :
    let ev : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval ![0, 0, 1, 1]
    ev (univWPair m).1 = 1 ∧ ev (univWPair m).2 = 1 := by
  intro ev
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · simp [univWPair, ev]
    · simp [univWPair, ev]
    · simp [univWPair, ev]
    · obtain ⟨h1a, h1b⟩ := ih (k + 1) (by omega)
      obtain ⟨h2a, h2b⟩ := ih (k + 2) (by omega)
      dsimp only [univWPair]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, MvPolynomial.eval_X, ev,
        h1a, h1b, h2a, h2b]
      norm_num

private lemma hankelDetSeq_somos5_universal (n : ℤ) (hn : 0 ≤ n) :
    let k₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let k₂ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let s₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let s₂ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    Δ (n + 3) * Δ (n - 2) = α * Δ (n + 2) * Δ (n - 1) + β * Δ (n + 1) * Δ n := by
  intro k₁ k₂ s₁ s₂ Δ α β
  let P := MvPolynomial (Fin 4) ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  apply IsFractionRing.injective P K
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, Δ, α, β, map_hankelDetSeq]
  let w : ℕ → K := fun m ↦ ι (univWPair m).1 / ι (univWPair m).2
  have hne_pair : ∀ m : ℕ, ι (univWPair m).1 ≠ 0 ∧ ι (univWPair m).2 ≠ 0 := by
    intro m
    obtain ⟨h1, h2⟩ := univWPair_eval_one m
    have h1' : (univWPair m).1 ≠ 0 := fun h ↦ by rw [h, map_zero] at h1; omega
    have h2' : (univWPair m).2 ≠ 0 := fun h ↦ by rw [h, map_zero] at h2; omega
    exact ⟨fun h ↦ h1' (IsFractionRing.injective P K (h.trans (map_zero ι).symm)),
      fun h ↦ h2' (IsFractionRing.injective P K (h.trans (map_zero ι).symm))⟩
  have hwne : ∀ m : ℕ, w m ≠ 0 := fun m ↦ div_ne_zero (hne_pair m).1 (hne_pair m).2
  have hw0 : w 0 = ι k₁ + ι k₂ + ι s₁ := by
    simp [w, univWPair, k₁, k₂, s₁]
  have hw1 : w 1 = ι s₁ := by
    simp [w, univWPair, s₁]
  have hw2 : w 2 = ι s₂ / ι s₁ := by
    simp [w, univWPair, s₁, s₂]
  have hrec : ∀ m : ℕ,
      w m * w (m + 1) * w (m + 2) =
        (-ι k₂ * ι s₁ - ι s₂) * w (m + 1) +
          (ι k₂ * ι s₂ + ι k₁ * ι s₂ + ι k₂ * ι s₁ ^ 2 + 2 * ι s₁ * ι s₂) := by
    intro m
    cases m with
    | zero =>
      have hs1 : ι s₁ ≠ 0 := by rw [← hw1]; exact hwne 1
      rw [hw0, hw1, hw2]
      field_simp
      ring
    | succ m =>
      have h1a := (hne_pair (m + 1)).1
      have h1b := (hne_pair (m + 1)).2
      have h2a := (hne_pair (m + 2)).1
      have h2b := (hne_pair (m + 2)).2
      dsimp only [w]
      change ι (univWPair (m + 1)).1 / ι (univWPair (m + 1)).2 *
          (ι (univWPair (m + 2)).1 / ι (univWPair (m + 2)).2) *
          (ι (univWPair (m + 3)).1 / ι (univWPair (m + 3)).2) = _
      dsimp only [univWPair]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat]
      field_simp
      ring
  have hmom : ∀ j : ℕ, stieltjesMoment w j = hankelMoment (ι k₁) (ι k₂) (ι s₁) (ι s₂) j :=
    stieltjesMoment_eq_hankelMoment hwne hw0 hw1 hw2 hrec
  set ΔK := hankelDetSeq (ι k₁) (ι k₂) (ι s₁) (ι s₂)
  have hD1 : ∀ k : ℕ, NumberWall.hankelDet (hankelMoment (ι k₁) (ι k₂) (ι s₁) (ι s₂)) k 1 =
      ∏ r : Fin k, stieltjesDiag w (2 * r.val) := by
    intro k
    rw [show hankelMoment (ι k₁) (ι k₂) (ι s₁) (ι s₂) = stieltjesMoment w from
      (funext hmom).symm]
    exact stieltjesMoment_hankelDet_one w k
  have hD2 : ∀ k : ℕ, NumberWall.hankelDet (hankelMoment (ι k₁) (ι k₂) (ι s₁) (ι s₂)) k 2 =
      ∏ r : Fin k, stieltjesDiag w (2 * r.val + 1) := by
    intro k
    rw [show hankelMoment (ι k₁) (ι k₂) (ι s₁) (ι s₂) = stieltjesMoment w from
      (funext hmom).symm]
    exact stieltjesMoment_hankelDet_two w k
  have hdiag_ne : ∀ h : ℕ, stieltjesDiag w h ≠ 0 := fun h ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hwne i
  have hΔ_ne : ∀ m : ℤ, -2 ≤ m → ΔK m ≠ 0 := by
    intro m hm
    dsimp only [ΔK]
    rw [hankelDetSeq_def]
    split_ifs with h1 h2
    · omega
    · rw [hD2]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hdiag_ne _
    · rw [hD1]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hdiag_ne _
  have hΔ_ratio : ∀ m : ℕ, 1 ≤ m →
      ΔK ((m : ℤ) - 3) * ΔK (m : ℤ) = w m * ΔK ((m : ℤ) - 1) * ΔK ((m : ℤ) - 2) := by
    intro m hm
    rcases m with _ | _ | _ | m'
    · omega
    · change ΔK ((1 : ℤ) - 3) * ΔK 1 = w 1 * ΔK ((1 : ℤ) - 1) * ΔK ((1 : ℤ) - 2)
      simp [ΔK, hw1]
    · change ΔK ((2 : ℤ) - 3) * ΔK 2 = w 2 * ΔK ((2 : ℤ) - 1) * ΔK ((2 : ℤ) - 2)
      have hs1 : ι s₁ ≠ 0 := by rw [← hw1]; exact hwne 1
      simp [ΔK, hw2]
      field_simp
    · rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- m = 2*k + 3
        have e0 : ΔK (((k + k + 3 : ℕ) : ℤ) - 3) =
            ∏ r : Fin k, stieltjesDiag w (2 * r.val + 1) := by
          rw [show ((k + k + 3 : ℕ) : ℤ) - 3 = 2 * (k : ℤ) by omega]
          exact (hankelDetSeq_two_mul _ _ _ _ k).trans (hD2 k)
        have e1 : ΔK (((k + k + 3 : ℕ) : ℤ) - 2) =
            ∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val) := by
          rw [show ((k + k + 3 : ℕ) : ℤ) - 2 = 2 * ((k + 1 : ℕ) : ℤ) - 1 by omega]
          exact (hankelDetSeq_two_mul_sub_one _ _ _ _ (by omega)).trans (hD1 (k + 1))
        have e2 : ΔK (((k + k + 3 : ℕ) : ℤ) - 1) =
            (∏ r : Fin k, stieltjesDiag w (2 * r.val + 1)) * stieltjesDiag w (2 * k + 1) := by
          dsimp only [ΔK]
          rw [show ((k + k + 3 : ℕ) : ℤ) - 1 = 2 * ((k + 1 : ℕ) : ℤ) by omega]
          rw [hankelDetSeq_two_mul, hD2, Fin.prod_univ_castSucc]
          simp [Fin.val_castSucc, Fin.val_last]
        have e3 : ΔK ((k + k + 3 : ℕ) : ℤ) =
            (∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val)) *
              (stieltjesDiag w (2 * k + 1) * w (k + k + 3)) := by
          dsimp only [ΔK]
          rw [show ((k + k + 3 : ℕ) : ℤ) = 2 * ((k + 2 : ℕ) : ℤ) - 1 by omega]
          rw [hankelDetSeq_two_mul_sub_one _ _ _ _ (by omega), hD1, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, stieltjesDiag_succ,
            show 2 * k + 1 + 2 = k + k + 3 by omega]
        change ΔK (((k + k + 3 : ℕ) : ℤ) - 3) * ΔK ((k + k + 3 : ℕ) : ℤ) =
          w (k + k + 3) * ΔK (((k + k + 3 : ℕ) : ℤ) - 1) * ΔK (((k + k + 3 : ℕ) : ℤ) - 2)
        rw [e0, e1, e2, e3]
        ring
      · -- m = 2*k + 4
        have e0 : ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 3) =
            ∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val) := by
          rw [show ((2 * k + 1 + 3 : ℕ) : ℤ) - 3 = 2 * ((k + 1 : ℕ) : ℤ) - 1 by omega]
          exact (hankelDetSeq_two_mul_sub_one _ _ _ _ (by omega)).trans (hD1 (k + 1))
        have e1 : ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 2) =
            ∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val + 1) := by
          rw [show ((2 * k + 1 + 3 : ℕ) : ℤ) - 2 = 2 * ((k + 1 : ℕ) : ℤ) by omega]
          exact (hankelDetSeq_two_mul _ _ _ _ (k + 1)).trans (hD2 (k + 1))
        have e2 : ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 1) =
            (∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val)) *
              stieltjesDiag w (2 * (k + 1)) := by
          dsimp only [ΔK]
          rw [show ((2 * k + 1 + 3 : ℕ) : ℤ) - 1 = 2 * ((k + 2 : ℕ) : ℤ) - 1 by omega]
          rw [hankelDetSeq_two_mul_sub_one _ _ _ _ (by omega), hD1, Fin.prod_univ_castSucc]
          simp [Fin.val_castSucc, Fin.val_last]
        have e3 : ΔK ((2 * k + 1 + 3 : ℕ) : ℤ) =
            (∏ r : Fin (k + 1), stieltjesDiag w (2 * r.val + 1)) *
              (stieltjesDiag w (2 * (k + 1)) * w (2 * k + 1 + 3)) := by
          dsimp only [ΔK]
          rw [show ((2 * k + 1 + 3 : ℕ) : ℤ) = 2 * ((k + 2 : ℕ) : ℤ) by omega]
          rw [hankelDetSeq_two_mul, hD2, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [stieltjesDiag_succ, show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by omega]
        change ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 3) * ΔK ((2 * k + 1 + 3 : ℕ) : ℤ) =
          w (2 * k + 1 + 3) * ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 1) *
            ΔK (((2 * k + 1 + 3 : ℕ) : ℤ) - 2)
        rw [e0, e1, e2, e3]
        ring
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hr1 := hΔ_ratio (m + 1) (by omega)
  have hr2 := hΔ_ratio (m + 2) (by omega)
  have hr3 := hΔ_ratio (m + 3) (by omega)
  have hrm := hrec (m + 1)
  have hfac_ne : ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) + 1) * ΔK ((m : ℤ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hΔ_ne _ (by omega)) (hΔ_ne _ (by omega)))
      (hΔ_ne _ (by omega))) (hΔ_ne _ (by omega))
  apply mul_right_cancel₀ hfac_ne
  push_cast at hr1 hr2 hr3
  rw [show (m : ℤ) + 1 - 3 = (m : ℤ) - 2 by ring, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
    show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring] at hr1
  rw [show (m : ℤ) + 2 - 3 = (m : ℤ) - 1 by ring, show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring,
    show (m : ℤ) + 2 - 2 = (m : ℤ) by ring] at hr2
  rw [show (m : ℤ) + 3 - 3 = (m : ℤ) by ring, show (m : ℤ) + 3 - 1 = (m : ℤ) + 2 by ring,
    show (m : ℤ) + 3 - 2 = (m : ℤ) + 1 by ring] at hr3
  set αK : K := -ι k₂ * ι s₁ - ι s₂
  set βK : K := ι k₂ * ι s₂ + ι k₁ * ι s₂ + ι k₂ * ι s₁ ^ 2 + 2 * ι s₁ * ι s₂
  calc ΔK ((m : ℤ) + 3) * ΔK ((m : ℤ) - 2) *
        (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) + 1) * ΔK ((m : ℤ) + 2))
      = (ΔK ((m : ℤ) - 2) * ΔK ((m : ℤ) + 1)) * (ΔK ((m : ℤ) - 1) * ΔK ((m : ℤ) + 2)) *
          (ΔK (m : ℤ) * ΔK ((m : ℤ) + 3)) := by ring
    _ = (w (m + 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) - 1)) *
          (w (m + 2) * ΔK ((m : ℤ) + 1) * ΔK (m : ℤ)) *
          (w (m + 3) * ΔK ((m : ℤ) + 2) * ΔK ((m : ℤ) + 1)) := by rw [hr1, hr2, hr3]
    _ = (w (m + 1) * w (m + 2) * w (m + 3)) *
          (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) ^ 2 * ΔK ((m : ℤ) + 1) ^ 2 * ΔK ((m : ℤ) + 2)) := by
          ring
    _ = (αK * w (m + 2) + βK) *
          (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) ^ 2 * ΔK ((m : ℤ) + 1) ^ 2 * ΔK ((m : ℤ) + 2)) := by
          rw [hrm]
    _ = αK * (w (m + 2) * ΔK ((m : ℤ) + 1) * ΔK (m : ℤ)) *
          (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) + 1) * ΔK ((m : ℤ) + 2)) +
        βK * ΔK ((m : ℤ) + 1) * ΔK (m : ℤ) *
          (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) + 1) * ΔK ((m : ℤ) + 2)) := by ring
    _ = (αK * ΔK ((m : ℤ) + 2) * ΔK ((m : ℤ) - 1) + βK * ΔK ((m : ℤ) + 1) * ΔK (m : ℤ)) *
          (ΔK ((m : ℤ) - 1) * ΔK (m : ℤ) * ΔK ((m : ℤ) + 1) * ΔK ((m : ℤ) + 2)) := by
          rw [← hr2]; ring

/-- Over any commutative ring `R`, the Hankel determinant sequence `Δ := hankelDetSeq k₁ k₂ s₁ s₂`
satisfies the Somos-5 recurrence
`Δ (n + 3) * Δ (n - 2) = α * Δ (n + 2) * Δ (n - 1) + β * Δ (n + 1) * Δ n` for all `n ≥ 0`, with
`α = -k₂ * s₁ - s₂` and `β = k₂ * s₂ + k₁ * s₂ + k₂ * s₁^2 + 2 * s₁ * s₂`. -/
theorem hankelDetSeq_somos5 {R : Type*} [CommRing R] (k₁ k₂ s₁ s₂ : R) {n : ℤ} (hn : 0 ≤ n) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    Δ (n + 3) * Δ (n - 2) = α * Δ (n + 2) * Δ (n - 1) + β * Δ (n + 1) * Δ n := by
  let φ : MvPolynomial (Fin 4) ℤ →+* R := (MvPolynomial.aeval ![k₁, k₂, s₁, s₂]).toRingHom
  have h := congrArg φ (hankelDetSeq_somos5_universal n hn)
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_hankelDetSeq φ] at h
  have hx0 : φ (MvPolynomial.X 0) = k₁ := by simp [φ]
  have hx1 : φ (MvPolynomial.X 1) = k₂ := by simp [φ]
  have hx2 : φ (MvPolynomial.X 2) = s₁ := by simp [φ]
  have hx3 : φ (MvPolynomial.X 3) = s₂ := by simp [φ]
  rw [hx0, hx1, hx2, hx3] at h
  exact h

/-- For the shifted Hankel determinant sequence `x_m = Δ (m - 3)` at `m = 1` (where
`(x_1, x_2, x_3, x_4, x_5) = (1, 1, 1, s₁, s₂)`), if `s₁` and `s₂` are units in `R`, then
`somos5InvariantJ α β x 1 = k₁ + 2 * s₁`. -/
theorem hankelDetSeq_somos5InvariantJ_one {R : Type*} [CommRing R] (k₁ k₂ s₁ s₂ : R)
    (hs₁ : IsUnit s₁) (hs₂ : IsUnit s₂) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1 = k₁ + 2 * s₁ := by
  intro Δ α β
  have hfp : fiveProd (fun m ↦ Δ (m - 3)) 1 = s₁ * s₂ := by
    simp only [fiveProd_def, show (1 : ℤ) - 3 = -2 by ring, show (1 : ℤ) + 1 - 3 = -1 by ring,
      show (1 : ℤ) + 2 - 3 = 0 by ring, show (1 : ℤ) + 3 - 3 = 1 by ring,
      show (1 : ℤ) + 4 - 3 = 2 by ring, Δ, hankelDetSeq_neg_two, hankelDetSeq_neg_one,
      hankelDetSeq_zero, hankelDetSeq_one, hankelDetSeq_two]
    ring
  have hnum : invariantJNum α β (fun m ↦ Δ (m - 3)) 1 = (k₁ + 2 * s₁) * (s₁ * s₂) := by
    simp only [invariantJNum_def, show (1 : ℤ) - 3 = -2 by ring, show (1 : ℤ) + 1 - 3 = -1 by ring,
      show (1 : ℤ) + 2 - 3 = 0 by ring, show (1 : ℤ) + 3 - 3 = 1 by ring,
      show (1 : ℤ) + 4 - 3 = 2 by ring, Δ, α, β, hankelDetSeq_neg_two, hankelDetSeq_neg_one,
      hankelDetSeq_zero, hankelDetSeq_one, hankelDetSeq_two]
    ring
  rw [somos5InvariantJ_def, hnum, hfp, mul_assoc, Ring.mul_inverse_cancel _ (hs₁.mul hs₂), mul_one]

/-- Shift-invariant evaluation of `somos5InvariantJ` along the Hankel determinant sequence: for
every `m ≥ 1` such that all entries `Δ (r - 3)` (`1 ≤ r ≤ m + 4`) are units,
`somos5InvariantJ α β (Δ (· - 3)) m = k₁ + 2 * s₁`. -/
theorem hankelDetSeq_somos5InvariantJ {R : Type*} [CommRing R] (k₁ k₂ s₁ s₂ : R) {m : ℤ}
    (hm : 1 ≤ m) (hu : ∀ r : ℤ, 1 ≤ r → r ≤ m + 4 → IsUnit (hankelDetSeq k₁ k₂ s₁ s₂ (r - 3))) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    somos5InvariantJ α β (fun r ↦ Δ (r - 3)) m = k₁ + 2 * s₁ := by
  intro Δ α β
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  subst hk
  induction k with
  | zero =>
    have hs₁ : IsUnit s₁ := by
      simpa [hankelDetSeq_one] using hu 4 (by omega) (by omega)
    have hs₂ : IsUnit s₂ := by
      simpa [hankelDetSeq_two] using hu 5 (by omega) (by omega)
    simpa [Δ, α, β] using hankelDetSeq_somos5InvariantJ_one k₁ k₂ s₁ s₂ hs₁ hs₂
  | succ k ih =>
    have hprev := ih (by omega) (fun r hr1 hr2 ↦ hu r hr1 (by omega))
    have hrec : Δ ((k : ℤ) + 1 - 3) * Δ ((k : ℤ) + 1 + 5 - 3) =
        α * Δ ((k : ℤ) + 1 + 1 - 3) * Δ ((k : ℤ) + 1 + 4 - 3) +
          β * Δ ((k : ℤ) + 1 + 2 - 3) * Δ ((k : ℤ) + 1 + 3 - 3) := by
      have hs := hankelDetSeq_somos5 k₁ k₂ s₁ s₂ (n := (k : ℤ)) (by omega)
      dsimp only at hs
      rw [show (k : ℤ) + 1 - 3 = (k : ℤ) - 2 by ring,
        show (k : ℤ) + 1 + 5 - 3 = (k : ℤ) + 3 by ring,
        show (k : ℤ) + 1 + 1 - 3 = (k : ℤ) - 1 by ring,
        show (k : ℤ) + 1 + 4 - 3 = (k : ℤ) + 2 by ring,
        show (k : ℤ) + 1 + 2 - 3 = (k : ℤ) by ring,
        show (k : ℤ) + 1 + 3 - 3 = (k : ℤ) + 1 by ring]
      dsimp only [Δ, α, β]
      linear_combination hs
    have hshift := invariantJNum_shift_identity (x := fun r ↦ Δ (r - 3)) ((k : ℤ) + 1) hrec
    have hfn : IsUnit (fiveProd (fun r ↦ Δ (r - 3)) ((k : ℤ) + 1)) := by
      rw [fiveProd_def]
      exact ((((hu ((k : ℤ) + 1) (by omega) (by omega)).mul
        (hu ((k : ℤ) + 1 + 1) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 2) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 3) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 4) (by omega) (by omega))
    have hfn1 : IsUnit (fiveProd (fun r ↦ Δ (r - 3)) ((k : ℤ) + 1 + 1)) := by
      rw [fiveProd_def]
      exact ((((hu ((k : ℤ) + 1 + 1) (by omega) (by omega)).mul
        (hu ((k : ℤ) + 1 + 1 + 1) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 1 + 2) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 1 + 3) (by omega) (by omega))).mul
        (hu ((k : ℤ) + 1 + 1 + 4) (by omega) (by omega))
    have hstep : somos5InvariantJ α β (fun r ↦ Δ (r - 3)) (((k + 1 : ℕ) : ℤ) + 1) =
        somos5InvariantJ α β (fun r ↦ Δ (r - 3)) ((k : ℤ) + 1) := by
      rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 1 + 1 by push_cast; ring]
      apply (hfn.mul hfn1).mul_right_cancel
      set x := fun r : ℤ ↦ Δ (r - 3)
      calc
        somos5InvariantJ α β x ((k : ℤ) + 1 + 1) *
            (fiveProd x ((k : ℤ) + 1) * fiveProd x ((k : ℤ) + 1 + 1))
            = invariantJNum α β x ((k : ℤ) + 1 + 1) *
                (fiveProd x ((k : ℤ) + 1 + 1) * Ring.inverse (fiveProd x ((k : ℤ) + 1 + 1))) *
                fiveProd x ((k : ℤ) + 1) := by rw [somos5InvariantJ_def]; ring
        _ = invariantJNum α β x ((k : ℤ) + 1 + 1) * fiveProd x ((k : ℤ) + 1) := by
              rw [Ring.mul_inverse_cancel _ hfn1, mul_one]
        _ = (invariantJNum α β x ((k : ℤ) + 1 + 1) * x ((k : ℤ) + 1)) *
              (x ((k : ℤ) + 1 + 1) * x ((k : ℤ) + 1 + 2) * x ((k : ℤ) + 1 + 3) *
                x ((k : ℤ) + 1 + 4)) := by simp only [fiveProd_def]; ring
        _ = (invariantJNum α β x ((k : ℤ) + 1) * x ((k : ℤ) + 1 + 5)) *
              (x ((k : ℤ) + 1 + 1) * x ((k : ℤ) + 1 + 2) * x ((k : ℤ) + 1 + 3) *
                x ((k : ℤ) + 1 + 4)) := by rw [sub_eq_zero.mp hshift]
        _ = invariantJNum α β x ((k : ℤ) + 1) * fiveProd x ((k : ℤ) + 1 + 1) := by
              simp only [fiveProd_def, add_assoc]; norm_num; ring
        _ = invariantJNum α β x ((k : ℤ) + 1) *
              (fiveProd x ((k : ℤ) + 1) * Ring.inverse (fiveProd x ((k : ℤ) + 1))) *
              fiveProd x ((k : ℤ) + 1 + 1) := by rw [Ring.mul_inverse_cancel _ hfn, mul_one]
        _ = somos5InvariantJ α β x ((k : ℤ) + 1) *
              (fiveProd x ((k : ℤ) + 1) * fiveProd x ((k : ℤ) + 1 + 1)) := by
              rw [somos5InvariantJ_def]; ring
    rw [hstep, hprev]

/-- Combined Somos-5 recurrence and initial first-integral identity for `hankelDetSeq k₁ k₂ s₁ s₂`
over any commutative ring `R` when `s₁` and `s₂` are units. -/
theorem hankelDetSeq_prop_hankg1 {R : Type*} [CommRing R] (k₁ k₂ s₁ s₂ : R)
    (hs₁ : IsUnit s₁) (hs₂ : IsUnit s₂) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    (∀ n : ℤ, 0 ≤ n →
      Δ (n + 3) * Δ (n - 2) = α * Δ (n + 2) * Δ (n - 1) + β * Δ (n + 1) * Δ n) ∧
      somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1 = k₁ + 2 * s₁ :=
  ⟨fun _ hn ↦ hankelDetSeq_somos5 k₁ k₂ s₁ s₂ hn,
    hankelDetSeq_somos5InvariantJ_one k₁ k₂ s₁ s₂ hs₁ hs₂⟩

end StieltjesAndHankg1

end Papers.arxiv_2409_00406

end
