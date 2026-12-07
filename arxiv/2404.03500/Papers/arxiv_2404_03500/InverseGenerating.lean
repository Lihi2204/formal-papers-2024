module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column Generating Polynomials of the Inverse Barycentric `h`-Transformation Matrix

Formalization under standard Lean axioms of the Brenti–Welker matrix factorization
`H_F = A_{d+1} B_{d+1} A_{d+1}⁻¹` and the explicit factored column generating polynomials of
`H_F⁻¹` for the `(d - 1)`-dimensional barycentric subdivision from Lili Mu and Volkmar Welker,
*Total positivity and two inequalities by Athanasiadis and Tzanaki* (`arXiv:2404.03500v2`).

## Main declarations

* Brenti–Welker factorization matrices (`0 ≤ i, j ≤ d`, polymorphic over commutative rings and
  specialized to `ℤ`, `ℚ`, `ℝ`, and `ℝ[X]`): `brentiWelkerAMatrix`, `brentiWelkerAInvMatrix`,
  `brentiWelkerAMatrix_mul_inv`, `brentiWelkerAInvMatrix_mul`, `brentiWelkerBMatrix`,
  `det_brentiWelkerBMatrix`, `barycentricHMatrix`, `det_barycentricHMatrix`,
  `det_barycentricHMatrix_pos`, `isUnit_barycentricHMatrix`, `sum_X_pow_mul_brentiWelkerAMatrix`.
* Column generating polynomials and auxiliary polynomials: `inverseColGenPoly`,
  `inverseColGenPolyRat`, `claimFPoly`.
* Signed binomial and Stirling identities, counterexamples, and `H_F⁻¹` column generating
  polynomials: `sum_inverseColGenPoly_mul_brentiWelkerAMatrix`,
  `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`, `sum_claimFPoly_mul_stirlingSecond`,
  `sum_claimFPoly_mul_brentiWelkerBMatrix`, `sum_range_d_claimFPoly_mul_stirlingSecond_ne`,
  `sum_inv_barycentricHMatrix_mul_X_pow`, `sum_inv_barycentricHMatrix_mul_pow`,
  `inv_barycentricHMatrix_apply_eq_coeff`, `sum_inv_barycentricHMatrix_rat_mul_X_pow`.

## Source correspondence

* `main.tex` (`arXiv:2404.03500v2`):
  - `\label{thm:inverse}` and `\label{gp}` (lines 981–988) -> `inverseColGenPoly`,
    `inverseColGenPolyRat`, `sum_inv_barycentricHMatrix_mul_X_pow`,
    `sum_inv_barycentricHMatrix_mul_pow`, `inv_barycentricHMatrix_apply_eq_coeff`,
    `sum_inv_barycentricHMatrix_rat_mul_X_pow`
  - `\label{hd}`, `\label{main}`, and monomial transformation (lines 992–1005) ->
    `brentiWelkerAMatrix`, `brentiWelkerAInvMatrix`, `brentiWelkerBMatrix`, `barycentricHMatrix`,
    `sum_X_pow_mul_brentiWelkerAMatrix`, `vecMul_inverseColGenPoly_barycentricHMatrix`
  - `\label{claim1}` and `\label{fi}` (lines 1008–1040) ->
    `claimFPoly`, `sum_inverseColGenPoly_mul_brentiWelkerAMatrix`
  - Second claim and Stirling–falling-factorial identity (lines 1042–1057) ->
    `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`, `sum_claimFPoly_mul_stirlingSecond`

## Formalization notes

* Summation upper-limit discrepancy in the second claim inside the proof of `\label{thm:inverse}`
  (`arXiv:2404.03500v2`, `main.tex` line 1043, repeated in lines 1048–1055): the compiled claim
  writes `\sum_{i=0}^{d-1} f_i(x) i! S(j, i) = x^j (1 - x)^{d - j}`. Because `B_{d+1}` has size
  `(d + 1) × (d + 1)`, `(f_0(x), …, f_d(x)) B_{d+1}` sums `0 ≤ i ≤ d`. At `j = d` (needed for
  `\label{main}`), `S(d, d) = 1` and `f_d(x) d! = \prod_{k=0}^{d-1} ((k+1)x - k)`, so for `d ≥ 1`
  truncating at `d - 1` omits a nonzero degree-`d` polynomial
  (`sum_range_d_claimFPoly_mul_stirlingSecond_ne`, `sum_range_d_claimFPoly_eval_one_ne`,
  `sum_range_d_claimFPoly_eval_two_ne`). Summing `0 ≤ i ≤ d` gives the intended identity for all
  `0 ≤ j ≤ d` (`sum_claimFPoly_mul_stirlingSecond`).
* Proof-step sign and evaluation-range typos in the proof of `\label{claim1}` (`arXiv:2404.03500v2`,
  `main.tex` lines 1016–1025): lines 1016, 1019 (`\label{fi}`), and 1024 write `(-1)^{d - j}` for
  `(A_{d+1})_{j, i}`'s sign `(-1)^{i + j}` (differing by `(-1)^{d - i}`; see
  `sum_inverseColGenPoly_paper_sign_eq` and `sum_inverseColGenPoly_paper_sign_ne_of_odd`) before
  line 1025 substitutes `j ↦ j + i` and uses `(-1)^j`; line 1021 writes `0 ≤ a ≤ d - 1` for the
  `d + 1` points `a / (a + 1)` (`0 ≤ a ≤ d`) invoked in line 1039. The statement of `\label{claim1}`
  itself holds as written (`sum_inverseColGenPoly_mul_brentiWelkerAMatrix`).
-/

public section

open scoped Matrix BigOperators Polynomial

namespace Papers.arxiv_2404_03500

private theorem sum_fin_ite_le {M : Type*} [AddCommMonoid M] (d : ℕ) (i : Fin (d + 1))
    (f : ℕ → M) : (∑ k : Fin (d + 1), if i ≤ k then f k.val else 0) =
      ∑ t ∈ Finset.range (d - i.val + 1), f (i.val + t) := by
  let g : ℕ → M := fun k ↦ if i.val ≤ k then f k else 0
  have hg : (∑ k : Fin (d + 1), if i ≤ k then f k.val else 0) =
      ∑ k ∈ Finset.range (d + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (d + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i ≤ k
    · have hik' : i.val ≤ k.val := hik; simp [g, hik, hik']
    · have hik' : ¬ i.val ≤ k.val := hik; simp [g, hik, hik']
  have hid : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [hg, congr_arg Finset.range (show d + 1 = i.val + (d - i.val + 1) by omega),
    Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range i.val, g k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [g, not_le.mpr (Finset.mem_range.mp hk)]
  rw [h0, zero_add]; exact Finset.sum_congr rfl fun t _ ↦ by simp [g]

/-! ### 1. Brenti–Welker factorization matrices `A_{d+1}`, `A_{d+1}⁻¹`, `B_{d+1}`, and `H_F` -/

section Matrices

/-- Lower-triangular `(d + 1) × (d + 1)` signed binomial matrix `A_{d+1}` with `(i, j)`-entry
`(-1)^(i + j) * (d - j).choose (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def brentiWelkerAMatrix (R : Type*) [CommRing R] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    if j ≤ i then (-1 : R) ^ (i.val + j.val) * ((d - j.val).choose (i.val - j.val) : R) else 0

theorem brentiWelkerAMatrix_def (R : Type*) [CommRing R] (d : ℕ) : brentiWelkerAMatrix R d =
    Matrix.of fun i j ↦ if j ≤ i then
      (-1 : R) ^ (i.val + j.val) * ((d - j.val).choose (i.val - j.val) : R) else 0 := by rfl

@[simp, grind =]
theorem brentiWelkerAMatrix_apply (R : Type*) [CommRing R] (d : ℕ) (i j : Fin (d + 1)) :
    brentiWelkerAMatrix R d i j = if j ≤ i then
      (-1 : R) ^ (i.val + j.val) * ((d - j.val).choose (i.val - j.val) : R) else 0 := by rfl

@[simp]
theorem brentiWelkerAMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    (brentiWelkerAMatrix R d).map f = brentiWelkerAMatrix S d := by
  ext i j; by_cases h : j ≤ i <;> simp [h]

/-- Lower-triangular `(d + 1) × (d + 1)` unsigned binomial matrix `A_{d+1}⁻¹`. -/
def brentiWelkerAInvMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then ((d - j.val).choose (i.val - j.val) : R) else 0

theorem brentiWelkerAInvMatrix_def (R : Type*) [CommRing R] (d : ℕ) : brentiWelkerAInvMatrix R d =
    Matrix.of fun i j ↦ if j ≤ i then ((d - j.val).choose (i.val - j.val) : R) else 0 := by rfl

@[simp, grind =]
theorem brentiWelkerAInvMatrix_apply (R : Type*) [CommRing R] (d : ℕ) (i j : Fin (d + 1)) :
    brentiWelkerAInvMatrix R d i j =
      if j ≤ i then ((d - j.val).choose (i.val - j.val) : R) else 0 := by rfl

@[simp]
theorem brentiWelkerAInvMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    (brentiWelkerAInvMatrix R d).map f = brentiWelkerAInvMatrix S d := by
  ext i j; by_cases h : j ≤ i <;> simp [h]

private theorem sum_choose_mul_signed_choose (d : ℕ) {i k : ℕ} (hik : k ≤ i) :
    (∑ t ∈ Finset.range (i - k + 1), (((d - (k + t)).choose (i - (k + t)) : ℤ) *
      ((-1 : ℤ) ^ t * ((d - k).choose t : ℤ)))) = if i = k then 1 else 0 := by
  have hterm : ∀ t ∈ Finset.range (i - k + 1),
      (((d - (k + t)).choose (i - (k + t)) : ℤ) * ((-1 : ℤ) ^ t * ((d - k).choose t : ℤ))) =
        ((d - k).choose (i - k) : ℤ) * ((-1 : ℤ) ^ t * ((i - k).choose t : ℤ)) := by
    intro t ht
    have hmul := Nat.choose_mul (n := d - k) (k := i - k) (s := t)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    rw [show d - k - t = d - (k + t) by omega, show i - k - t = i - (k + t) by omega] at hmul
    have hmulZ : (((d - k).choose t : ℤ) * ((d - (k + t)).choose (i - (k + t)) : ℤ)) =
        ((d - k).choose (i - k) : ℤ) * ((i - k).choose t : ℤ) := by exact_mod_cast hmul.symm
    calc (((d - (k + t)).choose (i - (k + t)) : ℤ) * ((-1 : ℤ) ^ t * ((d - k).choose t : ℤ)))
        = (-1 : ℤ) ^ t * (((d - k).choose t : ℤ) * ((d - (k + t)).choose (i - (k + t)) : ℤ)) := by
          ring
      _ = ((d - k).choose (i - k) : ℤ) * ((-1 : ℤ) ^ t * ((i - k).choose t : ℤ)) := by
          rw [hmulZ]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  by_cases heq : i = k
  · subst heq; simp
  · simp [heq, show i - k ≠ 0 by omega]

private theorem brentiWelkerAInvMatrix_mul_int (d : ℕ) :
    brentiWelkerAInvMatrix ℤ d * brentiWelkerAMatrix ℤ d = 1 := by
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  let g : ℕ → ℤ := fun j ↦ if j ≤ i.val then ((d - j).choose (i.val - j) : ℤ) *
    ((-1 : ℤ) ^ (j + k.val) * ((d - k.val).choose (j - k.val) : ℤ)) else 0
  have hrew : (∑ j : Fin (d + 1), brentiWelkerAInvMatrix ℤ d i j * brentiWelkerAMatrix ℤ d j k) =
      ∑ j : Fin (d + 1), if k ≤ j then g j.val else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≤ i <;> by_cases hkj : k ≤ j
    · have hji' : j.val ≤ i.val := hji; simp [g, hji, hji', hkj]
    · simp [hkj]
    · have hji' : ¬ j.val ≤ i.val := hji; simp [g, hji, hji', hkj]
    · simp [hji, hkj]
  rw [hrew, sum_fin_ite_le d k g]
  by_cases hik : k.val ≤ i.val
  · have hid : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
    rw [show d - k.val + 1 = (i.val - k.val + 1) + (d - i.val) by omega, Finset.sum_range_add]
    have h2 : ∑ s ∈ Finset.range (d - i.val), g (k.val + ((i.val - k.val + 1) + s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        simp [g, show ¬ k.val + ((i.val - k.val + 1) + s) ≤ i.val by omega]
    rw [h2, add_zero, show (if i = k then (1 : ℤ) else 0) = if i.val = k.val then 1 else 0 by
      simp [Fin.ext_iff], ← sum_choose_mul_signed_choose d hik]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htle : k.val + t ≤ i.val := by have := Finset.mem_range.mp ht; omega
    have hpow : (-1 : ℤ) ^ (k.val + t + k.val) = (-1 : ℤ) ^ t := by
      rw [show k.val + t + k.val = 2 * k.val + t by omega, pow_add, pow_mul]; simp
    simp [g, htle, hpow]
  · have hne : i ≠ k := fun h ↦ hik (h ▸ le_rfl)
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [g, show ¬ k.val + t ≤ i.val by omega]

/-- `A_{d+1}⁻¹ * A_{d+1} = 1` over any commutative ring `R`. -/
@[simp]
theorem brentiWelkerAInvMatrix_mul (R : Type*) [CommRing R] (d : ℕ) :
    brentiWelkerAInvMatrix R d * brentiWelkerAMatrix R d = 1 := by
  have h := congr_arg (Int.castRingHom R).mapMatrix (brentiWelkerAInvMatrix_mul_int d)
  simp only [map_mul, map_one, RingHom.mapMatrix_apply, brentiWelkerAInvMatrix_map,
    brentiWelkerAMatrix_map] at h; exact h

/-- `A_{d+1} * A_{d+1}⁻¹ = 1` over any commutative ring `R`. -/
@[simp]
theorem brentiWelkerAMatrix_mul_inv (R : Type*) [CommRing R] (d : ℕ) :
    brentiWelkerAMatrix R d * brentiWelkerAInvMatrix R d = 1 :=
  mul_eq_one_comm.mpr (brentiWelkerAInvMatrix_mul R d)

@[simp]
theorem inv_brentiWelkerAMatrix (R : Type*) [CommRing R] (d : ℕ) :
    (brentiWelkerAMatrix R d)⁻¹ = brentiWelkerAInvMatrix R d :=
  Matrix.inv_eq_left_inv (brentiWelkerAInvMatrix_mul R d)

/-- Upper-triangular `(d + 1) × (d + 1)` Stirling matrix `B_{d+1}` with `(i, j)`-entry
`i! * S(j, i)`, where `S(j, i)` is the Stirling number of the second kind. -/
def brentiWelkerBMatrix (R : Type*) [Semiring R] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦ (i.val.factorial * Nat.stirlingSecond j.val i.val : R)

theorem brentiWelkerBMatrix_def (R : Type*) [Semiring R] (d : ℕ) : brentiWelkerBMatrix R d =
    Matrix.of fun i j ↦ (i.val.factorial * Nat.stirlingSecond j.val i.val : R) := by rfl

@[simp, grind =]
theorem brentiWelkerBMatrix_apply (R : Type*) [Semiring R] (d : ℕ) (i j : Fin (d + 1)) :
    brentiWelkerBMatrix R d i j = (i.val.factorial * Nat.stirlingSecond j.val i.val : R) := by rfl

theorem brentiWelkerBMatrix_apply_of_lt (R : Type*) [Semiring R] (d : ℕ) {i j : Fin (d + 1)}
    (h : j < i) : brentiWelkerBMatrix R d i j = 0 := by
  rw [brentiWelkerBMatrix_apply, Nat.stirlingSecond_eq_zero_of_lt h]; simp

theorem brentiWelkerBMatrix_apply_self (R : Type*) [Semiring R] (d : ℕ) (i : Fin (d + 1)) :
    brentiWelkerBMatrix R d i i = (i.val.factorial : R) := by simp [Nat.stirlingSecond_self]

/-- `brentiWelkerBMatrix` is upper-triangular. -/
theorem isUpperTriangular_brentiWelkerBMatrix (R : Type*) [Semiring R] (d : ℕ) :
    (brentiWelkerBMatrix R d).IsUpperTriangular :=
  fun _ _ hij ↦ brentiWelkerBMatrix_apply_of_lt R d hij

@[simp]
theorem brentiWelkerBMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (d : ℕ) :
    (brentiWelkerBMatrix R d).map f = brentiWelkerBMatrix S d := by ext i j; simp

/-- The determinant of `B_{d+1}` equals `∏_{i=0}^d i!`. -/
@[simp]
theorem det_brentiWelkerBMatrix (R : Type*) [CommRing R] (d : ℕ) :
    (brentiWelkerBMatrix R d).det = ∏ i : Fin (d + 1), (i.val.factorial : R) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_brentiWelkerBMatrix R d)]
  exact Finset.prod_congr rfl fun i _ ↦ brentiWelkerBMatrix_apply_self R d i

theorem isUnit_brentiWelkerBMatrix (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    IsUnit (brentiWelkerBMatrix K d) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_brentiWelkerBMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)

/-- Barycentric `h`-vector transformation matrix `H_F = A_{d+1} * B_{d+1} * A_{d+1}⁻¹` of size
`(d + 1) × (d + 1)`. -/
def barycentricHMatrix (R : Type*) [CommRing R] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  brentiWelkerAMatrix R d * brentiWelkerBMatrix R d * brentiWelkerAInvMatrix R d

theorem barycentricHMatrix_def (R : Type*) [CommRing R] (d : ℕ) : barycentricHMatrix R d =
    brentiWelkerAMatrix R d * brentiWelkerBMatrix R d * brentiWelkerAInvMatrix R d := by rfl

@[simp]
theorem barycentricHMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    (barycentricHMatrix R d).map f = barycentricHMatrix S d := by
  rw [barycentricHMatrix_def, ← f.mapMatrix_apply, map_mul, map_mul]
  simp [RingHom.mapMatrix_apply, barycentricHMatrix_def]

/-- The determinant of `H_F` equals `∏_{i=0}^d i!`. -/
@[simp]
theorem det_barycentricHMatrix (R : Type*) [CommRing R] (d : ℕ) :
    (barycentricHMatrix R d).det = ∏ i : Fin (d + 1), (i.val.factorial : R) := by
  rw [barycentricHMatrix_def, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    brentiWelkerAMatrix_mul_inv, Matrix.det_one, one_mul, det_brentiWelkerBMatrix]

theorem det_barycentricHMatrix_pos (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : ℕ) : 0 < (barycentricHMatrix K d).det := by
  rw [det_barycentricHMatrix]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos i.val)

theorem det_barycentricHMatrix_ne_zero (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    (barycentricHMatrix K d).det ≠ 0 := by
  rw [det_barycentricHMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)

theorem isUnit_barycentricHMatrix (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    IsUnit (barycentricHMatrix K d) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_barycentricHMatrix_ne_zero K d))

@[simp]
theorem inv_mul_barycentricHMatrix (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    (barycentricHMatrix K d)⁻¹ * barycentricHMatrix K d = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_barycentricHMatrix_ne_zero K d))

@[simp]
theorem barycentricHMatrix_mul_inv (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    barycentricHMatrix K d * (barycentricHMatrix K d)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_barycentricHMatrix_ne_zero K d))

/-- Compatibility of `H_F⁻¹` with `ℚ →+* ℝ`: every entry of `H_F⁻¹` is rational. -/
theorem map_inv_barycentricHMatrix_rat (d : ℕ) :
    ((barycentricHMatrix ℚ d)⁻¹).map (Rat.castHom ℝ) = (barycentricHMatrix ℝ d)⁻¹ := by
  symm; refine Matrix.inv_eq_left_inv ?_
  have h := congr_arg (Rat.castHom ℝ).mapMatrix (inv_mul_barycentricHMatrix ℚ d)
  simp only [map_mul, map_one, RingHom.mapMatrix_apply, barycentricHMatrix_map] at h; exact h

/-- Scalar binomial transformation `(1, x, …, x^d) * A_{d+1}` over `R`. -/
theorem sum_pow_mul_brentiWelkerAMatrix (R : Type*) [CommRing R] (d : ℕ) (x : R)
    (j : Fin (d + 1)) : ∑ i : Fin (d + 1), x ^ i.val * brentiWelkerAMatrix R d i j =
      x ^ j.val * (1 - x) ^ (d - j.val) := by
  let f : ℕ → R := fun i ↦
    x ^ i * ((-1 : R) ^ (i + j.val) * ((d - j.val).choose (i - j.val) : R))
  have hite : (∑ i : Fin (d + 1), x ^ i.val * brentiWelkerAMatrix R d i j) =
      ∑ i : Fin (d + 1), if j ≤ i then f i.val else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : j ≤ i <;> simp [f, h]
  rw [hite, sum_fin_ite_le d j f]
  have h2 : (∑ k ∈ Finset.range (d - j.val + 1), f (j.val + k)) =
      x ^ j.val * ∑ k ∈ Finset.range (d - j.val + 1),
        (-x) ^ k * (1 : R) ^ (d - j.val - k) * ((d - j.val).choose k : R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : R) ^ (j.val + k + j.val) = (-1 : R) ^ k := by
      rw [show j.val + k + j.val = 2 * j.val + k by omega, pow_add, pow_mul]; simp
    simp only [f]
    rw [hpow, Nat.add_sub_cancel_left, pow_add, one_pow, mul_one, neg_eq_neg_one_mul x, mul_pow]
    ring
  rw [h2, ← add_pow (-x) 1 (d - j.val)]; ring

/-- Real polynomial monomial-vector transformation `(1, X, …, X^d) * A_{d+1}` in `ℝ[X]`. -/
theorem sum_X_pow_mul_brentiWelkerAMatrix (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1), (Polynomial.X : ℝ[X]) ^ i.val * brentiWelkerAMatrix ℝ[X] d i j =
      Polynomial.X ^ j.val * (1 - Polynomial.X) ^ (d - j.val) :=
  sum_pow_mul_brentiWelkerAMatrix ℝ[X] d Polynomial.X j

end Matrices

/-! ### 2. Generating polynomials `P_j(x)` and auxiliary polynomials `f_i(x)` -/

section Polynomials

/-- Factored generating polynomial `P_j(x) ∈ ℝ[X]` of column `j` (`0 ≤ j ≤ d`) of `H_F⁻¹`. -/
noncomputable def inverseColGenPoly (d j : ℕ) : ℝ[X] :=
  Polynomial.C ((d.factorial : ℝ)⁻¹) *
    (∏ k ∈ Finset.Icc 1 (d - j - 1),
      (Polynomial.C (-(k : ℝ)) * Polynomial.X + Polynomial.C ((k : ℝ) + 1))) *
    (∏ k ∈ Finset.range j, (Polynomial.C ((k : ℝ) + 1) * Polynomial.X - Polynomial.C (k : ℝ)))

theorem inverseColGenPoly_def (d j : ℕ) : inverseColGenPoly d j =
    Polynomial.C ((d.factorial : ℝ)⁻¹) *
      (∏ k ∈ Finset.Icc 1 (d - j - 1),
        (Polynomial.C (-(k : ℝ)) * Polynomial.X + Polynomial.C ((k : ℝ) + 1))) *
      (∏ k ∈ Finset.range j,
        (Polynomial.C ((k : ℝ) + 1) * Polynomial.X - Polynomial.C (k : ℝ))) := by rfl

/-- Rational-coefficient generating polynomial `P_j(x) ∈ ℚ[X]` of column `j` of `H_F⁻¹`. -/
noncomputable def inverseColGenPolyRat (d j : ℕ) : ℚ[X] :=
  Polynomial.C ((d.factorial : ℚ)⁻¹) *
    (∏ k ∈ Finset.Icc 1 (d - j - 1),
      (Polynomial.C (-(k : ℚ)) * Polynomial.X + Polynomial.C ((k : ℚ) + 1))) *
    (∏ k ∈ Finset.range j, (Polynomial.C ((k : ℚ) + 1) * Polynomial.X - Polynomial.C (k : ℚ)))

theorem inverseColGenPolyRat_def (d j : ℕ) : inverseColGenPolyRat d j =
    Polynomial.C ((d.factorial : ℚ)⁻¹) *
      (∏ k ∈ Finset.Icc 1 (d - j - 1),
        (Polynomial.C (-(k : ℚ)) * Polynomial.X + Polynomial.C ((k : ℚ) + 1))) *
      (∏ k ∈ Finset.range j,
        (Polynomial.C ((k : ℚ) + 1) * Polynomial.X - Polynomial.C (k : ℚ))) := by rfl

@[simp]
theorem map_inverseColGenPolyRat (d j : ℕ) :
    (inverseColGenPolyRat d j).map (Rat.castHom ℝ) = inverseColGenPoly d j := by
  simp [inverseColGenPolyRat_def, inverseColGenPoly_def, Polynomial.map_prod]

@[simp, grind =]
theorem eval_inverseColGenPoly (d j : ℕ) (x : ℝ) : (inverseColGenPoly d j).eval x =
    (d.factorial : ℝ)⁻¹ * (∏ k ∈ Finset.Icc 1 (d - j - 1), (-(k : ℝ) * x + ((k : ℝ) + 1))) *
      (∏ k ∈ Finset.range j, (((k : ℝ) + 1) * x - (k : ℝ))) := by
  simp [inverseColGenPoly_def, Polynomial.eval_prod]

/-- Auxiliary polynomial `f_i(x) = (i!)⁻¹ * (1 - x)^{d - i} * ∏_{k=0}^{i-1} ((k + 1) x - k)`. -/
noncomputable def claimFPoly (d i : ℕ) : ℝ[X] :=
  Polynomial.C ((i.factorial : ℝ)⁻¹) * (1 - Polynomial.X) ^ (d - i) *
    ∏ k ∈ Finset.range i, (Polynomial.C ((k : ℝ) + 1) * Polynomial.X - Polynomial.C (k : ℝ))

theorem claimFPoly_def (d i : ℕ) : claimFPoly d i =
    Polynomial.C ((i.factorial : ℝ)⁻¹) * (1 - Polynomial.X) ^ (d - i) *
      ∏ k ∈ Finset.range i,
        (Polynomial.C ((k : ℝ) + 1) * Polynomial.X - Polynomial.C (k : ℝ)) := by rfl

@[simp, grind =]
theorem eval_claimFPoly (d i : ℕ) (x : ℝ) : (claimFPoly d i).eval x = (i.factorial : ℝ)⁻¹ *
    (1 - x) ^ (d - i) * ∏ k ∈ Finset.range i, (((k : ℝ) + 1) * x - (k : ℝ)) := by
  simp [claimFPoly_def, Polynomial.eval_prod]

private theorem prod_Icc_eq_prod_range_sub (d j : ℕ) :
    (∏ k ∈ Finset.Icc 1 (d - j - 1),
      (Polynomial.C (-(k : ℝ)) * Polynomial.X + Polynomial.C ((k : ℝ) + 1))) =
      ∏ k ∈ Finset.range (d - j),
        (Polynomial.C (-(k : ℝ)) * Polynomial.X + Polynomial.C ((k : ℝ) + 1)) := by
  by_cases h : d - j = 0
  · simp [h]
  · rw [show Finset.range (d - j) = insert 0 (Finset.Icc 1 (d - j - 1)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp)]; simp

private theorem natDegree_C_mul_X_add_C_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le) (by simp))

private theorem natDegree_prod_linear_add_le (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∏ k ∈ s, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k))).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.card_insert_of_notMem hks, add_comm s.card 1]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_mul_X_add_C_le _ _) ih)

private theorem natDegree_prod_linear_sub_le (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∏ k ∈ s, (Polynomial.C (a k) * Polynomial.X - Polynomial.C (b k))).natDegree ≤ s.card := by
  rw [Finset.prod_congr rfl fun k _ ↦ (by simp [sub_eq_add_neg] :
    Polynomial.C (a k) * Polynomial.X - Polynomial.C (b k) =
      Polynomial.C (a k) * Polynomial.X + Polynomial.C (-b k))]
  exact natDegree_prod_linear_add_le s a (fun k ↦ -b k)

/-- Every `inverseColGenPoly d j` (`j ≤ d`) has degree at most `d`. -/
theorem natDegree_inverseColGenPoly_le {d j : ℕ} (hj : j ≤ d) :
    (inverseColGenPoly d j).natDegree ≤ d := by
  rw [inverseColGenPoly_def, prod_Icc_eq_prod_range_sub, mul_assoc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  have h1 := natDegree_prod_linear_add_le (Finset.range (d - j)) (fun k ↦ -(k : ℝ)) (fun k ↦ k + 1)
  have h2 := natDegree_prod_linear_sub_le (Finset.range j) (fun k ↦ (k : ℝ) + 1) (fun k ↦ (k : ℝ))
  rw [Finset.card_range] at h1; rw [Finset.card_range] at h2; omega

/-- For `j < d`, `inverseColGenPoly d j` has degree at most `d - 1`. -/
theorem natDegree_inverseColGenPoly_le_pred {d j : ℕ} (hj : j < d) :
    (inverseColGenPoly d j).natDegree ≤ d - 1 := by
  rw [inverseColGenPoly_def, mul_assoc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  have h1 := natDegree_prod_linear_add_le (Finset.Icc 1 (d - j - 1)) (fun k ↦ -(k : ℝ))
    (fun k ↦ (k : ℝ) + 1)
  have h2 := natDegree_prod_linear_sub_le (Finset.range j) (fun k ↦ (k : ℝ) + 1) (fun k ↦ (k : ℝ))
  rw [Nat.card_Icc] at h1; rw [Finset.card_range] at h2; omega

/-- Every `claimFPoly d i` (`i ≤ d`) has degree at most `d`. -/
theorem natDegree_claimFPoly_le {d i : ℕ} (hi : i ≤ d) : (claimFPoly d i).natDegree ≤ d := by
  rw [claimFPoly_def, mul_assoc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  have h1 : ((1 - Polynomial.X : ℝ[X]) ^ (d - i)).natDegree ≤ d - i := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have hX : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
        simp [sub_eq_add_neg, add_comm]]
      exact natDegree_C_mul_X_add_C_le (-1) 1
    exact (Nat.mul_le_mul_left (d - i) hX).trans (by simp)
  have h2 := natDegree_prod_linear_sub_le (Finset.range i) (fun k ↦ (k : ℝ) + 1) (fun k ↦ (k : ℝ))
  rw [Finset.card_range] at h2; omega

private theorem ascPochhammer_eval_eq_prod_range (m : ℕ) (r : ℝ) :
    (ascPochhammer ℝ m).eval r = ∏ k ∈ Finset.range m, (r + (k : ℝ)) := by
  induction m with | zero => simp | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private theorem mul_pow_prod_eval_div_succ (m a : ℕ) :
    ((a : ℝ) + 1) ^ m *
        (∏ k ∈ Finset.range m, (((k : ℝ) + 1) * ((a : ℝ) / ((a : ℝ) + 1)) - (k : ℝ))) =
      (a.descFactorial m : ℝ) := by
  have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((a : ℝ) + 1) ^ m = ∏ _k ∈ Finset.range m, ((a : ℝ) + 1) by simp,
    ← Finset.prod_mul_distrib]
  have hcongr : (∏ k ∈ Finset.range m,
      (((a : ℝ) + 1) * (((k : ℝ) + 1) * ((a : ℝ) / ((a : ℝ) + 1)) - (k : ℝ)))) =
      ∏ k ∈ Finset.range m, ((a : ℝ) - (k : ℝ)) :=
    Finset.prod_congr rfl fun k _ ↦ by field_simp; ring
  rw [hcongr, ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

/-- Evaluation of `inverseColGenPoly d j` (`j ≤ d`) at `a / (a + 1)` (`a : ℕ`). -/
theorem eval_div_succ_inverseColGenPoly {d j : ℕ} (hj : j ≤ d) (a : ℕ) :
    (inverseColGenPoly d j).eval ((a : ℝ) / ((a : ℝ) + 1)) =
      ((a + (d - j)).choose d : ℝ) / ((a : ℝ) + 1) ^ d := by
  have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
  have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  rw [inverseColGenPoly_def, prod_Icc_eq_prod_range_sub]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X]
  rw [eq_div_iff (pow_ne_zero d ha1)]
  set P1 := ∏ k ∈ Finset.range (d - j), (-(k : ℝ) * ((a : ℝ) / ((a : ℝ) + 1)) + ((k : ℝ) + 1))
  set P2 := ∏ k ∈ Finset.range j, (((k : ℝ) + 1) * ((a : ℝ) / ((a : ℝ) + 1)) - (k : ℝ))
  have hp1 : ((a : ℝ) + 1) ^ (d - j) * P1 = (((a + 1).ascFactorial (d - j) : ℕ) : ℝ) := by
    simp only [P1]
    rw [show ((a : ℝ) + 1) ^ (d - j) = ∏ _k ∈ Finset.range (d - j), ((a : ℝ) + 1) by simp,
      ← Finset.prod_mul_distrib]
    have hcongr : (∏ k ∈ Finset.range (d - j),
        (((a : ℝ) + 1) * (-(k : ℝ) * ((a : ℝ) / ((a : ℝ) + 1)) + ((k : ℝ) + 1)))) =
        ∏ k ∈ Finset.range (d - j), (((a + 1 : ℕ) : ℝ) + (k : ℝ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; field_simp; ring
    rw [hcongr, ← ascPochhammer_eval_eq_prod_range, ascPochhammer_nat_eq_natCast_ascFactorial]
  have hcomb : (((a + 1).ascFactorial (d - j) : ℕ) : ℝ) * (a.descFactorial j : ℝ) =
      (d.factorial : ℝ) * ((a + (d - j)).choose d : ℝ) := by
    have hdesc := Nat.descFactorial_mul_descFactorial (k := d - j) (m := d) (n := a + (d - j))
      (Nat.sub_le d j)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hj] at hdesc
    exact_mod_cast (by rw [← Nat.add_descFactorial_eq_ascFactorial a (d - j), mul_comm, hdesc,
      Nat.descFactorial_eq_factorial_mul_choose] :
      (a + 1).ascFactorial (d - j) * a.descFactorial j = d.factorial * (a + (d - j)).choose d)
  have hpow : ((a : ℝ) + 1) ^ d = ((a : ℝ) + 1) ^ (d - j) * ((a : ℝ) + 1) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  calc (d.factorial : ℝ)⁻¹ * P1 * P2 * ((a : ℝ) + 1) ^ d
      = (d.factorial : ℝ)⁻¹ * ((((a : ℝ) + 1) ^ (d - j) * P1) * (((a : ℝ) + 1) ^ j * P2)) := by
        rw [hpow]; ring
    _ = ((a + (d - j)).choose d : ℝ) := by
        rw [hp1, mul_pow_prod_eval_div_succ j a, hcomb, inv_mul_cancel_left₀ hdf]

/-- Evaluation of `claimFPoly d i` (`i ≤ d`) at `a / (a + 1)` (`a : ℕ`). -/
theorem eval_div_succ_claimFPoly {d i : ℕ} (hi : i ≤ d) (a : ℕ) :
    (claimFPoly d i).eval ((a : ℝ) / ((a : ℝ) + 1)) =
      (a.choose i : ℝ) / ((a : ℝ) + 1) ^ d := by
  have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [eval_claimFPoly, eq_div_iff (pow_ne_zero d ha1)]
  set P := ∏ k ∈ Finset.range i, (((k : ℝ) + 1) * ((a : ℝ) / ((a : ℝ) + 1)) - (k : ℝ))
  set Q := (1 - (a : ℝ) / ((a : ℝ) + 1)) ^ (d - i)
  have hpow : ((a : ℝ) + 1) ^ d = ((a : ℝ) + 1) ^ (d - i) * ((a : ℝ) + 1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hp1 : Q * ((a : ℝ) + 1) ^ (d - i) = 1 := by
    rw [← mul_pow, show (1 - (a : ℝ) / ((a : ℝ) + 1)) * ((a : ℝ) + 1) = 1 by field_simp; ring,
      one_pow]
  have hchoose : (a.descFactorial i : ℝ) = (i.factorial : ℝ) * (a.choose i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a i
  calc (i.factorial : ℝ)⁻¹ * Q * P * ((a : ℝ) + 1) ^ d
      = (i.factorial : ℝ)⁻¹ * ((Q * ((a : ℝ) + 1) ^ (d - i)) * (((a : ℝ) + 1) ^ i * P)) := by
        rw [hpow]; ring
    _ = (a.choose i : ℝ) := by
        rw [hp1, one_mul, mul_pow_prod_eval_div_succ i a, hchoose, inv_mul_cancel_left₀ hif]

end Polynomials

/-! ### 3. Signed binomial transformation of `(P_0(x), …, P_d(x))` by `A_{d+1}` -/

section Claim38

private theorem alternating_sum_choose_mul_choose (i m a : ℕ) :
    (∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ t * (m.choose t : ℝ) * ((a + (m - t)).choose (i + m) : ℝ)) =
      (a.choose i : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let f : ℕ → ℕ → ℝ := fun t s ↦ (-1 : ℝ) ^ t * ((a + s).choose (i + m + 1) : ℝ)
    have hrew : (∑ t ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ t * ((m + 1).choose t : ℝ) * ((a + (m + 1 - t)).choose (i + (m + 1)) : ℝ)) =
        ∑ t ∈ Finset.range (m + 2), ((m + 1).choose t : ℝ) * f t (m + 1 - t) :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [f, ← add_assoc]; ring
    rw [hrew, Finset.sum_choose_succ_mul f m, ← Finset.sum_add_distrib, ← ih]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hR : (((a + (m - t) + 1).choose (i + m + 1) : ℕ) : ℝ) =
        ((a + (m - t)).choose (i + m) : ℝ) + ((a + (m - t)).choose (i + m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (a + (m - t)) (i + m)
    simp only [f, pow_succ, show a + (m + 1 - t) = a + (m - t) + 1 by omega, hR]; ring

/-- The map `a ↦ a / (a + 1)` (`ℕ → ℝ`) is strictly injective. -/
theorem eval_div_succ_inj : Function.Injective (fun a : ℕ ↦ (a : ℝ) / ((a : ℝ) + 1)) := by
  intro a b hab
  rw [div_eq_div_iff (by positivity) (by positivity)] at hab
  exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))

private theorem eq_of_natDegree_le_of_eval_eq_on_finset {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) {Z : Finset R}
    (hcard : Z.card = d + 1) (heval : ∀ x ∈ Z, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hroots : Z.val ⊆ (p - q).roots := fun x hx ↦ by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub,
      heval x (Finset.mem_def.mpr hx), sub_self]
  have hle := hcard.symm.le.trans ((Polynomial.card_le_degree_of_subset_roots hroots).trans
    ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq)))
  omega

/-- Pointwise evaluation of `(P_0(X), …, P_d(X)) * A_{d+1}` at `x = a / (a + 1)` (`a : ℕ`). -/
theorem eval_div_succ_sum_inverseColGenPoly_mul_brentiWelkerAMatrix (d : ℕ) (i : Fin (d + 1))
    (a : ℕ) : (∑ k : Fin (d + 1), inverseColGenPoly d k.val * brentiWelkerAMatrix ℝ[X] d k i).eval
      ((a : ℝ) / ((a : ℝ) + 1)) = (a.choose i.val : ℝ) / ((a : ℝ) + 1) ^ d := by
  have hid : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [Polynomial.eval_finsetSum]
  let f : ℕ → ℝ := fun k ↦ (inverseColGenPoly d k).eval ((a : ℝ) / ((a : ℝ) + 1)) *
    ((-1 : ℝ) ^ (k + i.val) * ((d - i.val).choose (k - i.val) : ℝ))
  have hite : (∑ k : Fin (d + 1), (inverseColGenPoly d k.val * brentiWelkerAMatrix ℝ[X] d k i).eval
      ((a : ℝ) / ((a : ℝ) + 1))) = ∑ k : Fin (d + 1), if i ≤ k then f k.val else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hik : i ≤ k <;> simp [f, hik]
  rw [hite, sum_fin_ite_le d i f, ← alternating_sum_choose_mul_choose i.val (d - i.val) a,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hkd : i.val + t ≤ d := by have := Finset.mem_range.mp ht; omega
  have hpow : (-1 : ℝ) ^ (i.val + t + i.val) = (-1 : ℝ) ^ t := by
    rw [show i.val + t + i.val = 2 * i.val + t by omega, pow_add, pow_mul]; simp
  simp only [f]
  rw [hpow, Nat.add_sub_cancel_left, eval_div_succ_inverseColGenPoly hkd a, div_eq_mul_inv,
    show d - (i.val + t) = d - i.val - t by omega, show i.val + (d - i.val) = d by omega]; ring

/-- **Signed binomial transformation of `(P_0(X), …, P_d(X))` by `A_{d+1}`**:
the `i`-th entry of `(P_0(X), …, P_d(X)) * A_{d+1}` equals `claimFPoly d i.val`. -/
theorem sum_inverseColGenPoly_mul_brentiWelkerAMatrix (d : ℕ) (i : Fin (d + 1)) :
    ∑ k : Fin (d + 1), inverseColGenPoly d k.val * brentiWelkerAMatrix ℝ[X] d k i =
      claimFPoly d i.val := by
  have hid : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  have hdegL : (∑ k : Fin (d + 1),
      inverseColGenPoly d k.val * brentiWelkerAMatrix ℝ[X] d k i).natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    rw [show brentiWelkerAMatrix ℝ[X] d k i = Polynomial.C (brentiWelkerAMatrix ℝ d k i) by
      rw [← brentiWelkerAMatrix_map Polynomial.C d]; rfl, mul_comm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_inverseColGenPoly_le (Nat.lt_succ_iff.mp k.isLt))
  let Z : Finset ℝ := (Finset.range (d + 1)).image (fun a : ℕ ↦ (a : ℝ) / ((a : ℝ) + 1))
  have hcard : Z.card = d + 1 := by
    rw [Finset.card_image_of_injective _ eval_div_succ_inj, Finset.card_range]
  refine eq_of_natDegree_le_of_eval_eq_on_finset hdegL (natDegree_claimFPoly_le hid) hcard
    fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  rw [eval_div_succ_sum_inverseColGenPoly_mul_brentiWelkerAMatrix, eval_div_succ_claimFPoly hid a]

/-- Vector-matrix form `(P_0(X), …, P_d(X)) * A_{d+1} = (f_0(X), …, f_d(X))` in `ℝ[X]`. -/
theorem vecMul_inverseColGenPoly_brentiWelkerAMatrix (d : ℕ) :
    Matrix.vecMul (fun k : Fin (d + 1) ↦ inverseColGenPoly d k.val)
        (brentiWelkerAMatrix ℝ[X] d) = fun i : Fin (d + 1) ↦ claimFPoly d i.val :=
  funext fun i ↦ sum_inverseColGenPoly_mul_brentiWelkerAMatrix d i

/-- Replacing `(A_{d+1})_{j, i}`'s sign `(-1)^(j + i)` by `(-1)^(d - j)` multiplies `f_i(X)` by
`(-1)^(d - i)`. -/
theorem sum_inverseColGenPoly_paper_sign_eq (d : ℕ) {i : ℕ} (hi : i ≤ d) :
    (∑ j ∈ Finset.Icc i d, inverseColGenPoly d j *
      ((-1 : ℝ[X]) ^ (d - j) * Polynomial.C (((d - i).choose (j - i) : ℝ)))) =
      (-1 : ℝ[X]) ^ (d - i) * claimFPoly d i := by
  let idx : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let f : ℕ → ℝ[X] := fun k ↦ (-1 : ℝ[X]) ^ (d - i) *
    (inverseColGenPoly d k * ((-1 : ℝ[X]) ^ (k + i) * Polynomial.C (((d - i).choose (k - i) : ℝ))))
  rw [← sum_inverseColGenPoly_mul_brentiWelkerAMatrix d idx, Finset.mul_sum]
  have hR : (∑ k : Fin (d + 1),
        (-1 : ℝ[X]) ^ (d - i) * (inverseColGenPoly d k.val * brentiWelkerAMatrix ℝ[X] d k idx)) =
      ∑ k : Fin (d + 1), if idx ≤ k then f k.val else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hik : idx ≤ k <;> simp [idx, f, hik]
  rw [hR, sum_fin_ite_le d idx f, show idx.val = i from rfl]
  have hIcc : Finset.Icc i d = (Finset.range (d - i + 1)).map (addLeftEmbedding i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun hj ↦ ⟨j - i, by omega, by omega⟩, fun ⟨t, ht, h⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htd : i + t ≤ d := by have := Finset.mem_range.mp ht; omega
  simp only [addLeftEmbedding_apply, f]
  rw [show (-1 : ℝ[X]) ^ (d - (i + t)) = (-1 : ℝ[X]) ^ (d - i) * (-1 : ℝ[X]) ^ (i + t + i) by
    rw [← pow_add, show (d - i) + (i + t + i) = 2 * (i + t) + (d - (i + t)) by omega,
      pow_add, pow_mul]; simp]; ring

/-- Whenever `d - i` is odd, the sum with `(-1)^(d - j)` is unequal to `f_i(X)` in `ℝ[X]`. -/
theorem sum_inverseColGenPoly_paper_sign_ne_of_odd {d i : ℕ} (hi : i ≤ d) (hodd : Odd (d - i)) :
    (∑ j ∈ Finset.Icc i d, inverseColGenPoly d j *
      ((-1 : ℝ[X]) ^ (d - j) * Polynomial.C (((d - i).choose (j - i) : ℝ)))) ≠ claimFPoly d i := by
  rw [sum_inverseColGenPoly_paper_sign_eq d hi, Odd.neg_one_pow hodd, neg_one_mul]
  intro heq; have heval := congr_arg (Polynomial.eval (2 : ℝ)) heq
  rw [Polynomial.eval_neg] at heval
  have hpos : (claimFPoly d i).eval 2 ≠ 0 := by
    rw [eval_claimFPoly]
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr i.factorial_ne_zero))
      (pow_ne_zero _ (by norm_num))) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    have := Nat.cast_nonneg (α := ℝ) k; linarith
  exact hpos (by linarith)

end Claim38

/-! ### 4. Stirling–Pochhammer identity, repaired second claim, and `d - 1` counterexamples -/

section Claim39

private theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer_int (j : ℕ) :
    (Polynomial.X : ℤ[X]) ^ j = ∑ i ∈ Finset.range (j + 1),
      Polynomial.C (Nat.stirlingSecond j i : ℤ) * descPochhammer ℤ i := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_)
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n j

/-- **Polynomial Stirling–Pochhammer identity**: over any commutative ring `R`,
`X^j = ∑_{i=0}^j S(j, i) * X(X - 1)⋯(X - i + 1)`. -/
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R : Type*) [CommRing R] (j : ℕ) :
    (Polynomial.X : R[X]) ^ j = ∑ i ∈ Finset.range (j + 1),
      Polynomial.C (Nat.stirlingSecond j i : R) * descPochhammer R i := by
  have h := congr_arg (Polynomial.map (Int.castRingHom R))
    (X_pow_eq_sum_stirlingSecond_mul_descPochhammer_int j)
  simpa [Polynomial.map_sum, descPochhammer_map] using h

private theorem sum_eval_claimFPoly_mul_stirlingSecond_of_ne_one {d j : ℕ} (hj : j ≤ d) {x : ℝ}
    (hx : 1 - x ≠ 0) : (∑ i ∈ Finset.range (d + 1),
      (claimFPoly d i).eval x * ((i.factorial : ℝ) * (Nat.stirlingSecond j i : ℝ))) =
      x ^ j * (1 - x) ^ (d - j) := by
  have hsub : (∑ i ∈ Finset.range (d + 1),
      (claimFPoly d i).eval x * ((i.factorial : ℝ) * (Nat.stirlingSecond j i : ℝ))) =
      ∑ i ∈ Finset.range (j + 1),
        (claimFPoly d i).eval x * ((i.factorial : ℝ) * (Nat.stirlingSecond j i : ℝ)) := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hj 1)) fun i _ hij ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt (show j < i by rw [Finset.mem_range] at hij; omega)]
  let y : ℝ := x / (1 - x)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (claimFPoly d i).eval x * ((i.factorial : ℝ) * (Nat.stirlingSecond j i : ℝ)) =
        (1 - x) ^ d * ((Nat.stirlingSecond j i : ℝ) * (descPochhammer ℝ i).eval y) := by
    intro i hi
    have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    set Py := (descPochhammer ℝ i).eval y
    have hprod : (∏ k ∈ Finset.range i, (((k : ℝ) + 1) * x - (k : ℝ))) = (1 - x) ^ i * Py := by
      have hcongr : (∏ k ∈ Finset.range i, (((k : ℝ) + 1) * x - (k : ℝ))) =
          ∏ k ∈ Finset.range i, ((1 - x) * (y - (k : ℝ))) :=
        Finset.prod_congr rfl fun k _ ↦ by simp only [y]; field_simp; ring
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← descPochhammer_eval_eq_prod_range]
    rw [eval_claimFPoly, hprod]
    calc (i.factorial : ℝ)⁻¹ * (1 - x) ^ (d - i) * ((1 - x) ^ i * Py) *
            ((i.factorial : ℝ) * (Nat.stirlingSecond j i : ℝ))
        = ((i.factorial : ℝ)⁻¹ * (i.factorial : ℝ)) * ((1 - x) ^ (d - i) * (1 - x) ^ i) *
            ((Nat.stirlingSecond j i : ℝ) * Py) := by ring
      _ = (1 - x) ^ d * ((Nat.stirlingSecond j i : ℝ) * Py) := by
          rw [inv_mul_cancel₀ hif, one_mul, ← pow_add, Nat.sub_add_cancel hid]
  rw [hsub, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpoch : ∑ i ∈ Finset.range (j + 1),
      (Nat.stirlingSecond j i : ℝ) * (descPochhammer ℝ i).eval y = y ^ j := by
    have h := congr_arg (Polynomial.eval y) (X_pow_eq_sum_stirlingSecond_mul_descPochhammer ℝ j)
    simpa [Polynomial.eval_finsetSum] using h.symm
  rw [hpoch, show (1 - x) ^ d = (1 - x) ^ j * (1 - x) ^ (d - j) by
    rw [← pow_add, Nat.add_sub_cancel' hj], mul_right_comm, ← mul_pow,
    show (1 - x) * y = x from mul_div_cancel₀ x hx]

/-- **Repaired Stirling combination of `f_0(X), …, f_d(X)`** (`0 ≤ i ≤ d`):
for all `j ≤ d`, `∑_{i=0}^d f_i(X) * (i! * S(j, i)) = X^j * (1 - X)^(d - j)` in `ℝ[X]`. -/
theorem sum_claimFPoly_mul_stirlingSecond {d j : ℕ} (hj : j ≤ d) :
    ∑ i ∈ Finset.range (d + 1),
        claimFPoly d i * Polynomial.C ((i.factorial * Nat.stirlingSecond j i : ℝ)) =
      Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) := by
  have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℝ)) :=
    fun a b h ↦ Nat.cast_injective (neg_inj.mp h)
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective hinj).mono ?_)
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  exact sum_eval_claimFPoly_mul_stirlingSecond_of_ne_one hj
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

/-- Matrix-entry form of `(f_0(X), …, f_d(X)) * B_{d+1}` in `ℝ[X]`. -/
theorem sum_claimFPoly_mul_brentiWelkerBMatrix (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1), claimFPoly d i.val * brentiWelkerBMatrix ℝ[X] d i j =
      Polynomial.X ^ j.val * (1 - Polynomial.X) ^ (d - j.val) := by
  rw [← sum_claimFPoly_mul_stirlingSecond (Nat.lt_succ_iff.mp j.isLt)]
  let g : ℕ → ℝ[X] := fun i ↦
    claimFPoly d i * Polynomial.C ((i.factorial * Nat.stirlingSecond j.val i : ℝ))
  rw [← Fin.sum_univ_eq_sum_range g (d + 1)]; exact Finset.sum_congr rfl fun i _ ↦ by simp [g]

/-- Counterexample at `x = 1` (`j = d`, `d ≥ 1`) to truncating the Stirling sum at `d - 1`. -/
theorem sum_range_d_claimFPoly_eval_one_ne {d : ℕ} (_hd : 1 ≤ d) :
    (∑ i ∈ Finset.range d,
        claimFPoly d i * Polynomial.C ((i.factorial * Nat.stirlingSecond d i : ℝ))).eval 1 ≠
      ((Polynomial.X : ℝ[X]) ^ d * (1 - Polynomial.X) ^ (d - d)).eval 1 := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_zero]
  · simp
  · intro i hi
    simp [eval_claimFPoly, zero_pow (show d - i ≠ 0 by have := Finset.mem_range.mp hi; omega)]

/-- Counterexample at `x = 2` (`j = d`, `d ≥ 1`, `1 - x = -1 ≠ 0`) to truncating at `d - 1`. -/
theorem sum_range_d_claimFPoly_eval_two_ne {d : ℕ} (_hd : 1 ≤ d) :
    (∑ i ∈ Finset.range d,
        claimFPoly d i * Polynomial.C ((i.factorial * Nat.stirlingSecond d i : ℝ))).eval 2 ≠
      ((Polynomial.X : ℝ[X]) ^ d * (1 - Polynomial.X) ^ (d - d)).eval 2 := by
  intro heq
  have hfull := congr_arg (Polynomial.eval (2 : ℝ))
    (sum_claimFPoly_mul_stirlingSecond (le_rfl : d ≤ d))
  rw [Finset.sum_range_succ, Polynomial.eval_add, heq] at hfull
  have hlast :
      0 < (claimFPoly d d * Polynomial.C ((d.factorial * Nat.stirlingSecond d d : ℝ))).eval 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_claimFPoly, Nat.sub_self, pow_zero,
      mul_one, Nat.stirlingSecond_self]
    have hdf : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
    have hp : 0 < ∏ k ∈ Finset.range d, (((k : ℝ) + 1) * 2 - (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ by have := Nat.cast_nonneg (α := ℝ) k; linarith
    positivity
  linarith

/-- **Polynomial counterexample to the `d - 1` upper summation limit** (`j = d`, `d ≥ 1`). -/
theorem sum_range_d_claimFPoly_mul_stirlingSecond_ne {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range d,
        claimFPoly d i * Polynomial.C ((i.factorial * Nat.stirlingSecond d i : ℝ)) ≠
      Polynomial.X ^ d * (1 - Polynomial.X) ^ (d - d) :=
  fun heq ↦ sum_range_d_claimFPoly_eval_one_ne hd (congr_arg (Polynomial.eval 1) heq)

end Claim39

/-! ### 5. Factored column generating polynomials of `H_F⁻¹` -/

section InverseGenerating

/-- Vector-matrix identity `(P_0(X), …, P_d(X)) * H_F = (1, X, …, X^d)` in `ℝ[X]`. -/
theorem vecMul_inverseColGenPoly_barycentricHMatrix (d : ℕ) :
    Matrix.vecMul (fun k : Fin (d + 1) ↦ inverseColGenPoly d k.val)
        (barycentricHMatrix ℝ[X] d) = fun i : Fin (d + 1) ↦ (Polynomial.X : ℝ[X]) ^ i.val := by
  have hmain : Matrix.vecMul (fun i : Fin (d + 1) ↦ (Polynomial.X : ℝ[X]) ^ i.val)
      (brentiWelkerAMatrix ℝ[X] d) = Matrix.vecMul (fun k : Fin (d + 1) ↦ inverseColGenPoly d k.val)
        (brentiWelkerAMatrix ℝ[X] d * brentiWelkerBMatrix ℝ[X] d) := by
    rw [← Matrix.vecMul_vecMul, vecMul_inverseColGenPoly_brentiWelkerAMatrix]
    exact funext fun j ↦ (sum_X_pow_mul_brentiWelkerAMatrix d j).trans
      (sum_claimFPoly_mul_brentiWelkerBMatrix d j).symm
  have h := congr_arg (fun v ↦ Matrix.vecMul v (brentiWelkerAInvMatrix ℝ[X] d)) hmain
  simpa only [Matrix.vecMul_vecMul, brentiWelkerAMatrix_mul_inv, Matrix.vecMul_one,
    barycentricHMatrix_def] using h.symm

/-- Entrywise form of `(P_0(X), …, P_d(X)) * H_F = (1, X, …, X^d)` in `ℝ[X]`. -/
theorem sum_inverseColGenPoly_mul_barycentricHMatrix (d : ℕ) (j : Fin (d + 1)) :
    ∑ k : Fin (d + 1), inverseColGenPoly d k.val * Polynomial.C (barycentricHMatrix ℝ d k j) =
      Polynomial.X ^ j.val := by
  rw [← congr_fun (vecMul_inverseColGenPoly_barycentricHMatrix d) j, Matrix.vecMul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← barycentricHMatrix_map Polynomial.C d]; rfl

/-- **Generating polynomial of column `j` of `H_F⁻¹` over `ℝ`**:
for every `0 ≤ j ≤ d`, `∑_{i=0}^d (H_F⁻¹)_{i, j} X^i = P_j(X)` in `ℝ[X]`. -/
theorem sum_inv_barycentricHMatrix_mul_X_pow (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1), Polynomial.C ((barycentricHMatrix ℝ d)⁻¹ i j) * Polynomial.X ^ i.val =
      inverseColGenPoly d j.val := by
  let invMap : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ[X] :=
    ((barycentricHMatrix ℝ d)⁻¹).map Polynomial.C
  have hmul : barycentricHMatrix ℝ[X] d * invMap = 1 := by
    have h := congr_arg (Polynomial.C : ℝ →+* ℝ[X]).mapMatrix (barycentricHMatrix_mul_inv ℝ d)
    simp only [map_mul, map_one, RingHom.mapMatrix_apply, barycentricHMatrix_map] at h; exact h
  have hvec := congr_arg (fun v ↦ Matrix.vecMul v invMap)
    (vecMul_inverseColGenPoly_barycentricHMatrix d)
  rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] at hvec
  rw [← congr_fun hvec.symm j, Matrix.vecMul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [invMap, Matrix.map_apply, mul_comm]

/-- **Real evaluation form of the column generating polynomial of `H_F⁻¹`**:
for every `0 ≤ j ≤ d` and `x ∈ ℝ`, `∑_{i=0}^d (H_F⁻¹)_{i, j} x^i = P_j(x)`. -/
theorem sum_inv_barycentricHMatrix_mul_pow (d : ℕ) (j : Fin (d + 1)) (x : ℝ) :
    ∑ i : Fin (d + 1), (barycentricHMatrix ℝ d)⁻¹ i j * x ^ i.val =
      (inverseColGenPoly d j.val).eval x := by
  have h := congr_arg (Polynomial.eval x) (sum_inv_barycentricHMatrix_mul_X_pow d j)
  rw [Polynomial.eval_finsetSum] at h
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] using h

private theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (d : ℕ) (c : Fin (d + 1) → R)
    (i : Fin (d + 1)) :
    (∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.val).coeff i.val = c i := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [show i.val ≠ k.val from fun h ↦ hki (Fin.ext h.symm)]
  · simp

/-- **Explicit matrix entries of `H_F⁻¹` via polynomial coefficients**:
for all `i, j : Fin (d + 1)`, `(H_F⁻¹)_{i, j}` equals `(inverseColGenPoly d j).coeff i`. -/
theorem inv_barycentricHMatrix_apply_eq_coeff (d : ℕ) (i j : Fin (d + 1)) :
    (barycentricHMatrix ℝ d)⁻¹ i j = (inverseColGenPoly d j.val).coeff i.val := by
  rw [← sum_inv_barycentricHMatrix_mul_X_pow d j, coeff_sum_C_mul_X_pow]

/-- Vanishing of the bottom row of `H_F⁻¹` outside the last column (`j < d`). -/
theorem inv_barycentricHMatrix_last_row_eq_zero {d : ℕ} {j : Fin (d + 1)} (hj : j.val < d) :
    (barycentricHMatrix ℝ d)⁻¹ ⟨d, Nat.lt_succ_self d⟩ j = 0 := by
  rw [inv_barycentricHMatrix_apply_eq_coeff]
  have hdeg := natDegree_inverseColGenPoly_le_pred hj
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (show (inverseColGenPoly d j.val).natDegree < d by
    omega)

/-- **Generating polynomial of column `j` of `H_F⁻¹` over `ℚ`**. -/
theorem sum_inv_barycentricHMatrix_rat_mul_X_pow (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1), Polynomial.C ((barycentricHMatrix ℚ d)⁻¹ i j) * Polynomial.X ^ i.val =
      inverseColGenPolyRat d j.val := by
  refine Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective ?_
  rw [map_inverseColGenPolyRat, ← sum_inv_barycentricHMatrix_mul_X_pow d j, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry :
      Rat.castHom ℝ ((barycentricHMatrix ℚ d)⁻¹ i j) = (barycentricHMatrix ℝ d)⁻¹ i j := by
    rw [← map_inv_barycentricHMatrix_rat d]; rfl
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hentry]

/-- Explicit matrix entries of `(barycentricHMatrix ℚ d)⁻¹` via coefficients of
`inverseColGenPolyRat d j`. -/
theorem inv_barycentricHMatrix_rat_apply_eq_coeff (d : ℕ) (i j : Fin (d + 1)) :
    (barycentricHMatrix ℚ d)⁻¹ i j = (inverseColGenPolyRat d j.val).coeff i.val := by
  rw [← sum_inv_barycentricHMatrix_rat_mul_X_pow d j, coeff_sum_C_mul_X_pow]

end InverseGenerating

end Papers.arxiv_2404_03500
