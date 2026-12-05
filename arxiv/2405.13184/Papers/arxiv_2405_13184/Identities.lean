module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13184.Defs
public import PaperLib.Algebra.LinearRecurrence.Companion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Companion Matrix Power and Summation Identities

This module formalizes the companion matrix power theorem, summation formulas, and spinor
range/recovery identities in *Generalized Tribonacci Hyperbolic Spinors* (`arXiv:2405.13184v1`):

1. **Companion matrix & Theorem `\ref{matrix}` (`main.tex:1142–1163`)**: defines the `3 × 3`
   generalized Tribonacci matrix `genTribMatrix`, identifies it with
   `(genTribRec r s t).companionMatrix.submatrix Fin.revPerm Fin.revPerm` (matching the reversed
   state ordering `[φ_{n+2}, φ_{n+1}, φ_n]`), derives its characteristic polynomial and determinant,
   and proves Theorem `\ref{matrix}` for **all** `n : ℕ` (generalizing the paper's `n > 0`) in
   both componentwise `Matrix (Fin 3) (Fin 3) (SplitComplex R)` `mulVec` form and lifted
   `Fin 3 → Fin 2 → SplitComplex R` spinor-tuple form.
2. **Summation formulas & Theorem `\ref{sum1}` (`main.tex:1167–1185`)**: proves all five finite
   summation formulas (general sum, even-index sum, odd-index sum, and both `s = 1` special cases)
   for **all** `m : ℕ` (generalizing `m > 0`) in both division-free `CommRing R` multiplication
   form and `[Field R]` division form (`denom⁻¹ • (...)`) under nonzero denominators.
3. **Spinor component recovery (`\eqref{xx}`, `main.tex:320–321`) and Section 3 linear-range
   properties (`main.tex:594`)**: proves quadratic recovery of `ψ 0 ^ 2` and `ψ 1 ^ 2` from
   `ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)` and `ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ)`, and constructs the restricted
   linear transformation `genTribTransform` on `genTribSubmodule`, proving injectivity and
   non-surjectivity (`not_mem_range_genTribTransform`, `not_mem_range_genTribSpinor`).

## Main declarations

* `Papers.arxiv_2405_13184.genTribMatrix`: `3 × 3` generalized Tribonacci companion matrix.
* `Papers.arxiv_2405_13184.genTribMatrix_eq_companionMatrix_submatrix`,
  `Papers.arxiv_2405_13184.genTribMatrix_pow_eq_companionMatrix_pow`: identification with
  `(genTribRec r s t).companionMatrix` and its powers via `Fin.revPerm`.
* `Papers.arxiv_2405_13184.charpoly_genTribMatrix`,
  `Papers.arxiv_2405_13184.det_genTribMatrix`: characteristic polynomial and determinant of
  `genTribMatrix`.
* `Papers.arxiv_2405_13184.spinorMatAction`: left action of `Matrix (Fin 3) (Fin 3) R` on
  triples of hyperbolic spinors `Fin 3 → Fin 2 → SplitComplex R`.
* `Papers.arxiv_2405_13184.genTribSpinor_matrix_pow_comp`,
  `Papers.arxiv_2405_13184.genTribSpinor_matrix_pow`: Theorem 3.12 in componentwise
  `mulVec` form and spinor-tuple form for all `n : ℕ`.
* `Papers.arxiv_2405_13184.sum_genTribSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_even_genTribSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_odd_genTribSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_even_genTribSpinor_mul_of_s_eq_one`,
  `Papers.arxiv_2405_13184.sum_odd_genTribSpinor_mul_of_s_eq_one`: division-free `CommRing`
  forms of all five identities in Theorem 3.13.
* `Papers.arxiv_2405_13184.sum_genTribSpinor`,
  `Papers.arxiv_2405_13184.sum_even_genTribSpinor`,
  `Papers.arxiv_2405_13184.sum_odd_genTribSpinor`,
  `Papers.arxiv_2405_13184.sum_even_genTribSpinor_of_s_eq_one`,
  `Papers.arxiv_2405_13184.sum_odd_genTribSpinor_of_s_eq_one`: `[Field R]` division forms of
  all five identities in Theorem 3.13.
* `Papers.arxiv_2405_13184.two_mul_spinor_sq_eq`,
  `Papers.arxiv_2405_13184.spinor_sq_eq_half_sigma`: quadratic recovery of `ψ 0 ^ 2` and
  `ψ 1 ^ 2` from eq. (2.6).
* `Papers.arxiv_2405_13184.genTribSubmodule`,
  `Papers.arxiv_2405_13184.genTribTransform`,
  `Papers.arxiv_2405_13184.genTribTransform_injective`,
  `Papers.arxiv_2405_13184.not_mem_range_genTribSpinor`: linearity, injectivity, and
  non-surjectivity of the Definition 3.1 transformation.

## Source correspondence

* Section 2.2 (`main.tex:320–321`, `\eqref{xx}`): `two_mul_spinor_sq_eq`,
  `spinor_sq_eq_half_sigma`.
* Section 3, Definition `\ref{generalized Tribonaccispinor}` (`main.tex:594`):
  `genTribSubmodule`, `genTribTransform`, `genTribTransform_injective`,
  `not_mem_range_genTribTransform`, `not_mem_range_genTribSpinor`.
* Section 3, Theorem `\ref{matrix}` (`main.tex:1142–1163`): `genTribMatrix`,
  `genTribSpinor_matrix_pow_comp`, `genTribSpinor_matrix_pow`.
* Section 3, Theorem `\ref{sum1}` (`main.tex:1167–1177`): `sum_genTribSpinor_mul`,
  `sum_even_genTribSpinor_mul`, `sum_odd_genTribSpinor_mul`, `sum_genTribSpinor`,
  `sum_even_genTribSpinor`, `sum_odd_genTribSpinor`.
* Section 3, Special Cases (`main.tex:1178–1185`): `sum_even_genTribSpinor_mul_of_s_eq_one`,
  `sum_odd_genTribSpinor_mul_of_s_eq_one`, `sum_even_genTribSpinor_of_s_eq_one`,
  `sum_odd_genTribSpinor_of_s_eq_one`.

## Formalization notes

The index assumptions `n > 0` in Theorem 3.12 and `m > 0` in Theorem 3.13 are strictly
generalized to all `n, m : ℕ`.
-/

public section

namespace Papers.arxiv_2405_13184

open Finset
open scoped Matrix QuadraticAlgebra

section CompanionMatrix

/-- The `3 × 3` generalized Tribonacci companion matrix `[[r, s, t], [1, 0, 0], [0, 1, 0]]`
from Theorem `\ref{matrix}` (`main.tex:1150–1154`). -/
def genTribMatrix {R : Type*} [Zero R] [One R] (r s t : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then r else if j = 1 then s else t)
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1
    else 0

/-- Definitional expansion of `genTribMatrix`. -/
theorem genTribMatrix_def {R : Type*} [Zero R] [One R] (r s t : R) :
    genTribMatrix r s t =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then r else if j = 1 then s else t)
        else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1
        else 0 := by rfl

/-- Coordinate evaluation of `genTribMatrix`. -/
@[simp, grind =]
theorem genTribMatrix_apply {R : Type*} [Zero R] [One R] (r s t : R) (i j : Fin 3) :
    genTribMatrix r s t i j =
      if i = 0 then (if j = 0 then r else if j = 1 then s else t)
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1
      else 0 := by rfl

/-- Mapping a ring homomorphism across `genTribMatrix r s t` maps the parameters `r, s, t`. -/
@[simp]
theorem map_genTribMatrix {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (r s t : R) :
    (genTribMatrix r s t).map f = genTribMatrix (f r) (f s) (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply]

/-- Action of `genTribMatrix r s t` on a 3-vector `![x, y, z]`. -/
@[simp]
theorem genTribMatrix_mulVec {R : Type*} [Semiring R] (r s t x y z : R) :
    genTribMatrix r s t *ᵥ ![x, y, z] = ![r * x + s * y + t * z, x, y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-- Reversal of the `Fin 3` coordinate ordering identifies `genTribMatrix r s t` with
`(genTribRec r s t).companionMatrix` conjugated by `Fin.revPerm`. -/
theorem genTribMatrix_eq_companionMatrix_submatrix {R : Type*} [CommRing R] (r s t : R) :
    genTribMatrix r s t =
      (genTribRec r s t).companionMatrix.submatrix
        (Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm))
        (Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm)) := by
  let e : Fin 3 ≃ Fin (genTribRec r s t).order :=
    Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm)
  change genTribMatrix r s t = (genTribRec r s t).companionMatrix.submatrix e e
  have he_val (x : Fin 3) :
      ((e x : Fin (genTribRec r s t).order) : ℕ) = 2 - (x : ℕ) := by
    fin_cases x <;> rfl
  have hcoeff (x : Fin 3) : (genTribRec r s t).coeffs (e x) = ![r, s, t] x := by
    fin_cases x <;> rfl
  ext i j
  rw [Matrix.submatrix_apply]
  fin_cases i
  · rw [LinearRecurrence.companionMatrix_apply_of_not_lt _
      (by rw [he_val, genTribRec_order]; decide), hcoeff]
    fin_cases j <;> rfl
  · rw [LinearRecurrence.companionMatrix_apply_of_lt _
      (by rw [he_val, genTribRec_order]; decide)]
    simp only [Fin.ext_iff, he_val]
    fin_cases j <;> simp
  · rw [LinearRecurrence.companionMatrix_apply_of_lt _
      (by rw [he_val, genTribRec_order]; decide)]
    simp only [Fin.ext_iff, he_val]
    fin_cases j <;> simp

/-- Powers of `genTribMatrix r s t` match reversed powers of
`(genTribRec r s t).companionMatrix`. -/
theorem genTribMatrix_pow_eq_companionMatrix_pow {R : Type*} [CommRing R] (r s t : R) (n : ℕ) :
    genTribMatrix r s t ^ n =
      ((genTribRec r s t).companionMatrix ^ n).submatrix
        (Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm))
        (Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm)) := by
  rw [genTribMatrix_eq_companionMatrix_submatrix]
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

/-- Characteristic polynomial of `genTribMatrix r s t`. -/
@[simp]
theorem charpoly_genTribMatrix {R : Type*} [CommRing R] (r s t : R) :
    (genTribMatrix r s t).charpoly = (genTribRec r s t).charPoly := by
  let e : Fin 3 ≃ Fin (genTribRec r s t).order :=
    Fin.revPerm.trans (finCongr (genTribRec_order r s t).symm)
  have hre : (genTribRec r s t).companionMatrix.submatrix e e =
      Matrix.reindex e.symm e.symm (genTribRec r s t).companionMatrix := by
    rw [Matrix.reindex_apply, Equiv.symm_symm]
  rw [genTribMatrix_eq_companionMatrix_submatrix]
  change ((genTribRec r s t).companionMatrix.submatrix e e).charpoly = _
  rw [hre, Matrix.charpoly_reindex, LinearRecurrence.charpoly_companionMatrix]

/-- Determinant of `genTribMatrix r s t` equals `t`. -/
@[simp]
theorem det_genTribMatrix {R : Type*} [CommRing R] (r s t : R) :
    (genTribMatrix r s t).det = t := by
  rw [genTribMatrix_eq_companionMatrix_submatrix, Matrix.det_submatrix_equiv_self,
    LinearRecurrence.det_companionMatrix, charPoly_genTribRec]
  simp [genTribRec_order]
  ring

/-- Left action of an `R`-matrix on a triple of hyperbolic spinors `Fin 3 → Fin 2 → SplitComplex R`,
defined entrywise by `(M • v) i = ∑ j, M i j • v j`. -/
def spinorMatAction {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → Fin 2 → SplitComplex R) : Fin 3 → Fin 2 → SplitComplex R :=
  fun i ↦ ∑ j : Fin 3, M i j • v j

/-- Definitional expansion of `spinorMatAction`. -/
theorem spinorMatAction_def {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → Fin 2 → SplitComplex R) :
    spinorMatAction M v = fun i ↦ ∑ j : Fin 3, M i j • v j := by rfl

/-- Coordinate evaluation of `spinorMatAction`. -/
@[simp, grind =]
theorem spinorMatAction_apply {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → Fin 2 → SplitComplex R) (i : Fin 3) :
    spinorMatAction M v i = ∑ j : Fin 3, M i j • v j := by rfl

/-- Identity matrix acts trivially under `spinorMatAction`. -/
@[simp]
theorem spinorMatAction_one {R : Type*} [CommRing R] (v : Fin 3 → Fin 2 → SplitComplex R) :
    spinorMatAction (1 : Matrix (Fin 3) (Fin 3) R) v = v := by
  funext i
  simp [spinorMatAction_apply, Matrix.one_apply]

/-- Multiplicativity of `spinorMatAction` under matrix multiplication. -/
theorem spinorMatAction_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → Fin 2 → SplitComplex R) :
    spinorMatAction (A * B) v = spinorMatAction A (spinorMatAction B v) := by
  funext i
  simp only [spinorMatAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Evaluation of `spinorMatAction` at spinor index `k : Fin 2` coincides with `Matrix.mulVec`
over `SplitComplex R`. -/
theorem spinorMatAction_apply_eval {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → Fin 2 → SplitComplex R) (i : Fin 3) (k : Fin 2) :
    spinorMatAction M v i k = (M.map (algebraMap R (SplitComplex R)) *ᵥ (fun j ↦ v j k)) i := by
  simp [spinorMatAction_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]

/-- Action of `genTribMatrix r s t` on a spinor triple `![x, y, z]`. -/
@[simp]
theorem spinorMatAction_genTribMatrix {R : Type*} [CommRing R] (r s t : R)
    (x y z : Fin 2 → SplitComplex R) :
    spinorMatAction (genTribMatrix r s t) ![x, y, z] = ![r • x + s • y + t • z, x, y] := by
  funext i
  fin_cases i <;> simp [spinorMatAction_apply, Fin.sum_univ_three, add_assoc]

/-- Companion matrix power formula for the scalar generalized Tribonacci sequence `genTribSeq`. -/
theorem genTribSeq_matrix_pow {R : Type*} [CommRing R] (r s t a b c : R) (n : ℕ) :
    genTribMatrix r s t ^ n *ᵥ
        ![genTribSeq r s t a b c 2, genTribSeq r s t a b c 1, genTribSeq r s t a b c 0] =
      ![genTribSeq r s t a b c (n + 2), genTribSeq r s t a b c (n + 1),
        genTribSeq r s t a b c n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, genTribMatrix_mulVec]
    simp only [Nat.add_assoc, show (1 : ℕ) + 2 = 3 by decide,
      show (1 : ℕ) + 1 = 2 by decide, Nat.add_right_comm n 1]
    congr 2
    exact (genTribSeq_add_three r s t a b c n).symm

/-- **Theorem (`\ref{matrix}`, componentwise `mulVec` form, `main.tex:1142–1163`)**:
for all `n : ℕ` (generalizing `n > 0`) and `k : Fin 2`, the `n`-th power of
`genTribMatrix r s t` pushed forward to `SplitComplex R` maps `![φ₂ k, φ₁ k, φ₀ k]` to
`![φ_{n+2} k, φ_{n+1} k, φ_n k]`. -/
theorem genTribSpinor_matrix_pow_comp {R : Type*} [CommRing R] (r s t a b c : R)
    (n : ℕ) (k : Fin 2) :
    ((genTribMatrix r s t).map (algebraMap R (SplitComplex R)) ^ n) *ᵥ
        ![genTribSpinor r s t a b c 2 k, genTribSpinor r s t a b c 1 k,
          genTribSpinor r s t a b c 0 k] =
      ![genTribSpinor r s t a b c (n + 2) k, genTribSpinor r s t a b c (n + 1) k,
        genTribSpinor r s t a b c n k] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, map_genTribMatrix, genTribMatrix_mulVec]
    have hrec := congrFun (genTribSpinor_add_three r s t a b c n) k
    simp only [Pi.add_apply, Pi.smul_apply] at hrec
    simp only [Algebra.smul_def] at hrec
    rw [← hrec]

/-- **Theorem (`\ref{matrix}`, spinor-tuple form, `main.tex:1142–1163`)**:
for all `n : ℕ` (generalizing `n > 0`), `genTribMatrix r s t ^ n` acts on
`![φ₂, φ₁, φ₀] : Fin 3 → Fin 2 → SplitComplex R` to yield `![φ_{n+2}, φ_{n+1}, φ_n]`. -/
theorem genTribSpinor_matrix_pow {R : Type*} [CommRing R] (r s t a b c : R) (n : ℕ) :
    spinorMatAction (genTribMatrix r s t ^ n)
        ![genTribSpinor r s t a b c 2, genTribSpinor r s t a b c 1,
          genTribSpinor r s t a b c 0] =
      ![genTribSpinor r s t a b c (n + 2), genTribSpinor r s t a b c (n + 1),
        genTribSpinor r s t a b c n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', spinorMatAction_mul, ih, spinorMatAction_genTribMatrix]
    have hrec := genTribSpinor_add_three r s t a b c n
    simp only [Nat.add_right_comm n 1]
    rw [← hrec]

end CompanionMatrix

section SummationFormulas

private lemma sum_module_general {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r s t : R) (u : ℕ → M)
    (hu : ∀ n : ℕ, u (n + 3) = r • u (n + 2) + s • u (n + 1) + t • u n) (m : ℕ) :
    (r + s + t - 1) • ∑ n ∈ range (m + 1), u n =
      u (m + 3) + (1 - r) • u (m + 2) + (1 - r - s) • u (m + 1) -
        u 2 + (r - 1) • u 1 + (r + s - 1) • u 0 := by
  induction m with
  | zero =>
    have h3 := hu 0
    simp only [zero_add, range_one, sum_singleton] at h3 ⊢
    rw [h3]
    module
  | succ m ih =>
    rw [sum_range_succ, smul_add, ih]
    have h4 := hu (m + 1)
    simp only [Nat.add_assoc] at h4 ⊢
    rw [h4]
    module

private lemma sum_module_even {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r s t : R) (u : ℕ → M)
    (hu : ∀ n : ℕ, u (n + 3) = r • u (n + 2) + s • u (n + 1) + t • u n) (m : ℕ) :
    ((r + s + t - 1) * (r - s + t + 1)) • ∑ n ∈ range (m + 1), u (2 * n) =
      (1 - s) • u (2 * m + 2) + (t + r * s) • u (2 * m + 1) +
        (t ^ 2 + r * t) • u (2 * m) + (s - 1) • u 2 + (-t - r * s) • u 1 +
        (r ^ 2 - s ^ 2 + r * t + 2 * s - 1) • u 0 := by
  induction m with
  | zero =>
    simp only [zero_add, Nat.mul_zero, range_one, sum_singleton]
    module
  | succ m ih =>
    rw [sum_range_succ, smul_add, ih]
    have h3 := hu (2 * m)
    have h4 := hu (2 * m + 1)
    rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega, h4,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, h3,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    module

private lemma sum_module_odd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r s t : R) (u : ℕ → M)
    (hu : ∀ n : ℕ, u (n + 3) = r • u (n + 2) + s • u (n + 1) + t • u n) (m : ℕ) :
    ((r - s + t + 1) * (r + s + t - 1)) • ∑ n ∈ range (m + 1), u (2 * n + 1) =
      (r + t) • u (2 * m + 2) + (s - s ^ 2 + t ^ 2 + r * t) • u (2 * m + 1) +
        (t - s * t) • u (2 * m) + (-r - t) • u 2 +
        (-1 + s + r ^ 2 + r * t) • u 1 + (-t + s * t) • u 0 := by
  induction m with
  | zero =>
    simp only [zero_add, Nat.mul_zero, range_one, sum_singleton]
    module
  | succ m ih =>
    rw [sum_range_succ, smul_add, ih]
    have h3 := hu (2 * m)
    have h4 := hu (2 * m + 1)
    rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega, h4,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, h3,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    module

private lemma sum_module_even_of_s_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r t : R) (u : ℕ → M)
    (hu : ∀ n : ℕ, u (n + 3) = r • u (n + 2) + (1 : R) • u (n + 1) + t • u n) (m : ℕ) :
    (r + t) • ∑ n ∈ range (m + 1), u (2 * n) =
      u (2 * m + 1) + t • u (2 * m) - u 1 + r • u 0 := by
  induction m with
  | zero =>
    simp only [zero_add, Nat.mul_zero, range_one, sum_singleton]
    module
  | succ m ih =>
    rw [sum_range_succ, smul_add, ih]
    have h3 := hu (2 * m)
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, h3,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    module

private lemma sum_module_odd_of_s_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r t : R) (u : ℕ → M)
    (hu : ∀ n : ℕ, u (n + 3) = r • u (n + 2) + (1 : R) • u (n + 1) + t • u n) (m : ℕ) :
    (r + t) • ∑ n ∈ range (m + 1), u (2 * n + 1) =
      u (2 * m + 2) + t • u (2 * m + 1) - u 2 + r • u 1 := by
  induction m with
  | zero =>
    simp only [zero_add, Nat.mul_zero, range_one, sum_singleton]
    module
  | succ m ih =>
    rw [sum_range_succ, smul_add, ih]
    have h4 := hu (2 * m + 1)
    rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega, h4,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    module

/-- **Theorem (`\ref{sum1}`, general sum, multiplication form, `main.tex:1171`)**:
`(r + s + t - 1) • ∑_{n=0}^m φ_n` expressed in terms of `φ_{m+3}, φ_{m+2}, φ_{m+1}, φ₂, φ₁, φ₀`
over any commutative ring `R` and any `m : ℕ`. -/
theorem sum_genTribSpinor_mul {R : Type*} [CommRing R] (r s t a b c : R) (m : ℕ) :
    (r + s + t - 1) • ∑ n ∈ range (m + 1), genTribSpinor r s t a b c n =
      genTribSpinor r s t a b c (m + 3) +
        (1 - r) • genTribSpinor r s t a b c (m + 2) +
        (1 - r - s) • genTribSpinor r s t a b c (m + 1) -
        genTribSpinor r s t a b c 2 +
        (r - 1) • genTribSpinor r s t a b c 1 +
        (r + s - 1) • genTribSpinor r s t a b c 0 :=
  sum_module_general r s t (genTribSpinor r s t a b c) (genTribSpinor_add_three r s t a b c) m

/-- **Theorem (`\ref{sum1}`, general sum, division form, `main.tex:1171`)**:
formula for `∑_{n=0}^m φ_n` over a field `R` assuming `r + s + t - 1 ≠ 0`. -/
theorem sum_genTribSpinor {R : Type*} [Field R] (r s t a b c : R)
    (hrst : r + s + t - 1 ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), genTribSpinor r s t a b c n =
      (r + s + t - 1)⁻¹ •
        (genTribSpinor r s t a b c (m + 3) +
          (1 - r) • genTribSpinor r s t a b c (m + 2) +
          (1 - r - s) • genTribSpinor r s t a b c (m + 1) -
          genTribSpinor r s t a b c 2 +
          (r - 1) • genTribSpinor r s t a b c 1 +
          (r + s - 1) • genTribSpinor r s t a b c 0) := by
  rw [← sum_genTribSpinor_mul, inv_smul_smul₀ hrst]

/-- **Theorem (`\ref{sum1}`, even-index sum, multiplication form, `main.tex:1172–1173`)**:
`((r + s + t - 1) * (r - s + t + 1)) • ∑_{n=0}^m φ_{2n}` over any commutative ring `R` and any
`m : ℕ`. -/
theorem sum_even_genTribSpinor_mul {R : Type*} [CommRing R] (r s t a b c : R) (m : ℕ) :
    ((r + s + t - 1) * (r - s + t + 1)) •
        ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n) =
      (1 - s) • genTribSpinor r s t a b c (2 * m + 2) +
        (t + r * s) • genTribSpinor r s t a b c (2 * m + 1) +
        (t ^ 2 + r * t) • genTribSpinor r s t a b c (2 * m) +
        (s - 1) • genTribSpinor r s t a b c 2 +
        (-t - r * s) • genTribSpinor r s t a b c 1 +
        (r ^ 2 - s ^ 2 + r * t + 2 * s - 1) • genTribSpinor r s t a b c 0 :=
  sum_module_even r s t (genTribSpinor r s t a b c) (genTribSpinor_add_three r s t a b c) m

/-- **Theorem (`\ref{sum1}`, even-index sum, division form, `main.tex:1172–1173`)**:
formula for `∑_{n=0}^m φ_{2n}` over a field `R` assuming `r + s + t - 1 ≠ 0` and
`r - s + t + 1 ≠ 0`. -/
theorem sum_even_genTribSpinor {R : Type*} [Field R] (r s t a b c : R)
    (hrst : r + s + t - 1 ≠ 0) (hrst' : r - s + t + 1 ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n) =
      ((r + s + t - 1) * (r - s + t + 1))⁻¹ •
        ((1 - s) • genTribSpinor r s t a b c (2 * m + 2) +
          (t + r * s) • genTribSpinor r s t a b c (2 * m + 1) +
          (t ^ 2 + r * t) • genTribSpinor r s t a b c (2 * m) +
          (s - 1) • genTribSpinor r s t a b c 2 +
          (-t - r * s) • genTribSpinor r s t a b c 1 +
          (r ^ 2 - s ^ 2 + r * t + 2 * s - 1) • genTribSpinor r s t a b c 0) := by
  rw [← sum_even_genTribSpinor_mul, inv_smul_smul₀ (mul_ne_zero hrst hrst')]

/-- **Theorem (`\ref{sum1}`, odd-index sum, multiplication form, `main.tex:1174`)**:
`((r - s + t + 1) * (r + s + t - 1)) • ∑_{n=0}^m φ_{2n+1}` over any commutative ring `R` and any
`m : ℕ`. -/
theorem sum_odd_genTribSpinor_mul {R : Type*} [CommRing R] (r s t a b c : R) (m : ℕ) :
    ((r - s + t + 1) * (r + s + t - 1)) •
        ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n + 1) =
      (r + t) • genTribSpinor r s t a b c (2 * m + 2) +
        (s - s ^ 2 + t ^ 2 + r * t) • genTribSpinor r s t a b c (2 * m + 1) +
        (t - s * t) • genTribSpinor r s t a b c (2 * m) +
        (-r - t) • genTribSpinor r s t a b c 2 +
        (-1 + s + r ^ 2 + r * t) • genTribSpinor r s t a b c 1 +
        (-t + s * t) • genTribSpinor r s t a b c 0 :=
  sum_module_odd r s t (genTribSpinor r s t a b c) (genTribSpinor_add_three r s t a b c) m

/-- **Theorem (`\ref{sum1}`, odd-index sum, division form, `main.tex:1174`)**:
formula for `∑_{n=0}^m φ_{2n+1}` over a field `R` assuming `r - s + t + 1 ≠ 0` and
`r + s + t - 1 ≠ 0`. -/
theorem sum_odd_genTribSpinor {R : Type*} [Field R] (r s t a b c : R)
    (hrst' : r - s + t + 1 ≠ 0) (hrst : r + s + t - 1 ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n + 1) =
      ((r - s + t + 1) * (r + s + t - 1))⁻¹ •
        ((r + t) • genTribSpinor r s t a b c (2 * m + 2) +
          (s - s ^ 2 + t ^ 2 + r * t) • genTribSpinor r s t a b c (2 * m + 1) +
          (t - s * t) • genTribSpinor r s t a b c (2 * m) +
          (-r - t) • genTribSpinor r s t a b c 2 +
          (-1 + s + r ^ 2 + r * t) • genTribSpinor r s t a b c 1 +
          (-t + s * t) • genTribSpinor r s t a b c 0) := by
  rw [← sum_odd_genTribSpinor_mul, inv_smul_smul₀ (mul_ne_zero hrst' hrst)]

/-- **Theorem (`\ref{sum1}`, `s = 1` even-index special case, multiplication form,
`main.tex:1181`)**: `(r + t) • ∑_{n=0}^m φ_{2n} = φ_{2m+1} + t • φ_{2m} - φ₁ + r • φ₀`. -/
theorem sum_even_genTribSpinor_mul_of_s_eq_one {R : Type*} [CommRing R] (r s t a b c : R)
    (hs : s = 1) (m : ℕ) :
    (r + t) • ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n) =
      genTribSpinor r s t a b c (2 * m + 1) + t • genTribSpinor r s t a b c (2 * m) -
        genTribSpinor r s t a b c 1 + r • genTribSpinor r s t a b c 0 := by
  subst hs
  exact sum_module_even_of_s_eq_one r t (genTribSpinor r 1 t a b c)
    (genTribSpinor_add_three r 1 t a b c) m

/-- **Theorem (`\ref{sum1}`, `s = 1` even-index special case, division form, `main.tex:1181`)**:
`∑_{n=0}^m φ_{2n} = (r + t)⁻¹ • (φ_{2m+1} + t • φ_{2m} - φ₁ + r • φ₀)` when `r + t ≠ 0`. -/
theorem sum_even_genTribSpinor_of_s_eq_one {R : Type*} [Field R] (r s t a b c : R)
    (hs : s = 1) (hrt : r + t ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n) =
      (r + t)⁻¹ •
        (genTribSpinor r s t a b c (2 * m + 1) + t • genTribSpinor r s t a b c (2 * m) -
          genTribSpinor r s t a b c 1 + r • genTribSpinor r s t a b c 0) := by
  rw [← sum_even_genTribSpinor_mul_of_s_eq_one r s t a b c hs m, inv_smul_smul₀ hrt]

/-- **Theorem (`\ref{sum1}`, `s = 1` odd-index special case, multiplication form,
`main.tex:1182`)**: `(r + t) • ∑_{n=0}^m φ_{2n+1} = φ_{2m+2} + t • φ_{2m+1} - φ₂ + r • φ₁`. -/
theorem sum_odd_genTribSpinor_mul_of_s_eq_one {R : Type*} [CommRing R] (r s t a b c : R)
    (hs : s = 1) (m : ℕ) :
    (r + t) • ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n + 1) =
      genTribSpinor r s t a b c (2 * m + 2) + t • genTribSpinor r s t a b c (2 * m + 1) -
        genTribSpinor r s t a b c 2 + r • genTribSpinor r s t a b c 1 := by
  subst hs
  exact sum_module_odd_of_s_eq_one r t (genTribSpinor r 1 t a b c)
    (genTribSpinor_add_three r 1 t a b c) m

/-- **Theorem (`\ref{sum1}`, `s = 1` odd-index special case, division form, `main.tex:1182`)**:
`∑_{n=0}^m φ_{2n+1} = (r + t)⁻¹ • (φ_{2m+2} + t • φ_{2m+1} - φ₂ + r • φ₁)` when `r + t ≠ 0`. -/
theorem sum_odd_genTribSpinor_of_s_eq_one {R : Type*} [Field R] (r s t a b c : R)
    (hs : s = 1) (hrt : r + t ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), genTribSpinor r s t a b c (2 * n + 1) =
      (r + t)⁻¹ •
        (genTribSpinor r s t a b c (2 * m + 2) + t • genTribSpinor r s t a b c (2 * m + 1) -
          genTribSpinor r s t a b c 2 + r • genTribSpinor r s t a b c 1) := by
  rw [← sum_odd_genTribSpinor_mul_of_s_eq_one r s t a b c hs m, inv_smul_smul₀ hrt]

end SummationFormulas

section SpinorRecoveryAndRange

variable {R : Type*}

/-- **Quadratic recovery identity (`\eqref{xx}`, `main.tex:320–321`)**:
`2 ψ₀² = ξ₀ + j ξ₁` and `2 ψ₁² = -ξ₀ + j ξ₁`, where `ξₖ = ψ ⬝ᵥ (spinorSigma k *ᵥ ψ)`. -/
theorem two_mul_spinor_sq_eq [CommRing R] (ψ : Fin 2 → SplitComplex R) :
    2 * ψ 0 ^ 2 = (ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) + hypJ * (ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ)) ∧
      2 * ψ 1 ^ 2 = -(ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) + hypJ * (ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ)) := by
  rcases dotProduct_spinorSigma_self ψ with ⟨h0, h1, _⟩
  refine ⟨?_, ?_⟩
  · rw [h0, h1, ← mul_assoc, hypJ_mul_hypJ, one_mul]
    ring
  · rw [h0, h1, ← mul_assoc, hypJ_mul_hypJ, one_mul]
    ring

/-- **Division form of `\eqref{xx}` (`main.tex:320–321`)**:
over any field `R` with `(2 : R) ≠ 0`, `ψ₀² = (ξ₀ + j ξ₁) / 2` and `ψ₁² = (-ξ₀ + j ξ₁) / 2`. -/
theorem spinor_sq_eq_half_sigma [Field R] (h2 : (2 : R) ≠ 0) (ψ : Fin 2 → SplitComplex R) :
    ψ 0 ^ 2 = algebraMap R (SplitComplex R) (2⁻¹ : R) *
        ((ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) + hypJ * (ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ))) ∧
      ψ 1 ^ 2 = algebraMap R (SplitComplex R) (2⁻¹ : R) *
        (-(ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) + hypJ * (ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ))) := by
  rcases two_mul_spinor_sq_eq ψ with ⟨h0, h1⟩
  have h2inv : algebraMap R (SplitComplex R) (2⁻¹ : R) * 2 = 1 := by
    rw [← map_ofNat (algebraMap R (SplitComplex R)) 2,
      ← map_mul, inv_mul_cancel₀ h2, map_one]
  refine ⟨?_, ?_⟩
  · rw [← h0, ← mul_assoc, h2inv, one_mul]
  · rw [← h1, ← mul_assoc, h2inv, one_mul]

/-- The `R`-submodule of split quaternions `q = q₀ + q₁ i + q₂ j + q₃ k` satisfying the
generalized Tribonacci linear constraint `q₃ = r q₂ + s q₁ + t q₀` (`main.tex:584–595`). -/
def genTribSubmodule [CommRing R] (r s t : R) : Submodule R (SplitQuaternion R) where
  carrier := {q | q.imK = r * q.imJ + s * q.imI + t * q.re}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.re_add] at hp hq ⊢
    rw [hp, hq]
    ring
  zero_mem' := by simp
  smul_mem' c {q} hq := by
    simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.re_smul] at hq ⊢
    rw [hq]
    ring

/-- Membership characterization for `genTribSubmodule`. -/
@[simp, grind =]
theorem mem_genTribSubmodule [CommRing R] (r s t : R) (q : SplitQuaternion R) :
    q ∈ genTribSubmodule r s t ↔ q.imK = r * q.imJ + s * q.imI + t * q.re :=
  Iff.rfl

/-- Every generalized Tribonacci split quaternion `genTribSplitQuat r s t a b c n` belongs to
`genTribSubmodule r s t`. -/
theorem genTribSplitQuat_mem_genTribSubmodule [CommRing R] (r s t a b c : R) (n : ℕ) :
    genTribSplitQuat r s t a b c n ∈ genTribSubmodule r s t := by
  rw [mem_genTribSubmodule]
  simpa using genTribSeq_add_three r s t a b c n

/-- Restriction of `splitQuatToSpinor` to `genTribSubmodule r s t` as an `R`-linear map into
`Fin 2 → SplitComplex R` (`main.tex:585–595`). -/
def genTribTransform [CommRing R] (r s t : R) :
    genTribSubmodule r s t →ₗ[R] (Fin 2 → SplitComplex R) :=
  splitQuatToSpinor.toLinearMap.comp (genTribSubmodule r s t).subtype

/-- Definitional expansion of `genTribTransform`. -/
theorem genTribTransform_def [CommRing R] (r s t : R) :
    genTribTransform r s t =
      splitQuatToSpinor.toLinearMap.comp (genTribSubmodule r s t).subtype := by rfl

/-- Evaluation formula for `genTribTransform`. -/
@[simp, grind =]
theorem genTribTransform_apply [CommRing R] (r s t : R) (q : genTribSubmodule r s t) :
    genTribTransform r s t q = splitQuatToSpinor q.1 := by rfl

/-- Injectivity of `genTribTransform` (`main.tex:594`: *"linear and one-to-one"*). -/
theorem genTribTransform_injective [CommRing R] (r s t : R) :
    Function.Injective (genTribTransform r s t) :=
  splitQuatToSpinor_injective.comp Subtype.coe_injective

/-- Every spinor in the image of `genTribTransform` satisfies the recurrence constraint
`(ψ 0).im = r * (ψ 1).im - s * (ψ 1).re + t * (ψ 0).re`. -/
theorem genTribTransform_constraint [CommRing R] (r s t : R) (q : genTribSubmodule r s t) :
    (genTribTransform r s t q 0).im =
      r * (genTribTransform r s t q 1).im - s * (genTribTransform r s t q 1).re +
        t * (genTribTransform r s t q 0).re := by
  have hq := (mem_genTribSubmodule r s t q.1).mp q.2
  simp only [genTribTransform_apply, splitQuatToSpinor_zero_comp,
    splitQuatToSpinor_one_comp]
  rw [hq]
  ring

/-- Non-surjectivity witness for `genTribTransform` over any nontrivial ring `R`
(`main.tex:594`: *"but not onto"*): `![⟨0, 1⟩, 0]` is never in the range. -/
theorem not_mem_range_genTribTransform [CommRing R] [Nontrivial R] (r s t : R) :
    (![⟨0, 1⟩, 0] : Fin 2 → SplitComplex R) ∉ Set.range (genTribTransform r s t) := by
  rintro ⟨q, hq⟩
  have hc := genTribTransform_constraint r s t q
  rw [hq] at hc
  simp at hc

/-- `genTribTransform` is not surjective onto `Fin 2 → SplitComplex R` whenever `R` is
nontrivial (`main.tex:594`). -/
theorem not_surjective_genTribTransform [CommRing R] [Nontrivial R] (r s t : R) :
    ¬ Function.Surjective (genTribTransform r s t) := fun hsurj ↦
  not_mem_range_genTribTransform r s t (hsurj ![⟨0, 1⟩, 0])

/-- Recurrence constraint satisfied by every generalized Tribonacci hyperbolic spinor `φ_n`:
`(φ_n 0).im = r * (φ_n 1).im - s * (φ_n 1).re + t * (φ_n 0).re`. -/
theorem genTribSpinor_constraint [CommRing R] (r s t a b c : R) (n : ℕ) :
    (genTribSpinor r s t a b c n 0).im =
      r * (genTribSpinor r s t a b c n 1).im - s * (genTribSpinor r s t a b c n 1).re +
        t * (genTribSpinor r s t a b c n 0).re := by
  simpa [genTribSpinor_def] using
    genTribTransform_constraint r s t
      ⟨genTribSplitQuat r s t a b c n,
        genTribSplitQuat_mem_genTribSubmodule r s t a b c n⟩

/-- Explicit non-surjectivity witness for `genTribSpinor` over any nontrivial commutative
ring `R` (`main.tex:594`): `![⟨0, 1⟩, 0]` is never attained. -/
theorem not_mem_range_genTribSpinor [CommRing R] [Nontrivial R] (r s t a b c : R) :
    (![⟨0, 1⟩, 0] : Fin 2 → SplitComplex R) ∉ Set.range (genTribSpinor r s t a b c) := by
  rintro ⟨n, hn⟩
  have hc := genTribSpinor_constraint r s t a b c n
  rw [hn] at hc
  simp at hc

/-- The sequence `genTribSpinor r s t a b c : ℕ → Fin 2 → SplitComplex R` is not surjective
whenever `R` is nontrivial (`main.tex:594`). -/
theorem not_surjective_genTribSpinor [CommRing R] [Nontrivial R] (r s t a b c : R) :
    ¬ Function.Surjective (genTribSpinor r s t a b c) := fun hsurj ↦
  not_mem_range_genTribSpinor r s t a b c (hsurj ![⟨0, 1⟩, 0])

end SpinorRecoveryAndRange

end Papers.arxiv_2405_13184
