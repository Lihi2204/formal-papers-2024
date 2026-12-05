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
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.Tactic.FinCases

/-!
# Determinantal Representations of Generalized Tribonacci Hyperbolic Spinors

This module formalizes the two determinantal formulas in Section 3 of
*Generalized Tribonacci Hyperbolic Spinors* (`arXiv:2405.13184v1`) under standard Lean axioms:

1. **First determinant theorem (`\ref{det}` / `\eqref{det1}`, `main.tex:1195–1211`)**:
   realizes the `(n + 1) × (n + 1)` Hessenberg-transpose matrix `genTribDet1Mat r s t a b c n k`
   over `SplitComplex R`, identifies it as the transpose of `Matrix.linearRecurrenceHessenberg`,
   and proves `(genTribDet1Mat r s t a b c n k).det = genTribSpinor r s t a b c n k` for every
   `n : ℕ` and `k : Fin 2` over any commutative ring `R`.
2. **Second determinant theorem (`\ref{det2thrm}` / `\eqref{det11}`, `main.tex:1234–1250`)**:
   defines `genTribDet2Mat r s t a b c tInv φ0Inv n k` over any commutative ring `R` and proves
   `(genTribDet2Mat r s t a b c tInv φ0Inv n k).det = genTribSpinor r s t a b c n k` for all
   `n : ℕ` whenever `algebraMap R (SplitComplex R) t * tInv = 1` and
   `genTribSpinor r s t a b c 0 k * φ0Inv = 1` (`det_genTribDet2Mat_of_mul_eq_one`), specializing
   to unit hypotheses `(ht : IsUnit t)` and `(hφ : IsUnit (genTribSpinor r s t a b c 0 k))`
   (`det_genTribDet2Mat`).
3. **Counterexample over `ℝ` (`not_det_genTribDet2Mat_of_ne_zero`)**: refutes the paper's
   weaker nonvanishing condition *"where denominators are not zero"* (`main.tex:1249`), showing
   that at `(r, s, t, a, b, c) = (0, 1, 2, 1, 2, 2)`, `n = 2`, `k = 1`, we have `t ≠ 0` and
   `φ₀ 1 = -2 + 2j ≠ 0`, yet `φ₀ 1` is a zero-divisor (`¬ IsUnit (φ₀ 1)`) and no choice of
   `φ0Inv : SplitComplex ℝ` makes the determinant equal `φ₂ 1`.

## Main declarations

* `Papers.arxiv_2405_13184.genTribDet1Mat`,
  `Papers.arxiv_2405_13184.genTribDet1Mat_eq_transpose_linearRecurrenceHessenberg`,
  `Papers.arxiv_2405_13184.det_genTribDet1Mat`: first `(n + 1) × (n + 1)` determinant identity.
* `Papers.arxiv_2405_13184.genTribDet2Mat`,
  `Papers.arxiv_2405_13184.det_genTribDet2Mat_of_mul_eq_one`,
  `Papers.arxiv_2405_13184.det_genTribDet2Mat`: second `(n + 1) × (n + 1)` determinant identity
  under ring-inverse / unit hypotheses.
* `Papers.arxiv_2405_13184.det_genTribDet2Mat_witness`: joint satisfiability witness over `ℝ`.
* `Papers.arxiv_2405_13184.not_det_genTribDet2Mat_of_ne_zero`: counterexample over `ℝ` to the
  unrepaired *"denominators are not zero"* hypothesis.

## Source correspondence

* Section 3, Theorem 3.14 / eq. (3.8) (`main.tex:1195–1211`): `genTribDet1Mat`,
  `genTribDet1Mat_eq_transpose_linearRecurrenceHessenberg`, `det_genTribDet1Mat`.
* Section 3, Theorem 3.15 / eq. (3.9) (`main.tex:1234–1250`):
  `genTribDet2Mat`, `det_genTribDet2Mat_of_mul_eq_one`, `det_genTribDet2Mat`,
  `not_det_genTribDet2Mat_of_ne_zero`.

## Formalization notes

* Theorem 3.15 (`main.tex:1234–1250`): states eq. (3.9) *"where denominators are not zero"*.
  Because `SplitComplex ℝ` contains nonzero zero-divisors, `φ₀ k ≠ 0` does not imply
  `IsUnit (φ₀ k)`; `not_det_genTribDet2Mat_of_ne_zero` refutes the literal nonvanishing form,
  and `det_genTribDet2Mat_of_mul_eq_one` / `det_genTribDet2Mat` provide the sharp unit repair.
-/

public section

namespace Papers.arxiv_2405_13184

open scoped Matrix

section FirstDeterminant

variable {R : Type*} [CommRing R]

/-- The `(n + 1) × (n + 1)` matrix in Theorem `\ref{det}` (`\eqref{det1}`, `main.tex:1198–1206`)
for the `k`-th component of `genTribSpinor r s t a b c`. -/
def genTribDet1Mat (r s t a b c : R) (n : ℕ) (k : Fin 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (SplitComplex R) :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) < 3 then
      if (j : ℕ) = 0 then genTribSpinor r s t a b c i k
      else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0
    else
      if (j : ℕ) + 2 = i then algebraMap R (SplitComplex R) t
      else if (j : ℕ) + 1 = i then algebraMap R (SplitComplex R) s
      else if (j : ℕ) = i then algebraMap R (SplitComplex R) r
      else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0

/-- Definitional expansion of `genTribDet1Mat`. -/
theorem genTribDet1Mat_def (r s t a b c : R) (n : ℕ) (k : Fin 2) :
    genTribDet1Mat r s t a b c n k =
      Matrix.of fun (i j : Fin (n + 1)) ↦
        if (i : ℕ) < 3 then
          if (j : ℕ) = 0 then genTribSpinor r s t a b c i k
          else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0
        else
          if (j : ℕ) + 2 = i then algebraMap R (SplitComplex R) t
          else if (j : ℕ) + 1 = i then algebraMap R (SplitComplex R) s
          else if (j : ℕ) = i then algebraMap R (SplitComplex R) r
          else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := by rfl

/-- Entrywise evaluation of `genTribDet1Mat`. -/
@[simp, grind =]
theorem genTribDet1Mat_apply (r s t a b c : R) {n : ℕ} (k : Fin 2) (i j : Fin (n + 1)) :
    genTribDet1Mat r s t a b c n k i j =
      if (i : ℕ) < 3 then
        if (j : ℕ) = 0 then genTribSpinor r s t a b c i k
        else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0
      else
        if (j : ℕ) + 2 = i then algebraMap R (SplitComplex R) t
        else if (j : ℕ) + 1 = i then algebraMap R (SplitComplex R) s
        else if (j : ℕ) = i then algebraMap R (SplitComplex R) r
        else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := by rfl

/-- `genTribDet1Mat` is the transpose of the order-3 `Matrix.linearRecurrenceHessenberg` matrix
associated with the `k`-th component of `genTribSpinor`. -/
theorem genTribDet1Mat_eq_transpose_linearRecurrenceHessenberg (r s t a b c : R)
    (n : ℕ) (k : Fin 2) :
    genTribDet1Mat r s t a b c n k =
      (Matrix.linearRecurrenceHessenberg 3 (fun j ↦ genTribSpinor r s t a b c j k)
        (fun _ j ↦ if h : j < 3 then algebraMap R (SplitComplex R) (![t, s, r] ⟨j, h⟩) else 0)
        (n + 1))ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  rw [genTribDet1Mat_apply, Matrix.transpose_apply, Matrix.linearRecurrenceHessenberg_apply]
  by_cases hi : (i : ℕ) < 3
  · simp [hi]
  · simp only [hi, ↓reduceIte, show (i : ℕ) + 1 - 3 = (i : ℕ) - 2 by omega]
    by_cases h2 : (j : ℕ) + 2 = i
    · have hle : (i : ℕ) - 2 ≤ j ∧ (j : ℕ) ≤ i := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      split_ifs with hlt
      · have hidx : (⟨(j : ℕ) - ((i : ℕ) - 2), hlt⟩ : Fin 3) = 0 := by ext; dsimp; omega
        rw [hidx]; simp
      · omega
    · by_cases h1 : (j : ℕ) + 1 = i
      · have hle : (i : ℕ) - 2 ≤ j ∧ (j : ℕ) ≤ i := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        split_ifs with hlt
        · have hidx : (⟨(j : ℕ) - ((i : ℕ) - 2), hlt⟩ : Fin 3) = 1 := by ext; dsimp; omega
          rw [hidx]; simp
        · omega
      · by_cases h0 : (j : ℕ) = i
        · have hle : (i : ℕ) - 2 ≤ j ∧ (j : ℕ) ≤ i := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
          split_ifs with hlt
          · have hidx : (⟨(j : ℕ) - ((i : ℕ) - 2), hlt⟩ : Fin 3) = 2 := by ext; dsimp; omega
            rw [hidx]; simp
          · omega
        · have hnle : ¬ ((i : ℕ) - 2 ≤ j ∧ (j : ℕ) ≤ i) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnle)]
          by_cases hs : (j : ℕ) = (i : ℕ) + 1
          · simp [hs, show ¬ ((i : ℕ) + 1 + 2 = i) by omega,
              show ¬ ((i : ℕ) + 1 + 1 = i) by omega]
          · simp [h2, h1, h0, hs]

/-- **Theorem `\ref{det}` (`\eqref{det1}`, `main.tex:1195–1211`)**:
for every `n : ℕ` and `k : Fin 2` over any commutative ring `R`,
`(genTribDet1Mat r s t a b c n k).det = genTribSpinor r s t a b c n k`. -/
theorem det_genTribDet1Mat (r s t a b c : R) (n : ℕ) (k : Fin 2) :
    (genTribDet1Mat r s t a b c n k).det = genTribSpinor r s t a b c n k := by
  rw [genTribDet1Mat_eq_transpose_linearRecurrenceHessenberg, Matrix.det_transpose]
  have hdet := Matrix.det_linearRecurrenceHessenberg_of_isSolution
    ((genTribRec r s t).map (algebraMap R (SplitComplex R)))
    (isSolution_genTribSpinor_comp r s t a b c k) (Nat.succ_pos n)
  have heq :
      Matrix.linearRecurrenceHessenberg
        ((genTribRec r s t).map (algebraMap R (SplitComplex R))).order
        (fun j ↦ genTribSpinor r s t a b c j k)
        (fun _ j ↦
          if h : j < ((genTribRec r s t).map (algebraMap R (SplitComplex R))).order then
            ((genTribRec r s t).map (algebraMap R (SplitComplex R))).coeffs ⟨j, h⟩
          else 0)
        (n + 1) =
      Matrix.linearRecurrenceHessenberg 3 (fun j ↦ genTribSpinor r s t a b c j k)
        (fun _ j ↦ if h : j < 3 then algebraMap R (SplitComplex R) (![t, s, r] ⟨j, h⟩) else 0)
        (n + 1) := rfl
  rw [heq] at hdet
  simpa using hdet

end FirstDeterminant

section SecondDeterminant

variable {R : Type*} [CommRing R]

/-- The `(n + 1) × (n + 1)` matrix in Theorem `\ref{det2thrm}` (`\eqref{det11}`,
`main.tex:1237–1246`), parameterized by explicit inverses `tInv φ0Inv : SplitComplex R` for
`algebraMap R (SplitComplex R) t` and `genTribSpinor r s t a b c 0 k`. -/
def genTribDet2Mat (r s t a b c : R) (tInv φ0Inv : SplitComplex R) (n : ℕ) (k : Fin 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (SplitComplex R) :=
  let r' := algebraMap R (SplitComplex R) r
  let s' := algebraMap R (SplitComplex R) s
  let t' := algebraMap R (SplitComplex R) t
  let φ := fun m ↦ genTribSpinor r s t a b c m k
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then φ 0 else if (j : ℕ) = 1 then 1 else 0
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then r' * φ 0 - φ 1 else if (j : ℕ) = 1 then r'
      else if (j : ℕ) = 2 then φ0Inv else 0
    else if (i : ℕ) = 2 then
      if (j : ℕ) = 1 then r' * φ 1 - φ 2 else if (j : ℕ) = 2 then r'
      else if (j : ℕ) = 3 then t' else 0
    else if (i : ℕ) = 3 then
      if (j : ℕ) = 1 then φ 0 else if (j : ℕ) = 2 then -s' * tInv
      else if (j : ℕ) = 3 then r' else if (j : ℕ) = 4 then t' else 0
    else
      if (j : ℕ) + 2 = i then tInv
      else if (j : ℕ) + 1 = i then -s' * tInv
      else if (j : ℕ) = i then r'
      else if (j : ℕ) = (i : ℕ) + 1 then t' else 0

/-- Definitional expansion of `genTribDet2Mat`. -/
theorem genTribDet2Mat_def (r s t a b c : R) (tInv φ0Inv : SplitComplex R) (n : ℕ) (k : Fin 2) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k =
      let r' := algebraMap R (SplitComplex R) r
      let s' := algebraMap R (SplitComplex R) s
      let t' := algebraMap R (SplitComplex R) t
      let φ := fun m ↦ genTribSpinor r s t a b c m k
      Matrix.of fun (i j : Fin (n + 1)) ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then φ 0 else if (j : ℕ) = 1 then 1 else 0
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then r' * φ 0 - φ 1 else if (j : ℕ) = 1 then r'
          else if (j : ℕ) = 2 then φ0Inv else 0
        else if (i : ℕ) = 2 then
          if (j : ℕ) = 1 then r' * φ 1 - φ 2 else if (j : ℕ) = 2 then r'
          else if (j : ℕ) = 3 then t' else 0
        else if (i : ℕ) = 3 then
          if (j : ℕ) = 1 then φ 0 else if (j : ℕ) = 2 then -s' * tInv
          else if (j : ℕ) = 3 then r' else if (j : ℕ) = 4 then t' else 0
        else
          if (j : ℕ) + 2 = i then tInv
          else if (j : ℕ) + 1 = i then -s' * tInv
          else if (j : ℕ) = i then r'
          else if (j : ℕ) = (i : ℕ) + 1 then t' else 0 := by rfl

/-- Entrywise evaluation of `genTribDet2Mat`. -/
@[simp, grind =]
theorem genTribDet2Mat_apply (r s t a b c : R) (tInv φ0Inv : SplitComplex R) {n : ℕ}
    (k : Fin 2) (i j : Fin (n + 1)) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then genTribSpinor r s t a b c 0 k else if (j : ℕ) = 1 then 1 else 0
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 0 then
          algebraMap R (SplitComplex R) r * genTribSpinor r s t a b c 0 k -
            genTribSpinor r s t a b c 1 k
        else if (j : ℕ) = 1 then algebraMap R (SplitComplex R) r
        else if (j : ℕ) = 2 then φ0Inv else 0
      else if (i : ℕ) = 2 then
        if (j : ℕ) = 1 then
          algebraMap R (SplitComplex R) r * genTribSpinor r s t a b c 1 k -
            genTribSpinor r s t a b c 2 k
        else if (j : ℕ) = 2 then algebraMap R (SplitComplex R) r
        else if (j : ℕ) = 3 then algebraMap R (SplitComplex R) t else 0
      else if (i : ℕ) = 3 then
        if (j : ℕ) = 1 then genTribSpinor r s t a b c 0 k
        else if (j : ℕ) = 2 then -algebraMap R (SplitComplex R) s * tInv
        else if (j : ℕ) = 3 then algebraMap R (SplitComplex R) r
        else if (j : ℕ) = 4 then algebraMap R (SplitComplex R) t else 0
      else
        if (j : ℕ) + 2 = i then tInv
        else if (j : ℕ) + 1 = i then -algebraMap R (SplitComplex R) s * tInv
        else if (j : ℕ) = i then algebraMap R (SplitComplex R) r
        else if (j : ℕ) = (i : ℕ) + 1 then algebraMap R (SplitComplex R) t else 0 := by rfl

private lemma genTribDet2Mat_row_zero (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)} (hi : (i : ℕ) = 0) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (j : ℕ) = 0 then genTribSpinor r s t a b c 0 k else if (j : ℕ) = 1 then 1 else 0 := by
  simp only [genTribDet2Mat_apply, hi, ↓reduceIte]

private lemma genTribDet2Mat_row_one (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)} (hi : (i : ℕ) = 1) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (j : ℕ) = 0 then
        algebraMap R (SplitComplex R) r * genTribSpinor r s t a b c 0 k -
          genTribSpinor r s t a b c 1 k
      else if (j : ℕ) = 1 then algebraMap R (SplitComplex R) r
      else if (j : ℕ) = 2 then φ0Inv else 0 := by
  simp only [genTribDet2Mat_apply, hi, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]

private lemma genTribDet2Mat_row_two (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)} (hi : (i : ℕ) = 2) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (j : ℕ) = 1 then
        algebraMap R (SplitComplex R) r * genTribSpinor r s t a b c 1 k -
          genTribSpinor r s t a b c 2 k
      else if (j : ℕ) = 2 then algebraMap R (SplitComplex R) r
      else if (j : ℕ) = 3 then algebraMap R (SplitComplex R) t else 0 := by
  simp only [genTribDet2Mat_apply, hi, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

private lemma genTribDet2Mat_row_three (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)} (hi : (i : ℕ) = 3) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (j : ℕ) = 1 then genTribSpinor r s t a b c 0 k
      else if (j : ℕ) = 2 then -algebraMap R (SplitComplex R) s * tInv
      else if (j : ℕ) = 3 then algebraMap R (SplitComplex R) r
      else if (j : ℕ) = 4 then algebraMap R (SplitComplex R) t else 0 := by
  simp only [genTribDet2Mat_apply, hi, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]

private lemma genTribDet2Mat_row_ge_four (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)} (hi : 4 ≤ (i : ℕ)) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j =
      if (j : ℕ) + 2 = i then tInv
      else if (j : ℕ) + 1 = i then -algebraMap R (SplitComplex R) s * tInv
      else if (j : ℕ) = i then algebraMap R (SplitComplex R) r
      else if (j : ℕ) = (i : ℕ) + 1 then algebraMap R (SplitComplex R) t else 0 := by
  simp only [genTribDet2Mat_apply, show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega,
    show (i : ℕ) ≠ 2 by omega, show (i : ℕ) ≠ 3 by omega, ↓reduceIte]

private lemma genTribDet2Mat_superdiag (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)}
    (hi : 2 ≤ (i : ℕ)) (hj : (j : ℕ) = (i : ℕ) + 1) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j = algebraMap R (SplitComplex R) t := by
  by_cases hi2 : (i : ℕ) = 2
  · rw [genTribDet2Mat_row_two r s t a b c tInv φ0Inv k hi2]
    simp [show (j : ℕ) = 3 by omega]
  · by_cases hi3 : (i : ℕ) = 3
    · rw [genTribDet2Mat_row_three r s t a b c tInv φ0Inv k hi3]
      simp [show (j : ℕ) = 4 by omega]
    · rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by omega), hj]
      simp [show ¬ ((i : ℕ) + 1 + 2 = i) by omega, show ¬ ((i : ℕ) + 1 + 1 = i) by omega]

private lemma genTribDet2Mat_eq_zero_of_succ_lt (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2) {i j : Fin (n + 1)}
    (hij : (i : ℕ) + 1 < j) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k i j = 0 := by
  by_cases hi0 : (i : ℕ) = 0
  · rw [genTribDet2Mat_row_zero r s t a b c tInv φ0Inv k hi0]
    simp [show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega]
  · by_cases hi1 : (i : ℕ) = 1
    · rw [genTribDet2Mat_row_one r s t a b c tInv φ0Inv k hi1]
      simp [show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega, show (j : ℕ) ≠ 2 by omega]
    · by_cases hi2 : (i : ℕ) = 2
      · rw [genTribDet2Mat_row_two r s t a b c tInv φ0Inv k hi2]
        simp [show (j : ℕ) ≠ 1 by omega, show (j : ℕ) ≠ 2 by omega, show (j : ℕ) ≠ 3 by omega]
      · by_cases hi3 : (i : ℕ) = 3
        · rw [genTribDet2Mat_row_three r s t a b c tInv φ0Inv k hi3]
          simp [show (j : ℕ) ≠ 1 by omega, show (j : ℕ) ≠ 2 by omega,
            show (j : ℕ) ≠ 3 by omega, show (j : ℕ) ≠ 4 by omega]
        · rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by omega)]
          simp [show (j : ℕ) + 2 ≠ i by omega, show (j : ℕ) + 1 ≠ i by omega,
            show (j : ℕ) ≠ i by omega, show (j : ℕ) ≠ (i : ℕ) + 1 by omega]

private theorem genTribSpinor_comp_add_three (r s t a b c : R) (k : Fin 2) (m : ℕ) :
    genTribSpinor r s t a b c (m + 3) k =
      algebraMap R (SplitComplex R) r * genTribSpinor r s t a b c (m + 2) k +
        algebraMap R (SplitComplex R) s * genTribSpinor r s t a b c (m + 1) k +
        algebraMap R (SplitComplex R) t * genTribSpinor r s t a b c m k := by
  have h := congrFun (genTribSpinor_add_three r s t a b c m) k
  simpa only [Pi.add_apply, Pi.smul_apply, Algebra.smul_def, Pi.mul_apply,
    Pi.algebraMap_apply] using h

private def det2Weight (r s t a b c : R) (tInv : SplitComplex R) (k : Fin 2) :
    ℕ → SplitComplex R
  | 0 => 1
  | 1 => -genTribSpinor r s t a b c 0 k
  | m + 2 =>
    (-1 : SplitComplex R) ^ (m + 2) * genTribSpinor r s t a b c 0 k *
      tInv ^ m * genTribSpinor r s t a b c (m + 1) k

private def det2Target (r s t a b c : R) (tInv : SplitComplex R) (k : Fin 2) :
    ℕ → SplitComplex R
  | 0 => genTribSpinor r s t a b c 0 k
  | 1 => -genTribSpinor r s t a b c 1 k
  | m + 2 =>
    (-1 : SplitComplex R) ^ (m + 2) * genTribSpinor r s t a b c 0 k *
      tInv ^ m * genTribSpinor r s t a b c (m + 2) k

private lemma sum_fin_eq_two {S : Type*} [AddCommMonoid S] {N : ℕ} (f : Fin N → S)
    {a b : Fin N} (hab : (a : ℕ) < b) (hz : ∀ j : Fin N, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin N, f j = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b})]
  · simp [Finset.sum_insert, Fin.ne_of_lt hab]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j hj.1 hj.2

private lemma sum_fin_eq_three {S : Type*} [AddCommMonoid S] {N : ℕ} (f : Fin N → S)
    {a b c : Fin N} (hab : (a : ℕ) < b) (hbc : (b : ℕ) < c)
    (hz : ∀ j : Fin N, j ≠ a → j ≠ b → j ≠ c → f j = 0) :
    ∑ j : Fin N, f j = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · simp [Finset.sum_insert, Fin.ne_of_lt hab, Fin.ne_of_lt (hab.trans hbc),
      Fin.ne_of_lt hbc, add_assoc]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j hj.1 hj.2.1 hj.2.2

private lemma sum_fin_eq_four {S : Type*} [AddCommMonoid S] {N : ℕ} (f : Fin N → S)
    {a b c d : Fin N} (hab : (a : ℕ) < b) (hbc : (b : ℕ) < c) (hcd : (c : ℕ) < d)
    (hz : ∀ j : Fin N, j ≠ a → j ≠ b → j ≠ c → j ≠ d → f j = 0) :
    ∑ j : Fin N, f j = f a + f b + f c + f d := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d})]
  · simp [Finset.sum_insert, Fin.ne_of_lt hab, Fin.ne_of_lt (hab.trans hbc),
      Fin.ne_of_lt ((hab.trans hbc).trans hcd), Fin.ne_of_lt hbc,
      Fin.ne_of_lt (hbc.trans hcd), Fin.ne_of_lt hcd, add_assoc]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2

private lemma genTribDet2Mat_mulVec_weight_zero (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) (n : ℕ) (k : Fin 2) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) 0 =
      if n = 0 then det2Target r s t a b c tInv k 0 else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hn : n = 0
  · subst hn; rw [Fin.sum_univ_one]; simp [det2Weight, det2Target]
  · rw [sum_fin_eq_two _ (a := (0 : Fin (n + 1))) (b := ⟨1, by omega⟩) (by simp)]
    · simp [hn, det2Weight]
    · intro j hj0 hj1
      have h0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h1 : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      simp [h0, h1]

private lemma genTribDet2Mat_mulVec_weight_one (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (hn : 1 ≤ n) (k : Fin 2)
    (hφ : genTribSpinor r s t a b c 0 k * φ0Inv = 1) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) ⟨1, by omega⟩ =
      if n = 1 then det2Target r s t a b c tInv k 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hn1 : n = 1
  · subst hn1; rw [Fin.sum_univ_two]; simp [det2Weight, det2Target]; ring
  · rw [sum_fin_eq_three _ (a := (0 : Fin (n + 1))) (b := ⟨1, by omega⟩)
      (c := ⟨2, by omega⟩) (by simp) (by simp)]
    · rw [genTribDet2Mat_row_one r s t a b c tInv φ0Inv k rfl,
        genTribDet2Mat_row_one r s t a b c tInv φ0Inv k rfl,
        genTribDet2Mat_row_one r s t a b c tInv φ0Inv k rfl]
      simp only [hn1, ↓reduceIte, Fin.val_zero, one_ne_zero, Nat.reduceEqDiff, det2Weight]
      linear_combination (genTribSpinor r s t a b c 1 k) * hφ
    · intro j hj0 hj1 hj2
      rw [genTribDet2Mat_row_one r s t a b c tInv φ0Inv k rfl]
      simp [show (j : ℕ) ≠ 0 from fun h ↦ hj0 (Fin.ext h),
        show (j : ℕ) ≠ 1 from fun h ↦ hj1 (Fin.ext h),
        show (j : ℕ) ≠ 2 from fun h ↦ hj2 (Fin.ext h)]

private lemma genTribDet2Mat_mulVec_weight_two (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (hn : 2 ≤ n) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) ⟨2, by omega⟩ =
      if n = 2 then det2Target r s t a b c tInv k 2 else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hn2 : n = 2
  · subst hn2; rw [Fin.sum_univ_three]; simp [det2Weight, det2Target]; ring
  · rw [sum_fin_eq_three _ (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩) (c := ⟨3, by omega⟩)
      (by simp) (by simp)]
    · rw [genTribDet2Mat_row_two r s t a b c tInv φ0Inv k rfl,
        genTribDet2Mat_row_two r s t a b c tInv φ0Inv k rfl,
        genTribDet2Mat_row_two r s t a b c tInv φ0Inv k rfl]
      simp only [hn2, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_one, det2Weight]
      linear_combination -(genTribSpinor r s t a b c 0 k * genTribSpinor r s t a b c 2 k) * ht
    · intro j hj1 hj2 hj3
      rw [genTribDet2Mat_row_two r s t a b c tInv φ0Inv k rfl]
      simp [show (j : ℕ) ≠ 1 from fun h ↦ hj1 (Fin.ext h),
        show (j : ℕ) ≠ 2 from fun h ↦ hj2 (Fin.ext h),
        show (j : ℕ) ≠ 3 from fun h ↦ hj3 (Fin.ext h)]

private lemma genTribDet2Mat_mulVec_weight_three_sum (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (hn : 3 ≤ n) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨1, by omega⟩ *
        det2Weight r s t a b c tInv k 1 +
      genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨2, by omega⟩ *
        det2Weight r s t a b c tInv k 2 +
      genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨3, by omega⟩ *
        det2Weight r s t a b c tInv k 3 =
      det2Target r s t a b c tInv k 3 := by
  have hrec := genTribSpinor_comp_add_three r s t a b c k 0
  rw [genTribDet2Mat_row_three r s t a b c tInv φ0Inv k rfl,
    genTribDet2Mat_row_three r s t a b c tInv φ0Inv k rfl,
    genTribDet2Mat_row_three r s t a b c tInv φ0Inv k rfl]
  simp only [Nat.reduceEqDiff, OfNat.ofNat_ne_one, ↓reduceIte, det2Weight, det2Target, zero_add]
  rw [hrec]
  linear_combination (genTribSpinor r s t a b c 0 k ^ 2) * ht

private lemma genTribDet2Mat_mulVec_weight_three (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (hn : 3 ≤ n) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) ⟨3, by omega⟩ =
      if n = 3 then det2Target r s t a b c tInv k 3 else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hn3 : n = 3
  · subst hn3
    rw [sum_fin_eq_three _ (a := (1 : Fin 4)) (b := (2 : Fin 4)) (c := (3 : Fin 4))
      (by simp) (by simp)]
    · simpa using genTribDet2Mat_mulVec_weight_three_sum r s t a b c tInv φ0Inv (le_refl 3) k ht
    · intro j hj1 hj2 hj3
      rw [genTribDet2Mat_row_three r s t a b c tInv φ0Inv k (i := ⟨3, by omega⟩) rfl]
      simp [show (j : ℕ) ≠ 1 from fun h ↦ hj1 (Fin.ext h),
        show (j : ℕ) ≠ 2 from fun h ↦ hj2 (Fin.ext h),
        show (j : ℕ) ≠ 3 from fun h ↦ hj3 (Fin.ext h), show (j : ℕ) ≠ 4 by omega]
  · rw [sum_fin_eq_four _ (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩) (c := ⟨3, by omega⟩)
      (d := ⟨4, by omega⟩) (by simp) (by simp) (by simp)]
    · have hsum3 := genTribDet2Mat_mulVec_weight_three_sum r s t a b c tInv φ0Inv hn k ht
      change genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨1, by omega⟩ *
          det2Weight r s t a b c tInv k 1 +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨2, by omega⟩ *
          det2Weight r s t a b c tInv k 2 +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨3, by omega⟩ *
          det2Weight r s t a b c tInv k 3 +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨3, by omega⟩ ⟨4, by omega⟩ *
          det2Weight r s t a b c tInv k 4 =
        if n = 3 then det2Target r s t a b c tInv k 3 else 0
      rw [hsum3, genTribDet2Mat_row_three r s t a b c tInv φ0Inv k rfl]
      simp only [hn3, ↓reduceIte, Nat.reduceEqDiff, det2Target, det2Weight]
      linear_combination (genTribSpinor r s t a b c 0 k * tInv * genTribSpinor r s t a b c 3 k) * ht
    · intro j hj1 hj2 hj3 hj4
      rw [genTribDet2Mat_row_three r s t a b c tInv φ0Inv k rfl]
      simp [show (j : ℕ) ≠ 1 from fun h ↦ hj1 (Fin.ext h),
        show (j : ℕ) ≠ 2 from fun h ↦ hj2 (Fin.ext h),
        show (j : ℕ) ≠ 3 from fun h ↦ hj3 (Fin.ext h),
        show (j : ℕ) ≠ 4 from fun h ↦ hj4 (Fin.ext h)]

private lemma genTribDet2Mat_mulVec_weight_ge_four_sum (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n m : ℕ} (hm : m + 4 ≤ n) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1) :
    genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 2, by omega⟩ *
        det2Weight r s t a b c tInv k (m + 2) +
      genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 3, by omega⟩ *
        det2Weight r s t a b c tInv k (m + 3) +
      genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 4, by omega⟩ *
        det2Weight r s t a b c tInv k (m + 4) =
      det2Target r s t a b c tInv k (m + 4) := by
  have hrec := genTribSpinor_comp_add_three r s t a b c k (m + 1)
  rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
    show m + 1 + 1 = m + 2 by omega] at hrec
  have hr2 : genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 2, by omega⟩ =
      tInv := by
    rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]; simp
  have hr3 : genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 3, by omega⟩ =
      -algebraMap R (SplitComplex R) s * tInv := by
    rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]; simp
  have hr4 : genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 4, by omega⟩ =
      algebraMap R (SplitComplex R) r := by
    rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]; simp
  rw [hr2, hr3, hr4]
  simp only [det2Weight, det2Target]
  rw [hrec]
  have hp2 : (-1 : SplitComplex R) ^ (m + 2) = (-1 : SplitComplex R) ^ (m + 4) := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add (-1 : SplitComplex R) (m + 2) 2,
      show (-1 : SplitComplex R) ^ 2 = 1 by ring, mul_one]
  have hp3 : (-1 : SplitComplex R) ^ (m + 3) = -((-1 : SplitComplex R) ^ (m + 4)) := by
    rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]; ring
  have ht1 : tInv ^ (m + 1) = tInv ^ m * tInv := pow_succ tInv m
  have ht2 : tInv ^ (m + 2) = tInv ^ m * tInv * tInv := by rw [pow_succ, pow_succ]
  rw [hp2, hp3, ht1, ht2]
  linear_combination
    -((-1 : SplitComplex R) ^ (m + 4) * genTribSpinor r s t a b c 0 k * tInv ^ m * tInv *
      genTribSpinor r s t a b c (m + 1) k) * ht

private lemma genTribDet2Mat_mulVec_weight_ge_four (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n m : ℕ} (hm : m + 4 ≤ n) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) ⟨m + 4, by omega⟩ =
      if n = m + 4 then det2Target r s t a b c tInv k (m + 4) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hnm : n = m + 4
  · subst hnm
    rw [sum_fin_eq_three _ (a := ⟨m + 2, by omega⟩) (b := ⟨m + 3, by omega⟩)
      (c := ⟨m + 4, by omega⟩) (by simp) (by simp)]
    · simpa using
        genTribDet2Mat_mulVec_weight_ge_four_sum r s t a b c tInv φ0Inv (le_refl (m + 4)) k ht
    · intro j hj2 hj3 hj4
      rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]
      simp [show (j : ℕ) ≠ m + 2 from fun h ↦ hj2 (Fin.ext h),
        show (j : ℕ) ≠ m + 3 from fun h ↦ hj3 (Fin.ext h),
        show (j : ℕ) ≠ m + 4 from fun h ↦ hj4 (Fin.ext h), show (j : ℕ) ≠ m + 5 by omega]
  · rw [sum_fin_eq_four _ (a := ⟨m + 2, by omega⟩) (b := ⟨m + 3, by omega⟩)
      (c := ⟨m + 4, by omega⟩) (d := ⟨m + 5, by omega⟩) (by simp) (by simp) (by simp)]
    · have hsum3 := genTribDet2Mat_mulVec_weight_ge_four_sum r s t a b c tInv φ0Inv hm k ht
      change genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 2, by omega⟩ *
          det2Weight r s t a b c tInv k (m + 2) +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 3, by omega⟩ *
          det2Weight r s t a b c tInv k (m + 3) +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 4, by omega⟩ *
          det2Weight r s t a b c tInv k (m + 4) +
        genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 5, by omega⟩ *
          det2Weight r s t a b c tInv k (m + 5) =
        if n = m + 4 then det2Target r s t a b c tInv k (m + 4) else 0
      have hr5 : genTribDet2Mat r s t a b c tInv φ0Inv n k ⟨m + 4, by omega⟩ ⟨m + 5, by omega⟩ =
          algebraMap R (SplitComplex R) t := by
        rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]; simp
      rw [hsum3, hr5]
      simp only [hnm, ↓reduceIte, det2Target, det2Weight]
      have hp5 : (-1 : SplitComplex R) ^ (m + 5) = -((-1 : SplitComplex R) ^ (m + 4)) := by
        rw [pow_succ]; ring
      have ht3 : tInv ^ (m + 3) = tInv ^ (m + 2) * tInv := pow_succ tInv (m + 2)
      rw [hp5, ht3]
      linear_combination
        -((-1 : SplitComplex R) ^ (m + 4) * genTribSpinor r s t a b c 0 k * tInv ^ (m + 2) *
          genTribSpinor r s t a b c (m + 4) k) * ht
    · intro j hj2 hj3 hj4 hj5
      rw [genTribDet2Mat_row_ge_four r s t a b c tInv φ0Inv k (by simp)]
      simp [show (j : ℕ) ≠ m + 2 from fun h ↦ hj2 (Fin.ext h),
        show (j : ℕ) ≠ m + 3 from fun h ↦ hj3 (Fin.ext h),
        show (j : ℕ) ≠ m + 4 from fun h ↦ hj4 (Fin.ext h),
        show (j : ℕ) ≠ m + 5 from fun h ↦ hj5 (Fin.ext h)]

private lemma genTribDet2Mat_mulVec_weight (r s t a b c : R)
    (tInv φ0Inv : SplitComplex R) {n : ℕ} (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1)
    (hφ : genTribSpinor r s t a b c 0 k * φ0Inv = 1) (i : Fin (n + 1)) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k *ᵥ
        fun j : Fin (n + 1) ↦ det2Weight r s t a b c tInv k j) i =
      if (i : ℕ) = n then det2Target r s t a b c tInv k n else 0 := by
  rcases i with ⟨iv, hiv⟩
  rcases eq_or_ne iv 0 with rfl | h0
  · have h := genTribDet2Mat_mulVec_weight_zero r s t a b c tInv φ0Inv n k
    by_cases hn : n = 0
    · subst hn; exact h
    · simpa [hn, eq_comm] using h
  · rcases eq_or_ne iv 1 with rfl | h1
    · have h := genTribDet2Mat_mulVec_weight_one r s t a b c tInv φ0Inv (n := n) (by omega) k hφ
      by_cases hn : n = 1
      · subst hn; exact h
      · simpa [hn, eq_comm] using h
    · rcases eq_or_ne iv 2 with rfl | h2
      · have h :=
          genTribDet2Mat_mulVec_weight_two r s t a b c tInv φ0Inv (n := n) (by omega) k ht
        by_cases hn : n = 2
        · subst hn; exact h
        · simpa [hn, eq_comm] using h
      · rcases eq_or_ne iv 3 with rfl | h3
        · have h :=
            genTribDet2Mat_mulVec_weight_three r s t a b c tInv φ0Inv (n := n) (by omega) k ht
          by_cases hn : n = 3
          · subst hn; exact h
          · simpa [hn, eq_comm] using h
        · obtain ⟨m, rfl⟩ : ∃ m, iv = m + 4 := ⟨iv - 4, by omega⟩
          have h := genTribDet2Mat_mulVec_weight_ge_four r s t a b c tInv φ0Inv
            (n := n) (m := m) (by omega) k ht
          by_cases hn : n = m + 4
          · subst hn; exact h
          · simpa [hn, eq_comm] using h

/-- **Theorem `\ref{det2thrm}` (`\eqref{det11}`, `main.tex:1234–1250`)**:
over any commutative ring `R`, for all `n : ℕ` and `k : Fin 2`, whenever
`algebraMap R (SplitComplex R) t * tInv = 1` and `genTribSpinor r s t a b c 0 k * φ0Inv = 1`,
`(genTribDet2Mat r s t a b c tInv φ0Inv n k).det = genTribSpinor r s t a b c n k`. -/
theorem det_genTribDet2Mat_of_mul_eq_one (r s t a b c : R) (tInv φ0Inv : SplitComplex R)
    (n : ℕ) (k : Fin 2)
    (ht : algebraMap R (SplitComplex R) t * tInv = 1)
    (hφ : genTribSpinor r s t a b c 0 k * φ0Inv = 1) :
    (genTribDet2Mat r s t a b c tInv φ0Inv n k).det = genTribSpinor r s t a b c n k := by
  let M := genTribDet2Mat r s t a b c tInv φ0Inv n k
  let w : Fin (n + 1) → SplitComplex R := fun j ↦ det2Weight r s t a b c tInv k j
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) (SplitComplex R) :=
    Matrix.of fun i j ↦ if (j : ℕ) = 0 then w i else if i = j then 1 else 0
  have hPtri : P.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hlt
    have hne : i ≠ j := Fin.ne_of_lt hlt
    simp [P, hj0, hne]
  have hPdet : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hPtri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      simp [P, w, det2Weight]
    · simp [P, hi]
  have hMP_zero : ∀ i j : Fin (n + 1), (j : ℕ) = 0 →
      (M * P) i j = if (i : ℕ) = n then det2Target r s t a b c tInv k n else 0 := by
    intro i j hj
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    have hmul : (M * P) i 0 = (M *ᵥ w) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [P]
    rw [hmul]
    exact genTribDet2Mat_mulVec_weight r s t a b c tInv φ0Inv k ht hφ i
  have hMP_succ : ∀ (i : Fin (n + 1)) (j : Fin n), (M * P) i j.succ = M i j.succ := by
    intro i j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single j.succ]
    · simp [P]
    · intro l _ hne
      simp [P, hne]
    · intro hmem
      exact absurd (Finset.mem_univ j.succ) hmem
  have hBtri :
      ((M * P).submatrix (Fin.last n).succAbove Fin.succ).IsLowerTriangular := by
    intro i j hij
    rw [Matrix.submatrix_apply, Fin.succAbove_last, hMP_succ]
    apply genTribDet2Mat_eq_zero_of_succ_lt
    have : (i : ℕ) < (j : ℕ) := hij
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hBdet : ((M * P).submatrix (Fin.last n).succAbove Fin.succ).det =
      ∏ i : Fin n, M i.castSucc i.succ := by
    rw [Matrix.det_of_isLowerTriangular _ hBtri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.submatrix_apply, Fin.succAbove_last, hMP_succ]
  have hexp : (M * P).det =
      (-1 : SplitComplex R) ^ n * det2Target r s t a b c tInv k n *
        ∏ i : Fin n, M i.castSucc i.succ := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last n)]
    · rw [Fin.val_last, hMP_zero (Fin.last n) 0 rfl, Fin.val_last,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hBdet]
    · intro i _ hne
      have hi : (i : ℕ) ≠ n := fun h ↦ hne (Fin.ext h)
      rw [hMP_zero i 0 rfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last n)) hmem
  rw [← mul_one M.det, ← hPdet, ← Matrix.det_mul, hexp]
  cases n with
  | zero =>
    simp [det2Target]
  | succ n' =>
    cases n' with
    | zero =>
      have h01 : M (0 : Fin 2) (1 : Fin 2) = 1 := by
        dsimp only [M]
        rw [genTribDet2Mat_row_zero r s t a b c tInv φ0Inv k rfl]
        simp
      rw [Fin.prod_univ_one]
      simp [det2Target, h01]
    | succ m =>
      have hprod : (∏ i : Fin (m + 2), M i.castSucc i.succ) =
          φ0Inv * (algebraMap R (SplitComplex R) t) ^ m := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hm0 : M 0 ⟨1, by omega⟩ = 1 := by
          dsimp only [M]
          rw [genTribDet2Mat_row_zero r s t a b c tInv φ0Inv k rfl]
          simp
        have hm1 : M ⟨1, by omega⟩ ⟨2, by omega⟩ = φ0Inv := by
          dsimp only [M]
          rw [genTribDet2Mat_row_one r s t a b c tInv φ0Inv k rfl]
          simp
        have hms : ∀ j : Fin m, M j.succ.succ.castSucc j.succ.succ.succ =
            algebraMap R (SplitComplex R) t := by
          intro j
          dsimp only [M]
          exact genTribDet2Mat_superdiag r s t a b c tInv φ0Inv k (by simp) (by simp)
        have hrest : (∏ j : Fin m, M j.succ.succ.castSucc j.succ.succ.succ) =
            (algebraMap R (SplitComplex R) t) ^ m := by
          simp_rw [hms]
          simp [Finset.prod_const]
        change M 0 ⟨1, by omega⟩ * (M ⟨1, by omega⟩ ⟨2, by omega⟩ *
            ∏ j : Fin m, M j.succ.succ.castSucc j.succ.succ.succ) =
          φ0Inv * algebraMap R (SplitComplex R) t ^ m
        rw [hm0, hm1, hrest, one_mul]
      rw [hprod]
      have htgt : det2Target r s t a b c tInv k (m + 2) =
          (-1 : SplitComplex R) ^ (m + 2) * genTribSpinor r s t a b c 0 k * tInv ^ m *
            genTribSpinor r s t a b c (m + 2) k := rfl
      rw [htgt]
      calc
        (-1 : SplitComplex R) ^ (m + 2) *
            ((-1 : SplitComplex R) ^ (m + 2) * genTribSpinor r s t a b c 0 k * tInv ^ m *
              genTribSpinor r s t a b c (m + 2) k) *
            (φ0Inv * algebraMap R (SplitComplex R) t ^ m)
          = ((-1 : SplitComplex R) * (-1)) ^ (m + 2) *
              (genTribSpinor r s t a b c 0 k * φ0Inv) *
              (algebraMap R (SplitComplex R) t * tInv) ^ m *
              genTribSpinor r s t a b c (m + 2) k := by
              rw [mul_pow, mul_pow]; ring
        _ = genTribSpinor r s t a b c (m + 2) k := by
            rw [neg_one_mul, neg_neg, one_pow, hφ, ht, one_pow, one_mul, one_mul, one_mul]

/-- **Theorem `\ref{det2thrm}` (`\eqref{det11}`, `main.tex:1234–1250`, unit form)**:
for all `n : ℕ` and `k : Fin 2` over any commutative ring `R`, whenever `t` is a unit in `R`
and `genTribSpinor r s t a b c 0 k` is a unit in `SplitComplex R`,
`(genTribDet2Mat ...).det = genTribSpinor r s t a b c n k`. -/
theorem det_genTribDet2Mat (r s t a b c : R) (n : ℕ) (k : Fin 2)
    (ht : IsUnit t) (hφ : IsUnit (genTribSpinor r s t a b c 0 k)) :
    (genTribDet2Mat r s t a b c (ht.map (algebraMap R (SplitComplex R))).unit⁻¹.val
        hφ.unit⁻¹.val n k).det =
      genTribSpinor r s t a b c n k :=
  det_genTribDet2Mat_of_mul_eq_one r s t a b c
    (ht.map (algebraMap R (SplitComplex R))).unit⁻¹.val hφ.unit⁻¹.val n k
    (ht.map (algebraMap R (SplitComplex R))).mul_val_inv hφ.mul_val_inv

/-- Joint non-vacuity witness over `ℝ` for `det_genTribDet2Mat`: at `(1, 1, 1, 1, 1, 1)` and
`k = 0`, both `t = 1` and `φ₀ 0 = 1 + 3j` are units. -/
theorem det_genTribDet2Mat_witness :
    ∃ (ht : IsUnit (1 : ℝ)) (hφ : IsUnit (genTribSpinor (1 : ℝ) 1 1 1 1 1 0 0)),
      ∀ n : ℕ,
        (genTribDet2Mat (1 : ℝ) 1 1 1 1 1 (ht.map (algebraMap ℝ (SplitComplex ℝ))).unit⁻¹.val
            hφ.unit⁻¹.val n 0).det =
          genTribSpinor (1 : ℝ) 1 1 1 1 1 n 0 := by
  have ht : IsUnit (1 : ℝ) := isUnit_one
  have hφ0 : genTribSpinor (1 : ℝ) 1 1 1 1 1 0 0 = ⟨1, 3⟩ := by
    rw [genTribSpinor_zero]
    ext <;> norm_num
  have hφ : IsUnit (genTribSpinor (1 : ℝ) 1 1 1 1 1 0 0) := by
    rw [hφ0, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
    norm_num
  exact ⟨ht, hφ, fun n ↦ det_genTribDet2Mat 1 1 1 1 1 1 n 0 ht hφ⟩

/-- **Counterexample to the nonvanishing hypothesis of Theorem `\ref{det2thrm}`
(`main.tex:1249`)**: over `ℝ`, at `(r, s, t, a, b, c) = (0, 1, 2, 1, 2, 2)`, `n = 2`, `k = 1`,
we have `t = 2 ≠ 0` and `φ₀ 1 = -2 + 2j ≠ 0`, yet `¬ IsUnit (φ₀ 1)` and for every
`φ0Inv : SplitComplex ℝ`, the `(3 × 3)` determinant in `\eqref{det11}` differs from `φ₂ 1`. -/
theorem not_det_genTribDet2Mat_of_ne_zero :
    (2 : ℝ) ≠ 0 ∧
      genTribSpinor (0 : ℝ) 1 2 1 2 2 0 1 ≠ 0 ∧
      ¬ IsUnit (genTribSpinor (0 : ℝ) 1 2 1 2 2 0 1) ∧
      ∀ φ0Inv : SplitComplex ℝ,
        (genTribDet2Mat (0 : ℝ) 1 2 1 2 2
          (algebraMap ℝ (SplitComplex ℝ) (1 / 2)) φ0Inv 2 1).det ≠
          genTribSpinor (0 : ℝ) 1 2 1 2 2 2 1 := by
  have hφ0 : genTribSpinor (0 : ℝ) 1 2 1 2 2 0 1 = ⟨-2, 2⟩ := by
    rw [genTribSpinor_zero]
    ext <;> norm_num
  have hφ2 : genTribSpinor (0 : ℝ) 1 2 1 2 2 2 1 = ⟨-4, 6⟩ := by
    rw [genTribSpinor_two]
    ext <;> norm_num
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [hφ0]
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    norm_num at hre
  · rw [hφ0, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
    norm_num
  · intro φ0Inv hdet
    have hdet_eq :
        (genTribDet2Mat (0 : ℝ) 1 2 1 2 2
          (algebraMap ℝ (SplitComplex ℝ) (1 / 2)) φ0Inv 2 1).det =
          (⟨-2, 2⟩ : SplitComplex ℝ) * φ0Inv * ⟨-4, 6⟩ := by
      rw [Matrix.det_fin_three]
      simp only [Fin.isValue, genTribDet2Mat_apply, Nat.reduceAdd, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, ↓reduceIte, genTribSpinor_one_comp, zero_add, genTribSeq_one,
        genTribSeq_two, Nat.one_mod, one_ne_zero, map_zero, mul_zero, Nat.mod_succ,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, zero_mul, zero_sub, QuadraticAlgebra.neg_mk,
        neg_neg, one_mul, sub_zero, zero_ne_one, OfNat.zero_ne_ofNat, add_zero]
      rw [← mul_neg]
      congr 1
      ext <;> norm_num [genTribSeq_three, genTribSeq_four]
    rw [hdet_eq, hφ2] at hdet
    have hnull := congrArg (fun z ↦ (SplitComplex.toNullCoordsAlgHom z).2) hdet
    simp only [map_mul, SplitComplex.toNullCoordsAlgHom_apply] at hnull
    norm_num at hnull

end SecondDeterminant

end Papers.arxiv_2405_13184
