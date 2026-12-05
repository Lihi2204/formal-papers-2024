module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Gokcan, Ali Hikmet Deger,
   "Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number
   Sequences", arXiv:2410.22915 (v1), https://arxiv.org/abs/2410.22915v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22915.FibonacciHessenberg

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Column-Replaced Fibonacci-Hessenberg Matrices and Lorentz Products

This module formalizes the column-replaced Fibonacci-Hessenberg matrices `C^i_{n,t}`, `D^i_{n,t}`,
`E^i_{n,t}` from Section 1 (Table 2) and the Fibonacci-Hessenberg-Lorentz matrices `CD_{n,t}`,
`EF_{n,t}`, `GH_{n,t}` from Section 2 (Conclusions 1–3 and Table 3) of Gokcan and Deger
(`arXiv:2410.22915v1`):

1. **Column-replaced matrices (Table 2):**
   - `colReplaceCol0 M i`: literal substitution of column `i` by column `0` (`1`-indexed column
     `1`), yielding `det = M.det` at `i = 0`, `det = 0` for `i ≠ 0`, and `∑ i, det = M.det`.
   - `colReplaceOnes M i`: substitution of column `i` by the all-ones column `(1, ..., 1)^T`,
     establishing the exact determinant and sum identities for `C^i_{n,t}` and `D^i_{n,t}` in
     Section 1 and Table 2.
2. **Fibonacci-Hessenberg-Lorentz matrices (Section 2, Conclusions 1–3, Table 3):**
   - `matrixCD n t := lorentzMul (matrixC n t) (matrixD n t)`
   - `matrixEF n t := lorentzMul (matrixE n t) (matrixF n t)`
   - `matrixGH n t := lorentzMul (matrixG n t) (matrixH n t)`
   - Explicit small-`n` realizations (`n = 1, 2, 3`), general determinant formulas
     (Conclusions 1–3), and Table 3 specializations for `t = -1, 0, 1, 2`.

## Main declarations

* `colReplaceCol0`, `det_colReplaceCol0_zero`, `det_colReplaceCol0_of_ne_zero`,
  `sum_det_colReplaceCol0`
* `colReplaceOnes`, `det_colReplaceOnes_matrixC_last`, `det_colReplaceOnes_matrixC`,
  `sum_det_colReplaceOnes_matrixC`, `det_colReplaceOnes_matrixD_last`,
  `det_colReplaceOnes_matrixD`, `sum_det_colReplaceOnes_matrixD`
* `matrixCD`, `det_matrixCD`, `matrixEF`, `det_matrixEF_one`, `det_matrixEF`,
  `matrixGH`, `det_matrixGH_one`, `det_matrixGH`
* Table 3 specializations (`det_matrixCD_neg_one`, `det_matrixCD_zero`, `det_matrixCD_one`,
  `det_matrixCD_two`, and analogous theorems for `EF` and `GH`)

## Source correspondence

* `sn-article.tex` (`arXiv:2410.22915v1`):
  * Section 1 & Table 2 -> `colReplaceCol0`, `colReplaceOnes`, `det_colReplaceOnes_matrixC`,
    `sum_det_colReplaceOnes_matrixC`, `det_colReplaceOnes_matrixD`,
    `sum_det_colReplaceOnes_matrixD`.
  * Section 2, Conclusion 1 -> `matrixCD`, `det_matrixCD`.
  * Section 2, Conclusion 2 -> `matrixEF`, `det_matrixEF_one`, `det_matrixEF`.
  * Section 2, Conclusion 3 -> `matrixGH`, `det_matrixGH_one`, `det_matrixGH`.
  * Section 2, Table 3 -> `det_matrixCD_neg_one` through `det_matrixGH_two`.

## Formalization Notes

* Discrepancies in `arXiv:2410.22915v1` regarding literal column-`1` vs all-ones substitution,
  `E^i_{n,t}`, small-`n` examples in Conclusions 2–3, the Conclusion 3 statement copy-paste from
  Conclusion 2, and Table 3 small-`n` entries are proved here in sharp form and disproved as
  literally stated in `ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22915

open Finset
open scoped Matrix

/-! ### 1. Column-Replaced Fibonacci-Hessenberg Matrices (Table 2) -/

section ColumnReplaced

variable {R : Type*}

/-- Substitute column `i : Fin n` of `M` by column `0` (`1`-indexed column `1`). -/
def colReplaceCol0 {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if c = i then M r ⟨0, i.pos⟩ else M r c

/-- Definitional equation for `colReplaceCol0`. -/
theorem colReplaceCol0_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    colReplaceCol0 M i = Matrix.of fun r c ↦ if c = i then M r ⟨0, i.pos⟩ else M r c :=
  rfl

/-- Entrywise evaluation of `colReplaceCol0`. -/
@[simp, grind =]
theorem colReplaceCol0_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i r c : Fin n) :
    colReplaceCol0 M i r c = if c = i then M r ⟨0, i.pos⟩ else M r c :=
  rfl

/-- Replacing column `0` by column `0` leaves `M` unchanged. -/
@[simp]
theorem colReplaceCol0_zero {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) R) :
    colReplaceCol0 M 0 = M := by
  ext r c
  rw [colReplaceCol0_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Determinant when `i = 0`: `det (colReplaceCol0 M 0) = det M`. -/
theorem det_colReplaceCol0_zero [CommRing R] {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) R) :
    (colReplaceCol0 M 0).det = M.det := by
  rw [colReplaceCol0_zero]

/-- Determinant when `i ≠ 0`: `colReplaceCol0 M i` has two identical columns (`0` and `i`), so its
determinant vanishes. -/
theorem det_colReplaceCol0_of_ne_zero [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {i : Fin n} (hi : i ≠ ⟨0, i.pos⟩) :
    (colReplaceCol0 M i).det = 0 := by
  refine Matrix.det_zero_of_column_eq (i := ⟨0, i.pos⟩) (j := i) hi.symm fun r ↦ ?_
  simp [colReplaceCol0_apply, hi.symm]

/-- Sum of determinants across all column-`0` replacements equals `det M` for `1 ≤ n`. -/
theorem sum_det_colReplaceCol0 [CommRing R] {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    ∑ i : Fin n, (colReplaceCol0 M i).det = M.det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_eq_single 0]
  · exact det_colReplaceCol0_zero M
  · intro i _ hi
    exact det_colReplaceCol0_of_ne_zero M hi
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Substitute column `i : Fin n` of `M` by the all-ones column `(1, ..., 1)^T`. -/
def colReplaceOnes [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if c = i then 1 else M r c

/-- Definitional equation for `colReplaceOnes`. -/
theorem colReplaceOnes_def [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    colReplaceOnes M i = Matrix.of fun r c ↦ if c = i then 1 else M r c :=
  rfl

/-- Entrywise evaluation of `colReplaceOnes`. -/
@[simp, grind =]
theorem colReplaceOnes_apply [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i r c : Fin n) :
    colReplaceOnes M i r c = if c = i then 1 else M r c :=
  rfl

/-- Replacing column `0` of `E_{n,t}` or `D_{n,t}` by all ones yields the exact same matrix. -/
theorem colReplaceOnes_matrixE_zero_eq_matrixD_zero [Ring R] {n : ℕ} [NeZero n] (t : R) :
    colReplaceOnes (matrixE n t) 0 = colReplaceOnes (matrixD n t) 0 := by
  ext r c
  rw [colReplaceOnes_apply, colReplaceOnes_apply]
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hrc : (r : ℕ) = c
    · simp [hc, matrixE_apply, matrixD_apply, hrc]
    · simp [hc, matrixE_apply, matrixD_apply, hrc]

/-- Sequentially subtracting column `s` from the first `b` columns (`b ≤ s`) preserves
determinant. -/
private lemma det_sub_col_range [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (s : Fin n) {b : ℕ} (hbs : b ≤ s) :
    (Matrix.of fun r c : Fin n ↦ if (c : ℕ) < b then M r c - M r s else M r c).det = M.det := by
  induction b with
  | zero =>
    convert rfl
    ext r c
    simp
  | succ b ih =>
    have hb_lt : b < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_trans hbs (Nat.le_of_lt s.isLt))
    let c₀ : Fin n := ⟨b, hb_lt⟩
    have hc₀s : c₀ ≠ s := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [c₀] at hv
      omega
    let M₁ : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun r c : Fin n ↦ if (c : ℕ) < b then M r c - M r s else M r c
    have hstep :
        (Matrix.of fun r c : Fin n ↦ if (c : ℕ) < b + 1 then M r c - M r s else M r c) =
          M₁.updateCol c₀ (fun r ↦ M₁ r c₀ + (-1 : R) • M₁ r s) := by
      ext r c
      by_cases hc : c = c₀
      · subst hc
        have hsb : ¬ ((s : ℕ) < b) := by omega
        simp [M₁, c₀, hsb, sub_eq_add_neg]
      · rw [Matrix.updateCol_ne hc]
        have hc_ne_b : (c : ℕ) ≠ b := fun h ↦ hc (Fin.ext h)
        dsimp only [M₁, Matrix.of_apply]
        by_cases hlt : (c : ℕ) < b
        · have hlt' : (c : ℕ) < b + 1 := Nat.lt_succ_of_lt hlt
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        · have hlt' : ¬ ((c : ℕ) < b + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    rw [hstep, Matrix.det_updateCol_add_smul_self M₁ hc₀s (-1), ih (Nat.le_of_lt hbs)]

/-- Determinant of `colReplaceOnes (matrixC n t) i` when `i` is the last column (`i + 1 = n`):
subtracting the last column from all earlier columns gives a unit upper-triangular matrix. -/
theorem det_colReplaceOnes_matrixC_last [CommRing R] {n : ℕ} (t : R) (i : Fin n)
    (hi : (i : ℕ) + 1 = n) :
    (colReplaceOnes (matrixC n t) i).det = 1 := by
  let N : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun r c : Fin n ↦
      if (c : ℕ) < i then colReplaceOnes (matrixC n t) i r c - colReplaceOnes (matrixC n t) i r i
      else colReplaceOnes (matrixC n t) i r c
  have hdet : N.det = (colReplaceOnes (matrixC n t) i).det :=
    det_sub_col_range (colReplaceOnes (matrixC n t) i) i le_rfl
  rw [← hdet, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun r _ ↦ ?_
    by_cases hri : (r : ℕ) < i
    · have hrne : r ≠ i := fun h ↦ by subst h; omega
      dsimp only [N, Matrix.of_apply, colReplaceOnes_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hri h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrne),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [matrixC_apply, ↓reduceIte, show (r : ℕ) + 1 ≠ n by omega]
      norm_num
    · have hreq : r = i := Fin.ext (by have := r.isLt; omega)
      subst hreq
      simp [N, colReplaceOnes_apply]
  · intro r c hcr
    have hcr' : (c : ℕ) < (r : ℕ) := hcr
    have hci : (c : ℕ) < i := by omega
    have hcne : c ≠ i := fun h ↦ by subst h; omega
    have hrne : (r : ℕ) ≠ c := by omega
    have hsucc : ¬ ((r : ℕ) + 1 = c) := by omega
    dsimp only [N, Matrix.of_apply, colReplaceOnes_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hci h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcne),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp [matrixC_apply, hrne, hsucc, hcr']

/-- Determinant of `colReplaceOnes (matrixD n t) i` when `i` is the last column (`i + 1 = n`):
subtracting the last column from all earlier columns gives a unit upper-triangular matrix. -/
theorem det_colReplaceOnes_matrixD_last [CommRing R] {n : ℕ} (t : R) (i : Fin n)
    (hi : (i : ℕ) + 1 = n) :
    (colReplaceOnes (matrixD n t) i).det = 1 := by
  let N : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun r c : Fin n ↦
      if (c : ℕ) < i then colReplaceOnes (matrixD n t) i r c - colReplaceOnes (matrixD n t) i r i
      else colReplaceOnes (matrixD n t) i r c
  have hdet : N.det = (colReplaceOnes (matrixD n t) i).det :=
    det_sub_col_range (colReplaceOnes (matrixD n t) i) i le_rfl
  rw [← hdet, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun r _ ↦ ?_
    by_cases hri : (r : ℕ) < i
    · have hrne : r ≠ i := fun h ↦ by subst h; omega
      dsimp only [N, Matrix.of_apply, colReplaceOnes_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hri h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrne),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [matrixD_apply, ↓reduceIte, show (r : ℕ) + 1 ≠ n by omega]
      norm_num
    · have hreq : r = i := Fin.ext (by have := r.isLt; omega)
      subst hreq
      simp [N, colReplaceOnes_apply]
  · intro r c hcr
    have hcr' : (c : ℕ) < (r : ℕ) := hcr
    have hci : (c : ℕ) < i := by omega
    have hcne : c ≠ i := fun h ↦ by subst h; omega
    have hrne : (r : ℕ) ≠ c := by omega
    have hsucc : ¬ ((r : ℕ) + 1 = c) := by omega
    dsimp only [N, Matrix.of_apply, colReplaceOnes_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hci h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcne),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp [matrixD_apply, hrne, hsucc, hcr']

/-- Determinant of `colReplaceOnes (matrixC d t) ⟨0, _⟩` for `2 ≤ d`:
`det C^0_{d,t} = F_{d - 1} * t + F_{d - 2}`. -/
theorem det_colReplaceOnes_matrixC_zero [CommRing R] {d : ℕ} (hd : 2 ≤ d) (t : R) :
    (colReplaceOnes (matrixC d t) ⟨0, by omega⟩).det =
      (Nat.fib (d - 1) : R) * t + (Nat.fib (d - 2) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hcol : matrixC (k + 2) t =
      (colReplaceOnes (matrixC (k + 2) t) 0).updateCol 0
        ((fun r ↦ colReplaceOnes (matrixC (k + 2) t) 0 r 0) + Pi.single 0 (1 : R)) := by
    ext r c
    by_cases hc : c = 0
    · subst hc
      rw [Matrix.updateCol_self, Pi.add_apply, Pi.single_apply]
      by_cases hr : r = 0
      · subst hr
        simp [matrixC_apply, colReplaceOnes_apply]
        ring
      · have hr0 : (r : ℕ) ≠ 0 := Fin.val_ne_of_ne hr
        simp [matrixC_apply, colReplaceOnes_apply, hr, hr0]
    · rw [Matrix.updateCol_ne hc]
      simp [colReplaceOnes_apply, hc]
  have hsingle :
      ((colReplaceOnes (matrixC (k + 2) t) 0).updateCol 0 (Pi.single 0 (1 : R))).det =
        (matrixC (k + 1) t).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · have hsub :
          ((colReplaceOnes (matrixC (k + 2) t) 0).updateCol 0 (Pi.single 0 (1 : R))).submatrix
            Fin.succ Fin.succ = matrixC (k + 1) t := by
        ext r c
        simp [colReplaceOnes_apply, Fin.succ_ne_zero c, matrixC_apply]
      simp [hsub]
    · intro r _ hr
      simp [hr]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hself :
      (colReplaceOnes (matrixC (k + 2) t) 0).updateCol 0
        (fun r ↦ colReplaceOnes (matrixC (k + 2) t) 0 r 0) =
        colReplaceOnes (matrixC (k + 2) t) 0 :=
    Matrix.updateCol_eq_self _ 0
  have hlin : (matrixC (k + 2) t).det =
      (colReplaceOnes (matrixC (k + 2) t) 0).det + (matrixC (k + 1) t).det := by
    conv_lhs => rw [hcol]
    rw [Matrix.det_updateCol_add, hself, hsingle]
  rw [det_matrixC (by omega), det_matrixC (by omega)] at hlin
  have hf1 : (Nat.fib (k + 3) : R) = (Nat.fib (k + 1) : R) + (Nat.fib (k + 2) : R) := by
    have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k + 1))
    push_cast at h
    exact h
  have hf2 : (Nat.fib (k + 2) : R) = (Nat.fib k : R) + (Nat.fib (k + 1) : R) := by
    have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k))
    push_cast at h
    exact h
  rw [show k + 2 + 1 = k + 3 by omega, hf1] at hlin
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  calc (colReplaceOnes (matrixC (k + 2) t) 0).det
      = ((colReplaceOnes (matrixC (k + 2) t) 0).det +
          ((Nat.fib (k + 2) : R) * t + (Nat.fib (k + 1) : R))) -
          ((Nat.fib (k + 2) : R) * t + (Nat.fib (k + 1) : R)) := by ring
    _ = (((Nat.fib (k + 1) : R) + (Nat.fib (k + 2) : R)) * t +
          (Nat.fib (k + 2) : R)) -
          ((Nat.fib (k + 2) : R) * t + (Nat.fib (k + 1) : R)) := by rw [← hlin]
    _ = (Nat.fib (k + 1) : R) * t + (Nat.fib k : R) := by rw [hf2]; ring

/-- Determinant of `colReplaceOnes (matrixD d t) ⟨0, _⟩` for `2 ≤ d`:
`colReplaceOnes (matrixD d t) 0 = matrixE d t`, so its determinant is
`F_{2d - 2} * t + F_{2d - 1}`. -/
theorem det_colReplaceOnes_matrixD_zero [CommRing R] {d : ℕ} (hd : 2 ≤ d) (t : R) :
    (colReplaceOnes (matrixD d t) ⟨0, by omega⟩).det =
      (Nat.fib (2 * d - 2) : R) * t + (Nat.fib (2 * d - 1) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have heq : colReplaceOnes (matrixD (k + 2) t) 0 = matrixE (k + 2) t := by
    rw [← colReplaceOnes_matrixE_zero_eq_matrixD_zero]
    ext r c
    rw [colReplaceOnes_apply]
    by_cases hc : c = 0
    · subst hc
      by_cases hr : r = 0
      · subst hr
        simp [matrixE_apply]
      · have hr0 : (r : ℕ) ≠ 0 := Fin.val_ne_of_ne hr
        simp [matrixE_apply, hr, hr0]
    · simp [hc]
  change (colReplaceOnes (matrixD (k + 2) t) 0).det = _
  rw [heq, det_matrixE (by omega)]

/-- Trailing `(d + 1) × (d + 1)` block reduction for `colReplaceOnes (matrixC n t) i` when
`n = (i + 1) + d` (`1 ≤ d`). -/
private lemma det_trailingBlock_matrixC [CommRing R] {d : ℕ} (hd : 1 ≤ d) (t : R) :
    (Matrix.of fun u v : Fin (d + 1) ↦
      if v = 0 then (1 : R)
      else if u = 0 then if (v : ℕ) = 1 then (1 : R) else 0
      else matrixC d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩).det =
      t * (Nat.fib d : R) + (Nat.fib (d - 1) : R) := by
  have : NeZero d := ⟨by omega⟩
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun u v : Fin (d + 1) ↦
      if v = 0 then (1 : R)
      else if u = 0 then if (v : ℕ) = 1 then (1 : R) else 0
      else matrixC d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩
  have hrow0 : ∀ v : Fin (d + 1), v ≠ 0 → v ≠ ⟨1, by omega⟩ → B 0 v = 0 := by
    intro v hv0 hv1
    have h1 : (v : ℕ) ≠ 1 := fun h ↦ hv1 (Fin.ext h)
    simp [B, hv0, h1]
  have hdet0 : B.det =
      B 0 0 * (B.submatrix Fin.succ Fin.succ).det -
        B 0 ⟨1, by omega⟩ * (B.submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩)).det := by
    rw [Matrix.det_succ_row_zero,
      Finset.sum_eq_add (0 : Fin (d + 1)) (⟨1, by omega⟩ : Fin (d + 1))
        (by intro h; have := congrArg Fin.val h; simp at this)
        (fun v _ ⟨hv0, hv1⟩ ↦ by simp [hrow0 v hv0 hv1])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, pow_one]
    ring
  have hB00 : B 0 0 = 1 := by simp [B]
  have hB01 : B 0 ⟨1, by omega⟩ = 1 := by simp [B]
  have hsub0 : B.submatrix Fin.succ Fin.succ = matrixC d t := by
    ext r c
    simp [B, Fin.succ_ne_zero]
  have hsub1 : B.submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩) =
      colReplaceOnes (matrixC d t) 0 := by
    ext r c
    rcases eq_or_ne c 0 with rfl | hc
    · simp [B, Fin.succAbove, colReplaceOnes_apply]
    · have hval : ((Fin.succAbove ⟨1, by omega⟩ c : Fin (d + 1)) : ℕ) = (c : ℕ) + 1 := by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs with hlt
        · have hc0 : (c : ℕ) ≠ 0 := Fin.val_ne_of_ne hc
          omega
        · simp
      have hne0 : (Fin.succAbove ⟨1, by omega⟩ c) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_zero] at this
        omega
      simp [B, colReplaceOnes_apply, hc, hne0, Fin.succ_ne_zero, hval]
  rw [hdet0, hB00, hB01, hsub0, hsub1, one_mul, one_mul]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have h1 : (colReplaceOnes (matrixC (1 : ℕ) t) 0).det = 1 := by
      rw [Matrix.det_fin_one, colReplaceOnes_apply]
      simp
    rw [h1, det_matrixC le_rfl]
    simp
  · rw [det_matrixC (by omega), show (0 : Fin d) = ⟨0, by omega⟩ from rfl,
      det_colReplaceOnes_matrixC_zero hd2]
    have hf1 : (Nat.fib (d + 1) : R) = (Nat.fib (d - 1) : R) + (Nat.fib d : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := d - 1))
      push_cast at h
      rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at h
      exact h
    have hf2 : (Nat.fib d : R) = (Nat.fib (d - 2) : R) + (Nat.fib (d - 1) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := d - 2))
      push_cast at h
      rw [show d - 2 + 1 = d - 1 by omega, show d - 2 + 2 = d by omega] at h
      exact h
    rw [hf1, hf2]
    ring

/-- Trailing `(d + 1) × (d + 1)` block reduction for `colReplaceOnes (matrixD n t) i` when
`n = (i + 1) + d` (`1 ≤ d`). -/
private lemma det_trailingBlock_matrixD [CommRing R] {d : ℕ} (hd : 1 ≤ d) (t : R) :
    (Matrix.of fun u v : Fin (d + 1) ↦
      if v = 0 then (1 : R)
      else if u = 0 then if (v : ℕ) = 1 then (-1 : R) else 0
      else matrixD d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩).det =
      (Nat.fib (2 * d + 1) : R) + t * (Nat.fib (2 * d) : R) := by
  have : NeZero d := ⟨by omega⟩
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun u v : Fin (d + 1) ↦
      if v = 0 then (1 : R)
      else if u = 0 then if (v : ℕ) = 1 then (-1 : R) else 0
      else matrixD d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩
  have hrow0 : ∀ v : Fin (d + 1), v ≠ 0 → v ≠ ⟨1, by omega⟩ → B 0 v = 0 := by
    intro v hv0 hv1
    have h1 : (v : ℕ) ≠ 1 := fun h ↦ hv1 (Fin.ext h)
    simp [B, hv0, h1]
  have hdet0 : B.det =
      B 0 0 * (B.submatrix Fin.succ Fin.succ).det -
        B 0 ⟨1, by omega⟩ * (B.submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩)).det := by
    rw [Matrix.det_succ_row_zero,
      Finset.sum_eq_add (0 : Fin (d + 1)) (⟨1, by omega⟩ : Fin (d + 1))
        (by intro h; have := congrArg Fin.val h; simp at this)
        (fun v _ ⟨hv0, hv1⟩ ↦ by simp [hrow0 v hv0 hv1])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, pow_one]
    ring
  have hB00 : B 0 0 = 1 := by simp [B]
  have hB01 : B 0 ⟨1, by omega⟩ = -1 := by simp [B]
  have hsub0 : B.submatrix Fin.succ Fin.succ = matrixD d t := by
    ext r c
    simp [B, Fin.succ_ne_zero]
  have hsub1 : B.submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩) =
      colReplaceOnes (matrixD d t) 0 := by
    ext r c
    rcases eq_or_ne c 0 with rfl | hc
    · simp [B, Fin.succAbove, colReplaceOnes_apply]
    · have hval : ((Fin.succAbove ⟨1, by omega⟩ c : Fin (d + 1)) : ℕ) = (c : ℕ) + 1 := by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs with hlt
        · have hc0 : (c : ℕ) ≠ 0 := Fin.val_ne_of_ne hc
          omega
        · simp
      have hne0 : (Fin.succAbove ⟨1, by omega⟩ c) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_zero] at this
        omega
      simp [B, colReplaceOnes_apply, hc, hne0, Fin.succ_ne_zero, hval]
  rw [hdet0, hB00, hB01, hsub0, hsub1, one_mul, neg_one_mul, sub_neg_eq_add]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have h1 : (colReplaceOnes (matrixD (1 : ℕ) t) 0).det = 1 := by
      rw [Matrix.det_fin_one, colReplaceOnes_apply]
      simp
    rw [h1, det_matrixD le_rfl]
    have hf2 : Nat.fib 2 = 1 := by decide
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [hf2, hf3, Nat.fib_one]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    ring
  · rw [det_matrixD (by omega), show (0 : Fin d) = ⟨0, by omega⟩ from rfl,
      det_colReplaceOnes_matrixD_zero hd2]
    have hf1 : (Nat.fib (2 * d) : R) =
        (Nat.fib (2 * d - 2) : R) + (Nat.fib (2 * d - 1) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * d - 2))
      push_cast at h
      rw [show 2 * d - 2 + 1 = 2 * d - 1 by omega, show 2 * d - 2 + 2 = 2 * d by omega] at h
      exact h
    have hf2 : (Nat.fib (2 * d + 1) : R) =
        (Nat.fib (2 * d - 1) : R) + (Nat.fib (2 * d) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * d - 1))
      push_cast at h
      rw [show 2 * d - 1 + 1 = 2 * d by omega, show 2 * d - 1 + 2 = 2 * d + 1 by omega] at h
      exact h
    rw [hf2, hf1]
    ring

/-- Block-triangular reduction of `colReplaceOnes M i` (`(i : ℕ) + 1 < n`) to the trailing
`(n - (i + 1) + 1) × (n - (i + 1) + 1)` submatrix whenever `M` has `1`s below the diagonal and
`2`s on the diagonal before column `i`. -/
private lemma det_colReplaceOnes_of_lowerOnes [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (hlower : ∀ r c : Fin n, (c : ℕ) < r → M r c = 1)
    (hdiag : ∀ r : Fin n, (r : ℕ) < i → M r r = 2) :
    (colReplaceOnes M i).det =
      (Matrix.of fun u v : Fin (n - ((i : ℕ) + 1) + 1) ↦
        if v = 0 then (1 : R)
        else M ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(i : ℕ) + (v : ℕ), by omega⟩).det := by
  let d := n - ((i : ℕ) + 1)
  let N : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun r c : Fin n ↦
      if (c : ℕ) < i then colReplaceOnes M i r c - colReplaceOnes M i r i
      else colReplaceOnes M i r c
  have hdet : N.det = (colReplaceOnes M i).det :=
    det_sub_col_range (colReplaceOnes M i) i le_rfl
  rw [← hdet, Matrix.twoBlockTriangular_det N (fun r : Fin n ↦ (r : ℕ) < i)]
  · have htop : (Matrix.toSquareBlockProp N (fun r : Fin n ↦ (r : ℕ) < i)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular]
      · refine Finset.prod_eq_one fun r _ ↦ ?_
        have hlt : (r.1 : ℕ) < i := r.2
        have hrne : r.1 ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
        dsimp only [N, Matrix.toSquareBlockProp_def, Matrix.submatrix_apply, Matrix.of_apply,
          colReplaceOnes_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrne),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdiag r.1 hlt]
        norm_num
      · intro r c hcr
        have hcr_val : (c.1 : ℕ) < r.1 := hcr
        have hc_lt : (c.1 : ℕ) < i := c.2
        have hcne : c.1 ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
        dsimp only [N, Matrix.toSquareBlockProp_def, Matrix.submatrix_apply, Matrix.of_apply,
          colReplaceOnes_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_lt h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcne),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlower r.1 c.1 hcr_val, sub_self]
    let e : Fin (d + 1) ≃ { r : Fin n // ¬ ((r : ℕ) < i) } :=
      { toFun := fun u ↦ ⟨⟨(i : ℕ) + (u : ℕ), by omega⟩, by simp⟩
        invFun := fun r ↦ ⟨(r.1 : ℕ) - (i : ℕ), by have := r.1.isLt; have := r.2; omega⟩
        left_inv := fun u ↦ Fin.ext (by simp)
        right_inv := fun r ↦ Subtype.ext (Fin.ext (by have := r.2; simp; omega)) }
    have he_val : ∀ w : Fin (d + 1), (e w).1 = ⟨(i : ℕ) + (w : ℕ), by omega⟩ := fun _ ↦ rfl
    have he_not : ∀ w : Fin (d + 1), ¬ (((e w).1 : ℕ) < i) := fun w ↦ (e w).2
    have hbot :
        (Matrix.toSquareBlockProp N (fun r : Fin n ↦ ¬ ((r : ℕ) < i))).det =
          (Matrix.of fun u v : Fin (d + 1) ↦
            if v = 0 then (1 : R)
            else M ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(i : ℕ) + (v : ℕ), by omega⟩).det := by
      rw [← Matrix.det_reindex_self e.symm]
      congr 1
      ext u v
      dsimp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.toSquareBlockProp_def,
        Matrix.submatrix_apply, N, Matrix.of_apply, colReplaceOnes_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (he_not v))]
      by_cases hv : v = 0
      · subst hv
        have he0 : (e 0).1 = i := Fin.ext (by simp [he_val])
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd he0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hv0 : (v : ℕ) ≠ 0 := Fin.val_ne_of_ne hv
        have hev_ne : (e v).1 ≠ i := fun h ↦ by
          have := congrArg Fin.val h; rw [he_val] at this; dsimp at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev_ne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv), he_val u, he_val v]
    rw [htop, one_mul, hbot]
  · intro r hr c hc
    have hcne : c ≠ i := fun h ↦ by subst h; omega
    have hcr : (c : ℕ) < r := by omega
    dsimp only [N, Matrix.of_apply, colReplaceOnes_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcne),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlower r c hcr, sub_self]

/-- **Table 2 formula for `C^i_{n,t}` (`0`-indexed `i` with `i + 1 < n`):**
`det (C^i_{n,t}) = t * F_{n - (i + 1)} + F_{n - (i + 1) - 1}`. -/
theorem det_colReplaceOnes_matrixC [CommRing R] {n : ℕ} (t : R) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    (colReplaceOnes (matrixC n t) i).det =
      t * (Nat.fib (n - ((i : ℕ) + 1)) : R) +
        (Nat.fib (n - ((i : ℕ) + 1) - 1) : R) := by
  let d := n - ((i : ℕ) + 1)
  have hd : 1 ≤ d := by omega
  rw [det_colReplaceOnes_of_lowerOnes (matrixC n t) i hi
    (fun r c hcr ↦ by simp [matrixC_apply, show (r : ℕ) ≠ c by omega,
      show ¬ ((r : ℕ) + 1 = c) by omega, hcr])
    (fun r hri ↦ by simp [matrixC_apply, show (r : ℕ) + 1 ≠ n by omega])]
  have hmat :
      (Matrix.of fun u v : Fin (d + 1) ↦
        if v = 0 then (1 : R)
        else matrixC n t ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(i : ℕ) + (v : ℕ), by omega⟩) =
        Matrix.of fun u v : Fin (d + 1) ↦
          if v = 0 then (1 : R)
          else if u = 0 then if (v : ℕ) = 1 then (1 : R) else 0
          else matrixC d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩ := by
    ext u v
    dsimp only [Matrix.of_apply]
    by_cases hv : v = 0
    · simp [hv]
    · have hv0 : (v : ℕ) ≠ 0 := Fin.val_ne_of_ne hv
      have hv1 : 1 ≤ (v : ℕ) := Nat.one_le_iff_ne_zero.mpr hv0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      rcases eq_or_ne u 0 with rfl | hu
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        by_cases hv_one : (v : ℕ) = 1
        · simp [matrixC_apply, hv_one]
        · have h3 : ¬ ((i : ℕ) + (v : ℕ) < (i : ℕ)) := by omega
          simp [matrixC_apply, hv, hv_one, show (1 : ℕ) ≠ (v : ℕ) by omega, h3]
      · have hu0 : (u : ℕ) ≠ 0 := Fin.val_ne_of_ne hu
        have hu1 : 1 ≤ (u : ℕ) := Nat.one_le_iff_ne_zero.mpr hu0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
        dsimp only [matrixC_apply]
        by_cases huv : (u : ℕ) = v
        · simp [huv, show (i : ℕ) + (v : ℕ) + 1 = n ↔ (v : ℕ) - 1 + 1 = d by omega]
        · by_cases hsucc : (u : ℕ) + 1 = v
          · have h2 : (i : ℕ) + (u : ℕ) + 1 = (i : ℕ) + (v : ℕ) := by omega
            have h3 : (u : ℕ) - 1 ≠ (v : ℕ) - 1 := by omega
            have h4 : (u : ℕ) - 1 + 1 = (v : ℕ) - 1 := by omega
            simp [huv, h2, h3, h4]
          · have h2 : (i : ℕ) + (u : ℕ) + 1 ≠ (i : ℕ) + (v : ℕ) := by omega
            have h3 : (u : ℕ) - 1 ≠ (v : ℕ) - 1 := by omega
            have h4 : (u : ℕ) - 1 + 1 ≠ (v : ℕ) - 1 := by omega
            have h5 : (i : ℕ) + (v : ℕ) < (i : ℕ) + (u : ℕ) ↔ (v : ℕ) - 1 < (u : ℕ) - 1 := by
              omega
            simp [huv, h2, h3, h4, h5]
  rw [hmat, det_trailingBlock_matrixC hd]

/-- **Section 1 sum identity for `C^i_{n,t}` (`2 ≤ n`):**
`t + ∑ i : Fin n, det (C^i_{n,t}) = det (C_{n,t})`. -/
theorem sum_det_colReplaceOnes_matrixC [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    t + ∑ i : Fin n, (colReplaceOnes (matrixC n t) i).det = (matrixC n t).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hsum :
      (∑ i : Fin (k + 1), (colReplaceOnes (matrixC (k + 2) t) i.castSucc).det) =
        t * ((Nat.fib (k + 3) : R) - 1) + ((Nat.fib (k + 2) : R) - 1) := by
    induction k with
    | zero =>
      rw [Fin.sum_univ_one]
      have h0 := det_colReplaceOnes_matrixC (R := R) (n := 2) t 0 (by simp)
      have hf3 : Nat.fib 3 = 2 := by decide
      simp only [Fin.val_zero, zero_add, Nat.sub_self, Nat.fib_zero,
        Nat.cast_zero, add_zero] at h0
      change (colReplaceOnes (matrixC 2 t) 0).det =
        t * ((Nat.fib 3 : R) - 1) + ((Nat.fib 2 : R) - 1)
      rw [h0, hf3, Nat.fib_one, Nat.fib_two]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      ring
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 := det_colReplaceOnes_matrixC (R := R) (n := m + 3) t 0 (by simp)
      simp only [Fin.val_zero, zero_add, show m + 3 - 1 = m + 2 by omega,
        show m + 2 - 1 = m + 1 by omega] at h0
      have hshift :
          (∑ i : Fin (m + 1),
            (colReplaceOnes (matrixC (m + 3) t) i.succ.castSucc).det) =
            ∑ i : Fin (m + 1), (colReplaceOnes (matrixC (m + 2) t) i.castSucc).det := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [det_colReplaceOnes_matrixC t i.succ.castSucc (by simp; omega)]
        conv_rhs => rw [det_colReplaceOnes_matrixC t i.castSucc (by simp; omega)]
        simp [show m + 3 - ((i : ℕ) + 1 + 1) = m + 2 - ((i : ℕ) + 1) by omega]
      change (colReplaceOnes (matrixC (m + 3) t) 0).det +
          ∑ i : Fin (m + 1), (colReplaceOnes (matrixC (m + 3) t) i.succ.castSucc).det = _
      rw [h0, hshift, ih]
      have hf1 : (Nat.fib (m + 4) : R) = (Nat.fib (m + 2) : R) + (Nat.fib (m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := m + 2))
        push_cast at h
        exact h
      have hf2 : (Nat.fib (m + 3) : R) = (Nat.fib (m + 1) : R) + (Nat.fib (m + 2) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := m + 1))
        push_cast at h
        exact h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega, hf1, hf2]
      ring
  rw [Fin.sum_univ_castSucc, det_colReplaceOnes_matrixC_last t (Fin.last (k + 1)) (by simp),
    hsum, det_matrixC (by omega)]
  rw [show k + 2 + 1 = k + 3 by omega]
  ring

/-- **Table 2 formula for `D^i_{n,t}` (`0`-indexed `i` with `i + 1 < n`):**
`det (D^i_{n,t}) = F_{2 * (n - (i + 1)) + 1} + t * F_{2 * (n - (i + 1))}`. -/
theorem det_colReplaceOnes_matrixD [CommRing R] {n : ℕ} (t : R) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    (colReplaceOnes (matrixD n t) i).det =
      (Nat.fib (2 * (n - ((i : ℕ) + 1)) + 1) : R) +
        t * (Nat.fib (2 * (n - ((i : ℕ) + 1))) : R) := by
  let d := n - ((i : ℕ) + 1)
  have hd : 1 ≤ d := by omega
  rw [det_colReplaceOnes_of_lowerOnes (matrixD n t) i hi
    (fun r c hcr ↦ by simp [matrixD_apply, show (r : ℕ) ≠ c by omega,
      show ¬ ((r : ℕ) + 1 = c) by omega, hcr])
    (fun r hri ↦ by simp [matrixD_apply, show (r : ℕ) + 1 ≠ n by omega])]
  have hmat :
      (Matrix.of fun u v : Fin (d + 1) ↦
        if v = 0 then (1 : R)
        else matrixD n t ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(i : ℕ) + (v : ℕ), by omega⟩) =
        Matrix.of fun u v : Fin (d + 1) ↦
          if v = 0 then (1 : R)
          else if u = 0 then if (v : ℕ) = 1 then (-1 : R) else 0
          else matrixD d t ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩ := by
    ext u v
    dsimp only [Matrix.of_apply]
    by_cases hv : v = 0
    · simp [hv]
    · have hv0 : (v : ℕ) ≠ 0 := Fin.val_ne_of_ne hv
      have hv1 : 1 ≤ (v : ℕ) := Nat.one_le_iff_ne_zero.mpr hv0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      rcases eq_or_ne u 0 with rfl | hu
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        by_cases hv_one : (v : ℕ) = 1
        · simp [matrixD_apply, hv_one]
        · have h3 : ¬ ((i : ℕ) + (v : ℕ) < (i : ℕ)) := by omega
          simp [matrixD_apply, hv, hv_one, show (1 : ℕ) ≠ (v : ℕ) by omega, h3]
      · have hu0 : (u : ℕ) ≠ 0 := Fin.val_ne_of_ne hu
        have hu1 : 1 ≤ (u : ℕ) := Nat.one_le_iff_ne_zero.mpr hu0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
        dsimp only [matrixD_apply]
        by_cases huv : (u : ℕ) = v
        · simp [huv, show (i : ℕ) + (v : ℕ) + 1 = n ↔ (v : ℕ) - 1 + 1 = d by omega]
        · by_cases hsucc : (u : ℕ) + 1 = v
          · have h2 : (i : ℕ) + (u : ℕ) + 1 = (i : ℕ) + (v : ℕ) := by omega
            have h3 : (u : ℕ) - 1 ≠ (v : ℕ) - 1 := by omega
            have h4 : (u : ℕ) - 1 + 1 = (v : ℕ) - 1 := by omega
            simp [huv, h2, h3, h4]
          · have h2 : (i : ℕ) + (u : ℕ) + 1 ≠ (i : ℕ) + (v : ℕ) := by omega
            have h3 : (u : ℕ) - 1 ≠ (v : ℕ) - 1 := by omega
            have h4 : (u : ℕ) - 1 + 1 ≠ (v : ℕ) - 1 := by omega
            have h5 : (i : ℕ) + (v : ℕ) < (i : ℕ) + (u : ℕ) ↔ (v : ℕ) - 1 < (u : ℕ) - 1 := by
              omega
            simp [huv, h2, h3, h4, h5]
  rw [hmat, det_trailingBlock_matrixD hd]

/-- **Section 1 sum identity for `D^i_{n,t}` (`1 ≤ n`):**
`t + ∑ i : Fin n, det (D^i_{n,t}) = det (D_{n,t})`. -/
theorem sum_det_colReplaceOnes_matrixD [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t : R) :
    t + ∑ i : Fin n, (colReplaceOnes (matrixD n t) i).det = (matrixD n t).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hsum :
      (∑ i : Fin k, (colReplaceOnes (matrixD (k + 1) t) i.castSucc).det) =
        (Nat.fib (2 * k + 1) : R) * t + (Nat.fib (2 * k + 2) : R) - t - 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 := det_colReplaceOnes_matrixD (R := R) (n := m + 2) t 0 (by simp)
      simp only [Fin.val_zero, zero_add, show m + 2 - 1 = m + 1 by omega] at h0
      have hshift :
          (∑ i : Fin m,
            (colReplaceOnes (matrixD (m + 2) t) i.succ.castSucc).det) =
            ∑ i : Fin m, (colReplaceOnes (matrixD (m + 1) t) i.castSucc).det := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [det_colReplaceOnes_matrixD t (i.succ.castSucc : Fin (m + 2)) (by simp)]
        conv_rhs => rw [det_colReplaceOnes_matrixD t (i.castSucc : Fin (m + 1)) (by simp)]
        simp [show m + 2 - ((i : ℕ) + 1 + 1) = m + 1 - ((i : ℕ) + 1) by omega]
      change (colReplaceOnes (matrixD (m + 2) t) 0).det +
          ∑ i : Fin m, (colReplaceOnes (matrixD (m + 2) t) i.succ.castSucc).det = _
      rw [h0, hshift, ih]
      have hf1 : (Nat.fib (2 * m + 3) : R) =
          (Nat.fib (2 * m + 1) : R) + (Nat.fib (2 * m + 2) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 1))
        push_cast at h
        exact h
      have hf2 : (Nat.fib (2 * m + 4) : R) =
          (Nat.fib (2 * m + 2) : R) + (Nat.fib (2 * m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 2))
        push_cast at h
        exact h
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        show 2 * m + 2 + 2 = 2 * m + 4 by omega, hf2, hf1]
      ring
  rw [Fin.sum_univ_castSucc, det_colReplaceOnes_matrixD_last t (Fin.last k) (by simp),
    hsum, det_matrixD (by omega)]
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  ring

/-- **Table 2, row `i = 1` (`0`-indexed `0`) for `C^1_{n,t}` (`2 ≤ n`):**
`det (C^0_{n,t}) = t * F_{n - 1} + F_{n - 2}`. -/
theorem det_colReplaceOnes_matrixC_tab2_one [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (colReplaceOnes (matrixC n t) ⟨0, by omega⟩).det =
      t * (Nat.fib (n - 1) : R) + (Nat.fib (n - 2) : R) := by
  have h := det_colReplaceOnes_matrixC t (⟨0, by omega⟩ : Fin n) (by simp; omega)
  simp only [zero_add] at h
  rw [show n - 1 - 1 = n - 2 by omega] at h
  exact h

/-- **Table 2, row `i = 2` (`0`-indexed `1`) for `C^2_{n,t}` (`3 ≤ n`):**
`det (C^1_{n,t}) = t * F_{n - 2} + F_{n - 3}`. -/
theorem det_colReplaceOnes_matrixC_tab2_two [CommRing R] {n : ℕ} (hn : 3 ≤ n) (t : R) :
    (colReplaceOnes (matrixC n t) ⟨1, by omega⟩).det =
      t * (Nat.fib (n - 2) : R) + (Nat.fib (n - 3) : R) := by
  have h := det_colReplaceOnes_matrixC t (⟨1, by omega⟩ : Fin n) (by simp; omega)
  simp only at h
  rw [show n - 2 - 1 = n - 3 by omega] at h
  exact h

/-- **Table 2, row `i = 3` (`0`-indexed `2`) for `C^3_{n,t}` (`4 ≤ n`):**
`det (C^2_{n,t}) = t * F_{n - 3} + F_{n - 4}`. -/
theorem det_colReplaceOnes_matrixC_tab2_three [CommRing R] {n : ℕ} (hn : 4 ≤ n) (t : R) :
    (colReplaceOnes (matrixC n t) ⟨2, by omega⟩).det =
      t * (Nat.fib (n - 3) : R) + (Nat.fib (n - 4) : R) := by
  have h := det_colReplaceOnes_matrixC t (⟨2, by omega⟩ : Fin n) (by simp; omega)
  simp only at h
  rw [show n - 3 - 1 = n - 4 by omega] at h
  exact h

/-- **Table 2, row `i = 1` (`0`-indexed `0`) for `D^1_{n,t}` (`2 ≤ n`):**
`det (D^0_{n,t}) = F_{2n - 1} + t * F_{2n - 2}`. -/
theorem det_colReplaceOnes_matrixD_tab2_one [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (colReplaceOnes (matrixD n t) ⟨0, by omega⟩).det =
      (Nat.fib (2 * n - 1) : R) + t * (Nat.fib (2 * n - 2) : R) := by
  have h := det_colReplaceOnes_matrixD t (⟨0, by omega⟩ : Fin n) (by simp; omega)
  simp only [zero_add] at h
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) = 2 * n - 2 by omega] at h
  exact h

/-- **Table 2, row `i = 2` (`0`-indexed `1`) for `D^2_{n,t}` (`3 ≤ n`):**
`det (D^1_{n,t}) = F_{2n - 3} + t * F_{2n - 4}`. -/
theorem det_colReplaceOnes_matrixD_tab2_two [CommRing R] {n : ℕ} (hn : 3 ≤ n) (t : R) :
    (colReplaceOnes (matrixD n t) ⟨1, by omega⟩).det =
      (Nat.fib (2 * n - 3) : R) + t * (Nat.fib (2 * n - 4) : R) := by
  have h := det_colReplaceOnes_matrixD t (⟨1, by omega⟩ : Fin n) (by simp; omega)
  simp only at h
  rw [show 2 * (n - 2) + 1 = 2 * n - 3 by omega, show 2 * (n - 2) = 2 * n - 4 by omega] at h
  exact h

/-- **Table 2, row `i = 3` (`0`-indexed `2`) for `D^3_{n,t}` (`4 ≤ n`):**
`det (D^2_{n,t}) = F_{2n - 5} + t * F_{2n - 6}`. -/
theorem det_colReplaceOnes_matrixD_tab2_three [CommRing R] {n : ℕ} (hn : 4 ≤ n) (t : R) :
    (colReplaceOnes (matrixD n t) ⟨2, by omega⟩).det =
      (Nat.fib (2 * n - 5) : R) + t * (Nat.fib (2 * n - 6) : R) := by
  have h := det_colReplaceOnes_matrixD t (⟨2, by omega⟩ : Fin n) (by simp; omega)
  simp only at h
  rw [show 2 * (n - 3) + 1 = 2 * n - 5 by omega, show 2 * (n - 3) = 2 * n - 6 by omega] at h
  exact h

/-- Determinant of `colReplaceOnes (matrixE n t) 0` for `2 ≤ n`:
`det (E^0_{n,t}) = F_{2n - 2} * t + F_{2n - 1}`. -/
theorem det_colReplaceOnes_matrixE_zero [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (colReplaceOnes (matrixE n t) ⟨0, by omega⟩).det =
      (Nat.fib (2 * n - 2) : R) * t + (Nat.fib (2 * n - 1) : R) := by
  have : NeZero n := ⟨by omega⟩
  rw [show (⟨0, by omega⟩ : Fin n) = 0 from rfl, colReplaceOnes_matrixE_zero_eq_matrixD_zero]
  exact det_colReplaceOnes_matrixD_zero hn t

/-- Determinant of `colReplaceOnes (matrixE n t) i` for `2 ≤ n` and `i ≠ 0`:
since column `0` of `E_{n,t}` is already `(1, ..., 1)^T`, replacing column `i ≠ 0` by
`(1, ..., 1)^T` produces two identical columns, so the determinant vanishes. -/
theorem det_colReplaceOnes_matrixE_of_ne_zero [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R)
    {i : Fin n} (hi : i ≠ ⟨0, i.pos⟩) :
    (colReplaceOnes (matrixE n t) i).det = 0 := by
  refine Matrix.det_zero_of_column_eq (i := ⟨0, i.pos⟩) (j := i) hi.symm fun r ↦ ?_
  simp only [colReplaceOnes_apply, hi.symm, ↓reduceIte]
  by_cases hr0 : (r : ℕ) = 0
  · simp [matrixE_apply, hr0, show (1 : ℕ) ≠ n by omega]
  · simp [matrixE_apply, hr0, Nat.pos_of_ne_zero hr0]

/-- Exact sum identity for `E^i_{n,t}` (`2 ≤ n`):
`(t + 1) + ∑ i : Fin n, det (E^i_{n,t}) = (t + 1) + det (E_{n,t})`. -/
theorem sum_det_colReplaceOnes_matrixE [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (t + 1) + ∑ i : Fin n, (colReplaceOnes (matrixE n t) i).det =
      (t + 1) + (matrixE n t).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [Finset.sum_eq_single 0]
  · rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from rfl,
      det_colReplaceOnes_matrixE_zero hn t, det_matrixE hn t]
  · intro i _ hi
    exact det_colReplaceOnes_matrixE_of_ne_zero hn t hi
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end ColumnReplaced

/-! ### 2. Fibonacci-Hessenberg-Lorentz Matrices (Section 2, Conclusions 1–3, Table 3) -/

section LorentzProducts

variable {R : Type*}

/-- **Section 2, Conclusion 1:** The Fibonacci-Hessenberg-Lorentz product
`CD_{n,t} = C_{n,t} ⬝_L D_{n,t}`. -/
def matrixCD [Ring R] (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  lorentzMul (matrixC n t) (matrixD n t)

/-- Definitional equation for `matrixCD`. -/
theorem matrixCD_def [Ring R] (n : ℕ) (t : R) :
    matrixCD n t = lorentzMul (matrixC n t) (matrixD n t) :=
  rfl

/-- **Section 2, Conclusion 2:** The Fibonacci-Hessenberg-Lorentz product
`EF_{n,t} = E_{n,t} ⬝_L F_{n,t}`. -/
def matrixEF [Ring R] (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  lorentzMul (matrixE n t) (matrixF n t)

/-- Definitional equation for `matrixEF`. -/
theorem matrixEF_def [Ring R] (n : ℕ) (t : R) :
    matrixEF n t = lorentzMul (matrixE n t) (matrixF n t) :=
  rfl

/-- **Section 2, Conclusion 3:** The Fibonacci-Hessenberg-Lorentz product
`GH_{n,t} = G_{n,t} ⬝_L H_{n,t}`. -/
def matrixGH [Ring R] (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  lorentzMul (matrixG n t) (matrixH n t)

/-- Definitional equation for `matrixGH`. -/
theorem matrixGH_def [Ring R] (n : ℕ) (t : R) :
    matrixGH n t = lorentzMul (matrixG n t) (matrixH n t) :=
  rfl

/-- Explicit `1 × 1` realization `CD_{1,t} = (-t^2 - 2t - 1)`. -/
theorem matrixCD_one_apply [CommRing R] (t : R) :
    matrixCD 1 t 0 0 = -t ^ 2 - 2 * t - 1 := by
  simp [matrixCD_def, lorentzMul_apply, matrixC_apply, matrixD_apply, sq]
  ring

/-- Explicit `2 × 2` realization `CD_{2,t} = ((-3, t + 3), (t - 1, t^2 + 2t + 2))`. -/
theorem matrixCD_two_entries [CommRing R] (t : R) :
    matrixCD 2 t 0 0 = -3 ∧ matrixCD 2 t 0 1 = t + 3 ∧
      matrixCD 2 t 1 0 = t - 1 ∧ matrixCD 2 t 1 1 = t ^ 2 + 2 * t + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [matrixCD_def, lorentzMul_apply, Fin.sum_univ_two,
      matrixC_apply, matrixD_apply, sq]
    ring

/-- Explicit `3 × 3` realization `CD_{3,t}` (Section 2, Proof of Conclusion 1). -/
theorem matrixCD_three_entries [CommRing R] (t : R) :
    matrixCD 3 t 0 0 = -3 ∧ matrixCD 3 t 0 1 = 4 ∧ matrixCD 3 t 0 2 = -1 ∧
      matrixCD 3 t 1 0 = 1 ∧ matrixCD 3 t 1 1 = 6 ∧ matrixCD 3 t 1 2 = t - 1 ∧
      matrixCD 3 t 2 0 = t ∧ matrixCD 3 t 2 1 = t + 4 ∧ matrixCD 3 t 2 2 = t ^ 2 + 2 * t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [matrixCD_def, lorentzMul_apply, lorentzSign_def,
    Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
    one_ne_zero, Nat.reduceEqDiff, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
    not_lt_of_gt, ↓reduceIte, matrixC_apply, matrixD_apply, sq]
  all_goals norm_num
  all_goals first | done | ring

/-- Explicit `1 × 1` realization `EF_{1,t} = (-t^2 - 2t - 1)`. -/
theorem matrixEF_one_apply [CommRing R] (t : R) :
    matrixEF 1 t 0 0 = -t ^ 2 - 2 * t - 1 := by
  simp [matrixEF_def, lorentzMul_apply, matrixE_apply, matrixF_apply, sq]
  ring

/-- Explicit `2 × 2` realization `EF_{2,t} = ((-1, -t), (-t - 3, t^2 + 2t + 2))`. -/
theorem matrixEF_two_entries [CommRing R] (t : R) :
    matrixEF 2 t 0 0 = -1 ∧ matrixEF 2 t 0 1 = -t ∧
      matrixEF 2 t 1 0 = -t - 3 ∧ matrixEF 2 t 1 1 = t ^ 2 + 2 * t + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [matrixEF_def, lorentzMul_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, matrixE_apply, matrixF_apply, lorentzSign_def, sq]
    ring

/-- Explicit `1 × 1` realization `GH_{1,t} = (-t^2 - 2t - 1)`. -/
theorem matrixGH_one_apply [CommRing R] (t : R) :
    matrixGH 1 t 0 0 = -t ^ 2 - 2 * t - 1 := by
  simp [matrixGH_def, lorentzMul_apply, matrixG_apply, matrixH_apply, sq]
  ring

/-- Explicit `2 × 2` realization `GH_{2,t} = ((0, -t - 2), (-t, t^2 + 2t + 2))`. -/
theorem matrixGH_two_entries [CommRing R] (t : R) :
    matrixGH 2 t 0 0 = 0 ∧ matrixGH 2 t 0 1 = -t - 2 ∧
      matrixGH 2 t 1 0 = -t ∧ matrixGH 2 t 1 1 = t ^ 2 + 2 * t + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [matrixGH_def, lorentzMul_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, matrixG_apply, matrixH_apply, lorentzSign_def, sq]
    ring

/-- **Section 2, Conclusion 1 (`1 ≤ n`):**
`det (CD_{n,t}) = -F_{n+1} F_{2n-1} t^2 - (F_{n+1} F_{2n} + F_n F_{2n-1}) t - F_n F_{2n}`. -/
theorem det_matrixCD [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (matrixCD n t).det =
      -((Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) * t ^ 2 -
        ((Nat.fib (n + 1) : R) * (Nat.fib (2 * n) : R) +
          (Nat.fib n : R) * (Nat.fib (2 * n - 1) : R)) * t -
        (Nat.fib n : R) * (Nat.fib (2 * n) : R) := by
  rw [matrixCD_def, det_lorentzMul hn, det_matrixC hn, det_matrixD hn]
  ring

/-- **Section 2, Conclusion 2 (`n = 1`):** `det (EF_{1,t}) = -t^2 - 2t - 1`. -/
theorem det_matrixEF_one [CommRing R] (t : R) :
    (matrixEF 1 t).det = -t ^ 2 - 2 * t - 1 := by
  rw [matrixEF_def, det_lorentzMul le_rfl, det_matrixE_one, det_matrixF le_rfl]
  simp
  ring

/-- **Section 2, Conclusion 2 (`2 ≤ n`):**
`det (EF_{n,t}) =
  -F_{2n-2} F_{n+1} t^2 - (F_{2n-2} F_n + F_{n+1} F_{2n-1}) t - F_{2n-1} F_n`. -/
theorem det_matrixEF [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (matrixEF n t).det =
      -((Nat.fib (2 * n - 2) : R) * (Nat.fib (n + 1) : R)) * t ^ 2 -
        ((Nat.fib (2 * n - 2) : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) * t -
        (Nat.fib (2 * n - 1) : R) * (Nat.fib n : R) := by
  rw [matrixEF_def, det_lorentzMul (by omega), det_matrixE hn, det_matrixF (by omega)]
  ring

/-- **Section 2, Conclusion 3 (`n = 1`):** `det (GH_{1,t}) = -t^2 - 2t - 1`. -/
theorem det_matrixGH_one [CommRing R] (t : R) :
    (matrixGH 1 t).det = -t ^ 2 - 2 * t - 1 := by
  rw [matrixGH_def, det_lorentzMul le_rfl, det_matrixG_one, det_matrixH_one]
  ring

/-- **Section 2, Conclusion 3 (`2 ≤ n`):**
`det (GH_{n,t}) =
  -F_{n-1} F_{2n-2} t^2 - (F_{n-2} F_{2n-2} + F_{n-1} F_{2n-1}) t - F_{n-2} F_{2n-1}`. -/
theorem det_matrixGH [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (matrixGH n t).det =
      -((Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 2) : R)) * t ^ 2 -
        ((Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 2) : R) +
          (Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 1) : R)) * t -
        (Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 1) : R) := by
  rw [matrixGH_def, det_lorentzMul (by omega), det_matrixG hn, det_matrixH hn]
  ring

/-- **Table 3 (`CD_{n,-1}`, `1 ≤ n`):**
`det (CD_{n,-1}) = -F_{n+1} F_{2n-1} + (F_{n+1} F_{2n} + F_n F_{2n-1}) - F_n F_{2n}`. -/
theorem det_matrixCD_neg_one [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (matrixCD (R := R) n (-1)).det =
      -((Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) +
        ((Nat.fib (n + 1) : R) * (Nat.fib (2 * n) : R) +
          (Nat.fib n : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib n : R) * (Nat.fib (2 * n) : R) := by
  rw [det_matrixCD hn]
  ring

/-- **Table 3 (`CD_{n,0}`, `1 ≤ n`):** `det (CD_{n,0}) = -F_n F_{2n}`. -/
theorem det_matrixCD_zero [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (matrixCD (R := R) n 0).det = -((Nat.fib n : R) * (Nat.fib (2 * n) : R)) := by
  rw [det_matrixCD hn]
  ring

/-- **Table 3 (`CD_{n,1}`, `1 ≤ n`):**
`det (CD_{n,1}) = -F_{n+1} F_{2n-1} - (F_{n+1} F_{2n} + F_n F_{2n-1}) - F_n F_{2n}`. -/
theorem det_matrixCD_one [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (matrixCD (R := R) n 1).det =
      -((Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        ((Nat.fib (n + 1) : R) * (Nat.fib (2 * n) : R) +
          (Nat.fib n : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib n : R) * (Nat.fib (2 * n) : R) := by
  rw [det_matrixCD hn]
  ring

/-- **Table 3 (`CD_{n,2}`, `1 ≤ n`):**
`det (CD_{n,2}) = -4 F_{n+1} F_{2n-1} - 2 (F_{n+1} F_{2n} + F_n F_{2n-1}) - F_n F_{2n}`. -/
theorem det_matrixCD_two [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (matrixCD (R := R) n 2).det =
      -4 * ((Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        2 * ((Nat.fib (n + 1) : R) * (Nat.fib (2 * n) : R) +
          (Nat.fib n : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib n : R) * (Nat.fib (2 * n) : R) := by
  rw [det_matrixCD hn]
  ring

/-- **Table 3 (`EF_{n,-1}`, `2 ≤ n`):**
`det (EF_{n,-1}) = -F_{2n-2} F_{n+1} + (F_{2n-2} F_n + F_{n+1} F_{2n-1}) - F_{2n-1} F_n`. -/
theorem det_matrixEF_neg_one [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixEF (R := R) n (-1)).det =
      -((Nat.fib (2 * n - 2) : R) * (Nat.fib (n + 1) : R)) +
        ((Nat.fib (2 * n - 2) : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (2 * n - 1) : R) * (Nat.fib n : R) := by
  rw [det_matrixEF hn]
  ring

/-- **Table 3 (`EF_{n,0}`, `2 ≤ n`):** `det (EF_{n,0}) = -F_{2n-1} F_n`. -/
theorem det_matrixEF_zero [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixEF (R := R) n 0).det = -((Nat.fib (2 * n - 1) : R) * (Nat.fib n : R)) := by
  rw [det_matrixEF hn]
  ring

/-- **Table 3 (`EF_{n,1}`, `2 ≤ n`):**
`det (EF_{n,1}) = -F_{2n-2} F_{n+1} - (F_{2n-2} F_n + F_{n+1} F_{2n-1}) - F_{2n-1} F_n`. -/
theorem det_matrixEF_one_val [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixEF (R := R) n 1).det =
      -((Nat.fib (2 * n - 2) : R) * (Nat.fib (n + 1) : R)) -
        ((Nat.fib (2 * n - 2) : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (2 * n - 1) : R) * (Nat.fib n : R) := by
  rw [det_matrixEF hn]
  ring

/-- **Table 3 (`EF_{n,2}`, `2 ≤ n`):**
`det (EF_{n,2}) = -4 F_{2n-2} F_{n+1} - 2 (F_{2n-2} F_n + F_{n+1} F_{2n-1}) - F_{2n-1} F_n`. -/
theorem det_matrixEF_two [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixEF (R := R) n 2).det =
      -4 * ((Nat.fib (2 * n - 2) : R) * (Nat.fib (n + 1) : R)) -
        2 * ((Nat.fib (2 * n - 2) : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (2 * n - 1) : R) * (Nat.fib n : R) := by
  rw [det_matrixEF hn]
  ring

/-- **Table 3 (`GH_{n,-1}`, `2 ≤ n`):**
`det (GH_{n,-1}) = -F_{n-1} F_{2n-2} + (F_{n-2} F_{2n-2} + F_{n-1} F_{2n-1}) - F_{n-2} F_{2n-1}`. -/
theorem det_matrixGH_neg_one [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixGH (R := R) n (-1)).det =
      -((Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 2) : R)) +
        ((Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 2) : R) +
          (Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 1) : R) := by
  rw [det_matrixGH hn]
  ring

/-- **Table 3 (`GH_{n,0}`, `2 ≤ n`):** `det (GH_{n,0}) = -F_{n-2} F_{2n-1}`. -/
theorem det_matrixGH_zero [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixGH (R := R) n 0).det = -((Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 1) : R)) := by
  rw [det_matrixGH hn]
  ring

/-- **Table 3 (`GH_{n,1}`, `2 ≤ n`):**
`det (GH_{n,1}) = -F_{n-1} F_{2n-2} - (F_{n-2} F_{2n-2} + F_{n-1} F_{2n-1}) - F_{n-2} F_{2n-1}`. -/
theorem det_matrixGH_one_val [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixGH (R := R) n 1).det =
      -((Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 2) : R)) -
        ((Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 2) : R) +
          (Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 1) : R) := by
  rw [det_matrixGH hn]
  ring

/-- **Table 3 (`GH_{n,2}`, `2 ≤ n`):**
`det (GH_{n,2}) = -4 F_{n-1} F_{2n-2} - 2 (F_{n-2} F_{2n-2} + F_{n-1} F_{2n-1}) - F_{n-2} F_{2n-1}`.
-/
theorem det_matrixGH_two [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (matrixGH (R := R) n 2).det =
      -4 * ((Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 2) : R)) -
        2 * ((Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 2) : R) +
          (Nat.fib (n - 1) : R) * (Nat.fib (2 * n - 1) : R)) -
        (Nat.fib (n - 2) : R) * (Nat.fib (2 * n - 1) : R) := by
  rw [det_matrixGH hn]
  ring

end LorentzProducts

end Papers.arxiv_2410_22915
