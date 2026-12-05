module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.MatrixBridge
public import Papers.arxiv_2406_07557.Models
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Primary Degenerations of Five-Dimensional Noncommutative Heisenberg Algebras

This module formalizes all 32 primary degenerations from the degeneration table, the Figure 1
edge $\mathfrak{H}_{13}^{-1;-1} \to \mathfrak{H}_{03}^{-1}$, the universal degeneration to the
zero algebra $\mathbb{C}^5$, and errata counterexamples for two printed parametric bases in the
degeneration table of Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg
algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`). Every theorem is proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.congDeg_h02_h01` .. `Papers.arxiv_2406_07557.congDeg_h15_h10` and
  `Papers.arxiv_2406_07557.congDeg_h13_neg_one_neg_one_h03_neg_one`: all 32 primary matrix
  congruence degenerations from the table plus the Figure 1 edge
  $\mathfrak{H}_{13}^{-1;-1} \to \mathfrak{H}_{03}^{-1}$, including repaired bases for Rows 27
  (`congDeg_h13_h10`, `congDeg_h13_h10_of_canonical`) and 29 (`congDeg_h14_h10`).
* `Papers.arxiv_2406_07557.degeneratesTo_heisenberg_of_congDeg`,
  `Papers.arxiv_2406_07557.degeneratesTo_zero_model`: lifting congruence degenerations to
  `AlgebraVariety.DegeneratesTo` on five-dimensional noncommutative Heisenberg algebras and
  universal degeneration to `0`.
* `Papers.arxiv_2406_07557.P27_printed`, `Papers.arxiv_2406_07557.P29_printed`,
  `Papers.arxiv_2406_07557.erratum_row27_printed_basis_diverges`,
  `Papers.arxiv_2406_07557.erratum_row29_printed_basis_limit_ne`: explicit verification that
  the printed parametric bases in Rows 27 and 29 fail to converge to $\mathfrak{H}_{10}$.

## Source correspondence

* `main.tex`, line 619 (Figure 1 edge
  $\mathfrak{H}_{13}^{-1;-1} \to \mathfrak{H}_{03}^{-1}$) and lines 645–893 (primary degeneration
  table, 32 rows).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Private Algebraic and Limit Helpers -/

section Helpers

private lemma det_fin4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private lemma congMul_apply {R : Type*} [CommRing R]
    (P A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (P * A * Pᵀ) i j = ∑ r : Fin 4, ∑ s : Fin 4, P i r * A r s * P j s := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma congruenceDegeneratesTo_of_quad_poly {A B C₁ C₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (P : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (hdet : ∀ t : ℂ, t ≠ 0 → (P t).det ≠ 0)
    (heq : ∀ t : ℂ, t ≠ 0 → P t * A * (P t)ᵀ = B + t • C₁ + (t ^ 2) • C₂) :
    Matrix.CongruenceDegeneratesTo A B := by
  refine Matrix.congruenceDegeneratesTo_of_tendsto hdet ?_
  have ht : Filter.Tendsto (fun t : ℂ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have htend : Filter.Tendsto (fun t : ℂ ↦ B + t • C₁ + (t ^ 2) • C₂)
      (nhdsWithin 0 {0}ᶜ) (nhds B) := by
    simpa using ((tendsto_const_nhds (x := B)).add (ht.smul (tendsto_const_nhds (x := C₁)))).add
      ((ht.pow 2).smul (tendsto_const_nhds (x := C₂)))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact (heq t ht0).symm

private def mat4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
    | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33

@[simp] private lemma mat4_apply
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) (i j : Fin 4) :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 i j =
      match i, j with
      | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
      | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
      | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
      | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33 := rfl

private lemma det_mat4
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) :
    (mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33).det =
      a00 * (a11 * a22 * a33 - a11 * a23 * a32 - a12 * a21 * a33 +
        a12 * a23 * a31 + a13 * a21 * a32 - a13 * a22 * a31) -
      a01 * (a10 * a22 * a33 - a10 * a23 * a32 - a12 * a20 * a33 +
        a12 * a23 * a30 + a13 * a20 * a32 - a13 * a22 * a30) +
      a02 * (a10 * a21 * a33 - a10 * a23 * a31 - a11 * a20 * a33 +
        a11 * a23 * a30 + a13 * a20 * a31 - a13 * a21 * a30) -
      a03 * (a10 * a21 * a32 - a10 * a22 * a31 - a11 * a20 * a32 +
        a11 * a22 * a30 + a12 * a20 * a31 - a12 * a21 * a30) := by
  rw [det_fin4]; rfl

private lemma congDeg_quad {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (C₁ C₂ : Matrix (Fin 4) (Fin 4) ℂ) (P : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : ∀ t : ℂ, t ≠ 0 → (P t).det ≠ 0)
    (heq : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin 4,
      (P t * A * (P t)ᵀ) i j = B i j + t * C₁ i j + t ^ 2 * C₂ i j) :
    Matrix.CongruenceDegeneratesTo A B := by
  refine congruenceDegeneratesTo_of_quad_poly (C₁ := C₁) (C₂ := C₂) P hdet fun t ht ↦ ?_
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact heq t ht i j

private lemma congDeg_lin {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (C₁ : Matrix (Fin 4) (Fin 4) ℂ) (P : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : ∀ t : ℂ, t ≠ 0 → (P t).det ≠ 0)
    (heq : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin 4,
      (P t * A * (P t)ᵀ) i j = B i j + t * C₁ i j) :
    Matrix.CongruenceDegeneratesTo A B :=
  congDeg_quad C₁ 0 P hdet fun t ht i j ↦ by simp [heq t ht i j]

private lemma congDeg_sq {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (C₂ : Matrix (Fin 4) (Fin 4) ℂ) (P : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : ∀ t : ℂ, t ≠ 0 → (P t).det ≠ 0)
    (heq : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin 4,
      (P t * A * (P t)ᵀ) i j = B i j + t ^ 2 * C₂ i j) :
    Matrix.CongruenceDegeneratesTo A B :=
  congDeg_quad 0 C₂ P hdet fun t ht i j ↦ by simp [heq t ht i j]

private lemma ne_zero_of_eq (b : ℂ) {a : ℂ} (hb : b ≠ 0) (h : a = b) : a ≠ 0 := h ▸ hb
private lemma one_add_ne_zero {z : ℂ} (hz : z ≠ -1) : 1 + z ≠ 0 :=
  fun h ↦ hz (by linear_combination h)
private lemma one_sub_ne_zero {z : ℂ} (hz : z ≠ 1) : 1 - z ≠ 0 :=
  fun h ↦ hz (by linear_combination -h)

private lemma congMul_matH02 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH02 * Pᵀ) i j = -P i 0 * P j 1 + P i 1 * P j 0 + P i 1 * P j 1 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH03 (lam : ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH03 lam * Pᵀ) i j = P i 0 * P j 1 + lam * P i 1 * P j 0 := by
  rw [congMul_apply]
  simp only [Fin.sum_univ_four, matH03_apply, Fin.isValue, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one]; ring
private lemma congMul_matH04 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH04 * Pᵀ) i j =
      P i 0 * P j 0 - P i 1 * P j 2 + P i 2 * P j 1 + P i 2 * P j 2 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH05 (lam : ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH05 lam * Pᵀ) i j = P i 0 * P j 0 + P i 1 * P j 2 + lam * P i 2 * P j 1 := by
  rw [congMul_apply]
  simp only [Fin.sum_univ_four, matH05_apply, Fin.isValue, Fin.reduceEq, and_self, and_false,
    false_and, or_true, or_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  ring
private lemma congMul_matH06 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH06 * Pᵀ) i j = P i 0 * P j 1 + P i 1 * P j 2 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]
private lemma congMul_matH07 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH07 * Pᵀ) i j =
      P i 0 * P j 2 - P i 1 * P j 1 - P i 1 * P j 2 + P i 2 * P j 0 + P i 2 * P j 1 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH08 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH08 * Pᵀ) i j =
      -P i 0 * P j 3 + P i 1 * P j 2 + P i 1 * P j 3 - P i 2 * P j 1 -
        P i 2 * P j 2 + P i 3 * P j 0 + P i 3 * P j 1 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH09 (lam : ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH09 lam * Pᵀ) i j =
      P i 0 * P j 2 + P i 1 * P j 3 + lam * P i 2 * P j 0 + P i 2 * P j 1 +
        lam * P i 3 * P j 1 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH10 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH10 * Pᵀ) i j = P i 0 * P j 0 + P i 1 * P j 2 + P i 2 * P j 3 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]
private lemma congMul_matH11 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH11 * Pᵀ) i j =
      P i 0 * P j 0 + P i 1 * P j 3 - P i 2 * P j 2 - P i 2 * P j 3 +
        P i 3 * P j 1 + P i 3 * P j 2 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH12 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH12 * Pᵀ) i j =
      -P i 0 * P j 1 + P i 1 * P j 0 + P i 1 * P j 1 - P i 2 * P j 3 +
        P i 3 * P j 2 + P i 3 * P j 3 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH13 (lam mu : ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH13 lam mu * Pᵀ) i j =
      P i 0 * P j 1 + mu * P i 1 * P j 0 + P i 2 * P j 3 + lam * P i 3 * P j 2 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH14 (lam : ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH14 lam * Pᵀ) i j =
      P i 0 * P j 1 + lam * P i 1 * P j 0 - P i 2 * P j 3 + P i 3 * P j 2 +
        P i 3 * P j 3 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]; ring
private lemma congMul_matH15 (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (P * matH15 * Pᵀ) i j = P i 0 * P j 1 + P i 1 * P j 2 + P i 2 * P j 3 := by
  rw [congMul_apply]; simp [Fin.sum_univ_four]

end Helpers

/-! ### Primary Matrix Congruence Degenerations (Rows 1–32 and Figure 1 Edge) -/

section PrimaryDegenerations

/-- Row 1: $\mathfrak{H}_{02} \to \mathfrak{H}_{01}$. -/
theorem congDeg_h02_h01 : Matrix.CongruenceDegeneratesTo matH02 matH01 := by
  refine congDeg_lin (mat4 0 1 0 0 (-1) 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 0 1 0 0 t 0 0 0 0 0 1 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH02]; fin_cases i <;> fin_cases j <;> simp [matH01_apply]

/-- Row 2: $\mathfrak{H}_{02} \to \mathfrak{H}_{03}^{-1}$. -/
theorem congDeg_h02_h03_neg_one : Matrix.CongruenceDegeneratesTo matH02 (matH03 (-1)) := by
  refine congDeg_sq (mat4 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (1 / t) 0 0 0 0 (-t) 0 0 0 0 1 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH02]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH03_apply] <;> norm_num <;> field_simp [ht]

/-- Row 3: $\mathfrak{H}_{03}^{\lambda \neq -1} \to \mathfrak{H}_{01}$. -/
theorem congDeg_h03_h01 {lam : ℂ} (hlam : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH03 lam) matH01 := by
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hlam
  refine congDeg_lin (mat4 0 1 0 0 lam 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 1 (1 / (1 + lam)) 0 0 0 t 0 0 0 0 1 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH03]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH01_apply] <;> norm_num <;> field_simp [h1p]

/-- Row 4: $\mathfrak{H}_{04} \to \mathfrak{H}_{05}^{-1}$. -/
theorem congDeg_h04_h05_neg_one : Matrix.CongruenceDegeneratesTo matH04 (matH05 (-1)) := by
  refine congDeg_sq (mat4 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)
    (fun t ↦ mat4 1 0 0 0 0 (1 / t) 0 0 0 0 (-t) 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH04]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH05_apply] <;> norm_num <;> field_simp [ht]

/-- Row 5: $\mathfrak{H}_{04} \to \mathfrak{H}_{06}$. -/
theorem congDeg_h04_h06 : Matrix.CongruenceDegeneratesTo matH04 matH06 := by
  refine congDeg_sq (mat4 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0)
    (fun t ↦ mat4 t (Complex.I * t) 0 0 (1 / (2 * t)) 0 (Complex.I / (2 * t)) 0
      t (-Complex.I * t) 0 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; field_simp [ht]; ring_nf; simp [Complex.I_sq])) ?_
  intro t ht i j; rw [congMul_matH04]
  fin_cases i <;> fin_cases j <;> simp only [mat4_apply, matH06_apply] <;> norm_num <;>
    field_simp [ht] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Row 6: $\mathfrak{H}_{05}^{-1} \to \mathfrak{H}_{02}$. -/
theorem congDeg_h05_neg_one_h02 : Matrix.CongruenceDegeneratesTo (matH05 (-1)) matH02 := by
  refine congDeg_lin (mat4 0 0 (-1) 0 0 0 0 0 1 0 0 0 0 0 0 0)
    (fun t ↦ mat4 0 1 0 0 1 0 (-1) 0 0 0 (-t) 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH05]; fin_cases i <;> fin_cases j <;> simp [matH02_apply]

/-- Row 7: $\mathfrak{H}_{05}^{1} \to \mathfrak{H}_{03}^{1}$. -/
theorem congDeg_h05_one_h03_one : Matrix.CongruenceDegeneratesTo (matH05 1) (matH03 1) := by
  refine congDeg_sq (mat4 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)
    (fun t ↦ mat4 0 1 0 0 0 0 1 0 t 0 0 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH05]
  fin_cases i <;> fin_cases j <;> simp only [mat4_apply, matH03_apply] <;> norm_num; ring

/-- Row 8: $\mathfrak{H}_{05}^{\lambda \neq \pm 1} \to \mathfrak{H}_{06}$. -/
theorem congDeg_h05_h06 {lam : ℂ} (h1 : lam ≠ 1) (hm1 : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH05 lam) matH06 := by
  have h1m : 1 - lam ≠ 0 := one_sub_ne_zero h1
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hm1
  refine congDeg_sq (mat4 1 0 (-lam) 0 0 0 0 0 (-lam) 0 (lam ^ 2) 0 0 0 0 0)
    (fun t ↦ mat4 t 0 (-1 / (1 - lam)) 0
      (1 / ((1 - lam) * t)) 1 (-1 / ((1 - lam) ^ 2 * (1 + lam) * t ^ 2)) 0
      (-lam * t) 0 (1 / (1 - lam)) 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; field_simp [ht, h1m, h1p]; ring)) ?_
  intro t ht i j; rw [congMul_matH05]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH06_apply] <;> norm_num <;> field_simp [ht, h1m, h1p] <;> ring

/-- Row 9: $\mathfrak{H}_{06} \to \mathfrak{H}_{02}$. -/
theorem congDeg_h06_h02 : Matrix.CongruenceDegeneratesTo matH06 matH02 := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (-1) 0 1 0 0 1 1 0 0 0 t 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH06]; fin_cases i <;> fin_cases j <;> simp [matH02_apply]

/-- Row 10: $\mathfrak{H}_{06} \to \mathfrak{H}_{03}^{\lambda}$. -/
theorem congDeg_h06_h03 (lam : ℂ) : Matrix.CongruenceDegeneratesTo matH06 (matH03 lam) := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 1 0 lam 0 0 1 0 0 0 0 t 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH06]; fin_cases i <;> fin_cases j <;> simp [matH03_apply]

/-- Row 11: $\mathfrak{H}_{07} \to \mathfrak{H}_{05}^{1}$. -/
theorem congDeg_h07_h05_one : Matrix.CongruenceDegeneratesTo matH07 (matH05 1) := by
  refine congDeg_lin (mat4 0 0 (-Complex.I) 0 0 0 0 0 Complex.I 0 0 0 0 0 0 0)
    (fun t ↦ mat4 0 Complex.I 0 0 (1 / t) 0 0 0 0 0 t 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH07]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH05_apply] <;> norm_num <;> field_simp [ht]

/-- Row 12: $\mathfrak{H}_{07} \to \mathfrak{H}_{06}$. -/
theorem congDeg_h07_h06 : Matrix.CongruenceDegeneratesTo matH07 matH06 := by
  refine congDeg_sq (mat4 0 0 (-1 / 4) 0 0 0 0 0 (1 / 4) 0 (-1) 0 0 0 0 0)
    (fun t ↦ mat4 0 0 (t / 4) 0 (2 / t) (2 / t) (1 / t) 0 0 (-t) (-3 * t / 4) 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-t / 2) (div_ne_zero (neg_ne_zero.mpr ht) two_ne_zero)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH07]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH06_apply] <;> norm_num <;> field_simp [ht] <;> ring

/-- Row 13: $\mathfrak{H}_{08} \to \mathfrak{H}_{10}$. -/
theorem congDeg_h08_h10 : Matrix.CongruenceDegeneratesTo matH08 matH10 := by
  refine congDeg_lin (mat4 0 (-Complex.I) 0 (-Complex.I) Complex.I 0 0 0 0 0 0 0 Complex.I 0 0 0)
    (fun t ↦ mat4 0 0 Complex.I 0 (-t) t 0 0 0 0 0 (1 / (2 * t)) t t 0 0)
    (fun t ht ↦ ne_zero_of_eq (Complex.I * t) (mul_ne_zero Complex.I_ne_zero ht)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH08]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH10_apply] <;> norm_num <;> field_simp [ht] <;> ring

/-- Row 14: $\mathfrak{H}_{08} \to \mathfrak{H}_{12}$. -/
theorem congDeg_h08_h12 : Matrix.CongruenceDegeneratesTo matH08 matH12 := by
  refine congDeg_quad
    (mat4 0 0 0 (-2 * Complex.I) 0 0 (-Complex.I) 0 0 (-Complex.I) 0 0 (-2 * Complex.I) 0 0 0)
    (mat4 (-4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 0 0 (2 * t) 0 0 (1 / (2 * t)) 0 t 0 0 0 (-2 * Complex.I * t ^ 2)
      (-Complex.I / (2 * t ^ 2)) 0 Complex.I 0)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num)
      (by rw [det_mat4]; field_simp [ht]; ring_nf; simp [Complex.I_sq])) ?_
  intro t ht i j; rw [congMul_matH08]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH12_apply] <;> norm_num <;>
    field_simp [ht] <;> ring_nf <;> simp [Complex.I_sq]

/-- Row 15: $\mathfrak{H}_{09}^{\lambda \neq \pm 1} \to \mathfrak{H}_{10}$. -/
theorem congDeg_h09_h10 {lam : ℂ} (h1 : lam ≠ 1) (hm1 : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH09 lam) matH10 := by
  have h1m : 1 - lam ≠ 0 := one_sub_ne_zero h1
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hm1
  refine congDeg_lin (mat4 0 1 0 (-lam) lam 0 0 0 0 0 0 0 (-lam ^ 2) 0 0 0)
    (fun t ↦ mat4 1 0 (1 / (1 + lam)) (lam / ((1 - lam) * (1 + lam) ^ 2)) 0 0 t 0
      0 (1 / t) (-1 / ((1 - lam) * (1 + lam) ^ 2 * t)) (1 / ((1 - lam) * (1 + lam) ^ 3 * t))
      0 0 (-lam * t) t)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH09]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH10_apply] <;> norm_num <;> field_simp [ht, h1m, h1p] <;> ring

/-- Row 16: $\mathfrak{H}_{09}^{\lambda} \to \mathfrak{H}_{13}^{\lambda;\lambda}$. -/
theorem congDeg_h09_h13_diag (lam : ℂ) :
    Matrix.CongruenceDegeneratesTo (matH09 lam) (matH13 lam lam) := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (1 / t) 0 0 0 0 0 t 0 0 1 0 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH09]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH13_apply] <;> norm_num <;> field_simp [ht]

/-- Row 17: $\mathfrak{H}_{09}^{1} \to \mathfrak{H}_{07}$. -/
theorem congDeg_h09_one_h07 : Matrix.CongruenceDegeneratesTo (matH09 1) matH07 := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 0 (1 / 2) 0 0 0 0 0 (1 / 2) 2 0)
    (fun t ↦ mat4 0 0 0 (1 / 2) (1 / 2) 0 (-1) (1 / 2) 0 2 0 0 0 0 t 0)
    (fun t ht ↦ ne_zero_of_eq (-t / 2) (div_ne_zero (neg_ne_zero.mpr ht) two_ne_zero)
      (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH09]
  fin_cases i <;> fin_cases j <;> simp only [mat4_apply, matH07_apply] <;> norm_num; ring

/-- Row 18: $\mathfrak{H}_{10} \to \mathfrak{H}_{04}$. -/
theorem congDeg_h10_h04 : Matrix.CongruenceDegeneratesTo matH10 matH04 := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0)
    (fun t ↦ mat4 1 0 0 0 0 (-1) 0 1 0 1 1 0 0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH10]; fin_cases i <;> fin_cases j <;> simp [matH04_apply]

/-- Row 19: $\mathfrak{H}_{10} \to \mathfrak{H}_{05}^{\lambda}$. -/
theorem congDeg_h10_h05 (lam : ℂ) : Matrix.CongruenceDegeneratesTo matH10 (matH05 lam) := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0)
    (fun t ↦ mat4 1 0 0 0 0 1 0 lam 0 0 1 0 0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH10]; fin_cases i <;> fin_cases j <;> simp [matH05_apply]

/-- Row 20: $\mathfrak{H}_{10} \to \mathfrak{H}_{07}$ (`main.tex:792` prints a spurious
superscript $\lambda$ on $\mathfrak{H}_{07}$). -/
theorem congDeg_h10_h07 : Matrix.CongruenceDegeneratesTo matH10 matH07 := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0)
    (fun t ↦ mat4 0 1 0 1 Complex.I (-1) 0 1 0 0 1 0 0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq (-Complex.I * t)
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH10]; fin_cases i <;> fin_cases j <;> simp [matH07_apply]

/-- Row 21: $\mathfrak{H}_{11} \to \mathfrak{H}_{09}^{1}$. -/
theorem congDeg_h11_h09_one : Matrix.CongruenceDegeneratesTo matH11 (matH09 1) := by
  refine congDeg_sq (mat4 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (-2 * t) 0 0 0 0 0 0 t (-1 / (2 * t)) (1 / (2 * t)) (-1 / (2 * t)) 0
      0 (1 / t) 0 0)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH11]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH09_apply] <;> norm_num <;> field_simp [ht] <;> ring

/-- Row 22: $\mathfrak{H}_{11} \to \mathfrak{H}_{10}$. -/
theorem congDeg_h11_h10 : Matrix.CongruenceDegeneratesTo matH11 matH10 := by
  refine congDeg_sq (mat4 0 0 0 0 0 (-1) 0 1 0 0 0 0 0 1 0 (-1))
    (fun t ↦ mat4 1 0 0 0 0 t (-t) 0 0 0 0 (1 / (2 * t)) 0 t t 0)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH11]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH10_apply] <;> norm_num <;> field_simp [ht] <;> ring

/-- Row 23: $\mathfrak{H}_{12} \to \mathfrak{H}_{04}$. -/
theorem congDeg_h12_h04 : Matrix.CongruenceDegeneratesTo matH12 matH04 := by
  refine congDeg_lin (mat4 0 0 0 1 0 0 0 0 0 0 0 0 (-1) 0 0 0)
    (fun t ↦ mat4 0 1 0 0 0 0 1 0 0 0 0 1 t 0 0 0)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH12]; fin_cases i <;> fin_cases j <;> simp [matH04_apply]

/-- Row 24: $\mathfrak{H}_{12} \to \mathfrak{H}_{14}^{-1}$. -/
theorem congDeg_h12_h14_neg_one : Matrix.CongruenceDegeneratesTo matH12 (matH14 (-1)) := by
  refine congDeg_sq (mat4 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (1 / t) 0 0 0 0 (-t) 0 0 0 0 1 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH12]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH14_apply] <;> norm_num <;> field_simp [ht]

/-- Row 25: $\mathfrak{H}_{13}^{\lambda \neq -1;-1} \to \mathfrak{H}_{04}$ (`main.tex:833`
omits $\lambda \neq -1$, present in Figure 1 line 528, and prints a spurious $\lambda$ on
$\mathfrak{H}_{04}$). -/
theorem congDeg_h13_neg_one_right_h04 {lam : ℂ} (hlam : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH13 lam (-1)) matH04 := by
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hlam
  refine congDeg_lin (mat4 0 0 0 1 0 0 0 0 0 0 0 (-Complex.I) lam 0 (-Complex.I * lam) 0)
    (fun t ↦ mat4 0 ((1 - lam) / (1 + lam)) 1 (1 / (1 + lam)) 0 (-Complex.I) 0 0
      Complex.I (-(1 - lam) * Complex.I / (1 + lam)) (-Complex.I) (Complex.I / (1 + lam))
      0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; ring_nf; simp [Complex.I_sq])) ?_
  intro t _ i j; rw [congMul_matH13]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH04_apply] <;> norm_num <;>
    field_simp [h1p] <;> ring_nf; simp [Complex.I_sq]

/-- Row 26: $\mathfrak{H}_{13}^{\lambda \neq -1;\lambda} \to \mathfrak{H}_{05}^{\lambda}$
(`main.tex:841` omits $\lambda \neq -1$, present in Figure 1 line 529). -/
theorem congDeg_h13_diag_h05 {lam : ℂ} (hlam : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH13 lam lam) (matH05 lam) := by
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hlam
  refine congDeg_lin (mat4 0 0 0 1 0 0 0 0 0 0 0 0 lam 0 0 0)
    (fun t ↦ mat4 0 0 1 (1 / (1 + lam)) 1 0 0 0 0 1 0 0 0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq t ht (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH13]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH05_apply] <;> norm_num <;> field_simp [h1p]

/-- Row 27 (repaired): $\mathfrak{H}_{13}^{\lambda \neq -1;\mu \neq -1,\lambda} \to
\mathfrak{H}_{10}$ when $1 - \lambda\mu \neq 0$, using the corrected coefficient
$-\frac{1}{(\lambda-\mu)t} e_1$ in $E_3^t$. -/
theorem congDeg_h13_h10 {lam mu : ℂ} (hlam : lam ≠ -1) (hmu : mu ≠ -1)
    (hne : mu ≠ lam) (hprod : 1 - lam * mu ≠ 0) :
    Matrix.CongruenceDegeneratesTo (matH13 lam mu) matH10 := by
  have h1l : 1 + lam ≠ 0 := one_add_ne_zero hlam
  have h1m : 1 + mu ≠ 0 := one_add_ne_zero hmu
  have hlm : lam - mu ≠ 0 := sub_ne_zero.mpr hne.symm
  have hml : mu - lam ≠ 0 := sub_ne_zero.mpr hne
  have hprod' : 1 - mu * lam ≠ 0 := by rwa [mul_comm]
  refine congDeg_lin (mat4 0 1 0 (-lam) mu 0 0 0 0 0 0 0 (-lam * mu) 0 0 0)
    (fun t ↦ mat4 1 (1 / (1 + mu)) 0 ((1 - mu) / ((lam - mu) * (1 - lam * mu) * t))
      0 t 0 (1 / (lam - mu))
      (-1 / ((lam - mu) * t)) (-1 / ((1 + mu) * (1 - lam * mu) * t)) 1
        (1 / ((1 + lam) * (mu - lam) * (1 - lam * mu) * t ^ 2))
      0 (-lam * t) 0 (mu / (mu - lam)))
    (fun t ht ↦ ne_zero_of_eq t ht
      (by rw [det_mat4]; field_simp [ht, h1l, h1m, hlm, hml, hprod, hprod']; ring)) ?_
  intro t ht i j; rw [congMul_matH13]
  fin_cases i <;> fin_cases j <;> simp only [mat4_apply, matH10_apply] <;> norm_num <;>
    field_simp [ht, h1l, h1m, hlm, hml, hprod, hprod'] <;> ring

/-- Row 27 (canonical domain specialization): $\mathfrak{H}_{13}^{\lambda;\mu} \to
\mathfrak{H}_{10}$ for canonical `h13 lam mu` with $\lambda \neq -1$, $\mu \neq -1$, and
$\mu \neq \lambda$, deriving $1 - \lambda\mu \neq 0$ from `IsCanonical`. -/
theorem congDeg_h13_h10_of_canonical {lam mu : ℂ}
    (hm : (Heisenberg5Model.h13 lam mu).IsCanonical)
    (hlam : lam ≠ -1) (hmu : mu ≠ -1) (hne : mu ≠ lam) :
    Matrix.CongruenceDegeneratesTo (matH13 lam mu) matH10 := by
  rw [Heisenberg5Model.isCanonical_h13] at hm
  exact congDeg_h13_h10 hlam hmu hne
    (one_sub_mul_ne_zero_of_inClosedUnitHalfDisk hm.1 hm.2.1 hne)

/-- Row 28: $\mathfrak{H}_{14}^{-1} \to \mathfrak{H}_{05}^{-1}$. -/
theorem congDeg_h14_neg_one_h05_neg_one :
    Matrix.CongruenceDegeneratesTo (matH14 (-1)) (matH05 (-1)) := by
  refine congDeg_lin (mat4 0 0 0 1 0 0 0 0 0 0 0 0 (-1) 0 0 0)
    (fun t ↦ mat4 0 0 0 1 1 0 0 0 0 1 0 0 0 0 t 0)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH14]; fin_cases i <;> fin_cases j <;> simp [matH05_apply]

/-- Row 29 (repaired): $\mathfrak{H}_{14}^{\lambda \neq -1} \to \mathfrak{H}_{10}$, using the
corrected basis vector $E_4^t = \frac{1}{1+\lambda} e_2 - \lambda t e_3$. -/
theorem congDeg_h14_h10 {lam : ℂ} (hlam : lam ≠ -1) :
    Matrix.CongruenceDegeneratesTo (matH14 lam) matH10 := by
  have h1p : 1 + lam ≠ 0 := one_add_ne_zero hlam
  refine congDeg_lin (mat4 0 1 0 (-lam) (-1) 0 0 0 0 0 0 0 lam 0 0 0)
    (fun t ↦ mat4 0 (2 / ((1 + lam) ^ 2 * t)) ((1 - lam) / (1 + lam)) 1 0 (1 / (1 + lam)) t 0
      1 (-1 / ((1 + lam) ^ 3 * t ^ 2)) 0 (-1 / ((1 + lam) * t)) 0 (1 / (1 + lam)) (-lam * t) 0)
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; field_simp [ht, h1p]; ring)) ?_
  intro t ht i j; rw [congMul_matH14]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH10_apply] <;> norm_num <;> field_simp [ht, h1p] <;> ring

/-- Row 30: $\mathfrak{H}_{14}^{\lambda} \to \mathfrak{H}_{13}^{\lambda;-1}$. -/
theorem congDeg_h14_h13_neg_one_right (lam : ℂ) :
    Matrix.CongruenceDegeneratesTo (matH14 lam) (matH13 lam (-1)) := by
  refine congDeg_sq (mat4 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 0 0 0 t 0 0 (1 / t) 0 1 0 0 0 0 1 0 0)
    (fun t ht ↦ ne_zero_of_eq (-1) (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH14]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH13_apply] <;> norm_num <;> field_simp [ht]

/-- Row 31: $\mathfrak{H}_{15} \to \mathfrak{H}_{13}^{0;0}$. -/
theorem congDeg_h15_h13_zero_zero :
    Matrix.CongruenceDegeneratesTo matH15 (matH13 0 0) := by
  refine congDeg_lin (mat4 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 (1 / t) 0 0 0 0 t 0 0 0 0 1 0 0 0 0 1)
    (fun t ht ↦ ne_zero_of_eq 1 (by norm_num) (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH15]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH13_apply] <;> norm_num; field_simp [ht]

/-- Row 32: $\mathfrak{H}_{15} \to \mathfrak{H}_{10}$. -/
theorem congDeg_h15_h10 : Matrix.CongruenceDegeneratesTo matH15 matH10 := by
  refine congDeg_lin (mat4 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0)
    (fun t ↦ mat4 1 1 0 0 t 0 0 0 0 (1 / t) (-1 / t) (-1 / t) 0 0 0 (-t))
    (fun t ht ↦ ne_zero_of_eq (-t) (neg_ne_zero.mpr ht)
      (by rw [det_mat4]; field_simp [ht]; ring)) ?_
  intro t ht i j; rw [congMul_matH15]
  fin_cases i <;> fin_cases j <;>
    simp only [mat4_apply, matH10_apply] <;> norm_num <;> field_simp [ht] <;> ring

/-- Figure 1 edge (`main.tex:619`): $\mathfrak{H}_{13}^{-1;-1} \to \mathfrak{H}_{03}^{-1}$. -/
theorem congDeg_h13_neg_one_neg_one_h03_neg_one :
    Matrix.CongruenceDegeneratesTo (matH13 (-1) (-1)) (matH03 (-1)) := by
  refine congDeg_sq (mat4 0 0 0 0 0 0 0 0 0 0 0 1 0 0 (-1) 0)
    (fun t ↦ mat4 1 0 0 0 0 1 0 0 0 0 t 0 0 0 0 t)
    (fun t ht ↦ ne_zero_of_eq (t ^ 2) (pow_ne_zero 2 ht) (by rw [det_mat4]; ring)) ?_
  intro t _ i j; rw [congMul_matH13]
  fin_cases i <;> fin_cases j <;> simp only [mat4_apply, matH03_apply] <;> norm_num <;> ring

end PrimaryDegenerations

/-! ### Lifting to Five-Dimensional Heisenberg Algebras and Universal Zero Degeneration -/

section AlgebraDegenerations

/-- Lifting matrix congruence degenerations to Zariski degenerations of $(n+1)$-dimensional
noncommutative Heisenberg algebras over $\mathbb{C}$. -/
theorem degeneratesTo_heisenberg_of_congDeg {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.CongruenceDegeneratesTo M N) :
    DegeneratesTo (heisenbergStructOfMatrix M) (heisenbergStructOfMatrix N) :=
  (degeneratesTo_heisenbergStructOfMatrix_iff M N).mpr h

/-- Every nonzero five-dimensional noncommutative Heisenberg model degenerates to the zero
five-dimensional algebra $\mathbb{C}^5$. -/
theorem degeneratesTo_zero_model (m : Heisenberg5Model) :
    DegeneratesTo (heisenbergStructOfMatrix m.toMatrix) 0 :=
  degeneratesTo_zero (heisenbergStructOfMatrix m.toMatrix)

end AlgebraDegenerations

/-! ### Errata Counterexamples for Printed Parametric Bases (Rows 27 and 29) -/

section ErrataCounterexamples

/-- The printed parametric basis matrix from Row 27 (`main.tex:849-856`) evaluated at the
canonical parameters $\lambda = 1, \mu = 0$, featuring $+1/t$ as the $e_1$-coefficient of $E_3^t$.
-/
noncomputable def P27_printed (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1     | 0, 1 => 1      | 0, 2 => 0 | 0, 3 => 1 / t
    | 1, 0 => 0     | 1, 1 => t      | 1, 2 => 0 | 1, 3 => 1
    | 2, 0 => 1 / t | 2, 1 => -1 / t | 2, 2 => 1 | 2, 3 => -1 / (2 * t ^ 2)
    | 3, 0 => 0     | 3, 1 => -t     | 3, 2 => 0 | 3, 3 => 0

@[simp] lemma P27_printed_apply (t : ℂ) (i j : Fin 4) :
    P27_printed t i j = match i, j with
      | 0, 0 => 1     | 0, 1 => 1      | 0, 2 => 0 | 0, 3 => 1 / t
      | 1, 0 => 0     | 1, 1 => t      | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 1 / t | 2, 1 => -1 / t | 2, 2 => 1 | 2, 3 => -1 / (2 * t ^ 2)
      | 3, 0 => 0     | 3, 1 => -t     | 3, 2 => 0 | 3, 3 => 0 := rfl

/-- For every $t \neq 0$, `P27_printed t` is invertible with determinant $t$. -/
theorem det_P27_printed {t : ℂ} (ht : t ≠ 0) : (P27_printed t).det ≠ 0 := by
  have hp : P27_printed t =
      mat4 1 1 0 (1 / t) 0 t 0 1 (1 / t) (-1 / t) 1 (-1 / (2 * t ^ 2)) 0 (-t) 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact ne_zero_of_eq t ht (by rw [hp, det_mat4]; field_simp [ht]; ring)

/-- Row 27 erratum (`main.tex:849-856`): at canonical $\lambda = 1, \mu = 0$, the printed
parametric basis `P27_printed t` produces $(2, 2)$ structure entry $-2 / t^2$, which does not
converge to `matH10 2 2 = 0` as $t \to 0$. -/
theorem erratum_row27_printed_basis_diverges :
    ¬ Filter.Tendsto (fun t ↦ (P27_printed t * matH13 1 0 * (P27_printed t)ᵀ) 2 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (matH10 2 2)) := by
  have hentry : ∀ t : ℂ, t ≠ 0 →
      (P27_printed t * matH13 1 0 * (P27_printed t)ᵀ) 2 2 = -2 / t ^ 2 := by
    intro t ht; rw [congMul_matH13]; simp only [P27_printed_apply]; field_simp [ht]; ring
  intro htend
  have hmul : Filter.Tendsto
      (fun t : ℂ ↦ (P27_printed t * matH13 1 0 * (P27_printed t)ᵀ) 2 2 * t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (0 * 0)) := by
    have ht0 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (Filter.tendsto_id (x := nhds (0 : ℂ)))).pow 2
    simpa [matH10_apply] using htend.mul ht0
  have hconst : Filter.Tendsto
      (fun t : ℂ ↦ (P27_printed t * matH13 1 0 * (P27_printed t)ᵀ) 2 2 * t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hentry t ht, div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
  have hzero : (0 * 0 : ℂ) = -2 := tendsto_nhds_unique hmul hconst
  norm_num at hzero

/-- The printed parametric basis matrix from Row 29 (`main.tex:865-871`) evaluated at the
canonical parameter $\lambda = 1$, featuring $E_4^t = e_2$. -/
noncomputable def P29_printed (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 / (2 * t)      | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 / 2            | 1, 2 => t | 1, 3 => 0
    | 2, 0 => 1 | 2, 1 => -1 / (8 * t ^ 2) | 2, 2 => 0 | 2, 3 => -1 / (2 * t)
    | 3, 0 => 0 | 3, 1 => 1                | 3, 2 => 0 | 3, 3 => 0

@[simp] lemma P29_printed_apply (t : ℂ) (i j : Fin 4) :
    P29_printed t i j = match i, j with
      | 0, 0 => 0 | 0, 1 => 1 / (2 * t)      | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 / 2            | 1, 2 => t | 1, 3 => 0
      | 2, 0 => 1 | 2, 1 => -1 / (8 * t ^ 2) | 2, 2 => 0 | 2, 3 => -1 / (2 * t)
      | 3, 0 => 0 | 3, 1 => 1                | 3, 2 => 0 | 3, 3 => 0 := rfl

/-- For every $t \neq 0$, `P29_printed t` is invertible with determinant $-t$. -/
theorem det_P29_printed {t : ℂ} (ht : t ≠ 0) : (P29_printed t).det ≠ 0 := by
  have hp : P29_printed t =
      mat4 0 (1 / (2 * t)) 0 1 0 (1 / 2) t 0 1 (-1 / (8 * t ^ 2)) 0 (-1 / (2 * t)) 0 1 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact ne_zero_of_eq (-t) (neg_ne_zero.mpr ht) (by rw [hp, det_mat4]; field_simp [ht]; ring)

/-- Row 29 erratum (`main.tex:865-871`): at canonical $\lambda = 1$, the printed parametric basis
`P29_printed t` converges as $t \to 0$ to `matH10 + E_{3,2}` (with $(3, 2)$ entry $1 \neq 0$)
rather than `matH10`. -/
theorem erratum_row29_printed_basis_limit_ne :
    Filter.Tendsto (fun t ↦ P29_printed t * matH14 1 * (P29_printed t)ᵀ)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (matH10 + Matrix.of fun i j ↦ if i = 3 ∧ j = 2 then 1 else 0)) := by
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    matH10 + Matrix.of fun i j ↦ if i = 3 ∧ j = 2 then 1 else 0
  let C₁ : Matrix (Fin 4) (Fin 4) ℂ := mat4 0 1 0 0 (-1) 0 0 0 0 0 0 0 0 0 0 0
  have heq : ∀ t : ℂ, t ≠ 0 → P29_printed t * matH14 1 * (P29_printed t)ᵀ = L + t • C₁ := by
    intro t ht; ext i j
    rw [congMul_matH14, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [L, C₁, P29_printed_apply, mat4_apply, Matrix.add_apply, Matrix.of_apply,
        matH10_apply] <;> norm_num <;> field_simp [ht] <;> ring
  have ht : Filter.Tendsto (fun t : ℂ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have htend : Filter.Tendsto (fun t : ℂ ↦ L + t • C₁) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
    simpa using (tendsto_const_nhds (x := L)).add (ht.smul (tendsto_const_nhds (x := C₁)))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact (heq t ht0).symm

/-- Corollary of `erratum_row29_printed_basis_limit_ne`: the printed Row 29 matrix family does
not converge to `matH10` as $t \to 0$. -/
theorem erratum_row29_printed_basis_not_tendsto :
    ¬ Filter.Tendsto (fun t ↦ P29_printed t * matH14 1 * (P29_printed t)ᵀ)
      (nhdsWithin 0 {0}ᶜ) (nhds matH10) := by
  intro h10
  have heq : matH10 + (Matrix.of fun i j : Fin 4 ↦ if i = 3 ∧ j = 2 then (1 : ℂ) else 0) =
      matH10 :=
    tendsto_nhds_unique erratum_row29_printed_basis_limit_ne h10
  have h32 := congrFun (congrFun heq 3) 2
  simp [matH10_apply] at h32

end ErrataCounterexamples

end Papers.arxiv_2406_07557
