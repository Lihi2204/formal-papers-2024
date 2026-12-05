/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2405_07254.MatrixSlice

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block Determinant Helpers and Bordered Lower-Left Minors $M_{ij}(X)$ and $N_{jk}(Y)$

This module formalizes the block determinant lemmas and the bordered lower-left corner minors
$M_{ij}(X)$ and $N_{jk}(Y)$ from Section 3 of A. N. Panov, *Equidimensional quiver representations
and their $U$-invariants* (`arXiv:2405.07254`):

1. **Laplace and Block Determinant Helpers**:
   single-entry cofactor extraction `det_eq_cofactor_add_zeroEntry`, zero-corner block determinant
   formulas `det_of_upperLeft_zero` and `det_of_lowerRight_zero`, and `Finset` multilinearity of
   `Matrix.det` in a single column or row.
2. **Bordered Minors $M_{ij}(X)$ (`submatrixM`, `minorM`)**:
   the $(n - i) \times (n - i)$ minor of $X$ with rows $[i, n - 1]$ and columns
   $[0, i' - 1] \sqcup \{j\}$ for $i' \le j$, coincidence $M_{i, i'}(X) = D_i(X)$,
   left $\mathrm{UT}(n)$-invariance, right $\mathrm{UT}(n)$-expansion, and vanishing on
   $\mathcal{S}^+(n)$ when $i' < j$.
3. **Bordered Minors $N_{jk}(Y)$ (`submatrixN`, `minorN`)**:
   the $(n - k) \times (n - k)$ minor of $Y$ with rows $\{j\} \sqcup [k + 1, n - 1]$ and columns
   $[0, k']$ for $j \le k$, coincidence $N_{k, k}(Y) = D_k(Y)$, right $\mathrm{UT}(n)$-invariance,
   left $\mathrm{UT}(n)$-expansion, and vanishing on $\mathcal{S}^-(n)$ when $j < k$.

## Main declarations

- `det_eq_cofactor_add_zeroEntry`, `det_of_upperLeft_zero`, `det_of_lowerRight_zero`,
  `det_updateCol_finset_sum`, `det_updateRow_finset_sum`.
- `submatrixM`, `minorM`, `minorM_self`, `minorM_map`,
  `minorM_mul_left_of_isUpperUnitriangular`, `minorM_mul_right_of_isUpperUnitriangular_expand`,
  `minorM_eq_zero_of_isUpperAntiTriangular`.
- `submatrixN`, `minorN`, `minorN_self`, `minorN_map`,
  `minorN_mul_right_of_isUpperUnitriangular`, `minorN_mul_left_of_isUpperUnitriangular_expand`,
  `minorN_eq_zero_of_isLowerAntiTriangular`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.07254`):
- Section 3, Case 1, lines 228–232 (bordered minors $M_{ij}(X)$, $N_{jk}(Y)$, and identities
  $D_k(X) = M_{k, k'}(X)$, $D_k(Y) = N_{k, k}(Y)$):
  `submatrixM`, `minorM`, `minorM_self`, `submatrixN`, `minorN`, `minorN_self`.
- Section 3, Lemma 3.1 (`\label{lem-one}`, line 254, vanishing of $N_{jk}(S^-)$ for $j < k$):
  `minorN_eq_zero_of_isLowerAntiTriangular`.
- Section 3, Lemma 3.3 (`\label{lem-three}`, line 467, vanishing of $M_{jk}(S^+)$ for $i' < j$):
  `minorM_eq_zero_of_isUpperAntiTriangular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07254.Matrix

/-! ### 1. General Laplace and Block Determinant Helpers -/

section DetHelpers

/-- Laplace expansion isolating a single entry `(r₀, c₀)` of an `(m + 1) × (m + 1)` matrix `A`.
-/
theorem det_eq_cofactor_add_zeroEntry {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r₀ c₀ : Fin (m + 1)) :
    A.det = (-1 : R) ^ (r₀.1 + c₀.1) * A r₀ c₀ * (A.submatrix r₀.succAbove c₀.succAbove).det +
      (Matrix.of fun r c : Fin (m + 1) ↦ if r = r₀ ∧ c = c₀ then 0 else A r c).det := by
  classical
  let A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then 0 else A r c
  rw [Matrix.det_succ_row A r₀, Matrix.det_succ_row A₀ r₀,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have h0 : (-1 : R) ^ (r₀ + c₀ : ℕ) * A₀ r₀ c₀ *
      (A₀.submatrix r₀.succAbove c₀.succAbove).det = 0 := by
    simp [A₀]
  have hrest :
      (∑ j ∈ Finset.univ.erase c₀,
        (-1 : R) ^ (r₀ + j : ℕ) * A r₀ j * (A.submatrix r₀.succAbove j.succAbove).det) =
      ∑ j ∈ Finset.univ.erase c₀,
        (-1 : R) ^ (r₀ + j : ℕ) * A₀ r₀ j * (A₀.submatrix r₀.succAbove j.succAbove).det := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ c₀ := (Finset.mem_erase.mp hj).1
    have hrow : A₀ r₀ j = A r₀ j := by
      simp [A₀, hjne]
    have hsub : A₀.submatrix r₀.succAbove j.succAbove = A.submatrix r₀.succAbove j.succAbove := by
      ext r c
      simp [A₀]
    rw [hrow, hsub]
  rw [h0, zero_add, hrest]

/-- Determinant of a `(c + b) × (c + b)` matrix whose top-left `c × b` block is zero. -/
theorem det_of_upperLeft_zero {R : Type*} [CommRing R] :
    ∀ {c b : ℕ} (M : Matrix (Fin (c + b)) (Fin (c + b)) R),
      (∀ (r : Fin c) (col : Fin b), M ⟨r.1, by omega⟩ ⟨col.1, by omega⟩ = 0) →
      M.det = (-1 : R) ^ (c * b) *
        (M.submatrix (fun r : Fin c ↦ (⟨r.1, by omega⟩ : Fin (c + b)))
          (fun col : Fin c ↦ (⟨b + col.1, by omega⟩ : Fin (c + b)))).det *
        (M.submatrix (fun r : Fin b ↦ (⟨c + r.1, by omega⟩ : Fin (c + b)))
          (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (c + b)))).det
  | 0, b, M, _ => by
    let e0 : Fin b ≃ Fin (0 + b) := finCongr (Nat.zero_add b).symm
    have hsub : M.submatrix (fun r : Fin b ↦ (⟨0 + r.1, by omega⟩ : Fin (0 + b)))
        (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (0 + b))) = M.submatrix e0 e0 := by
      ext r col
      refine congrArg₂ M ?_ ?_ <;> (ext; simp [e0])
    rw [hsub, Matrix.det_submatrix_equiv_self e0]
    simp
  | c + 1, b, M, hzero => by
    let e : Fin ((c + b) + 1) ≃ Fin ((c + 1) + b) := finCongr (by omega)
    let M' : Matrix (Fin ((c + b) + 1)) (Fin ((c + b) + 1)) R := M.submatrix e e
    have hM' : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
    rw [← hM', Matrix.det_succ_row_zero M']
    let B : Matrix (Fin (c + 1)) (Fin (c + 1)) R :=
      M.submatrix (fun r : Fin (c + 1) ↦ (⟨r.1, by omega⟩ : Fin ((c + 1) + b)))
        (fun col : Fin (c + 1) ↦ (⟨b + col.1, by omega⟩ : Fin ((c + 1) + b)))
    let C : Matrix (Fin b) (Fin b) R :=
      M.submatrix (fun r : Fin b ↦ (⟨(c + 1) + r.1, by omega⟩ : Fin ((c + 1) + b)))
        (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin ((c + 1) + b)))
    have hsum :
        (∑ j : Fin ((c + b) + 1), (-1 : R) ^ (j : ℕ) * M' 0 j *
          (M'.submatrix Fin.succ j.succAbove).det) =
        ∑ j : Fin (c + 1), (-1 : R) ^ ((b + j.1 : ℕ)) * M' 0 ⟨b + j.1, by omega⟩ *
          (M'.submatrix Fin.succ (⟨b + j.1, by omega⟩ : Fin ((c + b) + 1)).succAbove).det := by
      symm
      refine Fintype.sum_of_injective
        (fun j : Fin (c + 1) ↦ (⟨b + j.1, by omega⟩ : Fin ((c + b) + 1)))
        (fun j₁ j₂ hj ↦ by ext; have := congrArg Fin.val hj; simp at this; omega) _ _ ?_
        (fun _ ↦ rfl)
      intro j hj
      have hjb : j.1 < b := by
        by_contra hge
        exact hj ⟨⟨j.1 - b, by omega⟩, by ext; simp; omega⟩
      have h0 : M' 0 j = 0 := by
        have h := hzero ⟨0, Nat.succ_pos c⟩ ⟨j.1, hjb⟩
        have hr0 : e 0 = ⟨0, by omega⟩ := by ext; simp [e]
        have hc0 : e j = ⟨j.1, by omega⟩ := by ext; simp [e]
        simpa [M', hr0, hc0] using h
      rw [h0, mul_zero, zero_mul]
    rw [hsum, Matrix.det_succ_row_zero B]
    have hterm : ∀ j : Fin (c + 1),
        (-1 : R) ^ (b + j.1) * M' 0 ⟨b + j.1, by omega⟩ *
          (M'.submatrix Fin.succ (⟨b + j.1, by omega⟩ : Fin ((c + b) + 1)).succAbove).det =
        (-1 : R) ^ ((c + 1) * b) *
          ((-1 : R) ^ (j : ℕ) * B 0 j * (B.submatrix Fin.succ j.succAbove).det) * C.det := by
      intro j
      have hjc : j.1 < c + 1 := j.isLt
      let p : Fin ((c + b) + 1) := ⟨b + j.1, by omega⟩
      let N : Matrix (Fin (c + b)) (Fin (c + b)) R := M'.submatrix Fin.succ p.succAbove
      have hNzero : ∀ (r : Fin c) (col : Fin b), N ⟨r.1, by omega⟩ ⟨col.1, by omega⟩ = 0 := by
        intro r col
        have hrc : r.1 < c := r.isLt
        have hcolb : col.1 < b := col.isLt
        have hlt : (⟨col.1, by omega⟩ : Fin (c + b)).castSucc < p := by
          simp only [Fin.lt_def, Fin.val_castSucc, p]; omega
        simp only [N, Matrix.submatrix_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
        have h := hzero ⟨r.1 + 1, by omega⟩ col
        have hr0 : e (⟨r.1, by omega⟩ : Fin (c + b)).succ = ⟨r.1 + 1, by omega⟩ := by
          ext; simp [e]
        have hc0 : e (⟨col.1, by omega⟩ : Fin (c + b)).castSucc = ⟨col.1, by omega⟩ := by
          ext; simp [e]
        simp only [M', Matrix.submatrix_apply, hr0, hc0]
        exact h
      have hNdet := det_of_upperLeft_zero N hNzero
      have hNB : N.submatrix (fun r : Fin c ↦ (⟨r.1, by omega⟩ : Fin (c + b)))
          (fun col : Fin c ↦ (⟨b + col.1, by omega⟩ : Fin (c + b))) =
          B.submatrix Fin.succ j.succAbove := by
        ext r col
        have hrc : r.1 < c := r.isLt
        have hcolc : col.1 < c := col.isLt
        simp only [N, B, Matrix.submatrix_apply]
        by_cases hcol : col.1 < j.1
        · have hlt : (⟨b + col.1, by omega⟩ : Fin (c + b)).castSucc < p := by
            simp only [Fin.lt_def, Fin.val_castSucc, p]; omega
          have hcol' : col.castSucc < j := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hcol']
          refine congrArg₂ M ?_ ?_ <;> (ext; simp [e])
        · have hge : j ≤ col.castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
          have hge' : p ≤ (⟨b + col.1, by omega⟩ : Fin (c + b)).castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc, p]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge', Fin.succAbove_of_le_castSucc _ _ hge]
          refine congrArg₂ M ?_ ?_
          · ext; simp [e]
          · ext; simp [e]; omega
      have hNC : N.submatrix (fun r : Fin b ↦ (⟨c + r.1, by omega⟩ : Fin (c + b)))
          (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (c + b))) = C := by
        ext r col
        have hrb : r.1 < b := r.isLt
        have hcolb : col.1 < b := col.isLt
        have hlt : (⟨col.1, by omega⟩ : Fin (c + b)).castSucc < p := by
          simp only [Fin.lt_def, Fin.val_castSucc, p]; omega
        simp only [N, C, Matrix.submatrix_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
        refine congrArg₂ M ?_ ?_
        · ext; simp [e]; omega
        · ext; simp [e]
      have hMB : M' 0 p = B 0 j := by
        simp only [M', B, Matrix.submatrix_apply]
        refine congrArg₂ M ?_ ?_ <;> (ext; simp [e, p])
      change (-1 : R) ^ (b + j.1) * M' 0 p * N.det = _
      rw [hNdet, hNB, hNC, hMB, pow_add]
      have hexp : b + c * b = (c + 1) * b := by ring
      calc
        (-1 : R) ^ b * (-1 : R) ^ (j : ℕ) * B 0 j *
            ((-1 : R) ^ (c * b) * (B.submatrix Fin.succ j.succAbove).det * C.det)
          = ((-1 : R) ^ b * (-1 : R) ^ (c * b)) *
              ((-1 : R) ^ (j : ℕ) * B 0 j * (B.submatrix Fin.succ j.succAbove).det) * C.det := by
            ring
        _ = (-1 : R) ^ ((c + 1) * b) *
              ((-1 : R) ^ (j : ℕ) * B 0 j * (B.submatrix Fin.succ j.succAbove).det) * C.det := by
            rw [← pow_add, hexp]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Determinant of an `(a + b) × (a + b)` matrix whose bottom-right `b × a` block is zero. -/
theorem det_of_lowerRight_zero {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (hzero : ∀ (r : Fin b) (col : Fin a), M ⟨a + r.1, by omega⟩ ⟨b + col.1, by omega⟩ = 0) :
    M.det = (-1 : R) ^ (a * b) *
      (M.submatrix (fun r : Fin a ↦ (⟨r.1, by omega⟩ : Fin (a + b)))
        (fun col : Fin a ↦ (⟨b + col.1, by omega⟩ : Fin (a + b)))).det *
      (M.submatrix (fun r : Fin b ↦ (⟨a + r.1, by omega⟩ : Fin (a + b)))
        (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (a + b)))).det := by
  let e : Fin (b + a) ≃ Fin (a + b) := Fin.revPerm.trans (finCongr (Nat.add_comm b a))
  let N : Matrix (Fin (b + a)) (Fin (b + a)) R := M.submatrix e e
  have hNdet : N.det = M.det := Matrix.det_submatrix_equiv_self e M
  have hNzero : ∀ (r : Fin b) (col : Fin a), N ⟨r.1, by omega⟩ ⟨col.1, by omega⟩ = 0 := by
    intro r col
    have hrb : r.1 < b := r.isLt
    have hcola : col.1 < a := col.isLt
    simp only [N, Matrix.submatrix_apply]
    have hr0 : e ⟨r.1, by omega⟩ = ⟨a + (b - 1 - r.1), by omega⟩ := by
      ext; simp [e, Fin.val_rev]; omega
    have hc0 : e ⟨col.1, by omega⟩ = ⟨b + (a - 1 - col.1), by omega⟩ := by
      ext; simp [e, Fin.val_rev]; omega
    rw [hr0, hc0]
    exact hzero ⟨b - 1 - r.1, by omega⟩ ⟨a - 1 - col.1, by omega⟩
  have hN := det_of_upperLeft_zero N hNzero
  let B : Matrix (Fin b) (Fin b) R :=
    M.submatrix (fun r : Fin b ↦ (⟨a + r.1, by omega⟩ : Fin (a + b)))
      (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (a + b)))
  let C : Matrix (Fin a) (Fin a) R :=
    M.submatrix (fun r : Fin a ↦ (⟨r.1, by omega⟩ : Fin (a + b)))
      (fun col : Fin a ↦ (⟨b + col.1, by omega⟩ : Fin (a + b)))
  have hNB : N.submatrix (fun r : Fin b ↦ (⟨r.1, by omega⟩ : Fin (b + a)))
      (fun col : Fin b ↦ (⟨a + col.1, by omega⟩ : Fin (b + a))) =
      B.submatrix Fin.revPerm Fin.revPerm := by
    ext r col
    have hrb : r.1 < b := r.isLt
    have hcolb : col.1 < b := col.isLt
    simp only [N, B, Matrix.submatrix_apply]
    refine congrArg₂ M ?_ ?_ <;> (ext; simp [e, Fin.val_rev]; omega)
  have hNC : N.submatrix (fun r : Fin a ↦ (⟨b + r.1, by omega⟩ : Fin (b + a)))
      (fun col : Fin a ↦ (⟨col.1, by omega⟩ : Fin (b + a))) =
      C.submatrix Fin.revPerm Fin.revPerm := by
    ext r col
    have hra : r.1 < a := r.isLt
    have hcola : col.1 < a := col.isLt
    simp only [N, C, Matrix.submatrix_apply]
    refine congrArg₂ M ?_ ?_ <;> (ext; simp [e, Fin.val_rev]; omega)
  rw [← hNdet, hN, hNB, hNC, Matrix.det_submatrix_equiv_self Fin.revPerm,
    Matrix.det_submatrix_equiv_self Fin.revPerm, Nat.mul_comm b a]
  ring

/-- Linearity of `Matrix.det` with respect to a Finset linear combination in a single column. -/
theorem det_updateCol_finset_sum {m ι : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] (A : Matrix m m R) (j₀ : m) (s : Finset ι) (c : ι → R) (f : ι → m → R) :
    (A.updateCol j₀ (fun r ↦ ∑ x ∈ s, c x * f x r)).det =
      ∑ x ∈ s, c x * (A.updateCol j₀ (f x)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hcol : (fun _ : m ↦ (0 : R)) = (0 : R) • (0 : m → R) := by
      ext
      simp
    rw [hcol, Matrix.det_updateCol_smul A j₀ (0 : R) (0 : m → R), zero_mul]
  | insert a s ha ih =>
    have hfun : (fun r ↦ ∑ x ∈ insert a s, c x * f x r) =
        c a • f a + fun r ↦ ∑ x ∈ s, c x * f x r := by
      ext r
      simp [Finset.sum_insert ha]
    rw [hfun, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih, Finset.sum_insert ha]

/-- Linearity of `Matrix.det` with respect to a Finset linear combination in a single row. -/
theorem det_updateRow_finset_sum {m ι : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] (A : Matrix m m R) (i₀ : m) (s : Finset ι) (c : ι → R) (f : ι → m → R) :
    (A.updateRow i₀ (fun col ↦ ∑ x ∈ s, c x * f x col)).det =
      ∑ x ∈ s, c x * (A.updateRow i₀ (f x)).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose, Matrix.transpose_transpose]

end DetHelpers

/-! ### 2. Bordered Lower-Left Minors $M_{ij}(X)$ and $N_{jk}(Y)$ -/

section MinorsMN

/-- The `(n - i) × (n - i)` submatrix of `X` with rows `[i, n - 1]` and columns
`[0, i.rev - 1] ⊔ {j}` for `i.rev ≤ j`. -/
def submatrixM {n : ℕ} {R : Type*} (i j : Fin n) (_hij : i.rev ≤ j)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n - i.1)) (Fin (n - i.1)) R :=
  X.submatrix (fun r ↦ ⟨i.1 + r.1, by omega⟩)
    (fun c ↦ if c.1 < i.rev.1 then ⟨c.1, by omega⟩ else j)

/-- Definitional expansion of `submatrixM`. -/
theorem submatrixM_def {n : ℕ} {R : Type*} (i j : Fin n) (hij : i.rev ≤ j)
    (X : Matrix (Fin n) (Fin n) R) :
    submatrixM i j hij X =
      X.submatrix (fun r ↦ ⟨i.1 + r.1, by omega⟩)
        (fun c ↦ if c.1 < i.rev.1 then ⟨c.1, by omega⟩ else j) :=
  rfl

@[simp, grind =]
theorem submatrixM_apply {n : ℕ} {R : Type*} (i j : Fin n) (hij : i.rev ≤ j)
    (X : Matrix (Fin n) (Fin n) R) (r c : Fin (n - i.1)) :
    submatrixM i j hij X r c =
      X ⟨i.1 + r.1, by omega⟩ (if c.1 < i.rev.1 then ⟨c.1, by omega⟩ else j) :=
  rfl

/-- The minor $M_{ij}(X) = \det(\mathrm{submatrixM}\ i\ j\ X)$ for `i.rev ≤ j`. -/
def minorM {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (hij : i.rev ≤ j)
    (X : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixM i j hij X).det

/-- Definitional expansion of `minorM`. -/
theorem minorM_def {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (hij : i.rev ≤ j)
    (X : Matrix (Fin n) (Fin n) R) :
    minorM i j hij X = (submatrixM i j hij X).det :=
  rfl

/-- At `j = i.rev`, $M_{i, i'}(X)$ coincides with the lower-left corner minor $D_i(X)$. -/
theorem minorM_self {n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (X : Matrix (Fin n) (Fin n) R) :
    minorM i i.rev le_rfl X = lowerLeftMinor i X := by
  rw [minorM_def, lowerLeftMinor_def]
  congr 1
  ext r c
  simp only [submatrixM_apply, lowerLeftSubmatrix_apply]
  split_ifs with hc
  · rfl
  · have heq : c.1 = i.rev.1 := by
      have hlt : c.1 < n - i.1 := c.isLt
      simp only [Fin.val_rev] at hc ⊢
      omega
    congr 1
    ext
    exact heq.symm

/-- Ring homomorphisms commute with `minorM`. -/
theorem minorM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (i j : Fin n) (hij : i.rev ≤ j) (X : Matrix (Fin n) (Fin n) R) :
    f (minorM i j hij X) = minorM i j hij (X.map f) := by
  rw [minorM_def, minorM_def, RingHom.map_det]
  congr 1

/-- Left multiplication by an upper-unitriangular matrix preserves `minorM`. -/
theorem minorM_mul_left_of_isUpperUnitriangular {n : ℕ} {R : Type*} [CommRing R]
    {U X : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (i j : Fin n)
    (hij : i.rev ≤ j) :
    minorM i j hij (U * X) = minorM i j hij X := by
  let rowEmb : Fin (n - i.1) → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  have hMono : StrictMono rowEmb := fun a b hab ↦ by
    simp only [Fin.lt_def, rowEmb]
    omega
  have hmul : submatrixM i j hij (U * X) = U.submatrix rowEmb rowEmb * submatrixM i j hij X := by
    ext r c
    simp only [submatrixM_apply, Matrix.mul_apply, Matrix.submatrix_apply, rowEmb]
    symm
    refine Fintype.sum_of_injective rowEmb hMono.injective _ _ ?_ (fun _ ↦ rfl)
    intro l hl
    have hli : l.1 < i.1 := by
      by_contra hge
      exact hl ⟨⟨l.1 - i.1, by omega⟩, by ext; simp [rowEmb]; omega⟩
    have hlt : l < ⟨i.1 + r.1, by omega⟩ := by
      simp only [Fin.lt_def]
      omega
    rw [hU.isUpperTriangular hlt, zero_mul]
  rw [minorM_def, minorM_def, hmul, Matrix.det_mul, (hU.submatrix hMono).det_eq_one, one_mul]

/-- Right multiplication of `X` by an upper-unitriangular matrix `V` expands
`minorM i j hij (X * V)` as a linear combination of `minorM i r hir X` for `i.rev ≤ r ≤ j`. -/
theorem minorM_mul_right_of_isUpperUnitriangular_expand {n : ℕ} {R : Type*} [CommRing R]
    {X V : Matrix (Fin n) (Fin n) R} (hV : V.IsUpperUnitriangular) (i j : Fin n)
    (hij : i.rev ≤ j) :
    minorM i j hij (X * V) =
      ∑ r : Fin n, if h : i.rev ≤ r ∧ r ≤ j then minorM i r h.1 X * V r j else 0 := by
  classical
  have hlen : n - i.1 = i.rev.1 + 1 := by
    have hi : i.1 < n := i.isLt
    simp only [Fin.val_rev]
    omega
  let e : Fin (i.rev.1 + 1) ≃ Fin (n - i.1) := finCongr hlen.symm
  let B : Matrix (Fin (i.rev.1 + 1)) (Fin (i.rev.1 + 1)) R :=
    (submatrixM i j hij (X * V)).submatrix e e
  have hBdet : B.det = minorM i j hij (X * V) := Matrix.det_submatrix_equiv_self e _
  let colEmb : Fin i.rev.1 → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hMono : StrictMono colEmb := fun a b hab ↦ hab
  let V₀ : Matrix (Fin i.rev.1) (Fin i.rev.1) R := V.submatrix colEmb colEmb
  have hV₀ : V₀.IsUpperUnitriangular := hV.submatrix hMono
  let V₀Inv : Matrix (Fin i.rev.1) (Fin i.rev.1) R :=
    (((hV₀.toGL)⁻¹ : GL (Fin i.rev.1) R) : Matrix (Fin i.rev.1) (Fin i.rev.1) R)
  have hV₀_mul_inv : V₀ * V₀Inv = 1 := by
    rw [← hV₀.coe_toGL]
    change ((hV₀.toGL : GL (Fin i.rev.1) R) : Matrix (Fin i.rev.1) (Fin i.rev.1) R) *
      (((hV₀.toGL)⁻¹ : GL (Fin i.rev.1) R) : Matrix (Fin i.rev.1) (Fin i.rev.1) R) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hV₀Inv_det : V₀Inv.det = 1 := by
    have hd := congrArg Matrix.det hV₀_mul_inv
    rw [Matrix.det_mul, hV₀.det_eq_one, one_mul, Matrix.det_one] at hd
    exact hd
  let vTop : Fin i.rev.1 → R := fun l ↦ V ⟨l.1, by omega⟩ j
  let eSum : Fin i.rev.1 ⊕ Fin 1 ≃ Fin (i.rev.1 + 1) := finSumFinEquiv
  let T : Matrix (Fin (i.rev.1 + 1)) (Fin (i.rev.1 + 1)) R :=
    (Matrix.fromBlocks V₀Inv (Matrix.of fun r _ ↦ -∑ l : Fin i.rev.1, V₀Inv r l * vTop l)
      0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix eSum.symm eSum.symm
  have hTdet : T.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self eSum.symm, Matrix.det_fromBlocks_zero₂₁]
    simp [hV₀Inv_det]
  let lastIdx : Fin (i.rev.1 + 1) := Fin.last i.rev.1
  let B₀ : Matrix (Fin (i.rev.1 + 1)) (Fin (i.rev.1 + 1)) R :=
    fun r c ↦
      if hc : c.1 < i.rev.1 then X ⟨i.1 + r.1, by omega⟩ ⟨c.1, by omega⟩ else 0
  have hBT : B * T = B₀.updateCol lastIdx (fun r ↦
      ∑ l : Fin n, if i.rev ≤ l ∧ l ≤ j then V l j * X ⟨i.1 + r.1, by omega⟩ l else 0) := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast_B : B r lastIdx =
        ∑ l : Fin n, if l ≤ j then X ⟨i.1 + r.1, by omega⟩ l * V l j else 0 := by
      have hnot : ¬ (e lastIdx).1 < i.rev.1 := by
        simp only [e, lastIdx, finCongr_apply, Fin.val_cast, Fin.val_last, lt_irrefl,
          not_false_eq_true]
      simp only [B, Matrix.submatrix_apply, submatrixM_apply, ite_eq_right hnot, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hlj
      · congr 1
      · rw [hV.isUpperTriangular (not_le.mp hlj), mul_zero]
    have hcast_B : ∀ m : Fin i.rev.1, B r m.castSucc =
        ∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * V₀ l m := by
      intro m
      have hlt_m : (e m.castSucc).1 < i.rev.1 := by
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
        exact m.isLt
      simp only [B, Matrix.submatrix_apply, submatrixM_apply, ite_eq_left hlt_m, Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective colEmb hMono.injective _ _ ?_ (fun x ↦ ?_)
      · intro l hl
        have hlm : m.1 < l.1 := by
          by_contra hle
          exact hl ⟨⟨l.1, by omega⟩, by ext; rfl⟩
        have hlt : (⟨(e m.castSucc).1, by omega⟩ : Fin n) < l := by
          simp only [Fin.lt_def, e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
          omega
        rw [hV.isUpperTriangular hlt, mul_zero]
      · simp only [V₀, Matrix.submatrix_apply, colEmb]
        congr 1
    by_cases hc : c.1 < i.rev.1
    · have hc_ne : c ≠ lastIdx := Fin.ne_of_val_ne (by simp [lastIdx]; omega)
      have hc_eq_sum : c = eSum (Sum.inl ⟨c.1, hc⟩) := by
        ext; simp [eSum, finSumFinEquiv_apply_left]
      have hlast_eq_sum : lastIdx = eSum (Sum.inr 0) := by
        ext; simp [lastIdx, eSum, finSumFinEquiv_apply_right, add_comm]
      have hcast_eq_sum : ∀ m : Fin i.rev.1, m.castSucc = eSum (Sum.inl m) := by
        intro m; ext; simp [eSum, finSumFinEquiv_apply_left]
      rw [Matrix.updateCol_apply, ite_eq_right hc_ne]
      dsimp only [B₀]
      rw [dite_eq_left hc]
      have hTlast : T lastIdx c = 0 := by
        rw [hlast_eq_sum, hc_eq_sum]
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      change ∑ m : Fin i.rev.1, B r m.castSucc * T m.castSucc c +
        B r lastIdx * T lastIdx c = _
      rw [hTlast, mul_zero, add_zero]
      have hTcast : ∀ m : Fin i.rev.1,
          T m.castSucc c = V₀Inv m ⟨c.1, hc⟩ := by
        intro m
        conv_lhs => rw [hcast_eq_sum m, hc_eq_sum]
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      simp_rw [hcast_B, hTcast]
      have hswap : (∑ m : Fin i.rev.1,
          (∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * V₀ l m) *
            V₀Inv m ⟨c.1, hc⟩) =
          ∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ *
            (V₀ * V₀Inv) l ⟨c.1, hc⟩ := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.mul_sum, Matrix.mul_apply]
      rw [hswap, hV₀_mul_inv]
      rw [Finset.sum_eq_single ⟨c.1, hc⟩]
      · simp
      · intro l _ hlc
        simp [hlc]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · have hc_eq : c = lastIdx := by
        ext
        simp only [lastIdx, Fin.val_last]
        omega
      subst hc_eq
      have hlast_eq_sum : lastIdx = eSum (Sum.inr 0) := by
        ext; simp [lastIdx, eSum, finSumFinEquiv_apply_right, add_comm]
      have hcast_eq_sum : ∀ m : Fin i.rev.1, m.castSucc = eSum (Sum.inl m) := by
        intro m; ext; simp [eSum, finSumFinEquiv_apply_left]
      simp only [Matrix.updateCol_self]
      have hTlast : T lastIdx lastIdx = 1 := by
        rw [hlast_eq_sum]
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      have hTcast : ∀ m : Fin i.rev.1,
          T m.castSucc lastIdx = -∑ l : Fin i.rev.1, V₀Inv m l * vTop l := by
        intro m
        rw [hcast_eq_sum m, hlast_eq_sum]
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      change ∑ m : Fin i.rev.1, B r m.castSucc * T m.castSucc lastIdx +
        B r lastIdx * T lastIdx lastIdx = _
      rw [hTlast, mul_one, hlast_B]
      simp_rw [hcast_B, hTcast]
      have hcancel : (∑ m : Fin i.rev.1,
          (∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * V₀ l m) *
            (-∑ l' : Fin i.rev.1, V₀Inv m l' * vTop l')) =
          -∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * vTop l := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        have hinner : ∀ l' : Fin i.rev.1, (∑ m : Fin i.rev.1,
            X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * V₀ l m * (V₀Inv m l' * vTop l')) =
            X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * (V₀ * V₀Inv) l l' * vTop l' := by
          intro l'
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        simp_rw [hinner, hV₀_mul_inv]
        simp [Matrix.one_apply]
      rw [hcancel]
      have hsplit : (∑ l : Fin n, if l ≤ j then X ⟨i.1 + r.1, by omega⟩ l * V l j else 0) =
          (∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * vTop l) +
            ∑ l : Fin n, if i.rev ≤ l ∧ l ≤ j then V l j * X ⟨i.1 + r.1, by omega⟩ l else 0 := by
        have hlow : (∑ l : Fin i.rev.1, X ⟨i.1 + r.1, by omega⟩ ⟨l.1, by omega⟩ * vTop l) =
            ∑ l : Fin n, if l < i.rev then X ⟨i.1 + r.1, by omega⟩ l * V l j else 0 := by
          refine Fintype.sum_of_injective colEmb hMono.injective _ _ ?_ (fun l ↦ ?_)
          · intro l hl
            have hlt : ¬ l < i.rev := by
              intro hlt
              exact hl ⟨⟨l.1, hlt⟩, by ext; rfl⟩
            simp [hlt]
          · have hlt : colEmb l < i.rev := l.isLt
            simp [colEmb, vTop, hlt]
        rw [hlow, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h1 : l < i.rev
        · have hle : l ≤ j := h1.le.trans hij
          simp [h1, hle]
        · have hge : i.rev ≤ l := not_lt.mp h1
          by_cases h2 : l ≤ j
          · simp [h1, hge, h2, mul_comm]
          · simp [h1, hge, h2]
      rw [hsplit]
      abel
  let cFn : Fin n → R := fun l ↦ if h : i.rev ≤ l ∧ l ≤ j then V l j else 0
  let fFn : Fin n → Fin (i.rev.1 + 1) → R := fun l r ↦ X ⟨i.1 + r.1, by omega⟩ l
  have hcol_eq : (fun r : Fin (i.rev.1 + 1) ↦
      ∑ l : Fin n, if i.rev ≤ l ∧ l ≤ j then V l j * X ⟨i.1 + r.1, by omega⟩ l else 0) =
      fun r ↦ ∑ l ∈ Finset.univ, cFn l * fFn l r := by
    ext r
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : i.rev ≤ l ∧ l ≤ j
    · simp [cFn, fFn, hl]
    · simp [cFn, fFn, hl]
  rw [← hBdet, ← mul_one B.det, ← hTdet, ← Matrix.det_mul, hBT, hcol_eq, det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : i.rev ≤ l ∧ l ≤ j
  · simp only [cFn, fFn, dite_eq_left hl]
    rw [mul_comm (V l j)]
    congr 1
    have hsub : (B₀.updateCol lastIdx (fun r ↦ X ⟨i.1 + r.1, by omega⟩ l)).submatrix e.symm e.symm =
        submatrixM i l hl.1 X := by
      ext r c
      rw [Matrix.submatrix_apply, Matrix.updateCol_apply, submatrixM_apply]
      by_cases hc : c.1 < i.rev.1
      · have hne : e.symm c ≠ lastIdx := Fin.ne_of_val_ne (by simp [lastIdx, e]; omega)
        rw [ite_eq_right hne]
        dsimp only [B₀]
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, dite_eq_left hc, ite_eq_left hc]
      · have heq : e.symm c = lastIdx := by
          ext
          simp only [lastIdx, Fin.val_last, e, finCongr_symm, finCongr_apply, Fin.val_cast]
          have hlt : c.1 < n - i.1 := c.isLt
          omega
        rw [ite_eq_left heq, ite_eq_right hc]
        congr 1
    rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, minorM_def]
  · simp [cFn, hl]

/-- On an upper anti-triangular matrix `X ∈ 𝒮⁺(n)`, `minorM i j hij X = 0` whenever `i.rev < j`.
-/
theorem minorM_eq_zero_of_isUpperAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hX : IsUpperAntiTriangular X) {i j : Fin n}
    (hij : i.rev < j) :
    minorM i j hij.le X = 0 := by
  have hlen : 0 < n - i.1 := by
    have hi : i.1 < n := i.isLt
    omega
  let lastCol : Fin (n - i.1) := ⟨n - i.1 - 1, by omega⟩
  rw [minorM_def]
  refine Matrix.det_eq_zero_of_column_eq_zero lastCol fun r ↦ ?_
  have hnot : ¬ lastCol.1 < i.rev.1 := by
    simp only [lastCol, Fin.val_rev]
    omega
  simp only [submatrixM_apply]
  rw [ite_eq_right hnot]
  refine hX ⟨i.1 + r.1, by omega⟩ j ?_
  have hrev_le : (⟨i.1 + r.1, by omega⟩ : Fin n).rev ≤ i.rev := by
    rw [Fin.rev_le_rev]
    simp only [Fin.le_def]
    omega
  exact hrev_le.trans_lt hij

/-- The `(n - k) × (n - k)` submatrix of `Y` with rows `{j} ⊔ [k + 1, n - 1]` and columns
`[0, k.rev]` for `j ≤ k`. -/
def submatrixN {n : ℕ} {R : Type*} (j k : Fin n) (_hjk : j ≤ k)
    (Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n - k.1)) (Fin (n - k.1)) R :=
  Y.submatrix (fun r ↦ if r.1 = 0 then j else ⟨k.1 + r.1, by omega⟩)
    (fun c ↦ ⟨c.1, by omega⟩)

/-- Definitional expansion of `submatrixN`. -/
theorem submatrixN_def {n : ℕ} {R : Type*} (j k : Fin n) (hjk : j ≤ k)
    (Y : Matrix (Fin n) (Fin n) R) :
    submatrixN j k hjk Y =
      Y.submatrix (fun r ↦ if r.1 = 0 then j else ⟨k.1 + r.1, by omega⟩)
        (fun c ↦ ⟨c.1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem submatrixN_apply {n : ℕ} {R : Type*} (j k : Fin n) (hjk : j ≤ k)
    (Y : Matrix (Fin n) (Fin n) R) (r c : Fin (n - k.1)) :
    submatrixN j k hjk Y r c =
      Y (if r.1 = 0 then j else ⟨k.1 + r.1, by omega⟩) ⟨c.1, by omega⟩ :=
  rfl

/-- The minor $N_{jk}(Y) = \det(\mathrm{submatrixN}\ j\ k\ Y)$ for `j ≤ k`. -/
def minorN {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) (hjk : j ≤ k)
    (Y : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixN j k hjk Y).det

/-- Definitional expansion of `minorN`. -/
theorem minorN_def {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) (hjk : j ≤ k)
    (Y : Matrix (Fin n) (Fin n) R) :
    minorN j k hjk Y = (submatrixN j k hjk Y).det :=
  rfl

/-- At `j = k`, $N_{k, k}(Y)$ coincides with the lower-left corner minor $D_k(Y)$. -/
theorem minorN_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (Y : Matrix (Fin n) (Fin n) R) :
    minorN k k le_rfl Y = lowerLeftMinor k Y := by
  rw [minorN_def, lowerLeftMinor_def]
  congr 1
  ext r c
  simp only [submatrixN_apply, lowerLeftSubmatrix_apply]
  split_ifs with hr
  · congr 1
    ext
    simp [hr]
  · rfl

/-- Ring homomorphisms commute with `minorN`. -/
theorem minorN_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (j k : Fin n) (hjk : j ≤ k) (Y : Matrix (Fin n) (Fin n) R) :
    f (minorN j k hjk Y) = minorN j k hjk (Y.map f) := by
  rw [minorN_def, minorN_def, RingHom.map_det]
  congr 1

/-- Right multiplication by an upper-unitriangular matrix preserves `minorN`. -/
theorem minorN_mul_right_of_isUpperUnitriangular {n : ℕ} {R : Type*} [CommRing R]
    {Y U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (j k : Fin n)
    (hjk : j ≤ k) :
    minorN j k hjk (Y * U) = minorN j k hjk Y := by
  let colEmb : Fin (n - k.1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hMono : StrictMono colEmb := fun a b hab ↦ hab
  have hmul : submatrixN j k hjk (Y * U) = submatrixN j k hjk Y * U.submatrix colEmb colEmb := by
    ext r c
    simp only [submatrixN_apply, Matrix.mul_apply, Matrix.submatrix_apply, colEmb]
    symm
    refine Fintype.sum_of_injective colEmb hMono.injective _ _ ?_ (fun _ ↦ rfl)
    intro l hl
    have hlk : n - k.1 ≤ l.1 := by
      by_contra hlt
      exact hl ⟨⟨l.1, by omega⟩, by ext; rfl⟩
    have hlt : (⟨c.1, by omega⟩ : Fin n) < l := by
      simp only [Fin.lt_def]
      omega
    rw [hU.isUpperTriangular hlt, mul_zero]
  rw [minorN_def, minorN_def, hmul, Matrix.det_mul, (hU.submatrix hMono).det_eq_one, mul_one]

/-- Left multiplication of `Y` by an upper-unitriangular matrix `U` expands `minorN j k hjk (U * Y)`
as a linear combination of `minorN s k hsk Y` for `j ≤ s ≤ k`. -/
theorem minorN_mul_left_of_isUpperUnitriangular_expand {n : ℕ} {R : Type*} [CommRing R]
    {U Y : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (j k : Fin n)
    (hjk : j ≤ k) :
    minorN j k hjk (U * Y) =
      ∑ s : Fin n, if h : j ≤ s ∧ s ≤ k then U j s * minorN s k h.2 Y else 0 := by
  classical
  have hlen : n - k.1 = 1 + k.rev.1 := by
    have hk : k.1 < n := k.isLt
    simp only [Fin.val_rev]
    omega
  let e : Fin (1 + k.rev.1) ≃ Fin (n - k.1) := finCongr hlen.symm
  let B : Matrix (Fin (1 + k.rev.1)) (Fin (1 + k.rev.1)) R :=
    (submatrixN j k hjk (U * Y)).submatrix e e
  have hBdet : B.det = minorN j k hjk (U * Y) := Matrix.det_submatrix_equiv_self e _
  let rowEmb : Fin k.rev.1 → Fin n := fun r ↦ ⟨k.1 + 1 + r.1, by omega⟩
  have hMono : StrictMono rowEmb := fun a b hab ↦ by
    simp only [Fin.lt_def, rowEmb]
    omega
  let U₀ : Matrix (Fin k.rev.1) (Fin k.rev.1) R := U.submatrix rowEmb rowEmb
  have hU₀ : U₀.IsUpperUnitriangular := hU.submatrix hMono
  let U₀Inv : Matrix (Fin k.rev.1) (Fin k.rev.1) R :=
    (((hU₀.toGL)⁻¹ : GL (Fin k.rev.1) R) : Matrix (Fin k.rev.1) (Fin k.rev.1) R)
  have hU₀Inv_mul : U₀Inv * U₀ = 1 := by
    rw [← hU₀.coe_toGL]
    change (((hU₀.toGL)⁻¹ : GL (Fin k.rev.1) R) : Matrix (Fin k.rev.1) (Fin k.rev.1) R) *
      ((hU₀.toGL : GL (Fin k.rev.1) R) : Matrix (Fin k.rev.1) (Fin k.rev.1) R) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hU₀Inv_det : U₀Inv.det = 1 := by
    have hd := congrArg Matrix.det hU₀Inv_mul
    rw [Matrix.det_mul, hU₀.det_eq_one, mul_one, Matrix.det_one] at hd
    exact hd
  let uLeft : Fin k.rev.1 → R := fun l ↦ U j ⟨k.1 + 1 + l.1, by omega⟩
  let eSum : Fin 1 ⊕ Fin k.rev.1 ≃ Fin (1 + k.rev.1) := finSumFinEquiv
  let T : Matrix (Fin (1 + k.rev.1)) (Fin (1 + k.rev.1)) R :=
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R)
      (Matrix.of fun _ c ↦ -∑ l : Fin k.rev.1, uLeft l * U₀Inv l c) 0 U₀Inv).submatrix
      eSum.symm eSum.symm
  have hTdet : T.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self eSum.symm, Matrix.det_fromBlocks_zero₂₁]
    simp [hU₀Inv_det]
  let zeroIdx : Fin (1 + k.rev.1) := ⟨0, by omega⟩
  let B₀ : Matrix (Fin (1 + k.rev.1)) (Fin (1 + k.rev.1)) R :=
    fun r c ↦
      if hr : r.1 = 0 then 0 else Y ⟨k.1 + r.1, by omega⟩ ⟨c.1, by omega⟩
  have hTB : T * B = B₀.updateRow zeroIdx (fun c ↦
      ∑ l : Fin n, if j ≤ l ∧ l ≤ k then U j l * Y l ⟨c.1, by omega⟩ else 0) := by
    ext r c
    rw [Matrix.mul_apply, ← Equiv.sum_comp eSum]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h0_eq_sum : zeroIdx = eSum (Sum.inl 0) := by
      ext; simp [zeroIdx, eSum, finSumFinEquiv_apply_left]
    have h0_B : B (eSum (Sum.inl 0)) c =
        ∑ l : Fin n, if j ≤ l then U j l * Y l ⟨c.1, by omega⟩ else 0 := by
      have hv0 : (e (eSum (Sum.inl 0))).1 = 0 := by
        simp [e, eSum, finSumFinEquiv_apply_left]
      simp only [B, Matrix.submatrix_apply, submatrixN_apply, hv0, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hjl
      · rfl
      · rw [hU.isUpperTriangular (not_le.mp hjl), zero_mul]
    have hsucc_B : ∀ m : Fin k.rev.1, B (eSum (Sum.inr m)) c =
        ∑ l : Fin k.rev.1, U₀ m l * Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩ := by
      intro m
      have hvm : (e (eSum (Sum.inr m))).1 ≠ 0 := by
        simp [e, eSum, finSumFinEquiv_apply_right]
      simp only [B, Matrix.submatrix_apply, submatrixN_apply, hvm, ↓reduceIte, Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective rowEmb hMono.injective _ _ ?_ (fun x ↦ ?_)
      · intro l hl
        have hlk : l.1 < k.1 + 1 := by
          by_contra hge
          exact hl ⟨⟨l.1 - (k.1 + 1), by omega⟩, by ext; simp [rowEmb]; omega⟩
        have hlt : l < ⟨k.1 + (e (eSum (Sum.inr m))).1, by omega⟩ := by
          simp only [Fin.lt_def, e, eSum, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
            Fin.val_natAdd]
          omega
        rw [hU.isUpperTriangular hlt, zero_mul]
      · simp only [U₀, Matrix.submatrix_apply, rowEmb]
        congr 2
        ext
        simp [e, eSum, finSumFinEquiv_apply_right]
        omega
    by_cases hr : r.1 = 0
    · have hr_eq : r = zeroIdx := by ext; exact hr
      subst hr_eq
      simp only [Matrix.updateRow_self]
      have hT0 : T (eSum (Sum.inl 0)) (eSum (Sum.inl 0)) = 1 := by
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      have hTsucc : ∀ m : Fin k.rev.1, T (eSum (Sum.inl 0)) (eSum (Sum.inr m)) =
          -∑ l : Fin k.rev.1, uLeft l * U₀Inv l m := by
        intro m
        simp only [T, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rfl
      rw [h0_eq_sum, hT0, one_mul, h0_B]
      simp_rw [hsucc_B, hTsucc]
      have hcancel : (∑ m : Fin k.rev.1,
          (-∑ l : Fin k.rev.1, uLeft l * U₀Inv l m) *
            ∑ l' : Fin k.rev.1, U₀ m l' * Y ⟨k.1 + 1 + l'.1, by omega⟩ ⟨c.1, by omega⟩) =
          -∑ l : Fin k.rev.1, uLeft l * Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩ := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        have hinner : ∀ l' : Fin k.rev.1, (∑ m : Fin k.rev.1,
            uLeft l * U₀Inv l m * (U₀ m l' * Y ⟨k.1 + 1 + l'.1, by omega⟩ ⟨c.1, by omega⟩)) =
            uLeft l * (U₀Inv * U₀) l l' * Y ⟨k.1 + 1 + l'.1, by omega⟩ ⟨c.1, by omega⟩ := by
          intro l'
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        simp_rw [hinner, hU₀Inv_mul]
        simp [Matrix.one_apply]
      rw [hcancel]
      have hsplit : (∑ l : Fin n, if j ≤ l then U j l * Y l ⟨c.1, by omega⟩ else 0) =
          (∑ l : Fin k.rev.1, uLeft l * Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩) +
            ∑ l : Fin n, if j ≤ l ∧ l ≤ k then U j l * Y l ⟨c.1, by omega⟩ else 0 := by
        have hhigh : (∑ l : Fin k.rev.1, uLeft l * Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩) =
            ∑ l : Fin n, if k < l then U j l * Y l ⟨c.1, by omega⟩ else 0 := by
          refine Fintype.sum_of_injective rowEmb hMono.injective _ _ ?_ (fun l ↦ ?_)
          · intro l hl
            have hlt : ¬ k < l := by
              intro hlt
              exact hl ⟨⟨l.1 - (k.1 + 1), by omega⟩, by ext; simp [rowEmb]; omega⟩
            simp [hlt]
          · have hlt : k < rowEmb l := by
              simp only [Fin.lt_def, rowEmb]
              omega
            simp [rowEmb, uLeft, hlt]
        rw [hhigh, add_comm (∑ l : Fin n, if k < l then U j l * Y l ⟨c.1, by omega⟩ else 0),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h1 : k < l
        · have hjl : j ≤ l := hjk.trans h1.le
          simp [h1, hjl]
        · have hle : l ≤ k := not_lt.mp h1
          by_cases h2 : j ≤ l
          · simp [h1, hle, h2]
          · simp [h1, hle, h2]
      rw [hsplit]
      abel
    · have hr_ne : r ≠ zeroIdx := Fin.ne_of_val_ne hr
      have hr_eq_sum : r = eSum (Sum.inr ⟨r.1 - 1, by omega⟩) := by
        ext
        simp only [eSum, finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
      have hr_symm : eSum.symm (eSum (Sum.inr ⟨r.1 - 1, by omega⟩)) =
          Sum.inr ⟨r.1 - 1, by omega⟩ :=
        Equiv.symm_apply_apply eSum _
      rw [Matrix.updateRow_apply, ite_eq_right hr_ne]
      dsimp only [B₀]
      rw [dite_eq_right hr]
      have hT0 : T (eSum (Sum.inr ⟨r.1 - 1, by omega⟩)) (eSum (Sum.inl 0)) = 0 := by
        simp only [T, Matrix.submatrix_apply, hr_symm, Equiv.symm_apply_apply]
        rfl
      have hTsucc : ∀ m : Fin k.rev.1,
          T (eSum (Sum.inr ⟨r.1 - 1, by omega⟩)) (eSum (Sum.inr m)) =
            U₀Inv ⟨r.1 - 1, by omega⟩ m := by
        intro m
        simp only [T, Matrix.submatrix_apply, hr_symm, Equiv.symm_apply_apply]
        rfl
      conv_lhs => rw [hr_eq_sum]
      rw [hT0, zero_mul, zero_add]
      simp_rw [hsucc_B, hTsucc]
      have hswap : (∑ m : Fin k.rev.1,
          U₀Inv ⟨r.1 - 1, by omega⟩ m *
            ∑ l : Fin k.rev.1, U₀ m l * Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩) =
          ∑ l : Fin k.rev.1, (U₀Inv * U₀) ⟨r.1 - 1, by omega⟩ l *
            Y ⟨k.1 + 1 + l.1, by omega⟩ ⟨c.1, by omega⟩ := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, Matrix.mul_apply]
      rw [hswap, hU₀Inv_mul]
      rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
      · simp only [Matrix.one_apply_eq, one_mul]
        congr 1
        ext
        simp only []
        omega
      · intro l _ hlr
        simp [hlr.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  let cFn : Fin n → R := fun l ↦ if h : j ≤ l ∧ l ≤ k then U j l else 0
  let fFn : Fin n → Fin (1 + k.rev.1) → R := fun l c ↦ Y l ⟨c.1, by omega⟩
  have hrow_eq : (fun c : Fin (1 + k.rev.1) ↦
      ∑ l : Fin n, if j ≤ l ∧ l ≤ k then U j l * Y l ⟨c.1, by omega⟩ else 0) =
      fun c ↦ ∑ l ∈ Finset.univ, cFn l * fFn l c := by
    ext c
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : j ≤ l ∧ l ≤ k
    · simp [cFn, fFn, hl]
    · simp [cFn, fFn, hl]
  rw [← hBdet, ← one_mul B.det, ← hTdet, ← Matrix.det_mul, hTB, hrow_eq, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : j ≤ l ∧ l ≤ k
  · simp only [cFn, fFn, dite_eq_left hl]
    congr 1
    have hsub : (B₀.updateRow zeroIdx (fun c ↦ Y l ⟨c.1, by omega⟩)).submatrix e.symm e.symm =
        submatrixN l k hl.2 Y := by
      ext r c
      rw [Matrix.submatrix_apply, Matrix.updateRow_apply, submatrixN_apply]
      by_cases hr : r.1 = 0
      · have heq : e.symm r = zeroIdx := by
          ext
          simp [zeroIdx, e, hr]
        rw [ite_eq_left heq, ite_eq_left hr]
        congr 1
      · have hne : e.symm r ≠ zeroIdx := Fin.ne_of_val_ne (by simp [zeroIdx, e]; omega)
        rw [ite_eq_right hne, ite_eq_right hr]
        simp only [B₀, e, finCongr_symm, finCongr_apply, Fin.val_cast, dite_eq_right hr]
    rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, minorN_def]
  · simp [cFn, hl]

/-- On a lower anti-triangular matrix `Y ∈ 𝒮⁻(n)`, `minorN j k hjk Y = 0` whenever `j < k`. -/
theorem minorN_eq_zero_of_isLowerAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {Y : Matrix (Fin n) (Fin n) R} (hY : IsLowerAntiTriangular Y) {j k : Fin n}
    (hjk : j < k) :
    minorN j k hjk.le Y = 0 := by
  have hlen : 0 < n - k.1 := by
    have hk : k.1 < n := k.isLt
    omega
  let zeroRow : Fin (n - k.1) := ⟨0, hlen⟩
  rw [minorN_def]
  refine Matrix.det_eq_zero_of_row_eq_zero zeroRow fun c ↦ ?_
  simp only [submatrixN_apply, zeroRow, ↓reduceIte]
  refine hY j ⟨c.1, by omega⟩ ?_
  have hc_le : (⟨c.1, by omega⟩ : Fin n) ≤ k.rev := by
    simp only [Fin.le_def, Fin.val_rev]
    omega
  exact hc_le.trans_lt (Fin.rev_lt_rev.mpr hjk)

end MinorsMN

end Papers.arxiv_2405_07254.Matrix
