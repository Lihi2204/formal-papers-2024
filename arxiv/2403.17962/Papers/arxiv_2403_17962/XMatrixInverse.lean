module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2403_17962.XMatrixRing

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.Normed

/-!
# Determinants, Characteristic Polynomials, and Inverses of X-Matrices

This module formalizes Section 4 (and the Cayley transformation from Section 3) of
`XMatrices240219.tex` (`arXiv:2403.17962`):

1. **Determinant and characteristic polynomial factorizations**: an `n × n` X-matrix decomposes
   recursively into nested `2 × 2` corner blocks (`Matrix.xMatrixBlock`) plus a `1 × 1` center
   entry when `n` is odd, factoring both `Matrix.det` and `Matrix.charpoly` into quadratic blocks
   over any commutative ring.
2. **Invertibility inside `X`**: `(xMatrixSubring K n)ˣ` coincides with `GL (Fin n) K ∩ X`
   (`Matrix.IsXMatrix.inv`, `Matrix.xMatrixGLSubgroup`, `Matrix.xMatrixSubringUnitsEquiv`),
   and the Cayley transformation `(1 - A) * (1 + A)⁻¹` preserves `Matrix.IsXMatrix`.
3. **Explicit double-diagonal inverse formulas and Neumann series**: for `A = D + E * J` with
   `D` invertible (or `E` invertible), explicit formulas for `A⁻¹` inverting only diagonal matrices
   and the geometric/Neumann series representation when `‖F * J‖ < 1`.

## Main declarations

- `Matrix.exists_nonzero_isXMatrix_not_isUnit`: non-invertible nonzero X-matrix witness for
  `2 ≤ n`.
- `Matrix.xMatrixPairIdx`, `Matrix.xMatrixPairIdx_lt_rev`, `Matrix.xMatrixPairIdx_ne_rev`,
  `Matrix.xMatrixBlock`, `Matrix.det_xMatrixBlock`, `Matrix.charpoly_xMatrixBlock`,
  `Matrix.peelEquiv`, `Matrix.IsXMatrix.det_eq_even`, `Matrix.IsXMatrix.det_eq_odd`,
  `Matrix.det_xMatrix_fin_three`: recursive `2 × 2` block decomposition and determinant product
  formulas for X-matrices.
- `Matrix.IsXMatrix.charpoly_eq_even`, `Matrix.IsXMatrix.charpoly_eq_odd`: quadratic
  factorization of the characteristic polynomial of an X-matrix over any commutative ring.
- `Matrix.IsXMatrix.nonsing_inv_of_isUnit`, `Matrix.IsXMatrix.inv`, `Matrix.IsXMatrix.cayley`,
  `Matrix.isUnit_xMatrixSubring_iff_isUnit`, `Matrix.xMatrixGLSubgroup`,
  `Matrix.xMatrixSubringUnitsEquiv`, `Matrix.not_mem_range_map_intCast_inv_two_smul`: closure of
  X-matrices under inversion, `Xˣ = GL(n, K) ∩ X`, Cayley transform, and `Mat(n, ℤ) ⊆ Mat(n, ℚ)`
  separating witness.
- `Matrix.xMatrix_inv_eq_of_diag_ne_zero`, `Matrix.xMatrix_inv_eq_of_antiDiag_ne_zero`,
  `Matrix.xMatrix_one_add_inv_eq_tsum`, `Matrix.xMatrix_inv_eq_tsum_mul_diag_inv`: explicit
  double-diagonal inverse formulas and Neumann series convergence.

## Source correspondence

- `XMatrices240219.tex`, Section 4 (`The inverse of an X-matrix`,
  `arXiv:2403.17962`):
  - Non-invertible nonzero X-matrix: `Matrix.exists_nonzero_isXMatrix_not_isUnit`.
  - Lemma: `Matrix.IsXMatrix.det_eq_even`, `Matrix.IsXMatrix.det_eq_odd`.
  - Remark (`3 × 3` determinant): `Matrix.det_xMatrix_fin_three`.
  - Remark: `Matrix.IsXMatrix.charpoly_eq_even`,
    `Matrix.IsXMatrix.charpoly_eq_odd`.
  - Proposition: `Matrix.IsXMatrix.nonsing_inv_of_isUnit`,
    `Matrix.IsXMatrix.inv`, `Matrix.xMatrixSubringUnitsEquiv`.
  - Remark (`Mat(n, ℤ) ⊆ Mat(n, ℚ)`): `Matrix.not_mem_range_map_intCast_inv_two_smul`.
  - Section 3 Cayley transform: `Matrix.IsXMatrix.cayley`.
  - Subsection 4.2: `Matrix.xMatrix_inv_eq_of_diag_ne_zero`,
    `Matrix.xMatrix_inv_eq_of_antiDiag_ne_zero` (repaired), `Matrix.xMatrix_one_add_inv_eq_tsum`,
    `Matrix.xMatrix_inv_eq_tsum_mul_diag_inv`.

## Formalization Notes

- Subsection 4.2 (`XMatrices240219.tex`, lines 573–577 and 555): the second explicit inverse
  formula omits the inverse on `E` (writing `J(I - G G^{\AT})^{-1}(I - G J) E` instead of
  `J(I - G G^{\AT})^{-1}(I - G J) E^{-1}`), sets `a_{i,i} = e_{i,i} \neq 0` instead of
  `e_{i,i} \neq 0`, and writes `n - i` instead of `n - i + 1` in the pairing index.
  Formalized in repaired form as `Matrix.xMatrix_inv_eq_of_antiDiag_ne_zero` (with counterexample
  in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Matrix

open Polynomial

section NonInvertibleExample

/-- For `n ≥ 2` over any nontrivial ring `R`, there exists a nonzero X-matrix that is not a
unit. -/
theorem exists_nonzero_isXMatrix_not_isUnit {n : ℕ} {R : Type*} [Ring R] [Nontrivial R]
    (hn : 2 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) R, A ≠ 0 ∧ A.IsXMatrix ∧ ¬ IsUnit A := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  refine ⟨diagonal (Pi.single i₀ (1 : R)), ?_, isXMatrix_diagonal _, ?_⟩
  · intro h
    have h0 := congrFun₂ h i₀ i₀
    simp only [diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h0
    exact one_ne_zero h0
  · rintro ⟨u, hu⟩
    have hmul : (u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).1 *
        diagonal (Pi.single i₀ (1 : R)) = 1 := by
      rw [← hu, Units.inv_mul]
    have hrow := congrFun₂ hmul i₁ i₁
    simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.single_eq_of_ne h01.symm, Matrix.one_apply_eq] at hrow
    exact zero_ne_one hrow

end NonInvertibleExample

section BlockPeeling

/-- Maps `i : Fin (n / 2)` to the outer row/column index `⟨i.val, _⟩ : Fin n`. -/
def xMatrixPairIdx {n : ℕ} (i : Fin (n / 2)) : Fin n :=
  ⟨i.val, by omega⟩

/-- Definitional unfolding of `Matrix.xMatrixPairIdx`. -/
theorem xMatrixPairIdx_def {n : ℕ} (i : Fin (n / 2)) :
    xMatrixPairIdx i = ⟨i.val, by omega⟩ :=
  rfl

@[simp, grind =]
theorem val_xMatrixPairIdx {n : ℕ} (i : Fin (n / 2)) :
    (xMatrixPairIdx i : ℕ) = i.val :=
  rfl

/-- For every `i : Fin (n / 2)`, `xMatrixPairIdx i` is strictly less than its reversed index. -/
theorem xMatrixPairIdx_lt_rev {n : ℕ} (i : Fin (n / 2)) :
    (xMatrixPairIdx i : ℕ) < ((xMatrixPairIdx i).rev : ℕ) := by
  simp only [val_xMatrixPairIdx, Fin.val_rev]
  omega

/-- For every `i : Fin (n / 2)`, `xMatrixPairIdx i ≠ (xMatrixPairIdx i).rev`. -/
theorem xMatrixPairIdx_ne_rev {n : ℕ} (i : Fin (n / 2)) :
    xMatrixPairIdx i ≠ (xMatrixPairIdx i).rev :=
  Fin.ne_of_lt (xMatrixPairIdx_lt_rev i)

/-- The `2 × 2` corner submatrix of `A` corresponding to the paired indices
`(xMatrixPairIdx i, (xMatrixPairIdx i).rev)`. -/
def xMatrixBlock {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) (i : Fin (n / 2)) :
    Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun r c ↦
    A (if r = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev)
      (if c = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev)

/-- Definitional unfolding of `Matrix.xMatrixBlock`. -/
theorem xMatrixBlock_def {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) (i : Fin (n / 2)) :
    xMatrixBlock A i = Matrix.of fun r c ↦
      A (if r = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev)
        (if c = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev) :=
  rfl

@[simp, grind =]
theorem xMatrixBlock_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) (i : Fin (n / 2))
    (r c : Fin 2) :
    xMatrixBlock A i r c =
      A (if r = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev)
        (if c = 0 then xMatrixPairIdx i else (xMatrixPairIdx i).rev) :=
  rfl

/-- Determinant of `xMatrixBlock A i` over any commutative ring. -/
theorem det_xMatrixBlock {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) :
    (xMatrixBlock A i).det =
      A (xMatrixPairIdx i) (xMatrixPairIdx i) *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev -
        A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i) := by
  rw [Matrix.det_fin_two]
  rfl

/-- Characteristic polynomial of the paired `2 × 2` block `xMatrixBlock A i`. -/
theorem charpoly_xMatrixBlock {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) :
    (xMatrixBlock A i).charpoly =
      (X - C (A (xMatrixPairIdx i) (xMatrixPairIdx i))) *
          (X - C (A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev)) -
        C (A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i)) := by
  rw [Matrix.charpoly, det_fin_two]
  simp [xMatrixBlock_apply, C_mul]


/-- Equivalence `Fin 2 ⊕ Fin n ≃ Fin (n + 2)` peeling off the outer pair `(0, n + 1)` from the
interior `Fin n`. -/
def peelEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun := Sum.elim (fun r ↦ match r.val with | 0 => 0 | _ => Fin.last (n + 1))
    (fun k ↦ k.succ.castSucc)
  invFun x :=
    if hx0 : x.val = 0 then .inl 0
    else if hx1 : x.val = n + 1 then .inl 1
    else .inr ⟨x.val - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨r, hr⟩ | k
    · interval_cases r
      · simp
      · simp
    · have hk : k.val < n := k.isLt
      simp only [Sum.elim_inr, Fin.val_castSucc, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_right_cancel_iff, Nat.ne_of_lt hk, Sum.inr.injEq]
      ext
      simp
  right_inv x := by
    dsimp only
    split_ifs with hx0 hx1
    · ext; exact hx0.symm
    · ext; exact hx1.symm
    · ext; simp only [Sum.elim_inr, Fin.val_castSucc, Fin.val_succ]; omega

@[simp]
theorem peelEquiv_inl_zero (n : ℕ) : peelEquiv n (.inl 0) = 0 := rfl

@[simp]
theorem peelEquiv_inl_one (n : ℕ) : peelEquiv n (.inl 1) = Fin.last (n + 1) := rfl

@[simp]
theorem peelEquiv_inr (n : ℕ) (k : Fin n) : peelEquiv n (.inr k) = k.succ.castSucc :=
  rfl

private lemma succ_castSucc_rev {n : ℕ} (k : Fin n) :
    (k.succ.castSucc : Fin (n + 2)).rev = k.rev.succ.castSucc := by
  ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

private lemma peel_inner_ne_zero {n : ℕ} (k : Fin n) :
    (k.succ.castSucc : Fin (n + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma peel_inner_ne_last {n : ℕ} (k : Fin n) :
    (k.succ.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private lemma zero_rev_eq_last (n : ℕ) :
    (0 : Fin (n + 2)).rev = Fin.last (n + 1) := by
  ext
  simp

private lemma last_rev_eq_zero (n : ℕ) :
    (Fin.last (n + 1) : Fin (n + 2)).rev = 0 := by
  ext
  simp

/-- Restricting an X-matrix of size `n + 2` to its interior `Fin n` yields an X-matrix of size
`n`. -/
theorem IsXMatrix.peel_inner {n : ℕ} {α : Type*} [Zero α]
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) α} (hA : A.IsXMatrix) :
    (A.submatrix (fun k : Fin n ↦ k.succ.castSucc)
      (fun k : Fin n ↦ k.succ.castSucc)).IsXMatrix := by
  intro i j hij hrev
  have hij' : i.succ.castSucc ≠ j.succ.castSucc := fun h ↦ hij (by
    ext; have := congrArg Fin.val h; simpa using this)
  have hrev' : j.succ.castSucc ≠ (i.succ.castSucc : Fin (n + 2)).rev := by
    rw [succ_castSucc_rev]
    intro h
    apply hrev
    ext
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  exact hA.apply_eq_zero hij' hrev'

/-- Reindexing an `(n + 2) × (n + 2)` X-matrix by `peelEquiv n` yields a block-diagonal
matrix with upper-left `2 × 2` corner block and lower-right `n × n` inner X-matrix. -/
theorem IsXMatrix.submatrix_peelEquiv {n : ℕ} {α : Type*} [Zero α]
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) α} (hA : A.IsXMatrix) :
    A.submatrix (peelEquiv n) (peelEquiv n) =
      fromBlocks (xMatrixBlock A ⟨0, by omega⟩) 0 0
        (A.submatrix (fun k : Fin n ↦ k.succ.castSucc)
          (fun k : Fin n ↦ k.succ.castSucc)) := by
  ext x y
  rcases x with ⟨r, hr⟩ | i <;> rcases y with ⟨c, hc⟩ | j
  · simp only [submatrix_apply, fromBlocks_apply₁₁, xMatrixBlock, Matrix.of_apply,
      xMatrixPairIdx]
    interval_cases r <;> interval_cases c <;>
      simp [peelEquiv]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply, peelEquiv_inr]
    interval_cases r
    · change A 0 j.succ.castSucc = 0
      exact hA.apply_eq_zero (peel_inner_ne_zero j).symm
        (by rw [zero_rev_eq_last]; exact peel_inner_ne_last j)
    · change A (Fin.last (n + 1)) j.succ.castSucc = 0
      exact hA.apply_eq_zero (peel_inner_ne_last j).symm
        (by rw [last_rev_eq_zero]; exact peel_inner_ne_zero j)
  · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply, peelEquiv_inr]
    interval_cases c
    · change A i.succ.castSucc 0 = 0
      exact hA.apply_eq_zero (peel_inner_ne_zero i)
        (by rw [succ_castSucc_rev]; exact fun h ↦ peel_inner_ne_zero i.rev (by
          simpa using h.symm))
    · change A i.succ.castSucc (Fin.last (n + 1)) = 0
      exact hA.apply_eq_zero (peel_inner_ne_last i)
        (by rw [succ_castSucc_rev]; exact fun h ↦ peel_inner_ne_last i.rev (by
          simpa using h.symm))
  · simp only [submatrix_apply, fromBlocks_apply₂₂, peelEquiv_inr]

private lemma xMatrixBlock_peel_inner {n : ℕ} {α : Type*} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) α)
    (i : Fin (n / 2)) :
    xMatrixBlock (A.submatrix (fun k : Fin n ↦ k.succ.castSucc)
        (fun k : Fin n ↦ k.succ.castSucc)) i =
      xMatrixBlock A ⟨i.val + 1, by omega⟩ := by
  ext r c
  simp only [xMatrixBlock, submatrix_apply, Matrix.of_apply, xMatrixPairIdx]
  have h2 : (⟨i.val, by omega⟩ : Fin n).rev.succ.castSucc =
      (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev := by
    ext
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
    omega
  fin_cases r <;> fin_cases c <;> simp [h2]

end BlockPeeling

section DeterminantAndCharpoly

variable {R : Type*} [CommRing R]

private lemma det_isXMatrix_even_aux : ∀ (n : ℕ), Even n →
    ∀ (A : Matrix (Fin n) (Fin n) R), A.IsXMatrix →
      A.det = ∏ i : Fin (n / 2), (xMatrixBlock A i).det := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A hA
    rcases n with _ | _ | m
    · simp
    · exfalso
      obtain ⟨k, hk⟩ := hn
      omega
    · have hm : Even m := by
        obtain ⟨k, hk⟩ := hn
        refine ⟨k - 1, by omega⟩
      let B := A.submatrix (fun k : Fin m ↦ k.succ.castSucc)
        (fun k : Fin m ↦ k.succ.castSucc)
      have hsub := hA.submatrix_peelEquiv
      have hdet_peel : A.det = (xMatrixBlock A ⟨0, by omega⟩).det * B.det := by
        rw [← Matrix.det_submatrix_equiv_self (peelEquiv m) A, hsub, det_fromBlocks_zero₁₂]
      have hB := ih m (by omega) hm B hA.peel_inner
      rw [hdet_peel, hB]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      let e : Fin (m / 2 + 1) ≃ Fin ((m + 2) / 2) := finCongr hdiv.symm
      rw [← Fintype.prod_equiv e _ (fun i ↦ (xMatrixBlock A i).det) fun i ↦ by
        simp only [e, finCongr_apply]
        congr 1]
      rw [Fin.prod_univ_succ]
      refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
      · congr 2
      · dsimp only [B]
        rw [xMatrixBlock_peel_inner]
        congr 2

private lemma det_isXMatrix_odd_aux : ∀ (n : ℕ) (hn : Odd n),
    ∀ (A : Matrix (Fin n) (Fin n) R), A.IsXMatrix →
      A.det = (∏ i : Fin (n / 2), (xMatrixBlock A i).det) *
        A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
          ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A hA
    rcases n with _ | _ | m
    · exfalso
      obtain ⟨k, hk⟩ := hn
      omega
    · simp
    · have hm : Odd m := by
        obtain ⟨k, hk⟩ := hn
        refine ⟨k - 1, by omega⟩
      let B := A.submatrix (fun k : Fin m ↦ k.succ.castSucc)
        (fun k : Fin m ↦ k.succ.castSucc)
      have hsub := hA.submatrix_peelEquiv
      have hdet_peel : A.det = (xMatrixBlock A ⟨0, by omega⟩).det * B.det := by
        rw [← Matrix.det_submatrix_equiv_self (peelEquiv m) A, hsub, det_fromBlocks_zero₁₂]
      have hB := ih m (by omega) hm B hA.peel_inner
      rw [hdet_peel, hB, ← mul_assoc]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      have hcenter : B ⟨m / 2, Nat.div_lt_self hm.pos (by decide : 1 < 2)⟩
            ⟨m / 2, Nat.div_lt_self hm.pos (by decide : 1 < 2)⟩ =
          A ⟨(m + 2) / 2, Nat.div_lt_self (by omega) (by decide : 1 < 2)⟩
            ⟨(m + 2) / 2, Nat.div_lt_self (by omega) (by decide : 1 < 2)⟩ := by
        simp only [B, submatrix_apply]
        have hidx : (⟨m / 2, Nat.div_lt_self hm.pos (by decide : 1 < 2)⟩ :
            Fin m).succ.castSucc =
          ⟨(m + 2) / 2, Nat.div_lt_self (by omega) (by decide : 1 < 2)⟩ := by
          ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hidx]
      rw [hcenter]
      congr 1
      let e : Fin (m / 2 + 1) ≃ Fin ((m + 2) / 2) := finCongr hdiv.symm
      rw [← Fintype.prod_equiv e _ (fun i ↦ (xMatrixBlock A i).det) fun i ↦ by
        simp only [e, finCongr_apply]
        congr 1]
      rw [Fin.prod_univ_succ]
      refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
      · congr 2
      · dsimp only [B]
        rw [xMatrixBlock_peel_inner]
        congr 2

/-- Determinant formula for an even-size X-matrix over any commutative ring. -/
theorem IsXMatrix.det_eq_even {n : ℕ} (hn : Even n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsXMatrix) :
    A.det = ∏ i : Fin (n / 2),
      (A (xMatrixPairIdx i) (xMatrixPairIdx i) *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev -
        A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i)) := by
  rw [det_isXMatrix_even_aux n hn A hA]
  refine Finset.prod_congr rfl fun i _ ↦ det_xMatrixBlock A i

/-- Determinant formula for an odd-size X-matrix over any commutative ring. -/
theorem IsXMatrix.det_eq_odd {n : ℕ} (hn : Odd n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsXMatrix) :
    A.det = (∏ i : Fin (n / 2),
      (A (xMatrixPairIdx i) (xMatrixPairIdx i) *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev -
        A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i))) *
      A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
        ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩ := by
  rw [det_isXMatrix_odd_aux n hn A hA]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ det_xMatrixBlock A i

/-- Determinant of a `3 × 3` X-matrix equals `a b c - d b e`. -/
theorem det_xMatrix_fin_three (a b c d e : R) :
    (Matrix.of (n := Fin 3) (m := Fin 3) fun i j ↦
      match i.val, j.val with
      | 0, 0 => a | 0, 2 => d
      | 1, 1 => b
      | 2, 0 => e | 2, 2 => c
      | _, _ => 0).det = a * b * c - d * b * e := by
  have hX : (Matrix.of (n := Fin 3) (m := Fin 3) fun i j ↦
      match i.val, j.val with
      | 0, 0 => a | 0, 2 => d
      | 1, 1 => b
      | 2, 0 => e | 2, 2 => c
      | _, _ => 0).IsXMatrix := by
    intro i j hij hrev
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hX.det_eq_odd (by decide : Odd 3)]
  simp [xMatrixPairIdx]
  ring

private lemma isXMatrix_charmatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) :
    A.charmatrix.IsXMatrix := by
  rw [Matrix.charmatrix, Matrix.scalar_apply]
  exact (isXMatrix_diagonal _).sub (hA.map (map_zero C))

/-- Characteristic polynomial of an even-size X-matrix over any commutative ring. -/
theorem IsXMatrix.charpoly_eq_even {n : ℕ} (hn : Even n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsXMatrix) :
    A.charpoly = ∏ i : Fin (n / 2),
      ((X - C (A (xMatrixPairIdx i) (xMatrixPairIdx i))) *
          (X - C (A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev)) -
        C (A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i))) := by
  rw [Matrix.charpoly, (isXMatrix_charmatrix hA).det_eq_even hn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne := xMatrixPairIdx_ne_rev i
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ hne,
    charmatrix_apply_ne _ _ _ hne.symm, neg_mul_neg, C_mul]

/-- Characteristic polynomial of an odd-size X-matrix over any commutative ring. -/
theorem IsXMatrix.charpoly_eq_odd {n : ℕ} (hn : Odd n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsXMatrix) :
    A.charpoly = (∏ i : Fin (n / 2),
      ((X - C (A (xMatrixPairIdx i) (xMatrixPairIdx i))) *
          (X - C (A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev)) -
        C (A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i)))) *
      (X - C (A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
        ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩)) := by
  rw [Matrix.charpoly, (isXMatrix_charmatrix hA).det_eq_odd hn]
  simp only [charmatrix_apply_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne := xMatrixPairIdx_ne_rev i
  simp only [charmatrix_apply_ne _ _ _ hne, charmatrix_apply_ne _ _ _ hne.symm,
    neg_mul_neg, C_mul]

end DeterminantAndCharpoly

section InverseInX

private lemma inv_fromBlocks_zero {m k R : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [CommRing R] {M₁₁ : Matrix m m R} {M₂₂ : Matrix k k R}
    (hu : IsUnit (fromBlocks M₁₁ (0 : Matrix m k R) 0 M₂₂).det) :
    (fromBlocks M₁₁ (0 : Matrix m k R) 0 M₂₂)⁻¹ = fromBlocks M₁₁⁻¹ 0 0 M₂₂⁻¹ := by
  rw [det_fromBlocks_zero₁₂, IsUnit.mul_iff] at hu
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply]
  simp [mul_nonsing_inv _ hu.1, mul_nonsing_inv _ hu.2, fromBlocks_one]

private lemma nonsing_inv_submatrix_equiv {m k R : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [CommRing R] (e : m ≃ k) {A : Matrix k k R} (hu : IsUnit A.det) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  refine inv_eq_right_inv ?_
  rw [submatrix_mul_equiv A A⁻¹ e e e, mul_nonsing_inv A hu]
  ext i j
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

private lemma isXMatrix_inv_aux : ∀ (n : ℕ),
    ∀ {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      A.IsXMatrix → IsUnit A.det → A⁻¹.IsXMatrix := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R _ A hA hu
    rcases n with _ | _ | m
    · intro i
      exact Fin.elim0 i
    · exact isXMatrix_of_le_two (by omega) _
    · let B := A.submatrix (fun k : Fin m ↦ k.succ.castSucc)
        (fun k : Fin m ↦ k.succ.castSucc)
      let C := xMatrixBlock A ⟨0, by omega⟩
      have hsub := hA.submatrix_peelEquiv
      have hu_peel : IsUnit (fromBlocks C (0 : Matrix (Fin 2) (Fin m) R) 0 B).det := by
        rw [← hsub, Matrix.det_submatrix_equiv_self]
        exact hu
      have huB : IsUnit B.det := by
        rw [det_fromBlocks_zero₁₂, IsUnit.mul_iff] at hu_peel
        exact hu_peel.2
      have hBinv : B⁻¹.IsXMatrix := ih m (by omega) B hA.peel_inner huB
      have hinv_eq : A⁻¹.submatrix (peelEquiv m) (peelEquiv m) =
          fromBlocks C⁻¹ 0 0 B⁻¹ := by
        rw [← nonsing_inv_submatrix_equiv (peelEquiv m) hu, hsub, inv_fromBlocks_zero hu_peel]
      intro i j hij hrev
      have h_eq : A⁻¹ i j = (A⁻¹.submatrix (peelEquiv m) (peelEquiv m))
          ((peelEquiv m).symm i) ((peelEquiv m).symm j) := by
        simp
      rw [h_eq, hinv_eq]
      cases hi : (peelEquiv m).symm i with
      | inl ri =>
        cases hj : (peelEquiv m).symm j with
        | inl rj =>
          exfalso
          have hi_val : i = peelEquiv m (.inl ri) := (Equiv.symm_apply_eq _).mp hi
          have hj_val : j = peelEquiv m (.inl rj) := (Equiv.symm_apply_eq _).mp hj
          fin_cases ri <;> fin_cases rj <;> simp_all
        | inr kj => simp
      | inr ki =>
        cases hj : (peelEquiv m).symm j with
        | inl rj => simp
        | inr kj =>
          have hi_val : i = ki.succ.castSucc := by
            simpa using (Equiv.symm_apply_eq (peelEquiv m)).mp hi
          have hj_val : j = kj.succ.castSucc := by
            simpa using (Equiv.symm_apply_eq (peelEquiv m)).mp hj
          have hne : ki ≠ kj := fun h ↦ hij (by rw [hi_val, hj_val, h])
          have hrev' : kj ≠ ki.rev := by
            intro h
            apply hrev
            rw [hi_val, hj_val, succ_castSucc_rev, h]
          simpa using hBinv.apply_eq_zero hne hrev'

/-- If an X-matrix `A` over a commutative ring has a unit determinant, its inverse `A⁻¹` is an
X-matrix. -/
theorem IsXMatrix.nonsing_inv_of_isUnit {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) (hu : IsUnit A.det) :
    A⁻¹.IsXMatrix :=
  isXMatrix_inv_aux n A hA hu

/-- Over a field `K`, the inverse `A⁻¹` of any X-matrix `A` is an X-matrix. -/
theorem IsXMatrix.inv {n : ℕ} {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsXMatrix) : A⁻¹.IsXMatrix := by
  by_cases hdet : A.det = 0
  · rw [nonsing_inv_apply_not_isUnit _ (by simp [hdet])]
    exact isXMatrix_zero
  · exact hA.nonsing_inv_of_isUnit (Ne.isUnit hdet)

/-- The Cayley transformation `(1 - A) * (1 + A)⁻¹` of an X-matrix `A` over a field is an
X-matrix. -/
theorem IsXMatrix.cayley {n : ℕ} {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsXMatrix) : ((1 - A) * (1 + A)⁻¹).IsXMatrix :=
  (isXMatrix_one.sub hA).mul (isXMatrix_one.add hA).inv

/-- An element of `xMatrixSubring R n` over a commutative ring is a unit in `xMatrixSubring R n`
if and only if it is a unit in `Matrix (Fin n) (Fin n) R`. -/
theorem isUnit_xMatrixSubring_iff_isUnit {n : ℕ} {R : Type*} [CommRing R]
    (A : xMatrixSubring R n) :
    IsUnit A ↔ IsUnit (A : Matrix (Fin n) (Fin n) R) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨(u : xMatrixSubring R n).1, (u⁻¹ : (xMatrixSubring R n)ˣ).1,
      congrArg Subtype.val u.mul_inv, congrArg Subtype.val u.inv_mul⟩, rfl⟩
  · intro hu
    have hdet : IsUnit (A : Matrix (Fin n) (Fin n) R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hinv : (A : Matrix (Fin n) (Fin n) R)⁻¹ ∈ xMatrixSubring R n :=
      A.2.nonsing_inv_of_isUnit hdet
    exact ⟨⟨A, ⟨_, hinv⟩, Subtype.ext (mul_nonsing_inv _ hdet),
      Subtype.ext (nonsing_inv_mul _ hdet)⟩, rfl⟩

/-- Over a field `K`, an X-matrix `A` is a unit in `xMatrixSubring K n` if and only if
`A.det ≠ 0`. -/
theorem isUnit_xMatrixSubring_iff_det_ne_zero {n : ℕ} {K : Type*} [Field K]
    (A : xMatrixSubring K n) :
    IsUnit A ↔ (A : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
  rw [isUnit_xMatrixSubring_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The subgroup `GL(n, K) ∩ X` of invertible X-matrices inside `GL (Fin n) K`. -/
def xMatrixGLSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K).IsXMatrix}
  one_mem' := isXMatrix_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' {g} hg := by
    change ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).IsXMatrix
    rw [Matrix.coe_units_inv]
    exact hg.inv

@[simp]
theorem mem_xMatrixGLSubgroup {K : Type*} [Field K] {n : ℕ} {g : GL (Fin n) K} :
    g ∈ xMatrixGLSubgroup K n ↔ (g : Matrix (Fin n) (Fin n) K).IsXMatrix :=
  Iff.rfl

/-- Multiplicative group isomorphism `(xMatrixSubring K n)ˣ ≃* GL(n, K) ∩ X` establishing
`Xˣ = GL(n, K) ∩ X`. -/
def xMatrixSubringUnitsEquiv (K : Type*) [Field K] (n : ℕ) :
    (xMatrixSubring K n)ˣ ≃* xMatrixGLSubgroup K n where
  toFun u := ⟨⟨u.1.1, u⁻¹.1.1, congrArg Subtype.val u.mul_inv,
    congrArg Subtype.val u.inv_mul⟩, u.1.2⟩
  invFun g := ⟨⟨g.1.1, g.2⟩, ⟨(g.1⁻¹ : GL (Fin n) K).1,
    (xMatrixGLSubgroup K n).inv_mem g.2⟩,
    Subtype.ext g.1.mul_inv, Subtype.ext g.1.inv_mul⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

@[simp]
theorem coe_xMatrixSubringUnitsEquiv_apply {K : Type*} [Field K] {n : ℕ}
    (u : (xMatrixSubring K n)ˣ) :
    ((xMatrixSubringUnitsEquiv K n u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (u : Matrix (Fin n) (Fin n) K) :=
  rfl

@[simp]
theorem coe_xMatrixSubringUnitsEquiv_symm_apply {K : Type*} [Field K] {n : ℕ}
    (g : xMatrixGLSubgroup K n) :
    (((xMatrixSubringUnitsEquiv K n).symm g : xMatrixSubring K n) :
        Matrix (Fin n) (Fin n) K) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  rfl

/-- Concrete witness `2 I ∈ Mat(n, ℤ) ∩ GL(n, ℚ)` for `n ≥ 1` whose rational inverse `(1 / 2) I`
does not lie in `Mat(n, ℤ)`. -/
theorem not_mem_range_map_intCast_inv_two_smul {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((2 • (1 : Matrix (Fin n) (Fin n) ℤ)).map Int.cast : Matrix (Fin n) (Fin n) ℚ) ∧
      ¬ ∃ B : Matrix (Fin n) (Fin n) ℤ,
        B.map Int.cast =
          ((2 • (1 : Matrix (Fin n) (Fin n) ℤ)).map Int.cast : Matrix (Fin n) (Fin n) ℚ)⁻¹ := by
  let A : Matrix (Fin n) (Fin n) ℚ := (2 • (1 : Matrix (Fin n) (Fin n) ℤ)).map Int.cast
  have hA : A = (2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    dsimp only [A]
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hinv_r : A * ((2⁻¹ : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) = 1 := by
    rw [hA, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hAinv : A⁻¹ = (2⁻¹ : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := inv_eq_right_inv hinv_r
  have hinv_l : A⁻¹ * A = 1 := by
    rw [hAinv, hA, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨⟨⟨A, A⁻¹, by rw [hAinv]; exact hinv_r, hinv_l⟩, rfl⟩, ?_⟩
  rintro ⟨B, hB⟩
  have h00 := congrFun₂ hB ⟨0, hn⟩ ⟨0, hn⟩
  rw [hAinv] at h00
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hnum : (2 : ℚ) * (B ⟨0, hn⟩ ⟨0, hn⟩ : ℚ) = 1 := by
    rw [h00, mul_inv_cancel₀ two_ne_zero]
  have hint : 2 * B ⟨0, hn⟩ ⟨0, hn⟩ = 1 := by exact_mod_cast hnum
  omega

end InverseInX

section ExplicitInverses

variable {n : ℕ} {K : Type*} [Field K]

/-- First explicit inverse formula: for `A = D + E * J` with `D = diagonal d`, `E = diagonal e`,
`d i ≠ 0`, and `d i * d i.rev ≠ e i * e i.rev` for all `i`, setting
`F = diagonal (fun i ↦ (d i)⁻¹ * e i)`, we have `1 - F * F^{\AT}` invertible and
`A⁻¹ = (1 - F * F^{\AT})⁻¹ * (1 - F * J) * D⁻¹`. -/
theorem xMatrix_inv_eq_of_diag_ne_zero (d e : Fin n → K)
    (hd : ∀ i, d i ≠ 0) (hdet : ∀ i, d i * d i.rev ≠ e i * e i.rev) :
    let F : Matrix (Fin n) (Fin n) K := diagonal fun i ↦ (d i)⁻¹ * e i
    let A : Matrix (Fin n) (Fin n) K := diagonal d + diagonal e * antiIdentity n K
    IsUnit (1 - F * F.antitranspose).det ∧ IsUnit A.det ∧
      A⁻¹ = (1 - F * F.antitranspose)⁻¹ * (1 - F * antiIdentity n K) * (diagonal d)⁻¹ := by
  intro F A
  have hFF : 1 - F * F.antitranspose =
      diagonal fun i ↦ 1 - (d i)⁻¹ * e i * ((d i.rev)⁻¹ * e i.rev) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [F, diagonal_antitranspose]
    · simp [F, diagonal_antitranspose, h]
  have hFF_det : (1 - F * F.antitranspose).det ≠ 0 := by
    rw [hFF, det_diagonal, Finset.prod_ne_zero_iff]
    intro i _ hzero
    apply hdet i
    have h1 : (d i)⁻¹ * e i * ((d i.rev)⁻¹ * e i.rev) = 1 := sub_eq_zero.mp hzero |>.symm
    have hd1 : d i ≠ 0 := hd i
    have hd2 : d i.rev ≠ 0 := hd i.rev
    calc
      d i * d i.rev = d i * d i.rev * ((d i)⁻¹ * e i * ((d i.rev)⁻¹ * e i.rev)) := by
        rw [h1, mul_one]
      _ = (d i * (d i)⁻¹) * (d i.rev * (d i.rev)⁻¹) * (e i * e i.rev) := by ring
      _ = e i * e i.rev := by rw [mul_inv_cancel₀ hd1, mul_inv_cancel₀ hd2]; ring
  have hFF_unit : IsUnit (1 - F * F.antitranspose).det := Ne.isUnit hFF_det
  have hD_det : (diagonal d).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hd i
  have hD_unit : IsUnit (diagonal d).det := Ne.isUnit hD_det
  have hDF : diagonal d * F = diagonal e := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [F, mul_inv_cancel_left₀ (hd i)]
    · simp [F, hij]
  have hA_fac : A = diagonal d * (1 + F * antiIdentity n K) := by
    rw [mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hDF]
  have hsq : (F * antiIdentity n K) * (F * antiIdentity n K) = F * F.antitranspose := by
    calc
      (F * antiIdentity n K) * (F * antiIdentity n K)
        = F * (antiIdentity n K * F) * antiIdentity n K := by simp only [Matrix.mul_assoc]
      _ = F * (F.antitranspose * antiIdentity n K) * antiIdentity n K := by
        rw [antiIdentity_mul_diagonal]
      _ = F * F.antitranspose * (antiIdentity n K * antiIdentity n K) := by
        simp only [Matrix.mul_assoc]
      _ = F * F.antitranspose := by rw [antiIdentity_mul_antiIdentity, Matrix.mul_one]
  have hprod_left :
      ((1 - F * F.antitranspose)⁻¹ * (1 - F * antiIdentity n K) * (diagonal d)⁻¹) * A = 1 := by
    calc
      ((1 - F * F.antitranspose)⁻¹ * (1 - F * antiIdentity n K) * (diagonal d)⁻¹) * A
        = (1 - F * F.antitranspose)⁻¹ * (1 - F * antiIdentity n K) *
            ((diagonal d)⁻¹ * diagonal d) * (1 + F * antiIdentity n K) := by
          rw [hA_fac]
          simp only [Matrix.mul_assoc]
      _ = (1 - F * F.antitranspose)⁻¹ * ((1 - F * antiIdentity n K) *
            (1 + F * antiIdentity n K)) := by
          rw [nonsing_inv_mul _ hD_unit, Matrix.mul_one, Matrix.mul_assoc]
      _ = (1 - F * F.antitranspose)⁻¹ * (1 - F * F.antitranspose) := by
          congr 1
          rw [← hsq]
          noncomm_ring
      _ = 1 := nonsing_inv_mul _ hFF_unit
  exact ⟨hFF_unit, isUnit_det_of_left_inverse hprod_left, inv_eq_left_inv hprod_left⟩

/-- Second explicit inverse formula (repaired): for `A = D + E * J` with `D = diagonal d`,
`E = diagonal e`, `e i ≠ 0`, and `e i * e i.rev ≠ d i * d i.rev` for all `i`, setting
`G = diagonal (fun i ↦ (e i)⁻¹ * d i)`, we have `1 - G * G^{\AT}` invertible and
`A⁻¹ = J * (1 - G * G^{\AT})⁻¹ * (1 - G * J) * E⁻¹`. -/
theorem xMatrix_inv_eq_of_antiDiag_ne_zero (d e : Fin n → K)
    (he : ∀ i, e i ≠ 0) (hdet : ∀ i, e i * e i.rev ≠ d i * d i.rev) :
    let G : Matrix (Fin n) (Fin n) K := diagonal fun i ↦ (e i)⁻¹ * d i
    let A : Matrix (Fin n) (Fin n) K := diagonal d + diagonal e * antiIdentity n K
    IsUnit (1 - G * G.antitranspose).det ∧ IsUnit A.det ∧
      A⁻¹ = antiIdentity n K * (1 - G * G.antitranspose)⁻¹ *
        (1 - G * antiIdentity n K) * (diagonal e)⁻¹ := by
  intro G A
  have hGG : 1 - G * G.antitranspose =
      diagonal fun i ↦ 1 - (e i)⁻¹ * d i * ((e i.rev)⁻¹ * d i.rev) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [G, diagonal_antitranspose]
    · simp [G, diagonal_antitranspose, h]
  have hGG_det : (1 - G * G.antitranspose).det ≠ 0 := by
    rw [hGG, det_diagonal, Finset.prod_ne_zero_iff]
    intro i _ hzero
    apply hdet i
    have h1 : (e i)⁻¹ * d i * ((e i.rev)⁻¹ * d i.rev) = 1 := sub_eq_zero.mp hzero |>.symm
    have he1 : e i ≠ 0 := he i
    have he2 : e i.rev ≠ 0 := he i.rev
    calc
      e i * e i.rev = e i * e i.rev * ((e i)⁻¹ * d i * ((e i.rev)⁻¹ * d i.rev)) := by
        rw [h1, mul_one]
      _ = (e i * (e i)⁻¹) * (e i.rev * (e i.rev)⁻¹) * (d i * d i.rev) := by ring
      _ = d i * d i.rev := by rw [mul_inv_cancel₀ he1, mul_inv_cancel₀ he2]; ring
  have hGG_unit : IsUnit (1 - G * G.antitranspose).det := Ne.isUnit hGG_det
  have hE_det : (diagonal e).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ he i
  have hE_unit : IsUnit (diagonal e).det := Ne.isUnit hE_det
  have hEG : diagonal e * G = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [G, mul_inv_cancel_left₀ (he i)]
    · simp [G, hij]
  have hA_fac : A = diagonal e * (1 + G * antiIdentity n K) * antiIdentity n K := by
    calc
      A = diagonal e * antiIdentity n K + diagonal e * G := by rw [hEG, add_comm]
      _ = diagonal e * antiIdentity n K +
            diagonal e * (G * antiIdentity n K) * antiIdentity n K := by
          rw [Matrix.mul_assoc (diagonal e), Matrix.mul_assoc G,
            antiIdentity_mul_antiIdentity, Matrix.mul_one]
      _ = diagonal e * (1 + G * antiIdentity n K) * antiIdentity n K := by
          rw [mul_add, Matrix.mul_one, add_mul, add_comm]
  have hsq : (G * antiIdentity n K) * (G * antiIdentity n K) = G * G.antitranspose := by
    calc
      (G * antiIdentity n K) * (G * antiIdentity n K)
        = G * (antiIdentity n K * G) * antiIdentity n K := by simp only [Matrix.mul_assoc]
      _ = G * (G.antitranspose * antiIdentity n K) * antiIdentity n K := by
        rw [antiIdentity_mul_diagonal]
      _ = G * G.antitranspose * (antiIdentity n K * antiIdentity n K) := by
        simp only [Matrix.mul_assoc]
      _ = G * G.antitranspose := by rw [antiIdentity_mul_antiIdentity, Matrix.mul_one]
  have hprod_left :
      (antiIdentity n K * (1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity n K) *
        (diagonal e)⁻¹) * A = 1 := by
    calc
      (antiIdentity n K * (1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity n K) *
          (diagonal e)⁻¹) * A
        = antiIdentity n K * ((1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity n K) *
            ((diagonal e)⁻¹ * diagonal e) * (1 + G * antiIdentity n K)) *
            antiIdentity n K := by
          rw [hA_fac]
          simp only [Matrix.mul_assoc]
      _ = antiIdentity n K * ((1 - G * G.antitranspose)⁻¹ *
            ((1 - G * antiIdentity n K) * (1 + G * antiIdentity n K))) * antiIdentity n K := by
          rw [nonsing_inv_mul _ hE_unit, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = antiIdentity n K * ((1 - G * G.antitranspose)⁻¹ * (1 - G * G.antitranspose)) *
            antiIdentity n K := by
          congr 2
          rw [← hsq]
          noncomm_ring
      _ = antiIdentity n K * 1 * antiIdentity n K := by rw [nonsing_inv_mul _ hGG_unit]
      _ = 1 := by rw [Matrix.mul_one, antiIdentity_mul_antiIdentity]
  exact ⟨hGG_unit, isUnit_det_of_left_inverse hprod_left, inv_eq_left_inv hprod_left⟩

/-- Neumann geometric series representation `(1 + X)⁻¹ = ∑' k, (-X)^k` for `‖X‖ < 1` in the
`L∞` operator norm over any complete normed commutative ring. -/
theorem xMatrix_one_add_inv_eq_tsum {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜]
    {X : Matrix (Fin n) (Fin n) 𝕜}
    (hX : @Norm.norm (Matrix (Fin n) (Fin n) 𝕜)
      (Matrix.linftyOpNormedRing (n := Fin n) (α := 𝕜)).toNorm X < 1) :
    (1 + X)⁻¹ = ∑' k : ℕ, (-X) ^ k := by
  open scoped Matrix.Norms.Operator in
  have hneg : ‖-X‖ < 1 := by rwa [norm_neg]
  open scoped Matrix.Norms.Operator in
  rw [nonsing_inv_eq_ringInverse, ← sub_neg_eq_add, NormedRing.inverse_one_sub (-X) hneg]
  rfl

/-- Neumann geometric series inverse for `A = diagonal d + diagonal e * J` over a complete
normed field when `d i ≠ 0` for all `i` and `‖F * J‖ < 1` in the `L∞` operator norm. -/
theorem xMatrix_inv_eq_tsum_mul_diag_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (d e : Fin n → 𝕜) (hd : ∀ i, d i ≠ 0)
    (hFJ : @Norm.norm (Matrix (Fin n) (Fin n) 𝕜)
      (Matrix.linftyOpNormedRing (n := Fin n) (α := 𝕜)).toNorm
      ((diagonal fun i ↦ (d i)⁻¹ * e i) * antiIdentity n 𝕜) < 1) :
    let F : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (d i)⁻¹ * e i
    let A : Matrix (Fin n) (Fin n) 𝕜 := diagonal d + diagonal e * antiIdentity n 𝕜
    IsUnit A.det ∧ A⁻¹ = (∑' k : ℕ, (-(F * antiIdentity n 𝕜)) ^ k) * (diagonal d)⁻¹ := by
  open scoped Matrix.Norms.Operator in
  intro F A
  have hneg : ‖-(F * antiIdentity n 𝕜)‖ < 1 := by rwa [norm_neg]
  have hunit_one_add : IsUnit (1 + F * antiIdentity n 𝕜) := by
    rw [← sub_neg_eq_add, ← Units.val_oneSub (-(F * antiIdentity n 𝕜)) hneg]
    exact Units.isUnit _
  have hunit_det : IsUnit (1 + F * antiIdentity n 𝕜).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_one_add
  have hD_det : IsUnit (diagonal d).det := by
    apply Ne.isUnit
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hd i
  have hDF : diagonal d * F = diagonal e := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [F, mul_inv_cancel_left₀ (hd i)]
    · simp [F, hij]
  have hA_fac : A = diagonal d * (1 + F * antiIdentity n 𝕜) := by
    rw [mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hDF]
  have hprod_left :
      ((∑' k : ℕ, (-(F * antiIdentity n 𝕜)) ^ k) * (diagonal d)⁻¹) * A = 1 := by
    calc
      ((∑' k : ℕ, (-(F * antiIdentity n 𝕜)) ^ k) * (diagonal d)⁻¹) * A
        = (1 + F * antiIdentity n 𝕜)⁻¹ * ((diagonal d)⁻¹ * diagonal d) *
            (1 + F * antiIdentity n 𝕜) := by
          rw [hA_fac]
          dsimp only [F]
          rw [← xMatrix_one_add_inv_eq_tsum hFJ]
          simp only [Matrix.mul_assoc]
      _ = (1 + F * antiIdentity n 𝕜)⁻¹ * (1 + F * antiIdentity n 𝕜) := by
          rw [nonsing_inv_mul _ hD_det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul _ hunit_det
  exact ⟨isUnit_det_of_left_inverse hprod_left, inv_eq_left_inv hprod_left⟩

end ExplicitInverses

end Matrix
