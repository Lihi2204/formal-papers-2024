module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2407_09901.StandardEquations

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Elementary Transformation and Block-Padding Matrices

This module formalizes the elementary permutation, Gaussian elimination, and block-padding matrices
underlying Algorithms 1--4 and Sections 3--4 of `arXiv:2407.09901`:

- Coordinate-to-first permutation `coordToFirstEquiv` and orthogonal permutation matrix
  `coordToFirstPerm` (`J_{[1], \phi_k}`).
- Suffix cyclic-rotation permutation `pivotShiftEquiv` and orthogonal permutation matrix
  `pivotShiftPerm` (`P_{[1], i}`).
- Unit lower-triangular column-elimination matrix `gaussElimMatrix` (`Q_{[1], i}`).
- Block-diagonal identity padding `blockDiagPadId` (`M_{[1], \eta}`), zero padding
  `blockDiagPadZero` (`\Delta_{[1], \eta}`), and principal block extractor `upperLeftBlock`.

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Section 3.1, Eqs. `(3.13)`--`(3.25)`: `coordToFirstPerm`, `pivotShiftPerm`, `gaussElimMatrix`,
    `blockDiagPadId`, `blockDiagPadZero`, `upperLeftBlock`.
  - Appendix B / Algorithm 1: elementary matrix definitions and congruence rules on
    `\amalg_{n, \phi}`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_09901

/-! ### 1. Coordinate-to-First Permutation (`J_{[1], \phi}` in Section 3.1) -/

section ElementaryMatrices

private lemma permMatrix_apply_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    σ.permMatrix ℝ r c = if σ r = c then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq]

private lemma permMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) r c = A (σ r) (σ c) := by
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply, Finset.sum_eq_single (σ c)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
    · simp
    · intro k _ hk
      simp only [permMatrix_apply_eq, hk.symm, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro j _ hj
    have hne : σ⁻¹ j ≠ c := by
      intro h
      exact hj ((Equiv.symm_apply_eq σ).mp h)
    simp only [permMatrix_apply_eq]
    split_ifs with heq
    · exact absurd heq hne
    · exact mul_zero _
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Coordinate-to-first permutation `Equiv.Perm (Fin n)` sending `0 ↦ φ`, `r ↦ r - 1` for
`1 ≤ r ≤ φ`, and `r ↦ r` for `φ < r`. -/
def coordToFirstEquiv (n : ℕ) (φ : Fin n) : Equiv.Perm (Fin n) where
  toFun r :=
    if r.val = 0 then φ
    else if h : r.val ≤ φ.val then ⟨r.val - 1, by have := φ.isLt; omega⟩
    else r
  invFun c :=
    if c = φ then ⟨0, Nat.zero_lt_of_lt φ.isLt⟩
    else if h : c.val < φ.val then ⟨c.val + 1, by have := φ.isLt; omega⟩
    else c
  left_inv r := by
    by_cases hr0 : r.val = 0
    · simp [hr0, Fin.ext_iff]
    · by_cases hrle : r.val ≤ φ.val
      · have hne : (⟨r.val - 1, by have := φ.isLt; omega⟩ : Fin n) ≠ φ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : (⟨r.val - 1, by have := φ.isLt; omega⟩ : Fin n).val < φ.val := by
          dsimp only; omega
        have hle : r ≤ φ := hrle
        simp [hr0, hle, hne, hlt, Fin.ext_iff]; omega
      · have hne : r ≠ φ := fun h ↦ hrle (h ▸ le_refl _)
        have hnle : ¬ r ≤ φ := hrle
        have hnlt : ¬ r < φ := fun hlt ↦ hrle (le_of_lt hlt)
        simp [hr0, hnle, hne, hnlt]
  right_inv c := by
    by_cases hceq : c = φ
    · subst hceq; simp
    · by_cases hclt : c.val < φ.val
      · simp only [hceq, ↓reduceIte, hclt, Fin.ext_iff]
        split_ifs with h0 hle <;> dsimp only at * <;> omega
      · have hcne0 : c.val ≠ 0 := fun hc0 ↦ hceq (Fin.ext (by omega))
        have hnle : ¬ c ≤ φ := fun hle ↦ by
          have : c.val ≤ φ.val := hle
          exact hceq (Fin.ext (by omega))
        have hnlt : ¬ c < φ := hclt
        simp [hceq, hnlt, hcne0, hnle]

@[simp, grind =]
theorem coordToFirstEquiv_zero (n : ℕ) (φ : Fin n) (h : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    coordToFirstEquiv n φ ⟨0, h⟩ = φ := by
  simp [coordToFirstEquiv]

/-- On indices `1 ≤ r ≤ φ`, `coordToFirstEquiv n φ` decrements the coordinate by `1`. -/
theorem coordToFirstEquiv_of_pos_le {n : ℕ} (φ r : Fin n) (hr0 : 0 < r.val)
    (hrφ : r.val ≤ φ.val) :
    (coordToFirstEquiv n φ r).val = r.val - 1 := by
  have hne : r.val ≠ 0 := by omega
  have hle : r ≤ φ := hrφ
  simp [coordToFirstEquiv, hne, hle]

/-- On indices strictly above `φ`, `coordToFirstEquiv n φ` acts as the identity. -/
theorem coordToFirstEquiv_of_gt {n : ℕ} (φ r : Fin n) (hr : φ.val < r.val) :
    coordToFirstEquiv n φ r = r := by
  have hne : r.val ≠ 0 := by omega
  have hnle : ¬ r ≤ φ := fun hle ↦ by have : r.val ≤ φ.val := hle; omega
  simp [coordToFirstEquiv, hne, hnle]

/-- Order-transformation permutation matrix `J_{[1], φ}` moving index `φ` to `0`, shifting
`0 .. φ - 1` down by `1`, and fixing indices strictly above `φ`. -/
def coordToFirstPerm (n : ℕ) (φ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if (if r.val = 0 then φ.val else if r.val ≤ φ.val then r.val - 1 else r.val) = c.val
    then 1 else 0

theorem coordToFirstPerm_def (n : ℕ) (φ : Fin n) :
    coordToFirstPerm n φ = Matrix.of (fun r c : Fin n ↦
      if (if r.val = 0 then φ.val else if r.val ≤ φ.val then r.val - 1 else r.val) = c.val
      then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem coordToFirstPerm_apply (n : ℕ) (φ r c : Fin n) :
    coordToFirstPerm n φ r c =
      if (if r.val = 0 then φ.val else if r.val ≤ φ.val then r.val - 1 else r.val) = c.val
      then 1 else 0 := by rfl

private lemma coordToFirstPerm_eq_permMatrix (n : ℕ) (φ : Fin n) :
    coordToFirstPerm n φ = (coordToFirstEquiv n φ).permMatrix ℝ := by
  ext r c
  rw [coordToFirstPerm_apply, permMatrix_apply_eq]
  simp only [coordToFirstEquiv, Equiv.coe_fn_mk, Fin.ext_iff]
  by_cases hr0 : r.val = 0
  · simp [hr0]
  · by_cases hrle : r.val ≤ φ.val
    · simp [hr0, hrle]
    · simp [hr0, hrle]

/-- Right-orthogonality `J_{[1], φ} J_{[1], φ}ᵀ = 1` of `coordToFirstPerm`. -/
theorem coordToFirstPerm_mul_transpose (n : ℕ) (φ : Fin n) :
    coordToFirstPerm n φ * (coordToFirstPerm n φ)ᵀ = 1 := by
  rw [coordToFirstPerm_eq_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Left-orthogonality `J_{[1], φ}ᵀ J_{[1], φ} = 1` of `coordToFirstPerm`. -/
theorem coordToFirstPerm_transpose_mul (n : ℕ) (φ : Fin n) :
    (coordToFirstPerm n φ)ᵀ * coordToFirstPerm n φ = 1 := by
  rw [coordToFirstPerm_eq_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Invertibility of `coordToFirstPerm n φ`. -/
theorem isUnit_coordToFirstPerm (n : ℕ) (φ : Fin n) : IsUnit (coordToFirstPerm n φ) :=
  ⟨⟨coordToFirstPerm n φ, (coordToFirstPerm n φ)ᵀ,
    coordToFirstPerm_mul_transpose n φ, coordToFirstPerm_transpose_mul n φ⟩, rfl⟩

/-- The inverse of `coordToFirstPerm n φ` equals its transpose. -/
theorem coordToFirstPerm_inv (n : ℕ) (φ : Fin n) :
    (coordToFirstPerm n φ)⁻¹ = (coordToFirstPerm n φ)ᵀ :=
  Matrix.inv_eq_right_inv (coordToFirstPerm_mul_transpose n φ)

/-- Applying `coordToFirstPerm n φ` to a vector places entry `φ` in coordinate `0`. -/
@[simp]
theorem coordToFirstPerm_mulVec_zero {n : ℕ} (φ : Fin n) (v : Fin n → ℝ)
    (h : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    (coordToFirstPerm n φ *ᵥ v) ⟨0, h⟩ = v φ := by
  rw [coordToFirstPerm_eq_permMatrix, Matrix.permMatrix_mulVec]; simp

/-- Entrywise formula for similarity conjugation by `coordToFirstPerm n φ`. -/
theorem coordToFirstPerm_conj_apply {n : ℕ} (φ : Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    (coordToFirstPerm n φ * A * (coordToFirstPerm n φ)⁻¹) r c =
      A (coordToFirstEquiv n φ r) (coordToFirstEquiv n φ c) := by
  rw [coordToFirstPerm_inv, coordToFirstPerm_eq_permMatrix, permMatrix_conj_apply]

/-- Congruence by `coordToFirstPerm n φ` sends `diagUnit n φ` to `diagUnit n 0`. -/
theorem coordToFirstPerm_conj_diagUnit {n : ℕ} (φ : Fin n)
    (h : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    coordToFirstPerm n φ * diagUnit n φ * (coordToFirstPerm n φ)ᵀ = diagUnit n ⟨0, h⟩ := by
  rw [← coordToFirstPerm_inv]
  ext r c
  rw [coordToFirstPerm_conj_apply, diagUnit_apply, diagUnit_apply]
  have hr : coordToFirstEquiv n φ r = φ ↔ r = ⟨0, h⟩ := by
    rw [← (coordToFirstEquiv n φ).apply_eq_iff_eq (x := r) (y := ⟨0, h⟩),
      coordToFirstEquiv_zero n φ h]
  have hc : coordToFirstEquiv n φ c = φ ↔ c = ⟨0, h⟩ := by
    rw [← (coordToFirstEquiv n φ).apply_eq_iff_eq (x := c) (y := ⟨0, h⟩),
      coordToFirstEquiv_zero n φ h]
  simp only [hr, hc]

/-! ### 2. Suffix Cyclic-Rotation Permutation (`P_{[1], i}` in Section 3.1) -/

/-- Rotation permutation `Equiv.Perm (Fin n)` underlying `P_{[1], i}` for `0`-based block size `k`:
fixes `0 .. k - 1`, and when `0 < k ∧ k ≤ ν.val`, cyclically rotates `k .. n - 1` so `ν` moves
to `k`. Defaults to `Equiv.refl` when `k = 0 ∨ ν.val < k`. -/
def pivotShiftEquiv (n k : ℕ) (ν : Fin n) : Equiv.Perm (Fin n) :=
  if h : k = 0 ∨ ν.val < k then Equiv.refl (Fin n)
  else
    { toFun := fun r ↦
        if r.val < k then r
        else if h1 : r.val < k + (n - ν.val) then ⟨r.val - k + ν.val, by have := r.isLt; omega⟩
        else ⟨r.val - (n - ν.val), by have := r.isLt; have := ν.isLt; omega⟩
      invFun := fun c ↦
        if c.val < k then c
        else if h1 : c.val < ν.val then ⟨c.val + (n - ν.val), by have := ν.isLt; omega⟩
        else ⟨c.val - ν.val + k, by have := c.isLt; omega⟩
      left_inv := fun r ↦ by
        have hk0 : 0 < k := by omega
        have hkν : k ≤ ν.val := by omega
        by_cases hrk : r.val < k
        · simp [hrk]
        · by_cases hr1 : r.val < k + (n - ν.val)
          · have hge : ¬ (r.val - k + ν.val < k) := by omega
            have hge2 : ¬ (r.val - k + ν.val < ν.val) := by omega
            simp only [hrk, ↓reduceIte, hr1, dite_true, Fin.ext_iff]
            simp only [hge, ↓reduceIte, hge2, dite_false]
            omega
          · have hge : ¬ (r.val - (n - ν.val) < k) := by have := r.isLt; omega
            have hlt2 : r.val - (n - ν.val) < ν.val := by have := r.isLt; omega
            simp only [hrk, ↓reduceIte, hr1, dite_false, Fin.ext_iff]
            simp only [hge, ↓reduceIte, hlt2, dite_true]
            have := r.isLt; omega
      right_inv := fun c ↦ by
        have hk0 : 0 < k := by omega
        have hkν : k ≤ ν.val := by omega
        by_cases hck : c.val < k
        · simp [hck]
        · by_cases hc1 : c.val < ν.val
          · have hge : ¬ (c.val + (n - ν.val) < k) := by omega
            have hge2 : ¬ (c.val + (n - ν.val) < k + (n - ν.val)) := by omega
            simp only [hck, ↓reduceIte, hc1, dite_true, Fin.ext_iff]
            simp only [hge, ↓reduceIte, hge2, dite_false]
            omega
          · have hge : ¬ (c.val - ν.val + k < k) := by omega
            have hlt2 : c.val - ν.val + k < k + (n - ν.val) := by have := c.isLt; omega
            simp only [hck, ↓reduceIte, hc1, dite_false, Fin.ext_iff]
            simp only [hge, ↓reduceIte, hlt2, dite_true]
            omega }

/-- `pivotShiftEquiv n k ν` fixes every index strictly below the cutoff `k`. -/
theorem pivotShiftEquiv_of_lt {n k : ℕ} (ν : Fin n) {r : Fin n} (hr : r.val < k) :
    pivotShiftEquiv n k ν r = r := by
  unfold pivotShiftEquiv
  by_cases h : k = 0 ∨ ν.val < k
  · simp [h]
  · simp [h, hr]

/-- At the cutoff index `k` (for `0 < k ≤ ν`), `pivotShiftEquiv n k ν` evaluates to `ν`. -/
theorem pivotShiftEquiv_at_cutoff {n k : ℕ} (ν : Fin n) (hk0 : 0 < k) (hkν : k ≤ ν.val) :
    pivotShiftEquiv n k ν ⟨k, lt_of_le_of_lt hkν ν.isLt⟩ = ν := by
  have hnot : ¬ (k = 0 ∨ ν.val < k) := by omega
  have h1 : k < k + (n - ν.val) := by have := ν.isLt; omega
  unfold pivotShiftEquiv
  simp only [hnot, ↓reduceDIte, Equiv.coe_fn_mk, Nat.lt_irrefl, ↓reduceIte, h1, Fin.ext_iff]
  omega

/-- `pivotShiftEquiv n k ν` maps the suffix `{r | k ≤ r}` into itself. -/
theorem pivotShiftEquiv_ge_cutoff {n k : ℕ} (ν : Fin n) (hk0 : 0 < k) (hkν : k ≤ ν.val)
    {r : Fin n} (hr : k ≤ r.val) :
    k ≤ (pivotShiftEquiv n k ν r).val := by
  have hnot : ¬ (k = 0 ∨ ν.val < k) := by omega
  unfold pivotShiftEquiv
  simp only [hnot, ↓reduceDIte, Equiv.coe_fn_mk, Nat.not_lt.mpr hr, ↓reduceIte]
  split_ifs <;> dsimp only <;> [omega; (have := r.isLt; omega)]

/-- Rotation transformation matrix `P_{[1], i}` for `0`-based block size `k`: fixes `0 .. k - 1`,
and when `0 < k ∧ k ≤ ν.val`, cyclically rotates `k .. n - 1` so row `ν` moves to row `k`.
Defaults to `1` when `k = 0 ∨ ν.val < k`. -/
def pivotShiftPerm (n k : ℕ) (ν : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if (if k = 0 ∨ ν.val < k then r.val
        else if r.val < k then r.val
        else if r.val < k + (n - ν.val) then r.val - k + ν.val
        else r.val - (n - ν.val)) = c.val
    then 1 else 0

theorem pivotShiftPerm_def (n k : ℕ) (ν : Fin n) :
    pivotShiftPerm n k ν = Matrix.of (fun r c : Fin n ↦
      if (if k = 0 ∨ ν.val < k then r.val
          else if r.val < k then r.val
          else if r.val < k + (n - ν.val) then r.val - k + ν.val
          else r.val - (n - ν.val)) = c.val
      then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem pivotShiftPerm_apply (n k : ℕ) (ν r c : Fin n) :
    pivotShiftPerm n k ν r c =
      if (if k = 0 ∨ ν.val < k then r.val
          else if r.val < k then r.val
          else if r.val < k + (n - ν.val) then r.val - k + ν.val
          else r.val - (n - ν.val)) = c.val
      then 1 else 0 := by rfl

private lemma pivotShiftPerm_eq_permMatrix (n k : ℕ) (ν : Fin n) :
    pivotShiftPerm n k ν = (pivotShiftEquiv n k ν).permMatrix ℝ := by
  ext r c
  rw [pivotShiftPerm_apply, permMatrix_apply_eq]
  unfold pivotShiftEquiv
  by_cases h : k = 0 ∨ ν.val < k
  · simp [h, Fin.ext_iff]
  · simp only [h, ↓reduceIte, ↓reduceDIte, Equiv.coe_fn_mk, Fin.ext_iff]
    split_ifs <;> simp_all

/-- At cutoff `k = 0`, `pivotShiftPerm` equals the identity matrix. -/
theorem pivotShiftPerm_zero (n : ℕ) (ν : Fin n) : pivotShiftPerm n 0 ν = 1 := by
  ext r c; simp [pivotShiftPerm_apply, Matrix.one_apply, Fin.ext_iff]

/-- When `ν.val < k`, `pivotShiftPerm n k ν` defaults to the identity matrix. -/
theorem pivotShiftPerm_of_lt {n k : ℕ} {ν : Fin n} (h : ν.val < k) :
    pivotShiftPerm n k ν = 1 := by
  ext r c; simp [pivotShiftPerm_apply, h, Matrix.one_apply, Fin.ext_iff]

/-- When the pivot index already sits at `k`, `pivotShiftPerm n k ν` is the identity matrix. -/
theorem pivotShiftPerm_self {n k : ℕ} {ν : Fin n} (h : ν.val = k) :
    pivotShiftPerm n k ν = 1 := by
  rw [pivotShiftPerm_eq_permMatrix]
  have heq : pivotShiftEquiv n k ν = Equiv.refl (Fin n) := by
    ext r
    unfold pivotShiftEquiv
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hnot : ¬ (k = 0 ∨ ν.val < k) := by omega
      have h1 : ∀ x : Fin n, ¬ x.val < k → x.val < k + (n - ν.val) := fun x _ ↦ by
        have := x.isLt; omega
      simp only [hnot, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.refl_apply]
      split_ifs with hrk hr1
      · rfl
      · dsimp only; omega
      · exact absurd (h1 r hrk) hr1
  rw [heq]
  exact Matrix.permMatrix_one

/-- Right-orthogonality `P_{[1], k} P_{[1], k}ᵀ = 1` of `pivotShiftPerm`. -/
theorem pivotShiftPerm_mul_transpose (n k : ℕ) (ν : Fin n) :
    pivotShiftPerm n k ν * (pivotShiftPerm n k ν)ᵀ = 1 := by
  rw [pivotShiftPerm_eq_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Left-orthogonality `P_{[1], k}ᵀ P_{[1], k} = 1` of `pivotShiftPerm`. -/
theorem pivotShiftPerm_transpose_mul (n k : ℕ) (ν : Fin n) :
    (pivotShiftPerm n k ν)ᵀ * pivotShiftPerm n k ν = 1 := by
  rw [pivotShiftPerm_eq_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Invertibility of `pivotShiftPerm n k ν`. -/
theorem isUnit_pivotShiftPerm (n k : ℕ) (ν : Fin n) : IsUnit (pivotShiftPerm n k ν) :=
  ⟨⟨pivotShiftPerm n k ν, (pivotShiftPerm n k ν)ᵀ,
    pivotShiftPerm_mul_transpose n k ν, pivotShiftPerm_transpose_mul n k ν⟩, rfl⟩

/-- The inverse of `pivotShiftPerm n k ν` equals its transpose. -/
theorem pivotShiftPerm_inv (n k : ℕ) (ν : Fin n) :
    (pivotShiftPerm n k ν)⁻¹ = (pivotShiftPerm n k ν)ᵀ :=
  Matrix.inv_eq_right_inv (pivotShiftPerm_mul_transpose n k ν)

/-- `pivotShiftPerm n k ν` preserves vector entries in coordinates strictly below `k`. -/
theorem pivotShiftPerm_mulVec_of_lt {n k : ℕ} (ν : Fin n) (v : Fin n → ℝ)
    {r : Fin n} (hr : r.val < k) :
    (pivotShiftPerm n k ν *ᵥ v) r = v r := by
  rw [pivotShiftPerm_eq_permMatrix, Matrix.permMatrix_mulVec]
  simp [pivotShiftEquiv_of_lt ν hr]

/-- The inverse-transpose of `pivotShiftPerm n k ν` preserves vector entries below `k`. -/
theorem pivotShiftPerm_inv_transpose_mulVec_of_lt {n k : ℕ} (ν : Fin n) (v : Fin n → ℝ)
    {r : Fin n} (hr : r.val < k) :
    (((pivotShiftPerm n k ν)⁻¹)ᵀ *ᵥ v) r = v r := by
  rw [pivotShiftPerm_inv, Matrix.transpose_transpose]
  exact pivotShiftPerm_mulVec_of_lt ν v hr

/-- Entrywise formula for similarity conjugation by `pivotShiftPerm n k ν`. -/
theorem pivotShiftPerm_conj_apply {n k : ℕ} (ν : Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    (pivotShiftPerm n k ν * A * (pivotShiftPerm n k ν)⁻¹) r c =
      A (pivotShiftEquiv n k ν r) (pivotShiftEquiv n k ν c) := by
  rw [pivotShiftPerm_inv, pivotShiftPerm_eq_permMatrix, permMatrix_conj_apply]

/-- For `1 ≤ k`, congruence by `pivotShiftPerm n k ν` fixes `diagUnit n 0`. -/
theorem pivotShiftPerm_conj_diagUnit {n k : ℕ} (ν : Fin n) (hk : 1 ≤ k)
    (h : 0 < n := Nat.zero_lt_of_lt ν.isLt) :
    pivotShiftPerm n k ν * diagUnit n ⟨0, h⟩ * (pivotShiftPerm n k ν)ᵀ = diagUnit n ⟨0, h⟩ := by
  rw [← pivotShiftPerm_inv]
  ext r c
  rw [pivotShiftPerm_conj_apply, diagUnit_apply, diagUnit_apply]
  have h0 : pivotShiftEquiv n k ν ⟨0, h⟩ = ⟨0, h⟩ :=
    pivotShiftEquiv_of_lt ν (by dsimp only; omega)
  have hr : pivotShiftEquiv n k ν r = ⟨0, h⟩ ↔ r = ⟨0, h⟩ := by
    rw [← (pivotShiftEquiv n k ν).apply_eq_iff_eq (x := r) (y := ⟨0, h⟩), h0]
  have hc : pivotShiftEquiv n k ν c = ⟨0, h⟩ ↔ c = ⟨0, h⟩ := by
    rw [← (pivotShiftEquiv n k ν).apply_eq_iff_eq (x := c) (y := ⟨0, h⟩), h0]
  simp only [hr, hc]

/-- Conjugation by `pivotShiftPerm n k ν` places entry `(ν, k - 1)` of `A` into `(k, k - 1)`. -/
theorem pivotShiftPerm_conj_pivot {n k : ℕ} {ν : Fin n} (hk : 1 ≤ k) (hkν : k ≤ ν.val)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (pivotShiftPerm n k ν * A * (pivotShiftPerm n k ν)⁻¹)
        ⟨k, lt_of_le_of_lt hkν ν.isLt⟩ ⟨k - 1, by have := ν.isLt; omega⟩ =
      A ν ⟨k - 1, by have := ν.isLt; omega⟩ := by
  rw [pivotShiftPerm_conj_apply, pivotShiftEquiv_at_cutoff ν hk hkν,
    pivotShiftEquiv_of_lt ν (by dsimp only; omega)]

/-! ### 3. Unit Lower-Triangular Elimination Matrix (`Q_{[1], i}` in Section 3.1) -/

/-- Unit lower-triangular elimination matrix `Q_{[1], i}` for `0`-based column cutoff `k` and
multiplier vector `ℓ : Fin n → ℝ`, equal to `1 + ∑_{r > k} ℓ r • E_{r, k}`. -/
def gaussElimMatrix (n k : ℕ) (ℓ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ (if r = c then 1 else 0) + if k < r.val ∧ c.val = k then ℓ r else 0

theorem gaussElimMatrix_def (n k : ℕ) (ℓ : Fin n → ℝ) :
    gaussElimMatrix n k ℓ = Matrix.of (fun r c : Fin n ↦
      (if r = c then (1 : ℝ) else 0) + if k < r.val ∧ c.val = k then ℓ r else 0) := by rfl

@[simp, grind =]
theorem gaussElimMatrix_apply (n k : ℕ) (ℓ : Fin n → ℝ) (r c : Fin n) :
    gaussElimMatrix n k ℓ r c =
      (if r = c then 1 else 0) + if k < r.val ∧ c.val = k then ℓ r else 0 := by rfl

/-- With zero multipliers, `gaussElimMatrix n k 0` equals the identity matrix. -/
theorem gaussElimMatrix_zero (n k : ℕ) : gaussElimMatrix n k 0 = 1 := by
  ext r c; simp [gaussElimMatrix_apply, Matrix.one_apply]

/-- When `n - 1 ≤ k`, no row satisfies `k < r`, so `gaussElimMatrix n k ℓ = 1`. -/
theorem gaussElimMatrix_of_ge (n : ℕ) {k : ℕ} (hk : n - 1 ≤ k) (ℓ : Fin n → ℝ) :
    gaussElimMatrix n k ℓ = 1 := by
  ext r c
  rw [gaussElimMatrix_apply, Matrix.one_apply]
  have hno : ¬ (k < r.val ∧ c.val = k) := by have := r.isLt; omega
  simp [hno]

/-- `gaussElimMatrix n k ℓ` is lower triangular. -/
theorem gaussElimMatrix_isLowerTriangular (n k : ℕ) (ℓ : Fin n → ℝ) :
    (gaussElimMatrix n k ℓ).IsLowerTriangular := by
  intro r c hrc
  have hrc_nat : r.val < c.val := hrc
  have hne : r ≠ c := fun h ↦ by subst h; exact Nat.lt_irrefl _ hrc_nat
  have hnot : ¬ (k < r.val ∧ c.val = k) := fun ⟨h1, h2⟩ ↦ by omega
  simp [gaussElimMatrix_apply, hne, hnot]

/-- `gaussElimMatrix n k ℓ` has unit determinant. -/
theorem det_gaussElimMatrix (n k : ℕ) (ℓ : Fin n → ℝ) :
    (gaussElimMatrix n k ℓ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (gaussElimMatrix_isLowerTriangular n k ℓ)]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  have hnot : ¬ (k < r.val ∧ r.val = k) := fun ⟨h1, h2⟩ ↦ by omega
  simp [gaussElimMatrix_apply, hnot]

/-- Invertibility of `gaussElimMatrix n k ℓ`. -/
theorem isUnit_gaussElimMatrix (n k : ℕ) (ℓ : Fin n → ℝ) : IsUnit (gaussElimMatrix n k ℓ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_gaussElimMatrix]; exact isUnit_one)

/-- Additive group homomorphism law `Q(ℓ₁) * Q(ℓ₂) = Q(ℓ₁ + ℓ₂)` at fixed cutoff `k`. -/
theorem gaussElimMatrix_mul (n k : ℕ) (ℓ₁ ℓ₂ : Fin n → ℝ) :
    gaussElimMatrix n k ℓ₁ * gaussElimMatrix n k ℓ₂ = gaussElimMatrix n k (ℓ₁ + ℓ₂) := by
  ext r c
  rw [Matrix.mul_apply, gaussElimMatrix_apply]
  let d : Fin n → Fin n → ℝ := fun a b ↦ if a = b then 1 else 0
  let e : (Fin n → ℝ) → Fin n → Fin n → ℝ := fun ℓ a b ↦ if k < a.val ∧ b.val = k then ℓ a else 0
  have hterm : ∀ m : Fin n, gaussElimMatrix n k ℓ₁ r m * gaussElimMatrix n k ℓ₂ m c =
      d r m * d m c + d r m * e ℓ₂ m c + e ℓ₁ r m * d m c := fun m ↦ by
    have h4 : e ℓ₁ r m * e ℓ₂ m c = 0 := by
      dsimp only [e]
      split_ifs with h1 h2
      · exfalso; omega
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    change (d r m + e ℓ₁ r m) * (d m c + e ℓ₂ m c) = _
    linarith [h4]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ m : Fin n, d r m * d m c) = d r c := by
    rw [Finset.sum_eq_single r]
    · by_cases hrc : r = c <;> simp [d, hrc]
    · intro m _ hm; simp [d, hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hs2 : (∑ m : Fin n, d r m * e ℓ₂ m c) = e ℓ₂ r c := by
    rw [Finset.sum_eq_single r]
    · simp [d]
    · intro m _ hm; simp [d, hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hs3 : (∑ m : Fin n, e ℓ₁ r m * d m c) = e ℓ₁ r c := by
    rw [Finset.sum_eq_single c]
    · simp [d]
    · intro m _ hm; simp [d, hm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hs1, hs2, hs3]
  dsimp only [d, e]
  simp only [Pi.add_apply]
  split_ifs <;> ring

/-- Explicit inverse `(gaussElimMatrix n k ℓ)⁻¹ = gaussElimMatrix n k (-ℓ)`. -/
theorem gaussElimMatrix_inv (n k : ℕ) (ℓ : Fin n → ℝ) :
    (gaussElimMatrix n k ℓ)⁻¹ = gaussElimMatrix n k (-ℓ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gaussElimMatrix_mul, add_neg_cancel, gaussElimMatrix_zero]

/-- For `1 ≤ k`, congruence by `gaussElimMatrix n k ℓ` fixes `diagUnit n 0`. -/
theorem gaussElimMatrix_conj_diagUnit {n k : ℕ} (ℓ : Fin n → ℝ) (hk : 1 ≤ k)
    (h : 0 < n) :
    gaussElimMatrix n k ℓ * diagUnit n ⟨0, h⟩ * (gaussElimMatrix n k ℓ)ᵀ = diagUnit n ⟨0, h⟩ := by
  ext r c
  rw [Matrix.mul_apply, diagUnit_apply]
  have hcol0 : ∀ x : Fin n, gaussElimMatrix n k ℓ x ⟨0, h⟩ =
      if x = ⟨0, h⟩ then 1 else 0 := fun x ↦ by
    have hne : (⟨0, h⟩ : Fin n).val ≠ k := by dsimp only; omega
    simp [gaussElimMatrix_apply, hne]
  rw [Finset.sum_eq_single ⟨0, h⟩]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, h⟩]
    · simp only [Matrix.transpose_apply, diagUnit_apply, and_self, ↓reduceIte, mul_one, hcol0]
      split_ifs <;> simp_all
    · intro y _ hy; simp [diagUnit_apply, hy]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro y _ hy
    have h0 : (gaussElimMatrix n k ℓ * diagUnit n ⟨0, h⟩) r y = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun z _ ↦ by simp [diagUnit_apply, hy]
    rw [h0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The inverse-transpose of `gaussElimMatrix n k ℓ` preserves vector entries below `k`. -/
theorem gaussElimMatrix_inv_transpose_mulVec_of_lt {n k : ℕ} (ℓ : Fin n → ℝ) (v : Fin n → ℝ)
    {r : Fin n} (hr : r.val < k) :
    (((gaussElimMatrix n k ℓ)⁻¹)ᵀ *ᵥ v) r = v r := by
  rw [gaussElimMatrix_inv, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
  · have hne : r.val ≠ k := by omega
    simp [Matrix.transpose_apply, gaussElimMatrix_apply, hne]
  · intro c _ hcr
    have hne : r.val ≠ k := by omega
    simp [Matrix.transpose_apply, gaussElimMatrix_apply, hne, hcr]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Left multiplication by `gaussElimMatrix n k ℓ` adds `ℓ r` times row `k` to each row `r > k`. -/
theorem gaussElimMatrix_mul_apply {n k : ℕ} (hk : k < n) (ℓ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    (gaussElimMatrix n k ℓ * A) r c =
      A r c + if k < r.val then ℓ r * A ⟨k, hk⟩ c else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [gaussElimMatrix_apply, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · by_cases hkr : k < r.val
    · simp only [hkr, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro m _ hm
        have hm' : m.val ≠ k := fun h ↦ hm (Fin.ext h)
        simp [hm']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hkr, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ zero_mul _

/-- Right multiplication by `(gaussElimMatrix n k ℓ)⁻¹` modifies only column `k`. -/
theorem mul_gaussElimMatrix_inv_apply {n k : ℕ} (ℓ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    (A * (gaussElimMatrix n k ℓ)⁻¹) r c =
      A r c - if c.val = k then ∑ m : Fin n, (if k < m.val then A r m * ℓ m else 0) else 0 := by
  rw [gaussElimMatrix_inv, Matrix.mul_apply]
  simp_rw [gaussElimMatrix_apply, Pi.neg_apply, mul_add]
  rw [Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_eq_single c]
    · simp
    · intro m _ hm; simp [hm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · by_cases hck : c.val = k
    · simp only [hck, and_true, ↓reduceIte, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    · simp only [hck, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, neg_zero]

/-! ### 4. Block-Diagonal Padding and Principal Block Decomposition (`M_{[1], \eta}`, `\Delta`) -/

/-- Block-diagonal padding with identity `diag(X, I_{n - η})`. -/
def blockDiagPadId (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else if r = c then 1 else 0

theorem blockDiagPadId_def (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadId n η X = Matrix.of (fun r c : Fin n ↦
      if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else if r = c then 1 else 0) := by rfl

@[simp, grind =]
theorem blockDiagPadId_apply (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) (r c : Fin n) :
    blockDiagPadId n η X r c =
      if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else if r = c then 1 else 0 := by rfl

/-- Block-diagonal padding with zero `diag(X, 0_{n - η})`. -/
def blockDiagPadZero (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0

theorem blockDiagPadZero_def (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadZero n η X = Matrix.of (fun r c : Fin n ↦
      if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else 0) := by rfl

@[simp, grind =]
theorem blockDiagPadZero_apply (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) (r c : Fin n) :
    blockDiagPadZero n η X r c =
      if hr : r.val < η then if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else 0 := by rfl

/-- Upper-left `η × η` principal submatrix `A^{(η)}` for `η ≤ n`. -/
def upperLeftBlock (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin η) (Fin η) ℝ :=
  A.submatrix (Fin.castLE hη) (Fin.castLE hη)

theorem upperLeftBlock_def (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    upperLeftBlock n η hη A = A.submatrix (Fin.castLE hη) (Fin.castLE hη) := by rfl

@[simp, grind =]
theorem upperLeftBlock_apply (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin η) :
    upperLeftBlock n η hη A r c = A (Fin.castLE hη r) (Fin.castLE hη c) := by rfl

private lemma sum_fin_lt_eq {n η : ℕ} (hη : η ≤ n) (f : Fin η → ℝ) :
    (∑ m : Fin n, if hm : m.val < η then f ⟨m.val, hm⟩ else 0) = ∑ k : Fin η, f k := by
  classical
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hη)
  rw [← Finset.sum_sdiff (Finset.subset_univ s)]
  have hzero : (∑ m ∈ Finset.univ \ s, if hm : m.val < η then f ⟨m.val, hm⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hge : ¬ m.val < η := fun hlt ↦ (Finset.mem_sdiff.mp hm).2
      (Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]
  rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ hxy ↦ Fin.ext (by
    simpa using congrArg Fin.val hxy))]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]

/-- Identity-padded `1` equals the `n × n` identity matrix. -/
theorem blockDiagPadId_one (n η : ℕ) : blockDiagPadId n η 1 = 1 := by
  ext r c
  rw [blockDiagPadId_apply, Matrix.one_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp [hr, hc, Matrix.one_apply, Fin.ext_iff]
  · have hne : r ≠ c := fun h ↦ hc (h ▸ hr)
    simp [hr, hc, hne]
  · have hne : r ≠ c := fun h ↦ hr (h.symm ▸ hc)
    simp [hr, hne]
  · simp [hr]

/-- Transpose commutes with `blockDiagPadId`. -/
theorem blockDiagPadId_transpose (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) :
    (blockDiagPadId n η X)ᵀ = blockDiagPadId n η Xᵀ := by
  ext r c
  rw [Matrix.transpose_apply, blockDiagPadId_apply, blockDiagPadId_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp [hr, hc, Matrix.transpose_apply]
  · have hne : c ≠ r := fun h ↦ hc (h.symm ▸ hr)
    simp [hr, hne]
  · have hne : r ≠ c := fun h ↦ hr (h.symm ▸ hc)
    simp [hr, hc, hne]
  · by_cases hrc : r = c
    · subst hrc; simp [hr]
    · have hcr : c ≠ r := fun h ↦ hrc h.symm
      simp [hr, hrc, hcr]

/-- Transpose commutes with `blockDiagPadZero`. -/
theorem blockDiagPadZero_transpose (n η : ℕ) (X : Matrix (Fin η) (Fin η) ℝ) :
    (blockDiagPadZero n η X)ᵀ = blockDiagPadZero n η Xᵀ := by
  ext r c
  rw [Matrix.transpose_apply, blockDiagPadZero_apply, blockDiagPadZero_apply]
  split_ifs <;> simp [Matrix.transpose_apply]

/-- Scalar multiplication commutes with `blockDiagPadZero`. -/
theorem blockDiagPadZero_smul (n η : ℕ) (a : ℝ) (X : Matrix (Fin η) (Fin η) ℝ) :
    a • blockDiagPadZero n η X = blockDiagPadZero n η (a • X) := by
  ext r c
  simp only [Matrix.smul_apply, blockDiagPadZero_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Multiplicativity of `blockDiagPadId` for `η ≤ n`. -/
theorem blockDiagPadId_mul {n η : ℕ} (hη : η ≤ n) (X Y : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadId n η X * blockDiagPadId n η Y = blockDiagPadId n η (X * Y) := by
  ext r c
  rw [Matrix.mul_apply, blockDiagPadId_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp only [hr, hc, ↓reduceDIte, Matrix.mul_apply]
    have hrew : ∀ m : Fin n, blockDiagPadId n η X r m * blockDiagPadId n η Y m c =
        if hm : m.val < η then X ⟨r.val, hr⟩ ⟨m.val, hm⟩ * Y ⟨m.val, hm⟩ ⟨c.val, hc⟩ else 0 :=
      fun m ↦ by by_cases hm : m.val < η <;> simp [blockDiagPadId_apply, hr, hc, hm]
    simp_rw [hrew]
    exact sum_fin_lt_eq hη (fun k ↦ X ⟨r.val, hr⟩ k * Y k ⟨c.val, hc⟩)
  · simp only [hr, hc, ↓reduceDIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m.val < η
    · simp [blockDiagPadId_apply, hr, hc, hm]
    · simp [blockDiagPadId_apply, hr, hm]
  · have hrc : r ≠ c := fun h ↦ hr (h ▸ hc)
    simp only [hr, ↓reduceDIte, hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m.val < η
    · have hne : r ≠ m := fun h ↦ hr (h.symm ▸ hm)
      simp [blockDiagPadId_apply, hr, hc, hm, hne]
    · have hmc : m ≠ c := fun h ↦ hm (h ▸ hc)
      simp [blockDiagPadId_apply, hm, hmc]
  · simp only [hr, ↓reduceDIte]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [blockDiagPadId_apply, hr]
      · intro m _ hm; simp [blockDiagPadId_apply, hr, hm, hm.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m.val < η
      · have hne : r ≠ m := fun h ↦ hr (h.symm ▸ hm)
        simp [blockDiagPadId_apply, hr, hm, hne]
      · by_cases hrm : r = m
        · subst hrm; simp [blockDiagPadId_apply, hr, hrc]
        · simp [blockDiagPadId_apply, hr, hm, hrm]

/-- Multiplicativity of `blockDiagPadZero` for `η ≤ n`. -/
theorem blockDiagPadZero_mul {n η : ℕ} (hη : η ≤ n) (X Y : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadZero n η X * blockDiagPadZero n η Y = blockDiagPadZero n η (X * Y) := by
  ext r c
  rw [Matrix.mul_apply, blockDiagPadZero_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp only [hr, hc, ↓reduceDIte, Matrix.mul_apply]
    have hrew : ∀ m : Fin n, blockDiagPadZero n η X r m * blockDiagPadZero n η Y m c =
        if hm : m.val < η then X ⟨r.val, hr⟩ ⟨m.val, hm⟩ * Y ⟨m.val, hm⟩ ⟨c.val, hc⟩ else 0 :=
      fun m ↦ by by_cases hm : m.val < η <;> simp [blockDiagPadZero_apply, hr, hc, hm]
    simp_rw [hrew]
    exact sum_fin_lt_eq hη (fun k ↦ X ⟨r.val, hr⟩ k * Y k ⟨c.val, hc⟩)
  · simp only [hr, hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : m.val < η <;> simp [blockDiagPadZero_apply, hr, hc, hm]
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : m.val < η <;> simp [blockDiagPadZero_apply, hr, hc, hm]
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [blockDiagPadZero_apply, hr]

/-- Mixed product `blockDiagPadId n η X * blockDiagPadZero n η Y = blockDiagPadZero n η (X * Y)`. -/
theorem blockDiagPadId_mul_blockDiagPadZero {n η : ℕ} (hη : η ≤ n)
    (X Y : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadId n η X * blockDiagPadZero n η Y = blockDiagPadZero n η (X * Y) := by
  ext r c
  rw [Matrix.mul_apply, blockDiagPadZero_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp only [hr, hc, ↓reduceDIte, Matrix.mul_apply]
    have hrew : ∀ m : Fin n, blockDiagPadId n η X r m * blockDiagPadZero n η Y m c =
        if hm : m.val < η then X ⟨r.val, hr⟩ ⟨m.val, hm⟩ * Y ⟨m.val, hm⟩ ⟨c.val, hc⟩ else 0 :=
      fun m ↦ by by_cases hm : m.val < η <;> simp [blockDiagPadId_apply, blockDiagPadZero_apply,
        hr, hc, hm]
    simp_rw [hrew]
    exact sum_fin_lt_eq hη (fun k ↦ X ⟨r.val, hr⟩ k * Y k ⟨c.val, hc⟩)
  · simp only [hr, hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : m.val < η <;> simp [blockDiagPadId_apply, blockDiagPadZero_apply, hr, hc, hm]
  · simp only [hr, ↓reduceDIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m.val < η
    · have hne : r ≠ m := fun h ↦ hr (h.symm ▸ hm)
      simp [blockDiagPadId_apply, blockDiagPadZero_apply, hr, hm, hne]
    · simp [blockDiagPadId_apply, blockDiagPadZero_apply, hm]
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [blockDiagPadZero_apply, hc]

/-- Mixed product `blockDiagPadZero n η X * blockDiagPadId n η Y = blockDiagPadZero n η (X * Y)`. -/
theorem blockDiagPadZero_mul_blockDiagPadId {n η : ℕ} (hη : η ≤ n)
    (X Y : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadZero n η X * blockDiagPadId n η Y = blockDiagPadZero n η (X * Y) := by
  have h := congrArg Matrix.transpose (blockDiagPadId_mul_blockDiagPadZero hη Yᵀ Xᵀ)
  simpa only [Matrix.transpose_mul, blockDiagPadId_transpose, blockDiagPadZero_transpose,
    Matrix.transpose_transpose] using h

/-- Invertibility of `blockDiagPadId n η X` when `X` is invertible and `η ≤ n`. -/
theorem isUnit_blockDiagPadId {n η : ℕ} (hη : η ≤ n) {X : Matrix (Fin η) (Fin η) ℝ}
    (hX : IsUnit X) : IsUnit (blockDiagPadId n η X) := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  refine ⟨⟨blockDiagPadId n η X, blockDiagPadId n η X⁻¹, ?_, ?_⟩, rfl⟩
  · rw [blockDiagPadId_mul hη, Matrix.mul_nonsing_inv X hXdet, blockDiagPadId_one]
  · rw [blockDiagPadId_mul hη, Matrix.nonsing_inv_mul X hXdet, blockDiagPadId_one]

/-- Inverse of `blockDiagPadId n η X` equals `blockDiagPadId n η X⁻¹` when `IsUnit X`. -/
theorem blockDiagPadId_inv {n η : ℕ} (hη : η ≤ n) {X : Matrix (Fin η) (Fin η) ℝ} (hX : IsUnit X) :
    (blockDiagPadId n η X)⁻¹ = blockDiagPadId n η X⁻¹ := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  refine Matrix.inv_eq_right_inv ?_
  rw [blockDiagPadId_mul hη, Matrix.mul_nonsing_inv X hXdet, blockDiagPadId_one]

/-- For `0 < η ≤ n`, `diagUnit n 0` equals `blockDiagPadZero n η (diagUnit η 0)`. -/
theorem diagUnit_zero_eq_blockDiagPadZero {n η : ℕ} (hη₀ : 0 < η) (hη : η ≤ n)
    (h0 : 0 < n := lt_of_lt_of_le hη₀ hη) :
    diagUnit n ⟨0, h0⟩ = blockDiagPadZero n η (diagUnit η ⟨0, hη₀⟩) := by
  ext r c
  rw [diagUnit_apply, blockDiagPadZero_apply]
  by_cases hr : r.val < η <;> by_cases hc : c.val < η
  · simp [hr, hc, diagUnit_apply, Fin.ext_iff]
  · simp only [hr, hc, ↓reduceDIte]
    split_ifs with hrc
    · exfalso; rw [hrc.2] at hc; exact hc hη₀
    · rfl
  · simp only [hr, ↓reduceDIte]
    split_ifs with hrc
    · exfalso; rw [hrc.1] at hr; exact hr hη₀
    · rfl
  · simp only [hr, ↓reduceDIte]
    split_ifs with hrc
    · exfalso; rw [hrc.1] at hr; exact hr hη₀
    · rfl

/-- Congruence of `diagUnit n 0` under `blockDiagPadId n η X`. -/
theorem blockDiagPadId_conj_diagUnit {n η : ℕ} (hη₀ : 0 < η) (hη : η ≤ n)
    (X : Matrix (Fin η) (Fin η) ℝ) :
    blockDiagPadId n η X * diagUnit n ⟨0, lt_of_lt_of_le hη₀ hη⟩ * (blockDiagPadId n η X)ᵀ =
      blockDiagPadZero n η (X * diagUnit η ⟨0, hη₀⟩ * Xᵀ) := by
  rw [diagUnit_zero_eq_blockDiagPadZero hη₀ hη, blockDiagPadId_mul_blockDiagPadZero hη,
    blockDiagPadId_transpose, blockDiagPadZero_mul_blockDiagPadId hη]

/-- Extracting `upperLeftBlock` from `blockDiagPadId` recovers `X`. -/
theorem upperLeftBlock_blockDiagPadId {n η : ℕ} (hη : η ≤ n) (X : Matrix (Fin η) (Fin η) ℝ) :
    upperLeftBlock n η hη (blockDiagPadId n η X) = X := by
  ext r c; simp [upperLeftBlock_apply, blockDiagPadId_apply, r.isLt, c.isLt]

/-- Extracting `upperLeftBlock` from `blockDiagPadZero` recovers `X`. -/
theorem upperLeftBlock_blockDiagPadZero {n η : ℕ} (hη : η ≤ n) (X : Matrix (Fin η) (Fin η) ℝ) :
    upperLeftBlock n η hη (blockDiagPadZero n η X) = X := by
  ext r c; simp [upperLeftBlock_apply, blockDiagPadZero_apply, r.isLt, c.isLt]

/-- Quadratic form of `blockDiagPadZero n η X` reduces to `X` on the first `η` coordinates. -/
theorem dotProduct_blockDiagPadZero_mulVec {n η : ℕ} (hη : η ≤ n)
    (X : Matrix (Fin η) (Fin η) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (blockDiagPadZero n η X *ᵥ v) =
      (fun r ↦ v (Fin.castLE hη r)) ⬝ᵥ (X *ᵥ fun r ↦ v (Fin.castLE hη r)) := by
  let v_top : Fin η → ℝ := fun r ↦ v (Fin.castLE hη r)
  simp only [dotProduct, Matrix.mulVec]
  have hrow : ∀ r : Fin n, v r * ∑ c : Fin n, blockDiagPadZero n η X r c * v c =
      if hr : r.val < η then
        v_top ⟨r.val, hr⟩ * ∑ c : Fin η, X ⟨r.val, hr⟩ c * v_top c
      else 0 := by
    intro r
    by_cases hr : r.val < η
    · simp only [hr, ↓reduceDIte]
      congr 1
      have hcol : ∀ c : Fin n, blockDiagPadZero n η X r c * v c =
          if hc : c.val < η then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ * v_top ⟨c.val, hc⟩ else 0 := by
        intro c
        rw [blockDiagPadZero_apply]
        by_cases hc : c.val < η
        · simp [hr, hc, v_top]
        · simp [hr, hc]
      simp_rw [hcol]
      exact sum_fin_lt_eq hη (fun k ↦ X ⟨r.val, hr⟩ k * v_top k)
    · simp only [hr, ↓reduceDIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
      simp [blockDiagPadZero_apply, hr]
  simp_rw [hrow]
  exact sum_fin_lt_eq hη (fun k ↦ v_top k * ∑ c : Fin η, X k c * v_top c)

/-- `blockDiagPadZero n η X` preserves positive semidefiniteness when `η ≤ n`. -/
theorem posSemidef_blockDiagPadZero {n η : ℕ} (hη : η ≤ n) {X : Matrix (Fin η) (Fin η) ℝ}
    (hX : X.PosSemidef) : (blockDiagPadZero n η X).PosSemidef := by
  have hsymm : (blockDiagPadZero n η X).IsSymm := by
    rw [Matrix.IsSymm, blockDiagPadZero_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hsymm) ?_
  intro v
  rw [star_trivial, dotProduct_blockDiagPadZero_mulVec hη]
  simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (fun r ↦ v (Fin.castLE hη r))

end ElementaryMatrices

end Papers.arxiv_2407_09901
