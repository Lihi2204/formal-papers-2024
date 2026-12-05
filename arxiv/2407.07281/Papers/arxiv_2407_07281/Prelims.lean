module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Star.Real

/-!
# Decentralized Droop-based FCS-MPC: Section 2 Preliminaries

This module formalizes the linear-algebraic and quantization preliminaries from Section 2 of
`arXiv:2407.07281`: the `2 × 2` skew-symmetric matrix `J`, the Kronecker `2 × 2` block operators
`I_2 ⊗ M` and `J ⊗ M` with their transpose, multiplication, orthogonality, and positive-definiteness
identities, an isometric reindexing between `Fin 2 × Fin m` and `Fin (2 * m)` Euclidean spaces, and
the finite-set nearest-neighbor quantization formulation.

## Main declarations

* `skewJ`, `skewJ_def`, `skewJ_apply`, `skewJ_transpose`, `skewJ_sq`,
  `dotProduct_skewJ_mulVec_self`, `dotProduct_skewJ_mulVec_skewJ_mulVec`: the `2 × 2` skew-symmetric
  matrix `J` and its quadratic and orthogonal properties.
* `blk2`, `jKron`, `blk2_def`, `jKron_def`, `blk2_apply`, `jKron_apply`, `blk2_transpose`,
  `jKron_transpose`, `blk2_mul_blk2`, `jKron_mul_blk2`, `blk2_mul_jKron`, `jKron_mul_jKron`,
  `blk2_one`, `blk2_diagonal`, `dotProduct_jKron_mulVec_self`, `posDef_blk2`,
  `posDef_diagonal_of_pos`: `2 × 2` Kronecker block operators `I_2 ⊗ M` and `J ⊗ M`,
  skew-symmetry quadratic vanishing, and positive definiteness.
* `euclideanProdFinEquiv`: linear isometric equivalence between
  `EuclideanSpace ℝ (Fin 2 × Fin m)` and `EuclideanSpace ℝ (Fin (2 * m))`.
* `HasQuantizationError`, `hasQuantizationError_def`, `hasQuantizationError_iff`,
  `hasQuantizationError_of_sSup_le`, `sSup_min_dist_le_of_hasQuantizationError`,
  `nearestQuantizer`, `nearestQuantizer_mem`, `nearestQuantizer_le`,
  `norm_nearestQuantizer_sub_le`: finite-set nearest-neighbor quantization and error bounds.

## Source correspondence

Corresponds to `main.tex`, Section `\label{Not_Pre}`:
* Kronecker product and skew-symmetric matrix `J`: `skewJ`, `blk2`, `jKron`.
* Quantization error condition and nearest-neighbor control law (equations `(3)` and `(4)`):
  `HasQuantizationError`, `hasQuantizationError_of_sSup_le`,
  `sSup_min_dist_le_of_hasQuantizationError`, `nearestQuantizer`,
  `norm_nearestQuantizer_sub_le` (with `BddAbove` guarding `sSup` on bounded `U`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

open scoped Matrix Kronecker

/-! ### 1. The skew-symmetric 2 × 2 matrix `J` -/

section SkewJ

/-- The canonical `2 × 2` real skew-symmetric matrix `[[0, 1], [-1, 0]]`. -/
def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional expansion of `Microgrid.skewJ`. -/
theorem skewJ_def :
    skewJ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- Entrywise formula for `Microgrid.skewJ`. -/
@[simp, grind =]
theorem skewJ_apply (i j : Fin 2) :
    skewJ i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- `Microgrid.skewJ` is skew-symmetric: `skewJᵀ = -skewJ`. -/
@[simp, grind =]
theorem skewJ_transpose : skewJᵀ = -skewJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The square of `Microgrid.skewJ` is `-1`. -/
@[simp, grind =]
theorem skewJ_sq : skewJ * skewJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `skewJᵀ * skewJ = 1`. -/
theorem skewJ_transpose_mul_self : skewJᵀ * skewJ = 1 := by
  rw [skewJ_transpose, neg_mul, skewJ_sq, neg_neg]

/-- `skewJ * skewJᵀ = 1`. -/
theorem skewJ_mul_transpose_self : skewJ * skewJᵀ = 1 := by
  rw [skewJ_transpose, mul_neg, skewJ_sq, neg_neg]

/-- Every `2`-vector is orthogonal to `skewJ *ᵥ v`. -/
theorem dotProduct_skewJ_mulVec_self (v : Fin 2 → ℝ) : v ⬝ᵥ (skewJ *ᵥ v) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, skewJ_apply]
  norm_num
  ring

/-- `skewJ *ᵥ ·` preserves Euclidean squared norm on `Fin 2 → ℝ`. -/
theorem dotProduct_skewJ_mulVec_skewJ_mulVec (v : Fin 2 → ℝ) :
    (skewJ *ᵥ v) ⬝ᵥ (skewJ *ᵥ v) = v ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, skewJ_apply]
  norm_num
  ring

end SkewJ

/-! ### 2. Kronecker `2 × 2` block operators `I₂ ⊗ M` and `J ⊗ M` -/

section KroneckerBlocks

/-- Block-diagonal Kronecker operator `I₂ ⊗ₖ M` on `Fin 2 × m` and `Fin 2 × n`. -/
def blk2 {m n : Type*} (M : Matrix m n ℝ) : Matrix (Fin 2 × m) (Fin 2 × n) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M

/-- Block-skew Kronecker operator `skewJ ⊗ₖ M` on `Fin 2 × m` and `Fin 2 × n`. -/
def jKron {m n : Type*} (M : Matrix m n ℝ) : Matrix (Fin 2 × m) (Fin 2 × n) ℝ :=
  skewJ ⊗ₖ M

/-- Definitional expansion of `Microgrid.blk2`. -/
theorem blk2_def {m n : Type*} (M : Matrix m n ℝ) :
    blk2 M = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M := by rfl

/-- Definitional expansion of `Microgrid.jKron`. -/
theorem jKron_def {m n : Type*} (M : Matrix m n ℝ) :
    jKron M = skewJ ⊗ₖ M := by rfl

/-- Entrywise evaluation of `Microgrid.blk2 M`. -/
@[simp, grind =]
theorem blk2_apply {m n : Type*} (M : Matrix m n ℝ) (i : Fin 2 × m) (j : Fin 2 × n) :
    blk2 M i j = if i.1 = j.1 then M i.2 j.2 else 0 := by
  simp [blk2, Matrix.one_apply]

/-- Entrywise evaluation of `Microgrid.jKron M`. -/
@[simp, grind =]
theorem jKron_apply {m n : Type*} (M : Matrix m n ℝ) (i : Fin 2 × m) (j : Fin 2 × n) :
    jKron M i j =
      if i.1 = 0 ∧ j.1 = 1 then M i.2 j.2
      else if i.1 = 1 ∧ j.1 = 0 then -M i.2 j.2
      else 0 := by
  simp only [jKron, Matrix.kroneckerMap_apply, skewJ_apply]
  split_ifs <;> ring

/-- `blk2` of the zero matrix is zero. -/
@[simp, grind =]
theorem blk2_zero {m n : Type*} : blk2 (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

/-- `jKron` of the zero matrix is zero. -/
@[simp, grind =]
theorem jKron_zero {m n : Type*} : jKron (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

/-- `blk2` preserves matrix addition. -/
@[simp, grind =]
theorem blk2_add {m n : Type*} (A B : Matrix m n ℝ) :
    blk2 (A + B) = blk2 A + blk2 B := by
  rw [blk2_def, blk2_def, blk2_def, Matrix.kronecker_add]

/-- `jKron` preserves matrix addition. -/
@[simp, grind =]
theorem jKron_add {m n : Type*} (A B : Matrix m n ℝ) :
    jKron (A + B) = jKron A + jKron B := by
  rw [jKron_def, jKron_def, jKron_def, Matrix.kronecker_add]

/-- `blk2` preserves negation. -/
@[simp, grind =]
theorem blk2_neg {m n : Type*} (A : Matrix m n ℝ) : blk2 (-A) = -blk2 A := by
  rw [blk2_def, blk2_def, ← neg_one_smul ℝ A, Matrix.kronecker_smul, neg_one_smul]

/-- `jKron` preserves negation. -/
@[simp, grind =]
theorem jKron_neg {m n : Type*} (A : Matrix m n ℝ) : jKron (-A) = -jKron A := by
  rw [jKron_def, jKron_def, ← neg_one_smul ℝ A, Matrix.kronecker_smul, neg_one_smul]

/-- `blk2` preserves matrix subtraction. -/
@[simp, grind =]
theorem blk2_sub {m n : Type*} (A B : Matrix m n ℝ) :
    blk2 (A - B) = blk2 A - blk2 B := by
  rw [sub_eq_add_neg, blk2_add, blk2_neg, ← sub_eq_add_neg]

/-- `jKron` preserves matrix subtraction. -/
@[simp, grind =]
theorem jKron_sub {m n : Type*} (A B : Matrix m n ℝ) :
    jKron (A - B) = jKron A - jKron B := by
  rw [sub_eq_add_neg, jKron_add, jKron_neg, ← sub_eq_add_neg]

/-- `blk2` commutes with scalar multiplication. -/
@[simp, grind =]
theorem blk2_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    blk2 (c • A) = c • blk2 A := by
  rw [blk2_def, blk2_def, Matrix.kronecker_smul]

/-- `jKron` commutes with scalar multiplication. -/
@[simp, grind =]
theorem jKron_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    jKron (c • A) = c • jKron A := by
  rw [jKron_def, jKron_def, Matrix.kronecker_smul]

/-- Transpose of `Microgrid.blk2 M` equals `Microgrid.blk2 Mᵀ`. -/
@[simp, grind =]
theorem blk2_transpose {m n : Type*} (M : Matrix m n ℝ) : (blk2 M)ᵀ = blk2 Mᵀ := by
  rw [blk2_def, blk2_def, Matrix.transpose_kronecker, Matrix.transpose_one]

/-- Transpose of `Microgrid.jKron M` equals `-Microgrid.jKron Mᵀ`. -/
@[simp, grind =]
theorem jKron_transpose {m n : Type*} (M : Matrix m n ℝ) : (jKron M)ᵀ = -jKron Mᵀ := by
  rw [jKron_def, jKron_def, Matrix.transpose_kronecker, skewJ_transpose,
    ← neg_one_smul ℝ skewJ, Matrix.smul_kronecker, neg_one_smul]

/-- Multiplication of two `blk2` blocks multiplies their underlying matrices. -/
@[simp, grind =]
theorem blk2_mul_blk2 {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    blk2 A * blk2 B = blk2 (A * B) := by
  rw [blk2_def, blk2_def, blk2_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Multiplication of `jKron A` on the left by `blk2 B` on the right yields `jKron (A * B)`. -/
@[simp, grind =]
theorem jKron_mul_blk2 {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    jKron A * blk2 B = jKron (A * B) := by
  rw [jKron_def, blk2_def, jKron_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Multiplication of `blk2 A` on the left by `jKron B` on the right yields `jKron (A * B)`. -/
@[simp, grind =]
theorem blk2_mul_jKron {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    blk2 A * jKron B = jKron (A * B) := by
  rw [blk2_def, jKron_def, jKron_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Multiplication of two `jKron` blocks yields `-blk2 (A * B)`. -/
@[simp, grind =]
theorem jKron_mul_jKron {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    jKron A * jKron B = -blk2 (A * B) := by
  rw [jKron_def, jKron_def, blk2_def, ← Matrix.mul_kronecker_mul, skewJ_sq,
    ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.smul_kronecker, neg_one_smul]

/-- `blk2` of the identity matrix is the identity matrix on `Fin 2 × n`. -/
@[simp, grind =]
theorem blk2_one {n : Type*} [DecidableEq n] :
    blk2 (1 : Matrix n n ℝ) = 1 := by
  rw [blk2_def, Matrix.one_kronecker_one]

/-- `blk2` of a diagonal matrix is diagonal with replicated entries `fun i ↦ d i.2`. -/
@[simp, grind =]
theorem blk2_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    blk2 (Matrix.diagonal d) = Matrix.diagonal fun i ↦ d i.2 := by
  rw [blk2_def, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

/-- For any symmetric matrix `M : Matrix m m ℝ`, the quadratic form of `jKron M` vanishes. -/
theorem dotProduct_jKron_mulVec_self {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (v : Fin 2 × m → ℝ) : v ⬝ᵥ (jKron M *ᵥ v) = 0 := by
  have hsymm : v ⬝ᵥ (jKron M *ᵥ v) = -(v ⬝ᵥ (jKron M *ᵥ v)) := by
    calc
      v ⬝ᵥ (jKron M *ᵥ v) = (v ᵥ* jKron M) ⬝ᵥ v := Matrix.dotProduct_mulVec v (jKron M) v
      _ = ((jKron M)ᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((jKron M)ᵀ *ᵥ v) := dotProduct_comm _ _
      _ = v ⬝ᵥ ((-jKron M) *ᵥ v) := by rw [jKron_transpose, hM.eq]
      _ = -(v ⬝ᵥ (jKron M *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma finsupp_sum_fin_two {m : Type*} (x : (Fin 2 × m) →₀ ℝ)
    (f : Fin 2 × m → ℝ → ℝ) :
    x.sum f =
      (x.comapDomain (0, ·) (Prod.mk_right_injective 0).injOn).sum (fun j v ↦ f (0, j) v) +
        (x.comapDomain (1, ·) (Prod.mk_right_injective 1).injOn).sum
          (fun j v ↦ f (1, j) v) := by
  let x₀ := x.comapDomain (0, ·) (Prod.mk_right_injective 0).injOn
  let x₁ := x.comapDomain (1, ·) (Prod.mk_right_injective 1).injOn
  have hx₀ : ∀ j, x₀ j = x (0, j) := fun j ↦ rfl
  have hx₁ : ∀ j, x₁ j = x (1, j) := fun j ↦ rfl
  have hsum₀ : x₀.sum (fun j v ↦ f (0, j) v) =
      ∑ p ∈ x.support with p.1 = 0, f p (x p) := by
    rw [Finsupp.sum]
    refine Finset.sum_nbij' (fun j ↦ (0, j)) (fun p ↦ p.2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq] at hj ⊢
      exact ⟨hj, trivial⟩
    · intro p hp
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq] at hp ⊢
      have hp_eq : (0, p.2) = p := Prod.ext hp.2.symm rfl
      simpa [hx₀, hp_eq] using hp.1
    · intro j _; rfl
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro j _; simp [hx₀]
  have hsum₁ : x₁.sum (fun j v ↦ f (1, j) v) =
      ∑ p ∈ x.support with p.1 = 1, f p (x p) := by
    rw [Finsupp.sum]
    refine Finset.sum_nbij' (fun j ↦ (1, j)) (fun p ↦ p.2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq] at hj ⊢
      exact ⟨hj, trivial⟩
    · intro p hp
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq] at hp ⊢
      have hp_eq : (1, p.2) = p := Prod.ext hp.2.symm rfl
      simpa [hx₁, hp_eq] using hp.1
    · intro j _; rfl
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro j _; simp [hx₁]
  rw [hsum₀, hsum₁, Finsupp.sum]
  rw [← Finset.sum_filter_add_sum_filter_not x.support (fun p : Fin 2 × m ↦ p.1 = 0)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  rcases fin_two_cases p.1 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `blk2 M` is positive semidefinite whenever `M` is positive semidefinite. -/
theorem posSemidef_blk2 {m : Type*} {M : Matrix m m ℝ} (hM : M.PosSemidef) :
    (blk2 M).PosSemidef := by
  have hH : (blk2 M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blk2_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
  refine ⟨hH, fun x ↦ ?_⟩
  let x₀ := x.comapDomain (0, ·) (Prod.mk_right_injective 0).injOn
  let x₁ := x.comapDomain (1, ·) (Prod.mk_right_injective 1).injOn
  have hsplit : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * blk2 M i j * xj) =
      (x₀.sum fun a xa ↦ x₀.sum fun b xb ↦ star xa * M a b * xb) +
        (x₁.sum fun a xa ↦ x₁.sum fun b xb ↦ star xa * M a b * xb) := by
    rw [finsupp_sum_fin_two x]
    congr 1
    · refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [finsupp_sum_fin_two x]
      simp [x₀]
    · refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [finsupp_sum_fin_two x]
      simp [x₁]
  rw [hsplit]
  exact add_nonneg (hM.2 x₀) (hM.2 x₁)

/-- `blk2 M` is positive definite whenever `M` is positive definite. -/
theorem posDef_blk2 {m : Type*} {M : Matrix m m ℝ} (hM : M.PosDef) :
    (blk2 M).PosDef := by
  have hH : (blk2 M).IsHermitian := (posSemidef_blk2 hM.posSemidef).isHermitian
  refine ⟨hH, fun x hx ↦ ?_⟩
  let x₀ := x.comapDomain (0, ·) (Prod.mk_right_injective 0).injOn
  let x₁ := x.comapDomain (1, ·) (Prod.mk_right_injective 1).injOn
  have hsplit : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * blk2 M i j * xj) =
      (x₀.sum fun a xa ↦ x₀.sum fun b xb ↦ star xa * M a b * xb) +
        (x₁.sum fun a xa ↦ x₁.sum fun b xb ↦ star xa * M a b * xb) := by
    rw [finsupp_sum_fin_two x]
    congr 1
    · refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [finsupp_sum_fin_two x]
      simp [x₀]
    · refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [finsupp_sum_fin_two x]
      simp [x₁]
  rw [hsplit]
  have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext p
    rcases fin_two_cases p.1 with h0 | h1
    · have : p = (0, p.2) := Prod.ext h0 rfl
      rw [this]
      exact DFunLike.congr_fun hboth.1 p.2
    · have : p = (1, p.2) := Prod.ext h1 rfl
      rw [this]
      exact DFunLike.congr_fun hboth.2 p.2
  rcases hne with hx₀ | hx₁
  · exact add_pos_of_pos_of_nonneg (hM.2 hx₀) (hM.posSemidef.2 x₁)
  · exact add_pos_of_nonneg_of_pos (hM.posSemidef.2 x₀) (hM.2 hx₁)

/-- A real diagonal matrix with strictly positive diagonal entries is positive definite. -/
theorem posDef_diagonal_of_pos {n : Type*} [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef :=
  Matrix.PosDef.diagonal hd

end KroneckerBlocks

/-! ### 3. Isometric equivalence between `Fin 2 × Fin m` and `Fin (2 * m)` Euclidean spaces -/

section EuclideanProdEquiv

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin 2 × Fin m)` and
`EuclideanSpace ℝ (Fin (2 * m))`, stacking the `i = 0` (`d`-axis) block followed by the `i = 1`
(`q`-axis) block via `finProdFinEquiv`. -/
noncomputable def euclideanProdFinEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin 2 × Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv (m := 2) (n := m))

/-- Definitional expansion of `Microgrid.euclideanProdFinEquiv`. -/
theorem euclideanProdFinEquiv_def (m : ℕ) :
    euclideanProdFinEquiv m =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv (m := 2) (n := m)) := by
  rfl

/-- Coordinate formula for `Microgrid.euclideanProdFinEquiv m`. -/
@[simp, grind =]
theorem euclideanProdFinEquiv_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin 2 × Fin m))
    (k : Fin (2 * m)) :
    euclideanProdFinEquiv m v k = v (k.divNat, k.modNat) := by
  rfl

/-- Coordinate formula for `(Microgrid.euclideanProdFinEquiv m).symm`. -/
theorem euclideanProdFinEquiv_symm_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m)))
    (p : Fin 2 × Fin m) :
    (euclideanProdFinEquiv m).symm w p = w (finProdFinEquiv p) := by
  simp [euclideanProdFinEquiv]

/-- Applying `Microgrid.euclideanProdFinEquiv m v` at `finProdFinEquiv p` returns `v p`. -/
theorem euclideanProdFinEquiv_apply_finProdFinEquiv (m : ℕ)
    (v : EuclideanSpace ℝ (Fin 2 × Fin m)) (p : Fin 2 × Fin m) :
    euclideanProdFinEquiv m v (finProdFinEquiv p) = v p := by
  simp [euclideanProdFinEquiv]

/-- `Microgrid.euclideanProdFinEquiv` preserves the `dotProduct` of underlying vectors. -/
@[simp, grind =]
theorem dotProduct_euclideanProdFinEquiv (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    (euclideanProdFinEquiv m u).ofLp ⬝ᵥ (euclideanProdFinEquiv m v).ofLp =
      u.ofLp ⬝ᵥ v.ofLp := by
  have h := (euclideanProdFinEquiv m).inner_map_map u v
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

/-- `(Microgrid.euclideanProdFinEquiv m).symm` preserves the `dotProduct` of underlying
coordinate vectors. -/
@[simp, grind =]
theorem dotProduct_euclideanProdFinEquiv_symm (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin (2 * m))) :
    ((euclideanProdFinEquiv m).symm u).ofLp ⬝ᵥ ((euclideanProdFinEquiv m).symm v).ofLp =
      u.ofLp ⬝ᵥ v.ofLp := by
  have h := (euclideanProdFinEquiv m).symm.inner_map_map u v
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

/-- Matrix-vector multiplication commutes with `Microgrid.euclideanProdFinEquiv` under
`Matrix.reindex finProdFinEquiv finProdFinEquiv`. -/
theorem mulVec_reindex_finProdFinEquiv {l m : ℕ}
    (A : Matrix (Fin 2 × Fin l) (Fin 2 × Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin 2 × Fin m)) (k : Fin (2 * l)) :
    ((Matrix.reindex finProdFinEquiv finProdFinEquiv A) *ᵥ
      (euclideanProdFinEquiv m u).ofLp) k =
      (A *ᵥ u.ofLp) (k.divNat, k.modNat) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine (Fintype.sum_equiv (finProdFinEquiv (m := 2) (n := m)).symm _ _ fun j ↦ ?_)
  simp [euclideanProdFinEquiv_apply]

end EuclideanProdEquiv

/-! ### 4. Finite-set nearest-neighbor quantization (equations (3)–(4)) -/

section Quantization

variable {E : Type*} [NormedAddCommGroup E]

/-- Predicate asserting that `Us : Finset E` is a nonempty finite subset of `U : Set E`
achieving uniform quantization error at most `ε` on `U`. -/
def HasQuantizationError (U : Set E) (Us : Finset E) (ε : ℝ) : Prop :=
  Us.Nonempty ∧ (↑Us : Set E) ⊆ U ∧ ∀ u ∈ U, ∃ ui ∈ Us, ‖u - ui‖ ≤ ε

/-- Definitional unfolding equivalence for `Microgrid.HasQuantizationError`. -/
theorem hasQuantizationError_def (U : Set E) (Us : Finset E) (ε : ℝ) :
    HasQuantizationError U Us ε ↔
      Us.Nonempty ∧ (↑Us : Set E) ⊆ U ∧ ∀ u ∈ U, ∃ ui ∈ Us, ‖u - ui‖ ≤ ε := Iff.rfl

/-- Characterization of `Microgrid.HasQuantizationError` for rewriting and simplification. -/
@[simp, grind =]
theorem hasQuantizationError_iff {U : Set E} {Us : Finset E} {ε : ℝ} :
    HasQuantizationError U Us ε ↔
      Us.Nonempty ∧ (↑Us : Set E) ⊆ U ∧ ∀ u ∈ U, ∃ ui ∈ Us, ‖u - ui‖ ≤ ε := Iff.rfl

/-- If `HasQuantizationError U Us ε` holds, then `U` is nonempty. -/
theorem HasQuantizationError.set_nonempty {U : Set E} {Us : Finset E} {ε : ℝ}
    (h : HasQuantizationError U Us ε) : U.Nonempty :=
  let ⟨u, hu⟩ := h.1
  ⟨u, h.2.1 hu⟩

/-- If `HasQuantizationError U Us ε` holds, then `0 ≤ ε`. -/
theorem HasQuantizationError.nonneg {U : Set E} {Us : Finset E} {ε : ℝ}
    (h : HasQuantizationError U Us ε) : 0 ≤ ε := by
  obtain ⟨u, hu⟩ := h.set_nonempty
  obtain ⟨ui, _, hui⟩ := h.2.2 u hu
  exact (norm_nonneg (u - ui)).trans hui

/-- For a bounded set `U` and nonempty `Us`, the minimum-distance image
`(fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U` is bounded above. -/
theorem bddAbove_min_dist_of_isBounded {U : Set E} {Us : Finset E}
    (hU : Bornology.IsBounded U) (hUs : Us.Nonempty) :
    BddAbove ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U) := by
  have hUs' := hUs
  obtain ⟨ui₀, hui₀⟩ := hUs'
  obtain ⟨R, hR⟩ := hU.subset_closedBall ui₀
  refine ⟨R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hle : Us.inf' hUs (fun ui ↦ ‖u - ui‖) ≤ ‖u - ui₀‖ :=
    Finset.inf'_le (fun ui ↦ ‖u - ui‖) hui₀
  have hdist : ‖u - ui₀‖ ≤ R := by
    simpa [dist_eq_norm] using hR hu
  exact hle.trans hdist

/-- For a nonempty set `U` whose minimum-distance image to `Us` is bounded above, the `sSup` over
`U` coincides with the `iSup` over `u ∈ U`. -/
theorem sSup_min_dist_eq_iSup {U : Set E} {Us : Finset E} (hU : U.Nonempty)
    (hUs : Us.Nonempty)
    (hbdd : BddAbove ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U)) :
    sSup ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U) =
      ⨆ u ∈ U, Us.inf' hUs (fun ui ↦ ‖u - ui‖) := by
  let f : E → ℝ := fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦
    (Finset.le_inf' hUs _ fun ui _ ↦ norm_nonneg (u - ui))
  have hsup_nonneg : 0 ≤ sSup (f '' U) := by
    obtain ⟨u₀, hu₀⟩ := hU
    exact (hf_nonneg u₀).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
  have hbdd_range : BddAbove (Set.range fun u : E ↦ ⨆ (_ : u ∈ U), f u) := by
    refine ⟨sSup (f '' U), ?_⟩
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ U
    · simp only [ciSup_pos hu]
      exact le_csSup hbdd ⟨u, hu, rfl⟩
    · simp only [ciSup_neg hu, Real.sSup_empty]
      exact hsup_nonneg
  refine le_antisymm ?_ ?_
  · refine csSup_le (hU.image f) ?_
    rintro _ ⟨u, hu, rfl⟩
    calc
      f u = ⨆ (_ : u ∈ U), f u := (ciSup_pos (f := fun _ ↦ f u) hu).symm
      _ ≤ ⨆ u ∈ U, f u := le_ciSup hbdd_range u
  · refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ U
    · rw [ciSup_pos hu]
      exact le_csSup hbdd ⟨u, hu, rfl⟩
    · rw [ciSup_neg hu, Real.sSup_empty]
      exact hsup_nonneg

/-- Sufficiency of the bounded supremum-of-minimum-distance bound (equation `(3)`) for
`Microgrid.HasQuantizationError`. -/
theorem hasQuantizationError_of_sSup_le {U : Set E} {Us : Finset E} {ε : ℝ}
    (hUs : Us.Nonempty) (hsub : (↑Us : Set E) ⊆ U)
    (hbdd : BddAbove ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U))
    (hsup : sSup ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U) ≤ ε) :
    HasQuantizationError U Us ε := by
  refine ⟨hUs, hsub, fun u hu ↦ ?_⟩
  have hinf_le : Us.inf' hUs (fun ui ↦ ‖u - ui‖) ≤ ε :=
    (le_csSup hbdd ⟨u, hu, rfl⟩).trans hsup
  obtain ⟨ui, hui, heq⟩ := Us.exists_mem_eq_inf' hUs (fun ui ↦ ‖u - ui‖)
  exact ⟨ui, hui, heq.symm ▸ hinf_le⟩

/-- Sufficiency of the bounded `⨆ u ∈ U` minimum-distance bound (equation `(3)`) for
`Microgrid.HasQuantizationError`. -/
theorem hasQuantizationError_of_iSup_le {U : Set E} {Us : Finset E} {ε : ℝ}
    (hUs : Us.Nonempty) (hsub : (↑Us : Set E) ⊆ U)
    (hbdd : BddAbove ((fun u ↦ Us.inf' hUs (fun ui ↦ ‖u - ui‖)) '' U))
    (hsup : (⨆ u ∈ U, Us.inf' hUs (fun ui ↦ ‖u - ui‖)) ≤ ε) :
    HasQuantizationError U Us ε := by
  have hU : U.Nonempty := let ⟨u, hu⟩ := hUs; ⟨u, hsub hu⟩
  rw [← sSup_min_dist_eq_iSup hU hUs hbdd] at hsup
  exact hasQuantizationError_of_sSup_le hUs hsub hbdd hsup

/-- Necessity of the `sSup` minimum-distance bound (equation `(3)`) from
`Microgrid.HasQuantizationError`. -/
theorem sSup_min_dist_le_of_hasQuantizationError {U : Set E} {Us : Finset E} {ε : ℝ}
    (h : HasQuantizationError U Us ε) :
    sSup ((fun u ↦ Us.inf' h.1 (fun ui ↦ ‖u - ui‖)) '' U) ≤ ε := by
  refine csSup_le (h.set_nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨ui, hui, hle⟩ := h.2.2 u hu
  exact (Finset.inf'_le (fun ui ↦ ‖u - ui‖) hui).trans hle

/-- Necessity of the `⨆ u ∈ U` minimum-distance bound (equation `(3)`) from
`Microgrid.HasQuantizationError`. -/
theorem iSup_min_dist_le_of_hasQuantizationError {U : Set E} {Us : Finset E} {ε : ℝ}
    (h : HasQuantizationError U Us ε) :
    (⨆ u ∈ U, Us.inf' h.1 (fun ui ↦ ‖u - ui‖)) ≤ ε := by
  have hbdd : BddAbove ((fun u ↦ Us.inf' h.1 (fun ui ↦ ‖u - ui‖)) '' U) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨ui, hui, hle⟩ := h.2.2 u hu
    exact (Finset.inf'_le (fun ui ↦ ‖u - ui‖) hui).trans hle
  rw [← sSup_min_dist_eq_iSup h.set_nonempty h.1 hbdd]
  exact sSup_min_dist_le_of_hasQuantizationError h

/-- Nearest-neighbor quantizer selecting an element of `Us` minimizing `‖uBar - ui‖`
(equation `(4)`). -/
noncomputable def nearestQuantizer (Us : Finset E) (hUs : Us.Nonempty) (uBar : E) : E :=
  Classical.choose (Us.exists_min_image (fun ui ↦ ‖uBar - ui‖) hUs)

/-- Specification of `Microgrid.nearestQuantizer`: membership in `Us` and distance minimality. -/
theorem nearestQuantizer_spec (Us : Finset E) (hUs : Us.Nonempty) (uBar : E) :
    nearestQuantizer Us hUs uBar ∈ Us ∧
      ∀ ui ∈ Us, ‖uBar - nearestQuantizer Us hUs uBar‖ ≤ ‖uBar - ui‖ :=
  Classical.choose_spec (Us.exists_min_image (fun ui ↦ ‖uBar - ui‖) hUs)

/-- The nearest-neighbor quantizer output always belongs to the finite control set `Us`. -/
theorem nearestQuantizer_mem (Us : Finset E) (hUs : Us.Nonempty) (uBar : E) :
    nearestQuantizer Us hUs uBar ∈ Us :=
  (nearestQuantizer_spec Us hUs uBar).1

/-- The nearest-neighbor quantizer minimizes `‖uBar - ui‖` over all `ui ∈ Us`. -/
theorem nearestQuantizer_le (Us : Finset E) (hUs : Us.Nonempty) (uBar : E)
    {ui : E} (hui : ui ∈ Us) :
    ‖uBar - nearestQuantizer Us hUs uBar‖ ≤ ‖uBar - ui‖ :=
  (nearestQuantizer_spec Us hUs uBar).2 ui hui

/-- The distance from `uBar` to `nearestQuantizer Us hUs uBar` equals the `Finset.inf'` distance
over `Us`. -/
theorem norm_sub_nearestQuantizer_eq_inf' (Us : Finset E) (hUs : Us.Nonempty) (uBar : E) :
    ‖uBar - nearestQuantizer Us hUs uBar‖ = Us.inf' hUs (fun ui ↦ ‖uBar - ui‖) :=
  le_antisymm
    (Finset.le_inf' hUs _ fun _ hui ↦ nearestQuantizer_le Us hUs uBar hui)
    (Finset.inf'_le (fun ui ↦ ‖uBar - ui‖) (nearestQuantizer_mem Us hUs uBar))

/-- Projection error bound: if `HasQuantizationError U Us ε` and `uBar ∈ U`, then
`‖nearestQuantizer Us hUs uBar - uBar‖ ≤ ε`. -/
theorem norm_nearestQuantizer_sub_le {U : Set E} {Us : Finset E} {ε : ℝ}
    (hUs : Us.Nonempty) (hU : HasQuantizationError U Us ε) {uBar : E} (hu : uBar ∈ U) :
    ‖nearestQuantizer Us hUs uBar - uBar‖ ≤ ε := by
  obtain ⟨ui, hui, hle⟩ := hU.2.2 uBar hu
  rw [norm_sub_rev]
  exact (nearestQuantizer_le Us hUs uBar hui).trans hle

/-- If `(↑Us : Set E) ⊆ U` (in particular when `HasQuantizationError U Us ε`), the nearest
quantizer belongs to `U`. -/
theorem nearestQuantizer_mem_set {U : Set E} {Us : Finset E} {ε : ℝ}
    (hUs : Us.Nonempty) (hU : HasQuantizationError U Us ε) (uBar : E) :
    nearestQuantizer Us hUs uBar ∈ U :=
  hU.2.1 (nearestQuantizer_mem Us hUs uBar)

end Quantization

end Papers.arxiv_2407_07281
