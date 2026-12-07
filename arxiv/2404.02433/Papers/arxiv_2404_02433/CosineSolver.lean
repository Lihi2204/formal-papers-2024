module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_2404_02433.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete Cosine Transform Diagonalization and Preconditioner Solver

1D/2D Type-II Discrete Cosine Transforms (DCT-2), discrete Neumann Laplacian spectral identities,
horizontal `(x, y)`-slice block-diagonalization of `refBilinear` into `Nz × Nz` symmetric positive
definite tridiagonal fiber matrices `T_{i',j'}`, and the exact preconditioner system solver.

## Main declarations
* `dctWeight`, `forwardDCT1D`, `backwardDCT1D`, `dct1DEquiv`, `dotProduct_eq_sum_forwardDCT1D`,
  `sum_diff_mul_eq_sum_forwardDCT1D`: 1D DCT-2, `dctTwoMatrix` bridge, Parseval, and spectral sum.
* `forwardDCT2D`, `backwardDCT2D`, `forwardDCT2DSlices`, `backwardDCT2DSlices`, `zFiber`: 2D DCT-2,
  2D Parseval, and spectral formulas for `refBilinearStar`, `refBilinearIn`, and `refBilinearOut`.
* `refFiberZMatrix`, `refTridiagFiber`, `orthoDCT2DSlices`, `orthoDCT2DEquiv`,
  `solveRefPreconditioner`, `solveRefPreconditioner_spec`: tridiagonal fibers, orthogonal
  block-diagonalization of `refBilinear`, and exactness of the three-step preconditioner solver.

## Source correspondence
* `main-text.tex` (`arXiv:2404.02433v1`, Section 3.2, lines 456–533):
  Definition 3.2, Eq. (13)–(15), and Algorithm 3. Upper limits printed as `N` in Definition 3.2
  (lines 463, 467) for `u \in \mathbb{R}^N` are formalized over `Fin N`; see
  `README.md#formalization-notes`.
-/
public section
namespace Papers.arxiv_2404_02433
open Matrix

/-! ### 1. One-Dimensional DCT-2 and Discrete Neumann Spectral Identities -/

/-- Mode weight `\alpha_{i'}` in the backward DCT-2 (`1 / 2` at `0`, and `1` otherwise). -/
noncomputable def dctWeight (idx : ℕ) : ℝ := if idx = 0 then 1 / 2 else 1
theorem dctWeight_def (idx : ℕ) : dctWeight idx = if idx = 0 then 1 / 2 else 1 := by rfl
@[simp, grind =] theorem dctWeight_zero : dctWeight 0 = 2⁻¹ := by rw [dctWeight_def]; norm_num
theorem dctWeight_of_ne_zero {idx : ℕ} (h : idx ≠ 0) : dctWeight idx = 1 := by
  rw [dctWeight_def]; simp [h]
theorem dctWeight_pos (idx : ℕ) : 0 < dctWeight idx := by rw [dctWeight_def]; split_ifs <;> norm_num
/-- Forward 1D DCT-2 mapping `u : Fin N → ℝ` to `\hat{u} : Fin N → ℝ`. -/
noncomputable def forwardDCT1D {N : ℕ} (u : Fin N → ℝ) (i' : Fin N) : ℝ :=
  ∑ i : Fin N, u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ)))
theorem forwardDCT1D_def {N : ℕ} (u : Fin N → ℝ) : forwardDCT1D u = fun i' ↦ ∑ i : Fin N,
    u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
@[simp, grind =] theorem forwardDCT1D_apply {N : ℕ} (u : Fin N → ℝ) (i' : Fin N) :
    forwardDCT1D u i' = ∑ i : Fin N,
      u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
/-- Backward 1D DCT-2 mapping `\hat{u} : Fin N → ℝ` to `u : Fin N → ℝ`. -/
noncomputable def backwardDCT1D {N : ℕ} (uHat : Fin N → ℝ) (i : Fin N) : ℝ :=
  (2 / (N : ℝ)) * ∑ i' : Fin N, uHat i' * dctWeight i'.1 *
    Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ)))
theorem backwardDCT1D_def {N : ℕ} (uHat : Fin N → ℝ) : backwardDCT1D uHat = fun i ↦ (2 / (N : ℝ)) *
    ∑ i' : Fin N, uHat i' * dctWeight i'.1 *
      Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
@[simp, grind =] theorem backwardDCT1D_apply {N : ℕ} (uHat : Fin N → ℝ) (i : Fin N) :
    backwardDCT1D uHat i = (2 / (N : ℝ)) * ∑ i' : Fin N, uHat i' * dctWeight i'.1 *
      Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
private lemma cos_arg_eq_discreteCosineMode {N : ℕ} (i i' : Fin N) :
    Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) =
      Matrix.discreteCosineMode N i' i := by rw [Matrix.discreteCosineMode_apply]; congr 1; ring
private lemma dctTwoMatrix_apply_eq_sqrt_dctWeight {N : ℕ} (i i' : Fin N) :
    Matrix.dctTwoMatrix N i i' =
      Real.sqrt (2 * dctWeight i'.1 / (N : ℝ)) * Matrix.discreteCosineMode N i' i := by
  rw [Matrix.dctTwoMatrix_apply, dctWeight_def]
  split_ifs <;> [(congr 2; norm_num); (congr 2; ring)]
private lemma mul_sqrt_mul_sqrt {a x y : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a * x) * (Real.sqrt a * y) = a * (x * y) := by
  rw [show (Real.sqrt a * x) * (Real.sqrt a * y) = (Real.sqrt a * Real.sqrt a) * (x * y) by ring,
    Real.mul_self_sqrt ha]
private lemma two_mul_dctWeight_div_nonneg (N idx : ℕ) : 0 ≤ 2 * dctWeight idx / (N : ℝ) := by
  have := dctWeight_pos idx; positivity
private lemma sqrt_two_mul_dctWeight_div_pos {N : ℕ} [NeZero N] (idx : ℕ) :
    0 < Real.sqrt (2 * dctWeight idx / (N : ℝ)) := by
  have := dctWeight_pos idx; have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact Real.sqrt_pos.mpr (by positivity)
/-- Mode `i'` of `forwardDCT1D u` equals the inner product with `Matrix.discreteCosineMode N i'`. -/
theorem forwardDCT1D_eq_dotProduct_discreteCosineMode {N : ℕ} (u : Fin N → ℝ) (i' : Fin N) :
    forwardDCT1D u i' = dotProduct u (Matrix.discreteCosineMode N i') := by
  rw [forwardDCT1D_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [cos_arg_eq_discreteCosineMode]
/-- Applying `(Matrix.dctTwoMatrix N)ᵀ` rescales `forwardDCT1D` by `√(2 * dctWeight i' / N)`. -/
theorem dctTwoMatrix_transpose_mulVec_apply {N : ℕ} (u : Fin N → ℝ) (i' : Fin N) :
    ((Matrix.dctTwoMatrix N)ᵀ *ᵥ u) i' =
      Real.sqrt (2 * dctWeight i'.1 / (N : ℝ)) * forwardDCT1D u i' := by
  rw [mulVec, dotProduct, forwardDCT1D_eq_dotProduct_discreteCosineMode, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [transpose_apply, dctTwoMatrix_apply_eq_sqrt_dctWeight]; ring
/-- `backwardDCT1D` equals multiplication by `Matrix.dctTwoMatrix N` after mode scaling. -/
theorem backwardDCT1D_eq_dctTwoMatrix_mulVec {N : ℕ} (uHat : Fin N → ℝ) :
    backwardDCT1D uHat =
      Matrix.dctTwoMatrix N *ᵥ fun i' ↦ Real.sqrt (2 * dctWeight i'.1 / (N : ℝ)) * uHat i' := by
  ext i; rw [backwardDCT1D_apply, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ by
    rw [cos_arg_eq_discreteCosineMode, dctTwoMatrix_apply_eq_sqrt_dctWeight,
      mul_sqrt_mul_sqrt (two_mul_dctWeight_div_nonneg N i'.1)]; ring
/-- Action of `Matrix.dctTwoMatrix N` expressed via `backwardDCT1D`. -/
theorem dctTwoMatrix_mulVec_apply {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    (Matrix.dctTwoMatrix N *ᵥ v) i =
      backwardDCT1D (fun i' ↦ v i' / Real.sqrt (2 * dctWeight i'.1 / (N : ℝ))) i := by
  have : NeZero N := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  rw [backwardDCT1D_eq_dctTwoMatrix_mulVec]; congr 2; ext i'
  exact (mul_div_cancel₀ (v i') (sqrt_two_mul_dctWeight_div_pos i'.1).ne').symm
theorem forwardDCT1D_add {N : ℕ} (u w : Fin N → ℝ) :
    forwardDCT1D (u + w) = forwardDCT1D u + forwardDCT1D w := by
  ext; simp only [Pi.add_apply, forwardDCT1D_apply, add_mul, Finset.sum_add_distrib]
theorem forwardDCT1D_smul {N : ℕ} (c : ℝ) (u : Fin N → ℝ) :
    forwardDCT1D (c • u) = c • forwardDCT1D u := by
  ext; simp only [Pi.smul_apply, smul_eq_mul, forwardDCT1D_apply, Finset.mul_sum, mul_assoc]
/-- Left inverse identity `backwardDCT1D (forwardDCT1D u) = u` when `N > 0`. -/
@[simp] theorem backwardDCT1D_forwardDCT1D {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    backwardDCT1D (forwardDCT1D u) = u := by
  ext i; conv_rhs => rw [← one_mulVec u, ← Matrix.dctTwoMatrix_mul_transpose, ← mulVec_mulVec]
  rw [dctTwoMatrix_mulVec_apply]; congr 2; ext i'; rw [dctTwoMatrix_transpose_mulVec_apply]
  exact (mul_div_cancel_left₀ _ (sqrt_two_mul_dctWeight_div_pos (N := N) i'.1).ne').symm
/-- Right inverse identity `forwardDCT1D (backwardDCT1D uHat) = uHat` when `N > 0`. -/
@[simp] theorem forwardDCT1D_backwardDCT1D {N : ℕ} [NeZero N] (uHat : Fin N → ℝ) :
    forwardDCT1D (backwardDCT1D uHat) = uHat := by
  ext i'; apply mul_left_cancel₀ (sqrt_two_mul_dctWeight_div_pos (N := N) i'.1).ne'
  rw [← dctTwoMatrix_transpose_mulVec_apply, backwardDCT1D_eq_dctTwoMatrix_mulVec,
    mulVec_mulVec, Matrix.dctTwoMatrix_transpose_mul_self, one_mulVec]
/-- Linear equivalence `(Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)` of `forwardDCT1D` and `backwardDCT1D`. -/
noncomputable def dct1DEquiv (N : ℕ) [NeZero N] : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun := forwardDCT1D; invFun := backwardDCT1D
  map_add' := forwardDCT1D_add; map_smul' := forwardDCT1D_smul
  left_inv := backwardDCT1D_forwardDCT1D; right_inv := forwardDCT1D_backwardDCT1D
@[simp] theorem dct1DEquiv_apply {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    dct1DEquiv N u = forwardDCT1D u := by rfl
@[simp] theorem dct1DEquiv_symm_apply {N : ℕ} [NeZero N] (uHat : Fin N → ℝ) :
    (dct1DEquiv N).symm uHat = backwardDCT1D uHat := by rfl
private lemma dotProduct_backwardDCT1D_left {N : ℕ} (uHat w : Fin N → ℝ) :
    dotProduct (backwardDCT1D uHat) w =
      (2 / (N : ℝ)) * ∑ i' : Fin N, dctWeight i'.1 * uHat i' * forwardDCT1D w i' := by
  simp only [dotProduct, backwardDCT1D_apply, forwardDCT1D_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- One-dimensional Parseval identity for `forwardDCT1D`. -/
theorem dotProduct_eq_sum_forwardDCT1D {N : ℕ} [NeZero N] (u w : Fin N → ℝ) :
    dotProduct u w =
      (2 / (N : ℝ)) * ∑ i' : Fin N, dctWeight i'.1 * forwardDCT1D u i' * forwardDCT1D w i' := by
  conv_lhs => rw [← backwardDCT1D_forwardDCT1D u]
  exact dotProduct_backwardDCT1D_left (forwardDCT1D u) w
/-- `forwardDCT1D` diagonalizes `neumannLaplacian1D` with eigenvalues `neumannLaplacian1DEig`. -/
theorem forwardDCT1D_neumannLaplacian1D_mulVec {N : ℕ} (w : Fin N → ℝ) (i' : Fin N) :
    forwardDCT1D (Matrix.neumannLaplacian1D N *ᵥ w) i' =
      Matrix.neumannLaplacian1DEig N i' * forwardDCT1D w i' := by
  rw [forwardDCT1D_eq_dotProduct_discreteCosineMode, dotProduct_comm,
    (Matrix.isSymm_neumannLaplacian1D N).dotProduct_mulVec_comm,
    Matrix.mulVec_neumannLaplacian1D_discreteCosineMode, dotProduct_smul, smul_eq_mul,
    ← forwardDCT1D_eq_dotProduct_discreteCosineMode]
/-- Bilinear first-difference identity for `Matrix.neumannLaplacian1D`. -/
theorem dotProduct_neumannLaplacian1D_mulVec_bilinear (N : ℕ) (u w : Fin N → ℝ) :
    dotProduct u (Matrix.neumannLaplacian1D N *ᵥ w) =
      ∑ i : Fin (N - 1), (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) *
        (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) := by
  rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.neumannDiffMatrix_mulVec, Matrix.neumannDiffMatrix_mulVec]
/-- Spectral representation of `u ⬝ᵥ (Matrix.neumannLaplacian1D N *ᵥ w)` via `forwardDCT1D`. -/
theorem dotProduct_neumannLaplacian1D_mulVec_eq_sum_forwardDCT1D {N : ℕ} [NeZero N]
    (u w : Fin N → ℝ) : dotProduct u (Matrix.neumannLaplacian1D N *ᵥ w) = (2 / (N : ℝ)) *
      ∑ i' : Fin N, dctWeight i'.1 * Matrix.neumannLaplacian1DEig N i' *
        forwardDCT1D u i' * forwardDCT1D w i' := by
  rw [dotProduct_eq_sum_forwardDCT1D u (Matrix.neumannLaplacian1D N *ᵥ w)]
  simp only [forwardDCT1D_neumannLaplacian1D_mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Spectral identity for the 1D finite-difference bilinear sum via `forwardDCT1D`. -/
theorem sum_diff_mul_eq_sum_forwardDCT1D {N : ℕ} [NeZero N] (u w : Fin N → ℝ) :
    (∑ i : Fin (N - 1), (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) *
      (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩)) = (2 / (N : ℝ)) * ∑ i' : Fin N,
        dctWeight i'.1 * Matrix.neumannLaplacian1DEig N i' *
          forwardDCT1D u i' * forwardDCT1D w i' := by
  rw [← dotProduct_neumannLaplacian1D_mulVec_bilinear,
    dotProduct_neumannLaplacian1D_mulVec_eq_sum_forwardDCT1D]

/-! ### 2. Two-Dimensional DCT-2 and Three-Dimensional `(x, y)`-Slice Transforms -/

/-- Forward 2D DCT-2 on `Fin Nx → Fin Ny → ℝ`. -/
noncomputable def forwardDCT2D {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) : ℝ := ∑ i : Fin Nx, ∑ j : Fin Ny, v i j *
      Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
      Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ)))
theorem forwardDCT2D_def {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) : forwardDCT2D v = fun i' j' ↦
    ∑ i : Fin Nx, ∑ j : Fin Ny, v i j *
      Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
      Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))) := by rfl
@[simp, grind =] theorem forwardDCT2D_apply {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) : forwardDCT2D v i' j' = ∑ i : Fin Nx, ∑ j : Fin Ny, v i j *
      Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
      Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))) := by rfl
/-- Backward 2D DCT-2 on `Fin Nx → Fin Ny → ℝ`. -/
noncomputable def backwardDCT2D {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ := (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
      vHat i' j' * dctWeight i'.1 * dctWeight j'.1 *
        Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
        Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ)))
theorem backwardDCT2D_def {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ) : backwardDCT2D vHat = fun i j ↦
    (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
      vHat i' j' * dctWeight i'.1 * dctWeight j'.1 *
        Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
        Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))) := by rfl
@[simp, grind =] theorem backwardDCT2D_apply {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : backwardDCT2D vHat i j = (4 / ((Nx : ℝ) * (Ny : ℝ))) *
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, vHat i' j' * dctWeight i'.1 * dctWeight j'.1 *
        Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) *
        Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))) := by rfl
/-- Iterated 1D factorization of `forwardDCT2D`. -/
theorem forwardDCT2D_eq_iterated_forwardDCT1D {Nx Ny : ℕ}
    (v : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDCT2D v i' j' = forwardDCT1D (fun i ↦ forwardDCT1D (v i) j') i' := by
  simp only [forwardDCT2D_apply, forwardDCT1D_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma forwardDCT2D_swap {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDCT2D (fun j i ↦ v i j) j' i' = forwardDCT2D v i' j' := by
  rw [forwardDCT2D_apply, forwardDCT2D_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Iterated 1D factorization of `backwardDCT2D`. -/
theorem backwardDCT2D_eq_iterated_backwardDCT1D {Nx Ny : ℕ}
    (vHat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    backwardDCT2D vHat i j = backwardDCT1D (fun i' ↦ backwardDCT1D (vHat i') j) i := by
  simp only [backwardDCT2D_apply, backwardDCT1D_apply, Finset.mul_sum, Finset.sum_mul,
    div_eq_mul_inv, mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma backwardDCT2D_eq_iterated_backwardDCT1D_swap {Nx Ny : ℕ}
    (vHat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    backwardDCT2D vHat i j = backwardDCT1D (fun j' ↦ backwardDCT1D (fun i' ↦ vHat i' j') i) j := by
  rw [backwardDCT2D_apply, Finset.sum_comm]
  simp only [backwardDCT1D_apply, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Left inverse identity `backwardDCT2D (forwardDCT2D v) = v` when `Nx, Ny > 0`. -/
@[simp] theorem backwardDCT2D_forwardDCT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (v : Fin Nx → Fin Ny → ℝ) : backwardDCT2D (forwardDCT2D v) = v := by
  ext i j; rw [backwardDCT2D_eq_iterated_backwardDCT1D, show (fun i' : Fin Nx ↦
      backwardDCT1D (forwardDCT2D v i') j) = forwardDCT1D (fun i₀ ↦ v i₀ j) from funext fun i' ↦ by
    rw [show forwardDCT2D v i' = forwardDCT1D (fun j₀ ↦ forwardDCT1D (fun i₀ ↦ v i₀ j₀) i') from
      funext fun j' ↦ (forwardDCT2D_swap v i' j').symm.trans
        (forwardDCT2D_eq_iterated_forwardDCT1D _ j' i'), backwardDCT1D_forwardDCT1D],
    backwardDCT1D_forwardDCT1D]
/-- Right inverse identity `forwardDCT2D (backwardDCT2D vHat) = vHat` when `Nx, Ny > 0`. -/
@[simp] theorem forwardDCT2D_backwardDCT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (vHat : Fin Nx → Fin Ny → ℝ) : forwardDCT2D (backwardDCT2D vHat) = vHat := by
  ext i' j'; rw [forwardDCT2D_eq_iterated_forwardDCT1D, show (fun i : Fin Nx ↦
      forwardDCT1D (backwardDCT2D vHat i) j') = backwardDCT1D (fun i₀' ↦ vHat i₀' j') from
    funext fun i ↦ by rw [funext (backwardDCT2D_eq_iterated_backwardDCT1D_swap vHat i),
      forwardDCT1D_backwardDCT1D], forwardDCT1D_backwardDCT1D]
private lemma sum_weighted_dct1D {Nx Ny : ℕ} [NeZero Nx]
    (γ : Fin Ny → ℝ) (u w : Fin Nx → Fin Ny → ℝ) :
    (∑ i : Fin Nx, (2 / (Ny : ℝ)) * ∑ j' : Fin Ny,
      γ j' * forwardDCT1D (u i) j' * forwardDCT1D (w i) j') = (4 / ((Nx : ℝ) * (Ny : ℝ))) *
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, γ j' * dctWeight i'.1 *
        forwardDCT2D u i' j' * forwardDCT2D w i' j' := by
  have hx : ∀ j' : Fin Ny, (∑ i : Fin Nx, γ j' * forwardDCT1D (u i) j' * forwardDCT1D (w i) j') =
      γ j' * ((2 / (Nx : ℝ)) * ∑ i' : Fin Nx,
        dctWeight i'.1 * forwardDCT2D u i' j' * forwardDCT2D w i' j') := fun j' ↦ by
    rw [show (∑ i : Fin Nx, γ j' * forwardDCT1D (u i) j' * forwardDCT1D (w i) j') =
        γ j' * dotProduct (fun i ↦ forwardDCT1D (u i) j') (fun i ↦ forwardDCT1D (w i) j') by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      dotProduct_eq_sum_forwardDCT1D]; simp only [forwardDCT2D_eq_iterated_forwardDCT1D]
  rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hx]
  simp only [Finset.mul_sum, div_eq_mul_inv, mul_inv]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Two-dimensional Parseval identity for `forwardDCT2D`. -/
theorem sum_mul_eq_sum_forwardDCT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (u w : Fin Nx → Fin Ny → ℝ) : (∑ i : Fin Nx, ∑ j : Fin Ny, u i j * w i j) =
      (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
        dctWeight i'.1 * dctWeight j'.1 * forwardDCT2D u i' j' * forwardDCT2D w i' j' := by
  change (∑ i : Fin Nx, dotProduct (u i) (w i)) = _; simp_rw [dotProduct_eq_sum_forwardDCT1D]
  rw [sum_weighted_dct1D (fun j' ↦ dctWeight j'.1) u w]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_diff_y_mul_eq_sum_forwardDCT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (u w : Fin Nx → Fin Ny → ℝ) :
    (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), (u i ⟨j.1 + 1, by omega⟩ - u i ⟨j.1, by omega⟩) *
      (w i ⟨j.1 + 1, by omega⟩ - w i ⟨j.1, by omega⟩)) = (4 / ((Nx : ℝ) * (Ny : ℝ))) *
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, Matrix.neumannLaplacian1DEig Ny j' *
        dctWeight i'.1 * dctWeight j'.1 * forwardDCT2D u i' j' * forwardDCT2D w i' j' := by
  simp_rw [fun i ↦ sum_diff_mul_eq_sum_forwardDCT1D (u i) (w i)]
  rw [sum_weighted_dct1D (fun j' ↦ dctWeight j'.1 * Matrix.neumannLaplacian1DEig Ny j') u w]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_diff_x_mul_eq_sum_forwardDCT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (u w : Fin Nx → Fin Ny → ℝ) :
    (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, (u ⟨i.1 + 1, by omega⟩ j - u ⟨i.1, by omega⟩ j) *
      (w ⟨i.1 + 1, by omega⟩ j - w ⟨i.1, by omega⟩ j)) = (4 / ((Nx : ℝ) * (Ny : ℝ))) *
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, Matrix.neumannLaplacian1DEig Nx i' *
        dctWeight i'.1 * dctWeight j'.1 * forwardDCT2D u i' j' * forwardDCT2D w i' j' := by
  rw [Finset.sum_comm, sum_diff_y_mul_eq_sum_forwardDCT2D (fun j i ↦ u i j) (fun j i ↦ w i j),
    Finset.sum_comm]; simp only [forwardDCT2D_swap, Finset.mul_sum, div_eq_mul_inv, mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma forwardDCT2D_sub {Nx Ny : ℕ} (u w : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDCT2D (fun i j ↦ u i j - w i j) i' j' = forwardDCT2D u i' j' - forwardDCT2D w i' j' := by
  simp only [forwardDCT2D_apply, sub_mul, Finset.sum_sub_distrib]
private lemma sum3_rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma sum3_unrot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : γ → α → β → ℝ) :
    (∑ c : γ, ∑ a : α, ∑ b : β, g c a b) = ∑ a : α, ∑ b : β, ∑ c : γ, g c a b := by
  exact (sum3_rot _).symm

/-- Slicewise forward 2D DCT-2 along `(x, y)` for each fixed `z`-level `k` on `GridIndex`. -/
noncomputable def forwardDCT2DSlices {Nx Ny Nz : ℕ}
    (z : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz) : ℝ :=
  forwardDCT2D (fun i j ↦ z (i, j, p.2.2)) p.1 p.2.1
theorem forwardDCT2DSlices_def {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ) :
    forwardDCT2DSlices z = fun p ↦ forwardDCT2D (fun i j ↦ z (i, j, p.2.2)) p.1 p.2.1 := by rfl
@[simp, grind =] theorem forwardDCT2DSlices_apply {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) (k : Fin Nz) :
    forwardDCT2DSlices z (i', j', k) = forwardDCT2D (fun i j ↦ z (i, j, k)) i' j' := by rfl
/-- Slicewise backward 2D DCT-2 along `(x, y)` for each fixed `z`-level `k` on `GridIndex`. -/
noncomputable def backwardDCT2DSlices {Nx Ny Nz : ℕ}
    (zHat : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz) : ℝ :=
  backwardDCT2D (fun i' j' ↦ zHat (i', j', p.2.2)) p.1 p.2.1
theorem backwardDCT2DSlices_def {Nx Ny Nz : ℕ} (zHat : GridIndex Nx Ny Nz → ℝ) :
    backwardDCT2DSlices zHat =
      fun p ↦ backwardDCT2D (fun i' j' ↦ zHat (i', j', p.2.2)) p.1 p.2.1 := by rfl
@[simp, grind =] theorem backwardDCT2DSlices_apply {Nx Ny Nz : ℕ} (zHat : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    backwardDCT2DSlices zHat (i, j, k) = backwardDCT2D (fun i' j' ↦ zHat (i', j', k)) i j := by rfl
@[simp] theorem backwardDCT2DSlices_forwardDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (z : GridIndex Nx Ny Nz → ℝ) : backwardDCT2DSlices (forwardDCT2DSlices z) = z := by
  ext ⟨i, j, k⟩; exact congrFun (congrFun (backwardDCT2D_forwardDCT2D (fun a b ↦ z (a, b, k))) i) j
@[simp] theorem forwardDCT2DSlices_backwardDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (zHat : GridIndex Nx Ny Nz → ℝ) : forwardDCT2DSlices (backwardDCT2DSlices zHat) = zHat := by
  ext ⟨i', j', k⟩
  exact congrFun (congrFun (forwardDCT2D_backwardDCT2D (fun a b ↦ zHat (a, b, k))) i') j'
/-- Vertical `z`-fiber accessor `\hat{u}_{i',j',\bullet} : Fin Nz → ℝ` at mode `(i', j')`. -/
def zFiber {Nx Ny Nz : ℕ} (u : GridIndex Nx Ny Nz → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    Fin Nz → ℝ := fun k ↦ u (i', j', k)
theorem zFiber_def {Nx Ny Nz : ℕ} (u : GridIndex Nx Ny Nz → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    zFiber u i' j' = fun k ↦ u (i', j', k) := by rfl
@[simp, grind =] theorem zFiber_apply {Nx Ny Nz : ℕ} (u : GridIndex Nx Ny Nz → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) (k : Fin Nz) : zFiber u i' j' k = u (i', j', k) := by rfl

/-- Spectral representation of `refBilinearStar` under horizontal 2D DCT-2 slices. -/
theorem refBilinearStar_eq_sum_forwardDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearStar ref z q = (4 / ((Nx : ℝ) * (Ny : ℝ))) *
      (ref.κx * (∑ k : Fin Nz, ∑ i' : Fin Nx, ∑ j' : Fin Ny,
          Matrix.neumannLaplacian1DEig Nx i' * dctWeight i'.1 * dctWeight j'.1 *
            forwardDCT2DSlices z (i', j', k) * forwardDCT2DSlices q (i', j', k)) +
       ref.κy * (∑ k : Fin Nz, ∑ i' : Fin Nx, ∑ j' : Fin Ny,
          Matrix.neumannLaplacian1DEig Ny j' * dctWeight i'.1 * dctWeight j'.1 *
            forwardDCT2DSlices z (i', j', k) * forwardDCT2DSlices q (i', j', k)) +
       ref.κz * (∑ k : Fin (Nz - 1), ∑ i' : Fin Nx, ∑ j' : Fin Ny, dctWeight i'.1 * dctWeight j'.1 *
          (forwardDCT2DSlices z (i', j', ⟨k.1 + 1, by omega⟩) -
            forwardDCT2DSlices z (i', j', ⟨k.1, by omega⟩)) *
          (forwardDCT2DSlices q (i', j', ⟨k.1 + 1, by omega⟩) -
            forwardDCT2DSlices q (i', j', ⟨k.1, by omega⟩)))) := by
  simp only [forwardDCT2DSlices_apply]; rw [refBilinearStar_def]
  nth_rw 1 [sum3_rot]; nth_rw 2 [sum3_rot]; nth_rw 3 [sum3_rot]
  simp_rw [fun k : Fin Nz ↦
      sum_diff_x_mul_eq_sum_forwardDCT2D (fun i j ↦ z (i, j, k)) (fun i j ↦ q (i, j, k)),
    fun k : Fin Nz ↦
      sum_diff_y_mul_eq_sum_forwardDCT2D (fun i j ↦ z (i, j, k)) (fun i j ↦ q (i, j, k)),
    fun k : Fin (Nz - 1) ↦ sum_mul_eq_sum_forwardDCT2D
      (fun i j ↦ z (i, j, ⟨k.1 + 1, by omega⟩) - z (i, j, ⟨k.1, by omega⟩))
      (fun i j ↦ q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)), forwardDCT2D_sub]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
/-- Spectral representation of `refBilinearIn` under horizontal 2D DCT-2 slices. -/
theorem refBilinearIn_eq_sum_forwardDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearIn ref z q = if hNz : 0 < Nz then
        2 * ref.κIn * (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
          dctWeight i'.1 * dctWeight j'.1 *
            forwardDCT2DSlices z (i', j', ⟨0, hNz⟩) * forwardDCT2DSlices q (i', j', ⟨0, hNz⟩)
      else 0 := by
  rw [refBilinearIn_def]; split_ifs with hNz <;> [skip; rfl]
  rw [sum_mul_eq_sum_forwardDCT2D (fun i j ↦ z (i, j, ⟨0, hNz⟩)) (fun i j ↦ q (i, j, ⟨0, hNz⟩))]
  simp only [forwardDCT2DSlices_apply]; ring
/-- Spectral representation of `refBilinearOut` under horizontal 2D DCT-2 slices. -/
theorem refBilinearOut_eq_sum_forwardDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearOut ref z q = if hNz : 0 < Nz then
        2 * ref.κOut * (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
          dctWeight i'.1 * dctWeight j'.1 *
            forwardDCT2DSlices z (i', j', ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            forwardDCT2DSlices q (i', j', ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
      else 0 := by
  rw [refBilinearOut_def]; split_ifs with hNz <;> [skip; rfl]
  rw [sum_mul_eq_sum_forwardDCT2D (fun i j ↦ z (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩))
    (fun i j ↦ q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩))]
  simp only [forwardDCT2DSlices_apply]; ring

/-! ### 3. Tridiagonal Fiber Matrices, Block-Diagonalization, and Preconditioner Solver -/

/-- Vertical `z`-direction stiffness and boundary matrix on `Fin Nz` for `ref`. -/
noncomputable def refFiberZMatrix (Nz : ℕ) (ref : HomogeneousReference) :
    Matrix (Fin Nz) (Fin Nz) ℝ := ref.κz • Matrix.neumannLaplacian1D Nz +
    Matrix.diagonal fun k : Fin Nz ↦
      (if k.1 = 0 then 2 * ref.κIn else 0) + (if k.1 + 1 = Nz then 2 * ref.κOut else 0)
theorem refFiberZMatrix_def (Nz : ℕ) (ref : HomogeneousReference) : refFiberZMatrix Nz ref =
    ref.κz • Matrix.neumannLaplacian1D Nz + Matrix.diagonal fun k : Fin Nz ↦
      (if k.1 = 0 then 2 * ref.κIn else 0) + (if k.1 + 1 = Nz then 2 * ref.κOut else 0) := by rfl
/-- Tridiagonal `Nz × Nz` fiber matrix `T_{i',j'}` at horizontal DCT mode `(i', j')`. -/
noncomputable def refTridiagFiber (Nx Ny Nz : ℕ) (ref : HomogeneousReference)
    (i' : Fin Nx) (j' : Fin Ny) : Matrix (Fin Nz) (Fin Nz) ℝ :=
  (Matrix.neumannLaplacian1DEig Nx i' * ref.κx + Matrix.neumannLaplacian1DEig Ny j' * ref.κy) •
    (1 : Matrix (Fin Nz) (Fin Nz) ℝ) + refFiberZMatrix Nz ref
theorem refTridiagFiber_def (Nx Ny Nz : ℕ) (ref : HomogeneousReference)
    (i' : Fin Nx) (j' : Fin Ny) : refTridiagFiber Nx Ny Nz ref i' j' =
      (Matrix.neumannLaplacian1DEig Nx i' * ref.κx + Matrix.neumannLaplacian1DEig Ny j' * ref.κy) •
        (1 : Matrix (Fin Nz) (Fin Nz) ℝ) + refFiberZMatrix Nz ref := by rfl

/-- One-dimensional bilinear form represented by `refFiberZMatrix Nz ref`. -/
theorem dotProduct_refFiberZMatrix_mulVec (Nz : ℕ) (ref : HomogeneousReference)
    (u w : Fin Nz → ℝ) : dotProduct u (refFiberZMatrix Nz ref *ᵥ w) =
      ref.κz * (∑ k : Fin (Nz - 1), (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) *
        (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) +
      (if hNz : 0 < Nz then 2 * ref.κIn * u ⟨0, hNz⟩ * w ⟨0, hNz⟩ +
        2 * ref.κOut * u ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩ *
          w ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩ else 0) := by
  rw [refFiberZMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_neumannLaplacian1D_mulVec_bilinear]; congr 1
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte, mulVec_diagonal, dotProduct]
    have hsplit : ∀ k : Fin Nz, u k * (((if k.1 = 0 then 2 * ref.κIn else 0) +
          (if k.1 + 1 = Nz then 2 * ref.κOut else 0)) * w k) =
        (if k.1 = 0 then 2 * ref.κIn * u k * w k else 0) +
        (if k.1 + 1 = Nz then 2 * ref.κOut * u k * w k else 0) := fun _ ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single ⟨0, hNz⟩]; · simp
      · intro k _ hk; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.sub_add_cancel hNz)).elim
      · intro k _ hk; simp [show k.1 + 1 ≠ Nz from fun h ↦ hk (Fin.ext (by dsimp; omega))]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · have : IsEmpty (Fin Nz) := ⟨fun k ↦ hNz (Nat.zero_lt_of_lt k.isLt)⟩; simp [hNz]

private lemma isTridiagonal_smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTridiagonal) : (c • A).IsTridiagonal := by
  intro i j hij; rw [Matrix.smul_apply, smul_eq_mul, hA i j hij, mul_zero]
private lemma isTridiagonal_neumannLaplacian1D (N : ℕ) :
    (Matrix.neumannLaplacian1D N).IsTridiagonal := by
  intro i j hij; rw [Matrix.neumannLaplacian1D_apply]
  rcases hij with hij | hij <;> split_ifs <;> first | rfl | omega
theorem isTridiagonal_refFiberZMatrix (Nz : ℕ) (ref : HomogeneousReference) :
    (refFiberZMatrix Nz ref).IsTridiagonal := by
  rw [refFiberZMatrix_def]
  exact (isTridiagonal_smul ref.κz (isTridiagonal_neumannLaplacian1D Nz)).add
    (Matrix.isTridiagonal_diagonal _)
/-- Every fiber matrix `refTridiagFiber Nx Ny Nz ref i' j'` is tridiagonal. -/
theorem isTridiagonal_refTridiagFiber (Nx Ny Nz : ℕ) (ref : HomogeneousReference)
    (i' : Fin Nx) (j' : Fin Ny) : (refTridiagFiber Nx Ny Nz ref i' j').IsTridiagonal := by
  rw [refTridiagFiber_def]
  exact (isTridiagonal_smul _ Matrix.isTridiagonal_one).add (isTridiagonal_refFiberZMatrix Nz ref)
/-- Explicit tridiagonal matrix entries of `refTridiagFiber` when `2 ≤ Nz`. -/
theorem refTridiagFiber_apply_of_two_le {Nx Ny Nz : ℕ} (hNz : 2 ≤ Nz)
    (ref : HomogeneousReference) (i' : Fin Nx) (j' : Fin Ny) (k l : Fin Nz) :
    refTridiagFiber Nx Ny Nz ref i' j' k l =
      if k.1 = l.1 then (Matrix.neumannLaplacian1DEig Nx i' * ref.κx +
          Matrix.neumannLaplacian1DEig Ny j' * ref.κy) +
        (if k.1 = 0 then ref.κz + 2 * ref.κIn
         else if k.1 + 1 = Nz then ref.κz + 2 * ref.κOut else 2 * ref.κz)
      else if k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 then -ref.κz else 0 := by
  rw [refTridiagFiber_def, refFiberZMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.neumannLaplacian1D_apply, Fin.ext_iff]
  split_ifs <;> first | omega | ring
theorem isSymm_refFiberZMatrix (Nz : ℕ) (ref : HomogeneousReference) :
    (refFiberZMatrix Nz ref).IsSymm := by
  rw [refFiberZMatrix_def]
  exact ((Matrix.isSymm_neumannLaplacian1D Nz).smul ref.κz).add (isSymm_diagonal _)
/-- Every fiber matrix `refTridiagFiber Nx Ny Nz ref i' j'` is symmetric. -/
theorem isSymm_refTridiagFiber (Nx Ny Nz : ℕ) (ref : HomogeneousReference)
    (i' : Fin Nx) (j' : Fin Ny) : (refTridiagFiber Nx Ny Nz ref i' j').IsSymm := by
  rw [refTridiagFiber_def]; exact (isSymm_one.smul _).add (isSymm_refFiberZMatrix Nz ref)
theorem posDef_refFiberZMatrix (Nz : ℕ) {ref : HomogeneousReference} (href : ref.IsPositive) :
    (refFiberZMatrix Nz ref).PosDef := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨_, _, hz, hIn, hOut⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_refFiberZMatrix Nz ref), fun u hu ↦ ?_⟩
  simp only [star_trivial, dotProduct_refFiberZMatrix_mulVec]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte, mul_assoc (2 * ref.κIn), mul_assoc (2 * ref.κOut), ← sq]
    have hd := mul_nonneg hz.le (Finset.sum_nonneg fun k : Fin (Nz - 1) ↦
      fun _ : k ∈ Finset.univ ↦ sq_nonneg (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩))
    have h2 : 0 ≤ 2 * ref.κIn * u ⟨0, hNz⟩ ^ 2 := by positivity
    have h3 : 0 ≤ 2 * ref.κOut * u ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩ ^ 2 := by positivity
    by_contra hnot
    have hu0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : 2 * ref.κIn * u ⟨0, hNz⟩ ^ 2 = 0)).resolve_left (by positivity))
    have hdiff0 := (mul_eq_zero.mp (by linarith : ref.κz * ∑ k : Fin (Nz - 1),
      (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) ^ 2 = 0)).resolve_left hz.ne'
    apply hu; ext ⟨m, hm⟩; simp only [Pi.zero_apply]
    induction m with
    | zero => exact hu0
    | succ m ih => linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sq_nonneg _).mp hdiff0 ⟨m, by omega⟩ (Finset.mem_univ _)), ih (by omega)]
  · exact (hu (funext fun k ↦ (hNz (Nat.zero_lt_of_lt k.isLt)).elim)).elim
/-- Every fiber matrix `refTridiagFiber` is positive definite when `ref.IsPositive`. -/
theorem posDef_refTridiagFiber (Nx Ny Nz : ℕ) {ref : HomogeneousReference}
    (href : ref.IsPositive) (i' : Fin Nx) (j' : Fin Ny) :
    (refTridiagFiber Nx Ny Nz ref i' j').PosDef := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, _, _, _⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_refTridiagFiber Nx Ny Nz ref i' j'), fun u hu ↦ ?_⟩
  simp only [star_trivial, refTridiagFiber_def, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have := Matrix.neumannLaplacian1DEig_nonneg Nx i'
  have := Matrix.neumannLaplacian1DEig_nonneg Ny j'
  have : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hfib_pos := (posDef_refFiberZMatrix Nz href).dotProduct_mulVec_pos hu
  simp only [star_trivial] at hfib_pos
  linarith [(by positivity : 0 ≤ (Matrix.neumannLaplacian1DEig Nx i' * ref.κx +
    Matrix.neumannLaplacian1DEig Ny j' * ref.κy) * dotProduct u u)]
private lemma mul_sum_xy {Nx Ny : ℕ} (c : ℝ) (f : Fin Nx → Fin Ny → ℝ) :
    c * (∑ i' : Fin Nx, ∑ j' : Fin Ny, f i' j') = ∑ i' : Fin Nx, ∑ j' : Fin Ny, c * f i' j' := by
  simp_rw [Finset.mul_sum]
private lemma add_sum_xy {Nx Ny : ℕ} (f g : Fin Nx → Fin Ny → ℝ) :
    (∑ i' : Fin Nx, ∑ j' : Fin Ny, f i' j') + (∑ i' : Fin Nx, ∑ j' : Fin Ny, g i' j') =
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, (f i' j' + g i' j') := by simp_rw [← Finset.sum_add_distrib]
/-- Fiber-sum representation of `refBilinear` via `refTridiagFiber`. -/
theorem refBilinear_eq_sum_refTridiagFiber {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z q = (4 / ((Nx : ℝ) * (Ny : ℝ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
      dctWeight i'.1 * dctWeight j'.1 * dotProduct
        (refTridiagFiber Nx Ny Nz ref i' j' *ᵥ zFiber (forwardDCT2DSlices z) i' j')
        (zFiber (forwardDCT2DSlices q) i' j') := by
  have hp1 (c : ℝ) (i' : Fin Nx) (j' : Fin Ny) : (∑ k : Fin Nz, c * dctWeight i'.1 *
      dctWeight j'.1 * forwardDCT2DSlices z (i', j', k) * forwardDCT2DSlices q (i', j', k)) =
      (c * dctWeight i'.1 * dctWeight j'.1) * dotProduct (zFiber (forwardDCT2DSlices z) i' j')
        (zFiber (forwardDCT2DSlices q) i' j') := by
    simp only [dotProduct, zFiber_apply, Finset.mul_sum, mul_assoc]
  have hp3 (i' : Fin Nx) (j' : Fin Ny) (a b : Fin (Nz - 1) → ℝ) :
      (∑ k : Fin (Nz - 1), dctWeight i'.1 * dctWeight j'.1 * a k * b k) =
        (dctWeight i'.1 * dctWeight j'.1) * ∑ k : Fin (Nz - 1), a k * b k := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [refBilinear_def, refBilinearStar_eq_sum_forwardDCT2DSlices,
    refBilinearIn_eq_sum_forwardDCT2DSlices, refBilinearOut_eq_sum_forwardDCT2DSlices]
  nth_rw 1 [sum3_unrot]; nth_rw 2 [sum3_unrot]; nth_rw 3 [sum3_unrot]
  simp_rw [fun (i' : Fin Nx) (j' : Fin Ny) ↦ (dotProduct_comm
      (refTridiagFiber Nx Ny Nz ref i' j' *ᵥ zFiber (forwardDCT2DSlices z) i' j') _).trans
      (isSymm_refTridiagFiber Nx Ny Nz ref i' j').dotProduct_mulVec_comm.symm,
    refTridiagFiber_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_refFiberZMatrix_mulVec, hp1, hp3]
  by_cases hNz : 0 < Nz <;>
    simp only [hNz, ↓reduceDIte, zFiber_apply, mul_add, add_zero, mul_sum_xy, add_sum_xy] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Orthonormalized horizontal 2D DCT-2 slice transform on `GridIndex Nx Ny Nz → ℝ`. -/
noncomputable def orthoDCT2DSlices {Nx Ny Nz : ℕ}
    (z : GridIndex Nx Ny Nz → ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  Real.sqrt (4 * dctWeight idx.1.1 * dctWeight idx.2.1.1 / ((Nx : ℝ) * (Ny : ℝ))) *
    forwardDCT2DSlices z idx
theorem orthoDCT2DSlices_def {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ) : orthoDCT2DSlices z =
    fun idx ↦ Real.sqrt (4 * dctWeight idx.1.1 * dctWeight idx.2.1.1 / ((Nx : ℝ) * (Ny : ℝ))) *
      forwardDCT2DSlices z idx := by rfl
@[simp, grind =] theorem orthoDCT2DSlices_apply {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) (k : Fin Nz) : orthoDCT2DSlices z (i', j', k) =
      Real.sqrt (4 * dctWeight i'.1 * dctWeight j'.1 / ((Nx : ℝ) * (Ny : ℝ))) *
        forwardDCT2DSlices z (i', j', k) := by rfl
/-- `orthoDCT2DSlices` equals `(dctTwoMatrix Nx)ᵀ` and `(dctTwoMatrix Ny)ᵀ` on every `z`-slice. -/
theorem orthoDCT2DSlices_eq_dctTwoMatrix_transpose {Nx Ny Nz : ℕ}
    (z : GridIndex Nx Ny Nz → ℝ) (i' : Fin Nx) (j' : Fin Ny) (k : Fin Nz) :
    orthoDCT2DSlices z (i', j', k) = ((Matrix.dctTwoMatrix Nx)ᵀ *ᵥ
      fun i ↦ ((Matrix.dctTwoMatrix Ny)ᵀ *ᵥ fun j ↦ z (i, j, k)) j') i' := by
  rw [orthoDCT2DSlices_apply, forwardDCT2DSlices_apply, forwardDCT2D_eq_iterated_forwardDCT1D,
    dctTwoMatrix_transpose_mulVec_apply, show (fun i : Fin Nx ↦
      ((Matrix.dctTwoMatrix Ny)ᵀ *ᵥ fun j ↦ z (i, j, k)) j') =
      Real.sqrt (2 * dctWeight j'.1 / (Ny : ℝ)) • fun i ↦ forwardDCT1D (fun j ↦ z (i, j, k)) j'
    from funext fun i ↦ dctTwoMatrix_transpose_mulVec_apply (fun j ↦ z (i, j, k)) j',
    forwardDCT1D_smul, Pi.smul_apply, smul_eq_mul,
    show 4 * dctWeight i'.1 * dctWeight j'.1 / ((Nx : ℝ) * (Ny : ℝ)) =
      (2 * dctWeight i'.1 / (Nx : ℝ)) * (2 * dctWeight j'.1 / (Ny : ℝ)) by ring,
    Real.sqrt_mul (two_mul_dctWeight_div_nonneg Nx i'.1)]; ring
private lemma orthoScale_arg_nonneg (Nx Ny a b : ℕ) :
    0 ≤ 4 * dctWeight a * dctWeight b / ((Nx : ℝ) * (Ny : ℝ)) := by
  have := dctWeight_pos a; have := dctWeight_pos b; positivity
private lemma orthoScale_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (a b : ℕ) :
    0 < Real.sqrt (4 * dctWeight a * dctWeight b / ((Nx : ℝ) * (Ny : ℝ))) := by
  have := dctWeight_pos a; have := dctWeight_pos b
  have := Nat.cast_pos (α := ℝ).mpr (NeZero.pos Nx)
  have := Nat.cast_pos (α := ℝ).mpr (NeZero.pos Ny); exact Real.sqrt_pos.mpr (by positivity)
/-- Orthonormal linear equivalence on `GridIndex Nx Ny Nz → ℝ` induced by `orthoDCT2DSlices`. -/
noncomputable def orthoDCT2DEquiv {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] :
    (GridIndex Nx Ny Nz → ℝ) ≃ₗ[ℝ] (GridIndex Nx Ny Nz → ℝ) where
  toFun := orthoDCT2DSlices
  map_add' z₁ z₂ := by ext ⟨i', j', k⟩; simp only [Pi.add_apply, orthoDCT2DSlices_apply,
    forwardDCT2DSlices_apply, forwardDCT2D_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c z := by
    ext ⟨i', j', k⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      orthoDCT2DSlices_apply, forwardDCT2DSlices_apply, forwardDCT2D_eq_iterated_forwardDCT1D]
    rw [show (fun i : Fin Nx ↦ forwardDCT1D (fun j ↦ c * z (i, j, k)) j') =
        c • fun i ↦ forwardDCT1D (fun j ↦ z (i, j, k)) j' from
      funext fun i ↦ congrFun (forwardDCT1D_smul c (fun j ↦ z (i, j, k))) j',
      forwardDCT1D_smul, Pi.smul_apply, smul_eq_mul]; ring
  invFun zTilde := backwardDCT2DSlices fun p ↦
    zTilde p / Real.sqrt (4 * dctWeight p.1.1 * dctWeight p.2.1.1 / ((Nx : ℝ) * (Ny : ℝ)))
  left_inv z := by
    dsimp only; rw [show (fun p : GridIndex Nx Ny Nz ↦ orthoDCT2DSlices z p /
        Real.sqrt (4 * dctWeight p.1.1 * dctWeight p.2.1.1 / ((Nx : ℝ) * (Ny : ℝ)))) =
        forwardDCT2DSlices z from funext fun ⟨i', j', _⟩ ↦ by
      rw [orthoDCT2DSlices_apply]; exact mul_div_cancel_left₀ _ (orthoScale_pos i'.1 j'.1).ne',
      backwardDCT2DSlices_forwardDCT2DSlices]
  right_inv zTilde := by
    ext ⟨i', j', k⟩; dsimp only; rw [orthoDCT2DSlices_apply, forwardDCT2DSlices_backwardDCT2DSlices]
    exact mul_div_cancel₀ _ (orthoScale_pos i'.1 j'.1).ne'
@[simp] theorem orthoDCT2DEquiv_apply {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (z : GridIndex Nx Ny Nz → ℝ) : orthoDCT2DEquiv z = orthoDCT2DSlices z := by rfl
@[simp] theorem orthoDCT2DEquiv_symm_apply {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (zTilde : GridIndex Nx Ny Nz → ℝ) : orthoDCT2DEquiv.symm zTilde = backwardDCT2DSlices fun p ↦
      zTilde p / Real.sqrt (4 * dctWeight p.1.1 * dctWeight p.2.1.1 / ((Nx : ℝ) * (Ny : ℝ))) := by
  rfl
theorem sum_dotProduct_zFiber {Nx Ny Nz : ℕ} (u v : GridIndex Nx Ny Nz → ℝ) :
    (∑ i' : Fin Nx, ∑ j' : Fin Ny, dotProduct (zFiber u i' j') (zFiber v i' j')) =
      dotProduct u v := by simp only [dotProduct, zFiber_apply, Fintype.sum_prod_type]
/-- `orthoDCT2DSlices` preserves the Euclidean inner product `dotProduct` on `GridIndex`. -/
@[simp] theorem dotProduct_orthoDCT2DSlices {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (z q : GridIndex Nx Ny Nz → ℝ) :
    dotProduct (orthoDCT2DSlices z) (orthoDCT2DSlices q) = dotProduct z q := by
  simp only [dotProduct, Fintype.sum_prod_type]; rw [sum3_rot]; conv_rhs => rw [sum3_rot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul_eq_sum_forwardDCT2D (fun i j ↦ z (i, j, k)) (fun i j ↦ q (i, j, k)), mul_sum_xy]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
    rw [orthoDCT2DSlices_apply, orthoDCT2DSlices_apply, forwardDCT2DSlices_apply,
      forwardDCT2DSlices_apply, mul_sqrt_mul_sqrt (orthoScale_arg_nonneg Nx Ny i'.1 j'.1)]; ring
/-- `orthoDCT2DEquiv` is an orthogonal linear transformation preserving `dotProduct`. -/
theorem dotProduct_orthoDCT2DEquiv {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (z q : GridIndex Nx Ny Nz → ℝ) :
    dotProduct (orthoDCT2DEquiv z) (orthoDCT2DEquiv q) = dotProduct z q := by
  exact dotProduct_orthoDCT2DSlices z q
/-- Orthogonal block-diagonalization of `refBilinear` by `orthoDCT2DEquiv`. -/
theorem refBilinear_eq_sum_orthoDCT2DEquiv {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z q = ∑ i' : Fin Nx, ∑ j' : Fin Ny,
      dotProduct (zFiber (orthoDCT2DEquiv z) i' j')
        (refTridiagFiber Nx Ny Nz ref i' j' *ᵥ zFiber (orthoDCT2DEquiv q) i' j') := by
  rw [refBilinear_eq_sum_refTridiagFiber, mul_sum_xy]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hf (u : GridIndex Nx Ny Nz → ℝ) : zFiber (orthoDCT2DEquiv u) i' j' =
      Real.sqrt (4 * dctWeight i'.1 * dctWeight j'.1 / ((Nx : ℝ) * (Ny : ℝ))) •
        zFiber (forwardDCT2DSlices u) i' j' := funext fun _ ↦ orthoDCT2DSlices_apply ..
  rw [hf z, hf q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    (isSymm_refTridiagFiber Nx Ny Nz ref i' j').dotProduct_mulVec_comm,
    dotProduct_comm (zFiber (forwardDCT2DSlices q) i' j'),
    ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (orthoScale_arg_nonneg Nx Ny i'.1 j'.1)]; ring
/-- Three-step DCT-tridiagonal preconditioner solver mapping `r` to `z`. -/
noncomputable def solveRefPreconditioner {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) : GridIndex Nx Ny Nz → ℝ :=
  backwardDCT2DSlices fun p ↦ ((refTridiagFiber Nx Ny Nz ref p.1 p.2.1)⁻¹ *ᵥ
    zFiber (forwardDCT2DSlices r) p.1 p.2.1) p.2.2
theorem solveRefPreconditioner_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) : solveRefPreconditioner ref r =
      backwardDCT2DSlices fun p ↦ ((refTridiagFiber Nx Ny Nz ref p.1 p.2.1)⁻¹ *ᵥ
        zFiber (forwardDCT2DSlices r) p.1 p.2.1) p.2.2 := by rfl
/-- Fiberwise spectral action of `solveRefPreconditioner` on `(x, y)`-transformed residuals. -/
theorem zFiber_forwardDCT2DSlices_solveRefPreconditioner {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    zFiber (forwardDCT2DSlices (solveRefPreconditioner ref r)) i' j' =
      (refTridiagFiber Nx Ny Nz ref i' j')⁻¹ *ᵥ zFiber (forwardDCT2DSlices r) i' j' := by
  rw [solveRefPreconditioner_def, forwardDCT2DSlices_backwardDCT2DSlices]; rfl
private lemma posDef_mulVec_inv {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (v : I → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
private lemma posDef_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (v : I → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
/-- `solveRefPreconditioner` solves `refMatrix Nx Ny Nz ref *ᵥ z = r` when `ref.IsPositive`. -/
theorem refMatrix_mulVec_solveRefPreconditioner {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    {ref : HomogeneousReference} (href : ref.IsPositive) (r : GridIndex Nx Ny Nz → ℝ) :
    refMatrix Nx Ny Nz ref *ᵥ solveRefPreconditioner ref r = r := by
  ext idx; rw [refMatrix_mulVec_apply, refBilinear_eq_sum_refTridiagFiber]
  simp_rw [zFiber_forwardDCT2DSlices_solveRefPreconditioner,
    posDef_mulVec_inv (posDef_refTridiagFiber Nx Ny Nz href _ _)]
  rw [show r idx = dotProduct r (Pi.single idx 1) by rw [dotProduct_single, mul_one],
    ← dotProduct_orthoDCT2DSlices r (Pi.single idx 1),
    ← sum_dotProduct_zFiber (orthoDCT2DSlices r) (orthoDCT2DSlices (Pi.single idx 1)), mul_sum_xy]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
    simp only [dotProduct, zFiber_apply, orthoDCT2DSlices_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_sqrt_mul_sqrt (orthoScale_arg_nonneg Nx Ny i'.1 j'.1)]; ring
/-- `solveRefPreconditioner` equals `(refMatrix Nx Ny Nz ref)⁻¹ *ᵥ r` when `ref.IsPositive`. -/
theorem solveRefPreconditioner_eq_inv_mulVec {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    {ref : HomogeneousReference} (href : ref.IsPositive) (r : GridIndex Nx Ny Nz → ℝ) :
    solveRefPreconditioner ref r = (refMatrix Nx Ny Nz ref)⁻¹ *ᵥ r := by
  conv_rhs => rw [← refMatrix_mulVec_solveRefPreconditioner href r]
  exact (posDef_inv_mulVec (posDef_refMatrix Nx Ny Nz href) _).symm
/-- Exactness specification of the three-step DCT preconditioner solver. -/
theorem solveRefPreconditioner_spec {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    {ref : HomogeneousReference} (href : ref.IsPositive) (r : GridIndex Nx Ny Nz → ℝ) :
    refMatrix Nx Ny Nz ref *ᵥ solveRefPreconditioner ref r = r ∧
      solveRefPreconditioner ref r = (refMatrix Nx Ny Nz ref)⁻¹ *ᵥ r := by
  exact ⟨refMatrix_mulVec_solveRefPreconditioner href r,
    solveRefPreconditioner_eq_inv_mulVec href r⟩
end Papers.arxiv_2404_02433
