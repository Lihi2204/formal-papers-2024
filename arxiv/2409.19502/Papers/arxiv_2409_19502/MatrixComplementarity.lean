module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Agustin Sangay, Alexis
   Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano,
   Eddy Cristiam Miranda Ramos, "Numerical approximation of the insitu combustion model using
   the nonlinear mixed complementarity method", arXiv:2409.19502 (v1),
   https://arxiv.org/abs/2409.19502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Optimization.Complementarity.Copositive

/-!
# Crank–Nicolson Diffusion Matrices and Mixed Complementarity Solvability

This module formalizes under standard Lean axioms the Crank–Nicolson tridiagonal diffusion
matrices, the fuel-balance diagonal matrix, and the nonlinear mixed complementarity problem
(MNCP) framework underlying the spatial-temporal discretization of the one-dimensional in-situ
combustion equations in `arXiv:2409.19502v1`:

1. **Crank–Nicolson diffusion matrices and fuel diagonal matrix**: exact `M × M` matrices
   `diffusionMatrixA`, `diffusionMatrixB`, and `diagTwoMatrix` incorporating the left Dirichlet
   boundary condition and right homogeneous Neumann reflection condition, together with entrywise
   simplification rules, the identity `diffusionMatrixA + diffusionMatrixB = 8 • 1`, invertibility
   of `diagTwoMatrix`, and closed-form row evaluations of `diffusionMatrixA *ᵥ θ` and
   `diffusionMatrixB *ᵥ θ` across left-boundary, interior, and right-boundary nodes.
2. **Diagonal dominance, Varah inverse bound, maximum-node coercivity, discrete minimum principle,
   and nonsingular M-matrix structure**: explicit formulas for `Matrix.offDiagRowSum` and
   `Matrix.rowDomMargin` of `diffusionMatrixA`, uniform margin lower bound `4 ≤ rowDomMargin`,
   strict row diagonal dominance, determinant nonvanishing, invertibility, Varah `ℓ_∞` inverse
   bound `‖A⁻¹ *ᵥ y‖ ≤ 4⁻¹ * ‖y‖`, maximizing-coordinate coercivity `4 * θ i_max ≤ (A *ᵥ θ) i_max`,
   discrete nonnegativity and strict positivity principles, and `IsZMatrix`, `IsPMatrix`, and
   `IsNonsingularMMatrix` properties.
3. **Nonlinear mixed complementarity problems and bounded-perturbation solvability**: the coupled
   complementarity predicate `IsMNCPSolution`, equivalence with `Complementarity.IsNCPSolution`,
   Stampacchia variational inequalities, and projected fixed-point equations, Schur elimination of
   the equality block `Q(θ, η) = 0`, a priori `ℓ_∞` upper bound `θ i ≤ C / 4`, compactness of the
   solution set, and existence of solutions for `diffusionMatrixA`-governed NCP and MNCP operators
   with continuous, lower-bounded nonlinear reaction-convection perturbations on the nonnegative
   orthant.

## Main declarations

- `Papers.arxiv_2409_19502.diffusionMatrixA`, `Papers.arxiv_2409_19502.diffusionMatrixB`,
  `Papers.arxiv_2409_19502.diagTwoMatrix`.
- `Papers.arxiv_2409_19502.diffusionMatrixA_add_diffusionMatrixB`,
  `Papers.arxiv_2409_19502.diffusionMatrixB_eq_diffusionMatrixA_neg`,
  `Papers.arxiv_2409_19502.diagTwoMatrix_mulVec`,
  `Papers.arxiv_2409_19502.isUnit_diagTwoMatrix`,
  `Papers.arxiv_2409_19502.diffusionMatrixA_mulVec_of_val_eq_zero`,
  `Papers.arxiv_2409_19502.diffusionMatrixA_mulVec_of_interior`,
  `Papers.arxiv_2409_19502.diffusionMatrixA_mulVec_of_val_add_one_eq`,
  `Papers.arxiv_2409_19502.diffusionMatrixB_mulVec_of_val_eq_zero`,
  `Papers.arxiv_2409_19502.diffusionMatrixB_mulVec_of_interior`,
  `Papers.arxiv_2409_19502.diffusionMatrixB_mulVec_of_val_add_one_eq`.
- `Papers.arxiv_2409_19502.isZMatrix_diffusionMatrixA`,
  `Papers.arxiv_2409_19502.offDiagRowSum_diffusionMatrixA_of_val_eq_zero`,
  `Papers.arxiv_2409_19502.offDiagRowSum_diffusionMatrixA_of_pos`,
  `Papers.arxiv_2409_19502.rowDomMargin_diffusionMatrixA_of_val_eq_zero`,
  `Papers.arxiv_2409_19502.rowDomMargin_diffusionMatrixA_of_pos`,
  `Papers.arxiv_2409_19502.four_le_rowDomMargin_diffusionMatrixA`,
  `Papers.arxiv_2409_19502.isStrictlyRowDiagDominant_diffusionMatrixA`,
  `Papers.arxiv_2409_19502.det_diffusionMatrixA_ne_zero`,
  `Papers.arxiv_2409_19502.isUnit_diffusionMatrixA`,
  `Papers.arxiv_2409_19502.mulVec_diffusionMatrixA_bijective`,
  `Papers.arxiv_2409_19502.norm_inv_diffusionMatrixA_mulVec_le`,
  `Papers.arxiv_2409_19502.four_mul_le_diffusionMatrixA_mulVec_of_max`,
  `Papers.arxiv_2409_19502.nonneg_of_diffusionMatrixA_mulVec_nonneg`,
  `Papers.arxiv_2409_19502.pos_of_diffusionMatrixA_mulVec_pos`,
  `Papers.arxiv_2409_19502.isPMatrix_diffusionMatrixA`,
  `Papers.arxiv_2409_19502.isNonsingularMMatrix_diffusionMatrixA`.
- `Papers.arxiv_2409_19502.IsMNCPSolution`,
  `Papers.arxiv_2409_19502.isMNCPSolution_iff_isNCPSolution`,
  `Papers.arxiv_2409_19502.isMNCPSolution_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2409_19502.isMNCPSolution_iff_max_smul_eq`,
  `Papers.arxiv_2409_19502.isMNCPSolution_iff_reduced_isNCPSolution`,
  `Papers.arxiv_2409_19502.le_div_four_of_isNCPSolution_diffusionMatrixA_add`,
  `Papers.arxiv_2409_19502.exists_isNCPSolution_diffusionMatrixA_add`,
  `Papers.arxiv_2409_19502.isCompact_ncpSolutionSet_diffusionMatrixA_add`,
  `Papers.arxiv_2409_19502.le_div_four_of_isMNCPSolution_diffusionMatrixA_add`,
  `Papers.arxiv_2409_19502.exists_isMNCPSolution_diffusionMatrixA_add`.

## Source correspondence

Corresponds to `articlecomplehiper.tex` (`arXiv:2409.19502v1`),
Section 3 ("Description of the FDA-MNCP method for the simple in-situ combustion model"):
- Equations `\label{discrete-F ensitu}`,
  `\label{A ensitu}`: `diffusionMatrixA`, entry lemmas, row-evaluation formulas
  `diffusionMatrixA_mulVec_*`, and diagonal-dominance / M-matrix analysis
  (`isZMatrix_diffusionMatrixA`, `four_le_rowDomMargin_diffusionMatrixA`,
  `isStrictlyRowDiagDominant_diffusionMatrixA`, `norm_inv_diffusionMatrixA_mulVec_le`,
  `four_mul_le_diffusionMatrixA_mulVec_of_max`, `nonneg_of_diffusionMatrixA_mulVec_nonneg`,
  `pos_of_diffusionMatrixA_mulVec_pos`, `isPMatrix_diffusionMatrixA`,
  `isNonsingularMMatrix_diffusionMatrixA`).
- Equations `\label{B ensitu}`: `diffusionMatrixB`, `diffusionMatrixB_eq_diffusionMatrixA_neg`,
  `diffusionMatrixA_add_diffusionMatrixB`, and `diffusionMatrixB_mulVec_*`.
- Equations `\label{discrete-Q ensitu}`, `\label{diag2}`:
  `diagTwoMatrix`, `diagTwoMatrix_mulVec`, `det_diagTwoMatrix`, `isUnit_diagTwoMatrix`,
  `inv_diagTwoMatrix`.
- Equations `\label{Fdiscre ensitu}`, and Algorithm `\label{implementaofda-mncp para insitu}`:
  `IsMNCPSolution`, `isMNCPSolution_iff_isNCPSolution`,
  `isMNCPSolution_iff_isVariationalInequalitySol`, `isMNCPSolution_iff_max_smul_eq`,
  `isMNCPSolution_iff_reduced_isNCPSolution`, `le_div_four_of_isNCPSolution_diffusionMatrixA_add`,
  `exists_isNCPSolution_diffusionMatrixA_add`, `isCompact_ncpSolutionSet_diffusionMatrixA_add`,
  `le_div_four_of_isMNCPSolution_diffusionMatrixA_add`,
  `exists_isMNCPSolution_diffusionMatrixA_add`, and `exists_threeByThree_mncp_witness`.

## Formalization notes

See `Papers/arxiv_2409_19502/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2409_19502

/-! ### 1. Crank–Nicolson diffusion matrices `A`, `B` and diagonal matrix `Diag(2)` -/

/-- Implicit Crank–Nicolson spatial diffusion matrix `A` of size `M × M` with diagonal entry
`4 + 4 * μ * H`, superdiagonal entry `-2 * μ * H`, interior subdiagonal entry `-2 * μ * H`, and
Neumann-reflected last-row subdiagonal entry `-4 * μ * H`. -/
def diffusionMatrixA (M : ℕ) (μ H : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 4 + 4 * μ * H
    else if j.1 = i.1 + 1 then -2 * μ * H
    else if i.1 = j.1 + 1 then
      if i.1 + 1 = M then -4 * μ * H else -2 * μ * H
    else 0

/-- Definitional expansion of `diffusionMatrixA`. -/
theorem diffusionMatrixA_def (M : ℕ) (μ H : ℝ) :
    diffusionMatrixA M μ H = Matrix.of fun i j ↦
      if i.1 = j.1 then 4 + 4 * μ * H
      else if j.1 = i.1 + 1 then -2 * μ * H
      else if i.1 = j.1 + 1 then
        if i.1 + 1 = M then -4 * μ * H else -2 * μ * H
      else 0 := rfl

/-- Entrywise formula for `diffusionMatrixA`. -/
theorem diffusionMatrixA_apply (M : ℕ) (μ H : ℝ) (i j : Fin M) :
    diffusionMatrixA M μ H i j =
      if i.1 = j.1 then 4 + 4 * μ * H
      else if j.1 = i.1 + 1 then -2 * μ * H
      else if i.1 = j.1 + 1 then
        if i.1 + 1 = M then -4 * μ * H else -2 * μ * H
      else 0 := rfl

/-- Diagonal entry of `diffusionMatrixA`. -/
@[simp, grind =]
theorem diffusionMatrixA_diag (M : ℕ) (μ H : ℝ) (i : Fin M) :
    diffusionMatrixA M μ H i i = 4 + 4 * μ * H := by
  simp [diffusionMatrixA_apply]

/-- Superdiagonal entry (`j.1 = i.1 + 1`) of `diffusionMatrixA`. -/
@[simp, grind =]
theorem diffusionMatrixA_superdiag {M : ℕ} (μ H : ℝ) {i j : Fin M} (hj : j.1 = i.1 + 1) :
    diffusionMatrixA M μ H i j = -2 * μ * H := by
  have hij : i.1 ≠ j.1 := by omega
  rw [diffusionMatrixA_apply, ite_eq_right hij, ite_eq_left hj]

/-- Interior subdiagonal entry (`i.1 = j.1 + 1` and `i.1 + 1 < M`) of `diffusionMatrixA`. -/
@[grind =]
theorem diffusionMatrixA_subdiag_interior {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hi : i.1 = j.1 + 1) (hlt : i.1 + 1 < M) :
    diffusionMatrixA M μ H i j = -2 * μ * H := by
  have hij : i.1 ≠ j.1 := by omega
  have hsup : j.1 ≠ i.1 + 1 := by omega
  rw [diffusionMatrixA_apply, ite_eq_right hij, ite_eq_right hsup, ite_eq_left hi,
    ite_eq_right hlt.ne]

/-- Right-boundary Neumann subdiagonal entry (`i.1 = j.1 + 1` and `i.1 + 1 = M`) of
`diffusionMatrixA`. -/
@[grind =]
theorem diffusionMatrixA_subdiag_last {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hi : i.1 = j.1 + 1) (hlast : i.1 + 1 = M) :
    diffusionMatrixA M μ H i j = -4 * μ * H := by
  have hij : i.1 ≠ j.1 := by omega
  have hsup : j.1 ≠ i.1 + 1 := by omega
  rw [diffusionMatrixA_apply, ite_eq_right hij, ite_eq_right hsup, ite_eq_left hi,
    ite_eq_left hlast]

/-- Off-tridiagonal entries of `diffusionMatrixA` vanish. -/
@[simp, grind =]
theorem diffusionMatrixA_off_tridiag {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hij : i ≠ j) (hsup : j.1 ≠ i.1 + 1) (hsub : i.1 ≠ j.1 + 1) :
    diffusionMatrixA M μ H i j = 0 := by
  rw [diffusionMatrixA_apply, ite_eq_right (Fin.val_ne_of_ne hij), ite_eq_right hsup,
    ite_eq_right hsub]

/-- Explicit Crank–Nicolson spatial diffusion matrix `B` of size `M × M` with diagonal entry
`4 - 4 * μ * H`, superdiagonal entry `2 * μ * H`, interior subdiagonal entry `2 * μ * H`, and
Neumann-reflected last-row subdiagonal entry `4 * μ * H`. -/
def diffusionMatrixB (M : ℕ) (μ H : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 4 - 4 * μ * H
    else if j.1 = i.1 + 1 then 2 * μ * H
    else if i.1 = j.1 + 1 then
      if i.1 + 1 = M then 4 * μ * H else 2 * μ * H
    else 0

/-- Definitional expansion of `diffusionMatrixB`. -/
theorem diffusionMatrixB_def (M : ℕ) (μ H : ℝ) :
    diffusionMatrixB M μ H = Matrix.of fun i j ↦
      if i.1 = j.1 then 4 - 4 * μ * H
      else if j.1 = i.1 + 1 then 2 * μ * H
      else if i.1 = j.1 + 1 then
        if i.1 + 1 = M then 4 * μ * H else 2 * μ * H
      else 0 := rfl

/-- Entrywise formula for `diffusionMatrixB`. -/
theorem diffusionMatrixB_apply (M : ℕ) (μ H : ℝ) (i j : Fin M) :
    diffusionMatrixB M μ H i j =
      if i.1 = j.1 then 4 - 4 * μ * H
      else if j.1 = i.1 + 1 then 2 * μ * H
      else if i.1 = j.1 + 1 then
        if i.1 + 1 = M then 4 * μ * H else 2 * μ * H
      else 0 := rfl

/-- `diffusionMatrixB M μ H` equals `diffusionMatrixA M (-μ) H`. -/
theorem diffusionMatrixB_eq_diffusionMatrixA_neg (M : ℕ) (μ H : ℝ) :
    diffusionMatrixB M μ H = diffusionMatrixA M (-μ) H := by
  ext i j
  simp only [diffusionMatrixB_apply, diffusionMatrixA_apply]
  split_ifs <;> ring

/-- Diagonal entry of `diffusionMatrixB`. -/
@[simp, grind =]
theorem diffusionMatrixB_diag (M : ℕ) (μ H : ℝ) (i : Fin M) :
    diffusionMatrixB M μ H i i = 4 - 4 * μ * H := by
  simp [diffusionMatrixB_apply]

/-- Superdiagonal entry (`j.1 = i.1 + 1`) of `diffusionMatrixB`. -/
@[simp, grind =]
theorem diffusionMatrixB_superdiag {M : ℕ} (μ H : ℝ) {i j : Fin M} (hj : j.1 = i.1 + 1) :
    diffusionMatrixB M μ H i j = 2 * μ * H := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg, diffusionMatrixA_superdiag (-μ) H hj]
  ring

/-- Interior subdiagonal entry (`i.1 = j.1 + 1` and `i.1 + 1 < M`) of `diffusionMatrixB`. -/
@[grind =]
theorem diffusionMatrixB_subdiag_interior {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hi : i.1 = j.1 + 1) (hlt : i.1 + 1 < M) :
    diffusionMatrixB M μ H i j = 2 * μ * H := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg, diffusionMatrixA_subdiag_interior (-μ) H hi hlt]
  ring

/-- Right-boundary Neumann subdiagonal entry (`i.1 = j.1 + 1` and `i.1 + 1 = M`) of
`diffusionMatrixB`. -/
@[grind =]
theorem diffusionMatrixB_subdiag_last {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hi : i.1 = j.1 + 1) (hlast : i.1 + 1 = M) :
    diffusionMatrixB M μ H i j = 4 * μ * H := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg, diffusionMatrixA_subdiag_last (-μ) H hi hlast]
  ring

/-- Off-tridiagonal entries of `diffusionMatrixB` vanish. -/
@[simp, grind =]
theorem diffusionMatrixB_off_tridiag {M : ℕ} (μ H : ℝ) {i j : Fin M}
    (hij : i ≠ j) (hsup : j.1 ≠ i.1 + 1) (hsub : i.1 ≠ j.1 + 1) :
    diffusionMatrixB M μ H i j = 0 := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg,
    diffusionMatrixA_off_tridiag (-μ) H hij hsup hsub]

/-- Crank–Nicolson splitting identity `A + B = 8 • 1`. -/
theorem diffusionMatrixA_add_diffusionMatrixB (M : ℕ) (μ H : ℝ) :
    diffusionMatrixA M μ H + diffusionMatrixB M μ H = (8 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, diffusionMatrixA_diag, diffusionMatrixB_diag, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    ring
  · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [Matrix.add_apply, diffusionMatrixA_apply, diffusionMatrixB_apply, hval, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    split_ifs <;> ring

/-- The `M × M` fuel-balance diagonal matrix `Diag(2)` with constant diagonal `2`. -/
def diagTwoMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun _ ↦ (2 : ℝ)

/-- Definitional expansion of `diagTwoMatrix`. -/
theorem diagTwoMatrix_def (M : ℕ) :
    diagTwoMatrix M = Matrix.diagonal fun _ ↦ (2 : ℝ) := rfl

/-- Diagonal entry of `diagTwoMatrix`. -/
@[simp, grind =]
theorem diagTwoMatrix_diag {M : ℕ} (i : Fin M) :
    diagTwoMatrix M i i = 2 := by
  simp [diagTwoMatrix_def]

/-- Off-diagonal entry of `diagTwoMatrix`. -/
@[simp, grind =]
theorem diagTwoMatrix_offDiag {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    diagTwoMatrix M i j = 0 := by
  simp [diagTwoMatrix_def, hij]

/-- Matrix-vector action of `diagTwoMatrix` scales vectors by `2`. -/
@[simp, grind =]
theorem diagTwoMatrix_mulVec (M : ℕ) (v : Fin M → ℝ) :
    diagTwoMatrix M *ᵥ v = (2 : ℝ) • v := by
  ext i
  simp [diagTwoMatrix_def]

/-- Determinant of `diagTwoMatrix M` equals `2 ^ M`. -/
theorem det_diagTwoMatrix (M : ℕ) :
    (diagTwoMatrix M).det = (2 : ℝ) ^ M := by
  simp [diagTwoMatrix_def]

/-- `diagTwoMatrix M` is an invertible matrix for every `M : ℕ`. -/
theorem isUnit_diagTwoMatrix (M : ℕ) :
    IsUnit (diagTwoMatrix M) := by
  rw [(diagTwoMatrix M).isUnit_iff_isUnit_det, det_diagTwoMatrix]
  exact (pow_ne_zero M two_ne_zero).isUnit

/-- Explicit inverse of `diagTwoMatrix M` as `Matrix.diagonal (fun _ ↦ 2⁻¹)`. -/
theorem inv_diagTwoMatrix (M : ℕ) :
    (diagTwoMatrix M)⁻¹ = Matrix.diagonal fun _ ↦ (2⁻¹ : ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagTwoMatrix_def]
  · simp [diagTwoMatrix_def, hij]

/-- First-row (`i.1 = 0`) evaluation of `diffusionMatrixA M μ H *ᵥ θ` for `2 ≤ M`. -/
theorem diffusionMatrixA_mulVec_of_val_eq_zero {M : ℕ} (hM : 2 ≤ M) (μ H : ℝ)
    (θ : Fin M → ℝ) {i : Fin M} (hi : i.1 = 0) :
    (diffusionMatrixA M μ H *ᵥ θ) i =
      (4 + 4 * μ * H) * θ i - 2 * μ * H * θ ⟨1, by omega⟩ := by
  let j₁ : Fin M := ⟨1, by omega⟩
  have hij₁ : i ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({i, j₁} : Finset (Fin M)))]
  · rw [Finset.sum_pair hij₁, diffusionMatrixA_diag,
      diffusionMatrixA_superdiag μ H (by dsimp [j₁]; omega)]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hij : i ≠ j := Ne.symm hj.1
    have hsup : j.1 ≠ i.1 + 1 := fun h ↦ hj.2 (Fin.ext (by dsimp [j₁]; omega))
    have hsub : i.1 ≠ j.1 + 1 := by omega
    rw [diffusionMatrixA_off_tridiag μ H hij hsup hsub, zero_mul]

/-- Interior-row (`0 < i.1` and `i.1 + 1 < M`) evaluation of `diffusionMatrixA M μ H *ᵥ θ`. -/
theorem diffusionMatrixA_mulVec_of_interior {M : ℕ} (μ H : ℝ) (θ : Fin M → ℝ) {i : Fin M}
    (hi₀ : 0 < i.1) (hiM : i.1 + 1 < M) :
    (diffusionMatrixA M μ H *ᵥ θ) i =
      -2 * μ * H * θ ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ i -
        2 * μ * H * θ ⟨i.1 + 1, by omega⟩ := by
  let jPrev : Fin M := ⟨i.1 - 1, by omega⟩
  let jNext : Fin M := ⟨i.1 + 1, by omega⟩
  have hPi : jPrev ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jPrev] at hv; omega
  have hPN : jPrev ≠ jNext := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [jPrev, jNext] at hv; omega
  have hiN : i ≠ jNext := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jNext] at hv; omega
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({jPrev, i, jNext} : Finset (Fin M)))]
  · rw [Finset.sum_insert (by simp [hPi, hPN]), Finset.sum_pair hiN,
      diffusionMatrixA_subdiag_interior μ H (by dsimp [jPrev]; omega) hiM,
      diffusionMatrixA_diag, diffusionMatrixA_superdiag μ H (by dsimp [jNext])]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hij : i ≠ j := Ne.symm hj.2.1
    have hsup : j.1 ≠ i.1 + 1 := fun h ↦ hj.2.2 (Fin.ext (by dsimp [jNext]; omega))
    have hsub : i.1 ≠ j.1 + 1 := fun h ↦ hj.1 (Fin.ext (by dsimp [jPrev]; omega))
    rw [diffusionMatrixA_off_tridiag μ H hij hsup hsub, zero_mul]

/-- Last-row (`i.1 + 1 = M`) evaluation of `diffusionMatrixA M μ H *ᵥ θ` for `2 ≤ M`. -/
theorem diffusionMatrixA_mulVec_of_val_add_one_eq {M : ℕ} (hM : 2 ≤ M) (μ H : ℝ)
    (θ : Fin M → ℝ) {i : Fin M} (hiM : i.1 + 1 = M) :
    (diffusionMatrixA M μ H *ᵥ θ) i =
      -4 * μ * H * θ ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ i := by
  let jPrev : Fin M := ⟨i.1 - 1, by omega⟩
  have hPi : jPrev ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jPrev] at hv; omega
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({jPrev, i} : Finset (Fin M)))]
  · rw [Finset.sum_pair hPi,
      diffusionMatrixA_subdiag_last μ H (by dsimp [jPrev]; omega) hiM, diffusionMatrixA_diag]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hij : i ≠ j := Ne.symm hj.2
    have hsup : j.1 ≠ i.1 + 1 := by have hjlt := j.2; omega
    have hsub : i.1 ≠ j.1 + 1 := fun h ↦ hj.1 (Fin.ext (by dsimp [jPrev]; omega))
    rw [diffusionMatrixA_off_tridiag μ H hij hsup hsub, zero_mul]

/-- First-row (`i.1 = 0`) evaluation of `diffusionMatrixB M μ H *ᵥ θ` for `2 ≤ M`. -/
theorem diffusionMatrixB_mulVec_of_val_eq_zero {M : ℕ} (hM : 2 ≤ M) (μ H : ℝ)
    (θ : Fin M → ℝ) {i : Fin M} (hi : i.1 = 0) :
    (diffusionMatrixB M μ H *ᵥ θ) i =
      (4 - 4 * μ * H) * θ i + 2 * μ * H * θ ⟨1, by omega⟩ := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg,
    diffusionMatrixA_mulVec_of_val_eq_zero hM (-μ) H θ hi]
  ring

/-- Interior-row (`0 < i.1` and `i.1 + 1 < M`) evaluation of `diffusionMatrixB M μ H *ᵥ θ`. -/
theorem diffusionMatrixB_mulVec_of_interior {M : ℕ} (μ H : ℝ) (θ : Fin M → ℝ) {i : Fin M}
    (hi₀ : 0 < i.1) (hiM : i.1 + 1 < M) :
    (diffusionMatrixB M μ H *ᵥ θ) i =
      2 * μ * H * θ ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ i +
        2 * μ * H * θ ⟨i.1 + 1, by omega⟩ := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg,
    diffusionMatrixA_mulVec_of_interior (-μ) H θ hi₀ hiM]
  ring

/-- Last-row (`i.1 + 1 = M`) evaluation of `diffusionMatrixB M μ H *ᵥ θ` for `2 ≤ M`. -/
theorem diffusionMatrixB_mulVec_of_val_add_one_eq {M : ℕ} (hM : 2 ≤ M) (μ H : ℝ)
    (θ : Fin M → ℝ) {i : Fin M} (hiM : i.1 + 1 = M) :
    (diffusionMatrixB M μ H *ᵥ θ) i =
      4 * μ * H * θ ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ i := by
  rw [diffusionMatrixB_eq_diffusionMatrixA_neg,
    diffusionMatrixA_mulVec_of_val_add_one_eq hM (-μ) H θ hiM]
  ring

/-! ### 2. Diagonal dominance, Varah bound, minimum principle, and M-matrix structure -/

/-- Whenever `0 ≤ μ * H`, `diffusionMatrixA M μ H` has nonpositive off-diagonal entries
(`Matrix.IsZMatrix`). -/
theorem isZMatrix_diffusionMatrixA {M : ℕ} {μ H : ℝ} (hμH : 0 ≤ μ * H) :
    (diffusionMatrixA M μ H).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  simp only [diffusionMatrixA_apply, hval, ↓reduceIte]
  split_ifs <;> linarith

private lemma offDiagRowSum_diffusionMatrixA_eq_sub_mulVec_ones {M : ℕ} {μ H : ℝ}
    (hμH : 0 ≤ μ * H) (i : Fin M) :
    (diffusionMatrixA M μ H).offDiagRowSum i =
      (4 + 4 * μ * H) - (diffusionMatrixA M μ H *ᵥ fun _ ↦ (1 : ℝ)) i := by
  have hZ := isZMatrix_diffusionMatrixA (M := M) hμH
  have hones : (diffusionMatrixA M μ H *ᵥ fun _ ↦ (1 : ℝ)) i =
      (4 + 4 * μ * H) + ∑ j ∈ Finset.univ.erase i, diffusionMatrixA M μ H i j := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ diffusionMatrixA M μ H i j)
      (Finset.mem_univ i), diffusionMatrixA_diag]
  have habs : (diffusionMatrixA M μ H).offDiagRowSum i =
      -∑ j ∈ Finset.univ.erase i, diffusionMatrixA M μ H i j := by
    rw [Matrix.offDiagRowSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos hij)]
  linarith

private lemma rowDomMargin_diffusionMatrixA_eq_mulVec_ones {M : ℕ} {μ H : ℝ}
    (hμH : 0 ≤ μ * H) (i : Fin M) :
    (diffusionMatrixA M μ H).rowDomMargin i =
      (diffusionMatrixA M μ H *ᵥ fun _ ↦ (1 : ℝ)) i := by
  have hpos : 0 < 4 + 4 * μ * H := by linarith
  rw [Matrix.rowDomMargin_def, diffusionMatrixA_diag, Real.norm_eq_abs, abs_of_pos hpos,
    offDiagRowSum_diffusionMatrixA_eq_sub_mulVec_ones hμH i]
  ring

/-- Off-diagonal `ℓ₁` row sum of `diffusionMatrixA M μ H` at row `0` equals `2 * μ * H`. -/
theorem offDiagRowSum_diffusionMatrixA_of_val_eq_zero {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {i : Fin M} (hi : i.1 = 0) :
    (diffusionMatrixA M μ H).offDiagRowSum i = 2 * μ * H := by
  rw [offDiagRowSum_diffusionMatrixA_eq_sub_mulVec_ones hμH i,
    diffusionMatrixA_mulVec_of_val_eq_zero hM μ H (fun _ ↦ 1) hi]
  ring

/-- Off-diagonal `ℓ₁` row sum of `diffusionMatrixA M μ H` at every row `0 < i.1` equals
`4 * μ * H`. -/
theorem offDiagRowSum_diffusionMatrixA_of_pos {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {i : Fin M} (hi : 0 < i.1) :
    (diffusionMatrixA M μ H).offDiagRowSum i = 4 * μ * H := by
  rw [offDiagRowSum_diffusionMatrixA_eq_sub_mulVec_ones hμH i]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
  · rw [diffusionMatrixA_mulVec_of_interior μ H (fun _ ↦ 1) hi hlt]; ring
  · rw [diffusionMatrixA_mulVec_of_val_add_one_eq hM μ H (fun _ ↦ 1) heq]; ring

/-- Row diagonal-dominance margin of `diffusionMatrixA M μ H` at row `0` equals
`4 + 2 * μ * H`. -/
theorem rowDomMargin_diffusionMatrixA_of_val_eq_zero {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {i : Fin M} (hi : i.1 = 0) :
    (diffusionMatrixA M μ H).rowDomMargin i = 4 + 2 * μ * H := by
  rw [rowDomMargin_diffusionMatrixA_eq_mulVec_ones hμH i,
    diffusionMatrixA_mulVec_of_val_eq_zero hM μ H (fun _ ↦ 1) hi]
  ring

/-- Row diagonal-dominance margin of `diffusionMatrixA M μ H` at every row `0 < i.1` equals `4`. -/
theorem rowDomMargin_diffusionMatrixA_of_pos {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {i : Fin M} (hi : 0 < i.1) :
    (diffusionMatrixA M μ H).rowDomMargin i = 4 := by
  rw [rowDomMargin_diffusionMatrixA_eq_mulVec_ones hμH i]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
  · rw [diffusionMatrixA_mulVec_of_interior μ H (fun _ ↦ 1) hi hlt]; ring
  · rw [diffusionMatrixA_mulVec_of_val_add_one_eq hM μ H (fun _ ↦ 1) heq]; ring

/-- Every row diagonal-dominance margin of `diffusionMatrixA M μ H` is at least `4` for `2 ≤ M`
and `0 ≤ μ * H`. -/
theorem four_le_rowDomMargin_diffusionMatrixA {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) (i : Fin M) :
    4 ≤ (diffusionMatrixA M μ H).rowDomMargin i := by
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · rw [rowDomMargin_diffusionMatrixA_of_val_eq_zero hM hμH hi]; linarith
  · rw [rowDomMargin_diffusionMatrixA_of_pos hM hμH hi]

/-- `diffusionMatrixA M μ H` is strictly row diagonally dominant whenever `2 ≤ M` and
`0 ≤ μ * H`. -/
theorem isStrictlyRowDiagDominant_diffusionMatrixA {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    (diffusionMatrixA M μ H).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 4)
    (four_le_rowDomMargin_diffusionMatrixA hM hμH)

/-- `diffusionMatrixA M μ H` has nonzero determinant whenever `2 ≤ M` and `0 ≤ μ * H`. -/
theorem det_diffusionMatrixA_ne_zero {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    (diffusionMatrixA M μ H).det ≠ 0 :=
  (isStrictlyRowDiagDominant_diffusionMatrixA hM hμH).det_ne_zero

/-- `diffusionMatrixA M μ H` is a unit in `Matrix (Fin M) (Fin M) ℝ` whenever `2 ≤ M` and
`0 ≤ μ * H`. -/
theorem isUnit_diffusionMatrixA {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    IsUnit (diffusionMatrixA M μ H) :=
  (isStrictlyRowDiagDominant_diffusionMatrixA hM hμH).isUnit

/-- Linear map `(diffusionMatrixA M μ H).mulVec` is bijective whenever `2 ≤ M` and `0 ≤ μ * H`. -/
theorem mulVec_diffusionMatrixA_bijective {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    Function.Bijective (diffusionMatrixA M μ H).mulVec :=
  (isStrictlyRowDiagDominant_diffusionMatrixA hM hμH).mulVec_bijective

/-- **Varah `ℓ_∞` inverse stability bound** for `diffusionMatrixA`: for `2 ≤ M`, `0 ≤ μ * H`, and
any right-hand side `y : Fin M → ℝ`, `‖(diffusionMatrixA M μ H)⁻¹ *ᵥ y‖ ≤ 4⁻¹ * ‖y‖`. -/
theorem norm_inv_diffusionMatrixA_mulVec_le {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) (y : Fin M → ℝ) :
    ‖(diffusionMatrixA M μ H)⁻¹ *ᵥ y‖ ≤ 4⁻¹ * ‖y‖ :=
  Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 4)
    (four_le_rowDomMargin_diffusionMatrixA hM hμH) y

/-- **Coercivity at a maximizing coordinate**: if `2 ≤ M`, `0 ≤ μ * H`, `0 ≤ θ i_max`, and `i_max`
maximizes `θ` over `Fin M`, then `4 * θ i_max ≤ (diffusionMatrixA M μ H *ᵥ θ) i_max`. -/
theorem four_mul_le_diffusionMatrixA_mulVec_of_max {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {θ : Fin M → ℝ} {i_max : Fin M}
    (hθ₀ : 0 ≤ θ i_max) (hmax : ∀ j : Fin M, θ j ≤ θ i_max) :
    4 * θ i_max ≤ (diffusionMatrixA M μ H *ᵥ θ) i_max := by
  rcases Nat.eq_zero_or_pos i_max.1 with hi | hi
  · rw [diffusionMatrixA_mulVec_of_val_eq_zero hM μ H θ hi]
    nlinarith [hmax ⟨1, by omega⟩]
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i_max.2) with hlt | heq
    · rw [diffusionMatrixA_mulVec_of_interior μ H θ hi hlt]
      nlinarith [hmax ⟨i_max.1 - 1, by omega⟩, hmax ⟨i_max.1 + 1, by omega⟩]
    · rw [diffusionMatrixA_mulVec_of_val_add_one_eq hM μ H θ heq]
      nlinarith [hmax ⟨i_max.1 - 1, by omega⟩]

/-- **Discrete minimum / inverse-positivity principle** (nonnegative form): if `2 ≤ M`,
`0 ≤ μ * H`, and `diffusionMatrixA M μ H *ᵥ x` is componentwise nonnegative, then `x` is
componentwise nonnegative. -/
theorem nonneg_of_diffusionMatrixA_mulVec_nonneg {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {x : Fin M → ℝ}
    (hx : ∀ i : Fin M, 0 ≤ (diffusionMatrixA M μ H *ᵥ x) i) :
    ∀ i : Fin M, 0 ≤ x i := by
  intro i
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, -, hmax⟩ := Finset.exists_max_image Finset.univ (-x) hne
  by_contra hlt
  push Not at hlt
  have hneg_pos : 0 < -x i_max := lt_of_lt_of_le (neg_pos.mpr hlt) (hmax i (Finset.mem_univ i))
  have hcoerc := four_mul_le_diffusionMatrixA_mulVec_of_max hM hμH (θ := -x) hneg_pos.le
    fun j ↦ hmax j (Finset.mem_univ j)
  have hneg_eval : (diffusionMatrixA M μ H *ᵥ -x) i_max = -(diffusionMatrixA M μ H *ᵥ x) i_max := by
    rw [Matrix.mulVec_neg, Pi.neg_apply]
  rw [hneg_eval] at hcoerc
  change 4 * -x i_max ≤ -(diffusionMatrixA M μ H *ᵥ x) i_max at hcoerc
  linarith [hx i_max]

/-- **Strict discrete minimum principle**: if `2 ≤ M`, `0 ≤ μ * H`, and
`diffusionMatrixA M μ H *ᵥ x` is componentwise strictly positive, then `x` is componentwise
strictly positive. -/
theorem pos_of_diffusionMatrixA_mulVec_pos {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {x : Fin M → ℝ}
    (hx : ∀ i : Fin M, 0 < (diffusionMatrixA M μ H *ᵥ x) i) :
    ∀ i : Fin M, 0 < x i := by
  have hnn : ∀ j : Fin M, 0 ≤ x j :=
    nonneg_of_diffusionMatrixA_mulVec_nonneg hM hμH fun j ↦ (hx j).le
  have hZ := isZMatrix_diffusionMatrixA (M := M) hμH
  intro i
  rcases (hnn i).eq_or_lt with h0 | hpos
  · exfalso
    have hsplit : (diffusionMatrixA M μ H *ᵥ x) i =
        ∑ j ∈ Finset.univ.erase i, diffusionMatrixA M μ H i j * x j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ diffusionMatrixA M μ H i j * x j) (Finset.mem_univ i), ← h0, mul_zero, zero_add]
    have hle : (diffusionMatrixA M μ H *ᵥ x) i ≤ 0 := by
      rw [hsplit]
      exact Finset.sum_nonpos fun j hj ↦
        mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm) (hnn j)
    linarith [hx i]
  · exact hpos

/-- `diffusionMatrixA M μ H` is a P-matrix whenever `2 ≤ M` and `0 ≤ μ * H`. -/
theorem isPMatrix_diffusionMatrixA {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    (diffusionMatrixA M μ H).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    (isStrictlyRowDiagDominant_diffusionMatrixA hM hμH)
    fun i ↦ by rw [diffusionMatrixA_diag]; linarith

/-- `diffusionMatrixA M μ H` is a nonsingular M-matrix whenever `2 ≤ M` and `0 ≤ μ * H`. -/
theorem isNonsingularMMatrix_diffusionMatrixA {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) :
    (diffusionMatrixA M μ H).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_diffusionMatrixA hμH, isPMatrix_diffusionMatrixA hM hμH⟩

/-! ### 3. Nonlinear mixed complementarity problems and bounded-perturbation solvability -/

/-- A pair `(θ, η)` solves the **nonlinear mixed complementarity problem** `MNCP(G, Q)` if `θ` and
`G θ η` are componentwise nonnegative, `G θ η ⬝ᵥ θ = 0`, and `Q θ η = 0`. -/
def IsMNCPSolution {ι κ : Type*} [Fintype ι] (G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ))
    (Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)) (θ : ι → ℝ) (η : κ → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ G θ η i) ∧ G θ η ⬝ᵥ θ = 0 ∧ Q θ η = 0

/-- Definitional expansion of `IsMNCPSolution`. -/
theorem isMNCPSolution_def {ι κ : Type*} [Fintype ι] (G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ))
    (Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)) (θ : ι → ℝ) (η : κ → ℝ) :
    IsMNCPSolution G Q θ η ↔
      (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ G θ η i) ∧ G θ η ⬝ᵥ θ = 0 ∧ Q θ η = 0 := Iff.rfl

/-- Logical equivalence unfolding `IsMNCPSolution`. -/
@[simp, grind =]
theorem isMNCPSolution_iff {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} :
    IsMNCPSolution G Q θ η ↔
      (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ G θ η i) ∧ G θ η ⬝ᵥ θ = 0 ∧ Q θ η = 0 := Iff.rfl

/-- Nonnegativity of `θ` in an MNCP solution. -/
theorem IsMNCPSolution.theta_nonneg {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) (i : ι) : 0 ≤ θ i :=
  h.1 i

/-- Nonnegativity of `G θ η` in an MNCP solution. -/
theorem IsMNCPSolution.mapG_nonneg {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) (i : ι) : 0 ≤ G θ η i :=
  h.2.1 i

/-- Inner-product orthogonality `G θ η ⬝ᵥ θ = 0` in an MNCP solution. -/
theorem IsMNCPSolution.dotProduct_eq_zero {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) : G θ η ⬝ᵥ θ = 0 :=
  h.2.2.1

/-- Equality constraint `Q θ η = 0` in an MNCP solution. -/
theorem IsMNCPSolution.mapQ_eq_zero {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) : Q θ η = 0 :=
  h.2.2.2

/-- Coordinatewise complementarity `G θ η i * θ i = 0` for any MNCP solution. -/
theorem IsMNCPSolution.mul_eq_zero {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) (i : ι) :
    G θ η i * θ i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (h.mapG_nonneg j) (h.theta_nonneg j)).mp
    h.dotProduct_eq_zero i (Finset.mem_univ i)

/-- At any active node where `0 < θ i`, an MNCP solution satisfies `G θ η i = 0`. -/
theorem IsMNCPSolution.mapG_eq_zero_of_pos {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} (h : IsMNCPSolution G Q θ η) {i : ι} (hpos : 0 < θ i) :
    G θ η i = 0 :=
  (_root_.mul_eq_zero.mp (h.mul_eq_zero i)).resolve_right hpos.ne'

/-- Exact equivalence between `IsMNCPSolution G Q θ η` and solving the `η`-parametrized nonlinear
complementarity problem `Complementarity.IsNCPSolution (fun z ↦ G z η) θ` together with
`Q θ η = 0`. -/
theorem isMNCPSolution_iff_isNCPSolution {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} :
    IsMNCPSolution G Q θ η ↔
      Complementarity.IsNCPSolution (fun z ↦ G z η) θ ∧ Q θ η = 0 := by
  rw [isMNCPSolution_iff, Complementarity.isNCPSolution_iff_dotProduct_eq_zero,
    dotProduct_comm θ (G θ η), and_assoc, and_assoc]

/-- Stampacchia variational-inequality characterization of `IsMNCPSolution` on the nonnegative
orthant `{z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i}`. -/
theorem isMNCPSolution_iff_isVariationalInequalitySol {ι κ : Type*} [Fintype ι]
    (G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ))
    (θ : EuclideanSpace ℝ ι) (η : κ → ℝ) :
    IsMNCPSolution G Q θ.ofLp η ↔
      GameTheory.IsVariationalInequalitySol {z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i}
        (fun z ↦ WithLp.toLp 2 (G z.ofLp η)) θ ∧ Q θ.ofLp η = 0 := by
  rw [isMNCPSolution_iff_isNCPSolution,
    Complementarity.isNCPSolution_iff_isVariationalInequalitySol]

/-- Componentwise projected fixed-point characterization of `IsMNCPSolution` for any step size
`0 < τ`. -/
theorem isMNCPSolution_iff_max_smul_eq {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {θ : ι → ℝ} {η : κ → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    IsMNCPSolution G Q θ η ↔
      (∀ i, max (θ i - τ * G θ η i) 0 = θ i) ∧ Q θ η = 0 := by
  rw [isMNCPSolution_iff_isNCPSolution, Complementarity.isNCPSolution_iff_max_smul_eq hτ]

/-- **Schur / equality-block elimination equivalence**: if `φ` uniquely resolves `Q θ η = 0` as
`η = φ θ` for every nonnegative vector `θ`, then `(θ, η)` solves `MNCP(G, Q)` if and only if `θ`
solves the reduced nonlinear complementarity problem `NCP(fun z ↦ G z (φ z))` and `η = φ θ`. -/
theorem isMNCPSolution_iff_reduced_isNCPSolution {ι κ : Type*} [Fintype ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {Q : (ι → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {φ : (ι → ℝ) → (κ → ℝ)}
    (hQ : ∀ θ : ι → ℝ, (∀ i, 0 ≤ θ i) → ∀ η : κ → ℝ, Q θ η = 0 ↔ η = φ θ)
    {θ : ι → ℝ} {η : κ → ℝ} :
    IsMNCPSolution G Q θ η ↔
      Complementarity.IsNCPSolution (fun z ↦ G z (φ z)) θ ∧ η = φ θ := by
  rw [isMNCPSolution_iff_isNCPSolution]
  constructor
  · rintro ⟨hncp, hq0⟩
    have hη : η = φ θ := (hQ θ hncp.nonneg η).mp hq0
    refine ⟨Complementarity.isNCPSolution_iff.mpr ⟨hncp.nonneg, ?_, ?_⟩, hη⟩
    · intro i; simpa [hη] using hncp.map_nonneg i
    · intro i; simpa [hη] using hncp.mul_eq_zero i
  · rintro ⟨hncp, rfl⟩
    exact ⟨Complementarity.isNCPSolution_iff.mpr ⟨hncp.nonneg, hncp.map_nonneg, hncp.mul_eq_zero⟩,
      (hQ θ hncp.nonneg (φ θ)).mpr rfl⟩

private lemma le_div_four_of_diffusionMatrixA_add_tilted {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {R : (Fin M → ℝ) → (Fin M → ℝ)}
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i)
    {θ : Fin M → ℝ} {t : ℝ} (hθ : θ ∈ Complementarity.nonnegOrthant (Fin M)) (ht : 0 ≤ t)
    (hcomp : ∀ i : Fin M, θ i * ((diffusionMatrixA M μ H *ᵥ θ + R θ) i + t) = 0) :
    ∀ i : Fin M, θ i ≤ C / 4 := by
  have hθ_nn : ∀ j : Fin M, 0 ≤ θ j := Complementarity.mem_nonnegOrthant.mp hθ
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, -, hmax⟩ := Finset.exists_max_image Finset.univ θ hne
  have hmax_le : θ i_max ≤ C / 4 := by
    rcases (hθ_nn i_max).eq_or_lt with h0 | hpos
    · linarith
    · have hact : (diffusionMatrixA M μ H *ᵥ θ + R θ) i_max + t = 0 :=
        (mul_eq_zero.mp (hcomp i_max)).resolve_left hpos.ne'
      have hcoerc := four_mul_le_diffusionMatrixA_mulVec_of_max hM hμH (hθ_nn i_max)
        fun j ↦ hmax j (Finset.mem_univ j)
      have hRbdd := hR_bdd θ hθ i_max
      simp only [Pi.add_apply] at hact
      linarith
  exact fun i ↦ (hmax i (Finset.mem_univ i)).trans hmax_le

/-- **A priori `ℓ_∞` upper bound for `diffusionMatrixA` complementarity solutions**: if `2 ≤ M`,
`0 ≤ μ * H`, `0 ≤ C`, and `R` is bounded below by `-C` on `Complementarity.nonnegOrthant (Fin M)`,
then every NCP solution `θ` of `z ↦ diffusionMatrixA M μ H *ᵥ z + R z` satisfies
`∀ i, θ i ≤ C / 4`. -/
theorem le_div_four_of_isNCPSolution_diffusionMatrixA_add {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {R : (Fin M → ℝ) → (Fin M → ℝ)}
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i)
    {θ : Fin M → ℝ}
    (hsol : Complementarity.IsNCPSolution (fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z) θ) :
    ∀ i : Fin M, θ i ≤ C / 4 :=
  le_div_four_of_diffusionMatrixA_add_tilted hM hμH hC hR_bdd
    (Complementarity.mem_nonnegOrthant.mpr hsol.nonneg) le_rfl
    fun i ↦ by simpa using hsol.mul_eq_zero i

/-- **Bounded-perturbation NCP existence theorem for `diffusionMatrixA`**: if `2 ≤ M`, `0 ≤ μ * H`,
and `R : (Fin M → ℝ) → (Fin M → ℝ)` is continuous and uniformly bounded below by `-C` (`0 ≤ C`) on
`Complementarity.nonnegOrthant (Fin M)`, then `NCP(fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z)`
admits a solution `θ : Fin M → ℝ` satisfying `∀ i, θ i ≤ C / 4`. -/
theorem exists_isNCPSolution_diffusionMatrixA_add {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {R : (Fin M → ℝ) → (Fin M → ℝ)}
    (hR_cont : ContinuousOn R (Complementarity.nonnegOrthant (Fin M)))
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i) :
    ∃ θ : Fin M → ℝ,
      Complementarity.IsNCPSolution (fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z) θ ∧
        ∀ i : Fin M, θ i ≤ C / 4 := by
  have hA_cont : Continuous fun z : Fin M → ℝ ↦ diffusionMatrixA M μ H *ᵥ z :=
    continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  have hf_cont : ContinuousOn (fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z)
      (Complementarity.nonnegOrthant (Fin M)) :=
    hA_cont.continuousOn.add hR_cont
  let d : Fin M → ℝ := fun _ ↦ 1
  have hd : d ∈ Complementarity.posOrthant (Fin M) :=
    Complementarity.mem_posOrthant.mpr fun _ ↦ one_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let r : ℝ := (M : ℝ) * (C / 4 + 1)
  have hr : 0 < r := mul_pos hM_pos (by linarith)
  obtain ⟨z, hz⟩ := Complementarity.exists_augmentedNCP_sol hf_cont hd hr
  let θ : Fin M → ℝ := z ∘ Sum.inl
  have hθ_mem : θ ∈ Complementarity.nonnegOrthant (Fin M) :=
    Complementarity.mem_nonnegOrthant.mpr fun i ↦ hz.nonneg (Sum.inl i)
  have hθ_le : ∀ i : Fin M, θ i ≤ C / 4 :=
    le_div_four_of_diffusionMatrixA_add_tilted hM hμH hC hR_bdd hθ_mem (hz.nonneg (Sum.inr ()))
      fun i ↦ by simpa [θ, d] using hz.mul_eq_zero (Sum.inl i)
  have hdot_lt : d ⬝ᵥ θ < r := by
    have hsum_le : d ⬝ᵥ θ ≤ (M : ℝ) * (C / 4) := by
      calc
        d ⬝ᵥ θ = ∑ i : Fin M, θ i := by simp [d, dotProduct]
        _ ≤ ∑ _i : Fin M, (C / 4) := Finset.sum_le_sum fun i _ ↦ hθ_le i
        _ = (M : ℝ) * (C / 4) := by simp [nsmul_eq_mul]
    exact hsum_le.trans_lt (mul_lt_mul_of_pos_left (by linarith) hM_pos)
  exact ⟨θ, (Complementarity.isNCPSolution_of_augmentedNCP_of_dotProduct_lt hz hdot_lt).2, hθ_le⟩

/-- Compactness of the NCP solution set for `z ↦ diffusionMatrixA M μ H *ᵥ z + R z` under
continuity and a uniform lower bound on `Complementarity.nonnegOrthant (Fin M)`. -/
theorem isCompact_ncpSolutionSet_diffusionMatrixA_add {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H) {R : (Fin M → ℝ) → (Fin M → ℝ)}
    (hR_cont : ContinuousOn R (Complementarity.nonnegOrthant (Fin M)))
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i) :
    IsCompact
      (Complementarity.ncpSolutionSet fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z) := by
  have hA_cont : Continuous fun z : Fin M → ℝ ↦ diffusionMatrixA M μ H *ᵥ z :=
    continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  refine (isCompact_univ_pi fun _ : Fin M ↦ isCompact_Icc (a := (0 : ℝ)) (b := C / 4))
    |>.of_isClosed_subset
      (Complementarity.isClosed_ncpSolutionSet (hA_cont.continuousOn.add hR_cont)) ?_
  intro θ hθ i _
  have hsol := Complementarity.mem_ncpSolutionSet.mp hθ
  exact ⟨hsol.nonneg i, le_div_four_of_isNCPSolution_diffusionMatrixA_add hM hμH hC hR_bdd hsol i⟩

/-- **A priori `ℓ_∞` upper bound for `diffusionMatrixA` mixed complementarity solutions**: if `φ`
resolves `Q` on the nonnegative orthant and `G θ (φ θ) = diffusionMatrixA M μ H *ᵥ θ + R θ` on the
nonnegative orthant with `-C ≤ R θ i`, then every MNCP solution `(θ, η)` satisfies
`η = φ θ` and `∀ i, θ i ≤ C / 4`. -/
theorem le_div_four_of_isMNCPSolution_diffusionMatrixA_add {κ : Type*} {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H)
    {G : (Fin M → ℝ) → (κ → ℝ) → (Fin M → ℝ)}
    {Q : (Fin M → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {φ : (Fin M → ℝ) → (κ → ℝ)}
    (hQ : ∀ θ : Fin M → ℝ, (∀ i, 0 ≤ θ i) → ∀ η : κ → ℝ, Q θ η = 0 ↔ η = φ θ)
    {R : (Fin M → ℝ) → (Fin M → ℝ)}
    (hG : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M),
      G θ (φ θ) = diffusionMatrixA M μ H *ᵥ θ + R θ)
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i)
    {θ : Fin M → ℝ} {η : κ → ℝ} (hsol : IsMNCPSolution G Q θ η) :
    η = φ θ ∧ ∀ i : Fin M, θ i ≤ C / 4 := by
  obtain ⟨hncp, hη⟩ := (isMNCPSolution_iff_reduced_isNCPSolution hQ).mp hsol
  have heq := hG θ (Complementarity.mem_nonnegOrthant.mpr hncp.nonneg)
  have hncpR : Complementarity.IsNCPSolution (fun z ↦ diffusionMatrixA M μ H *ᵥ z + R z) θ :=
    Complementarity.isNCPSolution_iff.mpr ⟨hncp.nonneg,
      fun i ↦ by simpa [heq] using hncp.map_nonneg i,
      fun i ↦ by simpa [heq] using hncp.mul_eq_zero i⟩
  exact ⟨hη, le_div_four_of_isNCPSolution_diffusionMatrixA_add hM hμH hC hR_bdd hncpR⟩

/-- **Bounded-perturbation MNCP existence theorem for `diffusionMatrixA`**: if `2 ≤ M`,
`0 ≤ μ * H`, `φ` uniquely resolves `Q θ η = 0` on the nonnegative orthant, and the reduced operator
`G θ (φ θ)` agrees on `Complementarity.nonnegOrthant (Fin M)` with
`diffusionMatrixA M μ H *ᵥ θ + R θ` for a continuous perturbation `R` bounded below by `-C`
(`0 ≤ C`), then `MNCP(G, Q)` admits a solution `(θ, η)` with `η = φ θ` and `∀ i, θ i ≤ C / 4`. -/
theorem exists_isMNCPSolution_diffusionMatrixA_add {κ : Type*} {M : ℕ} {μ H : ℝ}
    (hM : 2 ≤ M) (hμH : 0 ≤ μ * H)
    {G : (Fin M → ℝ) → (κ → ℝ) → (Fin M → ℝ)}
    {Q : (Fin M → ℝ) → (κ → ℝ) → (κ → ℝ)}
    {φ : (Fin M → ℝ) → (κ → ℝ)}
    (hQ : ∀ θ : Fin M → ℝ, (∀ i, 0 ≤ θ i) → ∀ η : κ → ℝ, Q θ η = 0 ↔ η = φ θ)
    {R : (Fin M → ℝ) → (Fin M → ℝ)}
    (hG : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M),
      G θ (φ θ) = diffusionMatrixA M μ H *ᵥ θ + R θ)
    (hR_cont : ContinuousOn R (Complementarity.nonnegOrthant (Fin M)))
    {C : ℝ} (hC : 0 ≤ C)
    (hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin M), ∀ i, -C ≤ R θ i) :
    ∃ (θ : Fin M → ℝ) (η : κ → ℝ),
      IsMNCPSolution G Q θ η ∧ η = φ θ ∧ ∀ i : Fin M, θ i ≤ C / 4 := by
  obtain ⟨θ, hncpR, hθ_le⟩ :=
    exists_isNCPSolution_diffusionMatrixA_add hM hμH hR_cont hC hR_bdd
  have heq := hG θ (Complementarity.mem_nonnegOrthant.mpr hncpR.nonneg)
  have hncpG : Complementarity.IsNCPSolution (fun z ↦ G z (φ z)) θ :=
    Complementarity.isNCPSolution_iff.mpr ⟨hncpR.nonneg,
      fun i ↦ by simpa [heq] using hncpR.map_nonneg i,
      fun i ↦ by simpa [heq] using hncpR.mul_eq_zero i⟩
  exact ⟨θ, φ θ, (isMNCPSolution_iff_reduced_isNCPSolution hQ).mpr ⟨hncpG, rfl⟩, rfl, hθ_le⟩

/-! ### 4. Concrete `3 × 3` grid and coupled nonlinear MNCP witness -/

/-- Non-vacuity witness on a `3 × 3` spatial grid (exhibiting distinct left-Dirichlet row `0`,
interior row `1`, and right-Neumann row `2` with `μ = 1`, `H = 1`): `diffusionMatrixA 3 1 1` is a
strictly row diagonally dominant nonsingular M-matrix, and the coupled nonlinear system
`G(θ, η) = A *ᵥ θ - η` with `Q(θ, η) = Diag(2) *ᵥ η - (1 + (θ + 1)⁻¹)` admits an MNCP solution
`(θ, η)` satisfying `∀ i, θ i ≤ 4⁻¹`. -/
theorem exists_threeByThree_mncp_witness :
    (diffusionMatrixA 3 1 1).IsStrictlyRowDiagDominant ∧
      (diffusionMatrixA 3 1 1).IsNonsingularMMatrix ∧
      ∃ θ η : Fin 3 → ℝ,
        IsMNCPSolution
          (fun z w i ↦ (diffusionMatrixA 3 1 1 *ᵥ z) i - w i)
          (fun z w ↦ diagTwoMatrix 3 *ᵥ w - fun i ↦ 1 + (z i + 1)⁻¹)
          θ η ∧
        ∀ i : Fin 3, θ i ≤ 4⁻¹ := by
  have hM : 2 ≤ 3 := by decide
  have hμH : (0 : ℝ) ≤ 1 * 1 := by norm_num
  let φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z i ↦ 2⁻¹ * (1 + (z i + 1)⁻¹)
  have hQ : ∀ θ : Fin 3 → ℝ, (∀ i, 0 ≤ θ i) → ∀ η : Fin 3 → ℝ,
      (diagTwoMatrix 3 *ᵥ η - fun i ↦ 1 + (θ i + 1)⁻¹) = 0 ↔ η = φ θ := by
    intro θ _ η
    rw [diagTwoMatrix_mulVec, sub_eq_zero]
    constructor
    · intro h; ext i; have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, φ] at hi ⊢; linarith
    · rintro rfl; ext i; simp only [Pi.smul_apply, smul_eq_mul, φ]; ring
  let R : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z i ↦ -φ z i
  have hR_cont : ContinuousOn R (Complementarity.nonnegOrthant (Fin 3)) := by
    refine continuousOn_pi.mpr fun i ↦ ContinuousOn.neg ?_
    refine continuousOn_const.mul (continuousOn_const.add (ContinuousOn.inv₀ ?_ ?_))
    · exact (continuous_apply i).continuousOn.add continuousOn_const
    · intro z hz
      have hzi : 0 ≤ z i := Complementarity.mem_nonnegOrthant.mp hz i
      linarith
  have hR_bdd : ∀ θ ∈ Complementarity.nonnegOrthant (Fin 3), ∀ i : Fin 3, -1 ≤ R θ i := by
    intro θ hθ i
    have hθi : 0 ≤ θ i := Complementarity.mem_nonnegOrthant.mp hθ i
    have hinv : (θ i + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    dsimp [R, φ]
    linarith
  obtain ⟨θ, η, hsol, -, hbound⟩ := exists_isMNCPSolution_diffusionMatrixA_add hM hμH
    (G := fun z w i ↦ (diffusionMatrixA 3 1 1 *ᵥ z) i - w i) hQ
    (R := R) (fun _ _ ↦ by ext i; simp [R]; ring) hR_cont zero_le_one hR_bdd
  refine ⟨isStrictlyRowDiagDominant_diffusionMatrixA hM hμH,
    isNonsingularMMatrix_diffusionMatrixA hM hμH, θ, η, hsol, fun i ↦ ?_⟩
  simpa using hbound i

end Papers.arxiv_2409_19502
