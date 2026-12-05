module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.ALKSDiscretization
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

public import Mathlib.Algebra.Order.Star.Real

/-!
# Inlet Boundary Least-Squares Formulation for ALKS on D2Q9

Exact algebraic and Euclidean least-squares analysis of the bottom (`y = 0`) velocity-inlet
adjoint boundary condition for the Adjoint Lattice Kinetic Scheme (ALKS) on the canonical `d2q9`
lattice stencil.

## Main declarations

* `Papers.arxiv_2411_03090.bottomNormal`,
  `Papers.arxiv_2411_03090.d2q9_bottom_incoming_iff`,
  `Papers.arxiv_2411_03090.inletBoundaryResidual`,
  `Papers.arxiv_2411_03090.adjointBCHydroUT_bottom_eq_inletBoundaryResidual`: bottom-boundary
  outward normal `n = (0, -1)`, geometric incoming-population criterion `{4, 7, 8}`, boundary
  residual vector `r_i`, and exact identification with `adjointBCHydroUT` at `ε_f = Δx`.
* `Papers.arxiv_2411_03090.boundaryMatrixM`, `Papers.arxiv_2411_03090.boundaryMatrixN`,
  `Papers.arxiv_2411_03090.unknownIdx`, `Papers.arxiv_2411_03090.knownIdx`,
  `Papers.arxiv_2411_03090.selectorA`, `Papers.arxiv_2411_03090.selectorB`,
  `Papers.arxiv_2411_03090.alksBoundarySystemMatrix`,
  `Papers.arxiv_2411_03090.alksBoundaryRhs`,
  `Papers.arxiv_2411_03090.assembleBoundaryAdjoint`: block matrix formulation
  `[M(A) A | N] x = -M(A) B f̄`.
* `Papers.arxiv_2411_03090.inletBoundaryResidual_eq_system`: exact identification of the
  9-component boundary residual with the block linear system residual.
* `Papers.arxiv_2411_03090.alksBottomBoundarySol`: closed-form 5-component boundary adjoint
  solution `(f̃₄, f̃₇, f̃₈, μ̃_x, μ̃_y)`.
* `Papers.arxiv_2411_03090.alksBoundarySystemMatrix_injective`,
  `Papers.arxiv_2411_03090.isUnit_conjTranspose_mul_self_alksBoundarySystemMatrix`,
  `Papers.arxiv_2411_03090.posDef_conjTranspose_mul_self_alksBoundarySystemMatrix`: injectivity
  of the `9 × 5` system matrix and invertibility / positive definiteness of its normal matrix
  `Cᵀ C` for every `A : ℝ`.
* `Papers.arxiv_2411_03090.alksBottomBoundarySol_normal_eq`,
  `Papers.arxiv_2411_03090.isLeastSquaresSol_alksBottomBoundarySol`,
  `Papers.arxiv_2411_03090.alksBottomBoundarySol_unique`,
  `Papers.arxiv_2411_03090.alksBottomBoundarySol_eq_pinv`,
  `Papers.arxiv_2411_03090.half_sum_sq_inletBoundaryResidual_min`: verification of the normal
  equations, unique Euclidean least-squares minimization, and equality with the Moore–Penrose
  pseudoinverse solution for all `A : ℝ` and all known data `fBar : Fin 6 → ℝ`.
* `Papers.arxiv_2411_03090.adjointDensity_alksBottomBoundary`,
  `Papers.arxiv_2411_03090.adjointVelocity_alksBottomBoundary`,
  `Papers.arxiv_2411_03090.adjointStress_alksBottomBoundary`,
  `Papers.arxiv_2411_03090.inletBoundaryResidual_alksBottomBoundarySol`,
  `Papers.arxiv_2411_03090.inletBoundaryResidual_alksBottomBoundarySol_eq_zero_iff`,
  `Papers.arxiv_2411_03090.exists_no_exact_boundary_solution`: `A`-independence of boundary
  macroscopic adjoint moments and optimal residuals, exact vanishing characterization, and strict
  overdeterminedness.
* `Papers.arxiv_2411_03090.paperLiteralBoundaryMatrixM`,
  `Papers.arxiv_2411_03090.erratum_matrixM_index_typo`,
  `Papers.arxiv_2411_03090.erratum_six_row_vs_nine_row_least_squares`: formalization of the
  printed matrix index discrepancy `c_{jβ} c_{jβ}` vs `c_{jβ} c_{iβ}` and the distinction between
  the 6-row prose description and the full 9-row least-squares problem.

## Source correspondence

* `main.tex` (`\label{sec25}`, `arXiv:2411.03090v1`):
  * Boundary matrices and linear system (`\label{fig:boundary_condition}`,
    Eqs. (288)–(338)): `bottomNormal`, `d2q9_bottom_incoming_iff`,
    `adjointBCHydroUT_bottom_eq_inletBoundaryResidual`, `boundaryMatrixM`, `boundaryMatrixN`,
    `unknownIdx`, `knownIdx`, `selectorA`, `selectorB`, `alksBoundarySystemMatrix`,
    `alksBoundaryRhs`, `assembleBoundaryAdjoint`, `inletBoundaryResidual_eq_system`.
  * Closed-form boundary solution and minimization:
    `inletBoundaryResidual`, `alksBottomBoundarySol`, `alksBoundarySystemMatrix_injective`,
    `alksBottomBoundarySol_normal_eq`, `isLeastSquaresSol_alksBottomBoundarySol`,
    `alksBottomBoundarySol_unique`, `alksBottomBoundarySol_eq_pinv`,
    `half_sum_sq_inletBoundaryResidual_min`, `adjointDensity_alksBottomBoundary`,
    `adjointVelocity_alksBottomBoundary`, `adjointStress_alksBottomBoundary`,
    `inletBoundaryResidual_alksBottomBoundarySol`, `exists_no_exact_boundary_solution`.

## Formalization Notes

* Index discrepancy in Eq. (288): the printed entry formula for `\bm{M}` repeats `c_{j\beta}`
  twice (`c_{j\beta} c_{j\beta}`) instead of `c_{j\beta} c_{i\beta}` matching
  `\label{eq:r_definition}` (`erratum_matrixM_index_typo`).
* Overdetermined system row count: line 283 describes zeroing the six coefficients of
  `δf₂, δf₄, δf₅, δf₆, δf₇, δf₈`, whereas `\label{eq:ftilde}` solves the full 9-row normal
  equations incorporating rows 1 and 3 (`erratum_six_row_vs_nine_row_least_squares`).
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open NumericalAnalysis.LatticeBoltzmann Matrix
open scoped InnerProductSpace

/-! ### 1. Boundary Residual, Selector Matrices, and Exact Matrix Decomposition -/

/-- Outward unit normal vector `n = (0, -1)` on the bottom inlet boundary `y = 0`. -/
def bottomNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -1]

theorem bottomNormal_def : bottomNormal = WithLp.toLp 2 ![0, -1] := rfl

@[simp, grind =]
theorem bottomNormal_apply (α : Fin 2) : bottomNormal α = (![0, -1] : Fin 2 → ℝ) α := rfl

/-- Boundary residual component `r_i` at the bottom inlet boundary (`n = (0, -1)`) for parameter
`A`, adjoint distribution `fTilde`, and boundary multiplier `μ`. -/
noncomputable def inletBoundaryResidual (A : ℝ) (fTilde : Fin 9 → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 9) : ℝ :=
  ∑ α : Fin 2, ∑ β : Fin 2,
    bottomNormal α *
      ((if α = β then fTilde i else 0) -
        A * (adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α)) *
      d2q9.vel i β +
    ⟪μ, d2q9.vel i⟫_ℝ

theorem inletBoundaryResidual_def (A : ℝ) (fTilde : Fin 9 → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 9) :
    inletBoundaryResidual A fTilde μ i =
      ∑ α : Fin 2, ∑ β : Fin 2,
        bottomNormal α *
          ((if α = β then fTilde i else 0) -
            A * (adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α)) *
          d2q9.vel i β +
        ⟪μ, d2q9.vel i⟫_ℝ := rfl

/-- Exact `9 × 9` boundary matrix `M(A)` with entries
`M_{ij}(A) = ⟨n, c_i⟩ δ_{ij} - 2 A w_j ⟨n, c_j⟩ ⟨c_j, c_i⟩`. -/
noncomputable def boundaryMatrixM (A : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
      2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel i⟫_ℝ

theorem boundaryMatrixM_def (A : ℝ) :
    boundaryMatrixM A =
      Matrix.of fun i j ↦
        (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
          2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel i⟫_ℝ :=
  rfl

@[simp]
theorem boundaryMatrixM_apply (A : ℝ) (i j : Fin 9) :
    boundaryMatrixM A i j =
      (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
        2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel i⟫_ℝ := rfl

/-- `9 × 2` boundary velocity-constraint matrix `N` with rows `c_i^T`. -/
noncomputable def boundaryMatrixN : Matrix (Fin 9) (Fin 2) ℝ :=
  Matrix.of fun i α ↦ d2q9.vel i α

theorem boundaryMatrixN_def : boundaryMatrixN = Matrix.of fun i α ↦ d2q9.vel i α := rfl

@[simp]
theorem boundaryMatrixN_apply (i : Fin 9) (α : Fin 2) :
    boundaryMatrixN i α = d2q9.vel i α := rfl

/-- Index map selecting the three unknown incoming adjoint populations `{4, 7, 8}` at `y = 0`. -/
def unknownIdx : Fin 3 → Fin 9 := ![4, 7, 8]

theorem unknownIdx_def : unknownIdx = ![4, 7, 8] := rfl

@[simp, grind =]
theorem unknownIdx_apply (k : Fin 3) : unknownIdx k = (![4, 7, 8] : Fin 3 → Fin 9) k := rfl

/-- Index map selecting the six known adjoint populations `{0, 1, 2, 3, 5, 6}` at `y = 0`. -/
def knownIdx : Fin 6 → Fin 9 := ![0, 1, 2, 3, 5, 6]

theorem knownIdx_def : knownIdx = ![0, 1, 2, 3, 5, 6] := rfl

@[simp, grind =]
theorem knownIdx_apply (k : Fin 6) : knownIdx k = (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 9) k := rfl

/-- `9 × 3` column-selection matrix `A` picking the unknown populations `(f̃₄, f̃₇, f̃₈)`. -/
def selectorA : Matrix (Fin 9) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ if i = unknownIdx k then 1 else 0

theorem selectorA_def :
    selectorA = Matrix.of fun i k ↦ if i = unknownIdx k then 1 else 0 := rfl

@[simp]
theorem selectorA_apply (i : Fin 9) (k : Fin 3) :
    selectorA i k = if i = unknownIdx k then 1 else 0 := rfl

/-- `9 × 6` column-selection matrix `B` picking the known populations
`(f̃₀, f̃₁, f̃₂, f̃₃, f̃₅, f̃₆)`. -/
def selectorB : Matrix (Fin 9) (Fin 6) ℝ :=
  Matrix.of fun i k ↦ if i = knownIdx k then 1 else 0

theorem selectorB_def :
    selectorB = Matrix.of fun i k ↦ if i = knownIdx k then 1 else 0 := rfl

@[simp]
theorem selectorB_apply (i : Fin 9) (k : Fin 6) :
    selectorB i k = if i = knownIdx k then 1 else 0 := rfl

/-- `9 × 5` block system matrix `[M(A) * selectorA | N]` for the bottom inlet boundary adjoint
equations. -/
noncomputable def alksBoundarySystemMatrix (A : ℝ) : Matrix (Fin 9) (Fin 5) ℝ :=
  Matrix.of fun (i : Fin 9) (j : Fin 5) ↦
    if h : j.val < 3 then
      (boundaryMatrixM A * selectorA) i ⟨j.val, h⟩
    else
      boundaryMatrixN i ⟨j.val - 3, by omega⟩

theorem alksBoundarySystemMatrix_def (A : ℝ) :
    alksBoundarySystemMatrix A =
      Matrix.of fun (i : Fin 9) (j : Fin 5) ↦
        if h : j.val < 3 then
          (boundaryMatrixM A * selectorA) i ⟨j.val, h⟩
        else
          boundaryMatrixN i ⟨j.val - 3, by omega⟩ := rfl

@[simp]
theorem alksBoundarySystemMatrix_apply (A : ℝ) (i : Fin 9) (j : Fin 5) :
    alksBoundarySystemMatrix A i j =
      if h : j.val < 3 then
        (boundaryMatrixM A * selectorA) i ⟨j.val, h⟩
      else
        boundaryMatrixN i ⟨j.val - 3, by omega⟩ := rfl

/-- Right-hand side vector `-(M(A) * selectorB) *ᵥ fBar` in `EuclideanSpace ℝ (Fin 9)` for the
bottom inlet boundary adjoint system. -/
noncomputable def alksBoundaryRhs (A : ℝ) (fBar : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (-((boundaryMatrixM A * selectorB) *ᵥ fBar))

theorem alksBoundaryRhs_def (A : ℝ) (fBar : Fin 6 → ℝ) :
    alksBoundaryRhs A fBar = WithLp.toLp 2 (-((boundaryMatrixM A * selectorB) *ᵥ fBar)) := rfl

@[simp, grind =]
theorem alksBoundaryRhs_apply (A : ℝ) (fBar : Fin 6 → ℝ) (i : Fin 9) :
    alksBoundaryRhs A fBar i = -((boundaryMatrixM A * selectorB) *ᵥ fBar) i := rfl

/-- Assembles the full 9-component boundary adjoint distribution `f̃` from the six known
populations `fBar` and the three unknown incoming populations `(f4, f7, f8)`. -/
def assembleBoundaryAdjoint (fBar : Fin 6 → ℝ) (f4 f7 f8 : ℝ) : Fin 9 → ℝ :=
  ![fBar 0, fBar 1, fBar 2, fBar 3, f4, fBar 4, fBar 5, f7, f8]

theorem assembleBoundaryAdjoint_def (fBar : Fin 6 → ℝ) (f4 f7 f8 : ℝ) :
    assembleBoundaryAdjoint fBar f4 f7 f8 =
      ![fBar 0, fBar 1, fBar 2, fBar 3, f4, fBar 4, fBar 5, f7, f8] := rfl

@[simp, grind =]
theorem assembleBoundaryAdjoint_apply (fBar : Fin 6 → ℝ) (f4 f7 f8 : ℝ) (i : Fin 9) :
    assembleBoundaryAdjoint fBar f4 f7 f8 i =
      (![fBar 0, fBar 1, fBar 2, fBar 3, f4, fBar 4, fBar 5, f7, f8] : Fin 9 → ℝ) i := rfl

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  norm_num
  ring

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_bottomNormal_d2q9_vel (i : Fin 9) :
    ⟪bottomNormal, d2q9.vel i⟫_ℝ = (![0, 0, -1, 0, 1, -1, -1, 1, 1] : Fin 9 → ℝ) i := by
  fin_cases i <;> simp [inner_fin2_eq, d2q9_vel_apply]

/-- Geometric characterization of the three unknown adjoint populations `{4, 7, 8}` at the bottom
boundary `y = 0`: under backward streaming `x + Δx c_i`,
`x + Δx c_i` lies outside `{y ≥ 0}` (`0 < ⟪bottomNormal, c_i⟫_ℝ`) if and only if
`i ∈ {4, 7, 8}`. -/
theorem d2q9_bottom_incoming_iff (i : Fin 9) :
    0 < ⟪bottomNormal, d2q9.vel i⟫_ℝ ↔ i = 4 ∨ i = 7 ∨ i = 8 := by
  rw [inner_bottomNormal_d2q9_vel]
  fin_cases i <;> norm_num

/-- At unit relaxation time `τ_f = 1` (`ε_f = Δx ≠ 0`) and vanishing boundary objective
derivative `dJbf = 0`, `adjointBCHydroUT` on `d2q9` at `bottomNormal` (`y = 0`, Eq.
`eq:afboundaryu`) coincides identically with `inletBoundaryResidual` (Eq. `eq:r_definition`). -/
theorem adjointBCHydroUT_bottom_eq_inletBoundaryResidual {dx : ℝ} (hdx : dx ≠ 0)
    (A : ℝ) (fTilde : Fin 9 → ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 9) :
    adjointBCHydroUT d2q9 bottomNormal μ fTilde (adjointStress d2q9 fTilde) dx A dx 0 i =
      inletBoundaryResidual A fTilde μ i := by
  rw [adjointBCHydroUT_def, inletBoundaryResidual_def, inv_mul_cancel₀ hdx, one_mul, Pi.zero_apply,
    add_zero, inner_fin2_eq bottomNormal (d2q9.vel i)]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

private lemma d2q9_vel_zero (i : Fin 9) :
    d2q9.vel i 0 = (![0, 1, 0, -1, 0, 1, -1, -1, 1] : Fin 9 → ℝ) i := by
  fin_cases i <;> simp [d2q9_vel_apply]

private lemma d2q9_vel_one (i : Fin 9) :
    d2q9.vel i 1 = (![0, 0, 1, 0, -1, 1, 1, -1, -1] : Fin 9 → ℝ) i := by
  fin_cases i <;> simp [d2q9_vel_apply]

private lemma boundaryMatrixM_mul_selectorA_apply (A : ℝ) (i : Fin 9) (k : Fin 3) :
    (boundaryMatrixM A * selectorA) i k = boundaryMatrixM A i (unknownIdx k) := by
  rw [Matrix.mul_apply]
  simp only [selectorA_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma boundaryMatrixM_mul_selectorB_apply (A : ℝ) (i : Fin 9) (k : Fin 6) :
    (boundaryMatrixM A * selectorB) i k = boundaryMatrixM A i (knownIdx k) := by
  rw [Matrix.mul_apply]
  simp only [selectorB_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma assembleBoundaryAdjoint_eq_mulVec (fBar : Fin 6 → ℝ) (f4 f7 f8 : ℝ) :
    assembleBoundaryAdjoint fBar f4 f7 f8 = selectorA *ᵥ ![f4, f7, f8] + selectorB *ᵥ fBar := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma inletBoundaryResidual_eq_mulVec (A : ℝ) (fTilde : Fin 9 → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 9) :
    inletBoundaryResidual A fTilde μ i =
      (boundaryMatrixM A *ᵥ fTilde + boundaryMatrixN *ᵥ μ.ofLp) i := by
  rw [inletBoundaryResidual_def, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have h1 : (∑ α : Fin 2, ∑ β : Fin 2,
      bottomNormal α * (if α = β then fTilde i else 0) * d2q9.vel i β) =
      ∑ j : Fin 9, (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) * fTilde j := by
    have hdiag : (∑ α : Fin 2, ∑ β : Fin 2,
        bottomNormal α * (if α = β then fTilde i else 0) * d2q9.vel i β) =
        ⟪bottomNormal, d2q9.vel i⟫_ℝ * fTilde i := by
      rw [inner_fin2_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
      ring
    rw [hdiag]
    symm
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ α : Fin 2, ∑ β : Fin 2,
      bottomNormal α * (A * (adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α)) *
        d2q9.vel i β) =
      ∑ j : Fin 9,
        (2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel i⟫_ℝ) *
          fTilde j := by
    have hsymm : ∀ α β : Fin 2,
        adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α =
          2 * ∑ j : Fin 9, d2q9.weight j * d2q9.vel j α * d2q9.vel j β * fTilde j := by
      intro α β
      rw [adjointStress_symm d2q9 fTilde β α, ← two_mul, adjointStress_def]
    simp_rw [hsymm, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_fin2_eq, inner_fin2_eq]
    ring
  have hsplit : (∑ α : Fin 2, ∑ β : Fin 2,
      bottomNormal α *
        ((if α = β then fTilde i else 0) -
          A * (adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α)) *
        d2q9.vel i β) =
      (∑ α : Fin 2, ∑ β : Fin 2,
        bottomNormal α * (if α = β then fTilde i else 0) * d2q9.vel i β) -
      (∑ α : Fin 2, ∑ β : Fin 2,
        bottomNormal α * (A * (adjointStress d2q9 fTilde α β + adjointStress d2q9 fTilde β α)) *
          d2q9.vel i β) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  have h3 : ⟪μ, d2q9.vel i⟫_ℝ = ∑ α : Fin 2, boundaryMatrixN i α * μ.ofLp α := by
    rw [inner_fin2_eq, Fin.sum_univ_two, boundaryMatrixN_apply, boundaryMatrixN_apply]
    ring
  rw [hsplit, h1, h2, h3, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [boundaryMatrixM_apply]
  ring

/-- **Exact equivalence between the boundary residual and the `9 × 5` block linear system.**
For every parameter `A`, known data `fBar`, candidate vector `x : EuclideanSpace ℝ (Fin 5)`, and
lattice index `i : Fin 9`, `inletBoundaryResidual` evaluated at `assembleBoundaryAdjoint` equals
the `(alksBoundarySystemMatrix A).toEuclideanLin x - alksBoundaryRhs A fBar` residual at `i`. -/
theorem inletBoundaryResidual_eq_system (A : ℝ) (fBar : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 9) :
    inletBoundaryResidual A (assembleBoundaryAdjoint fBar (x 0) (x 1) (x 2))
        (WithLp.toLp 2 ![x 3, x 4]) i =
      ((alksBoundarySystemMatrix A).toEuclideanLin x - alksBoundaryRhs A fBar) i := by
  rw [inletBoundaryResidual_eq_mulVec, assembleBoundaryAdjoint_eq_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsys : ((alksBoundarySystemMatrix A).toEuclideanLin x) i =
      ((boundaryMatrixM A * selectorA) *ᵥ ![x 0, x 1, x 2]) i +
        (boundaryMatrixN *ᵥ (WithLp.toLp 2 ![x 3, x 4]).ofLp) i := by
    change ((alksBoundarySystemMatrix A) *ᵥ x.ofLp) i = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [alksBoundarySystemMatrix_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
      Fin.val_one, Fin.val_two, Fin.isValue, Nat.reduceSub, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  rw [PiLp.sub_apply, hsys, alksBoundaryRhs_apply]
  simp only [Pi.add_apply]
  ring

/-! ### 2. Closed-Form Least-Squares Solution, Normal Equations, and Uniqueness -/

/-- Closed-form five-component boundary adjoint solution `(f̃₄, f̃₇, f̃₈, μ̃_x, μ̃_y)` at `y = 0`.
-/
noncomputable def alksBottomBoundarySol (A : ℝ) (fBar : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    (fBar 2 + fBar 4 + fBar 5) / 3,
    (4 * fBar 2 + 7 * fBar 4 + fBar 5) / 12,
    (4 * fBar 2 + fBar 4 + 7 * fBar 5) / 12,
    -((A - 3) * (fBar 4 - fBar 5)) / 12,
    -(2 * (A - 1) * fBar 2 + (A - 2) * (fBar 4 + fBar 5)) / 6
  ]

theorem alksBottomBoundarySol_def (A : ℝ) (fBar : Fin 6 → ℝ) :
    alksBottomBoundarySol A fBar =
      WithLp.toLp 2 ![
        (fBar 2 + fBar 4 + fBar 5) / 3,
        (4 * fBar 2 + 7 * fBar 4 + fBar 5) / 12,
        (4 * fBar 2 + fBar 4 + 7 * fBar 5) / 12,
        -((A - 3) * (fBar 4 - fBar 5)) / 12,
        -(2 * (A - 1) * fBar 2 + (A - 2) * (fBar 4 + fBar 5)) / 6
      ] := rfl

@[simp, grind =]
theorem alksBottomBoundarySol_apply (A : ℝ) (fBar : Fin 6 → ℝ) (j : Fin 5) :
    alksBottomBoundarySol A fBar j =
      (![
        (fBar 2 + fBar 4 + fBar 5) / 3,
        (4 * fBar 2 + 7 * fBar 4 + fBar 5) / 12,
        (4 * fBar 2 + fBar 4 + 7 * fBar 5) / 12,
        -((A - 3) * (fBar 4 - fBar 5)) / 12,
        -(2 * (A - 1) * fBar 2 + (A - 2) * (fBar 4 + fBar 5)) / 6
      ] : Fin 5 → ℝ) j := rfl

private lemma boundaryMatrixM_eval (A : ℝ) (i j : Fin 9) :
    boundaryMatrixM A i j =
      (if i = j then (![0, 0, -1, 0, 1, -1, -1, 1, 1] : Fin 9 → ℝ) i else 0) -
        2 * A * d2q9.weight j * (![0, 0, -1, 0, 1, -1, -1, 1, 1] : Fin 9 → ℝ) j *
          ((![0, 1, 0, -1, 0, 1, -1, -1, 1] : Fin 9 → ℝ) j *
            (![0, 1, 0, -1, 0, 1, -1, -1, 1] : Fin 9 → ℝ) i +
          (![0, 0, 1, 0, -1, 1, 1, -1, -1] : Fin 9 → ℝ) j *
            (![0, 0, 1, 0, -1, 1, 1, -1, -1] : Fin 9 → ℝ) i) := by
  rw [boundaryMatrixM_apply, inner_bottomNormal_d2q9_vel, inner_bottomNormal_d2q9_vel,
    inner_fin2_eq, d2q9_vel_zero, d2q9_vel_zero, d2q9_vel_one, d2q9_vel_one]

private lemma alksBoundarySystemMatrix_toEuclideanLin_eval (A : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 9) :
    ((alksBoundarySystemMatrix A).toEuclideanLin x) i =
      (![
        0,
        (A / 18) * x 1 - (A / 18) * x 2 + x 3,
        (2 * A / 9) * x 0 + (A / 18) * x 1 + (A / 18) * x 2 + x 4,
        -(A / 18) * x 1 + (A / 18) * x 2 - x 3,
        (1 - 2 * A / 9) * x 0 - (A / 18) * x 1 - (A / 18) * x 2 - x 4,
        (2 * A / 9) * x 0 + (A / 9) * x 1 + x 3 + x 4,
        (2 * A / 9) * x 0 + (A / 9) * x 2 - x 3 + x 4,
        -(2 * A / 9) * x 0 + (1 - A / 9) * x 1 - x 3 - x 4,
        -(2 * A / 9) * x 0 + (1 - A / 9) * x 2 + x 3 - x 4
      ] : Fin 9 → ℝ) i := by
  change ((alksBoundarySystemMatrix A) *ᵥ x.ofLp) i = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  simp only [alksBoundarySystemMatrix_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
    Fin.val_one, Fin.val_two, Fin.isValue, Nat.reduceSub, boundaryMatrixM_mul_selectorA_apply,
    boundaryMatrixN_apply, boundaryMatrixM_eval, unknownIdx_apply, d2q9_weight_apply,
    d2q9_vel_apply]
  fin_cases i <;> norm_num <;> ring

private lemma alksBoundaryRhs_eval (A : ℝ) (fBar : Fin 6 → ℝ) (i : Fin 9) :
    alksBoundaryRhs A fBar i =
      (![
        0,
        -(A / 18) * (fBar 4 - fBar 5),
        (1 - 2 * A / 9) * fBar 2 - (A / 18) * (fBar 4 + fBar 5),
        (A / 18) * (fBar 4 - fBar 5),
        (2 * A / 9) * fBar 2 + (A / 18) * (fBar 4 + fBar 5),
        -(2 * A / 9) * fBar 2 + (1 - A / 9) * fBar 4,
        -(2 * A / 9) * fBar 2 + (1 - A / 9) * fBar 5,
        (2 * A / 9) * fBar 2 + (A / 9) * fBar 4,
        (2 * A / 9) * fBar 2 + (A / 9) * fBar 5
      ] : Fin 9 → ℝ) i := by
  rw [alksBoundaryRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  simp only [boundaryMatrixM_mul_selectorB_apply, boundaryMatrixM_eval, knownIdx_apply,
    d2q9_weight_apply]
  fin_cases i <;> norm_num <;> ring

/-- **Theorem 1 (Full column rank for all `A : ℝ`).** The Euclidean linear operator of
`alksBoundarySystemMatrix A` is injective for every `A : ℝ`. -/
theorem alksBoundarySystemMatrix_injective (A : ℝ) :
    Function.Injective (alksBoundarySystemMatrix A).toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hi : ∀ i : Fin 9,
      (![
        0,
        (A / 18) * x 1 - (A / 18) * x 2 + x 3,
        (2 * A / 9) * x 0 + (A / 18) * x 1 + (A / 18) * x 2 + x 4,
        -(A / 18) * x 1 + (A / 18) * x 2 - x 3,
        (1 - 2 * A / 9) * x 0 - (A / 18) * x 1 - (A / 18) * x 2 - x 4,
        (2 * A / 9) * x 0 + (A / 9) * x 1 + x 3 + x 4,
        (2 * A / 9) * x 0 + (A / 9) * x 2 - x 3 + x 4,
        -(2 * A / 9) * x 0 + (1 - A / 9) * x 1 - x 3 - x 4,
        -(2 * A / 9) * x 0 + (1 - A / 9) * x 2 + x 3 - x 4
      ] : Fin 9 → ℝ) i = 0 := by
    intro i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 9) ↦ v i) hx
    simpa only [alksBoundarySystemMatrix_toEuclideanLin_eval, PiLp.zero_apply] using h0
  have h1 : (A / 18) * x 1 - (A / 18) * x 2 + x 3 = 0 := by simpa using hi 1
  have h2 : (2 * A / 9) * x 0 + (A / 18) * x 1 + (A / 18) * x 2 + x 4 = 0 := by simpa using hi 2
  have h4 : (1 - 2 * A / 9) * x 0 - (A / 18) * x 1 - (A / 18) * x 2 - x 4 = 0 := by
    simpa using hi 4
  have h5 : (2 * A / 9) * x 0 + (A / 9) * x 1 + x 3 + x 4 = 0 := by simpa using hi 5
  have h6 : (2 * A / 9) * x 0 + (A / 9) * x 2 - x 3 + x 4 = 0 := by simpa using hi 6
  have h7 : -(2 * A / 9) * x 0 + (1 - A / 9) * x 1 - x 3 - x 4 = 0 := by simpa using hi 7
  have h8 : -(2 * A / 9) * x 0 + (1 - A / 9) * x 2 + x 3 - x 4 = 0 := by simpa using hi 8
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by rw [hx1, hx2] at h1; linarith
  have hx4 : x 4 = 0 := by rw [hx0, hx1, hx2] at h2; linarith
  ext j
  fin_cases j <;> simp [hx0, hx1, hx2, hx3, hx4]

/-- Column-vector `mulVec` injectivity of `alksBoundarySystemMatrix A` for every `A : ℝ`. -/
theorem alksBoundarySystemMatrix_mulVec_injective (A : ℝ) :
    Function.Injective (alksBoundarySystemMatrix A).mulVec := by
  intro u v huv
  have hlin : (alksBoundarySystemMatrix A).toEuclideanLin (WithLp.toLp 2 u) =
      (alksBoundarySystemMatrix A).toEuclideanLin (WithLp.toLp 2 v) := by
    ext i
    simpa [Matrix.toLpLin_apply] using congrFun huv i
  exact congrArg WithLp.ofLp (alksBoundarySystemMatrix_injective A hlin)

/-- For every `A : ℝ`, the normal matrix
`(alksBoundarySystemMatrix A)ᴴ * alksBoundarySystemMatrix A` is nonsingular (`IsUnit`). -/
theorem isUnit_conjTranspose_mul_self_alksBoundarySystemMatrix (A : ℝ) :
    IsUnit ((alksBoundarySystemMatrix A)ᴴ * alksBoundarySystemMatrix A) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr
    (alksBoundarySystemMatrix_mulVec_injective A)

/-- For every `A : ℝ`, the normal matrix
`(alksBoundarySystemMatrix A)ᴴ * alksBoundarySystemMatrix A` is symmetric positive definite. -/
theorem posDef_conjTranspose_mul_self_alksBoundarySystemMatrix (A : ℝ) :
    ((alksBoundarySystemMatrix A)ᴴ * alksBoundarySystemMatrix A).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self (alksBoundarySystemMatrix A)
    (alksBoundarySystemMatrix_mulVec_injective A)

private lemma alksBoundary_system_sub_rhs_sol (A : ℝ) (fBar : Fin 6 → ℝ) (i : Fin 9) :
    ((alksBoundarySystemMatrix A).toEuclideanLin (alksBottomBoundarySol A fBar) -
        alksBoundaryRhs A fBar) i =
      (![
        0,
        (fBar 4 - fBar 5) / 4,
        (-2 * fBar 2 + fBar 4 + fBar 5) / 3,
        -(fBar 4 - fBar 5) / 4,
        0,
        (4 * fBar 2 - 5 * fBar 4 + fBar 5) / 12,
        (4 * fBar 2 + fBar 4 - 5 * fBar 5) / 12,
        0,
        0
      ] : Fin 9 → ℝ) i := by
  rw [PiLp.sub_apply, alksBoundarySystemMatrix_toEuclideanLin_eval, alksBoundaryRhs_eval]
  simp only [alksBottomBoundarySol_apply]
  fin_cases i <;> norm_num <;> ring

/-- **Theorem 2 (Exact normal equations).** For every `A : ℝ` and every known data vector
`fBar : Fin 6 → ℝ`, `alksBottomBoundarySol A fBar` satisfies the normal equations
`((Cᵀ * C) *ᵥ x = Cᵀ *ᵥ b)`. -/
theorem alksBottomBoundarySol_normal_eq (A : ℝ) (fBar : Fin 6 → ℝ) :
    ((alksBoundarySystemMatrix A)ᴴ * alksBoundarySystemMatrix A) *ᵥ
        (alksBottomBoundarySol A fBar).ofLp =
      (alksBoundarySystemMatrix A)ᴴ *ᵥ (alksBoundaryRhs A fBar).ofLp := by
  rw [← sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  have hdiff : (alksBoundarySystemMatrix A) *ᵥ (alksBottomBoundarySol A fBar).ofLp -
      (alksBoundaryRhs A fBar).ofLp =
      ![
        0,
        (fBar 4 - fBar 5) / 4,
        (-2 * fBar 2 + fBar 4 + fBar 5) / 3,
        -(fBar 4 - fBar 5) / 4,
        0,
        (4 * fBar 2 - 5 * fBar 4 + fBar 5) / 12,
        (4 * fBar 2 + fBar 4 - 5 * fBar 5) / 12,
        0,
        0
      ] := by
    ext i
    simpa [Matrix.toLpLin_apply] using alksBoundary_system_sub_rhs_sol A fBar i
  rw [hdiff]
  ext j
  rw [Matrix.mulVec, dotProduct, sum_fin9]
  simp only [Matrix.conjTranspose_apply, star_trivial, Pi.zero_apply]
  have hcol : ∀ (i : Fin 9), alksBoundarySystemMatrix A i j =
      ((alksBoundarySystemMatrix A).toEuclideanLin (EuclideanSpace.single j 1)) i := by
    intro i
    change alksBoundarySystemMatrix A i j =
      ((alksBoundarySystemMatrix A) *ᵥ (EuclideanSpace.single j 1).ofLp) i
    rw [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
    rfl
  simp_rw [hcol, alksBoundarySystemMatrix_toEuclideanLin_eval]
  fin_cases j <;> simp <;> ring

/-- **Theorem 3a (Least-squares optimality).** For every `A : ℝ` and `fBar : Fin 6 → ℝ`,
`alksBottomBoundarySol A fBar` is a Euclidean least-squares minimizer of the `9 × 5` boundary
system. -/
theorem isLeastSquaresSol_alksBottomBoundarySol (A : ℝ) (fBar : Fin 6 → ℝ) :
    (alksBoundarySystemMatrix A).IsLeastSquaresSol (alksBoundaryRhs A fBar)
      (alksBottomBoundarySol A fBar) :=
  Matrix.isLeastSquaresSol_iff_normal_mulVec.mpr (alksBottomBoundarySol_normal_eq A fBar)

/-- **Theorem 3b (Uniqueness of the least-squares solution).** For every `A : ℝ` and
`fBar : Fin 6 → ℝ`, any Euclidean least-squares minimizer coincides with
`alksBottomBoundarySol A fBar`. -/
theorem alksBottomBoundarySol_unique {A : ℝ} {fBar : Fin 6 → ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hx : (alksBoundarySystemMatrix A).IsLeastSquaresSol (alksBoundaryRhs A fBar) x) :
    x = alksBottomBoundarySol A fBar := by
  have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx
  have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (isLeastSquaresSol_alksBottomBoundarySol A fBar)
  exact alksBoundarySystemMatrix_injective A (h1.trans h2.symm)

/-- **Theorem 3c (Equality with the Moore–Penrose pseudoinverse solution).** For every `A : ℝ` and
`fBar : Fin 6 → ℝ`, `alksBottomBoundarySol A fBar` equals
`(alksBoundarySystemMatrix A).pinv.toEuclideanLin (alksBoundaryRhs A fBar)`. -/
theorem alksBottomBoundarySol_eq_pinv (A : ℝ) (fBar : Fin 6 → ℝ) :
    alksBottomBoundarySol A fBar =
      (alksBoundarySystemMatrix A).pinv.toEuclideanLin (alksBoundaryRhs A fBar) :=
  (alksBottomBoundarySol_unique
    (Matrix.isLeastSquaresSol_pinv (alksBoundarySystemMatrix A) (alksBoundaryRhs A fBar))).symm

/-- Direct minimization of the squared boundary residual energy `(1 / 2) * ∑ i, r_i ^ 2` over all
unknown distributions `(f4, f7, f8)` and boundary multipliers `μ`. -/
theorem half_sum_sq_inletBoundaryResidual_min (A : ℝ) (fBar : Fin 6 → ℝ)
    (f4 f7 f8 : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * ∑ i : Fin 9,
        inletBoundaryResidual A
          (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
            (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2))
          (WithLp.toLp 2 ![alksBottomBoundarySol A fBar 3, alksBottomBoundarySol A fBar 4]) i ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin 9,
        inletBoundaryResidual A (assembleBoundaryAdjoint fBar f4 f7 f8) μ i ^ 2 := by
  let x₀ := alksBottomBoundarySol A fBar
  let y : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![f4, f7, f8, μ 0, μ 1]
  have hμ : WithLp.toLp 2 ![y 3, y 4] = μ := by
    ext α
    fin_cases α <;> simp [y]
  have hy0 : y 0 = f4 := rfl
  have hy1 : y 1 = f7 := rfl
  have hy2 : y 2 = f8 := rfl
  have hle : ‖(alksBoundarySystemMatrix A).toEuclideanLin x₀ - alksBoundaryRhs A fBar‖ ^ 2 ≤
      ‖(alksBoundarySystemMatrix A).toEuclideanLin y - alksBoundaryRhs A fBar‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (isLeastSquaresSol_alksBottomBoundarySol A fBar y)
  have hnorm_x₀ :
      ‖(alksBoundarySystemMatrix A).toEuclideanLin x₀ - alksBoundaryRhs A fBar‖ ^ 2 =
        ∑ i : Fin 9,
          inletBoundaryResidual A
            (assembleBoundaryAdjoint fBar (x₀ 0) (x₀ 1) (x₀ 2))
            (WithLp.toLp 2 ![x₀ 3, x₀ 4]) i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inletBoundaryResidual_eq_system A fBar x₀ i, Real.norm_eq_abs, sq_abs]
  have hnorm_y :
      ‖(alksBoundarySystemMatrix A).toEuclideanLin y - alksBoundaryRhs A fBar‖ ^ 2 =
        ∑ i : Fin 9,
          inletBoundaryResidual A (assembleBoundaryAdjoint fBar f4 f7 f8) μ i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hy0, ← hy1, ← hy2, ← hμ, ← inletBoundaryResidual_eq_system A fBar y i,
      Real.norm_eq_abs, sq_abs]
  rw [← hnorm_x₀, ← hnorm_y]
  linarith

/-! ### 3. Parameter Independence, Boundary Moments, and Strict Overdeterminedness -/

/-- Closed-form boundary adjoint density `ρ̃` at `alksBottomBoundarySol A fBar`
(independent of `A`). -/
theorem adjointDensity_alksBottomBoundary (A : ℝ) (fBar : Fin 6 → ℝ) :
    adjointDensity d2q9
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2)) =
      (4 / 9) * fBar 0 + (1 / 9) * fBar 1 + (1 / 6) * fBar 2 + (1 / 9) * fBar 3 +
        (1 / 12) * fBar 4 + (1 / 12) * fBar 5 := by
  rw [adjointDensity_def, sum_fin9]
  simp only [d2q9_weight_apply, assembleBoundaryAdjoint_apply, alksBottomBoundarySol_apply]
  norm_num
  ring

/-- Closed-form boundary adjoint velocity `ũ` at `alksBottomBoundarySol A fBar` (independent of
`A`). -/
theorem adjointVelocity_alksBottomBoundary (A : ℝ) (fBar : Fin 6 → ℝ) :
    adjointVelocity d2q9
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2)) =
      WithLp.toLp 2 ![
        (1 / 9) * (fBar 1 - fBar 3) + (1 / 72) * (fBar 4 - fBar 5),
        (1 / 18) * fBar 2 - (1 / 36) * (fBar 4 + fBar 5)
      ] := by
  ext α
  rw [adjointVelocity_apply, sum_fin9]
  simp only [d2q9_weight_apply, d2q9_vel_apply, assembleBoundaryAdjoint_apply,
    alksBottomBoundarySol_apply]
  fin_cases α
  · simp only [Fin.isValue]
    norm_num
    ring
  · simp only [Fin.isValue]
    norm_num
    ring

/-- Closed-form boundary adjoint stress tensor `s̃_{αβ}` at `alksBottomBoundarySol A fBar`
(independent of `A`). -/
theorem adjointStress_alksBottomBoundary (A : ℝ) (fBar : Fin 6 → ℝ) (α β : Fin 2) :
    adjointStress d2q9
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2)) α β =
      if α = 0 ∧ β = 0 then
        (1 / 9) * fBar 1 + (1 / 54) * fBar 2 + (1 / 9) * fBar 3 +
          (5 / 108) * (fBar 4 + fBar 5)
      else if α = 1 ∧ β = 1 then
        (1 / 6) * fBar 2 + (1 / 12) * (fBar 4 + fBar 5)
      else
        (1 / 24) * (fBar 4 - fBar 5) := by
  rw [adjointStress_def, sum_fin9]
  simp only [d2q9_weight_apply, d2q9_vel_apply, assembleBoundaryAdjoint_apply,
    alksBottomBoundarySol_apply]
  fin_cases α <;> fin_cases β
  · simp only [Fin.isValue]; norm_num; ring
  · simp only [Fin.isValue]; norm_num; ring
  · simp only [Fin.isValue]; norm_num; ring
  · simp only [Fin.isValue]; norm_num; ring

/-- Exact closed-form optimal boundary residual vector at `alksBottomBoundarySol A fBar`
(independent of `A`). -/
theorem inletBoundaryResidual_alksBottomBoundarySol (A : ℝ) (fBar : Fin 6 → ℝ) (i : Fin 9) :
    inletBoundaryResidual A
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2))
        (WithLp.toLp 2 ![alksBottomBoundarySol A fBar 3, alksBottomBoundarySol A fBar 4]) i =
      (![
        0,
        (fBar 4 - fBar 5) / 4,
        (-2 * fBar 2 + fBar 4 + fBar 5) / 3,
        -(fBar 4 - fBar 5) / 4,
        0,
        (4 * fBar 2 - 5 * fBar 4 + fBar 5) / 12,
        (4 * fBar 2 + fBar 4 - 5 * fBar 5) / 12,
        0,
        0
      ] : Fin 9 → ℝ) i := by
  rw [inletBoundaryResidual_eq_system]
  exact alksBoundary_system_sub_rhs_sol A fBar i

/-- The optimal boundary residual vanishes identically on the index set `{0, 4, 7, 8}` for every
`A` and `fBar`. -/
theorem inletBoundaryResidual_alksBottomBoundarySol_vanish_on (A : ℝ) (fBar : Fin 6 → ℝ)
    {i : Fin 9} (hi : i ∈ ({0, 4, 7, 8} : Finset (Fin 9))) :
    inletBoundaryResidual A
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2))
        (WithLp.toLp 2 ![alksBottomBoundarySol A fBar 3, alksBottomBoundarySol A fBar 4]) i =
      0 := by
  rw [inletBoundaryResidual_alksBottomBoundarySol]
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rfl
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · rfl
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rfl
      · rw [Finset.mem_singleton.mp hi]; rfl

/-- The optimal boundary residual vanishes identically across all 9 directions if and only if
`f̃₂ = f̃₅ = f̃₆` (`fBar 2 = fBar 4 ∧ fBar 4 = fBar 5`). -/
theorem inletBoundaryResidual_alksBottomBoundarySol_eq_zero_iff (A : ℝ) (fBar : Fin 6 → ℝ) :
    (∀ i : Fin 9,
      inletBoundaryResidual A
        (assembleBoundaryAdjoint fBar (alksBottomBoundarySol A fBar 0)
          (alksBottomBoundarySol A fBar 1) (alksBottomBoundarySol A fBar 2))
        (WithLp.toLp 2 ![alksBottomBoundarySol A fBar 3, alksBottomBoundarySol A fBar 4]) i =
        0) ↔
      fBar 2 = fBar 4 ∧ fBar 4 = fBar 5 := by
  simp_rw [inletBoundaryResidual_alksBottomBoundarySol]
  constructor
  · intro h
    have h1 : (fBar 4 - fBar 5) / 4 = 0 := by simpa using h 1
    have h2 : (-2 * fBar 2 + fBar 4 + fBar 5) / 3 = 0 := by simpa using h 2
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨h24, h45⟩ i
    fin_cases i <;> simp <;> linarith

/-- **Strict overdeterminedness.** For known data `f̃₂ = 1` (`fBar = ![0, 0, 1, 0, 0, 0]`), the
squared residual norm is at least `2 / 3` for every `A : ℝ` and `x : EuclideanSpace ℝ (Fin 5)`,
so no exact zero-residual solution exists. -/
theorem exists_no_exact_boundary_solution (A : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    let fBar : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    2 / 3 ≤ ‖(alksBoundarySystemMatrix A).toEuclideanLin x - alksBoundaryRhs A fBar‖ ^ 2 ∧
      (alksBoundarySystemMatrix A).toEuclideanLin x ≠ alksBoundaryRhs A fBar := by
  intro fBar
  have hmin : ‖(alksBoundarySystemMatrix A).toEuclideanLin (alksBottomBoundarySol A fBar) -
        alksBoundaryRhs A fBar‖ ^ 2 ≤
      ‖(alksBoundarySystemMatrix A).toEuclideanLin x - alksBoundaryRhs A fBar‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (isLeastSquaresSol_alksBottomBoundarySol A fBar x)
  have hval : ‖(alksBoundarySystemMatrix A).toEuclideanLin (alksBottomBoundarySol A fBar) -
      alksBoundaryRhs A fBar‖ ^ 2 = 2 / 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, alksBoundary_system_sub_rhs_sol]
    rw [sum_fin9]
    norm_num [fBar]
  have hle : 2 / 3 ≤ ‖(alksBoundarySystemMatrix A).toEuclideanLin x - alksBoundaryRhs A fBar‖ ^ 2 :=
    hval ▸ hmin
  refine ⟨hle, fun heq ↦ ?_⟩
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hle
  norm_num at hle

/-! ### 4. Printed Matrix Index Discrepancy and Six-Row vs Nine-Row Clarification -/

/-- Literal printed matrix `M` from Eq. (288), containing the repeated index `c_{jβ} c_{jβ}` in
place of `c_{jβ} c_{iβ}`. -/
noncomputable def paperLiteralBoundaryMatrixM (A : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
      2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel j⟫_ℝ

theorem paperLiteralBoundaryMatrixM_def (A : ℝ) :
    paperLiteralBoundaryMatrixM A =
      Matrix.of fun i j ↦
        (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
          2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel j⟫_ℝ :=
  rfl

@[simp]
theorem paperLiteralBoundaryMatrixM_apply (A : ℝ) (i j : Fin 9) :
    paperLiteralBoundaryMatrixM A i j =
      (if i = j then ⟪bottomNormal, d2q9.vel i⟫_ℝ else 0) -
        2 * A * d2q9.weight j * ⟪bottomNormal, d2q9.vel j⟫_ℝ * ⟪d2q9.vel j, d2q9.vel j⟫_ℝ := rfl

private lemma paperLiteralBoundaryMatrixM_eval (A : ℝ) (i j : Fin 9) :
    paperLiteralBoundaryMatrixM A i j =
      (if i = j then (![0, 0, -1, 0, 1, -1, -1, 1, 1] : Fin 9 → ℝ) i else 0) -
        2 * A * d2q9.weight j * (![0, 0, -1, 0, 1, -1, -1, 1, 1] : Fin 9 → ℝ) j *
          ((![0, 1, 0, -1, 0, 1, -1, -1, 1] : Fin 9 → ℝ) j ^ 2 +
          (![0, 0, 1, 0, -1, 1, 1, -1, -1] : Fin 9 → ℝ) j ^ 2) := by
  rw [paperLiteralBoundaryMatrixM_apply, inner_bottomNormal_d2q9_vel, inner_bottomNormal_d2q9_vel,
    inner_fin2_eq, d2q9_vel_zero, d2q9_vel_one]
  ring

private lemma paperLiteralBoundaryMatrixM_mul_selectorA_apply (A : ℝ) (i : Fin 9) (k : Fin 3) :
    (paperLiteralBoundaryMatrixM A * selectorA) i k =
      paperLiteralBoundaryMatrixM A i (unknownIdx k) := by
  rw [Matrix.mul_apply]
  simp only [selectorA_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma paperLiteralBoundaryMatrixM_mul_selectorB_apply (A : ℝ) (i : Fin 9) (k : Fin 6) :
    (paperLiteralBoundaryMatrixM A * selectorB) i k =
      paperLiteralBoundaryMatrixM A i (knownIdx k) := by
  rw [Matrix.mul_apply]
  simp only [selectorB_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- **Matrix `M` index discrepancy witness.** At `A = 1`, the literal printed matrix has entry
`(0, 2)` equal to `2 / 9` rather than `0`, and for `f̃₂ = 1` (`fBar = ![0, 0, 1, 0, 0, 0]`),
`alksBottomBoundarySol 1 fBar` fails the normal equations of the literal printed system
`[paperLiteralBoundaryMatrixM 1 * selectorA | boundaryMatrixN]`. -/
theorem erratum_matrixM_index_typo :
    let fBar : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    let C_lit : Matrix (Fin 9) (Fin 5) ℝ :=
      Matrix.of fun (i : Fin 9) (j : Fin 5) ↦
        if h : j.val < 3 then
          (paperLiteralBoundaryMatrixM 1 * selectorA) i ⟨j.val, h⟩
        else
          boundaryMatrixN i ⟨j.val - 3, by omega⟩
    let b_lit : EuclideanSpace ℝ (Fin 9) :=
      WithLp.toLp 2 (-((paperLiteralBoundaryMatrixM 1 * selectorB) *ᵥ fBar))
    paperLiteralBoundaryMatrixM 1 0 2 = 2 / 9 ∧
      boundaryMatrixM 1 0 2 = 0 ∧
      paperLiteralBoundaryMatrixM 1 0 2 ≠ boundaryMatrixM 1 0 2 ∧
      (C_litᴴ * C_lit) *ᵥ (alksBottomBoundarySol 1 fBar).ofLp ≠ C_litᴴ *ᵥ b_lit.ofLp := by
  intro fBar C_lit b_lit
  have hMlit : paperLiteralBoundaryMatrixM 1 0 2 = 2 / 9 := by
    rw [paperLiteralBoundaryMatrixM_eval]
    norm_num [d2q9_weight_apply]
  have hMexact : boundaryMatrixM 1 0 2 = 0 := by
    rw [boundaryMatrixM_eval]
    norm_num [d2q9_weight_apply]
  refine ⟨hMlit, hMexact, by linarith, fun hnorm ↦ ?_⟩
  have hcoord := congrFun hnorm 0
  have hC_col : ∀ i : Fin 9, C_litᴴ 0 i =
      (![-(2 / 9), -(2 / 9), -(2 / 9), -(2 / 9), 7 / 9,
        -(2 / 9), -(2 / 9), -(2 / 9), -(2 / 9)] : Fin 9 → ℝ) i := by
    intro i
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [C_lit]
    rw [Matrix.of_apply]
    simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
      paperLiteralBoundaryMatrixM_mul_selectorA_apply, paperLiteralBoundaryMatrixM_eval,
      unknownIdx_apply, d2q9_weight_apply]
    fin_cases i <;> norm_num
  have hCx : ∀ i : Fin 9, (C_lit *ᵥ (alksBottomBoundarySol 1 fBar).ofLp) i =
      (![-(4 / 27), -(4 / 27), -(4 / 27), -(4 / 27), 5 / 27,
        -(4 / 27), -(4 / 27), 5 / 27, 5 / 27] : Fin 9 → ℝ) i := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    dsimp only [C_lit]
    simp only [Matrix.of_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte, Fin.val_one,
      Fin.val_two, Fin.isValue, Nat.reduceSub, paperLiteralBoundaryMatrixM_mul_selectorA_apply,
      boundaryMatrixN_apply, paperLiteralBoundaryMatrixM_eval, unknownIdx_apply,
      d2q9_weight_apply, alksBottomBoundarySol_apply]
    fin_cases i <;> norm_num [fBar, d2q9_vel_apply]
  have hb : ∀ i : Fin 9, b_lit.ofLp i =
      (![-(2 / 9), -(2 / 9), 7 / 9, -(2 / 9), -(2 / 9),
        -(2 / 9), -(2 / 9), -(2 / 9), -(2 / 9)] : Fin 9 → ℝ) i := by
    intro i
    dsimp only [b_lit]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      paperLiteralBoundaryMatrixM_mul_selectorB_apply, paperLiteralBoundaryMatrixM_eval,
      knownIdx_apply, d2q9_weight_apply]
    fin_cases i <;> norm_num [fBar]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    sum_fin9, sum_fin9] at hcoord
  simp_rw [hC_col, hCx, hb] at hcoord
  norm_num at hcoord

/-- **Six-row vs nine-row least-squares separation.** At `A = 0` and `f̃₅ = 1`
(`fBar = ![0, 0, 0, 0, 1, 0]`), the 9-row solution `alksBottomBoundarySol 0 fBar` gives
`f̃₇ = 7 / 12` and `μ̃_x = 1 / 4`, whereas restricting the system strictly to the six rows
`{2, 4, 5, 6, 7, 8}` yields the strictly smaller 6-row least-squares minimizer
`(1 / 3, 5 / 6, -1 / 6, 1 / 2, 1 / 3)` (`1 / 6 < 7 / 24`). -/
theorem erratum_six_row_vs_nine_row_least_squares :
    let fBar : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]
    let rows6 : Fin 6 → Fin 9 := ![2, 4, 5, 6, 7, 8]
    let C₆ : Matrix (Fin 6) (Fin 5) ℝ := (alksBoundarySystemMatrix 0).submatrix rows6 id
    let b₆ : EuclideanSpace ℝ (Fin 6) :=
      WithLp.toLp 2 (fun k ↦ alksBoundaryRhs 0 fBar (rows6 k))
    let x₆ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1 / 3, 5 / 6, -1 / 6, 1 / 2, 1 / 3]
    alksBottomBoundarySol 0 fBar 1 = 7 / 12 ∧
      alksBottomBoundarySol 0 fBar 3 = 1 / 4 ∧
      C₆.IsLeastSquaresSol b₆ x₆ ∧
      ‖C₆.toEuclideanLin x₆ - b₆‖ ^ 2 = 1 / 6 ∧
      ‖C₆.toEuclideanLin (alksBottomBoundarySol 0 fBar) - b₆‖ ^ 2 = 7 / 24 ∧
      (1 / 6 : ℝ) < 7 / 24 := by
  intro fBar rows6 C₆ b₆ x₆
  have h1 : alksBottomBoundarySol 0 fBar 1 = 7 / 12 := by
    simp only [alksBottomBoundarySol_apply, fBar]
    norm_num
  have h3 : alksBottomBoundarySol 0 fBar 3 = 1 / 4 := by
    simp only [alksBottomBoundarySol_apply, fBar]
    norm_num
  have hC₆ : ∀ (x : EuclideanSpace ℝ (Fin 5)) (k : Fin 6),
      (C₆.toEuclideanLin x) k = ((alksBoundarySystemMatrix 0).toEuclideanLin x) (rows6 k) := by
    intro x k
    change (C₆ *ᵥ x.ofLp) k = ((alksBoundarySystemMatrix 0) *ᵥ x.ofLp) (rows6 k)
    rfl
  have hx₆_res : ∀ k : Fin 6, (C₆.toEuclideanLin x₆ - b₆) k =
      (![1 / 3, 0, -1 / 6, -1 / 6, 0, 0] : Fin 6 → ℝ) k := by
    intro k
    rw [PiLp.sub_apply, hC₆, alksBoundarySystemMatrix_toEuclideanLin_eval]
    simp only [b₆, alksBoundaryRhs_eval, x₆, fBar]
    fin_cases k <;> norm_num [rows6]
  have hx₉_res : ∀ k : Fin 6, (C₆.toEuclideanLin (alksBottomBoundarySol 0 fBar) - b₆) k =
      (![1 / 3, 0, -5 / 12, 1 / 12, 0, 0] : Fin 6 → ℝ) k := by
    intro k
    rw [PiLp.sub_apply, hC₆]
    exact (alksBoundary_system_sub_rhs_sol 0 fBar (rows6 k)).trans (by
      fin_cases k <;> norm_num [rows6, fBar])
  have hls₆ : C₆.IsLeastSquaresSol b₆ x₆ := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, ← sub_eq_zero, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_sub]
    ext j
    have hdiff : C₆ *ᵥ x₆.ofLp - b₆.ofLp = ![1 / 3, 0, -1 / 6, -1 / 6, 0, 0] := by
      ext k
      simpa [Matrix.toLpLin_apply] using hx₆_res k
    rw [Pi.zero_apply, hdiff, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hcol : ∀ k : Fin 6, C₆ᴴ j k =
        ((alksBoundarySystemMatrix 0).toEuclideanLin (EuclideanSpace.single j 1)) (rows6 k) := by
      intro k
      rw [Matrix.conjTranspose_apply, star_trivial]
      dsimp only [C₆]
      rw [Matrix.submatrix_apply, id_eq]
      change alksBoundarySystemMatrix 0 (rows6 k) j =
        ((alksBoundarySystemMatrix 0) *ᵥ (EuclideanSpace.single j 1).ofLp) (rows6 k)
      rw [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
      rfl
    simp_rw [hcol, alksBoundarySystemMatrix_toEuclideanLin_eval]
    fin_cases j <;> norm_num [rows6]
  have hn₆ : ‖C₆.toEuclideanLin x₆ - b₆‖ ^ 2 = 1 / 6 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hx₆_res, Fin.sum_univ_six]
    norm_num
  have hn₉ : ‖C₆.toEuclideanLin (alksBottomBoundarySol 0 fBar) - b₆‖ ^ 2 = 7 / 24 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hx₉_res, Fin.sum_univ_six]
    norm_num
  exact ⟨h1, h3, hls₆, hn₆, hn₉, by norm_num⟩

end Papers.arxiv_2411_03090

end
