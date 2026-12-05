module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2401_03147.Quadrature2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.NormNum

/-!
# 2D Tailored Finite Point Method Cell Basis and Exact Transport Solutions

Formalizes the 2D Tailored Finite Point Method (TFPM) cell geometry, constant-coefficient
discrete-ordinate radiative transport PDE, exponential and zero-absorption polynomial basis modes,
directional half-range evaluation subblocks, and closed-form four-direction (`N = 1`) eigenbases
from Section 2.3 of `arXiv:2401.03147v1` (`main.tex`), verified under standard
Lean axioms (the oblique plane-wave benchmark of Section 5 Example 2 lives in `Example2D.lean`).

## Main declarations

- `Papers.arxiv_2401_03147.Cell2D`, `Cell2D.midX`, `Cell2D.midY`, `Cell2D.matLambdaC`,
  `Cell2D.matLambdaS`, `Cell2D.obliqueEigMatrix`, `Cell2D.SolvesPDE`: Cartesian 2D cell geometry
  and constant-coefficient discrete-ordinate transport PDE expressed via directional `HasDerivAt`
  partial derivatives.
- `Papers.arxiv_2401_03147.Mode2D`, `Mode2D.eval`, `Mode2D.IsBasisMode`, `Mode2D.solvesPDE`,
  `Mode2D.expX_abs_le_on_cell`, `Mode2D.expY_abs_le_on_cell`: horizontal and vertical exponential
  eigenmodes together with the four zero-absorption polynomial modes (`1`, `x`, `y`, `x y`), exact
  cell-PDE verification, and uniform boundary-layer boundedness on `[xL, xR] × [yB, yT]`.
- `Papers.arxiv_2401_03147.CellBasis2D`, `CellBasis2D.matrixAt`, `CellBasis2D.eval`,
  `CellBasis2D.eval_solvesPDE`: bundled `2 * Mbar`-mode cell basis generating the `Mbar × 2 * Mbar`
  fundamental solution matrix `A_{i,j}(x, y)`.
- `Papers.arxiv_2401_03147.posCMatrixAt`, `negCMatrixAt`, `posSMatrixAt`, `negSMatrixAt`,
  `matrixAt_mulVec_eq_iff_c`, `matrixAt_mulVec_eq_iff_s`: inflow/outflow half-range subblock
  evaluation matrices on `BalancedQuad2D q` and full interface splitting equivalences.
- `Papers.arxiv_2401_03147.sn2D_one_cellBasis`, `snBalanced2D_one_cellBasis`,
  `sn2D_one_cEigenvectors_linearIndependent`, `sn2D_one_sEigenvectors_linearIndependent`:
  closed-form eight-mode cell basis for the four-direction (`N = 1`) 2D $S_N$ quadrature rule across
  both absorbing (`0 < σ_a`) and pure-scattering (`σ_a = 0`) regimes.

## Source correspondence

- Section 2.3: `Cell2D`, `Cell2D.matLambdaC`, `Cell2D.matLambdaS`, `Cell2D.SolvesPDE`,
  `Mode2D`, `Mode2D.eval`, `Mode2D.IsBasisMode`, `Mode2D.solvesPDE`, `CellBasis2D`,
  `posCMatrixAt`, `negCMatrixAt`, `posSMatrixAt`, `negSMatrixAt`, `sn2D_one_cellBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Real Finset

/-! ### 1. 2D Cartesian Cell Geometry, Eigenmatrices, and Discrete-Ordinate PDE -/

/-- A 2D Cartesian transport cell `[xL, xR] × [yB, yT]` equipped with constant cell-averaged total
cross section `sigmaT > 0`, absorption cross section `sigmaA ≥ 0`, and rescaled mean free path
`eps > 0`. -/
@[ext]
structure Cell2D where
  /-- Left horizontal coordinate of the cell. -/
  xL : ℝ
  /-- Right horizontal coordinate of the cell. -/
  xR : ℝ
  /-- Bottom vertical coordinate of the cell. -/
  yB : ℝ
  /-- Top vertical coordinate of the cell. -/
  yT : ℝ
  /-- Cell-averaged total cross section `σ_T > 0`. -/
  sigmaT : ℝ
  /-- Cell-averaged absorption cross section `σ_a ≥ 0`. -/
  sigmaA : ℝ
  /-- Cell-averaged rescaled mean free path `ε > 0`. -/
  eps : ℝ
  /-- Strict horizontal cell width `xL < xR`. -/
  xL_lt_xR : xL < xR
  /-- Strict vertical cell height `yB < yT`. -/
  yB_lt_yT : yB < yT
  /-- Strict positivity of the total cross section. -/
  sigmaT_pos : 0 < sigmaT
  /-- Nonnegativity of the absorption cross section. -/
  sigmaA_nonneg : 0 ≤ sigmaA
  /-- Strict positivity of the rescaled mean free path. -/
  eps_pos : 0 < eps

namespace Cell2D

/-- Horizontal edge midpoint `(xL + xR) / 2` of a 2D Cartesian cell. -/
noncomputable def midX (C : Cell2D) : ℝ :=
  (C.xL + C.xR) / 2

/-- Unfolding formula for `Cell2D.midX`. -/
theorem midX_def (C : Cell2D) : C.midX = (C.xL + C.xR) / 2 := rfl

/-- Vertical edge midpoint `(yB + yT) / 2` of a 2D Cartesian cell. -/
noncomputable def midY (C : Cell2D) : ℝ :=
  (C.yB + C.yT) / 2

/-- Unfolding formula for `Cell2D.midY`. -/
theorem midY_def (C : Cell2D) : C.midY = (C.yB + C.yT) / 2 := rfl

/-- The horizontal midpoint `midX` lies strictly inside `(xL, xR)`. -/
theorem midX_mem_Ioo (C : Cell2D) : C.midX ∈ Set.Ioo C.xL C.xR := by
  rw [midX_def]
  exact ⟨by linarith [C.xL_lt_xR], by linarith [C.xL_lt_xR]⟩

/-- The vertical midpoint `midY` lies strictly inside `(yB, yT)`. -/
theorem midY_mem_Ioo (C : Cell2D) : C.midY ∈ Set.Ioo C.yB C.yT := by
  rw [midY_def]
  exact ⟨by linarith [C.yB_lt_yT], by linarith [C.yB_lt_yT]⟩

/-- The horizontal midpoint `midX` belongs to the closed interval `[xL, xR]`. -/
theorem midX_mem_Icc (C : Cell2D) : C.midX ∈ Set.Icc C.xL C.xR :=
  Set.Ioo_subset_Icc_self C.midX_mem_Ioo

/-- The vertical midpoint `midY` belongs to the closed interval `[yB, yT]`. -/
theorem midY_mem_Icc (C : Cell2D) : C.midY ∈ Set.Icc C.yB C.yT :=
  Set.Ioo_subset_Icc_self C.midY_mem_Ioo

/-- Horizontal discrete-ordinate transport eigenmatrix
`diag(c)⁻¹ * ((σ_T - ε² σ_a) W - σ_T I)` on `C`. -/
noncomputable def matLambdaC {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  transportEigMatrix Q.c Q.omega C.sigmaT C.sigmaA C.eps

/-- Unfolding formula for `Cell2D.matLambdaC`. -/
theorem matLambdaC_def {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    C.matLambdaC Q = transportEigMatrix Q.c Q.omega C.sigmaT C.sigmaA C.eps := rfl

/-- Vertical discrete-ordinate transport eigenmatrix
`diag(s)⁻¹ * ((σ_T - ε² σ_a) W - σ_T I)` on `C`. -/
noncomputable def matLambdaS {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  transportEigMatrix Q.s Q.omega C.sigmaT C.sigmaA C.eps

/-- Unfolding formula for `Cell2D.matLambdaS`. -/
theorem matLambdaS_def {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    C.matLambdaS Q = transportEigMatrix Q.s Q.omega C.sigmaT C.sigmaA C.eps := rfl

/-- Oblique discrete-ordinate transport eigenmatrix
`diag(cosθ c + sinθ s)⁻¹ * ((σ_T - ε² σ_a) W - σ_T I)` along direction `(cosθ, sinθ)`. -/
noncomputable def obliqueEigMatrix {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (cosθ sinθ : ℝ) : Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  transportEigMatrix (fun m ↦ cosθ * Q.c m + sinθ * Q.s m) Q.omega C.sigmaT C.sigmaA C.eps

/-- Unfolding formula for `Cell2D.obliqueEigMatrix`. -/
theorem obliqueEigMatrix_def {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (cosθ sinθ : ℝ) :
    C.obliqueEigMatrix Q cosθ sinθ =
      transportEigMatrix (fun m ↦ cosθ * Q.c m + sinθ * Q.s m)
        Q.omega C.sigmaT C.sigmaA C.eps :=
  rfl

/-- Predicate stating that an angular flux field `ψ : ℝ → ℝ → Fin Mbar → ℝ` has coordinate partial
derivatives `dx` and `dy` everywhere on `ℝ²` satisfying the constant-coefficient 2D
discrete-ordinate radiative transport equation
`c_m ∂_x ψ_m + s_m ∂_y ψ_m + (σ_T / ε) ψ_m = (σ_T / ε - ε σ_a) ∑ ω_k ψ_k`. -/
def SolvesPDE {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (ψ : ℝ → ℝ → Fin Mbar → ℝ) : Prop :=
  ∀ x y : ℝ, ∀ m : Fin Mbar,
    ∃ dx dy : ℝ,
      HasDerivAt (fun t ↦ ψ t y m) dx x ∧
      HasDerivAt (fun t ↦ ψ x t m) dy y ∧
      Q.c m * dx + Q.s m * dy + (C.sigmaT / C.eps) * ψ x y m =
        (C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k : Fin Mbar, Q.omega k * ψ x y k

/-- Unfolding equality for `Cell2D.SolvesPDE`. -/
theorem solvesPDE_def {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (ψ : ℝ → ℝ → Fin Mbar → ℝ) :
    C.SolvesPDE Q ψ =
      (∀ x y : ℝ, ∀ m : Fin Mbar,
        ∃ dx dy : ℝ,
          HasDerivAt (fun t ↦ ψ t y m) dx x ∧
          HasDerivAt (fun t ↦ ψ x t m) dy y ∧
          Q.c m * dx + Q.s m * dy + (C.sigmaT / C.eps) * ψ x y m =
            (C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k : Fin Mbar, Q.omega k * ψ x y k) :=
  rfl

/-- Equivalence form of `Cell2D.SolvesPDE`. -/
theorem solvesPDE_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (ψ : ℝ → ℝ → Fin Mbar → ℝ) :
    C.SolvesPDE Q ψ ↔
      ∀ x y : ℝ, ∀ m : Fin Mbar,
        ∃ dx dy : ℝ,
          HasDerivAt (fun t ↦ ψ t y m) dx x ∧
          HasDerivAt (fun t ↦ ψ x t m) dy y ∧
          Q.c m * dx + Q.s m * dy + (C.sigmaT / C.eps) * ψ x y m =
            (C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k : Fin Mbar, Q.omega k * ψ x y k :=
  Iff.rfl

/-- The identically zero angular flux field solves the homogeneous 2D cell PDE. -/
theorem SolvesPDE.zero {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    C.SolvesPDE Q (fun _ _ _ ↦ 0) := by
  intro x y _
  refine ⟨0, 0, hasDerivAt_const x 0, hasDerivAt_const y 0, ?_⟩
  simp

/-- Pointwise sums of solutions to `Cell2D.SolvesPDE` solve `Cell2D.SolvesPDE`. -/
theorem SolvesPDE.add {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    {ψ₁ ψ₂ : ℝ → ℝ → Fin Mbar → ℝ}
    (h₁ : C.SolvesPDE Q ψ₁) (h₂ : C.SolvesPDE Q ψ₂) :
    C.SolvesPDE Q (fun x y m ↦ ψ₁ x y m + ψ₂ x y m) := by
  intro x y m
  obtain ⟨dx₁, dy₁, hdx₁, hdy₁, hbal₁⟩ := h₁ x y m
  obtain ⟨dx₂, dy₂, hdx₂, hdy₂, hbal₂⟩ := h₂ x y m
  refine ⟨dx₁ + dx₂, dy₁ + dy₂, hdx₁.add hdx₂, hdy₁.add hdy₂, ?_⟩
  have hsum : (∑ k : Fin Mbar, Q.omega k * (ψ₁ x y k + ψ₂ x y k)) =
      (∑ k : Fin Mbar, Q.omega k * ψ₁ x y k) + ∑ k : Fin Mbar, Q.omega k * ψ₂ x y k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _
  rw [hsum]
  linarith

/-- Scalar multiples of solutions to `Cell2D.SolvesPDE` solve `Cell2D.SolvesPDE`. -/
theorem SolvesPDE.const_mul {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    {ψ : ℝ → ℝ → Fin Mbar → ℝ} (a : ℝ) (h : C.SolvesPDE Q ψ) :
    C.SolvesPDE Q (fun x y m ↦ a * ψ x y m) := by
  intro x y m
  obtain ⟨dx, dy, hdx, hdy, hbal⟩ := h x y m
  refine ⟨a * dx, a * dy, hdx.const_mul a, hdy.const_mul a, ?_⟩
  have hsum : (∑ k : Fin Mbar, Q.omega k * (a * ψ x y k)) =
      a * ∑ k : Fin Mbar, Q.omega k * ψ x y k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  calc Q.c m * (a * dx) + Q.s m * (a * dy) + (C.sigmaT / C.eps) * (a * ψ x y m)
      = a * (Q.c m * dx + Q.s m * dy + (C.sigmaT / C.eps) * ψ x y m) := by ring
    _ = a * ((C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k, Q.omega k * ψ x y k) := by rw [hbal]
    _ = (C.sigmaT / C.eps - C.eps * C.sigmaA) * (a * ∑ k, Q.omega k * ψ x y k) := by ring

/-- Finite linear combinations of solutions to `Cell2D.SolvesPDE` solve `Cell2D.SolvesPDE`. -/
theorem SolvesPDE.finset_sum {ι : Type*} {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (s : Finset ι) {f : ι → ℝ → ℝ → Fin Mbar → ℝ}
    (hf : ∀ i ∈ s, C.SolvesPDE Q (f i)) :
    C.SolvesPDE Q (fun x y m ↦ ∑ i ∈ s, f i x y m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using SolvesPDE.zero C Q
  | @insert a s ha ih =>
    have hhead : C.SolvesPDE Q (f a) := hf a (Finset.mem_insert_self a s)
    have htail : C.SolvesPDE Q (fun x y m ↦ ∑ i ∈ s, f i x y m) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := hhead.add htail
    have hfun : (fun x y m ↦ ∑ i ∈ insert a s, f i x y m) =
        (fun x y m ↦ f a x y m + ∑ i ∈ s, f i x y m) := by
      ext x y m
      exact Finset.sum_insert ha
    exact hfun ▸ hadd

end Cell2D

/-! ### 2. 2D TFPM Cell Basis Modes, Uniform Layer Bounds, and Fundamental Matrix -/

/-- An individual 2D TFPM cell basis mode: a horizontal or vertical boundary-anchored exponential
eigenmode, or one of the four polynomial modes used when `σ_a = 0`. -/
inductive Mode2D (Mbar : ℕ) where
  /-- Horizontal exponential mode `exp(lam * (x - x₀) / ε) ξ` anchored at `xL` (`lam < 0`) or `xR`
  (`0 ≤ lam`). -/
  | expX (lam : ℝ) (xi : Fin Mbar → ℝ)
  /-- Vertical exponential mode `exp(nu * (y - y₀) / ε) η` anchored at `yB` (`nu < 0`) or `yT`
  (`0 ≤ nu`). -/
  | expY (nu : ℝ) (eta : Fin Mbar → ℝ)
  /-- Constant isotropic polynomial mode `1` for `σ_a = 0`. -/
  | poly1
  /-- Horizontal linear polynomial mode `(σ_T / ε) x - c_m` for `σ_a = 0`. -/
  | polyX
  /-- Vertical linear polynomial mode `(σ_T / ε) y - s_m` for `σ_a = 0`. -/
  | polyY
  /-- Bilinear polynomial mode `(σ_T / ε) x y - s_m x - c_m y + (2 ε / σ_T) c_m s_m` for
  `σ_a = 0`. -/
  | polyXY

namespace Mode2D

/-- Evaluate a `Mode2D Mbar` basis function at spatial point `(x, y)` and ordinate `m`. -/
noncomputable def eval {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Mode2D Mbar → ℝ → ℝ → Fin Mbar → ℝ
  | .expX lam xi => fun x _ m ↦
      Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps) * xi m
  | .expY nu eta => fun _ y m ↦
      Real.exp (nu * (y - (if nu < 0 then C.yB else C.yT)) / C.eps) * eta m
  | .poly1 => fun _ _ _ ↦ 1
  | .polyX => fun x _ m ↦ (C.sigmaT / C.eps) * x - Q.c m
  | .polyY => fun _ y m ↦ (C.sigmaT / C.eps) * y - Q.s m
  | .polyXY => fun x y m ↦
      (C.sigmaT / C.eps) * x * y - Q.s m * x - Q.c m * y +
        (2 * C.eps / C.sigmaT) * (Q.c m * Q.s m)

@[simp, grind =]
theorem eval_expX {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (lam : ℝ)
    (xi : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) :
    (Mode2D.expX lam xi).eval C Q x y m =
      Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps) * xi m :=
  rfl

@[simp, grind =]
theorem eval_expY {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (nu : ℝ)
    (eta : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) :
    (Mode2D.expY nu eta).eval C Q x y m =
      Real.exp (nu * (y - (if nu < 0 then C.yB else C.yT)) / C.eps) * eta m :=
  rfl

@[simp, grind =]
theorem eval_poly1 {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (x y : ℝ) (m : Fin Mbar) :
    (Mode2D.poly1 : Mode2D Mbar).eval C Q x y m = 1 :=
  rfl

@[simp, grind =]
theorem eval_polyX {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (x y : ℝ) (m : Fin Mbar) :
    Mode2D.polyX.eval C Q x y m = (C.sigmaT / C.eps) * x - Q.c m :=
  rfl

@[simp, grind =]
theorem eval_polyY {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (x y : ℝ) (m : Fin Mbar) :
    Mode2D.polyY.eval C Q x y m = (C.sigmaT / C.eps) * y - Q.s m :=
  rfl

@[simp, grind =]
theorem eval_polyXY {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (x y : ℝ) (m : Fin Mbar) :
    Mode2D.polyXY.eval C Q x y m =
      (C.sigmaT / C.eps) * x * y - Q.s m * x - Q.c m * y +
        (2 * C.eps / C.sigmaT) * (Q.c m * Q.s m) :=
  rfl

/-- Predicate characterizing admissible 2D TFPM cell basis modes: nonzero eigenpairs with nonzero
eigenvalues of `matLambdaC` or `matLambdaS`, or zero-absorption polynomial modes under normalized
quadrature moments. -/
def IsBasisMode {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) : Mode2D Mbar → Prop
  | .expX lam xi =>
      (∀ m, Q.c m ≠ 0) ∧ C.matLambdaC Q *ᵥ xi = lam • xi ∧ lam ≠ 0 ∧ xi ≠ 0
  | .expY nu eta =>
      (∀ m, Q.s m ≠ 0) ∧ C.matLambdaS Q *ᵥ eta = nu • eta ∧ nu ≠ 0 ∧ eta ≠ 0
  | .poly1 =>
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1)
  | .polyX =>
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧ (∑ k : Fin Mbar, Q.omega k * Q.c k = 0)
  | .polyY =>
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧ (∑ k : Fin Mbar, Q.omega k * Q.s k = 0)
  | .polyXY =>
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.c k = 0) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.s k = 0) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.c k * Q.s k = 0)

@[simp, grind =]
theorem isBasisMode_expX_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (lam : ℝ) (xi : Fin Mbar → ℝ) :
    (Mode2D.expX lam xi).IsBasisMode C Q ↔
      (∀ m, Q.c m ≠ 0) ∧ C.matLambdaC Q *ᵥ xi = lam • xi ∧ lam ≠ 0 ∧ xi ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBasisMode_expY_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    (nu : ℝ) (eta : Fin Mbar → ℝ) :
    (Mode2D.expY nu eta).IsBasisMode C Q ↔
      (∀ m, Q.s m ≠ 0) ∧ C.matLambdaS Q *ᵥ eta = nu • eta ∧ nu ≠ 0 ∧ eta ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBasisMode_poly1_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    (Mode2D.poly1 : Mode2D Mbar).IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) :=
  Iff.rfl

@[simp, grind =]
theorem isBasisMode_polyX_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Mode2D.polyX.IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.c k = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isBasisMode_polyY_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Mode2D.polyY.IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.s k = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isBasisMode_polyXY_iff {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) :
    Mode2D.polyXY.IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin Mbar, Q.omega k = 1) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.c k = 0) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.s k = 0) ∧
        (∑ k : Fin Mbar, Q.omega k * Q.c k * Q.s k = 0) :=
  Iff.rfl

/-- Every admissible `Mode2D` basis mode solves the constant-coefficient 2D discrete-ordinate
transport PDE identically on `ℝ²`. -/
theorem solvesPDE {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    {mode : Mode2D Mbar} (hmode : mode.IsBasisMode C Q) :
    C.SolvesPDE Q (mode.eval C Q) := by
  intro x y m
  cases mode with
  | expX lam xi =>
    rcases hmode with ⟨hc, heig, _, _⟩
    simp only [eval_expX]
    set a := if lam < 0 then C.xL else C.xR
    have hlin : HasDerivAt (fun t ↦ lam * (t - a) / C.eps) (lam / C.eps) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul lam).div_const C.eps
    have hdx : HasDerivAt (fun t ↦ Real.exp (lam * (t - a) / C.eps) * xi m)
        (Real.exp (lam * (x - a) / C.eps) * (lam / C.eps) * xi m) x := by
      simpa [mul_assoc] using (hlin.exp).mul_const (xi m)
    have hdy : HasDerivAt (fun _ : ℝ ↦ Real.exp (lam * (x - a) / C.eps) * xi m) 0 y :=
      hasDerivAt_const y _
    refine ⟨_, 0, hdx, hdy, ?_⟩
    rw [C.matLambdaC_def] at heig
    have hbal := transportEigenpair_balance C.eps_pos.ne' hc heig m
    have hsum : (∑ k : Fin Mbar, Q.omega k * (Real.exp (lam * (x - a) / C.eps) * xi k)) =
        Real.exp (lam * (x - a) / C.eps) * ∑ k : Fin Mbar, Q.omega k * xi k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_zero, add_zero]
    calc Q.c m * (Real.exp (lam * (x - a) / C.eps) * (lam / C.eps) * xi m) +
          (C.sigmaT / C.eps) * (Real.exp (lam * (x - a) / C.eps) * xi m)
        = Real.exp (lam * (x - a) / C.eps) *
            (Q.c m * (lam / C.eps) * xi m + (C.sigmaT / C.eps) * xi m) := by ring
      _ = Real.exp (lam * (x - a) / C.eps) *
            ((C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k, Q.omega k * xi k) := by rw [hbal]
      _ = (C.sigmaT / C.eps - C.eps * C.sigmaA) *
            (Real.exp (lam * (x - a) / C.eps) * ∑ k, Q.omega k * xi k) := by ring
  | expY nu eta =>
    rcases hmode with ⟨hs, heig, _, _⟩
    simp only [eval_expY]
    set b := if nu < 0 then C.yB else C.yT
    have hlin : HasDerivAt (fun t ↦ nu * (t - b) / C.eps) (nu / C.eps) y := by
      simpa using (((hasDerivAt_id y).sub_const b).const_mul nu).div_const C.eps
    have hdx : HasDerivAt (fun _ : ℝ ↦ Real.exp (nu * (y - b) / C.eps) * eta m) 0 x :=
      hasDerivAt_const x _
    have hdy : HasDerivAt (fun t ↦ Real.exp (nu * (t - b) / C.eps) * eta m)
        (Real.exp (nu * (y - b) / C.eps) * (nu / C.eps) * eta m) y := by
      simpa [mul_assoc] using (hlin.exp).mul_const (eta m)
    refine ⟨0, _, hdx, hdy, ?_⟩
    rw [C.matLambdaS_def] at heig
    have hbal := transportEigenpair_balance C.eps_pos.ne' hs heig m
    have hsum : (∑ k : Fin Mbar, Q.omega k * (Real.exp (nu * (y - b) / C.eps) * eta k)) =
        Real.exp (nu * (y - b) / C.eps) * ∑ k : Fin Mbar, Q.omega k * eta k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_zero, zero_add]
    calc Q.s m * (Real.exp (nu * (y - b) / C.eps) * (nu / C.eps) * eta m) +
          (C.sigmaT / C.eps) * (Real.exp (nu * (y - b) / C.eps) * eta m)
        = Real.exp (nu * (y - b) / C.eps) *
            (Q.s m * (nu / C.eps) * eta m + (C.sigmaT / C.eps) * eta m) := by ring
      _ = Real.exp (nu * (y - b) / C.eps) *
            ((C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k, Q.omega k * eta k) := by rw [hbal]
      _ = (C.sigmaT / C.eps - C.eps * C.sigmaA) *
            (Real.exp (nu * (y - b) / C.eps) * ∑ k, Q.omega k * eta k) := by ring
  | poly1 =>
    rcases hmode with ⟨hsa, hw⟩
    simp only [eval_poly1]
    refine ⟨0, 0, hasDerivAt_const x 1, hasDerivAt_const y 1, ?_⟩
    have hsum : (∑ k : Fin Mbar, Q.omega k * (1 : ℝ)) = 1 := by simpa using hw
    rw [hsum, hsa]
    ring
  | polyX =>
    rcases hmode with ⟨hsa, hw, hmc⟩
    simp only [eval_polyX]
    have hdx : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * t - Q.c m) (C.sigmaT / C.eps) x := by
      simpa using ((hasDerivAt_id x).const_mul (C.sigmaT / C.eps)).sub_const (Q.c m)
    have hdy : HasDerivAt (fun _ : ℝ ↦ (C.sigmaT / C.eps) * x - Q.c m) 0 y :=
      hasDerivAt_const y _
    refine ⟨_, 0, hdx, hdy, ?_⟩
    have hsum : (∑ k : Fin Mbar, Q.omega k * ((C.sigmaT / C.eps) * x - Q.c k)) =
        (C.sigmaT / C.eps) * x := by
      have hterm : ∀ k : Fin Mbar,
          Q.omega k * ((C.sigmaT / C.eps) * x - Q.c k) =
            ((C.sigmaT / C.eps) * x) * Q.omega k - Q.omega k * Q.c k := fun k ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hmc]
      ring
    rw [hsum, hsa]
    ring
  | polyY =>
    rcases hmode with ⟨hsa, hw, hms⟩
    simp only [eval_polyY]
    have hdx : HasDerivAt (fun _ : ℝ ↦ (C.sigmaT / C.eps) * y - Q.s m) 0 x :=
      hasDerivAt_const x _
    have hdy : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * t - Q.s m) (C.sigmaT / C.eps) y := by
      simpa using ((hasDerivAt_id y).const_mul (C.sigmaT / C.eps)).sub_const (Q.s m)
    refine ⟨0, _, hdx, hdy, ?_⟩
    have hsum : (∑ k : Fin Mbar, Q.omega k * ((C.sigmaT / C.eps) * y - Q.s k)) =
        (C.sigmaT / C.eps) * y := by
      have hterm : ∀ k : Fin Mbar,
          Q.omega k * ((C.sigmaT / C.eps) * y - Q.s k) =
            ((C.sigmaT / C.eps) * y) * Q.omega k - Q.omega k * Q.s k := fun k ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hms]
      ring
    rw [hsum, hsa]
    ring
  | polyXY =>
    rcases hmode with ⟨hsa, hw, hmc, hms, hmcs⟩
    simp only [eval_polyXY]
    have hdx : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * t * y - Q.s m * t - Q.c m * y +
        (2 * C.eps / C.sigmaT) * (Q.c m * Q.s m))
        ((C.sigmaT / C.eps) * y - Q.s m) x := by
      have h1 : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * t * y) ((C.sigmaT / C.eps) * y) x := by
        simpa [mul_assoc] using ((hasDerivAt_id x).mul_const y).const_mul (C.sigmaT / C.eps)
      have h2 : HasDerivAt (fun t ↦ Q.s m * t) (Q.s m) x := by
        simpa using (hasDerivAt_id x).const_mul (Q.s m)
      exact ((h1.sub h2).sub_const (Q.c m * y)).add_const
        ((2 * C.eps / C.sigmaT) * (Q.c m * Q.s m))
    have hdy : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * x * t - Q.s m * x - Q.c m * t +
        (2 * C.eps / C.sigmaT) * (Q.c m * Q.s m))
        ((C.sigmaT / C.eps) * x - Q.c m) y := by
      have h1 : HasDerivAt (fun t ↦ (C.sigmaT / C.eps) * x * t) ((C.sigmaT / C.eps) * x) y := by
        simpa using (hasDerivAt_id y).const_mul ((C.sigmaT / C.eps) * x)
      have h3 : HasDerivAt (fun t ↦ Q.c m * t) (Q.c m) y := by
        simpa using (hasDerivAt_id y).const_mul (Q.c m)
      exact ((h1.sub_const (Q.s m * x)).sub h3).add_const
        ((2 * C.eps / C.sigmaT) * (Q.c m * Q.s m))
    refine ⟨_, _, hdx, hdy, ?_⟩
    have hsum : (∑ k : Fin Mbar, Q.omega k *
        ((C.sigmaT / C.eps) * x * y - Q.s k * x - Q.c k * y +
          (2 * C.eps / C.sigmaT) * (Q.c k * Q.s k))) =
        (C.sigmaT / C.eps) * x * y := by
      have hrewrite : ∀ k : Fin Mbar,
          Q.omega k * ((C.sigmaT / C.eps) * x * y - Q.s k * x - Q.c k * y +
            (2 * C.eps / C.sigmaT) * (Q.c k * Q.s k)) =
          ((C.sigmaT / C.eps) * x * y) * Q.omega k - x * (Q.omega k * Q.s k) -
            y * (Q.omega k * Q.c k) +
            (2 * C.eps / C.sigmaT) * (Q.omega k * Q.c k * Q.s k) := fun k ↦ by ring
      simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hw, hms, hmc, hmcs]
      ring
    rw [hsum, hsa]
    have hst : C.sigmaT ≠ 0 := C.sigmaT_pos.ne'
    have heps : C.eps ≠ 0 := C.eps_pos.ne'
    field_simp [hst, heps]
    ring

/-- Boundary-anchored `expX` modes satisfy `|(expX lam xi).eval C Q x y m| ≤ |xi m|` uniformly in
`eps > 0` for all `x ∈ [xL, xR]`. -/
theorem expX_abs_le_on_cell {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (lam : ℝ)
    (xi : Fin Mbar → ℝ) {x : ℝ} (hx : x ∈ Set.Icc C.xL C.xR) (y : ℝ) (m : Fin Mbar) :
    |(Mode2D.expX lam xi).eval C Q x y m| ≤ |xi m| := by
  rw [eval_expX, abs_mul, abs_of_pos (Real.exp_pos _)]
  have harg : lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ C.eps_pos.le
    split_ifs with hlt
    · exact mul_nonpos_of_nonpos_of_nonneg hlt.le (sub_nonneg.mpr hx.1)
    · exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hlt) (sub_nonpos.mpr hx.2)
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr harg)

/-- Boundary-anchored `expY` modes satisfy `|(expY nu eta).eval C Q x y m| ≤ |eta m|` uniformly in
`eps > 0` for all `y ∈ [yB, yT]`. -/
theorem expY_abs_le_on_cell {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar) (nu : ℝ)
    (eta : Fin Mbar → ℝ) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc C.yB C.yT) (m : Fin Mbar) :
    |(Mode2D.expY nu eta).eval C Q x y m| ≤ |eta m| := by
  rw [eval_expY, abs_mul, abs_of_pos (Real.exp_pos _)]
  have harg : nu * (y - (if nu < 0 then C.yB else C.yT)) / C.eps ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ C.eps_pos.le
    split_ifs with hlt
    · exact mul_nonpos_of_nonpos_of_nonneg hlt.le (sub_nonneg.mpr hy.1)
    · exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hlt) (sub_nonpos.mpr hy.2)
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr harg)

end Mode2D

/-- A bundled `2 * Mbar`-element cell basis on `C` for a 2D quadrature rule `Q`, forming the
columns of the `Mbar × 2 * Mbar` fundamental solution matrix `A_{i,j}(x, y)`. -/
@[ext]
structure CellBasis2D (Mbar : ℕ) (C : Cell2D) (Q : Quad2D Mbar) where
  /-- The `2 * Mbar` basis modes forming the columns of the fundamental matrix. -/
  modes : Fin (2 * Mbar) → Mode2D Mbar
  /-- Proof that every mode satisfies `Mode2D.IsBasisMode`. -/
  isBasis : ∀ k, (modes k).IsBasisMode C Q

namespace CellBasis2D

/-- Fundamental `Mbar × 2 * Mbar` cell basis evaluation matrix `A_{i,j}(x, y)`. -/
noncomputable def matrixAt {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (x y : ℝ) : Matrix (Fin Mbar) (Fin (2 * Mbar)) ℝ :=
  Matrix.of fun m k ↦ (B.modes k).eval C Q x y m

/-- Unfolding formula for `CellBasis2D.matrixAt`. -/
theorem matrixAt_def {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (x y : ℝ) :
    B.matrixAt x y = Matrix.of fun m k ↦ (B.modes k).eval C Q x y m :=
  rfl

@[simp, grind =]
theorem matrixAt_apply {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (x y : ℝ) (m : Fin Mbar) (k : Fin (2 * Mbar)) :
    B.matrixAt x y m k = (B.modes k).eval C Q x y m :=
  rfl

/-- Evaluate a linear combination `A_{i,j}(x, y) *ᵥ α` of the `2 * Mbar` cell basis modes. -/
noncomputable def eval {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (α : Fin (2 * Mbar) → ℝ) (x y : ℝ) : Fin Mbar → ℝ :=
  B.matrixAt x y *ᵥ α

/-- Unfolding formula for `CellBasis2D.eval`. -/
theorem eval_def {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (α : Fin (2 * Mbar) → ℝ) (x y : ℝ) :
    B.eval α x y = B.matrixAt x y *ᵥ α :=
  rfl

/-- Entrywise expansion of `CellBasis2D.eval`. -/
theorem eval_apply {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (α : Fin (2 * Mbar) → ℝ) (x y : ℝ) (m : Fin Mbar) :
    B.eval α x y m = ∑ k : Fin (2 * Mbar), α k * (B.modes k).eval C Q x y m := by
  simp only [eval_def, Matrix.mulVec, dotProduct, matrixAt_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Every linear combination `B.eval α` of cell basis modes solves the constant-coefficient 2D
discrete-ordinate transport PDE on `ℝ²`. -/
theorem eval_solvesPDE {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    (B : CellBasis2D Mbar C Q) (α : Fin (2 * Mbar) → ℝ) :
    C.SolvesPDE Q (B.eval α) := by
  have hsum : C.SolvesPDE Q
      (fun x y m ↦ ∑ k : Fin (2 * Mbar), α k * (B.modes k).eval C Q x y m) :=
    Cell2D.SolvesPDE.finset_sum Finset.univ fun k _ ↦
      (B.modes k).solvesPDE (B.isBasis k) |>.const_mul (α k)
  have hfun : B.eval α =
      (fun x y m ↦ ∑ k : Fin (2 * Mbar), α k * (B.modes k).eval C Q x y m) := by
    ext x y m
    exact B.eval_apply α x y m
  exact hfun ▸ hsum

end CellBasis2D

/-! ### 3. Directional Half-Range Subblock Matrices on `BalancedQuad2D` -/

/-- Rightward (`c_m > 0`, `Q.posCIdx`) `q × 4q` half-range row submatrix of `B.matrixAt x y`. -/
noncomputable def posCMatrixAt {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    Matrix (Fin q) (Fin (2 * (2 * q))) ℝ :=
  Matrix.of fun r k ↦ B.matrixAt x y (Q.posCIdx r) k

/-- Leftward (`c_m < 0`, `Q.negCIdx`) `q × 4q` half-range row submatrix of `B.matrixAt x y`. -/
noncomputable def negCMatrixAt {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    Matrix (Fin q) (Fin (2 * (2 * q))) ℝ :=
  Matrix.of fun r k ↦ B.matrixAt x y (Q.negCIdx r) k

/-- Upward (`s_m > 0`, `Q.posSIdx`) `q × 4q` half-range row submatrix of `B.matrixAt x y`. -/
noncomputable def posSMatrixAt {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    Matrix (Fin q) (Fin (2 * (2 * q))) ℝ :=
  Matrix.of fun r k ↦ B.matrixAt x y (Q.posSIdx r) k

/-- Downward (`s_m < 0`, `Q.negSIdx`) `q × 4q` half-range row submatrix of `B.matrixAt x y`. -/
noncomputable def negSMatrixAt {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    Matrix (Fin q) (Fin (2 * (2 * q))) ℝ :=
  Matrix.of fun r k ↦ B.matrixAt x y (Q.negSIdx r) k

/-- Unfolding formula for `posCMatrixAt`. -/
theorem posCMatrixAt_def {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    posCMatrixAt Q B x y = Matrix.of fun r k ↦ B.matrixAt x y (Q.posCIdx r) k :=
  rfl

/-- Unfolding formula for `negCMatrixAt`. -/
theorem negCMatrixAt_def {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    negCMatrixAt Q B x y = Matrix.of fun r k ↦ B.matrixAt x y (Q.negCIdx r) k :=
  rfl

/-- Unfolding formula for `posSMatrixAt`. -/
theorem posSMatrixAt_def {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    posSMatrixAt Q B x y = Matrix.of fun r k ↦ B.matrixAt x y (Q.posSIdx r) k :=
  rfl

/-- Unfolding formula for `negSMatrixAt`. -/
theorem negSMatrixAt_def {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) :
    negSMatrixAt Q B x y = Matrix.of fun r k ↦ B.matrixAt x y (Q.negSIdx r) k :=
  rfl

@[simp, grind =]
theorem posCMatrixAt_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (r : Fin q) (k : Fin (2 * (2 * q))) :
    posCMatrixAt Q B x y r k = B.matrixAt x y (Q.posCIdx r) k :=
  rfl

@[simp, grind =]
theorem negCMatrixAt_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (r : Fin q) (k : Fin (2 * (2 * q))) :
    negCMatrixAt Q B x y r k = B.matrixAt x y (Q.negCIdx r) k :=
  rfl

@[simp, grind =]
theorem posSMatrixAt_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (r : Fin q) (k : Fin (2 * (2 * q))) :
    posSMatrixAt Q B x y r k = B.matrixAt x y (Q.posSIdx r) k :=
  rfl

@[simp, grind =]
theorem negSMatrixAt_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (r : Fin q) (k : Fin (2 * (2 * q))) :
    negSMatrixAt Q B x y r k = B.matrixAt x y (Q.negSIdx r) k :=
  rfl

@[simp, grind =]
theorem posCMatrixAt_mulVec_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (α : Fin (2 * (2 * q)) → ℝ) (r : Fin q) :
    (posCMatrixAt Q B x y *ᵥ α) r = B.eval α x y (Q.posCIdx r) := by
  simp only [posCMatrixAt_def, CellBasis2D.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CellBasis2D.matrixAt_apply]

@[simp, grind =]
theorem negCMatrixAt_mulVec_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (α : Fin (2 * (2 * q)) → ℝ) (r : Fin q) :
    (negCMatrixAt Q B x y *ᵥ α) r = B.eval α x y (Q.negCIdx r) := by
  simp only [negCMatrixAt_def, CellBasis2D.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CellBasis2D.matrixAt_apply]

@[simp, grind =]
theorem posSMatrixAt_mulVec_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (α : Fin (2 * (2 * q)) → ℝ) (r : Fin q) :
    (posSMatrixAt Q B x y *ᵥ α) r = B.eval α x y (Q.posSIdx r) := by
  simp only [posSMatrixAt_def, CellBasis2D.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CellBasis2D.matrixAt_apply]

@[simp, grind =]
theorem negSMatrixAt_mulVec_apply {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q)
    (B : CellBasis2D (2 * q) C Q.toQuad2D) (x y : ℝ) (α : Fin (2 * (2 * q)) → ℝ) (r : Fin q) :
    (negSMatrixAt Q B x y *ᵥ α) r = B.eval α x y (Q.negSIdx r) := by
  simp only [negSMatrixAt_def, CellBasis2D.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CellBasis2D.matrixAt_apply]

/-- Full angular flux matching `B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂` is equivalent
to simultaneous matching on the `c_m > 0` (`posCMatrixAt`) and `c_m < 0` (`negCMatrixAt`) half
spaces. -/
theorem matrixAt_mulVec_eq_iff_c {q : ℕ} {C₁ C₂ : Cell2D} (Q : BalancedQuad2D q)
    {B₁ : CellBasis2D (2 * q) C₁ Q.toQuad2D} {B₂ : CellBasis2D (2 * q) C₂ Q.toQuad2D}
    {x₁ y₁ x₂ y₂ : ℝ} {α₁ α₂ : Fin (2 * (2 * q)) → ℝ} :
    B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂ ↔
      posCMatrixAt Q B₁ x₁ y₁ *ᵥ α₁ = posCMatrixAt Q B₂ x₂ y₂ *ᵥ α₂ ∧
        negCMatrixAt Q B₁ x₁ y₁ *ᵥ α₁ = negCMatrixAt Q B₂ x₂ y₂ *ᵥ α₂ := by
  constructor
  · intro h
    constructor <;> ext r <;>
      simp only [posCMatrixAt_mulVec_apply, negCMatrixAt_mulVec_apply, CellBasis2D.eval_def, h]
  · rintro ⟨hpos, hneg⟩
    ext m
    rcases Q.eq_posCIdx_or_negCIdx m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr := congrFun hpos r
      simpa only [posCMatrixAt_mulVec_apply, CellBasis2D.eval_def] using hr
    · have hr := congrFun hneg r
      simpa only [negCMatrixAt_mulVec_apply, CellBasis2D.eval_def] using hr

/-- Full angular flux matching `B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂` is equivalent
to simultaneous matching on the `s_m > 0` (`posSMatrixAt`) and `s_m < 0` (`negSMatrixAt`) half
spaces. -/
theorem matrixAt_mulVec_eq_iff_s {q : ℕ} {C₁ C₂ : Cell2D} (Q : BalancedQuad2D q)
    {B₁ : CellBasis2D (2 * q) C₁ Q.toQuad2D} {B₂ : CellBasis2D (2 * q) C₂ Q.toQuad2D}
    {x₁ y₁ x₂ y₂ : ℝ} {α₁ α₂ : Fin (2 * (2 * q)) → ℝ} :
    B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂ ↔
      posSMatrixAt Q B₁ x₁ y₁ *ᵥ α₁ = posSMatrixAt Q B₂ x₂ y₂ *ᵥ α₂ ∧
        negSMatrixAt Q B₁ x₁ y₁ *ᵥ α₁ = negSMatrixAt Q B₂ x₂ y₂ *ᵥ α₂ := by
  constructor
  · intro h
    constructor <;> ext r <;>
      simp only [posSMatrixAt_mulVec_apply, negSMatrixAt_mulVec_apply, CellBasis2D.eval_def, h]
  · rintro ⟨hpos, hneg⟩
    ext m
    rcases Q.eq_posSIdx_or_negSIdx m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr := congrFun hpos r
      simpa only [posSMatrixAt_mulVec_apply, CellBasis2D.eval_def] using hr
    · have hr := congrFun hneg r
      simpa only [negSMatrixAt_mulVec_apply, CellBasis2D.eval_def] using hr

/-! ### 4. Closed-Form Canonical Four-Direction (`N = 1`) 2D $S_N$ Cell Basis -/

private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  rcases m with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private lemma fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · omega

private lemma vec4_zero {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private lemma matLambdaC_sn2D_one_mulVec (C : Cell2D) (ξ : Fin 4 → ℝ) (m : Fin 4) :
    (C.matLambdaC (sn2D (N := 1) le_rfl) *ᵥ ξ) m =
      ((![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3] :
          Fin 4 → ℝ) m)⁻¹ *
        ((C.sigmaT - C.eps ^ 2 * C.sigmaA) * ((ξ 0 + ξ 1 + ξ 2 + ξ 3) / 4) -
          C.sigmaT * ξ m) := by
  rw [C.matLambdaC_def, transportEigMatrix_mulVec_apply, sn2D_one_c]
  have hsum : (∑ k : Fin 4, (sn2D (N := 1) le_rfl).omega k * ξ k) =
      (ξ 0 + ξ 1 + ξ 2 + ξ 3) / 4 := by
    rw [Fin.sum_univ_four]
    simp only [sn2D_one_omega]
    ring
  rw [hsum]

private lemma matLambdaS_sn2D_one_mulVec (C : Cell2D) (η : Fin 4 → ℝ) (m : Fin 4) :
    (C.matLambdaS (sn2D (N := 1) le_rfl) *ᵥ η) m =
      ((![1 / Real.sqrt 3, 1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)] :
          Fin 4 → ℝ) m)⁻¹ *
        ((C.sigmaT - C.eps ^ 2 * C.sigmaA) * ((η 0 + η 1 + η 2 + η 3) / 4) -
          C.sigmaT * η m) := by
  rw [C.matLambdaS_def, transportEigMatrix_mulVec_apply, sn2D_one_s]
  have hsum : (∑ k : Fin 4, (sn2D (N := 1) le_rfl).omega k * η k) =
      (η 0 + η 1 + η 2 + η 3) / 4 := by
    rw [Fin.sum_univ_four]
    simp only [sn2D_one_omega]
    ring
  rw [hsum]

private lemma sn2D_one_cEig_neg_fast (C : Cell2D) :
    (Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨sn2D_c_ne_zero (N := 1) le_rfl, ?_, ?_, ?_⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaC_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul]
    · field_simp [hs3]; ring
    · ring
    · ring
    · field_simp [hs3]; ring
  · have hpos : 0 < Real.sqrt 3 * C.sigmaT := mul_pos (by positivity) C.sigmaT_pos
    linarith
  · intro h0
    have h1 := congrFun h0 0
    norm_num at h1

private lemma sn2D_one_cEig_pos_fast (C : Cell2D) :
    (Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨sn2D_c_ne_zero (N := 1) le_rfl, ?_, ?_, ?_⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaC_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul]
    · ring
    · field_simp [hs3]; ring
    · field_simp [hs3]; ring
    · ring
  · exact (mul_pos (by positivity) C.sigmaT_pos).ne'
  · intro h0
    have h1 := congrFun h0 1
    norm_num at h1

private lemma sn2D_one_sEig_neg_fast (C : Cell2D) :
    (Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨sn2D_s_ne_zero (N := 1) le_rfl, ?_, ?_, ?_⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaS_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul]
    · field_simp [hs3]; ring
    · field_simp [hs3]; ring
    · ring
    · ring
  · have hpos : 0 < Real.sqrt 3 * C.sigmaT := mul_pos (by positivity) C.sigmaT_pos
    linarith
  · intro h0
    have h1 := congrFun h0 0
    norm_num at h1

private lemma sn2D_one_sEig_pos_fast (C : Cell2D) :
    (Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨sn2D_s_ne_zero (N := 1) le_rfl, ?_, ?_, ?_⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaS_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul]
    · ring
    · ring
    · field_simp [hs3]; ring
    · field_simp [hs3]; ring
  · exact (mul_pos (by positivity) C.sigmaT_pos).ne'
  · intro h0
    have h1 := congrFun h0 2
    rw [vec4_two] at h1
    norm_num at h1

private lemma sn2D_one_slow_param {C : Cell2D} (hsa : 0 < C.sigmaA) :
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    let b := lam / Real.sqrt 3
    0 < lam ∧ 0 < b ∧ lam = b * Real.sqrt 3 ∧ b ^ 2 = C.sigmaT * C.eps ^ 2 * C.sigmaA := by
  intro lam b
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod_pos : 0 < 3 * C.sigmaT * C.sigmaA := mul_pos (mul_pos (by norm_num) C.sigmaT_pos) hsa
  have hlam_pos : 0 < lam := mul_pos C.eps_pos (Real.sqrt_pos.mpr hprod_pos)
  refine ⟨hlam_pos, div_pos hlam_pos (by positivity), ?_, ?_⟩
  · dsimp only [b]; field_simp [hs3]
  · dsimp only [b, lam]; rw [div_pow, mul_pow, Real.sq_sqrt hprod_pos.le, hs3_sq]; ring

private lemma sn2D_one_cEig_slow {C : Cell2D} (hsa : 0 < C.sigmaA) :
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    let b := lam / Real.sqrt 3
    (Mode2D.expX (-lam) ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b]).IsBasisMode
      C (sn2D (N := 1) le_rfl) ∧
    (Mode2D.expX lam ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  intro lam b
  obtain ⟨hlam_pos, hb_pos, hbm, hb_sq⟩ := sn2D_one_slow_param hsa
  change lam = b * Real.sqrt 3 at hbm
  change b ^ 2 = C.sigmaT * C.eps ^ 2 * C.sigmaA at hb_sq
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨sn2D_c_ne_zero (N := 1) le_rfl, ?_, by linarith, fun h0 ↦ ?_⟩,
    ⟨sn2D_c_ne_zero (N := 1) le_rfl, ?_, hlam_pos.ne', fun h0 ↦ ?_⟩⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaC_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul] <;>
      rw [hbm] <;> field_simp [hs3] <;> nlinarith [hs3_sq, hb_sq]
  · have h1 := congrFun h0 0
    simp only [vec4_zero, Pi.zero_apply] at h1
    linarith [C.sigmaT_pos, hb_pos]
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaC_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul] <;>
      rw [hbm] <;> field_simp [hs3] <;> nlinarith [hs3_sq, hb_sq]
  · have h1 := congrFun h0 1
    simp only [vec4_one, Pi.zero_apply] at h1
    linarith [C.sigmaT_pos, hb_pos]

private lemma sn2D_one_sEig_slow {C : Cell2D} (hsa : 0 < C.sigmaA) :
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    let b := lam / Real.sqrt 3
    (Mode2D.expY (-lam) ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b]).IsBasisMode
      C (sn2D (N := 1) le_rfl) ∧
    (Mode2D.expY lam ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]).IsBasisMode
      C (sn2D (N := 1) le_rfl) := by
  intro lam b
  obtain ⟨hlam_pos, hb_pos, hbm, hb_sq⟩ := sn2D_one_slow_param hsa
  change lam = b * Real.sqrt 3 at hbm
  change b ^ 2 = C.sigmaT * C.eps ^ 2 * C.sigmaA at hb_sq
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨sn2D_s_ne_zero (N := 1) le_rfl, ?_, by linarith, fun h0 ↦ ?_⟩,
    ⟨sn2D_s_ne_zero (N := 1) le_rfl, ?_, hlam_pos.ne', fun h0 ↦ ?_⟩⟩
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaS_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul] <;>
      rw [hbm] <;> field_simp [hs3] <;> nlinarith [hs3_sq, hb_sq]
  · have h1 := congrFun h0 0
    simp only [vec4_zero, Pi.zero_apply] at h1
    linarith [C.sigmaT_pos, hb_pos]
  · funext m
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rw [matLambdaS_sn2D_one_mulVec] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Pi.smul_apply, smul_eq_mul] <;>
      rw [hbm] <;> field_simp [hs3] <;> nlinarith [hs3_sq, hb_sq]
  · have h1 := congrFun h0 2
    simp only [vec4_two, Pi.zero_apply] at h1
    linarith [C.sigmaT_pos, hb_pos]

/-- Canonical closed-form eight-mode `CellBasis2D` for the four-direction (`N = 1`) 2D $S_N$
quadrature rule on any cell `C`, using the four polynomial modes alongside four boundary-layer
exponentials when `C.sigmaA = 0` and all eight `Λ^c`/`Λ^s` exponential eigenmodes when
`0 < C.sigmaA`. -/
noncomputable def sn2D_one_cellBasis (C : Cell2D) :
    CellBasis2D (2 * 1 * (1 + 1)) C (sn2D (N := 1) le_rfl) where
  modes :=
    @ite _ (C.sigmaA = 0) (Classical.propDecidable _)
      ![Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1],
        Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0],
        Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0],
        Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1],
        Mode2D.poly1,
        Mode2D.polyX,
        Mode2D.polyY,
        Mode2D.polyXY]
      (let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
       let b := lam / Real.sqrt 3
       ![Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1],
         Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0],
         Mode2D.expX (-lam) ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b],
         Mode2D.expX lam ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b],
         Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0],
         Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1],
         Mode2D.expY (-lam) ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b],
         Mode2D.expY lam ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]])
  isBasis k := by
    split_ifs with hsa
    · rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sn2D_one_cEig_neg_fast C
      · exact sn2D_one_cEig_pos_fast C
      · exact sn2D_one_sEig_neg_fast C
      · exact sn2D_one_sEig_pos_fast C
      · exact ⟨hsa, sn2D_sum_weights (N := 1) le_rfl⟩
      · exact ⟨hsa, sn2D_sum_weights (N := 1) le_rfl, sn2D_moment_c (N := 1) le_rfl⟩
      · exact ⟨hsa, sn2D_sum_weights (N := 1) le_rfl, sn2D_moment_s (N := 1) le_rfl⟩
      · exact ⟨hsa, sn2D_sum_weights (N := 1) le_rfl, sn2D_moment_c (N := 1) le_rfl,
          sn2D_moment_s (N := 1) le_rfl, sn2D_moment_cs (N := 1) le_rfl⟩
    · have hsa_pos : 0 < C.sigmaA := lt_of_le_of_ne C.sigmaA_nonneg (Ne.symm hsa)
      rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sn2D_one_cEig_neg_fast C
      · exact sn2D_one_cEig_pos_fast C
      · exact (sn2D_one_cEig_slow hsa_pos).1
      · exact (sn2D_one_cEig_slow hsa_pos).2
      · exact sn2D_one_sEig_neg_fast C
      · exact sn2D_one_sEig_pos_fast C
      · exact (sn2D_one_sEig_slow hsa_pos).1
      · exact (sn2D_one_sEig_slow hsa_pos).2

/-- Unfolding formula for `(sn2D_one_cellBasis C).modes` in the absorbing regime `C.sigmaA ≠ 0`. -/
theorem sn2D_one_cellBasis_modes_of_ne_zero {C : Cell2D} (hsa : C.sigmaA ≠ 0) :
    (sn2D_one_cellBasis C).modes =
      let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
      let b := lam / Real.sqrt 3
      ![Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1],
        Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0],
        Mode2D.expX (-lam) ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b],
        Mode2D.expX lam ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b],
        Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0],
        Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1],
        Mode2D.expY (-lam) ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b],
        Mode2D.expY lam ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]] := by
  simp [sn2D_one_cellBasis, hsa]

private lemma snBalanced2D_one_toQuad2D :
    (snBalanced2D (N := 1) le_rfl).toQuad2D = sn2D (N := 1) le_rfl := by
  ext m <;> simp only [snBalanced2D_toQuad2D, Quad2D.cast_c, Quad2D.cast_s, Quad2D.cast_omega] <;>
    exact congrArg _ (Fin.ext rfl)

/-- Canonical closed-form eight-mode `CellBasis2D` viewed directly over
`(snBalanced2D (N := 1) le_rfl).toQuad2D` for balanced half-range subblock assembly. -/
noncomputable def snBalanced2D_one_cellBasis (C : Cell2D) :
    CellBasis2D (2 * (1 * (1 + 1))) C (snBalanced2D (N := 1) le_rfl).toQuad2D where
  modes := (sn2D_one_cellBasis C).modes
  isBasis k := by
    rw [snBalanced2D_one_toQuad2D]
    exact (sn2D_one_cellBasis C).isBasis k

/-- When `0 < C.sigmaA`, the four horizontal `Λ^c` eigenvectors used in `sn2D_one_cellBasis` form
a linearly independent family in `ℝ⁴`. -/
theorem sn2D_one_cEigenvectors_linearIndependent {C : Cell2D} (hsa : 0 < C.sigmaA) :
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    let b := lam / Real.sqrt 3
    LinearIndependent ℝ
      ![(![1, 0, 0, -1] : Fin 4 → ℝ),
        ![0, 1, -1, 0],
        ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b],
        ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b]] := by
  intro lam b
  have hprod_pos : 0 < 3 * C.sigmaT * C.sigmaA := mul_pos (mul_pos (by norm_num) C.sigmaT_pos) hsa
  have hb_pos : 0 < b := div_pos (mul_pos C.eps_pos (Real.sqrt_pos.mpr hprod_pos)) (by positivity)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    vec4_zero, vec4_one, vec4_two, vec4_three] at h0 h1 h2 h3
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hsum : (g 2 + g 3) * C.sigmaT = 0 := by linarith
  have hdiff : (g 2 - g 3) * b = 0 := by linarith
  have h23_add : g 2 + g 3 = 0 := (mul_eq_zero.mp hsum).resolve_right C.sigmaT_pos.ne'
  have h23_sub : g 2 - g 3 = 0 := (mul_eq_zero.mp hdiff).resolve_right hb_pos.ne'
  intro k
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact hg0
  · exact hg1
  · linarith
  · linarith

/-- When `0 < C.sigmaA`, the four vertical `Λ^s` eigenvectors used in `sn2D_one_cellBasis` form a
linearly independent family in `ℝ⁴`. -/
theorem sn2D_one_sEigenvectors_linearIndependent {C : Cell2D} (hsa : 0 < C.sigmaA) :
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    let b := lam / Real.sqrt 3
    LinearIndependent ℝ
      ![(![1, -1, 0, 0] : Fin 4 → ℝ),
        ![0, 0, 1, -1],
        ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b],
        ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]] := by
  intro lam b
  have hprod_pos : 0 < 3 * C.sigmaT * C.sigmaA := mul_pos (mul_pos (by norm_num) C.sigmaT_pos) hsa
  have hb_pos : 0 < b := div_pos (mul_pos C.eps_pos (Real.sqrt_pos.mpr hprod_pos)) (by positivity)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    vec4_zero, vec4_one, vec4_two, vec4_three] at h0 h1 h2 h3
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hsum : (g 2 + g 3) * C.sigmaT = 0 := by linarith
  have hdiff : (g 2 - g 3) * b = 0 := by linarith
  have h23_add : g 2 + g 3 = 0 := (mul_eq_zero.mp hsum).resolve_right C.sigmaT_pos.ne'
  have h23_sub : g 2 - g 3 = 0 := (mul_eq_zero.mp hdiff).resolve_right hb_pos.ne'
  intro k
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact hg0
  · exact hg1
  · linarith
  · linarith

end Papers.arxiv_2401_03147
