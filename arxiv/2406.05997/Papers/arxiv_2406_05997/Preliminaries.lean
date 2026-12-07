module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import Papers.arxiv_2406_05997.PreliminariesCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminaries: Curvature-Line Surfaces and the Gauss–Mainardi–Codazzi System

This module formalizes the differential-geometric preliminaries of Yoshiki Jikumaru, *Symmetries in
the linear theory of the deformation of thin shells*, `arXiv:2406.05997v2`, under standard Lean
axioms (building on the matrix and vector partial-derivative calculus in
`Papers.arxiv_2406_05997.PreliminariesCalculus`):

1. **Intrinsic fundamental-form operators and Gauss–Mainardi–Codazzi (GMC) equations**: the scalar
   operators `ffP`, `ffQ`, `ffH0`, `ffK0`, skew-symmetric connection matrices `connMatL` and
   `connMatM`, the scalar GMC predicate `IsGMCSystemOn`, its equivalence with the zero-curvature
   matrix equation $L_\beta - M_\alpha = [L, M]$, and the intrinsic fundamental-form bundle
   `IsGMCFundamentalFormOn`.
2. **Extrinsic curvature-line surfaces in $\mathbb{R}^3$**: the curvature-line immersion predicate
   `IsCurvatureLineOn`, metric coefficients $A_1, A_2$, orthonormal Darboux frame
   $\Phi = (\mathbf{e}_1, \mathbf{e}_2, \mathbf{N})$, connection and Weingarten coefficients
   $p, q, H_\circ, K_\circ$, principal curvatures $\kappa_1, \kappa_2$ and curvature radii
   $R_1, R_2$, bridges to `ParametricSurface.meanCurvature` and `ParametricSurface.gaussCurvature`,
   the Rodrigues/Weingarten and Gauss formulas, the matrix Gauss–Weingarten equations
   $\Phi_\alpha = \Phi L$ and $\Phi_\beta = \Phi M$, and the extrinsic derivation of the
   Gauss–Mainardi–Codazzi equations.

## Main declarations

- Intrinsic GMC system: `ffP`, `ffQ`, `ffH0`, `ffK0`, `connMatL`, `connMatM`, `IsGMCSystemOn`,
  `matGMC_iff_isGMCSystemOn`, `IsGMCFundamentalFormOn`.
- Curvature-line surfaces: `IsCurvatureLineOn`, `metricA1`, `metricA2`, `unitTan1`, `unitTan2`,
  `coeffP`, `coeffQ`, `coeffH0`, `coeffK0`, `principalCurv1`, `principalCurv2`, `curvRadius1`,
  `curvRadius2`, `framePhi`, `surfaceL`, `surfaceM`, `matPartialX_framePhi`,
  `matPartialY_framePhi`, `IsCurvatureLineOn.matGMC`, `IsCurvatureLineOn.isGMCSystemOn`,
  `IsCurvatureLineOn.isGMCFundamentalFormOn`.

## Source correspondence

Corresponds to Section 2 (*Preliminaries*, eqs. (1)–(10)) of `arXiv:2406.05997v2`.

## Formalization Notes

None. Notice that in eq. (5) of `arXiv:2406.05997v2` (`\bN_\alpha = -\kappa_1 \bR_\alpha,
\bN_\beta = -\kappa_2 \bR_\beta`), the uppercase `\bR` is a minor typographical variant for the
surface immersion `\br` introduced in eqs. (1)–(2).
-/

public section

open Matrix Set WithLp
open scoped ContDiff EuclideanSpace Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Intrinsic fundamental-form operators and Gauss–Mainardi–Codazzi system -/

section IntrinsicGMC

/-- Intrinsic connection coefficient $p = (A_1)_\beta / A_2$ from metric coefficients $A_1, A_2$. -/
@[expose]
def ffP (A₁ A₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialY A₁ x / A₂ x

/-- Intrinsic connection coefficient $q = (A_2)_\alpha / A_1$ from metric coefficients $A_1, A_2$.
-/
@[expose]
def ffQ (A₁ A₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialX A₂ x / A₁ x

/-- Scaled Weingarten coefficient $H_\circ = -\kappa_1 A_1$ from metric $A_1$ and curvature
$\kappa_1$. -/
@[expose]
def ffH0 (A₁ κ₁ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -κ₁ x * A₁ x

/-- Scaled Weingarten coefficient $K_\circ = -\kappa_2 A_2$ from metric $A_2$ and curvature
$\kappa_2$. -/
@[expose]
def ffK0 (A₂ κ₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -κ₂ x * A₂ x

/-- Definitional unfolding of `ffP`. -/
@[simp, grind =]
theorem ffP_def (A₁ A₂ : ℝ² → ℝ) (x : ℝ²) :
    ffP A₁ A₂ x = MinimalSurface.partialY A₁ x / A₂ x := by rfl

/-- Definitional unfolding of `ffQ`. -/
@[simp, grind =]
theorem ffQ_def (A₁ A₂ : ℝ² → ℝ) (x : ℝ²) :
    ffQ A₁ A₂ x = MinimalSurface.partialX A₂ x / A₁ x := by rfl

/-- Definitional unfolding of `ffH0`. -/
@[simp, grind =]
theorem ffH0_def (A₁ κ₁ : ℝ² → ℝ) (x : ℝ²) :
    ffH0 A₁ κ₁ x = -κ₁ x * A₁ x := by rfl

/-- Definitional unfolding of `ffK0`. -/
@[simp, grind =]
theorem ffK0_def (A₂ κ₂ : ℝ² → ℝ) (x : ℝ²) :
    ffK0 A₂ κ₂ x = -κ₂ x * A₂ x := by rfl

/-- First Gauss–Weingarten skew-symmetric connection matrix
$L(p, H_\circ) = \begin{pmatrix} 0 & p & H_\circ \\ -p & 0 & 0 \\ -H_\circ & 0 & 0 \end{pmatrix}$.
-/
@[expose]
def connMatL (p H0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, p, H0], ![-p, 0, 0], ![-H0, 0, 0]]

/-- Second Gauss–Weingarten skew-symmetric connection matrix
$M(q, K_\circ) = \begin{pmatrix} 0 & -q & 0 \\ q & 0 & K_\circ \\ 0 & -K_\circ & 0 \end{pmatrix}$.
-/
@[expose]
def connMatM (q K0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -q, 0], ![q, 0, K0], ![0, -K0, 0]]

/-- Definitional unfolding of `connMatL`. -/
theorem connMatL_def (p H0 : ℝ) :
    connMatL p H0 = Matrix.of ![![0, p, H0], ![-p, 0, 0], ![-H0, 0, 0]] := by rfl

/-- Definitional unfolding of `connMatM`. -/
theorem connMatM_def (q K0 : ℝ) :
    connMatM q K0 = Matrix.of ![![0, -q, 0], ![q, 0, K0], ![0, -K0, 0]] := by rfl

@[simp, grind =] theorem connMatL_zero_zero (p H0 : ℝ) : connMatL p H0 0 0 = 0 := by rfl
@[simp, grind =] theorem connMatL_zero_one (p H0 : ℝ) : connMatL p H0 0 1 = p := by rfl
@[simp, grind =] theorem connMatL_zero_two (p H0 : ℝ) : connMatL p H0 0 2 = H0 := by rfl
@[simp, grind =] theorem connMatL_one_zero (p H0 : ℝ) : connMatL p H0 1 0 = -p := by rfl
@[simp, grind =] theorem connMatL_one_one (p H0 : ℝ) : connMatL p H0 1 1 = 0 := by rfl
@[simp, grind =] theorem connMatL_one_two (p H0 : ℝ) : connMatL p H0 1 2 = 0 := by rfl
@[simp, grind =] theorem connMatL_two_zero (p H0 : ℝ) : connMatL p H0 2 0 = -H0 := by rfl
@[simp, grind =] theorem connMatL_two_one (p H0 : ℝ) : connMatL p H0 2 1 = 0 := by rfl
@[simp, grind =] theorem connMatL_two_two (p H0 : ℝ) : connMatL p H0 2 2 = 0 := by rfl

@[simp, grind =] theorem connMatM_zero_zero (q K0 : ℝ) : connMatM q K0 0 0 = 0 := by rfl
@[simp, grind =] theorem connMatM_zero_one (q K0 : ℝ) : connMatM q K0 0 1 = -q := by rfl
@[simp, grind =] theorem connMatM_zero_two (q K0 : ℝ) : connMatM q K0 0 2 = 0 := by rfl
@[simp, grind =] theorem connMatM_one_zero (q K0 : ℝ) : connMatM q K0 1 0 = q := by rfl
@[simp, grind =] theorem connMatM_one_one (q K0 : ℝ) : connMatM q K0 1 1 = 0 := by rfl
@[simp, grind =] theorem connMatM_one_two (q K0 : ℝ) : connMatM q K0 1 2 = K0 := by rfl
@[simp, grind =] theorem connMatM_two_zero (q K0 : ℝ) : connMatM q K0 2 0 = 0 := by rfl
@[simp, grind =] theorem connMatM_two_one (q K0 : ℝ) : connMatM q K0 2 1 = -K0 := by rfl
@[simp, grind =] theorem connMatM_two_two (q K0 : ℝ) : connMatM q K0 2 2 = 0 := by rfl

/-- Skew-symmetry of `connMatL`: $L(p, H_\circ)^\top = -L(p, H_\circ)$. -/
@[simp]
theorem connMatL_transpose (p H0 : ℝ) : (connMatL p H0).transpose = -connMatL p H0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry of `connMatM`: $M(q, K_\circ)^\top = -M(q, K_\circ)$. -/
@[simp]
theorem connMatM_transpose (q K0 : ℝ) : (connMatM q K0).transpose = -connMatM q K0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Linearity of `connMatL` in `(p, H0)`. -/
theorem connMatL_add (p₁ p₂ H₁ H₂ : ℝ) :
    connMatL (p₁ + p₂) (H₁ + H₂) = connMatL p₁ H₁ + connMatL p₂ H₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Linearity of `connMatM` in `(q, K0)`. -/
theorem connMatM_add (q₁ q₂ K₁ K₂ : ℝ) :
    connMatM (q₁ + q₂) (K₁ + K₂) = connMatM q₁ K₁ + connMatM q₂ K₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Partial derivative `matPartialY` of `connMatL (p y) (H0 y)`. -/
@[simp]
theorem matPartialY_connMatL (p H0 : ℝ² → ℝ) (x : ℝ²) :
    matPartialY (fun y ↦ connMatL (p y) (H0 y)) x =
      connMatL (MinimalSurface.partialY p x) (MinimalSurface.partialY H0 x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [show (fun y ↦ -p y) = -p from rfl, show (fun y ↦ -H0 y) = -H0 from rfl]

/-- Partial derivative `matPartialX` of `connMatM (q y) (K0 y)`. -/
@[simp]
theorem matPartialX_connMatM (q K0 : ℝ² → ℝ) (x : ℝ²) :
    matPartialX (fun y ↦ connMatM (q y) (K0 y)) x =
      connMatM (MinimalSurface.partialX q x) (MinimalSurface.partialX K0 x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [show (fun y ↦ -q y) = -q from rfl, show (fun y ↦ -K0 y) = -K0 from rfl]

/-- Commutator $[L(p, H_\circ), M(q, K_\circ)]$ evaluated explicitly. -/
theorem matComm_connMatL_connMatM (p H0 q K0 : ℝ) :
    matComm (connMatL p H0) (connMatM q K0) =
      Matrix.of ![![0, -H0 * K0, p * K0],
                  ![H0 * K0, 0, -q * H0],
                  ![-p * K0, q * H0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **Scalar Gauss–Mainardi–Codazzi (GMC) system** on a domain $U \subseteq \mathbb{R}^2$:
$p_\beta + q_\alpha + H_\circ K_\circ = 0$, $(H_\circ)_\beta = p K_\circ$, and
$(K_\circ)_\alpha = q H_\circ$. -/
@[expose]
def IsGMCSystemOn (p q H0 K0 : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  (∀ x ∈ U, MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0) ∧
    (∀ x ∈ U, MinimalSurface.partialY H0 x = p x * K0 x) ∧
    (∀ x ∈ U, MinimalSurface.partialX K0 x = q x * H0 x)

/-- Definitional unfolding of `IsGMCSystemOn`. -/
theorem isGMCSystemOn_def (p q H0 K0 : ℝ² → ℝ) (U : Set ℝ²) :
    IsGMCSystemOn p q H0 K0 U ↔
      (∀ x ∈ U, MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY H0 x = p x * K0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX K0 x = q x * H0 x) := by rfl

/-- Equivalence characterizing `IsGMCSystemOn`. -/
@[simp, grind =]
theorem isGMCSystemOn_iff (p q H0 K0 : ℝ² → ℝ) (U : Set ℝ²) :
    IsGMCSystemOn p q H0 K0 U ↔
      (∀ x ∈ U, MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY H0 x = p x * K0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX K0 x = q x * H0 x) := by rfl

/-- Pointwise equivalence between the zero-curvature matrix equation $L_\beta - M_\alpha = [L, M]$
and the scalar Gauss–Mainardi–Codazzi equations at a single point `x`. -/
theorem matGMC_at_iff (p q H0 K0 : ℝ² → ℝ) (x : ℝ²) :
    matPartialY (fun y ↦ connMatL (p y) (H0 y)) x -
        matPartialX (fun y ↦ connMatM (q y) (K0 y)) x =
      matComm (connMatL (p x) (H0 x)) (connMatM (q x) (K0 x)) ↔
      MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0 ∧
        MinimalSurface.partialY H0 x = p x * K0 x ∧
        MinimalSurface.partialX K0 x = q x * H0 x := by
  rw [matPartialY_connMatL, matPartialX_connMatM, matComm_connMatL_connMatM]
  constructor
  · intro h
    have h01 : MinimalSurface.partialY p x - -MinimalSurface.partialX q x = -H0 x * K0 x := by
      simpa using congrFun (congrFun h 0) 1
    have h02 : MinimalSurface.partialY H0 x = p x * K0 x := by
      simpa using congrFun (congrFun h 0) 2
    have h12 : -MinimalSurface.partialX K0 x = -q x * H0 x := by
      simpa using congrFun (congrFun h 1) 2
    exact ⟨by linarith, h02, by linarith⟩
  · rintro ⟨hg, hmc1, hmc2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **Matrix-form equivalence of the Gauss–Mainardi–Codazzi system** on any $U \subseteq
\mathbb{R}^2$: $L_\beta - M_\alpha = [L, M]$ holds everywhere on $U$ if and only if
`IsGMCSystemOn p q H0 K0 U` holds. -/
theorem matGMC_iff_isGMCSystemOn (p q H0 K0 : ℝ² → ℝ) (U : Set ℝ²) :
    (∀ x ∈ U,
        matPartialY (fun y ↦ connMatL (p y) (H0 y)) x -
            matPartialX (fun y ↦ connMatM (q y) (K0 y)) x =
          matComm (connMatL (p x) (H0 x)) (connMatM (q x) (K0 x))) ↔
      IsGMCSystemOn p q H0 K0 U := by
  simp_rw [matGMC_at_iff, isGMCSystemOn_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1, fun x hx ↦ (h x hx).2.2⟩,
    fun ⟨h1, h2, h3⟩ x hx ↦ ⟨h1 x hx, h2 x hx, h3 x hx⟩⟩

/-- **Intrinsic Gauss–Mainardi–Codazzi fundamental-form data** on an open domain $U \subseteq
\mathbb{R}^2$: positive $C^2$ metric coefficients $A_1, A_2 > 0$ and $C^1$ principal curvatures
$\kappa_1, \kappa_2$ whose induced coefficients $(p, q, H_\circ, K_\circ)$ satisfy the GMC system.
-/
@[expose]
def IsGMCFundamentalFormOn (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 A₁ U ∧ ContDiffOn ℝ 2 A₂ U ∧
    ContDiffOn ℝ 1 κ₁ U ∧ ContDiffOn ℝ 1 κ₂ U ∧
    (∀ x ∈ U, 0 < A₁ x) ∧ (∀ x ∈ U, 0 < A₂ x) ∧
    IsGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂) U

/-- Definitional unfolding of `IsGMCFundamentalFormOn`. -/
theorem isGMCFundamentalFormOn_def (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGMCFundamentalFormOn A₁ A₂ κ₁ κ₂ U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 A₁ U ∧ ContDiffOn ℝ 2 A₂ U ∧
        ContDiffOn ℝ 1 κ₁ U ∧ ContDiffOn ℝ 1 κ₂ U ∧
        (∀ x ∈ U, 0 < A₁ x) ∧ (∀ x ∈ U, 0 < A₂ x) ∧
        IsGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂) U := by rfl

/-- Equivalence characterizing `IsGMCFundamentalFormOn`. -/
@[simp, grind =]
theorem isGMCFundamentalFormOn_iff (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGMCFundamentalFormOn A₁ A₂ κ₁ κ₂ U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 A₁ U ∧ ContDiffOn ℝ 2 A₂ U ∧
        ContDiffOn ℝ 1 κ₁ U ∧ ContDiffOn ℝ 1 κ₂ U ∧
        (∀ x ∈ U, 0 < A₁ x) ∧ (∀ x ∈ U, 0 < A₂ x) ∧
        IsGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂) U := by rfl

end IntrinsicGMC

/-! ### 3. Extrinsic curvature-line surfaces `r : ℝ² → ℝ³` (Section 2, eqs. (1)–(10)) -/

section ExtrinsicCurvatureLine

/-- A parametrized surface $r : \mathbb{R}^2 \to \mathbb{R}^3$ is in **curvature-line
coordinates** on a domain $U \subseteq \mathbb{R}^2$ if $U$ is open, $r$ is $C^3$ on $U$,
$r$ is regular everywhere on $U$ ($r_\alpha \times r_\beta \neq 0$), and both fundamental forms
are diagonalized on $U$ ($I_{01} = 0$ and $II_{01} = 0$). -/
@[expose]
def IsCurvatureLineOn (r : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 r U ∧
    (∀ x ∈ U, ParametricSurface.normalCross r x ≠ 0) ∧
    (∀ x ∈ U, ParametricSurface.firstFundForm r x 0 1 = 0) ∧
    (∀ x ∈ U, ParametricSurface.secondFundFormMat r x 0 1 = 0)

/-- Definitional unfolding of `IsCurvatureLineOn`. -/
theorem isCurvatureLineOn_def (r : ℝ² → ℝ³) (U : Set ℝ²) :
    IsCurvatureLineOn r U ↔
      IsOpen U ∧ ContDiffOn ℝ 3 r U ∧
        (∀ x ∈ U, ParametricSurface.normalCross r x ≠ 0) ∧
        (∀ x ∈ U, ParametricSurface.firstFundForm r x 0 1 = 0) ∧
        (∀ x ∈ U, ParametricSurface.secondFundFormMat r x 0 1 = 0) := by rfl

/-- Equivalence characterizing `IsCurvatureLineOn`. -/
@[simp, grind =]
theorem isCurvatureLineOn_iff (r : ℝ² → ℝ³) (U : Set ℝ²) :
    IsCurvatureLineOn r U ↔
      IsOpen U ∧ ContDiffOn ℝ 3 r U ∧
        (∀ x ∈ U, ParametricSurface.normalCross r x ≠ 0) ∧
        (∀ x ∈ U, ParametricSurface.firstFundForm r x 0 1 = 0) ∧
        (∀ x ∈ U, ParametricSurface.secondFundFormMat r x 0 1 = 0) := by rfl

/-- First metric coefficient $A_1 = \|r_\alpha\|$. -/
@[expose]
def metricA1 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ‖ParametricSurface.paramTangent r x 0‖

/-- Second metric coefficient $A_2 = \|r_\beta\|$. -/
@[expose]
def metricA2 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ‖ParametricSurface.paramTangent r x 1‖

/-- First unit tangent vector $\mathbf{e}_1 = A_1^{-1} r_\alpha$. -/
@[expose]
def unitTan1 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ³ :=
  (metricA1 r x)⁻¹ • ParametricSurface.paramTangent r x 0

/-- Second unit tangent vector $\mathbf{e}_2 = A_2^{-1} r_\beta$. -/
@[expose]
def unitTan2 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ³ :=
  (metricA2 r x)⁻¹ • ParametricSurface.paramTangent r x 1

/-- Connection coefficient $p = (A_1)_\beta / A_2$ for a surface $r$. -/
@[expose]
def coeffP (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ffP (metricA1 r) (metricA2 r) x

/-- Connection coefficient $q = (A_2)_\alpha / A_1$ for a surface $r$. -/
@[expose]
def coeffQ (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ffQ (metricA1 r) (metricA2 r) x

/-- First Weingarten coefficient $H_\circ = \langle \mathbf{N}_\alpha, \mathbf{e}_1 \rangle$. -/
@[expose]
def coeffH0 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0, unitTan1 r x⟫

/-- Second Weingarten coefficient $K_\circ = \langle \mathbf{N}_\beta, \mathbf{e}_2 \rangle$. -/
@[expose]
def coeffK0 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1, unitTan2 r x⟫

/-- First principal curvature $\kappa_1 = -H_\circ / A_1$. -/
@[expose]
def principalCurv1 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  -coeffH0 r x / metricA1 r x

/-- Second principal curvature $\kappa_2 = -K_\circ / A_2$. -/
@[expose]
def principalCurv2 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  -coeffK0 r x / metricA2 r x

/-- First principal curvature radius $R_1 = A_1 / H_\circ$. -/
@[expose]
def curvRadius1 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  metricA1 r x / coeffH0 r x

/-- Second principal curvature radius $R_2 = A_2 / K_\circ$. -/
@[expose]
def curvRadius2 (r : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  metricA2 r x / coeffK0 r x

/-- Orthogonal frame matrix $\Phi = (\mathbf{e}_1, \mathbf{e}_2, \mathbf{N})$ of $r$ at `x`. -/
@[expose]
def framePhi (r : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => (unitTan1 r x).ofLp i
    | 1 => (unitTan2 r x).ofLp i
    | 2 => (ParametricSurface.unitNormal r x).ofLp i

/-- First Gauss–Weingarten matrix $L = L(p, H_\circ)$ of a surface $r$. -/
@[expose]
def surfaceL (r : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  connMatL (coeffP r x) (coeffH0 r x)

/-- Second Gauss–Weingarten matrix $M = M(q, K_\circ)$ of a surface $r$. -/
@[expose]
def surfaceM (r : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  connMatM (coeffQ r x) (coeffK0 r x)

@[simp, grind =] theorem metricA1_def (r : ℝ² → ℝ³) (x : ℝ²) :
    metricA1 r x = ‖ParametricSurface.paramTangent r x 0‖ := by rfl
@[simp, grind =] theorem metricA2_def (r : ℝ² → ℝ³) (x : ℝ²) :
    metricA2 r x = ‖ParametricSurface.paramTangent r x 1‖ := by rfl
theorem unitTan1_def (r : ℝ² → ℝ³) (x : ℝ²) :
    unitTan1 r x = (metricA1 r x)⁻¹ • ParametricSurface.paramTangent r x 0 := by rfl
theorem unitTan2_def (r : ℝ² → ℝ³) (x : ℝ²) :
    unitTan2 r x = (metricA2 r x)⁻¹ • ParametricSurface.paramTangent r x 1 := by rfl
@[simp, grind =] theorem coeffP_def (r : ℝ² → ℝ³) (x : ℝ²) :
    coeffP r x = ffP (metricA1 r) (metricA2 r) x := by rfl
@[simp, grind =] theorem coeffQ_def (r : ℝ² → ℝ³) (x : ℝ²) :
    coeffQ r x = ffQ (metricA1 r) (metricA2 r) x := by rfl
theorem coeffH0_def (r : ℝ² → ℝ³) (x : ℝ²) :
    coeffH0 r x =
      ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0, unitTan1 r x⟫ := by
  rfl
theorem coeffK0_def (r : ℝ² → ℝ³) (x : ℝ²) :
    coeffK0 r x =
      ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1, unitTan2 r x⟫ := by
  rfl
theorem principalCurv1_def (r : ℝ² → ℝ³) (x : ℝ²) :
    principalCurv1 r x = -coeffH0 r x / metricA1 r x := by rfl
theorem principalCurv2_def (r : ℝ² → ℝ³) (x : ℝ²) :
    principalCurv2 r x = -coeffK0 r x / metricA2 r x := by rfl
theorem curvRadius1_def (r : ℝ² → ℝ³) (x : ℝ²) :
    curvRadius1 r x = metricA1 r x / coeffH0 r x := by rfl
theorem curvRadius2_def (r : ℝ² → ℝ³) (x : ℝ²) :
    curvRadius2 r x = metricA2 r x / coeffK0 r x := by rfl
theorem surfaceL_def (r : ℝ² → ℝ³) (x : ℝ²) :
    surfaceL r x = connMatL (coeffP r x) (coeffH0 r x) := by rfl
theorem surfaceM_def (r : ℝ² → ℝ³) (x : ℝ²) :
    surfaceM r x = connMatM (coeffQ r x) (coeffK0 r x) := by rfl

@[simp, grind =] theorem framePhi_col0 (r : ℝ² → ℝ³) (x : ℝ²) (i : Fin 3) :
    framePhi r x i 0 = (unitTan1 r x).ofLp i := by rfl
@[simp, grind =] theorem framePhi_col1 (r : ℝ² → ℝ³) (x : ℝ²) (i : Fin 3) :
    framePhi r x i 1 = (unitTan2 r x).ofLp i := by rfl
@[simp, grind =] theorem framePhi_col2 (r : ℝ² → ℝ³) (x : ℝ²) (i : Fin 3) :
    framePhi r x i 2 = (ParametricSurface.unitNormal r x).ofLp i := by rfl

/-- First fundamental form diagonal $(0, 0)$ entry $I_{00} = A_1^2$ (eq. (1)). -/
theorem firstFundForm_zero_zero (r : ℝ² → ℝ³) (x : ℝ²) :
    ParametricSurface.firstFundForm r x 0 0 = metricA1 r x ^ 2 := by
  rw [ParametricSurface.firstFundForm_apply, real_inner_self_eq_norm_sq, metricA1_def]

/-- First fundamental form diagonal $(1, 1)$ entry $I_{11} = A_2^2$ (eq. (1)). -/
theorem firstFundForm_one_one (r : ℝ² → ℝ³) (x : ℝ²) :
    ParametricSurface.firstFundForm r x 1 1 = metricA2 r x ^ 2 := by
  rw [ParametricSurface.firstFundForm_apply, real_inner_self_eq_norm_sq, metricA2_def]

/-- Reciprocal first curvature radius relation $R_1^{-1} = -\kappa_1$ (eq. (4)). -/
theorem inv_curvRadius1_eq_neg_principalCurv1 (r : ℝ² → ℝ³) (x : ℝ²) :
    (curvRadius1 r x)⁻¹ = -principalCurv1 r x := by
  rw [curvRadius1_def, inv_div, principalCurv1_def, neg_div, neg_neg]

/-- Reciprocal second curvature radius relation $R_2^{-1} = -\kappa_2$ (eq. (4)). -/
theorem inv_curvRadius2_eq_neg_principalCurv2 (r : ℝ² → ℝ³) (x : ℝ²) :
    (curvRadius2 r x)⁻¹ = -principalCurv2 r x := by
  rw [curvRadius2_def, inv_div, principalCurv2_def, neg_div, neg_neg]

namespace IsCurvatureLineOn

variable {r : ℝ² → ℝ³} {U : Set ℝ²}

/-- On a curvature-line domain, `r` is $C^3$ at each $x \in U$. -/
theorem contDiffAt (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ContDiffAt ℝ 3 r x :=
  hr.2.1.contDiffAt (hr.1.mem_nhds hx)

/-- On a curvature-line domain, $r_\alpha \times r_\beta \neq 0$ at each $x \in U$. -/
theorem normalCross_ne_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.normalCross r x ≠ 0 :=
  hr.2.2.1 x hx

/-- On a curvature-line domain, $r_\alpha \neq 0$ at each $x \in U$. -/
theorem paramTangent_zero_ne_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent r x 0 ≠ 0 := by
  intro h0
  apply hr.normalCross_ne_zero hx
  rw [ParametricSurface.normalCross_def, h0]
  ext k; simp

/-- On a curvature-line domain, $r_\beta \neq 0$ at each $x \in U$. -/
theorem paramTangent_one_ne_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent r x 1 ≠ 0 := by
  intro h0
  apply hr.normalCross_ne_zero hx
  rw [ParametricSurface.normalCross_def, h0]
  ext k; simp

/-- Strictly positive first metric coefficient $A_1(x) > 0$. -/
theorem metricA1_pos (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    0 < metricA1 r x :=
  norm_pos_iff.mpr (hr.paramTangent_zero_ne_zero hx)

/-- Strictly positive second metric coefficient $A_2(x) > 0$. -/
theorem metricA2_pos (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    0 < metricA2 r x :=
  norm_pos_iff.mpr (hr.paramTangent_one_ne_zero hx)

/-- First fundamental form off-diagonal entry $I_{01} = 0$ (eq. (1)). -/
theorem firstFundForm_zero_one (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.firstFundForm r x 0 1 = 0 :=
  hr.2.2.2.1 x hx

/-- First fundamental form off-diagonal entry $I_{10} = 0$ (eq. (1)). -/
theorem firstFundForm_one_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.firstFundForm r x 1 0 = 0 := by
  rw [(ParametricSurface.firstFundForm_isSymm r x).apply 0 1, hr.firstFundForm_zero_one hx]

/-- Tangent relation $r_\alpha = A_1 \mathbf{e}_1$ (eq. (2)). -/
theorem paramTangent_zero_eq (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent r x 0 = metricA1 r x • unitTan1 r x := by
  rw [unitTan1_def, smul_smul, mul_inv_cancel₀ (hr.metricA1_pos hx).ne', one_smul]

/-- Tangent relation $r_\beta = A_2 \mathbf{e}_2$ (eq. (2)). -/
theorem paramTangent_one_eq (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent r x 1 = metricA2 r x • unitTan2 r x := by
  rw [unitTan2_def, smul_smul, mul_inv_cancel₀ (hr.metricA2_pos hx).ne', one_smul]

/-- Orthogonality $\langle \mathbf{e}_1, \mathbf{e}_2 \rangle = 0$. -/
theorem inner_unitTan1_unitTan2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ⟪unitTan1 r x, unitTan2 r x⟫ = 0 := by
  have hI : ⟪ParametricSurface.paramTangent r x 0, ParametricSurface.paramTangent r x 1⟫ = 0 :=
    hr.firstFundForm_zero_one hx
  rw [unitTan1_def, unitTan2_def, real_inner_smul_left, real_inner_smul_right, hI, mul_zero,
    mul_zero]

/-- Unit norm $\|\mathbf{e}_1\| = 1$. -/
theorem norm_unitTan1 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ‖unitTan1 r x‖ = 1 := by
  rw [unitTan1_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr.metricA1_pos hx),
    ← metricA1_def, inv_mul_cancel₀ (hr.metricA1_pos hx).ne']

/-- Unit norm $\|\mathbf{e}_2\| = 1$. -/
theorem norm_unitTan2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ‖unitTan2 r x‖ = 1 := by
  rw [unitTan2_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr.metricA2_pos hx),
    ← metricA2_def, inv_mul_cancel₀ (hr.metricA2_pos hx).ne']

/-- Norm of the cross-product normal equals $A_1 A_2$. -/
theorem norm_normalCross (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ‖ParametricSurface.normalCross r x‖ = metricA1 r x * metricA2 r x := by
  rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def]
  exact InnerProductGeometry.norm_cross3_of_inner_eq_zero (hr.firstFundForm_zero_one hx)

/-- The unit normal equals $\mathbf{e}_1 \times \mathbf{e}_2$. -/
theorem unitNormal_eq_cross3 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.unitNormal r x =
      InnerProductGeometry.cross3 (unitTan1 r x) (unitTan2 r x) := by
  rw [ParametricSurface.unitNormal_def, hr.norm_normalCross hx, ParametricSurface.normalCross_def,
    ← InnerProductGeometry.cross3_def, unitTan1_def, unitTan2_def,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    smul_smul, mul_inv]

/-- The Darboux frame $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{N})$ is a right-handed orthonormal
frame in $\mathbb{R}^3$. -/
theorem isRightHandedFrame3 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    InnerProductGeometry.IsRightHandedFrame3
      (unitTan1 r x) (unitTan2 r x) (ParametricSurface.unitNormal r x) := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  exact ⟨hr.norm_unitTan1 hx, hr.norm_unitTan2 hx, hr.inner_unitTan1_unitTan2 hx,
    hr.unitNormal_eq_cross3 hx⟩

/-- Orthogonality of $\Phi$: $\Phi^\top \Phi = 1$. -/
theorem framePhi_transpose_mul (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    (framePhi r x).transpose * framePhi r x = 1 := by
  have hf := hr.isRightHandedFrame3 hx
  have hinner : ∀ a b : Fin 3,
      ⟪![unitTan1 r x, unitTan2 r x, ParametricSurface.unitNormal r x] a,
        ![unitTan1 r x, unitTan2 r x, ParametricSurface.unitNormal r x] b⟫ =
        if a = b then 1 else 0 := by
    intro a b
    have ho := (orthonormal_iff_ite.mp hf.orthonormal) a b
    simpa only [real_inner_comm] using ho
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hdot :
      (framePhi r x).transpose a 0 * framePhi r x 0 b +
          (framePhi r x).transpose a 1 * framePhi r x 1 b +
          (framePhi r x).transpose a 2 * framePhi r x 2 b =
        ⟪![unitTan1 r x, unitTan2 r x, ParametricSurface.unitNormal r x] a,
          ![unitTan1 r x, unitTan2 r x, ParametricSurface.unitNormal r x] b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [Matrix.transpose_apply] <;> ring
  rw [hdot, hinner a b, Matrix.one_apply]

/-- Orthogonality of $\Phi$: $\Phi \Phi^\top = 1$. -/
theorem framePhi_mul_transpose (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    framePhi r x * (framePhi r x).transpose = 1 :=
  mul_eq_one_comm.mpr (hr.framePhi_transpose_mul hx)

/-- Determinant of $\Phi$ equals $1$ ($\Phi \in SO(3)$). -/
theorem framePhi_det (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    (framePhi r x).det = 1 := by
  have hf := hr.isRightHandedFrame3 hx
  have hvol := hf.tripleProduct3_eq_one
  rw [InnerProductGeometry.tripleProduct3_eq_volumeForm,
    EuclideanSpace.volumeForm_basisFun_orientation_three] at hvol
  rw [Matrix.det_fin_three]
  have hdot :
      (framePhi r x 0 0 * framePhi r x 1 1 * framePhi r x 2 2 -
          framePhi r x 0 0 * framePhi r x 1 2 * framePhi r x 2 1 -
          framePhi r x 0 1 * framePhi r x 1 0 * framePhi r x 2 2 +
          framePhi r x 0 1 * framePhi r x 1 2 * framePhi r x 2 0 +
          framePhi r x 0 2 * framePhi r x 1 0 * framePhi r x 2 1 -
          framePhi r x 0 2 * framePhi r x 1 1 * framePhi r x 2 0) =
        ofLp (unitTan1 r x) ⬝ᵥ
          (ofLp (unitTan2 r x) ⨯₃ ofLp (ParametricSurface.unitNormal r x)) := by
    rw [dotProduct, Fin.sum_univ_three, ← InnerProductGeometry.ofLp_cross3,
      InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
      InnerProductGeometry.cross3_apply_two]
    simp_rw [framePhi_col0, framePhi_col1, framePhi_col2]
    ring
  rw [hdot, hvol]

/-! #### Smoothness on `U` -/

/-- `paramTangent r · i` is $C^2$ on `U` for each $i \in \{0, 1\}$. -/
theorem contDiffOn_paramTangent (hr : IsCurvatureLineOn r U) (i : Fin 2) :
    ContDiffOn ℝ 2 (fun x ↦ ParametricSurface.paramTangent r x i) U := by
  have hfun : (fun x ↦ ParametricSurface.paramTangent r x i) =
      fun x ↦ fderiv ℝ r x (EuclideanSpace.single i 1) := rfl
  rw [hfun]
  exact (hr.2.1.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const

/-- `metricA1 r` is $C^2$ on `U`. -/
theorem contDiffOn_metricA1 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (metricA1 r) U := by
  have hfun : metricA1 r = fun x ↦ √(‖ParametricSurface.paramTangent r x 0‖ ^ 2) := by
    funext x; rw [metricA1_def, Real.sqrt_sq (norm_nonneg _)]
  have hsq : ContDiffOn ℝ 2 (fun x ↦ ‖ParametricSurface.paramTangent r x 0‖ ^ 2) U := by
    have h := (hr.contDiffOn_paramTangent 0).inner ℝ (hr.contDiffOn_paramTangent 0)
    simpa only [real_inner_self_eq_norm_sq] using h
  rw [hfun]
  exact hsq.sqrt fun x hx ↦ pow_ne_zero 2 (hr.metricA1_pos hx).ne'

/-- `metricA2 r` is $C^2$ on `U`. -/
theorem contDiffOn_metricA2 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (metricA2 r) U := by
  have hfun : metricA2 r = fun x ↦ √(‖ParametricSurface.paramTangent r x 1‖ ^ 2) := by
    funext x; rw [metricA2_def, Real.sqrt_sq (norm_nonneg _)]
  have hsq : ContDiffOn ℝ 2 (fun x ↦ ‖ParametricSurface.paramTangent r x 1‖ ^ 2) U := by
    have h := (hr.contDiffOn_paramTangent 1).inner ℝ (hr.contDiffOn_paramTangent 1)
    simpa only [real_inner_self_eq_norm_sq] using h
  rw [hfun]
  exact hsq.sqrt fun x hx ↦ pow_ne_zero 2 (hr.metricA2_pos hx).ne'

/-- `unitTan1 r` is $C^2$ on `U`. -/
theorem contDiffOn_unitTan1 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (unitTan1 r) U :=
  (hr.contDiffOn_metricA1.inv fun _ hx ↦ (hr.metricA1_pos hx).ne').smul
    (hr.contDiffOn_paramTangent 0)

/-- `unitTan2 r` is $C^2$ on `U`. -/
theorem contDiffOn_unitTan2 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (unitTan2 r) U :=
  (hr.contDiffOn_metricA2.inv fun _ hx ↦ (hr.metricA2_pos hx).ne').smul
    (hr.contDiffOn_paramTangent 1)

private lemma contDiffOn_cross3 {V W : ℝ² → ℝ³} {n : WithTop ℕ∞}
    (hV : ContDiffOn ℝ n V U) (hW : ContDiffOn ℝ n W U) :
    ContDiffOn ℝ n (fun x ↦ InnerProductGeometry.cross3 (V x) (W x)) U := by
  have hfun : (fun x ↦ InnerProductGeometry.cross3 (V x) (W x)) =
      fun x ↦
        (((V x).ofLp 1 * (W x).ofLp 2 - (V x).ofLp 2 * (W x).ofLp 1) •
          EuclideanSpace.single 0 (1 : ℝ)) +
        (((V x).ofLp 2 * (W x).ofLp 0 - (V x).ofLp 0 * (W x).ofLp 2) •
          EuclideanSpace.single 1 (1 : ℝ)) +
        (((V x).ofLp 0 * (W x).ofLp 1 - (V x).ofLp 1 * (W x).ofLp 0) •
          EuclideanSpace.single 2 (1 : ℝ)) := by
    funext x; ext k
    fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
      InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]
  rw [hfun]
  have pV (k : Fin 3) : ContDiffOn ℝ n (fun x ↦ (V x).ofLp k) U :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have pW (k : Fin 3) : ContDiffOn ℝ n (fun x ↦ (W x).ofLp k) U :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  exact (((((pV 1).mul (pW 2)).sub ((pV 2).mul (pW 1))).smul contDiffOn_const).add
    ((((pV 2).mul (pW 0)).sub ((pV 0).mul (pW 2))).smul contDiffOn_const)).add
    ((((pV 0).mul (pW 1)).sub ((pV 1).mul (pW 0))).smul contDiffOn_const)

/-- `normalCross r` is $C^2$ on `U`. -/
theorem contDiffOn_normalCross (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (ParametricSurface.normalCross r) U := by
  refine (contDiffOn_cross3 (hr.contDiffOn_paramTangent 0)
    (hr.contDiffOn_paramTangent 1)).congr fun x _ ↦ ?_
  rw [ParametricSurface.normalCross_def, InnerProductGeometry.cross3_def]

/-- `ParametricSurface.unitNormal r` is $C^2$ on `U`. -/
theorem contDiffOn_unitNormal (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 2 (ParametricSurface.unitNormal r) U :=
  (contDiffOn_cross3 hr.contDiffOn_unitTan1 hr.contDiffOn_unitTan2).congr fun _ hx ↦
    hr.unitNormal_eq_cross3 hx

/-- `coeffP r` is $C^1$ on `U`. -/
theorem contDiffOn_coeffP (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (coeffP r) U := by
  have hd := (MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hr.contDiffOn_metricA1
    (m := (1 : WithTop ℕ∞)) (by norm_num)).2
  exact hd.div (hr.contDiffOn_metricA2.of_le (by norm_num)) fun _ hx ↦ (hr.metricA2_pos hx).ne'

/-- `coeffQ r` is $C^1$ on `U`. -/
theorem contDiffOn_coeffQ (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (coeffQ r) U := by
  have hd := (MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hr.contDiffOn_metricA2
    (m := (1 : WithTop ℕ∞)) (by norm_num)).1
  exact hd.div (hr.contDiffOn_metricA1.of_le (by norm_num)) fun _ hx ↦ (hr.metricA1_pos hx).ne'

/-- `coeffH0 r` is $C^1$ on `U`. -/
theorem contDiffOn_coeffH0 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (coeffH0 r) U := by
  have hN' : ContDiffOn ℝ 1 (fun x ↦ ParametricSurface.paramTangent
      (ParametricSurface.unitNormal r) x 0) U :=
    (hr.contDiffOn_unitNormal.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const
  exact hN'.inner ℝ (hr.contDiffOn_unitTan1.of_le (by norm_num))

/-- `coeffK0 r` is $C^1$ on `U`. -/
theorem contDiffOn_coeffK0 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (coeffK0 r) U := by
  have hN' : ContDiffOn ℝ 1 (fun x ↦ ParametricSurface.paramTangent
      (ParametricSurface.unitNormal r) x 1) U :=
    (hr.contDiffOn_unitNormal.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const
  exact hN'.inner ℝ (hr.contDiffOn_unitTan2.of_le (by norm_num))

/-- `principalCurv1 r` is $C^1$ on `U`. -/
theorem contDiffOn_principalCurv1 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (principalCurv1 r) U :=
  hr.contDiffOn_coeffH0.neg.div (hr.contDiffOn_metricA1.of_le (by norm_num))
    fun _ hx ↦ (hr.metricA1_pos hx).ne'

/-- `principalCurv2 r` is $C^1$ on `U`. -/
theorem contDiffOn_principalCurv2 (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (principalCurv2 r) U :=
  hr.contDiffOn_coeffK0.neg.div (hr.contDiffOn_metricA2.of_le (by norm_num))
    fun _ hx ↦ (hr.metricA2_pos hx).ne'

/-! #### Pointwise differentiability helpers on `U` -/

private lemma differentiableAt_metricA1 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (metricA1 r) x :=
  (hr.contDiffOn_metricA1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_metricA2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (metricA2 r) x :=
  (hr.contDiffOn_metricA2.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_unitTan1 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (unitTan1 r) x :=
  (hr.contDiffOn_unitTan1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_unitTan2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (unitTan2 r) x :=
  (hr.contDiffOn_unitTan2.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_unitNormal (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (ParametricSurface.unitNormal r) x :=
  (hr.contDiffOn_unitNormal.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_coeffP (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (coeffP r) x :=
  (hr.contDiffOn_coeffP.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero

private lemma differentiableAt_coeffQ (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (coeffQ r) x :=
  (hr.contDiffOn_coeffQ.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero

private lemma differentiableAt_coeffH0 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (coeffH0 r) x :=
  (hr.contDiffOn_coeffH0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero

private lemma differentiableAt_coeffK0 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    DifferentiableAt ℝ (coeffK0 r) x :=
  (hr.contDiffOn_coeffK0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero

private lemma contDiffAt_framePhi_entry (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun y ↦ framePhi r y i j) x := by
  have hu1 := hr.contDiffOn_unitTan1.contDiffAt (hr.1.mem_nhds hx)
  have hu2 := hr.contDiffOn_unitTan2.contDiffAt (hr.1.mem_nhds hx)
  have huN := hr.contDiffOn_unitNormal.contDiffAt (hr.1.mem_nhds hx)
  let proj : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  fin_cases j
  · exact proj.contDiff.contDiffAt.comp x hu1
  · exact proj.contDiff.contDiffAt.comp x hu2
  · exact proj.contDiff.contDiffAt.comp x huN

private lemma differentiableAt_framePhi_entry (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ framePhi r y i j) x :=
  (hr.contDiffAt_framePhi_entry hx i j).differentiableAt (by norm_num)

private lemma differentiableAt_surfaceL_entry (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ surfaceL r y i j) x := by
  have hp := hr.differentiableAt_coeffP hx
  have hH := hr.differentiableAt_coeffH0 hx
  fin_cases i <;> fin_cases j
  · exact differentiableAt_const (0 : ℝ)
  · exact hp
  · exact hH
  · exact hp.neg
  · exact differentiableAt_const (0 : ℝ)
  · exact differentiableAt_const (0 : ℝ)
  · exact hH.neg
  · exact differentiableAt_const (0 : ℝ)
  · exact differentiableAt_const (0 : ℝ)

private lemma differentiableAt_surfaceM_entry (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ surfaceM r y i j) x := by
  have hq := hr.differentiableAt_coeffQ hx
  have hK := hr.differentiableAt_coeffK0 hx
  fin_cases i <;> fin_cases j
  · exact differentiableAt_const (0 : ℝ)
  · exact hq.neg
  · exact differentiableAt_const (0 : ℝ)
  · exact hq
  · exact differentiableAt_const (0 : ℝ)
  · exact hK
  · exact differentiableAt_const (0 : ℝ)
  · exact hK.neg
  · exact differentiableAt_const (0 : ℝ)

/-! #### Compatibility of `r` and Eq. (2) -/

/-- Differentiating `r_α = A₁ e₁` in `β`. -/
private lemma paramSecondDeriv_one_zero_eq (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramSecondDeriv r x 1 0 =
      MinimalSurface.partialY (metricA1 r) x • unitTan1 r x +
        metricA1 r x • ParametricSurface.paramTangent (unitTan1 r) x 1 := by
  have hev : (fun y ↦ ParametricSurface.paramTangent r y 0) =ᶠ[𝓝 x]
      fun y ↦ metricA1 r y • unitTan1 r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.paramTangent_zero_eq hy
  rw [ParametricSurface.paramSecondDeriv_def, ← ParametricSurface.paramTangent_def]
  rw [paramTangent_congr_nhds hev 1,
    paramTangent_smul_one (hr.differentiableAt_metricA1 hx) (hr.differentiableAt_unitTan1 hx)]

/-- Differentiating `r_β = A₂ e₂` in `α`. -/
private lemma paramSecondDeriv_zero_one_eq (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramSecondDeriv r x 0 1 =
      MinimalSurface.partialX (metricA2 r) x • unitTan2 r x +
        metricA2 r x • ParametricSurface.paramTangent (unitTan2 r) x 0 := by
  have hev : (fun y ↦ ParametricSurface.paramTangent r y 1) =ᶠ[𝓝 x]
      fun y ↦ metricA2 r y • unitTan2 r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.paramTangent_one_eq hy
  rw [ParametricSurface.paramSecondDeriv_def, ← ParametricSurface.paramTangent_def]
  rw [paramTangent_congr_nhds hev 0,
    paramTangent_smul_zero (hr.differentiableAt_metricA2 hx) (hr.differentiableAt_unitTan2 hx)]

/-- Orthogonality of frame-vector derivatives with the same frame vector. -/
private lemma inner_paramTangent_unitTan1_self (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (unitTan1 r) x i, unitTan1 r x⟫ = 0 := by
  have hev : (fun y ↦ ⟪unitTan1 r y, unitTan1 r y⟫) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [real_inner_self_eq_norm_sq, hr.norm_unitTan1 hy, one_pow]
  have hd := hr.differentiableAt_unitTan1 hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 1 x)
    rw [partialX_inner hd hd, real_inner_comm (unitTan1 r x)] at h0
    change ⟪ParametricSurface.paramTangent (unitTan1 r) x 0, unitTan1 r x⟫ = 0
    rw [real_inner_comm]; linarith
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 1 x)
    rw [partialY_inner hd hd, real_inner_comm (unitTan1 r x)] at h1
    change ⟪ParametricSurface.paramTangent (unitTan1 r) x 1, unitTan1 r x⟫ = 0
    rw [real_inner_comm]; linarith

private lemma inner_paramTangent_unitTan2_self (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (unitTan2 r) x i, unitTan2 r x⟫ = 0 := by
  have hev : (fun y ↦ ⟪unitTan2 r y, unitTan2 r y⟫) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [real_inner_self_eq_norm_sq, hr.norm_unitTan2 hy, one_pow]
  have hd := hr.differentiableAt_unitTan2 hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 1 x)
    rw [partialX_inner hd hd, real_inner_comm (unitTan2 r x)] at h0
    change ⟪ParametricSurface.paramTangent (unitTan2 r) x 0, unitTan2 r x⟫ = 0
    rw [real_inner_comm]; linarith
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 1 x)
    rw [partialY_inner hd hd, real_inner_comm (unitTan2 r x)] at h1
    change ⟪ParametricSurface.paramTangent (unitTan2 r) x 1, unitTan2 r x⟫ = 0
    rw [real_inner_comm]; linarith

private lemma inner_paramTangent_unitNormal_self (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x i,
      ParametricSurface.unitNormal r x⟫ = 0 := by
  have hev : (fun y ↦ ⟪ParametricSurface.unitNormal r y, ParametricSurface.unitNormal r y⟫) =ᶠ[𝓝 x]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦
      ParametricSurface.inner_self_unitNormal_of_ne_zero (hr.normalCross_ne_zero hy)
  have hd := hr.differentiableAt_unitNormal hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 1 x)
    rw [partialX_inner hd hd, real_inner_comm (ParametricSurface.unitNormal r x)] at h0
    change ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0,
      ParametricSurface.unitNormal r x⟫ = 0
    rw [real_inner_comm]; linarith
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 1 x)
    rw [partialY_inner hd hd, real_inner_comm (ParametricSurface.unitNormal r x)] at h1
    change ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1,
      ParametricSurface.unitNormal r x⟫ = 0
    rw [real_inner_comm]; linarith

/-- Compatibility relation `(A₁)_β = p A₂` (eq. (2)). -/
theorem partialY_metricA1 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    MinimalSurface.partialY (metricA1 r) x = coeffP r x * metricA2 r x := by
  rw [coeffP_def, ffP_def, div_mul_cancel₀ _ (hr.metricA2_pos hx).ne']

/-- Compatibility relation `(A₂)_α = q A₁` (eq. (2)). -/
theorem partialX_metricA2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    MinimalSurface.partialX (metricA2 r) x = coeffQ r x * metricA1 r x := by
  rw [coeffQ_def, ffQ_def, div_mul_cancel₀ _ (hr.metricA1_pos hx).ne']

/-- Differentiating `⟨e₁, N⟩ = 0` and `⟨e₂, N⟩ = 0` gives `⟨(e₁)_i, N⟩ = -⟨e₁, N_i⟩` etc. -/
private lemma inner_paramTangent_unitTan1_unitNormal (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (unitTan1 r) x i, ParametricSurface.unitNormal r x⟫ =
      -⟪unitTan1 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x i⟫ := by
  have hev : (fun y ↦ ⟪unitTan1 r y, ParametricSurface.unitNormal r y⟫) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ (hr.isRightHandedFrame3 hy).inner_t_b
  have hd1 := hr.differentiableAt_unitTan1 hx
  have hdN := hr.differentiableAt_unitNormal hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 0 x)
    rw [partialX_inner hd1 hdN] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 0 x)
    rw [partialY_inner hd1 hdN] at h1
    exact eq_neg_of_add_eq_zero_left h1

private lemma inner_paramTangent_unitTan2_unitNormal (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (unitTan2 r) x i, ParametricSurface.unitNormal r x⟫ =
      -⟪unitTan2 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x i⟫ := by
  have hev : (fun y ↦ ⟪unitTan2 r y, ParametricSurface.unitNormal r y⟫) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ (hr.isRightHandedFrame3 hy).inner_n_b
  have hd2 := hr.differentiableAt_unitTan2 hx
  have hdN := hr.differentiableAt_unitNormal hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 0 x)
    rw [partialX_inner hd2 hdN] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 0 x)
    rw [partialY_inner hd2 hdN] at h1
    exact eq_neg_of_add_eq_zero_left h1

private lemma inner_paramTangent_unitTan1_unitTan2_add (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) (i : Fin 2) :
    ⟪ParametricSurface.paramTangent (unitTan1 r) x i, unitTan2 r x⟫ +
      ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan2 r) x i⟫ = 0 := by
  have hev : (fun y ↦ ⟪unitTan1 r y, unitTan2 r y⟫) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.inner_unitTan1_unitTan2 hy
  have hd1 := hr.differentiableAt_unitTan1 hx
  have hd2 := hr.differentiableAt_unitTan2 hx
  fin_cases i
  · have h0 := (MinimalSurface.partialX_congr_nhds hev).trans (MinimalSurface.partialX_const 0 x)
    rwa [partialX_inner hd1 hd2] at h0
  · have h1 := (MinimalSurface.partialY_congr_nhds hev).trans (MinimalSurface.partialY_const 0 x)
    rwa [partialY_inner hd1 hd2] at h1

private lemma inner_paramTangent_unitNormal_unitTan1_one (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1, unitTan1 r x⟫ = 0 := by
  have hr2 := (hr.contDiffAt hx).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hII01 : ParametricSurface.secondFundFormMat r x 0 1 = 0 := hr.2.2.2.2 x hx
  rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_comm hr2 0 1,
    paramSecondDeriv_one_zero_eq hr hx, inner_add_left, real_inner_smul_left,
    (hr.isRightHandedFrame3 hx).inner_t_b, mul_zero, zero_add, real_inner_smul_left,
    inner_paramTangent_unitTan1_unitNormal hr hx 1] at hII01
  have hzero := neg_eq_zero.mp ((mul_eq_zero.mp hII01).resolve_left (hr.metricA1_pos hx).ne')
  rwa [real_inner_comm] at hzero

private lemma inner_paramTangent_unitNormal_unitTan2_zero (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    ⟪ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0, unitTan2 r x⟫ = 0 := by
  have hII10 : ParametricSurface.secondFundFormMat r x 0 1 = 0 := hr.2.2.2.2 x hx
  rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_zero_one_eq hr hx, inner_add_left,
    real_inner_smul_left, (hr.isRightHandedFrame3 hx).inner_n_b, mul_zero, zero_add,
    real_inner_smul_left, inner_paramTangent_unitTan2_unitNormal hr hx 0] at hII10
  have hzero := neg_eq_zero.mp ((mul_eq_zero.mp hII10).resolve_left (hr.metricA2_pos hx).ne')
  rwa [real_inner_comm] at hzero

/-- Compatibility relation `(e₁)_β = q e₂` (eq. (2)). -/
theorem paramTangent_unitTan1_one (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (unitTan1 r) x 1 = coeffQ r x • unitTan2 r x := by
  have hr2 := (hr.contDiffAt hx).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hcompat := ParametricSurface.paramSecondDeriv_comm hr2 1 0
  rw [paramSecondDeriv_one_zero_eq hr hx, paramSecondDeriv_zero_one_eq hr hx] at hcompat
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add (ParametricSurface.paramTangent (unitTan1 r) x 1)
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan1 r) x 1⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan1_self hr hx 1]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (unitTan1 r) x 1⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan1_unitNormal hr hx 1,
      ← real_inner_comm, inner_paramTangent_unitNormal_unitTan1_one hr hx, neg_zero]
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (unitTan1 r) x 1⟫ = coeffQ r x := by
    have hdot := congrArg (inner ℝ (unitTan2 r x)) hcompat
    have hself0 : ⟪unitTan2 r x, ParametricSurface.paramTangent (unitTan2 r) x 0⟫ = 0 := by
      rw [real_inner_comm, inner_paramTangent_unitTan2_self hr hx 0]
    rw [inner_add_right, real_inner_smul_right, hf.inner_n_t, mul_zero, zero_add,
      real_inner_smul_right, inner_add_right, real_inner_smul_right, hf.inner_n_n, mul_one,
      real_inner_smul_right, hself0, mul_zero, add_zero] at hdot
    rw [coeffQ_def, ffQ_def, eq_div_iff (hr.metricA1_pos hx).ne']
    linarith
  rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_add, add_zero] at hexp
  exact hexp

/-- Compatibility relation `(e₂)_α = p e₁` (eq. (2)). -/
theorem paramTangent_unitTan2_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (unitTan2 r) x 0 = coeffP r x • unitTan1 r x := by
  have hr2 := (hr.contDiffAt hx).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hcompat := ParametricSurface.paramSecondDeriv_comm hr2 0 1
  rw [paramSecondDeriv_zero_one_eq hr hx, paramSecondDeriv_one_zero_eq hr hx] at hcompat
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add (ParametricSurface.paramTangent (unitTan2 r) x 0)
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (unitTan2 r) x 0⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan2_self hr hx 0]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (unitTan2 r) x 0⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan2_unitNormal hr hx 0,
      ← real_inner_comm, inner_paramTangent_unitNormal_unitTan2_zero hr hx, neg_zero]
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan2 r) x 0⟫ = coeffP r x := by
    have hdot := congrArg (inner ℝ (unitTan1 r x)) hcompat
    have hself1 : ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan1 r) x 1⟫ = 0 := by
      rw [real_inner_comm, inner_paramTangent_unitTan1_self hr hx 1]
    rw [inner_add_right, real_inner_smul_right, hf.inner_t_n, mul_zero, zero_add,
      real_inner_smul_right, inner_add_right, real_inner_smul_right, hf.inner_t_t, mul_one,
      real_inner_smul_right, hself1, mul_zero, add_zero] at hdot
    rw [coeffP_def, ffP_def, eq_div_iff (hr.metricA2_pos hx).ne']
    linarith
  rw [hc0, hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hexp
  exact hexp

/-! #### Weingarten / Rodrigues formulas and curvature bridges (eqs. (3)–(5)) -/

/-- Weingarten formula `N_α = H₀ e₁` (eq. (3)). -/
theorem paramTangent_unitNormal_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0 =
      coeffH0 r x • unitTan1 r x := by
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add
    (ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0)
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0⟫ =
      coeffH0 r x := by
    rw [real_inner_comm, coeffH0_def]
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0⟫ =
      0 := by
    rw [real_inner_comm, inner_paramTangent_unitNormal_unitTan2_zero hr hx]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitNormal_self hr hx 0]
  rw [hc0, hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hexp
  exact hexp

/-- Weingarten formula `N_β = K₀ e₂` (eq. (3)). -/
theorem paramTangent_unitNormal_one (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1 =
      coeffK0 r x • unitTan2 r x := by
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add
    (ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1)
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1⟫ =
      0 := by
    rw [real_inner_comm, inner_paramTangent_unitNormal_unitTan1_one hr hx]
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1⟫ =
      coeffK0 r x := by
    rw [real_inner_comm, coeffK0_def]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitNormal_self hr hx 1]
  rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_add, add_zero] at hexp
  exact hexp

/-- `H₀ = -κ₁ A₁ = ffH0 A₁ κ₁` (eq. (4)). -/
theorem coeffH0_eq_neg_principalCurv1_mul (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffH0 r x = -principalCurv1 r x * metricA1 r x := by
  rw [principalCurv1_def, neg_div, neg_neg, div_mul_cancel₀ _ (hr.metricA1_pos hx).ne']

/-- `H₀ = ffH0 (metricA1 r) (principalCurv1 r) x` (eq. (4)). -/
theorem coeffH0_eq_ffH0 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffH0 r x = ffH0 (metricA1 r) (principalCurv1 r) x :=
  hr.coeffH0_eq_neg_principalCurv1_mul hx

/-- `K₀ = -κ₂ A₂ = ffK0 A₂ κ₂` (eq. (4)). -/
theorem coeffK0_eq_neg_principalCurv2_mul (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffK0 r x = -principalCurv2 r x * metricA2 r x := by
  rw [principalCurv2_def, neg_div, neg_neg, div_mul_cancel₀ _ (hr.metricA2_pos hx).ne']

/-- `K₀ = ffK0 (metricA2 r) (principalCurv2 r) x` (eq. (4)). -/
theorem coeffK0_eq_ffK0 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffK0 r x = ffK0 (metricA2 r) (principalCurv2 r) x :=
  hr.coeffK0_eq_neg_principalCurv2_mul hx

/-- Expressing `H₀` via the second fundamental form entry `II₀₀`: `H₀ = -II₀₀ / A₁`. -/
theorem coeffH0_eq_neg_secondFundFormMat_div (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffH0 r x = -ParametricSurface.secondFundFormMat r x 0 0 / metricA1 r x := by
  have hII : ParametricSurface.secondFundFormMat r x 0 0 =
      ⟪ParametricSurface.paramSecondDeriv r x 0 0, ParametricSurface.unitNormal r x⟫ := rfl
  have hev : (fun y ↦ ParametricSurface.paramTangent r y 0) =ᶠ[𝓝 x]
      fun y ↦ metricA1 r y • unitTan1 r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.paramTangent_zero_eq hy
  rw [ParametricSurface.paramSecondDeriv_def, ← ParametricSurface.paramTangent_def,
    paramTangent_congr_nhds hev 0,
    paramTangent_smul_zero (hr.differentiableAt_metricA1 hx) (hr.differentiableAt_unitTan1 hx),
    inner_add_left, real_inner_smul_left, (hr.isRightHandedFrame3 hx).inner_t_b, mul_zero,
    zero_add, real_inner_smul_left, inner_paramTangent_unitTan1_unitNormal hr hx 0,
    ← real_inner_comm, ← coeffH0_def] at hII
  rw [hII]
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  field_simp [hA1]

/-- Expressing `K₀` via the second fundamental form entry `II₁₁`: `K₀ = -II₁₁ / A₂`. -/
theorem coeffK0_eq_neg_secondFundFormMat_div (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffK0 r x = -ParametricSurface.secondFundFormMat r x 1 1 / metricA2 r x := by
  have hII : ParametricSurface.secondFundFormMat r x 1 1 =
      ⟪ParametricSurface.paramSecondDeriv r x 1 1, ParametricSurface.unitNormal r x⟫ := rfl
  have hev : (fun y ↦ ParametricSurface.paramTangent r y 1) =ᶠ[𝓝 x]
      fun y ↦ metricA2 r y • unitTan2 r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.paramTangent_one_eq hy
  rw [ParametricSurface.paramSecondDeriv_def, ← ParametricSurface.paramTangent_def,
    paramTangent_congr_nhds hev 1,
    paramTangent_smul_one (hr.differentiableAt_metricA2 hx) (hr.differentiableAt_unitTan2 hx),
    inner_add_left, real_inner_smul_left, (hr.isRightHandedFrame3 hx).inner_n_b, mul_zero,
    zero_add, real_inner_smul_left, inner_paramTangent_unitTan2_unitNormal hr hx 1,
    ← real_inner_comm, ← coeffK0_def] at hII
  rw [hII]
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  field_simp [hA2]

/-- Principal curvature $\kappa_1 = II_{00} / A_1^2$. -/
theorem principalCurv1_eq_secondFundFormMat_div (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    principalCurv1 r x = ParametricSurface.secondFundFormMat r x 0 0 / metricA1 r x ^ 2 := by
  rw [principalCurv1_def, hr.coeffH0_eq_neg_secondFundFormMat_div hx]
  ring

/-- Principal curvature $\kappa_2 = II_{11} / A_2^2$. -/
theorem principalCurv2_eq_secondFundFormMat_div (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    principalCurv2 r x = ParametricSurface.secondFundFormMat r x 1 1 / metricA2 r x ^ 2 := by
  rw [principalCurv2_def, hr.coeffK0_eq_neg_secondFundFormMat_div hx]
  ring

/-- Rodrigues / Weingarten formula `N_α = -κ₁ r_α` (eq. (5)). -/
theorem paramTangent_unitNormal_zero_eq_neg_principalCurv1 (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 0 =
      -principalCurv1 r x • ParametricSurface.paramTangent r x 0 := by
  rw [hr.paramTangent_unitNormal_zero hx, hr.coeffH0_eq_neg_principalCurv1_mul hx,
    hr.paramTangent_zero_eq hx, smul_smul]

/-- Rodrigues / Weingarten formula `N_β = -κ₂ r_β` (eq. (5)). -/
theorem paramTangent_unitNormal_one_eq_neg_principalCurv2 (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (ParametricSurface.unitNormal r) x 1 =
      -principalCurv2 r x • ParametricSurface.paramTangent r x 1 := by
  rw [hr.paramTangent_unitNormal_one hx, hr.coeffK0_eq_neg_principalCurv2_mul hx,
    hr.paramTangent_one_eq hx, smul_smul]

/-- When `H₀ ≠ 0`, `R₁ ≠ 0`, and on `U`, `H₀ = A₁ / R₁` (eq. (4)). -/
theorem curvRadius1_ne_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hH : coeffH0 r x ≠ 0) : curvRadius1 r x ≠ 0 :=
  div_ne_zero (hr.metricA1_pos hx).ne' hH

theorem coeffH0_eq_div_curvRadius1 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffH0 r x = metricA1 r x / curvRadius1 r x := by
  rw [curvRadius1_def, div_div_cancel₀ (hr.metricA1_pos hx).ne']

/-- When `K₀ ≠ 0`, `R₂ ≠ 0`, and on `U`, `K₀ = A₂ / R₂` (eq. (4)). -/
theorem curvRadius2_ne_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hK : coeffK0 r x ≠ 0) : curvRadius2 r x ≠ 0 :=
  div_ne_zero (hr.metricA2_pos hx).ne' hK

theorem coeffK0_eq_div_curvRadius2 (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    coeffK0 r x = metricA2 r x / curvRadius2 r x := by
  rw [curvRadius2_def, div_div_cancel₀ (hr.metricA2_pos hx).ne']

/-! #### Curvature bridges to `ParametricSurface.meanCurvature` and `gaussCurvature` -/

/-- `ParametricSurface.meanCurvature r x = (κ₁ + κ₂) / 2`. -/
theorem meanCurvature_eq_half_add (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.meanCurvature r x = (principalCurv1 r x + principalCurv2 r x) / 2 := by
  have hr2 := (hr.contDiffAt hx).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  rw [ParametricSurface.meanCurvature_eq_div_symm hr2 (hr.normalCross_ne_zero hx)]
  rw [firstFundForm_zero_zero, firstFundForm_one_one, hr.firstFundForm_zero_one hx,
    hr.2.2.2.2 x hx, hr.principalCurv1_eq_secondFundFormMat_div hx,
    hr.principalCurv2_eq_secondFundFormMat_div hx]
  have hA1 : metricA1 r x ^ 2 ≠ 0 := pow_ne_zero 2 (hr.metricA1_pos hx).ne'
  have hA2 : metricA2 r x ^ 2 ≠ 0 := pow_ne_zero 2 (hr.metricA2_pos hx).ne'
  rw [div_add_div _ _ hA1 hA2, div_div]
  ring

/-- `ParametricSurface.meanCurvature r x = -((R₁)⁻¹ + (R₂)⁻¹) / 2`. -/
theorem meanCurvature_eq_neg_half_inv_curvRadius_add (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    ParametricSurface.meanCurvature r x = -((curvRadius1 r x)⁻¹ + (curvRadius2 r x)⁻¹) / 2 := by
  rw [hr.meanCurvature_eq_half_add hx, inv_curvRadius1_eq_neg_principalCurv1 r x,
    inv_curvRadius2_eq_neg_principalCurv2 r x]
  ring

/-- `ParametricSurface.gaussCurvature r x = κ₁ * κ₂`. -/
theorem gaussCurvature_eq_mul (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.gaussCurvature r x = principalCurv1 r x * principalCurv2 r x := by
  have hr2 := (hr.contDiffAt hx).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  rw [ParametricSurface.gaussCurvature_eq_det_div (hr.normalCross_ne_zero hx),
    Matrix.det_fin_two, Matrix.det_fin_two,
    (ParametricSurface.secondFundFormMat_isSymm hr2).apply 0 1, hr.2.2.2.2 x hx,
    firstFundForm_zero_zero, firstFundForm_one_one, hr.firstFundForm_zero_one hx,
    hr.firstFundForm_one_zero hx, hr.principalCurv1_eq_secondFundFormMat_div hx,
    hr.principalCurv2_eq_secondFundFormMat_div hx]
  simp only [mul_zero, sub_zero, div_mul_div_comm]

/-- `ParametricSurface.gaussCurvature r x = 1 / (R₁ * R₂)`. -/
theorem gaussCurvature_eq_inv_curvRadius_mul (hr : IsCurvatureLineOn r U) {x : ℝ²}
    (hx : x ∈ U) :
    ParametricSurface.gaussCurvature r x = 1 / (curvRadius1 r x * curvRadius2 r x) := by
  rw [hr.gaussCurvature_eq_mul hx, ← neg_neg (principalCurv1 r x),
    ← neg_neg (principalCurv2 r x), ← inv_curvRadius1_eq_neg_principalCurv1 r x,
    ← inv_curvRadius2_eq_neg_principalCurv2 r x]
  ring

/-! #### Gauss formulas (eq. (6)), Matrix Gauss–Weingarten equations (eq. (7)), and GMC -/

/-- First Gauss formula `(e₁)_α = -p e₂ - H₀ N` (eq. (6)). -/
theorem paramTangent_unitTan1_zero (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (unitTan1 r) x 0 =
      -coeffP r x • unitTan2 r x - coeffH0 r x • ParametricSurface.unitNormal r x := by
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add (ParametricSurface.paramTangent (unitTan1 r) x 0)
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan1 r) x 0⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan1_self hr hx 0]
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (unitTan1 r) x 0⟫ = -coeffP r x := by
    rw [real_inner_comm, eq_neg_of_add_eq_zero_left
      (inner_paramTangent_unitTan1_unitTan2_add hr hx 0),
      real_inner_comm, hr.paramTangent_unitTan2_zero hx, real_inner_smul_left, hf.inner_t_t,
      mul_one]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (unitTan1 r) x 0⟫ = -coeffH0 r x := by
    rw [real_inner_comm, inner_paramTangent_unitTan1_unitNormal hr hx 0, real_inner_comm,
      coeffH0_def]
  rw [hc0, hc1, hc2, zero_smul, zero_add] at hexp
  simpa only [sub_eq_add_neg, neg_smul] using hexp

/-- Second Gauss formula `(e₂)_β = -q e₁ - K₀ N` (eq. (6)). -/
theorem paramTangent_unitTan2_one (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (unitTan2 r) x 1 =
      -coeffQ r x • unitTan1 r x - coeffK0 r x • ParametricSurface.unitNormal r x := by
  have hf := hr.isRightHandedFrame3 hx
  have hexp := hf.eq_inner_smul_add (ParametricSurface.paramTangent (unitTan2 r) x 1)
  have hc1 : ⟪unitTan2 r x, ParametricSurface.paramTangent (unitTan2 r) x 1⟫ = 0 := by
    rw [real_inner_comm, inner_paramTangent_unitTan2_self hr hx 1]
  have hc0 : ⟪unitTan1 r x, ParametricSurface.paramTangent (unitTan2 r) x 1⟫ = -coeffQ r x := by
    rw [eq_neg_of_add_eq_zero_right (inner_paramTangent_unitTan1_unitTan2_add hr hx 1),
      hr.paramTangent_unitTan1_one hx, real_inner_smul_left, hf.inner_n_n, mul_one]
  have hc2 : ⟪ParametricSurface.unitNormal r x,
      ParametricSurface.paramTangent (unitTan2 r) x 1⟫ = -coeffK0 r x := by
    rw [real_inner_comm, inner_paramTangent_unitTan2_unitNormal hr hx 1, real_inner_comm,
      coeffK0_def]
  rw [hc0, hc1, hc2, zero_smul, add_zero] at hexp
  simpa only [sub_eq_add_neg, neg_smul] using hexp

/-- **First matrix Gauss–Weingarten equation** $\Phi_\alpha = \Phi L$ (eq. (7)). -/
theorem matPartialX_framePhi (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    matPartialX (framePhi r) x = framePhi r x * surfaceL r x := by
  have he1_0 := hr.paramTangent_unitTan1_zero hx
  have he2_0 := hr.paramTangent_unitTan2_zero hx
  have hN_0 := hr.paramTangent_unitNormal_zero hx
  have hd1 := hr.differentiableAt_unitTan1 hx
  have hd2 := hr.differentiableAt_unitTan2 hx
  have hdN := hr.differentiableAt_unitNormal hx
  ext i j
  rw [matPartialX_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · change MinimalSurface.partialX (fun y ↦ (unitTan1 r y).ofLp i) x = _
    rw [← ofLp_paramTangent_zero hd1 i, he1_0]
    simp [surfaceL]
    ring
  · change MinimalSurface.partialX (fun y ↦ (unitTan2 r y).ofLp i) x = _
    rw [← ofLp_paramTangent_zero hd2 i, he2_0]
    simp [surfaceL]
    ring
  · change MinimalSurface.partialX (fun y ↦ (ParametricSurface.unitNormal r y).ofLp i) x = _
    rw [← ofLp_paramTangent_zero hdN i, hN_0]
    simp [surfaceL]
    ring

/-- **Second matrix Gauss–Weingarten equation** $\Phi_\beta = \Phi M$ (eq. (7)). -/
theorem matPartialY_framePhi (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    matPartialY (framePhi r) x = framePhi r x * surfaceM r x := by
  have he1_1 := hr.paramTangent_unitTan1_one hx
  have he2_1 := hr.paramTangent_unitTan2_one hx
  have hN_1 := hr.paramTangent_unitNormal_one hx
  have hd1 := hr.differentiableAt_unitTan1 hx
  have hd2 := hr.differentiableAt_unitTan2 hx
  have hdN := hr.differentiableAt_unitNormal hx
  ext i j
  rw [matPartialY_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · change MinimalSurface.partialY (fun y ↦ (unitTan1 r y).ofLp i) x = _
    rw [← ofLp_paramTangent_one hd1 i, he1_1]
    simp [surfaceM]
    ring
  · change MinimalSurface.partialY (fun y ↦ (unitTan2 r y).ofLp i) x = _
    rw [← ofLp_paramTangent_one hd2 i, he2_1]
    simp [surfaceM]
    ring
  · change MinimalSurface.partialY (fun y ↦ (ParametricSurface.unitNormal r y).ofLp i) x = _
    rw [← ofLp_paramTangent_one hdN i, hN_1]
    simp [surfaceM]
    ring

/-- **Matrix Gauss–Mainardi–Codazzi theorem** $L_\beta - M_\alpha = [L, M]$ (eq. (9)). -/
theorem matGMC (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U) :
    matPartialY (surfaceL r) x - matPartialX (surfaceM r) x =
      matComm (surfaceL r x) (surfaceM r x) := by
  have hXY : matPartialX (matPartialY (framePhi r)) x =
      matPartialY (matPartialX (framePhi r)) x :=
    matPartialX_matPartialY_eq (hr.contDiffAt_framePhi_entry hx)
  have hevX : matPartialX (framePhi r) =ᶠ[𝓝 x] fun y ↦ framePhi r y * surfaceL r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.matPartialX_framePhi hy
  have hevY : matPartialY (framePhi r) =ᶠ[𝓝 x] fun y ↦ framePhi r y * surfaceM r y :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ hr.matPartialY_framePhi hy
  have hL : matPartialX (matPartialY (framePhi r)) x =
      matPartialX (framePhi r) x * surfaceM r x + framePhi r x * matPartialX (surfaceM r) x := by
    rw [matPartialX_congr_nhds hevY,
      matPartialX_mul (hr.differentiableAt_framePhi_entry hx)
        (hr.differentiableAt_surfaceM_entry hx)]
  have hR : matPartialY (matPartialX (framePhi r)) x =
      matPartialY (framePhi r) x * surfaceL r x + framePhi r x * matPartialY (surfaceL r) x := by
    rw [matPartialY_congr_nhds hevX,
      matPartialY_mul (hr.differentiableAt_framePhi_entry hx)
        (hr.differentiableAt_surfaceL_entry hx)]
  rw [hL, hR, hr.matPartialX_framePhi hx, hr.matPartialY_framePhi hx] at hXY
  have hPhi_diff :
      framePhi r x * (matPartialY (surfaceL r) x - matPartialX (surfaceM r) x) =
        framePhi r x * matComm (surfaceL r x) (surfaceM r x) := by
    rw [Matrix.mul_sub, matComm_def, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hcalc :
        framePhi r x * surfaceL r x * surfaceM r x + framePhi r x * matPartialX (surfaceM r) x =
          framePhi r x * surfaceM r x * surfaceL r x + framePhi r x * matPartialY (surfaceL r) x :=
      by simpa only [Matrix.mul_assoc] using hXY
    exact sub_eq_of_eq_add (by
      have h1 : framePhi r x * matPartialY (surfaceL r) x =
          framePhi r x * surfaceL r x * surfaceM r x + framePhi r x * matPartialX (surfaceM r) x -
            framePhi r x * surfaceM r x * surfaceL r x := eq_sub_of_add_eq' hcalc.symm
      rw [h1]; abel)
  have hmul := congrArg (fun A ↦ (framePhi r x).transpose * A) hPhi_diff
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr.framePhi_transpose_mul hx, Matrix.one_mul,
    Matrix.one_mul] at hmul
  exact hmul

/-- **Scalar Gauss–Mainardi–Codazzi system** holds on `U` (eq. (11)). -/
theorem isGMCSystemOn (hr : IsCurvatureLineOn r U) :
    IsGMCSystemOn (coeffP r) (coeffQ r) (coeffH0 r) (coeffK0 r) U :=
  (matGMC_iff_isGMCSystemOn (coeffP r) (coeffQ r) (coeffH0 r) (coeffK0 r) U).mp
    fun _ hx ↦ hr.matGMC hx

/-- **Fundamental-form GMC theorem**: `(metricA1 r, metricA2 r, principalCurv1 r, principalCurv2 r)`
satisfies `IsGMCFundamentalFormOn` on `U`. -/
theorem isGMCFundamentalFormOn (hr : IsCurvatureLineOn r U) :
    IsGMCFundamentalFormOn (metricA1 r) (metricA2 r) (principalCurv1 r) (principalCurv2 r) U := by
  refine ⟨hr.1, hr.contDiffOn_metricA1, hr.contDiffOn_metricA2, hr.contDiffOn_principalCurv1,
    hr.contDiffOn_principalCurv2, fun _ hx ↦ hr.metricA1_pos hx, fun _ hx ↦ hr.metricA2_pos hx,
    ?_⟩
  have hP : coeffP r = ffP (metricA1 r) (metricA2 r) := rfl
  have hQ : coeffQ r = ffQ (metricA1 r) (metricA2 r) := rfl
  have hH : ∀ x ∈ U, ffH0 (metricA1 r) (principalCurv1 r) x = coeffH0 r x :=
    fun x hx ↦ (hr.coeffH0_eq_ffH0 hx).symm
  have hK : ∀ x ∈ U, ffK0 (metricA2 r) (principalCurv2 r) x = coeffK0 r x :=
    fun x hx ↦ (hr.coeffK0_eq_ffK0 hx).symm
  have hevH : ∀ x ∈ U, ffH0 (metricA1 r) (principalCurv1 r) =ᶠ[𝓝 x] coeffH0 r := fun x hx ↦
    Filter.eventually_of_mem (hr.1.mem_nhds hx) hH
  have hevK : ∀ x ∈ U, ffK0 (metricA2 r) (principalCurv2 r) =ᶠ[𝓝 x] coeffK0 r := fun x hx ↦
    Filter.eventually_of_mem (hr.1.mem_nhds hx) hK
  rcases hr.isGMCSystemOn with ⟨hG, hMC1, hMC2⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hP, ← hQ, hH x hx, hK x hx]; exact hG x hx
  · rw [← hP, MinimalSurface.partialY_congr_nhds (hevH x hx), hK x hx]; exact hMC1 x hx
  · rw [← hQ, MinimalSurface.partialX_congr_nhds (hevK x hx), hH x hx]; exact hMC2 x hx

end IsCurvatureLineOn

end ExtrinsicCurvatureLine

end Papers.arxiv_2406_05997
