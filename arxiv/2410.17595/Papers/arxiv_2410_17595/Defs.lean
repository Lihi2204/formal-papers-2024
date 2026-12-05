module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian J. Hindenlang, Gabriel G. Plunk,
   Omar Maj, "Computing MHD equilibria of stellarators with a flexible coordinate frame",
   arXiv:2410.17595 (v1), https://arxiv.org/abs/2410.17595v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for Flexible Coordinate Frames ($G$-Frames)

This module establishes the shared definitions for formalizing Hindenlang, Plunk, and Maj
(`arXiv:2410.17595v1`), *Computing MHD equilibria of stellarators with a flexible coordinate frame*:

1. **Coordinate partial derivatives, induced metric tensor, and Jacobian determinant**
   (`coordPartDeriv`, `coordJacobianMatrix`, `metricTensorAt`, `jacobianDetAt`) for maps
   `ℝ³ → ℝ³` on `EuclideanSpace ℝ (Fin 3)`.
2. **General coordinate frames (`GFrame`)** (`sec:gff_def`): a differentiable guiding curve
   $X_0(\zeta)$ and differentiable transverse vectors $N(\zeta), B(\zeta)$ satisfying the
   right-handed non-degeneracy condition $X_0'(\zeta) \cdot (N(\zeta) \times B(\zeta)) > 0$,
   together with closedness (`IsClosedGFrame`) and non-vacuity witnesses (`torusGFrame`,
   `not_rightHanded_degenerate`).
3. **Coordinate mappings and $G$-frame invariants** (`sec:equi`, `app:jacobian`):
   the $G$-frame map `gFrameMap` $h(q^1, q^2, \zeta) = X_0(\zeta) + q^1 N(\zeta) + q^2 B(\zeta)$,
   its tangential derivative vector `gFrameTangentialVec` $\tilde{T}_q$, Jacobian
   `gFrameJacobian` $\mathcal{J}_h$, metric tensor `gFrameMetric` $G$, flux-aligned
   cross-section map `fluxTiltedMap` $\tilde{X}$, and reference frames `periodicCylinderMap` and
   `cylindricalMap`.

## Main declarations

- `Papers.arxiv_2410_17595.coordPartDeriv`, `Papers.arxiv_2410_17595.coordJacobianMatrix`,
  `Papers.arxiv_2410_17595.metricTensorAt`, `Papers.arxiv_2410_17595.jacobianDetAt`
- `Papers.arxiv_2410_17595.GFrame`, `Papers.arxiv_2410_17595.IsClosedGFrame`
- `Papers.arxiv_2410_17595.gFrameMap`, `Papers.arxiv_2410_17595.gFrameTangentialVec`,
  `Papers.arxiv_2410_17595.gFrameJacobian`, `Papers.arxiv_2410_17595.gFrameMetric`
- `Papers.arxiv_2410_17595.fluxTiltedMap`, `Papers.arxiv_2410_17595.periodicCylinderMap`,
  `Papers.arxiv_2410_17595.cylindricalMap`
- `Papers.arxiv_2410_17595.torusGFrame`, `Papers.arxiv_2410_17595.torusGFrame_closed`

## Source correspondence

- `\label{sec:equi}`: `fluxTiltedMap`, `periodicCylinderMap`, `cylindricalMap`,
  `coordPartDeriv`, `metricTensorAt`, `jacobianDetAt`, `gFrameMap`, `gFrameTangentialVec`,
  `gFrameMetric`, `gFrameJacobian`
- `\label{sec:gff_def}`: `GFrame`, `IsClosedGFrame`, `torusGFrame`

## Formalization Notes

None in this definitions module.
-/

public section

open Function InnerProductGeometry Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_17595

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section CoordinateCalculus

/-- Coordinate partial derivative $\partial_{q^i} f(p)$ of a map $f : \mathbb{R}^3 \to
\mathbb{R}^3$ along the $i$-th standard basis direction. -/
noncomputable def coordPartDeriv (f : ℝ³ → ℝ³) (p : ℝ³) (i : Fin 3) : ℝ³ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordPartDeriv`. -/
lemma coordPartDeriv_def (f : ℝ³ → ℝ³) (p : ℝ³) (i : Fin 3) :
    coordPartDeriv f p i = fderiv ℝ f p (EuclideanSpace.single i 1) := by
  rfl

/-- $3 \times 3$ Jacobian matrix $(Df(p))_{i, j} = \partial_{q^j} f_i(p)$ of a map
$f : \mathbb{R}^3 \to \mathbb{R}^3$ in standard Euclidean coordinates. -/
noncomputable def coordJacobianMatrix (f : ℝ³ → ℝ³) (p : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (coordPartDeriv f p j).ofLp i

/-- Definitional unfolding of `coordJacobianMatrix`. -/
lemma coordJacobianMatrix_def (f : ℝ³ → ℝ³) (p : ℝ³) :
    coordJacobianMatrix f p = Matrix.of fun i j ↦ (coordPartDeriv f p j).ofLp i := by
  rfl

/-- Entrywise evaluation of `coordJacobianMatrix`. -/
@[simp]
lemma coordJacobianMatrix_apply (f : ℝ³ → ℝ³) (p : ℝ³) (i j : Fin 3) :
    coordJacobianMatrix f p i j = (coordPartDeriv f p j).ofLp i := by
  rfl

/-- Induced $3 \times 3$ Riemannian metric tensor $G_{i j}(p) = \langle \partial_{q^i} f(p),
\partial_{q^j} f(p) \rangle$ of a map $f : \mathbb{R}^3 \to \mathbb{R}^3$. -/
noncomputable def metricTensorAt (f : ℝ³ → ℝ³) (p : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ⟪coordPartDeriv f p i, coordPartDeriv f p j⟫

/-- Definitional unfolding of `metricTensorAt`. -/
lemma metricTensorAt_def (f : ℝ³ → ℝ³) (p : ℝ³) :
    metricTensorAt f p = Matrix.of fun i j ↦ ⟪coordPartDeriv f p i, coordPartDeriv f p j⟫ := by
  rfl

/-- Entrywise evaluation of `metricTensorAt`. -/
@[simp]
lemma metricTensorAt_apply (f : ℝ³ → ℝ³) (p : ℝ³) (i j : Fin 3) :
    metricTensorAt f p i j = ⟪coordPartDeriv f p i, coordPartDeriv f p j⟫ := by
  rfl

/-- Jacobian determinant $\det(Df(p))$ of a map $f : \mathbb{R}^3 \to \mathbb{R}^3$. -/
noncomputable def jacobianDetAt (f : ℝ³ → ℝ³) (p : ℝ³) : ℝ :=
  ContinuousLinearMap.det (fderiv ℝ f p)

/-- Definitional unfolding of `jacobianDetAt`. -/
lemma jacobianDetAt_def (f : ℝ³ → ℝ³) (p : ℝ³) :
    jacobianDetAt f p = ContinuousLinearMap.det (fderiv ℝ f p) := by
  rfl

/-- `fluxTiltedMap X1 X2` represents $\tilde{X}(\rho, \vartheta, \zeta) =
(X^1(\rho, \vartheta, \zeta), X^2(\rho, \vartheta, \zeta), \zeta)$ mapping flux coordinates
to cross-section coordinates. -/
noncomputable def fluxTiltedMap (X1 X2 : ℝ³ → ℝ) (p : ℝ³) : ℝ³ :=
  toLp 2 ![X1 p, X2 p, p.ofLp 2]

/-- Definitional unfolding of `fluxTiltedMap`. -/
lemma fluxTiltedMap_def (X1 X2 : ℝ³ → ℝ) (p : ℝ³) :
    fluxTiltedMap X1 X2 p = toLp 2 ![X1 p, X2 p, p.ofLp 2] := by
  rfl

/-- Componentwise evaluation of `fluxTiltedMap`. -/
@[simp]
lemma fluxTiltedMap_apply_zero (X1 X2 : ℝ³ → ℝ) (p : ℝ³) :
    (fluxTiltedMap X1 X2 p).ofLp 0 = X1 p := by
  rfl

/-- Componentwise evaluation of `fluxTiltedMap`. -/
@[simp]
lemma fluxTiltedMap_apply_one (X1 X2 : ℝ³ → ℝ) (p : ℝ³) :
    (fluxTiltedMap X1 X2 p).ofLp 1 = X2 p := by
  rfl

/-- Componentwise evaluation of `fluxTiltedMap`. -/
@[simp]
lemma fluxTiltedMap_apply_two (X1 X2 : ℝ³ → ℝ) (p : ℝ³) :
    (fluxTiltedMap X1 X2 p).ofLp 2 = p.ofLp 2 := by
  rfl

/-- The periodic cylinder map $(q^1, q^2, \zeta) \mapsto (q^1, q^2, \zeta)$. -/
def periodicCylinderMap (q : ℝ³) : ℝ³ := q

/-- Definitional unfolding of `periodicCylinderMap`. -/
lemma periodicCylinderMap_def (q : ℝ³) : periodicCylinderMap q = q := by
  rfl

/-- Simplification of `periodicCylinderMap`. -/
@[simp]
lemma periodicCylinderMap_apply (q : ℝ³) : periodicCylinderMap q = q := by
  rfl

/-- The conventional cylindrical ($RZ$) coordinate map
$(q^1, q^2, \zeta) \mapsto (q^1 \cos \zeta, q^1 \sin \zeta, q^2)$. -/
noncomputable def cylindricalMap (q : ℝ³) : ℝ³ :=
  toLp 2 ![q.ofLp 0 * Real.cos (q.ofLp 2), q.ofLp 0 * Real.sin (q.ofLp 2), q.ofLp 1]

/-- Definitional unfolding of `cylindricalMap`. -/
lemma cylindricalMap_def (q : ℝ³) :
    cylindricalMap q =
      toLp 2 ![q.ofLp 0 * Real.cos (q.ofLp 2), q.ofLp 0 * Real.sin (q.ofLp 2), q.ofLp 1] := by
  rfl

/-- First Cartesian component of `cylindricalMap`. -/
@[simp]
lemma cylindricalMap_apply_zero (q : ℝ³) :
    (cylindricalMap q).ofLp 0 = q.ofLp 0 * Real.cos (q.ofLp 2) := by
  rfl

/-- Second Cartesian component of `cylindricalMap`. -/
@[simp]
lemma cylindricalMap_apply_one (q : ℝ³) :
    (cylindricalMap q).ofLp 1 = q.ofLp 0 * Real.sin (q.ofLp 2) := by
  rfl

/-- Third Cartesian component of `cylindricalMap`. -/
@[simp]
lemma cylindricalMap_apply_two (q : ℝ³) :
    (cylindricalMap q).ofLp 2 = q.ofLp 1 := by
  rfl

end CoordinateCalculus

section GFrameDefs

/-- A general coordinate frame ($G$-frame) along a differentiable guiding curve
$X_0 : \mathbb{R} \to \mathbb{R}^3$ equipped with differentiable basis vectors
$N, B : \mathbb{R} \to \mathbb{R}^3$ forming a right-handed system
$X_0'(\zeta) \cdot (N(\zeta) \times B(\zeta)) > 0$ (not necessarily orthogonal). -/
@[ext]
structure GFrame where
  /-- Guiding curve $X_0 : \mathbb{R} \to \mathbb{R}^3$. -/
  axis : ℝ → ℝ³
  /-- First cross-section basis vector field $N : \mathbb{R} \to \mathbb{R}^3$. -/
  normal : ℝ → ℝ³
  /-- Second cross-section basis vector field $B : \mathbb{R} \to \mathbb{R}^3$. -/
  binormal : ℝ → ℝ³
  /-- Differentiability of the guiding curve $X_0$. -/
  differentiable_axis : Differentiable ℝ axis
  /-- Differentiability of $N$. -/
  differentiable_normal : Differentiable ℝ normal
  /-- Differentiability of $B$. -/
  differentiable_binormal : Differentiable ℝ binormal
  /-- Right-handed non-degeneracy: $X_0'(\zeta) \cdot (N(\zeta) \times B(\zeta)) > 0$. -/
  rightHanded :
    ∀ ζ : ℝ, 0 < tripleProduct3 (deriv axis ζ) (normal ζ) (binormal ζ)

/-- Predicate stating that a $G$-frame is $2\pi$-periodic (closed). -/
def IsClosedGFrame (F : GFrame) : Prop :=
  Function.Periodic F.axis (2 * Real.pi) ∧
    Function.Periodic F.normal (2 * Real.pi) ∧
    Function.Periodic F.binormal (2 * Real.pi)

/-- Definitional unfolding of `IsClosedGFrame`. -/
lemma isClosedGFrame_def (F : GFrame) :
    IsClosedGFrame F ↔
      Function.Periodic F.axis (2 * Real.pi) ∧
        Function.Periodic F.normal (2 * Real.pi) ∧
        Function.Periodic F.binormal (2 * Real.pi) := by
  rfl

/-- Characterization of `IsClosedGFrame`. -/
@[simp]
lemma isClosedGFrame_iff (F : GFrame) :
    IsClosedGFrame F ↔
      Function.Periodic F.axis (2 * Real.pi) ∧
        Function.Periodic F.normal (2 * Real.pi) ∧
        Function.Periodic F.binormal (2 * Real.pi) := by
  rfl

/-- Every `GFrame` has nonvanishing guiding-curve tangent $X_0'(\zeta) \neq 0$. -/
theorem GFrame.deriv_axis_ne_zero (F : GFrame) (ζ : ℝ) : deriv F.axis ζ ≠ 0 := by
  intro h0
  have hpos := F.rightHanded ζ
  rw [h0, tripleProduct3_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Every `GFrame` has nonvanishing first transverse vector $N(\zeta) \neq 0$. -/
theorem GFrame.normal_ne_zero (F : GFrame) (ζ : ℝ) : F.normal ζ ≠ 0 := by
  intro h0
  have hpos := F.rightHanded ζ
  rw [h0, tripleProduct3_zero_mid] at hpos
  exact lt_irrefl 0 hpos

/-- Every `GFrame` has nonvanishing second transverse vector $B(\zeta) \neq 0$. -/
theorem GFrame.binormal_ne_zero (F : GFrame) (ζ : ℝ) : F.binormal ζ ≠ 0 := by
  intro h0
  have hpos := F.rightHanded ζ
  rw [h0, tripleProduct3_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- The $G$-frame coordinate mapping
$h(q^1, q^2, \zeta) = X_0(\zeta) + q^1 N(\zeta) + q^2 B(\zeta)$. -/
noncomputable def gFrameMap (F : GFrame) (q : ℝ³) : ℝ³ :=
  F.axis (q.ofLp 2) + q.ofLp 0 • F.normal (q.ofLp 2) + q.ofLp 1 • F.binormal (q.ofLp 2)

/-- Definitional unfolding of `gFrameMap`. -/
lemma gFrameMap_def (F : GFrame) (q : ℝ³) :
    gFrameMap F q =
      F.axis (q.ofLp 2) + q.ofLp 0 • F.normal (q.ofLp 2) +
        q.ofLp 1 • F.binormal (q.ofLp 2) := by
  rfl

/-- Evaluation of `gFrameMap` on the guiding curve $(0, 0, \zeta)$ recovers $X_0(\zeta)$. -/
@[simp]
lemma gFrameMap_zero_zero (F : GFrame) (ζ : ℝ) :
    gFrameMap F (toLp 2 ![0, 0, ζ]) = F.axis ζ := by
  simp [gFrameMap_def]

/-- The $\zeta$-derivative vector $\tilde{T}_q = X_0'(\zeta) + q^1 N'(\zeta) + q^2 B'(\zeta)$
of the $G$-frame map $h$. -/
noncomputable def gFrameTangentialVec (F : GFrame) (q : ℝ³) : ℝ³ :=
  deriv F.axis (q.ofLp 2) + q.ofLp 0 • deriv F.normal (q.ofLp 2) +
    q.ofLp 1 • deriv F.binormal (q.ofLp 2)

/-- Definitional unfolding of `gFrameTangentialVec`. -/
lemma gFrameTangentialVec_def (F : GFrame) (q : ℝ³) :
    gFrameTangentialVec F q =
      deriv F.axis (q.ofLp 2) + q.ofLp 0 • deriv F.normal (q.ofLp 2) +
        q.ofLp 1 • deriv F.binormal (q.ofLp 2) := by
  rfl

/-- Evaluation of `gFrameTangentialVec` at $(0, 0, \zeta)$ yields $X_0'(\zeta)$. -/
@[simp]
lemma gFrameTangentialVec_zero_zero (F : GFrame) (ζ : ℝ) :
    gFrameTangentialVec F (toLp 2 ![0, 0, ζ]) = deriv F.axis ζ := by
  simp [gFrameTangentialVec_def]

/-- The explicit $G$-frame Jacobian determinant
$\mathcal{J}_h(q^1, q^2, \zeta) = \tilde{T}_q \cdot (N \times B)$. -/
noncomputable def gFrameJacobian (F : GFrame) (q : ℝ³) : ℝ :=
  tripleProduct3 (gFrameTangentialVec F q) (F.normal (q.ofLp 2)) (F.binormal (q.ofLp 2))

/-- Definitional unfolding of `gFrameJacobian`. -/
lemma gFrameJacobian_def (F : GFrame) (q : ℝ³) :
    gFrameJacobian F q =
      tripleProduct3 (gFrameTangentialVec F q) (F.normal (q.ofLp 2)) (F.binormal (q.ofLp 2)) := by
  rfl

/-- On the guiding curve $(0, 0, \zeta)$, `gFrameJacobian` is strictly positive. -/
theorem gFrameJacobian_pos_on_axis (F : GFrame) (ζ : ℝ) :
    0 < gFrameJacobian F (toLp 2 ![0, 0, ζ]) := by
  rw [gFrameJacobian_def, gFrameTangentialVec_zero_zero]
  exact F.rightHanded ζ

/-- The explicit symmetric $3 \times 3$ metric tensor $G$ of a $G$-frame coordinate map $h$. -/
noncomputable def gFrameMetric (F : GFrame) (q : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  let basisVecs : Fin 3 → ℝ³ :=
    ![F.normal (q.ofLp 2), F.binormal (q.ofLp 2), gFrameTangentialVec F q]
  Matrix.of fun i j ↦ ⟪basisVecs i, basisVecs j⟫

/-- Definitional unfolding of `gFrameMetric`. -/
lemma gFrameMetric_def (F : GFrame) (q : ℝ³) :
    gFrameMetric F q =
      let basisVecs : Fin 3 → ℝ³ :=
        ![F.normal (q.ofLp 2), F.binormal (q.ofLp 2), gFrameTangentialVec F q]
      Matrix.of fun i j ↦ ⟪basisVecs i, basisVecs j⟫ := by
  rfl

/-- Entrywise evaluation of `gFrameMetric`. -/
@[simp]
lemma gFrameMetric_apply (F : GFrame) (q : ℝ³) (i j : Fin 3) :
    gFrameMetric F q i j =
      ⟪![F.normal (q.ofLp 2), F.binormal (q.ofLp 2), gFrameTangentialVec F q] i,
        ![F.normal (q.ofLp 2), F.binormal (q.ofLp 2), gFrameTangentialVec F q] j⟫ := by
  rfl

/-- The explicit $G$-frame metric matrix is symmetric. -/
theorem gFrameMetric_isSymm (F : GFrame) (q : ℝ³) : (gFrameMetric F q).IsSymm := by
  ext i j
  simp [real_inner_comm]

end GFrameDefs

section Witnesses

private lemma inner_eq_dot_local (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private noncomputable def torusAxis (R₀ ζ : ℝ) : ℝ³ :=
  toLp 2 ![R₀ * Real.cos ζ, R₀ * Real.sin ζ, 0]

private noncomputable def torusNormal (ζ : ℝ) : ℝ³ :=
  toLp 2 ![-Real.cos ζ, -Real.sin ζ, 0]

private noncomputable def torusBinormal (_ζ : ℝ) : ℝ³ :=
  toLp 2 ![0, 0, 1]

private lemma differentiable_torusAxis (R₀ : ℝ) : Differentiable ℝ (torusAxis R₀) := by
  rw [differentiable_euclidean]
  intro i
  fin_cases i
  · exact (differentiable_const R₀).mul Real.differentiable_cos
  · exact (differentiable_const R₀).mul Real.differentiable_sin
  · exact differentiable_const 0

private lemma differentiable_torusNormal : Differentiable ℝ torusNormal := by
  rw [differentiable_euclidean]
  intro i
  fin_cases i
  · exact Real.differentiable_cos.neg
  · exact Real.differentiable_sin.neg
  · exact differentiable_const 0

private lemma hasDerivAt_torusAxis (R₀ ζ : ℝ) :
    HasDerivAt (torusAxis R₀) (toLp 2 ![-R₀ * Real.sin ζ, R₀ * Real.cos ζ, 0]) ζ := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have h0 : HasDerivAt (fun t ↦ (torusAxis R₀ t).ofLp i)
      ((toLp 2 ![-R₀ * Real.sin ζ, R₀ * Real.cos ζ, 0] : ℝ³).ofLp i) ζ := by
    fin_cases i
    · simpa [torusAxis, neg_mul] using ((Real.hasDerivAt_cos ζ).const_mul R₀)
    · simpa [torusAxis] using ((Real.hasDerivAt_sin ζ).const_mul R₀)
    · simpa [torusAxis] using hasDerivAt_const ζ (0 : ℝ)
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ
        (toLp 2 ![-R₀ * Real.sin ζ, R₀ * Real.cos ζ, 0] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ
        ((toLp 2 ![-R₀ * Real.sin ζ, R₀ * Real.cos ζ, 0] : ℝ³).ofLp i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  exact h0

/-- A concrete closed circular-torus $G$-frame of major radius $R_0 > 0$:
$X_0(\zeta) = (R_0 \cos \zeta, R_0 \sin \zeta, 0)$,
$N(\zeta) = (-\cos \zeta, -\sin \zeta, 0)$, $B(\zeta) = (0, 0, 1)$. -/
noncomputable def torusGFrame (R₀ : ℝ) (hR₀ : 0 < R₀) : GFrame where
  axis := torusAxis R₀
  normal := torusNormal
  binormal := torusBinormal
  differentiable_axis := differentiable_torusAxis R₀
  differentiable_normal := differentiable_torusNormal
  differentiable_binormal := differentiable_const _
  rightHanded ζ := by
    rw [(hasDerivAt_torusAxis R₀ ζ).deriv, tripleProduct3_def, inner_eq_dot_local, ofLp_cross3]
    simp only [torusNormal, torusBinormal, ofLp_toLp, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have htrig :
        (-R₀ * Real.sin ζ) * (-Real.sin ζ * 1 - 0 * 0) +
            (R₀ * Real.cos ζ) * (0 * 0 - -Real.cos ζ * 1) +
            0 * (-Real.cos ζ * 0 - -Real.sin ζ * 0) = R₀ := by
      calc
        _ = R₀ * (Real.sin ζ ^ 2 + Real.cos ζ ^ 2) := by ring
        _ = R₀ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [htrig]
    exact hR₀

/-- `torusGFrame` is a closed $2\pi$-periodic $G$-frame. -/
theorem torusGFrame_closed (R₀ : ℝ) (hR₀ : 0 < R₀) : IsClosedGFrame (torusGFrame R₀ hR₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ζ
    ext i
    fin_cases i <;> simp [torusGFrame, torusAxis, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro ζ
    ext i
    fin_cases i <;> simp [torusGFrame, torusNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro ζ
    rfl

/-- Non-vacuity witness: there exists a closed `GFrame` with nonvanishing curvature. -/
theorem exists_closedGFrame : ∃ F : GFrame, IsClosedGFrame F :=
  ⟨torusGFrame 2 (by norm_num), torusGFrame_closed 2 (by norm_num)⟩

/-- Negative witness: collinear vectors violate the `GFrame` right-handedness condition. -/
theorem not_rightHanded_degenerate :
    ¬ ∀ ζ : ℝ, 0 < tripleProduct3 (deriv (fun _ : ℝ ↦ (0 : ℝ³)) ζ)
      (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 1, 0]) := by
  intro h
  have h0 := h 0
  simp [tripleProduct3_zero_left] at h0

end Witnesses

end Papers.arxiv_2410_17595
