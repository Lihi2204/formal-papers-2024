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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_17595.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Coordinate Mappings, Jacobian Identities, and Average Minor Radius

Formalization of Sections 2.1, 2.2, and 5 and Appendix A of Hindenlang, Plunk, and Maj
(`arXiv:2410.17595v1`), *Computing MHD equilibria of stellarators with a flexible coordinate
frame*, under standard Lean axioms.

## Source correspondence

- `\label{sec:equi}`: `coordJacobianMatrix_eq_toMatrix`, `jacobianDetAt_eq_tripleProduct3`,
  `metricTensorAt_eq_transpose_mul`, `det_metricTensorAt`, `hasFDerivAt_fluxTiltedMap`,
  `jacobianDetAt_fluxTiltedMap`, `coordJacobianMatrix_comp`, `jacobianDetAt_comp`,
  `isLocalDiffeomorphAt_comp_fluxTilted`, `metricTensorAt_comp`, `jacobianDetAt_comp_eq_sqrt_det`,
  `jacobianDetAt_periodicCylinderMap`, `jacobianDetAt_cylindricalMap`,
  `metricTensorAt_cylindricalMap`, `magContravariantTheta`, `magContravariantZeta`, `magFieldVec`,
  `div_magContravariant_eq_zero`, `norm_sq_magFieldVec_mul_jacobianDetAt`,
  `hasFDerivAt_gFrameMap`, `metricTensorAt_gFrameMap`, `jacobianDetAt_gFrameMap`,
  `det_gFrameMetric`, `gFrameMap_isLocalDiffeomorphAt`
- `\label{app:jacobian}`: `gFrameJ0`–`gFrameJ2`, `gFrameQMin1`, `gFrameQMin2`, `gFrameDMin`,
  `gFrameJacobian_eq_affine`, `hasDerivAt_gFrameJacobian_q0`/`q1`, `gFrameJacobian_qMin_eq_zero`,
  `norm_qMin_eq_dMin`, `gFrameJacobian_line_eq_zero`, `gFrameJacobian_eq_zero_iff_line`,
  `sq_norm_line_ge_sq_dMin`, `gFrameJacobian_pos_halfPlane`, `gFrameJacobian_pos_of_norm_lt_dMin`
- `\label{sec:results}`: `gFrameArcLength`, `avgMinorRadiusSq`, `avgMinorRadiusSq_circle`

## Formalization Notes

None in this module (the energy integrand identity proves the full symmetric quadratic form
$b^\alpha g_{\alpha\beta} b^\beta$ rather than the single off-diagonal term printed in passing).
-/

public section

open Function InnerProductGeometry Matrix MeasureTheory WithLp
open scoped EuclideanSpace Manifold Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_17595

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section PrivateHelpers

private lemma inner_eq_dot_local (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma hasFDerivAt_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ³} {f' : E →L[ℝ] ℝ³} {x : E} :
    HasFDerivAt f f' x ↔
      ∀ i : Fin 3, HasFDerivAt (fun y ↦ (f y).ofLp i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i ∘L f') x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]; simp_rw [hasFDerivWithinAt_univ]

private lemma injective_of_det_ne_zero (L : ℝ³ →L[ℝ] ℝ³)
    (hdet : ContinuousLinearMap.det L ≠ 0) : Function.Injective L := by
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (L : ℝ³ →ₗ[ℝ] ℝ³)
  have hMdet : M.det ≠ 0 := by rwa [LinearMap.det_toMatrix]
  have hinjM := Matrix.mulVec_injective_of_det_ne_zero hMdet
  have hmul : ∀ w : ℝ³, M *ᵥ ofLp w = ofLp (L w) := by
    intro w; ext i
    have hw : w = ∑ j : Fin 3, w.ofLp j • b j := by simpa [b] using (b.sum_equivFun w).symm
    conv_rhs => rw [hw, map_sum]
    simp [M, b, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, map_smul,
      PiLp.basisFun_repr, mul_comm]
  intro u v huv; ext i
  exact congrFun (hinjM (by rw [hmul u, hmul v, huv])) i

private lemma isLocalDiffeomorphAt_of_jacobianDetAt_ne_zero {f : ℝ³ → ℝ³} {p : ℝ³}
    (hf : ContDiffAt ℝ 1 f p) (hdet : jacobianDetAt f p ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) 1 f p := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu with ⟨s, hsu, hs_open, hps⟩
  have hinj_f := injective_of_det_ne_zero (fderiv ℝ f p) (by simpa [jacobianDetAt_def] using hdet)
  have hinj_mf : Function.Injective (mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) f p) := by
    rw [mfderiv_eq_fderiv]; intro x y hxy
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective <|
      hinj_f ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)).symm.injective hxy)
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiffOn_iff_contDiffOn.mpr (hcu.mono hsu)) hs_open hps
    BoundarylessManifold.isInteriorPoint le_rfl hinj_mf rfl

end PrivateHelpers

section CoordinateJacobiansAndPullback

/-- `coordJacobianMatrix f p` equals the matrix of `fderiv ℝ f p` in the standard basis. -/
theorem coordJacobianMatrix_eq_toMatrix (f : ℝ³ → ℝ³) (p : ℝ³) :
    coordJacobianMatrix f p =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ f p : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [EuclideanSpace.basisFun_toBasis]; ext i j
  rw [coordJacobianMatrix_apply, coordPartDeriv_def, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, PiLp.basisFun_repr, PiLp.basisFun_apply]

/-- `jacobianDetAt f p` equals `(coordJacobianMatrix f p).det`. -/
theorem jacobianDetAt_eq_det_coordJacobianMatrix (f : ℝ³ → ℝ³) (p : ℝ³) :
    jacobianDetAt f p = (coordJacobianMatrix f p).det := by
  rw [jacobianDetAt_def, coordJacobianMatrix_eq_toMatrix, LinearMap.det_toMatrix]

/-- Triple-product formula: $\det(Df(p)) = [\partial_0 f(p), \partial_1 f(p), \partial_2 f(p)]$. -/
theorem jacobianDetAt_eq_tripleProduct3 (f : ℝ³ → ℝ³) (p : ℝ³) :
    jacobianDetAt f p =
      tripleProduct3 (coordPartDeriv f p 0) (coordPartDeriv f p 1) (coordPartDeriv f p 2) := by
  rw [jacobianDetAt_eq_det_coordJacobianMatrix, Matrix.det_fin_three, tripleProduct3_def,
    inner_eq_dot_local, ofLp_cross3]
  simp only [coordJacobianMatrix_apply, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Induced metric tensor pullback identity: $G = (Df)^\top (Df)$. -/
theorem metricTensorAt_eq_transpose_mul (f : ℝ³ → ℝ³) (p : ℝ³) :
    metricTensorAt f p = (coordJacobianMatrix f p)ᵀ * coordJacobianMatrix f p := by
  ext i j; rw [metricTensorAt_apply, inner_eq_dot_local, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, coordJacobianMatrix_apply, dotProduct, Fin.sum_univ_three]

/-- Determinant of the induced metric tensor: $\det G = (\det Df)^2$. -/
theorem det_metricTensorAt (f : ℝ³ → ℝ³) (p : ℝ³) :
    (metricTensorAt f p).det = jacobianDetAt f p ^ 2 := by
  rw [metricTensorAt_eq_transpose_mul, Matrix.det_mul, Matrix.det_transpose,
    jacobianDetAt_eq_det_coordJacobianMatrix, sq]

/-- Fréchet derivative of the flux-tilted cross-section map `fluxTiltedMap X1 X2`. -/
theorem hasFDerivAt_fluxTiltedMap {X1 X2 : ℝ³ → ℝ} {d1 d2 : ℝ³ →L[ℝ] ℝ} {p : ℝ³}
    (h1 : HasFDerivAt X1 d1 p) (h2 : HasFDerivAt X2 d2 p) :
    HasFDerivAt (fluxTiltedMap X1 X2)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi ![d1, d2, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2]) p := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![d1, d2, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2]
  have h0 : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 ∘L L = d1 := by ext v; simp [L]
  have h1' : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 ∘L L = d2 := by ext v; simp [L]
  have h2' : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 ∘L L =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 := by ext v; simp [L]
  rw [hasFDerivAt_euclidean_iff]; intro i; fin_cases i <;> dsimp
  · rw [h0]; exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fluxTiltedMap_apply_zero X1 X2))
  · rw [h1']; exact h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fluxTiltedMap_apply_one X1 X2))
  · rw [h2']; exact (PiLp.hasFDerivAt_apply 2 p 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fluxTiltedMap_apply_two X1 X2))

private lemma contDiffAt_fluxTiltedMap {X1 X2 : ℝ³ → ℝ} {p : ℝ³}
    (h1 : ContDiffAt ℝ 1 X1 p) (h2 : ContDiffAt ℝ 1 X2 p) :
    ContDiffAt ℝ 1 (fluxTiltedMap X1 X2) p := by
  rw [contDiffAt_euclidean]; intro i; fin_cases i <;> dsimp
  · exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fluxTiltedMap_apply_zero X1 X2))
  · exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fluxTiltedMap_apply_one X1 X2))
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fluxTiltedMap_apply_two X1 X2))

/-- Jacobian determinant of `fluxTiltedMap X1 X2`:
$\det D\tilde{X} = \partial_\rho X^1 \partial_\vartheta X^2 -
\partial_\vartheta X^1 \partial_\rho X^2$. -/
theorem jacobianDetAt_fluxTiltedMap {X1 X2 : ℝ³ → ℝ} {p : ℝ³}
    (h1 : DifferentiableAt ℝ X1 p) (h2 : DifferentiableAt ℝ X2 p) :
    jacobianDetAt (fluxTiltedMap X1 X2) p =
      fderiv ℝ X1 p (EuclideanSpace.single 0 1) * fderiv ℝ X2 p (EuclideanSpace.single 1 1) -
        fderiv ℝ X1 p (EuclideanSpace.single 1 1) * fderiv ℝ X2 p (EuclideanSpace.single 0 1) := by
  have hfd := (hasFDerivAt_fluxTiltedMap h1.hasFDerivAt h2.hasFDerivAt).fderiv
  rw [jacobianDetAt_eq_det_coordJacobianMatrix, Matrix.det_fin_three]
  simp [coordJacobianMatrix_apply, coordPartDeriv_def, hfd]

/-- Chain rule for coordinate Jacobian matrices: $D(h \circ g)(p) = Dh(g(p)) \, Dg(p)$. -/
theorem coordJacobianMatrix_comp {h g : ℝ³ → ℝ³} {p : ℝ³}
    (hh : DifferentiableAt ℝ h (g p)) (hg : DifferentiableAt ℝ g p) :
    coordJacobianMatrix (h ∘ g) p = coordJacobianMatrix h (g p) * coordJacobianMatrix g p := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [coordJacobianMatrix_eq_toMatrix, coordJacobianMatrix_eq_toMatrix,
    coordJacobianMatrix_eq_toMatrix, fderiv_comp p hh hg, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp b b b]

/-- Chain rule for Jacobian determinants:
$\det D(h \circ g)(p) = \det Dh(g(p)) \cdot \det Dg(p)$. -/
theorem jacobianDetAt_comp {h g : ℝ³ → ℝ³} {p : ℝ³}
    (hh : DifferentiableAt ℝ h (g p)) (hg : DifferentiableAt ℝ g p) :
    jacobianDetAt (h ∘ g) p = jacobianDetAt h (g p) * jacobianDetAt g p := by
  rw [jacobianDetAt_eq_det_coordJacobianMatrix, coordJacobianMatrix_comp hh hg, Matrix.det_mul,
    ← jacobianDetAt_eq_det_coordJacobianMatrix, ← jacobianDetAt_eq_det_coordJacobianMatrix]

/-- Composition of orientation-preserving maps is orientation-preserving. -/
theorem jacobianDetAt_comp_pos {h g : ℝ³ → ℝ³} {p : ℝ³}
    (hh : DifferentiableAt ℝ h (g p)) (hg : DifferentiableAt ℝ g p)
    (hpos_h : 0 < jacobianDetAt h (g p)) (hpos_g : 0 < jacobianDetAt g p) :
    0 < jacobianDetAt (h ∘ g) p := by
  rw [jacobianDetAt_comp hh hg]; exact mul_pos hpos_h hpos_g

/-- A $C^1$ composite map $h \circ \tilde{X}$ with nonvanishing Jacobians of $h$ and $\tilde{X}$
is a $C^1$ local diffeomorphism. -/
theorem isLocalDiffeomorphAt_comp_fluxTilted {h : ℝ³ → ℝ³} {X1 X2 : ℝ³ → ℝ} {p : ℝ³}
    (hh : ContDiffAt ℝ 1 h (fluxTiltedMap X1 X2 p))
    (h1 : ContDiffAt ℝ 1 X1 p) (h2 : ContDiffAt ℝ 1 X2 p)
    (hj_h : jacobianDetAt h (fluxTiltedMap X1 X2 p) ≠ 0)
    (hj_X : jacobianDetAt (fluxTiltedMap X1 X2) p ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) 1 (h ∘ fluxTiltedMap X1 X2) p := by
  have hX := contDiffAt_fluxTiltedMap h1 h2
  have hdet : jacobianDetAt (h ∘ fluxTiltedMap X1 X2) p ≠ 0 := by
    rw [jacobianDetAt_comp (hh.differentiableAt one_ne_zero) (hX.differentiableAt one_ne_zero)]
    exact mul_ne_zero hj_h hj_X
  exact isLocalDiffeomorphAt_of_jacobianDetAt_ne_zero (hh.comp p hX) hdet

/-- Pullback of the induced metric tensor under composition:
$g(h \circ g)(p) = (Dg(p))^\top \, g(h)(g(p)) \, Dg(p)$. -/
theorem metricTensorAt_comp {h g : ℝ³ → ℝ³} {p : ℝ³}
    (hh : DifferentiableAt ℝ h (g p)) (hg : DifferentiableAt ℝ g p) :
    metricTensorAt (h ∘ g) p =
      (coordJacobianMatrix g p)ᵀ * metricTensorAt h (g p) * coordJacobianMatrix g p := by
  rw [metricTensorAt_eq_transpose_mul, coordJacobianMatrix_comp hh hg, Matrix.transpose_mul,
    metricTensorAt_eq_transpose_mul]; simp only [Matrix.mul_assoc]

/-- Composite Jacobian determinant of $h \circ \tilde{X}$ via $\sqrt{\det G_h}$ when
$\det Dh \ge 0$. -/
theorem jacobianDetAt_comp_eq_sqrt_det {h : ℝ³ → ℝ³} {X1 X2 : ℝ³ → ℝ} {p : ℝ³}
    (hh : DifferentiableAt ℝ h (fluxTiltedMap X1 X2 p))
    (h1 : DifferentiableAt ℝ X1 p) (h2 : DifferentiableAt ℝ X2 p)
    (hpos : 0 ≤ jacobianDetAt h (fluxTiltedMap X1 X2 p)) :
    jacobianDetAt (h ∘ fluxTiltedMap X1 X2) p =
      Real.sqrt (metricTensorAt h (fluxTiltedMap X1 X2 p)).det *
        (fderiv ℝ X1 p (EuclideanSpace.single 0 1) * fderiv ℝ X2 p (EuclideanSpace.single 1 1) -
          fderiv ℝ X1 p (EuclideanSpace.single 1 1) *
            fderiv ℝ X2 p (EuclideanSpace.single 0 1)) := by
  have hX := (hasFDerivAt_fluxTiltedMap h1.hasFDerivAt h2.hasFDerivAt).differentiableAt
  rw [jacobianDetAt_comp hh hX, jacobianDetAt_fluxTiltedMap h1 h2, det_metricTensorAt,
    Real.sqrt_sq hpos]

/-- The periodic cylinder reference map has unit Jacobian determinant. -/
theorem jacobianDetAt_periodicCylinderMap (q : ℝ³) :
    jacobianDetAt periodicCylinderMap q = 1 := by
  have hid : periodicCylinderMap = id := funext periodicCylinderMap_def
  rw [jacobianDetAt_def, hid, fderiv_id, ContinuousLinearMap.det]; exact LinearMap.det_id

/-- Fréchet derivative of the cylindrical ($RZ$) coordinate map `cylindricalMap`. -/
theorem hasFDerivAt_cylindricalMap (q : ℝ³) :
    HasFDerivAt cylindricalMap
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi
          ![Real.cos (q.ofLp 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 -
              (q.ofLp 0 * Real.sin (q.ofLp 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2,
            Real.sin (q.ofLp 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
              (q.ofLp 0 * Real.cos (q.ofLp 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2,
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1]) q := by
  set p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  set p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  set p2 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 1
  have hp2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 2
  have hcos := (Real.hasDerivAt_cos (q.ofLp 2)).comp_hasFDerivAt q hp2
  have hsin := (Real.hasDerivAt_sin (q.ofLp 2)).comp_hasFDerivAt q hp2
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi
      ![Real.cos (q.ofLp 2) • p0 - (q.ofLp 0 * Real.sin (q.ofLp 2)) • p2,
        Real.sin (q.ofLp 2) • p0 + (q.ofLp 0 * Real.cos (q.ofLp 2)) • p2, p1]
  rw [hasFDerivAt_euclidean_iff]; intro i; fin_cases i <;> dsimp
  · have h0 : HasFDerivAt (fun x : ℝ³ ↦ x.ofLp 0 * Real.cos (x.ofLp 2))
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 ∘L L) q := by
      refine (hp0.mul hcos).congr_fderiv ?_
      ext v; simp [L, p0, p2, sub_eq_add_neg]; ring
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall cylindricalMap_apply_zero)
  · have h1' : HasFDerivAt (fun x : ℝ³ ↦ x.ofLp 0 * Real.sin (x.ofLp 2))
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 ∘L L) q := by
      refine (hp0.mul hsin).congr_fderiv ?_
      ext v; simp [L, p0, p2]; ring
    exact h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall cylindricalMap_apply_one)
  · rw [show PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 ∘L L = p1 by ext v; simp [L]]
    exact hp1.congr_of_eventuallyEq (Filter.Eventually.of_forall cylindricalMap_apply_two)

/-- First coordinate partial derivative of `cylindricalMap`. -/
theorem coordPartDeriv_cylindricalMap_zero (q : ℝ³) :
    coordPartDeriv cylindricalMap q 0 = toLp 2 ![Real.cos (q.ofLp 2), Real.sin (q.ofLp 2), 0] := by
  ext i; rw [coordPartDeriv_def, (hasFDerivAt_cylindricalMap q).fderiv]; fin_cases i <;> simp

/-- Second coordinate partial derivative of `cylindricalMap`. -/
theorem coordPartDeriv_cylindricalMap_one (q : ℝ³) :
    coordPartDeriv cylindricalMap q 1 = toLp 2 ![0, 0, 1] := by
  ext i; rw [coordPartDeriv_def, (hasFDerivAt_cylindricalMap q).fderiv]; fin_cases i <;> simp

/-- Third coordinate partial derivative of `cylindricalMap`. -/
theorem coordPartDeriv_cylindricalMap_two (q : ℝ³) :
    coordPartDeriv cylindricalMap q 2 =
      toLp 2 ![-(q.ofLp 0 * Real.sin (q.ofLp 2)), q.ofLp 0 * Real.cos (q.ofLp 2), 0] := by
  ext i; rw [coordPartDeriv_def, (hasFDerivAt_cylindricalMap q).fderiv]; fin_cases i <;> simp

/-- The cylindrical $(R, Z, \zeta)$ coordinate map has Jacobian determinant $-q^1 = -R$. -/
theorem jacobianDetAt_cylindricalMap (q : ℝ³) :
    jacobianDetAt cylindricalMap q = -q.ofLp 0 := by
  rw [jacobianDetAt_eq_det_coordJacobianMatrix, Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, coordPartDeriv_cylindricalMap_zero,
    coordPartDeriv_cylindricalMap_one, coordPartDeriv_cylindricalMap_two, ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    _ = -q.ofLp 0 * (Real.cos (q.ofLp 2) ^ 2 + Real.sin (q.ofLp 2) ^ 2) := by ring
    _ = -q.ofLp 0 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The induced metric tensor of `cylindricalMap` is $\mathrm{diag}(1, 1, (q^1)^2)$. -/
theorem metricTensorAt_cylindricalMap (q : ℝ³) :
    metricTensorAt cylindricalMap q = Matrix.diagonal ![1, 1, q.ofLp 0 ^ 2] := by
  ext i j; rw [metricTensorAt_apply, inner_eq_dot_local]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [coordPartDeriv_cylindricalMap_zero, coordPartDeriv_cylindricalMap_one,
      coordPartDeriv_cylindricalMap_two, ofLp_toLp, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
    nlinarith [Real.sin_sq_add_cos_sq (q.ofLp 2)]

end CoordinateJacobiansAndPullback

section MagneticField

/-- Contravariant poloidal magnetic field component
$b^\vartheta = \chi'(\rho) - \Phi'(\rho)\,\partial_\zeta\lambda$. -/
noncomputable def magContravariantTheta (chi phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) : ℝ :=
  deriv chi (p.ofLp 0) - deriv phi (p.ofLp 0) * fderiv ℝ lam p (EuclideanSpace.single 2 1)

/-- Definitional unfolding of `magContravariantTheta`. -/
lemma magContravariantTheta_def (chi phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) :
    magContravariantTheta chi phi lam p = deriv chi (p.ofLp 0) -
      deriv phi (p.ofLp 0) * fderiv ℝ lam p (EuclideanSpace.single 2 1) := by rfl

/-- Contravariant toroidal magnetic field component
$b^\zeta = \Phi'(\rho)\,(1 + \partial_\vartheta\lambda)$. -/
noncomputable def magContravariantZeta (phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) : ℝ :=
  deriv phi (p.ofLp 0) * (1 + fderiv ℝ lam p (EuclideanSpace.single 1 1))

/-- Definitional unfolding of `magContravariantZeta`. -/
lemma magContravariantZeta_def (phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) :
    magContravariantZeta phi lam p =
      deriv phi (p.ofLp 0) * (1 + fderiv ℝ lam p (EuclideanSpace.single 1 1)) := by rfl

/-- Physical magnetic field vector
$\mathbf{B} = \frac{1}{\sqrt{g}}(b^\vartheta \mathbf{e}_\vartheta + b^\zeta \mathbf{e}_\zeta)$. -/
noncomputable def magFieldVec (f : ℝ³ → ℝ³) (chi phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) : ℝ³ :=
  (jacobianDetAt f p)⁻¹ • (magContravariantTheta chi phi lam p • coordPartDeriv f p 1 +
    magContravariantZeta phi lam p • coordPartDeriv f p 2)

/-- Definitional unfolding of `magFieldVec`. -/
lemma magFieldVec_def (f : ℝ³ → ℝ³) (chi phi : ℝ → ℝ) (lam : ℝ³ → ℝ) (p : ℝ³) :
    magFieldVec f chi phi lam p = (jacobianDetAt f p)⁻¹ •
      (magContravariantTheta chi phi lam p • coordPartDeriv f p 1 +
        magContravariantZeta phi lam p • coordPartDeriv f p 2) := by rfl

private lemma hasDerivAt_fderiv_apply_line {lam : ℝ³ → ℝ} {p v w : ℝ³}
    (hlam : ContDiffAt ℝ 2 lam p) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ lam (p + t • v) w) (fderiv ℝ (fderiv ℝ lam) p v w) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ lam) p :=
    (hlam.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hfd : HasFDerivAt (fderiv ℝ lam) (fderiv ℝ (fderiv ℝ lam) p) (p + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hfd.comp_hasDerivAt (0 : ℝ) hline)

private lemma fderiv_apply_eq_deriv_line {f : ℝ³ → ℝ} {p v : ℝ³} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p v = deriv (fun t : ℝ ↦ f (p + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hfd : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

/-- Directional divergence-free identity
$\partial_\vartheta b^\vartheta + \partial_\zeta b^\zeta = 0$ for $C^2$ $\lambda$. -/
theorem div_magContravariant_line_eq_zero (chi phi : ℝ → ℝ) {lam : ℝ³ → ℝ} {p : ℝ³}
    (hlam : ContDiffAt ℝ 2 lam p) :
    deriv (fun t : ℝ ↦ magContravariantTheta chi phi lam (p + t • EuclideanSpace.single 1 1)) 0 +
      deriv (fun t : ℝ ↦ magContravariantZeta phi lam (p + t • EuclideanSpace.single 2 1)) 0 =
      0 := by
  set e1 : ℝ³ := EuclideanSpace.single 1 1
  set e2 : ℝ³ := EuclideanSpace.single 2 1
  have hp10 : ∀ t : ℝ, (p + t • e1).ofLp 0 = p.ofLp 0 := fun t ↦ by simp [e1]
  have hp20 : ∀ t : ℝ, (p + t • e2).ofLp 0 = p.ofLp 0 := fun t ↦ by simp [e2]
  have hd_theta : HasDerivAt (fun t : ℝ ↦ magContravariantTheta chi phi lam (p + t • e1))
      (-(deriv phi (p.ofLp 0) * fderiv ℝ (fderiv ℝ lam) p e1 e2)) (0 : ℝ) := by
    rw [show (fun t : ℝ ↦ magContravariantTheta chi phi lam (p + t • e1)) = fun t : ℝ ↦
        deriv chi (p.ofLp 0) - deriv phi (p.ofLp 0) * fderiv ℝ lam (p + t • e1) e2 by
      ext t; simp [magContravariantTheta_def, hp10 t, e2]]
    exact ((hasDerivAt_fderiv_apply_line hlam (v := e1) (w := e2)).const_mul
      (deriv phi (p.ofLp 0))).const_sub (deriv chi (p.ofLp 0))
  have hd_zeta : HasDerivAt (fun t : ℝ ↦ magContravariantZeta phi lam (p + t • e2))
      (deriv phi (p.ofLp 0) * fderiv ℝ (fderiv ℝ lam) p e2 e1) (0 : ℝ) := by
    rw [show (fun t : ℝ ↦ magContravariantZeta phi lam (p + t • e2)) = fun t : ℝ ↦
        deriv phi (p.ofLp 0) * (1 + fderiv ℝ lam (p + t • e2) e1) by
      ext t; simp [magContravariantZeta_def, hp20 t, e1]]
    exact ((hasDerivAt_fderiv_apply_line hlam (v := e2) (w := e1)).const_add 1).const_mul
      (deriv phi (p.ofLp 0))
  rw [hd_theta.deriv, hd_zeta.deriv, (hlam.isSymmSndFDerivAt (by simp)).eq e1 e2]; ring

/-- Fréchet divergence-free identity $\partial_\vartheta b^\vartheta + \partial_\zeta b^\zeta = 0$
for $C^2$ $\lambda$ and differentiable $\chi', \Phi'$. -/
theorem div_magContravariant_eq_zero {chi phi : ℝ → ℝ} {lam : ℝ³ → ℝ} {p : ℝ³}
    (hlam : ContDiffAt ℝ 2 lam p) (hchi : DifferentiableAt ℝ (deriv chi) (p.ofLp 0))
    (hphi : DifferentiableAt ℝ (deriv phi) (p.ofLp 0)) :
    fderiv ℝ (magContravariantTheta chi phi lam) p (EuclideanSpace.single 1 1) +
      fderiv ℝ (magContravariantZeta phi lam) p (EuclideanSpace.single 2 1) = 0 := by
  set e1 : ℝ³ := EuclideanSpace.single 1 1
  set e2 : ℝ³ := EuclideanSpace.single 2 1
  have hp0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 0).differentiableAt
  have hd_lam : DifferentiableAt ℝ (fderiv ℝ lam) p :=
    (hlam.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_theta : DifferentiableAt ℝ (magContravariantTheta chi phi lam) p :=
    (DifferentiableAt.fun_comp' p hchi hp0).sub ((DifferentiableAt.fun_comp' p hphi hp0).mul
      ((ContinuousLinearMap.apply ℝ ℝ e2).differentiableAt.comp p hd_lam))
  have hd_zeta : DifferentiableAt ℝ (magContravariantZeta phi lam) p :=
    (DifferentiableAt.fun_comp' p hphi hp0).mul ((differentiableAt_const (1 : ℝ)).add
      ((ContinuousLinearMap.apply ℝ ℝ e1).differentiableAt.comp p hd_lam))
  rw [fderiv_apply_eq_deriv_line hd_theta, fderiv_apply_eq_deriv_line hd_zeta]
  exact div_magContravariant_line_eq_zero chi phi hlam

/-- Magnetic energy integrand identity:
$\|\mathbf{B}\|^2 \sqrt{g} = \big((b^\vartheta)^2 g_{\vartheta\vartheta} + 2 b^\vartheta b^\zeta
g_{\vartheta\zeta} + (b^\zeta)^2 g_{\zeta\zeta}\big) / \sqrt{g}$. -/
theorem norm_sq_magFieldVec_mul_jacobianDetAt (f : ℝ³ → ℝ³) (chi phi : ℝ → ℝ) (lam : ℝ³ → ℝ)
    (p : ℝ³) :
    ‖magFieldVec f chi phi lam p‖ ^ 2 * jacobianDetAt f p =
      (magContravariantTheta chi phi lam p ^ 2 * metricTensorAt f p 1 1 +
        2 * magContravariantTheta chi phi lam p * magContravariantZeta phi lam p *
          metricTensorAt f p 1 2 +
        magContravariantZeta phi lam p ^ 2 * metricTensorAt f p 2 2) / jacobianDetAt f p := by
  set J := jacobianDetAt f p
  set b1 := magContravariantTheta chi phi lam p
  set b2 := magContravariantZeta phi lam p
  have hnorm_v : ‖b1 • coordPartDeriv f p 1 + b2 • coordPartDeriv f p 2‖ ^ 2 =
      b1 ^ 2 * metricTensorAt f p 1 1 + 2 * b1 * b2 * metricTensorAt f p 1 2 +
        b2 ^ 2 * metricTensorAt f p 2 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [metricTensorAt_apply, real_inner_comm (coordPartDeriv f p 2)]; ring
  rw [magFieldVec_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change (J⁻¹) ^ 2 * ‖b1 • coordPartDeriv f p 1 + b2 • coordPartDeriv f p 2‖ ^ 2 * J = _
  rw [hnorm_v]; by_cases hJ : J = 0 <;> [simp [hJ]; field_simp [hJ]]

end MagneticField

section GFrameCalculusAndAppendixA

/-- Fréchet derivative of the $G$-frame coordinate mapping `gFrameMap F`. -/
theorem hasFDerivAt_gFrameMap (F : GFrame) (q : ℝ³) :
    HasFDerivAt (gFrameMap F)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).smulRight (F.normal (q.ofLp 2)) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).smulRight (F.binormal (q.ofLp 2)) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).smulRight
          (gFrameTangentialVec F q)) q := by
  set p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  set p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  set p2 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 1
  have hp2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 q 2
  rw [show gFrameMap F = (F.axis ∘ fun x : ℝ³ ↦ x.ofLp 2) +
      ((fun x : ℝ³ ↦ x.ofLp 0) • (F.normal ∘ fun x : ℝ³ ↦ x.ofLp 2)) +
      ((fun x : ℝ³ ↦ x.ofLp 1) • (F.binormal ∘ fun x : ℝ³ ↦ x.ofLp 2)) from
    funext (gFrameMap_def F)]
  refine ((((F.differentiable_axis (q.ofLp 2)).hasDerivAt.hasFDerivAt.comp q hp2).add
    (hp0.smul ((F.differentiable_normal (q.ofLp 2)).hasDerivAt.hasFDerivAt.comp q hp2))).add
    (hp1.smul
      ((F.differentiable_binormal (q.ofLp 2)).hasDerivAt.hasFDerivAt.comp q hp2))).congr_fderiv ?_
  ext v i
  simp only [gFrameTangentialVec_def, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, p0, p1, p2]
  ring

/-- Differentiability of `gFrameMap F` at every point $q \in \mathbb{R}^3$. -/
theorem differentiableAt_gFrameMap (F : GFrame) (q : ℝ³) : DifferentiableAt ℝ (gFrameMap F) q :=
  (hasFDerivAt_gFrameMap F q).differentiableAt

/-- First coordinate partial derivative of `gFrameMap F`: $\partial_{q^1} h = \mathbf{N}(\zeta)$. -/
theorem coordPartDeriv_gFrameMap_zero (F : GFrame) (q : ℝ³) :
    coordPartDeriv (gFrameMap F) q 0 = F.normal (q.ofLp 2) := by
  rw [coordPartDeriv_def, (hasFDerivAt_gFrameMap F q).fderiv]; simp

/-- Second coordinate partial derivative of `gFrameMap F`:
$\partial_{q^2} h = \mathbf{B}(\zeta)$. -/
theorem coordPartDeriv_gFrameMap_one (F : GFrame) (q : ℝ³) :
    coordPartDeriv (gFrameMap F) q 1 = F.binormal (q.ofLp 2) := by
  rw [coordPartDeriv_def, (hasFDerivAt_gFrameMap F q).fderiv]; simp

/-- Third coordinate partial derivative of `gFrameMap F`:
$\partial_{q^3} h = \tilde{\mathbf{T}}_q$. -/
theorem coordPartDeriv_gFrameMap_two (F : GFrame) (q : ℝ³) :
    coordPartDeriv (gFrameMap F) q 2 = gFrameTangentialVec F q := by
  rw [coordPartDeriv_def, (hasFDerivAt_gFrameMap F q).fderiv]; simp

/-- The induced metric tensor of `gFrameMap F` equals `gFrameMetric F q`. -/
theorem metricTensorAt_gFrameMap (F : GFrame) (q : ℝ³) :
    metricTensorAt (gFrameMap F) q = gFrameMetric F q := by
  ext i j; rw [metricTensorAt_apply, gFrameMetric_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coordPartDeriv_gFrameMap_zero, coordPartDeriv_gFrameMap_one,
      coordPartDeriv_gFrameMap_two]

/-- The Jacobian determinant of `gFrameMap F` equals `gFrameJacobian F q`. -/
theorem jacobianDetAt_gFrameMap (F : GFrame) (q : ℝ³) :
    jacobianDetAt (gFrameMap F) q = gFrameJacobian F q := by
  rw [jacobianDetAt_eq_tripleProduct3, coordPartDeriv_gFrameMap_zero,
    coordPartDeriv_gFrameMap_one, coordPartDeriv_gFrameMap_two, tripleProduct3_cyclic,
    tripleProduct3_cyclic, gFrameJacobian_def]

/-- The determinant of `gFrameMetric F q` equals `gFrameJacobian F q ^ 2`. -/
theorem det_gFrameMetric (F : GFrame) (q : ℝ³) :
    (gFrameMetric F q).det = gFrameJacobian F q ^ 2 := by
  rw [← metricTensorAt_gFrameMap, det_metricTensorAt, jacobianDetAt_gFrameMap]

/-- For a $C^1$ $G$-frame at $q^3 = \zeta$ with `gFrameJacobian F q ≠ 0`, `gFrameMap F` is a $C^1$
local diffeomorphism at `q`. -/
theorem gFrameMap_isLocalDiffeomorphAt (F : GFrame) (q : ℝ³)
    (hax : ContDiffAt ℝ 1 F.axis (q.ofLp 2)) (hn : ContDiffAt ℝ 1 F.normal (q.ofLp 2))
    (hb : ContDiffAt ℝ 1 F.binormal (q.ofLp 2)) (hjac : gFrameJacobian F q ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) 1 (gFrameMap F) q := by
  let p (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt
    (n := 1) (x := q)
  have hcf : ContDiffAt ℝ 1 (gFrameMap F) q := by
    rw [show gFrameMap F = fun x : ℝ³ ↦ F.axis (x.ofLp 2) + x.ofLp 0 • F.normal (x.ofLp 2) +
        x.ofLp 1 • F.binormal (x.ofLp 2) from funext (gFrameMap_def F)]
    exact ((hax.comp q (p 2)).add ((p 0).smul (hn.comp q (p 2)))).add
      ((p 1).smul (hb.comp q (p 2)))
  exact isLocalDiffeomorphAt_of_jacobianDetAt_ne_zero hcf (by rwa [jacobianDetAt_gFrameMap])

/-- Every $C^1$ $G$-frame coordinate map is a local diffeomorphism on the guiding curve
$(0, 0, \zeta)$. -/
theorem gFrameMap_isLocalDiffeomorphAt_on_axis (F : GFrame) (ζ : ℝ)
    (hax : ContDiffAt ℝ 1 F.axis ζ) (hn : ContDiffAt ℝ 1 F.normal ζ)
    (hb : ContDiffAt ℝ 1 F.binormal ζ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) 1 (gFrameMap F) (toLp 2 ![0, 0, ζ]) :=
  gFrameMap_isLocalDiffeomorphAt F _ hax hn hb (gFrameJacobian_pos_on_axis F ζ).ne'

/-- Constant Jacobian coefficient $\mathcal{J}_0 = \mathbf{X}_0' \cdot (\mathbf{N} \times
\mathbf{B})$. -/
noncomputable def gFrameJ0 (F : GFrame) (ζ : ℝ) : ℝ :=
  tripleProduct3 (deriv F.axis ζ) (F.normal ζ) (F.binormal ζ)

/-- Definitional unfolding of `gFrameJ0`. -/
lemma gFrameJ0_def (F : GFrame) (ζ : ℝ) :
    gFrameJ0 F ζ = tripleProduct3 (deriv F.axis ζ) (F.normal ζ) (F.binormal ζ) := by rfl

/-- `gFrameJ0 F ζ` is strictly positive everywhere. -/
theorem gFrameJ0_pos (F : GFrame) (ζ : ℝ) : 0 < gFrameJ0 F ζ := F.rightHanded ζ

/-- Linear $q^1$-coefficient $\mathcal{J}_1 = \mathbf{N}' \cdot (\mathbf{N} \times
\mathbf{B})$. -/
noncomputable def gFrameJ1 (F : GFrame) (ζ : ℝ) : ℝ :=
  tripleProduct3 (deriv F.normal ζ) (F.normal ζ) (F.binormal ζ)

/-- Definitional unfolding of `gFrameJ1`. -/
lemma gFrameJ1_def (F : GFrame) (ζ : ℝ) :
    gFrameJ1 F ζ = tripleProduct3 (deriv F.normal ζ) (F.normal ζ) (F.binormal ζ) := by rfl

/-- Linear $q^2$-coefficient $\mathcal{J}_2 = \mathbf{B}' \cdot (\mathbf{N} \times
\mathbf{B})$. -/
noncomputable def gFrameJ2 (F : GFrame) (ζ : ℝ) : ℝ :=
  tripleProduct3 (deriv F.binormal ζ) (F.normal ζ) (F.binormal ζ)

/-- Definitional unfolding of `gFrameJ2`. -/
lemma gFrameJ2_def (F : GFrame) (ζ : ℝ) :
    gFrameJ2 F ζ = tripleProduct3 (deriv F.binormal ζ) (F.normal ζ) (F.binormal ζ) := by rfl

/-- Minimum-distance singular coordinate $q^1_{\min} = -\mathcal{J}_0 \mathcal{J}_1 /
(\mathcal{J}_1^2 + \mathcal{J}_2^2)$. -/
noncomputable def gFrameQMin1 (F : GFrame) (ζ : ℝ) : ℝ :=
  -(gFrameJ0 F ζ * gFrameJ1 F ζ) / (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2)

/-- Definitional unfolding of `gFrameQMin1`. -/
lemma gFrameQMin1_def (F : GFrame) (ζ : ℝ) : gFrameQMin1 F ζ =
    -(gFrameJ0 F ζ * gFrameJ1 F ζ) / (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2) := by rfl

/-- Minimum-distance singular coordinate $q^2_{\min} = -\mathcal{J}_0 \mathcal{J}_2 /
(\mathcal{J}_1^2 + \mathcal{J}_2^2)$. -/
noncomputable def gFrameQMin2 (F : GFrame) (ζ : ℝ) : ℝ :=
  -(gFrameJ0 F ζ * gFrameJ2 F ζ) / (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2)

/-- Definitional unfolding of `gFrameQMin2`. -/
lemma gFrameQMin2_def (F : GFrame) (ζ : ℝ) : gFrameQMin2 F ζ =
    -(gFrameJ0 F ζ * gFrameJ2 F ζ) / (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2) := by rfl

/-- Minimum distance from the guiding curve to the singular zero-Jacobian line:
$d_{\min}(\zeta) = \mathcal{J}_0 / \sqrt{\mathcal{J}_1^2 + \mathcal{J}_2^2}$. -/
noncomputable def gFrameDMin (F : GFrame) (ζ : ℝ) : ℝ :=
  gFrameJ0 F ζ / Real.sqrt (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2)

/-- Definitional unfolding of `gFrameDMin`. -/
lemma gFrameDMin_def (F : GFrame) (ζ : ℝ) :
    gFrameDMin F ζ = gFrameJ0 F ζ / Real.sqrt (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2) := by rfl

/-- Affine expansion $\mathcal{J}_h(q^1, q^2, \zeta) = \mathcal{J}_0 + q^1 \mathcal{J}_1 +
q^2 \mathcal{J}_2$. -/
theorem gFrameJacobian_eq_affine (F : GFrame) (q : ℝ³) :
    gFrameJacobian F q = gFrameJ0 F (q.ofLp 2) + q.ofLp 0 * gFrameJ1 F (q.ofLp 2) +
      q.ofLp 1 * gFrameJ2 F (q.ofLp 2) := by
  rw [gFrameJacobian_def, gFrameTangentialVec_def, tripleProduct3_add_left,
    tripleProduct3_add_left, tripleProduct3_smul_left, tripleProduct3_smul_left, gFrameJ0_def,
    gFrameJ1_def, gFrameJ2_def]

/-- Partial derivative of `gFrameJacobian` with respect to $q^1$. -/
theorem hasDerivAt_gFrameJacobian_q0 (F : GFrame) (q0 q1 ζ : ℝ) :
    HasDerivAt (fun x ↦ gFrameJacobian F (toLp 2 ![x, q1, ζ])) (gFrameJ1 F ζ) q0 := by
  rw [show (fun x ↦ gFrameJacobian F (toLp 2 ![x, q1, ζ])) = fun x ↦
      gFrameJ0 F ζ + x * gFrameJ1 F ζ + q1 * gFrameJ2 F ζ by ext x; simp [gFrameJacobian_eq_affine]]
  simpa using (((hasDerivAt_id q0).mul_const (gFrameJ1 F ζ)).const_add (gFrameJ0 F ζ)).add_const
    (q1 * gFrameJ2 F ζ)

/-- Partial derivative of `gFrameJacobian` with respect to $q^2$. -/
theorem hasDerivAt_gFrameJacobian_q1 (F : GFrame) (q0 q1 ζ : ℝ) :
    HasDerivAt (fun y ↦ gFrameJacobian F (toLp 2 ![q0, y, ζ])) (gFrameJ2 F ζ) q1 := by
  rw [show (fun y ↦ gFrameJacobian F (toLp 2 ![q0, y, ζ])) = fun y ↦
      gFrameJ0 F ζ + q0 * gFrameJ1 F ζ + y * gFrameJ2 F ζ by ext y; simp [gFrameJacobian_eq_affine]]
  simpa using (((hasDerivAt_id q1).mul_const (gFrameJ2 F ζ)).const_add
    (gFrameJ0 F ζ + q0 * gFrameJ1 F ζ))

/-- `gFrameJacobian` vanishes at $(q^1_{\min}, q^2_{\min}, \zeta)$ when
$\mathcal{J}_1^2 + \mathcal{J}_2^2 \neq 0$. -/
theorem gFrameJacobian_qMin_eq_zero (F : GFrame) (ζ : ℝ)
    (hJ : gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2 ≠ 0) :
    gFrameJacobian F (toLp 2 ![gFrameQMin1 F ζ, gFrameQMin2 F ζ, ζ]) = 0 := by
  rw [gFrameJacobian_eq_affine]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    gFrameQMin1_def, gFrameQMin2_def]; field_simp [hJ]; ring

/-- The Euclidean norm of $(q^1_{\min}, q^2_{\min})$ equals $d_{\min}$. -/
theorem norm_qMin_eq_dMin (F : GFrame) (ζ : ℝ) :
    Real.sqrt (gFrameQMin1 F ζ ^ 2 + gFrameQMin2 F ζ ^ 2) = gFrameDMin F ζ := by
  rw [gFrameQMin1_def, gFrameQMin2_def, gFrameDMin_def]
  set S := gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2
  by_cases hS : S = 0
  · simp [hS]
  · have hS_pos : 0 < S := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hS)
    have hsq := Real.sq_sqrt hS_pos.le
    rw [show (-(gFrameJ0 F ζ * gFrameJ1 F ζ) / S) ^ 2 +
        (-(gFrameJ0 F ζ * gFrameJ2 F ζ) / S) ^ 2 = (gFrameJ0 F ζ / Real.sqrt S) ^ 2 by
        field_simp [hS, hsq]; rw [hsq]; ring,
      Real.sqrt_sq (div_nonneg (gFrameJ0_pos F ζ).le (Real.sqrt_nonneg S))]

/-- Every point $(q^1_{\min} - q^2_{\min} t, q^2_{\min} + q^1_{\min} t, \zeta)$ lies on the
zero-Jacobian locus when $\mathcal{J}_1^2 + \mathcal{J}_2^2 \neq 0$. -/
theorem gFrameJacobian_line_eq_zero (F : GFrame) (ζ : ℝ)
    (hJ : gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2 ≠ 0) (t : ℝ) :
    gFrameJacobian F (toLp 2 ![gFrameQMin1 F ζ - gFrameQMin2 F ζ * t,
      gFrameQMin2 F ζ + gFrameQMin1 F ζ * t, ζ]) = 0 := by
  rw [gFrameJacobian_eq_affine]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    gFrameQMin1_def, gFrameQMin2_def]; field_simp [hJ]; ring

/-- Characterization of the zero-Jacobian locus as the line
$(q^1_{\min} - q^2_{\min} t, q^2_{\min} + q^1_{\min} t)$ when
$\mathcal{J}_1^2 + \mathcal{J}_2^2 \neq 0$. -/
theorem gFrameJacobian_eq_zero_iff_line (F : GFrame) (q1 q2 ζ : ℝ)
    (hJ : gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2 ≠ 0) :
    gFrameJacobian F (toLp 2 ![q1, q2, ζ]) = 0 ↔
      ∃ t : ℝ, q1 = gFrameQMin1 F ζ - gFrameQMin2 F ζ * t ∧
        q2 = gFrameQMin2 F ζ + gFrameQMin1 F ζ * t := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rw [gFrameJacobian_eq_affine] at hzero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzero
    have h0 : gFrameJ0 F ζ ≠ 0 := (gFrameJ0_pos F ζ).ne'
    refine ⟨(gFrameJ2 F ζ * (q1 - gFrameQMin1 F ζ) -
      gFrameJ1 F ζ * (q2 - gFrameQMin2 F ζ)) / gFrameJ0 F ζ, ?_, ?_⟩
    · rw [gFrameQMin1_def, gFrameQMin2_def]; field_simp [hJ, h0]; apply sub_eq_zero.mp
      linear_combination (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2) * gFrameJ1 F ζ * hzero
    · rw [gFrameQMin1_def, gFrameQMin2_def]; field_simp [hJ, h0]; apply sub_eq_zero.mp
      linear_combination (gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2) * gFrameJ2 F ζ * hzero
  · rintro ⟨t, rfl, rfl⟩; exact gFrameJacobian_line_eq_zero F ζ hJ t

/-- Every point on the zero-Jacobian line has squared distance $\ge d_{\min}(\zeta)^2$
from the guiding curve. -/
theorem sq_norm_line_ge_sq_dMin (F : GFrame) (ζ t : ℝ) :
    gFrameDMin F ζ ^ 2 ≤ (gFrameQMin1 F ζ - gFrameQMin2 F ζ * t) ^ 2 +
      (gFrameQMin2 F ζ + gFrameQMin1 F ζ * t) ^ 2 := by
  rw [show (gFrameQMin1 F ζ - gFrameQMin2 F ζ * t) ^ 2 +
      (gFrameQMin2 F ζ + gFrameQMin1 F ζ * t) ^ 2 =
      (gFrameQMin1 F ζ ^ 2 + gFrameQMin2 F ζ ^ 2) * (1 + t ^ 2) by ring,
    ← norm_qMin_eq_dMin, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith [sq_nonneg (gFrameDMin F ζ), sq_nonneg t]

/-- Half-plane characterization of positive Jacobian:
$\mathcal{J}_h(q^1, q^2, \zeta) > 0 \iff q^1 q^1_{\min} + q^2 q^2_{\min} < d_{\min}^2$. -/
theorem gFrameJacobian_pos_halfPlane (F : GFrame) (q1 q2 ζ : ℝ)
    (hJ : gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2 ≠ 0) :
    0 < gFrameJacobian F (toLp 2 ![q1, q2, ζ]) ↔
      q1 * gFrameQMin1 F ζ + q2 * gFrameQMin2 F ζ < gFrameDMin F ζ ^ 2 := by
  set S := gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2
  have hS : 0 < S := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hJ)
  have h0 := gFrameJ0_pos F ζ
  rw [gFrameJacobian_eq_affine, gFrameDMin_def, div_pow, Real.sq_sqrt hS.le,
    show q1 * gFrameQMin1 F ζ + q2 * gFrameQMin2 F ζ =
      -(gFrameJ0 F ζ * (q1 * gFrameJ1 F ζ + q2 * gFrameJ2 F ζ)) / S by
      rw [gFrameQMin1_def, gFrameQMin2_def]; ring,
    div_lt_div_iff_of_pos_right hS]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> nlinarith

/-- Positive-Jacobian open disk: whenever $\sqrt{(q^1)^2 + (q^2)^2} < d_{\min}(\zeta)$,
$\mathcal{J}_h(q^1, q^2, \zeta) > 0$. -/
theorem gFrameJacobian_pos_of_norm_lt_dMin (F : GFrame) (q1 q2 ζ : ℝ)
    (hnorm : Real.sqrt (q1 ^ 2 + q2 ^ 2) < gFrameDMin F ζ) :
    0 < gFrameJacobian F (toLp 2 ![q1, q2, ζ]) := by
  set S := gFrameJ1 F ζ ^ 2 + gFrameJ2 F ζ ^ 2
  have hd_pos : 0 < gFrameDMin F ζ := lt_of_le_of_lt (Real.sqrt_nonneg _) hnorm
  have hS_pos : 0 < S := by
    by_contra hle
    have hS0 : S = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change 0 < gFrameJ0 F ζ / Real.sqrt S at hd_pos
    rw [hS0, Real.sqrt_zero, div_zero] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hsq : q1 ^ 2 + q2 ^ 2 < gFrameDMin F ζ ^ 2 := by
    have := sq_lt_sq' (lt_of_lt_of_le (neg_lt_zero.mpr hd_pos) (Real.sqrt_nonneg _)) hnorm
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at this
  have hcs : (q1 * gFrameJ1 F ζ + q2 * gFrameJ2 F ζ) ^ 2 ≤ (q1 ^ 2 + q2 ^ 2) * S := by
    nlinarith [sq_nonneg (q1 * gFrameJ2 F ζ - q2 * gFrameJ1 F ζ)]
  have hd2 : gFrameDMin F ζ ^ 2 * S = gFrameJ0 F ζ ^ 2 := by
    rw [gFrameDMin_def, div_pow, Real.sq_sqrt hS_pos.le, div_mul_cancel₀ _ hS_pos.ne']
  have hlin_sq := hcs.trans_lt ((mul_lt_mul_of_pos_right hsq hS_pos).trans_eq hd2)
  have hneg : -(gFrameJ0 F ζ) < q1 * gFrameJ1 F ζ + q2 * gFrameJ2 F ζ := by
    nlinarith [gFrameJ0_pos F ζ]
  rw [gFrameJacobian_eq_affine]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

end GFrameCalculusAndAppendixA

section AverageMinorRadius

/-- Arc-length parameter $\ell(\zeta) = \int_0^\zeta \|\mathbf{X}_0'(t)\|\, dt$. -/
noncomputable def gFrameArcLength (F : GFrame) (ζ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ζ, ‖deriv F.axis t‖

/-- Definitional unfolding of `gFrameArcLength`. -/
lemma gFrameArcLength_def (F : GFrame) (ζ : ℝ) :
    gFrameArcLength F ζ = ∫ t in (0 : ℝ)..ζ, ‖deriv F.axis t‖ := by rfl

/-- For a $C^1$ guiding curve, `gFrameArcLength F ζ` is strictly positive for $\zeta > 0$. -/
theorem gFrameArcLength_pos (F : GFrame) (haxis : Continuous (deriv F.axis))
    {ζ : ℝ} (hζ : 0 < ζ) : 0 < gFrameArcLength F ζ := by
  rw [gFrameArcLength_def]
  exact intervalIntegral.intervalIntegral_pos_of_pos (haxis.norm.intervalIntegrable 0 ζ)
    (fun t ↦ norm_pos_iff.mpr (F.deriv_axis_ne_zero t)) hζ

/-- Squared average minor radius $\bar{a}^2$ from cross-section area averaged over arc length. -/
noncomputable def avgMinorRadiusSq (F : GFrame) (Xb1 Xb2 : ℝ → ℝ → ℝ) : ℝ :=
  (∫ ζ in (0 : ℝ)..(2 * Real.pi),
    ‖cross3 (F.normal ζ) (F.binormal ζ)‖ *
      |(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (fun t ↦ Xb2 t ζ) θ * Xb1 θ ζ - deriv (fun t ↦ Xb1 t ζ) θ * Xb2 θ ζ)| *
      ‖deriv F.axis ζ‖) / (Real.pi * gFrameArcLength F (2 * Real.pi))

/-- Definitional unfolding of `avgMinorRadiusSq`. -/
lemma avgMinorRadiusSq_def (F : GFrame) (Xb1 Xb2 : ℝ → ℝ → ℝ) :
    avgMinorRadiusSq F Xb1 Xb2 = (∫ ζ in (0 : ℝ)..(2 * Real.pi),
      ‖cross3 (F.normal ζ) (F.binormal ζ)‖ *
        |(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun t ↦ Xb2 t ζ) θ * Xb1 θ ζ - deriv (fun t ↦ Xb1 t ζ) θ * Xb2 θ ζ)| *
        ‖deriv F.axis ζ‖) / (Real.pi * gFrameArcLength F (2 * Real.pi)) := by rfl

/-- For a circular cross-section $(r \cos\vartheta, r \sin\vartheta)$ with
$\|\mathbf{N}(\zeta) \times \mathbf{B}(\zeta)\| = 1$ and $C^1$ axis, `avgMinorRadiusSq = r ^ 2`. -/
theorem avgMinorRadiusSq_circle (F : GFrame) (haxis : Continuous (deriv F.axis))
    (hnb : ∀ ζ, ‖cross3 (F.normal ζ) (F.binormal ζ)‖ = 1) (r : ℝ) :
    avgMinorRadiusSq F (fun θ _ ↦ r * Real.cos θ) (fun θ _ ↦ r * Real.sin θ) = r ^ 2 := by
  have hinner : ∀ θ : ℝ, deriv (fun t ↦ r * Real.sin t) θ * (r * Real.cos θ) -
      deriv (fun t ↦ r * Real.cos t) θ * (r * Real.sin θ) = r ^ 2 := fun θ ↦ by
    rw [show deriv (fun t ↦ r * Real.sin t) θ = r * Real.cos θ by simp,
      show deriv (fun t ↦ r * Real.cos t) θ = -(r * Real.sin θ) by simp [mul_neg]]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have harea : |(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv (fun t ↦ r * Real.sin t) θ * (r * Real.cos θ) -
        deriv (fun t ↦ r * Real.cos t) θ * (r * Real.sin θ))| = Real.pi * r ^ 2 := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show (1 / 2 : ℝ) * (2 * Real.pi * r ^ 2) = Real.pi * r ^ 2 by ring,
      abs_of_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg r))]
  have houter : (∫ ζ in (0 : ℝ)..(2 * Real.pi), ‖cross3 (F.normal ζ) (F.binormal ζ)‖ *
      |(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (fun t ↦ r * Real.sin t) θ * (r * Real.cos θ) -
          deriv (fun t ↦ r * Real.cos t) θ * (r * Real.sin θ))| * ‖deriv F.axis ζ‖) =
      ∫ ζ in (0 : ℝ)..(2 * Real.pi), (Real.pi * r ^ 2) * ‖deriv F.axis ζ‖ :=
    intervalIntegral.integral_congr fun ζ _ ↦ by rw [hnb ζ, one_mul, harea]
  rw [avgMinorRadiusSq_def, houter, intervalIntegral.integral_const_mul, ← gFrameArcLength_def,
    show (Real.pi * r ^ 2) * gFrameArcLength F (2 * Real.pi) /
      (Real.pi * gFrameArcLength F (2 * Real.pi)) =
      r ^ 2 * (Real.pi * gFrameArcLength F (2 * Real.pi)) /
      (Real.pi * gFrameArcLength F (2 * Real.pi)) by ring]
  exact mul_div_cancel_right₀ _
    (mul_ne_zero Real.pi_pos.ne' (gFrameArcLength_pos F haxis Real.two_pi_pos).ne')

end AverageMinorRadius

end Papers.arxiv_2410_17595
