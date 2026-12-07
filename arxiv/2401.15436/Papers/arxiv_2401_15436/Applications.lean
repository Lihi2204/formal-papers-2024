/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2401_15436.CodifferentialAndLaplacian
public import Papers.arxiv_2401_15436.ContinuousFoundations
public import Papers.arxiv_2401_15436.ContractionAndLie
public import Papers.arxiv_2401_15436.HodgeInnerProduct

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Gradient

/-!
# Geometry Processing Applications: Mean Curvature Flow, Helmholtz--Hodge, and Lie Advection

Applications of polygonal discrete exterior calculus on general polygonal meshes inside
`namespace Papers.arxiv_2401_15436`.

## Main declarations

* `meanCurvatureStepOp`, `IsImplicitMeanCurvatureStep`, `IsImplicitMeanCurvatureStep3D`,
  `exists_pos_bijective_meanCurvatureStepOp`, `exists_pos_unique_implicitMeanCurvatureStep3D`,
  `isImplicitMeanCurvatureStep_twoByTwoSquareMesh_antiDiffusive`: literal §4.1 backward Euler
  operator $(I - t \Delta_0) f_t = f_0$ and its anti-diffusive sign witness under positive-
  semidefinite $\Delta_0 = \delta_1 d_0$.
* `meanCurvatureSmoothStepOp`, `IsSmoothingImplicitMeanCurvatureStep`,
  `IsSmoothingImplicitMeanCurvatureStep3D`, `exists_pos_bijective_meanCurvatureSmoothStepOp`,
  `exists_pos_unique_implicitSmoothingMeanCurvatureStep3D`,
  `isSmoothingImplicitMeanCurvatureStep_twoByTwoSquareMesh_diffusive`: sign-corrected
  forward-time smoothing backward Euler operator $(I + t \Delta_0) f_t = f_0$ for
  $\Delta_0 \approx -\nabla^2$.
* `IsDiscreteTwoComponentHHD`, `IsDiscreteVectorFieldHHD`, `PolygonalMesh.vertexFaceValence`,
  `sharpCornerTerm`, `sharpOperator`, `sharpCornerTerm_discreteFlat_planarLift_const`:
  discrete two-component HHD and discrete sharp operator with planar corner collinearity.
* `torusRotationalPotential`, `torusRotationalField`, `torusTotalHHDField`, `lieAdvectStep1`,
  `lieAdvectIter1`, `lieAdvectStep0`, `lieAdvectIter0`, `torusAdvectField`: benchmark torus
  vector fields and forward Euler discrete Lie advection.
* `not_forall_exists_discreteTwoComponentHHD_unitCubeMesh`,
  `hodgeInner1_d0_ne_hodgeInner0_codiff1_unitCubeMesh`: closed-surface counterexamples on
  `unitCubeMesh`.

## Source correspondence

* Sections 4.1 (`subsec:CurvatureFlow`), 4.2 (`subsec:HHD`, `eq:decomposition`, `eq:HHD2`,
  `eq:sharpOperator`, `fig:SharpOperator`, `fig:HHDTorus20k`), and 4.3 (`subsec:LieAdvection`,
  `eq:YtoAdvect`, `eq:LieAdvection`) of Ptáčková--Velho, *A Simple and Complete Discrete Exterior
  Calculus on General Polygonal Meshes*, `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
  See `README.md#formalization-notes` for formalization notes.
-/

public section
noncomputable section
open Matrix
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2401_15436

section MeanCurvatureFlow
variable (M : PolygonalMesh)
/-- Literal §4.1 operator `I - t Δ₀` (`paper26_CAGD_revision3.tex`, line 631) on discrete
`0`-forms. Because `laplacian0 M = δ₁ d₀` uses the positive-semidefinite Hodge convention
(`Δ₀ ≈ -∇²`), `(I - t Δ₀) f_t = f_0` discretizes `∂_t f = +Δ₀ f` (anti-diffusive for `t > 0`);
see `meanCurvatureSmoothStepOp` for the forward-time smoothing operator `I + t Δ₀`. -/
def meanCurvatureStepOp (t : ℝ) : Cochain0 M →ₗ[ℝ] Cochain0 M := LinearMap.id - t • laplacian0 M
theorem meanCurvatureStepOp_def (t : ℝ) :
    meanCurvatureStepOp M t = LinearMap.id - t • laplacian0 M := (rfl)
@[simp] theorem meanCurvatureStepOp_apply (t : ℝ) (f : Cochain0 M) :
    meanCurvatureStepOp M t f = f - t • laplacian0 M f := (rfl)
@[simp] theorem meanCurvatureStepOp_zero : meanCurvatureStepOp M 0 = LinearMap.id := by
  ext f v; simp
/-- Literal §4.1 equation `(I - t Δ₀) f_t = f_0` on discrete `0`-forms. -/
def IsImplicitMeanCurvatureStep (t : ℝ) (f0 ft : Cochain0 M) : Prop :=
  meanCurvatureStepOp M t ft = f0
theorem isImplicitMeanCurvatureStep_iff (t : ℝ) (f0 ft : Cochain0 M) :
    IsImplicitMeanCurvatureStep M t f0 ft ↔ meanCurvatureStepOp M t ft = f0 := Iff.rfl
/-- Componentwise literal §4.1 step `(I - t Δ₀) pos_t = pos_0` for 3D vertex positions. -/
def IsImplicitMeanCurvatureStep3D (t : ℝ) (pos0 post : M.V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k : Fin 3, IsImplicitMeanCurvatureStep M t (fun v ↦ pos0 v k) (fun v ↦ post v k)
theorem isImplicitMeanCurvatureStep3D_iff (t : ℝ) (pos0 post : M.V → EuclideanSpace ℝ (Fin 3)) :
    IsImplicitMeanCurvatureStep3D M t pos0 post ↔
      ∀ k : Fin 3, IsImplicitMeanCurvatureStep M t (fun v ↦ pos0 v k) (fun v ↦ post v k) :=
  Iff.rfl
/-- Constant `0`-forms are fixed points of `meanCurvatureStepOp` for every `t : ℝ`. -/
theorem meanCurvatureStepOp_const (t c : ℝ) :
    meanCurvatureStepOp M t (fun _ ↦ c) = fun _ ↦ c := by
  rw [meanCurvatureStepOp_apply, laplacian0_const, smul_zero, sub_zero]
/-- Planar affine `0`-forms are fixed points of `IsImplicitMeanCurvatureStep` for all `t`. -/
theorem isImplicitMeanCurvatureStep_planarAffine (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    IsImplicitMeanCurvatureStep M t (fun v ↦ ⟪u, pos2 v⟫ + c) (fun v ↦ ⟪u, pos2 v⟫ + c) := by
  rw [isImplicitMeanCurvatureStep_iff, meanCurvatureStepOp_apply,
    laplacian0_planarAffine M hE pos2 hpos harea u c, smul_zero, sub_zero]
/-- Planar 3D vertex positions are stationary under the literal §4.1 operator `I - t Δ₀`. -/
theorem isImplicitMeanCurvatureStep3D_planar (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (t : ℝ) : IsImplicitMeanCurvatureStep3D M t M.pos M.pos := by
  rw [isImplicitMeanCurvatureStep3D_iff]; intro k; rw [hpos]; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, planarLift_apply_zero]
    rw [show (fun v ↦ pos2 v 0) = fun v ↦ ⟪!₂[(1 : ℝ), 0], pos2 v⟫ + 0 by
      ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]]
    exact isImplicitMeanCurvatureStep_planarAffine M hE pos2 hpos harea t !₂[1, 0] 0
  · simp only [Fin.mk_one, Fin.isValue, planarLift_apply_one]
    rw [show (fun v ↦ pos2 v 1) = fun v ↦ ⟪!₂[(0 : ℝ), 1], pos2 v⟫ + 0 by
      ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]]
    exact isImplicitMeanCurvatureStep_planarAffine M hE pos2 hpos harea t !₂[0, 1] 0
  · simp only [Fin.reduceFinMk, planarLift_apply_two, isImplicitMeanCurvatureStep_iff,
      meanCurvatureStepOp_const]
/-- Small-time-step bijectivity of the literal §4.1 operator `I - t Δ₀` on any finite mesh. -/
theorem exists_pos_bijective_meanCurvatureStepOp :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → Function.Bijective (meanCurvatureStepOp M t) := by
  classical
  let _ : Fintype M.V := Fintype.ofFinite M.V
  let A : Matrix M.V M.V ℝ := LinearMap.toMatrixAlgEquiv' (laplacian0 M)
  have hcont : ContinuousAt (fun t : ℝ ↦ ((1 : Matrix M.V M.V ℝ) - t • A).det) 0 :=
    ((continuous_const.sub (continuous_id.smul continuous_const)).matrix_det).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hval := hclose (by simpa [Real.dist_eq] using ht)
  simp only [zero_smul, sub_zero, Matrix.det_one, Real.dist_eq] at hval
  have hu : IsUnit ((1 : Matrix M.V M.V ℝ) - t • A) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ (by linarith [(abs_lt.1 hval).1]))
  have heq : LinearMap.toMatrixAlgEquiv' (meanCurvatureStepOp M t) =
      (1 : Matrix M.V M.V ℝ) - t • A := by
    change LinearMap.toMatrixAlgEquiv' ((1 : Module.End ℝ (Cochain0 M)) - t • laplacian0 M) = _
    rw [map_sub, map_one, map_smul]
  rw [← heq] at hu
  exact (Module.End.isUnit_iff (meanCurvatureStepOp M t)).1
    (by simpa using hu.map (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := M.V)).symm.toMonoidHom)
/-- Small-time-step unique solvability for the scalar literal §4.1 step `I - t Δ₀`. -/
theorem exists_pos_unique_implicitMeanCurvatureStep :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ f0 : Cochain0 M,
      ∃! ft : Cochain0 M, IsImplicitMeanCurvatureStep M t f0 ft :=
  let ⟨δ, hδ, hbij⟩ := exists_pos_bijective_meanCurvatureStepOp M
  ⟨δ, hδ, fun t ht f0 ↦ (hbij t ht).existsUnique f0⟩
/-- Small-time-step unique solvability for the 3D literal §4.1 step `I - t Δ₀`. -/
theorem exists_pos_unique_implicitMeanCurvatureStep3D :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ pos0 : M.V → EuclideanSpace ℝ (Fin 3),
      ∃! post : M.V → EuclideanSpace ℝ (Fin 3), IsImplicitMeanCurvatureStep3D M t pos0 post := by
  obtain ⟨δ, hδ, huniq⟩ := exists_pos_unique_implicitMeanCurvatureStep M
  refine ⟨δ, hδ, fun t ht pos0 ↦ ?_⟩
  choose ft hft hft_uniq using fun k : Fin 3 ↦ huniq t ht (fun v ↦ pos0 v k)
  refine ⟨fun v ↦ !₂[ft 0 v, ft 1 v, ft 2 v], ?_, fun post hpost ↦ ?_⟩
  · dsimp only; rw [isImplicitMeanCurvatureStep3D_iff]; intro k; fin_cases k <;> simpa using hft _
  · dsimp only at hpost; rw [isImplicitMeanCurvatureStep3D_iff] at hpost
    ext v k; have hvk := congrFun (hft_uniq k _ (hpost k)) v; fin_cases k <;> simpa using hvk
/-- On `twoByTwoSquareMesh`, `meanCurvatureStepOp` on `x²` at center vertex `4` equals `1 + t`. -/
theorem meanCurvatureStepOp_twoByTwoSquareMesh_quadratic_at_center (t : ℝ) :
    meanCurvatureStepOp twoByTwoSquareMesh t (fun v ↦ (twoByTwoPos2 v 0) ^ 2) 4 = 1 + t := by
  rw [meanCurvatureStepOp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    laplacian0_twoByTwoSquareMesh_quadratic_at_center]; simp [twoByTwoPos2_def]
/-- Anti-diffusive sign witness for `(I - t Δ₀) f_t = f_0`: on `twoByTwoSquareMesh`, if
`f_t(x, y) = x²` solves the literal §4.1 step for `t > 0`, then at interior vertex `4 = (1, 1)`
(where `f_t(4) = 1` lies strictly below the neighbor average `3/2`), `f_t(4) < f_0(4) = 1 + t`. -/
theorem isImplicitMeanCurvatureStep_twoByTwoSquareMesh_antiDiffusive {t : ℝ} (ht : 0 < t)
    {f0 : Cochain0 twoByTwoSquareMesh}
    (hstep : IsImplicitMeanCurvatureStep twoByTwoSquareMesh t f0
      (fun v ↦ (twoByTwoPos2 v 0) ^ 2)) :
    (twoByTwoPos2 4 0) ^ 2 < f0 4 ∧ f0 4 = 1 + t := by
  rw [isImplicitMeanCurvatureStep_iff] at hstep
  have h4 := congrFun hstep 4
  rw [meanCurvatureStepOp_twoByTwoSquareMesh_quadratic_at_center] at h4
  refine ⟨?_, h4.symm⟩
  simp [twoByTwoPos2_def]; linarith

/-- Sign-corrected forward-time smoothing backward Euler operator `I + t Δ₀` on discrete
`0`-forms, matching the positive-semidefinite Hodge convention `laplacian0 M = δ₁ d₀ ≈ -∇²`
so that `(I + t Δ₀) f_t = f_0` discretizes `∂_t f = -Δ₀ f`. -/
def meanCurvatureSmoothStepOp (t : ℝ) : Cochain0 M →ₗ[ℝ] Cochain0 M :=
  LinearMap.id + t • laplacian0 M
theorem meanCurvatureSmoothStepOp_def (t : ℝ) :
    meanCurvatureSmoothStepOp M t = LinearMap.id + t • laplacian0 M := (rfl)
@[simp] theorem meanCurvatureSmoothStepOp_apply (t : ℝ) (f : Cochain0 M) :
    meanCurvatureSmoothStepOp M t f = f + t • laplacian0 M f := (rfl)
@[simp] theorem meanCurvatureSmoothStepOp_zero :
    meanCurvatureSmoothStepOp M 0 = LinearMap.id := by
  ext f v; simp
theorem meanCurvatureSmoothStepOp_eq_neg_step (t : ℝ) :
    meanCurvatureSmoothStepOp M t = meanCurvatureStepOp M (-t) := by
  ext f v; simp [sub_eq_add_neg]
/-- Sign-corrected forward-time smoothing backward Euler step `(I + t Δ₀) f_t = f_0`. -/
def IsSmoothingImplicitMeanCurvatureStep (t : ℝ) (f0 ft : Cochain0 M) : Prop :=
  meanCurvatureSmoothStepOp M t ft = f0
theorem isSmoothingImplicitMeanCurvatureStep_iff (t : ℝ) (f0 ft : Cochain0 M) :
    IsSmoothingImplicitMeanCurvatureStep M t f0 ft ↔
      meanCurvatureSmoothStepOp M t ft = f0 :=
  Iff.rfl
/-- Componentwise sign-corrected backward Euler step `(I + t Δ₀) pos_t = pos_0` for 3D vertex
positions `pos : M.V → ℝ³`. -/
def IsSmoothingImplicitMeanCurvatureStep3D (t : ℝ)
    (pos0 post : M.V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k : Fin 3, IsSmoothingImplicitMeanCurvatureStep M t (fun v ↦ pos0 v k) (fun v ↦ post v k)
theorem isSmoothingImplicitMeanCurvatureStep3D_iff (t : ℝ)
    (pos0 post : M.V → EuclideanSpace ℝ (Fin 3)) :
    IsSmoothingImplicitMeanCurvatureStep3D M t pos0 post ↔
      ∀ k : Fin 3,
        IsSmoothingImplicitMeanCurvatureStep M t (fun v ↦ pos0 v k) (fun v ↦ post v k) :=
  Iff.rfl
/-- Constant `0`-forms are fixed points of `meanCurvatureSmoothStepOp` for every `t : ℝ`. -/
theorem meanCurvatureSmoothStepOp_const (t c : ℝ) :
    meanCurvatureSmoothStepOp M t (fun _ ↦ c) = fun _ ↦ c := by
  rw [meanCurvatureSmoothStepOp_apply, laplacian0_const, smul_zero, add_zero]
/-- Planar affine `0`-forms are fixed points of `IsSmoothingImplicitMeanCurvatureStep` for all
`t`. -/
theorem isSmoothingImplicitMeanCurvatureStep_planarAffine (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    IsSmoothingImplicitMeanCurvatureStep M t
      (fun v ↦ ⟪u, pos2 v⟫ + c) (fun v ↦ ⟪u, pos2 v⟫ + c) := by
  rw [isSmoothingImplicitMeanCurvatureStep_iff, meanCurvatureSmoothStepOp_eq_neg_step]
  exact isImplicitMeanCurvatureStep_planarAffine M hE pos2 hpos harea (-t) u c
/-- Planar 3D vertex positions are stationary under sign-corrected backward Euler mean curvature
flow `(I + t Δ₀) pos_t = pos_0`. -/
theorem isSmoothingImplicitMeanCurvatureStep3D_planar (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (t : ℝ) : IsSmoothingImplicitMeanCurvatureStep3D M t M.pos M.pos := by
  rw [isSmoothingImplicitMeanCurvatureStep3D_iff]
  intro k
  rw [isSmoothingImplicitMeanCurvatureStep_iff, meanCurvatureSmoothStepOp_eq_neg_step]
  exact isImplicitMeanCurvatureStep3D_planar M hE pos2 hpos harea (-t) k
/-- Small-time-step bijectivity of the sign-corrected operator `I + t Δ₀` on any finite mesh. -/
theorem exists_pos_bijective_meanCurvatureSmoothStepOp :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → Function.Bijective (meanCurvatureSmoothStepOp M t) := by
  obtain ⟨δ, hδ, hbij⟩ := exists_pos_bijective_meanCurvatureStepOp M
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [meanCurvatureSmoothStepOp_eq_neg_step]
  exact hbij (-t) (by simpa [abs_neg] using ht)
/-- Small-time-step unique solvability for `(I + t Δ₀) f_t = f_0`. -/
theorem exists_pos_unique_implicitSmoothingMeanCurvatureStep :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ f0 : Cochain0 M,
      ∃! ft : Cochain0 M, IsSmoothingImplicitMeanCurvatureStep M t f0 ft :=
  let ⟨δ, hδ, hbij⟩ := exists_pos_bijective_meanCurvatureSmoothStepOp M
  ⟨δ, hδ, fun t ht f0 ↦ (hbij t ht).existsUnique f0⟩
/-- Small-time-step unique solvability for the 3D sign-corrected step `(I + t Δ₀) pos_t = pos_0`. -/
theorem exists_pos_unique_implicitSmoothingMeanCurvatureStep3D :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ pos0 : M.V → EuclideanSpace ℝ (Fin 3),
      ∃! post : M.V → EuclideanSpace ℝ (Fin 3),
        IsSmoothingImplicitMeanCurvatureStep3D M t pos0 post := by
  obtain ⟨δ, hδ, huniq⟩ := exists_pos_unique_implicitSmoothingMeanCurvatureStep M
  refine ⟨δ, hδ, fun t ht pos0 ↦ ?_⟩
  choose ft hft hft_uniq using fun k : Fin 3 ↦ huniq t ht (fun v ↦ pos0 v k)
  refine ⟨fun v ↦ !₂[ft 0 v, ft 1 v, ft 2 v], ?_, fun post hpost ↦ ?_⟩
  · dsimp only
    rw [isSmoothingImplicitMeanCurvatureStep3D_iff]
    intro k; fin_cases k <;> simpa using hft _
  · dsimp only at hpost; rw [isSmoothingImplicitMeanCurvatureStep3D_iff] at hpost
    ext v k; have hvk := congrFun (hft_uniq k _ (hpost k)) v; fin_cases k <;> simpa using hvk
/-- On `twoByTwoSquareMesh`, `meanCurvatureSmoothStepOp` on `x²` at center vertex `4` equals
`1 - t`. -/
theorem meanCurvatureSmoothStepOp_twoByTwoSquareMesh_quadratic_at_center (t : ℝ) :
    meanCurvatureSmoothStepOp twoByTwoSquareMesh t (fun v ↦ (twoByTwoPos2 v 0) ^ 2) 4 = 1 - t := by
  rw [meanCurvatureSmoothStepOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    laplacian0_twoByTwoSquareMesh_quadratic_at_center]
  simp [twoByTwoPos2_def, sub_eq_add_neg]
/-- Forward-time diffusive sign witness for `(I + t Δ₀) f_t = f_0`: on `twoByTwoSquareMesh`,
if `f_t(x, y) = x²` solves the sign-corrected step for `t > 0`, then at interior vertex
`4 = (1, 1)`, `f_0(4) = 1 - t < 1 = f_t(4)` (moving upward toward the neighbor average `3/2`). -/
theorem isSmoothingImplicitMeanCurvatureStep_twoByTwoSquareMesh_diffusive {t : ℝ} (ht : 0 < t)
    {f0 : Cochain0 twoByTwoSquareMesh}
    (hstep : IsSmoothingImplicitMeanCurvatureStep twoByTwoSquareMesh t f0
      (fun v ↦ (twoByTwoPos2 v 0) ^ 2)) :
    f0 4 < (twoByTwoPos2 4 0) ^ 2 ∧ f0 4 = 1 - t := by
  rw [isSmoothingImplicitMeanCurvatureStep_iff] at hstep
  have h4 := congrFun hstep 4
  rw [meanCurvatureSmoothStepOp_twoByTwoSquareMesh_quadratic_at_center] at h4
  refine ⟨?_, h4.symm⟩
  simp [twoByTwoPos2_def]; linarith
end MeanCurvatureFlow

section DiscreteHHD
variable (M : PolygonalMesh)
/-- Discrete two-component Helmholtz--Hodge decomposition: `Δ₂ β = d₁ ω` and `γ = ω - δ₂ β`. -/
def IsDiscreteTwoComponentHHD (ω : Cochain1 M) (β : Cochain2 M) (γ : Cochain1 M) : Prop :=
  laplacian2 M β = d1 M ω ∧ γ = ω - codiff2 M β
theorem isDiscreteTwoComponentHHD_iff (ω : Cochain1 M) (β : Cochain2 M) (γ : Cochain1 M) :
    IsDiscreteTwoComponentHHD M ω β γ ↔ laplacian2 M β = d1 M ω ∧ γ = ω - codiff2 M β := Iff.rfl
/-- Reconstruction identity `ω = δ₂ β + γ` from `IsDiscreteTwoComponentHHD`. -/
theorem IsDiscreteTwoComponentHHD.decomp {M : PolygonalMesh} {ω : Cochain1 M} {β : Cochain2 M}
    {γ : Cochain1 M} (h : IsDiscreteTwoComponentHHD M ω β γ) : ω = codiff2 M β + γ := by
  rw [h.2, add_sub_cancel]
/-- The residual `1`-form `γ` in `IsDiscreteTwoComponentHHD` is closed (`d₁ γ = 0`). -/
theorem IsDiscreteTwoComponentHHD.d1_eq_zero {M : PolygonalMesh} {ω : Cochain1 M}
    {β : Cochain2 M} {γ : Cochain1 M} (h : IsDiscreteTwoComponentHHD M ω β γ) : d1 M γ = 0 := by
  rw [h.2, map_sub, ← laplacian2_apply, h.1, sub_self]
/-- Discrete two-component HHD of an ambient 3D vector field `X` via `ω = X♭`. -/
def IsDiscreteVectorFieldHHD (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (β : Cochain2 M) (γ : Cochain1 M) : Prop := IsDiscreteTwoComponentHHD M (discreteFlat M X) β γ
theorem isDiscreteVectorFieldHHD_iff (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (β : Cochain2 M) (γ : Cochain1 M) :
    IsDiscreteVectorFieldHHD M X β γ ↔ IsDiscreteTwoComponentHHD M (discreteFlat M X) β γ :=
  Iff.rfl
/-- Constant planar vector fields on an edge-oriented mesh admit the exact HHD `β = 0, γ = X♭`. -/
theorem isDiscreteTwoComponentHHD_planarLift_const (hE : M.HasEdgeOrientation)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsDiscreteTwoComponentHHD M (discreteFlat M (fun _ ↦ planarLift x)) 0
      (discreteFlat M (fun _ ↦ planarLift x)) := by
  rw [isDiscreteTwoComponentHHD_iff, map_zero, map_zero, sub_zero, discreteFlat_planarLift_const]
  exact ⟨(d1_discretize1_planarCovector M hE x).symm, rfl⟩
end DiscreteHHD

section UnitCubeCochainHelpers
private abbrev cubeEdge (k : Fin 12) : unitCubeMesh.E := (finGeomEdgeEquiv 8 12 cubeEnds).symm k
private lemma unitCubeMesh_fvMat_eq (f : Fin 6) (v : Fin 8) : fvMat unitCubeMesh f v =
    (let q := (4 : ℝ)⁻¹
     ![![q, q, q, q, 0, 0, 0, 0], ![0, 0, 0, 0, q, q, q, q], ![q, q, 0, 0, q, q, 0, 0],
       ![0, 0, q, q, 0, 0, q, q], ![q, 0, q, 0, q, 0, q, 0], ![0, q, 0, q, 0, q, 0, q]] :
      Fin 6 → Fin 8 → ℝ) f v := by
  change unitCubeMesh.faceVertexWeight f v = _; rw [PolygonalMesh.faceVertexWeight_def]
  simp only [unitCubeMesh_halfDart, Fin.sum_univ_four, Set.indicator_apply, Set.mem_ofPred_eq]
  fin_cases f <;> fin_cases v <;> simp [cubeSides_def, cubeEnds_def, Fin.ext_iff]
private lemma hodgeStar2_unitCubeMesh_apply (β : Cochain2 unitCubeMesh) (v : Fin 8) :
    hodgeStar2 unitCubeMesh β v = (3 : ℝ)⁻¹ *
      (![β 0 + β 2 + β 4, β 0 + β 2 + β 5, β 0 + β 3 + β 4, β 0 + β 3 + β 5,
         β 1 + β 2 + β 4, β 1 + β 2 + β 5, β 1 + β 3 + β 4, β 1 + β 3 + β 5] : Fin 8 → ℝ) v := by
  have hwt : unitCubeMesh.vertexWeight v = 3 / 4 := by
    rw [PolygonalMesh.vertexWeight_def, finsum_eq_sum_of_fintype]
    change ∑ f : Fin 6, unitCubeMesh.faceArea f * fvMat unitCubeMesh f v = 3 / 4
    rw [Fin.sum_univ_six]; simp only [faceArea_unitCubeMesh, one_mul, unitCubeMesh_fvMat_eq]
    fin_cases v <;> simp <;> norm_num
  rw [hodgeStar2_apply_eq_sum, hwt]
  change (3 / 4 : ℝ)⁻¹ * ∑ f : Fin 6, fvMat unitCubeMesh f v * β f = _
  rw [Fin.sum_univ_six]; simp only [unitCubeMesh_fvMat_eq]; fin_cases v <;> simp <;> ring
private lemma d1_unitCubeMesh_apply (γ : Cochain1 unitCubeMesh) (f : Fin 6) :
    d1 unitCubeMesh γ f = ∑ i : Fin 4,
      (if (cubeSides f i).2 then (1 : ℝ) else -1) * γ (cubeEdge (cubeSides f i).1) := by
  rw [d1_apply_eq_sum_halfDart]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitCubeMesh_halfDart, (unitCubeMesh_toGeomEdge_eq_symm_iff (cubeSides f i) _).2 rfl]
  rcases h : (cubeSides f i).2 with _ | _ <;> · rw [← Prod.eta (cubeSides f i), h]; simp
private lemma hodgeStar1_unitCubeMesh_apply (γ : Cochain1 unitCubeMesh) (k : Fin 12) :
    let g := fun m : Fin 12 ↦ γ (cubeEdge m)
    hodgeStar1 unitCubeMesh γ (cubeEdge k) = (4 : ℝ)⁻¹ *
      (![g 4 + g 5 - g 8 - g 9, g 4 + g 5 + g 10 + g 11, -g 6 - g 7 - g 8 - g 9,
         -g 6 - g 7 + g 10 + g 11, -g 0 - g 1 + g 8 + g 10, -g 0 - g 1 - g 9 - g 11,
         g 2 + g 3 + g 8 + g 10, g 2 + g 3 - g 9 - g 11, g 0 + g 2 - g 4 - g 6,
         g 0 + g 2 + g 5 + g 7, -g 1 - g 3 - g 4 - g 6, -g 1 - g 3 + g 5 + g 7] :
        Fin 12 → ℝ) k := by
  intro g
  have hr : ∀ a : Fin 4, finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by decide
  have hrs : ∀ a : Fin 4, (finRotate 4).symm a = (![3, 0, 1, 2] : Fin 4 → Fin 4) a := by decide
  have hr2 : ∀ a : Fin 4, (finRotate 4 ^ 2) a = (![2, 3, 0, 1] : Fin 4 → Fin 4) a := by decide
  have hhs : ∀ (f : Fin 6) (i : Fin 4), halfStar1 unitCubeMesh f γ i = (2 : ℝ)⁻¹ *
      (halfEval unitCubeMesh γ f ((finRotate 4).symm i) -
        halfEval unitCubeMesh γ f (finRotate 4 i)) := fun f i ↦ by
    have h4 := halfStar1_apply_of_sides_eq_four_at unitCubeMesh γ f (unitCubeMesh_sides f) i
    dsimp only at h4; rw [h4, faceArea_unitCubeMesh]
    have hvec : ∀ (f' : Fin 6) (j : Fin 4), unitCubeMesh.halfDartVec f' j =
        unitCubePos ((finSerreGraph 8 12 cubeEnds).tgt (cubeSides f' j)) -
          unitCubePos ((finSerreGraph 8 12 cubeEnds).src (cubeSides f' j)) := fun f' j ↦ by
      rw [PolygonalMesh.halfDartVec_def, unitCubeMesh_halfDartTgt, unitCubeMesh_halfDartSrc]
    have hin3 : ∀ x y : EuclideanSpace ℝ (Fin 3),
        ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hvec, hin3, hr, hrs, hr2]
    fin_cases f <;> fin_cases i <;> · simp [cubeSides_def, cubeEnds_def, unitCubePos_def]; ring
  have hhe : ∀ (f : Fin 6) (i : Fin 4), halfEval unitCubeMesh γ f i =
      (if (cubeSides f i).2 then (1 : ℝ) else -1) * γ (cubeEdge (cubeSides f i).1) := fun f i ↦ by
    rw [halfEval_def, unitCubeMesh_halfDart,
      (unitCubeMesh_toGeomEdge_eq_symm_iff (cubeSides f i) _).2 rfl]
    rcases h : (cubeSides f i).2 with _ | _ <;> · rw [← Prod.eta (cubeSides f i), h]; simp
  let pP : Fin 12 → Fin 6 × Fin 4 := ![(2, 0), (0, 1), (1, 0), (3, 1), (0, 0), (5, 0),
    (4, 1), (1, 1), (4, 0), (2, 1), (3, 0), (5, 1)]
  let pN : Fin 12 → Fin 6 × Fin 4 := ![(0, 3), (3, 3), (2, 2), (1, 2), (4, 3), (0, 2),
    (1, 3), (5, 2), (2, 3), (5, 3), (4, 2), (3, 2)]
  have hp : ∀ m : Fin 12, cubeSides (pP m).1 (pP m).2 = (m, true) := by decide
  have hn : ∀ m : Fin 12, cubeSides (pN m).1 (pN m).2 = (m, false) := by decide
  have hne : ∀ m : Fin 12,
      (⟨(pP m).1, (pP m).2⟩ : Σ f : unitCubeMesh.F, Fin (unitCubeMesh.surface.sides f)) ≠
        ⟨(pN m).1, (pN m).2⟩ := by decide
  rw [hodgeStar1_apply_eq_half_sub unitCubeMesh consistentOrient_unitCubeMesh
      hasEdgeOrientation_unitCubeMesh (hne k)
      (by rw [unitCubeMesh_halfDart, hp k, unitCubeMesh_toGeomEdge_eq_symm_iff])
      (by rw [unitCubeMesh_halfDart, hn k, unitCubeMesh_toGeomEdge_eq_symm_iff])
      (by rw [unitCubeMesh_halfDart, hp k]; rfl) γ, hhs, hhs]
  fin_cases k <;> · simp [pP, pN, hhe, hr, hrs, cubeSides_def, g]; ring
private lemma laplacian2_unitCubeMesh_apply (β : Cochain2 unitCubeMesh) (f : Fin 6) :
    laplacian2 unitCubeMesh β f = (2 / 3 : ℝ) *
      (![β 0 - β 1, β 1 - β 0, β 2 - β 3, β 3 - β 2, β 4 - β 5, β 5 - β 4] : Fin 6 → ℝ) f := by
  have hd0 : ∀ (α : Cochain0 unitCubeMesh) (m : Fin 12),
      d0 unitCubeMesh α (cubeEdge m) = α (cubeEnds m).2 - α (cubeEnds m).1 := fun α m ↦ by
    rw [d0_apply, unitCubeMesh_edgeDart_symm]; rfl
  have hcd2 : ∀ k : Fin 12, codiff2 unitCubeMesh β (cubeEdge k) = (6 : ℝ)⁻¹ *
      (![-β 0 + β 1 + β 2 - β 3, β 0 - β 1 + β 2 - β 3, -β 0 + β 1 - β 2 + β 3,
         β 0 - β 1 - β 2 + β 3, β 0 - β 1 - β 4 + β 5, -β 0 + β 1 - β 4 + β 5,
         β 0 - β 1 + β 4 - β 5, -β 0 + β 1 + β 4 - β 5, -β 2 + β 3 + β 4 - β 5,
         β 2 - β 3 + β 4 - β 5, -β 2 + β 3 - β 4 + β 5, β 2 - β 3 - β 4 + β 5] :
        Fin 12 → ℝ) k := fun k ↦ by
    rw [codiff2_apply, Pi.neg_apply, hodgeStar1_unitCubeMesh_apply]
    simp only [hd0, hodgeStar2_unitCubeMesh_apply, cubeEnds_def]; fin_cases k <;> simp <;> ring
  rw [laplacian2_apply, d1_unitCubeMesh_apply, Fin.sum_univ_four]
  simp only [hcd2, cubeSides_def]; fin_cases f <;> simp <;> ring
/-- Non-trivial solvable closed-surface HHD witness on `unitCubeMesh`. -/
theorem exists_nontrivial_discreteTwoComponentHHD_unitCubeMesh :
    let β₀ : Cochain2 unitCubeMesh := ![(1 : ℝ), 0, 0, 0, 0, 0]
    let ω : Cochain1 unitCubeMesh := codiff2 unitCubeMesh β₀
    d1 unitCubeMesh ω ≠ 0 ∧ IsDiscreteTwoComponentHHD unitCubeMesh ω β₀ 0 := by
  intro β₀ ω; refine ⟨fun h0 ↦ ?_, ⟨by rw [laplacian2_apply], (sub_self _).symm⟩⟩
  have hf0 := congrFun h0 0; dsimp only [ω, Pi.zero_apply] at hf0
  rw [← laplacian2_apply, laplacian2_unitCubeMesh_apply] at hf0; simp [β₀] at hf0
/-- Closed-surface HHD non-solvability witness on `unitCubeMesh` (`(Δ₂ β) 0 + (Δ₂ β) 1 = 0`). -/
theorem not_forall_exists_discreteTwoComponentHHD_unitCubeMesh :
    ∃ ω : Cochain1 unitCubeMesh, ¬∃ β γ, IsDiscreteTwoComponentHHD unitCubeMesh ω β γ := by
  refine ⟨(![(1 : ℝ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) ∘
    finGeomEdgeEquiv 8 12 cubeEnds, fun ⟨β, _, hhhd⟩ ↦ ?_⟩
  have hsum : laplacian2 unitCubeMesh β 0 + laplacian2 unitCubeMesh β 1 = 0 := by
    rw [laplacian2_unitCubeMesh_apply, laplacian2_unitCubeMesh_apply]; simp; ring
  rw [hhhd.1, d1_unitCubeMesh_apply, d1_unitCubeMesh_apply, Fin.sum_univ_four,
    Fin.sum_univ_four] at hsum; simp [cubeEdge, cubeSides_def] at hsum
/-- Closed-surface discrete codifferential non-adjointness witness on `unitCubeMesh`. -/
theorem hodgeInner1_d0_ne_hodgeInner0_codiff1_unitCubeMesh :
    ∃ (α : Cochain0 unitCubeMesh) (β : Cochain1 unitCubeMesh),
      hodgeInner1 unitCubeMesh (d0 unitCubeMesh α) β ≠
        hodgeInner0 unitCubeMesh α (codiff1 unitCubeMesh β) := by
  let α : Cochain0 unitCubeMesh := ![(1 : ℝ), 0, 0, 0, 0, 0, 0, 0]
  let β : Cochain1 unitCubeMesh :=
    (![(1 : ℝ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) ∘ finGeomEdgeEquiv 8 12 cubeEnds
  refine ⟨α, β, ?_⟩
  have hd1s : ∀ f : Fin 6, d1 unitCubeMesh (hodgeStar1 unitCubeMesh β) f =
      (![(0 : ℝ), 0, 0, 0, (2 : ℝ)⁻¹, -(2 : ℝ)⁻¹] : Fin 6 → ℝ) f := fun f ↦ by
    rw [d1_unitCubeMesh_apply, Fin.sum_univ_four]
    simp only [hodgeStar1_unitCubeMesh_apply, cubeSides_def, cubeEdge, β,
      Function.comp_apply, Equiv.apply_symm_apply]; fin_cases f <;> simp <;> norm_num
  have hsum8 : ∀ g : unitCubeMesh.V → ℝ, (∑ v : unitCubeMesh.V, g v) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := fun g ↦ by
    change (∑ v : Fin 8, g v) = _; rw [Fin.sum_univ_eight]
  have hLHS : hodgeInner1 unitCubeMesh (d0 unitCubeMesh α) β = -1 / 8 := by
    rw [hodgeInner1_apply, sum_wedge11_d0_unitCubeMesh, finsum_eq_sum_of_fintype,
      Fin.sum_univ_six]
    simp only [wedge02_eq_fvMat, finsum_eq_sum_of_fintype, hsum8, unitCubeMesh_fvMat_eq, hd1s, α]
    norm_num
  have hRHS : hodgeInner0 unitCubeMesh α (codiff1 unitCubeMesh β) = -1 / 24 := by
    rw [hodgeInner0_eq_fvMat_faceArea, finsum_eq_sum_of_fintype, Fin.sum_univ_six]
    simp only [faceArea_unitCubeMesh, one_mul, finsum_eq_sum_of_fintype, hsum8,
      unitCubeMesh_fvMat_eq, codiff1_apply, Pi.neg_apply, hodgeStar2_unitCubeMesh_apply, hd1s, α]
    norm_num
  rw [hLHS, hRHS]; norm_num
end UnitCubeCochainHelpers

section SharpOperator
/-- Vertex-face corner valence `ρ(v)` counting oriented face corners `(f, i)` starting at `v`. -/
def PolygonalMesh.vertexFaceValence (M : PolygonalMesh) (v : M.V) : ℕ :=
  Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) // M.halfDartSrc p.1 p.2 = v}
theorem PolygonalMesh.vertexFaceValence_def (M : PolygonalMesh) (v : M.V) :
    M.vertexFaceValence v =
      Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) // M.halfDartSrc p.1 p.2 = v} := by rfl
/-- Every vertex of a `PolygonalMesh` has strictly positive face-corner valence `0 < ρ(v)`. -/
theorem PolygonalMesh.vertexFaceValence_pos (M : PolygonalMesh) (v : M.V) :
    0 < M.vertexFaceValence v := by
  obtain ⟨-, hconn, -⟩ := (M.surface.hasSurfaceLink_iff v).1 (M.surface.hasSurfaceLink v)
  obtain ⟨⟨e₀, he₀⟩, -⟩ := ((M.surface.vertexLink v).connected_iff).1 hconn
  obtain ⟨c₀, hc₀⟩ := M.surface.exists_outgoing_eq e₀
  suffices ∃ (f : M.F) (j : Fin (M.surface.sides f)), M.halfDartSrc f j = v by
    obtain ⟨f, j, hfj⟩ := this
    have : Nonempty {p : Σ g : M.F, Fin (M.surface.sides g) // M.halfDartSrc p.1 p.2 = v} :=
      ⟨⟨⟨f, j⟩, hfj⟩⟩
    exact Nat.card_pos
  rcases hc₀ with hc | hc <;> cases hb : M.orient c₀.1
  · refine ⟨c₀.1, Fin.rev ((finRotate _).symm c₀.2), ?_⟩
    rw [PolygonalMesh.halfDartSrc_def, PolygonalMesh.halfDart_of_false M hb, Fin.rev_rev,
      TauCeti.SerreGraph.src_rev, ← M.surface.prevCorner_def,
      TauCeti.PolygonalComplex.tgt_outgoing, TauCeti.PolygonalComplex.nextCorner_prevCorner,
      ← TauCeti.PolygonalComplex.src_outgoing, hc, he₀]
  · refine ⟨c₀.1, c₀.2, ?_⟩
    rw [PolygonalMesh.halfDartSrc_def, PolygonalMesh.halfDart_of_true M hb]
    change M.surface.graph.src (M.surface.outgoing c₀) = v; rw [hc, he₀]
  · refine ⟨c₀.1, Fin.rev c₀.2, ?_⟩
    rw [PolygonalMesh.halfDartSrc_def, PolygonalMesh.halfDart_of_false M hb, Fin.rev_rev,
      TauCeti.SerreGraph.src_rev]
    change M.surface.graph.tgt (M.surface.outgoing c₀) = v; rw [hc, M.surface.graph.tgt_rev, he₀]
  · refine ⟨c₀.1, finRotate (M.surface.sides c₀.1) c₀.2, ?_⟩
    rw [PolygonalMesh.halfDartSrc_def, PolygonalMesh.halfDart_of_true M hb,
      ← M.surface.nextCorner_def, TauCeti.PolygonalComplex.src_outgoing,
      ← TauCeti.PolygonalComplex.tgt_outgoing, hc, M.surface.graph.tgt_rev, he₀]
/-- Per-corner contribution to the discrete sharp operator at oriented corner `(f, i)`. -/
def sharpCornerTerm (M : PolygonalMesh) (ε : Cochain1 M) (f : M.F)
    (i : Fin (M.surface.sides f)) : EuclideanSpace ℝ (Fin 3) :=
  let ip := (finRotate (M.surface.sides f)).symm i
  (halfEval M ε f i / ‖M.halfDartVec f i‖) •
      (‖M.halfDartVec f ip‖⁻¹ • cross3 (M.unitNormal f) (M.halfDartVec f ip)) -
    (halfEval M ε f ip / ‖M.halfDartVec f ip‖) •
      (‖M.halfDartVec f i‖⁻¹ • cross3 (M.unitNormal f) (M.halfDartVec f i))
theorem sharpCornerTerm_def (M : PolygonalMesh) (ε : Cochain1 M) (f : M.F)
    (i : Fin (M.surface.sides f)) : sharpCornerTerm M ε f i =
      (halfEval M ε f i / ‖M.halfDartVec f i‖) •
          (‖M.halfDartVec f ((finRotate (M.surface.sides f)).symm i)‖⁻¹ •
            cross3 (M.unitNormal f) (M.halfDartVec f ((finRotate (M.surface.sides f)).symm i))) -
        (halfEval M ε f ((finRotate (M.surface.sides f)).symm i) /
            ‖M.halfDartVec f ((finRotate (M.surface.sides f)).symm i)‖) •
          (‖M.halfDartVec f i‖⁻¹ • cross3 (M.unitNormal f) (M.halfDartVec f i)) := by rfl
/-- Discrete sharp operator `♯ : C¹(M) →ₗ[ℝ] (M.V → ℝ³)` averaging `sharpCornerTerm` at `v`. -/
def sharpOperator (M : PolygonalMesh) : Cochain1 M →ₗ[ℝ] (M.V → EuclideanSpace ℝ (Fin 3)) where
  toFun ε v := (M.vertexFaceValence v : ℝ)⁻¹ • ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
    Set.indicator {q | M.halfDartSrc q.1 q.2 = v} (fun q ↦ sharpCornerTerm M ε q.1 q.2) p
  map_add' ε₁ ε₂ := by
    classical
    ext v k; have _ := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    have hind : ∀ p : Σ f : M.F, Fin (M.surface.sides f),
        Set.indicator {q | M.halfDartSrc q.1 q.2 = v}
            (fun q ↦ sharpCornerTerm M (ε₁ + ε₂) q.1 q.2) p =
          Set.indicator {q | M.halfDartSrc q.1 q.2 = v} (fun q ↦ sharpCornerTerm M ε₁ q.1 q.2) p +
          Set.indicator {q | M.halfDartSrc q.1 q.2 = v}
            (fun q ↦ sharpCornerTerm M ε₂ q.1 q.2) p := fun p ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs
      · simp only [sharpCornerTerm_def, halfEval_def, Pi.add_apply, mul_add, add_div, add_smul]
        abel
      · simp
    simp only [Pi.add_apply, finsum_eq_sum_of_fintype, hind, Finset.sum_add_distrib, smul_add]
  map_smul' c ε := by
    classical
    ext v k; have _ := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    have hind : ∀ p : Σ f : M.F, Fin (M.surface.sides f),
        Set.indicator {q | M.halfDartSrc q.1 q.2 = v}
            (fun q ↦ sharpCornerTerm M (c • ε) q.1 q.2) p =
          c • Set.indicator {q | M.halfDartSrc q.1 q.2 = v}
            (fun q ↦ sharpCornerTerm M ε q.1 q.2) p := fun p ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs
      · have hc : ∀ j, halfEval M (c • ε) p.1 j / ‖M.halfDartVec p.1 j‖ =
            c * (halfEval M ε p.1 j / ‖M.halfDartVec p.1 j‖) := fun j ↦ by
          rw [halfEval_def, halfEval_def, Pi.smul_apply, smul_eq_mul]; ring
        rw [sharpCornerTerm_def, sharpCornerTerm_def, hc, hc, mul_smul, mul_smul, smul_sub]
      · simp
    simp only [Pi.smul_apply, RingHom.id_apply, finsum_eq_sum_of_fintype, hind,
      ← Finset.smul_sum, smul_comm (M.vertexFaceValence v : ℝ)⁻¹ c]
@[simp] theorem sharpOperator_apply (M : PolygonalMesh) (ε : Cochain1 M) (v : M.V) :
    sharpOperator M ε v = (M.vertexFaceValence v : ℝ)⁻¹ •
      ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
        Set.indicator {q | M.halfDartSrc q.1 q.2 = v} (fun q ↦ sharpCornerTerm M ε q.1 q.2) p :=
  by rfl
private lemma inner_cross3_right (u w : EuclideanSpace ℝ (Fin 3)) : ⟪w, cross3 u w⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two]; ring
/-- Every per-corner sharp vector `sharpCornerTerm M ε f i` is tangent to face `f`. -/
theorem inner_unitNormal_sharpCornerTerm (M : PolygonalMesh) (ε : Cochain1 M) (f : M.F)
    (i : Fin (M.surface.sides f)) : ⟪M.unitNormal f, sharpCornerTerm M ε f i⟫ = 0 := by
  have hcr : ∀ u w : EuclideanSpace ℝ (Fin 3), ⟪u, cross3 u w⟫ = 0 := fun u w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two]; ring
  rw [sharpCornerTerm_def M ε f i, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, hcr, hcr]; ring
/-- Planar corner collinearity for `sharpCornerTerm` on `(planarLift x)♭`. -/
theorem sharpCornerTerm_discreteFlat_planarLift_const (M : PolygonalMesh)
    (hE : M.HasEdgeOrientation) (pos2 : M.V → EuclideanSpace ℝ (Fin 2))
    (hpos : M.pos = fun v ↦ planarLift (pos2 v)) (f : M.F)
    (harea : 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin (M.surface.sides f)) :
    let iprev := (finRotate (M.surface.sides f)).symm i
    let u₁ := pos2 (M.halfDartTgt f iprev) - pos2 (M.halfDartSrc f iprev)
    let u₂ := pos2 (M.halfDartTgt f i) - pos2 (M.halfDartSrc f i)
    sharpCornerTerm M (discreteFlat M (fun _ ↦ planarLift x)) f i =
      (EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ / (‖u₁‖ * ‖u₂‖)) • planarLift x := by
  intro iprev u₁ u₂
  have hun : M.unitNormal f = !₂[0, 0, 1] := by
    rw [PolygonalMesh.unitNormal_def, M.vecAreaNormal_planar pos2 hpos f,
      M.faceArea_planar pos2 hpos f, abs_of_pos harea]; ext k; fin_cases k <;> simp [harea.ne']
  have hnrm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖planarLift u‖ = ‖u‖ := fun u ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp
  have hd1 : M.halfDartVec f iprev = planarLift u₁ := by
    rw [PolygonalMesh.halfDartVec_def, hpos, ← planarLift_sub]
  have hd2 : M.halfDartVec f i = planarLift u₂ := by
    rw [PolygonalMesh.halfDartVec_def, hpos, ← planarLift_sub]
  have he1 : halfEval M (discreteFlat M (fun _ ↦ planarLift x)) f iprev = ⟪x, u₁⟫ := by
    rw [discreteFlat_planarLift_const, halfEval_discretize1_planarCovector M hE x f iprev, hd1,
      inner_planarLift]
  have he2 : halfEval M (discreteFlat M (fun _ ↦ planarLift x)) f i = ⟪x, u₂⟫ := by
    rw [discreteFlat_planarLift_const, halfEval_discretize1_planarCovector M hE x f i, hd2,
      inner_planarLift]
  rw [sharpCornerTerm_def]
  change (halfEval M (discreteFlat M (fun _ ↦ planarLift x)) f i / ‖M.halfDartVec f i‖) •
        (‖M.halfDartVec f iprev‖⁻¹ • cross3 (M.unitNormal f) (M.halfDartVec f iprev)) -
      (halfEval M (discreteFlat M (fun _ ↦ planarLift x)) f iprev / ‖M.halfDartVec f iprev‖) •
        (‖M.halfDartVec f i‖⁻¹ • cross3 (M.unitNormal f) (M.halfDartVec f i)) = _
  rw [he1, he2, hd1, hd2, hun, hnrm, hnrm, cross3_e3_planarLift, cross3_e3_planarLift,
    smul_smul, smul_smul]
  have hc : ∀ a b c : ℝ, (a / b) * c⁻¹ = (c * b)⁻¹ * a := fun a b c ↦ by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [hc, hc, mul_comm ‖u₂‖ ‖u₁‖, ← planarLift_smul, ← planarLift_smul, ← planarLift_sub,
    mul_smul, mul_smul, ← smul_sub, smul_rot90_sub_smul_rot90, smul_smul, planarLift_smul]
  congr 1; ring
private lemma sharpOperator_eq_of_const_corner (M : PolygonalMesh) (ε : Cochain1 M) (v : M.V)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : ∀ (f : M.F) (i : Fin (M.surface.sides f)),
      M.halfDartSrc f i = v → sharpCornerTerm M ε f i = w) : sharpOperator M ε v = w := by
  classical
  have _ := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
  have hpos : (M.vertexFaceValence v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (M.vertexFaceValence_pos v).ne'
  have hind : ∀ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {q | M.halfDartSrc q.1 q.2 = v} (fun q ↦ sharpCornerTerm M ε q.1 q.2) p =
        if M.halfDartSrc p.1 p.2 = v then w else 0 := fun p ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hp <;> [exact hw p.1 p.2 hp; rfl]
  rw [sharpOperator_apply, finsum_eq_sum_of_fintype]
  simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← PolygonalMesh.vertexFaceValence_def,
    smul_smul, inv_mul_cancel₀ hpos, one_smul]
private lemma unit_areaForm_div_norm_mul {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (ha : EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ = 1)
    (h1 : ‖u₁‖ ^ 2 = 1) (h2 : ‖u₂‖ ^ 2 = 1) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ / (‖u₁‖ * ‖u₂‖) = 1 := by
  rw [ha, show ‖u₁‖ = 1 by nlinarith [norm_nonneg u₁],
    show ‖u₂‖ = 1 by nlinarith [norm_nonneg u₂], mul_one, div_one]
/-- Exactness of `sharpOperator` on `unitSquareMesh` for constant planar vector fields. -/
theorem sharpOperator_unitSquareMesh_planarLift_const (x : EuclideanSpace ℝ (Fin 2))
    (v : unitSquareMesh.V) :
    sharpOperator unitSquareMesh (discreteFlat unitSquareMesh (fun _ ↦ planarLift x)) v =
      planarLift x := by
  refine sharpOperator_eq_of_const_corner _ _ v _ fun f i _ ↦ ?_
  have hf : f = 0 := Subsingleton.elim f 0; subst hf
  have hpoly : unitSquareMesh.facePolygon2D Polygon.unitSquarePolygon.vertices 0 =
      Polygon.unitSquarePolygon := congrArg Polygon.mk (funext fun j ↦ by
    simp [PolygonalMesh.facePolygon2D_apply, simplePolygonMesh_halfDartSrc])
  have harea : 0 < (unitSquareMesh.facePolygon2D Polygon.unitSquarePolygon.vertices 0).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
    rw [hpoly, Polygon.signedArea_unitSquarePolygon]; norm_num
  rw [sharpCornerTerm_discreteFlat_planarLift_const unitSquareMesh
    hasEdgeOrientation_unitSquareMesh Polygon.unitSquarePolygon.vertices rfl 0 harea x i]
  suffices h : (let iprev := (finRotate 4).symm i
      let u₁ := Polygon.unitSquarePolygon (unitSquareMesh.halfDartTgt 0 iprev) -
        Polygon.unitSquarePolygon (unitSquareMesh.halfDartSrc 0 iprev)
      let u₂ := Polygon.unitSquarePolygon (unitSquareMesh.halfDartTgt 0 i) -
        Polygon.unitSquarePolygon (unitSquareMesh.halfDartSrc 0 i)
      EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ / (‖u₁‖ * ‖u₂‖)) = 1 by
    rw [h, one_smul]
  dsimp only; rw [simplePolygonMesh_halfDartTgt, simplePolygonMesh_halfDartSrc,
    simplePolygonMesh_halfDartTgt, simplePolygonMesh_halfDartSrc, Equiv.apply_symm_apply]
  have hrs : ∀ a : Fin 4, (finRotate 4).symm a = (![3, 0, 1, 2] : Fin 4 → Fin 4) a := by decide
  have hr : ∀ a : Fin 4, finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by decide
  rw [hrs, hr]; fin_cases i <;> refine unit_areaForm_div_norm_mul ?_ ?_ ?_ <;>
    simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
/-- Exactness of `sharpOperator` on `twoByTwoSquareMesh` for constant planar vector fields. -/
theorem sharpOperator_twoByTwoSquareMesh_planarLift_const (x : EuclideanSpace ℝ (Fin 2))
    (v : twoByTwoSquareMesh.V) :
    sharpOperator twoByTwoSquareMesh (discreteFlat twoByTwoSquareMesh (fun _ ↦ planarLift x)) v =
      planarLift x := by
  refine sharpOperator_eq_of_const_corner _ _ v _ fun f i _ ↦ ?_
  have hpoly : twoByTwoSquareMesh.facePolygon2D twoByTwoPos2 f =
      ⟨fun j : Fin 4 ↦ twoByTwoPos2 (twoByTwoSquareMesh.halfDartSrc f j)⟩ :=
    congrArg Polygon.mk (funext fun j ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  have harea : 0 < (twoByTwoSquareMesh.facePolygon2D twoByTwoPos2 f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
    rw [hpoly, Polygon.signedArea_four_eq_diag]
    fin_cases f <;> · simp only [twoByTwoSquareMesh_halfDartSrc, gridSides_def, gridEnds_def,
      twoByTwoPos2_def, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; norm_num
  rw [sharpCornerTerm_discreteFlat_planarLift_const twoByTwoSquareMesh
    hasEdgeOrientation_twoByTwoSquareMesh twoByTwoPos2 rfl f harea x i]
  suffices h : (let iprev := (finRotate 4).symm i
      let u₁ := twoByTwoPos2 (twoByTwoSquareMesh.halfDartTgt f iprev) -
        twoByTwoPos2 (twoByTwoSquareMesh.halfDartSrc f iprev)
      let u₂ := twoByTwoPos2 (twoByTwoSquareMesh.halfDartTgt f i) -
        twoByTwoPos2 (twoByTwoSquareMesh.halfDartSrc f i)
      EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ / (‖u₁‖ * ‖u₂‖)) = 1 by
    rw [h, one_smul]
  dsimp only; rw [twoByTwoSquareMesh_halfDartTgt, twoByTwoSquareMesh_halfDartSrc,
    twoByTwoSquareMesh_halfDartTgt, twoByTwoSquareMesh_halfDartSrc]
  have hrs : ∀ a : Fin 4, (finRotate 4).symm a = (![3, 0, 1, 2] : Fin 4 → Fin 4) a := by decide
  rw [hrs]
  (fin_cases f <;> fin_cases i <;> refine unit_areaForm_div_norm_mul ?_ ?_ ?_ <;>
    simp [gridSides_def, gridEnds_def, twoByTwoPos2_def,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]) <;> norm_num
end SharpOperator

section BenchmarkTorusHHD
/-- Center `(3/2, 0, 0)` of counterclockwise rotation on the benchmark torus. -/
def torusVortexCenterPos : EuclideanSpace ℝ (Fin 3) := !₂[(3 : ℝ) / 2, 0, 0]
theorem torusVortexCenterPos_def : torusVortexCenterPos = !₂[(3 : ℝ) / 2, 0, 0] := (rfl)
/-- Center `(-√2/2, √2/2, 1/2)` of clockwise rotation on the benchmark torus. -/
def torusVortexCenterNeg : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sqrt 2 / 2, Real.sqrt 2 / 2, 1 / 2]
theorem torusVortexCenterNeg_def :
    torusVortexCenterNeg = !₂[-Real.sqrt 2 / 2, Real.sqrt 2 / 2, 1 / 2] := (rfl)
/-- Scalar potential `φ(p) = exp(-‖p - p₁‖²) - exp(-‖p - p₂‖²)` for `torusRotationalField`. -/
def torusRotationalPotential (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖p - torusVortexCenterPos‖ ^ 2) - Real.exp (-‖p - torusVortexCenterNeg‖ ^ 2)
theorem torusRotationalPotential_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotationalPotential p = Real.exp (-‖p - torusVortexCenterPos‖ ^ 2) -
      Real.exp (-‖p - torusVortexCenterNeg‖ ^ 2) := (rfl)
private lemma norm_sq_sub_eq_coord (p c : EuclideanSpace ℝ (Fin 3)) :
    ‖p - c‖ ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
/-- Explicit coordinate expansion of `torusRotationalPotential`. -/
theorem torusRotationalPotential_eq_coord (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotationalPotential p = Real.exp (-(p 0 - 3 / 2) ^ 2 - p 1 ^ 2 - p 2 ^ 2) -
      Real.exp (-(p 0 + Real.sqrt 2 / 2) ^ 2 - (p 1 - Real.sqrt 2 / 2) ^ 2 -
        (p 2 - 1 / 2) ^ 2) := by
  rw [torusRotationalPotential_def, norm_sq_sub_eq_coord, norm_sq_sub_eq_coord,
    torusVortexCenterPos_def, torusVortexCenterNeg_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  congr 2 <;> ring
/-- Rotational vector field `X_R(p) = ∇φ(p) × n(p)` on the benchmark torus. -/
def torusRotationalField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 (gradient torusRotationalPotential p) (torusNormal p)
theorem torusRotationalField_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotationalField p = cross3 (gradient torusRotationalPotential p) (torusNormal p) := (rfl)
/-- Total solenoidal benchmark vector field `X = X_H + X_R` on the torus. -/
def torusTotalHHDField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  torusRotField p + torusRotationalField p
theorem torusTotalHHDField_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusTotalHHDField p = torusRotField p + torusRotationalField p := (rfl)
/-- `torusRotationalField` is tangent to the benchmark torus (`⟪n(p), X_R(p)⟫ = 0`). -/
theorem inner_torusNormal_torusRotationalField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusNormal p, torusRotationalField p⟫ = 0 := inner_cross3_right _ _
/-- `torusTotalHHDField` is tangent to the benchmark torus (`⟪n(p), X(p)⟫ = 0`). -/
theorem inner_torusNormal_torusTotalHHDField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusNormal p, torusTotalHHDField p⟫ = 0 := by
  rw [torusTotalHHDField_def, inner_add_right, inner_torusNormal_torusRotField,
    inner_torusNormal_torusRotationalField, add_zero]
private lemma vortexCenters_dist_sq_pos :
    0 < ‖torusVortexCenterPos - torusVortexCenterNeg‖ ^ 2 := by
  rw [norm_sq_sub_eq_coord, torusVortexCenterPos_def, torusVortexCenterNeg_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; positivity
/-- `torusRotationalPotential` is strictly positive at the CCW vortex center. -/
theorem torusRotationalPotential_pos_at_vortexPos :
    0 < torusRotationalPotential torusVortexCenterPos := by
  rw [torusRotationalPotential_def, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero,
    Real.exp_zero, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; exact vortexCenters_dist_sq_pos
/-- `torusRotationalPotential` is strictly negative at the CW vortex center. -/
theorem torusRotationalPotential_neg_at_vortexNeg :
    torusRotationalPotential torusVortexCenterNeg < 0 := by
  rw [torusRotationalPotential_def, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero,
    Real.exp_zero, sub_lt_zero, Real.exp_lt_one_iff, neg_lt_zero, norm_sub_rev]
  exact vortexCenters_dist_sq_pos
end BenchmarkTorusHHD

section LieAdvection
variable (M : PolygonalMesh) (t : ℝ) (η : Cochain1 M)
  (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
/-- Forward Euler Lie advection step `I - t L_η` on discrete `1`-forms. -/
def lieAdvectStep1ByForm : Cochain1 M →ₗ[ℝ] Cochain1 M := LinearMap.id - t • lieDeriv1ByForm M η
theorem lieAdvectStep1ByForm_def :
    lieAdvectStep1ByForm M t η = LinearMap.id - t • lieDeriv1ByForm M η := (rfl)
@[simp] theorem lieAdvectStep1ByForm_apply (β : Cochain1 M) :
    lieAdvectStep1ByForm M t η β = β - t • lieDeriv1ByForm M η β := (rfl)
/-- `k`-step forward Euler Lie advection `(I - t L_η)^k` on `1`-forms. -/
def lieAdvectIter1ByForm (k : ℕ) : Cochain1 M →ₗ[ℝ] Cochain1 M := lieAdvectStep1ByForm M t η ^ k
theorem lieAdvectIter1ByForm_def (k : ℕ) :
    lieAdvectIter1ByForm M t η k = lieAdvectStep1ByForm M t η ^ k := (rfl)
@[simp] theorem lieAdvectIter1ByForm_zero : lieAdvectIter1ByForm M t η 0 = LinearMap.id := (rfl)
@[simp] theorem lieAdvectIter1ByForm_succ (k : ℕ) (β : Cochain1 M) :
    lieAdvectIter1ByForm M t η (k + 1) β = lieAdvectIter1ByForm M t η k β -
      t • lieDeriv1ByForm M η (lieAdvectIter1ByForm M t η k β) := by
  rw [lieAdvectIter1ByForm_def, pow_succ', mul_apply_eq_comp, lieAdvectStep1ByForm_apply,
    ← lieAdvectIter1ByForm_def]
/-- Forward Euler Lie advection step `I - t L_X` on `1`-forms along a vector field `X`. -/
def lieAdvectStep1 : Cochain1 M →ₗ[ℝ] Cochain1 M := lieAdvectStep1ByForm M t (discreteFlat M X)
theorem lieAdvectStep1_def :
    lieAdvectStep1 M t X = lieAdvectStep1ByForm M t (discreteFlat M X) := (rfl)
@[simp] theorem lieAdvectStep1_apply (β : Cochain1 M) :
    lieAdvectStep1 M t X β = β - t • lieDeriv1 M X β := by
  rw [lieAdvectStep1_def, lieAdvectStep1ByForm_apply, ← lieDeriv1_def]
/-- `k`-step forward Euler Lie advection on `1`-forms along a vector field `X`. -/
def lieAdvectIter1 (k : ℕ) : Cochain1 M →ₗ[ℝ] Cochain1 M :=
  lieAdvectIter1ByForm M t (discreteFlat M X) k
theorem lieAdvectIter1_def (k : ℕ) :
    lieAdvectIter1 M t X k = lieAdvectIter1ByForm M t (discreteFlat M X) k := (rfl)
@[simp] theorem lieAdvectIter1_zero : lieAdvectIter1 M t X 0 = LinearMap.id := (rfl)
@[simp] theorem lieAdvectIter1_succ (k : ℕ) (β : Cochain1 M) :
    lieAdvectIter1 M t X (k + 1) β =
      lieAdvectIter1 M t X k β - t • lieDeriv1 M X (lieAdvectIter1 M t X k β) := by
  rw [lieAdvectIter1_def, lieAdvectIter1ByForm_succ, ← lieAdvectIter1_def, ← lieDeriv1_def]
/-- Forward Euler Lie advection step `I - t L_η` on discrete `0`-forms. -/
def lieAdvectStep0ByForm : Cochain0 M →ₗ[ℝ] Cochain0 M := LinearMap.id - t • lieDeriv0ByForm M η
theorem lieAdvectStep0ByForm_def :
    lieAdvectStep0ByForm M t η = LinearMap.id - t • lieDeriv0ByForm M η := (rfl)
@[simp] theorem lieAdvectStep0ByForm_apply (α : Cochain0 M) :
    lieAdvectStep0ByForm M t η α = α - t • lieDeriv0ByForm M η α := (rfl)
/-- `k`-step forward Euler Lie advection `(I - t L_η)^k` on `0`-forms. -/
def lieAdvectIter0ByForm (k : ℕ) : Cochain0 M →ₗ[ℝ] Cochain0 M := lieAdvectStep0ByForm M t η ^ k
theorem lieAdvectIter0ByForm_def (k : ℕ) :
    lieAdvectIter0ByForm M t η k = lieAdvectStep0ByForm M t η ^ k := (rfl)
@[simp] theorem lieAdvectIter0ByForm_zero : lieAdvectIter0ByForm M t η 0 = LinearMap.id := (rfl)
@[simp] theorem lieAdvectIter0ByForm_succ (k : ℕ) (α : Cochain0 M) :
    lieAdvectIter0ByForm M t η (k + 1) α = lieAdvectIter0ByForm M t η k α -
      t • lieDeriv0ByForm M η (lieAdvectIter0ByForm M t η k α) := by
  rw [lieAdvectIter0ByForm_def, pow_succ', mul_apply_eq_comp, lieAdvectStep0ByForm_apply,
    ← lieAdvectIter0ByForm_def]
/-- Forward Euler Lie advection step `I - t L_X` on `0`-forms along a vector field `X`. -/
def lieAdvectStep0 : Cochain0 M →ₗ[ℝ] Cochain0 M := lieAdvectStep0ByForm M t (discreteFlat M X)
theorem lieAdvectStep0_def :
    lieAdvectStep0 M t X = lieAdvectStep0ByForm M t (discreteFlat M X) := (rfl)
@[simp] theorem lieAdvectStep0_apply (α : Cochain0 M) :
    lieAdvectStep0 M t X α = α - t • lieDeriv0 M X α := by
  rw [lieAdvectStep0_def, lieAdvectStep0ByForm_apply, ← lieDeriv0_def]
/-- `k`-step forward Euler Lie advection on `0`-forms along a vector field `X`. -/
def lieAdvectIter0 (k : ℕ) : Cochain0 M →ₗ[ℝ] Cochain0 M :=
  lieAdvectIter0ByForm M t (discreteFlat M X) k
theorem lieAdvectIter0_def (k : ℕ) :
    lieAdvectIter0 M t X k = lieAdvectIter0ByForm M t (discreteFlat M X) k := (rfl)
@[simp] theorem lieAdvectIter0_zero : lieAdvectIter0 M t X 0 = LinearMap.id := (rfl)
@[simp] theorem lieAdvectIter0_succ (k : ℕ) (α : Cochain0 M) :
    lieAdvectIter0 M t X (k + 1) α =
      lieAdvectIter0 M t X k α - t • lieDeriv0 M X (lieAdvectIter0 M t X k α) := by
  rw [lieAdvectIter0_def, lieAdvectIter0ByForm_succ, ← lieAdvectIter0_def, ← lieDeriv0_def]
/-- Constant `0`-forms are stationary under iterated forward Euler Lie advection. -/
theorem lieAdvectIter0_const (k : ℕ) (c : ℝ) :
    lieAdvectIter0 M t X k (fun _ ↦ c) = fun _ ↦ c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lieAdvectIter0_succ, ih, lieDeriv0_const, smul_zero, sub_zero]
/-- Constant planar `1`-forms `u♭` are stationary under iterated constant planar Lie advection. -/
theorem lieAdvectIter1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    lieAdvectIter1 M t (fun _ ↦ planarLift x) k (discretize1 M (fun _ ↦ planarCovector u)) =
      discretize1 M (fun _ ↦ planarCovector u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lieAdvectIter1_succ, ih,
      lieDeriv1_discretize1_planarCovector M hE pos2 hpos harea x u, smul_zero, sub_zero]
/-- Planar affine advection closed form along `planarLift x` over `k` forward Euler steps. -/
theorem lieAdvectIter0_planarAffine (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (k : ℕ) :
    lieAdvectIter0 M t (fun _ ↦ planarLift x) k (fun v ↦ ⟪u, pos2 v⟫ + c) =
      fun v ↦ ⟪u, pos2 v⟫ + (c - (k : ℝ) * t * ⟪u, x⟫) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lieAdvectIter0_succ, ih, lieDeriv0_planarAffine M hE pos2 hpos harea x u]
    ext v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
end LieAdvection

section BenchmarkTorusAdvection
/-- Gaussian potential `ψ(p) = exp(-‖p - p₂‖²)` for the advected torus vortex. -/
def torusAdvectPotential (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖p - torusVortexCenterNeg‖ ^ 2)
theorem torusAdvectPotential_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusAdvectPotential p = Real.exp (-‖p - torusVortexCenterNeg‖ ^ 2) := (rfl)
/-- Vorticial tangent vector field `Y(p) = -∇ψ(p) × n(p)` advected along `torusRotField`. -/
def torusAdvectField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 (-gradient torusAdvectPotential p) (torusNormal p)
theorem torusAdvectField_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusAdvectField p = cross3 (-gradient torusAdvectPotential p) (torusNormal p) := (rfl)
/-- Coordinate expansion of `-‖p - torusVortexCenterNeg‖ ^ 2`. -/
theorem neg_norm_sq_sub_torusVortexCenterNeg (p : EuclideanSpace ℝ (Fin 3)) :
    -‖p - torusVortexCenterNeg‖ ^ 2 =
      -(p 0 + Real.sqrt 2 / 2) ^ 2 - (p 1 - Real.sqrt 2 / 2) ^ 2 - (p 2 - 1 / 2) ^ 2 := by
  rw [norm_sq_sub_eq_coord, torusVortexCenterNeg_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Explicit closed-form Euclidean gradient `∇ψ(p) = (-2 exp(-‖p - p₂‖²)) • (p - p₂)`. -/
theorem gradient_torusAdvectPotential (p : EuclideanSpace ℝ (Fin 3)) :
    gradient torusAdvectPotential p =
      (-2 * torusAdvectPotential p) • (p - torusVortexCenterNeg) := by
  apply HasGradientAt.gradient
  have hg := HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - torusVortexCenterNeg‖ ^ 2)
    ((hasDerivAt_id (‖p - torusVortexCenterNeg‖ ^ 2)).neg).exp
    (TauCeti.hasGradientAt_norm_sq_sub torusVortexCenterNeg p)
  change HasGradientAt torusAdvectPotential _ p at hg
  convert hg using 1; rw [smul_smul, torusAdvectPotential_def]; congr 1
  simp only [Pi.neg_apply, id_eq]; ring
/-- `torusAdvectField` is tangent to the benchmark torus (`⟪n(p), Y(p)⟫ = 0`). -/
theorem inner_torusNormal_torusAdvectField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusNormal p, torusAdvectField p⟫ = 0 := inner_cross3_right _ _
end BenchmarkTorusAdvection

end Papers.arxiv_2401_15436
