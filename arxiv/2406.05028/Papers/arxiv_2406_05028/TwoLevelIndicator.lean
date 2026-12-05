module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.SpatialDiscrete

import all Papers.arxiv_2406_05028.SpatialDiscrete
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-Level Spatial Error Indicators and Shape-Regular Hierarchical Error Bound

This module formalizes functional-driven samplewise Galerkin approximations, fine-mesh midpoint
hat basis functions, two-level spatial error indicators, single-midpoint efficiency bounds, and
the 2D shape-regular two-level hierarchical reliability bound of Sections 3.3, 4.1, and 5.3 of
Bespalov, Praetorius, Round, and Savinov (`arXiv:2406.05028`, `goascfem_revised.tex`, lines
753–797, 865–876, and 1545–1552).

## Main declarations

* `ParamEllipticProblem.samplewiseGalerkinOf`, `ParamEllipticProblem.enhancedSamplewiseGalerkinOf`,
  `ParamEllipticProblem.twoLevel_galerkin_orthogonality_of`: functional-driven samplewise Galerkin
  approximations and two-level orthogonality.
* `fineMidpointHat`, `ParamEllipticProblem.localSpatialIndicatorOf`,
  `ParamEllipticProblem.spatialIndicatorOf`, `ParamEllipticProblem.localSpatialIndicator`,
  `ParamEllipticProblem.spatialIndicator`: midpoint hat basis and two-level spatial indicators.
* `twoLevelMeshConst`, `ParamEllipticProblem.norm_enhanced_sub_samplewiseGalerkinOf_le`,
  `ParamEllipticProblem.norm_enhancedSamplewiseGalerkin_sub_le`,
  `ParamEllipticProblem.localSpatialIndicatorOf_le`: 2D shape-regular two-level error bounds.

## Source correspondence

* `goascfem_revised.tex`, §3.3 (`\label{sec:error:estimation}`, lines 753–797), §4.1
  (`\label{sec:goal:error:estimation}`, lines 840–889), and §5.3 (`\label{sec:modifications:nl}`,
  lines 1545–1552): `\eqref{eq:sample:fem:dual}`, `\eqref{eq:2level:local:indicator}`,
  `\eqref{eq:2level:indicator}`, `\eqref{eq:2level:local:indicator:dual}`,
  `\eqref{eq:2level:indicator:dual}`, `\eqref{eq:2level:local:indicator:dual:nl}`, and the
  samplewise bounds underlying `\eqref{eq:err:indicators}` and `\eqref{eq:err:indicators:dual}`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Functional-Driven Samplewise Discrete Galerkin Approximations -/

section FunctionalSamplewiseGalerkin

private lemma completeSpace_feSpace {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
    (T_b : SimplicialMesh2D D) : CompleteSpace (feSpace T_b) :=
  (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe

namespace ParamEllipticProblem

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
  (hybar : P.IsSampleAdmissible ybar)

/-- Samplewise Galerkin solution `w_{\bullet\bar{y}} \in X_\bullet` for functional `\ell`. -/
def samplewiseGalerkinOf (ℓ : StrongDual ℝ (DirichletH10 D)) : feSpace T_b :=
  have : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  (P.isCoercive_samplewiseBilin ybar hybar).galerkinSolution (feSpace T_b) ℓ
theorem samplewiseGalerkinOf_def (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.samplewiseGalerkinOf T_b ybar hybar ℓ =
      (have : CompleteSpace (feSpace T_b) :=
        (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
      (P.isCoercive_samplewiseBilin ybar hybar).galerkinSolution (feSpace T_b) ℓ) := by rfl
theorem samplewiseBilin_samplewiseGalerkinOf_eq (ℓ : StrongDual ℝ (DirichletH10 D))
    {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar (P.samplewiseGalerkinOf T_b ybar hybar ℓ) v = ℓ v := by
  have := completeSpace_feSpace T_b
  exact (P.isCoercive_samplewiseBilin ybar hybar).apply_galerkinSolution_eq (feSpace T_b) ℓ hv
theorem samplewiseBilin_eq_samplewiseGalerkinOf_dual (ℓ : StrongDual ℝ (DirichletH10 D))
    {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar v (P.samplewiseGalerkinOf T_b ybar hybar ℓ) = ℓ v :=
  (P.samplewiseBilin_symm ybar hybar v _).trans
    (P.samplewiseBilin_samplewiseGalerkinOf_eq T_b ybar hybar ℓ hv)
theorem eq_samplewiseGalerkinOf (ℓ : StrongDual ℝ (DirichletH10 D)) {u : feSpace T_b}
    (hu : ∀ v ∈ feSpace T_b, P.samplewiseBilin ybar hybar u v = ℓ v) :
    u = P.samplewiseGalerkinOf T_b ybar hybar ℓ := by
  have := completeSpace_feSpace T_b
  exact (P.isCoercive_samplewiseBilin ybar hybar).eq_galerkinSolution (feSpace T_b) hu
theorem eq_samplewiseGalerkinOf_dual (ℓ : StrongDual ℝ (DirichletH10 D)) {z : feSpace T_b}
    (hz : ∀ v ∈ feSpace T_b, P.samplewiseBilin ybar hybar v z = ℓ v) :
    z = P.samplewiseGalerkinOf T_b ybar hybar ℓ :=
  P.eq_samplewiseGalerkinOf T_b ybar hybar ℓ fun v hv ↦
    (P.samplewiseBilin_symm ybar hybar _ v).trans (hz v hv)
theorem samplewiseGalerkin_eq_samplewiseGalerkinOf :
    P.samplewiseGalerkin T_b ybar hybar = P.samplewiseGalerkinOf T_b ybar hybar P.F :=
  (P.eq_samplewiseGalerkin T_b ybar hybar fun _ hv ↦
    P.samplewiseBilin_samplewiseGalerkinOf_eq T_b ybar hybar P.F hv).symm

/-- Uniformly refined samplewise Galerkin approximation `\widehat{w}_{\bullet\bar{y}}`. -/
def enhancedSamplewiseGalerkinOf (ℓ : StrongDual ℝ (DirichletH10 D)) :
    feSpace (uniformRefine T_b) := P.samplewiseGalerkinOf (uniformRefine T_b) ybar hybar ℓ
theorem enhancedSamplewiseGalerkinOf_def (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ =
      P.samplewiseGalerkinOf (uniformRefine T_b) ybar hybar ℓ := by rfl
theorem enhancedSamplewiseGalerkin_eq_of : P.enhancedSamplewiseGalerkin T_b ybar hybar =
    P.enhancedSamplewiseGalerkinOf T_b ybar hybar P.F := by
  have henh : P.enhancedSamplewiseGalerkin T_b ybar hybar =
      P.samplewiseGalerkin (uniformRefine T_b) ybar hybar := by rfl
  rw [henh, P.samplewiseGalerkin_eq_samplewiseGalerkinOf, enhancedSamplewiseGalerkinOf_def]
theorem twoLevel_galerkin_orthogonality_of (ℓ : StrongDual ℝ (DirichletH10 D))
    {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar ((P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ :
      DirichletH10 D) - P.samplewiseGalerkinOf T_b ybar hybar ℓ) v = 0 := by
  have hv_fine := feSpace_mono (isNVBRefinement_uniformRefine T_b) hv
  rw [enhancedSamplewiseGalerkinOf_def, map_sub, sub_apply,
    P.samplewiseBilin_samplewiseGalerkinOf_eq (uniformRefine T_b) ybar hybar ℓ hv_fine,
    P.samplewiseBilin_samplewiseGalerkinOf_eq T_b ybar hybar ℓ hv, sub_self]
theorem twoLevel_galerkin_orthogonality_of_dual (ℓ : StrongDual ℝ (DirichletH10 D))
    {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar v ((P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ :
      DirichletH10 D) - P.samplewiseGalerkinOf T_b ybar hybar ℓ) = 0 :=
  (P.samplewiseBilin_symm ybar hybar v _).trans
    (P.twoLevel_galerkin_orthogonality_of T_b ybar hybar ℓ hv)

end ParamEllipticProblem
end FunctionalSamplewiseGalerkin

/-! ### 2. Fine Midpoint Hat Basis and Two-Level Spatial Error Indicators -/

section TwoLevelIndicators

/-- Fine-mesh hat basis function `\widehat{\varphi}_{\bullet,\xi} \in H^1_0(D)` at midpoint
`\xi`. -/
def fineMidpointHat {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : newInteriorVertices T_b) :
    DirichletH10 D := hatBasis (uniformRefine T_b)
  ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩
theorem fineMidpointHat_def {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) : fineMidpointHat T_b ξ = hatBasis (uniformRefine T_b)
      ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩ := by rfl
theorem fineMidpointHat_mem_detailSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) : fineMidpointHat T_b ξ ∈ detailSpace T_b := by
  rw [detailSpace_def, fineMidpointHat_def]; exact Submodule.subset_span ⟨ξ, rfl⟩
theorem fineMidpointHat_mem_feSpace_uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) : fineMidpointHat T_b ξ ∈ feSpace (uniformRefine T_b) :=
  detailSpace_le_feSpace_uniformRefine T_b (fineMidpointHat_mem_detailSpace T_b ξ)
theorem fineMidpointHat_ne_zero {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) : fineMidpointHat T_b ξ ≠ 0 := hatBasis_ne_zero _ _
theorem norm_fineMidpointHat_pos {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
    (T_b : SimplicialMesh2D D) (ξ : newInteriorVertices T_b) : 0 < ‖fineMidpointHat T_b ξ‖ :=
  norm_hatBasis_pos (uniformRefine T_b) _

namespace ParamEllipticProblem

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
  (hybar : P.IsSampleAdmissible ybar)

/-- General local two-level spatial error indicator at `\xi \in \mathcal{N}_\bullet^+`. -/
def localSpatialIndicatorOf (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D)
    (ξ : newInteriorVertices T_b) : ℝ :=
  |ℓ (fineMidpointHat T_b ξ) - P.samplewiseBilin ybar hybar w_b (fineMidpointHat T_b ξ)| /
    ‖fineMidpointHat T_b ξ‖
theorem localSpatialIndicatorOf_def (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D)
    (ξ : newInteriorVertices T_b) : P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b ξ =
      |ℓ (fineMidpointHat T_b ξ) - P.samplewiseBilin ybar hybar w_b (fineMidpointHat T_b ξ)| /
        ‖fineMidpointHat T_b ξ‖ := by rfl
theorem localSpatialIndicatorOf_eq_dual (ℓ : StrongDual ℝ (DirichletH10 D))
    (z_b : DirichletH10 D) (ξ : newInteriorVertices T_b) :
    P.localSpatialIndicatorOf T_b ybar hybar ℓ z_b ξ =
      |ℓ (fineMidpointHat T_b ξ) - P.samplewiseBilin ybar hybar (fineMidpointHat T_b ξ) z_b| /
        ‖fineMidpointHat T_b ξ‖ := by
  rw [localSpatialIndicatorOf_def, P.samplewiseBilin_symm ybar hybar z_b (fineMidpointHat T_b ξ)]
theorem localSpatialIndicatorOf_nonneg (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D)
    (ξ : newInteriorVertices T_b) : 0 ≤ P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b ξ :=
  div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- General samplewise two-level spatial error indicator `\mu_{\bullet\bar{y}}[\ell, w_\bullet]`. -/
def spatialIndicatorOf (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D) : ℝ :=
  Real.sqrt (∑ ξ : newInteriorVertices T_b,
    (P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b ξ) ^ 2)
theorem spatialIndicatorOf_def (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D) :
    P.spatialIndicatorOf T_b ybar hybar ℓ w_b = Real.sqrt (∑ ξ : newInteriorVertices T_b,
      (P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b ξ) ^ 2) := by rfl
theorem spatialIndicatorOf_nonneg (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D) :
    0 ≤ P.spatialIndicatorOf T_b ybar hybar ℓ w_b := Real.sqrt_nonneg _
theorem spatialIndicatorOf_sq (ℓ : StrongDual ℝ (DirichletH10 D)) (w_b : DirichletH10 D) :
    (P.spatialIndicatorOf T_b ybar hybar ℓ w_b) ^ 2 =
      ∑ ξ : newInteriorVertices T_b, (P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b ξ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Primal local two-level spatial error indicator `\mu_{\bullet\bar{y}}(\xi)`. -/
def localSpatialIndicator (ξ : newInteriorVertices T_b) : ℝ :=
  P.localSpatialIndicatorOf T_b ybar hybar P.F (P.samplewiseGalerkin T_b ybar hybar) ξ
theorem localSpatialIndicator_def (ξ : newInteriorVertices T_b) :
    P.localSpatialIndicator T_b ybar hybar ξ =
      P.localSpatialIndicatorOf T_b ybar hybar P.F (P.samplewiseGalerkin T_b ybar hybar) ξ := by rfl
theorem localSpatialIndicator_nonneg (ξ : newInteriorVertices T_b) :
    0 ≤ P.localSpatialIndicator T_b ybar hybar ξ :=
  P.localSpatialIndicatorOf_nonneg T_b ybar hybar P.F _ ξ

/-- Primal samplewise two-level spatial error indicator `\mu_{\bullet\bar{y}}`. -/
def spatialIndicator : ℝ :=
  P.spatialIndicatorOf T_b ybar hybar P.F (P.samplewiseGalerkin T_b ybar hybar)
theorem spatialIndicator_def : P.spatialIndicator T_b ybar hybar =
    P.spatialIndicatorOf T_b ybar hybar P.F (P.samplewiseGalerkin T_b ybar hybar) := by rfl
theorem spatialIndicator_nonneg : 0 ≤ P.spatialIndicator T_b ybar hybar :=
  P.spatialIndicatorOf_nonneg T_b ybar hybar P.F _
theorem spatialIndicator_sq : (P.spatialIndicator T_b ybar hybar) ^ 2 =
    ∑ ξ : newInteriorVertices T_b, (P.localSpatialIndicator T_b ybar hybar ξ) ^ 2 :=
  P.spatialIndicatorOf_sq T_b ybar hybar P.F _

/-- Single-midpoint efficiency bound `\mu_{\bullet\bar{y}}[\ell, w_{\bullet\bar{y}}](\xi) \le
a_{\max}\,\|\widehat{w}_{\bullet\bar{y}} - w_{\bullet\bar{y}}\|_X`. -/
theorem localSpatialIndicatorOf_le (ℓ : StrongDual ℝ (DirichletH10 D))
    (ξ : newInteriorVertices T_b) :
    P.localSpatialIndicatorOf T_b ybar hybar ℓ (P.samplewiseGalerkinOf T_b ybar hybar ℓ) ξ ≤
      P.aMax * ‖(P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ : DirichletH10 D) -
        P.samplewiseGalerkinOf T_b ybar hybar ℓ‖ := by
  have hφ_pos := norm_fineMidpointHat_pos T_b ξ
  have hφ_mem := fineMidpointHat_mem_feSpace_uniformRefine T_b ξ
  let err : DirichletH10 D := (P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ : DirichletH10 D) -
    P.samplewiseGalerkinOf T_b ybar hybar ℓ
  rw [localSpatialIndicatorOf_def, div_le_iff₀ hφ_pos,
    ← P.samplewiseBilin_samplewiseGalerkinOf_eq (uniformRefine T_b) ybar hybar ℓ hφ_mem,
    ← enhancedSamplewiseGalerkinOf_def, ← sub_apply, ← map_sub]
  have hop := ContinuousLinearMap.le_opNorm₂ (P.samplewiseBilin ybar hybar) err
    (fineMidpointHat T_b ξ)
  rw [Real.norm_eq_abs] at hop
  exact hop.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (P.norm_samplewiseBilin_le ybar hybar) (norm_nonneg err)) hφ_pos.le)
theorem localSpatialIndicator_le (ξ : newInteriorVertices T_b) :
    P.localSpatialIndicator T_b ybar hybar ξ ≤
      P.aMax * ‖(P.enhancedSamplewiseGalerkin T_b ybar hybar : DirichletH10 D) -
        P.samplewiseGalerkin T_b ybar hybar‖ := by
  rw [localSpatialIndicator_def, P.samplewiseGalerkin_eq_samplewiseGalerkinOf,
    P.enhancedSamplewiseGalerkin_eq_of]; exact P.localSpatialIndicatorOf_le T_b ybar hybar P.F ξ

end ParamEllipticProblem
end TwoLevelIndicators

/-! ### 3. Shape-Regular 2D Two-Level Hierarchical Error Bound -/

section TwoLevelReliabilityBound

open FiniteElement Geometry.SimplicialComplex

private lemma mem_closedInterior_of_mem_triVertices {U : Affine.Triangle ℝ Euc2} {z : Euc2}
    (hz : z ∈ triVertices U) : z ∈ U.closedInterior := by
  rw [← convexHull_triVertices]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hz)
private lemma affineMap_midpoint (A : Euc2 →ᵃ[ℝ] ℝ) (x y : Euc2) :
    A (midpoint ℝ x y) = (A x + A y) / 2 := by
  have h1 := inner_affineGrad_sub A x (midpoint ℝ x y); have h2 := inner_affineGrad_sub A x y
  have hsub : midpoint ℝ x y - x = (1 / 2 : ℝ) • (y - x) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [hsub, real_inner_smul_right, h2] at h1; linarith

private lemma volume_coord_square (c : Euc2) {h : ℝ} (hh : 0 ≤ h) :
    (volume : Measure Euc2) {x | x.ofLp 0 ∈ Icc (c.ofLp 0 - h) (c.ofLp 0 + h) ∧
      x.ofLp 1 ∈ Icc (c.ofLp 1 - h) (c.ofLp 1 + h)} = ENNReal.ofReal (4 * h ^ 2) := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦
    if i = 0 then Icc (c.ofLp 0 - h) (c.ofLp 0 + h) else Icc (c.ofLp 1 - h) (c.ofLp 1 + h)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : Euc2 | x.ofLp 0 ∈ Icc (c.ofLp 0 - h) (c.ofLp 0 + h) ∧
        x.ofLp 1 ∈ Icc (c.ofLp 1 - h) (c.ofLp 1 + h)} := by ext x; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect :=
    MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Real.volume_Icc]
  have hlen : ∀ a : ℝ, a + h - (a - h) = 2 * h := fun _ ↦ by ring
  rw [hlen, hlen, ← ENNReal.ofReal_mul (by positivity)]; exact congrArg ENNReal.ofReal (by ring)

private lemma diam_sq_le_sigma_sq_mul_volume_closedInterior {U : Affine.Triangle ℝ Euc2} {σ : ℝ}
    (hσ : IsShapeRegularSimplex U σ) :
    (diam U.closedInterior) ^ 2 ≤ σ ^ 2 * volume.real U.closedInterior := by
  let c := simplexIncenter U; let r := simplexInradius U; have hr_pos := simplexInradius_pos U
  have hsub : {x : Euc2 | x.ofLp 0 ∈ Icc (c.ofLp 0 - r / 2) (c.ofLp 0 + r / 2) ∧
      x.ofLp 1 ∈ Icc (c.ofLp 1 - r / 2) (c.ofLp 1 + r / 2)} ⊆ U.closedInterior :=
    Subset.trans (fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_pos.le,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(x - c).ofLp 0‖ ^ 2 + ‖(x - c).ofLp 1‖ ^ 2 ≤ r ^ 2
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2])
      (closedBall_simplexIncenter_subset_closedInterior U)
  have hfin : volume U.closedInterior < ⊤ := (isCompact_closedInterior U).measure_lt_top
  have hle := ENNReal.toReal_mono hfin.ne (measure_mono hsub)
  rw [volume_coord_square c (by positivity), show 4 * (r / 2) ^ 2 = r ^ 2 by ring,
    ENNReal.toReal_ofReal (sq_nonneg r)] at hle
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  exact ((sq_le_sq₀ diam_nonneg (by positivity)).mpr (isShapeRegularSimplex_iff.mp hσ)).trans
    ((mul_pow σ r 2).le.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg σ)))

private lemma volume_closedInterior_le_four_mul_diam_sq (U : Affine.Triangle ℝ Euc2) :
    volume.real U.closedInterior ≤ 4 * (diam U.closedInterior) ^ 2 := by
  let d := diam U.closedInterior; let p₀ := U.points 0; have hd_nn : 0 ≤ d := diam_nonneg
  have hsub : U.closedInterior ⊆ {x | x.ofLp 0 ∈ Icc (p₀.ofLp 0 - d) (p₀.ofLp 0 + d) ∧
      x.ofLp 1 ∈ Icc (p₀.ofLp 1 - d) (p₀.ofLp 1 + d)} := fun x hx ↦ by
    have hdist : ‖x - p₀‖ ≤ d := dist_eq_norm x p₀ ▸
      dist_le_diam_of_mem (isBounded_closedInterior U) hx (U.point_mem_closedInterior 0)
    have hc : ∀ i : Fin 2, |x.ofLp i - p₀.ofLp i| ≤ d := fun i ↦ by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - p₀) i).trans hdist
    have h0 := abs_sub_le_iff.mp (hc 0); have h1 := abs_sub_le_iff.mp (hc 1)
    exact ⟨⟨by linarith [h0.2], by linarith [h0.1]⟩, ⟨by linarith [h1.2], by linarith [h1.1]⟩⟩
  have hv := volume_coord_square p₀ hd_nn
  have hle := ENNReal.toReal_mono (hv ▸ ENNReal.ofReal_lt_top.ne) (measure_mono hsub)
  rwa [hv, ENNReal.toReal_ofReal (by positivity)] at hle

private def localAffineRep (T : Affine.Triangle ℝ Euc2) (f : Euc2 → ℝ) : Euc2 →ᵃ[ℝ] ℝ :=
  ∑ i : Fin 3, (f (T.points i)) • barycentricCoord T i
private lemma gradient_affineMap (A : Euc2 →ᵃ[ℝ] ℝ) (x : Euc2) :
    gradient (A : Euc2 → ℝ) x = affineGrad A := by
  have hfun : (A : Euc2 → ℝ) = fun y ↦ A 0 + innerSL ℝ (affineGrad A) y := by
    ext y; have h := inner_affineGrad_sub A 0 y; rw [sub_zero] at h
    simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
  have hfd : HasFDerivAt (A : Euc2 → ℝ) (innerSL ℝ (affineGrad A)) x := by
    rw [hfun]; exact (innerSL ℝ (affineGrad A)).hasFDerivAt.const_add (A 0)
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, innerSL_apply_apply]
private lemma eqOn_localAffineRep {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh)
    (q : lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1) :
    EqOn q.1 (localAffineRep T q.1) T.closedInterior := fun x hx ↦ by
  obtain ⟨p, hp, hqp⟩ := q.2.2 T hT; rw [← polyFunSubmodule_one_eqOn_simplex_nodal hp hqp hx]
  simp [localAffineRep, Fin.sum_univ_three, mul_comm]
private lemma setIntegral_piecewiseGrad_sq_closedInterior {D : Opens Euc2}
    (T_b : SimplicialMesh2D D) {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh)
    (q : lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1) :
    ∫ x in T.closedInterior, ‖piecewiseGrad q x‖ ^ 2 ∂volume =
      volume.real T.closedInterior * ‖affineGrad (localAffineRep T q.1)‖ ^ 2 := by
  have hloc : localPolyRep hT q = ⟨localAffineRep T q.1, affineMap_mem_polyFunSubmodule_one _⟩ :=
    localPolyRep_eq_of_eqOn hT (eqOn_localAffineRep T_b hT q)
  have hae_sq : (fun x ↦ ‖piecewiseGrad q x‖ ^ 2) =ᵐ[volume.restrict T.closedInterior]
      fun _ ↦ ‖affineGrad (localAffineRep T q.1)‖ ^ 2 := by
    filter_upwards [T_b.conforming.piecewiseGrad_ae_eq_on_closedInterior hT q] with x hx
    rw [hx, hloc]; change ‖gradient (localAffineRep T q.1 : Euc2 → ℝ) x‖ ^ 2 = _
    rw [gradient_affineMap]
  rw [integral_congr_ae hae_sq, setIntegral_const, smul_eq_mul]

private lemma card_nvbLeaves_uniformNVBTree_le (T : Affine.Triangle ℝ Euc2) :
    (nvbLeaves T uniformNVBTree).card ≤ 4 := by
  classical
  rw [uniformNVBTree_def, nvbLeaves_node, nvbLeaves_node, nvbLeaves_node, nvbLeaves_leaf,
    nvbLeaves_leaf, nvbLeaves_leaf, nvbLeaves_leaf]
  have hle : ∀ u v : Affine.Triangle ℝ Euc2, ({u} ∪ {v} : Finset _).card ≤ 2 := fun u v ↦
    (Finset.card_union_le {u} {v}).trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hle _ _) (hle _ _))
private lemma pair_subset_of_midpoint_mem_convexHull {T₀ : Affine.Triangle ℝ Euc2}
    {I : Finset Euc2} (hI : I ⊆ triVertices T₀) {a b : Euc2} (hab : a ≠ b)
    (ha : a ∈ triVertices T₀) (hb : b ∈ triVertices T₀)
    (hmid : midpoint ℝ a b ∈ convexHull ℝ (I : Set Euc2)) : a ∈ I ∧ b ∈ I := by
  have hmem_of : ∀ {u w : Euc2}, u ≠ w → u ∈ triVertices T₀ → w ∈ triVertices T₀ →
      midpoint ℝ u w ∈ convexHull ℝ (I : Set Euc2) → u ∈ I := fun huw hu hw hm ↦ by
    by_contra huI; obtain ⟨iu, rfl⟩ := mem_triVertices_iff.mp hu
    obtain ⟨iw, rfl⟩ := mem_triVertices_iff.mp hw
    have hiuw : iu ≠ iw := fun h ↦ huw (congrArg T₀.points h)
    have hzero : (I : Set Euc2) ⊆ {x : Euc2 | barycentricCoord T₀ iu x = 0} := by
      intro z hz; obtain ⟨iz, rfl⟩ := mem_triVertices_iff.mp (hI hz)
      simp [barycentricCoord_apply_vertex, (fun h : iz = iu ↦ huI (h ▸ hz)) |> Ne.symm]
    have hm0 : barycentricCoord T₀ iu (midpoint ℝ (T₀.points iu) (T₀.points iw)) = 0 :=
      convexHull_min hzero ((convex_singleton (0 : ℝ)).affine_preimage (barycentricCoord T₀ iu)) hm
    rw [affineMap_midpoint, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hm0
    simp only [↓reduceIte, hiuw] at hm0; norm_num at hm0
  exact ⟨hmem_of hab ha hb hmid, hmem_of hab.symm hb ha (midpoint_comm (R := ℝ) a b ▸ hmid)⟩

private lemma card_fine_cells_containing_midpoint_le {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) {S_fine : Finset (Affine.Triangle ℝ Euc2)}
    (hS_fine : ∀ U ∈ S_fine, U ∈ (uniformRefine T_b).mesh ∧ ξ.1 ∈ triVertices U) :
    S_fine.card ≤ 8 := by
  classical
  obtain ⟨e, he, hξe, hξ_nfr⟩ := (mem_newInteriorVertices_iff_exists_edge T_b).mp ξ.2
  obtain ⟨T₀, hT₀, heT₀, hcard⟩ := T_b.mem_edges_iff.mp he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have haT₀ := heT₀ (Finset.mem_insert_self a {b})
  have hbT₀ := heT₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hξ_mid : ξ.1 = midpoint ℝ a b := hξe.trans (edgeMidpoint_pair hab)
  have hξ_T₀ : ξ.1 ∈ T₀.closedInterior := by
    rw [hξ_mid, ← convexHull_triVertices]
    exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (Finset.mem_coe.mpr haT₀))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbT₀))
  have hface_of : ∀ {T : Affine.Triangle ℝ Euc2}, ({a, b} : Finset Euc2) ⊆ triVertices T →
      ∃ k : Fin 3, simplexFace T k = segment ℝ a b := fun {T} heT ↦ by
    obtain ⟨k, hk⟩ := edge_eq_facetEdge_of_subset_triVertices heT (Finset.card_pair hab)
    refine ⟨k, ?_⟩; rw [simplexFace_eq_segment T k, ← convexHull_pair (𝕜 := ℝ) (facetVerts T k).1
      (facetVerts T k).2, ← convexHull_pair (𝕜 := ℝ) a b]
    exact congrArg (convexHull ℝ) (by
      simpa only [facetEdge_def, Finset.coe_insert, Finset.coe_singleton] using
        congrArg (fun s : Finset Euc2 ↦ (s : Set Euc2)) hk)
  obtain ⟨k₀, hk₀⟩ := hface_of heT₀; have hξ_seg : ξ.1 ∈ segment ℝ a b := hξ_mid ▸
    midpoint_mem_segment a b
  have hp₀ : (T₀, k₀) ∈ interiorMeshFacets (D : Set Euc2) T_b.mesh :=
    mem_interiorMeshFacets_iff.mpr ⟨hT₀, fun hfr ↦ hξ_nfr (hfr (hk₀.symm ▸ hξ_seg))⟩
  let q₀ := T_b.conforming.interiorPartner (T₀, k₀)
  let S_coarse := T_b.mesh.filter fun T ↦ ξ.1 ∈ T.closedInterior
  have hS_sub : S_coarse ⊆ {T₀, q₀.1} := fun T hTS ↦ by
    obtain ⟨hT, hξT⟩ := Finset.mem_filter.mp hTS
    obtain ⟨haI, hbI⟩ := pair_subset_of_midpoint_mem_convexHull Finset.inter_subset_left hab haT₀
      hbT₀ (hξ_mid ▸ vertexMatching_triVertices T_b hT₀ hT ⟨hξ_T₀, hξT⟩)
    have heT : ({a, b} : Finset Euc2) ⊆ triVertices T := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_inter.mp haI).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hbI).2⟩
    obtain ⟨k, hk⟩ := hface_of heT; by_cases hTT₀ : T = T₀
    · exact hTT₀ ▸ Finset.mem_insert_self T₀ {q₀.1}
    · have hp_int : (T, k) ∈ interiorMeshFacets (D : Set Euc2) T_b.mesh :=
        mem_interiorMeshFacets_iff.mpr ⟨hT, fun hfr ↦ hξ_nfr (hfr (hk.symm ▸ hξ_seg))⟩
      have heq_q₀ : (T, k) = q₀ := (T_b.conforming.existsUnique_interiorPartner hp₀).unique
        ⟨hp_int, hk₀.trans hk.symm, simplexOutwardNormal_eq_neg_of_simplexFace_eq
          (T_b.conforming.disjoint_interior hT hT₀ hTT₀) (hk.trans hk₀.symm)⟩
        (T_b.conforming.interiorPartner_spec hp₀)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.fst heq_q₀)))
  have hS_card : S_coarse.card ≤ 2 := (Finset.card_le_card hS_sub).trans Finset.card_le_two
  have hfine_sub : S_fine ⊆ S_coarse.biUnion fun T ↦ nvbLeaves T uniformNVBTree := fun U hUS ↦ by
    obtain ⟨hU, hξU⟩ := hS_fine U hUS; obtain ⟨T, hT, hUT⟩ := (mem_uniformRefine_mesh_iff T_b).mp hU
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr
      ⟨hT, closedInterior_subset_of_mem_nvbLeaves hUT (mem_closedInterior_of_mem_triVertices hξU)⟩,
      hUT⟩
  have hc1 := ((Finset.card_le_card hfine_sub).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun T _ ↦ card_nvbLeaves_uniformNVBTree_le T)
  rw [Finset.sum_const, smul_eq_mul] at hc1; omega

private lemma norm_fineMidpointHat_sq_le {D : Opens Euc2}
    [Fact (Bornology.IsBounded (D : Set Euc2))] (T_b : SimplicialMesh2D D)
    (ξ : newInteriorVertices T_b) :
    ‖fineMidpointHat T_b ξ‖ ^ 2 ≤ 32 * (uniformRefine T_b).σ ^ 2 := by
  classical
  let T_hat := uniformRefine T_b
  have hσ_pos : 0 < T_hat.σ := by linarith [T_hat.conforming.two_le_σ]
  let ζ : T_hat.interiorVertices :=
    ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩
  let q_ξ := hatLagrange T_hat ζ.1 ζ.2; have hq0 := hatLagrange_frontier T_hat ζ.2
  let cellInt (U : Affine.Triangle ℝ Euc2) := ∫ x in U.closedInterior, ‖piecewiseGrad q_ξ x‖ ^ 2
  have hhat : fineMidpointHat T_b ξ = lagrangeToDirichletH10 T_hat q_ξ hq0 := by
    rw [fineMidpointHat_def, ← feBasis_apply T_hat ζ,
      ← lagrangeToDirichletH10_feEval T_hat (feBasis T_hat ζ)]; simp only [q_ξ, feEval_hatBasis]
  have hint_D : IntegrableOn (fun x ↦ ‖piecewiseGrad q_ξ x‖ ^ 2) (D : Set Euc2) volume :=
    (memLp_piecewiseGrad T_hat.conforming q_ξ).norm.integrable_sq
  rw [hhat, norm_lagrangeToDirichletH10_sq T_hat q_ξ hq0,
    T_hat.conforming.setIntegral_eq_sum_closedInterior hint_D]
  let S_fine := T_hat.mesh.filter fun U ↦ ξ.1 ∈ triVertices U
  have hq_pt : ∀ {U} (_ : U ∈ T_hat.mesh) (i : Fin 3),
      q_ξ.1 (U.points i) = if U.points i = ξ.1 then 1 else 0 := fun {U} hU i ↦ by
    have hv : U.points i ∈ T_hat.toSimplicialComplex.vertices := by
      rw [T_hat.toSimplicialComplex_vertices, Finset.mem_coe]
      exact T_hat.mem_vertices_iff.mpr ⟨_, hU, mem_triVertices_iff.mpr ⟨i, rfl⟩⟩
    rw [hatLagrange_apply T_hat ζ.2]; split_ifs with h
    · exact h ▸ T_hat.toSimplicialComplex.nodalP1Basis_self_of_mem_vertices (h ▸ hv)
    · exact T_hat.toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hv h
  have hcell_zero : ∀ U ∈ T_hat.mesh, U ∉ S_fine → cellInt U = 0 := fun U hU hnot ↦ by
    have hξU : ξ.1 ∉ triVertices U := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hU, h⟩)
    dsimp only [cellInt]; rw [setIntegral_piecewiseGrad_sq_closedInterior T_hat hU q_ξ]
    have hrep0 : localAffineRep U q_ξ.1 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hq_pt hU i, ite_eq_right_iff.mpr fun h ↦ (hξU (mem_triVertices_iff.mpr ⟨i, h⟩)).elim,
        zero_smul]
    simp [hrep0]
  have hcell_bd : ∀ U ∈ S_fine, cellInt U ≤ 4 * T_hat.σ ^ 2 := fun U hUS ↦ by
    obtain ⟨hU, hξU⟩ := Finset.mem_filter.mp hUS; obtain ⟨j, hj⟩ := mem_triVertices_iff.mp hξU
    dsimp only [cellInt]; rw [setIntegral_piecewiseGrad_sq_closedInterior T_hat hU q_ξ]
    have hrep_j : localAffineRep U q_ξ.1 = barycentricCoord U j := by
      dsimp only [localAffineRep]; rw [Finset.sum_eq_single j]
      · rw [hq_pt hU j, ite_eq_left_iff.mpr fun h ↦ (h hj).elim, one_smul]
      · intro i _ hij; rw [hq_pt hU i, ite_eq_right_iff.mpr fun h ↦
          (hij (U.independent.injective (h.trans hj.symm))).elim, zero_smul]
      · exact fun hnot ↦ (hnot (Finset.mem_univ j)).elim
    have hd_pos := diam_closedInterior_pos U; have halt_pos := simplexAltitude_pos U j
    have hgrad_le : ‖affineGrad (barycentricCoord U j)‖ ≤ T_hat.σ / diam U.closedInterior := by
      rw [show ‖affineGrad (barycentricCoord U j)‖ = (simplexAltitude U j)⁻¹ by
        rw [simplexAltitude_def, inv_inv],
        inv_le_comm₀ halt_pos (div_pos hσ_pos hd_pos), inv_div, div_le_iff₀ hσ_pos, mul_comm]
      exact diam_le_mul_simplexAltitude_of_isShapeRegularSimplex
        (T_hat.conforming.isShapeRegularSimplex hU) j
    rw [hrep_j]; exact (mul_le_mul (volume_closedInterior_le_four_mul_diam_sq U)
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hgrad_le) (sq_nonneg _)
      (by positivity)).trans_eq (by have := hd_pos.ne'; field_simp)
  change (∑ U ∈ T_hat.mesh, cellInt U) ≤ 32 * T_hat.σ ^ 2
  rw [← Finset.sum_subset (Finset.filter_subset _ T_hat.mesh) hcell_zero]
  have hcard8 := card_fine_cells_containing_midpoint_le T_b ξ fun _ hU ↦ Finset.mem_filter.mp hU
  refine (Finset.sum_le_sum hcell_bd).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (show (S_fine.card : ℝ) ≤ 8 by exact_mod_cast hcard8)
    (show 0 ≤ 4 * T_hat.σ ^ 2 by positivity)]

private lemma sum_detail_coeff_sq_le {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
    (T_b : SimplicialMesh2D D) (w : feSpace (uniformRefine T_b)) (v : feSpace T_b)
    (hv_vert : ∀ η ∈ T_b.vertices,
      (feEval T_b v : Euc2 → ℝ) η = (feEval (uniformRefine T_b) w : Euc2 → ℝ) η) :
    (∑ ξ : newInteriorVertices T_b,
      ((feEval (uniformRefine T_b) w : Euc2 → ℝ) ξ.1 - (feEval T_b v : Euc2 → ℝ) ξ.1) ^ 2) ≤
      3 * (uniformRefine T_b).σ ^ 2 * ‖(w : DirichletH10 D)‖ ^ 2 := by
  classical
  let T_hat := uniformRefine T_b; let w_eval := feEval T_hat w; let v_eval := feEval T_b v
  let cellInt (U : Affine.Triangle ℝ Euc2) := ∫ x in U.closedInterior, ‖piecewiseGrad w_eval x‖ ^ 2
  have hint_D : IntegrableOn (fun x ↦ ‖piecewiseGrad w_eval x‖ ^ 2) (D : Set Euc2) volume :=
    (memLp_piecewiseGrad T_hat.conforming w_eval).norm.integrable_sq
  have hint_cl := (integrableOn_congr_set_ae T_b.conforming.ae_eq_closure).mp hint_D
  have hex_edge : ∀ ξ : newInteriorVertices T_b,
      ∃ p : Finset Euc2 × Affine.Triangle ℝ Euc2, p.2 ∈ T_b.mesh ∧ p.1 ⊆ triVertices p.2 ∧
        p.1.card = 2 ∧ ξ.1 = edgeMidpoint p.1 := fun ξ ↦ by
    obtain ⟨e, he, hξe, _⟩ := (mem_newInteriorVertices_iff_exists_edge T_b).mp ξ.2
    obtain ⟨T, hT, heT, hcard⟩ := T_b.mem_edges_iff.mp he; exact ⟨(e, T), hT, heT, hcard, hξe⟩
  let chosen := fun ξ : newInteriorVertices T_b ↦ (hex_edge ξ).choose
  have hcspec : ∀ ξ : newInteriorVertices T_b, (chosen ξ).2 ∈ T_b.mesh ∧
      (chosen ξ).1 ⊆ triVertices (chosen ξ).2 ∧ (chosen ξ).1.card = 2 ∧
      ξ.1 = edgeMidpoint (chosen ξ).1 := fun ξ ↦ (hex_edge ξ).choose_spec
  have hcoeff_bd : ∀ ξ : newInteriorVertices T_b,
      (w_eval.1 ξ.1 - v_eval.1 ξ.1) ^ 2 ≤ T_hat.σ ^ 2 * cellInt (chosen ξ).2 := fun ξ ↦ by
    obtain ⟨hT, heT, hcard, hξe⟩ := hcspec ξ
    obtain ⟨a, b, hab, he_ab⟩ := Finset.card_eq_two.mp hcard
    have hab_sub : ({a, b} : Finset Euc2) ⊆ triVertices (chosen ξ).2 := he_ab ▸ heT
    have ha_v := hab_sub (Finset.mem_insert_self a {b})
    have hb_v := hab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hξ_mid : ξ.1 = midpoint ℝ a b := by rw [hξe, he_ab, edgeMidpoint_pair hab]
    have hξ_cl : ξ.1 ∈ (chosen ξ).2.closedInterior := by
      rw [hξ_mid, ← convexHull_triVertices]
      exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha_v))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb_v))
    have hv_aff := eqOn_localAffineRep T_b hT v_eval
    have hv_mid : v_eval.1 ξ.1 = (w_eval.1 a + w_eval.1 b) / 2 := by
      rw [hv_aff hξ_cl, hξ_mid, affineMap_midpoint, ← hv_aff (mem_closedInterior_of_mem_triVertices
        ha_v), ← hv_aff (mem_closedInterior_of_mem_triVertices hb_v),
        hv_vert a (T_b.mem_vertices_iff.mpr ⟨(chosen ξ).2, hT, ha_v⟩),
        hv_vert b (T_b.mem_vertices_iff.mpr ⟨(chosen ξ).2, hT, hb_v⟩)]
    obtain ⟨U₁, hU₁, U₂, hU₂, haU₁, hmU₁, hmU₂, hbU₂⟩ :=
      exists_uniformRefine_edge_children (chosen ξ).2 hab hab_sub
    have hsub_leaf : ∀ {U : Affine.Triangle ℝ Euc2} {z : Euc2},
        U ∈ nvbLeaves (chosen ξ).2 uniformNVBTree → z ∈ triVertices U →
        midpoint ℝ a b ∈ triVertices U →
        (w_eval.1 ξ.1 - w_eval.1 z) ^ 2 ≤ T_hat.σ ^ 2 * cellInt (chosen ξ).2 :=
      fun {U z} hU_l hzU hmU ↦ by
        have hU_m : U ∈ T_hat.mesh := (mem_uniformRefine_mesh_iff T_b).mpr ⟨(chosen ξ).2, hT, hU_l⟩
        have hz_cl := mem_closedInterior_of_mem_triVertices hzU
        have hm_cl : ξ.1 ∈ U.closedInterior := hξ_mid ▸ mem_closedInterior_of_mem_triVertices hmU
        have hw_aff := eqOn_localAffineRep T_hat hU_m w_eval
        let g := affineGrad (localAffineRep U w_eval.1)
        have hdiff : |w_eval.1 ξ.1 - w_eval.1 z| ≤ diam U.closedInterior * ‖g‖ := by
          rw [hw_aff hm_cl, hw_aff hz_cl, ← inner_affineGrad_sub]
          exact (abs_real_inner_le_norm g (ξ.1 - z)).trans <| by
            rw [← dist_eq_norm, mul_comm]; exact mul_le_mul_of_nonneg_right
              (dist_le_diam_of_mem (isBounded_closedInterior U) hm_cl hz_cl) (norm_nonneg g)
        have hsq : (w_eval.1 ξ.1 - w_eval.1 z) ^ 2 ≤ (diam U.closedInterior) ^ 2 * ‖g‖ ^ 2 :=
          by simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
        have hint_mono : cellInt U ≤ cellInt (chosen ξ).2 := setIntegral_mono_set
          (hint_cl.mono_set (T_b.conforming.closedInterior_subset_closure hT))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (closedInterior_subset_of_mem_nvbLeaves hU_l))
        exact (hsq.trans <| mul_le_mul_of_nonneg_right
          (diam_sq_le_sigma_sq_mul_volume_closedInterior
            (T_hat.conforming.isShapeRegularSimplex hU_m)) (sq_nonneg _)).trans <| by
          rw [mul_assoc, ← setIntegral_piecewiseGrad_sq_closedInterior T_hat hU_m w_eval]
          exact mul_le_mul_of_nonneg_left hint_mono (sq_nonneg _)
    have hbd_a := hsub_leaf hU₁ haU₁ hmU₁; have hbd_b := hsub_leaf hU₂ hbU₂ hmU₂
    have h0 : 0 ≤ ((w_eval.1 ξ.1 - w_eval.1 a) - (w_eval.1 ξ.1 - w_eval.1 b)) ^ 2 := sq_nonneg _
    rw [hv_mid]; linarith
  have hfiber : ∀ T ∈ T_b.mesh,
      (Finset.univ.filter fun ξ : newInteriorVertices T_b ↦ (chosen ξ).2 = T).card ≤ 3 :=
    fun T _ ↦ (Finset.card_le_card_of_injOn (fun ξ ↦ (chosen ξ).1)
      (fun ξ hξ ↦ Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp hξ).2 ▸ (hcspec ξ).2.1, (hcspec ξ).2.2.1⟩)
      (fun ξ₁ _ ξ₂ _ heq ↦ Subtype.ext <| (hcspec ξ₁).2.2.2.trans
        ((congrArg edgeMidpoint heq).trans (hcspec ξ₂).2.2.2.symm))
      ).trans_eq (by rw [Finset.card_powersetCard, card_triVertices T]; decide)
  have hnorm_w : ∑ T ∈ T_b.mesh, cellInt T = ‖(w : DirichletH10 D)‖ ^ 2 := by
    dsimp only [cellInt]; rw [← T_b.conforming.setIntegral_eq_sum_closedInterior hint_D,
      ← lagrangeToDirichletH10_feEval T_hat w,
      norm_lagrangeToDirichletH10_sq T_hat w_eval (feEval_frontier T_hat w)]
  calc (∑ ξ : newInteriorVertices T_b, (w_eval.1 ξ.1 - v_eval.1 ξ.1) ^ 2)
      ≤ ∑ T ∈ T_b.mesh, ∑ _ξ ∈ Finset.univ.filter (fun ξ ↦ (chosen ξ).2 = T),
          T_hat.σ ^ 2 * cellInt T := by
        refine (Finset.sum_le_sum fun ξ _ ↦ hcoeff_bd ξ).trans_eq ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ ↦ (chosen ξ).2) fun ξ _ ↦ (hcspec ξ).1]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hξ ↦ by
          rw [(Finset.mem_filter.mp hξ).2]
    _ ≤ ∑ T ∈ T_b.mesh, 3 * (T_hat.σ ^ 2 * cellInt T) := Finset.sum_le_sum fun T hT ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hfiber T hT) (mul_nonneg (sq_nonneg _)
            (setIntegral_nonneg (isClosed_closedInterior T).measurableSet fun _ _ ↦ sq_nonneg _))
    _ = 3 * T_hat.σ ^ 2 * ‖(w : DirichletH10 D)‖ ^ 2 := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [hnorm_w]

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

/-- Explicit shape-regularity constant `\sqrt{384}\,\widehat{\sigma}_\bullet^2` governing the 2D
two-level hierarchical error bound on `uniformRefine T_b`. -/
def twoLevelMeshConst {D : Opens Euc2} (T_b : SimplicialMesh2D D) : ℝ :=
  Real.sqrt 384 * (uniformRefine T_b).σ ^ 2
theorem twoLevelMeshConst_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    twoLevelMeshConst T_b = Real.sqrt 384 * (uniformRefine T_b).σ ^ 2 := by rfl
theorem twoLevelMeshConst_pos {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    0 < twoLevelMeshConst T_b := by
  rw [twoLevelMeshConst_def]
  have hσ : 0 < (uniformRefine T_b).σ := by linarith [(uniformRefine T_b).conforming.two_le_σ]
  positivity

namespace ParamEllipticProblem

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
  (hybar : P.IsSampleAdmissible ybar)

/-- **Shape-Regular 2D Two-Level Hierarchical Error Bound**: For every bounded linear functional
`\ell \in H^{-1}(D)` and sample-admissible `\bar{y} \in \Gamma`,
`\|\widehat{w}_{\bullet\bar{y}} - w_{\bullet\bar{y}}\|_X \le
(\sqrt{384}\,\widehat{\sigma}_\bullet^2 / a_{\min})\,
\mu_{\bullet\bar{y}}[\ell, w_{\bullet\bar{y}}]`. -/
theorem norm_enhanced_sub_samplewiseGalerkinOf_le (ℓ : StrongDual ℝ (DirichletH10 D)) :
    ‖(P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ : DirichletH10 D) -
        (P.samplewiseGalerkinOf T_b ybar hybar ℓ : DirichletH10 D)‖ ≤
      (Real.sqrt 384 * (uniformRefine T_b).σ ^ 2 / P.aMin) *
        P.spatialIndicatorOf T_b ybar hybar ℓ (P.samplewiseGalerkinOf T_b ybar hybar ℓ) := by
  classical
  let w_b := P.samplewiseGalerkinOf T_b ybar hybar ℓ
  let w_hat := P.enhancedSamplewiseGalerkinOf T_b ybar hybar ℓ
  let e_fine : feSpace (uniformRefine T_b) :=
    w_hat - ⟨w_b.1, feSpace_mono (isNVBRefinement_uniformRefine T_b) w_b.2⟩
  let e : DirichletH10 D := (e_fine : DirichletH10 D)
  let C₀ := Real.sqrt 384 * (uniformRefine T_b).σ ^ 2
  let μ_loc := P.localSpatialIndicatorOf T_b ybar hybar ℓ w_b
  let μ_glob := P.spatialIndicatorOf T_b ybar hybar ℓ w_b
  have he_eq : e = (w_hat : DirichletH10 D) - (w_b : DirichletH10 D) := rfl
  change ‖(w_hat : DirichletH10 D) - (w_b : DirichletH10 D)‖ ≤ (C₀ / P.aMin) * μ_glob
  rw [← he_eq]; have haMin_pos := P.aMin_pos
  have hσ_pos : 0 < (uniformRefine T_b).σ := by linarith [(uniformRefine T_b).conforming.two_le_σ]
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hμ_nn : 0 ≤ μ_glob := P.spatialIndicatorOf_nonneg T_b ybar hybar ℓ w_b
  by_cases he0 : ‖e‖ = 0
  · rw [he0]; positivity
  have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
  obtain ⟨v, hv_vert, he_decomp⟩ := exists_twoLevel_nodal_decomp T_b e_fine
  let c : newInteriorVertices T_b → ℝ := fun ξ ↦
    (feEval (uniformRefine T_b) e_fine : Euc2 → ℝ) ξ.1 - (feEval T_b v : Euc2 → ℝ) ξ.1
  have he_sum : e = (v : DirichletH10 D) +
      ∑ ξ : newInteriorVertices T_b, c ξ • fineMidpointHat T_b ξ :=
    he_decomp.trans (congrArg _ (Finset.sum_congr rfl fun ξ _ ↦ by rw [fineMidpointHat_def]))
  have hbilin_orth : P.samplewiseBilin ybar hybar e v = 0 :=
    P.twoLevel_galerkin_orthogonality_of T_b ybar hybar ℓ v.2
  have hbilin_hat : ∀ ξ : newInteriorVertices T_b,
      |P.samplewiseBilin ybar hybar e (fineMidpointHat T_b ξ)| =
        μ_loc ξ * ‖fineMidpointHat T_b ξ‖ := fun ξ ↦ by
    have hφ_mem := fineMidpointHat_mem_feSpace_uniformRefine T_b ξ
    dsimp only [μ_loc]; rw [he_eq, map_sub, sub_apply,
      show w_hat = P.samplewiseGalerkinOf (uniformRefine T_b) ybar hybar ℓ from
        enhancedSamplewiseGalerkinOf_def P T_b ybar hybar ℓ,
      P.samplewiseBilin_samplewiseGalerkinOf_eq (uniformRefine T_b) ybar hybar ℓ hφ_mem,
      localSpatialIndicatorOf_def, div_mul_cancel₀ _ (norm_fineMidpointHat_pos T_b ξ).ne']
  have hbilin_le : P.samplewiseBilin ybar hybar e e ≤
      ∑ ξ : newInteriorVertices T_b, (|c ξ| * ‖fineMidpointHat T_b ξ‖) * μ_loc ξ := by
    conv_lhs => arg 2; rw [he_sum]
    rw [map_add, hbilin_orth, zero_add, map_sum]
    refine (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans (le_of_eq <|
      Finset.sum_congr rfl fun ξ _ ↦ ?_)
    rw [map_smul, smul_eq_mul, abs_mul, hbilin_hat ξ]; ring
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ξ : newInteriorVertices T_b ↦ |c ξ| * ‖fineMidpointHat T_b ξ‖) μ_loc
  change _ ≤ _ * μ_glob at hcs
  have hsum_a_sq : (∑ ξ : newInteriorVertices T_b, (|c ξ| * ‖fineMidpointHat T_b ξ‖) ^ 2) ≤
      (C₀ * ‖e‖) ^ 2 := by
    have h1 : (∑ ξ : newInteriorVertices T_b, (|c ξ| * ‖fineMidpointHat T_b ξ‖) ^ 2) ≤
        (∑ ξ : newInteriorVertices T_b, c ξ ^ 2) * (32 * (uniformRefine T_b).σ ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ξ _ ↦ ?_; rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (norm_fineMidpointHat_sq_le T_b ξ) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right (sum_detail_coeff_sq_le T_b e_fine v hv_vert)
      (show 0 ≤ 32 * (uniformRefine T_b).σ ^ 2 by positivity)
    have h3 : (C₀ * ‖e‖) ^ 2 = 384 * (uniformRefine T_b).σ ^ 4 * ‖e‖ ^ 2 := by
      dsimp only [C₀]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have h2' : (3 * (uniformRefine T_b).σ ^ 2 * ‖e‖ ^ 2) * (32 * (uniformRefine T_b).σ ^ 2) =
        96 * (uniformRefine T_b).σ ^ 4 * ‖e‖ ^ 2 := by ring
    have hnn : 0 ≤ (uniformRefine T_b).σ ^ 4 * ‖e‖ ^ 2 := by positivity
    linarith
  have hsqrt_a : Real.sqrt (∑ ξ : newInteriorVertices T_b, (|c ξ| * ‖fineMidpointHat T_b ξ‖) ^ 2) ≤
      C₀ * ‖e‖ := by
    rw [← Real.sqrt_sq (mul_nonneg hC₀_nn (norm_nonneg e))]; exact Real.sqrt_le_sqrt hsum_a_sq
  have hcoerc := (P.mul_norm_sq_le_samplewiseBilin_self ybar hybar e).trans <| hbilin_le.trans <|
    hcs.trans (mul_le_mul_of_nonneg_right hsqrt_a hμ_nn)
  have hmul : P.aMin * ‖e‖ ≤ C₀ * μ_glob :=
    le_of_mul_le_mul_right (calc (P.aMin * ‖e‖) * ‖e‖ = P.aMin * ‖e‖ ^ 2 := by ring
      _ ≤ (C₀ * ‖e‖) * μ_glob := hcoerc
      _ = (C₀ * μ_glob) * ‖e‖ := by ring) he_pos
  rwa [div_mul_eq_mul_div, le_div_iff₀ haMin_pos, mul_comm]

/-- Primal specialization of the 2D shape-regular two-level hierarchical error bound. -/
theorem norm_enhancedSamplewiseGalerkin_sub_le :
    ‖(P.enhancedSamplewiseGalerkin T_b ybar hybar : DirichletH10 D) -
        (P.samplewiseGalerkin T_b ybar hybar : DirichletH10 D)‖ ≤
      (twoLevelMeshConst T_b / P.aMin) * P.spatialIndicator T_b ybar hybar := by
  rw [P.enhancedSamplewiseGalerkin_eq_of, P.samplewiseGalerkin_eq_samplewiseGalerkinOf,
    spatialIndicator_def, P.samplewiseGalerkin_eq_samplewiseGalerkinOf, twoLevelMeshConst_def]
  exact P.norm_enhanced_sub_samplewiseGalerkinOf_le T_b ybar hybar P.F

end ParamEllipticProblem
end TwoLevelReliabilityBound

end Papers.arxiv_2406_05028

end
