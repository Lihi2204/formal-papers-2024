module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.BandConvergence
public import Papers.arxiv_2411_17564.BandErrorEstimate
public import Papers.arxiv_2411_17564.MortarInterpolation

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Measure Mortar Convergence Analysis (Theorems 12–14)

This module formalizes Theorems 12–14 of Appendix B (`main.tex:1322–1496`) of `arXiv:2411.17564v2`
under standard Lean axioms:

1. **Broken `H^1` + mortar jump convergence (Theorem 12, `\label{thm:FEM_zero}`)**:
   `side_h1_interp_error_le`, `thm_FEM_zero` (`\eqref{thm:FEM_zero:est}`),
   `thm_FEM_zero_quadrature_sharp` (sharp `3 / 32` nodal quadrature bound), and
   `thm_FEM_zero_quadrature` (literal `3 / 16` quadrature bound `\eqref{thm:FEM_zero:9}`).
2. **Optimal `Dtilde ~ h^{-2}` `O(h)` convergence (Theorems 13–14, `\label{thm:FEM_zero_opt}` and
   `\label{thm:FEM_zero_opt2}`)**: `mortarOptD`, `mortarErrorConst`, `thm_FEM_zero_opt`,
   `mortarOptDQuad`, `mortarErrorConstQuad`, and `thm_FEM_zero_opt2`.

## Main declarations

* `Papers.«arxiv-2411.17564».thm_FEM_zero`, `thm_FEM_zero_quadrature_sharp`,
  `thm_FEM_zero_quadrature`.
* `Papers.«arxiv-2411.17564».mortarOptD`, `mortarErrorConst`, `thm_FEM_zero_opt`,
  `mortarOptDQuad`, `mortarErrorConstQuad`, `thm_FEM_zero_opt2`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Appendix B
  (`\label{thm:FEM_zero}`, `\eqref{thm:FEM_zero:est}`, `\eqref{thm:FEM_zero:9}`,
  `\label{thm:FEM_zero_opt}`, and `\label{thm:FEM_zero_opt2}`).

## Formalization notes

* In `\eqref{thm:FEM_zero:9}` (`main.tex:1395–1400`), replacing `∫_Γ [u - ũ_h]^2 ds` with
  `(h / 2) ∑_{x_i ∈ Γ} [u - ũ_h]_{x_i}^2` does not follow from `\eqref{lem:quadrature_est}`,
  which bounds the integral above by quadrature rather than vice versa. Splitting directly at the
  nodes gives the sharper `3 / 32` bound (`thm_FEM_zero_quadrature_sharp`, matching
  `\label{thm:FEM_zero_opt2}`) and the stated `3 / 16` bound (`thm_FEM_zero_quadrature`) as an
  immediate corollary. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Broken `H^1` + Mortar Convergence (Theorem 12, `\label{thm:FEM_zero}`) -/

section TheoremEleven

private lemma side_h1_interp_error_le (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]} (hmesh : IsConformingSimplicialMesh U mesh)
    (hU_sub : U ⊆ M.Ω) {α₀ h : ℝ} (hα₀ : α₀ < Real.pi)
    (hang : ∀ K ∈ mesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam : ∀ K ∈ mesh, Metric.diam K.closedInterior ≤ h)
    (v_fe : FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1)
    (hv_fe : v_fe = globalLagrangeP1FE hmesh (mortarLipschitzRep M u u₀ hu)) :
    (∫ x in U, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_fe.grad x‖ ^ 2) ≤
      (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 *
        ∫ x in U, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (M.openDomain : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.isBounded.measure_lt_top⟩
  let u_U : TauCeti.Wkp volume hmesh.openDomain ∞ 2 := TauCeti.Wkp.restrictL (hU := hU_sub) 2 u
  have hint_err : IntegrableOn (fun x ↦
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_fe.grad x‖ ^ 2) U volume := by
    have hmu : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2]) 2
        (volume.restrict U) :=
      ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_exponent
        le_top).mono_measure (Measure.restrict_mono hU_sub le_rfl)
    have hmv : MemLp v_fe.grad 2 (volume.restrict U) :=
      FiniteElement.memLp_piecewiseGrad hmesh.toConformingMesh v_fe.toSubmoduleLM
    exact (hmu.sub hmv).norm.integrable_sq
  have hint_h2 : IntegrableOn (fun x ↦ ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) U volume :=
    (((Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)).mono_exponent le_top).mono_measure
      (Measure.restrict_mono hU_sub le_rfl)).norm.integrable_sq
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_err,
    hmesh.setIntegral_eq_sum_closedInterior hint_h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  let uK := h2OnSimplex hmesh u_U hK
  have _ : IsFiniteMeasure (volume.restrict (interior K.closedInterior)) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior K
  have hrep_ae : (TauCeti.Wkp.value 2 uK : Euc[2] → ℝ) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2])]
      mortarLipschitzRep M u u₀ hu := by
    have hK_dom : interior K.closedInterior ⊆ M.Ω := (hmesh.interior_subset hK).trans hU_sub
    have hres_val : (TauCeti.Wkp.value 2 u_U : Euc[2] → ℝ) =ᵐ[volume.restrict U]
        TauCeti.Wkp.value 2 u :=
      TauCeti.Wkp.value_restrictL_ae (hU := (hU_sub : hmesh.openDomain ≤ M.openDomain)) 2 u
    exact (value_h2OnSimplex_ae hmesh u_U hK).trans
      (Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hK) hres_val)
        (ae_restrict_of_ae_restrict_of_subset hK_dom
          (mortarLipschitzRep_ae_eq M u u₀ hu).1.symm))
  have hrep_eq : Set.EqOn (FiniteElement.h2TriangleRep K uK) (mortarLipschitzRep M u u₀ hu)
      K.closedInterior :=
    FiniteElement.h2TriangleRep_eq_of_continuousOn K uK
      (continuous_mortarLipschitzRep M u u₀ hu).continuousOn hrep_ae.symm
  have hgrad_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK) : Euc[2] → Euc[2]) =ᵐ[
      volume.restrict (interior K.closedInterior)]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
    refine (gradient_h2OnSimplex_ae hmesh u_U hK).trans ?_
    rw [TauCeti.Wkp.gradient_firstOrder_one, TauCeti.Wkp.gradient_firstOrder_one,
      TauCeti.Wkp.lowerOrder_restrictL (hU := hU_sub) 1 u]
    exact ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hK)
      (TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hU_sub) 0 (TauCeti.Wkp.lowerOrder 1 u))
  have hhess_ae : (TauCeti.Wkp.iteratedGradient 1 uK : Euc[2] → TauCeti.IteratedGradient Euc[2] 1)
      =ᵐ[volume.restrict (interior K.closedInterior)] TauCeti.Wkp.iteratedGradient 1 u := by
    refine (iteratedGradient_h2OnSimplex_ae hmesh u_U hK).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hK)
      (TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hU_sub) 1 u)
  have hv_ae : v_fe.grad =ᵐ[volume.restrict K.closedInterior]
      fun _ ↦ ∑ i : Fin 3, FiniteElement.h2TriangleRep K uK (K.points i) •
        FiniteElement.affineGrad (FiniteElement.barycentricCoord K i) := by
    rw [hv_fe]
    filter_upwards [grad_globalLagrangeP1FE_ae_on_closedInterior hmesh
      (mortarLipschitzRep M u u₀ hu) hK] with x hx
    rw [hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrep_eq (K.point_mem_closedInterior i)]
  have hcongr_lhs : ∫ x in K.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_fe.grad x‖ ^ 2 =
      ∫ x in K.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK) x -
          ∑ i : Fin 3, FiniteElement.h2TriangleRep K uK (K.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ ^ 2 := by
    rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K),
      ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K)]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae,
      Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K) ▸ hv_ae]
      with x hxg hxv
    rw [hxg, hxv]
  have hcongr_rhs : ‖TauCeti.Wkp.iteratedGradient 1 uK‖ ^ 2 =
      ∫ x in K.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq,
      ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K)]
    exact integral_congr_ae (hhess_ae.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)
  rw [hcongr_lhs, ← hcongr_rhs]
  have hba := FiniteElement.setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le
    (hang K hK) hα₀ uK
  have hCI_nn : 0 ≤ FiniteElement.maxAngleInterpConst α₀ :=
    (FiniteElement.maxAngleInterpConst_pos hα₀).le
  refine hba.trans ?_
  calc (FiniteElement.maxAngleInterpConst α₀ * Metric.diam K.closedInterior *
          ‖TauCeti.Wkp.iteratedGradient 1 uK‖) ^ 2
      ≤ (FiniteElement.maxAngleInterpConst α₀ * h * ‖TauCeti.Wkp.iteratedGradient 1 uK‖) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdiam K hK) hCI_nn) (norm_nonneg _)
    _ = (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 *
          ‖TauCeti.Wkp.iteratedGradient 1 uK‖ ^ 2 := by ring

private lemma memLp_grad_minus (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2) :
    MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2]) 2
      (volume.restrict M.Ω_minus) := by
  have : IsFiniteMeasure (volume.restrict (M.openDomain : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.isBounded.measure_lt_top⟩
  exact ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_exponent
    le_top).mono_measure (Measure.restrict_mono M.Ω_minus_subset le_rfl)

private lemma memLp_grad_plus (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2) :
    MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2]) 2
      (volume.restrict M.Ω_plus) := by
  have : IsFiniteMeasure (volume.restrict (M.openDomain : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.isBounded.measure_lt_top⟩
  exact ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_exponent
    le_top).mono_measure (Measure.restrict_mono M.Ω_plus_subset le_rfl)

private lemma broken_grad_sub_minus {M : MortarInterfaceMesh} (u v : BrokenMortarP1Space M)
    (x : Euc[2]) : (u - v).minus.1.grad x = u.minus.1.grad x - v.minus.1.grad x := by
  change (u.minus.1 - v.minus.1).grad x = _
  rw [← FiniteElement.ConformingFE.gradLM_apply, map_sub]; rfl

private lemma broken_grad_sub_plus {M : MortarInterfaceMesh} (u v : BrokenMortarP1Space M)
    (x : Euc[2]) : (u - v).plus.1.grad x = u.plus.1.grad x - v.plus.1.grad x := by
  change (u.plus.1 - v.plus.1).grad x = _
  rw [← FiniteElement.ConformingFE.gradLM_apply, map_sub]; rfl

private lemma side_h1_err_tri {U : Set Euc[2]} (g_u g_I g_uh g_ξ : Euc[2] → Euc[2])
    (hu_m : MemLp g_u 2 (volume.restrict U)) (hI_m : MemLp g_I 2 (volume.restrict U))
    (huh_m : MemLp g_uh 2 (volume.restrict U)) (hξ_m : MemLp g_ξ 2 (volume.restrict U))
    (hpt : ∀ x, g_ξ x = g_I x - g_uh x) :
    (∫ x in U, ‖g_u x - g_uh x‖ ^ 2) ≤
      2 * (∫ x in U, ‖g_u x - g_I x‖ ^ 2) + 2 * (∫ x in U, ‖g_ξ x‖ ^ 2) := by
  have hi_err := (hu_m.sub huh_m).norm.integrable_sq
  have hi_p := (hu_m.sub hI_m).norm.integrable_sq
  have hi_x := hξ_m.norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul]
  have hsum_eq : (∫ x in U, 2 * ‖g_u x - g_I x‖ ^ 2) + ∫ x in U, 2 * ‖g_ξ x‖ ^ 2 =
      ∫ x in U, (2 * ‖g_u x - g_I x‖ ^ 2 + 2 * ‖g_ξ x‖ ^ 2) :=
    (integral_add (hi_p.const_mul 2) (hi_x.const_mul 2)).symm
  rw [hsum_eq]
  refine integral_mono_ae hi_err ((hi_p.const_mul 2).add (hi_x.const_mul 2))
    (.of_forall fun x ↦ ?_)
  dsimp only
  have hsplit : g_u x - g_uh x = (g_u x - g_I x) + g_ξ x := by rw [hpt x]; abel
  rw [hsplit]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g_u x - g_I x) (g_ξ x)) 2
  nlinarith [sq_nonneg (‖g_u x - g_I x‖ - ‖g_ξ x‖)]

private lemma brokenH1ErrorSq_le_of_xi {M : MortarInterfaceMesh} {α₀ : ℝ} (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (u_h : BrokenMortarP1Space M) :
    let uI := brokenNodalInterp M u u₀ hu
    let ξ_h := uI - u_h
    brokenH1ErrorSq M u u_h ≤
      2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        2 * ((∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
          ∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2) := by
  intro uI ξ_h
  have htri_m := side_h1_err_tri (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
    uI.minus.1.grad u_h.minus.1.grad ξ_h.minus.1.grad
    (memLp_grad_minus M u)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh uI.minus.1.toSubmoduleLM)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh u_h.minus.1.toSubmoduleLM)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh ξ_h.minus.1.toSubmoduleLM)
    (broken_grad_sub_minus uI u_h)
  have htri_p := side_h1_err_tri (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
    uI.plus.1.grad u_h.plus.1.grad ξ_h.plus.1.grad
    (memLp_grad_plus M u)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh uI.plus.1.toSubmoduleLM)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh u_h.plus.1.toSubmoduleLM)
    (FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh ξ_h.plus.1.toSubmoduleLM)
    (broken_grad_sub_plus uI u_h)
  have him := side_h1_interp_error_le M u u₀ hu M.hmesh_minus M.Ω_minus_subset hα₀ hang_minus
    hdiam_minus uI.minus.1 rfl
  have hip := side_h1_interp_error_le M u u₀ hu M.hmesh_plus M.Ω_plus_subset hα₀ hang_plus
    hdiam_plus uI.plus.1 rfl
  rw [brokenH1ErrorSq_def, h2BrokenBulkSq_def]
  linarith

private lemma xi_error_bound_thm12 {M : MortarInterfaceMesh} {Dtilde α₀ : ℝ}
    (hD : 0 < Dtilde) (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    {u_h : BrokenMortarP1Space M} (hmortar : IsMortarTFEMSolution M Dtilde f u_h) :
    let uI := brokenNodalInterp M u u₀ hu
    let ξ_h : BrokenMortarP1Space M := uI - u_h
    (1 / 2) * ((∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
        (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2)) +
      Dtilde * (M.h / 4) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2 ≤
      (1 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (1 / 2) * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        Dtilde * (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  intro uI ξ_h
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hh0 : 0 ≤ M.h := M.h_pos.le
  have hcont := lem_cont_sol M f u u₀ hu hweak Dtilde ξ_h
  have hdisc := hmortar ξ_h
  rw [mortarBilinearForm_def] at hdisc
  have hsub_galerkin :
      (∫ x in M.Ω_minus,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.minus.1.grad x,
          ξ_h.minus.1.grad x⟫) +
      (∫ x in M.Ω_plus,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.plus.1.grad x,
          ξ_h.plus.1.grad x⟫) -
      (∫ s in (0 : ℝ)..M.L, ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s) +
      Dtilde * (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) *
          ξ_h.jumpAtNode (M.intNodeIdx i) = 0 := by
    have hm_u := memLp_grad_minus M u
    have hp_u := memLp_grad_plus M u
    have hm_uh : MemLp u_h.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh u_h.minus.1.toSubmoduleLM
    have hp_uh : MemLp u_h.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh u_h.plus.1.toSubmoduleLM
    have hm_ξ : MemLp ξ_h.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh ξ_h.minus.1.toSubmoduleLM
    have hp_ξ : MemLp ξ_h.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh ξ_h.plus.1.toSubmoduleLM
    have hi_m1 : Integrable
        (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.minus.1.grad x⟫)
        (volume.restrict M.Ω_minus) := hm_u.integrable_inner hm_ξ
    have hi_m2 : Integrable (fun x ↦ ⟪u_h.minus.1.grad x, ξ_h.minus.1.grad x⟫)
        (volume.restrict M.Ω_minus) := hm_uh.integrable_inner hm_ξ
    have hi_p1 : Integrable
        (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.plus.1.grad x⟫)
        (volume.restrict M.Ω_plus) := hp_u.integrable_inner hp_ξ
    have hi_p2 : Integrable (fun x ↦ ⟪u_h.plus.1.grad x, ξ_h.plus.1.grad x⟫)
        (volume.restrict M.Ω_plus) := hp_uh.integrable_inner hp_ξ
    have hm_sub : (∫ x in M.Ω_minus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.minus.1.grad x,
            ξ_h.minus.1.grad x⟫) =
        (∫ x in M.Ω_minus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.minus.1.grad x⟫) -
        (∫ x in M.Ω_minus, ⟪u_h.minus.1.grad x, ξ_h.minus.1.grad x⟫) :=
      (integral_congr_ae (.of_forall fun _ ↦ inner_sub_left _ _ _)).trans
        (integral_sub hi_m1 hi_m2)
    have hp_sub : (∫ x in M.Ω_plus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.plus.1.grad x,
            ξ_h.plus.1.grad x⟫) =
        (∫ x in M.Ω_plus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.plus.1.grad x⟫) -
        (∫ x in M.Ω_plus, ⟪u_h.plus.1.grad x, ξ_h.plus.1.grad x⟫) :=
      (integral_congr_ae (.of_forall fun _ ↦ inner_sub_left _ _ _)).trans
        (integral_sub hi_p1 hi_p2)
    have hjump_sum : ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) * ξ_h.jumpAtNode (M.intNodeIdx i) =
        ∑ i : Fin M.N,
          interfaceJumpFun M.n_Γ (mortarLipschitzRep M u u₀ hu) (M.node (M.intNodeIdx i)) *
            ξ_h.jumpAtNode (M.intNodeIdx i) -
        ∑ i : Fin M.N, u_h.jumpAtNode (M.intNodeIdx i) * ξ_h.jumpAtNode (M.intNodeIdx i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [interfaceJumpFun_eq_zero_of_continuous (continuous_mortarLipschitzRep M u u₀ hu),
        zero_mul, zero_sub, mortarErrorJumpAtNode_eq_neg_jumpAtNode]
      ring
    rw [hm_sub, hp_sub, hjump_sum]
    linarith
  let normSqXi : ℝ :=
    (∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) + ∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2
  let jumpSqXi : ℝ := ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2
  let termA : ℝ := ∫ s in (0 : ℝ)..M.L, ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s
  let termB : ℝ :=
    (∫ x in M.Ω_minus,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.minus.1.grad x,
        ξ_h.minus.1.grad x⟫) +
    (∫ x in M.Ω_plus,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.plus.1.grad x,
        ξ_h.plus.1.grad x⟫)
  let termC : ℝ :=
    Dtilde * (M.h / 2) * ∑ i : Fin M.N,
      mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) * ξ_h.jumpAtNode (M.intNodeIdx i)
  have hsplit_eq : normSqXi + Dtilde * (M.h / 2) * jumpSqXi = termA - termB - termC := by
    have hm_u := memLp_grad_minus M u
    have hp_u := memLp_grad_plus M u
    have hm_uh : MemLp u_h.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh u_h.minus.1.toSubmoduleLM
    have hp_uh : MemLp u_h.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh u_h.plus.1.toSubmoduleLM
    have hm_uI : MemLp uI.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh uI.minus.1.toSubmoduleLM
    have hp_uI : MemLp uI.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh uI.plus.1.toSubmoduleLM
    have hm_ξ : MemLp ξ_h.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh ξ_h.minus.1.toSubmoduleLM
    have hp_ξ : MemLp ξ_h.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh ξ_h.plus.1.toSubmoduleLM
    have hm_split : (∫ x in M.Ω_minus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.minus.1.grad x,
            ξ_h.minus.1.grad x⟫) =
        (∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
        (∫ x in M.Ω_minus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.minus.1.grad x,
            ξ_h.minus.1.grad x⟫) := by
      have hi2 : Integrable (fun x ↦ ‖ξ_h.minus.1.grad x‖ ^ 2) (volume.restrict M.Ω_minus) :=
        hm_ξ.norm.integrable_sq
      have hi3 : Integrable
          (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.minus.1.grad x,
            ξ_h.minus.1.grad x⟫) (volume.restrict M.Ω_minus) :=
        (hm_u.sub hm_uI).integrable_inner hm_ξ
      rw [← integral_add hi2 hi3]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, broken_grad_sub_minus uI u_h x, ← inner_add_left]
      congr 1
      abel
    have hp_split : (∫ x in M.Ω_plus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.plus.1.grad x,
            ξ_h.plus.1.grad x⟫) =
        (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2) +
        (∫ x in M.Ω_plus,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.plus.1.grad x,
            ξ_h.plus.1.grad x⟫) := by
      have hi2 : Integrable (fun x ↦ ‖ξ_h.plus.1.grad x‖ ^ 2) (volume.restrict M.Ω_plus) :=
        hp_ξ.norm.integrable_sq
      have hi3 : Integrable
          (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.plus.1.grad x,
            ξ_h.plus.1.grad x⟫) (volume.restrict M.Ω_plus) :=
        (hp_u.sub hp_uI).integrable_inner hp_ξ
      rw [← integral_add hi2 hi3]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, broken_grad_sub_plus uI u_h x, ← inner_add_left]
      congr 1
      abel
    have hj_split : ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) *
            ξ_h.jumpAtNode (M.intNodeIdx i) =
        jumpSqXi + ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) *
            ξ_h.jumpAtNode (M.intNodeIdx i) := by
      dsimp only [jumpSqXi]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mortarErrorJumpAtNode_eq_neg_jumpAtNode, mortarErrorJumpAtNode_eq_neg_jumpAtNode]
      have hξj : ξ_h.jumpAtNode (M.intNodeIdx i) =
          uI.jumpAtNode (M.intNodeIdx i) - u_h.jumpAtNode (M.intNodeIdx i) :=
        BrokenMortarP1Space.jumpAtNode_sub uI u_h (M.intNodeIdx i)
      rw [hξj]; ring
    rw [hm_split, hp_split, hj_split] at hsub_galerkin
    dsimp only [normSqXi, termA, termB, termC]
    linarith
  have hA_le : |termA| ≤ (1 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
      Dtilde * (M.h / 8) * jumpSqXi := by
    dsimp only [termA]
    have hpath : Continuous (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) := by fun_prop
    have hi_term : IntervalIntegrable
        (fun s ↦ ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s) volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
      exact ((continuousOn_mortarInterfaceGrad M u).inner continuousOn_const).mul
        ξ_h.continuousOn_jumpParam
    have hi_rhs : IntervalIntegrable (fun s ↦
        (1 / Dtilde) * w1InfGamma M u ^ 2 + (Dtilde / 4) * ξ_h.jumpParam s ^ 2) volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
      exact continuousOn_const.add (continuousOn_const.mul (ξ_h.continuousOn_jumpParam.pow 2))
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) M.L,
        ‖⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s‖ ≤
          (1 / Dtilde) * w1InfGamma M u ^ 2 + (Dtilde / 4) * ξ_h.jumpParam s ^ 2 := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul]
      have hcs : |⟪mortarInterfaceGrad M u s, M.n_Γ⟫| ≤ w1InfGamma M u := by
        calc |⟪mortarInterfaceGrad M u s, M.n_Γ⟫|
            ≤ ‖mortarInterfaceGrad M u s‖ * ‖M.n_Γ‖ := abs_real_inner_le_norm _ _
          _ = ‖mortarInterfaceGrad M u s‖ := by rw [M.norm_n_Γ, mul_one]
          _ ≤ w1InfGamma M u := norm_mortarInterfaceGrad_le_w1InfGamma M u hs
      have hy := young_ineq (a := w1InfGamma M u) (b := |ξ_h.jumpParam s|) (r := Dtilde / 2)
        (half_pos hD)
      have h1 : |⟪mortarInterfaceGrad M u s, M.n_Γ⟫| * |ξ_h.jumpParam s| ≤
          w1InfGamma M u * |ξ_h.jumpParam s| :=
        mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
      have hsq_abs : |ξ_h.jumpParam s| ^ 2 = ξ_h.jumpParam s ^ 2 := sq_abs _
      have halg : w1InfGamma M u ^ 2 / (2 * (Dtilde / 2)) +
          (Dtilde / 2) * |ξ_h.jumpParam s| ^ 2 / 2 =
          (1 / Dtilde) * w1InfGamma M u ^ 2 + (Dtilde / 4) * ξ_h.jumpParam s ^ 2 := by
        rw [hsq_abs]; field_simp [hD.ne']; ring
      linarith
    have hint_j2 : IntervalIntegrable (fun s ↦ ξ_h.jumpParam s ^ 2) volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
      exact ξ_h.continuousOn_jumpParam.pow 2
    have hq := lem_quadrature_jumpParam M ξ_h
    calc |∫ s in (0 : ℝ)..M.L, ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s|
        ≤ ∫ s in (0 : ℝ)..M.L, ‖⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * ξ_h.jumpParam s‖ := by
          rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hL0
      _ ≤ ∫ s in (0 : ℝ)..M.L,
            ((1 / Dtilde) * w1InfGamma M u ^ 2 + (Dtilde / 4) * ξ_h.jumpParam s ^ 2) :=
          intervalIntegral.integral_mono_on hL0 hi_term.norm hi_rhs hpt
      _ = (1 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
            (Dtilde / 4) * ∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hint_j2.const_mul _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
            smul_eq_mul]
          ring
      _ ≤ (1 / Dtilde) * M.L * w1InfGamma M u ^ 2 + (Dtilde / 4) * ((M.h / 2) * jumpSqXi) := by
          gcongr
      _ = (1 / Dtilde) * M.L * w1InfGamma M u ^ 2 + Dtilde * (M.h / 8) * jumpSqXi := by ring
  have hB_le : |termB| ≤
      (1 / 2) * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (1 / 2) * normSqXi := by
    have hm_u := memLp_grad_minus M u
    have hp_u := memLp_grad_plus M u
    have hm_uI : MemLp uI.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh uI.minus.1.toSubmoduleLM
    have hp_uI : MemLp uI.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh uI.plus.1.toSubmoduleLM
    have hm_ξ : MemLp ξ_h.minus.1.grad 2 (volume.restrict M.Ω_minus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_minus.toConformingMesh ξ_h.minus.1.toSubmoduleLM
    have hp_ξ : MemLp ξ_h.plus.1.grad 2 (volume.restrict M.Ω_plus) :=
      FiniteElement.memLp_piecewiseGrad M.hmesh_plus.toConformingMesh ξ_h.plus.1.toSubmoduleLM
    have hside_young : ∀ {U : Set Euc[2]} (g₁ g₂ : Euc[2] → Euc[2]),
        MemLp g₁ 2 (volume.restrict U) → MemLp g₂ 2 (volume.restrict U) →
        |∫ x in U, ⟪g₁ x, g₂ x⟫| ≤
          (1 / 2) * (∫ x in U, ‖g₁ x‖ ^ 2) + (1 / 2) * (∫ x in U, ‖g₂ x‖ ^ 2) := by
      intro U g₁ g₂ hg₁ hg₂
      have hi_in : Integrable (fun x ↦ ⟪g₁ x, g₂ x⟫) (volume.restrict U) :=
        hg₁.integrable_inner hg₂
      have hi1 := hg₁.norm.integrable_sq
      have hi2 := hg₂.norm.integrable_sq
      calc |∫ x in U, ⟪g₁ x, g₂ x⟫|
          ≤ ∫ x in U, ‖⟪g₁ x, g₂ x⟫‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x in U, ((1 / 2) * ‖g₁ x‖ ^ 2 + (1 / 2) * ‖g₂ x‖ ^ 2) := by
            refine integral_mono_ae hi_in.norm ((hi1.const_mul _).add (hi2.const_mul _))
              (.of_forall fun x ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs]
            have hcs := abs_real_inner_le_norm (g₁ x) (g₂ x)
            have hy := young_ineq (a := ‖g₁ x‖) (b := ‖g₂ x‖) (r := 1) one_pos
            linarith
        _ = (1 / 2) * (∫ x in U, ‖g₁ x‖ ^ 2) + (1 / 2) * (∫ x in U, ‖g₂ x‖ ^ 2) := by
            rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
              integral_const_mul]
    have hBm := hside_young _ _ (hm_u.sub hm_uI) hm_ξ
    have hBp := hside_young _ _ (hp_u.sub hp_uI) hp_ξ
    have him := side_h1_interp_error_le M u u₀ hu M.hmesh_minus M.Ω_minus_subset hα₀ hang_minus
      hdiam_minus uI.minus.1 rfl
    have hip := side_h1_interp_error_le M u u₀ hu M.hmesh_plus M.Ω_plus_subset hα₀ hang_plus
      hdiam_plus uI.plus.1 rfl
    dsimp only [termB, normSqXi]
    rw [h2BrokenBulkSq_def]
    calc |(∫ x in M.Ω_minus, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.minus.1.grad x, ξ_h.minus.1.grad x⟫) +
          ∫ x in M.Ω_plus, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.plus.1.grad x, ξ_h.plus.1.grad x⟫|
        ≤ |∫ x in M.Ω_minus, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.minus.1.grad x, ξ_h.minus.1.grad x⟫| +
          |∫ x in M.Ω_plus, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.plus.1.grad x, ξ_h.plus.1.grad x⟫| := abs_add_le _ _
      _ ≤ (1 / 2) * ((∫ x in M.Ω_minus, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
              uI.minus.1.grad x‖ ^ 2) +
            (∫ x in M.Ω_plus, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
              uI.plus.1.grad x‖ ^ 2)) +
          (1 / 2) * ((∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
            (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2)) := by
          have hm' : |∫ x in M.Ω_minus,
                ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.minus.1.grad x,
                  ξ_h.minus.1.grad x⟫| ≤
              (1 / 2) * (∫ x in M.Ω_minus,
                ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.minus.1.grad x‖ ^ 2) +
              (1 / 2) * (∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) := hBm
          have hp' : |∫ x in M.Ω_plus,
                ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.plus.1.grad x,
                  ξ_h.plus.1.grad x⟫| ≤
              (1 / 2) * (∫ x in M.Ω_plus,
                ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.plus.1.grad x‖ ^ 2) +
              (1 / 2) * (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2) := hBp
          linarith
      _ ≤ (1 / 2) * ((FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 *
            ((∫ x in M.Ω_minus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) +
              (∫ x in M.Ω_plus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2))) +
          (1 / 2) * ((∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
            (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2)) := by linarith
      _ = (1 / 2) * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 *
            ((∫ x in M.Ω_minus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) +
              (∫ x in M.Ω_plus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2)) +
          (1 / 2) * ((∫ x in M.Ω_minus, ‖ξ_h.minus.1.grad x‖ ^ 2) +
            (∫ x in M.Ω_plus, ‖ξ_h.plus.1.grad x‖ ^ 2)) := by ring
  have hC_le : |termC| ≤ Dtilde * (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 +
      Dtilde * (M.h / 8) * jumpSqXi := by
    dsimp only [termC, jumpSqXi]
    have hcoeff : 0 ≤ Dtilde * (M.h / 2) := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff]
    have hsum_abs : |∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) *
        ξ_h.jumpAtNode (M.intNodeIdx i)| ≤
        ∑ i : Fin M.N, (mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2 +
          (1 / 4) * ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hy := young_ineq
        (a := |mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i)|)
        (b := |ξ_h.jumpAtNode (M.intNodeIdx i)|) (r := 1 / 2) (by norm_num)
      rw [sq_abs, sq_abs] at hy
      linarith
    have h1 := lem_interp_error_gamma_est1 M u u₀ hu
    calc Dtilde * (M.h / 2) *
          |∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) *
            ξ_h.jumpAtNode (M.intNodeIdx i)|
        ≤ Dtilde * (M.h / 2) *
            ∑ i : Fin M.N, (mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2 +
              (1 / 4) * ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_abs hcoeff
      _ = Dtilde * ((M.h / 2) *
            ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2) +
          Dtilde * (M.h / 8) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ Dtilde * ((1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) +
          Dtilde * (M.h / 8) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2 := by
          gcongr
      _ = Dtilde * (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 +
          Dtilde * (M.h / 8) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2 := by ring
  have h1 := le_abs_self termA
  have h2 := neg_le_abs termB
  have h3 := neg_le_abs termC
  dsimp only [normSqXi, jumpSqXi] at hsplit_eq hB_le hC_le
  linarith

/-- **Theorem 12 (`\label{thm:FEM_zero}`, `\eqref{thm:FEM_zero:est}`, `main.tex:1322–1332`)**:
broken `H^1(Ω \ Γ)` plus weighted `L^2(Γ)` jump energy error estimate for the zero-measure
mortar TFEM solution `u_h` with any `0 < Dtilde` and shape-regular subdomain triangulations with
maximum angle `≤ α₀ < π` and mesh size `≤ M.h`. -/
theorem thm_FEM_zero (M : MortarInterfaceMesh) {Dtilde α₀ : ℝ}
    (hD : 0 < Dtilde) (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    {u_h : BrokenMortarP1Space M} (hmortar : IsMortarTFEMSolution M Dtilde f u_h) :
    brokenH1ErrorSq M u u_h +
        Dtilde * ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2 ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (3 / 16) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  have hxi := xi_error_bound_thm12 hD hα₀ hang_minus hang_plus hdiam_minus hdiam_plus hu hweak
    hmortar
  let uI := brokenNodalInterp M u u₀ hu
  let ξ_h : BrokenMortarP1Space M := uI - u_h
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hbulk := brokenH1ErrorSq_le_of_xi hα₀ hang_minus hang_plus hdiam_minus hdiam_plus u u₀ hu u_h
  have hjump_tri : ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2 ≤
      2 * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2) +
        2 * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2) := by
    have hcont_err : ∀ v_h : BrokenMortarP1Space M,
        ContinuousOn (fun s ↦ mortarErrorJumpParam M u u₀ hu v_h s ^ 2) (Set.Icc 0 M.L) :=
      fun v_h ↦ (v_h.continuousOn_jumpParam.neg.congr fun s _ ↦
        mortarErrorJumpParam_eq_neg_jumpParam M u u₀ hu v_h s).pow 2
    have hi_uh : IntervalIntegrable (fun s ↦ mortarErrorJumpParam M u u₀ hu u_h s ^ 2)
        volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]; exact hcont_err u_h
    have hi_uI : IntervalIntegrable (fun s ↦ mortarErrorJumpParam M u u₀ hu uI s ^ 2)
        volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]; exact hcont_err uI
    have hi_xi : IntervalIntegrable (fun s ↦ ξ_h.jumpParam s ^ 2) volume 0 M.L := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
      exact ξ_h.continuousOn_jumpParam.pow 2
    have hadd_int : (2 * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2) +
        2 * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2)) =
        ∫ s in (0 : ℝ)..M.L,
          (2 * mortarErrorJumpParam M u u₀ hu uI s ^ 2 + 2 * ξ_h.jumpParam s ^ 2) := by
      rw [intervalIntegral.integral_add (hi_uI.const_mul 2) (hi_xi.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hadd_int]
    refine intervalIntegral.integral_mono_on hL0 hi_uh
      ((hi_uI.const_mul 2).add (hi_xi.const_mul 2)) fun s _ ↦ ?_
    have heq_s : mortarErrorJumpParam M u u₀ hu u_h s =
        mortarErrorJumpParam M u u₀ hu uI s + ξ_h.jumpParam s := by
      rw [mortarErrorJumpParam_eq_neg_jumpParam, mortarErrorJumpParam_eq_neg_jumpParam]
      have hsub : ξ_h.jumpParam s = uI.jumpParam s - u_h.jumpParam s :=
        BrokenMortarP1Space.jumpParam_sub uI u_h s
      linarith
    rw [heq_s]
    nlinarith [sq_nonneg (mortarErrorJumpParam M u u₀ hu uI s - ξ_h.jumpParam s)]
  have hquad_xi := lem_quadrature_jumpParam M ξ_h
  have hest2 := lem_interp_error_gamma_est2 M u u₀ hu
  have hD_tri : Dtilde * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2) ≤
      2 * (Dtilde * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2)) +
        2 * (Dtilde * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2)) := by
    calc Dtilde * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2)
        ≤ Dtilde * (2 * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2) +
            2 * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2)) :=
          mul_le_mul_of_nonneg_left hjump_tri hD.le
      _ = 2 * (Dtilde * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2)) +
            2 * (Dtilde * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2)) := by ring
  have hD_quad : Dtilde * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2) ≤
      2 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) := by
    calc Dtilde * (∫ s in (0 : ℝ)..M.L, ξ_h.jumpParam s ^ 2)
        ≤ Dtilde * ((M.h / 2) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_xi hD.le
      _ = 2 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) := by ring
  have hD_est2 : Dtilde * (∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2) ≤
      Dtilde * ((1 / 16) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) :=
    mul_le_mul_of_nonneg_left hest2 hD.le
  dsimp only [uI, ξ_h] at hxi hbulk hD_tri hD_quad hD_est2 ⊢
  calc brokenH1ErrorSq M u u_h +
        Dtilde * ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2
      ≤ (2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          2 * ((∫ x in M.Ω_minus, ‖(brokenNodalInterp M u u₀ hu - u_h).minus.1.grad x‖ ^ 2) +
            ∫ x in M.Ω_plus, ‖(brokenNodalInterp M u u₀ hu - u_h).plus.1.grad x‖ ^ 2)) +
          (2 * (Dtilde * (∫ s in (0 : ℝ)..M.L,
              mortarErrorJumpParam M u u₀ hu (brokenNodalInterp M u u₀ hu) s ^ 2)) +
            2 * (2 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N,
              (brokenNodalInterp M u u₀ hu - u_h).jumpAtNode (M.intNodeIdx i) ^ 2))) :=
        add_le_add hbulk (hD_tri.trans (by gcongr))
    _ = 2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          4 * ((1 / 2) * ((∫ x in M.Ω_minus,
              ‖(brokenNodalInterp M u u₀ hu - u_h).minus.1.grad x‖ ^ 2) +
              ∫ x in M.Ω_plus, ‖(brokenNodalInterp M u u₀ hu - u_h).plus.1.grad x‖ ^ 2) +
            Dtilde * (M.h / 4) * ∑ i : Fin M.N,
              (brokenNodalInterp M u u₀ hu - u_h).jumpAtNode (M.intNodeIdx i) ^ 2) +
          2 * (Dtilde * (∫ s in (0 : ℝ)..M.L,
            mortarErrorJumpParam M u u₀ hu (brokenNodalInterp M u u₀ hu) s ^ 2)) := by ring
    _ ≤ 2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          4 * ((1 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
            (1 / 2) * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
            Dtilde * (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) +
          2 * (Dtilde * ((1 / 16) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2)) := by
        gcongr
    _ = 4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
          (3 / 16) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by ring

/-- **Sharp nodal-quadrature Theorem 12**: splitting `[u - u_h]_{x_i} = [u - Π_h u]_{x_i} +
[ξ_h]_{x_i}` directly at each interior interface node and using `lem_interp_error_gamma_est1`
(`1 / 64`) gives the sharp `3 / 32` quadrature coefficient matching Theorem 14
(`\label{thm:FEM_zero_opt2}`). -/
theorem thm_FEM_zero_quadrature_sharp (M : MortarInterfaceMesh) {Dtilde α₀ : ℝ}
    (hD : 0 < Dtilde) (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    {u_h : BrokenMortarP1Space M} (hmortar : IsMortarTFEMSolution M Dtilde f u_h) :
    brokenH1ErrorSq M u u_h +
        Dtilde * (M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (3 / 32) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  have hxi := xi_error_bound_thm12 hD hα₀ hang_minus hang_plus hdiam_minus hdiam_plus hu hweak
    hmortar
  let uI := brokenNodalInterp M u u₀ hu
  let ξ_h : BrokenMortarP1Space M := uI - u_h
  have hh0 : 0 ≤ M.h := M.h_pos.le
  have hbulk := brokenH1ErrorSq_le_of_xi hα₀ hang_minus hang_plus hdiam_minus hdiam_plus u u₀ hu u_h
  have hquad_tri : ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 ≤
      2 * ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2 +
        2 * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq_i : mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) =
        mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) + ξ_h.jumpAtNode (M.intNodeIdx i) := by
      rw [mortarErrorJumpAtNode_eq_neg_jumpAtNode, mortarErrorJumpAtNode_eq_neg_jumpAtNode]
      have hsub : ξ_h.jumpAtNode (M.intNodeIdx i) =
          uI.jumpAtNode (M.intNodeIdx i) - u_h.jumpAtNode (M.intNodeIdx i) :=
        BrokenMortarP1Space.jumpAtNode_sub uI u_h (M.intNodeIdx i)
      linarith
    rw [heq_i]
    nlinarith [sq_nonneg
      (mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) - ξ_h.jumpAtNode (M.intNodeIdx i))]
  have hest1 := lem_interp_error_gamma_est1 M u u₀ hu
  have hD_tri : Dtilde * (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 ≤
      2 * (Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2)) +
        4 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) := by
    calc Dtilde * (M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2
        ≤ Dtilde * (M.h / 2) *
            (2 * ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2 +
              2 * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_tri (by positivity : 0 ≤ Dtilde * (M.h / 2))
      _ = 2 * (Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
            mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2)) +
          4 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N, ξ_h.jumpAtNode (M.intNodeIdx i) ^ 2) := by
          ring
  have hD_est1 : Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2) ≤
      (1 / 64) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
    calc Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu uI (M.intNodeIdx i) ^ 2)
        ≤ Dtilde * ((1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) :=
          mul_le_mul_of_nonneg_left hest1 hD.le
      _ = (1 / 64) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by ring
  dsimp only [uI, ξ_h] at hxi hbulk hD_tri hD_est1 ⊢
  calc brokenH1ErrorSq M u u_h +
        Dtilde * (M.h / 2) * ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2
      ≤ (2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          2 * ((∫ x in M.Ω_minus, ‖(brokenNodalInterp M u u₀ hu - u_h).minus.1.grad x‖ ^ 2) +
            ∫ x in M.Ω_plus, ‖(brokenNodalInterp M u u₀ hu - u_h).plus.1.grad x‖ ^ 2)) +
          (2 * (Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
              mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2)) +
            4 * (Dtilde * (M.h / 4) * ∑ i : Fin M.N,
              (brokenNodalInterp M u u₀ hu - u_h).jumpAtNode (M.intNodeIdx i) ^ 2)) :=
        add_le_add hbulk hD_tri
    _ = 2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          4 * ((1 / 2) * ((∫ x in M.Ω_minus,
              ‖(brokenNodalInterp M u u₀ hu - u_h).minus.1.grad x‖ ^ 2) +
              ∫ x in M.Ω_plus, ‖(brokenNodalInterp M u u₀ hu - u_h).plus.1.grad x‖ ^ 2) +
            Dtilde * (M.h / 4) * ∑ i : Fin M.N,
              (brokenNodalInterp M u u₀ hu - u_h).jumpAtNode (M.intNodeIdx i) ^ 2) +
          2 * (Dtilde * ((M.h / 2) * ∑ i : Fin M.N,
            mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2)) :=
          by ring
    _ ≤ 2 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          4 * ((1 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
            (1 / 2) * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
            Dtilde * (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) +
          2 * ((1 / 64) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) := by
        gcongr
    _ = 4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
          (3 / 32) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by ring

/-- **Theorem 12, quadrature form (`\eqref{thm:FEM_zero:9}`, `main.tex:1395–1400`)**:
corollary of `thm_FEM_zero_quadrature_sharp` with literal `3 / 16` coefficient. -/
theorem thm_FEM_zero_quadrature (M : MortarInterfaceMesh) {Dtilde α₀ : ℝ}
    (hD : 0 < Dtilde) (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    {u_h : BrokenMortarP1Space M} (hmortar : IsMortarTFEMSolution M Dtilde f u_h) :
    brokenH1ErrorSq M u u_h +
        Dtilde * (M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (3 / 16) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  have hsh := thm_FEM_zero_quadrature_sharp M hD hα₀ hang_minus hang_plus hdiam_minus hdiam_plus
    hu hweak hmortar
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hh0 : 0 ≤ M.h := M.h_pos.le
  have hG2 : 0 ≤ tangSecondDerivInfGamma M u := tangSecondDerivInfGamma_nonneg M u
  have hnn : 0 ≤ Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by positivity
  linarith

end TheoremEleven

/-! ### 2. Optimal Mortar Tempering Convergence (Theorems 13–14) -/

section TheoremsTwelveAndThirteen

/-- Optimal zero-measure penalty parameter `\tilde D = (8 / √3) * (w_1 / w_2) / h^2` in
Theorem 13 (`\eqref{thm:FEM_zero_opt:D}`, `main.tex:1414`). -/
@[expose] def mortarOptD (h w1 w2 : ℝ) : ℝ := (1 / h ^ 2) * (8 / Real.sqrt 3) * (w1 / w2)

theorem mortarOptD_def (h w1 w2 : ℝ) :
    mortarOptD h w1 w2 = (1 / h ^ 2) * (8 / Real.sqrt 3) * (w1 / w2) := rfl

/-- Explicit `O(h)` error constant `C(u, L) = 2 √2 C_I |u|_{H^2(Ω \ Γ)} + √2 3^{1/4} √L √(w_1 w_2)`
in Theorem 13 (`\eqref{thm:FEM_zero_opt:est2}`, `main.tex:1427`). -/
@[expose] def mortarErrorConst (C_I L h2 w1 w2 : ℝ) : ℝ :=
  2 * Real.sqrt 2 * C_I * h2 + Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt L *
    Real.sqrt (w1 * w2)

theorem mortarErrorConst_def (C_I L h2 w1 w2 : ℝ) :
    mortarErrorConst C_I L h2 w1 w2 =
      2 * Real.sqrt 2 * C_I * h2 + Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt L *
        Real.sqrt (w1 * w2) := rfl

/-- Optimal zero-measure quadrature penalty parameter
`\tilde D = (8 √(2 / 3)) * (w_1 / w_2) / h^2` in Theorem 14
(`\eqref{thm:FEM_zero_opt2:D}`, `main.tex:1477`). -/
@[expose] def mortarOptDQuad (h w1 w2 : ℝ) : ℝ :=
  (1 / h ^ 2) * (w1 / w2) * (8 * Real.sqrt (2 / 3))

theorem mortarOptDQuad_def (h w1 w2 : ℝ) :
    mortarOptDQuad h w1 w2 = (1 / h ^ 2) * (w1 / w2) * (8 * Real.sqrt (2 / 3)) := rfl

/-- Explicit `O(h)` error constant `C(u, L) = 2 √2 C_I |u|_{H^2(Ω \ Γ)} + 6^{1/4} √L √(w_1 w_2)`
in Theorem 14 (`\eqref{thm:FEM_zero_opt2:est2}`, `main.tex:1489`). -/
@[expose] def mortarErrorConstQuad (C_I L h2 w1 w2 : ℝ) : ℝ :=
  2 * Real.sqrt 2 * C_I * h2 + (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt L * Real.sqrt (w1 * w2)

theorem mortarErrorConstQuad_def (C_I L h2 w1 w2 : ℝ) :
    mortarErrorConstQuad C_I L h2 w1 w2 =
      2 * Real.sqrt 2 * C_I * h2 + (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt L *
        Real.sqrt (w1 * w2) := rfl

private lemma rpow_quarter_sq {c : ℝ} (hc : 0 ≤ c) : (c ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num [Real.sqrt_eq_rpow]

/-- **Theorem 13 (`\label{thm:FEM_zero_opt}`, `\eqref{thm:FEM_zero_opt:est}`,
`main.tex:1410–1467`)**: setting `\tilde D = mortarOptD M.h w1 w2` minimizes the trade-off in
`thm_FEM_zero` via Lemma 5 (`lem_opt`), yielding `O(h)` convergence in the broken `H^1` +
weighted `L^2(Γ)` jump norm. -/
theorem thm_FEM_zero_opt (M : MortarInterfaceMesh) {α₀ : ℝ} (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    (hw1 : 0 < w1InfGamma M u) (hw2 : 0 < tangSecondDerivInfGamma M u)
    {u_h : BrokenMortarP1Space M}
    (hmortar : IsMortarTFEMSolution M (mortarOptD M.h (w1InfGamma M u)
      (tangSecondDerivInfGamma M u)) f u_h) :
    let w1 := w1InfGamma M u
    let w2 := tangSecondDerivInfGamma M u
    let Dtilde := mortarOptD M.h w1 w2
    0 < Dtilde ∧
    brokenH1Error M u u_h +
        Real.sqrt (Dtilde * ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2) ≤
      mortarErrorConst (FiniteElement.maxAngleInterpConst α₀) M.L (h2BrokenBulk M u) w1 w2 *
        M.h := by
  intro w1 w2 Dtilde
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  have hh : 0 < M.h := M.h_pos
  have hD_pos : 0 < Dtilde := by
    dsimp only [Dtilde]; rw [mortarOptD_def]; positivity
  refine ⟨hD_pos, ?_⟩
  have h11 := thm_FEM_zero M hD_pos hα₀ hang_minus hang_plus hdiam_minus hdiam_plus hu hweak
    hmortar
  let a := 4 * M.L * w1 ^ 2
  let b := (3 / 16) * M.L * M.h ^ 4 * w2 ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hD_arg : Dtilde = invLinearArgmin a b := by
    dsimp only [Dtilde]
    rw [mortarOptD_def, invLinearArgmin_def]
    have hquot : a / b = ((8 / M.h ^ 2) * (w1 / w2)) ^ 2 / 3 := by
      dsimp only [a, b]; field_simp [hh.ne', hL.ne', hw2.ne']; ring
    have hpos : 0 ≤ (8 / M.h ^ 2) * (w1 / w2) := by positivity
    rw [hquot, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpos]
    ring
  have hopt := (lem_opt ha_pos hb_pos).2.2.1
  have hg_eq : (4 / Dtilde) * M.L * w1 ^ 2 + (3 / 16) * Dtilde * M.L * M.h ^ 4 * w2 ^ 2 =
      invLinearFun a b Dtilde := by
    rw [invLinearFun_def]; dsimp only [a, b]; ring
  have hmin_eq : 2 * Real.sqrt (a * b) = Real.sqrt 3 * M.L * M.h ^ 2 * w1 * w2 := by
    have hprod : a * b = ((Real.sqrt 3 / 2) * M.L * M.h ^ 2 * w1 * w2) ^ 2 := by
      dsimp only [a, b]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hnn : 0 ≤ (Real.sqrt 3 / 2) * M.L * M.h ^ 2 * w1 * w2 := by positivity
    rw [hprod, Real.sqrt_sq hnn]
    ring
  have hsq_bound : brokenH1ErrorSq M u u_h +
      Dtilde * ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2 ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        Real.sqrt 3 * M.L * M.h ^ 2 * w1 * w2 := by
    have hrhs : 4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (3 / 16) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 =
        4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          Real.sqrt 3 * M.L * M.h ^ 2 * w1 * w2 := by
      dsimp only [w1, w2] at hg_eq ⊢
      rw [add_assoc, hg_eq, hD_arg, hopt, hmin_eq]
    exact h11.trans_eq hrhs
  let C_I := FiniteElement.maxAngleInterpConst α₀
  let h2 := h2BrokenBulk M u
  have hCI_nn : 0 ≤ C_I := (FiniteElement.maxAngleInterpConst_pos hα₀).le
  have hh2_nn : 0 ≤ h2 := h2BrokenBulk_nonneg M u
  let c_bulk := 2 * C_I * h2 * M.h
  let c_jump := (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt M.L * Real.sqrt (w1 * w2) * M.h
  have hc_bulk_sq : c_bulk ^ 2 = 4 * C_I ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u := by
    dsimp only [c_bulk, h2]
    rw [mul_pow, mul_pow, mul_pow, h2BrokenBulk_sq]
    ring
  have hc_jump_sq : c_jump ^ 2 = Real.sqrt 3 * M.L * M.h ^ 2 * w1 * w2 := by
    dsimp only [c_jump]
    rw [mul_pow, mul_pow, mul_pow, rpow_quarter_sq (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hL.le, Real.sq_sqrt (by positivity : 0 ≤ w1 * w2)]
    ring
  have hlhs_sq : brokenH1Error M u u_h ^ 2 +
      (Real.sqrt (Dtilde * ∫ s in (0 : ℝ)..M.L,
        mortarErrorJumpParam M u u₀ hu u_h s ^ 2)) ^ 2 =
      brokenH1ErrorSq M u u_h +
        Dtilde * ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu u_h s ^ 2 := by
    rw [brokenH1Error_sq,
      Real.sq_sqrt (mul_nonneg hD_pos.le (intervalIntegral.integral_nonneg hL.le
        fun _ _ ↦ sq_nonneg _))]
  have hsum_le := add_le_sqrt_two_mul_add_of_sq_add_sq_le (c := c_bulk) (d := c_jump)
    (brokenH1Error_nonneg M u u_h) (Real.sqrt_nonneg _)
    (by positivity) (by positivity) (by linarith)
  refine hsum_le.trans_eq ?_
  dsimp only [c_bulk, c_jump]
  rw [mortarErrorConst_def]
  ring

/-- **Theorem 14 (`\label{thm:FEM_zero_opt2}`, `\eqref{thm:FEM_zero_opt2:est}`,
`main.tex:1472–1496`)**: quadrature-norm optimization of `thm_FEM_zero_quadrature_sharp` via
Lemma 5 (`lem_opt`), setting `\tilde D = mortarOptDQuad M.h w1 w2` and yielding `O(h)`
convergence with explicit constant `mortarErrorConstQuad`. -/
theorem thm_FEM_zero_opt2 (M : MortarInterfaceMesh) {α₀ : ℝ} (hα₀ : α₀ < Real.pi)
    (hang_minus : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hang_plus : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hdiam_minus : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_plus : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    {f : Lp ℝ 2 (volume.restrict M.Ω)}
    {u : TauCeti.Wkp volume M.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume M.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution M.openDomain f u₀)
    (hw1 : 0 < w1InfGamma M u) (hw2 : 0 < tangSecondDerivInfGamma M u)
    {u_h : BrokenMortarP1Space M}
    (hmortar : IsMortarTFEMSolution M (mortarOptDQuad M.h (w1InfGamma M u)
      (tangSecondDerivInfGamma M u)) f u_h) :
    let w1 := w1InfGamma M u
    let w2 := tangSecondDerivInfGamma M u
    let Dtilde := mortarOptDQuad M.h w1 w2
    0 < Dtilde ∧
    brokenH1Error M u u_h +
        Real.sqrt (Dtilde * (M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2) ≤
      mortarErrorConstQuad (FiniteElement.maxAngleInterpConst α₀) M.L (h2BrokenBulk M u) w1 w2 *
        M.h := by
  intro w1 w2 Dtilde
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  have hh : 0 < M.h := M.h_pos
  have hD_pos : 0 < Dtilde := by
    dsimp only [Dtilde]; rw [mortarOptDQuad_def]; positivity
  refine ⟨hD_pos, ?_⟩
  have h11 := thm_FEM_zero_quadrature_sharp M hD_pos hα₀ hang_minus hang_plus hdiam_minus
    hdiam_plus hu hweak hmortar
  let a := 4 * M.L * w1 ^ 2
  let b := (3 / 32) * M.L * M.h ^ 4 * w2 ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hD_arg : Dtilde = invLinearArgmin a b := by
    dsimp only [Dtilde]
    rw [mortarOptDQuad_def, invLinearArgmin_def]
    have hquot : a / b = ((8 / M.h ^ 2) * (w1 / w2)) ^ 2 * (2 / 3) := by
      dsimp only [a, b]; field_simp [hh.ne', hL.ne', hw2.ne']; ring
    have hpos : 0 ≤ (8 / M.h ^ 2) * (w1 / w2) := by positivity
    rw [hquot, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
    ring
  have hopt := (lem_opt ha_pos hb_pos).2.2.1
  have hg_eq : (4 / Dtilde) * M.L * w1 ^ 2 + (3 / 32) * Dtilde * M.L * M.h ^ 4 * w2 ^ 2 =
      invLinearFun a b Dtilde := by
    rw [invLinearFun_def]; dsimp only [a, b]; ring
  have hmin_eq : 2 * Real.sqrt (a * b) = Real.sqrt (3 / 2) * M.L * M.h ^ 2 * w1 * w2 := by
    have hprod : a * b = ((1 / 2) * M.L * M.h ^ 2 * w1 * w2) ^ 2 * (3 / 2) := by
      dsimp only [a, b]; ring
    have hnn : 0 ≤ (1 / 2) * M.L * M.h ^ 2 * w1 * w2 := by positivity
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
    ring
  have hsq_bound : brokenH1ErrorSq M u u_h +
      Dtilde * (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        Real.sqrt (3 / 2) * M.L * M.h ^ 2 * w1 * w2 := by
    have hrhs : 4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
        (4 / Dtilde) * M.L * w1InfGamma M u ^ 2 +
        (3 / 32) * Dtilde * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 =
        4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u +
          Real.sqrt (3 / 2) * M.L * M.h ^ 2 * w1 * w2 := by
      dsimp only [w1, w2] at hg_eq ⊢
      rw [add_assoc, hg_eq, hD_arg, hopt, hmin_eq]
    exact h11.trans_eq hrhs
  let C_I := FiniteElement.maxAngleInterpConst α₀
  let h2 := h2BrokenBulk M u
  have hCI_nn : 0 ≤ C_I := (FiniteElement.maxAngleInterpConst_pos hα₀).le
  have hh2_nn : 0 ≤ h2 := h2BrokenBulk_nonneg M u
  let c_bulk := 2 * C_I * h2 * M.h
  let c_jump := (3 / 2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt M.L * Real.sqrt (w1 * w2) * M.h
  have hc_bulk_sq : c_bulk ^ 2 = 4 * C_I ^ 2 * M.h ^ 2 * h2BrokenBulkSq M u := by
    dsimp only [c_bulk, h2]
    rw [mul_pow, mul_pow, mul_pow, h2BrokenBulk_sq]
    ring
  have hc_jump_sq : c_jump ^ 2 = Real.sqrt (3 / 2) * M.L * M.h ^ 2 * w1 * w2 := by
    dsimp only [c_jump]
    rw [mul_pow, mul_pow, mul_pow, rpow_quarter_sq (by norm_num : (0 : ℝ) ≤ 3 / 2),
      Real.sq_sqrt hL.le, Real.sq_sqrt (by positivity : 0 ≤ w1 * w2)]
    ring
  have hquad_nn : 0 ≤ Dtilde * (M.h / 2) *
      ∑ i : Fin M.N, mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 :=
    mul_nonneg (mul_nonneg hD_pos.le (half_pos hh).le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlhs_sq : brokenH1Error M u u_h ^ 2 +
      (Real.sqrt (Dtilde * (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2)) ^ 2 =
      brokenH1ErrorSq M u u_h +
        Dtilde * (M.h / 2) * ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu u_h (M.intNodeIdx i) ^ 2 := by
    rw [brokenH1Error_sq, Real.sq_sqrt hquad_nn]
  have hsum_le := add_le_sqrt_two_mul_add_of_sq_add_sq_le (c := c_bulk) (d := c_jump)
    (brokenH1Error_nonneg M u u_h) (Real.sqrt_nonneg _)
    (by positivity) (by positivity) (by linarith)
  refine hsum_le.trans_eq ?_
  rw [mortarErrorConstQuad_def]
  have hprod_6 : Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 : ℝ) / 4) = (6 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow4 : (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
      by
      rw [mul_pow]
      have h1 : (Real.sqrt 2) ^ 4 = 4 := by
        have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hs]
          _ = 4 := by norm_num
      have h2 : ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
      have h3 : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
      rw [h1, h2, h3]; norm_num
    exact pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0) |>.mp hpow4
  calc Real.sqrt 2 * (c_bulk + c_jump)
      = (2 * Real.sqrt 2 * C_I * h2 +
          (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt M.L * Real.sqrt (w1 * w2)) *
          M.h := by dsimp only [c_bulk, c_jump]; ring
    _ = (2 * Real.sqrt 2 * C_I * h2 + (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt M.L *
          Real.sqrt (w1 * w2)) * M.h := by rw [hprod_6]

end TheoremsTwelveAndThirteen

end Papers.arxiv_2411_17564

end
