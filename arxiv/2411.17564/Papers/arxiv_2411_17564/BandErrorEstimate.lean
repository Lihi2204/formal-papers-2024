module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.TemperedBand
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global-to-Local Sobolev Bridge and General Tempered Band Error Estimate

This module formalizes the global-to-local Sobolev interpolation bridge on conforming simplicial
meshes and the general energy-norm error estimate of `arXiv:2411.17564v2` (Section 3.1, Theorem 4
and Remark 1) under standard Lean axioms:

1. **Global-to-local Sobolev bridge and seminorms**: simplex restrictions `w2InfOnSimplex` and
   `h2OnSimplex`, exact vertex-interpolant agreement with `nodalInterpP1Zero`, and bulk/band
   seminorms `h1BulkErrorSq`, `h1BulkError`, `h1BandErrorSq`, `h1BandError`, `h2BulkSeminormSq`,
   `h2BulkSeminorm`, `w1InfBandSeminorm`, and `w2InfBandSeminorm`.
2. **General TFEM energy estimate and `D = 1` specialization**: dimension-polymorphic discrete
   error estimate `tempered_error_abstract_sharp`, sharp `(1 - D)^2` planar error bound
   `thm_FEM_modified_sharp`, Remark 1 standard-FEM specialization `rem_FEM_standard_D_eq_one`, and
   Theorem 4 `thm_FEM_modified`.

## Main declarations

* `Papers.«arxiv-2411.17564».w2InfOnSimplex`, `w2InfToH2`, `h2OnSimplex`,
  `grad_nodalInterpP1Zero_ae_eq_w2InfRep`, `grad_nodalInterpP1Zero_ae_eq_h2TriangleRep`.
* `Papers.«arxiv-2411.17564».h1BulkErrorSq`, `h1BulkError`, `h1BandErrorSq`, `h1BandError`,
  `h2BulkSeminormSq`, `h2BulkSeminorm`, `w1InfBandSeminorm`, `w2InfBandSeminorm`.
* `Papers.«arxiv-2411.17564».tempered_error_abstract_sharp`, `thm_FEM_modified_sharp`,
  `rem_FEM_standard_D_eq_one`, `thm_FEM_modified`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Section 3.1 (Theorem 4 and Remark 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Global-to-Local Sobolev Bridge and Bulk/Band Seminorms -/

section SobolevBridgeAndSeminorms

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}

/-- Inclusion `simplexOpenInterior T ≤ hmesh.openDomain` for any cell `T ∈ mesh`. -/
theorem simplexOpenInterior_le_openDomain (hmesh : IsConformingSimplicialMesh Ω mesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    FiniteElement.simplexOpenInterior T ≤ hmesh.openDomain :=
  hmesh.interior_subset hT

/-- Restriction of `u ∈ W^{2,∞}(Ω)` to `W^{2,∞}(interior T.closedInterior)` for `T ∈ mesh`. -/
def w2InfOnSimplex (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2 :=
  TauCeti.Wkp.restrictL (simplexOpenInterior_le_openDomain hmesh hT) 2 u

theorem w2InfOnSimplex_def (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    w2InfOnSimplex hmesh u hT =
      TauCeti.Wkp.restrictL (simplexOpenInterior_le_openDomain hmesh hT) 2 u := by rfl

/-- Almost-everywhere value agreement of `w2InfOnSimplex hmesh u hT` with `u`. -/
theorem value_w2InfOnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.Wkp.value 2 (w2InfOnSimplex hmesh u hT) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.value 2 u := by
  rw [w2InfOnSimplex_def]
  exact TauCeti.Wkp.value_restrictL_ae (simplexOpenInterior_le_openDomain hmesh hT) 2 u

/-- Almost-everywhere gradient agreement of `w2InfOnSimplex hmesh u hT` with `∇u`. -/
theorem gradient_w2InfOnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT)) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
  have h1 : TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT) =
      TauCeti.W1p.restrictL (simplexOpenInterior_le_openDomain hmesh hT)
        (TauCeti.Wkp.firstOrder 1 u) := by
    rw [w2InfOnSimplex_def, TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.lowerOrder_restrictL,
      TauCeti.Wkp.restrictL_one, TauCeti.Wkp.firstOrder_one]
    rfl
  rw [h1]
  exact TauCeti.W1p.gradient_restrictL_ae _ _

/-- Almost-everywhere Hessian agreement of `w2InfOnSimplex hmesh u hT` with `D^2 u`. -/
theorem iteratedGradient_w2InfOnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u hT) :
      Euc[d] → TauCeti.IteratedGradient Euc[d] 1) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.iteratedGradient 1 u := by
  rw [w2InfOnSimplex_def]
  exact TauCeti.Wkp.iteratedGradient_restrictL_ae (simplexOpenInterior_le_openDomain hmesh hT) 1 u

/-- Helper `H^1` restriction for `w2InfToH2`, typed explicitly at `TauCeti.Wkp ... 2 1` so
`TauCeti.Wkp.value_mk` and `TauCeti.Wkp.lowerOrder_mk` match under `implicit` transparency. -/
private def w2InfToH1 (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2) :
    TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) 2 1 :=
  let _ : IsFiniteMeasure (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  let μ := volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])
  let hv : MemLp (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) 2 μ :=
    (Lp.memLp (TauCeti.Wkp.value 2 u)).mono_exponent le_top
  let hg : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) 2 μ :=
    (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_exponent le_top
  TauCeti.W1p.mk (hv.toLp _) (hg.toLp _) <|
    ((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae
      (by rw [TauCeti.Wkp.value_firstOrder]; exact hv.coeFn_toLp.symm)).congr_ae_deriv <|
        hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]

/-- Canonical `L^∞ → L^2` embedding on a simplex interior: `w2InfToH2 T u ∈ H^2(int T)`. -/
def w2InfToH2 (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2) :
    TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) 2 2 :=
  let _ : IsFiniteMeasure (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  let μ := volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])
  let hh : MemLp (TauCeti.Wkp.iteratedGradient 1 u :
      Euc[d] → TauCeti.IteratedGradient Euc[d] 1) 2 μ :=
    (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)).mono_exponent le_top
  TauCeti.Wkp.mk 0 (w2InfToH1 T u) (hh.toLp _) <| by
    let hg : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) 2 μ :=
      (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_exponent le_top
    have hgrad_ae : (TauCeti.Wkp.iteratedGradient 0 (w2InfToH1 T u) : Euc[d] → Euc[d]) =ᵐ[μ]
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
      rw [TauCeti.Wkp.iteratedGradient_zero, w2InfToH1, TauCeti.W1p.gradient_mk]
      exact hg.coeFn_toLp
    have hweak := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [← TauCeti.Wkp.gradient_firstOrder_one u] at hweak
    exact (hweak.congr_ae hgrad_ae.symm).congr_ae_deriv hh.coeFn_toLp.symm

/-- `H^2` restriction of `u ∈ W^{2,∞}(Ω)` to `simplexOpenInterior T` for `T ∈ mesh`. -/
def h2OnSimplex (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) 2 2 :=
  w2InfToH2 T (w2InfOnSimplex hmesh u hT)

theorem h2OnSimplex_def (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    h2OnSimplex hmesh u hT = w2InfToH2 T (w2InfOnSimplex hmesh u hT) := by rfl

/-- Almost-everywhere value agreement of `h2OnSimplex hmesh u hT` with `u`. -/
theorem value_h2OnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.Wkp.value 2 (h2OnSimplex hmesh u hT) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.value 2 u := by
  have _ : IsFiniteMeasure (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  let hv : MemLp (TauCeti.Wkp.value 2 (w2InfOnSimplex hmesh u hT) : Euc[d] → ℝ) 2
      (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    (Lp.memLp (TauCeti.Wkp.value 2 (w2InfOnSimplex hmesh u hT))).mono_exponent le_top
  have h1 : (TauCeti.Wkp.value 2 (h2OnSimplex hmesh u hT) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.value 2 (w2InfOnSimplex hmesh u hT) := by
    rw [h2OnSimplex_def, w2InfToH2, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, w2InfToH1,
      TauCeti.W1p.value_mk]
    exact hv.coeFn_toLp
  exact h1.trans (value_w2InfOnSimplex_ae hmesh u hT)

/-- Almost-everywhere gradient agreement of `h2OnSimplex hmesh u hT` with `∇u`. -/
theorem gradient_h2OnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (h2OnSimplex hmesh u hT)) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
  have _ : IsFiniteMeasure (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  let hg : MemLp (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT)) : Euc[d] → Euc[d]) 2
      (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    (Lp.memLp (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT)))).mono_exponent le_top
  have h1 : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (h2OnSimplex hmesh u hT)) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT)) := by
    rw [h2OnSimplex_def, w2InfToH2, TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.lowerOrder_mk,
      w2InfToH1, TauCeti.W1p.gradient_mk]
    exact hg.coeFn_toLp
  exact h1.trans (gradient_w2InfOnSimplex_ae hmesh u hT)

/-- Almost-everywhere Hessian agreement of `h2OnSimplex hmesh u hT` with `D^2 u`. -/
theorem iteratedGradient_h2OnSimplex_ae (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u hT) :
      Euc[d] → TauCeti.IteratedGradient Euc[d] 1) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.iteratedGradient 1 u := by
  have _ : IsFiniteMeasure (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  let hh : MemLp (TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u hT) :
      Euc[d] → TauCeti.IteratedGradient Euc[d] 1) 2
      (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) :=
    (Lp.memLp (TauCeti.Wkp.iteratedGradient 1
      (w2InfOnSimplex hmesh u hT))).mono_exponent le_top
  have h1 : (TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u hT) :
      Euc[d] → TauCeti.IteratedGradient Euc[d] 1) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])]
      TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u hT) := by
    rw [h2OnSimplex_def, w2InfToH2, TauCeti.Wkp.iteratedGradient_mk]
    exact hh.coeFn_toLp
  exact h1.trans (iteratedGradient_w2InfOnSimplex_ae hmesh u hT)

/-- Exact agreement of `FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hT)` with
`globalLipschitzRep hmesh u u₀ hu` everywhere on `T.closedInterior`. -/
theorem w2InfRep_w2InfOnSimplex_eqOn [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    EqOn (FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hT))
      (globalLipschitzRep hmesh u u₀ hu) T.closedInterior := by
  refine FiniteElement.w2InfRep_eq_on_closedInterior_of_continuousOn T _
    (continuous_globalLipschitzRep hmesh u u₀ hu).continuousOn ?_
  have hsub := hmesh.interior_subset hT
  exact (value_w2InfOnSimplex_ae hmesh u hT).trans
    (ae_restrict_of_ae_restrict_of_subset hsub (globalLipschitzRep_ae_eq hmesh u u₀ hu).1.symm)

/-- In 2D, `FiniteElement.h2TriangleRep K (h2OnSimplex hmesh u hK)` agrees everywhere on
`K.closedInterior` with `globalLipschitzRep hmesh u u₀ hu`. -/
theorem h2TriangleRep_h2OnSimplex_eqOn
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    {K : Affine.Triangle ℝ Euc[2]} (hK : K ∈ mesh) :
    EqOn (FiniteElement.h2TriangleRep K (h2OnSimplex hmesh u hK))
      (globalLipschitzRep hmesh u u₀ hu) K.closedInterior := by
  refine FiniteElement.h2TriangleRep_eq_of_continuousOn K _
    (continuous_globalLipschitzRep hmesh u u₀ hu).continuousOn ?_
  have hsub := hmesh.interior_subset hK
  exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub
    (globalLipschitzRep_ae_eq hmesh u u₀ hu).1) (value_h2OnSimplex_ae hmesh u hK).symm

/-- On every simplex `T ∈ mesh`, the piecewise gradient of `nodalInterpP1Zero` equals a.e. the
local `w2InfRep`-nodal interpolant gradient. -/
theorem grad_nodalInterpP1Zero_ae_eq_w2InfRep [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (nodalInterpP1Zero hmesh u u₀ hu).1.grad =ᵐ[volume.restrict T.closedInterior]
      fun _ ↦ ∑ i : Fin (d + 1),
        FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hT) (T.points i) •
          FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) := by
  rw [nodalInterpP1Zero_def, coe_globalLagrangeP1Zero]
  filter_upwards [grad_globalLagrangeP1FE_ae_on_closedInterior hmesh
    (globalLipschitzRep hmesh u u₀ hu) hT] with x hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [w2InfRep_w2InfOnSimplex_eqOn hmesh u u₀ hu hT (T.point_mem_closedInterior i)]

/-- In 2D, the piecewise gradient of `nodalInterpP1Zero` on `K ∈ mesh` equals a.e. the local
`h2TriangleRep`-nodal interpolant gradient. -/
theorem grad_nodalInterpP1Zero_ae_eq_h2TriangleRep
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    {K : Affine.Triangle ℝ Euc[2]} (hK : K ∈ mesh) :
    (nodalInterpP1Zero hmesh u u₀ hu).1.grad =ᵐ[volume.restrict K.closedInterior]
      fun _ ↦ ∑ i : Fin 3,
        FiniteElement.h2TriangleRep K (h2OnSimplex hmesh u hK) (K.points i) •
          FiniteElement.affineGrad (FiniteElement.barycentricCoord K i) := by
  rw [nodalInterpP1Zero_def, coe_globalLagrangeP1Zero]
  filter_upwards [grad_globalLagrangeP1FE_ae_on_closedInterior hmesh
    (globalLipschitzRep hmesh u u₀ hu) hK] with x hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2TriangleRep_h2OnSimplex_eqOn hmesh u u₀ hu hK (K.point_mem_closedInterior i)]

/-- Squared bulk `H^1` error seminorm `|u - v_h|_{H^1(\Omega \setminus \mathcal{B})}^2`. -/
def h1BulkErrorSq [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : ℝ :=
  ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior,
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2

theorem h1BulkErrorSq_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BulkErrorSq hmesh bandMesh u v_h =
      ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2 := by rfl

/-- Bulk `H^1` error seminorm `|u - v_h|_{H^1(\Omega \setminus \mathcal{B})}`. -/
def h1BulkError [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : ℝ :=
  Real.sqrt (h1BulkErrorSq hmesh bandMesh u v_h)

theorem h1BulkError_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BulkError hmesh bandMesh u v_h = Real.sqrt (h1BulkErrorSq hmesh bandMesh u v_h) := by rfl

theorem h1BulkErrorSq_nonneg [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : 0 ≤ h1BulkErrorSq hmesh bandMesh u v_h := by
  rw [h1BulkErrorSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

theorem h1BulkError_nonneg [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : 0 ≤ h1BulkError hmesh bandMesh u v_h := by
  rw [h1BulkError_def]
  exact Real.sqrt_nonneg _

theorem h1BulkError_sq [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    (h1BulkError hmesh bandMesh u v_h) ^ 2 = h1BulkErrorSq hmesh bandMesh u v_h := by
  rw [h1BulkError_def]
  exact Real.sq_sqrt (h1BulkErrorSq_nonneg hmesh bandMesh u v_h)

/-- Squared band `H^1` error seminorm `|u - v_h|_{H^1(\mathcal{B})}^2`. -/
def h1BandErrorSq [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : ℝ :=
  ∑ T ∈ bandMesh, ∫ x in T.closedInterior,
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2

theorem h1BandErrorSq_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BandErrorSq hmesh bandMesh u v_h =
      ∑ T ∈ bandMesh, ∫ x in T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2 := by rfl

/-- Band `H^1` error seminorm `|u - v_h|_{H^1(\mathcal{B})}`. -/
def h1BandError [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : ℝ :=
  Real.sqrt (h1BandErrorSq hmesh bandMesh u v_h)

theorem h1BandError_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BandError hmesh bandMesh u v_h = Real.sqrt (h1BandErrorSq hmesh bandMesh u v_h) := by rfl

theorem h1BandErrorSq_nonneg [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : 0 ≤ h1BandErrorSq hmesh bandMesh u v_h := by
  rw [h1BandErrorSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

theorem h1BandError_nonneg [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) : 0 ≤ h1BandError hmesh bandMesh u v_h := by
  rw [h1BandError_def]
  exact Real.sqrt_nonneg _

theorem h1BandError_sq [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    (h1BandError hmesh bandMesh u v_h) ^ 2 = h1BandErrorSq hmesh bandMesh u v_h := by
  rw [h1BandError_def]
  exact Real.sq_sqrt (h1BandErrorSq_nonneg hmesh bandMesh u v_h)

private lemma integrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euc[d]} {g : Euc[d] → E} (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
  hg.norm.integrable_sq

private lemma integrable_norm_sub_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euc[d]} {f g : Euc[d] → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖f x - g x‖ ^ 2) μ :=
  (hf.sub hg).norm.integrable_sq

private lemma integrable_real_inner_of_memLp
    {μ : Measure Euc[d]} {f g : Euc[d] → Euc[d]} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ :=
  hf.integrable_inner hg

private lemma memLp_two_grad_u_on_cell [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) 2
      (volume.restrict T.closedInterior) := by
  have _ : IsFiniteMeasure (volume.restrict (interior T.closedInterior)) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
  have hmem : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) ∞
      (volume.restrict (interior T.closedInterior)) :=
    (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_measure
      (Measure.restrict_mono (hmesh.interior_subset hT) le_rfl)
  exact hmem.mono_exponent le_top

private lemma memLp_two_grad_fe_on_cell [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (v_h : ConformingP1Space hmesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    MemLp v_h.1.grad 2 (volume.restrict T.closedInterior) := by
  have _ : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (FiniteElement.isCompact_closedInterior T).measure_lt_top⟩
  exact (memLp_const _).ae_eq (grad_conformingP1_ae_eq_sum_vertex hmesh v_h hT).symm

/-- `h1BulkErrorSq` equals the set integral `∫_{Ω \ B} ‖∇u - ∇v_h‖^2 dx`. -/
theorem h1BulkErrorSq_eq_setIntegral [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BulkErrorSq hmesh bandMesh u v_h =
      ∫ x in Ω \ bandSet bandMesh,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2 := by
  rw [h1BulkErrorSq_def, setIntegral_sdiff_bandSet_eq_sum_bulk hmesh hband]
  intro T hT
  have hTm := (mem_bulkMesh_iff.mp hT).1
  exact integrable_norm_sq_of_memLp ((memLp_two_grad_u_on_cell hmesh u hTm).sub
    (memLp_two_grad_fe_on_cell hmesh v_h hTm))

/-- `h1BulkErrorSq` equals the set integral `∫_{bulkSet} ‖∇u - ∇v_h‖^2 dx`. -/
theorem h1BulkErrorSq_eq_setIntegral_bulkSet [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BulkErrorSq hmesh bandMesh u v_h =
      ∫ x in bulkSet mesh bandMesh,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2 := by
  rw [h1BulkErrorSq_eq_setIntegral hmesh hband,
    setIntegral_congr_set (sdiff_bandSet_ae_eq_bulkSet hmesh hband)]

/-- `h1BandErrorSq` equals the set integral `∫_B ‖∇u - ∇v_h‖^2 dx`. -/
theorem h1BandErrorSq_eq_setIntegral [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (v_h : ConformingP1Space hmesh) :
    h1BandErrorSq hmesh bandMesh u v_h =
      ∫ x in bandSet bandMesh,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.1.grad x‖ ^ 2 := by
  rw [h1BandErrorSq_def, setIntegral_bandSet_eq_sum_band hmesh hband]
  intro T hT
  exact integrable_norm_sq_of_memLp ((memLp_two_grad_u_on_cell hmesh u (hband hT)).sub
    (memLp_two_grad_fe_on_cell hmesh v_h (hband hT)))

/-- Squared bulk `H^2` seminorm `|u|_{H^2(\Omega \setminus \mathcal{B})}^2`. -/
def h2BulkSeminormSq (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) : ℝ :=
  ∑ T ∈ (bulkMesh mesh bandMesh).attach,
    ‖TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u (bulkMesh_subset mesh bandMesh T.2))‖ ^ 2

theorem h2BulkSeminormSq_def (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    h2BulkSeminormSq hmesh bandMesh u =
      ∑ T ∈ (bulkMesh mesh bandMesh).attach,
        ‖TauCeti.Wkp.iteratedGradient 1
          (h2OnSimplex hmesh u (bulkMesh_subset mesh bandMesh T.2))‖ ^ 2 := by rfl

/-- Bulk `H^2` seminorm `|u|_{H^2(\Omega \setminus \mathcal{B})}`. -/
def h2BulkSeminorm (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) : ℝ :=
  Real.sqrt (h2BulkSeminormSq hmesh bandMesh u)

theorem h2BulkSeminorm_def (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    h2BulkSeminorm hmesh bandMesh u = Real.sqrt (h2BulkSeminormSq hmesh bandMesh u) := by rfl

theorem h2BulkSeminormSq_nonneg (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    0 ≤ h2BulkSeminormSq hmesh bandMesh u := by
  rw [h2BulkSeminormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem h2BulkSeminorm_nonneg (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    0 ≤ h2BulkSeminorm hmesh bandMesh u := by
  rw [h2BulkSeminorm_def]
  exact Real.sqrt_nonneg _

theorem h2BulkSeminorm_sq (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    (h2BulkSeminorm hmesh bandMesh u) ^ 2 = h2BulkSeminormSq hmesh bandMesh u := by
  rw [h2BulkSeminorm_def]
  exact Real.sq_sqrt (h2BulkSeminormSq_nonneg hmesh bandMesh u)

/-- `h2BulkSeminormSq` equals the set integral `∫_{Ω \ B} ‖D^2 u x‖^2 dx`. -/
theorem h2BulkSeminormSq_eq_setIntegral [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    h2BulkSeminormSq hmesh bandMesh u =
      ∫ x in Ω \ bandSet bandMesh, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2 := by
  have hint_cell : ∀ T ∈ bulkMesh mesh bandMesh,
      IntegrableOn (fun x ↦ ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) T.closedInterior volume := by
    intro T hT
    have hTm := (mem_bulkMesh_iff.mp hT).1
    have _ : IsFiniteMeasure (volume.restrict (interior T.closedInterior)) :=
      FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
    rw [IntegrableOn, ← Measure.restrict_congr_set
      (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    have hmem : MemLp (TauCeti.Wkp.iteratedGradient 1 u :
        Euc[d] → TauCeti.IteratedGradient Euc[d] 1) ∞
        (volume.restrict (interior T.closedInterior)) :=
      (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)).mono_measure
        (Measure.restrict_mono (hmesh.interior_subset hTm) le_rfl)
    exact integrable_norm_sq_of_memLp (hmem.mono_exponent le_top)
  rw [setIntegral_sdiff_bandSet_eq_sum_bulk hmesh hband hint_cell, h2BulkSeminormSq_def]
  rw [← Finset.sum_attach (bulkMesh mesh bandMesh)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T.1)]
  exact integral_congr_ae <| (iteratedGradient_h2OnSimplex_ae hmesh u
    (bulkMesh_subset mesh bandMesh T.2)).mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx

/-- Band `W^{1,∞}` seminorm `|u|_{W^{1,∞}(\mathcal{B})} = max_{T ∈ bandMesh} ‖∇u‖_{L^∞(T)}`. -/
def w1InfBandSeminorm (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) : ℝ :=
  if hne : bandMesh.Nonempty then
    bandMesh.attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun T ↦
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u (hband T.2)))‖
  else 0

theorem w1InfBandSeminorm_of_nonempty (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) (hne : bandMesh.Nonempty)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w1InfBandSeminorm hmesh hband u =
      bandMesh.attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun T ↦
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u (hband T.2)))‖ := by
  unfold w1InfBandSeminorm
  split_ifs
  rfl

theorem w1InfBandSeminorm_nonneg (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    0 ≤ w1InfBandSeminorm hmesh hband u := by
  unfold w1InfBandSeminorm
  split_ifs with hne
  · obtain ⟨T, hT⟩ := hne
    exact (norm_nonneg _).trans (Finset.le_sup'
      (f := fun S : {S // S ∈ bandMesh} ↦
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u (hband S.2)))‖)
      (Finset.mem_attach bandMesh ⟨T, hT⟩))
  · exact le_rfl

/-- Cellwise domination `‖∇(u|_T)‖_{L^∞(T)} ≤ w1InfBandSeminorm hmesh hband u` for `T ∈ bandMesh`.
-/
theorem norm_gradient_w2InfOnSimplex_le_w1InfBandSeminorm
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    {T : MeshSimplex[d]} (hT : T ∈ bandMesh) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u (hband hT)))‖ ≤
      w1InfBandSeminorm hmesh hband u := by
  rw [w1InfBandSeminorm_of_nonempty hmesh hband ⟨T, hT⟩ u]
  exact Finset.le_sup'
    (f := fun S : {S // S ∈ bandMesh} ↦
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u (hband S.2)))‖)
    (Finset.mem_attach bandMesh ⟨T, hT⟩)

/-- Global upper bound `w1InfBandSeminorm hmesh hband u ≤ ‖∇u‖_{L^∞(Ω)}`. -/
theorem w1InfBandSeminorm_le_global (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w1InfBandSeminorm hmesh hband u ≤ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ := by
  unfold w1InfBandSeminorm
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro T _
    refine Lp.norm_top_le_of_ae_bound (norm_nonneg _) ?_
    filter_upwards [gradient_w2InfOnSimplex_ae hmesh u (hband T.2),
      ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset (hband T.2))
        (Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))]
      with x hx1 hx2
    rwa [hx1]
  · exact norm_nonneg _

/-- Band `W^{2,∞}` seminorm `|u|_{W^{2,∞}(\mathcal{B})} = max_{T ∈ bandMesh} ‖D^2 u‖_{L^∞(T)}`. -/
def w2InfBandSeminorm (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) : ℝ :=
  if hne : bandMesh.Nonempty then
    bandMesh.attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun T ↦
      ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (hband T.2))‖
  else 0

theorem w2InfBandSeminorm_of_nonempty (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) (hne : bandMesh.Nonempty)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w2InfBandSeminorm hmesh hband u =
      bandMesh.attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun T ↦
        ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (hband T.2))‖ := by
  unfold w2InfBandSeminorm
  split_ifs
  rfl

theorem w2InfBandSeminorm_nonneg (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    0 ≤ w2InfBandSeminorm hmesh hband u := by
  unfold w2InfBandSeminorm
  split_ifs with hne
  · obtain ⟨T, hT⟩ := hne
    exact (norm_nonneg _).trans (Finset.le_sup'
      (f := fun S : {S // S ∈ bandMesh} ↦
        ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (hband S.2))‖)
      (Finset.mem_attach bandMesh ⟨T, hT⟩))
  · exact le_rfl

/-- Cellwise domination `‖D^2(u|_T)‖_{L^∞(T)} ≤ w2InfBandSeminorm hmesh hband u` for `T ∈ bandMesh`.
-/
theorem norm_iteratedGradient_w2InfOnSimplex_le_w2InfBandSeminorm
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    {T : MeshSimplex[d]} (hT : T ∈ bandMesh) :
    ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (hband hT))‖ ≤
      w2InfBandSeminorm hmesh hband u := by
  rw [w2InfBandSeminorm_of_nonempty hmesh hband ⟨T, hT⟩ u]
  exact Finset.le_sup'
    (f := fun S : {S // S ∈ bandMesh} ↦
      ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (hband S.2))‖)
    (Finset.mem_attach bandMesh ⟨T, hT⟩)

/-- Global upper bound `w2InfBandSeminorm hmesh hband u ≤ ‖D^2 u‖_{L^∞(Ω)}`. -/
theorem w2InfBandSeminorm_le_global (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w2InfBandSeminorm hmesh hband u ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  unfold w2InfBandSeminorm
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro T _
    refine Lp.norm_top_le_of_ae_bound (norm_nonneg _) ?_
    filter_upwards [iteratedGradient_w2InfOnSimplex_ae hmesh u (hband T.2),
      ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset (hband T.2))
        (Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient 1 u))]
      with x hx1 hx2
    rwa [hx1]
  · exact norm_nonneg _

/-- Singleton evaluation of `w1InfBandSeminorm` when `bandMesh = {T}`. -/
@[simp, grind =]
theorem w1InfBandSeminorm_singleton (hmesh : IsConformingSimplicialMesh Ω mesh)
    {T : MeshSimplex[d]} (hband : ({T} : Finset MeshSimplex[d]) ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w1InfBandSeminorm hmesh hband u =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
        (w2InfOnSimplex hmesh u (hband (Finset.mem_singleton_self T))))‖ := by
  refine le_antisymm ?_
    (norm_gradient_w2InfOnSimplex_le_w1InfBandSeminorm hmesh hband u (Finset.mem_singleton_self T))
  rw [w1InfBandSeminorm_of_nonempty hmesh hband (Finset.singleton_nonempty T) u,
    Finset.sup'_le_iff]
  rintro ⟨S, hS⟩ _
  have hST : S = T := Finset.mem_singleton.mp hS
  subst hST
  rfl

/-- Singleton evaluation of `w2InfBandSeminorm` when `bandMesh = {T}`. -/
@[simp, grind =]
theorem w2InfBandSeminorm_singleton (hmesh : IsConformingSimplicialMesh Ω mesh)
    {T : MeshSimplex[d]} (hband : ({T} : Finset MeshSimplex[d]) ⊆ mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w2InfBandSeminorm hmesh hband u =
      ‖TauCeti.Wkp.iteratedGradient 1
        (w2InfOnSimplex hmesh u (hband (Finset.mem_singleton_self T)))‖ := by
  refine le_antisymm ?_
    (norm_iteratedGradient_w2InfOnSimplex_le_w2InfBandSeminorm hmesh hband u
      (Finset.mem_singleton_self T))
  rw [w2InfBandSeminorm_of_nonempty hmesh hband (Finset.singleton_nonempty T) u,
    Finset.sup'_le_iff]
  rintro ⟨S, hS⟩ _
  have hST : S = T := Finset.mem_singleton.mp hS
  subst hST
  rfl

end SobolevBridgeAndSeminorms

/-! ### 2. General Tempered FEM Error Estimate (Theorem 4 & Remark 1) -/

section TheoremFourAndRemarkOne

/-- General-dimension discrete error equation `\eqref{thm:FEM_modified:4}` and sharp `(1 - D)^2`
abstract error estimate on `ξ_h = Π_h u - u_h` and `u - u_h` given bulk and band interpolation
bounds. -/
theorem tempered_error_abstract_sharp {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) {D : ℝ} (hD : 0 < D)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh D f u_h)
    {E_bulk E_band : ℝ}
    (hbulk_interp : h1BulkErrorSq hmesh bandMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤ E_bulk)
    (hband_interp : h1BandErrorSq hmesh bandMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤ E_band) :
    h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
      4 * E_bulk +
        (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) *
          (w1InfBandSeminorm hmesh hband u) ^ 2 +
        6 * D * E_band := by
  let uI : ConformingP1Space hmesh := nodalInterpP1Zero hmesh u u₀ hu
  let ξ_h : ConformingP1Space hmesh := uI - u_h
  have hgrad_u_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict Ω] TauCeti.W1p.gradient u₀.1 := by
    have hval_ae : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → ℝ) =ᵐ[
        volume.restrict Ω] TauCeti.W1p.value u₀.1 := by
      simpa [TauCeti.Wkp.value_firstOrder] using hu
    exact (((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae hval_ae).ae_eq
      (TauCeti.W1p.hasWeakFDerivOn u₀.1)).mono fun _ hx ↦
        (InnerProductSpace.toDual ℝ Euc[d]).injective hx
  -- Step 1: Subtract weak Poisson and TFEM equations at `v_h = ξ_h` (`\eqref{thm:FEM_modified:1}`)
  have htfem_eq : ∀ v_h : ConformingP1Space hmesh,
      temperedBilinearForm hmesh bandMesh D u_h v_h = ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x := by
    rwa [← isTemperedFEMSolution_def]
  have hdiff : (∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
      temperedBilinearForm hmesh bandMesh D u_h ξ_h = 0 := by
    have h1 : (∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) =
        ∫ x in Ω, ⟪TauCeti.W1p.gradient u₀.1 x, ξ_h.1.grad x⟫ :=
      integral_congr_ae (hgrad_u_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [h1, hweak.integral_inner_gradient_conformingP1 ξ_h, htfem_eq ξ_h]
    exact sub_self _
  have hξ_grad : ξ_h.1.grad = fun x ↦ uI.1.grad x - u_h.1.grad x := by
    funext x
    rw [← FiniteElement.ConformingFE.gradLM_apply, Submodule.coe_sub, map_sub]
    rfl
  have hint_uξ : IntegrableOn
      (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) Ω volume := by
    have hu_lp : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) 2
        (volume.restrict Ω) :=
      (Lp.memLp (TauCeti.W1p.gradient u₀.1)).ae_eq hgrad_u_ae.symm
    have hξ_lp : MemLp ξ_h.1.grad 2 (volume.restrict Ω) :=
      (Lp.memLp (TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh ξ_h).1)).ae_eq
        (gradient_conformingP1ToW1p0_ae hmesh ξ_h)
    exact hu_lp.integrable_inner hξ_lp
  have hbulk_int : ∀ T ∈ bulkMesh mesh bandMesh,
      IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
        ξ_h.1.grad x⟫) T.closedInterior volume := fun T hT ↦
    ((memLp_two_grad_u_on_cell hmesh u (mem_bulkMesh_iff.mp hT).1).sub
      (memLp_two_grad_fe_on_cell hmesh uI (mem_bulkMesh_iff.mp hT).1)).integrable_inner
      (memLp_two_grad_fe_on_cell hmesh ξ_h (mem_bulkMesh_iff.mp hT).1)
  have hband_uξ_int : ∀ T ∈ bandMesh,
      IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫)
        T.closedInterior volume := fun T hT ↦
    (memLp_two_grad_u_on_cell hmesh u (hband hT)).integrable_inner
      (memLp_two_grad_fe_on_cell hmesh ξ_h (hband hT))
  have hband_errξ_int : ∀ T ∈ bandMesh,
      IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
        ξ_h.1.grad x⟫) T.closedInterior volume := fun T hT ↦
    ((memLp_two_grad_u_on_cell hmesh u (hband hT)).sub
      (memLp_two_grad_fe_on_cell hmesh uI (hband hT))).integrable_inner
      (memLp_two_grad_fe_on_cell hmesh ξ_h (hband hT))
  -- Step 2: Energy identity `\eqref{thm:FEM_modified:4}` + `\eqref{thm:FEM_modified:6}`
  let normSqBulk := ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2
  let normSqBand := ∑ T ∈ bandMesh, ∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2
  let termStar := ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior,
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫
  let termA := (1 - D) * ∑ T ∈ bandMesh, ∫ x in T.closedInterior,
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫
  let termB := D * ∑ T ∈ bandMesh, ∫ x in T.closedInterior,
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫
  have henergy : normSqBulk + D * normSqBand = -(termStar + termA + termB) := by
    have hsplit_u := setIntegral_eq_sum_bulk_add_sum_band hmesh hband hint_uξ
    have hsplit_tfem := temperedBilinearForm_eq_bulk_add_band hmesh hband D u_h ξ_h
    rw [hsplit_u, hsplit_tfem] at hdiff
    have hbulk_alg : ∀ T ∈ bulkMesh mesh bandMesh,
        (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) +
          (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫) =
          (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
          ∫ x in T.closedInterior, ⟪u_h.1.grad x, ξ_h.1.grad x⟫ := by
      intro T hT
      have hTm := (mem_bulkMesh_iff.mp hT).1
      have hi1 := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
      have hi2 := hbulk_int T hT
      have hi3 := integrable_real_inner_of_memLp (memLp_two_grad_u_on_cell hmesh u hTm)
        (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
      have hi4 := integrable_real_inner_of_memLp (memLp_two_grad_fe_on_cell hmesh u_h hTm)
        (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
      rw [← integral_add hi1 hi2, ← integral_sub hi3 hi4]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, hξ_grad]
      dsimp only
      rw [inner_sub_left, inner_sub_left]
      ring
    have hband_alg : ∀ T ∈ bandMesh,
        D * (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) +
          (1 - D) * (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) +
          D * (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫) =
          (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
          D * (∫ x in T.closedInterior, ⟪u_h.1.grad x, ξ_h.1.grad x⟫) := by
      intro T hT
      have hTm := hband hT
      have hi1 := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
      have hi2 := hband_uξ_int T hT
      have hi3 := hband_errξ_int T hT
      have hi4 := integrable_real_inner_of_memLp (memLp_two_grad_fe_on_cell hmesh u_h hTm)
        (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
      have hLHS : D * (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) +
            (1 - D) * (∫ x in T.closedInterior,
              ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) +
            D * (∫ x in T.closedInterior,
              ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫) =
          ∫ x in T.closedInterior,
            ((D * ‖ξ_h.1.grad x‖ ^ 2 +
              (1 - D) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) +
              D * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
                ξ_h.1.grad x⟫) := by
        have hi12 : Integrable (fun x ↦ D * ‖ξ_h.1.grad x‖ ^ 2 +
            (1 - D) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫)
            (volume.restrict T.closedInterior) :=
          (hi1.const_mul D).add (hi2.const_mul (1 - D))
        rw [integral_add hi12 (hi3.const_mul D),
          integral_add (hi1.const_mul D) (hi2.const_mul (1 - D)),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hRHS : (∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
            D * (∫ x in T.closedInterior, ⟪u_h.1.grad x, ξ_h.1.grad x⟫) =
          ∫ x in T.closedInterior,
            (⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫ -
              D * ⟪u_h.1.grad x, ξ_h.1.grad x⟫) := by
        rw [integral_sub hi2 (hi4.const_mul D), integral_const_mul]
      rw [hLHS, hRHS]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, hξ_grad]
      dsimp only
      rw [inner_sub_left, inner_sub_left]
      ring
    have hsum_bulk : normSqBulk + termStar =
        (∑ T ∈ bulkMesh mesh bandMesh,
          ∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
        ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, ⟪u_h.1.grad x, ξ_h.1.grad x⟫ := by
      dsimp only [normSqBulk, termStar]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hbulk_alg
    have hsum_band : D * normSqBand + termA + termB =
        (∑ T ∈ bandMesh,
          ∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫) -
        D * (∑ T ∈ bandMesh, ∫ x in T.closedInterior, ⟪u_h.1.grad x, ξ_h.1.grad x⟫) := by
      dsimp only [normSqBand, termA, termB]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hband_alg
    linarith
  -- Step 3: Estimate `|termStar|` (`\eqref{thm:FEM_modified:5}`, Young with `r = 1`)
  have hstar_le : |termStar| ≤ (1 / 2) * h1BulkErrorSq hmesh bandMesh u uI +
      (1 / 2) * normSqBulk := by
    dsimp only [termStar, normSqBulk]
    rw [h1BulkErrorSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT ↦ ?_)
    have hTm := (mem_bulkMesh_iff.mp hT).1
    have hi_err := integrable_norm_sub_sq_of_memLp (memLp_two_grad_u_on_cell hmesh u hTm)
      (memLp_two_grad_fe_on_cell hmesh uI hTm)
    have hi_ξ := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
    calc |∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫|
        ≤ ∫ x in T.closedInterior,
            ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
              ξ_h.1.grad x⟫‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in T.closedInterior,
            ((1 / 2) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ ^ 2 +
              (1 / 2) * ‖ξ_h.1.grad x‖ ^ 2) := by
          refine integral_mono_ae (hbulk_int T hT).norm
            ((hi_err.const_mul (1 / 2)).add (hi_ξ.const_mul (1 / 2))) (.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          have hcs := abs_real_inner_le_norm
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x) (ξ_h.1.grad x)
          have hy := young_ineq (a := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.1.grad x‖) (b := ‖ξ_h.1.grad x‖) (r := 1) one_pos
          linarith
      _ = (1 / 2) * (∫ x in T.closedInterior,
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ ^ 2) +
          (1 / 2) * (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) := by
          rw [integral_add (hi_err.const_mul _) (hi_ξ.const_mul _), integral_const_mul,
            integral_const_mul]
  -- Step 4: Estimate `|termA|` with exact `(1 - D)^2` factor (`\eqref{thm:FEM_modified:7}`)
  have hA_le : |termA| ≤ (1 - D) ^ 2 * (1 / D) * volume.real (bandSet bandMesh) *
      (w1InfBandSeminorm hmesh hband u) ^ 2 + (D / 4) * normSqBand := by
    dsimp only [termA, normSqBand]
    rw [abs_mul, volume_real_bandSet hmesh hband, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    have hmul_sum : |1 - D| * |∑ T ∈ bandMesh, ∫ x in T.closedInterior,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫| ≤
        ∑ T ∈ bandMesh, |1 - D| * |∫ x in T.closedInterior,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫| := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    refine hmul_sum.trans (Finset.sum_le_sum fun T hT ↦ ?_)
    have hTm := hband hT
    have hi_ξ := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
    have hconst_int : IntegrableOn (fun _ : Euc[d] ↦ (1 - D) ^ 2 * (1 / D) *
        (w1InfBandSeminorm hmesh hband u) ^ 2) T.closedInterior volume :=
      continuousOn_const.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    have hae_norm : ∀ᵐ x ∂volume.restrict T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ≤
          w1InfBandSeminorm hmesh hband u := by
      rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      filter_upwards [gradient_w2InfOnSimplex_ae hmesh u hTm,
        Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hTm)))] with x hx1 hx2
      rw [← hx1]
      exact hx2.trans (norm_gradient_w2InfOnSimplex_le_w1InfBandSeminorm hmesh hband u hT)
    calc |1 - D| * |∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫|
        ≤ |1 - D| * ∫ x in T.closedInterior,
            ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫‖ := by
          nth_rw 2 [← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)
      _ = ∫ x in T.closedInterior, |1 - D| *
            ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫‖ := by
          rw [integral_const_mul]
      _ ≤ ∫ x in T.closedInterior,
            ((1 - D) ^ 2 * (1 / D) * (w1InfBandSeminorm hmesh hband u) ^ 2 +
              (D / 4) * ‖ξ_h.1.grad x‖ ^ 2) := by
          refine integral_mono_ae ((hband_uξ_int T hT).norm.const_mul _)
            (hconst_int.add (hi_ξ.const_mul _)) (hae_norm.mono fun x hx ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          have hcs := abs_real_inner_le_norm
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) (ξ_h.1.grad x)
          have h1 : |1 - D| * |⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
              ξ_h.1.grad x⟫| ≤
              (|1 - D| * w1InfBandSeminorm hmesh hband u) * ‖ξ_h.1.grad x‖ := by
            calc |1 - D| * |⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, ξ_h.1.grad x⟫|
                ≤ |1 - D| * (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ *
                    ‖ξ_h.1.grad x‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
              _ ≤ |1 - D| * (w1InfBandSeminorm hmesh hband u * ‖ξ_h.1.grad x‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (abs_nonneg _)
              _ = (|1 - D| * w1InfBandSeminorm hmesh hband u) * ‖ξ_h.1.grad x‖ := by ring
          have hy := young_ineq (a := |1 - D| * w1InfBandSeminorm hmesh hband u)
            (b := ‖ξ_h.1.grad x‖) (r := D / 2) (by positivity)
          have hsimp : (|1 - D| * w1InfBandSeminorm hmesh hband u) ^ 2 / (2 * (D / 2)) +
              (D / 2) * ‖ξ_h.1.grad x‖ ^ 2 / 2 =
              (1 - D) ^ 2 * (1 / D) * (w1InfBandSeminorm hmesh hband u) ^ 2 +
                (D / 4) * ‖ξ_h.1.grad x‖ ^ 2 := by
            rw [mul_pow, sq_abs]; field_simp [hD.ne']; ring
          linarith
      _ = (1 - D) ^ 2 * (1 / D) * volume.real T.closedInterior *
            (w1InfBandSeminorm hmesh hband u) ^ 2 +
          (D / 4) * ∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2 := by
          rw [integral_add hconst_int (hi_ξ.const_mul _), setIntegral_const, smul_eq_mul,
            integral_const_mul]; ring
  -- Step 5: Estimate `|termB|` (`\eqref{thm:FEM_modified:8}`, Young with `r = 1 / 2`)
  have hB_le : |termB| ≤ D * h1BandErrorSq hmesh bandMesh u uI + (D / 4) * normSqBand := by
    dsimp only [termB, normSqBand]
    rw [abs_mul, abs_of_pos hD, h1BandErrorSq_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hmul_sum : D * |∑ T ∈ bandMesh, ∫ x in T.closedInterior,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫| ≤
        ∑ T ∈ bandMesh, D * |∫ x in T.closedInterior,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫| := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hD.le
    refine hmul_sum.trans (Finset.sum_le_sum fun T hT ↦ ?_)
    have hTm := hband hT
    have hi_err := integrable_norm_sub_sq_of_memLp (memLp_two_grad_u_on_cell hmesh u hTm)
      (memLp_two_grad_fe_on_cell hmesh uI hTm)
    have hi_ξ := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
    calc D * |∫ x in T.closedInterior,
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x, ξ_h.1.grad x⟫|
        ≤ D * ∫ x in T.closedInterior,
            ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
              ξ_h.1.grad x⟫‖ := by
          rw [← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hD.le
      _ = ∫ x in T.closedInterior, D *
            ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x,
              ξ_h.1.grad x⟫‖ := by
          rw [integral_const_mul]
      _ ≤ ∫ x in T.closedInterior,
            (D * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ ^ 2 +
              (D / 4) * ‖ξ_h.1.grad x‖ ^ 2) := by
          refine integral_mono_ae ((hband_errξ_int T hT).norm.const_mul D)
            ((hi_err.const_mul D).add (hi_ξ.const_mul (D / 4))) (.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          have hcs := abs_real_inner_le_norm
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x) (ξ_h.1.grad x)
          have hy := young_ineq (a := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            uI.1.grad x‖) (b := ‖ξ_h.1.grad x‖) (r := 1 / 2) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left (hcs.trans hy) hD.le
          linarith
      _ = D * (∫ x in T.closedInterior,
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ ^ 2) +
          (D / 4) * (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) := by
          rw [integral_add (hi_err.const_mul D) (hi_ξ.const_mul (D / 4)), integral_const_mul,
            integral_const_mul]
  -- Step 6: Combine to obtain `\eqref{thm:FEM_modified:9}`
  have hξ_bound : (1 / 2) * normSqBulk + (D / 2) * normSqBand ≤
      (1 / 2) * h1BulkErrorSq hmesh bandMesh u uI +
        (1 - D) ^ 2 * (1 / D) * volume.real (bandSet bandMesh) *
          (w1InfBandSeminorm hmesh hband u) ^ 2 +
        D * h1BandErrorSq hmesh bandMesh u uI := by
    have habs_tot : -(termStar + termA + termB) ≤ |termStar| + |termA| + |termB| := by
      linarith [neg_le_abs termStar, neg_le_abs termA, neg_le_abs termB]
    linarith
  -- Step 7: Triangle inequality `u - u_h = (u - Π_h u) + ξ_h` (`\eqref{thm:FEM_modified:11}`)
  have htri_cell : ∀ {T : MeshSimplex[d]}, T ∈ mesh →
      ∫ x in T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.1.grad x‖ ^ 2 ≤
        2 * (∫ x in T.closedInterior,
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ ^ 2) +
        2 * (∫ x in T.closedInterior, ‖ξ_h.1.grad x‖ ^ 2) := fun {T} hTm ↦ by
    have hi_u := integrable_norm_sub_sq_of_memLp (memLp_two_grad_u_on_cell hmesh u hTm)
      (memLp_two_grad_fe_on_cell hmesh u_h hTm)
    have hi_p := integrable_norm_sub_sq_of_memLp (memLp_two_grad_u_on_cell hmesh u hTm)
      (memLp_two_grad_fe_on_cell hmesh uI hTm)
    have hi_ξ := integrable_norm_sq_of_memLp (memLp_two_grad_fe_on_cell hmesh ξ_h hTm)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi_p.const_mul 2) (hi_ξ.const_mul 2)]
    refine integral_mono_ae hi_u ((hi_p.const_mul 2).add (hi_ξ.const_mul 2)) (.of_forall fun x ↦ ?_)
    dsimp only
    have hsplit : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.1.grad x =
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x) + ξ_h.1.grad x := by
      rw [hξ_grad]; dsimp only; abel
    rw [hsplit]
    have h1 := norm_add_le
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x) (ξ_h.1.grad x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg
      (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - uI.1.grad x‖ - ‖ξ_h.1.grad x‖)]
  have hbulk_tri : h1BulkErrorSq hmesh bandMesh u u_h ≤
      2 * h1BulkErrorSq hmesh bandMesh u uI + 2 * normSqBulk := by
    rw [h1BulkErrorSq_def, h1BulkErrorSq_def]
    dsimp only [normSqBulk]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦ htri_cell (mem_bulkMesh_iff.mp hT).1
  have hband_tri : h1BandErrorSq hmesh bandMesh u u_h ≤
      2 * h1BandErrorSq hmesh bandMesh u uI + 2 * normSqBand := by
    rw [h1BandErrorSq_def, h1BandErrorSq_def]
    dsimp only [normSqBand]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦ htri_cell (hband hT)
  have hmul_D := mul_le_mul_of_nonneg_left hband_tri hD.le
  have h1 : h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
      4 * h1BulkErrorSq hmesh bandMesh u uI +
        (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) *
          (w1InfBandSeminorm hmesh hband u) ^ 2 +
        6 * D * h1BandErrorSq hmesh bandMesh u uI := by
    have hcoef : (1 - D) ^ 2 * (4 / D) = 4 * ((1 - D) ^ 2 * (1 / D)) := by ring
    rw [hcoef]; linarith
  have hE1 : 4 * h1BulkErrorSq hmesh bandMesh u uI ≤ 4 * E_bulk := by linarith
  have hE2 : 6 * D * h1BandErrorSq hmesh bandMesh u uI ≤ 6 * D * E_band :=
    mul_le_mul_of_nonneg_left hband_interp (by positivity)
  linarith

private lemma h1BulkErrorSq_nodalInterp_le_2D
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    {α₀ h : ℝ} (hα₀ : α₀ < Real.pi)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1) :
    h1BulkErrorSq hmesh bandMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤
      (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 *
        h2BulkSeminormSq hmesh bandMesh u := by
  rw [h1BulkErrorSq_def, h2BulkSeminormSq_def, Finset.mul_sum,
    ← Finset.sum_attach (bulkMesh mesh bandMesh)]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  have hKm := bulkMesh_subset mesh bandMesh K.2
  have hcongr : ∫ x in K.1.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2 =
      ∫ x in K.1.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (h2OnSimplex hmesh u hKm)) x -
          ∑ i : Fin 3, FiniteElement.h2TriangleRep K.1 (h2OnSimplex hmesh u hKm) (K.1.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord K.1 i)‖ ^ 2 := by
    rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K.1),
      ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K.1)]
    refine integral_congr_ae ?_
    filter_upwards [gradient_h2OnSimplex_ae hmesh u hKm,
      Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K.1) ▸
        grad_nodalInterpP1Zero_ae_eq_h2TriangleRep hmesh u u₀ hu hKm] with x hxg hxp
    rw [hxg, hxp]
  rw [hcongr]
  have hba := FiniteElement.setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le
    (hbulk_ang K.1 K.2) hα₀ (h2OnSimplex hmesh u hKm)
  have hd_pos : 0 < Metric.diam K.1.closedInterior := FiniteElement.diam_closedInterior_pos K.1
  have hCI_nn : 0 ≤ FiniteElement.maxAngleInterpConst α₀ :=
    (FiniteElement.maxAngleInterpConst_pos hα₀).le
  refine hba.trans ?_
  calc (FiniteElement.maxAngleInterpConst α₀ * Metric.diam K.1.closedInterior *
          ‖TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u hKm)‖) ^ 2
      ≤ (FiniteElement.maxAngleInterpConst α₀ * h *
          ‖TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u hKm)‖) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbulk_diam K.1 K.2) hCI_nn) (norm_nonneg _)
    _ = (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 *
          ‖TauCeti.Wkp.iteratedGradient 1 (h2OnSimplex hmesh u hKm)‖ ^ 2 := by ring

private lemma h1BandErrorSq_nodalInterp_le_2D
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {h hbar C_c : ℝ} (hhbar_pos : 0 < hbar) (hCc : 2 ≤ C_c)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1) :
    h1BandErrorSq hmesh bandMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤
      volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
        (w2InfBandSeminorm hmesh hband u) ^ 2 := by
  rw [h1BandErrorSq_def, volume_real_bandSet hmesh hband, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hKm := hband hK
  let uK := w2InfOnSimplex hmesh u hKm
  let G_I := ∑ i : Fin 3, FiniteElement.w2InfRep K uK (K.points i) •
    FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)
  have hlem := (lem_circum K (hband_diam K hK) hhbar_pos (hband_alt K hK) uK).2.2
  have hM_le : ‖TauCeti.Wkp.iteratedGradient 1 uK‖ ≤ w2InfBandSeminorm hmesh hband u :=
    norm_iteratedGradient_w2InfOnSimplex_le_w2InfBandSeminorm hmesh hband u hK
  have h2_le_Cc : 2 * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 uK‖ ≤
      C_c * (h ^ 2 / hbar) * w2InfBandSeminorm hmesh hband u := by
    have hrat_nn : 0 ≤ h ^ 2 / hbar := by positivity
    calc 2 * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 uK‖
        ≤ C_c * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 uK‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hrat_nn) (norm_nonneg _)
      _ ≤ C_c * (h ^ 2 / hbar) * w2InfBandSeminorm hmesh hband u :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
  have hbound_inf : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2]))
        G_I‖ ≤ C_c * (h ^ 2 / hbar) * w2InfBandSeminorm hmesh hband u := hlem.trans h2_le_Cc
  have hconst_int : IntegrableOn
      (fun _ : Euc[2] ↦ C_c ^ 2 * (h ^ 4 / hbar ^ 2) * (w2InfBandSeminorm hmesh hband u) ^ 2)
      K.closedInterior volume :=
    continuousOn_const.integrableOn_compact (FiniteElement.isCompact_closedInterior K)
  have hi_err := integrable_norm_sq_of_memLp ((memLp_two_grad_u_on_cell hmesh u hKm).sub
    (memLp_two_grad_fe_on_cell hmesh (nodalInterpP1Zero hmesh u u₀ hu) hKm))
  have hae_le : ∀ᵐ x ∂volume.restrict K.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
          (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2 ≤
        C_c ^ 2 * (h ^ 4 / hbar ^ 2) * (w2InfBandSeminorm hmesh hband u) ^ 2 := by
    rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K)]
    filter_upwards [gradient_w2InfOnSimplex_ae hmesh u hKm,
      Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior K) ▸
        grad_nodalInterpP1Zero_ae_eq_w2InfRep hmesh u u₀ hu hKm,
      Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2])) G_I),
      Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK))
        (MeasureTheory.Lp.const ∞
          (volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2])) G_I),
      Lp.coeFn_const ∞
        (volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2])) G_I]
      with x hxg hxp hnorm hsub hconst
    rw [← hxg, hxp]
    have hpt : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uK) x - G_I‖ ≤
        C_c * (h ^ 2 / hbar) * w2InfBandSeminorm hmesh hband u := by
      have h1 := hnorm.trans hbound_inf
      rwa [hsub, Pi.sub_apply, hconst] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    refine hsq.trans_eq ?_
    ring
  calc ∫ x in K.closedInterior,
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2
      ≤ ∫ _x in K.closedInterior,
          C_c ^ 2 * (h ^ 4 / hbar ^ 2) * (w2InfBandSeminorm hmesh hband u) ^ 2 :=
        integral_mono_ae hi_err hconst_int hae_le
    _ = volume.real K.closedInterior * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
          (w2InfBandSeminorm hmesh hband u) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]; ring

/-- Sharp `(1 - D)^2` form of Theorem 4 (`\label{thm:FEM_modified}`): valid for every `0 < D`
(including `D = 1`, where the consistency term vanishes identically) and any circumradius constant
`2 ≤ C_c` (in particular `C_c = 2` and `C_c = FiniteElement.planarCircumradiusConst`). -/
theorem thm_FEM_modified_sharp
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {D α₀ h hbar C_c : ℝ}
    (hD : 0 < D) (hα₀ : α₀ < Real.pi) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh D f u_h) :
    h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 * h2BulkSeminormSq hmesh bandMesh u +
      (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) *
        (w1InfBandSeminorm hmesh hband u) ^ 2 +
      6 * D * volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
        (w2InfBandSeminorm hmesh hband u) ^ 2 := by
  have h1 := tempered_error_abstract_sharp hmesh hband hD hu hweak htfem
    (h1BulkErrorSq_nodalInterp_le_2D hmesh hα₀ hbulk_ang hbulk_diam u u₀ hu)
    (h1BandErrorSq_nodalInterp_le_2D hmesh hband hhbar hCc hband_diam hband_alt u u₀ hu)
  linarith

/-- **Remark 1 (`\label{rem:FEM}`)**: for standard FEM (`D = 1`), the consistency term `(A)`
vanishes identically; hence whenever `|B| ≤ hbar * L` and `c * h ^ 2 ≤ hbar` (`0 < c`), standard
FEM achieves optimal `O(h^2)` squared `H^1(Ω)` error. -/
theorem rem_FEM_standard_D_eq_one
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {α₀ h hbar C_c L c : ℝ}
    (hα₀ : α₀ < Real.pi) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    {u_h : ConformingP1Space hmesh}
    (hfem : IsTemperedFEMSolution hmesh bandMesh 1 f u_h)
    (hvol : volume.real (bandSet bandMesh) ≤ hbar * L)
    (hc : 0 < c) (hwidth : c * h ^ 2 ≤ hbar) :
    h1BulkErrorSq hmesh bandMesh u u_h + h1BandErrorSq hmesh bandMesh u u_h ≤
      (4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h2BulkSeminormSq hmesh bandMesh u +
        6 * (L / c) * C_c ^ 2 * (w2InfBandSeminorm hmesh hband u) ^ 2) * h ^ 2 := by
  have hsh := thm_FEM_modified_sharp hmesh hband one_pos hα₀ hhbar hCc hbulk_ang hbulk_diam
    hband_diam hband_alt hu hweak hfem
  rw [one_mul, sub_self, zero_pow two_ne_zero] at hsh
  have hband_ratio : volume.real (bandSet bandMesh) * (h ^ 4 / hbar ^ 2) ≤ (L / c) * h ^ 2 := by
    have hinv : h ^ 2 / hbar ≤ 1 / c := by
      rw [div_le_div_iff₀ hhbar hc]; linarith
    have hL_nn : 0 ≤ L := by
      have h0 : 0 ≤ hbar * L := ENNReal.toReal_nonneg.trans hvol
      nlinarith
    calc volume.real (bandSet bandMesh) * (h ^ 4 / hbar ^ 2)
        ≤ (hbar * L) * (h ^ 4 / hbar ^ 2) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = L * (h ^ 2 / hbar) * h ^ 2 := by field_simp [hhbar.ne']
      _ ≤ L * (1 / c) * h ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hL_nn) (sq_nonneg h)
      _ = (L / c) * h ^ 2 := by ring
  have h6 : 6 * 1 * volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
      (w2InfBandSeminorm hmesh hband u) ^ 2 ≤
      6 * (L / c) * C_c ^ 2 * (w2InfBandSeminorm hmesh hband u) ^ 2 * h ^ 2 := by
    have hcoeff : 0 ≤ 6 * C_c ^ 2 * (w2InfBandSeminorm hmesh hband u) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hband_ratio hcoeff
    linarith
  linarith

/-- **Theorem 4 (`\label{thm:FEM_modified}`, `\eqref{thm:FEM_modified:est}`)**: general tempered
FEM energy-norm error estimate for `0 < D ≤ 1` and any planar circumradius constant `2 ≤ C_c`
(in particular `C_c = FiniteElement.planarCircumradiusConst` and `C_c = 2`). -/
theorem thm_FEM_modified
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {D α₀ h hbar C_c : ℝ}
    (hD : 0 < D) (hD1 : D ≤ 1) (hα₀ : α₀ < Real.pi) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh D f u_h) :
    h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
      4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 * h2BulkSeminormSq hmesh bandMesh u +
      (4 / D) * volume.real (bandSet bandMesh) * (w1InfBandSeminorm hmesh hband u) ^ 2 +
      6 * D * volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
        (w2InfBandSeminorm hmesh hband u) ^ 2 := by
  have hsh := thm_FEM_modified_sharp hmesh hband hD hα₀ hhbar hCc hbulk_ang hbulk_diam
    hband_diam hband_alt hu hweak htfem
  have h1D : (1 - D) ^ 2 ≤ 1 := by nlinarith
  have hmid : (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) *
      (w1InfBandSeminorm hmesh hband u) ^ 2 ≤
      (4 / D) * volume.real (bandSet bandMesh) * (w1InfBandSeminorm hmesh hband u) ^ 2 := by
    have hnn : 0 ≤ (4 / D) * volume.real (bandSet bandMesh) *
        (w1InfBandSeminorm hmesh hband u) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1D hnn
    linarith
  linarith

end TheoremFourAndRemarkOne

end Papers.arxiv_2411_17564

end
