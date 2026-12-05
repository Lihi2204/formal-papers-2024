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

public import Papers.arxiv_2411_17564.BandConvergence

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 3D Tetrahedral Slab Extension and Plane-Strain Linear Elasticity

This module formalizes the 3D thin-slab extension (`main.tex:838–865`) and Section 4.1
plane-strain linear elasticity tensors and tempering (`main.tex:989–1038`) of `arXiv:2411.17564v2`
under standard Lean axioms:

1. **Lemma 7 (`\label{lem:circum_3D}`, `main.tex:844–865`) and 3D Thin-Slab Extension**:
   `lem_circum_3D` (connecting Baidakova's `R / sin φ` estimate with `h^2 / (2 * hbar)` and the
   sharp `5 / 2` bound), `slabOptDUnclipped3D`, `slabOptD3D`, `slabErrorConst3D`,
   `thm_FEM_modified_3D`, `thm_FEM_modified_slab_opt_3D` (`O(h)` convergence for `D ~ hbar / h^2`),
   and `jminOpt_3D_eq` (`J / D_unc ~ h ^ 4`).
2. **Section 4.1 Plane-Strain Linear Elasticity (`main.tex:989–1038`)**:
   `infinitesimalStrain`, `hookePlaneStrain`, coercivity `trace_mul_hookePlaneStrain_ge`,
   `vonMisesStress` (symmetric definiteness), and `temperedLocalElasticityStiffness` scaling by
   `|jacDet E| / max |jacDet E| Jmin`.

## Main declarations

* `Papers.«arxiv-2411.17564».lem_circum_3D`, `slabOptDUnclipped3D`, `slabOptD3D`,
  `slabErrorConst3D`, `thm_FEM_modified_3D`, `thm_FEM_modified_slab_opt_3D`, `jminOpt_3D_eq`.
* `Papers.«arxiv-2411.17564».infinitesimalStrain`, `hookePlaneStress`, `hookePlaneStrain`,
  `vonMisesStress`, `temperedLocalElasticityStiffness`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Section 3.1 Extension to 3D
  (Lemma 7, `main.tex:838–865`) and Section 4.1 linear elasticity
  (`main.tex:989–1038`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian Matrix RealInnerProductSpace
  Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Lemma 7 (`lem_circum_3D`) and 3D Thin-Slab Extension (`main.tex:838–865`) -/

section ThreeDSlabExtension

/-- **Lemma 7 (`\label{lem:circum_3D}`, `main.tex:844–865`)**: on any tetrahedron `T ⊂ ℝ^3` of
diameter `≤ h` and minimal altitude `≥ hbar > 0`, `R / sin φ ≤ h^2 / (2 hbar)`, giving both
Baidakova's `4 (h^2 / hbar)` bound and the sharp `(5 / 2) (h^2 / hbar)` `W^{1,∞}` gradient
interpolation estimate. -/
theorem lem_circum_3D (T : Affine.Simplex ℝ Euc[3] 3) {h hbar : ℝ}
    (hdiam : Metric.diam T.closedInterior ≤ h) (hhbar_pos : 0 < hbar)
    (hhbar : hbar ≤ FiniteElement.simplexMinAltitude T)
    (u : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2) :
    let interpGrad := ∑ i : Fin 4,
      FiniteElement.w2InfRep T u (T.points i) •
        FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
    let err := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[3]))
        interpGrad‖
    FiniteElement.tetraMaxFaceCircumradius T / FiniteElement.tetraMaxDihedralSin T ≤
        h ^ 2 / (2 * hbar) ∧
      err ≤ 8 * (FiniteElement.tetraMaxFaceCircumradius T / FiniteElement.tetraMaxDihedralSin T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ∧
      err ≤ 4 * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ ∧
      err ≤ (5 / 2) * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  intro interpGrad err
  have hd_pos : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
  have hratio : (Metric.diam T.closedInterior) ^ 2 / FiniteElement.simplexMinAltitude T ≤
      h ^ 2 / hbar :=
    div_le_div₀ (sq_nonneg h) (pow_le_pow_left₀ hd_pos.le hdiam 2) hhbar_pos hhbar
  have hR_sin : FiniteElement.tetraMaxFaceCircumradius T / FiniteElement.tetraMaxDihedralSin T ≤
      h ^ 2 / (2 * hbar) := by
    refine (FiniteElement.tetraMaxFaceCircumradius_div_tetraMaxDihedralSin_le T).trans ?_
    calc (Metric.diam T.closedInterior) ^ 2 / (2 * FiniteElement.simplexMinAltitude T)
        = (1 / 2) * ((Metric.diam T.closedInterior) ^ 2 / FiniteElement.simplexMinAltitude T) := by
          ring
      _ ≤ (1 / 2) * (h ^ 2 / hbar) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = h ^ 2 / (2 * hbar) := by ring
  refine ⟨hR_sin,
    FiniteElement.norm_gradient_sub_simplexLinearInterp_le_tetraMaxFaceCircumradius_div T u,
    (FiniteElement.norm_gradient_sub_simplexLinearInterp_le_four_mul_diam_sq_div_tetra T u).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by norm_num)) (norm_nonneg _)),
    (FiniteElement.norm_gradient_sub_simplexLinearInterp_le_five_halves_diam_sq_div T u).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by norm_num)) (norm_nonneg _))⟩

/-- `L^∞` bulk `W^{2,∞}` seminorm `|u|_{W^{2,∞}(Ω \ S)}` over bulk tetrahedra. -/
def w2InfBulkSeminorm {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d])
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) : ℝ :=
  if hne : (bulkMesh mesh bandMesh).Nonempty then
    (bulkMesh mesh bandMesh).attach.sup' (Finset.Nonempty.attach hne) fun T ↦
      ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (bulkMesh_subset mesh bandMesh T.2))‖
  else 0

theorem w2InfBulkSeminorm_def {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d])
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    w2InfBulkSeminorm hmesh bandMesh u =
      if hne : (bulkMesh mesh bandMesh).Nonempty then
        (bulkMesh mesh bandMesh).attach.sup' (Finset.Nonempty.attach hne) fun T ↦
          ‖TauCeti.Wkp.iteratedGradient 1
            (w2InfOnSimplex hmesh u (bulkMesh_subset mesh bandMesh T.2))‖
      else 0 := rfl

theorem w2InfBulkSeminorm_nonneg {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d])
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) :
    0 ≤ w2InfBulkSeminorm hmesh bandMesh u := by
  rw [w2InfBulkSeminorm_def]
  split_ifs with hne
  · exact Finset.le_sup'_of_le _ (Finset.Nonempty.attach hne).choose_spec (norm_nonneg _)
  · exact le_rfl

private lemma norm_iteratedGradient_bulk_le_w2InfBulkSeminorm {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    {T : MeshSimplex[d]} (hT : T ∈ bulkMesh mesh bandMesh) :
    ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (bulkMesh_subset mesh bandMesh hT))‖ ≤
      w2InfBulkSeminorm hmesh bandMesh u := by
  have hne : (bulkMesh mesh bandMesh).Nonempty := ⟨T, hT⟩
  rw [w2InfBulkSeminorm_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun S : {S // S ∈ bulkMesh mesh bandMesh} ↦
    ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u (bulkMesh_subset mesh bandMesh S.2))‖)
    (Finset.mem_attach _ ⟨T, hT⟩)

private lemma integrable_norm_sub_sq_on_cell {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2) (v_h : ConformingP1Space hmesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
      v_h.1.grad x‖ ^ 2) T.closedInterior volume := by
  have _ : IsFiniteMeasure (volume.restrict (interior T.closedInterior)) :=
    FiniteElement.instIsFiniteMeasureRestrictSimplexOpenInterior T
  have _ : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (FiniteElement.isCompact_closedInterior T).measure_lt_top⟩
  have hmu : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[d] → Euc[d]) 2
      (volume.restrict T.closedInterior) := by
    rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    exact ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).mono_measure
      (Measure.restrict_mono (hmesh.interior_subset hT) le_rfl)).mono_exponent le_top
  have hmv : MemLp v_h.1.grad 2 (volume.restrict T.closedInterior) :=
    (memLp_const _).ae_eq (grad_conformingP1_ae_eq_sum_vertex hmesh v_h hT).symm
  exact (hmu.sub hmv).norm.integrable_sq

private lemma h1ErrSq_cell_le_of_w2Inf {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} (hmesh : IsConformingSimplicialMesh Ω mesh)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) {B : ℝ}
    (hbound : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hT)) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d]))
        (∑ i : Fin (d + 1),
          FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hT) (T.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))‖ ≤ B) :
    ∫ x in T.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2 ≤
      volume.real T.closedInterior * B ^ 2 := by
  let uT := w2InfOnSimplex hmesh u hT
  let G_I := ∑ i : Fin (d + 1),
    FiniteElement.w2InfRep T uT (T.points i) •
      FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
  have hconst_int : IntegrableOn (fun _ : Euc[d] ↦ B ^ 2) T.closedInterior volume :=
    continuousOn_const.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hi_err := integrable_norm_sub_sq_on_cell hmesh u (nodalInterpP1Zero hmesh u u₀ hu) hT
  have hae_le : ∀ᵐ x ∂volume.restrict T.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2 ≤ B ^ 2 := by
    rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    filter_upwards [gradient_w2InfOnSimplex_ae hmesh u hT,
      Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T) ▸
        grad_nodalInterpP1Zero_ae_eq_w2InfRep hmesh u u₀ hu hT,
      MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uT) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) G_I),
      Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uT))
        (MeasureTheory.Lp.const ∞
          (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) G_I),
      Lp.coeFn_const ∞
        (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[d])) G_I]
      with x hxg hxp hnorm hsub hconst
    rw [← hxg, hxp]
    have hpt : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uT) x - G_I‖ ≤ B := by
      have h1 := hnorm.trans hbound
      rwa [hsub, Pi.sub_apply, hconst] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  calc ∫ x in T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
          (nodalInterpP1Zero hmesh u u₀ hu).1.grad x‖ ^ 2
      ≤ ∫ _x in T.closedInterior, B ^ 2 := integral_mono_ae hi_err hconst_int hae_le
    _ = volume.real T.closedInterior * B ^ 2 := by rw [setIntegral_const, smul_eq_mul]

private lemma h1BulkErrorSq_nodalInterp_le_3D
    {Ω : Set Euc[3]} {mesh : Finset MeshSimplex[3]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) (slabMesh : Finset MeshSimplex[3])
    {σ h : ℝ} (hh : 0 < h)
    (hbulk_reg : ∀ T ∈ bulkMesh mesh slabMesh, FiniteElement.IsShapeRegularSimplex T σ)
    (hbulk_diam : ∀ T ∈ bulkMesh mesh slabMesh, Metric.diam T.closedInterior ≤ h)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[3] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1) :
    h1BulkErrorSq hmesh slabMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤
      (25 / 4) * σ ^ 2 * h ^ 2 * volume.real (bulkSet mesh slabMesh) *
        (w2InfBulkSeminorm hmesh slabMesh u) ^ 2 := by
  rw [h1BulkErrorSq_def, volume_real_bulkSet hmesh slabMesh, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hTm := bulkMesh_subset mesh slabMesh hT
  have hσ_ge : 2 ≤ σ := FiniteElement.two_le_of_isShapeRegularSimplex (hbulk_reg T hT)
  have hσ_pos : 0 < σ := by linarith
  have hd_pos : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
  have halt_pos : 0 < FiniteElement.simplexMinAltitude T := FiniteElement.simplexMinAltitude_pos T
  have hdiam_le : Metric.diam T.closedInterior ≤ σ * FiniteElement.simplexMinAltitude T := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (FiniteElement.simplexAltitude T)
    rw [FiniteElement.simplexMinAltitude_def, hi]
    exact FiniteElement.diam_le_mul_simplexAltitude_of_isShapeRegularSimplex (hbulk_reg T hT) i
  have h52 := FiniteElement.norm_gradient_sub_simplexLinearInterp_le_five_halves_diam_sq_div T
    (w2InfOnSimplex hmesh u hTm)
  have hratio : (Metric.diam T.closedInterior) ^ 2 / FiniteElement.simplexMinAltitude T ≤
      σ * h := by
    have h1 : Metric.diam T.closedInterior / FiniteElement.simplexMinAltitude T ≤ σ :=
      (div_le_iff₀ halt_pos).mpr hdiam_le
    have h2 := mul_le_mul h1 (hbulk_diam T hT) hd_pos.le hσ_pos.le
    refine h2.trans_eq' ?_
    ring
  have hW2 : ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u hTm)‖ ≤
      w2InfBulkSeminorm hmesh slabMesh u :=
    norm_iteratedGradient_bulk_le_w2InfBulkSeminorm hmesh slabMesh u hT
  have hB : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hTm)) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[3]))
        (∑ i : Fin 4,
          FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hTm) (T.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))‖ ≤
      (5 / 2) * σ * h * w2InfBulkSeminorm hmesh slabMesh u := by
    refine h52.trans ?_
    calc (5 / 2) * ((Metric.diam T.closedInterior) ^ 2 / FiniteElement.simplexMinAltitude T) *
          ‖TauCeti.Wkp.iteratedGradient 1 (w2InfOnSimplex hmesh u hTm)‖
        ≤ (5 / 2) * (σ * h) * w2InfBulkSeminorm hmesh slabMesh u := by
          gcongr
      _ = (5 / 2) * σ * h * w2InfBulkSeminorm hmesh slabMesh u := by ring
  have hcell := h1ErrSq_cell_le_of_w2Inf hmesh u u₀ hu hTm hB
  refine hcell.trans_eq ?_
  ring

private lemma h1BandErrorSq_nodalInterp_le_3D
    {Ω : Set Euc[3]} {mesh : Finset MeshSimplex[3]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {slabMesh : Finset MeshSimplex[3]}
    (hslab : slabMesh ⊆ mesh) {h hbar C_c : ℝ} (hhbar_pos : 0 < hbar) (hCc : 5 / 2 ≤ C_c)
    (hslab_diam : ∀ T ∈ slabMesh, Metric.diam T.closedInterior ≤ h)
    (hslab_alt : ∀ T ∈ slabMesh, hbar ≤ FiniteElement.simplexMinAltitude T)
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[3] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1) :
    h1BandErrorSq hmesh slabMesh u (nodalInterpP1Zero hmesh u u₀ hu) ≤
      volume.real (bandSet slabMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
        (w2InfBandSeminorm hmesh hslab u) ^ 2 := by
  rw [h1BandErrorSq_def, volume_real_bandSet hmesh hslab, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hTm := hslab hT
  have hlem := (lem_circum_3D T (hslab_diam T hT) hhbar_pos (hslab_alt T hT)
    (w2InfOnSimplex hmesh u hTm)).2.2.2
  have hW2 := norm_iteratedGradient_w2InfOnSimplex_le_w2InfBandSeminorm hmesh hslab u hT
  have hB : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (w2InfOnSimplex hmesh u hTm)) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[3]))
        (∑ i : Fin 4,
          FiniteElement.w2InfRep T (w2InfOnSimplex hmesh u hTm) (T.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))‖ ≤
      C_c * (h ^ 2 / hbar) * w2InfBandSeminorm hmesh hslab u := by
    refine hlem.trans ?_
    have hrat_nn : 0 ≤ h ^ 2 / hbar := by positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hCc hrat_nn) hW2 (norm_nonneg _)
      (by positivity))
  have hcell := h1ErrSq_cell_le_of_w2Inf hmesh u u₀ hu hTm hB
  refine hcell.trans_eq ?_
  ring

/-- **3D Thin-Slab Theorem 4 (`thm_FEM_modified_3D`, `main.tex:838–841`)**: for a conforming
tetrahedral mesh on `Ω ⊆ ℝ^3` with shape-regular bulk tetrahedra (`IsShapeRegularSimplex T σ`)
and thin slab tetrahedra (`diam ≤ h`, `hbar ≤ simplexMinAltitude T`), the tempered FEM energy error
satisfies the sharp 3D analogue of `\eqref{thm:FEM_modified:est}` for every `0 < D` and
`5 / 2 ≤ C_c` (covering both the sharp constant `5 / 2` and Baidakova's `4`). -/
theorem thm_FEM_modified_3D
    {Ω : Set Euc[3]} {mesh : Finset MeshSimplex[3]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {slabMesh : Finset MeshSimplex[3]}
    (hslab : slabMesh ⊆ mesh) {D σ h hbar C_c : ℝ}
    (hD : 0 < D) (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 5 / 2 ≤ C_c)
    (hbulk_reg : ∀ T ∈ bulkMesh mesh slabMesh, FiniteElement.IsShapeRegularSimplex T σ)
    (hbulk_diam : ∀ T ∈ bulkMesh mesh slabMesh, Metric.diam T.closedInterior ≤ h)
    (hslab_diam : ∀ T ∈ slabMesh, Metric.diam T.closedInterior ≤ h)
    (hslab_alt : ∀ T ∈ slabMesh, hbar ≤ FiniteElement.simplexMinAltitude T)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[3] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh slabMesh D f u_h) :
    h1BulkErrorSq hmesh slabMesh u u_h + D * h1BandErrorSq hmesh slabMesh u u_h ≤
      25 * σ ^ 2 * h ^ 2 * volume.real (bulkSet mesh slabMesh) *
          (w2InfBulkSeminorm hmesh slabMesh u) ^ 2 +
        (1 - D) ^ 2 * (4 / D) * volume.real (bandSet slabMesh) *
          (w1InfBandSeminorm hmesh hslab u) ^ 2 +
        6 * D * volume.real (bandSet slabMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) *
          (w2InfBandSeminorm hmesh hslab u) ^ 2 := by
  have h1 := tempered_error_abstract_sharp hmesh hslab hD hu hweak htfem
    (h1BulkErrorSq_nodalInterp_le_3D hmesh slabMesh hh hbulk_reg hbulk_diam u u₀ hu)
    (h1BandErrorSq_nodalInterp_le_3D hmesh hslab hhbar hCc hslab_diam hslab_alt u u₀ hu)
  linarith

/-- Unclipped 3D optimal slab diffusion parameter
`D_{unc,3D} = (hbar / h^2) * (w_1 / w_2) * ((1 / C_c) * √(2 / 3))`. -/
def slabOptDUnclipped3D (C_c h hbar w1 w2 : ℝ) : ℝ :=
  bandOptDUnclipped C_c h hbar w1 w2

theorem slabOptDUnclipped3D_def (C_c h hbar w1 w2 : ℝ) :
    slabOptDUnclipped3D C_c h hbar w1 w2 =
      (hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3)) := by
  rw [slabOptDUnclipped3D, bandOptDUnclipped_def]

/-- Clipped 3D optimal slab diffusion parameter `D = min(D_{unc,3D}, 1)`. -/
def slabOptD3D (C_c h hbar w1 w2 : ℝ) : ℝ :=
  bandOptD C_c h hbar w1 w2

theorem slabOptD3D_def (C_c h hbar w1 w2 : ℝ) :
    slabOptD3D C_c h hbar w1 w2 = min (slabOptDUnclipped3D C_c h hbar w1 w2) 1 := by
  rw [slabOptD3D, bandOptD_def, slabOptDUnclipped3D]

/-- Explicit 3D `O(h)` error constant independent of slab thickness `hbar`. -/
def slabErrorConst3D (σ V_bulk C_c A w2_bulk w1 w2 : ℝ) : ℝ :=
  5 * Real.sqrt 2 * σ * Real.sqrt V_bulk * w2_bulk +
    2 * Real.sqrt 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * A) * Real.sqrt (w1 * w2)

theorem slabErrorConst3D_def (σ V_bulk C_c A w2_bulk w1 w2 : ℝ) :
    slabErrorConst3D σ V_bulk C_c A w2_bulk w1 w2 =
      5 * Real.sqrt 2 * σ * Real.sqrt V_bulk * w2_bulk +
        2 * Real.sqrt 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * A) *
          Real.sqrt (w1 * w2) := rfl

private lemma bandOptDUnclipped_eq_invLinearArgmin_3D {C_c h hbar A w1 w2 : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c) (hA : 0 < A) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    slabOptDUnclipped3D C_c h hbar w1 w2 =
      invLinearArgmin (4 * hbar * A * w1 ^ 2) (6 * A * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) := by
  rw [slabOptDUnclipped3D_def, invLinearArgmin_def]
  have hquot : (4 * hbar * A * w1 ^ 2) / (6 * A * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) =
      ((hbar / h ^ 2) * (w1 / w2) * (1 / C_c)) ^ 2 * (2 / 3) := by
    field_simp [hh.ne', hhbar.ne', hCc.ne', hA.ne', hw2.ne']; ring
  have hpos : 0 ≤ (hbar / h ^ 2) * (w1 / w2) * (1 / C_c) := by positivity
  rw [hquot, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]; ring

private lemma two_mul_sqrt_slab_prod {C_c h hbar A w1 w2 : ℝ}
    (hhbar : 0 < hbar) (hCc : 0 ≤ C_c) (hA : 0 ≤ A) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    2 * Real.sqrt ((4 * hbar * A * w1 ^ 2) * (6 * A * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2)) =
      4 * Real.sqrt 6 * C_c * A * h ^ 2 * w1 * w2 := by
  have hprod : (4 * hbar * A * w1 ^ 2) * (6 * A * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) =
      (2 * C_c * A * h ^ 2 * w1 * w2) ^ 2 * 6 := by
    field_simp [hhbar.ne']; ring
  have hnn : 0 ≤ 2 * C_c * A * h ^ 2 * w1 * w2 := by positivity
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]; ring

/-- **3D Thin-Slab Theorem 6 (`thm_FEM_modified_slab_opt_3D`, `main.tex:838–841`)**: for a slab of
volume `|S| ≤ hbar * A` (`0 < hbar`, `0 < A`), setting `D = slabOptD3D ...` yields `0 < D ≤ 1` and
uniform `O(h)` tempered energy convergence independent of `hbar`. -/
theorem thm_FEM_modified_slab_opt_3D
    {Ω : Set Euc[3]} {mesh : Finset MeshSimplex[3]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {slabMesh : Finset MeshSimplex[3]}
    (hslab : slabMesh ⊆ mesh) {σ h hbar C_c A : ℝ}
    (hσ : 0 ≤ σ) (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 5 / 2 ≤ C_c) (hA : 0 < A)
    (hvol : volume.real (bandSet slabMesh) ≤ hbar * A)
    (hbulk_reg : ∀ T ∈ bulkMesh mesh slabMesh, FiniteElement.IsShapeRegularSimplex T σ)
    (hbulk_diam : ∀ T ∈ bulkMesh mesh slabMesh, Metric.diam T.closedInterior ≤ h)
    (hslab_diam : ∀ T ∈ slabMesh, Metric.diam T.closedInterior ≤ h)
    (hslab_alt : ∀ T ∈ slabMesh, hbar ≤ FiniteElement.simplexMinAltitude T)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[3] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    (hw1 : 0 < w1InfBandSeminorm hmesh hslab u)
    (hw2 : 0 < w2InfBandSeminorm hmesh hslab u)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh slabMesh
      (slabOptD3D C_c h hbar (w1InfBandSeminorm hmesh hslab u) (w2InfBandSeminorm hmesh hslab u))
      f u_h) :
    let w1 := w1InfBandSeminorm hmesh hslab u
    let w2 := w2InfBandSeminorm hmesh hslab u
    let D := slabOptD3D C_c h hbar w1 w2
    0 < D ∧ D ≤ 1 ∧
      h1BulkError hmesh slabMesh u u_h + Real.sqrt D * h1BandError hmesh slabMesh u u_h ≤
        slabErrorConst3D σ (volume.real (bulkSet mesh slabMesh)) C_c A
          (w2InfBulkSeminorm hmesh slabMesh u) w1 w2 * h := by
  intro w1 w2 D
  have hCc_pos : 0 < C_c := by linarith
  let D_unc := slabOptDUnclipped3D C_c h hbar w1 w2
  have hD_unc_pos : 0 < D_unc := by
    dsimp only [D_unc]; rw [slabOptDUnclipped3D_def]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; rw [slabOptD3D_def]; exact lt_min hD_unc_pos one_pos
  have hD_le_one : D ≤ 1 := by dsimp only [D]; rw [slabOptD3D_def]; exact min_le_right _ 1
  refine ⟨hD_pos, hD_le_one, ?_⟩
  have h3d := thm_FEM_modified_3D hmesh hslab hD_pos hh hhbar hCc hbulk_reg hbulk_diam
    hslab_diam hslab_alt hu hweak htfem
  let a := 4 * hbar * A * w1 ^ 2
  let b := 6 * A * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hvol_bound :
      (1 - D) ^ 2 * (4 / D) * volume.real (bandSet slabMesh) * w1 ^ 2 +
        6 * D * volume.real (bandSet slabMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
      (1 - D) ^ 2 * (a / D) + b * D := by
    have h1 : (1 - D) ^ 2 * (4 / D) * volume.real (bandSet slabMesh) * w1 ^ 2 ≤
        (1 - D) ^ 2 * (4 / D) * (hbar * A) * w1 ^ 2 := by gcongr
    have h2 : 6 * D * volume.real (bandSet slabMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
        6 * D * (hbar * A) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 := by gcongr
    have heq1 : (1 - D) ^ 2 * (4 / D) * (hbar * A) * w1 ^ 2 = (1 - D) ^ 2 * (a / D) := by
      dsimp only [a]; field_simp [hD_pos.ne']
    have heq2 : 6 * D * (hbar * A) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 = b * D := by
      dsimp only [b]; field_simp [hhbar.ne']
    linarith
  have hD_unc_arg : D_unc = invLinearArgmin a b :=
    bandOptDUnclipped_eq_invLinearArgmin_3D hh hhbar hCc_pos hA hw1 hw2
  have hmin_val : 2 * Real.sqrt (a * b) = 4 * Real.sqrt 6 * C_c * A * h ^ 2 * w1 * w2 :=
    two_mul_sqrt_slab_prod hhbar hCc_pos.le hA.le hw1.le hw2.le
  have hband_opt : (1 - D) ^ 2 * (a / D) + b * D ≤
      4 * Real.sqrt 6 * C_c * A * h ^ 2 * w1 * w2 := by
    rcases le_or_gt D_unc 1 with h_le | h_gt
    · have hD_eq : D = D_unc := by
        dsimp only [D]; rw [slabOptD3D_def]; exact min_eq_left h_le
      have h1D : (1 - D) ^ 2 ≤ 1 := by nlinarith
      calc (1 - D) ^ 2 * (a / D) + b * D
          ≤ 1 * (a / D) + b * D := by gcongr
        _ = invLinearFun a b D := by rw [one_mul, invLinearFun_def]
        _ = invLinearFun a b (invLinearArgmin a b) := by rw [hD_eq, hD_unc_arg]
        _ = 2 * Real.sqrt (a * b) := (lem_opt ha_pos hb_pos).2.2.1
        _ = 4 * Real.sqrt 6 * C_c * A * h ^ 2 * w1 * w2 := hmin_val
    · have hD_eq : D = 1 := by dsimp only [D]; rw [slabOptD3D_def]; exact min_eq_right h_gt.le
      rw [hD_eq, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, mul_one]
      have h1_lt_ab : 1 < a / b := by
        rw [hD_unc_arg, invLinearArgmin_def] at h_gt
        have hsq := pow_lt_pow_left₀ h_gt zero_le_one two_ne_zero
        rwa [one_pow, Real.sq_sqrt (div_nonneg ha_pos.le hb_pos.le)] at hsq
      have hb_lt_a : b < a := by simpa only [one_mul] using (lt_div_iff₀ hb_pos).mp h1_lt_ab
      have hb_le_sqrt : b ≤ Real.sqrt (a * b) :=
        (sq_le_sq₀ hb_pos.le (Real.sqrt_nonneg _)).mp <| by
          rw [Real.sq_sqrt (mul_pos ha_pos hb_pos).le]; nlinarith
      linarith [Real.sqrt_nonneg (a * b)]
  let w2b := w2InfBulkSeminorm hmesh slabMesh u
  have hw2b_nn : 0 ≤ w2b := w2InfBulkSeminorm_nonneg hmesh slabMesh u
  let c_bulk := 5 * σ * Real.sqrt (volume.real (bulkSet mesh slabMesh)) * w2b * h
  let c_band := 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * A) * Real.sqrt (w1 * w2) * h
  have hc_bulk_sq : c_bulk ^ 2 =
      25 * σ ^ 2 * h ^ 2 * volume.real (bulkSet mesh slabMesh) * w2b ^ 2 := by
    dsimp only [c_bulk]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
    ring
  have hc_band_sq : c_band ^ 2 = 4 * Real.sqrt 6 * C_c * A * h ^ 2 * w1 * w2 := by
    dsimp only [c_band]
    have h6 : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num [Real.sqrt_eq_rpow]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h6,
      Real.sq_sqrt (by positivity : 0 ≤ C_c * A), Real.sq_sqrt (by positivity : 0 ≤ w1 * w2)]
    ring
  have hlhs_sq : (h1BulkError hmesh slabMesh u u_h) ^ 2 +
      (Real.sqrt D * h1BandError hmesh slabMesh u u_h) ^ 2 =
      h1BulkErrorSq hmesh slabMesh u u_h + D * h1BandErrorSq hmesh slabMesh u u_h := by
    rw [h1BulkError_sq, mul_pow, Real.sq_sqrt hD_pos.le, h1BandError_sq]
  have hsum_le := add_le_sqrt_two_mul_add_of_sq_add_sq_le (c := c_bulk) (d := c_band)
    (h1BulkError_nonneg hmesh slabMesh u u_h)
    (mul_nonneg (Real.sqrt_nonneg D) (h1BandError_nonneg hmesh slabMesh u u_h))
    (by positivity) (by positivity) (by linarith)
  refine hsum_le.trans_eq ?_
  dsimp only [c_bulk, c_band, w2b]
  rw [slabErrorConst3D_def]
  ring

/-- **3D Optimal Minimum Jacobian `J_{min,opt} ~ h^4` (`main.tex:840`)**: for a degenerate
tetrahedron of Jacobian `J = h^2 * hbar` (or volume `h^2 * hbar / 6`) and unclipped 3D optimal
diffusion `D_{unc} ~ hbar / h^2`, the tempered minimum Jacobian `J / D_{unc}` scales as `h^4`,
independent of `hbar` and slab area `A`. -/
theorem jminOpt_3D_eq {C_c h hbar w1 w2 : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (h ^ 2 * hbar) / slabOptDUnclipped3D C_c h hbar w1 w2 =
      h ^ 4 * (w2 / w1) * C_c * Real.sqrt (3 / 2) := by
  have hprod_sqrt : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [slabOptDUnclipped3D_def, div_eq_iff (by positivity)]
  exact (calc h ^ 4 * (w2 / w1) * C_c * Real.sqrt (3 / 2) *
          ((hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3)))
      = (h ^ 2 * hbar) * ((h ^ 2 / h ^ 2) * (w2 / w1 * (w1 / w2)) * (C_c * (1 / C_c))) *
          (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) := by ring
    _ = h ^ 2 * hbar := by
        rw [hprod_sqrt]; field_simp [hh.ne', hw1.ne', hw2.ne', hCc.ne']).symm

end ThreeDSlabExtension

/-! ### 2. Section 4.1 Plane-Strain Linear Elasticity (`main.tex:989–1038`) -/

section PlaneStrainElasticity

/-- Infinitesimal strain tensor `ε(G) = (1 / 2) (G + G^T)` (`main.tex:1001`). -/
def infinitesimalStrain {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

theorem infinitesimalStrain_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    infinitesimalStrain G = (1 / 2 : ℝ) • (G + Gᵀ) := rfl

@[simp, grind =]
theorem infinitesimalStrain_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    infinitesimalStrain G i j = (G i j + G j i) / 2 := by
  rw [infinitesimalStrain_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-- `infinitesimalStrain G` is symmetric for every `G`, and vanishes iff `G` is skew-symmetric
(infinitesimal rigid rotations lie in the kernel). -/
theorem isSymm_infinitesimalStrain {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    (infinitesimalStrain G).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, infinitesimalStrain_apply, infinitesimalStrain_apply, add_comm]

theorem infinitesimalStrain_eq_zero_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    infinitesimalStrain G = 0 ↔ Gᵀ = -G := by
  rw [infinitesimalStrain_def, smul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by rw [h, add_neg_cancel])⟩
  rcases h with h0 | h0
  · norm_num at h0
  · exact eq_neg_of_add_eq_zero_right h0

/-- Isotropic Hooke stress tensor `σ = λ (tr ε) I + 2 μ ε` (`main.tex:1005`). -/
def hookePlaneStress {n : ℕ} (lameLambda lameMu : ℝ) (ε : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (lameLambda * Matrix.trace ε) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * lameMu) • ε

theorem hookePlaneStress_def {n : ℕ} (lameLambda lameMu : ℝ) (ε : Matrix (Fin n) (Fin n) ℝ) :
    hookePlaneStress lameLambda lameMu ε =
      (lameLambda * Matrix.trace ε) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * lameMu) • ε := rfl

/-- Plane-strain Hooke stress tensor (`main.tex:1005–1007`) in `2 × 2` matrix form. -/
def hookePlaneStrain (lameLambda lameMu : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  hookePlaneStress lameLambda lameMu ε

theorem hookePlaneStrain_def (lameLambda lameMu : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    hookePlaneStrain lameLambda lameMu ε = hookePlaneStress lameLambda lameMu ε := rfl

@[simp, grind =]
theorem hookePlaneStrain_apply (lameLambda lameMu : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    hookePlaneStrain lameLambda lameMu ε i j =
      (if i = j then lameLambda * (ε 0 0 + ε 1 1) else 0) + 2 * lameMu * ε i j := by
  rw [hookePlaneStrain_def, hookePlaneStress_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.trace_fin_two, smul_eq_mul, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> ring

/-- **Strain-energy coercivity**: for symmetric strain `ε` and Lamé parameters `lameLambda ≥ 0`,
`lameMu > 0`, `tr(ε * σ(ε)) = lameLambda (tr ε)^2 + 2 lameMu ∑_{i,j} ε_{ij}^2 ≥ 2 lameMu ‖ε‖_F^2`.
-/
theorem trace_mul_hookePlaneStrain_ge {lameLambda lameMu : ℝ} (hL : 0 ≤ lameLambda)
    {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    Matrix.trace (ε * hookePlaneStrain lameLambda lameMu ε) =
      lameLambda * (Matrix.trace ε) ^ 2 +
        2 * lameMu * ∑ i : Fin 2, ∑ j : Fin 2, (ε i j) ^ 2 ∧
    2 * lameMu * ∑ i : Fin 2, ∑ j : Fin 2, (ε i j) ^ 2 ≤
      Matrix.trace (ε * hookePlaneStrain lameLambda lameMu ε) := by
  have hsym : ε 1 0 = ε 0 1 := congrFun (congrFun hε 0) 1
  have htr : Matrix.trace (ε * hookePlaneStrain lameLambda lameMu ε) =
      lameLambda * (Matrix.trace ε) ^ 2 +
        2 * lameMu * ∑ i : Fin 2, ∑ j : Fin 2, (ε i j) ^ 2 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hookePlaneStrain_apply,
      hsym]
    norm_num
    ring
  refine ⟨htr, ?_⟩
  nlinarith [sq_nonneg (Matrix.trace ε)]

/-- Planar von Mises equivalent stress
`σ_vm = √(σ_{xx}^2 + σ_{yy}^2 - σ_{xx} σ_{yy} + 3 σ_{xy}^2)` (`main.tex:1010`). -/
def vonMisesStress (σ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (σ 0 0 ^ 2 + σ 1 1 ^ 2 - σ 0 0 * σ 1 1 + 3 * σ 0 1 ^ 2)

theorem vonMisesStress_def (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    vonMisesStress σ =
      Real.sqrt (σ 0 0 ^ 2 + σ 1 1 ^ 2 - σ 0 0 * σ 1 1 + 3 * σ 0 1 ^ 2) := rfl

/-- The von Mises quadratic form is strictly nonnegative and vanishes on symmetric `σ` iff `σ = 0`.
-/
private lemma vonMisesStress_radicand_nonneg (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ σ 0 0 ^ 2 + σ 1 1 ^ 2 - σ 0 0 * σ 1 1 + 3 * σ 0 1 ^ 2 := by
  nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0), sq_nonneg (σ 1 1), sq_nonneg (σ 0 1)]

theorem vonMisesStress_eq_zero_iff_of_isSymm {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    vonMisesStress σ = 0 ↔ σ = 0 := by
  have h10 : σ 1 0 = σ 0 1 := congrFun (congrFun hσ 0) 1
  rw [vonMisesStress_def, Real.sqrt_eq_zero (vonMisesStress_radicand_nonneg σ)]
  constructor
  · intro h
    have h00 : σ 0 0 = 0 := by
      have hle : σ 0 0 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 1 1), sq_nonneg (σ 0 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have h11 : σ 1 1 = 0 := by
      have hle : σ 1 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0), sq_nonneg (σ 0 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have h01 : σ 0 1 = 0 := by
      have hle : σ 0 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0), sq_nonneg (σ 1 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
  · intro h; rw [h]; norm_num

/-- Local element-level linear elasticity stiffness bilinear form on a triangle `E`, built from the
exact `P^1` vector-displacement strain `infinitesimalStrain` and `hookePlaneStrain`. -/
def localElasticityStiffness (E : Affine.Triangle ℝ Euc[2]) (lameLambda lameMu : ℝ)
    (u v : Fin 3 → Fin 2 → ℝ) : ℝ :=
  let Gu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    ∑ i : Fin 3, u i a * (FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)).ofLp b
  let Gv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    ∑ i : Fin 3, v i a * (FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)).ofLp b
  volume.real E.closedInterior *
    Matrix.trace
      (infinitesimalStrain Gv * hookePlaneStrain lameLambda lameMu (infinitesimalStrain Gu))

/-- Tempered local elasticity stiffness on `E` scaling `localElasticityStiffness` by the exact
Jacobian tempering factor `|jacDet E| / max |jacDet E| Jmin` (`main.tex:990–1038`). -/
def temperedLocalElasticityStiffness (E : Affine.Triangle ℝ Euc[2]) (Jmin lameLambda lameMu : ℝ)
    (u v : Fin 3 → Fin 2 → ℝ) : ℝ :=
  (|jacDet E| / max |jacDet E| Jmin) * localElasticityStiffness E lameLambda lameMu u v

theorem temperedLocalElasticityStiffness_eq_smul (E : Affine.Triangle ℝ Euc[2])
    (Jmin lameLambda lameMu : ℝ) (u v : Fin 3 → Fin 2 → ℝ) :
    temperedLocalElasticityStiffness E Jmin lameLambda lameMu u v =
      effectiveDiffusion |jacDet E| Jmin *
        localElasticityStiffness E lameLambda lameMu u v := by
  rw [temperedLocalElasticityStiffness, effectiveDiffusion_def]

end PlaneStrainElasticity


end Papers.arxiv_2411_17564

end
