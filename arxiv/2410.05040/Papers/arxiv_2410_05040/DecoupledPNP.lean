module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.NodalDG
public import Papers.arxiv_2410_05040.DGUniformMesh1D

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Section 6.4: Decoupled Poisson–Nernst–Planck System and Broken Poincaré Well-Posedness

Formalizes the decoupled Poisson–Nernst–Planck (PNP) scheme (`\eqref{eq:PNP-pos}`–
`\eqref{eq:PNP-elpot}`) of Section 6.4 of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* Bilinear operators `formAhBilLM`, `formBetaHBilLM`, and `formFrakAhBilLM` on `DGSpace T p`.
* Finite-dimensional `L²` continuity `exists_bound_formBetaH` and small-time-step coercivity
  `exists_timestep_formFrakAh_coercive`.
* Charge-carrier VI well-posedness and nodal nonnegativity `existsUnique_pnpCarrierStep`, broken
  Poincaré inequality `brokenPoincare_of_sipNormSq_inj`, electric potential equation
  `existsUnique_pnpPotentialStep`, combined step `existsUnique_pnpDecoupledStep`, and 1D uniform
  mesh non-vacuity witness `uniformIntervalPolyhedralMesh_sipNormSq_inj`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section DecoupledPNP

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Bilinear `DGSpace T p` form `(u, v) ↦ a_h(u, v)` as an `ℝ`-linear map. -/
def formAhBilLM (p : ℕ) (σ : ℝ) : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ formAh T σ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v)
      map_add' := fun v₁ v₂ ↦ by
        simp only [formAh_eq_sum_inner, map_add, BrokenH2.toBrokenH1_add, BrokenH1.grad_add,
          jumpVec_add, avgGrad_add, inner_add_left, inner_add_right,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
        ring
      map_smul' c v := by
        simp only [formAh_eq_sum_inner, map_smul, BrokenH2.toBrokenH1_smul, BrokenH1.grad_smul,
          jumpVec_smul, avgGrad_smul, real_inner_smul_left, real_inner_smul_right,
          mul_sub, Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, formAh_eq_sum_inner, map_add,
      BrokenH2.toBrokenH1_add, BrokenH1.grad_add, jumpVec_add, avgGrad_add, inner_add_left,
      inner_add_right, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
    ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, formAh_eq_sum_inner, map_smul,
      BrokenH2.toBrokenH1_smul, BrokenH1.grad_smul, jumpVec_smul, avgGrad_smul,
      real_inner_smul_left, real_inner_smul_right, mul_sub, Finset.mul_sum, RingHom.id_apply,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring

@[simp] theorem formAhBilLM_apply (p : ℕ) (σ : ℝ) (u v : DGSpace T p) :
    formAhBilLM T p σ u v = formAh T σ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v) := by
  rfl

private lemma dg_cellValue_ae_bdd {p : ℕ} (w : DGSpace T p) (K : Cell) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.toBrokenH1 K) x| ≤ C := by
  have hcont : Continuous (DGSpace.cellPoly T p w K).1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (DGSpace.cellPoly T p w K).2).1.continuous
  obtain ⟨C, hC⟩ := (T.cellDomain_bdd K).isCompact_closure.exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [DGSpace.value_ae_eq_cellPoly T w K,
    ae_restrict_mem (T.cellDomain K).isOpen.measurableSet] with x hx hxK
  rw [hx]
  exact (hC x (subset_closure hxK)).trans (le_max_left C 0)

private lemma interiorFacetSet_subset_closure_left (e : ↥T.mesh.interiorFaces) :
    T.interiorFacetSet e ⊆
      closure (T.cellDomain (T.faceLeft e) : Set (EuclideanSpace ℝ (Fin d))) := by
  change TauCeti.polyhedronFacet (T.cellNormal (T.faceLeft e)) (T.cellThreshold (T.faceLeft e))
    (T.leftIdx e) ⊆ _
  rw [TauCeti.polyhedronFacet_def]
  exact Set.inter_subset_left.trans frontier_subset_closure

private lemma interiorFacetSet_subset_closure_right (e : ↥T.mesh.interiorFaces) :
    T.interiorFacetSet e ⊆
      closure (T.cellDomain (T.faceRight e) : Set (EuclideanSpace ℝ (Fin d))) := by
  change TauCeti.polyhedronFacet (T.cellNormal (T.faceLeft e)) (T.cellThreshold (T.faceLeft e))
    (T.leftIdx e) ⊆ _
  rw [← T.polyhedronFacet_right_eq_left e, TauCeti.polyhedronFacet_def]
  exact Set.inter_subset_left.trans frontier_subset_closure

private lemma dg_traceLeft_ae_bdd {p : ℕ} (w : DGSpace T p) (e : ↥T.mesh.interiorFaces) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂T.facetMeasure e, |traceLeft T w.toBrokenH1 e x| ≤ C := by
  have hcont : Continuous (DGSpace.cellPoly T p w (T.faceLeft e)).1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (DGSpace.cellPoly T p w (T.faceLeft e)).2).1.continuous
  obtain ⟨C, hC⟩ := (T.cellDomain_bdd (T.faceLeft e)).isCompact_closure.exists_bound_of_continuousOn
    hcont.continuousOn
  have htr := traceLeft_ae_eq_of_continuousOn T w.toBrokenH1 e hcont.continuousOn
    (DGSpace.value_ae_eq_cellPoly T w (T.faceLeft e))
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [htr, ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)] with x hx hxe
  rw [hx]
  exact (hC x (interiorFacetSet_subset_closure_left T e hxe)).trans (le_max_left C 0)

private lemma dg_traceRight_ae_bdd {p : ℕ} (w : DGSpace T p) (e : ↥T.mesh.interiorFaces) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂T.facetMeasure e, |traceRight T w.toBrokenH1 e x| ≤ C := by
  have hcont : Continuous (DGSpace.cellPoly T p w (T.faceRight e)).1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (DGSpace.cellPoly T p w (T.faceRight e)).2).1.continuous
  obtain ⟨C, hC⟩ :=
    (T.cellDomain_bdd (T.faceRight e)).isCompact_closure.exists_bound_of_continuousOn
      hcont.continuousOn
  have htr := traceRight_ae_eq_of_continuousOn T w.toBrokenH1 e hcont.continuousOn
    (DGSpace.value_ae_eq_cellPoly T w (T.faceRight e))
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [htr, ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)] with x hx hxe
  rw [hx]
  exact (hC x (interiorFacetSet_subset_closure_right T e hxe)).trans (le_max_left C 0)

private lemma dg_avg_ae_bdd {p : ℕ} (w : DGSpace T p) (e : ↥T.mesh.interiorFaces) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂T.facetMeasure e, |avg T w.toBrokenH1 e x| ≤ C := by
  obtain ⟨CL, hCL, hL⟩ := dg_traceLeft_ae_bdd T w e
  obtain ⟨CR, hCR, hR⟩ := dg_traceRight_ae_bdd T w e
  refine ⟨(1 / 2 : ℝ) * (CL + CR), by positivity, ?_⟩
  filter_upwards [avg_ae_eq T w.toBrokenH1 e, hL, hR] with x havg hxL hxR
  rw [havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hxL hxR)) (by norm_num)

private lemma dg_uJump_ae_bdd {p : ℕ} (w : DGSpace T p) (e : ↥T.mesh.interiorFaces) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂T.facetMeasure e, |uJump T w.toBrokenH1 e x| ≤ C := by
  obtain ⟨CL, hCL, hL⟩ := dg_traceLeft_ae_bdd T w e
  obtain ⟨CR, hCR, hR⟩ := dg_traceRight_ae_bdd T w e
  refine ⟨CL + CR, add_nonneg hCL hCR, ?_⟩
  filter_upwards [uJump_ae_eq T w.toBrokenH1 e, hL, hR] with x hj hxL hxR
  rw [hj]
  exact (abs_sub _ _).trans (add_le_add hxL hxR)

private lemma integrable_formBetaH_vol {p : ℕ} (Ψ : BrokenH2 T) (w v : DGSpace T p) (K : Cell) :
    Integrable (fun x ↦ TauCeti.W1p.value (w.toBrokenH1 K) x *
        ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
          TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ)
      (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨C, hC_nn, hC_ae⟩ := dg_cellValue_ae_bdd T w K
  have hinner_bd : Integrable (fun x ↦ ‖BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x‖ *
      ‖TauCeti.W1p.gradient (v.toBrokenH1 K) x‖) μK :=
    (Lp.memLp (BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient (v.toBrokenH1 K))).norm
  have hdom : Integrable (fun x ↦ C * (‖BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x‖ *
      ‖TauCeti.W1p.gradient (v.toBrokenH1 K) x‖)) μK := hinner_bd.const_mul C
  have hm : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.value (w.toBrokenH1 K) x *
      ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
        TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ) μK :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value (w.toBrokenH1 K))).mul
      ((Lp.aestronglyMeasurable (BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (v.toBrokenH1 K))))
  refine Integrable.mono' hdom hm ?_
  filter_upwards [hC_ae] with x hCx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hCx (abs_real_inner_le_norm _ _) (abs_nonneg _) hC_nn

private lemma integrable_formBetaH_avg {p : ℕ} (Ψ : BrokenH2 T) (w v : DGSpace T p)
    (e : ↥T.mesh.interiorFaces) :
    Integrable (fun x ↦ ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w.toBrokenH1 e x *
        uJump T v.toBrokenH1 e x)
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  obtain ⟨Cw, hCw_nn, hCw_ae⟩ := dg_avg_ae_bdd T w e
  obtain ⟨Cv, hCv_nn, hCv_ae⟩ := dg_uJump_ae_bdd T v e
  have hint_g : Integrable (fun x ↦ ‖avgGrad T Ψ e x‖) (T.facetMeasure e) :=
    (Lp.memLp (avgGrad T Ψ e)).norm.integrable (by norm_num)
  have hdom : Integrable (fun x ↦ (Cw * Cv) * ‖avgGrad T Ψ e x‖) (T.facetMeasure e) :=
    hint_g.const_mul (Cw * Cv)
  have hm_g : AEStronglyMeasurable (fun x ↦ ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ)
      (T.facetMeasure e) :=
    (Lp.aestronglyMeasurable (avgGrad T Ψ e)).inner aestronglyMeasurable_const
  have hm : AEStronglyMeasurable (fun x ↦ ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ *
      avg T w.toBrokenH1 e x * uJump T v.toBrokenH1 e x) (T.facetMeasure e) :=
    (hm_g.mul (Lp.aestronglyMeasurable (avg T w.toBrokenH1 e))).mul
      (Lp.aestronglyMeasurable (uJump T v.toBrokenH1 e))
  refine Integrable.mono' hdom hm ?_
  filter_upwards [hCw_ae, hCv_ae] with x hx1 hx2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hcs : |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| ≤ ‖avgGrad T Ψ e x‖ := by
    simpa only [T.norm_faceUnitNormal e, mul_one] using
      abs_real_inner_le_norm (avgGrad T Ψ e x) (T.faceUnitNormal e)
  calc |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * |avg T w.toBrokenH1 e x| *
          |uJump T v.toBrokenH1 e x|
      ≤ ‖avgGrad T Ψ e x‖ * Cw * Cv :=
        mul_le_mul (mul_le_mul hcs hx1 (abs_nonneg _) (norm_nonneg _)) hx2 (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) hCw_nn)
    _ = (Cw * Cv) * ‖avgGrad T Ψ e x‖ := by ring

private lemma integrable_formBetaH_jmp {p : ℕ} (Ψ : BrokenH2 T) (w v : DGSpace T p)
    (e : ↥T.mesh.interiorFaces) :
    Integrable (fun x ↦ |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w.toBrokenH1 e x *
        uJump T v.toBrokenH1 e x)
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  obtain ⟨Cw, hCw_nn, hCw_ae⟩ := dg_uJump_ae_bdd T w e
  obtain ⟨Cv, hCv_nn, hCv_ae⟩ := dg_uJump_ae_bdd T v e
  have hint_g : Integrable (fun x ↦ ‖avgGrad T Ψ e x‖) (T.facetMeasure e) :=
    (Lp.memLp (avgGrad T Ψ e)).norm.integrable (by norm_num)
  have hdom : Integrable (fun x ↦ (Cw * Cv) * ‖avgGrad T Ψ e x‖) (T.facetMeasure e) :=
    hint_g.const_mul (Cw * Cv)
  have hm_g : AEStronglyMeasurable (fun x ↦ |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ|)
      (T.facetMeasure e) :=
    continuous_abs.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (avgGrad T Ψ e)).inner aestronglyMeasurable_const)
  have hm : AEStronglyMeasurable (fun x ↦ |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| *
      uJump T w.toBrokenH1 e x * uJump T v.toBrokenH1 e x) (T.facetMeasure e) :=
    (hm_g.mul (Lp.aestronglyMeasurable (uJump T w.toBrokenH1 e))).mul
      (Lp.aestronglyMeasurable (uJump T v.toBrokenH1 e))
  refine Integrable.mono' hdom hm ?_
  filter_upwards [hCw_ae, hCv_ae] with x hx1 hx2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
  have hcs : |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| ≤ ‖avgGrad T Ψ e x‖ := by
    simpa only [T.norm_faceUnitNormal e, mul_one] using
      abs_real_inner_le_norm (avgGrad T Ψ e x) (T.faceUnitNormal e)
  calc |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * |uJump T w.toBrokenH1 e x| *
          |uJump T v.toBrokenH1 e x|
      ≤ ‖avgGrad T Ψ e x‖ * Cw * Cv :=
        mul_le_mul (mul_le_mul hcs hx1 (abs_nonneg _) (norm_nonneg _)) hx2 (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) hCw_nn)
    _ = (Cw * Cv) * ‖avgGrad T Ψ e x‖ := by ring

private lemma formBetaH_add_right {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T) (u w₁ w₂ : DGSpace T p) :
    formBetaH T μ Ψ u (w₁ + w₂) = formBetaH T μ Ψ u w₁ + formBetaH T μ Ψ u w₂ := by
  rw [formBetaH_def, formBetaH_def, formBetaH_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient ((w₁ + w₂).toBrokenH1 K) x⟫_ℝ =
      (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (w₁.toBrokenH1 K) x⟫_ℝ) +
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (w₂.toBrokenH1 K) x⟫_ℝ := fun K ↦ by
    rw [← integral_add (integrable_formBetaH_vol T Ψ u w₁ K)
      (integrable_formBetaH_vol T Ψ u w₂ K)]
    refine integral_congr_ae ?_
    have hg : TauCeti.W1p.gradient ((w₁ + w₂).toBrokenH1 K) =
        TauCeti.W1p.gradient (w₁.toBrokenH1 K) + TauCeti.W1p.gradient (w₂.toBrokenH1 K) := by
      rw [DGSpace.toBrokenH1_add, ← BrokenH1.grad_def T (w₁.toBrokenH1 + w₂.toBrokenH1),
        BrokenH1.grad_add, BrokenH1.grad_def, BrokenH1.grad_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_add (TauCeti.W1p.gradient (w₁.toBrokenH1 K))
        (TauCeti.W1p.gradient (w₂.toBrokenH1 K)))] with x hx
    rw [hg, hx, Pi.add_apply, inner_add_right, mul_add]
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T u.toBrokenH1 e x *
            uJump T (w₁ + w₂).toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T u.toBrokenH1 e x *
            uJump T w₁.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T u.toBrokenH1 e x *
            uJump T w₂.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBetaH_avg T Ψ u w₁ e)
      (integrable_formBetaH_avg T Ψ u w₂ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁.toBrokenH1 e) (uJump T w₂.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_add, uJump_add, hx, Pi.add_apply, mul_add]
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T u.toBrokenH1 e x *
            uJump T (w₁ + w₂).toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T u.toBrokenH1 e x *
            uJump T w₁.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T u.toBrokenH1 e x *
            uJump T w₂.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBetaH_jmp T Ψ u w₁ e)
      (integrable_formBetaH_jmp T Ψ u w₂ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁.toBrokenH1 e) (uJump T w₂.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_add, uJump_add, hx, Pi.add_apply, mul_add]
  simp_rw [hK, he1, he2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formBetaH_smul_right {p : ℕ} (μ c : ℝ) (Ψ : BrokenH2 T) (u w : DGSpace T p) :
    formBetaH T μ Ψ u (c • w) = c * formBetaH T μ Ψ u w := by
  rw [formBetaH_def, formBetaH_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient ((c • w).toBrokenH1 K) x⟫_ℝ =
      c * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (w.toBrokenH1 K) x⟫_ℝ := fun K ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hg : TauCeti.W1p.gradient ((c • w).toBrokenH1 K) =
        c • TauCeti.W1p.gradient (w.toBrokenH1 K) := by
      rw [DGSpace.toBrokenH1_smul, ← BrokenH1.grad_def T (c • w.toBrokenH1), BrokenH1.grad_smul,
        BrokenH1.grad_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_smul c (TauCeti.W1p.gradient (w.toBrokenH1 K)))] with x hx
    rw [hg, hx, Pi.smul_apply, real_inner_smul_right]; ring
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T u.toBrokenH1 e x *
            uJump T (c • w).toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T u.toBrokenH1 e x *
            uJump T w.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_smul, uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T u.toBrokenH1 e x *
            uJump T (c • w).toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T u.toBrokenH1 e x *
            uJump T w.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_smul, uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hK, he1, he2]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma formBetaH_add_left {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T) (w₁ w₂ v : DGSpace T p) :
    formBetaH T μ Ψ (w₁ + w₂) v = formBetaH T μ Ψ w₁ v + formBetaH T μ Ψ w₂ v := by
  rw [formBetaH_def, formBetaH_def, formBetaH_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value ((w₁ + w₂).toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ =
      (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w₁.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ) +
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w₂.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ := fun K ↦ by
    rw [← integral_add (integrable_formBetaH_vol T Ψ w₁ v K)
      (integrable_formBetaH_vol T Ψ w₂ v K)]
    refine integral_congr_ae ?_
    have hv : TauCeti.W1p.value ((w₁ + w₂).toBrokenH1 K) =
        TauCeti.W1p.value (w₁.toBrokenH1 K) + TauCeti.W1p.value (w₂.toBrokenH1 K) := by
      rw [DGSpace.toBrokenH1_add, ← BrokenH1.value_def T (w₁.toBrokenH1 + w₂.toBrokenH1),
        BrokenH1.value_add, BrokenH1.value_def, BrokenH1.value_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_add (TauCeti.W1p.value (w₁.toBrokenH1 K))
        (TauCeti.W1p.value (w₂.toBrokenH1 K)))] with x hx
    rw [hv, hx, Pi.add_apply, add_mul]
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T (w₁ + w₂).toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w₁.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w₂.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBetaH_avg T Ψ w₁ v e)
      (integrable_formBetaH_avg T Ψ w₂ v e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (avg T w₁.toBrokenH1 e) (avg T w₂.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_add, avg_add, hx, Pi.add_apply]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T (w₁ + w₂).toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w₁.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w₂.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBetaH_jmp T Ψ w₁ v e)
      (integrable_formBetaH_jmp T Ψ w₂ v e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁.toBrokenH1 e) (uJump T w₂.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_add, uJump_add, hx, Pi.add_apply]; ring
  simp_rw [hK, he1, he2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formBetaH_smul_left {p : ℕ} (μ c : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) :
    formBetaH T μ Ψ (c • w) v = c * formBetaH T μ Ψ w v := by
  rw [formBetaH_def, formBetaH_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value ((c • w).toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ =
      c * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ := fun K ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hv : TauCeti.W1p.value ((c • w).toBrokenH1 K) =
        c • TauCeti.W1p.value (w.toBrokenH1 K) := by
      rw [DGSpace.toBrokenH1_smul, ← BrokenH1.value_def T (c • w.toBrokenH1), BrokenH1.value_smul,
        BrokenH1.value_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_smul c (TauCeti.W1p.value (w.toBrokenH1 K)))] with x hx
    rw [hv, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T (c • w).toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (avg T w.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_smul, avg_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T (c • w).toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w.toBrokenH1 e x *
            uJump T v.toBrokenH1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w.toBrokenH1 e)] with x hx
    rw [DGSpace.toBrokenH1_smul, uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hK, he1, he2]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Bilinear `DGSpace T p` map `(w, v) ↦ β_h(Ψ; w, v)` (Section 6.4). -/
def formBetaHBilLM (p : ℕ) (μ : ℝ) (Ψ : BrokenH2 T) :
    DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun v ↦ formBetaH T μ Ψ w v
      map_add' := fun v₁ v₂ ↦ formBetaH_add_right T μ Ψ w v₁ v₂
      map_smul' := fun c v ↦ formBetaH_smul_right T μ c Ψ w v }
  map_add' w₁ w₂ := by
    ext v
    exact formBetaH_add_left T μ Ψ w₁ w₂ v
  map_smul' c w := by
    ext v
    exact formBetaH_smul_left T μ c Ψ w v

@[simp] theorem formBetaHBilLM_apply (p : ℕ) (μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) :
    formBetaHBilLM T p μ Ψ w v = formBetaH T μ Ψ w v := by rfl

/-- Bilinear `DGSpace T p` map `(w, v) ↦ 𝔄_h(Ψ; w, v)` (Section 6.4). -/
def formFrakAhBilLM (p : ℕ) (τ σ μ : ℝ) (Ψ : BrokenH2 T) :
    DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ where
  toFun w :=
    dgL2InnerLM T p (BrokenH1.globalL2 T w.toBrokenH1) +
      τ • (formAhBilLM T p σ w + formBetaHBilLM T p μ Ψ w)
  map_add' w₁ w₂ := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dgL2InnerLM_apply,
      formAhBilLM_apply, formBetaHBilLM_apply, DGSpace.toBrokenH1_add, BrokenH1.globalL2_add,
      inner_add_left, map_add]
    ring
  map_smul' c w := by
    ext v
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, RingHom.id_apply,
      dgL2InnerLM_apply, formAhBilLM_apply, formBetaHBilLM_apply, DGSpace.toBrokenH1_smul,
      BrokenH1.globalL2_smul, real_inner_smul_left, map_smul]
    ring

@[simp] theorem formFrakAhBilLM_apply (p : ℕ) (τ σ μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) :
    formFrakAhBilLM T p τ σ μ Ψ w v = formFrakAh T τ σ μ Ψ w v := by
  simp only [formFrakAhBilLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, dgL2InnerLM_apply, formAhBilLM_apply, formBetaHBilLM_apply,
    formFrakAh_def]

private def betaHL2BilLM {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T) :
    dgL2Submodule T p →ₗ[ℝ] dgL2Submodule T p →ₗ[ℝ] ℝ where
  toFun u := (formBetaHBilLM T p μ Ψ ((DGSpace.l2Equiv T p).symm u)).comp
    (DGSpace.l2Equiv T p).symm.toLinearMap
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_add,
      LinearMap.add_apply]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

/-- Finite-dimensional `L²(Ω)` continuity of `β_h(Ψ; ·, ·)` on `DGSpace T p`. -/
theorem exists_bound_formBetaH (p : ℕ) (μ : ℝ) (Ψ : BrokenH2 T) :
    ∃ C_β ≥ 0, ∀ w v : DGSpace T p,
      |formBetaH T μ Ψ w v| ≤
        C_β * ‖BrokenH1.globalL2 T w.toBrokenH1‖ * ‖BrokenH1.globalL2 T v.toBrokenH1‖ := by
  let Bop := bilinearFormInnerOp (betaHL2BilLM T (p := p) μ Ψ)
  refine ⟨‖Bop‖, norm_nonneg _, fun w v ↦ ?_⟩
  have heq : ⟪Bop (DGSpace.l2Equiv T p w), DGSpace.l2Equiv T p v⟫_ℝ = formBetaH T μ Ψ w v := by
    dsimp only [Bop]
    rw [bilinearFormInnerOp_inner]
    change formBetaHBilLM T p μ Ψ ((DGSpace.l2Equiv T p).symm (DGSpace.l2Equiv T p w))
      ((DGSpace.l2Equiv T p).symm (DGSpace.l2Equiv T p v)) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, formBetaHBilLM_apply]
  rw [← heq]
  have h1 := abs_real_inner_le_norm (Bop (DGSpace.l2Equiv T p w)) (DGSpace.l2Equiv T p v)
  have h2 := mul_le_mul_of_nonneg_right (Bop.le_opNorm (DGSpace.l2Equiv T p w))
    (norm_nonneg (DGSpace.l2Equiv T p v))
  refine (h1.trans h2).trans_eq ?_
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, DGSpace.l2Equiv_coe_apply,
    DGSpace.l2Equiv_coe_apply]

/-- **Coercivity of `𝔄_h(Ψ; ·, ·)` for sufficiently small time step `τ`** (Section 6.4). -/
theorem exists_timestep_formFrakAh_coercive {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T)
    {σ c_a : ℝ} (hσ : 0 ≤ σ) (hc_a : 0 < c_a)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w)) :
    ∃ C_β ≥ 0, ∀ {τ : ℝ}, 0 ≤ τ → τ * C_β < 1 →
      0 < min (1 - τ * C_β) c_a ∧
        ∀ w : DGSpace T p,
          min (1 - τ * C_β) c_a *
              (‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 + τ * sipNormSq T σ w.toBrokenH1) ≤
            formFrakAh T τ σ μ Ψ w w := by
  obtain ⟨C_β, hC_nn, hbd⟩ := exists_bound_formBetaH T p μ Ψ
  refine ⟨C_β, hC_nn, fun {τ} hτ hstep ↦ ?_⟩
  have hθ_pos : 0 < 1 - τ * C_β := sub_pos.mpr hstep
  have hcA_pos : 0 < min (1 - τ * C_β) c_a := lt_min hθ_pos hc_a
  refine ⟨hcA_pos, fun w ↦ ?_⟩
  have hself : |formBetaH T μ Ψ w w| ≤ C_β * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 := by
    simpa only [sq, mul_assoc] using hbd w w
  have hneg : -(C_β * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2) ≤ formBetaH T μ Ψ w w :=
    (abs_le.mp hself).1
  have htau_b := mul_le_mul_of_nonneg_left hneg hτ
  have htau_a := mul_le_mul_of_nonneg_left (h_ah w) hτ
  have hL2_nn : 0 ≤ ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 := sq_nonneg _
  have hsip_nn : 0 ≤ sipNormSq T σ w.toBrokenH1 := sipNormSq_nonneg T hσ _
  have ht1 : min (1 - τ * C_β) c_a * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
      (1 - τ * C_β) * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hL2_nn
  have ht2 : min (1 - τ * C_β) c_a * (τ * sipNormSq T σ w.toBrokenH1) ≤
      τ * (c_a * sipNormSq T σ w.toBrokenH1) := by
    calc min (1 - τ * C_β) c_a * (τ * sipNormSq T σ w.toBrokenH1)
        = τ * (min (1 - τ * C_β) c_a * sipNormSq T σ w.toBrokenH1) := by ring
      _ ≤ τ * (c_a * sipNormSq T σ w.toBrokenH1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hsip_nn) hτ
  rw [formFrakAh_def, real_inner_self_eq_norm_sq, mul_add]
  linarith

private lemma l2_image_nodalNonnegCone_props {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) :
    ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node).Nonempty ∧
      IsClosed ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node) ∧
      Convex ℝ ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node) := by
  have hne : ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node).Nonempty :=
    ⟨DGSpace.l2Equiv T p 0, 0, zero_mem_nodalNonnegCone T node, rfl⟩
  have hrepr : (DGSpace.l2Equiv T p) '' nodalNonnegCone T p node =
      ⋂ K : Cell, ⋂ i : ι K, {u : dgL2Submodule T p | 0 ≤ nodalEvalL2LM T p K (node K i) u} := by
    ext u
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩ K i
      rw [mem_nodalNonnegCone_iff] at hw
      simpa only [nodalEvalL2LM_apply, LinearEquiv.symm_apply_apply] using hw K i
    · intro hu
      refine ⟨(DGSpace.l2Equiv T p).symm u, ?_, (DGSpace.l2Equiv T p).apply_symm_apply u⟩
      rw [mem_nodalNonnegCone_iff]
      intro K i
      simpa only [nodalEvalL2LM_apply] using hu K i
  have hclosed : IsClosed ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node) := by
    rw [hrepr]
    exact isClosed_iInter fun K ↦ isClosed_iInter fun i ↦
      isClosed_le continuous_const (nodalEvalL2LM T p K (node K i)).continuous_of_finiteDimensional
  have hconv_base : Convex ℝ (nodalNonnegCone T p node) := by
    intro u hu v hv s t hs ht _
    rw [mem_nodalNonnegCone_iff] at hu hv ⊢
    intro K i
    have hlin : (DGSpace.cellPoly T p (s • u + t • v) K).1 (node K i) =
        s * (DGSpace.cellPoly T p u K).1 (node K i) +
          t * (DGSpace.cellPoly T p v K).1 (node K i) := by
      rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    exact add_nonneg (mul_nonneg hs (hu K i)) (mul_nonneg ht (hv K i))
  have hconv : Convex ℝ ((DGSpace.l2Equiv T p) '' nodalNonnegCone T p node) := by
    simpa only [LinearEquiv.coe_toLinearMap] using
      hconv_base.linear_image (DGSpace.l2Equiv T p).toLinearMap
  exact ⟨hne, hclosed, hconv⟩

/-- **Well-posedness and nodal nonnegativity of the PNP charge-carrier VI step**
(`\eqref{eq:PNP-pos}` for `Ψ = ψ_h^{n-1}`, and `\eqref{eq:PNP-neg}` both for `Ψ = ψ_h^{n-1}` as
written in Section 6.4 and `Ψ = -ψ_h^{n-1}` matching `\eqref{eq:PNP-strong}`). -/
theorem existsUnique_pnpCarrierStep {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d))
    {τ σ μ α : ℝ} (hα : 0 < α) (Ψ : BrokenH2 T)
    (hcoerc : ∀ w : DGSpace T p, α * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
      formFrakAh T τ σ μ Ψ w w)
    (prev : DGSpace T p) :
    ∃! u_next ∈ nodalNonnegCone T p node, ∀ φ ∈ nodalNonnegCone T p node,
      ⟪BrokenH1.globalL2 T prev.toBrokenH1,
          BrokenH1.globalL2 T (φ - u_next).toBrokenH1⟫_ℝ ≤
        formFrakAh T τ σ μ Ψ u_next (φ - u_next) := by
  obtain ⟨hne, hclosed, hconv⟩ := l2_image_nodalNonnegCone_props T node
  have hvi := existsUnique_bilinVI_of_coercive T (nodalNonnegCone T p node)
    hne hclosed hconv
    (formFrakAhBilLM T p τ σ μ Ψ) (dgL2InnerLM T p (BrokenH1.globalL2 T prev.toBrokenH1))
    hα (fun w ↦ by simpa only [formFrakAhBilLM_apply] using hcoerc w)
  simpa only [dgL2InnerLM_apply, formFrakAhBilLM_apply] using hvi

private lemma sipNormSq_smul (σ c : ℝ) (w : BrokenH1 T) :
    sipNormSq T σ (c • w) = c ^ 2 * sipNormSq T σ w := by
  let _ := T.fintypeCell
  rw [sipNormSq_def, sipNormSq_def, brokenH1GradNormSq_def, brokenH1GradNormSq_def]
  have hg : ∀ K : Cell, ‖TauCeti.W1p.gradient ((c • w) K)‖ ^ 2 =
      c ^ 2 * ‖TauCeti.W1p.gradient (w K)‖ ^ 2 := fun K ↦ by
    rw [← BrokenH1.grad_def T (c • w), BrokenH1.grad_smul, BrokenH1.grad_def, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hj : ∀ e : ↥T.mesh.interiorFaces,
      (1 / T.facetMeshSize e) * ‖jumpVec T (c • w) e‖ ^ 2 =
        c ^ 2 * ((1 / T.facetMeshSize e) * ‖jumpVec T w e‖ ^ 2) := fun e ↦ by
    rw [jumpVec_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp_rw [hg, hj, ← Finset.mul_sum]
  ring

private def sipBilForm (σ : ℝ) (w₁ w₂ : BrokenH1 T) : ℝ :=
  (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      ⟪BrokenH1.grad T w₁ K, BrokenH1.grad T w₂ K⟫_ℝ) +
    ∑ e : ↥T.mesh.interiorFaces,
      (σ / T.facetMeshSize e) * ⟪jumpVec T w₁ e, jumpVec T w₂ e⟫_ℝ

private lemma sipBilForm_add_right (σ : ℝ) (w₁ w₂ w₃ : BrokenH1 T) :
    sipBilForm T σ w₁ (w₂ + w₃) = sipBilForm T σ w₁ w₂ + sipBilForm T σ w₁ w₃ := by
  simp only [sipBilForm, BrokenH1.grad_add, jumpVec_add, inner_add_right, Finset.sum_add_distrib,
    mul_add]
  ring

private lemma sipBilForm_smul_right (σ c : ℝ) (w₁ w₂ : BrokenH1 T) :
    sipBilForm T σ w₁ (c • w₂) = c * sipBilForm T σ w₁ w₂ := by
  simp only [sipBilForm, BrokenH1.grad_smul, jumpVec_smul, real_inner_smul_right,
    mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sipBilForm_add_left (σ : ℝ) (w₁ w₂ w₃ : BrokenH1 T) :
    sipBilForm T σ (w₁ + w₂) w₃ = sipBilForm T σ w₁ w₃ + sipBilForm T σ w₂ w₃ := by
  simp only [sipBilForm, BrokenH1.grad_add, jumpVec_add, inner_add_left, Finset.sum_add_distrib,
    mul_add]
  ring

private lemma sipBilForm_smul_left (σ c : ℝ) (w₁ w₂ : BrokenH1 T) :
    sipBilForm T σ (c • w₁) w₂ = c * sipBilForm T σ w₁ w₂ := by
  simp only [sipBilForm, BrokenH1.grad_smul, jumpVec_smul, real_inner_smul_left,
    mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private def sipL2BilLM {p : ℕ} (σ : ℝ) :
    dgL2Submodule T p →ₗ[ℝ] dgL2Submodule T p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        sipBilForm T σ ((DGSpace.l2Equiv T p).symm u).toBrokenH1
          ((DGSpace.l2Equiv T p).symm v).toBrokenH1
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, DGSpace.toBrokenH1_add, sipBilForm_add_right]
      map_smul' := fun c v ↦ by
        rw [map_smul, DGSpace.toBrokenH1_smul, sipBilForm_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      DGSpace.toBrokenH1_add, sipBilForm_add_left]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      DGSpace.toBrokenH1_smul, sipBilForm_smul_left, RingHom.id_apply, smul_eq_mul]

private lemma sipL2BilLM_self {p : ℕ} (σ : ℝ) (u : dgL2Submodule T p) :
    sipL2BilLM T (p := p) σ u u = sipNormSq T σ ((DGSpace.l2Equiv T p).symm u).toBrokenH1 := by
  change sipBilForm T σ ((DGSpace.l2Equiv T p).symm u).toBrokenH1
      ((DGSpace.l2Equiv T p).symm u).toBrokenH1 = _
  rw [sipBilForm, sipNormSq_def, brokenH1GradNormSq_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [BrokenH1.grad_def, real_inner_self_eq_norm_sq]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]; ring

private lemma continuous_sipNormSqL2 {p : ℕ} (σ : ℝ) :
    Continuous (fun u : dgL2Submodule T p ↦
      sipNormSq T σ ((DGSpace.l2Equiv T p).symm u).toBrokenH1) := by
  let Sop := bilinearFormInnerOp (sipL2BilLM T (p := p) σ)
  have heq : (fun u : dgL2Submodule T p ↦
        sipNormSq T σ ((DGSpace.l2Equiv T p).symm u).toBrokenH1) =
      fun u : dgL2Submodule T p ↦ ⟪Sop u, u⟫_ℝ := funext fun u ↦ by
    dsimp only [Sop]
    rw [bilinearFormInnerOp_inner, sipL2BilLM_self]
  rw [heq]
  exact continuous_inner.comp (Sop.continuous.prodMk continuous_id)

/-- **Broken Poincaré inequality on `DGSpace T p`** whenever `sipNormSq T σ` is definite (`w = 0`
when `‖w‖_{sip} = 0`). -/
theorem brokenPoincare_of_sipNormSq_inj {p : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hinj : ∀ w : DGSpace T p, sipNormSq T σ w.toBrokenH1 = 0 → w = 0) :
    ∃ c_P > 0, ∀ w : DGSpace T p,
      c_P * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ sipNormSq T σ w.toBrokenH1 := by
  by_cases hnt : Nontrivial (dgL2Submodule T p)
  · have : Nontrivial (dgL2Submodule T p) := hnt
    have hcomp : IsCompact (Metric.sphere (0 : dgL2Submodule T p) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : dgL2Submodule T p) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_sipNormSqL2 T σ).continuousOn
    set c_P : ℝ := sipNormSq T σ ((DGSpace.l2Equiv T p).symm u₀).toBrokenH1
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu₀_norm; exact one_ne_zero hu₀_norm.symm
    have hw₀_ne : (DGSpace.l2Equiv T p).symm u₀ ≠ 0 := fun h ↦ hu₀_ne (by
      have := congrArg (DGSpace.l2Equiv T p) h
      simpa using this)
    have hcP_nn : 0 ≤ c_P := sipNormSq_nonneg T hσ _
    have hcP_ne : c_P ≠ 0 := fun h ↦ hw₀_ne (hinj _ h)
    have hcP_pos : 0 < c_P := lt_of_le_of_ne hcP_nn (Ne.symm hcP_ne)
    refine ⟨c_P, hcP_pos, fun w ↦ ?_⟩
    set u : dgL2Submodule T p := DGSpace.l2Equiv T p w
    by_cases hu : u = 0
    · have h0 : BrokenH1.globalL2 T w.toBrokenH1 = 0 :=
        (DGSpace.l2Equiv_coe_apply T p w).symm.trans (by
          rw [show (DGSpace.l2Equiv T p w : dgL2Submodule T p) = 0 from hu, Submodule.coe_zero])
      have hnorm : ‖BrokenH1.globalL2 T w.toBrokenH1‖ = 0 := by rw [h0]; exact norm_zero
      rw [hnorm, zero_pow two_ne_zero, mul_zero]
      exact sipNormSq_nonneg T hσ w.toBrokenH1
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set s : dgL2Submodule T p := ‖u‖⁻¹ • u
      have hs_mem : s ∈ Metric.sphere (0 : dgL2Submodule T p) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
      have hmin := hu₀_min hs_mem
      change c_P ≤ sipNormSq T σ ((DGSpace.l2Equiv T p).symm s).toBrokenH1 at hmin
      have hsm : ((DGSpace.l2Equiv T p).symm s).toBrokenH1 = ‖u‖⁻¹ • w.toBrokenH1 := by
        dsimp only [s, u]
        rw [map_smul, LinearEquiv.symm_apply_apply, DGSpace.toBrokenH1_smul]
      rw [hsm, sipNormSq_smul] at hmin
      have hnu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnu
      have hmul := mul_le_mul_of_nonneg_right hmin hnu_sq.le
      have hcancel : (‖u‖⁻¹ ^ 2 * sipNormSq T σ w.toBrokenH1) * ‖u‖ ^ 2 =
          sipNormSq T σ w.toBrokenH1 := by
        field_simp [hnu.ne']
      rw [hcancel] at hmul
      have hnorm_u : ‖u‖ = ‖BrokenH1.globalL2 T w.toBrokenH1‖ := by
        dsimp only [u]
        rw [← Submodule.norm_coe, DGSpace.l2Equiv_coe_apply]
      rwa [hnorm_u] at hmul
  · have hsub : Subsingleton (dgL2Submodule T p) := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, one_pos, fun w ↦ ?_⟩
    have hu : DGSpace.l2Equiv T p w = 0 := hsub.elim _ _
    have h0 : BrokenH1.globalL2 T w.toBrokenH1 = 0 :=
      (DGSpace.l2Equiv_coe_apply T p w).symm.trans (by rw [hu, Submodule.coe_zero])
    have hnorm : ‖BrokenH1.globalL2 T w.toBrokenH1‖ = 0 := by rw [h0]; exact norm_zero
    rw [hnorm, zero_pow two_ne_zero, mul_zero]
    exact sipNormSq_nonneg T hσ w.toBrokenH1

/-- **Well-posedness of the electric potential equation `\eqref{eq:PNP-elpot}`**:
`ε a_h(ψ_h^n, φ_3) = ⟨ρ_h^n - ν_h^n + f, φ_3⟩_Ω` for all `φ_3 ∈ 𝕍_p`. -/
theorem existsUnique_pnpPotentialStep {p : ℕ} {perm σ c_a : ℝ}
    (hperm : 0 < perm) (hσ : 0 ≤ σ) (hc_a : 0 < c_a)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hinj : ∀ w : DGSpace T p, sipNormSq T σ w.toBrokenH1 = 0 → w = 0)
    (rhs : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! ψ_h : DGSpace T p, ∀ φ : DGSpace T p,
      perm * formAh T σ (DGSpace.toBrokenH2 T p ψ_h) (DGSpace.toBrokenH2 T p φ) =
        ⟪rhs, BrokenH1.globalL2 T φ.toBrokenH1⟫_ℝ := by
  obtain ⟨c_P, hc_P, hpoinc⟩ := brokenPoincare_of_sipNormSq_inj T hσ hinj
  have hcoerc : ∀ w : DGSpace T p,
      (perm * c_a * c_P) * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
        ((perm : ℝ) • formAhBilLM T p σ) w w := fun w ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, formAhBilLM_apply, smul_eq_mul]
    calc (perm * c_a * c_P) * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2
        = perm * (c_a * (c_P * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2)) := by ring
      _ ≤ perm * (c_a * sipNormSq T σ w.toBrokenH1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpoinc w) hc_a.le) hperm.le
      _ ≤ perm * formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) :=
          mul_le_mul_of_nonneg_left (h_ah w) hperm.le
  have him : (DGSpace.l2Equiv T p) '' (Set.univ : Set (DGSpace T p)) = Set.univ :=
    Set.image_univ_of_surjective (DGSpace.l2Equiv T p).surjective
  have hvi := existsUnique_bilinVI_of_coercive T Set.univ
    (him ▸ Set.univ_nonempty) (him ▸ isClosed_univ) (him ▸ convex_univ)
    ((perm : ℝ) • formAhBilLM T p σ) (dgL2InnerLM T p rhs) (by positivity) hcoerc
  obtain ⟨ψ_h, ⟨_, hψ_vi⟩, hψ_uniq⟩ := hvi
  refine ⟨ψ_h, fun φ ↦ ?_, fun ψ' hψ' ↦ hψ_uniq ψ' ⟨mem_univ _, fun φ _ ↦ ?_⟩⟩
  · have hpos := hψ_vi (ψ_h + φ) (mem_univ _)
    have hneg := hψ_vi (ψ_h - φ) (mem_univ _)
    rw [add_sub_cancel_left, dgL2InnerLM_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      formAhBilLM_apply, smul_eq_mul] at hpos
    have hneg' : -φ = ψ_h - φ - ψ_h := by abel
    have hneg2 : dgL2InnerLM T p rhs (-φ) ≤ ((perm : ℝ) • formAhBilLM T p σ) ψ_h (-φ) := by
      simpa only [← hneg'] using hneg
    rw [map_neg, map_neg, dgL2InnerLM_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      formAhBilLM_apply, smul_eq_mul] at hneg2
    linarith
  · rw [dgL2InnerLM_apply, LinearMap.smul_apply, LinearMap.smul_apply, formAhBilLM_apply,
      smul_eq_mul, hψ' (φ - ψ')]

/-- Combined single-step well-posedness for one decoupled PNP time step
`\eqref{eq:PNP-pos}`–`\eqref{eq:PNP-elpot}` given carrier advection fields `Ψ_pos, Ψ_neg`
(allowing both `Ψ_neg = Ψ_pos` as written in Section 6.4 and `Ψ_neg = -Ψ_pos`). -/
theorem existsUnique_pnpDecoupledStep {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d))
    {τ σ μ perm c_a α_pos α_neg : ℝ} (hperm : 0 < perm) (hσ : 0 ≤ σ) (hc_a : 0 < c_a)
    (hα_pos : 0 < α_pos) (hα_neg : 0 < α_neg)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hinj : ∀ w : DGSpace T p, sipNormSq T σ w.toBrokenH1 = 0 → w = 0)
    (Ψ_pos Ψ_neg : BrokenH2 T)
    (hco_pos : ∀ w : DGSpace T p, α_pos * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
      formFrakAh T τ σ μ Ψ_pos w w)
    (hco_neg : ∀ w : DGSpace T p, α_neg * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
      formFrakAh T τ σ μ Ψ_neg w w)
    (ρ_prev ν_prev : DGSpace T p)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! triple : DGSpace T p × DGSpace T p × DGSpace T p,
      triple.1 ∈ nodalNonnegCone T p node ∧
      (∀ φ ∈ nodalNonnegCone T p node,
        ⟪BrokenH1.globalL2 T ρ_prev.toBrokenH1,
            BrokenH1.globalL2 T (φ - triple.1).toBrokenH1⟫_ℝ ≤
          formFrakAh T τ σ μ Ψ_pos triple.1 (φ - triple.1)) ∧
      triple.2.1 ∈ nodalNonnegCone T p node ∧
      (∀ φ ∈ nodalNonnegCone T p node,
        ⟪BrokenH1.globalL2 T ν_prev.toBrokenH1,
            BrokenH1.globalL2 T (φ - triple.2.1).toBrokenH1⟫_ℝ ≤
          formFrakAh T τ σ μ Ψ_neg triple.2.1 (φ - triple.2.1)) ∧
      (∀ φ : DGSpace T p,
        perm * formAh T σ (DGSpace.toBrokenH2 T p triple.2.2) (DGSpace.toBrokenH2 T p φ) =
          ⟪BrokenH1.globalL2 T triple.1.toBrokenH1 - BrokenH1.globalL2 T triple.2.1.toBrokenH1 + f,
            BrokenH1.globalL2 T φ.toBrokenH1⟫_ℝ) := by
  obtain ⟨ρ_n, ⟨hρ_mem, hρ_vi⟩, hρ_uniq⟩ :=
    existsUnique_pnpCarrierStep T node hα_pos Ψ_pos hco_pos ρ_prev
  obtain ⟨ν_n, ⟨hν_mem, hν_vi⟩, hν_uniq⟩ :=
    existsUnique_pnpCarrierStep T node hα_neg Ψ_neg hco_neg ν_prev
  obtain ⟨ψ_n, hψ_eq, hψ_uniq⟩ := existsUnique_pnpPotentialStep T hperm hσ hc_a h_ah hinj
    (BrokenH1.globalL2 T ρ_n.toBrokenH1 - BrokenH1.globalL2 T ν_n.toBrokenH1 + f)
  refine ⟨⟨ρ_n, ν_n, ψ_n⟩, ⟨hρ_mem, hρ_vi, hν_mem, hν_vi, hψ_eq⟩, ?_⟩
  rintro ⟨ρ', ν', ψ'⟩ ⟨hρ'_m, hρ'_v, hν'_m, hν'_v, hψ'_e⟩
  have h1 : ρ' = ρ_n := hρ_uniq ρ' ⟨hρ'_m, hρ'_v⟩
  have h2 : ν' = ν_n := hν_uniq ν' ⟨hν'_m, hν'_v⟩
  subst h1; subst h2
  have h3 : ψ' = ψ_n := hψ_uniq ψ' hψ'_e
  subst h3
  rfl

/-- **Non-vacuity witness for broken Poincaré (`hinj`)**: on any `N`-cell uniform mesh of
`(0, 1)` (`0 < N`) with `0 < σ`, `sipNormSq T σ w.toBrokenH1 = 0` implies `w = 0`. -/
theorem uniformIntervalPolyhedralMesh_sipNormSq_inj (N : ℕ) (hN : 0 < N) {p : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (w : DGSpace (uniformIntervalPolyhedralMesh N hN) p)
    (hw : sipNormSq (uniformIntervalPolyhedralMesh N hN) σ w.toBrokenH1 = 0) :
    w = 0 := by
  let T := uniformIntervalPolyhedralMesh N hN
  change sipNormSq T σ w.toBrokenH1 = 0 at hw
  have hgrad0 : brokenH1GradNormSq T w.toBrokenH1 = 0 := by
    have hg_nn : 0 ≤ brokenH1GradNormSq T w.toBrokenH1 := by
      rw [brokenH1GradNormSq_def]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hj_nn : 0 ≤ σ * ∑ e : ↥T.mesh.interiorFaces,
        (1 / T.facetMeshSize e) * ‖jumpVec T w.toBrokenH1 e‖ ^ 2 :=
      mul_nonneg hσ.le (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _))
    rw [sipNormSq_def] at hw
    linarith
  have hjmp0 : ∑ e : ↥T.mesh.interiorFaces,
      (1 / T.facetMeshSize e) * ‖jumpVec T w.toBrokenH1 e‖ ^ 2 = 0 := by
    rw [sipNormSq_def, hgrad0, zero_add] at hw
    exact (mul_eq_zero.mp hw).resolve_left hσ.ne'
  have hconst_cell : ∀ K : Fin N, ∃ c : ℝ,
      TauCeti.W1p.value (w.toBrokenH1 K) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ c := fun K ↦ by
    have hk_sq : ‖TauCeti.W1p.gradient (w.toBrokenH1 K)‖ ^ 2 = 0 := by
      have hle : ‖TauCeti.W1p.gradient (w.toBrokenH1 K)‖ ^ 2 ≤
          brokenH1GradNormSq T w.toBrokenH1 := by
        rw [brokenH1GradNormSq_def]
        exact Finset.single_le_sum (s := @Finset.univ (Fin N) T.fintypeCell)
          (f := fun K' : Fin N ↦ ‖TauCeti.W1p.gradient (w.toBrokenH1 K')‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (@Finset.mem_univ (Fin N) T.fintypeCell K)
      linarith [sq_nonneg ‖TauCeti.W1p.gradient (w.toBrokenH1 K)‖]
    have hgrad_zero : TauCeti.W1p.gradient (w.toBrokenH1 K) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)
    have hpre : IsPreconnected (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))) := by
      have hconv : Convex ℝ (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))) := by
        dsimp only [T]
        rw [uniformIntervalPolyhedralMesh_cellDomain_eq_intervalDomain]
        intro x hx y hy a b ha hb hab
        simp only [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo] at hx hy ⊢
        exact convex_Ioo ((K : ℝ) / N) (((K : ℝ) + 1) / N) hx hy ha hb hab
      exact hconv.isPreconnected
    exact TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hpre hgrad_zero
  let c : Fin N → ℝ := fun K ↦ (hconst_cell K).choose
  have hc_ae : ∀ K : Fin N, TauCeti.W1p.value (w.toBrokenH1 K) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ c K :=
    fun K ↦ (hconst_cell K).choose_spec
  have heq_const_facet : ∀ {μ : Measure (EuclideanSpace ℝ (Fin 1))} {pt : EuclideanSpace ℝ (Fin 1)}
      {a b : ℝ}, μ {pt} ≠ 0 →
      ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ a) =ᵐ[μ.restrict {pt}] fun _ ↦ b) → a = b := by
    intro μ pt a b hne hae
    by_contra hab
    have hnull : (μ.restrict {pt}) {x | a ≠ b} = 0 := by
      simpa only [EventuallyEq, ae_iff] using hae
    have hset : {x : EuclideanSpace ℝ (Fin 1) | a ≠ b} ∩ {pt} = {pt} := by
      ext x; simp [hab]
    rw [Measure.restrict_apply (MeasurableSet.const _), hset] at hnull
    exact hne hnull
  have hmu0_singleton : ∀ pt : EuclideanSpace ℝ (Fin 1),
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] :
        Measure (EuclideanSpace ℝ (Fin 1))) {pt} ≠ 0 := by
    intro pt
    have hfin0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 = 0 := by simp
    rw [hfin0, MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
      MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
    exact one_ne_zero
  have hc0 : c ⟨0, hN⟩ = 0 := by
    have hmem0 : (0 : Fin (N + 1)) ∈ T.mesh.cellFaces ⟨0, hN⟩ := by
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_mesh, HybridHighOrder.cellFaces_uniformIntervalMesh,
        Finset.mem_insert]
      left; rfl
    have hbd0 : (0 : Fin (N + 1)) ∈ T.boundaryFaces := by
      rw [T.mem_boundaryFaces_iff]
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_mesh,
        HybridHighOrder.isInteriorFace_uniformIntervalMesh_iff]
      simp
    have hzb := w.zeroBoundary
    rw [hasZeroBoundaryTrace_def] at hzb
    have htr0 := hzb ⟨0, hN⟩ 0 hmem0 hbd0
    have htr_ae := T.cellFacetTraceL_ae_eq_of_continuousOn ⟨0, hN⟩ ⟨0, hmem0⟩
      continuous_const.continuousOn (hc_ae ⟨0, hN⟩)
    have hfac0 : T.cellFacetSet ⟨0, hN⟩ ⟨0, hmem0⟩ = {EuclideanSpace.single 0 (0 : ℝ)} := by
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_cellFacetSet]
      simp
    have h0_lp : (T.cellFacetTraceL ⟨0, hN⟩ ⟨0, hmem0⟩ (w.toBrokenH1 ⟨0, hN⟩) :
          EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
            μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1].restrict
              (T.cellFacetSet ⟨0, hN⟩ ⟨0, hmem0⟩)]
        fun _ ↦ (0 : ℝ) := by
      rw [htr0]; exact Lp.coeFn_zero ℝ 2 _
    have hconst_eq := h0_lp.symm.trans htr_ae
    rw [hfac0] at hconst_eq
    exact (heq_const_facet (hmu0_singleton _) hconst_eq).symm
  have hc_step : ∀ k : ℕ, (hk : k + 1 < N) → c ⟨k, Nat.lt_of_succ_lt hk⟩ = c ⟨k + 1, hk⟩ := by
    intro k hk
    let f : Fin (N + 1) := ⟨k + 1, by omega⟩
    have hf_int : f ∈ T.mesh.interiorFaces := by
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_mesh,
        HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff]
      exact ⟨by simp [f], hk⟩
    let e : ↥T.mesh.interiorFaces := ⟨f, hf_int⟩
    have hu_sq : ‖uJump T w.toBrokenH1 e‖ ^ 2 = 0 := by
      have hterm : (1 / T.facetMeshSize e) * ‖jumpVec T w.toBrokenH1 e‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (s := Finset.univ)
          (f := fun e' : ↥T.mesh.interiorFaces ↦
            (1 / T.facetMeshSize e') * ‖jumpVec T w.toBrokenH1 e'‖ ^ 2)
          (fun e' _ ↦ mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e').le)
            (sq_nonneg _))
          (Finset.mem_univ e)
        have hnn : 0 ≤ (1 / T.facetMeshSize e) * ‖jumpVec T w.toBrokenH1 e‖ ^ 2 :=
          mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)
        linarith
      have hpos : 0 < 1 / T.facetMeshSize e := div_pos zero_lt_one (T.facetMeshSize_pos e)
      rw [norm_jumpVec_eq_norm_uJump] at hterm
      exact (mul_eq_zero.mp hterm).resolve_left hpos.ne'
    have hu_zero : uJump T w.toBrokenH1 e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
    have htr_eq : traceLeft T w.toBrokenH1 e = traceRight T w.toBrokenH1 e :=
      sub_eq_zero.mp ((uJump_def T w.toBrokenH1 e).symm.trans hu_zero)
    have hL := traceLeft_ae_eq_of_continuousOn T w.toBrokenH1 e continuous_const.continuousOn
      (hc_ae (T.faceLeft e))
    have hR := traceRight_ae_eq_of_continuousOn T w.toBrokenH1 e continuous_const.continuousOn
      (hc_ae (T.faceRight e))
    have hfac_eq : T.interiorFacetSet e =
        {EuclideanSpace.single 0 ((((k : ℕ) : ℝ) + 1) / N)} := by
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_interiorFacetSet]
      simp [e, f]
    have hae_lr : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c (T.faceLeft e)) =ᵐ[
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 1))).restrict
          {EuclideanSpace.single 0 ((((k : ℕ) : ℝ) + 1) / N)}]
        fun _ ↦ c (T.faceRight e) := by
      rw [← hfac_eq]
      exact hL.symm.trans (by rw [htr_eq]; exact hR)
    have hfl : T.faceLeft e = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      ext
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_faceLeft]
      simp [e, f]
    have hfr : T.faceRight e = ⟨k + 1, hk⟩ := by
      ext
      dsimp only [T]
      rw [uniformIntervalPolyhedralMesh_faceRight]
    rw [hfl, hfr] at hae_lr
    exact heq_const_facet (hmu0_singleton _) hae_lr
  have hc_all : ∀ k : ℕ, (hk : k < N) → c ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hc0
    | succ k ih =>
      intro hk
      exact (hc_step k hk).symm.trans (ih (Nat.lt_of_succ_lt hk))
  apply DGSpace.ext T
  funext K
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hzero : TauCeti.W1p.value ((0 : BrokenH1 T) K) = 0 := by
    rw [Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero]
  change TauCeti.W1p.value (w.toBrokenH1 K) =ᵐ[
    volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
    TauCeti.W1p.value ((0 : BrokenH1 T) K)
  rw [hzero]
  filter_upwards [hc_ae K, Lp.coeFn_zero ℝ 2
    (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))))] with x h1 h2
  rw [h1, hc_all K.1 K.2, h2, Pi.zero_apply]

end DecoupledPNP

end Papers.arxiv_2410_05040

end
