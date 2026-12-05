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

public import Papers.arxiv_2410_05040.DGCoercivity
public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4: Discrete DG Scheme, Well-Posedness, and Stability

Formalizes the backward-Euler discontinuous Galerkin scheme `\eqref{eq:dg-disc}` of Section 4
(`sec:dg-disc`) of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* Bilinear maps `cAhBrokenBilLM` and `cAhBilLM`, and the Riesz-represented operator `cAhOperator`
  together with its strong monotonicity `cAhOperator_stronglyMonotone`.
* Existence and uniqueness of discrete steps (`existsUnique_dgStep_of_coercive`, `dgStep`, `dgSeq`).
* Discrete energy stability `dg_discrete_stability_of_ineq`, `dgSeq_stability`, and monotonic
  `L²` decay under `Δψ ≤ 0` (`dg_discrete_monotone_of_laplacian_nonpos`,
  `dgSeq_monotone_of_laplacian_nonpos`, `lem:dg-disc-energy`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section DiscreteSchemeAndStability

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

private lemma integrable_formBh_vol (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : BrokenH1 T) (K : Cell) :
    Integrable (fun x ↦ TauCeti.W1p.value (w K) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (v K) x⟫_ℝ)
      (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have hm : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient (v K) x⟫_ℝ) 2 μK := by
    refine (Lp.memLp (TauCeti.W1p.gradient (v K))).of_le_mul (c := ‖gradWkp ψ‖)
      (((Lp.aestronglyMeasurable (gradWkp ψ)).mono_measure
        (Measure.restrict_mono hsub le_rfl)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (v K)))) ?_
    filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact ((Lp.memLp (TauCeti.W1p.value (w K))).integrable_mul hm).congr
    (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_formBh_avg (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : BrokenH1 T)
    (e : ↥T.mesh.interiorFaces) :
    Integrable (fun x ↦ gradPsiDotNormal T ψ e x * avg T w e x * uJump T v e x)
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  have hm : MemLp (fun x ↦ gradPsiDotNormal T ψ e x * avg T w e x) 2 (T.facetMeasure e) := by
    refine (Lp.memLp (avg T w e)).of_le_mul (c := ‖gradWkp ψ‖)
      ((Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e)).mul
        (Lp.aestronglyMeasurable (avg T w e))) ?_
    filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact (hm.integrable_mul (Lp.memLp (uJump T v e))).congr
    (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_formBh_jmp (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : BrokenH1 T)
    (e : ↥T.mesh.interiorFaces) :
    Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * uJump T w e x * uJump T v e x)
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  have hm : MemLp (fun x ↦ |gradPsiDotNormal T ψ e x| * uJump T w e x) 2 (T.facetMeasure e) := by
    refine (Lp.memLp (uJump T w e)).of_le_mul (c := ‖gradWkp ψ‖)
      ((continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e))).mul
        (Lp.aestronglyMeasurable (uJump T w e))) ?_
    filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact (hm.integrable_mul (Lp.memLp (uJump T v e))).congr
    (Eventually.of_forall fun _ ↦ rfl)

private lemma formAh_add_right (σ : ℝ) (u v₁ v₂ : BrokenH2 T) :
    formAh T σ u (v₁ + v₂) = formAh T σ u v₁ + formAh T σ u v₂ := by
  simp only [formAh_eq_sum_inner, BrokenH2.toBrokenH1_add, BrokenH1.grad_add,
    jumpVec_add, avgGrad_add, inner_add_left, inner_add_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formAh_smul_right (σ c : ℝ) (u v : BrokenH2 T) :
    formAh T σ u (c • v) = c * formAh T σ u v := by
  simp only [formAh_eq_sum_inner, BrokenH2.toBrokenH1_smul, BrokenH1.grad_smul,
    jumpVec_smul, avgGrad_smul, real_inner_smul_left, real_inner_smul_right,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma formAh_add_left (σ : ℝ) (u₁ u₂ v : BrokenH2 T) :
    formAh T σ (u₁ + u₂) v = formAh T σ u₁ v + formAh T σ u₂ v := by
  simp only [formAh_eq_sum_inner, BrokenH2.toBrokenH1_add, BrokenH1.grad_add,
    jumpVec_add, avgGrad_add, inner_add_left, inner_add_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formAh_smul_left (σ c : ℝ) (u v : BrokenH2 T) :
    formAh T σ (c • u) v = c * formAh T σ u v := by
  simp only [formAh_eq_sum_inner, BrokenH2.toBrokenH1_smul, BrokenH1.grad_smul,
    jumpVec_smul, avgGrad_smul, real_inner_smul_left, real_inner_smul_right,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma formBh_add_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (u₁ w₁ w₂ : BrokenH1 T) :
    formBh T ψ μ u₁ (w₁ + w₂) = formBh T ψ μ u₁ w₁ + formBh T ψ μ u₁ w₂ := by
  rw [formBh_def, formBh_def, formBh_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient ((w₁ + w₂) K) x⟫_ℝ =
      (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w₁ K) x⟫_ℝ) +
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w₂ K) x⟫_ℝ := fun K ↦ by
    rw [← integral_add (integrable_formBh_vol T ψ u₁ w₁ K) (integrable_formBh_vol T ψ u₁ w₂ K)]
    refine integral_congr_ae ?_
    have hg : TauCeti.W1p.gradient ((w₁ + w₂) K) =
        TauCeti.W1p.gradient (w₁ K) + TauCeti.W1p.gradient (w₂ K) := by
      rw [← BrokenH1.grad_def T (w₁ + w₂), BrokenH1.grad_add, BrokenH1.grad_def,
        BrokenH1.grad_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_add (TauCeti.W1p.gradient (w₁ K)) (TauCeti.W1p.gradient (w₂ K)))] with x hx
    rw [hg, hx, Pi.add_apply, inner_add_right, mul_add]
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T u₁ e x * uJump T (w₁ + w₂) e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T u₁ e x * uJump T w₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T u₁ e x * uJump T w₂ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBh_avg T ψ u₁ w₁ e) (integrable_formBh_avg T ψ u₁ w₂ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁ e) (uJump T w₂ e)] with x hx
    rw [uJump_add, hx, Pi.add_apply, mul_add]
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T u₁ e x * uJump T (w₁ + w₂) e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T u₁ e x * uJump T w₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T u₁ e x * uJump T w₂ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBh_jmp T ψ u₁ w₁ e) (integrable_formBh_jmp T ψ u₁ w₂ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁ e) (uJump T w₂ e)] with x hx
    rw [uJump_add, hx, Pi.add_apply, mul_add]
  simp_rw [hK, he1, he2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formBh_smul_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ c : ℝ) (u₁ w₁ : BrokenH1 T) :
    formBh T ψ μ u₁ (c • w₁) = c * formBh T ψ μ u₁ w₁ := by
  rw [formBh_def, formBh_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient ((c • w₁) K) x⟫_ℝ =
      c * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (u₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w₁ K) x⟫_ℝ := fun K ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hg : TauCeti.W1p.gradient ((c • w₁) K) = c • TauCeti.W1p.gradient (w₁ K) := by
      rw [← BrokenH1.grad_def T (c • w₁), BrokenH1.grad_smul, BrokenH1.grad_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_smul c (TauCeti.W1p.gradient (w₁ K)))] with x hx
    rw [hg, hx, Pi.smul_apply, real_inner_smul_right]; ring
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T u₁ e x * uJump T (c • w₁) e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T u₁ e x * uJump T w₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w₁ e)] with x hx
    rw [uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T u₁ e x * uJump T (c • w₁) e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T u₁ e x * uJump T w₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w₁ e)] with x hx
    rw [uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hK, he1, he2]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma formBh_add_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (w₁ w₂ v₁ : BrokenH1 T) :
    formBh T ψ μ (w₁ + w₂) v₁ = formBh T ψ μ w₁ v₁ + formBh T ψ μ w₂ v₁ := by
  rw [formBh_def, formBh_def, formBh_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value ((w₁ + w₂) K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v₁ K) x⟫_ℝ =
      (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v₁ K) x⟫_ℝ) +
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w₂ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v₁ K) x⟫_ℝ := fun K ↦ by
    rw [← integral_add (integrable_formBh_vol T ψ w₁ v₁ K) (integrable_formBh_vol T ψ w₂ v₁ K)]
    refine integral_congr_ae ?_
    have hv : TauCeti.W1p.value ((w₁ + w₂) K) =
        TauCeti.W1p.value (w₁ K) + TauCeti.W1p.value (w₂ K) := by
      rw [← BrokenH1.value_def T (w₁ + w₂), BrokenH1.value_add, BrokenH1.value_def,
        BrokenH1.value_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_add (TauCeti.W1p.value (w₁ K)) (TauCeti.W1p.value (w₂ K)))] with x hx
    rw [hv, hx, Pi.add_apply, add_mul]
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T (w₁ + w₂) e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T w₁ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T w₂ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBh_avg T ψ w₁ v₁ e) (integrable_formBh_avg T ψ w₂ v₁ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (avg T w₁ e) (avg T w₂ e)] with x hx
    rw [avg_add, hx, Pi.add_apply]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T (w₁ + w₂) e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      (∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T w₁ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T w₂ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_add (integrable_formBh_jmp T ψ w₁ v₁ e) (integrable_formBh_jmp T ψ w₂ v₁ e)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (uJump T w₁ e) (uJump T w₂ e)] with x hx
    rw [uJump_add, hx, Pi.add_apply]; ring
  simp_rw [hK, he1, he2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  ring

private lemma formBh_smul_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ c : ℝ) (w₁ v₁ : BrokenH1 T) :
    formBh T ψ μ (c • w₁) v₁ = c * formBh T ψ μ w₁ v₁ := by
  rw [formBh_def, formBh_def]
  have hK : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value ((c • w₁) K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v₁ K) x⟫_ℝ =
      c * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w₁ K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v₁ K) x⟫_ℝ := fun K ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hv : TauCeti.W1p.value ((c • w₁) K) = c • TauCeti.W1p.value (w₁ K) := by
      rw [← BrokenH1.value_def T (c • w₁), BrokenH1.value_smul, BrokenH1.value_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl
      (Lp.coeFn_smul c (TauCeti.W1p.value (w₁ K)))] with x hx
    rw [hv, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he1 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T (c • w₁) e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T w₁ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (avg T w₁ e)] with x hx
    rw [avg_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  have he2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T (c • w₁) e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      c * ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T w₁ e x * uJump T v₁ e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (uJump T w₁ e)] with x hx
    rw [uJump_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hK, he1, he2]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Bilinear form `𝒜_h(u, v)` on `BrokenH2 T × BrokenH2 T` as an `ℝ`-linear map. -/
def cAhBrokenBilLM (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) :
    BrokenH2 T →ₗ[ℝ] BrokenH2 T →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ cAh T ψ τ σ μ u v
      map_add' := fun v₁ v₂ ↦ by
        simp only [cAh_def, BrokenH2.toBrokenH1_add, BrokenH1.globalL2_add, inner_add_right,
          formAh_add_right, formBh_add_right]
        ring
      map_smul' c v := by
        simp only [cAh_def, BrokenH2.toBrokenH1_smul, BrokenH1.globalL2_smul,
          real_inner_smul_right, RingHom.id_apply, formAh_smul_right, formBh_smul_right]
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, cAh_def,
      BrokenH2.toBrokenH1_add, BrokenH1.globalL2_add, inner_add_left,
      formAh_add_left, formBh_add_left]
    ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      cAh_def, BrokenH2.toBrokenH1_smul, BrokenH1.globalL2_smul, real_inner_smul_left,
      formAh_smul_left, formBh_smul_left]
    ring

@[simp] theorem cAhBrokenBilLM_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u v : BrokenH2 T) : cAhBrokenBilLM T ψ τ σ μ u v = cAh T ψ τ σ μ u v := by rfl

theorem cAh_sub_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w₁ w₂ v : BrokenH2 T) :
    cAh T ψ τ σ μ (w₁ - w₂) v = cAh T ψ τ σ μ w₁ v - cAh T ψ τ σ μ w₂ v := by
  have h := congrArg (fun L : BrokenH2 T →ₗ[ℝ] ℝ ↦ L v)
    ((cAhBrokenBilLM T ψ τ σ μ).map_sub w₁ w₂)
  simpa only [cAhBrokenBilLM_apply, LinearMap.sub_apply] using h

theorem cAh_sub_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w v₁ v₂ : BrokenH2 T) :
    cAh T ψ τ σ μ w (v₁ - v₂) = cAh T ψ τ σ μ w v₁ - cAh T ψ τ σ μ w v₂ :=
  (cAhBrokenBilLM T ψ τ σ μ w).map_sub v₁ v₂

/-- Bilinear `DGSpace T p` form `(u, v) ↦ 𝒜_h(u, v)` as an `ℝ`-linear map. -/
def cAhBilLM (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) :
    DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ where
  toFun u := (cAhBrokenBilLM T ψ τ σ μ (DGSpace.toBrokenH2 T p u)).comp (DGSpace.toBrokenH2 T p)
  map_add' u₁ u₂ := by
    ext v; simp
  map_smul' c u := by
    ext v; simp

@[simp] theorem cAhBilLM_apply (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u v : DGSpace T p) :
    cAhBilLM T p ψ τ σ μ u v =
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v) := by
  simp [cAhBilLM]

/-- Riesz-represented continuous linear operator `E →L[ℝ] E` associated with any bilinear form on a
finite-dimensional real Hilbert space `E`. -/
def bilinearFormInnerOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ E).symm (B u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by
        apply ext_inner_right ℝ
        intro v
        simp only [map_add, InnerProductSpace.toDual_symm_apply,
          LinearMap.coe_toContinuousLinearMap', inner_add_left]
      map_smul' := fun c u ↦ by
        apply ext_inner_right ℝ
        intro v
        simp only [map_smul, InnerProductSpace.toDual_symm_apply,
          LinearMap.coe_toContinuousLinearMap', RingHom.id_apply, inner_smul_left, conj_trivial] }

@[simp] theorem bilinearFormInnerOp_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) :
    ⟪bilinearFormInnerOp B u, v⟫_ℝ = B u v := by
  simp only [bilinearFormInnerOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, InnerProductSpace.toDual_symm_apply]

/-- Bundled `L²(Ω)`-subspace operator `A_h : dgL2Submodule T p →L[ℝ] dgL2Submodule T p`
associated with `𝒜_h`. -/
def cAhOperator (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) :
    dgL2Submodule T p →L[ℝ] dgL2Submodule T p :=
  bilinearFormInnerOp
    { toFun := fun u ↦ (cAhBilLM T p ψ τ σ μ ((DGSpace.l2Equiv T p).symm u)).comp
        (DGSpace.l2Equiv T p).symm.toLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }

theorem cAhOperator_inner (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u v : dgL2Submodule T p) :
    ⟪cAhOperator T p ψ τ σ μ u, v⟫_ℝ =
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p ((DGSpace.l2Equiv T p).symm u))
        (DGSpace.toBrokenH2 T p ((DGSpace.l2Equiv T p).symm v)) := by
  dsimp only [cAhOperator]
  rw [bilinearFormInnerOp_inner]
  simp

theorem cAhOperator_stronglyMonotone {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (K : Set (dgL2Submodule T p)) (Lvec : dgL2Submodule T p) :
    GameTheory.IsStronglyMonotoneOperatorOn K c_A (fun u ↦ cAhOperator T p ψ τ σ μ u - Lvec) := by
  intro u _ v _
  rw [sub_sub_sub_cancel_right, ← map_sub, cAhOperator_inner]
  have hnorm : ‖u - v‖ ^ 2 =
      brokenL2NormSq T ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1 := by
    rw [← norm_globalL2_sq, DGSpace.globalL2_l2Equiv_symm]; rfl
  have hbd : brokenL2NormSq T ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1 ≤
      dgEnergyNormSq T ψ τ σ μ ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1 := by
    rw [dgEnergyNormSq_def]
    have h1 : 0 ≤ τ * sipNormSq T σ ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1 :=
      mul_nonneg hτ (sipNormSq_nonneg T hσ _)
    have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| *
          (uJump T ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    linarith
  exact hnorm ▸ (mul_le_mul_of_nonneg_left hbd hcA.le).trans (hcoerc _)

/-- **Existence and uniqueness for one backward-Euler DG step `\eqref{eq:dg-disc}`** (Corollary
to `lem:dg-coerc`) via Stampacchia/Lax–Milgram on `dgL2Submodule T p`. -/
theorem existsUnique_dgStep_of_coercive {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : DGSpace T p, ∀ v : DGSpace T p,
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v) =
        ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := by
  let A := cAhOperator T p ψ τ σ μ
  let L : dgL2Submodule T p := (dgL2Submodule T p).orthogonalProjectionOnto f
  let G : dgL2Submodule T p → dgL2Submodule T p := fun x ↦ A x - L
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Set.univ : Set (dgL2Submodule T p))
      c_A G :=
    cAhOperator_stronglyMonotone T hτ hσ hμ hcA hcoerc Set.univ L
  let M : ℝ := max c_A ‖A‖
  have hLip : ∀ x ∈ (Set.univ : Set (dgL2Submodule T p)),
      ∀ y ∈ (Set.univ : Set (dgL2Submodule T p)), ‖G x - G y‖ ≤ M * ‖x - y‖ := by
    intro x _ y _
    have hsub : G x - G y = A (x - y) := by dsimp only [G]; rw [map_sub]; abel
    rw [hsub]
    exact (A.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨uL, huL_vi, huL_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (K := Set.univ) ⟨0, mem_univ _⟩ isClosed_univ.isComplete convex_univ hcA (le_max_left _ _)
      hstrong hLip
  have hinner_L : ∀ v : DGSpace T p,
      ⟪L, DGSpace.l2Equiv T p v⟫_ℝ = ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := fun v ↦ by
    have hproj : (L : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        BrokenH1.globalL2 T (dgL2Proj T p f).toBrokenH1 :=
      (dgL2Proj_globalL2_eq_orthogonalProjection T p f).symm
    change ⟪(L : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (DGSpace.l2Equiv T p v :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ = _
    rw [hproj, DGSpace.l2Equiv_coe_apply, dgL2Proj_inner_eq]
  have hiff : ∀ uL' : dgL2Submodule T p,
      GameTheory.IsVariationalInequalitySol Set.univ G uL' ↔
        ∀ v : DGSpace T p, cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p ((DGSpace.l2Equiv T p).symm uL'))
          (DGSpace.toBrokenH2 T p v) = ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := fun uL' ↦ by
    rw [GameTheory.isVariationalInequalitySol_iff]
    constructor
    · intro ⟨_, hineq⟩ v
      have hpos := hineq (uL' + DGSpace.l2Equiv T p v) (mem_univ _)
      have hneg := hineq (uL' - DGSpace.l2Equiv T p v) (mem_univ _)
      rw [add_sub_cancel_left] at hpos
      rw [sub_sub_cancel_left, inner_neg_right] at hneg
      have hzero : ⟪G uL', DGSpace.l2Equiv T p v⟫_ℝ = 0 := by linarith
      dsimp only [G] at hzero
      rw [inner_sub_left, sub_eq_zero, cAhOperator_inner, LinearEquiv.symm_apply_apply,
        hinner_L v] at hzero
      exact hzero
    · intro heq
      refine ⟨mem_univ _, fun y _ ↦ ?_⟩
      let v : DGSpace T p := (DGSpace.l2Equiv T p).symm (y - uL')
      have hv : y - uL' = DGSpace.l2Equiv T p v := ((DGSpace.l2Equiv T p).apply_symm_apply _).symm
      rw [hv]
      dsimp only [G]
      rw [inner_sub_left, cAhOperator_inner, LinearEquiv.symm_apply_apply, hinner_L v, heq v,
        sub_self]
  refine ⟨(DGSpace.l2Equiv T p).symm uL, (hiff uL).mp huL_vi, fun u' hu' ↦ ?_⟩
  have heq := huL_uniq (DGSpace.l2Equiv T p u') ((hiff (DGSpace.l2Equiv T p u')).mpr (by
    simpa only [LinearEquiv.symm_apply_apply] using hu'))
  exact ((congrArg (DGSpace.l2Equiv T p).symm heq).symm.trans
    (LinearEquiv.symm_apply_apply _ _)).symm

/-- Unique backward-Euler DG step solution in `DGSpace T p` for `\eqref{eq:dg-disc}`. -/
def dgStep {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : DGSpace T p :=
  (existsUnique_dgStep_of_coercive T hτ hσ hμ hcA hcoerc f).choose

theorem dgStep_spec {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : DGSpace T p) :
    cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p (dgStep T hτ hσ hμ hcA hcoerc f))
        (DGSpace.toBrokenH2 T p v) =
      ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ :=
  (existsUnique_dgStep_of_coercive T hτ hσ hμ hcA hcoerc f).choose_spec.1 v

theorem eq_dgStep {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {u : DGSpace T p}
    (hu : ∀ v : DGSpace T p, cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v) =
      ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ) :
    u = dgStep T hτ hσ hμ hcA hcoerc f :=
  (existsUnique_dgStep_of_coercive T hτ hσ hμ hcA hcoerc f).choose_spec.2 u hu

/-- Iterated backward-Euler DG sequence `(u_h^n)_{n ≥ 0}` in `DGSpace T p` starting from
`u_h^0 = dgL2Proj T p u₀`. -/
def dgSeq {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℕ → DGSpace T p :=
  Nat.rec (dgL2Proj T p u₀) fun _ u_prev ↦
    dgStep T hτ hσ hμ hcA hcoerc (BrokenH1.globalL2 T u_prev.toBrokenH1)

@[simp] theorem dgSeq_zero {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    dgSeq T hτ hσ hμ hcA hcoerc u₀ 0 = dgL2Proj T p u₀ := by rfl

theorem dgSeq_succ {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1) =
      dgStep T hτ hσ hμ hcA hcoerc
        (BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ n).toBrokenH1) := by rfl

theorem dgSeq_spec {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (n : ℕ) (v : DGSpace T p) :
    cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p (dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)))
        (DGSpace.toBrokenH2 T p v) =
      ⟪BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ n).toBrokenH1,
        BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ :=
  dgStep_spec T hτ hσ hμ hcA hcoerc _ v

/-- **Lemma `lem:dg-disc-energy` (Discrete stability)**: for any solution `u_next` satisfying
`𝒜_h(u_next, u_next) ≤ ⟨u_prev, u_next⟩_{L²}` (including both the unconstrained DG step and the
nodal VI step tested at `0`), `(1/2)‖u_next‖² ≤ (1/2)‖u_prev‖² - c_a τ ‖u_next‖_{sip}² -
(τ μ / 2)‖|∇ψ·n|¹/² ⌊u_next⌋‖² - τ ∑_K (-1/2 ∫_K u_next² Δψ)`. -/
theorem dg_discrete_stability_of_ineq {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    {τ σ μ c_a : ℝ} (hτ : 0 ≤ τ)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    {u_prev u_next : DGSpace T p}
    (hineq : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p u_next) ≤
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ) :
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 -
        c_a * τ * sipNormSq T σ u_next.toBrokenH1 -
        (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * (uJump T u_next.toBrokenH1 e x) ^ 2
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (u_next.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
  rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, real_inner_self_eq_norm_sq,
    formBh_dg_self_eq T ψ μ u_next] at hineq
  have hah := mul_le_mul_of_nonneg_left (h_ah u_next) hτ
  have hcs : ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 +
        (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm
      (BrokenH1.globalL2 T u_prev.toBrokenH1) (BrokenH1.globalL2 T u_next.toBrokenH1))
    nlinarith [sq_nonneg
      (‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ - ‖BrokenH1.globalL2 T u_next.toBrokenH1‖)]
  linarith

/-- Monotonic `L²` energy decay along any step satisfying `dg_discrete_stability_of_ineq` when
`Δψ ≤ 0` a.e., `0 ≤ τ`, `0 ≤ σ`, `0 ≤ μ`, and `0 ≤ c_a`. -/
theorem dg_discrete_monotone_of_laplacian_nonpos {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hca : 0 ≤ c_a)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    {u_prev u_next : DGSpace T p}
    (hineq : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p u_next) ≤
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ) :
    ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 ≤ ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 := by
  have hst := dg_discrete_stability_of_ineq T ψ hτ h_ah hineq
  have h1 : 0 ≤ c_a * τ * sipNormSq T σ u_next.toBrokenH1 :=
    mul_nonneg (mul_nonneg hca hτ) (sipNormSq_nonneg T hσ u_next.toBrokenH1)
  have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * (uJump T u_next.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have h3 : 0 ≤ τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (u_next.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
    refine mul_nonneg hτ (Finset.sum_nonneg fun K _ ↦ ?_)
    have hΔK : ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp ψ x ≤ 0 :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) hΔ
    have hint_le : ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (u_next.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x ≤ 0 :=
      integral_nonpos_of_ae (hΔK.mono fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)
    linarith
  linarith

/-- Specialization of Lemma `lem:dg-disc-energy` to iterates of `dgSeq`. -/
theorem dgSeq_stability {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_a c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ n).toBrokenH1‖ ^ 2 -
        c_a * τ * sipNormSq T σ (dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1 -
        (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| *
            (uJump T (dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1 e x) ^ 2
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value ((dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1 K) x) ^ 2 *
              laplacianWkp ψ x :=
  dg_discrete_stability_of_ineq T ψ hτ h_ah
    (le_of_eq (dgSeq_spec T hτ hσ hμ hcA hcoerc u₀ n _))

/-- Monotonic `L²(Ω)` energy decay along `dgSeq` when `Δψ ≤ 0` a.e. (`lem:dg-disc-energy`). -/
theorem dgSeq_monotone_of_laplacian_nonpos {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a c_A : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hca : 0 ≤ c_a) (hcA : 0 < c_A)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    ‖BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1‖ ^ 2 ≤
      ‖BrokenH1.globalL2 T (dgSeq T hτ hσ hμ hcA hcoerc u₀ n).toBrokenH1‖ ^ 2 :=
  dg_discrete_monotone_of_laplacian_nonpos T hΔ hτ hσ hμ hca h_ah
    (le_of_eq (dgSeq_spec T hτ hσ hμ hcA hcoerc u₀ n _))

end DiscreteSchemeAndStability

end Papers.arxiv_2410_05040

end
