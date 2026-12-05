/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.RankOneLift
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.FirstOrder.GradientResidualContraction
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Performance Verification of Gradient Descent on Unconstrained Parametric Quadratic Programs

Formalization of Section 3, Section 3.1,
and Appendix A of *Verification of First-Order Methods for Parametric
Quadratic Optimization* (Ranjan & Stellato, `arXiv:2403.03331`):

1. **Invariance and conservatism of performance estimation problems**:
   domain-translation invariance (`x ↦ x - x₀`) and orthogonal/isometric invariance
   (`LinearIsometryEquiv` and orthogonal matrix conjugation `Q * P * Qᵀ` for `Qᵀ * Q = 1`) of
   `StrongConvexOn univ μ`, `TauCeti.HasLipschitzGrad L`, and fixed-step gradient-descent iterates
   and error/residual norms, together with the relative contraction bound and worst-case radius
   conservatism `R = max ‖z₀ - z⋆₁‖ ‖z₀ - z⋆₂‖` across parameter instances.
2. **Unconstrained parametric QPs, closed-form iterates, and optimal step size**:
   connection of `(1 / 2) * (x ⬝ᵥ (P *ᵥ x)) + θ ⬝ᵥ x` to `Optimization.qpObj P θ x` and its unique
   global minimizer `Optimization.qpUnconstrainedMin P θ = -(P⁻¹ *ᵥ θ)` for `P.PosDef`, inductive
   closed-form gradient-descent iterate formula, finite-step residual bound, and both global
   optimality and strict uniqueness of `t⋆ = 2 / (μ + L)`.
3. **Residual matrices, Schur-complement SDPs, and Yakubovich $\mathcal{S}$-lemma tightness**:
   telescoping identity `z^K - z^{K - 1} = uqpMatH P t K *ᵥ z₀ + uqpMatE P t K *ᵥ θ` (`1 ≤ K`),
   expanded quadratic forms for $\ell_2$-ball initial-iterate and parameter sets, rank-one lifted
   SDP relaxations, and exact zero-relaxation-gap threshold and `sSup` equivalences (with explicit
   `Nonempty`, `BddAbove`, and compact-ball/SDP attainment) for both `Z`-only (`0 ≤ r_z`) and
   `Θ`-only (`0 ≤ r_θ`) verification problems.
4. **Two-dimensional comparison witnesses**:
   diagonal Hessian `P = Matrix.diagonal ![1, 10]` at `t = 2 / 11` exhibiting (i) initial-iterate
   warm-start sensitivity across `Z̄`, `Z₁`, and `Z_alt`, (ii) parameter-ball asymmetry between
   `Θ₁` and `Θ₂` strictly beating relative PEP bounds, and (iii) orthogonal Hessian rotation
   invariance of curvature `[1, 10]` alongside distinct iterate trajectories and warm-start bounds.

## Main declarations

- `Papers.arxiv_2403_03331.strongConvexOn_comp_sub_iff`,
  `Papers.arxiv_2403_03331.hasLipschitzGrad_comp_sub_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_comp_sub_eq`,
  `Papers.arxiv_2403_03331.strongConvexOn_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2403_03331.hasLipschitzGrad_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_comp_linearIsometryEquiv_eq`,
  `Papers.arxiv_2403_03331.orthogonalMatrixEquiv`,
  `Papers.arxiv_2403_03331.rayleigh_bounds_conj_of_orthogonal`,
  `Papers.arxiv_2403_03331.pep_relative_norm_sq_le`,
  `Papers.arxiv_2403_03331.pep_two_param_radius_conservatism`.
- `Papers.arxiv_2403_03331.uqp_obj_eq_and_unique_minimizer`,
  `Papers.arxiv_2403_03331.uqpGradIter_eq_closedForm`,
  `Papers.arxiv_2403_03331.uqpGradIter_succ_eq_closedForm`,
  `Papers.arxiv_2403_03331.gradStepContraction_two_div_add_lt`,
  `Papers.arxiv_2403_03331.gradStepResidualFactor_two_div_add_lt`,
  `Papers.arxiv_2403_03331.gradStepResidualFactor_eq_two_div_add_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_sub_pred_le_and_optimal_step`,
  `Papers.arxiv_2403_03331.norm_uqpGradIter_sub_pred_le_of_posDef`.
- `Papers.arxiv_2403_03331.uqpMatH`,
  `Papers.arxiv_2403_03331.uqpMatE`,
  `Papers.arxiv_2403_03331.uqpGradIter_sub_pred_eq_uqpMat`,
  `Papers.arxiv_2403_03331.uqpZOnlyObj`,
  `Papers.arxiv_2403_03331.uqpZOnlyObj_eq_expanded`,
  `Papers.arxiv_2403_03331.l2Ball_norm_le_iff_expanded`,
  `Papers.arxiv_2403_03331.uqpZOnlySdpObj`,
  `Papers.arxiv_2403_03331.IsUqpZOnlySdpFeasible`,
  `Papers.arxiv_2403_03331.uqpZOnly_le_iff_sdp_le`,
  `Papers.arxiv_2403_03331.sSup_uqpZOnlyObj_eq_sSup_sdp`,
  `Papers.arxiv_2403_03331.uqpThetaOnlyObj`,
  `Papers.arxiv_2403_03331.uqpThetaOnlySdpObj`,
  `Papers.arxiv_2403_03331.IsUqpThetaOnlySdpFeasible`,
  `Papers.arxiv_2403_03331.uqpThetaOnly_le_iff_sdp_le`,
  `Papers.arxiv_2403_03331.sSup_uqpThetaOnlyObj_eq_sSup_sdp`,
  `Papers.arxiv_2403_03331.exists_uqpSdpFeasible_and_not_fin2`.
- `Papers.arxiv_2403_03331.fin2_initial_set_comparison`,
  `Papers.arxiv_2403_03331.fin2_parameter_set_comparison`,
  `Papers.arxiv_2403_03331.fin2_quadratic_rotation_comparison`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:PEPdiff}` (lines 488–522) and `\label{eqn:pep_tau}`:
  `Papers.arxiv_2403_03331.strongConvexOn_comp_sub_iff`,
  `Papers.arxiv_2403_03331.hasLipschitzGrad_comp_sub_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_comp_sub_eq`,
  `Papers.arxiv_2403_03331.strongConvexOn_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2403_03331.hasLipschitzGrad_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_comp_linearIsometryEquiv_eq`,
  `Papers.arxiv_2403_03331.orthogonalMatrixEquiv`,
  `Papers.arxiv_2403_03331.rayleigh_bounds_conj_of_orthogonal`,
  `Papers.arxiv_2403_03331.pep_relative_norm_sq_le`,
  `Papers.arxiv_2403_03331.pep_two_param_radius_conservatism`.
- `\label{subsec:unconstrainedQP}`, and `\label{eqn:uqp_gd_zk}`:
  `Papers.arxiv_2403_03331.uqp_obj_eq_and_unique_minimizer`,
  `Papers.arxiv_2403_03331.uqpGradIter_eq_closedForm`,
  `Papers.arxiv_2403_03331.uqpGradIter_succ_eq_closedForm`.
- `\label{prop:optimal_t}` and `\label{apx:opt_t_proof}`:
  `Papers.arxiv_2403_03331.gradStepContraction_two_div_add_lt`,
  `Papers.arxiv_2403_03331.gradStepResidualFactor_two_div_add_lt`,
  `Papers.arxiv_2403_03331.gradStepResidualFactor_eq_two_div_add_iff`,
  `Papers.arxiv_2403_03331.norm_gradStepIter_sub_pred_le_and_optimal_step`,
  `Papers.arxiv_2403_03331.norm_uqpGradIter_sub_pred_le_of_posDef`.
- `\label{prob:UQP_verifyprob}`, and `\label{prob:UQP_VP_Thetaonly_SDP}`:
  `Papers.arxiv_2403_03331.uqpMatH`,
  `Papers.arxiv_2403_03331.uqpMatE`,
  `Papers.arxiv_2403_03331.uqpGradIter_sub_pred_eq_uqpMat`,
  `Papers.arxiv_2403_03331.uqpZOnlyObj`,
  `Papers.arxiv_2403_03331.uqpZOnlyObj_eq_expanded`,
  `Papers.arxiv_2403_03331.l2Ball_norm_le_iff_expanded`,
  `Papers.arxiv_2403_03331.uqpZOnlySdpObj`,
  `Papers.arxiv_2403_03331.IsUqpZOnlySdpFeasible`,
  `Papers.arxiv_2403_03331.uqpZOnly_le_iff_sdp_le`,
  `Papers.arxiv_2403_03331.sSup_uqpZOnlyObj_eq_sSup_sdp`,
  `Papers.arxiv_2403_03331.uqpThetaOnlyObj`,
  `Papers.arxiv_2403_03331.uqpThetaOnlySdpObj`,
  `Papers.arxiv_2403_03331.IsUqpThetaOnlySdpFeasible`,
  `Papers.arxiv_2403_03331.uqpThetaOnly_le_iff_sdp_le`,
  `Papers.arxiv_2403_03331.sSup_uqpThetaOnlyObj_eq_sSup_sdp`,
  `Papers.arxiv_2403_03331.exists_uqpSdpFeasible_and_not_fin2`.
- `\label{fig:uqp_exp1}`, and `\label{fig:uqp_exp3}`:
  `Papers.arxiv_2403_03331.fin2_initial_set_comparison`,
  `Papers.arxiv_2403_03331.fin2_parameter_set_comparison`,
  `Papers.arxiv_2403_03331.fin2_quadratic_rotation_comparison`.

## Formalization notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. Domain-Shift and Orthogonal Invariance & PEP Relative-Bound Conservatism -/

section InvarianceAndPEP

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Translating the domain by `-x₀` preserves `StrongConvexOn univ μ`. -/
theorem strongConvexOn_comp_sub {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn univ μ f) (x₀ : E) :
    StrongConvexOn univ μ (fun x ↦ f (x - x₀)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hbase := hf.2 (mem_univ (x - x₀)) (mem_univ (y - x₀)) ha hb hab
  rwa [← hcomb, sub_sub_sub_cancel_right] at hbase

/-- Exact equivalence of `StrongConvexOn univ μ` under additive domain shifts `x ↦ x - x₀`. -/
theorem strongConvexOn_comp_sub_iff {μ : ℝ} (f : E → ℝ) (x₀ : E) :
    StrongConvexOn univ μ (fun x ↦ f (x - x₀)) ↔ StrongConvexOn univ μ f :=
  ⟨fun h ↦ by simpa only [sub_neg_eq_add, add_sub_cancel_right] using
    strongConvexOn_comp_sub h (-x₀), fun h ↦ strongConvexOn_comp_sub h x₀⟩

/-- Translating the domain by `-x₀` preserves `TauCeti.HasLipschitzGrad L`. -/
theorem hasLipschitzGrad_comp_sub {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ : E) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f (x - x₀)) (fun x ↦ g (x - x₀)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hsmooth.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x := by
      simpa using (hasFDerivAt_id x).sub_const x₀
    exact ((hsmooth.hasFDerivAt (x - x₀)).comp x hsub).congr_fderiv (by ext v; simp)
  · simpa only [sub_sub_sub_cancel_right] using hsmooth.lipschitz (x - x₀) (y - x₀)

/-- Exact equivalence of `TauCeti.HasLipschitzGrad L` under additive domain shifts `x ↦ x - x₀`. -/
theorem hasLipschitzGrad_comp_sub_iff {L : ℝ} (f : E → ℝ) (g : E → E) (x₀ : E) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f (x - x₀)) (fun x ↦ g (x - x₀)) ↔
      TauCeti.HasLipschitzGrad L f g :=
  ⟨fun h ↦ by simpa only [sub_neg_eq_add, add_sub_cancel_right] using
    hasLipschitzGrad_comp_sub h (-x₀), fun h ↦ hasLipschitzGrad_comp_sub h x₀⟩

/-- Fixed-step gradient-descent iterates commute with additive domain shifts `x ↦ x - x₀`. -/
theorem gradStepIter_comp_sub (g : E → E) (t : ℝ) (z₀ x₀ : E) (k : ℕ) :
    Optimization.gradStepIter (fun x ↦ g (x - x₀)) t (z₀ + x₀) k =
      Optimization.gradStepIter g t z₀ k + x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Optimization.gradStepIter_succ, Optimization.gradStepIter_succ, ih, add_sub_cancel_right]
    abel

/-- Shifting the domain by `x₀` preserves gradient-descent error and consecutive-residual norms. -/
theorem norm_gradStepIter_comp_sub_eq (g : E → E) (t : ℝ) (z₀ zStar x₀ : E) (k : ℕ) :
    ‖Optimization.gradStepIter (fun x ↦ g (x - x₀)) t (z₀ + x₀) k - (zStar + x₀)‖ =
      ‖Optimization.gradStepIter g t z₀ k - zStar‖ ∧
    ‖Optimization.gradStepIter (fun x ↦ g (x - x₀)) t (z₀ + x₀) k -
        Optimization.gradStepIter (fun x ↦ g (x - x₀)) t (z₀ + x₀) (k - 1)‖ =
      ‖Optimization.gradStepIter g t z₀ k - Optimization.gradStepIter g t z₀ (k - 1)‖ := by
  simp only [gradStepIter_comp_sub, add_sub_add_right_eq_sub, and_self]

/-- Composing with a linear isometric equivalence `U : E ≃ₗᵢ[ℝ] F` preserves
`StrongConvexOn univ μ`. -/
theorem strongConvexOn_comp_linearIsometryEquiv {μ : ℝ} {f : F → ℝ}
    (hf : StrongConvexOn univ μ f) (U : E ≃ₗᵢ[ℝ] F) :
    StrongConvexOn univ μ (fun x ↦ f (U x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hbase := hf.2 (mem_univ (U x)) (mem_univ (U y)) ha hb hab
  have hmap : U (a • x + b • y) = a • U x + b • U y := by rw [map_add, map_smul, map_smul]
  have hnorm : ‖U x - U y‖ = ‖x - y‖ := by rw [← map_sub, U.norm_map]
  rwa [← hmap, hnorm] at hbase

/-- Exact equivalence of `StrongConvexOn univ μ` under any `U : E ≃ₗᵢ[ℝ] F`. -/
theorem strongConvexOn_comp_linearIsometryEquiv_iff {μ : ℝ} (f : F → ℝ) (U : E ≃ₗᵢ[ℝ] F) :
    StrongConvexOn univ μ (fun x ↦ f (U x)) ↔ StrongConvexOn univ μ f :=
  ⟨fun h ↦ by simpa only [LinearIsometryEquiv.apply_symm_apply] using
    strongConvexOn_comp_linearIsometryEquiv h U.symm,
    fun h ↦ strongConvexOn_comp_linearIsometryEquiv h U⟩

/-- Composing with `U : E ≃ₗᵢ[ℝ] F` preserves `TauCeti.HasLipschitzGrad L` with pulled-back
gradient `x ↦ U.symm (g (U x))`. -/
theorem hasLipschitzGrad_comp_linearIsometryEquiv {L : ℝ} {f : F → ℝ} {g : F → F}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (U : E ≃ₗᵢ[ℝ] F) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f (U x)) (fun x ↦ U.symm (g (U x))) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hsmooth.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ((hsmooth.hasFDerivAt (U x)).comp x
      U.toContinuousLinearEquiv.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, innerSL_apply_apply]
    calc ⟪g (U x), U v⟫_ℝ = ⟪U (U.symm (g (U x))), U v⟫_ℝ := by rw [U.apply_symm_apply]
      _ = ⟪U.symm (g (U x)), v⟫_ℝ := U.inner_map_map _ _
  · calc ‖U.symm (g (U x)) - U.symm (g (U y))‖ = ‖g (U x) - g (U y)‖ := by
          rw [← map_sub, U.symm.norm_map]
      _ ≤ L * ‖U x - U y‖ := hsmooth.lipschitz (U x) (U y)
      _ = L * ‖x - y‖ := by rw [← map_sub, U.norm_map]

/-- Exact equivalence of `TauCeti.HasLipschitzGrad L` under any `U : E ≃ₗᵢ[ℝ] F`. -/
theorem hasLipschitzGrad_comp_linearIsometryEquiv_iff {L : ℝ} (f : F → ℝ) (g : F → F)
    (U : E ≃ₗᵢ[ℝ] F) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f (U x)) (fun x ↦ U.symm (g (U x))) ↔
      TauCeti.HasLipschitzGrad L f g :=
  ⟨fun h ↦ by simpa only [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
    using hasLipschitzGrad_comp_linearIsometryEquiv h U.symm,
    fun h ↦ hasLipschitzGrad_comp_linearIsometryEquiv h U⟩

/-- Fixed-step gradient-descent iterates intertwine equivariantly with `U : E ≃ₗᵢ[ℝ] F`. -/
theorem gradStepIter_comp_linearIsometryEquiv (g : F → F) (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) (z₀ : E)
    (k : ℕ) :
    Optimization.gradStepIter (fun x ↦ U.symm (g (U x))) t z₀ k =
      U.symm (Optimization.gradStepIter g t (U z₀) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Optimization.gradStepIter_succ, Optimization.gradStepIter_succ, ih, U.apply_symm_apply,
      map_sub,
      map_smul]

/-- Orthogonal/isometric transformations preserve gradient-descent error and residual norms. -/
theorem norm_gradStepIter_comp_linearIsometryEquiv_eq (g : F → F) (U : E ≃ₗᵢ[ℝ] F) (t : ℝ)
    (z₀ : E) (zStar : F) (k : ℕ) :
    ‖Optimization.gradStepIter (fun x ↦ U.symm (g (U x))) t z₀ k - U.symm zStar‖ =
      ‖Optimization.gradStepIter g t (U z₀) k - zStar‖ ∧
    ‖Optimization.gradStepIter (fun x ↦ U.symm (g (U x))) t z₀ k -
        Optimization.gradStepIter (fun x ↦ U.symm (g (U x))) t z₀ (k - 1)‖ =
      ‖Optimization.gradStepIter g t (U z₀) k - Optimization.gradStepIter g t (U z₀) (k - 1)‖ := by
  simp only [gradStepIter_comp_linearIsometryEquiv, ← map_sub, LinearIsometryEquiv.norm_map,
    and_self]

/-- Squared-norm PEP relative contraction bound `‖z^K - z⋆‖ ^ 2 ≤ τ ^ (2 * K) * ‖z₀ - z⋆‖ ^ 2`
for `μ`-strongly convex, `L`-smooth functions under fixed-step gradient descent (`0 ≤ t`). -/
theorem pep_relative_norm_sq_le {μ L t : ℝ} {f : E → ℝ} {g : E → E} {zStar : E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hz : g zStar = 0) (ht : 0 ≤ t)
    (z₀ : E) (K : ℕ) :
    ‖Optimization.gradStepIter g t z₀ K - zStar‖ ^ 2 ≤
      Optimization.gradStepContraction μ L t ^ (2 * K) * ‖z₀ - zStar‖ ^ 2 := by
  have hlin := Optimization.norm_gradStepIter_sub_fixed_le hμ hL hf hsmooth hz ht z₀ K
  calc ‖Optimization.gradStepIter g t z₀ K - zStar‖ ^ 2
      ≤ (Optimization.gradStepContraction μ L t ^ K * ‖z₀ - zStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlin 2
    _ = Optimization.gradStepContraction μ L t ^ (2 * K) * ‖z₀ - zStar‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm K 2]

/-- Two-parameter PEP radius conservatism: any common initial-distance radius `r` valid for two
`(μ, L)`-instances with optimizers `zStar₁, zStar₂` from `z₀` satisfies
`max ‖z₀ - zStar₁‖ ‖z₀ - zStar₂‖ ≤ r`, and `R = max ‖z₀ - zStar₁‖ ‖z₀ - zStar₂‖` yields
simultaneous squared error and consecutive-residual bounds for both instances. -/
theorem pep_two_param_radius_conservatism {μ L t : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    {zStar₁ zStar₂ : E} (hμ : 0 < μ) (hL : 0 < L)
    (hf₁ : StrongConvexOn univ μ f₁) (hs₁ : TauCeti.HasLipschitzGrad L f₁ g₁)
    (hz₁ : g₁ zStar₁ = 0)
    (hf₂ : StrongConvexOn univ μ f₂) (hs₂ : TauCeti.HasLipschitzGrad L f₂ g₂)
    (hz₂ : g₂ zStar₂ = 0) (ht : 0 ≤ t) (z₀ : E) (K : ℕ) :
    let R := max ‖z₀ - zStar₁‖ ‖z₀ - zStar₂‖
    (∀ r : ℝ, ‖z₀ - zStar₁‖ ≤ r → ‖z₀ - zStar₂‖ ≤ r → R ≤ r) ∧
      ‖Optimization.gradStepIter g₁ t z₀ K - zStar₁‖ ^ 2 ≤
        Optimization.gradStepContraction μ L t ^ (2 * K) * R ^ 2 ∧
      ‖Optimization.gradStepIter g₂ t z₀ K - zStar₂‖ ^ 2 ≤
        Optimization.gradStepContraction μ L t ^ (2 * K) * R ^ 2 ∧
      ‖Optimization.gradStepIter g₁ t z₀ K - Optimization.gradStepIter g₁ t z₀ (K - 1)‖ ^ 2 ≤
        Optimization.gradStepResidualFactor μ L t K ^ 2 * R ^ 2 ∧
      ‖Optimization.gradStepIter g₂ t z₀ K - Optimization.gradStepIter g₂ t z₀ (K - 1)‖ ^ 2 ≤
        Optimization.gradStepResidualFactor μ L t K ^ 2 * R ^ 2 := by
  intro R
  have hR₁ : ‖z₀ - zStar₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hR₂ : ‖z₀ - zStar₂‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hres₁ := Optimization.norm_gradStepIter_sub_pred_le hμ hL hf₁ hs₁ hz₁ ht z₀ K
  have hres₂ := Optimization.norm_gradStepIter_sub_pred_le hμ hL hf₂ hs₂ hz₂ ht z₀ K
  refine ⟨fun _ h₁ h₂ ↦ max_le h₁ h₂,
    (pep_relative_norm_sq_le hμ hL hf₁ hs₁ hz₁ ht z₀ K).trans
      (mul_le_mul_of_nonneg_left hR₁
        (pow_nonneg (Optimization.gradStepContraction_nonneg _ _ _) _)),
    (pep_relative_norm_sq_le hμ hL hf₂ hs₂ hz₂ ht z₀ K).trans
      (mul_le_mul_of_nonneg_left hR₂
        (pow_nonneg (Optimization.gradStepContraction_nonneg _ _ _) _)),
    ?_, ?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) hres₁ 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hR₁ (sq_nonneg _)))
  · exact (pow_le_pow_left₀ (norm_nonneg _) hres₂ 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hR₂ (sq_nonneg _)))

end InnerProduct

section OrthogonalMatrix

private lemma euclidean_inner_eq_dot {d : Type*} [Fintype d] (u v : EuclideanSpace ℝ d) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_conj_transpose {d : Type*} [Fintype d] (P Q : Matrix d d ℝ) (x : d → ℝ) :
    x ⬝ᵥ ((Q * P * Qᵀ) *ᵥ x) = (Qᵀ *ᵥ x) ⬝ᵥ (P *ᵥ (Qᵀ *ᵥ x)) := by
  calc x ⬝ᵥ ((Q * P * Qᵀ) *ᵥ x) = x ⬝ᵥ (Q *ᵥ ((P * Qᵀ) *ᵥ x)) := by
          rw [Matrix.mul_assoc, mulVec_mulVec]
    _ = (Qᵀ *ᵥ x) ⬝ᵥ (P *ᵥ (Qᵀ *ᵥ x)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Linear isometric equivalence on `EuclideanSpace ℝ d` induced by an orthogonal matrix
`Q : Matrix d d ℝ` satisfying `Qᵀ * Q = 1`. -/
noncomputable def orthogonalMatrixEquiv {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1) :
    EuclideanSpace ℝ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ d where
  toFun := Q.toEuclideanLin
  map_add' := map_add Q.toEuclideanLin
  map_smul' := map_smul Q.toEuclideanLin
  invFun := Qᵀ.toEuclideanLin
  left_inv x := by
    ext i; change (Qᵀ *ᵥ (Q *ᵥ x.ofLp)) i = x.ofLp i; rw [mulVec_mulVec, hQ, one_mulVec]
  right_inv x := by
    ext i; change (Q *ᵥ (Qᵀ *ᵥ x.ofLp)) i = x.ofLp i
    rw [mulVec_mulVec, mul_eq_one_comm.mp hQ, one_mulVec]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪Q.toEuclideanLin x, Q.toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [euclidean_inner_eq_dot, euclidean_inner_eq_dot]
    change (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

lemma orthogonalMatrixEquiv_def {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ d) :
    orthogonalMatrixEquiv hQ x = Q.toEuclideanLin x := rfl
@[simp, grind =] lemma orthogonalMatrixEquiv_apply_ofLp {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1)
    (x : EuclideanSpace ℝ d) : (orthogonalMatrixEquiv hQ x).ofLp = Q *ᵥ x.ofLp := rfl
@[simp, grind =] lemma orthogonalMatrixEquiv_symm_apply_ofLp {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1)
    (x : EuclideanSpace ℝ d) : ((orthogonalMatrixEquiv hQ).symm x).ofLp = Qᵀ *ᵥ x.ofLp := rfl

/-- Conjugating `P.PosDef` by an orthogonal matrix `Q` (`Qᵀ * Q = 1`) preserves symmetry, positive
definiteness, Rayleigh curvature bounds `[μ, L]`, `StrongConvexOn univ μ`, and
`TauCeti.HasLipschitzGrad L`. -/
theorem rayleigh_bounds_conj_of_orthogonal {P Q : Matrix d d ℝ} (hP : P.PosDef) (hQ : Qᵀ * Q = 1)
    {μ L : ℝ} (hL0 : 0 ≤ L)
    (hμ : ∀ v : EuclideanSpace ℝ d, μ * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hL : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    (Q * P * Qᵀ).IsSymm ∧ (Q * P * Qᵀ).PosDef ∧
      (∀ v : EuclideanSpace ℝ d, μ * ‖v‖ ^ 2 ≤ ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ) ∧
      (∀ v : EuclideanSpace ℝ d, ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2) ∧
      (∀ q : EuclideanSpace ℝ d,
        StrongConvexOn univ μ (fun z : EuclideanSpace ℝ d ↦
          (1 / 2 : ℝ) * ⟪z, (Q * P * Qᵀ).toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ) ∧
        TauCeti.HasLipschitzGrad L
          (fun z : EuclideanSpace ℝ d ↦
            (1 / 2 : ℝ) * ⟪z, (Q * P * Qᵀ).toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ)
          (fun z : EuclideanSpace ℝ d ↦ (Q * P * Qᵀ).toEuclideanLin z + q)) := by
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hQPsym : (Q * P * Qᵀ).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_transpose, transpose_mul, hPsym.eq,
      Matrix.mul_assoc]
  have hquad : ∀ v : EuclideanSpace ℝ d, ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ =
      ⟪(orthogonalMatrixEquiv hQ).symm v, P.toEuclideanLin ((orthogonalMatrixEquiv hQ).symm v)⟫_ℝ :=
    fun v ↦ by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct,
        orthogonalMatrixEquiv_symm_apply_ofLp]
      exact dotProduct_conj_transpose P Q v.ofLp
  have hμ' : ∀ v : EuclideanSpace ℝ d, μ * ‖v‖ ^ 2 ≤ ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ :=
    fun v ↦ by rw [hquad v, ← (orthogonalMatrixEquiv hQ).symm.norm_map v]; exact hμ _
  have hL' : ∀ v : EuclideanSpace ℝ d, ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2 :=
    fun v ↦ by rw [hquad v, ← (orthogonalMatrixEquiv hQ).symm.norm_map v]; exact hL _
  have hQPpos : (Q * P * Qᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hQPsym)
      fun x hx ↦ ?_
    rw [star_trivial, dotProduct_conj_transpose]
    have hQT : Qᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (Q * Qᵀ) *ᵥ x := by rw [mul_eq_one_comm.mp hQ, one_mulVec]
        _ = Q *ᵥ (Qᵀ *ᵥ x) := (mulVec_mulVec x Q Qᵀ).symm
        _ = 0 := by rw [h0, mulVec_zero]
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hQT
  refine ⟨hQPsym, hQPpos, hμ', hL', fun q ↦ ⟨Optimization.strongConvexOn_quadratic_toEuclideanLin
    hQPsym hμ' q, Optimization.hasLipschitzGrad_quadratic_toEuclideanLin hQPsym hL0 (fun v ↦ ?_) q⟩⟩
  have hnn : 0 ≤ ⟪v, (Q * P * Qᵀ).toEuclideanLin v⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQPpos.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  rw [abs_of_nonneg hnn]; exact hL' v

end OrthogonalMatrix

end InvarianceAndPEP

/-! ### 2. Unconstrained PQP, Closed-Form Gradient Iterates, and Optimal Step Size -/

section UnconstrainedPQPAndOptimalStep

private lemma mulVec_finset_sum {d ι : Type*} [Fintype d] (A : Matrix d d ℝ) (s : Finset ι)
    (f : ι → d → ℝ) : A *ᵥ (∑ x ∈ s, f x) = ∑ x ∈ s, A *ᵥ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

section ClosedFormAndMinimizer

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The unconstrained parametric QP objective `(1 / 2) * (x ⬝ᵥ (P *ᵥ x)) + θ ⬝ᵥ x` coincides with
`Optimization.qpObj P θ x`, and for `P.PosDef` admits `Optimization.qpUnconstrainedMin P θ`
(`= -(P⁻¹ *ᵥ θ)`) as its unique global minimizer on `Set.univ`. -/
theorem uqp_obj_eq_and_unique_minimizer {P : Matrix d d ℝ} (hP : P.PosDef) (θ : d → ℝ) :
    (∀ x : d → ℝ, (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) + θ ⬝ᵥ x = Optimization.qpObj P θ x) ∧
      P *ᵥ Optimization.qpUnconstrainedMin P θ + θ = 0 ∧
      IsMinOn (Optimization.qpObj P θ) univ (Optimization.qpUnconstrainedMin P θ) ∧
      ∀ y : d → ℝ, IsMinOn (Optimization.qpObj P θ) univ y →
        y = Optimization.qpUnconstrainedMin P θ :=
  ⟨fun _ ↦ by rw [Optimization.qpObj_def, add_comm],
    by rw [add_comm]; exact Optimization.add_mulVec_qpUnconstrainedMin hP θ,
    Optimization.isMin_qpUnconstrainedMin hP θ,
    fun _ hy ↦ Optimization.eq_qpUnconstrainedMin_of_isMin hP hy⟩

/-- **Closed-form gradient-descent iterate formula** for the unconstrained PQP: for all `k : ℕ`,
`z^k = (1 - t • P) ^ k *ᵥ z₀ - ∑ i ∈ Finset.range k, (1 - t • P) ^ i *ᵥ (t • θ)`. -/
theorem uqpGradIter_eq_closedForm (P : Matrix d d ℝ) (θ : d → ℝ) (t : ℝ) (z₀ : d → ℝ) (k : ℕ) :
    Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ k =
      (1 - t • P) ^ k *ᵥ z₀ - ∑ i ∈ Finset.range k, (1 - t • P) ^ i *ᵥ (t • θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A : Matrix d d ℝ := 1 - t • P
    have hstep : ∀ v : d → ℝ, v - t • (P *ᵥ v + θ) = A *ᵥ v - t • θ := fun v ↦ by
      dsimp only [A]; rw [smul_add, sub_mulVec, one_mulVec, smul_mulVec, sub_add_eq_sub_sub]
    rw [Optimization.gradStepIter_succ, hstep, ih]
    change A *ᵥ (A ^ k *ᵥ z₀ - ∑ i ∈ Finset.range k, A ^ i *ᵥ (t • θ)) - t • θ =
      A ^ (k + 1) *ᵥ z₀ - ∑ i ∈ Finset.range (k + 1), A ^ i *ᵥ (t • θ)
    rw [mulVec_sub, mulVec_mulVec, ← pow_succ', mulVec_finset_sum]
    have hsum : ∑ x ∈ Finset.range k, A *ᵥ (A ^ x *ᵥ (t • θ)) =
        ∑ x ∈ Finset.range k, A ^ (x + 1) *ᵥ (t • θ) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [mulVec_mulVec, ← pow_succ']
    rw [hsum, Finset.sum_range_succ' (fun i ↦ A ^ i *ᵥ (t • θ)) k, pow_zero, one_mulVec]
    abel

/-- Successor specialization of `uqpGradIter_eq_closedForm` at iterate `k + 1`. -/
theorem uqpGradIter_succ_eq_closedForm (P : Matrix d d ℝ) (θ : d → ℝ) (t : ℝ) (z₀ : d → ℝ)
    (k : ℕ) :
    Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ (k + 1) =
      (1 - t • P) ^ (k + 1) *ᵥ z₀ - ∑ i ∈ Finset.range (k + 1), (1 - t • P) ^ i *ᵥ (t • θ) :=
  uqpGradIter_eq_closedForm P θ t z₀ (k + 1)

end ClosedFormAndMinimizer

section OptimalStepUniqueness

/-- **Strict uniqueness of the optimal contraction step size `t⋆ = 2 / (μ + L)`:** when
`0 < μ ≤ L` and `t ≠ 2 / (μ + L)`, `gradStepContraction μ L (2 / (μ + L)) <
gradStepContraction μ L t`. -/
theorem gradStepContraction_two_div_add_lt {μ L t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (ht : t ≠ 2 / (μ + L)) :
    Optimization.gradStepContraction μ L (2 / (μ + L)) <
      Optimization.gradStepContraction μ L t := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hsum_pos' : 0 < L + μ := add_pos hL hμ
  rw [Optimization.gradStepContraction_two_div_add hμ.le hL hμL]
  rcases lt_or_gt_of_ne ht with ht_lt | ht_gt
  · have hprod_lt : t * (μ + L) < 2 := (lt_div_iff₀ hsum_pos).mp ht_lt
    have hdiff : (L - μ) / (L + μ) < 1 - t * μ := (div_lt_iff₀ hsum_pos').mpr (by nlinarith)
    have hle : 1 - t * μ ≤ Optimization.gradStepContraction μ L t := by
      rw [Optimization.gradStepContraction_def]; exact (le_abs_self _).trans (le_max_left _ _)
    exact hdiff.trans_le hle
  · have hprod_gt : 2 < t * (μ + L) := (div_lt_iff₀ hsum_pos).mp ht_gt
    have hdiff : (L - μ) / (L + μ) < t * L - 1 := (div_lt_iff₀ hsum_pos').mpr (by nlinarith)
    have hle : t * L - 1 ≤ Optimization.gradStepContraction μ L t := by
      rw [Optimization.gradStepContraction_def]
      exact (show t * L - 1 = -(1 - t * L) by ring) ▸ (neg_le_abs _).trans (le_max_right _ _)
    exact hdiff.trans_le hle

/-- **Strict uniqueness of `t⋆ = 2 / (μ + L)` for `Optimization.gradStepResidualFactor`:** when
`0 < μ ≤ L` and `t ≠ 2 / (μ + L)`, `gradStepResidualFactor μ L (2 / (μ + L)) k <
gradStepResidualFactor μ L t k` for every `k : ℕ`. -/
theorem gradStepResidualFactor_two_div_add_lt {μ L t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (ht : t ≠ 2 / (μ + L)) (k : ℕ) :
    Optimization.gradStepResidualFactor μ L (2 / (μ + L)) k <
      Optimization.gradStepResidualFactor μ L t k := by
  let τ₀ := Optimization.gradStepContraction μ L (2 / (μ + L))
  let τ := Optimization.gradStepContraction μ L t
  have hτ₀_nn : 0 ≤ τ₀ := Optimization.gradStepContraction_nonneg _ _ _
  have hlt : τ₀ < τ := gradStepContraction_two_div_add_lt hμ hμL ht
  have hτ_pos : 0 < τ := hτ₀_nn.trans_lt hlt
  rw [Optimization.gradStepResidualFactor_def, Optimization.gradStepResidualFactor_def]
  change τ₀ ^ (k - 1) * (1 + τ₀) < τ ^ (k - 1) * (1 + τ)
  by_cases hk : k - 1 = 0
  · rw [hk, pow_zero, pow_zero, one_mul, one_mul]; linarith
  · rcases hτ₀_nn.eq_or_lt with hτ₀_zero | hτ₀_pos
    · rw [← hτ₀_zero, zero_pow hk, zero_mul]; positivity
    · exact mul_lt_mul'' (pow_lt_pow_left₀ hlt hτ₀_nn hk) (by linarith)
        (pow_nonneg hτ₀_nn _) (by linarith)

/-- Exact equality characterization of the optimal step size for `gradStepResidualFactor` when
`0 < μ ≤ L`: the minimum value is achieved at `t` if and only if `t = 2 / (μ + L)`. -/
theorem gradStepResidualFactor_eq_two_div_add_iff {μ L t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (k : ℕ) :
    Optimization.gradStepResidualFactor μ L t k =
      Optimization.gradStepResidualFactor μ L (2 / (μ + L)) k ↔ t = 2 / (μ + L) :=
  ⟨fun heq ↦ by by_contra hne; exact (gradStepResidualFactor_two_div_add_lt hμ hμL hne k).ne' heq,
    fun ht ↦ by rw [ht]⟩

/-- **Fixed-point residual bound and unique optimal step size:** for `0 < μ ≤ L`, `0 < t`, an
`L`-smooth and `μ`-strongly convex function `f` with gradient `g` vanishing at `zStar`, and
`1 ≤ k`, the `k`-th consecutive gradient-descent residual is bounded by
`τ ^ (k - 1) * (1 + τ) * ‖z₀ - zStar‖` with `τ = gradStepContraction μ L t`, and the upper-bound
factor is globally and uniquely minimized at `t = 2 / (μ + L)`. -/
theorem norm_gradStepIter_sub_pred_le_and_optimal_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L t : ℝ} {f : E → ℝ} {g : E → E} {zStar : E} {k : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (ht : 0 < t)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hz : g zStar = 0) (hk : 1 ≤ k) (z₀ : E) :
    ‖Optimization.gradStepIter g t z₀ k - Optimization.gradStepIter g t z₀ (k - 1)‖ ≤
        Optimization.gradStepContraction μ L t ^ (k - 1) *
          (1 + Optimization.gradStepContraction μ L t) * ‖z₀ - zStar‖ ∧
      Optimization.gradStepResidualFactor μ L (2 / (μ + L)) k ≤
        Optimization.gradStepResidualFactor μ L t k ∧
      (t ≠ 2 / (μ + L) →
        Optimization.gradStepResidualFactor μ L (2 / (μ + L)) k <
          Optimization.gradStepResidualFactor μ L t k) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsucc := Optimization.norm_gradStepIter_succ_sub_le hμ hL hf hsmooth hz ht.le z₀ (k - 1)
  rw [Optimization.gradStepResidualFactor_succ, Nat.sub_add_cancel hk] at hsucc
  exact ⟨hsucc, Optimization.gradStepResidualFactor_two_div_add_le hμ.le hL hμL t k,
    fun hne ↦ gradStepResidualFactor_two_div_add_lt hμ hμL hne k⟩

end OptimalStepUniqueness

section EuclideanMatrixSpecialization

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma toLp_uqpGradIter (P : Matrix d d ℝ) (θ : d → ℝ) (t : ℝ) (z₀ : d → ℝ) (k : ℕ) :
    WithLp.toLp 2 (Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ k) =
      Optimization.gradStepIter
        (fun z : EuclideanSpace ℝ d ↦ P.toEuclideanLin z + WithLp.toLp 2 θ)
        t (WithLp.toLp 2 z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Optimization.gradStepIter_succ, Optimization.gradStepIter_succ, ← ih]; ext i; rfl

/-- Euclidean matrix specialization of the consecutive residual bound for unconstrained PQPs with
`P.PosDef` and Rayleigh bounds `[μ, L]`, centered at `Optimization.qpUnconstrainedMin P θ`. -/
theorem norm_uqpGradIter_sub_pred_le_of_posDef {P : Matrix d d ℝ} (hP : P.PosDef)
    {μ L t : ℝ} (hμ0 : 0 < μ) (hμL : μ ≤ L) (ht : 0 ≤ t)
    (hμ : ∀ v : EuclideanSpace ℝ d, μ * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hL : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (θ z₀ : d → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2
        (Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ k -
          Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ (k - 1))‖ ≤
      Optimization.gradStepResidualFactor μ L t k *
        ‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θ)‖ := by
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hz : P.toEuclideanLin (WithLp.toLp 2 (Optimization.qpUnconstrainedMin P θ)) +
      WithLp.toLp 2 θ = 0 := by
    ext i; change (P *ᵥ Optimization.qpUnconstrainedMin P θ + θ) i = 0
    rw [add_comm, Optimization.add_mulVec_qpUnconstrainedMin hP θ]; rfl
  simpa only [← toLp_uqpGradIter, WithLp.toLp_sub] using
    Optimization.norm_gradStepIter_sub_pred_le_of_quadratic_toEuclideanLin hPsym hμ0
      (hμ0.trans_le hμL)
      hμ hL hz ht (WithLp.toLp 2 z₀) k

end EuclideanMatrixSpecialization

end UnconstrainedPQPAndOptimalStep

/-! ### 3. Residual Matrices `H, E`, Quadratic Expansions, and S-Lemma Exactness -/

section ResidualMatrices

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Initial-iterate verification matrix `H = (1 - t • P) ^ K - (1 - t • P) ^ (K - 1)` for `K`-step
gradient descent on an unconstrained PQP. -/
def uqpMatH (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) : Matrix d d ℝ :=
  (1 - t • P) ^ K - (1 - t • P) ^ (K - 1)

lemma uqpMatH_def (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) :
    uqpMatH P t K = (1 - t • P) ^ K - (1 - t • P) ^ (K - 1) := rfl
@[simp, grind =] lemma uqpMatH_apply (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) (i j : d) :
    uqpMatH P t K i j = ((1 - t • P) ^ K - (1 - t • P) ^ (K - 1)) i j := rfl
/-- Successor formula `uqpMatH P t (k + 1) = (1 - t • P) ^ (k + 1) - (1 - t • P) ^ k`. -/
theorem uqpMatH_succ (P : Matrix d d ℝ) (t : ℝ) (k : ℕ) :
    uqpMatH P t (k + 1) = (1 - t • P) ^ (k + 1) - (1 - t • P) ^ k := rfl

/-- Parameter verification matrix `E = -t • (1 - t • P) ^ (K - 1)` for `K`-step gradient descent on
an unconstrained PQP. -/
def uqpMatE (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) : Matrix d d ℝ := -t • (1 - t • P) ^ (K - 1)

lemma uqpMatE_def (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) :
    uqpMatE P t K = -t • (1 - t • P) ^ (K - 1) := rfl
@[simp, grind =] lemma uqpMatE_apply (P : Matrix d d ℝ) (t : ℝ) (K : ℕ) (i j : d) :
    uqpMatE P t K i j = (-t • (1 - t • P) ^ (K - 1)) i j := rfl
/-- Successor formula `uqpMatE P t (k + 1) = -t • (1 - t • P) ^ k`. -/
theorem uqpMatE_succ (P : Matrix d d ℝ) (t : ℝ) (k : ℕ) :
    uqpMatE P t (k + 1) = -t • (1 - t • P) ^ k := rfl

/-- **Fundamental telescoping identity:** for `1 ≤ K`, the `K`-step gradient-descent iterate
difference `z^K - z^{K - 1}` equals `uqpMatH P t K *ᵥ z₀ + uqpMatE P t K *ᵥ θ`. -/
theorem uqpGradIter_sub_pred_eq_uqpMat (P : Matrix d d ℝ) (θ : d → ℝ) (t : ℝ) (z₀ : d → ℝ)
    {K : ℕ} (hK : 1 ≤ K) :
    Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ K -
        Optimization.gradStepIter (fun z : d → ℝ ↦ P *ᵥ z + θ) t z₀ (K - 1) =
      uqpMatH P t K *ᵥ z₀ + uqpMatE P t K *ᵥ θ := by
  have hkK : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  rw [← hkK, Nat.add_sub_cancel, uqpGradIter_eq_closedForm, uqpGradIter_eq_closedForm,
    Finset.sum_range_succ, uqpMatH_succ, uqpMatE_succ, sub_mulVec, neg_smul, neg_mulVec,
    smul_mulVec, mulVec_smul]
  abel

end ResidualMatrices

section SdpReformulationAndSLemma

private lemma norm_toLp_sq_eq_dot {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, ← sq]
  exact Finset.sum_congr rfl fun i _ ↦ sq_abs _

private lemma transpose_mulVec_dot {m d : Type*} [Fintype m] [Fintype d]
    (H : Matrix m d ℝ) (u : m → ℝ) (v : d → ℝ) : (Hᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (H *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma mulVec_dot_self_eq_quad {m d : Type*} [Fintype m] [Fintype d]
    (H : Matrix m d ℝ) (v : d → ℝ) : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ ((Hᵀ * H) *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec]

private lemma isCompact_l2Ball {d : Type*} [Fintype d] (c : d → ℝ) (r : ℝ) :
    IsCompact {z : d → ℝ | ‖WithLp.toLp 2 (z - c)‖ ≤ r} := by
  have himg : {z : d → ℝ | ‖WithLp.toLp 2 (z - c)‖ ≤ r} =
      (EuclideanSpace.equiv d ℝ) '' Metric.closedBall (WithLp.toLp 2 c) r := by
    ext z; simp only [Set.mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨fun hz ↦ ⟨WithLp.toLp 2 z, by simpa only [WithLp.toLp_sub] using hz, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [himg]
  exact (isCompact_closedBall (WithLp.toLp 2 c) r).image (EuclideanSpace.equiv d ℝ).continuous

private lemma trace_homogQuadMatrix_mul_rankOneLift {d : Type*} [Fintype d]
    (Q : Matrix d d ℝ) (q : d → ℝ) (κ : ℝ) (M : Matrix d d ℝ) (z : d → ℝ) :
    (Matrix.homogQuadMatrix Q q κ * Matrix.rankOneLift M z).trace =
      (Q * M).trace + 2 * (q ⬝ᵥ z) + κ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
    Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr,
    Matrix.rankOneLift_apply_inl_inl, Matrix.rankOneLift_apply_inl_inr,
    Matrix.rankOneLift_apply_inr_inl, Matrix.rankOneLift_apply_inr_inr, mul_one,
    Finset.sum_add_distrib, dotProduct]
  ring

section ZOnlyAndThetaOnlyDefs

variable {m d p : Type*} [Fintype m] [Fintype d] [Fintype p]

/-- Squared Euclidean residual objective `‖WithLp.toLp 2 (H *ᵥ z₀ + E *ᵥ c_θ)‖ ^ 2` for the
initial-iterate (`Z`-only) verification problem. -/
noncomputable def uqpZOnlyObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (z₀ : d → ℝ) : ℝ := ‖WithLp.toLp 2 (H *ᵥ z₀ + E *ᵥ c_θ)‖ ^ 2

lemma uqpZOnlyObj_def (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ) (z₀ : d → ℝ) :
    uqpZOnlyObj H E c_θ z₀ = ‖WithLp.toLp 2 (H *ᵥ z₀ + E *ᵥ c_θ)‖ ^ 2 := rfl
@[simp, grind =] lemma uqpZOnlyObj_zero (H : Matrix m d ℝ) (E : Matrix m p ℝ) :
    uqpZOnlyObj H E 0 0 = 0 := by simp [uqpZOnlyObj_def]

/-- Exact quadratic expansion of `uqpZOnlyObj H E c_θ z₀`. -/
theorem uqpZOnlyObj_eq_expanded (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (z₀ : d → ℝ) :
    uqpZOnlyObj H E c_θ z₀ =
      z₀ ⬝ᵥ ((Hᵀ * H) *ᵥ z₀) + 2 * ((E *ᵥ c_θ) ⬝ᵥ (H *ᵥ z₀)) + (E *ᵥ c_θ) ⬝ᵥ (E *ᵥ c_θ) := by
  rw [uqpZOnlyObj_def, norm_toLp_sq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (H *ᵥ z₀) (E *ᵥ c_θ), mulVec_dot_self_eq_quad]; ring

/-- Representation of `uqpZOnlyObj` via `Matrix.inhomogQuad`. -/
theorem uqpZOnlyObj_eq_inhomogQuad (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (z₀ : d → ℝ) :
    uqpZOnlyObj H E c_θ z₀ =
      Matrix.inhomogQuad (Hᵀ * H) (Hᵀ *ᵥ (E *ᵥ c_θ)) ((E *ᵥ c_θ) ⬝ᵥ (E *ᵥ c_θ)) z₀ := by
  rw [uqpZOnlyObj_eq_expanded, Matrix.inhomogQuad_apply, transpose_mulVec_dot]

/-- Exact quadratic expansion of the Euclidean $\ell_2$-ball constraint for `0 ≤ r_z`:
`‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z ↔ z₀ ⬝ᵥ z₀ - 2 * (c_z ⬝ᵥ z₀) ≤ r_z ^ 2 - c_z ⬝ᵥ c_z`. -/
theorem l2Ball_norm_le_iff_expanded (c_z : d → ℝ) {r_z : ℝ} (hr : 0 ≤ r_z) (z₀ : d → ℝ) :
    ‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z ↔
      z₀ ⬝ᵥ z₀ - 2 * (c_z ⬝ᵥ z₀) ≤ r_z ^ 2 - c_z ⬝ᵥ c_z := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_toLp_sq_eq_dot, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm z₀ c_z]
  constructor <;> intro h <;> linarith

/-- Lifted SDP objective `(Hᵀ * H * M).trace + 2 * ((E *ᵥ c_θ) ⬝ᵥ (H *ᵥ z₀)) + ...` for the
initial-iterate (`Z`-only) verification problem. -/
def uqpZOnlySdpObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ) (M : Matrix d d ℝ)
    (z₀ : d → ℝ) : ℝ :=
  (Hᵀ * H * M).trace + 2 * ((E *ᵥ c_θ) ⬝ᵥ (H *ᵥ z₀)) + (E *ᵥ c_θ) ⬝ᵥ (E *ᵥ c_θ)

lemma uqpZOnlySdpObj_def (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ) (M : Matrix d d ℝ)
    (z₀ : d → ℝ) : uqpZOnlySdpObj H E c_θ M z₀ =
      (Hᵀ * H * M).trace + 2 * ((E *ᵥ c_θ) ⬝ᵥ (H *ᵥ z₀)) + (E *ᵥ c_θ) ⬝ᵥ (E *ᵥ c_θ) := rfl
@[simp, grind =] lemma uqpZOnlySdpObj_zero (H : Matrix m d ℝ) (E : Matrix m p ℝ) :
    uqpZOnlySdpObj H E 0 0 0 = 0 := by simp [uqpZOnlySdpObj_def]

/-- Evaluating `uqpZOnlySdpObj` on `vecMulVec z₀ z₀` recovers `uqpZOnlyObj`. -/
@[simp, grind =]
theorem uqpZOnlySdpObj_vecMulVec (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (z₀ : d → ℝ) :
    uqpZOnlySdpObj H E c_θ (Matrix.vecMulVec z₀ z₀) z₀ = uqpZOnlyObj H E c_θ z₀ := by
  rw [uqpZOnlySdpObj_def, Matrix.trace_mul_vecMulVec, uqpZOnlyObj_eq_expanded]

/-- Feasibility predicate for the Schur-complement SDP relaxation of the `Z`-only verification
problem over an $\ell_2$-ball. -/
def IsUqpZOnlySdpFeasible (c_z : d → ℝ) (r_z : ℝ) (M : Matrix d d ℝ) (z₀ : d → ℝ) : Prop :=
  M.trace - 2 * (c_z ⬝ᵥ z₀) ≤ r_z ^ 2 - c_z ⬝ᵥ c_z ∧ (Matrix.rankOneLift M z₀).PosSemidef

lemma isUqpZOnlySdpFeasible_def (c_z : d → ℝ) (r_z : ℝ) (M : Matrix d d ℝ) (z₀ : d → ℝ) :
    IsUqpZOnlySdpFeasible c_z r_z M z₀ = (M.trace - 2 * (c_z ⬝ᵥ z₀) ≤ r_z ^ 2 - c_z ⬝ᵥ c_z ∧
      (Matrix.rankOneLift M z₀).PosSemidef) := rfl
@[simp, grind =]
lemma isUqpZOnlySdpFeasible_iff {c_z : d → ℝ} {r_z : ℝ} {M : Matrix d d ℝ} {z₀ : d → ℝ} :
    IsUqpZOnlySdpFeasible c_z r_z M z₀ ↔
      M.trace - 2 * (c_z ⬝ᵥ z₀) ≤ r_z ^ 2 - c_z ⬝ᵥ c_z ∧
        (Matrix.rankOneLift M z₀).PosSemidef := Iff.rfl

/-- Every point in the $\ell_2$-ball `‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z` (`0 ≤ r_z`) lifts to an
SDP-feasible rank-one pair `(vecMulVec z₀ z₀, z₀)`. -/
theorem isUqpZOnlySdpFeasible_vecMulVec_of_norm_le {c_z z₀ : d → ℝ} {r_z : ℝ} (hr : 0 ≤ r_z)
    (hz : ‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z) :
    IsUqpZOnlySdpFeasible c_z r_z (Matrix.vecMulVec z₀ z₀) z₀ := by
  have hdot : (z₀ - c_z) ⬝ᵥ (z₀ - c_z) ≤ r_z ^ 2 := by
    rw [← norm_toLp_sq_eq_dot]; exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hz
  obtain ⟨htr, hpsd⟩ := Matrix.l2BallLift_of_dotProduct_le hdot
  exact ⟨by linarith, hpsd⟩

/-- Squared Euclidean residual objective `‖WithLp.toLp 2 (H *ᵥ c_z + E *ᵥ θ)‖ ^ 2` for the
parameter-only (`Θ`-only) verification problem. -/
noncomputable def uqpThetaOnlyObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (θ : p → ℝ) : ℝ := ‖WithLp.toLp 2 (H *ᵥ c_z + E *ᵥ θ)‖ ^ 2

lemma uqpThetaOnlyObj_def (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ) (θ : p → ℝ) :
    uqpThetaOnlyObj H E c_z θ = ‖WithLp.toLp 2 (H *ᵥ c_z + E *ᵥ θ)‖ ^ 2 := rfl
@[simp, grind =] lemma uqpThetaOnlyObj_zero (H : Matrix m d ℝ) (E : Matrix m p ℝ) :
    uqpThetaOnlyObj H E 0 0 = 0 := by simp [uqpThetaOnlyObj_def]

/-- Symmetry identity identifying `uqpThetaOnlyObj H E c_z θ` with `uqpZOnlyObj E H c_z θ`. -/
theorem uqpThetaOnlyObj_eq_uqpZOnlyObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (θ : p → ℝ) : uqpThetaOnlyObj H E c_z θ = uqpZOnlyObj E H c_z θ := by
  rw [uqpThetaOnlyObj_def, uqpZOnlyObj_def, add_comm]

/-- Lifted SDP objective `(Eᵀ * E * M).trace + 2 * ((H *ᵥ c_z) ⬝ᵥ (E *ᵥ θ)) + ...` for the
parameter-only (`Θ`-only) verification problem. -/
def uqpThetaOnlySdpObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ) (M : Matrix p p ℝ)
    (θ : p → ℝ) : ℝ :=
  (Eᵀ * E * M).trace + 2 * ((H *ᵥ c_z) ⬝ᵥ (E *ᵥ θ)) + (H *ᵥ c_z) ⬝ᵥ (H *ᵥ c_z)

lemma uqpThetaOnlySdpObj_def (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (M : Matrix p p ℝ) (θ : p → ℝ) : uqpThetaOnlySdpObj H E c_z M θ =
      (Eᵀ * E * M).trace + 2 * ((H *ᵥ c_z) ⬝ᵥ (E *ᵥ θ)) + (H *ᵥ c_z) ⬝ᵥ (H *ᵥ c_z) := rfl
@[simp, grind =] lemma uqpThetaOnlySdpObj_zero (H : Matrix m d ℝ) (E : Matrix m p ℝ) :
    uqpThetaOnlySdpObj H E 0 0 0 = 0 := by simp [uqpThetaOnlySdpObj_def]

/-- Symmetry identity identifying `uqpThetaOnlySdpObj H E c_z M θ` with
`uqpZOnlySdpObj E H c_z M θ`. -/
theorem uqpThetaOnlySdpObj_eq_uqpZOnlySdpObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (M : Matrix p p ℝ) (θ : p → ℝ) :
    uqpThetaOnlySdpObj H E c_z M θ = uqpZOnlySdpObj E H c_z M θ := rfl

/-- Evaluating `uqpThetaOnlySdpObj` on `vecMulVec θ θ` recovers `uqpThetaOnlyObj`. -/
@[simp, grind =]
theorem uqpThetaOnlySdpObj_vecMulVec (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (θ : p → ℝ) :
    uqpThetaOnlySdpObj H E c_z (Matrix.vecMulVec θ θ) θ = uqpThetaOnlyObj H E c_z θ := by
  rw [uqpThetaOnlySdpObj_eq_uqpZOnlySdpObj, uqpZOnlySdpObj_vecMulVec,
    uqpThetaOnlyObj_eq_uqpZOnlyObj]

/-- Feasibility predicate for the Schur-complement SDP relaxation of the `Θ`-only verification
problem over an $\ell_2$-ball. -/
def IsUqpThetaOnlySdpFeasible (c_θ : p → ℝ) (r_θ : ℝ) (M : Matrix p p ℝ) (θ : p → ℝ) : Prop :=
  M.trace - 2 * (c_θ ⬝ᵥ θ) ≤ r_θ ^ 2 - c_θ ⬝ᵥ c_θ ∧ (Matrix.rankOneLift M θ).PosSemidef

lemma isUqpThetaOnlySdpFeasible_def (c_θ : p → ℝ) (r_θ : ℝ) (M : Matrix p p ℝ) (θ : p → ℝ) :
    IsUqpThetaOnlySdpFeasible c_θ r_θ M θ = (M.trace - 2 * (c_θ ⬝ᵥ θ) ≤ r_θ ^ 2 - c_θ ⬝ᵥ c_θ ∧
      (Matrix.rankOneLift M θ).PosSemidef) := rfl
@[simp, grind =]
lemma isUqpThetaOnlySdpFeasible_iff {c_θ : p → ℝ} {r_θ : ℝ} {M : Matrix p p ℝ} {θ : p → ℝ} :
    IsUqpThetaOnlySdpFeasible c_θ r_θ M θ ↔
      M.trace - 2 * (c_θ ⬝ᵥ θ) ≤ r_θ ^ 2 - c_θ ⬝ᵥ c_θ ∧
        (Matrix.rankOneLift M θ).PosSemidef := Iff.rfl

/-! #### Exact Zero Relaxation Gap via Yakubovich's Inhomogeneous $\mathcal{S}$-Lemma -/

/-- **Exact zero-relaxation-gap threshold equivalence (`Z`-only SDP):** for `0 ≤ r_z` and every
threshold `γ : ℝ`, `uqpZOnlyObj H E c_θ` is bounded by `γ` on `‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z`
if and only if `uqpZOnlySdpObj H E c_θ` is bounded by `γ` across all SDP-feasible `(M, z₀)`. -/
theorem uqpZOnly_le_iff_sdp_le (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (c_z : d → ℝ) {r_z : ℝ} (hr : 0 ≤ r_z) (γ : ℝ) :
    (∀ z₀ : d → ℝ, ‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z → uqpZOnlyObj H E c_θ z₀ ≤ γ) ↔
      (∀ (M : Matrix d d ℝ) (z₀ : d → ℝ),
        IsUqpZOnlySdpFeasible c_z r_z M z₀ → uqpZOnlySdpObj H E c_θ M z₀ ≤ γ) := by
  refine ⟨fun hball M z₀ hfeas ↦ ?_, fun hsdp z₀ hz ↦ ?_⟩
  · obtain ⟨htr, hpsd⟩ := isUqpZOnlySdpFeasible_iff.mp hfeas
    rcases hr.eq_or_lt with rfl | hr_pos
    · classical
      have hsq_le : ‖WithLp.toLp 2 (z₀ - c_z)‖ ^ 2 ≤ 0 ^ 2 := by
        rw [norm_toLp_sq_eq_dot]
        exact Matrix.dotProduct_sub_le_sq_of_l2BallLift hpsd (by linarith)
      have hnorm0 : ‖WithLp.toLp 2 (z₀ - c_z)‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hz₀ : z₀ = c_z := sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))
      subst hz₀
      let D : Matrix d d ℝ := M - Matrix.vecMulVec z₀ z₀
      have hD : D.PosSemidef := (Matrix.rankOneLift_posSemidef_iff M z₀).mp hpsd
      have hD_tr_le : D.trace ≤ 0 := by
        dsimp only [D]; rw [Matrix.trace_sub, Matrix.trace_vecMulVec]; linarith
      have hD_tr_nn : 0 ≤ ((1 : Matrix d d ℝ) * D).trace :=
        Matrix.PosDef.one.posSemidef.trace_mul_nonneg hD
      rw [Matrix.one_mul] at hD_tr_nn
      have h1D_tr : ((1 : Matrix d d ℝ) * D).trace = 0 := by rw [Matrix.one_mul]; linarith
      have h1D_zero : (1 : Matrix d d ℝ) * D = 0 :=
        (Matrix.PosDef.one.posSemidef.trace_mul_eq_zero_iff hD).mp h1D_tr
      rw [Matrix.one_mul] at h1D_zero
      rw [sub_eq_zero.mp h1D_zero, uqpZOnlySdpObj_vecMulVec]
      exact hball z₀ (by simp)
    · classical
      let A : Matrix d d ℝ := Hᵀ * H
      let a : d → ℝ := Hᵀ *ᵥ (E *ᵥ c_θ)
      let α : ℝ := (E *ᵥ c_θ) ⬝ᵥ (E *ᵥ c_θ) - γ
      let B : Matrix d d ℝ := 1
      let b : d → ℝ := -c_z
      let β : ℝ := c_z ⬝ᵥ c_z - r_z ^ 2
      have hA : A.IsSymm := by
        dsimp only [A]; rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
      have hB : B.IsSymm := Matrix.isSymm_one
      have hB_eval : ∀ z : d → ℝ,
          Matrix.inhomogQuad B b β z = (z - c_z) ⬝ᵥ (z - c_z) - r_z ^ 2 := fun z ↦ by
        dsimp only [B, b, β]
        rw [Matrix.inhomogQuad_apply, one_mulVec, neg_dotProduct, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, dotProduct_comm z c_z]; ring
      have hA_eval : ∀ z : d → ℝ,
          Matrix.inhomogQuad A a α z = uqpZOnlyObj H E c_θ z - γ := fun z ↦ by
        dsimp only [A, a, α]
        rw [uqpZOnlyObj_eq_inhomogQuad, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply]; ring
      have hSlater : ∃ x₀ : d → ℝ, Matrix.inhomogQuad B b β x₀ < 0 :=
        ⟨c_z, by rw [hB_eval, sub_self, zero_dotProduct, zero_sub]; nlinarith⟩
      have himp : ∀ z : d → ℝ, Matrix.inhomogQuad B b β z ≤ 0 →
          Matrix.inhomogQuad A a α z ≤ 0 := fun z hzB ↦ by
        rw [hB_eval, ← norm_toLp_sq_eq_dot, sub_nonpos] at hzB
        rw [hA_eval, sub_nonpos]
        exact hball z ((sq_le_sq₀ (norm_nonneg _) hr_pos.le).mp hzB)
      obtain ⟨lam, hlam, hW⟩ := (Matrix.sLemma_inhomog_lmi_iff hA hB hSlater).mp himp
      let W := Matrix.homogQuadMatrix A a α - lam • Matrix.homogQuadMatrix B b β
      have hnegW : (-W).PosSemidef := by simpa only [zero_sub] using (Matrix.le_iff.mp hW)
      have hpair : 0 ≤ ((-W) * Matrix.rankOneLift M z₀).trace := hnegW.trace_mul_nonneg hpsd
      have hnegW_eq : -W = lam • Matrix.homogQuadMatrix B b β - Matrix.homogQuadMatrix A a α := by
        dsimp only [W]; abel
      rw [hnegW_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, trace_homogQuadMatrix_mul_rankOneLift,
        trace_homogQuadMatrix_mul_rankOneLift] at hpair
      have htrB : (B * M).trace + 2 * (b ⬝ᵥ z₀) + β =
          M.trace - 2 * (c_z ⬝ᵥ z₀) + c_z ⬝ᵥ c_z - r_z ^ 2 := by
        dsimp only [B, b, β]; rw [Matrix.one_mul, neg_dotProduct]; ring
      have htrA : (A * M).trace + 2 * (a ⬝ᵥ z₀) + α = uqpZOnlySdpObj H E c_θ M z₀ - γ := by
        dsimp only [A, a, α]; rw [uqpZOnlySdpObj_def, transpose_mulVec_dot]; ring
      rw [htrB, htrA] at hpair
      nlinarith
  · rw [← uqpZOnlySdpObj_vecMulVec H E c_θ z₀]
    exact hsdp (Matrix.vecMulVec z₀ z₀) z₀ (isUqpZOnlySdpFeasible_vecMulVec_of_norm_le hr hz)

private lemma continuous_uqpZOnlyObj (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ) :
    Continuous (uqpZOnlyObj H E c_θ) := by
  have hfun : uqpZOnlyObj H E c_θ = fun z₀ : d → ℝ ↦
      ∑ i : m, ((∑ j : d, H i j * z₀ j) + (E *ᵥ c_θ) i) *
        ((∑ j : d, H i j * z₀ j) + (E *ᵥ c_θ) i) := by
    ext z₀; rw [uqpZOnlyObj_def, norm_toLp_sq_eq_dot]; rfl
  rw [hfun]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hlin : Continuous fun z₀ : d → ℝ ↦ (∑ j : d, H i j * z₀ j) + (E *ᵥ c_θ) i :=
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).add
      continuous_const
  exact hlin.mul hlin

/-- **Exact `sSup` equality, boundedness, and compact-ball attainment (`Z`-only SDP):** for
`0 ≤ r_z`, both the primal ball objective image and the lifted SDP objective image are nonempty and
bounded above, the primal maximum is attained on `{z₀ | ‖z₀ - c_z‖_2 ≤ r_z}`, its rank-one lift
attains the SDP supremum, and the two `sSup` values coincide. -/
theorem sSup_uqpZOnlyObj_eq_sSup_sdp (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_θ : p → ℝ)
    (c_z : d → ℝ) {r_z : ℝ} (hr : 0 ≤ r_z) :
    let Bz := {z₀ : d → ℝ | ‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z}
    let S_prim := uqpZOnlyObj H E c_θ '' Bz
    let S_sdp := (fun q : Matrix d d ℝ × (d → ℝ) ↦ uqpZOnlySdpObj H E c_θ q.1 q.2) ''
      {q | IsUqpZOnlySdpFeasible c_z r_z q.1 q.2}
    S_prim.Nonempty ∧ BddAbove S_prim ∧ S_sdp.Nonempty ∧ BddAbove S_sdp ∧
      (∃ zStar ∈ Bz, IsMaxOn (uqpZOnlyObj H E c_θ) Bz zStar ∧
        uqpZOnlyObj H E c_θ zStar = sSup S_prim ∧
        IsUqpZOnlySdpFeasible c_z r_z (Matrix.vecMulVec zStar zStar) zStar ∧
        uqpZOnlySdpObj H E c_θ (Matrix.vecMulVec zStar zStar) zStar = sSup S_sdp) ∧
      sSup S_prim = sSup S_sdp := by
  intro Bz S_prim S_sdp
  have hBz_ne : Bz.Nonempty := ⟨c_z, by simp [Bz, hr]⟩
  have hBz_comp : IsCompact Bz := isCompact_l2Ball c_z r_z
  have hcont : Continuous (uqpZOnlyObj H E c_θ) := continuous_uqpZOnlyObj H E c_θ
  have hprim_ne : S_prim.Nonempty := hBz_ne.image _
  have hprim_bdd : BddAbove S_prim := (hBz_comp.image hcont).bddAbove
  obtain ⟨zStar, hzStar, hmax⟩ := hBz_comp.exists_isMaxOn hBz_ne hcont.continuousOn
  let γ : ℝ := uqpZOnlyObj H E c_θ zStar
  have hball_le : ∀ z₀ : d → ℝ, ‖WithLp.toLp 2 (z₀ - c_z)‖ ≤ r_z → uqpZOnlyObj H E c_θ z₀ ≤ γ :=
    fun z₀ hz₀ ↦ hmax hz₀
  have hsdp_le : ∀ (M : Matrix d d ℝ) (z₀ : d → ℝ),
      IsUqpZOnlySdpFeasible c_z r_z M z₀ → uqpZOnlySdpObj H E c_θ M z₀ ≤ γ :=
    (uqpZOnly_le_iff_sdp_le H E c_θ c_z hr γ).mp hball_le
  have hzStar_sdp : IsUqpZOnlySdpFeasible c_z r_z (Matrix.vecMulVec zStar zStar) zStar :=
    isUqpZOnlySdpFeasible_vecMulVec_of_norm_le hr hzStar
  have hsdp_mem : γ ∈ S_sdp :=
    ⟨(Matrix.vecMulVec zStar zStar, zStar), hzStar_sdp, uqpZOnlySdpObj_vecMulVec H E c_θ zStar⟩
  have hsdp_ne : S_sdp.Nonempty := ⟨γ, hsdp_mem⟩
  have hsdp_bdd : BddAbove S_sdp := ⟨γ, by rintro _ ⟨⟨M, z₀⟩, hfeas, rfl⟩; exact hsdp_le M z₀ hfeas⟩
  have hprim_sup : sSup S_prim = γ := le_antisymm
    (csSup_le hprim_ne (by rintro _ ⟨z₀, hz₀, rfl⟩; exact hball_le z₀ hz₀))
    (le_csSup hprim_bdd ⟨zStar, hzStar, rfl⟩)
  have hsdp_sup : sSup S_sdp = γ := le_antisymm
    (csSup_le hsdp_ne (by rintro _ ⟨⟨M, z₀⟩, hfeas, rfl⟩; exact hsdp_le M z₀ hfeas))
    (le_csSup hsdp_bdd hsdp_mem)
  refine ⟨hprim_ne, hprim_bdd, hsdp_ne, hsdp_bdd, ⟨zStar, hzStar, hmax, hprim_sup.symm,
    hzStar_sdp, ?_⟩, hprim_sup.trans hsdp_sup.symm⟩
  rw [uqpZOnlySdpObj_vecMulVec, hsdp_sup]

/-- **Exact zero-relaxation-gap threshold equivalence (`Θ`-only SDP):** for `0 ≤ r_θ` and every
threshold `γ : ℝ`, `uqpThetaOnlyObj H E c_z` is bounded by `γ` on `‖WithLp.toLp 2 (θ - c_θ)‖ ≤ r_θ`
if and only if `uqpThetaOnlySdpObj H E c_z` is bounded by `γ` across all SDP-feasible `(M, θ)`. -/
theorem uqpThetaOnly_le_iff_sdp_le (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (c_θ : p → ℝ) {r_θ : ℝ} (hr : 0 ≤ r_θ) (γ : ℝ) :
    (∀ θ : p → ℝ, ‖WithLp.toLp 2 (θ - c_θ)‖ ≤ r_θ → uqpThetaOnlyObj H E c_z θ ≤ γ) ↔
      (∀ (M : Matrix p p ℝ) (θ : p → ℝ),
        IsUqpThetaOnlySdpFeasible c_θ r_θ M θ → uqpThetaOnlySdpObj H E c_z M θ ≤ γ) := by
  simp_rw [uqpThetaOnlyObj_eq_uqpZOnlyObj, uqpThetaOnlySdpObj_eq_uqpZOnlySdpObj,
    isUqpThetaOnlySdpFeasible_iff, ← isUqpZOnlySdpFeasible_iff]
  exact uqpZOnly_le_iff_sdp_le E H c_z c_θ hr γ

/-- **Exact `sSup` equality, boundedness, and compact-ball attainment (`Θ`-only SDP):** for
`0 ≤ r_θ`, both the primal parameter-ball image and the lifted SDP objective image are nonempty and
bounded above, the primal maximum is attained on `{θ | ‖θ - c_θ‖_2 ≤ r_θ}`, its rank-one lift
attains the SDP supremum, and the two `sSup` values coincide. -/
theorem sSup_uqpThetaOnlyObj_eq_sSup_sdp (H : Matrix m d ℝ) (E : Matrix m p ℝ) (c_z : d → ℝ)
    (c_θ : p → ℝ) {r_θ : ℝ} (hr : 0 ≤ r_θ) :
    let Bθ := {θ : p → ℝ | ‖WithLp.toLp 2 (θ - c_θ)‖ ≤ r_θ}
    let S_prim := uqpThetaOnlyObj H E c_z '' Bθ
    let S_sdp := (fun q : Matrix p p ℝ × (p → ℝ) ↦ uqpThetaOnlySdpObj H E c_z q.1 q.2) ''
      {q | IsUqpThetaOnlySdpFeasible c_θ r_θ q.1 q.2}
    S_prim.Nonempty ∧ BddAbove S_prim ∧ S_sdp.Nonempty ∧ BddAbove S_sdp ∧
      (∃ θStar ∈ Bθ, IsMaxOn (uqpThetaOnlyObj H E c_z) Bθ θStar ∧
        uqpThetaOnlyObj H E c_z θStar = sSup S_prim ∧
        IsUqpThetaOnlySdpFeasible c_θ r_θ (Matrix.vecMulVec θStar θStar) θStar ∧
        uqpThetaOnlySdpObj H E c_z (Matrix.vecMulVec θStar θStar) θStar = sSup S_sdp) ∧
      sSup S_prim = sSup S_sdp := by
  have hfun : uqpThetaOnlyObj H E c_z = uqpZOnlyObj E H c_z :=
    funext (uqpThetaOnlyObj_eq_uqpZOnlyObj H E c_z)
  have hfeas : {q : Matrix p p ℝ × (p → ℝ) | IsUqpThetaOnlySdpFeasible c_θ r_θ q.1 q.2} =
      {q | IsUqpZOnlySdpFeasible c_θ r_θ q.1 q.2} := rfl
  have hsdp_fun : (fun q : Matrix p p ℝ × (p → ℝ) ↦ uqpThetaOnlySdpObj H E c_z q.1 q.2) =
      (fun q ↦ uqpZOnlySdpObj E H c_z q.1 q.2) := rfl
  simpa only [hfun, hfeas, hsdp_fun, isUqpThetaOnlySdpFeasible_iff, ← isUqpZOnlySdpFeasible_iff,
    uqpThetaOnlySdpObj_eq_uqpZOnlySdpObj] using sSup_uqpZOnlyObj_eq_sSup_sdp E H c_z c_θ hr

end ZOnlyAndThetaOnlyDefs

/-- Nontrivial `Fin 2` positive and negative feasibility witnesses for `IsUqpZOnlySdpFeasible` and
`IsUqpThetaOnlySdpFeasible` (including a strictly non-rank-one feasible lift `M = 1, z₀ = 0`). -/
theorem exists_uqpSdpFeasible_and_not_fin2 :
    IsUqpZOnlySdpFeasible (0 : Fin 2 → ℝ) 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Matrix.vecMulVec (0 : Fin 2 → ℝ) 0 ∧
      ¬ IsUqpZOnlySdpFeasible (0 : Fin 2 → ℝ) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      IsUqpThetaOnlySdpFeasible (0 : Fin 2 → ℝ) 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      ¬ IsUqpThetaOnlySdpFeasible (0 : Fin 2 → ℝ) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
  have hpsd : (Matrix.rankOneLift (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).PosSemidef := by
    rw [Matrix.rankOneLift_posSemidef_iff, Matrix.vecMulVec_zero, sub_zero]
    exact Matrix.PosDef.one.posSemidef
  have hfeas : IsUqpZOnlySdpFeasible (0 : Fin 2 → ℝ) 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 :=
    ⟨by rw [htr]; norm_num, hpsd⟩
  have hnot : ¬ IsUqpZOnlySdpFeasible (0 : Fin 2 → ℝ) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [isUqpZOnlySdpFeasible_iff, htr]; rintro ⟨h, _⟩; norm_num at h
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Matrix.vecMulVec (0 : Fin 2 → ℝ) 0 := by
    intro h; have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rw [h]; simp
    norm_num at h00
  exact ⟨hfeas, hne, hnot, hfeas, hnot⟩

end SdpReformulationAndSLemma

/-! ### 4. Two-Dimensional Comparison Witnesses (`Fin 2`, `P = diagonal ![1, 10]`, `t = 2 / 11`) -/

section Fin2Comparisons

private abbrev pDiagFin2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]

private lemma posDef_pDiagFin2 : pDiagFin2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun x hx ↦ ?_
  rw [star_trivial]
  simp only [pDiagFin2, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  by_contra! hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (by ext i; fin_cases i <;> assumption)

private lemma rayleigh_pDiagFin2 :
    (∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, pDiagFin2.toEuclideanLin v⟫_ℝ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, pDiagFin2.toEuclideanLin v⟫_ℝ ≤ 10 * ‖v‖ ^ 2) := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;>
  · rw [Matrix.inner_toEuclideanLin_eq_dotProduct, ← WithLp.toLp_ofLp 2 v, norm_toLp_sq_eq_dot]
    simp only [pDiagFin2, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]

private lemma uqpMatH_pDiagFin2 {K : ℕ} (hK : 1 ≤ K) :
    uqpMatH pDiagFin2 (2 / 11) K =
      Matrix.diagonal ![-(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1),
        -(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1)] := by
  have hstep : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 / 11 : ℝ) • pDiagFin2 =
      Matrix.diagonal ![9 / 11, -9 / 11] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pDiagFin2] <;> norm_num
  have hkK : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  rw [← hkK, Nat.add_sub_cancel, uqpMatH_succ, hstep, Matrix.diagonal_pow, Matrix.diagonal_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ'] <;> ring

private lemma uqpZOnlyObj_pDiagFin2_zero {K : ℕ} (hK : 1 ≤ K) (z : Fin 2 → ℝ) :
    uqpZOnlyObj (uqpMatH pDiagFin2 (2 / 11) K) (uqpMatE pDiagFin2 (2 / 11) K) 0 z =
      ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * ((4 / 121 : ℝ) * z 0 ^ 2 + (400 / 121 : ℝ) * z 1 ^ 2) := by
  rw [uqpZOnlyObj_def, uqpMatH_pDiagFin2 hK, mulVec_zero, add_zero, norm_toLp_sq_eq_dot]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hneg_sq : ((-9 / 11 : ℝ) ^ (K - 1)) ^ 2 = ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm (K - 1) 2, pow_mul, pow_mul]; norm_num
  calc (-(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1) * z 0) *
          (-(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1) * z 0) +
        (-(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1) * z 1) *
          (-(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1) * z 1)
      = (4 / 121 : ℝ) * ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * z 0 ^ 2 +
          (400 / 121 : ℝ) * ((-9 / 11 : ℝ) ^ (K - 1)) ^ 2 * z 1 ^ 2 := by ring
    _ = ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 *
          ((4 / 121 : ℝ) * z 0 ^ 2 + (400 / 121 : ℝ) * z 1 ^ 2) := by rw [hneg_sq]; ring

/-- **Initial-iterate set comparison (`Fin 2`, `P = diagonal ![1, 10]`, `t = 2 / 11`, `θ = 0`):**
for every `1 ≤ K`, `z̄ = ![0, 1]` attains the exact worst-case squared residual
`(gradStepResidualFactor 1 10 (2 / 11) K) ^ 2` on both `Z̄ = {z | ‖z‖_2 ≤ 1}` and
`Z₁ = {z | ‖z - (9 / 10) • z̄‖_2 ≤ 1 / 10}`, whereas on
`Z_alt = {z | ‖z - ![9 / 10, 0]‖_2 ≤ 1 / 10}` (also centered at norm `9 / 10` with radius `1 / 10`)
the worst-case residual is strictly smaller. -/
theorem fin2_initial_set_comparison {K : ℕ} (hK : 1 ≤ K) :
    let P := Matrix.diagonal (![1, 10] : Fin 2 → ℝ)
    let H := uqpMatH P (2 / 11) K
    let E := uqpMatE P (2 / 11) K
    let zBar : Fin 2 → ℝ := ![0, 1]
    let c₁ : Fin 2 → ℝ := (9 / 10 : ℝ) • zBar
    let cAlt : Fin 2 → ℝ := ![9 / 10, 0]
    let ZBar := {z : Fin 2 → ℝ | ‖WithLp.toLp 2 (z - 0)‖ ≤ 1}
    let Z₁ := {z : Fin 2 → ℝ | ‖WithLp.toLp 2 (z - c₁)‖ ≤ 1 / 10}
    let ZAlt := {z : Fin 2 → ℝ | ‖WithLp.toLp 2 (z - cAlt)‖ ≤ 1 / 10}
    ‖WithLp.toLp 2 c₁‖ = 9 / 10 ∧ ‖WithLp.toLp 2 cAlt‖ = 9 / 10 ∧
      zBar ∈ ZBar ∧ zBar ∈ Z₁ ∧
      uqpZOnlyObj H E 0 zBar = Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 ∧
      sSup (uqpZOnlyObj H E 0 '' ZBar) = Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 ∧
      sSup (uqpZOnlyObj H E 0 '' Z₁) = sSup (uqpZOnlyObj H E 0 '' ZBar) ∧
      sSup (uqpZOnlyObj H E 0 '' ZAlt) < sSup (uqpZOnlyObj H E 0 '' Z₁) := by
  intro P H E zBar c₁ cAlt ZBar Z₁ ZAlt
  have hc₁_norm : ‖WithLp.toLp 2 c₁‖ = 9 / 10 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [norm_toLp_sq_eq_dot]; simp [c₁, zBar, dotProduct, Fin.sum_univ_two]; norm_num)
  have hcAlt_norm : ‖WithLp.toLp 2 cAlt‖ = 9 / 10 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [norm_toLp_sq_eq_dot]; simp [cAlt, dotProduct, Fin.sum_univ_two]; norm_num)
  have hzBar_ZBar : zBar ∈ ZBar := by
    rw [Set.mem_ofPred_eq, l2Ball_norm_le_iff_expanded 0 zero_le_one]
    simp [zBar, dotProduct, Fin.sum_univ_two]
  have hzBar_Z₁ : zBar ∈ Z₁ := by
    rw [Set.mem_ofPred_eq, l2Ball_norm_le_iff_expanded c₁ (by norm_num)]
    simp [c₁, zBar, dotProduct, Fin.sum_univ_two]; norm_num
  have hfac_sq : Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 =
      ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * (400 / 121 : ℝ) := by
    have ht_eq : (2 / 11 : ℝ) = 2 / (1 + 10) := by norm_num
    rw [ht_eq, Optimization.gradStepResidualFactor_two_div_add
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num [mul_pow]
  have hzBar_val : uqpZOnlyObj H E 0 zBar =
      Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := by
    rw [hfac_sq, uqpZOnlyObj_pDiagFin2_zero hK]; simp [zBar]
  have hZBar_ub : ∀ z ∈ ZBar,
      uqpZOnlyObj H E 0 z ≤ Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := fun z hz ↦ by
    rw [Set.mem_ofPred_eq, l2Ball_norm_le_iff_expanded 0 zero_le_one] at hz
    simp only [zero_dotProduct, mul_zero, sub_zero, one_pow] at hz
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by simpa only [dotProduct, Fin.sum_univ_two, sq] using hz
    rw [hfac_sq, uqpZOnlyObj_pDiagFin2_zero hK]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]) (sq_nonneg _)
  have hZ₁_sub : Z₁ ⊆ ZBar := fun z hz ↦ by
    change ‖WithLp.toLp 2 (z - 0)‖ ≤ 1
    have hsplit : WithLp.toLp 2 (z - 0) = WithLp.toLp 2 (z - c₁) + WithLp.toLp 2 c₁ := by
      ext i; simp
    rw [hsplit]
    have htri := norm_add_le (WithLp.toLp 2 (z - c₁)) (WithLp.toLp 2 c₁)
    rw [hc₁_norm] at htri
    linarith [show ‖WithLp.toLp 2 (z - c₁)‖ ≤ 1 / 10 from hz]
  obtain ⟨hZBar_ne, hZBar_bdd, _, _, _, _⟩ :=
    sSup_uqpZOnlyObj_eq_sSup_sdp H E 0 0 (r_z := 1) zero_le_one
  obtain ⟨hZ₁_ne, hZ₁_bdd, _, _, _, _⟩ :=
    sSup_uqpZOnlyObj_eq_sSup_sdp H E 0 c₁ (r_z := 1 / 10) (by norm_num)
  obtain ⟨hZAlt_ne, _, _, _, _, _⟩ :=
    sSup_uqpZOnlyObj_eq_sSup_sdp H E 0 cAlt (r_z := 1 / 10) (by norm_num)
  have hsSup_ZBar : sSup (uqpZOnlyObj H E 0 '' ZBar) =
      Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := le_antisymm
    (csSup_le hZBar_ne (by rintro _ ⟨z, hz, rfl⟩; exact hZBar_ub z hz))
    (hzBar_val ▸ le_csSup hZBar_bdd ⟨zBar, hzBar_ZBar, rfl⟩)
  have hsSup_Z₁ : sSup (uqpZOnlyObj H E 0 '' Z₁) =
      Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := le_antisymm
    (csSup_le hZ₁_ne (by rintro _ ⟨z, hz, rfl⟩; exact hZBar_ub z (hZ₁_sub hz)))
    (hzBar_val ▸ le_csSup hZ₁_bdd ⟨zBar, hzBar_Z₁, rfl⟩)
  have hZAlt_lt : sSup (uqpZOnlyObj H E 0 '' ZAlt) < sSup (uqpZOnlyObj H E 0 '' Z₁) := by
    rw [hsSup_Z₁, hfac_sq]
    have hpos_pow : 0 < ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 := by positivity
    have hub : sSup (uqpZOnlyObj H E 0 '' ZAlt) ≤
        ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * (8 / 121 : ℝ) := by
      refine csSup_le hZAlt_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_toLp_sq_eq_dot] at hz
      simp only [cAlt, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← sq] at hz
      rw [uqpZOnlyObj_pDiagFin2_zero hK]
      refine mul_le_mul_of_nonneg_left ?_ hpos_pow.le
      have hz0_sq : z 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 1)]
      have hz1_sq : z 1 ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg (z 0 - 9 / 10)]
      nlinarith
    exact hub.trans_lt (mul_lt_mul_of_pos_left (by norm_num) hpos_pow)
  exact ⟨hc₁_norm, hcAlt_norm, hzBar_ZBar, hzBar_Z₁, hzBar_val, hsSup_ZBar,
    hsSup_Z₁.trans hsSup_ZBar.symm, hZAlt_lt⟩

private lemma max_scaled_norm_sub_sq_on_l2Ball {d : Type*} [Fintype d] {c p₀ : d → ℝ}
    (hcp : c ≠ p₀) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    let ρ := ‖WithLp.toLp 2 (c - p₀)‖
    let θStar := c + (r / ρ) • (c - p₀)
    let B := {θ : d → ℝ | ‖WithLp.toLp 2 (θ - c)‖ ≤ r}
    θStar ∈ B ∧ a * ‖WithLp.toLp 2 (θStar - p₀)‖ ^ 2 = a * (ρ + r) ^ 2 ∧
      sSup ((fun θ ↦ a * ‖WithLp.toLp 2 (θ - p₀)‖ ^ 2) '' B) = a * (ρ + r) ^ 2 := by
  intro ρ θStar B
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr fun h0 ↦ hcp (sub_eq_zero.mp (congrArg WithLp.ofLp h0))
  have hθ_sub_c : WithLp.toLp 2 (θStar - c) = (r / ρ) • WithLp.toLp 2 (c - p₀) := by
    ext i; simp [θStar]
  have hθ_mem : θStar ∈ B := by
    change ‖WithLp.toLp 2 (θStar - c)‖ ≤ r
    rw [hθ_sub_c, norm_smul, Real.norm_of_nonneg (div_nonneg hr hρ_pos.le),
      div_mul_cancel₀ _ hρ_pos.ne']
  have hθ_sub_p : WithLp.toLp 2 (θStar - p₀) = (1 + r / ρ) • WithLp.toLp 2 (c - p₀) := by
    ext i; simp [θStar]; ring
  have hθ_norm_p : ‖WithLp.toLp 2 (θStar - p₀)‖ = ρ + r := by
    rw [hθ_sub_p, norm_smul,
      Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg hr hρ_pos.le))]
    have hρ_ne : ‖WithLp.toLp 2 (c - p₀)‖ ≠ 0 := hρ_pos.ne'
    dsimp only [ρ]; field_simp [hρ_ne]
  have hθ_val : a * ‖WithLp.toLp 2 (θStar - p₀)‖ ^ 2 = a * (ρ + r) ^ 2 := by rw [hθ_norm_p]
  have hub : ∀ θ ∈ B, a * ‖WithLp.toLp 2 (θ - p₀)‖ ^ 2 ≤ a * (ρ + r) ^ 2 := fun θ hθ ↦ by
    have hsplit : WithLp.toLp 2 (θ - p₀) =
        WithLp.toLp 2 (θ - c) + WithLp.toLp 2 (c - p₀) := by ext i; simp
    have hle : ‖WithLp.toLp 2 (θ - p₀)‖ ≤ ρ + r := by
      rw [hsplit]
      linarith [norm_add_le (WithLp.toLp 2 (θ - c)) (WithLp.toLp 2 (c - p₀)),
        show ‖WithLp.toLp 2 (θ - c)‖ ≤ r from hθ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) ha.le
  have hB_bdd : BddAbove ((fun θ ↦ a * ‖WithLp.toLp 2 (θ - p₀)‖ ^ 2) '' B) :=
    ⟨a * (ρ + r) ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact hub θ hθ⟩
  refine ⟨hθ_mem, hθ_val, le_antisymm ?_ (hθ_val ▸ le_csSup hB_bdd ⟨θStar, hθ_mem, rfl⟩)⟩
  exact csSup_le ⟨_, ⟨θStar, hθ_mem, rfl⟩⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hub θ hθ)

/-- **Parameter-set comparison (`Fin 2`, `P = diagonal ![1, 10]`, `t = 2 / 11`, `K = 1`):**
from fixed initial iterate `z₀ = ![1 / 2, 1 / 2]`, the parameter balls
`Θ₁ = {θ | ‖θ - ![1, 0]‖_2 ≤ 1 / 4}` and `Θ₂ = {θ | ‖θ - ![0, 1]‖_2 ≤ 1 / 4}` yield strictly
distinct exact worst-case squared residuals, and both are strictly tighter than the conservative
PEP relative residual bound `(gradStepResidualFactor 1 10 (2 / 11) 1) ^ 2 * R ^ 2`. -/
theorem fin2_parameter_set_comparison :
    let P := Matrix.diagonal (![1, 10] : Fin 2 → ℝ)
    let H := uqpMatH P (2 / 11) 1
    let E := uqpMatE P (2 / 11) 1
    let z₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let c₁ : Fin 2 → ℝ := ![1, 0]
    let c₂ : Fin 2 → ℝ := ![0, 1]
    let Θ₁ := {θ : Fin 2 → ℝ | ‖WithLp.toLp 2 (θ - c₁)‖ ≤ 1 / 4}
    let Θ₂ := {θ : Fin 2 → ℝ | ‖WithLp.toLp 2 (θ - c₂)‖ ≤ 1 / 4}
    ∃ (θStar₁ θStar₂ : Fin 2 → ℝ),
      θStar₁ ∈ Θ₁ ∧ θStar₂ ∈ Θ₂ ∧
      uqpThetaOnlyObj H E z₀ θStar₁ = sSup (uqpThetaOnlyObj H E z₀ '' Θ₁) ∧
      uqpThetaOnlyObj H E z₀ θStar₂ = sSup (uqpThetaOnlyObj H E z₀ '' Θ₂) ∧
      sSup (uqpThetaOnlyObj H E z₀ '' Θ₁) < sSup (uqpThetaOnlyObj H E z₀ '' Θ₂) ∧
      sSup (uqpThetaOnlyObj H E z₀ '' Θ₂) <
        Optimization.gradStepResidualFactor 1 10 (2 / 11) 1 ^ 2 *
          max (‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2)
            (‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₂)‖ ^ 2) ∧
      sSup (uqpThetaOnlyObj H E z₀ '' Θ₂) <
        Optimization.gradStepResidualFactor 1 10 (2 / 11) 1 ^ 2 *
          max (‖WithLp.toLp 2 (c₁ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2)
            (‖WithLp.toLp 2 (c₂ - Optimization.qpUnconstrainedMin P θStar₂)‖ ^ 2) := by
  intro P H E z₀ c₁ c₂ Θ₁ Θ₂
  let p₀ : Fin 2 → ℝ := ![-1 / 2, -5]
  have hobj_eq : uqpThetaOnlyObj H E z₀ = fun θ ↦
      (4 / 121 : ℝ) * ‖WithLp.toLp 2 (θ - p₀)‖ ^ 2 := by
    ext θ
    have hH : H = Matrix.diagonal ![-2 / 11, -20 / 11] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, P, uqpMatH_def] <;> norm_num
    have hE : E = Matrix.diagonal ![-2 / 11, -2 / 11] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, P, uqpMatE_def] <;> norm_num
    rw [uqpThetaOnlyObj_def, hH, hE, norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot]
    simp only [z₀, p₀, dotProduct, mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hc₁p : c₁ ≠ p₀ := fun h ↦ by have h0 := congrFun h 0; simp [c₁, p₀] at h0; norm_num at h0
  have hc₂p : c₂ ≠ p₀ := fun h ↦ by have h0 := congrFun h 0; simp [c₂, p₀] at h0; norm_num at h0
  let ρ₁ := ‖WithLp.toLp 2 (c₁ - p₀)‖
  let ρ₂ := ‖WithLp.toLp 2 (c₂ - p₀)‖
  let θStar₁ : Fin 2 → ℝ := c₁ + ((1 / 4 : ℝ) / ρ₁) • (c₁ - p₀)
  let θStar₂ : Fin 2 → ℝ := c₂ + ((1 / 4 : ℝ) / ρ₂) • (c₂ - p₀)
  obtain ⟨hθ₁_mem, hθ₁_val, hsSup₁⟩ :=
    max_scaled_norm_sub_sq_on_l2Ball hc₁p (r := 1 / 4) (a := 4 / 121) (by norm_num) (by norm_num)
  obtain ⟨hθ₂_mem, hθ₂_val, hsSup₂⟩ :=
    max_scaled_norm_sub_sq_on_l2Ball hc₂p (r := 1 / 4) (a := 4 / 121) (by norm_num) (by norm_num)
  have hρ₁_sq : ρ₁ ^ 2 = 109 / 4 := by
    dsimp only [ρ₁]; rw [norm_toLp_sq_eq_dot]; simp [c₁, p₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hρ₂_sq : ρ₂ ^ 2 = 145 / 4 := by
    dsimp only [ρ₂]; rw [norm_toLp_sq_eq_dot]; simp [c₂, p₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hρ₁_pos : 0 < ρ₁ := by
    by_contra! hle; have h0 : ρ₁ = 0 := le_antisymm hle (norm_nonneg _); nlinarith [hρ₁_sq]
  have hρ₂_pos : 0 < ρ₂ := by
    by_contra! hle; have h0 : ρ₂ = 0 := le_antisymm hle (norm_nonneg _); nlinarith [hρ₂_sq]
  have hρ_lt : ρ₁ < ρ₂ := (sq_lt_sq₀ hρ₁_pos.le hρ₂_pos.le).mp (by linarith)
  have hρ₂_lt : ρ₂ < 13 / 2 := (sq_lt_sq₀ hρ₂_pos.le (by norm_num)).mp (by linarith)
  have hV_lt : (4 / 121 : ℝ) * (ρ₁ + 1 / 4) ^ 2 < (4 / 121 : ℝ) * (ρ₂ + 1 / 4) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
      (by norm_num)
  have hV₂_ub : (4 / 121 : ℝ) * (ρ₂ + 1 / 4) ^ 2 < 196 / 121 := by nlinarith
  have hfac : Optimization.gradStepResidualFactor 1 10 (2 / 11) 1 ^ 2 = 400 / 121 := by
    have ht_eq : (2 / 11 : ℝ) = 2 / (1 + 10) := by norm_num
    rw [ht_eq, Optimization.gradStepResidualFactor_two_div_add
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hθ₁_0_gt : 1 < θStar₁ 0 := by
    have hdiv : 0 < (1 / 4 : ℝ) / ρ₁ := div_pos (by norm_num) hρ₁_pos
    simp only [θStar₁, c₁, p₀, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero,
      smul_eq_mul]
    linarith
  have hzStar₁_0 : Optimization.qpUnconstrainedMin P θStar₁ 0 = -θStar₁ 0 := by
    have hmul := congrFun (Optimization.mulVec_qpUnconstrainedMin posDef_pDiagFin2 θStar₁) 0
    simpa [P, pDiagFin2, mulVec_diagonal] using hmul
  have hdist_z0 : (9 / 4 : ℝ) <
      ‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dot]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, z₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, hzStar₁_0, ← sq]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) - Optimization.qpUnconstrainedMin P θStar₁ 1)]
  have hdist_c1 : (4 : ℝ) <
      ‖WithLp.toLp 2 (c₁ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dot]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, c₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, hzStar₁_0, ← sq]
    nlinarith [sq_nonneg ((0 : ℝ) - Optimization.qpUnconstrainedMin P θStar₁ 1)]
  refine ⟨θStar₁, θStar₂, hθ₁_mem, hθ₂_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobj_eq, hsSup₁]; exact hθ₁_val
  · rw [hobj_eq, hsSup₂]; exact hθ₂_val
  · rwa [hobj_eq, hsSup₁, hsSup₂]
  · rw [hobj_eq, hsSup₂, hfac]
    have hmax1 : ‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2 ≤
        max (‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2)
          (‖WithLp.toLp 2 (z₀ - Optimization.qpUnconstrainedMin P θStar₂)‖ ^ 2) := le_max_left _ _
    nlinarith
  · rw [hobj_eq, hsSup₂, hfac]
    have hmax2 : ‖WithLp.toLp 2 (c₁ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2 ≤
        max (‖WithLp.toLp 2 (c₁ - Optimization.qpUnconstrainedMin P θStar₁)‖ ^ 2)
          (‖WithLp.toLp 2 (c₂ - Optimization.qpUnconstrainedMin P θStar₂)‖ ^ 2) := le_max_left _ _
    nlinarith

/-- **Quadratic-term rotation comparison (`Fin 2`, `P = diagonal ![1, 10]`, `t = 2 / 11`):**
the orthogonal matrices `Q₁ = 1` and `Q₂ = Matrix.of ![![0, -1], ![1, 0]]` produce rotated Hessians
`P₁ = Q₁ * P * Q₁ᵀ` and `P₂ = Q₂ * P * Q₂ᵀ` sharing the exact same strong-convexity (`μ = 1`) and
smoothness (`L = 10`) curvature bounds while inducing distinct gradient-descent trajectories and
strictly different worst-case verification bounds on `Z_warm = {z | ‖z - ![9 / 10, 0]‖_2 ≤ 1 / 10}`
for every `1 ≤ K`. -/
theorem fin2_quadratic_rotation_comparison {K : ℕ} (hK : 1 ≤ K) :
    let P := Matrix.diagonal (![1, 10] : Fin 2 → ℝ)
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let P₁ := Q₁ * P * Q₁ᵀ
    let P₂ := Q₂ * P * Q₂ᵀ
    let cWarm : Fin 2 → ℝ := ![9 / 10, 0]
    let ZWarm := {z : Fin 2 → ℝ | ‖WithLp.toLp 2 (z - cWarm)‖ ≤ 1 / 10}
    Q₁ᵀ * Q₁ = 1 ∧ Q₂ᵀ * Q₂ = 1 ∧
      P₁.PosDef ∧ P₂.PosDef ∧
      StrongConvexOn univ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪z, P₁.toEuclideanLin z⟫_ℝ) ∧
      TauCeti.HasLipschitzGrad 10
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪z, P₁.toEuclideanLin z⟫_ℝ)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ P₁.toEuclideanLin z) ∧
      StrongConvexOn univ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪z, P₂.toEuclideanLin z⟫_ℝ) ∧
      TauCeti.HasLipschitzGrad 10
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪z, P₂.toEuclideanLin z⟫_ℝ)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ P₂.toEuclideanLin z) ∧
      Optimization.gradStepIter (fun z ↦ P₁ *ᵥ z + 0) (2 / 11) cWarm 1 ≠
        Optimization.gradStepIter (fun z ↦ P₂ *ᵥ z + 0) (2 / 11) cWarm 1 ∧
      sSup (uqpZOnlyObj (uqpMatH P₁ (2 / 11) K) (uqpMatE P₁ (2 / 11) K) 0 '' ZWarm) <
        sSup (uqpZOnlyObj (uqpMatH P₂ (2 / 11) K) (uqpMatE P₂ (2 / 11) K) 0 '' ZWarm) := by
  intro P Q₁ Q₂ P₁ P₂ cWarm ZWarm
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by simp [Q₁]
  have hQ₂ : Q₂ᵀ * Q₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  obtain ⟨hμP, hLP⟩ := rayleigh_pDiagFin2
  obtain ⟨_, hP₁_pos, _, _, hP₁_curv⟩ :=
    rayleigh_bounds_conj_of_orthogonal posDef_pDiagFin2 hQ₁ (by norm_num) hμP hLP
  obtain ⟨_, hP₂_pos, _, _, hP₂_curv⟩ :=
    rayleigh_bounds_conj_of_orthogonal posDef_pDiagFin2 hQ₂ (by norm_num) hμP hLP
  obtain ⟨hP₁_sc, hP₁_sm⟩ := hP₁_curv 0
  obtain ⟨hP₂_sc, hP₂_sm⟩ := hP₂_curv 0
  simp only [inner_zero_left, add_zero] at hP₁_sc hP₁_sm hP₂_sc hP₂_sm
  have hP₁_eq : P₁ = pDiagFin2 := by simp [P₁, Q₁, P, pDiagFin2]
  have hP₂_eq : P₂ = Matrix.diagonal ![10, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Q₂, P, Matrix.of_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two]
  have htraj_ne : Optimization.gradStepIter (fun z ↦ P₁ *ᵥ z + 0) (2 / 11) cWarm 1 ≠
      Optimization.gradStepIter (fun z ↦ P₂ *ᵥ z + 0) (2 / 11) cWarm 1 := by
    intro hEq
    have h0 := congrFun hEq 0
    rw [Optimization.gradStepIter_succ, Optimization.gradStepIter_succ,
      Optimization.gradStepIter_zero,
      Optimization.gradStepIter_zero, hP₁_eq, hP₂_eq] at h0
    simp [pDiagFin2, cWarm, mulVec_diagonal] at h0
  have hP₂_H : uqpMatH P₂ (2 / 11) K =
      Matrix.diagonal ![-(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1),
        -(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1)] := by
    have hstep : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 / 11 : ℝ) • P₂ =
        Matrix.diagonal ![-9 / 11, 9 / 11] := by
      rw [hP₂_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hkK : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    rw [← hkK, Nat.add_sub_cancel, uqpMatH_succ, hstep, Matrix.diagonal_pow, Matrix.diagonal_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ'] <;> ring
  have he₁_mem : (![1, 0] : Fin 2 → ℝ) ∈ ZWarm := by
    rw [Set.mem_ofPred_eq, l2Ball_norm_le_iff_expanded cWarm (by norm_num)]
    simp [cWarm, dotProduct, Fin.sum_univ_two]; norm_num
  have hfac_sq : Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 =
      ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * (400 / 121 : ℝ) := by
    have ht_eq : (2 / 11 : ℝ) = 2 / (1 + 10) := by norm_num
    rw [ht_eq, Optimization.gradStepResidualFactor_two_div_add
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num [mul_pow]
  have he₁_val : uqpZOnlyObj (uqpMatH P₂ (2 / 11) K) (uqpMatE P₂ (2 / 11) K) 0 ![1, 0] =
      Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := by
    rw [hfac_sq, uqpZOnlyObj_def, hP₂_H, mulVec_zero, add_zero, norm_toLp_sq_eq_dot]
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hneg_sq : ((-9 / 11 : ℝ) ^ (K - 1)) ^ 2 = ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (K - 1) 2, pow_mul, pow_mul]; norm_num
    calc (-(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1) * 1) *
            (-(20 / 11 : ℝ) * (-9 / 11 : ℝ) ^ (K - 1) * 1) +
          (-(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1) * 0) *
            (-(2 / 11 : ℝ) * (9 / 11 : ℝ) ^ (K - 1) * 0)
        = ((-9 / 11 : ℝ) ^ (K - 1)) ^ 2 * (400 / 121 : ℝ) := by ring
      _ = ((9 / 11 : ℝ) ^ (K - 1)) ^ 2 * (400 / 121 : ℝ) := by rw [hneg_sq]
  obtain ⟨_, hZWarm_P₂_bdd, _, _, _, _⟩ :=
    sSup_uqpZOnlyObj_eq_sSup_sdp (uqpMatH P₂ (2 / 11) K) (uqpMatE P₂ (2 / 11) K) 0 cWarm
      (r_z := 1 / 10) (by norm_num)
  have hP₂_ge : Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 ≤
      sSup (uqpZOnlyObj (uqpMatH P₂ (2 / 11) K) (uqpMatE P₂ (2 / 11) K) 0 '' ZWarm) :=
    he₁_val ▸ le_csSup hZWarm_P₂_bdd ⟨![1, 0], he₁_mem, rfl⟩
  have hP₁_lt : sSup (uqpZOnlyObj (uqpMatH P₁ (2 / 11) K) (uqpMatE P₁ (2 / 11) K) 0 '' ZWarm) <
      Optimization.gradStepResidualFactor 1 10 (2 / 11) K ^ 2 := by
    obtain ⟨_, _, _, _, _, hsSup_ZBar, hsSup_Z₁, hlt⟩ := fin2_initial_set_comparison hK
    rw [hP₁_eq]
    exact hlt.trans_eq (hsSup_Z₁.trans hsSup_ZBar)
  exact ⟨hQ₁, hQ₂, hP₁_pos, hP₂_pos, hP₁_sc, hP₁_sm, hP₂_sc, hP₂_sm, htraj_ne,
    hP₁_lt.trans_le hP₂_ge⟩

end Fin2Comparisons

end Papers.arxiv_2403_03331
