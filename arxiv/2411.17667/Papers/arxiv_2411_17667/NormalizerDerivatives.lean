module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.NormalizerFirstDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Higher Regularity and Second Derivative of `Z(w)`

Formalizes `ContDiff ℝ 2` smoothness of `couplingNormConst` and `logCouplingNormConst` together
with the explicit Hessian covariance formula for `u^T (∇² Z(w)) u` in Appendix Section 7.1 of
`arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 880--925).

## Main declarations

- `Papers.«arxiv-2411.17667».contDiff_couplingNormConst`,
  `Papers.«arxiv-2411.17667».contDiff_logCouplingNormConst`.
- `Papers.«arxiv-2411.17667».fderiv_fderiv_logCouplingNormConst_apply`.

## Source correspondence

- Equations (920)--(921): second directional derivative `u^T (∇² Z(w)) u`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-- `ContDiff ℝ 2` regularity of `couplingNormConst` and `logCouplingNormConst`. -/
theorem contDiff_couplingNormConst {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    ContDiff ℝ 2 (couplingNormConst (K := K) x ρ δ) := by
  let A := dataLinearMap (K := K) x
  let μB : Measure (EuclideanSpace ℝ (Fin N × Fin K)) := volume.restrict (constraintSetB (K :=
    K) x ρ δ)
  have hdiff1 : Differentiable ℝ (couplingNormConst (K := K) x ρ δ) :=
    fun w ↦ (hasFDerivAt_couplingNormConst (K := K) x hρ δ w).differentiableAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hdiff1, ?_⟩
  let L₁ : EuclideanSpace ℝ (Fin K × Fin d) → EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    fun w ↦ ∫ ξ in constraintSetB x ρ δ,
      (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ ξ).comp A)
  let L₂ : EuclideanSpace ℝ (Fin K × Fin d) → EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    fun w ↦ (ρ * couplingNormConst x ρ δ w) • ((innerSL ℝ (A w)).comp A)
  have hfderiv_eq : fderiv ℝ (couplingNormConst x ρ δ) = fun w ↦ L₁ w - L₂ w := by
    ext w u
    rw [(hasFDerivAt_couplingNormConst x hρ δ w).fderiv]
    have hsplit (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
        (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A) =
          (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ ξ).comp A) -
            (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (A w)).comp A) := by
      ext v
      simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, inner_sub_left, smul_eq_mul]
      ring
    have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
        (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ ξ).comp A)) μB := by
      let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖A‖ * ‖w‖) ^ 2)
      refine ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
        (ρ * C₀ * ‖A‖)).integrableOn.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
          ((InnerProductSpace.toDual ℝ _).continuous.clm_comp
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N × Fin K) ↦
              A))).aestronglyMeasurable.restrict
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ
        w ξ))]
        have hop : ‖(innerSL ℝ ξ).comp A‖ ≤ ‖ξ‖ * ‖A‖ :=
          (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ ξ) A).trans
            (mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg _))
        have hdens := forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ
        calc ρ * forwardGaussianDensity x ρ w ξ * ‖(innerSL ℝ ξ).comp A‖
            ≤ ρ * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) * (‖ξ‖ * ‖A‖) := by gcongr
          _ = (ρ * C₀ * ‖A‖) * (‖ξ‖ ^ 1 * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) := by ring
    have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
        (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (A w)).comp A)) μB := by
      let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖A‖ * ‖w‖) ^ 2)
      refine ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
        (ρ * C₀ * ‖(innerSL ℝ (A w)).comp A‖)).integrableOn.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
          continuous_const).aestronglyMeasurable.restrict
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ
        w ξ))]
        have hdens := forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ
        calc ρ * forwardGaussianDensity x ρ w ξ * ‖(innerSL ℝ (A w)).comp A‖
            ≤ ρ * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) * ‖(innerSL ℝ (A w)).comp A‖ := by gcongr
          _ = (ρ * C₀ * ‖(innerSL ℝ (A w)).comp A‖) *
                (‖ξ‖ ^ 0 * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) := by ring
    have hsplit_fun : (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
        (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A)) =
        fun ξ ↦ (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ ξ).comp A) -
          (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (A w)).comp A) :=
      funext hsplit
    rw [hsplit_fun, integral_sub hint1 hint2]
    dsimp only [L₁, L₂]
    congr 1
    have hint_scalar : Integrable (fun ξ ↦ ρ * forwardGaussianDensity x ρ w ξ) μB := by
      let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖A‖ * ‖w‖) ^ 2)
      refine ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
        (ρ * C₀)).integrableOn.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ
        w)).aestronglyMeasurable.restrict
      · rw [Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ w ξ))]
        simpa [C₀, mul_assoc] using mul_le_mul_of_nonneg_left
          (forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ) hρ.le
    rw [integral_smul_const (fun ξ ↦ ρ * forwardGaussianDensity x ρ w ξ)
      ((innerSL ℝ (A w)).comp A), integral_const_mul, couplingNormConst_def]
  rw [hfderiv_eq]
  let compA : (EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin K × Fin d))
      (EuclideanSpace ℝ (Fin N × Fin K)) ℝ).flip A
  let smulR : (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin K × Fin d))
      (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ)
  have hnorm_smulRight (c f : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) :
      ‖c.smulRight f‖ ≤ ‖c‖ * ‖f‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg f)) fun u ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖c u‖ * ‖f‖ ≤ (‖c‖ * ‖u‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right (c.le_opNorm u) (norm_nonneg f)
        _ = ‖c‖ * ‖f‖ * ‖u‖ := by ring
  have hL₁_c1 : ContDiff ℝ 1 L₁ := by
    let D₁ : EuclideanSpace ℝ (Fin K × Fin d) →
        EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
      fun w ↦ ∫ ξ in constraintSetB x ρ δ,
        ((ρ ^ 2 * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A)).smulRight
          ((innerSL ℝ ξ).comp A)
    have hL₁_deriv (w : EuclideanSpace ℝ (Fin K × Fin d)) : HasFDerivAt L₁ (D₁ w) w := by
      let R : ℝ := ‖w‖ + 1
      let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖A‖ * R) ^ 2)
      let bound : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
        fun ξ ↦ (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * ‖ξ‖ * (‖ξ‖ + ‖A‖ * R)) *
          Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)
      have hbound_int : Integrable bound μB := by
        refine Integrable.restrict ?_
        have h2 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 2).const_mul
          (ρ ^ 2 * C₀ * ‖A‖ ^ 2)
        have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
          (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * (‖A‖ * R))
        convert h2.add h1 using 1
        ext ξ; simp [bound]; ring
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun v ξ ↦ (ρ * forwardGaussianDensity x ρ v ξ) • ((innerSL ℝ ξ).comp A))
        (F' := fun v ξ ↦ ((ρ ^ 2 * forwardGaussianDensity x ρ v ξ) •
          ((innerSL ℝ (ξ - A v)).comp A)).smulRight ((innerSL ℝ ξ).comp A))
        (μ := μB) (bound := bound) (Metric.ball_mem_nhds w zero_lt_one)
        (Filter.Eventually.of_forall fun v ↦ by
          have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
              (ρ * forwardGaussianDensity x ρ v ξ) • ((innerSL ℝ ξ).comp A) :=
            (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ v)).smul
              (compA.continuous.comp (InnerProductSpace.toDual ℝ _).continuous)
          exact hc.aestronglyMeasurable.restrict)
        (?_) (by
          have hc : Continuous fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
              ((ρ ^ 2 * forwardGaussianDensity x ρ w ξ') •
                ((innerSL ℝ (ξ' - A w)).comp A)).smulRight ((innerSL ℝ ξ').comp A) := by
            have hc1 : Continuous fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
                (ρ ^ 2 * forwardGaussianDensity x ρ w ξ') • ((innerSL ℝ (ξ' - A w)).comp A) :=
              (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
                (compA.continuous.comp
                  ((InnerProductSpace.toDual ℝ _).continuous.comp (continuous_id.sub
                    continuous_const)))
            have hc2 : Continuous fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
                (innerSL ℝ ξ').comp A :=
              compA.continuous.comp (InnerProductSpace.toDual ℝ _).continuous
            exact smulR.isBoundedBilinearMap.continuous.comp (hc1.prodMk hc2)
          exact hc.aestronglyMeasurable.restrict)
        (ae_of_all _ fun ξ v hv ↦ ?_)
        hbound_int
        (ae_of_all _ fun ξ v _ ↦ by
          have hd_sc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K × Fin d) ↦
              ρ * forwardGaussianDensity x ρ y ξ)
              (ρ • ((ρ * forwardGaussianDensity x ρ v ξ) •
                ((innerSL ℝ (ξ - A v)).comp A))) v :=
            (hasFDerivAt_forwardGaussianDensity_left (K := K) x hρ v ξ).const_mul ρ
          let scaleG : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ) :=
            (1 : ℝ →L[ℝ] ℝ).smulRight ((innerSL ℝ ξ).comp A)
          refine (scaleG.hasFDerivAt.comp v hd_sc).congr_fderiv ?_
          ext u
          simp only [scaleG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
            one_apply_eq_self, smul_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
          congr 1; ring)
      · refine Integrable.restrict ?_
        refine ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
          (ρ * C₀ * ‖A‖)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
        · exact ((continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
            (compA.continuous.comp
              (InnerProductSpace.toDual ℝ _).continuous)).aestronglyMeasurable
        · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x
          ρ w ξ))]
          have hop : ‖(innerSL ℝ ξ).comp A‖ ≤ ‖ξ‖ * ‖A‖ :=
            (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ ξ) A).trans
              (mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg _))
          have hdens := forwardGaussianDensity_le_ball_dom x hρ R (by linarith [norm_nonneg w]) ξ
          calc ρ * forwardGaussianDensity x ρ w ξ * ‖(innerSL ℝ ξ).comp A‖
              ≤ ρ * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) * (‖ξ‖ * ‖A‖) := by gcongr
            _ = (ρ * C₀ * ‖A‖) * (‖ξ‖ ^ 1 * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) := by ring
      · have hv_le : ‖v‖ ≤ R := by
          have hv_dist : dist v w < 1 := Metric.mem_ball.mp hv
          rw [dist_eq_norm] at hv_dist
          linarith [norm_sub_norm_le v w]
        have hdens := forwardGaussianDensity_le_ball_dom x hρ R hv_le ξ
        have hop1 : ‖(innerSL ℝ (ξ - A v)).comp A‖ ≤ (‖ξ‖ + ‖A‖ * R) * ‖A‖ :=
          (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (ξ - A v)) A).trans
            (mul_le_mul_of_nonneg_right
              (by rw [innerSL_apply_norm]
                  exact (norm_sub_le _ _).trans (add_le_add_right ((A.le_opNorm v).trans
                    (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))) _)) (norm_nonneg _))
        have hop2 : ‖(innerSL ℝ ξ).comp A‖ ≤ ‖ξ‖ * ‖A‖ :=
          (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ ξ) A).trans
            (mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg _))
        dsimp only [bound]
        refine (hnorm_smulRight _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ρ)
          (forwardGaussianDensity_nonneg x ρ v ξ))]
        calc ρ ^ 2 * forwardGaussianDensity x ρ v ξ * ‖(innerSL ℝ (ξ - A v)).comp A‖ *
              ‖(innerSL ℝ ξ).comp A‖
            ≤ ρ ^ 2 * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) * ((‖ξ‖ + ‖A‖ * R) * ‖A‖) *
                (‖ξ‖ * ‖A‖) := by gcongr
          _ = (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * ‖ξ‖ * (‖ξ‖ + ‖A‖ * R)) *
                Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by ring
    have hD₁_cont : Continuous D₁ := by
      rw [continuous_iff_seqContinuous]
      intro u v huv
      obtain ⟨M, hM⟩ := huv.norm.bddAbove_range
      let R : ℝ := max M ‖v‖ + 1
      let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖A‖ * R) ^ 2)
      let bound : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
        fun ξ ↦ (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * ‖ξ‖ * (‖ξ‖ + ‖A‖ * R)) *
          Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)
      have hbound_int : Integrable bound μB := by
        refine Integrable.restrict ?_
        have h2 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 2).const_mul
          (ρ ^ 2 * C₀ * ‖A‖ ^ 2)
        have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
          (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * (‖A‖ * R))
        convert h2.add h1 using 1
        ext ξ; simp [bound]; ring
      refine tendsto_integral_of_dominated_convergence bound
        (fun n ↦ by
          have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
              ((ρ ^ 2 * forwardGaussianDensity x ρ (u n) ξ) • ((innerSL ℝ (ξ - A (u n))).comp
                A)).smulRight
                ((innerSL ℝ ξ).comp A) := by
            have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
                (ρ ^ 2 * forwardGaussianDensity x ρ (u n) ξ) •
                  ((innerSL ℝ (ξ - A (u n))).comp A) :=
              (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ (u n))).smul
                (compA.continuous.comp
                  ((InnerProductSpace.toDual ℝ _).continuous.comp (continuous_id.sub
                    continuous_const)))
            have hc2 : Continuous fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
                (innerSL ℝ ξ).comp A :=
              compA.continuous.comp (InnerProductSpace.toDual ℝ _).continuous
            exact smulR.isBoundedBilinearMap.continuous.comp (hc1.prodMk hc2)
          exact hc.aestronglyMeasurable.restrict)
        hbound_int
        (fun n ↦ ae_of_all _ fun ξ ↦ ?_)
        (ae_of_all _ fun ξ ↦ ?_)
      · have hun_le : ‖u n‖ ≤ R := (hM (Set.mem_range_self n)).trans
          (by dsimp [R]; linarith [le_max_left M ‖v‖])
        have hdens := forwardGaussianDensity_le_ball_dom x hρ R hun_le ξ
        have hop1 : ‖(innerSL ℝ (ξ - A (u n))).comp A‖ ≤ (‖ξ‖ + ‖A‖ * R) * ‖A‖ :=
          (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (ξ - A (u n))) A).trans
            (mul_le_mul_of_nonneg_right
              (by rw [innerSL_apply_norm]
                  exact (norm_sub_le _ _).trans (add_le_add_right ((A.le_opNorm (u n)).trans
                    (mul_le_mul_of_nonneg_left hun_le (norm_nonneg _))) _)) (norm_nonneg _))
        have hop2 : ‖(innerSL ℝ ξ).comp A‖ ≤ ‖ξ‖ * ‖A‖ :=
          (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ ξ) A).trans
            (mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg _))
        dsimp only [bound]
        refine (hnorm_smulRight _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ρ)
          (forwardGaussianDensity_nonneg x ρ (u n) ξ))]
        calc ρ ^ 2 * forwardGaussianDensity x ρ (u n) ξ * ‖(innerSL ℝ (ξ - A (u n))).comp A‖ *
              ‖(innerSL ℝ ξ).comp A‖
            ≤ ρ ^ 2 * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) * ((‖ξ‖ + ‖A‖ * R) * ‖A‖) *
                (‖ξ‖ * ‖A‖) := by gcongr
          _ = (ρ ^ 2 * C₀ * ‖A‖ ^ 2 * ‖ξ‖ * (‖ξ‖ + ‖A‖ * R)) *
                Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by ring
      · have hc1 : Tendsto (fun w' : EuclideanSpace ℝ (Fin K × Fin d) ↦
            ((ρ ^ 2 * forwardGaussianDensity x ρ w' ξ) •
              ((innerSL ℝ (ξ - A w')).comp A)).smulRight
                ((innerSL ℝ ξ).comp A)) (𝓝 v)
            (𝓝 (((ρ ^ 2 * forwardGaussianDensity x ρ v ξ) •
              ((innerSL ℝ (ξ - A v)).comp A)).smulRight
                ((innerSL ℝ ξ).comp A))) := by
          refine Continuous.tendsto ?_ v
          have h1 : Continuous fun w' : EuclideanSpace ℝ (Fin K × Fin d) ↦
              (ρ ^ 2 * forwardGaussianDensity x ρ w' ξ) • ((innerSL ℝ (ξ - A w')).comp A) :=
            (continuous_const.mul (continuous_forwardGaussianDensity_left x hρ ξ)).smul
              (compA.continuous.comp
                ((InnerProductSpace.toDual ℝ _).continuous.comp (continuous_const.sub
                  A.continuous)))
          exact smulR.isBoundedBilinearMap.continuous.comp (h1.prodMk continuous_const)
        exact hc1.comp huv
    have hL₁_eq : fderiv ℝ L₁ = D₁ := funext fun w ↦ (hL₁_deriv w).fderiv
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun w ↦ (hL₁_deriv w).differentiableAt, hL₁_eq ▸ hD₁_cont⟩
  have hlin_c1 : ContDiff ℝ 1
      (fun w : EuclideanSpace ℝ (Fin K × Fin d) ↦ (innerSL ℝ (A w)).comp A) :=
    (compA.comp ((InnerProductSpace.toDual ℝ _).toContinuousLinearMap.comp A)).contDiff
  have hZ1_c1 : ContDiff ℝ 1 (couplingNormConst (K := K) x ρ δ) :=
    contDiff_one_iff_fderiv.mpr ⟨hdiff1, hfderiv_eq ▸
      hL₁_c1.continuous.sub ((continuous_const.mul hdiff1.continuous).smul hlin_c1.continuous)⟩
  have hL₂_c1 : ContDiff ℝ 1 L₂ := (contDiff_const.mul hZ1_c1).smul hlin_c1
  exact ⟨by simp, hL₁_c1.sub hL₂_c1⟩

theorem contDiff_logCouplingNormConst {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ContDiff ℝ 2 (logCouplingNormConst (K := K) x ρ δ) :=
  (contDiff_couplingNormConst (K := K) x hρ δ).log fun w ↦
    (couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1 w).ne'

/-- Exact second directional derivative of `Z(w) = log P(ξ ∈ B | w)` (`eqs. 920--921`). -/
theorem fderiv_fderiv_logCouplingNormConst_apply {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u =
      -ρ ^ 2 * dirNoiseVar x ρ u +
        ρ ^ 2 * ((∫ ξ in constraintSetB x ρ δ,
            ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ) /
            couplingNormConst x ρ δ w -
          ((∫ ξ in constraintSetB x ρ δ,
            ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ * forwardGaussianDensity x ρ w ξ) /
            couplingNormConst x ρ δ w) ^ 2) := by
  let A := dataLinearMap (K := K) x
  let μB : Measure (EuclideanSpace ℝ (Fin N × Fin K)) := volume.restrict (constraintSetB (K :=
    K) x ρ δ)
  let γ : ℝ → EuclideanSpace ℝ (Fin K × Fin d) := fun t ↦ w + t • u
  have hγ_d (t : ℝ) : HasDerivAt γ u t := by
    convert ((hasDerivAt_id t).smul_const u).const_add w using 1
    · ext s; simp [γ]
    · exact (one_smul ℝ u).symm
  have hZ_c2 := contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1
  have hd_left : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (logCouplingNormConst x ρ δ) (γ t) u)
      (fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u) 0 := by
    have hw0 : γ 0 = w := by simp [γ]
    have hγ0 : HasDerivAt γ u (0 : ℝ) := by simpa [γ] using hγ_d 0
    have hd_w : HasFDerivAt (fun y ↦ fderiv ℝ (logCouplingNormConst x ρ δ) y u)
        ((fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w).flip u) (γ 0) := by
      rw [hw0]; exact hZ_c2.contDiffAt.hasFDerivAt_fderiv_apply le_rfl u
    change HasDerivAt ((fun y ↦ fderiv ℝ (logCouplingNormConst x ρ δ) y u) ∘ γ)
      (fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u) 0
    simpa only [ContinuousLinearMap.flip_apply, γ, zero_smul, add_zero] using
      hd_w.comp_hasDerivAt (0 : ℝ) hγ0
  let G₁ : ℝ → ℝ := fun t ↦
    ∫ ξ in constraintSetB x ρ δ, ρ * ⟪A u, ξ - A (γ t)⟫ * forwardGaussianDensity x ρ (γ t) ξ
  let G₂ : ℝ → ℝ := fun t ↦ couplingNormConst x ρ δ (γ t)
  have heq_quot : (fun t : ℝ ↦ fderiv ℝ (logCouplingNormConst x ρ δ) (γ t) u) =
      fun t ↦ G₁ t / G₂ t :=
    funext fun t ↦ fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1 (γ t) u
  have hG₂_deriv : HasDerivAt G₂ (G₁ 0) 0 := by
    have hw0 : γ 0 = w := by simp [γ]
    have hγ0 : HasDerivAt γ u (0 : ℝ) := by simpa [γ] using hγ_d 0
    have hd_c : HasFDerivAt (couplingNormConst (K := K) x ρ δ)
        (∫ ξ in constraintSetB x ρ δ,
          (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A)) (γ 0) := by
      rw [hw0]; exact hasFDerivAt_couplingNormConst (K := K) x hρ δ w
    have h1 := hd_c.comp_hasDerivAt (0 : ℝ) hγ0
    have hval : (∫ ξ in constraintSetB x ρ δ,
        (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A)) u = G₁ 0 := by
      have heq_int : (∫ ξ in constraintSetB x ρ δ,
          (ρ * forwardGaussianDensity x ρ w ξ) • ((innerSL ℝ (ξ - A w)).comp A)) u =
          fderiv ℝ (couplingNormConst (K := K) x ρ δ) w u := by
        rw [(hasFDerivAt_couplingNormConst (K := K) x hρ δ w).fderiv]
      have hlog_eq : fderiv ℝ (logCouplingNormConst (K := K) x ρ δ) w u =
          G₁ 0 / couplingNormConst (K := K) x ρ δ w := by
        simpa only [G₁, γ, A, zero_smul, add_zero] using
          fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1 w u
      have hZ_pos := couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1 w
      have hlog_d : fderiv ℝ (logCouplingNormConst (K := K) x ρ δ) w u =
          fderiv ℝ (couplingNormConst (K := K) x ρ δ) w u / couplingNormConst (K := K) x ρ δ w := by
        have hd_log : HasFDerivAt (logCouplingNormConst (K := K) x ρ δ)
            ((couplingNormConst (K := K) x ρ δ w)⁻¹ •
              fderiv ℝ (couplingNormConst (K := K) x ρ δ) w) w := by
          rw [(hasFDerivAt_couplingNormConst (K := K) x hρ δ w).fderiv]
          exact (hasFDerivAt_couplingNormConst (K := K) x hρ δ w).log hZ_pos.ne'
        rw [hd_log.fderiv, smul_apply, smul_eq_mul, inv_mul_eq_div]
      rw [heq_int]
      exact (div_left_inj₀ hZ_pos.ne').mp (hlog_d.symm.trans hlog_eq)
    change HasDerivAt (couplingNormConst (K := K) x ρ δ ∘ γ) (G₁ 0) 0
    simpa only [G₂, γ, zero_smul, add_zero, hval] using h1
  let G₁' : ℝ := ∫ ξ in constraintSetB x ρ δ,
    (-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A w⟫ ^ 2) * forwardGaussianDensity x ρ w ξ
  have hG₁_deriv : HasDerivAt G₁ G₁' 0 := by
    let F : ℝ → EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun t ξ ↦ ρ * ⟪A u, ξ - A (γ t)⟫ * forwardGaussianDensity x ρ (γ t) ξ
    let F' : ℝ → EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun t ξ ↦ (-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A (γ t)⟫ ^ 2) *
        forwardGaussianDensity x ρ (γ t) ξ
    let R : ℝ := ‖w‖ + ‖u‖
    let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
      Real.exp ((ρ / 2) * (‖A‖ * R) ^ 2)
    let bound : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ξ ↦ (ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ +
        ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖ξ‖ + ‖A‖ * R) ^ 2) *
        Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)
    have hbound_int : Integrable bound μB := by
      refine Integrable.restrict ?_
      have h0 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
        (ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ + ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖A‖ * R) ^ 2)
      have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
        (2 * ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖A‖ * R))
      have h2 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 2).const_mul
        (ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀)
      convert (h0.add h1).add h2 using 1
      ext ξ; simp [bound]; ring
    have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μB := by
      have hc : Continuous fun ξ ↦ F t ξ :=
        (continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const))).mul
          (continuous_forwardGaussianDensity_right x hρ (γ t))
      exact hc.aestronglyMeasurable.restrict
    have hF'_meas : AEStronglyMeasurable (F' 0) μB := by
      have hc : Continuous fun ξ ↦ F' 0 ξ :=
        (continuous_const.add (continuous_const.mul
          ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2))).mul
          (continuous_forwardGaussianDensity_right x hρ (γ 0))
      exact hc.aestronglyMeasurable.restrict
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := μB)
      (bound := bound) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall hF_meas)
      (?_) hF'_meas
      (ae_of_all _ fun ξ t ht ↦ ?_)
      hbound_int
      (ae_of_all _ fun ξ t _ ↦ ?_)).2
    · simpa [G₁, G₁', F, F', γ] using hres
    · refine Integrable.restrict ?_
      have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
        (ρ * ‖A‖ * ‖u‖ * C₀)
      have h0 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
        (ρ * ‖A‖ * ‖u‖ * C₀ * (‖A‖ * R))
      have hmeas0 : AEStronglyMeasurable (F 0) volume := by
        have hc : Continuous fun ξ ↦ F 0 ξ :=
          (continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const))).mul
            (continuous_forwardGaussianDensity_right x hρ (γ 0))
        exact hc.aestronglyMeasurable
      refine (h1.add h0).mono' hmeas0 (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ.le,
        abs_of_nonneg (forwardGaussianDensity_nonneg x ρ (γ 0) ξ)]
      have hγ0_le : ‖γ 0‖ ≤ R := by simp [γ, R, norm_nonneg u]
      have hlin : |⟪A u, ξ - A (γ 0)⟫| ≤ ‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * R) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (A.le_opNorm u)
          ((norm_sub_le _ _).trans (add_le_add_right ((A.le_opNorm (γ 0)).trans
            (mul_le_mul_of_nonneg_left hγ0_le (norm_nonneg _))) _))
          (norm_nonneg _) (by positivity))
      have hdens := forwardGaussianDensity_le_ball_dom x hρ R hγ0_le ξ
      calc ρ * |⟪A u, ξ - A (γ 0)⟫| * forwardGaussianDensity x ρ (γ 0) ξ
          ≤ ρ * (‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * R)) * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin hρ.le) hdens
              (forwardGaussianDensity_nonneg _ _ _ _) (by positivity)
        _ = _ := by simp [C₀]; ring
    · have hγ_le : ‖γ t‖ ≤ R := by
        have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht : |t| < 1).le
        calc ‖w + t • u‖ ≤ ‖w‖ + ‖t • u‖ := norm_add_le _ _
          _ = ‖w‖ + |t| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖w‖ + 1 * ‖u‖ := by gcongr
          _ = R := by simp [R]
      have hdens := forwardGaussianDensity_le_ball_dom x hρ R hγ_le ξ
      have hdens_nn := forwardGaussianDensity_nonneg x ρ (γ t) ξ
      have hlin : |⟪A u, ξ - A (γ t)⟫| ≤ ‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * R) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (A.le_opNorm u)
          ((norm_sub_le _ _).trans (add_le_add_right ((A.le_opNorm (γ t)).trans
            (mul_le_mul_of_nonneg_left hγ_le (norm_nonneg _))) _)) (norm_nonneg _) (by positivity))
      have hAu_sq : |⟪A u, A u⟫| ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm u)).trans_eq (by ring)
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdens_nn]
      have habs_coeff : |-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A (γ t)⟫ ^ 2| ≤
          ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 + ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * (‖ξ‖ + ‖A‖ * R) ^ 2 := by
        calc |-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A (γ t)⟫ ^ 2|
            ≤ |-ρ * ⟪A u, A u⟫| + |ρ ^ 2 * ⟪A u, ξ - A (γ t)⟫ ^ 2| := abs_add_le _ _
          _ = ρ * |⟪A u, A u⟫| + ρ ^ 2 * |⟪A u, ξ - A (γ t)⟫| ^ 2 := by
              rw [abs_mul, abs_neg, abs_of_nonneg hρ.le, abs_mul,
                abs_of_nonneg (sq_nonneg ρ), abs_pow]
          _ ≤ ρ * (‖A‖ ^ 2 * ‖u‖ ^ 2) + ρ ^ 2 * (‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * R)) ^ 2 := by gcongr
          _ = ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 + ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * (‖ξ‖ + ‖A‖ * R) ^ 2 := by ring
      calc |-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A (γ t)⟫ ^ 2| * forwardGaussianDensity x ρ (γ t) ξ
          ≤ (ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 + ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * (‖ξ‖ + ‖A‖ * R) ^ 2) *
              (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) := by gcongr
        _ = (ρ * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ +
              ρ ^ 2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖ξ‖ + ‖A‖ * R) ^ 2) *
              Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by ring
    · have hd_dens : HasDerivAt (fun s : ℝ ↦ forwardGaussianDensity x ρ (γ s) ξ)
          ((ρ * ⟪A u, ξ - A (γ t)⟫) * forwardGaussianDensity x ρ (γ t) ξ) t := by
        have hcomp := (hasFDerivAt_forwardGaussianDensity_left x hρ (γ t) ξ).comp_hasDerivAt t
          (hγ_d t)
        refine hcomp.congr_deriv ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_comm (ξ - A (γ t))]
        ring
      have hd_lin : HasDerivAt (fun s : ℝ ↦ ρ * ⟪A u, ξ - A (γ s)⟫) (-ρ * ⟪A u, A u⟫) t := by
        have heq : (fun s : ℝ ↦ ρ * ⟪A u, ξ - A (γ s)⟫) =
            fun s ↦ ρ * ⟪A u, ξ - A w⟫ + (-ρ * ⟪A u, A u⟫) * s := by
          ext s; simp only [γ, map_add, map_smul, sub_add_eq_sub_sub, inner_sub_right,
            inner_smul_right]; ring
        rw [heq]
        convert ((hasDerivAt_id t).const_mul (-ρ * ⟪A u, A u⟫)).const_add (ρ *
          ⟪A u, ξ - A w⟫) using 1
        · ext s; simp
        · ring
      convert (hd_lin.mul hd_dens) using 1
      dsimp only [F']; ring
  have hG₂_pos : G₂ 0 ≠ 0 := by
    simpa [G₂, γ] using (couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1 w).ne'
  rw [heq_quot] at hd_left
  have hquot := hd_left.unique (hG₁_deriv.div hG₂_deriv hG₂_pos)
  rw [hquot]
  have hint_sq : Integrable (fun ξ ↦
      ⟪A u, ξ - A w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ) μB := by
    let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
      Real.exp ((ρ / 2) * (‖A‖ * ‖w‖) ^ 2)
    have hC₀ : 0 ≤ C₀ := by positivity
    have hmeas_sq : AEStronglyMeasurable
        (fun ξ ↦ ⟪A u, ξ - A w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ) μB :=
      (((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).mul
        (continuous_forwardGaussianDensity_right x hρ w)).aestronglyMeasurable.restrict
    refine (((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 2).const_mul
      (‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀)).add
      (((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
        (2 * ‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖A‖ * ‖w‖))).add
        ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
          (‖A‖ ^ 2 * ‖u‖ ^ 2 * C₀ * (‖A‖ * ‖w‖) ^ 2)))).integrableOn.mono'
      hmeas_sq (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (forwardGaussianDensity_nonneg x ρ w ξ))]
    have hlin : |⟪A u, ξ - A w⟫| ≤ ‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * ‖w‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (A.le_opNorm u)
        ((norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm w) _))
        (norm_nonneg _) (by positivity))
    have hdens := forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ
    calc ⟪A u, ξ - A w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ
        = |⟪A u, ξ - A w⟫| ^ 2 * forwardGaussianDensity x ρ w ξ := by rw [sq_abs]
      _ ≤ (‖A‖ * ‖u‖ * (‖ξ‖ + ‖A‖ * ‖w‖)) ^ 2 * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) :=
          mul_le_mul ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlin) hdens
            (forwardGaussianDensity_nonneg _ _ _ _) (by positivity)
      _ = _ := by simp only [Pi.add_apply, C₀, pow_zero, one_mul]; ring
  have hint_dens : Integrable (fun ξ ↦ forwardGaussianDensity x ρ w ξ) μB := by
    let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
      Real.exp ((ρ / 2) * (‖A‖ * ‖w‖) ^ 2)
    refine ((integrable_norm_rpow_mul_exp_neg_sq (N := N) (K :=
      K) hρ 0).const_mul C₀).integrableOn.mono'
      (continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable.restrict
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (forwardGaussianDensity_nonneg x ρ w ξ)]
    simpa only [pow_zero, one_mul] using forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ
  have hG₁'_eq : G₁' = (-ρ * ⟪A u, A u⟫) * couplingNormConst x ρ δ w +
      ρ ^ 2 * ∫ ξ in constraintSetB x ρ δ, ⟪A u, ξ - A w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ := by
    dsimp only [G₁']
    have hsplit : (fun ξ ↦ (-ρ * ⟪A u, A u⟫ + ρ ^ 2 * ⟪A u, ξ - A w⟫ ^ 2) *
        forwardGaussianDensity x ρ w ξ) =
        fun ξ ↦ (-ρ * ⟪A u, A u⟫) * forwardGaussianDensity x ρ w ξ +
          ρ ^ 2 * (⟪A u, ξ - A w⟫ ^ 2 * forwardGaussianDensity x ρ w ξ) := by
      ext ξ; ring
    rw [hsplit, integral_add (hint_dens.const_mul _) (hint_sq.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have hG₁_0 : G₁ 0 = ρ * ∫ ξ in constraintSetB x ρ δ,
      ⟪A u, ξ - A w⟫ * forwardGaussianDensity x ρ w ξ := by
    dsimp only [G₁, γ]
    simp only [zero_smul, add_zero, mul_assoc, integral_const_mul]
  have hG₂_0 : G₂ 0 = couplingNormConst x ρ δ w := by simp [G₂, γ]
  rw [hG₁'_eq, hG₁_0, hG₂_0, dirNoiseVar_eq_norm_sq_div, ← real_inner_self_eq_norm_sq]
  have hZ_ne : couplingNormConst x ρ δ w ≠ 0 := by simpa [G₂, γ] using hG₂_pos
  field_simp [hρ.ne', hZ_ne]
  ring


end Papers.arxiv_2411_17667

end
