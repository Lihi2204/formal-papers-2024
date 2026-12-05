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

public import Papers.arxiv_2411_17667.MarginalHessianLine
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Score and Gradient of the Constrained Marginal Density (Lemma 3 & Corollary 1)

Formalizes the Fréchet gradient, score `∇ log p*(ξ) = -ρ ξ + ρ X E_{p*}[w | ξ]`, and coordinate
partial derivatives on `interior B` in Section 4.3 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 509--565).

## Main declarations

- `Papers.«arxiv-2411.17667».hasGradientAt_log_constrainedMarginalDensity`,
  `Papers.«arxiv-2411.17667».gradient_log_constrainedMarginalDensity`,
  `Papers.«arxiv-2411.17667».fderiv_log_constrainedMarginalDensity_apply`,
  `Papers.«arxiv-2411.17667».fderiv_log_constrainedMarginalDensity_single`:
  **Lemma 3 (`eq. 518`)** and **Corollary 1 (`\label{score_cor}`, eq. 560)**.

## Source correspondence

- Section 4.3, Lemma 3 (`eq. 518`) and Corollary 1 (`\label{score_cor}`, eq. 560).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

private lemma continuous_marginalTiltPot {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Continuous (marginalTiltPot x y c ψ β ρ δ) := by
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  have heq : marginalTiltPot x y c ψ β ρ δ = fun w ↦
      (-β * sqLoss x y c ψ w - (ρ / 2) * ‖dataLinearMap x w‖ ^ 2) -
        logCouplingNormConst x ρ δ w := by
    ext w; exact marginalTiltPot_def x y c ψ β ρ δ w
  rw [heq]
  have h1 : Continuous fun w ↦ -β * sqLoss x y c ψ w :=
    continuous_const.mul (continuous_sqLoss x y c hψ)
  have h2 : Continuous fun w ↦ (ρ / 2) * ‖dataLinearMap (K := K) x w‖ ^ 2 :=
    continuous_const.mul ((dataLinearMap (K := K) x).continuous.norm.pow 2)
  exact (h1.sub h2).sub hZ_cont

private lemma exists_bounds_marginalTiltPot_dataLinearMap {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ M_h M_A : ℝ, 0 ≤ M_A ∧
      (∀ w ∈ productL1Ball K d, marginalTiltPot x y c ψ β ρ δ w ≤ M_h) ∧
      (∀ w ∈ productL1Ball K d, ‖dataLinearMap (K := K) x w‖ ≤ M_A) := by
  have hh_cont := continuous_marginalTiltPot hN hK h₁ x y c hψ β hρ hδ0 hδ1
  obtain ⟨M_h, hM_h⟩ :=
    (isCompact_productL1Ball K d).exists_bound_of_continuousOn hh_cont.continuousOn
  obtain ⟨M_A, hM_A⟩ :=
    (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (dataLinearMap (K := K) x).continuous.continuousOn
  have hM_A_nn : 0 ≤ M_A := (norm_nonneg _).trans (hM_A 0 (zero_mem_productL1Ball K d))
  exact ⟨M_h, M_A, hM_A_nn,
    fun w hw ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_h w hw),
    fun w hw ↦ hM_A w hw⟩

theorem hasFDerivAt_marginalExp_derivs {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    let A := dataLinearMap (K := K) x
    let P := continuousPriorMeasure K d
    let h := marginalTiltPot x y c ψ β ρ δ
    let φ : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ζ ↦ ∫ w, Real.exp (h w + ρ * ⟪ζ, A w⟫) ∂P
    let D₁ : EuclideanSpace ℝ (Fin N × Fin K) →
        EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ :=
      fun ζ ↦ ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) ∂P
    let D₂ : EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ]
        (EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) :=
      ∫ w, ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)).smulRight
        (innerSL ℝ (A w)) ∂P
    0 < φ ξ ∧
      HasFDerivAt φ (D₁ ξ) ξ ∧
      HasFDerivAt D₁ D₂ ξ ∧
      Integrable (fun w ↦ (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)) P := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  let h := marginalTiltPot x y c ψ β ρ δ
  have := isProbabilityMeasure_continuousPriorMeasure K d
  have hh_cont := continuous_marginalTiltPot hN hK h₁ x y c hψ β hρ hδ0 hδ1
  obtain ⟨M_h, M_A, hM_A_nn, hM_h, hM_A⟩ :=
    exists_bounds_marginalTiltPot_dataLinearMap hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have h_ae : ∀ᵐ w ∂P, w ∈ productL1Ball K d := ae_mem_productL1Ball_continuousPriorMeasure K d
  let B_c : ℝ := Real.exp (M_h + ρ * (‖ξ‖ + 1) * M_A)
  have h_bound {ζ : EuclideanSpace ℝ (Fin N × Fin K)} (hζ : ‖ζ‖ ≤ ‖ξ‖ + 1)
      {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
      Real.exp (h w + ρ * ⟪ζ, A w⟫) ≤ B_c := by
    refine Real.exp_le_exp.mpr ?_
    have hh_le : h w ≤ M_h := hM_h w hw
    have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
    have hlin : ⟪ζ, A w⟫ ≤ (‖ξ‖ + 1) * M_A :=
      (real_inner_le_norm _ _).trans (mul_le_mul hζ hA_le (norm_nonneg _) (by positivity))
    nlinarith
  have hball_le {ζ : EuclideanSpace ℝ (Fin N × Fin K)} (hζ : ζ ∈ Metric.ball ξ 1) :
      ‖ζ‖ ≤ ‖ξ‖ + 1 := by
    have hd : dist ζ ξ < 1 := Metric.mem_ball.mp hζ
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le ζ ξ]
  have hint0 (ζ : EuclideanSpace ℝ (Fin N × Fin K)) (hζ : ‖ζ‖ ≤ ‖ξ‖ + 1) :
      Integrable (fun w ↦ Real.exp (h w + ρ * ⟪ζ, A w⟫)) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (hh_cont.add (continuous_const.mul
        ((innerSL ℝ ζ).continuous.comp A.continuous)))).aestronglyMeasurable B_c ?_
    filter_upwards [h_ae] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h_bound hζ hw
  have hφ_pos : 0 < ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P :=
    integral_exp_pos (hint0 ξ (by linarith))
  have hd_exp (w : EuclideanSpace ℝ (Fin K × Fin d))
      (ζ : EuclideanSpace ℝ (Fin N × Fin K)) :
      HasFDerivAt (fun v ↦ Real.exp (h w + ρ * ⟪v, A w⟫))
        ((ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w)) ζ := by
    have heq : (fun v ↦ h w + ρ * ⟪v, A w⟫) = fun v ↦ h w + ρ * (innerSL ℝ (A w)) v := by
      ext v; rw [innerSL_apply_apply, real_inner_comm]
    have hd_aff : HasFDerivAt (fun v ↦ h w + ρ * ⟪v, A w⟫) (ρ • innerSL ℝ (A w)) ζ := by
      rw [heq]; exact ((innerSL ℝ (A w)).hasFDerivAt.const_mul ρ).const_add (h w)
    refine hd_aff.exp.congr_fderiv ?_
    ext u; simp [smul_smul, mul_comm]
  have h_int1 : Integrable (fun w ↦ (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)) P := by
    refine Integrable.of_bound ?_ (ρ * B_c * M_A) ?_
    · have hcont : Continuous fun w ↦ (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) :=
        (continuous_const.mul (Real.continuous_exp.comp (hh_cont.add
          (continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous))))).smul
          ((InnerProductSpace.toDual ℝ _).continuous.comp A.continuous)
      exact hcont.aestronglyMeasurable
    · filter_upwards [h_ae] with w hw
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (Real.exp_pos _).le), innerSL_apply_norm]
      have hbw := h_bound (by linarith) hw
      have hAw := hM_A w hw
      gcongr
  have hD1 : HasFDerivAt (fun ζ ↦ ∫ w, Real.exp (h w + ρ * ⟪ζ, A w⟫) ∂P)
      (∫ w, (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) ∂P) ξ := by
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun ζ w ↦ Real.exp (h w + ρ * ⟪ζ, A w⟫))
      (F' := fun ζ w ↦ (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w))
      (μ := P) (bound := fun _ ↦ ρ * B_c * M_A) (Metric.ball_mem_nhds ξ zero_lt_one)
      (Filter.Eventually.of_forall fun ζ ↦ (Real.continuous_exp.comp (hh_cont.add
        (continuous_const.mul ((innerSL ℝ ζ).continuous.comp
          A.continuous)))).aestronglyMeasurable)
      (hint0 ξ (by linarith)) h_int1.aestronglyMeasurable ?_ (integrable_const _)
      (ae_of_all _ fun w ζ _ ↦ hd_exp w ζ))
    filter_upwards [h_ae] with w hw ζ hζ
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (Real.exp_pos _).le), innerSL_apply_norm]
    have hbw := h_bound (hball_le hζ) hw
    have hAw := hM_A w hw
    gcongr
  have hnorm_smulR (f g : EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) :
      ‖f.smulRight g‖ ≤ ‖f‖ * ‖g‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun u ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right (f.le_opNorm u) (norm_nonneg g)).trans_eq (by ring)
  have hbilin_smulR : IsBoundedBilinearMap ℝ
      (fun p : (EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) ×
        (EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    { add_left := fun f₁ f₂ g ↦ by ext u v; simp [add_smul]
      smul_left := fun c f g ↦ by ext u v; simp [smul_smul]
      add_right := fun f g₁ g₂ ↦ by ext u v; simp [smul_add]
      smul_right := fun c f g ↦ by ext u v; simp [smul_smul, mul_comm]
      bound := ⟨1, zero_lt_one, fun f g ↦ by rw [one_mul]; exact hnorm_smulR f g⟩ }
  have h_meas2 : AEStronglyMeasurable (fun w ↦
      ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)).smulRight
        (innerSL ℝ (A w))) P := by
    have hc1 : Continuous fun w ↦
        (ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) :=
      (continuous_const.mul (Real.continuous_exp.comp (hh_cont.add
        (continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous))))).smul
        ((InnerProductSpace.toDual ℝ _).continuous.comp A.continuous)
    have hc2 : Continuous fun w ↦ innerSL ℝ (A w) :=
      (InnerProductSpace.toDual ℝ _).continuous.comp A.continuous
    exact (hbilin_smulR.continuous.comp (hc1.prodMk hc2)).aestronglyMeasurable
  have hD2 : HasFDerivAt
      (fun ζ ↦ ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) ∂P)
      (∫ w, ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)).smulRight
        (innerSL ℝ (A w)) ∂P) ξ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun ζ w ↦ (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w))
      (F' := fun ζ w ↦ ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w)).smulRight
        (innerSL ℝ (A w)))
      (μ := P) (bound := fun _ ↦ ρ ^ 2 * B_c * M_A ^ 2) (Metric.ball_mem_nhds ξ zero_lt_one)
      (Filter.Eventually.of_forall fun ζ ↦ by
        have hcont : Continuous fun w ↦ (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) :=
          (continuous_const.mul (Real.continuous_exp.comp (hh_cont.add
            (continuous_const.mul ((innerSL ℝ ζ).continuous.comp A.continuous))))).smul
            ((InnerProductSpace.toDual ℝ _).continuous.comp A.continuous)
        exact hcont.aestronglyMeasurable)
      h_int1 h_meas2
      (by
        filter_upwards [h_ae] with w hw ζ hζ
        refine (hnorm_smulR _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ρ) (Real.exp_pos _).le),
          innerSL_apply_norm]
        have hbw := h_bound (hball_le hζ) hw
        have hAw := hM_A w hw
        exact (by gcongr : ρ ^ 2 * Real.exp (h w + ρ * ⟪ζ, A w⟫) * ‖A w‖ * ‖A w‖ ≤
          ρ ^ 2 * B_c * M_A * M_A).trans_eq (by ring))
      (integrable_const _)
      (ae_of_all _ fun w ζ _ ↦ by
        refine (((1 : ℝ →L[ℝ] ℝ).smulRight (innerSL ℝ (A w))).hasFDerivAt.comp ζ
          ((hd_exp w ζ).const_mul ρ)).congr_fderiv ?_
        ext u₁ u₂
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, smul_apply, smul_eq_mul]
        ring)
  exact ⟨hφ_pos, hD1, hD2, h_int1⟩

theorem fderiv_marginalExp_D2_apply {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin K)) :
    (∫ w, ((ρ ^ 2 * Real.exp (marginalTiltPot x y c ψ β ρ δ w +
      ρ * ⟪ξ, dataLinearMap (K := K) x w⟫)) • innerSL ℝ (dataLinearMap (K := K) x w)).smulRight
        (innerSL ℝ (dataLinearMap (K := K) x w)) ∂continuousPriorMeasure K d) u₁ u₂ =
      ρ ^ 2 * ∫ w, Real.exp (marginalTiltPot x y c ψ β ρ δ w +
        ρ * ⟪ξ, dataLinearMap (K := K) x w⟫) * ⟪u₁, dataLinearMap (K := K) x w⟫ *
          ⟪u₂, dataLinearMap (K := K) x w⟫ ∂continuousPriorMeasure K d := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  let h := marginalTiltPot x y c ψ β ρ δ
  let D₁ : EuclideanSpace ℝ (Fin N × Fin K) →
      EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ :=
    fun ζ ↦ ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) ∂P
  let D₂ : EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ]
      (EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ) :=
    ∫ w, ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)).smulRight
      (innerSL ℝ (A w)) ∂P
  have := isProbabilityMeasure_continuousPriorMeasure K d
  obtain ⟨_, _, hD2, _⟩ := hasFDerivAt_marginalExp_derivs hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  have hD2_u2 : HasFDerivAt (fun ζ ↦ D₁ ζ u₂)
      ((ContinuousLinearMap.apply ℝ ℝ u₂).comp D₂) ξ :=
    (ContinuousLinearMap.apply ℝ ℝ u₂).hasFDerivAt.comp ξ hD2
  have hD1_eq (ζ : EuclideanSpace ℝ (Fin N × Fin K)) :
      D₁ ζ u₂ = ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) * ⟪u₂, A w⟫ ∂P := by
    have h_int1ζ := (hasFDerivAt_marginalExp_derivs hN hK h₁ x y c hψ β hρ hδ0 hδ1 ζ).2.2.2
    dsimp only [D₁]
    rw [ContinuousLinearMap.integral_apply h_int1ζ u₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [h, A]
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (dataLinearMap (K := K) x w) u₂]
  have hh_cont := continuous_marginalTiltPot hN hK h₁ x y c hψ β hρ hδ0 hδ1
  obtain ⟨M_h, M_A, hM_A_nn, hM_h, hM_A⟩ :=
    exists_bounds_marginalTiltPot_dataLinearMap hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have h_ae : ∀ᵐ w ∂P, w ∈ productL1Ball K d := ae_mem_productL1Ball_continuousPriorMeasure K d
  let B_c : ℝ := Real.exp (M_h + ρ * (‖ξ‖ + 1) * M_A)
  have h_bound {ζ : EuclideanSpace ℝ (Fin N × Fin K)} (hζ : ‖ζ‖ ≤ ‖ξ‖ + 1)
      {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
      Real.exp (h w + ρ * ⟪ζ, A w⟫) ≤ B_c := by
    refine Real.exp_le_exp.mpr ?_
    have hh_le : h w ≤ M_h := hM_h w hw
    have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
    have hlin : ⟪ζ, A w⟫ ≤ (‖ξ‖ + 1) * M_A :=
      (real_inner_le_norm _ _).trans (mul_le_mul hζ hA_le (norm_nonneg _) (by positivity))
    nlinarith
  have hint_scal : Integrable (fun w ↦ (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) * ⟪u₂, A w⟫) P := by
    refine Integrable.of_bound ?_ (ρ * B_c * (‖u₂‖ * M_A)) ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp (hh_cont.add
        (continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous))))).mul
        ((innerSL ℝ u₂).continuous.comp A.continuous)).aestronglyMeasurable
    · filter_upwards [h_ae] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hρ.le (Real.exp_pos _).le)]
      have hbw := h_bound (by linarith) hw
      have hlin : |⟪u₂, A w⟫| ≤ ‖u₂‖ * M_A :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_A w hw) (norm_nonneg _))
      gcongr
  have hint_grad : Integrable (fun w ↦
      (ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪u₂, A w⟫) • innerSL ℝ (A w)) P := by
    refine Integrable.of_bound ?_ (ρ ^ 2 * B_c * (‖u₂‖ * M_A) * M_A) ?_
    · exact (((continuous_const.mul (Real.continuous_exp.comp (hh_cont.add
        (continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous))))).mul
        ((innerSL ℝ u₂).continuous.comp A.continuous)).smul
        ((InnerProductSpace.toDual ℝ _).continuous.comp A.continuous)).aestronglyMeasurable
    · filter_upwards [h_ae] with w hw
      rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg ρ) (Real.exp_pos _).le)]
      have hbw := h_bound (by linarith) hw
      have hAw := hM_A w hw
      have hlin : |⟪u₂, A w⟫| ≤ ‖u₂‖ * M_A :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAw (norm_nonneg _))
      gcongr
  have hD2_u2' : HasFDerivAt (fun ζ ↦ D₁ ζ u₂)
      (∫ w, (ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪u₂, A w⟫) • innerSL ℝ (A w) ∂P) ξ := by
    simp_rw [hD1_eq]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun ζ w ↦ (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) * ⟪u₂, A w⟫)
      (F' := fun ζ w ↦ (ρ ^ 2 * Real.exp (h w + ρ * ⟪ζ, A w⟫) * ⟪u₂, A w⟫) • innerSL ℝ (A w))
      (μ := P) (bound := fun _ ↦ ρ ^ 2 * B_c * (‖u₂‖ * M_A) * M_A)
      (Metric.ball_mem_nhds ξ zero_lt_one)
      (Filter.Eventually.of_forall fun ζ ↦ ((continuous_const.mul (Real.continuous_exp.comp
        (hh_cont.add (continuous_const.mul ((innerSL ℝ ζ).continuous.comp
          A.continuous))))).mul ((innerSL ℝ u₂).continuous.comp
            A.continuous)).aestronglyMeasurable)
      hint_scal hint_grad.aestronglyMeasurable
      (by
        filter_upwards [h_ae] with w hw ζ hζ
        have hball : ‖ζ‖ ≤ ‖ξ‖ + 1 := by
          have hd : dist ζ ξ < 1 := Metric.mem_ball.mp hζ
          rw [dist_eq_norm] at hd
          linarith [norm_sub_norm_le ζ ξ]
        rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (sq_nonneg ρ) (Real.exp_pos _).le)]
        have hbw := h_bound hball hw
        have hAw := hM_A w hw
        have hlin : |⟪u₂, A w⟫| ≤ ‖u₂‖ * M_A :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAw (norm_nonneg _))
        gcongr)
      (integrable_const _)
      (ae_of_all _ fun w ζ _ ↦ by
        have heq : (fun v ↦ h w + ρ * ⟪v, A w⟫) = fun v ↦ h w + ρ * (innerSL ℝ (A w)) v := by
          ext v; rw [innerSL_apply_apply, real_inner_comm]
        have hd_aff : HasFDerivAt (fun v ↦ h w + ρ * ⟪v, A w⟫) (ρ • innerSL ℝ (A w)) ζ := by
          rw [heq]; exact ((innerSL ℝ (A w)).hasFDerivAt.const_mul ρ).const_add (h w)
        refine ((hd_aff.exp.const_mul ρ).mul_const ⟪u₂, A w⟫).congr_fderiv ?_
        ext v
        simp only [smul_apply, smul_eq_mul]
        ring)
  have h_eq_clm := hD2_u2.unique hD2_u2'
  have h_eval := congr_arg (fun T : EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ ↦ T u₁) h_eq_clm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h_eval
  dsimp only [D₂, h, A, P] at h_eval
  rw [h_eval, ContinuousLinearMap.integral_apply hint_grad u₁, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [h, A]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm (dataLinearMap (K := K) x w) u₁]
  ring

theorem isProbabilityMeasure_constrainedReverseMeasure {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    IsProbabilityMeasure (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  let h := marginalTiltPot x y c ψ β ρ δ
  have := isProbabilityMeasure_continuousPriorMeasure K d
  have hh_cont := continuous_marginalTiltPot hN hK h₁ x y c hψ β hρ hδ0 hδ1
  obtain ⟨M_h, M_A, _, hM_h, hM_A⟩ :=
    exists_bounds_marginalTiltPot_dataLinearMap hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have h1_int : Integrable (fun w ↦ Real.exp (h w + ρ * ⟪ξ, A w⟫)) P := by
    refine Integrable.of_bound (Real.continuous_exp.comp (hh_cont.add
      (continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous)))).aestronglyMeasurable
      (Real.exp (M_h + ρ * ‖ξ‖ * M_A)) ?_
    filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hh_le : h w ≤ M_h := hM_h w hw
    have hlin : ⟪ξ, A w⟫ ≤ ‖ξ‖ * M_A :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_A w hw) (norm_nonneg _))
    nlinarith
  rw [constrainedReverseMeasure_eq_tilted_marginal x y c hψ β ρ δ ξ]
  exact isProbabilityMeasure_tilted h1_int

/-- **Lemma 3 & Corollary 1 (`lines 518, 560`)**: On `ξ ∈ interior B`, the score
`∇ log p*(ξ)` equals `-ρ • ξ + ρ • X (E_{p*}[w | ξ])` as a Fréchet gradient. -/
theorem hasGradientAt_log_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ)) :
    HasGradientAt (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ)
      (-ρ • ξ + ρ • dataLinearMap x
        (∫ w, w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ)) ξ := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  let h := marginalTiltPot x y c ψ β ρ δ
  have := isProbabilityMeasure_continuousPriorMeasure K d
  obtain ⟨hφ_pos, hD1, _, h_int1⟩ :=
    hasFDerivAt_marginalExp_derivs hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  let φ_ext : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ζ ↦
    -(ρ / 2) * ‖ζ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ζ +
      (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
      Real.log (posteriorNormConst x y c ψ β)
  have hev : (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) =ᶠ[𝓝 ξ] φ_ext := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with ζ hζ
    exact log_constrainedMarginalDensity_eq hN hK h₁ x y c hψ β hρ hδ0 hδ1 (interior_subset hζ)
  have hquad : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin N × Fin K) ↦ -(ρ / 2) * ‖ζ‖ ^ 2)
      ((-ρ) • innerSL ℝ ξ) ξ := by
    refine (((hasFDerivAt_id ξ).norm_sq).const_mul (-(ρ / 2))).congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      id_eq, innerSL_apply_apply, smul_eq_mul]
    ring
  have hcgf : HasFDerivAt (marginalCGF x y c ψ β ρ δ)
      ((∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P)⁻¹ •
        ∫ w, (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) ∂P) ξ :=
    hD1.log hφ_pos.ne'
  have hext_fderiv : HasFDerivAt φ_ext
      ((-ρ) • innerSL ℝ ξ + (∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P)⁻¹ •
        ∫ w, (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) ∂P) ξ := by
    have hphi : φ_ext = fun ζ ↦
        (-(ρ / 2) * ‖ζ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ζ) +
          ((((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
            Real.log (posteriorNormConst x y c ψ β)) := by
      ext ζ; simp only [φ_ext]; ring
    rw [hphi]
    exact (hquad.add hcgf).add_const _
  have hrev_eq := constrainedReverseMeasure_eq_tilted_marginal x y c hψ β ρ δ ξ
  have h_ae_rev : ∀ᵐ w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ, w ∈ productL1Ball K d := by
    rw [hrev_eq]
    exact (tilted_absolutelyContinuous P _).ae_le
      (ae_mem_productL1Ball_continuousPriorMeasure K d)
  have hprob_rev := isProbabilityMeasure_constrainedReverseMeasure hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  have hint_id : Integrable (fun w : EuclideanSpace ℝ (Fin K × Fin d) ↦ w)
      (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable √(K : ℝ)
      (h_ae_rev.mono fun w hw ↦ norm_le_sqrt_of_mem_productL1Ball hw)
  have hint_A : Integrable A (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
    A.integrable_comp hint_id
  have hdual_eq : (-ρ) • innerSL ℝ ξ + (∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P)⁻¹ •
        ∫ w, (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) ∂P =
      InnerProductSpace.toDual ℝ _
        (-ρ • ξ + ρ • A (∫ w, w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ)) := by
    ext u
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.integral_apply h_int1 u,
      smul_eq_mul, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial, innerSL_apply_apply]
    have hid2 : (∫ w, ((ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)) u ∂P) =
        ρ * ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪A w, u⟫ ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    have hmean_eq : ⟪A (∫ w, w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ), u⟫ =
        (∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P)⁻¹ *
          ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪A w, u⟫ ∂P := by
      conv_lhs =>
        rw [← A.integral_comp_comm hint_id, real_inner_comm, ← innerSL_apply_apply,
          ← (innerSL ℝ u).integral_comp_comm hint_A, hrev_eq, integral_tilted]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only [h, A, P]
      rw [innerSL_apply_apply, smul_eq_mul]
      conv_lhs => rhs; rw [real_inner_comm]
      ring
    rw [hid2, hmean_eq]
    ring
  have hfderiv_log := (hext_fderiv.congr_of_eventuallyEq hev).congr_fderiv hdual_eq
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv_log

/-- **Lemma 3 & Corollary 1 (`\label{score_cor}`, eqs. 518, 560)**: For `ξ ∈ interior B`,
`∇ log p*(ξ) = -ρ • ξ + ρ • X (E_{p*}[w | ξ])`. -/
theorem gradient_log_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ)) :
    gradient (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) ξ =
      -ρ • ξ + ρ • dataLinearMap x (∫ w, w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
  (hasGradientAt_log_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ).gradient

/-- **Lemma 3 (`eq. 518`)**: First Fréchet derivative of `log p*(ξ)` on `interior B`
evaluated at `u`: `D (log p*)(ξ) u = -ρ ⟪ξ, u⟫ + ρ E_{p*}[⟪u, X w⟫ | ξ]`. -/
theorem fderiv_log_constrainedMarginalDensity_apply {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ))
    (u : EuclideanSpace ℝ (Fin N × Fin K)) :
    fderiv ℝ (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) ξ u =
      -ρ * ⟪ξ, u⟫ +
        ρ * ∫ w, ⟪u, dataLinearMap x w⟫ ∂constrainedReverseMeasure x y c ψ β ρ δ ξ := by
  have h1 := (deriv2_log_constrainedMarginalDensity_line hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ u).2.2.1
  have hf := (hasGradientAt_log_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
    hξ).hasFDerivAt
  have hf0 : HasFDerivAt (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ)
      (InnerProductSpace.toDual ℝ _ (-ρ • ξ + ρ • dataLinearMap x
        (∫ w, w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ))) (ξ + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hf
  have haff : HasDerivAt (fun t : ℝ ↦ ξ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add ξ
  have hline := hf0.comp_hasDerivAt 0 haff
  rw [← hf.fderiv] at hline
  exact hline.deriv.symm.trans h1

/-- **Lemma 3 & Corollary 1 (`\label{score_univariate}`, eq. 512)**: Partial derivative
`∂_{ξ_{i,k}} log p*(ξ) = -ρ ξ_{i,k} + ρ ⟪x_i, E_{p*}[w_k | ξ]⟫` for `ξ ∈ interior B`. -/
theorem fderiv_log_constrainedMarginalDensity_single {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ))
    (i : Fin N) (k : Fin K) :
    fderiv ℝ (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) ξ
        (EuclideanSpace.single (i, k) 1) =
      -ρ * ξ (i, k) +
        ρ * ⟪x i, ∫ w, neuronBlock k w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ⟫ := by
  have hgrad :=
    (hasGradientAt_log_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ).hasFDerivAt
  rw [hgrad.fderiv, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    inner_smul_left, starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, one_mul, one_mul,
    starRingEnd_apply, star_trivial]
  have h_ae_rev : ∀ᵐ w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ, w ∈ productL1Ball K d := by
    rw [constrainedReverseMeasure_eq_tilted_marginal x y c hψ β ρ δ ξ]
    exact (tilted_absolutelyContinuous (continuousPriorMeasure K d) _).ae_le
      (ae_mem_productL1Ball_continuousPriorMeasure K d)
  have hprob_rev := isProbabilityMeasure_constrainedReverseMeasure hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  have hint_id : Integrable (fun w : EuclideanSpace ℝ (Fin K × Fin d) ↦ w)
      (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable √(K : ℝ)
      (h_ae_rev.mono fun w hw ↦ norm_le_sqrt_of_mem_productL1Ball hw)
  rw [dataLinearMap_apply, ← (neuronBlock k).integral_comp_comm hint_id, real_inner_comm]
  simp only [starRingEnd_apply, star_trivial]


end Papers.arxiv_2411_17667

end
