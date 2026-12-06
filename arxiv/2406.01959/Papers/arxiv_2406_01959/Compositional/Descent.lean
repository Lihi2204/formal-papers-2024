module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Compositional.Recursion

import PaperLib.Probability.StochasticApproximation.Storm

/-!
# Compositional Ada-STORM: Combined Gradient Error and Smooth Descent Bounds

Combined weighted and unweighted `∇F(x_t) - v_t` error bounds (`eq. 907, 935`) and combined smooth
descent inequality (`eq. 923-925`) prior to adaptive clipped step-size absorption
(`arXiv:2406.01959v1`, Appendix C).

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_weighted_grad_err_sum_le`,
  `Papers.arxiv_2406_01959.compositionalStorm_unweighted_grad_err_sum_le`: combined weighted and
  unweighted `∇F(x_t) - v_t` error bounds.
* `Papers.arxiv_2406_01959.compositionalStorm_descent_combined_le`: combined smooth descent
  inequality (`eq. 923-925`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section CombinedDescent

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
  {α : ℝ} (hα : 0 ≤ α) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
  {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
  (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
  (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
  (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
  (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
  (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)

private lemma compositional_grad_err_pt_le (x : H₁) (u : H₂) (v : H₁) :
    ‖compositionalGrad prob.dg prob.gradf prob.g x - v‖ ^ 2 ≤
      2 * prob.C ^ 2 * prob.L ^ 2 * ‖u - prob.g x‖ ^ 2 +
        2 * ‖v - (prob.dg x).adjoint (prob.gradf u)‖ ^ 2 := by
  have hsplit : compositionalGrad prob.dg prob.gradf prob.g x - v =
      (prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u) +
        ((prob.dg x).adjoint (prob.gradf u) - v) := by
    rw [compositionalGrad_def, map_sub]; abel
  have h1 : ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u)‖ ≤
      prob.C * (prob.L * ‖u - prob.g x‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (prob.norm_dg_le x)
      ((prob.norm_gradf_sub_le _ _).trans_eq (by rw [norm_sub_rev]))
      (norm_nonneg _) prob.hC_nonneg
  have hp1 : 2 * ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u)‖ ^ 2 ≤
      2 * prob.C ^ 2 * prob.L ^ 2 * ‖u - prob.g x‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  rw [hsplit]
  have htri : ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u) +
      ((prob.dg x).adjoint (prob.gradf u) - v)‖ ≤
      ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u)‖ +
        ‖(prob.dg x).adjoint (prob.gradf u) - v‖ := norm_add_le _ _
  have hsq : ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u) +
      ((prob.dg x).adjoint (prob.gradf u) - v)‖ ^ 2 ≤
      2 * ‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u)‖ ^ 2 +
        2 * ‖(prob.dg x).adjoint (prob.gradf u) - v‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(prob.dg x).adjoint (prob.gradf (prob.g x) - prob.gradf u)‖ -
      ‖(prob.dg x).adjoint (prob.gradf u) - v‖)]
  rw [norm_sub_rev ((prob.dg x).adjoint (prob.gradf u)) v] at hsq
  linarith

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Combined weighted gradient-estimator error bound `∑ 𝔼[η_t ‖∇F(x_t) - v_t‖²]` (eq. 907). -/
theorem compositionalStorm_weighted_grad_err_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
        ‖compositionalGrad prob.dg prob.gradf prob.g
            (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) -
          compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P ≤
      26 * prob.C ^ 2 * prob.L ^ 2 *
          ∑ t ∈ Finset.range T,
            ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
              ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                  T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
                prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                  T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P +
        ((8 * prob.C ^ 2 * prob.L ^ 2 + 24 * prob.C ^ 4 * prob.L ^ 2) / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
        (12 * prob.C ^ 2 + 24 * prob.C ^ 2 * prob.L ^ 2) * prob.σ ^ 2 := by
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  have herr := compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas
    hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hterm : ∀ t ∈ Finset.range T,
      ∫ ω, η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 ∂P ≤
        2 * prob.C ^ 2 * prob.L ^ 2 * ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
          2 * ∫ ω, η t ω * ‖v t ω - (prob.dg (x t ω)).adjoint (prob.gradf (u t ω))‖ ^ 2 ∂P :=
    fun t _ ↦ by
      have h0 : Integrable (fun ω ↦
          η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2) P := by
        simpa only [pow_one, norm_sub_rev] using compositionalStorm_eta_pow_mul_norm_sq_integrable
          prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map
          hξ0_map hζu_map hζv_map hξ_map hIndep t 1 (herr t).2.2
      have h1 : Integrable (fun ω ↦ η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2) P := by
        simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable
          prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map
          hξ0_map hζu_map hζv_map hξ_map hIndep t 1 (herr t).1
      have h2 : Integrable (fun ω ↦
          η t ω * ‖v t ω - (prob.dg (x t ω)).adjoint (prob.gradf (u t ω))‖ ^ 2) P := by
        simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable
          prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map
          hξ0_map hζu_map hζv_map hξ_map hIndep t 1 (herr t).2.1
      have hpt : ∀ ω,
          η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 ≤
            (2 * prob.C ^ 2 * prob.L ^ 2) * (η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2) +
              2 * (η t ω * ‖v t ω - (prob.dg (x t ω)).adjoint (prob.gradf (u t ω))‖ ^ 2) :=
        fun ω ↦ (mul_le_mul_of_nonneg_left (compositional_grad_err_pt_le prob (x t ω) (u t ω)
          (v t ω)) (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)).trans_eq (by ring)
      exact (integral_mono h0 ((h1.const_mul _).add (h2.const_mul 2)) hpt).trans_eq
        (by
          dsimp only [Pi.add_apply]
          rw [integral_add (h1.const_mul _) (h2.const_mul 2), integral_const_mul,
            integral_const_mul])
  have hsum_split := (Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hv_bd := compositionalStorm_v_weighted_error_sum_le prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hdu_bd := compositionalStorm_u_diff_weighted_sum_le prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hβ_le : β ≤ 1 := adaStormBeta_le_one hT
  have hSu_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦
      mul_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _) (sq_nonneg _)
  have hβ_Su : 3 * β * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P ≤
      3 * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P := by
    nlinarith
  have hdu_bd' : β⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P ≤
      3 * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P +
        3 * prob.σ ^ 2 := by
    refine hdu_bd.trans ?_
    dsimp only [η, x, u, v, β] at hβ_Su ⊢
    exact add_le_add_left (add_le_add_left hβ_Su _) _
  have hdu_scaled := mul_le_mul_of_nonneg_left hdu_bd'
    (by positivity : 0 ≤ 8 * prob.C ^ 2 * prob.L ^ 2)
  have hdu_lhs : (8 * prob.C ^ 2 * prob.L ^ 2) *
      (β⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P) =
      2 * ((4 * prob.C ^ 2 * prob.L ^ 2 / β) *
        ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P) := by
    dsimp only [β]; ring
  have hdu_rhs : (8 * prob.C ^ 2 * prob.L ^ 2) *
      (3 * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P +
        3 * prob.σ ^ 2) =
      24 * prob.C ^ 2 * prob.L ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (24 * prob.C ^ 4 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P +
        24 * prob.C ^ 2 * prob.L ^ 2 * prob.σ ^ 2 := by ring
  rw [hdu_lhs, hdu_rhs] at hdu_scaled
  have hv2 := mul_le_mul_of_nonneg_left hv_bd zero_le_two
  dsimp only [η, x, u, v, β] at hsum_split hv2 hdu_scaled ⊢
  refine hsum_split.trans ((add_le_add_right hv2 _).trans ?_)
  have hstep1 : 2 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω *
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v i ω -
            prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u
              ξ₀ ζ_v0 ξ ζ_v i ω)‖ ^ 2 ∂P +
      2 * (6 * prob.C ^ 2 * prob.σ ^ 2 +
        4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
          ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
            ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v t ω‖ ^ 2 ∂P +
        4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
          ∑ t ∈ Finset.range T, ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
            ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
                ξ ζ_v (t + 1) ω -
              compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
                ξ ζ_v t ω‖ ^ 2 ∂P) =
      2 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω *
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v i ω -
            prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u
              ξ₀ ζ_v0 ξ ζ_v i ω)‖ ^ 2 ∂P +
      12 * prob.C ^ 2 * prob.σ ^ 2 +
      2 * (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
        ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
            ξ ζ_v t ω‖ ^ 2 ∂P) +
      2 * ((4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
        ∑ t ∈ Finset.range T, ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v (t + 1) ω -
            compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v t ω‖ ^ 2 ∂P) := by ring
  rw [hstep1]
  exact (add_le_add_right hdu_scaled _).trans_eq (by ring)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Combined smooth descent inequality for `∑ 𝔼[η_t ‖v_t‖²]` prior to adaptive clipped step-size
absorption (eq. 923–925). -/
theorem compositionalStorm_descent_combined_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P ≤
      2 * prob.ΔF + (12 * prob.C ^ 2 + 102 * prob.C ^ 2 * prob.L ^ 2) * prob.σ ^ 2 +
        ((8 * prob.C ^ 2 * prob.L ^ 2 + 76 * prob.C ^ 4 * prob.L ^ 2) / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
        (prob.L * prob.C ^ 2 + prob.C * prob.L) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let LF := prob.L * prob.C ^ 2 + prob.C * prob.L
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have herr := compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hηv_int : ∀ t, Integrable (fun ω ↦ η t ω * ‖v t ω‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα
      hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map
      hζv_map hξ_map hIndep t 1 (hml t t le_rfl).2.2.2.2.2.2.1
  have hη2v_int : ∀ t, Integrable (fun ω ↦ (η t ω) ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t 2
      (hml t t le_rfl).2.2.2.2.2.2.1
  have hηge_int : ∀ t, Integrable (fun ω ↦
      η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one, norm_sub_rev] using compositionalStorm_eta_pow_mul_norm_sq_integrable
      prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map
      hζu_map hζv_map hξ_map hIndep t 1 (herr t).2.2
  have hpath : ∀ ω, ∑ t ∈ Finset.range T, η t ω * ‖v t ω‖ ^ 2 ≤
      2 * prob.ΔF +
        ∑ t ∈ Finset.range T,
          η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 +
        LF * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 := fun ω ↦ by
    have hd := ProbabilityTheory.smooth_descent_with_error_sum_le prob.hasLipschitzGrad (T := T)
      (x := fun t ↦ x t ω) (v := fun t ↦ v t ω) (η := fun t ↦ η t ω)
      (fun t _ ↦ compositionalStormX_succ _ _ _ _ _ _ _ _ _ _ _ _ t ω)
      (fun t _ ↦ compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun y ↦ prob.hF_lower y)
    have hinit : (prob.f ∘ prob.g) (x 0 ω) - prob.FStar ≤ prob.ΔF := by
      dsimp only [x, Function.comp_apply]
      rw [compositionalStormX_zero]
      exact prob.hInit_gap
    dsimp only [LF] at hd ⊢; linarith
  have hs1 := integrable_finsetSum (Finset.range T) fun t _ ↦ hηge_int t
  have hs2 := (integrable_finsetSum (Finset.range T) fun t _ ↦ hη2v_int t).const_mul LF
  have hint := integral_mono (integrable_finsetSum _ fun t _ ↦ hηv_int t)
    (((integrable_const (2 * prob.ΔF)).add hs1).add hs2) hpath
  have hint' : ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖v t ω‖ ^ 2 ∂P ≤
      2 * prob.ΔF +
        (∑ t ∈ Finset.range T,
          ∫ ω, η t ω * ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 ∂P) +
        LF * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
    refine (integral_finsetSum (Finset.range T) fun t _ ↦ hηv_int t).symm.trans_le
      (hint.trans_eq ?_)
    have hadd1 := integral_add ((integrable_const (2 * prob.ΔF)).add hs1) hs2
    have hadd2 := integral_add (integrable_const (2 * prob.ΔF)) hs1
    dsimp only [Pi.add_apply] at hadd1 hadd2 ⊢
    rw [hadd1, hadd2, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun t _ ↦ hηge_int t,
      integral_const_mul, integral_finsetSum _ fun t _ ↦ hη2v_int t]
  have hge_bd := compositionalStorm_weighted_grad_err_sum_le prob hT hα hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hu_bd := mul_le_mul_of_nonneg_left
    (compositionalStorm_u_weighted_error_sum_le prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas
      hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep)
    (by positivity : 0 ≤ 26 * prob.C ^ 2 * prob.L ^ 2)
  dsimp only [η, x, v, LF] at hint' hge_bd hu_bd ⊢
  refine hint'.trans ((add_le_add_left (add_le_add_right hge_bd _) _).trans ?_)
  exact (add_le_add_left (add_le_add_right
    (add_le_add_left (add_le_add_left hu_bd _) _) _) _).trans_eq (by ring)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Combined unweighted gradient-estimator error bound `∑ 𝔼[‖∇F(x_t) - v_t‖²]` (eq. 935). -/
theorem compositionalStorm_unweighted_grad_err_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g
          (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) -
        compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P ≤
      (12 * prob.C ^ 2 + 102 * prob.C ^ 2 * prob.L ^ 2) * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
        ((8 * prob.C ^ 2 * prob.L ^ 2 + 76 * prob.C ^ 4 * prob.L ^ 2) / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  have herr := compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas
    hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hterm : ∀ t ∈ Finset.range T,
      ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 ∂P ≤
        2 * prob.C ^ 2 * prob.L ^ 2 * ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
          2 * ∫ ω, ‖v t ω - (prob.dg (x t ω)).adjoint (prob.gradf (u t ω))‖ ^ 2 ∂P :=
    fun t _ ↦ by
      have h0 : Integrable (fun ω ↦
          ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2) P := by
        simpa only [norm_sub_rev] using (herr t).2.2.integrable_norm_pow (by norm_num)
      have h1 := (herr t).1.integrable_norm_pow (by norm_num)
      have h2 := (herr t).2.1.integrable_norm_pow (by norm_num)
      exact (integral_mono h0 ((h1.const_mul _).add (h2.const_mul 2)) fun ω ↦
        compositional_grad_err_pt_le prob (x t ω) (u t ω) (v t ω)).trans_eq
        (by
          dsimp only [Pi.add_apply]
          rw [integral_add (h1.const_mul _) (h2.const_mul 2), integral_const_mul,
            integral_const_mul])
  have hsum_split := (Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hv_bd := compositionalStorm_v_unweighted_error_sum_le prob hT hα hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hdu_bd := compositionalStorm_u_diff_unweighted_sum_le prob hT hα hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hu_bd := compositionalStorm_u_unweighted_error_sum_le prob hT hα hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hβ_le : β ≤ 1 := adaStormBeta_le_one hT
  have hSu_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hβ_Su : 3 * β * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P ≤
      3 * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P := by nlinarith
  have hdu_bd' : β⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P ≤
      3 * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    refine hdu_bd.trans ?_
    dsimp only [η, x, u, v, β] at hβ_Su ⊢
    exact add_le_add_left (add_le_add_left hβ_Su _) _
  have hdu_scaled := mul_le_mul_of_nonneg_left hdu_bd'
    (by positivity : 0 ≤ 8 * prob.C ^ 2 * prob.L ^ 2)
  have hdu_lhs : (8 * prob.C ^ 2 * prob.L ^ 2) *
      (β⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P) =
      2 * ((4 * prob.C ^ 2 * prob.L ^ 2 / β) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P) := by
    dsimp only [β]; ring
  have hdu_rhs : (8 * prob.C ^ 2 * prob.L ^ 2) *
      (3 * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ)) =
      24 * prob.C ^ 2 * prob.L ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
        (24 * prob.C ^ 4 * prob.L ^ 2 / β) *
          ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        24 * prob.C ^ 2 * prob.L ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by ring
  rw [hdu_lhs, hdu_rhs] at hdu_scaled
  have hu_scaled := mul_le_mul_of_nonneg_left hu_bd
    (by positivity : 0 ≤ 26 * prob.C ^ 2 * prob.L ^ 2)
  have hv2 := mul_le_mul_of_nonneg_left hv_bd zero_le_two
  dsimp only [η, x, u, v, β] at hsum_split hv2 hdu_scaled hu_scaled ⊢
  refine hsum_split.trans ((add_le_add_right hv2 _).trans ?_)
  have hstep1 : 2 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω - prob.g (compositionalStormX prob.x₀ prob.gEst
          prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω)‖ ^ 2 ∂P +
      2 * (6 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
        4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
          ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
            ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v t ω‖ ^ 2 ∂P +
        4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
          ∑ t ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
            compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v t ω‖ ^ 2 ∂P) =
      2 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω - prob.g (compositionalStormX prob.x₀ prob.gEst
          prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω)‖ ^ 2 ∂P +
      12 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
      2 * (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
        ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
            ξ ζ_v t ω‖ ^ 2 ∂P) +
      2 * ((4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
          compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
            ξ ζ_v t ω‖ ^ 2 ∂P) := by ring
  rw [hstep1]
  refine (add_le_add_right hdu_scaled _).trans ?_
  have hstep2 : 2 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ i ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω - prob.g (compositionalStormX prob.x₀ prob.gEst
          prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω)‖ ^ 2 ∂P +
      12 * prob.C ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
      2 * (4 * prob.C ^ 2 * prob.L ^ 2 / adaStormBeta T *
        ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
            ξ ζ_v t ω‖ ^ 2 ∂P) +
      (24 * prob.C ^ 2 * prob.L ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω - prob.g (compositionalStormX prob.x₀
            prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P +
        24 * prob.C ^ 4 * prob.L ^ 2 / adaStormBeta T *
          ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
            prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
            ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
              ξ ζ_v t ω‖ ^ 2 ∂P +
        24 * prob.C ^ 2 * prob.L ^ 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ)) =
      26 * prob.C ^ 2 * prob.L ^ 2 *
        ∑ t ∈ Finset.range T, ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω - prob.g (compositionalStormX prob.x₀ prob.gEst
          prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P +
      (12 * prob.C ^ 2 + 24 * prob.C ^ 2 * prob.L ^ 2) * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
      (8 * prob.C ^ 2 * prob.L ^ 2 + 24 * prob.C ^ 4 * prob.L ^ 2) / adaStormBeta T *
        ∑ t ∈ Finset.range T, ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst
          prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0
            ξ ζ_v t ω‖ ^ 2 ∂P := by ring
  rw [hstep2]
  exact (add_le_add_left (add_le_add_left hu_scaled _) _).trans_eq (by ring)

end CombinedDescent

end Papers.arxiv_2406_01959

end
