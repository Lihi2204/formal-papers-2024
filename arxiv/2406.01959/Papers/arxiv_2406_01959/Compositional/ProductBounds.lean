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

public import Papers.arxiv_2406_01959.Compositional.InnerRecursion

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Compositional Ada-STORM: Inner Increment `u_{t+1} - u_t` and Product `hEst` Bounds

Weighted and unweighted inner increment bounds (`arXiv:2406.01959v1`, Appendix C, `eq. 896-902`)
and pure product-measure variance and smoothness bounds for the adjoint compositional oracle
`(dgEst x ζ)† (gradfEst u ξ)`.

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_u_diff_weighted_sum_le`,
  `Papers.arxiv_2406_01959.compositionalStorm_u_diff_unweighted_sum_le`: weighted and unweighted
  `u_{t+1} - u_t` increment bounds.
* `Papers.arxiv_2406_01959.compositional_hEst_var_sq_le`,
  `Papers.arxiv_2406_01959.compositional_hEst_smooth_sq_le`: `2 C² σ²` variance and
  `2 C² L² (‖x₁ - x₀‖² + ‖u₁ - u₀‖²)` smoothness bounds under `μ.prod ν`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

private lemma compositional_integral_le_add₃_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g a b c : Ω → ℝ} (hg : Integrable g P) (ha : Integrable a P)
    (hb : Integrable b P) (hc : Integrable c P) (hle : g ≤ᵐ[P] fun ω ↦ a ω + b ω + c ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  calc ∫ ω, g ω ∂P ≤ ∫ ω, (a ω + b ω + c ω) ∂P := integral_mono_ae hg (hab.add hc) hle
    _ = ∫ ω, (a ω + b ω) ∂P + ∫ ω, c ω ∂P := integral_add hab hc
    _ = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by rw [integral_add ha hb]

private lemma compositional_norm_add₂_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma compositional_norm_add₃_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-! ### 1. Inner increment `u_{t+1} - u_t` bounds (eq. 896-902) -/

section InnerDiff

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma compositionalStorm_u_diff_one_step_condExp
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα : 0 ≤ α) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
    (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
    (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
    (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
    (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P) (t : ℕ) :
    P[fun ω ↦ ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
      compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 |
      compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas t] ≤ᵐ[P]
    fun ω ↦ 3 * (adaStormBeta T) ^ 2 *
        ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 +
      3 * prob.C ^ 2 * ((compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2) +
      3 * (adaStormBeta T) ^ 2 * prob.σ ^ 2 := by
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  obtain ⟨_, hxt_meas, hut_meas, hxt1_meas, _, _, _, hxt_L2, hut_L2, hxt1_L2, hut1_L2⟩ :=
    compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t t le_rfl
  have hind := compositional_indep_zu hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hIndep t
  let φ₁ : H₁ × H₁ → Ζ → H₂ := fun p z ↦ prob.gEst p.1 z - prob.gEst p.2 z
  let φ₂ : H₁ → Ζ → H₂ := fun a z ↦ prob.gEst a z - prob.g a
  let X₁ : Ω → H₁ × H₁ := fun ω ↦ (x (t + 1) ω, x t ω)
  let δ₁ : Ω → H₂ := fun ω ↦ φ₁ (X₁ ω) (ζ_u t ω)
  let δ₂ : Ω → H₂ := fun ω ↦ φ₂ (x t ω) (ζ_u t ω)
  have hX₁_meas : Measurable[ℱ t] X₁ := hxt1_meas.prodMk hxt_meas
  have hφ₁_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun z ↦ (prob.hGEst_cont z).comp continuous_fst |>.sub
      ((prob.hGEst_cont z).comp continuous_snd))
    (fun p ↦ (prob.hGEst_meas p.1).sub (prob.hGEst_meas p.2))
  have hφ₂_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun z ↦ (prob.hGEst_cont z).sub prob.continuous_g)
    (fun a ↦ (prob.hGEst_meas a).sub stronglyMeasurable_const)
  have hφ₁_int : ∀ p : H₁ × H₁, Integrable (fun z ↦ ‖φ₁ p z‖ ^ 2) (P.map (ζ_u t)) := fun p ↦ by
    rw [hζu_map t]; exact ((prob.hGEst_L2 p.1).sub (prob.hGEst_L2 p.2)).integrable_norm_pow
      (by norm_num)
  have hφ₁_bd :
      ∀ p : H₁ × H₁, ∫ z, ‖φ₁ p z‖ ^ 2 ∂(P.map (ζ_u t)) ≤ prob.C ^ 2 * ‖p.1 - p.2‖ ^ 2 :=
    fun p ↦ by rw [hζu_map t]; exact prob.hGEst_lip p.1 p.2
  have hM₁_int : Integrable (fun ω ↦ prob.C ^ 2 * ‖(X₁ ω).1 - (X₁ ω).2‖ ^ 2) P :=
    ((hxt1_L2.sub hxt_L2).integrable_norm_pow (by norm_num)).const_mul _
  have hδ₁_L2 : MemLp δ₁ 2 P := memLp_two_comp_prodMk_of_indep (ℱ.le t) hX₁_meas (hζu_meas t)
    hind hφ₁_sm hφ₁_int hφ₁_bd (fun _ ↦ by positivity) hM₁_int
  have hφ₂_int : ∀ a : H₁, Integrable (fun z ↦ ‖φ₂ a z‖ ^ 2) (P.map (ζ_u t)) := fun a ↦ by
    rw [hζu_map t]
    exact ((prob.hGEst_L2 a).sub (memLp_const (prob.g a))).integrable_norm_pow (by norm_num)
  have hφ₂_bd : ∀ a : H₁, ∫ z, ‖φ₂ a z‖ ^ 2 ∂(P.map (ζ_u t)) ≤ prob.σ ^ 2 := fun a ↦ by
    rw [hζu_map t]; exact prob.hGEst_var a
  have hδ₂_L2 : MemLp δ₂ 2 P := memLp_two_comp_prodMk_of_indep (ℱ.le t) hxt_meas (hζu_meas t)
    hind hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ sq_nonneg prob.σ) (integrable_const _)
  have he_L2 := (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas
    hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t).1
  have hpt : ∀ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ≤ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 +
      3 * ‖δ₁ ω‖ ^ 2 + 3 * β ^ 2 * ‖δ₂ ω‖ ^ 2 := fun ω ↦ by
    have heq : u (t + 1) ω - u t ω =
        β • (prob.g (x t ω) - u t ω) + δ₁ ω + β • δ₂ ω := by
      dsimp only [u, x, δ₁, δ₂, φ₁, φ₂, X₁, β]; rw [compositionalStormU_succ]; module
    rw [heq]
    refine (compositional_norm_add₃_sq_le _ _ _).trans_eq ?_
    dsimp only [β]
    simp only [norm_smul, Real.norm_of_nonneg (adaStormBeta_pos hT).le, mul_pow, norm_sub_rev]
    ring
  have hdiff_int : Integrable (fun ω ↦ ‖u (t + 1) ω - u t ω‖ ^ 2) P :=
    (hut1_L2.sub hut_L2).integrable_norm_pow (by norm_num)
  have h0_int : Integrable (fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2) P :=
    (he_L2.integrable_norm_pow (by norm_num)).const_mul _
  have h1_int : Integrable (fun ω ↦ 3 * ‖δ₁ ω‖ ^ 2) P :=
    (hδ₁_L2.integrable_norm_pow (by norm_num)).const_mul _
  have h2_int : Integrable (fun ω ↦ 3 * β ^ 2 * ‖δ₂ ω‖ ^ 2) P :=
    (hδ₂_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hmono := condExp_mono hdiff_int ((h0_int.add h1_int).add h2_int)
    (Eventually.of_forall hpt) (m := ℱ t)
  have hce0 : P[fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 := by
    have hsm : StronglyMeasurable[ℱ t]
        (fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2) := by
      let : MeasurableSpace Ω := ℱ t
      exact ((hut_meas.sub (prob.continuous_g.measurable.comp hxt_meas)).norm.pow_const 2
        |>.const_mul (3 * β ^ 2)).stronglyMeasurable
    exact Eventually.of_forall fun ω ↦ by rw [condExp_of_stronglyMeasurable (ℱ.le t) hsm h0_int]
  have hbd₁ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hX₁_meas
    (hζu_meas t) hind hφ₁_sm hφ₁_int hφ₁_bd (fun _ ↦ by positivity) hM₁_int
  have hbd₂ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hxt_meas
    (hζu_meas t) hind hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ sq_nonneg prob.σ) (integrable_const _)
  have hadd1 := condExp_add (h0_int.add h1_int) h2_int (ℱ t)
  have hadd0 := condExp_add h0_int h1_int (ℱ t)
  have hsm1 := condExp_smul (μ := P) (3 : ℝ) (fun ω ↦ ‖δ₁ ω‖ ^ 2) (ℱ t)
  have hsm2 := condExp_smul (μ := P) (3 * β ^ 2) (fun ω ↦ ‖δ₂ ω‖ ^ 2) (ℱ t)
  filter_upwards [hmono, hadd1, hadd0, hce0, hsm1, hsm2, hbd₁, hbd₂]
    with ω hm ha1 ha0 hc0 hs1 hs2 h1 h2
  have ha1' : P[(fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 + 3 * ‖δ₁ ω‖ ^ 2 +
        3 * β ^ 2 * ‖δ₂ ω‖ ^ 2) | ℱ t] ω =
      P[(fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 + 3 * ‖δ₁ ω‖ ^ 2) | ℱ t] ω +
        P[(fun ω ↦ 3 * β ^ 2 * ‖δ₂ ω‖ ^ 2) | ℱ t] ω := ha1
  have ha0' : P[(fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 + 3 * ‖δ₁ ω‖ ^ 2) | ℱ t] ω =
      P[(fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2) | ℱ t] ω +
        P[(fun ω ↦ 3 * ‖δ₁ ω‖ ^ 2) | ℱ t] ω := ha0
  have hs1' : P[(fun ω ↦ 3 * ‖δ₁ ω‖ ^ 2) | ℱ t] ω = 3 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω := hs1
  have hs2' : P[(fun ω ↦ 3 * β ^ 2 * ‖δ₂ ω‖ ^ 2) | ℱ t] ω =
      3 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω := hs2
  have hm' : P[fun ω ↦ ‖u (t + 1) ω - u t ω‖ ^ 2 | ℱ t] ω ≤
      P[(fun ω ↦ 3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 + 3 * ‖δ₁ ω‖ ^ 2 +
        3 * β ^ 2 * ‖δ₂ ω‖ ^ 2) | ℱ t] ω := hm
  rw [ha1', ha0', hc0, hs1', hs2'] at hm'
  have hdiff_sq : prob.C ^ 2 * ‖(X₁ ω).1 - (X₁ ω).2‖ ^ 2 =
      prob.C ^ 2 * ((η t ω) ^ 2 * ‖v t ω‖ ^ 2) := by
    dsimp only [X₁, x, η, v]
    rw [compositionalStormX_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _), mul_pow]
  rw [hdiff_sq] at h1
  have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  have h2' := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg β))
  change 3 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω ≤ 3 * (prob.C ^ 2 * (η t ω ^ 2 * ‖v t ω‖ ^ 2)) at h1'
  change 3 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω ≤ 3 * β ^ 2 * prob.σ ^ 2 at h2'
  have hgoal : P[fun ω ↦ ‖u (t + 1) ω - u t ω‖ ^ 2 | ℱ t] ω ≤
      3 * β ^ 2 * ‖u t ω - prob.g (x t ω)‖ ^ 2 +
        3 * prob.C ^ 2 * (η t ω ^ 2 * ‖v t ω‖ ^ 2) + 3 * β ^ 2 * prob.σ ^ 2 := by
    linarith
  exact hgoal

section PublicDiff

variable (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
  {α : ℝ} (hα : 0 ≤ α) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
  {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
  (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
  (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
  (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
  (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
  (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Weighted inner increment bound `β⁻¹ ∑ 𝔼[η_t ‖u_{t+1} - u_t‖²]` (eq. 901). -/
theorem compositionalStorm_u_diff_weighted_sum_le :
    (adaStormBeta T)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
        ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
          compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P ≤
      3 * adaStormBeta T * ∑ t ∈ Finset.range T,
        ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
          ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
            prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P +
      (3 * prob.C ^ 2 / adaStormBeta T) * ∑ t ∈ Finset.range T,
        ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
      3 * prob.σ ^ 2 := by
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (fun ω ↦ u k ω - prob.g (x k ω)) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).1
  have hη_int := compositionalStorm_eta_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hηe_int : ∀ t, Integrable (fun ω ↦ η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα
      hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map
      hζv_map hξ_map hIndep t 1 (he_L2 t)
  have hη3v_int : ∀ t, Integrable (fun ω ↦ (η t ω) ^ 3 * ‖v t ω‖ ^ 2) P := fun t ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t 3
      (hml t t le_rfl).2.2.2.2.2.2.1
  have hstep : ∀ t < T, ∫ ω, η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P ≤
      3 * β ^ 2 * ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
      3 * prob.C ^ 2 * ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P +
      3 * β ^ 2 * prob.σ ^ 2 * ∫ ω, η t ω ∂P := fun t _ ↦ by
    have hce := compositionalStorm_u_diff_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t
    have hdu := (hml t t le_rfl).2.2.2.2.2.2.2.2.2.2.sub (hml t t le_rfl).2.2.2.2.2.2.2.2.1
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le t)
      (hml t t le_rfl).2.2.2.2.2.1.stronglyMeasurable
      (hdu.integrable_norm_pow (by norm_num)) (adaStormM T)⁻¹
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)]
        exact compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _)
    have hce_mul : P[fun ω ↦ η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        3 * β ^ 2 * (η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2) +
          3 * prob.C ^ 2 * ((η t ω) ^ 3 * ‖v t ω‖ ^ 2) +
          3 * β ^ 2 * prob.σ ^ 2 * η t ω := by
      filter_upwards [hpull, hce] with ω hp hc
      have hp' : P[(fun ω ↦ η t ω * ‖u (t + 1) ω - u t ω‖ ^ 2) | ℱ t] ω =
          η t ω * P[(fun ω ↦ ‖u (t + 1) ω - u t ω‖ ^ 2) | ℱ t] ω := hp
      rw [hp']
      exact (mul_le_mul_of_nonneg_left hc
        (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _)).trans_eq (by ring)
    have hint := compositional_integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      ((hηe_int t).const_mul (3 * β ^ 2)) ((hη3v_int t).const_mul (3 * prob.C ^ 2))
      ((hη_int t).const_mul (3 * β ^ 2 * prob.σ ^ 2)) hce_mul
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul,
      integral_const_mul] at hint
    exact hint
  have hsum := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.1 ht)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hsum_η : ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P ≤ β⁻¹ := by
    have h1 := integral_mono (integrable_finsetSum _ fun t _ ↦ hη_int t) (integrable_const β⁻¹)
      fun ω ↦ compositional_sum_eta_le_beta_inv hT hα ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω
    rwa [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ ↦ hη_int t] at h1
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (adaStormBeta_pos hT).le)
  have hB : β⁻¹ * (3 * β ^ 2 * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P) ≤
      3 * prob.σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_η
      (show 0 ≤ β⁻¹ * (3 * β ^ 2 * prob.σ ^ 2) from
        mul_nonneg (inv_nonneg.2 (adaStormBeta_pos hT).le) (by positivity))
    calc β⁻¹ * (3 * β ^ 2 * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P)
        = β⁻¹ * (3 * β ^ 2 * prob.σ ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P := by ring
      _ ≤ β⁻¹ * (3 * β ^ 2 * prob.σ ^ 2) * β⁻¹ := h1
      _ = 3 * prob.σ ^ 2 := by dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']
  have hc1 :
      β⁻¹ * (3 * β ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P) =
      3 * β * ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P := by
    dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']
  have hc2 : β⁻¹ * (3 * prob.C ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P) =
      (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P := by ring
  dsimp only [η, u, x, v, β] at hmul hB hc1 hc2
  linarith

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Unweighted inner increment bound `β⁻¹ ∑ 𝔼[‖u_{t+1} - u_t‖²]`. -/
theorem compositionalStorm_u_diff_unweighted_sum_le :
    (adaStormBeta T)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω -
        compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P ≤
      3 * adaStormBeta T * ∑ t ∈ Finset.range T,
        ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P +
      (3 * prob.C ^ 2 / adaStormBeta T) * ∑ t ∈ Finset.range T,
        ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
          ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P +
      3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let u := compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (fun ω ↦ u k ω - prob.g (x k ω)) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).1
  have hη2v_int : ∀ t, Integrable (fun ω ↦ (η t ω) ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t 2
      (hml t t le_rfl).2.2.2.2.2.2.1
  have hstep : ∀ t < T, ∫ ω, ‖u (t + 1) ω - u t ω‖ ^ 2 ∂P ≤
      3 * β ^ 2 * ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P +
      3 * prob.C ^ 2 * ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
      3 * β ^ 2 * prob.σ ^ 2 := fun t _ ↦ by
    have hint := compositional_integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      (((he_L2 t).integrable_norm_pow (by norm_num)).const_mul (3 * β ^ 2))
      ((hη2v_int t).const_mul (3 * prob.C ^ 2))
      (integrable_const (3 * β ^ 2 * prob.σ ^ 2))
      (compositionalStorm_u_diff_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
        hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t)
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint
    exact hint
  have hsum := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.1 ht)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (adaStormBeta_pos hT).le)
  have hB : β⁻¹ * ((T : ℝ) * (3 * β ^ 2 * prob.σ ^ 2)) =
      3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    calc β⁻¹ * ((T : ℝ) * (3 * β ^ 2 * prob.σ ^ 2)) =
          3 * prob.σ ^ 2 * (β⁻¹ * β) * ((T : ℝ) * β) := by ring
      _ = 3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
          rw [inv_mul_cancel₀ (adaStormBeta_pos hT).ne', mul_one, compositional_T_mul_beta hT]
  have hc1 : β⁻¹ * (3 * β ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P) =
      3 * β * ∑ t ∈ Finset.range T, ∫ ω, ‖u t ω - prob.g (x t ω)‖ ^ 2 ∂P := by
    dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']
  have hc2 : β⁻¹ * (3 * prob.C ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P) =
      (3 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P := by ring
  dsimp only [η, u, x, v, β] at hmul hB hc1 hc2
  linarith

end PublicDiff

end InnerDiff

/-! ### 2. Pure product-measure `hEst` variance and smoothness bounds -/

section ProductHEstBounds

variable {H₁ H₂ Ξ Ζ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]

/-- Second-moment variance bound `≤ 2 * prob.C ^ 2 * prob.σ ^ 2` for `(dgEst x ζ)† (gradfEst u ξ)`
under the product measure `μ.prod ν` via cross-term orthogonality. -/
theorem compositional_hEst_var_sq_le (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν)
    (x : H₁) (u : H₂) :
    ∫ p : Ξ × Ζ, ‖(prob.dgEst x p.2).adjoint (prob.gradfEst u p.1) -
        (prob.dg x).adjoint (prob.gradf u)‖ ^ 2 ∂(μ.prod ν) ≤
      2 * prob.C ^ 2 * prob.σ ^ 2 := by
  let U : Ξ × Ζ → H₁ := fun p ↦
    (prob.dgEst x p.2).adjoint (prob.gradfEst u p.1 - prob.gradf u)
  let V : Ζ → H₁ := fun ζ ↦ (prob.dgEst x ζ - prob.dg x).adjoint (prob.gradf u)
  have hA_sm : StronglyMeasurable fun p : Ξ × Ζ ↦ (prob.dgEst x p.2).adjoint :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.comp_stronglyMeasurable
      ((prob.hDgEst_meas x).comp_measurable measurable_snd)
  have hf_sm : StronglyMeasurable fun p : Ξ × Ζ ↦ prob.gradfEst u p.1 - prob.gradf u :=
    ((prob.hGradfEst_meas u).sub stronglyMeasurable_const).comp_measurable measurable_fst
  have hU_sm : StronglyMeasurable U :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H₂) (F := H₁)).continuous.comp_stronglyMeasurable
      (hA_sm.prodMk hf_sm)
  let Tv : (H₁ →L[ℝ] H₂) →L[ℝ] H₁ :=
    { toFun := fun A ↦ A.adjoint (prob.gradf u)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      cont := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.clm_apply
        continuous_const }
  have hV_sm : StronglyMeasurable fun p : Ξ × Ζ ↦ V p.2 :=
    ((Tv.continuous.comp_stronglyMeasurable
      ((prob.hDgEst_meas x).sub stronglyMeasurable_const)).comp_measurable measurable_snd)
  have hU_dom : Integrable (fun p : Ξ × Ζ ↦
      ‖prob.gradfEst u p.1 - prob.gradf u‖ ^ 2 * ‖prob.dgEst x p.2‖ ^ 2) (μ.prod ν) :=
    (((prob.hGradfEst_L2 u).sub (memLp_const (prob.gradf u))).integrable_norm_pow (by norm_num)
      |>.mul_prod ((prob.hDgEst_L2 x).integrable_norm_pow (by norm_num)))
  have hU_pt : ∀ p : Ξ × Ζ,
      ‖U p‖ ^ 2 ≤ ‖prob.gradfEst u p.1 - prob.gradf u‖ ^ 2 * ‖prob.dgEst x p.2‖ ^ 2 := fun p ↦ by
    have h1 : ‖U p‖ ≤ ‖prob.dgEst x p.2‖ * ‖prob.gradfEst u p.1 - prob.gradf u‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
      rw [LinearIsometryEquiv.norm_map]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have hU_sq_int : Integrable (fun p ↦ ‖U p‖ ^ 2) (μ.prod ν) :=
    hU_dom.mono' (hU_sm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hU_pt p)
  have hU_L2 : MemLp U 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hU_sm.aestronglyMeasurable).2 hU_sq_int
  have hV_dom : Integrable (fun p : Ξ × Ζ ↦
      (1 : ℝ) * (prob.C ^ 2 * ‖prob.dgEst x p.2 - prob.dg x‖ ^ 2)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mul_prod
      ((((prob.hDgEst_L2 x).sub (memLp_const (prob.dg x))).integrable_norm_pow (by norm_num)
        |>.const_mul (prob.C ^ 2)))
  have hV_pt : ∀ p : Ξ × Ζ,
      ‖V p.2‖ ^ 2 ≤ (1 : ℝ) * (prob.C ^ 2 * ‖prob.dgEst x p.2 - prob.dg x‖ ^ 2) := fun p ↦ by
    have h1 : ‖V p.2‖ ≤ ‖prob.dgEst x p.2 - prob.dg x‖ * prob.C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (prob.norm_gradf_le u) (norm_nonneg _)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have hV_sq_int : Integrable (fun p : Ξ × Ζ ↦ ‖V p.2‖ ^ 2) (μ.prod ν) :=
    hV_dom.mono' (hV_sm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hV_pt p)
  have hV_L2 : MemLp (fun p : Ξ × Ζ ↦ V p.2) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hV_sm.aestronglyMeasurable).2 hV_sq_int
  have hcross_int : Integrable (fun p : Ξ × Ζ ↦ ⟪U p, V p.2⟫) (μ.prod ν) :=
    hU_L2.integrable_inner hV_L2
  have hcross_zero : ∫ p : Ξ × Ζ, ⟪U p, V p.2⟫ ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ hcross_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ ↦ ?_)
    let Lζ : H₂ →L[ℝ] ℝ := (innerSL ℝ (V ζ)).comp (prob.dgEst x ζ).adjoint
    have hmean : ∫ ξ, (prob.gradfEst u ξ - prob.gradf u) ∂μ = 0 := by
      rw [integral_sub ((prob.hGradfEst_L2 u).integrable one_le_two) (integrable_const _),
        prob.hGradfEst_unbiased, integral_const, probReal_univ, one_smul, sub_self]
    have hcomm := Lζ.integral_comp_comm
      (((prob.hGradfEst_L2 u).sub (memLp_const (prob.gradf u))).integrable one_le_two)
    change ∫ ξ, ⟪V ζ, (prob.dgEst x ζ).adjoint (prob.gradfEst u ξ - prob.gradf u)⟫ ∂μ =
        ⟪V ζ, (prob.dgEst x ζ).adjoint (∫ ξ, (prob.gradfEst u ξ - prob.gradf u) ∂μ)⟫ at hcomm
    rw [hmean, map_zero, inner_zero_right] at hcomm
    refine (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)).trans hcomm
    exact real_inner_comm (V ζ) (U (ξ, ζ))
  have hsplit_eq : ∀ p : Ξ × Ζ,
      ‖(prob.dgEst x p.2).adjoint (prob.gradfEst u p.1) - (prob.dg x).adjoint (prob.gradf u)‖ ^ 2 =
        ‖U p‖ ^ 2 + 2 * ⟪U p, V p.2⟫ + ‖V p.2‖ ^ 2 := fun p ↦ by
    have hsum : (prob.dgEst x p.2).adjoint (prob.gradfEst u p.1) -
        (prob.dg x).adjoint (prob.gradf u) = U p + V p.2 := by
      dsimp only [U, V]; simp only [map_sub, sub_apply]; abel
    rw [hsum, norm_add_sq_real]
  have hU_bd : ∫ p : Ξ × Ζ, ‖U p‖ ^ 2 ∂(μ.prod ν) ≤ prob.C ^ 2 * prob.σ ^ 2 := by
    refine (integral_mono hU_sq_int hU_dom hU_pt).trans ?_
    rw [integral_prod_mul (f := fun ξ ↦ ‖prob.gradfEst u ξ - prob.gradf u‖ ^ 2)
      (g := fun ζ ↦ ‖prob.dgEst x ζ‖ ^ 2), mul_comm (prob.C ^ 2)]
    exact mul_le_mul (prob.hGradfEst_var u) (prob.hDgEst_sq x)
      (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg prob.σ)
  have hV_bd : ∫ p : Ξ × Ζ, ‖V p.2‖ ^ 2 ∂(μ.prod ν) ≤ prob.C ^ 2 * prob.σ ^ 2 := by
    refine (integral_mono hV_sq_int hV_dom hV_pt).trans ?_
    rw [integral_prod_mul (f := fun _ : Ξ ↦ (1 : ℝ))
      (g := fun ζ ↦ prob.C ^ 2 * ‖prob.dgEst x ζ - prob.dg x‖ ^ 2),
      integral_const, probReal_univ, one_smul, one_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (prob.hDgEst_var x) (sq_nonneg prob.C)
  have heq_int : ∫ p : Ξ × Ζ, ‖(prob.dgEst x p.2).adjoint (prob.gradfEst u p.1) -
        (prob.dg x).adjoint (prob.gradf u)‖ ^ 2 ∂(μ.prod ν) =
      ∫ p : Ξ × Ζ, ‖U p‖ ^ 2 ∂(μ.prod ν) + 2 * ∫ p : Ξ × Ζ, ⟪U p, V p.2⟫ ∂(μ.prod ν) +
        ∫ p : Ξ × Ζ, ‖V p.2‖ ^ 2 ∂(μ.prod ν) := by
    calc ∫ p : Ξ × Ζ, ‖(prob.dgEst x p.2).adjoint (prob.gradfEst u p.1) -
            (prob.dg x).adjoint (prob.gradf u)‖ ^ 2 ∂(μ.prod ν)
        = ∫ p : Ξ × Ζ, ((‖U p‖ ^ 2 + 2 * ⟪U p, V p.2⟫) + ‖V p.2‖ ^ 2) ∂(μ.prod ν) :=
          integral_congr_ae (Eventually.of_forall hsplit_eq)
      _ = ∫ p : Ξ × Ζ, (‖U p‖ ^ 2 + 2 * ⟪U p, V p.2⟫) ∂(μ.prod ν) +
            ∫ p : Ξ × Ζ, ‖V p.2‖ ^ 2 ∂(μ.prod ν) :=
          integral_add (f := fun p ↦ ‖U p‖ ^ 2 + 2 * ⟪U p, V p.2⟫) (g := fun p ↦ ‖V p.2‖ ^ 2)
            (hU_sq_int.add (hcross_int.const_mul 2)) hV_sq_int
      _ = ∫ p : Ξ × Ζ, ‖U p‖ ^ 2 ∂(μ.prod ν) + 2 * ∫ p : Ξ × Ζ, ⟪U p, V p.2⟫ ∂(μ.prod ν) +
            ∫ p : Ξ × Ζ, ‖V p.2‖ ^ 2 ∂(μ.prod ν) := by
          rw [integral_add (f := fun p ↦ ‖U p‖ ^ 2) (g := fun p ↦ 2 * ⟪U p, V p.2⟫)
            hU_sq_int (hcross_int.const_mul 2), integral_const_mul]
  rw [heq_int, hcross_zero, mul_zero, add_zero]
  linarith

/-- Smoothness difference bound `≤ 2 * C² * L² * ‖x₁ - x₀‖² + 2 * C² * L² * ‖u₁ - u₀‖²` for
`(dgEst x ζ)† (gradfEst u ξ)` under `μ.prod ν`. -/
theorem compositional_hEst_smooth_sq_le (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν)
    (x₁ x₀ : H₁) (u₁ u₀ : H₂) :
    ∫ p : Ξ × Ζ, ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
        (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2 ∂(μ.prod ν) ≤
      2 * prob.C ^ 2 * prob.L ^ 2 * ‖x₁ - x₀‖ ^ 2 +
        2 * prob.C ^ 2 * prob.L ^ 2 * ‖u₁ - u₀‖ ^ 2 := by
  have h1_int := (compositional_hEst_sq_le prob x₁ u₁).1
  have h0_int := (compositional_hEst_sq_le prob x₀ u₀).1
  have hsm : StronglyMeasurable fun p : Ξ × Ζ ↦
      (prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
        (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1) :=
    ((compositional_hEst_caratheodory prob).2 (x₁, u₁)).sub
      ((compositional_hEst_caratheodory prob).2 (x₀, u₀))
  have hdiff_dom : Integrable (fun p : Ξ × Ζ ↦
      2 * ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1)‖ ^ 2 +
        2 * ‖(prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2) (μ.prod ν) :=
    (h1_int.const_mul 2).add (h0_int.const_mul 2)
  have hdiff_int : Integrable (fun p : Ξ × Ζ ↦
      ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
        (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2) (μ.prod ν) :=
    hdiff_dom.mono' (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sub_eq_add_neg, norm_neg] using compositional_norm_add₂_sq_le
        ((prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1))
        (-((prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1))))
  have ha_int : Integrable (fun p : Ξ × Ζ ↦
      ‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2‖ ^ 2)
      (μ.prod ν) :=
    (((prob.hGradfEst_L2 u₁).sub (prob.hGradfEst_L2 u₀)).integrable_norm_pow (by norm_num)).mul_prod
      ((prob.hDgEst_L2 x₁).integrable_norm_pow (by norm_num))
  have hb_int : Integrable (fun p : Ξ × Ζ ↦
      ‖prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ ^ 2)
      (μ.prod ν) :=
    ((prob.hGradfEst_L2 u₀).integrable_norm_pow (by norm_num)).mul_prod
      (((prob.hDgEst_L2 x₁).sub (prob.hDgEst_L2 x₀)).integrable_norm_pow (by norm_num))
  have hpt : ∀ p : Ξ × Ζ,
      ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
        (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2 ≤
      2 * (‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2‖ ^ 2) +
        2 * (‖prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ ^ 2) :=
    fun p ↦ by
      have hsplit : (prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
          (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1) =
          (prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1) +
            (prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1) := by
        simp only [map_sub, sub_apply]; abel
      have h1 : ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1)‖ ≤
          ‖prob.dgEst x₁ p.2‖ * ‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map]
      have h2 : ‖(prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ≤
          ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ * ‖prob.gradfEst u₀ p.1‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map]
      rw [hsplit]
      have hp1 : 2 * ‖(prob.dgEst x₁ p.2).adjoint
            (prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1)‖ ^ 2 ≤
          2 * (‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2‖ ^ 2) := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
      have hp2 : 2 * ‖(prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2 ≤
          2 * (‖prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ ^ 2) := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
      exact (compositional_norm_add₂_sq_le _ _).trans (add_le_add hp1 hp2)
  have hint : ∫ p : Ξ × Ζ, ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
        (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2 ∂(μ.prod ν) ≤
      2 * ((∫ ξ, ‖prob.gradfEst u₁ ξ - prob.gradfEst u₀ ξ‖ ^ 2 ∂μ) *
          (∫ ζ, ‖prob.dgEst x₁ ζ‖ ^ 2 ∂ν)) +
        2 * ((∫ ξ, ‖prob.gradfEst u₀ ξ‖ ^ 2 ∂μ) *
          (∫ ζ, ‖prob.dgEst x₁ ζ - prob.dgEst x₀ ζ‖ ^ 2 ∂ν)) := by
    calc ∫ p : Ξ × Ζ, ‖(prob.dgEst x₁ p.2).adjoint (prob.gradfEst u₁ p.1) -
            (prob.dgEst x₀ p.2).adjoint (prob.gradfEst u₀ p.1)‖ ^ 2 ∂(μ.prod ν)
        ≤ ∫ p : Ξ × Ζ,
            (2 * (‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2‖ ^ 2) +
              2 * (‖prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ ^ 2))
            ∂(μ.prod ν) :=
          integral_mono hdiff_int ((ha_int.const_mul 2).add (hb_int.const_mul 2)) hpt
      _ = _ := by
          rw [integral_add
            (f := fun p : Ξ × Ζ ↦
              2 * (‖prob.gradfEst u₁ p.1 - prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2‖ ^ 2))
            (g := fun p : Ξ × Ζ ↦
              2 * (‖prob.gradfEst u₀ p.1‖ ^ 2 * ‖prob.dgEst x₁ p.2 - prob.dgEst x₀ p.2‖ ^ 2))
            (ha_int.const_mul 2) (hb_int.const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_prod_mul (f := fun ξ ↦ ‖prob.gradfEst u₁ ξ - prob.gradfEst u₀ ξ‖ ^ 2)
              (g := fun ζ ↦ ‖prob.dgEst x₁ ζ‖ ^ 2),
            integral_prod_mul (f := fun ξ ↦ ‖prob.gradfEst u₀ ξ‖ ^ 2)
              (g := fun ζ ↦ ‖prob.dgEst x₁ ζ - prob.dgEst x₀ ζ‖ ^ 2)]
  have hbd1 : (∫ ξ, ‖prob.gradfEst u₁ ξ - prob.gradfEst u₀ ξ‖ ^ 2 ∂μ) *
      (∫ ζ, ‖prob.dgEst x₁ ζ‖ ^ 2 ∂ν) ≤ prob.L ^ 2 * ‖u₁ - u₀‖ ^ 2 * prob.C ^ 2 :=
    mul_le_mul (prob.hGradfEst_smooth u₁ u₀) (prob.hDgEst_sq x₁)
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  have hbd2 : (∫ ξ, ‖prob.gradfEst u₀ ξ‖ ^ 2 ∂μ) *
      (∫ ζ, ‖prob.dgEst x₁ ζ - prob.dgEst x₀ ζ‖ ^ 2 ∂ν) ≤
      prob.C ^ 2 * (prob.L ^ 2 * ‖x₁ - x₀‖ ^ 2) :=
    mul_le_mul (prob.hGradfEst_sq u₀) (prob.hDgEst_smooth x₁ x₀)
      (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg prob.C)
  linarith

end ProductHEstBounds

end Papers.arxiv_2406_01959

end
