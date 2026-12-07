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

public import Papers.arxiv_2406_01959.Compositional.Adaptedness

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Compositional Ada-STORM: Inner Estimator `u_t - g(x_t)` Recursion

Shared scalar/integral helpers and weighted/unweighted STORM error bounds for the inner value
estimator `u_t - g(x_t)` in Compositional STORM (`arXiv:2406.01959v2`, Appendix C,
`eq. 912-919`).

## Main declarations

* `Papers.arxiv_2406_01959.compositionalStorm_u_weighted_error_sum_le`,
  `Papers.arxiv_2406_01959.compositionalStorm_u_unweighted_error_sum_le`: weighted and unweighted
  `u_t - g(x_t)` STORM error telescoping bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section SharedHelpers

/-- Sum of adaptive step sizes over `Finset.range T` is bounded by `(adaStormBeta T)⁻¹`. -/
lemma compositional_sum_eta_le_beta_inv {H₁ H₂ Ξ Ζ Ω : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {x₀ : H₁} {gEst : H₁ → Ζ → H₂} {dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)}
    {gradfEst : H₂ → Ξ → H₂} {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    ∑ t ∈ Finset.range T,
        compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω ≤
      (adaStormBeta T)⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  calc ∑ t ∈ Finset.range T,
        compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω
      ≤ ∑ _t ∈ Finset.range T, (adaStormM T)⁻¹ :=
        Finset.sum_le_sum fun t _ ↦
          compositionalStormEta_le_inv hT hα x₀ gEst dgEst gradfEst ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω
    _ = (T : ℝ) * (T : ℝ) ^ (-1 / 3 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, adaStormM_def,
          ← Real.rpow_neg hT_pos.le]; congr 2; norm_num
    _ = (T : ℝ) ^ (2 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    _ = (adaStormBeta T)⁻¹ := by
        rw [adaStormBeta_def, ← Real.rpow_neg hT_pos.le]; congr 1; norm_num

/-- Bound `(adaStormBeta T)⁻¹ / (adaStormB₀ T : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ)` for `1 ≤ T`. -/
lemma compositional_beta_inv_div_B₀_le {T : ℕ} (hT : 1 ≤ T) :
    (adaStormBeta T)⁻¹ / (adaStormB₀ T : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hB₀_pos : (0 : ℝ) < adaStormB₀ T := Nat.cast_pos.2 (adaStormB₀_pos hT)
  rw [show (adaStormBeta T)⁻¹ = (T : ℝ) ^ (2 / 3 : ℝ) by
      rw [adaStormBeta_def, ← Real.rpow_neg hT_pos.le]; congr 1; norm_num,
    div_le_iff₀ hB₀_pos]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Nat.le_ceil _)
    (Real.rpow_nonneg hT_pos.le (1 / 3 : ℝ)))
  rw [← Real.rpow_add hT_pos]; congr 1; norm_num

/-- Identity `(T : ℝ) * adaStormBeta T = (T : ℝ) ^ (1 / 3 : ℝ)` for `1 ≤ T`. -/
lemma compositional_T_mul_beta {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) * adaStormBeta T = (T : ℝ) ^ (1 / 3 : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  rw [adaStormBeta_def]
  conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
  rw [← Real.rpow_add hT_pos]; congr 1; norm_num

private lemma compositional_integral_le_add₃_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g a b c : Ω → ℝ} (hg : Integrable g P) (ha : Integrable a P)
    (hb : Integrable b P) (hc : Integrable c P) (hle : g ≤ᵐ[P] fun ω ↦ a ω + b ω + c ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  calc ∫ ω, g ω ∂P ≤ ∫ ω, (a ω + b ω + c ω) ∂P := integral_mono_ae hg (hab.add hc) hle
    _ = ∫ ω, (a ω + b ω) ∂P + ∫ ω, c ω ∂P := integral_add hab hc
    _ = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by rw [integral_add ha hb]

private lemma compositional_integral_le_add₄_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g a b c d : Ω → ℝ} (hg : Integrable g P) (ha : Integrable a P)
    (hb : Integrable b P) (hc : Integrable c P) (hd : Integrable d P)
    (hle : g ≤ᵐ[P] fun ω ↦ a ω + b ω + c ω + d ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, d ω ∂P := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  have habc : Integrable (fun ω ↦ a ω + b ω + c ω) P := hab.add hc
  calc ∫ ω, g ω ∂P ≤ ∫ ω, (a ω + b ω + c ω + d ω) ∂P := integral_mono_ae hg (habc.add hd) hle
    _ = ∫ ω, (a ω + b ω + c ω) ∂P + ∫ ω, d ω ∂P := integral_add habc hd
    _ = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, d ω ∂P := by
        rw [integral_add hab hc, integral_add ha hb]

private lemma compositional_integral_norm_sub_mean_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : Ω → E} {c : E} (hU_L2 : MemLp U 2 P)
    (hU_mean : ∫ ω, U ω ∂P = c) :
    ∫ ω, ‖U ω - c‖ ^ 2 ∂P ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P := by
  have hce_bot : P[U | ⊥] =ᵐ[P] fun _ ↦ c := by
    rw [condExp_bot' U]
    exact Eventually.of_forall fun _ ↦ by
      rw [hU_mean, measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_smul]
  have h1 := integral_mono_ae integrable_condExp integrable_condExp
    (ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le (bot_le : ⊥ ≤ mΩ)
      hU_L2 stronglyMeasurable_const (memLp_const c) hce_bot)
  rwa [integral_condExp bot_le, integral_condExp bot_le] at h1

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

end SharedHelpers

/-! ### 1. Inner estimator `u_t - g(x_t)` recursion -/

section InnerUErrors

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma compositionalStorm_u_init_sq_le (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν)
    {T : ℕ} (hT : 1 ≤ T) (α : ℝ) {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ}
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} (ζ_u ζ_v : ℕ → Ω → Ζ) (ξ : ℕ → Ω → Ξ)
    (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν)
    (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P) :
    ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω -
      prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω)‖ ^ 2 ∂P ≤
      prob.σ ^ 2 / (adaStormB₀ T : ℝ) := by
  let Y : Fin (adaStormB₀ T) → Ω → H₂ := fun i ω ↦ prob.gEst prob.x₀ (ζ_u0 i ω)
  have hY_meas : ∀ i, StronglyMeasurable (Y i) := fun i ↦
    (prob.hGEst_meas prob.x₀).comp_measurable (hζu0_meas i)
  have hIndep₀ : iIndepFun ζ_u0 P := by
    have hinj : Function.Injective (CompositionalOracleIdx.zu0 (B₀ := adaStormB₀ T)) :=
      fun _ _ h ↦ CompositionalOracleIdx.zu0.inj h
    have hcomp : iIndepFun (fun i ω ↦ Sum.inl (ζ_u0 i ω) :
        Fin (adaStormB₀ T) → Ω → Ζ ⊕ Ξ) P := hIndep.precomp hinj
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets ↦ by
      have hres := hcomp.measure_inter_preimage_eq_mul S (sets := fun i ↦ Sum.inl '' sets i)
        fun i hi ↦ MeasurableSet.inl_image (hsets i hi)
      have hpre : ∀ i, (fun ω ↦ Sum.inl (ζ_u0 i ω) : Ω → Ζ ⊕ Ξ) ⁻¹' (Sum.inl '' sets i) =
          ζ_u0 i ⁻¹' sets i := fun i ↦ by
        ext ω; simp [Set.mem_preimage, Set.mem_image]
      simpa only [hpre] using hres
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦ by
    have hL2 : MemLp (prob.gEst prob.x₀) 2 (P.map (ζ_u0 i)) := by
      rw [hζu0_map i]; exact prob.hGEst_L2 prob.x₀
    exact (memLp_map_measure_iff hL2.aestronglyMeasurable (hζu0_meas i).aemeasurable).1 hL2
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = prob.g prob.x₀ := fun i ↦ by
    rw [← integral_map (hζu0_meas i).aemeasurable (prob.hGEst_meas prob.x₀).aestronglyMeasurable,
      hζu0_map i, prob.hGEst_unbiased prob.x₀]
  have hY_var : ∀ i, ∫ ω, ‖Y i ω - prob.g prob.x₀‖ ^ 2 ∂P ≤ prob.σ ^ 2 := fun i ↦ by
    let g : Ζ → ℝ := fun z ↦ ‖prob.gEst prob.x₀ z - prob.g prob.x₀‖ ^ 2
    have hg : StronglyMeasurable g :=
      ((prob.hGEst_meas prob.x₀).sub stronglyMeasurable_const).norm.pow 2
    rw [← integral_map (hζu0_meas i).aemeasurable hg.aestronglyMeasurable (f := g), hζu0_map i]
    exact prob.hGEst_var prob.x₀
  simpa only [compositionalStormU_zero, compositionalStormX_zero] using
    ProbabilityTheory.integral_norm_avg_sub_sq_le (adaStormB₀_pos hT) hY_meas hY_L2 hY_mean
      (fun _ _ hij ↦ (hIndep₀.indepFun hij).comp
        (prob.hGEst_meas prob.x₀).measurable (prob.hGEst_meas prob.x₀).measurable) hY_var

private lemma compositionalStorm_u_one_step_condExp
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
      prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω)‖ ^ 2 |
      compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
        hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas t] ≤ᵐ[P]
    fun ω ↦ (1 - adaStormBeta T) *
        ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 +
      2 * (prob.C ^ 2 * ((compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
        ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2)) +
      2 * (adaStormBeta T) ^ 2 * prob.σ ^ 2 := by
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
  let e : ℕ → Ω → H₂ := fun k ω ↦ u k ω - prob.g (x k ω)
  obtain ⟨_, hxt_meas, hut_meas, hxt1_meas, _, _, _, hxt_L2, _, hxt1_L2, _⟩ :=
    compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t t le_rfl
  have het_meas : StronglyMeasurable[ℱ t] (e t) := by
    let : MeasurableSpace Ω := ℱ t
    exact (hut_meas.sub (prob.continuous_g.measurable.comp hxt_meas)).stronglyMeasurable
  have het_L2 : MemLp (e t) 2 P :=
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t).1
  have hind := compositional_indep_zu hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hIndep t
  let φ₁ : H₁ × H₁ → Ζ → H₂ := fun p z ↦
    (prob.gEst p.1 z - prob.gEst p.2 z) - (prob.g p.1 - prob.g p.2)
  let φ₂ : H₁ → Ζ → H₂ := fun a z ↦ prob.gEst a z - prob.g a
  let X₁ : Ω → H₁ × H₁ := fun ω ↦ (x (t + 1) ω, x t ω)
  let δ₁ : Ω → H₂ := fun ω ↦ φ₁ (X₁ ω) (ζ_u t ω)
  let δ₂ : Ω → H₂ := fun ω ↦ φ₂ (x t ω) (ζ_u t ω)
  have hX₁_meas : Measurable[ℱ t] X₁ := hxt1_meas.prodMk hxt_meas
  have hφ₁_cont : ∀ z, Continuous (fun p : H₁ × H₁ ↦ φ₁ p z) := fun z ↦
    (((prob.hGEst_cont z).comp continuous_fst).sub ((prob.hGEst_cont z).comp continuous_snd)).sub
      ((prob.continuous_g.comp continuous_fst).sub (prob.continuous_g.comp continuous_snd))
  have hφ₁_meas : ∀ p : H₁ × H₁, StronglyMeasurable (φ₁ p) := fun p ↦
    ((prob.hGEst_meas p.1).sub (prob.hGEst_meas p.2)).sub stronglyMeasurable_const
  have hφ₁_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₁_cont hφ₁_meas
  have hφ₂_cont : ∀ z, Continuous (fun a : H₁ ↦ φ₂ a z) := fun z ↦
    (prob.hGEst_cont z).sub prob.continuous_g
  have hφ₂_meas : ∀ a : H₁, StronglyMeasurable (φ₂ a) := fun a ↦
    (prob.hGEst_meas a).sub stronglyMeasurable_const
  have hφ₂_sm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ₂_cont hφ₂_meas
  have hφ₁_int : ∀ p : H₁ × H₁, Integrable (fun z ↦ ‖φ₁ p z‖ ^ 2) (P.map (ζ_u t)) := fun p ↦ by
    rw [hζu_map t]
    exact (((prob.hGEst_L2 p.1).sub (prob.hGEst_L2 p.2)).sub (memLp_const _)).integrable_norm_pow
      (by norm_num)
  have hφ₁_bd :
      ∀ p : H₁ × H₁, ∫ z, ‖φ₁ p z‖ ^ 2 ∂(P.map (ζ_u t)) ≤ prob.C ^ 2 * ‖p.1 - p.2‖ ^ 2 :=
    fun p ↦ by
      rw [hζu_map t]
      have hmean : ∫ z, (prob.gEst p.1 z - prob.gEst p.2 z) ∂ν = prob.g p.1 - prob.g p.2 := by
        rw [integral_sub ((prob.hGEst_L2 p.1).integrable one_le_two)
          ((prob.hGEst_L2 p.2).integrable one_le_two), prob.hGEst_unbiased, prob.hGEst_unbiased]
      exact (compositional_integral_norm_sub_mean_sq_le
        ((prob.hGEst_L2 p.1).sub (prob.hGEst_L2 p.2)) hmean).trans (prob.hGEst_lip p.1 p.2)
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
  have hδ₁_zero : P[δ₁ | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (ℱ.le t) hX₁_meas (hζu_meas t) hind hφ₁_cont hφ₁_meas (hδ₁_L2.integrable one_le_two)]
      with ω hω
    rw [hω, Pi.zero_apply, hζu_map t]; dsimp only [φ₁]
    have h12 : Integrable (fun z ↦ prob.gEst (X₁ ω).1 z - prob.gEst (X₁ ω).2 z) ν :=
      ((prob.hGEst_L2 (X₁ ω).1).sub (prob.hGEst_L2 (X₁ ω).2)).integrable one_le_two
    rw [integral_sub h12 (integrable_const _),
      integral_sub ((prob.hGEst_L2 (X₁ ω).1).integrable one_le_two)
        ((prob.hGEst_L2 (X₁ ω).2).integrable one_le_two),
      prob.hGEst_unbiased, prob.hGEst_unbiased, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hδ₂_zero : P[δ₂ | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory
      (ℱ.le t) hxt_meas (hζu_meas t) hind hφ₂_cont hφ₂_meas (hδ₂_L2.integrable one_le_two)]
      with ω hω
    rw [hω, Pi.zero_apply, hζu_map t]; dsimp only [φ₂]
    rw [integral_sub ((prob.hGEst_L2 (x t ω)).integrable one_le_two) (integrable_const _),
      prob.hGEst_unbiased, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hstep : e (t + 1) =ᵐ[P] fun ω ↦ (1 - β) • e t ω + δ₁ ω + β • δ₂ ω :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [e, δ₁, δ₂, φ₁, φ₂, X₁, u, x, β]; rw [compositionalStormU_succ]; module
  have hstorm := ProbabilityTheory.condExp_storm_error_sq_le (ℱ.le t)
    (adaStormBeta_pos hT).le (adaStormBeta_le_one hT) het_meas het_L2 hδ₁_L2 hδ₂_L2
    hδ₁_zero hδ₂_zero hstep
  have hbd₁ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hX₁_meas
    (hζu_meas t) hind hφ₁_sm hφ₁_int hφ₁_bd (fun _ ↦ by positivity) hM₁_int
  have hbd₂ := ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep (ℱ.le t) hxt_meas
    (hζu_meas t) hind hφ₂_sm hφ₂_int hφ₂_bd (fun _ ↦ sq_nonneg prob.σ) (integrable_const _)
  filter_upwards [hstorm, hbd₁, hbd₂] with ω hst h1 h2
  have hdiff_sq : prob.C ^ 2 * ‖(X₁ ω).1 - (X₁ ω).2‖ ^ 2 =
      prob.C ^ 2 * ((η t ω) ^ 2 * ‖v t ω‖ ^ 2) := by
    dsimp only [X₁, x, η, v]
    rw [compositionalStormX_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _), mul_pow]
  rw [hdiff_sq] at h1
  dsimp only [δ₁, δ₂, e, η, v, x, β] at hst h1 h2
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * adaStormBeta T ^ 2)
  change P[fun ω ↦ ‖u (t + 1) ω - prob.g (x (t + 1) ω)‖ ^ 2 | ℱ t] ω ≤ _
  linarith

section PublicInner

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
/-- Weighted STORM finite-horizon inner error bound for `∑ η_t ‖u_t - g(x_t)‖²` (eq. 918–919).
-/
theorem compositionalStorm_u_weighted_error_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω *
        ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
          prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P ≤
      3 * prob.σ ^ 2 +
        (2 * prob.C ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 3 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let e : ℕ → Ω → H₂ := fun k ω ↦
    compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω -
    prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω)
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (e k) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).1
  have hη_nn : ∀ k ω, 0 ≤ η k ω := fun k ω ↦
    compositionalStormEta_nonneg hT _ _ _ _ _ _ _ _ _ _ _ _ _
  have hη_bd : ∀ k ω, η k ω ≤ (adaStormM T)⁻¹ := fun k ω ↦
    compositionalStormEta_le_inv hT hα _ _ _ _ _ _ _ _ _ _ _ _
  have hη_int := compositionalStorm_eta_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hη3v_int : ∀ k, Integrable (fun ω ↦ (η k ω) ^ 3 * ‖v k ω‖ ^ 2) P := fun k ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k 3
      (hml k k le_rfl).2.2.2.2.2.2.1
  have hηe_int : ∀ j k, Integrable (fun ω ↦ η j ω * ‖e k ω‖ ^ 2) P := fun j k ↦ by
    simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα
      hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map
      hζv_map hξ_map hIndep j 1 (he_L2 k)
  let A_seq : ℕ → ℝ := fun t ↦ prob.C ^ 2 * ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P
  let B_seq : ℕ → ℝ := fun t ↦ prob.σ ^ 2 * ∫ ω, η t ω ∂P
  have hstep : ∀ t < T, ∫ ω, η t ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hce := compositionalStorm_u_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le t)
      (hml t t le_rfl).2.2.2.2.2.1.stronglyMeasurable
      ((he_L2 (t + 1)).integrable_norm_pow (by norm_num)) (adaStormM T)⁻¹
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hη_nn t ω)]; exact hη_bd t ω)
    have hce_mul : P[fun ω ↦ η t ω * ‖e (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        (1 - β) * (η t ω * ‖e t ω‖ ^ 2) + 2 * (prob.C ^ 2 * ((η t ω) ^ 3 * ‖v t ω‖ ^ 2)) +
          2 * β ^ 2 * (prob.σ ^ 2 * η t ω) := by
      filter_upwards [hpull, hce] with ω hp hc
      have hp' : P[(fun ω ↦ η t ω * ‖e (t + 1) ω‖ ^ 2) | ℱ t] ω =
          η t ω * P[(fun ω ↦ ‖e (t + 1) ω‖ ^ 2) | ℱ t] ω := hp
      rw [hp']; exact (mul_le_mul_of_nonneg_left hc (hη_nn t ω)).trans_eq (by ring)
    have hint := compositional_integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      ((hηe_int t t).const_mul (1 - β)) (((hη3v_int t).const_mul (prob.C ^ 2)).const_mul 2)
      (((hη_int t).const_mul (prob.σ ^ 2)).const_mul (2 * β ^ 2)) hce_mul
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hint
    exact hint
  have htel := ProbabilityTheory.integral_storm_weighted_error_sum_le
    (adaStormBeta_pos hT) (T := T) (η := η) (e := e) (A := A_seq) (B := B_seq)
    (Eventually.of_forall (hη_nn 0)) (fun t _ ↦ Eventually.of_forall (hη_nn t))
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      compositionalStormEta_antitone hT hα prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω (Nat.le_succ t))
    (fun t _ ↦ hηe_int t t) (fun t _ ↦ hηe_int t (t + 1)) hstep
  have hinit_le : β⁻¹ * ∫ ω, η 0 ω * ‖e 0 ω‖ ^ 2 ∂P ≤ prob.σ ^ 2 := by
    have hint0 := integral_mono (hηe_int 0 0)
      ((he_L2 0).integrable_norm_pow (by norm_num) |>.const_mul (adaStormM T)⁻¹)
      fun ω ↦ mul_le_mul_of_nonneg_right (hη_bd 0 ω) (sq_nonneg _)
    rw [integral_const_mul] at hint0
    have hmul0 := mul_le_mul_of_nonneg_left
      (hint0.trans (mul_le_mul_of_nonneg_left (compositionalStorm_u_init_sq_le prob hT α ζ_u ζ_v ξ
        hζu0_meas hζu0_map hIndep) (inv_nonneg.2 (adaStormM_pos hT).le)))
      (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * ((adaStormM T)⁻¹ * (prob.σ ^ 2 / (adaStormB₀ T : ℝ))) =
      (β⁻¹ * (adaStormM T)⁻¹ / (adaStormB₀ T : ℝ)) * prob.σ ^ 2 by ring] at hmul0
    exact hmul0.trans ((mul_le_mul_of_nonneg_right (adaStormBeta_inv_mul_M_inv_div_B₀_le_one hT)
      (sq_nonneg prob.σ)).trans_eq (one_mul _))
  have hsum_η : ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P ≤ β⁻¹ := by
    have hpt : ∫ ω, ∑ t ∈ Finset.range T, η t ω ∂P ≤ β⁻¹ := by
      have h1 := integral_mono (integrable_finsetSum _ fun t _ ↦ hη_int t) (integrable_const β⁻¹)
        fun ω ↦ compositional_sum_eta_le_beta_inv hT hα ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω
      rwa [integral_const, probReal_univ, one_smul] at h1
    rwa [integral_finsetSum _ fun t _ ↦ hη_int t] at hpt
  have hB_bd : 2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P ≤ 2 * prob.σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_η
      (mul_nonneg (mul_nonneg zero_le_two (adaStormBeta_pos hT).le) (sq_nonneg prob.σ))
    rwa [show 2 * β * prob.σ ^ 2 * β⁻¹ = 2 * prob.σ ^ 2 by
      dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']] at h1
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ∂P +
        (2 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ∂P := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [A_seq, B_seq]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  linarith

include hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Unweighted finite-horizon inner error sum bound `∑ 𝔼[‖u_t - g(x_t)‖²]`. -/
theorem compositionalStorm_u_unweighted_error_sum_le :
    ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
        prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ^ 2 ∂P ≤
      3 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
        (2 * prob.C ^ 2 / adaStormBeta T) *
          ∑ t ∈ Finset.range T,
            ∫ ω, (compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) ^ 2 *
              ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
                T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ^ 2 ∂P := by
  let β := adaStormBeta T
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let e : ℕ → Ω → H₂ := fun k ω ↦
    compositionalStormU prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω -
    prob.g (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω)
  have hml := compositionalStorm_measurable_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (e k) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).1
  have hη2v_int : ∀ k, Integrable (fun ω ↦ (η k ω) ^ 2 * ‖v k ω‖ ^ 2) P := fun k ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k 2
      (hml k k le_rfl).2.2.2.2.2.2.1
  let A_seq : ℕ → ℝ := fun t ↦ prob.C ^ 2 * ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P
  let B_seq : ℕ → ℝ := fun _ ↦ prob.σ ^ 2
  have hstep : ∀ t < T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, ‖e t ω‖ ^ 2 ∂P + 2 * A_seq t + 2 * β ^ 2 * B_seq t := fun t _ ↦ by
    have hint := compositional_integral_le_add₃_ae (integrable_condExp (m := ℱ t))
      (((he_L2 t).integrable_norm_pow (by norm_num)).const_mul (1 - β))
      (((hη2v_int t).const_mul (prob.C ^ 2)).const_mul 2)
      (integrable_const (2 * β ^ 2 * prob.σ ^ 2))
      (compositionalStorm_u_one_step_condExp prob hT hα hζu0_meas hζv0_meas hξ0_meas
        hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t)
    rw [integral_condExp (ℱ.le t), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint
    exact hint
  have htel := ProbabilityTheory.integral_storm_error_sum_le
    (adaStormBeta_pos hT) (T := T) (e := e) (A := A_seq) (B := B_seq) (fun k _ ↦ he_L2 k) hstep
  have hinit : β⁻¹ * ∫ ω, ‖e 0 ω‖ ^ 2 ∂P ≤ prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (compositionalStorm_u_init_sq_le prob hT α ζ_u ζ_v ξ
      hζu0_meas hζu0_map hIndep) (inv_nonneg.2 (adaStormBeta_pos hT).le)
    rw [show β⁻¹ * (prob.σ ^ 2 / (adaStormB₀ T : ℝ)) =
      prob.σ ^ 2 * (β⁻¹ / (adaStormB₀ T : ℝ)) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (compositional_beta_inv_div_B₀_le hT)
      (sq_nonneg prob.σ))
  have hsum_B : ∑ _t ∈ Finset.range T, 2 * β * prob.σ ^ 2 =
      2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (T : ℝ) * (2 * β * prob.σ ^ 2) = 2 * prob.σ ^ 2 * ((T : ℝ) * β) := by ring
      _ = 2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by rw [compositional_T_mul_beta hT]
  have hsum_split : ∑ t ∈ Finset.range T, (2 * β⁻¹ * A_seq t + 2 * β * B_seq t) =
      (2 * prob.C ^ 2 / β) * ∑ t ∈ Finset.range T, ∫ ω, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P +
        2 * prob.σ ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Finset.sum_add_distrib]; dsimp only [A_seq, B_seq]
    rw [hsum_B, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; ring
  linarith

end PublicInner

end InnerUErrors

end Papers.arxiv_2406_01959

end
