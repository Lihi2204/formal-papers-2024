module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v1), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2404_10995.RolloutConstruct

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Non-Convex Clipped Performative SGD Convergence (Theorem 5 and Appendix D)

Formalizes the non-convex stationarity analysis of `PCSGD` on `ℝ^d` (`X = Set.univ`) from Section
3.1 (`\label{sec:anal}`, `main_arxiv.tex` lines 378–424) and Appendix D (`\label{app:noncvx}`,
lines 1113–1215) of
`arXiv:2404.10995v1`: `pcsgdNonConvexBiasDP`, `pcsgdNonConvexBias`, `pcsgd_nonConvex_dp_step_le`,
`pcsgd_nonConvex_dp_grad_sq_sum_le`, `pcsgd_nonConvex_grad_sq_sum_le` (`thm:nvcx`),
`pcsgd_nonConvex_uniform_stopping_le`, and `exists_thm_nvcx_literal_stepsize_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

universe u

section BiasConstants

/-- Non-convex stationarity bias constant `b(β, c)` with DP noise scale `σ_DP` on `ℝ^d`
(`def:b(eps)`, `main_arxiv.tex` lines 1120 & 1208, retaining `𝔼[‖ζ_{t+1}‖²] = d * σ_DP ^ 2`). -/
noncomputable def pcsgdNonConvexBiasDP (d : ℕ) (ℓ_max β σ₀ σ₁ σ_DP G c : ℝ) : ℝ :=
  ℓ_max * β * (Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) + 8 * (1 + σ₁ ^ 2) * ℓ_max * β) +
    2 * max (G - c) 0 ^ 2

/-- Definitional unfolding of `pcsgdNonConvexBiasDP`. -/
theorem pcsgdNonConvexBiasDP_def (d : ℕ) (ℓ_max β σ₀ σ₁ σ_DP G c : ℝ) :
    pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c =
      ℓ_max * β * (Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) + 8 * (1 + σ₁ ^ 2) * ℓ_max * β) +
        2 * max (G - c) 0 ^ 2 := rfl

/-- Non-convex stationarity bias constant `b(β, c)` without DP noise (`main_arxiv.tex` line 412). -/
noncomputable def pcsgdNonConvexBias (ℓ_max β σ₀ σ₁ G c : ℝ) : ℝ :=
  ℓ_max * β * (σ₀ + 8 * (1 + σ₁ ^ 2) * ℓ_max * β) + 2 * max (G - c) 0 ^ 2

/-- Definitional unfolding of `pcsgdNonConvexBias`. -/
theorem pcsgdNonConvexBias_def (ℓ_max β σ₀ σ₁ G c : ℝ) :
    pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c =
      ℓ_max * β * (σ₀ + 8 * (1 + σ₁ ^ 2) * ℓ_max * β) + 2 * max (G - c) 0 ^ 2 := rfl

/-- At `σ_DP = 0` and `0 ≤ σ₀`, `pcsgdNonConvexBiasDP` reduces to `pcsgdNonConvexBias`. -/
@[simp] theorem pcsgdNonConvexBiasDP_zero_noise {d : ℕ} {ℓ_max β σ₀ σ₁ G c : ℝ} (hσ₀ : 0 ≤ σ₀) :
    pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ 0 G c = pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c := by
  simp [pcsgdNonConvexBiasDP, pcsgdNonConvexBias, Real.sqrt_sq hσ₀]

/-- Non-negativity of `pcsgdNonConvexBiasDP` when `0 ≤ ℓ_max` and `0 ≤ β`. -/
theorem pcsgdNonConvexBiasDP_nonneg (d : ℕ) {ℓ_max β : ℝ} (hℓ : 0 ≤ ℓ_max) (hβ : 0 ≤ β)
    (σ₀ σ₁ σ_DP G c : ℝ) : 0 ≤ pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c := by
  rw [pcsgdNonConvexBiasDP_def]; positivity

/-- Non-negativity of `pcsgdNonConvexBias` when `0 ≤ ℓ_max`, `0 ≤ β`, and `0 ≤ σ₀`. -/
theorem pcsgdNonConvexBias_nonneg {ℓ_max β σ₀ : ℝ} (hℓ : 0 ≤ ℓ_max) (hβ : 0 ≤ β) (hσ₀ : 0 ≤ σ₀)
    (σ₁ G c : ℝ) : 0 ≤ pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c := by
  rw [pcsgdNonConvexBias_def]; positivity

end BiasConstants

/-! ### Appendix D non-convex PCSGD analysis with general DP noise (`lines 1113–1215`) -/

section AppendixDNonConvexDP

private lemma integrable_of_measurable_norm_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hB)

private lemma stronglyMeasurable_integral_param {S Z F : Type*} [MeasurableSpace S]
    [MeasurableSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : S → Measure Z} (hκ_meas : Measurable κ) (hκ_prob : ∀ s, IsProbabilityMeasure (κ s))
    {φ : S × Z → F} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable (fun s ↦ ∫ z, φ (s, z) ∂(κ s)) := by
  let K : Kernel S Z := { toFun := κ, measurable' := hκ_meas }
  have _ : IsMarkovKernel K := ⟨hκ_prob⟩
  exact StronglyMeasurable.integral_kernel_prod_right' (κ := K) hφ

private lemma integrable_expectedLoss_comp {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {ℓ_max : ℝ}
    (hD_meas : Measurable D) (hD_prob : ∀ θ_val, IsProbabilityMeasure (D θ_val))
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {u w : Ω → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hw : Measurable w) :
    (∀ θ₁ θ₂, Integrable (ℓ θ₁) (D θ₂)) ∧
      Integrable (fun ω ↦ expectedLoss D ℓ (u ω) (w ω)) P := by
  have hint_pt : ∀ θ₁ θ₂, Integrable (ℓ θ₁) (D θ₂) := fun θ₁ θ₂ ↦ by
    have _ := hD_prob θ₂
    exact integrable_of_measurable_norm_le (hℓ_meas.comp (measurable_const.prodMk measurable_id))
      fun z ↦ (Real.norm_eq_abs _).trans_le (hbd.2 θ₁ z)
  have hpair_sm := stronglyMeasurable_integral_param (hD_meas.comp measurable_snd)
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hD_prob p.2)
    (hℓ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨hint_pt, (integrable_const ℓ_max).mono'
    (hpair_sm.comp_measurable (hu.prodMk hw)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  have _ := hD_prob (w ω)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_pt _ _).norm
    (integrable_const ℓ_max) fun z ↦ (Real.norm_eq_abs _).trans_le (hbd.2 _ z)).trans ?_)
  rw [integral_const, probReal_univ, one_smul]

private lemma integral_norm_le_integral_sqrt_of_condExp_sq_le {d : ℕ} {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv_int : Integrable v P)
    (hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) {S : Ω → ℝ} (hS_sm : StronglyMeasurable[m] S)
    (hS_nn : ∀ ω, 0 ≤ S ω) {B : ℝ} (hS_le : ∀ ω, S ω ≤ B)
    (hce_le : P[fun ω ↦ ‖v ω‖ ^ 2 | m] ≤ᵐ[P] S) :
    Integrable (fun ω ↦ Real.sqrt (S ω)) P ∧ ∫ ω, ‖v ω‖ ∂P ≤ ∫ ω, Real.sqrt (S ω) ∂P := by
  have hS_meas : Measurable S := hS_sm.measurable.mono hm le_rfl
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (S ω)) P :=
    integrable_of_measurable_norm_le (Real.continuous_sqrt.measurable.comp hS_meas) fun ω ↦
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (hS_le ω))
  refine ⟨hsqrt_int, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let A : Ω → ℝ := fun ω ↦ Real.sqrt (S ω) + ε
  let Y : Ω → ℝ := fun ω ↦ 1 / (2 * A ω)
  have hA_pos : ∀ ω, 0 < A ω := fun ω ↦ add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ div_nonneg zero_le_one (mul_pos zero_lt_two (hA_pos ω)).le
  have hY_le : ∀ ω, ‖Y ω‖ ≤ 1 / (2 * ε) := fun ω ↦
    (Real.norm_of_nonneg (hY_nn ω)).trans_le <| one_div_le_one_div_of_le (mul_pos zero_lt_two hε)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) zero_le_two)
  have hY_sm : StronglyMeasurable[m] Y := (measurable_const.div (measurable_const.mul
    ((Real.continuous_sqrt.measurable.comp hS_sm.measurable).add
      measurable_const))).stronglyMeasurable
  have hY_meas : Measurable Y := hY_sm.measurable.mono hm le_rfl
  have hA_int : Integrable A P := hsqrt_int.add (integrable_const ε)
  have hYv_int : Integrable (fun ω ↦ Y ω * ‖v ω‖ ^ 2) P :=
    (hv_sq_int.const_mul (1 / (2 * ε))).mono'
      (hY_meas.stronglyMeasurable.aestronglyMeasurable.mul hv_sq_int.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hY_le ω) (sq_nonneg _))
  have hYS_le : ∀ ω, Y ω * S ω ≤ A ω / 2 := fun ω ↦ by
    have hSA : S ω ≤ A ω ^ 2 := by
      dsimp only [A]; nlinarith [Real.sq_sqrt (hS_nn ω), Real.sqrt_nonneg (S ω)]
    have hYA : Y ω * A ω ^ 2 = A ω / 2 := by
      dsimp only [Y]; have hne := (hA_pos ω).ne'; field_simp [hne]
    exact (mul_le_mul_of_nonneg_left hSA (hY_nn ω)).trans_eq hYA
  have hYS_int : Integrable (fun ω ↦ Y ω * S ω) P :=
    (hA_int.div_const 2).mono' (hY_meas.mul hS_meas).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (mul_nonneg (hY_nn ω) (hS_nn ω))).trans_le
        (hYS_le ω))
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hY_sm hv_sq_int (1 / (2 * ε))
    (ae_of_all _ hY_le)
  have hYv_le : ∫ ω, Y ω * ‖v ω‖ ^ 2 ∂P ≤ ∫ ω, A ω / 2 ∂P :=
    ((integral_condExp hm).symm.trans (integral_congr_ae hpull)).trans_le <|
      (integral_mono_ae (integrable_condExp.congr hpull) hYS_int
        (hce_le.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (hY_nn ω))).trans
        (integral_mono hYS_int (hA_int.div_const 2) hYS_le)
  have hpt : ∀ ω, ‖v ω‖ ≤ A ω / 2 + Y ω * ‖v ω‖ ^ 2 := fun ω ↦ by
    have hident : 2 * A ω * (A ω / 2 + Y ω * ‖v ω‖ ^ 2) = A ω ^ 2 + ‖v ω‖ ^ 2 := by
      dsimp only [Y]; have hne := (hA_pos ω).ne'; field_simp [hne]
    exact le_of_mul_le_mul_left
      ((by nlinarith [sq_nonneg (‖v ω‖ - A ω)] : 2 * A ω * ‖v ω‖ ≤ A ω ^ 2 + ‖v ω‖ ^ 2).trans_eq
        hident.symm) (mul_pos zero_lt_two (hA_pos ω))
  calc
    ∫ ω, ‖v ω‖ ∂P ≤ ∫ ω, (A ω / 2 + Y ω * ‖v ω‖ ^ 2) ∂P :=
      integral_mono hv_int.norm ((hA_int.div_const 2).add hYv_int) hpt
    _ = (∫ ω, A ω / 2 ∂P) + ∫ ω, Y ω * ‖v ω‖ ^ 2 ∂P := integral_add (hA_int.div_const 2) hYv_int
    _ ≤ (∫ ω, A ω / 2 ∂P) + ∫ ω, A ω / 2 ∂P := add_le_add le_rfl hYv_le
    _ = ∫ ω, A ω ∂P := by
      rw [← integral_add (hA_int.div_const 2) (hA_int.div_const 2)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = (∫ ω, Real.sqrt (S ω) ∂P) + ε := by
      dsimp only [A]
      rw [integral_add hsqrt_int (integrable_const ε), integral_const, probReal_univ, one_smul]

/-- **Single-step Appendix D stationarity descent (`main_arxiv.tex` line 1204)** on `X = Set.univ`
under A2, coupled A3, A4, A6, A7, and `L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2` (`0 ≤ γ (t + 1)`). -/
theorem pcsgd_nonConvex_dp_step_le {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c σ_DP : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c σ_DP γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hG : HasCoupledBoundedLossGrad Set.univ D g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) {t : ℕ} (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2) :
    (1 / 8 : ℝ) * γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, expectedLoss D ℓ (θ t ω) (θ t ω) ∂P -
          ∫ ω, expectedLoss D ℓ (θ (t + 1) ω) (θ (t + 1) ω) ∂P) +
        (L * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) / 2) * γ (t + 1) ^ 2 +
        pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c * γ (t + 1) := by
  rcases hrun with ⟨⟨hc, _⟩, hD_meas, hD_prob', _, hθ_ℱ, _, hz_meas, hζ_meas, hstep, hrect,
    hζ_indep, hζ_law⟩
  have hD_prob : ∀ θ_val, IsProbabilityMeasure (D θ_val) := fun x ↦ hD_prob' x (mem_univ x)
  have hg_int : ∀ θ_val, Integrable (g θ_val) (D θ_val) := fun θ_val ↦ by
    have _ := hD_prob θ_val
    exact (integrable_const G).mono'
      (hg_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      (hG.2 θ_val (mem_univ θ_val))
  let m : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ expectedGrad D g (θ t ω) (θ t ω)
  let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ clipVec c (g (θ t ω) (z (t + 1) ω))
  let v : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ u ω + ζ (t + 1) ω
  have hstep_diff : ∀ ω, θ (t + 1) ω - θ t ω = -(γ (t + 1) • v ω) := fun ω ↦ by
    rw [hstep t ω, pcsgdStep_univ]; abel
  have hθ_t_meas : Measurable (θ t) := (hθ_ℱ t).measurable.mono (ℱ.le t) le_rfl
  have hθ_t1_meas : Measurable (θ (t + 1)) := (hθ_ℱ (t + 1)).measurable.mono (ℱ.le (t + 1)) le_rfl
  obtain ⟨hℓ_int, hf_tt_int⟩ :=
    integrable_expectedLoss_comp P hD_meas hD_prob hbd hℓ_meas hθ_t_meas hθ_t_meas
  have hf_t1t_int := (integrable_expectedLoss_comp P hD_meas hD_prob hbd hℓ_meas hθ_t1_meas
    hθ_t_meas).2
  have hf_t1t1_int := (integrable_expectedLoss_comp P hD_meas hD_prob hbd hℓ_meas hθ_t1_meas
    hθ_t1_meas).2
  have hm_diag_sm := stronglyMeasurable_integral_param hD_meas hD_prob hg_meas.stronglyMeasurable
  have hm_ℱ : StronglyMeasurable[ℱ t] m := hm_diag_sm.comp_measurable (hθ_ℱ t).measurable
  have hm_meas : Measurable m := hm_ℱ.measurable.mono (ℱ.le t) le_rfl
  have hm_le : ∀ ω, ‖m ω‖ ≤ G := fun ω ↦ by
    have _ := hD_prob (θ t ω)
    exact norm_expectedGrad_diag_le_of_hasCoupledBoundedLossGrad hG (mem_univ (θ t ω))
  have hm_int : Integrable m P := integrable_of_measurable_norm_le hm_meas hm_le
  have hm_sq_int : Integrable (fun ω ↦ ‖m ω‖ ^ 2) P :=
    integrable_of_measurable_norm_le (hm_meas.norm.pow_const 2) fun ω ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hm_le ω) 2)
  have hu_meas : Measurable u :=
    (measurable_clipVec hc).comp (hg_meas.comp (hθ_t_meas.prodMk (hz_meas t)))
  have hu_int : Integrable u P :=
    integrable_of_measurable_norm_le hu_meas fun _ ↦ norm_clipVec_le hc
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    integrable_of_measurable_norm_le (hu_meas.norm.pow_const 2) fun _ ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le hc) 2)
  have hζ_lp : MemLp (ζ (t + 1)) 2 P := memLp_two_multivariateGaussianNoise (hζ_meas t) (hζ_law t)
  have hζ_int : Integrable (ζ (t + 1)) P := hζ_lp.integrable one_le_two
  have hζ_sq_int : Integrable (fun ω ↦ ‖ζ (t + 1) ω‖ ^ 2) P := hζ_lp.norm.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪u ω, ζ (t + 1) ω⟫_ℝ) P := by
    have hsm := ((measurable_const : Measurable fun _ : Ω ↦ (2 : ℝ)).mul
      (continuous_inner.measurable.comp (hu_meas.prodMk (hζ_meas t)))).stronglyMeasurable
    refine (hζ_int.norm.const_mul (2 * c)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [(abs_real_inner_le_norm (u ω) (ζ (t + 1) ω)).trans
      (mul_le_mul_of_nonneg_right (norm_clipVec_le hc) (norm_nonneg _))]
  have hv_int : Integrable v P := hu_int.add hζ_int
  have hv_expand : (fun ω ↦ ‖v ω‖ ^ 2) =
      fun ω ↦ (‖u ω‖ ^ 2 + 2 * ⟪u ω, ζ (t + 1) ω⟫_ℝ) + ‖ζ (t + 1) ω‖ ^ 2 :=
    funext fun ω ↦ norm_add_sq_real (u ω) (ζ (t + 1) ω)
  have hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    hv_expand ▸ ((hu_sq_int.add hcross_int).add hζ_sq_int)
  have hm_sub : ℱ t ≤ ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance := le_sup_left
  have hm₁_sub : ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance ≤ mΩ :=
    sup_le (ℱ.le t) (hz_meas t).comap_le
  have hu_m₁ : StronglyMeasurable[ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance] u :=
    ((measurable_clipVec hc).comp (hg_meas.comp (((hθ_ℱ t).measurable.mono hm_sub le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)))).stronglyMeasurable
  let S : Ω → ℝ := fun ω ↦ σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2 + (1 + σ₁ ^ 2) * ‖m ω‖ ^ 2
  have hce_sq : P[fun ω ↦ ‖v ω‖ ^ 2 | ℱ t] ≤ᵐ[P] S := by
    let φ_sq : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ‖clipVec c (g p.1 p.2)‖ ^ 2
    have hce_u := condExp_comp_eq_integral_of_condLaw (φ := φ_sq) (ℱ.le t) (hθ_ℱ t).measurable
      (hz_meas t) hD_meas hD_prob (hrect t)
      (((measurable_clipVec hc).comp hg_meas).norm.pow_const 2).stronglyMeasurable hu_sq_int
    have hce_cross : P[fun ω ↦ 2 * ⟪u ω, ζ (t + 1) ω⟫_ℝ | ℱ t] =ᵐ[P] 0 :=
      (condExp_smul (2 : ℝ) (fun ω ↦ ⟪u ω, ζ (t + 1) ω⟫_ℝ) (ℱ t) (μ := P)).trans
        ((condExp_inner_noise_ae_eq_zero hm_sub hm₁_sub hu_m₁ hu_int (hζ_indep t)
          (hζ_law t)).mono fun _ hω ↦ by simp [hω])
    have hce_ζ := condExp_norm_sq_noise_ae_eq hm_sub hm₁_sub (hζ_meas t) (hζ_indep t) (hζ_law t)
    have hce_sum : P[fun ω ↦ ‖v ω‖ ^ 2 | ℱ t] =ᵐ[P]
        (P[fun ω ↦ ‖u ω‖ ^ 2 | ℱ t] + P[fun ω ↦ 2 * ⟪u ω, ζ (t + 1) ω⟫_ℝ | ℱ t]) +
          P[fun ω ↦ ‖ζ (t + 1) ω‖ ^ 2 | ℱ t] := by
      rw [hv_expand]
      exact (condExp_add (hu_sq_int.add hcross_int) hζ_sq_int (ℱ t)).trans
        ((condExp_add hu_sq_int hcross_int (ℱ t)).add EventuallyEq.rfl)
    filter_upwards [hce_sum, hce_u, hce_cross, hce_ζ] with ω hsum hu_eq hcr_eq hζ_eq
    have _ := hD_prob (θ t ω)
    have hvar_diag := integral_norm_sq_grad_le_of_hasAffineGradVariance hvar (mem_univ (θ t ω))
      (mem_univ (θ t ω)) (hg_int (θ t ω))
    have hclip_int : Integrable (fun z_val ↦ ‖clipVec c (g (θ t ω) z_val)‖ ^ 2) (D (θ t ω)) :=
      hvar_diag.1.mono' (((measurable_clipVec hc).comp
        (hg_meas.comp (measurable_const.prodMk measurable_id))).norm.pow_const
        2).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
          (pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le_norm hc) 2))
    have hu_le := (integral_mono hclip_int hvar_diag.1 fun _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le_norm hc) 2).trans hvar_diag.2
    simp only [Pi.add_apply, Pi.zero_apply] at hsum hcr_eq hζ_eq
    rw [hsum, hcr_eq, hζ_eq]
    dsimp only [S, φ_sq, m, u] at hu_eq hu_le ⊢
    rw [hu_eq]; linarith [hu_le]
  have hmu_int : Integrable (fun ω ↦ ⟪m ω, u ω⟫_ℝ) P :=
    integrable_of_measurable_norm_le (continuous_inner.measurable.comp (hm_meas.prodMk hu_meas))
      fun ω ↦ (Real.norm_eq_abs _).trans_le <| (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hm_le ω) (norm_clipVec_le hc) (norm_nonneg _) hG.1)
  have hmζ_int : Integrable (fun ω ↦ ⟪m ω, ζ (t + 1) ω⟫_ℝ) P :=
    (hζ_int.norm.const_mul G).mono'
      (continuous_inner.measurable.comp
        (hm_meas.prodMk (hζ_meas t))).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le <|
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hm_le ω) (norm_nonneg _)))
  have hmv_eq : (fun ω ↦ ⟪m ω, v ω⟫_ℝ) = fun ω ↦ ⟪m ω, u ω⟫_ℝ + ⟪m ω, ζ (t + 1) ω⟫_ℝ :=
    funext fun _ ↦ inner_add_right _ _ _
  have hmv_int : Integrable (fun ω ↦ ⟪m ω, v ω⟫_ℝ) P := hmv_eq ▸ hmu_int.add hmζ_int
  have hinner_ge : (1 / 2 : ℝ) * (∫ ω, ‖m ω‖ ^ 2 ∂P) - 2 * max (G - c) 0 ^ 2 ≤
      ∫ ω, ⟪m ω, v ω⟫_ℝ ∂P := by
    have hmζ_zero : ∫ ω, ⟪m ω, ζ (t + 1) ω⟫_ℝ ∂P = 0 := by
      rw [← integral_condExp (ℱ.le t), integral_congr_ae (condExp_inner_noise_ae_eq_zero hm_sub
        hm₁_sub (hm_ℱ.mono hm_sub) hm_int (hζ_indep t) (hζ_law t))]; simp
    let φ_in : EuclideanSpace ℝ (Fin d) × Z → ℝ :=
      fun p ↦ ⟪expectedGrad D g p.1 p.1, clipVec c (g p.1 p.2)⟫_ℝ
    have hφ_in_sm : StronglyMeasurable φ_in :=
      (continuous_inner.measurable.comp ((hm_diag_sm.measurable.comp measurable_fst).prodMk
        ((measurable_clipVec hc).comp hg_meas))).stronglyMeasurable
    have hmu_tower := integral_comp_eq_integral_of_condLaw (φ := φ_in) (ℱ.le t) (hθ_ℱ t).measurable
      (hz_meas t) hD_meas hD_prob (hrect t) hφ_in_sm hmu_int
    have hcomm_pt : ∀ ω, ∫ z_val, φ_in (θ t ω, z_val) ∂(D (θ t ω)) =
        ⟪m ω, ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))⟫_ℝ := fun ω ↦ by
      have _ := hD_prob (θ t ω)
      have heq : (fun z_val ↦ φ_in (θ t ω, z_val)) =
          fun z_val ↦ (innerSL ℝ (m ω)) (clipVec c (g (θ t ω) z_val)) :=
        funext fun _ ↦ by simp [φ_in, m, innerSL_apply_apply]
      rw [heq, (innerSL ℝ (m ω)).integral_comp_comm (integrable_clipVec hc (hg_int (θ t ω))),
        innerSL_apply_apply]
    have hpt_ge : ∀ ω, (1 / 2 : ℝ) * ‖m ω‖ ^ 2 - 2 * max (G - c) 0 ^ 2 ≤
        ∫ z_val, φ_in (θ t ω, z_val) ∂(D (θ t ω)) := fun ω ↦ by
      have _ := hD_prob (θ t ω); rw [hcomm_pt ω]
      set mc : EuclideanSpace ℝ (Fin d) := ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))
      have hbias := norm_integral_clipVec_sub_le hc (hg_int (θ t ω)) (hG.2 (θ t ω) (mem_univ _))
      have hdecomp : ⟪m ω, mc⟫_ℝ = ‖m ω‖ ^ 2 + ⟪m ω, mc - m ω⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have hcs : -⟪m ω, mc - m ω⟫_ℝ ≤ ‖m ω‖ * max (G - c) 0 :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hbias (norm_nonneg _)))
      nlinarith [sq_nonneg (‖m ω‖ - max (G - c) 0), sq_nonneg (max (G - c) 0)]
    have hsm_in := stronglyMeasurable_integral_param hD_meas hD_prob hφ_in_sm
    have hinner_int_ω : Integrable (fun ω ↦ ∫ z_val, φ_in (θ t ω, z_val) ∂(D (θ t ω))) P := by
      refine integrable_of_measurable_norm_le (B := G * c) (hsm_in.measurable.comp hθ_t_meas)
        fun ω ↦ ?_
      have _ := hD_prob (θ t ω)
      have hclip_int := integrable_clipVec hc (hg_int (θ t ω))
      rw [Real.norm_eq_abs, hcomm_pt ω]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hm_le ω) ?_ (norm_nonneg _) hG.1)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hclip_int.norm
        (integrable_const c) fun _ ↦ norm_clipVec_le hc).trans ?_)
      rw [integral_const, probReal_univ, one_smul]
    have hmono := integral_mono (f := fun ω ↦ (1 / 2 : ℝ) * ‖m ω‖ ^ 2 - 2 * max (G - c) 0 ^ 2)
      ((hm_sq_int.const_mul (1 / 2)).sub (integrable_const _)) hinner_int_ω hpt_ge
    rw [integral_sub (hm_sq_int.const_mul (1 / 2)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    rw [hmv_eq, integral_add hmu_int hmζ_int, hmζ_zero, add_zero]
    exact hmono.trans_eq hmu_tower.symm
  have htan_int := integral_mono
    (g := fun ω ↦ (expectedLoss D ℓ (θ t ω) (θ t ω) - γ (t + 1) * ⟪m ω, v ω⟫_ℝ) +
      (L * γ (t + 1) ^ 2 / 2) * ‖v ω‖ ^ 2) hf_t1t_int
    ((hf_tt_int.sub (hmv_int.const_mul (γ (t + 1)))).add
      (hv_sq_int.const_mul (L * γ (t + 1) ^ 2 / 2))) fun ω ↦ by
    have _ := hD_prob (θ t ω)
    have h1 := hLip.expectedLoss_le_tangent (θ t ω) (θ (t + 1) ω) (θ t ω)
      (hℓ_int (θ t ω) (θ t ω)) (hℓ_int (θ (t + 1) ω) (θ t ω)) (hg_int (θ t ω))
    rw [hstep_diff ω, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_nn] at h1
    dsimp only [m]
    linarith [show (L / 2) * (γ (t + 1) * ‖v ω‖) ^ 2 = (L * γ (t + 1) ^ 2 / 2) * ‖v ω‖ ^ 2 by ring]
  rw [integral_add (f := fun ω ↦ expectedLoss D ℓ (θ t ω) (θ t ω) - γ (t + 1) * ⟪m ω, v ω⟫_ℝ)
      (g := fun ω ↦ (L * γ (t + 1) ^ 2 / 2) * ‖v ω‖ ^ 2)
      (hf_tt_int.sub (hmv_int.const_mul (γ (t + 1))))
      (hv_sq_int.const_mul (L * γ (t + 1) ^ 2 / 2)),
    integral_sub hf_tt_int (hmv_int.const_mul (γ (t + 1))),
    integral_const_mul, integral_const_mul] at htan_int
  have hS_sm : StronglyMeasurable[ℱ t] S :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hm_ℱ.norm.pow 2))
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ by dsimp only [S]; positivity
  have hS_le : ∀ ω, S ω ≤ σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2 + (1 + σ₁ ^ 2) * G ^ 2 := fun ω ↦ by
    dsimp only [S]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm_le ω) 2)
      (by positivity : 0 ≤ 1 + σ₁ ^ 2)]
  have hv_sq_le : ∫ ω, ‖v ω‖ ^ 2 ∂P ≤
      σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2 + (1 + σ₁ ^ 2) * ∫ ω, ‖m ω‖ ^ 2 ∂P := by
    have hS_int : Integrable S P := (integrable_const _).add (hm_sq_int.const_mul (1 + σ₁ ^ 2))
    refine ((integral_condExp (ℱ.le t)).symm.trans_le
      (integral_mono_ae integrable_condExp hS_int hce_sq)).trans_eq ?_
    dsimp only [S]
    rw [integral_add (integrable_const _) (hm_sq_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  have hmain_pre : (1 / 4 : ℝ) * γ (t + 1) * ∫ ω, ‖m ω‖ ^ 2 ∂P ≤
      (∫ ω, expectedLoss D ℓ (θ t ω) (θ t ω) ∂P - ∫ ω, expectedLoss D ℓ (θ (t + 1) ω) (θ t ω) ∂P) +
        2 * max (G - c) 0 ^ 2 * γ (t + 1) +
        (L * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) / 2) * γ (t + 1) ^ 2 := by
    have hL := hLip.nonneg
    have h1 := mul_le_mul_of_nonneg_left hinner_ge hγ_nn
    have h2 := mul_le_mul_of_nonneg_left hv_sq_le (by positivity : 0 ≤ L * γ (t + 1) ^ 2 / 2)
    have hcoef : (1 / 4 : ℝ) * γ (t + 1) ≤
        γ (t + 1) * (1 / 2 - L * (1 + σ₁ ^ 2) * γ (t + 1) / 2) := by nlinarith
    nlinarith [htan_int, h1, h2,
      mul_le_mul_of_nonneg_right hcoef (integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖m ω‖)]
  obtain ⟨hsqrtS_int, hv_norm_le⟩ := integral_norm_le_integral_sqrt_of_condExp_sq_le (ℱ.le t)
    hv_int hv_sq_int hS_sm hS_nn hS_le hce_sq
  have hshift_int : ∫ ω, expectedLoss D ℓ (θ (t + 1) ω) (θ (t + 1) ω) ∂P -
      ∫ ω, expectedLoss D ℓ (θ (t + 1) ω) (θ t ω) ∂P ≤
      ℓ_max * β * γ (t + 1) * ∫ ω, Real.sqrt (S ω) ∂P := by
    have h1 := integral_mono
      (f := fun ω ↦ expectedLoss D ℓ (θ (t + 1) ω) (θ (t + 1) ω) -
        expectedLoss D ℓ (θ (t + 1) ω) (θ t ω))
      (g := fun ω ↦ ℓ_max * β * γ (t + 1) * ‖v ω‖)
      (hf_t1t1_int.sub hf_t1t_int) (hv_int.norm.const_mul (ℓ_max * β * γ (t + 1))) fun ω ↦ by
      dsimp only
      have _ := hD_prob (θ (t + 1) ω); have _ := hD_prob (θ t ω)
      have htv := (le_abs_self _).trans
        (abs_expectedLoss_sub_expectedLoss_le_of_isTVSensitiveOn (θ := θ (t + 1) ω)
          hTV hbd (mem_univ (θ (t + 1) ω)) (mem_univ (θ t ω))
          (hℓ_meas.comp (measurable_const.prodMk measurable_id)))
      rw [hstep_diff ω, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn] at htv; linarith
    rw [integral_sub hf_t1t1_int hf_t1t_int, integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hv_norm_le
      (mul_nonneg (mul_nonneg hbd.1 hTV.1) hγ_nn))
  have hsqrt_int_le := integral_mono (f := fun ω ↦ ℓ_max * β * Real.sqrt (S ω))
    (g := fun ω ↦ ℓ_max * β * (Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) +
      8 * (1 + σ₁ ^ 2) * ℓ_max * β) + (1 / 8 : ℝ) * ‖m ω‖ ^ 2)
    (hsqrtS_int.const_mul (ℓ_max * β)) ((integrable_const _).add (hm_sq_int.const_mul (1 / 8)))
    fun ω ↦ by
    have ha : 0 ≤ σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2 := by positivity
    have hsub : Real.sqrt (S ω) ≤
        Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) + Real.sqrt (1 + σ₁ ^ 2) * ‖m ω‖ := by
      have hsq_le : S ω ≤
          (Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) + Real.sqrt (1 + σ₁ ^ 2) * ‖m ω‖) ^ 2 := by
        have h3 : 0 ≤ Real.sqrt (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) *
            (Real.sqrt (1 + σ₁ ^ 2) * ‖m ω‖) := by positivity
        dsimp only [S]; nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (by positivity : 0 ≤ 1 + σ₁ ^ 2)]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsub (mul_nonneg hbd.1 hTV.1)
    let p : ℝ := ℓ_max * β * Real.sqrt (1 + σ₁ ^ 2)
    have hp2 : p ^ 2 = (ℓ_max * β) ^ 2 * (1 + σ₁ ^ 2) := by
      dsimp only [p]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hyoung : p * ‖m ω‖ ≤ 8 * p ^ 2 + (1 / 8 : ℝ) * ‖m ω‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * p - ‖m ω‖ / 4), sq_nonneg p, sq_nonneg ‖m ω‖]
    rw [hp2] at hyoung; dsimp only [p] at hyoung; linarith
  rw [integral_const_mul, integral_add (integrable_const _) (hm_sq_int.const_mul (1 / 8)),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hsqrt_int_le
  have hγ_sqrt := mul_le_mul_of_nonneg_left hsqrt_int_le hγ_nn
  rw [pcsgdNonConvexBiasDP_def]; linarith

/-- **Appendix D Theorem (`main_arxiv.tex` lines 1113–1215, repaired step-size & dimension)**:
cumulative stationarity bound for `PCSGD` on `X = Set.univ` with privacy noise scale `σ_DP` under
A2, decision-coupled A3, A4, A6, A7, and `L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2`. -/
theorem pcsgd_nonConvex_dp_grad_sq_sum_le {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c σ_DP : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c σ_DP γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hG : HasCoupledBoundedLossGrad Set.univ D g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) (T : ℕ) (hγ_nn : ∀ t < T, 0 ≤ γ (t + 1))
    (hγ_le : ∀ t < T, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2) :
    ∑ t ∈ Finset.range T, γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      8 * (∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) +
        4 * L * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) * (∑ t ∈ Finset.range T, γ (t + 1) ^ 2) +
        8 * pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c * (∑ t ∈ Finset.range T, γ (t + 1)) := by
  have hD_prob : ∀ θ_val, IsProbabilityMeasure (D θ_val) := fun x ↦ hrun.2.2.1 x (mem_univ x)
  let F : ℕ → ℝ := fun t ↦ ∫ ω, expectedLoss D ℓ (θ t ω) (θ t ω) ∂P
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n, (F t - F (t + 1)) = F 0 - F n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : ∑ t ∈ Finset.range T,
      γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ∑ t ∈ Finset.range T, (8 * (F t - F (t + 1)) +
        4 * L * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 +
        8 * pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c * γ (t + 1)) :=
    Finset.sum_le_sum fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      have hst := pcsgd_nonConvex_dp_step_le hrun hLip hG hvar hTV hbd hℓ_meas hg_meas
        (hγ_nn t hlt) (hγ_le t hlt)
      dsimp only [F]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, htele T] at hsum
  have hθ0_meas : Measurable (θ 0) := (hrun.2.2.2.2.1 0).measurable.mono (ℱ.le 0) le_rfl
  have hθT_meas : Measurable (θ T) := (hrun.2.2.2.2.1 T).measurable.mono (ℱ.le T) le_rfl
  obtain ⟨hℓ_int, hf0_int⟩ :=
    integrable_expectedLoss_comp P hrun.2.1 hD_prob hbd hℓ_meas hθ0_meas hθ0_meas
  have hfT_int := (integrable_expectedLoss_comp P hrun.2.1 hD_prob hbd hℓ_meas hθT_meas hθT_meas).2
  have hFT_ge : ℓ_star ≤ F T := by
    simpa only [integral_const, probReal_univ, one_smul, F] using
      integral_mono (integrable_const ℓ_star) hfT_int fun ω ↦ by
        have _ := hD_prob (θ T ω)
        simpa only [integral_const, probReal_univ, one_smul, expectedLoss_apply] using
          integral_mono (integrable_const ℓ_star) (hℓ_int (θ T ω) (θ T ω))
            (hLip.loss_ge (mem_univ _))
  rw [integral_sub hf0_int (integrable_const ℓ_star), integral_const, probReal_univ, one_smul]
  linarith

/-- Specialization of `pcsgd_nonConvex_dp_grad_sq_sum_le` to `HasBoundedLossGrad Set.univ g G`. -/
theorem pcsgd_nonConvex_dp_grad_sq_sum_le_of_boundedLossGrad {d : ℕ} {Z Ω : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c σ_DP : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c σ_DP γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hG : HasBoundedLossGrad Set.univ g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) (T : ℕ) (hγ_nn : ∀ t < T, 0 ≤ γ (t + 1))
    (hγ_le : ∀ t < T, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2) :
    ∑ t ∈ Finset.range T, γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      8 * (∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) +
        4 * L * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) * (∑ t ∈ Finset.range T, γ (t + 1) ^ 2) +
        8 * pcsgdNonConvexBiasDP d ℓ_max β σ₀ σ₁ σ_DP G c * (∑ t ∈ Finset.range T, γ (t + 1)) :=
  pcsgd_nonConvex_dp_grad_sq_sum_le hrun hLip (hG.hasCoupledBoundedLossGrad D) hvar hTV hbd
    hℓ_meas hg_meas T hγ_nn hγ_le

end AppendixDNonConvexDP

/-! ### Main-text Theorem 5 (`thm:nvcx`) and uniform random stopping (`lines 404–420`) -/

section Theorem5AndUniformStopping

/-- **Repaired Theorem 5 (`thm:nvcx`, `main_arxiv.tex` lines 404–414)**: under A2, A3, A4, A6, A7
and `0 ≤ γ (t + 1)`, `L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2` (`t < T`), noiseless unconstrained
`PCSGD` (`σ_DP = 0`, `X = Set.univ`) satisfies `(thmeq:nvcx-pcsgd)`. -/
theorem pcsgd_nonConvex_grad_sq_sum_le {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c 0 γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hG : HasBoundedLossGrad Set.univ g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) (T : ℕ) (hγ_nn : ∀ t < T, 0 ≤ γ (t + 1))
    (hγ_le : ∀ t < T, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2) :
    ∑ t ∈ Finset.range T, γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      8 * (∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) +
        4 * L * σ₀ ^ 2 * (∑ t ∈ Finset.range T, γ (t + 1) ^ 2) +
        8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c * (∑ t ∈ Finset.range T, γ (t + 1)) := by
  simpa only [sq (0 : ℝ), mul_zero, add_zero, pcsgdNonConvexBiasDP_zero_noise hvar.1] using
    pcsgd_nonConvex_dp_grad_sq_sum_le_of_boundedLossGrad hrun hLip hG hvar hTV hbd hℓ_meas hg_meas
      T hγ_nn hγ_le

/-- **Constant-step average stationarity bound (`main_arxiv.tex` lines 417–420)** for `T ≥ 1`,
`γ (t + 1) = 1 / √T` (`t < T`), and `(2 * L * (1 + σ₁ ^ 2)) ^ 2 ≤ T`. -/
theorem pcsgd_nonConvex_uniform_stopping_avg_le {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c 0 γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hG : HasBoundedLossGrad Set.univ g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) {T : ℕ} (hT : 1 ≤ T)
    (hγ_eq : ∀ t < T, γ (t + 1) = 1 / Real.sqrt T)
    (hT_large : (2 * L * (1 + σ₁ ^ 2)) ^ 2 ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ((∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) + L * σ₀ ^ 2 / 2) *
          (8 / Real.sqrt T) + 8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hne : Real.sqrt T ≠ 0 := hrt_pos.ne'
  have hγ_nn : ∀ t < T, 0 ≤ γ (t + 1) := fun t ht ↦
    (hγ_eq t ht).trans_ge (div_nonneg zero_le_one hrt_pos.le)
  have hγ_le : ∀ t < T, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1 / 2 := fun t ht ↦ by
    rw [hγ_eq t ht, mul_one_div, div_le_iff₀ hrt_pos]; have hL := hLip.nonneg
    linarith [(Real.sqrt_sq (by positivity : 0 ≤ 2 * L * (1 + σ₁ ^ 2))).symm.trans_le
      (Real.sqrt_le_sqrt hT_large)]
  have hsum := pcsgd_nonConvex_grad_sq_sum_le hrun hLip hG hvar hTV hbd hℓ_meas hg_meas T
    hγ_nn hγ_le
  have hlhs : ∑ t ∈ Finset.range T, γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P =
      (1 / Real.sqrt T) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht ↦ by
      rw [hγ_eq t (Finset.mem_range.mp ht)]
  have hsum_γ : ∑ t ∈ Finset.range T, γ (t + 1) = Real.sqrt T := by
    rw [Finset.sum_congr rfl fun t ht ↦ hγ_eq t (Finset.mem_range.mp ht), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; field_simp [hne]; exact (Real.sq_sqrt hT_pos.le).symm
  have hsum_γ2 : ∑ t ∈ Finset.range T, γ (t + 1) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hγ_eq t (Finset.mem_range.mp ht)], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, one_div_pow, Real.sq_sqrt hT_pos.le, mul_one_div,
      div_self hT_pos.ne']
  rw [hlhs, hsum_γ, hsum_γ2, mul_one] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hrt_pos.le)
  have hlhs2 : (1 / Real.sqrt T) * ((1 / Real.sqrt T) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    rw [← mul_assoc, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hT_pos.le]
  have hrhs2 : (1 / Real.sqrt T) *
      (8 * (∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) + 4 * L * σ₀ ^ 2 +
        8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c * Real.sqrt T) =
      ((∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) + L * σ₀ ^ 2 / 2) *
          (8 / Real.sqrt T) + 8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c := by field_simp [hne]; ring
  rwa [hlhs2, hrhs2] at hmul

/-- **Uniform random-stopping corollary of Theorem 5 (`main_arxiv.tex` lines 417–420)** for
`τ : Ω → Fin T` uniformly distributed on `Fin T` and independent of `(θ 0, …, θ (T - 1))`. -/
theorem pcsgd_nonConvex_uniform_stopping_le {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ℓ_star G σ₀ σ₁ β ℓ_max c : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P Set.univ D g c 0 γ θ z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hG : HasBoundedLossGrad Set.univ g G)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hg_meas : Measurable (Function.uncurry g)) {T : ℕ} (hT : 1 ≤ T)
    (hγ_eq : ∀ t < T, γ (t + 1) = 1 / Real.sqrt T)
    (hT_large : (2 * L * (1 + σ₁ ^ 2)) ^ 2 ≤ (T : ℝ))
    {τ : Ω → Fin T} (hτ_indep : IndepFun τ (fun ω (i : Fin T) ↦ θ i ω) P)
    (hτ_unif : HasLaw τ (uniformOn (Set.univ : Set (Fin T))) P) :
    ∫ ω, ‖expectedGrad D g (θ (τ ω) ω) (θ (τ ω) ω)‖ ^ 2 ∂P ≤
      ((∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) + L * σ₀ ^ 2 / 2) *
          (8 / Real.sqrt T) + 8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c := by
  have havg := pcsgd_nonConvex_uniform_stopping_avg_le hrun hLip hG hvar hTV hbd hℓ_meas hg_meas
    hT hγ_eq hT_large
  have hD_prob : ∀ θ_val, IsProbabilityMeasure (D θ_val) := fun x ↦ hrun.2.2.1 x (mem_univ x)
  have hm_diag_sm := stronglyMeasurable_integral_param hrun.2.1 hD_prob hg_meas.stronglyMeasurable
  let Y : Ω → Fin T → EuclideanSpace ℝ (Fin d) := fun ω i ↦ θ i ω
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun i ↦ (hrun.2.2.2.2.1 i).measurable.mono (ℱ.le i) le_rfl
  let ind_i : Fin T → Fin T → ℝ := fun i k ↦ if k = i then 1 else 0
  let val_i : Fin T → (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun i x ↦ ‖expectedGrad D g (x i) (x i)‖ ^ 2
  have hval_meas : ∀ i : Fin T, Measurable (val_i i) := fun i ↦
    (hm_diag_sm.measurable.comp (measurable_pi_apply i)).norm.pow_const 2
  have hpt : ∀ ω, ‖expectedGrad D g (θ (τ ω) ω) (θ (τ ω) ω)‖ ^ 2 =
      ∑ i : Fin T, ind_i i (τ ω) * val_i i (Y ω) := fun ω ↦ by
    rw [Finset.sum_eq_single (τ ω)]; · simp [ind_i, val_i, Y]
    · exact fun i _ hi ↦ by simp [ind_i, hi.symm]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hterm_int : ∀ i : Fin T, Integrable (fun ω ↦ ind_i i (τ ω) * val_i i (Y ω)) P := fun i ↦ by
    have hind_aem : AEStronglyMeasurable (fun ω ↦ ind_i i (τ ω)) P :=
      (AEStronglyMeasurable.of_discrete (f := ind_i i)).comp_aemeasurable hτ_unif.aemeasurable
    have hval_aem : AEStronglyMeasurable (fun ω ↦ val_i i (Y ω)) P :=
      ((hval_meas i).comp hY_meas).stronglyMeasurable.aestronglyMeasurable
    refine (integrable_const (G ^ 2)).mono' (hind_aem.mul hval_aem) (ae_of_all _ fun ω ↦ ?_)
    have _ := hD_prob (θ i ω)
    have hval_le : val_i i (Y ω) ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_expectedGrad_le_of_hasBoundedLossGrad hG (mem_univ _)) 2
    by_cases hτi : τ ω = i
    · simp only [ind_i, hτi, ite_true, one_mul]
      exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le hval_le
    · simp only [ind_i, hτi, ite_false, zero_mul, norm_zero]; positivity
  have hind_prob : ∀ i : Fin T, ∫ ω, ind_i i (τ ω) ∂P = 1 / (T : ℝ) := fun i ↦ by
    have hcomp := hτ_unif.integral_comp (f := ind_i i) AEStronglyMeasurable.of_discrete
    have heq_ind : ind_i i = ({i} : Set (Fin T)).indicator 1 :=
      funext fun k ↦ by by_cases hk : k = i <;> simp [ind_i, hk]
    simp only [Function.comp_def] at hcomp
    rw [hcomp, heq_ind, integral_indicator_one (MeasurableSet.singleton i), Measure.real,
      uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hlhs_eq : ∫ ω, ‖expectedGrad D g (θ (τ ω) ω) (θ (τ ω) ω)‖ ^ 2 ∂P =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    simp_rw [hpt]; rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    have hfactor : ∀ i : Fin T, ∫ ω, ind_i i (τ ω) * val_i i (Y ω) ∂P =
        (1 / (T : ℝ)) * ∫ ω, ‖expectedGrad D g (θ i ω) (θ i ω)‖ ^ 2 ∂P := fun i ↦ by
      rw [hτ_indep.integral_fun_comp_mul_comp (f := ind_i i) (g := val_i i) hτ_unif.aemeasurable
        hY_meas.aemeasurable AEStronglyMeasurable.of_discrete
        (hval_meas i).stronglyMeasurable.aestronglyMeasurable, hind_prob i]
    simp_rw [hfactor]; rw [← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P)]
  rwa [hlhs_eq]

end Theorem5AndUniformStopping

section LiteralStepSizeCounterexample

/-- **Counterexample to the literal unscaled step-size condition of Theorem 5
(`thm:nvcx`, `main_arxiv.tex` lines 404–414)**: on `d = 1` with `ℓ(θ; z) = (1 + sin(10 θ_0)) / 2`,
`D(θ) = δ_0`, `L = 50`, `G = c = 5`, `σ₀ = σ₁ = β = 0`, `ℓ_max = 1`, `T = 1`, and `γ_t = 1 / 2`,
all hypotheses and `γ_t ≤ 1 / (2 * (1 + σ₁ ^ 2))` hold, yet RHS `= 4 < 25 / 2 =` LHS. -/
theorem exists_thm_nvcx_literal_stepsize_counterexample :
    ∃ (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (D : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (L ℓ_star G σ₀ σ₁ β ℓ_max c : ℝ) (γ : ℕ → ℝ) (θ z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (T : ℕ), IsProbabilityMeasure P ∧ 0 < d ∧ 0 < L ∧ 0 < G ∧ 0 < c ∧ 0 < ℓ_max ∧ 1 ≤ T ∧
      IsPCSGDRun ℱ P Set.univ D g c 0 γ θ z ζ ∧
      HasLipschitzLossGrad Set.univ ℓ g L ℓ_star ∧ HasBoundedLossGrad Set.univ g G ∧
      HasAffineGradVariance Set.univ D g σ₀ σ₁ ∧ IsTVSensitiveOn Set.univ D β ∧
      HasBoundedLoss ℓ ℓ_max ∧ Measurable (Function.uncurry ℓ) ∧ Measurable (Function.uncurry g) ∧
      (∀ t ≥ 1, 0 < γ t ∧ γ t ≤ 1 / (2 * (1 + σ₁ ^ 2))) ∧
      8 * (∫ ω, (expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - ℓ_star) ∂P) +
          4 * L * σ₀ ^ 2 * (∑ t ∈ Finset.range T, γ (t + 1) ^ 2) +
          8 * pcsgdNonConvexBias ℓ_max β σ₀ σ₁ G c * (∑ t ∈ Finset.range T, γ (t + 1)) <
        ∑ t ∈ Finset.range T, γ (t + 1) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e0 : E1 := EuclideanSpace.single (0 : Fin 1) 1
  let ℓ : E1 → E1 → ℝ := fun x _ ↦ (1 + Real.sin (10 * p0 x)) / 2
  let g : E1 → E1 → E1 := fun x _ ↦ (5 * Real.cos (10 * p0 x)) • e0
  let D : E1 → Measure E1 := fun _ ↦ Measure.dirac 0
  let μ₀ : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
  let S : E1 → PUnit.{u + 1} → E1 := fun _ _ ↦ 0
  let γ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hℓ_cont : Continuous (Function.uncurry ℓ) := (continuous_const.add
    (Real.continuous_sin.comp (continuous_const.mul (p0.continuous.comp continuous_fst)))).div_const
      2
  have hg_cont : Continuous (Function.uncurry g) := (continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul (p0.continuous.comp continuous_fst)))).smul continuous_const
  obtain ⟨Ω, mΩ, ℱ, P, hP, θ, z, ζ, hθ0, hrun⟩ := exists_isPCSGDRun_of_pushforward μ₀
    (X := (Set.univ : Set E1)) (S := S) (g := g) (c := 5) (σ_DP := 0) (γ := γ) (θ₀ := (0 : E1))
    measurable_const hg_cont.measurable (by norm_num) le_rfl (mem_univ _)
  have hD_eq : (fun x : E1 ↦ μ₀.map (S x)) = D := funext fun _ ↦ Measure.map_dirac PUnit.unit
  rw [hD_eq] at hrun
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [e0]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt hsq
  have hLip : HasLipschitzLossGrad Set.univ ℓ g 50 0 := by
    refine ⟨by norm_num, fun x _ ↦ ?_, fun x₁ _ x₂ _ z₁ z₂ ↦ ?_, fun x _ _ ↦ ?_⟩
    · have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + Real.sin (10 * u)) / 2)
          (5 * Real.cos (10 * p0 x)) (p0 x) :=
        ((((Real.hasDerivAt_sin (10 * p0 x)).comp (p0 x)
          ((hasDerivAt_id (p0 x)).const_mul 10)).const_add 1).div_const 2).congr_deriv (by ring)
      refine (hd1.comp_hasFDerivAt x p0.hasFDerivAt).congr_fderiv ?_; ext v
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]; dsimp only [g, e0]
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]; rfl
    · have hsub : g x₁ z₁ - g x₂ z₂ =
          (5 * (Real.cos (10 * p0 x₁) - Real.cos (10 * p0 x₂))) • e0 := by
        dsimp only [g]; rw [← sub_smul]; congr 1; ring
      have hcoord : |p0 x₁ - p0 x₂| ≤ ‖x₁ - x₂‖ := by
        rw [← map_sub, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x₁ - x₂) 0
      rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      have hcos := Real.abs_cos_sub_cos_le (10 * p0 x₁) (10 * p0 x₂)
      have habs2 : |10 * p0 x₁ - 10 * p0 x₂| = 10 * |p0 x₁ - p0 x₂| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
      linarith [@dist_nonneg _ _ z₁ z₂]
    · dsimp only [ℓ]; linarith [Real.neg_one_le_sin (10 * p0 x)]
  have hG : HasBoundedLossGrad Set.univ g 5 := ⟨by norm_num, fun x _ _ ↦ by
    dsimp only [g]; rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    linarith [Real.abs_cos_le_one (10 * p0 x)]⟩
  have hvar : HasAffineGradVariance Set.univ D g 0 0 := ⟨le_rfl, le_rfl, fun x₁ _ x₂ _ ↦ by
    have hzero : (fun z_val : E1 ↦ ‖g x₁ z_val - expectedGrad D g x₁ x₂‖ ^ 2) = 0 :=
      funext fun _ ↦ by simp [D, g, expectedGrad_apply]
    rw [hzero]; exact ⟨integrable_zero _ _ _, by simp⟩⟩
  have hTV : IsTVSensitiveOn Set.univ D 0 := ⟨le_rfl, fun _ _ _ _ ↦ by simp [D]⟩
  have hbd : HasBoundedLoss ℓ 1 := ⟨zero_le_one, fun x _ ↦ abs_le.mpr
    ⟨by dsimp only [ℓ]; linarith [Real.neg_one_le_sin (10 * p0 x)],
     by dsimp only [ℓ]; linarith [Real.sin_le_one (10 * p0 x)]⟩⟩
  refine ⟨1, Ω, mΩ, ℱ, P, D, ℓ, g, 50, 0, 5, 0, 0, 0, 1, 5, γ, θ, z, ζ, 1,
    hP, by decide, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    hrun, hLip, hG, hvar, hTV, hbd, hℓ_cont.measurable, hg_cont.measurable,
    fun _ _ ↦ ⟨by norm_num [γ], by norm_num [γ]⟩, ?_⟩
  have hexp_loss : ∀ ω, expectedLoss D ℓ (θ 0 ω) (θ 0 ω) - 0 = 1 / 2 := fun ω ↦ by
    rw [hθ0 ω, expectedLoss_apply]; simp [D, ℓ]
  have hexp_grad : ∀ ω, ‖expectedGrad D g (θ 0 ω) (θ 0 ω)‖ ^ 2 = 25 := fun ω ↦ by
    rw [hθ0 ω, expectedGrad_apply]
    simp only [D, integral_dirac, g, map_zero, mul_zero, Real.cos_zero, mul_one, norm_smul,
      he0_norm, Real.norm_eq_abs]; norm_num
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, hexp_loss, hexp_grad,
    integral_const, probReal_univ, smul_eq_mul, one_mul, pcsgdNonConvexBias_def, γ]; norm_num

end LiteralStepSizeCounterexample

end Papers.arxiv_2404_10995
