module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v1), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2404_10995/README.md. -/

public import Papers.arxiv_2404_10995.RolloutConstruct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
/-! # Non-Convex `DiceSGD` Convergence, Missing-`d` Counterexample, and `d = 2` Non-Vacuity
Section 4 (`\label{sec:dice}`, `lines 695–711`) and Appendix G (`\label{app:dicesgd-ncvx}`,
`lines 1590–1667`) of `arXiv:2404.10995v1`. -/
@[expose] public section
namespace Papers.arxiv_2404_10995
open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
universe u
/-- Non-convex stationarity bias `4 * ℓ_max * (C₁ + C₂ + √d * σ_DP)` (`lines 704 & 1602`). -/
noncomputable def dicesgdNonConvexBias (d : ℕ) (ℓ_max C₁ C₂ σ_DP : ℝ) : ℝ :=
  4 * ℓ_max * (C₁ + C₂ + Real.sqrt (d : ℝ) * σ_DP)
/-- Definitional unfolding of `dicesgdNonConvexBias`. -/
theorem dicesgdNonConvexBias_def (d : ℕ) (ℓ_max C₁ C₂ σ_DP : ℝ) :
    dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP = 4 * ℓ_max * (C₁ + C₂ + Real.sqrt d * σ_DP) := rfl
/-- Non-negativity of `dicesgdNonConvexBias` when `0 ≤ ℓ_max`, `0 ≤ C₁`, `0 ≤ C₂`, `0 ≤ σ_DP`. -/
theorem dicesgdNonConvexBias_nonneg (d : ℕ) {ℓ_max C₁ C₂ σ_DP : ℝ} (hℓ : 0 ≤ ℓ_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hσ : 0 ≤ σ_DP) :
    0 ≤ dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP := by rw [dicesgdNonConvexBias_def]; positivity
private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg
private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
private lemma integrable_of_norm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → E} {B : ℝ} (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hB)
private lemma int_inner_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {u v : Ω → E} {B : ℝ} (hu : Measurable u) (hv : Measurable v)
    (hv_int : Integrable v P) (hB : ∀ ω, ‖u ω‖ ≤ B) : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P :=
  (hv_int.norm.const_mul B).mono'
    (continuous_inner.measurable.comp (hu.prodMk hv)).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le <| (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)))
private lemma stronglyMeasurable_integral {S Z F : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : S → Measure Z}
    (hκ_meas : Measurable κ) (hκ_prob : ∀ s, IsProbabilityMeasure (κ s)) {φ : S × Z → F}
    (hφ : StronglyMeasurable φ) : StronglyMeasurable (fun s ↦ ∫ z_val, φ (s, z_val) ∂(κ s)) := by
  let K : Kernel S Z := { toFun := κ, measurable' := hκ_meas }; have _ : IsMarkovKernel K :=
    ⟨hκ_prob⟩; exact StronglyMeasurable.integral_kernel_prod_right' (κ := K) hφ
private lemma norm_grad_le_of_boundedLoss {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star ℓ_max : ℝ} (hLip : HasLipschitzLossGrad univ ℓ g L ℓ_star)
    (hbd : HasBoundedLoss ℓ ℓ_max) (x : E) (z_val : Z) : ‖g x z_val‖ ≤ 2 * ℓ_max + L / 2 := by
  have _ := hLip.nonneg; have _ := hbd.1; by_cases hg0 : ‖g x z_val‖ = 0; · rw [hg0]; positivity
  have hg_pos : 0 < ‖g x z_val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
  let u : E := ‖g x z_val‖⁻¹ • g x z_val; have htan := hLip.loss_le_tangent x (x - u) z_val
  rw [show (x - u) - x = -u by abel, show ‖-u‖ = 1 by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
        inv_mul_cancel₀ hg_pos.ne'], show ⟪g x z_val, -u⟫_ℝ = -‖g x z_val‖ by
      dsimp only [u]; rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul], one_pow, mul_one] at htan
  linarith [(abs_le.mp (hbd.2 x z_val)).2, (abs_le.mp (hbd.2 (x - u) z_val)).1]
private lemma integrable_expectedLoss_pair {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {ℓ_max : ℝ}
    (hD_meas : Measurable D) (hD_prob : ∀ θ_val, IsProbabilityMeasure (D θ_val))
    (hbd : HasBoundedLoss ℓ ℓ_max) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {u w : Ω → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hw : Measurable w) :
    (∀ θ₁ θ₂, Integrable (ℓ θ₁) (D θ₂)) ∧ Integrable (fun ω ↦ expectedLoss D ℓ (u ω) (w ω)) P := by
  let E := EuclideanSpace ℝ (Fin d); have hint_pt (θ₁ θ₂ : E) : Integrable (ℓ θ₁) (D θ₂) := by
    have _ := hD_prob θ₂; exact integrable_of_norm_le
      (hℓ_meas.comp (measurable_const.prodMk measurable_id)) fun z ↦
        (Real.norm_eq_abs _).trans_le (hbd.2 θ₁ z)
  have hpair_sm := stronglyMeasurable_integral (hD_meas.comp measurable_snd)
    (fun p : E × E ↦ hD_prob p.2)
    (hℓ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨hint_pt, (integrable_const ℓ_max).mono'
    (hpair_sm.comp_measurable (hu.prodMk hw)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  have _ := hD_prob (w ω); simpa [probReal_univ] using (norm_integral_le_integral_norm _).trans
    (integral_mono (hint_pt (u ω) (w ω)).norm (integrable_const ℓ_max) fun z ↦
      (Real.norm_eq_abs _).trans_le (hbd.2 _ z))
section NonConvexConvergence
variable {d : ℕ} {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {L ℓ_star σ₀ σ₁ β ℓ_max M C₁ C₂ σ_DP : ℝ} {θ e : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
/-- **Single-step non-convex virtual-loss descent for `DiceSGD` (Appendix G, lines 1608–1660)**
with repaired privacy variance `d * σ_DP ^ 2`. -/
theorem dicesgd_nonConvex_step_le {γ : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ γ) θ e z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (herr : HasBoundedErrorSecondMoment P e M)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hg_meas : Measurable (Function.uncurry g))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1 / 2) (t : ℕ) :
    (γ / 4) * ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ∫ ω, (expectedLoss D ℓ (diceVirtualIter (fun _ ↦ γ) (θ · ω) (e · ω) t) (θ t ω) -
          expectedLoss D ℓ (diceVirtualIter (fun _ ↦ γ) (θ · ω) (e · ω) (t + 1)) (θ (t + 1) ω)) ∂P +
        γ * ℓ_max * β * (C₁ + C₂ + Real.sqrt (d : ℝ) * σ_DP) +
        (L * γ ^ 2 / 2) * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2) + L ^ 2 * M ^ 2 * γ ^ 3 / 2 := by
  let E := EuclideanSpace ℝ (Fin d); let S_pair := E × E
  rcases hrun with ⟨⟨hC₁, hC₁₂, _⟩, hD_meas, hD_prob, hθ_ℱ, he_ℱ, _, _, hz_meas, hζ_meas,
    hstep_θ, hstep_e, hrect, hζ_indep, hζ_law⟩
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC₁₂; let G_bd : ℝ := 2 * ℓ_max + L / 2
  have hg_le : ∀ x z_val, ‖g x z_val‖ ≤ G_bd := norm_grad_le_of_boundedLoss hLip hbd
  have hg_int_pt (θ₁ θ₂ : E) : Integrable (g θ₁) (D θ₂) := by
    have _ := hD_prob θ₂
    exact integrable_of_norm_le (hg_meas.comp (measurable_const.prodMk measurable_id)) (hg_le θ₁)
  let θ_tilde : ℕ → Ω → E := fun k ω ↦ diceVirtualIter (fun _ ↦ γ) (θ · ω) (e · ω) k
  have hvirt_diff : ∀ ω, θ_tilde (t + 1) ω - θ_tilde t ω =
      -(γ • (ζ (t + 1) ω + g (θ t ω) (z (t + 1) ω))) := fun ω ↦ by
    dsimp only [θ_tilde]; rw [diceVirtualIter_apply, hstep_θ t ω, hstep_e t ω,
      diceVirtualIter_succ_eq, diceVirtualIter_apply, sub_self, zero_smul, add_zero]; abel
  let meas_k {k : ℕ} {X : Ω → E} (h : StronglyMeasurable[ℱ k] X) : Measurable X :=
    h.measurable.mono (ℱ.le k) le_rfl
  have hθt_ℱ := (hθ_ℱ t).sub ((he_ℱ t).const_smul γ)
  have hθt1_meas := meas_k ((hθ_ℱ (t + 1)).sub ((he_ℱ (t + 1)).const_smul γ))
  let L_tt : Ω → ℝ := fun ω ↦ expectedLoss D ℓ (θ_tilde t ω) (θ t ω)
  let L_t1t : Ω → ℝ := fun ω ↦ expectedLoss D ℓ (θ_tilde (t + 1) ω) (θ t ω)
  let L_t1t1 : Ω → ℝ := fun ω ↦ expectedLoss D ℓ (θ_tilde (t + 1) ω) (θ (t + 1) ω)
  obtain ⟨hℓ_int, hf0⟩ : (∀ θ₁ θ₂, Integrable (ℓ θ₁) (D θ₂)) ∧ Integrable L_tt P :=
    integrable_expectedLoss_pair P hD_meas hD_prob hbd hℓ_meas (meas_k hθt_ℱ) (meas_k (hθ_ℱ t))
  have hf1 : Integrable L_t1t P := (integrable_expectedLoss_pair P hD_meas hD_prob hbd
    hℓ_meas hθt1_meas (meas_k (hθ_ℱ t))).2
  have hf2 : Integrable L_t1t1 P := (integrable_expectedLoss_pair P hD_meas hD_prob hbd
    hℓ_meas hθt1_meas (meas_k (hθ_ℱ (t + 1)))).2
  have hm_pair_sm : StronglyMeasurable (fun p : S_pair ↦ expectedGrad D g p.1 p.2) :=
    stronglyMeasurable_integral (hD_meas.comp measurable_snd) (fun p ↦ hD_prob p.2)
      (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  let m_tilde : Ω → E := fun ω ↦ expectedGrad D g (θ_tilde t ω) (θ t ω)
  let m_diag : Ω → E := fun ω ↦ expectedGrad D g (θ t ω) (θ t ω)
  let g_step := fun ω ↦ g (θ t ω) (z (t + 1) ω); let w_step := fun ω ↦ ζ (t + 1) ω + g_step ω
  have hmt_ℱ : StronglyMeasurable[ℱ t] m_tilde :=
    hm_pair_sm.comp_measurable (hθt_ℱ.measurable.prodMk (hθ_ℱ t).measurable)
  have hmt_meas : Measurable m_tilde := meas_k hmt_ℱ
  have hmd_meas : Measurable m_diag := meas_k
    (hm_pair_sm.comp_measurable ((hθ_ℱ t).measurable.prodMk (hθ_ℱ t).measurable))
  have hexp_le (x₁ x₂ : E) : ‖expectedGrad D g x₁ x₂‖ ≤ G_bd := by
    have _ := hD_prob x₂; refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (hg_int_pt x₁ x₂).norm (integrable_const G_bd) (hg_le x₁)).trans ?_)
    rw [integral_const, probReal_univ, one_smul]
  have hmt_int := integrable_of_norm_le (μ := P) hmt_meas fun _ ↦ hexp_le _ _
  have hmd_sq_int := integrable_of_norm_le (μ := P) (hmd_meas.norm.pow_const 2) fun _ ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hexp_le _ _) 2)
  have hg_step_meas : Measurable g_step := hg_meas.comp ((meas_k (hθ_ℱ t)).prodMk (hz_meas t))
  have hg_step_int := integrable_of_norm_le (μ := P) hg_step_meas fun _ ↦ hg_le _ _
  have hg_step_sq_int := integrable_of_norm_le (μ := P) (hg_step_meas.norm.pow_const 2) fun _ ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hg_le _ _) 2)
  have hζ_lp := memLp_two_multivariateGaussianNoise (hζ_meas t) (hζ_law t)
  have hζ_int := hζ_lp.integrable one_le_two; have hζ_sq_int := hζ_lp.norm.integrable_sq
  have hmt_ζ_int := int_inner_le hmt_meas (hζ_meas t) hζ_int fun _ ↦ hexp_le _ _
  have hmt_g_int := int_inner_le hmt_meas hg_step_meas hg_step_int fun _ ↦ hexp_le _ _
  have hg_ζ_int := (int_inner_le hg_step_meas (hζ_meas t) hζ_int fun _ ↦ hg_le _ _).const_mul 2
  have hmt_w_eq : (fun ω ↦ ⟪m_tilde ω, w_step ω⟫_ℝ) =
      fun ω ↦ ⟪m_tilde ω, ζ (t + 1) ω⟫_ℝ + ⟪m_tilde ω, g_step ω⟫_ℝ := by
    ext; exact inner_add_right _ _ _
  have hw_sq_eq : (fun ω ↦ ‖w_step ω‖ ^ 2) =
      fun ω ↦ (‖g_step ω‖ ^ 2 + 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ) + ‖ζ (t + 1) ω‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [w_step]; rw [add_comm, norm_add_sq_real]
  have hmt_w_int := hmt_w_eq ▸ int_add hmt_ζ_int hmt_g_int
  have hw_sq_int := hw_sq_eq ▸ int_add (int_add hg_step_sq_int hg_ζ_int) hζ_sq_int
  have hm_sub : ℱ t ≤ ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance := le_sup_left
  have hm₁_sub := sup_le (ℱ.le t) (hz_meas t).comap_le
  have hg_m₁ : StronglyMeasurable[ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance] g_step :=
    (hg_meas.comp (((hθ_ℱ t).measurable.mono hm_sub le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl))).stronglyMeasurable
  have hmt_ζ_zero : ∫ ω, ⟪m_tilde ω, ζ (t + 1) ω⟫_ℝ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae (condExp_inner_noise_ae_eq_zero hm_sub
      hm₁_sub (hmt_ℱ.mono hm_sub) hmt_int (hζ_indep t) (hζ_law t))]; simp
  have hg_ζ_zero : ∫ ω, 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ ∂P = 0 := by
    rw [integral_const_mul, ← integral_condExp hm₁_sub]; simp [integral_congr_ae
      (condExp_inner_noise_ae_eq_zero le_rfl hm₁_sub hg_m₁ hg_step_int (hζ_indep t) (hζ_law t))]
  have hmean_ζ : ∫ ω, ‖ζ (t + 1) ω‖ ^ 2 ∂P = (d : ℝ) * σ_DP ^ 2 := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae (condExp_norm_sq_noise_ae_eq hm_sub hm₁_sub
      (hζ_meas t) (hζ_indep t) (hζ_law t)), integral_const, probReal_univ, one_smul]
  have hw_sq_le : ∫ ω, ‖w_step ω‖ ^ 2 ∂P ≤
      (d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2 + (1 + σ₁ ^ 2) * ∫ ω, ‖m_diag ω‖ ^ 2 ∂P := by
    have hce := condExp_comp_eq_integral_of_condLaw (φ := fun p : E × Z ↦ ‖g p.1 p.2‖ ^ 2)
      (ℱ.le t) (hθ_ℱ t).measurable (hz_meas t) hD_meas hD_prob (hrect t)
      (hg_meas.norm.pow_const 2).stronglyMeasurable hg_step_sq_int
    have hmono := integral_mono (integrable_condExp.congr hce)
      (int_add (integrable_const (σ₀ ^ 2)) (hmd_sq_int.const_mul (1 + σ₁ ^ 2))) fun ω ↦ by
      dsimp only; have _ := hD_prob (θ t ω)
      exact (integral_norm_sq_grad_le_of_hasAffineGradVariance hvar (mem_univ _) (mem_univ _)
        (hg_int_pt _ _)).2
    rw [integral_add (integrable_const _) (hmd_sq_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hmono; rw [hw_sq_eq, integral_add (int_add hg_step_sq_int
        hg_ζ_int) hζ_sq_int, integral_add hg_step_sq_int hg_ζ_int, hg_ζ_zero, add_zero, hmean_ζ,
        ← integral_condExp (ℱ.le t), integral_congr_ae hce]; linarith [hmono]
  have hinner_ge : (1 / 2 : ℝ) * (∫ ω, ‖m_diag ω‖ ^ 2 ∂P) - L ^ 2 * M ^ 2 * γ ^ 2 / 2 ≤
      ∫ ω, ⟪m_tilde ω, w_step ω⟫_ℝ ∂P := by
    let X_pair : Ω → S_pair := fun ω ↦ (θ_tilde t ω, θ t ω)
    let φ_in : S_pair × Z → ℝ := fun q ↦ ⟪expectedGrad D g q.1.1 q.1.2, g q.1.2 q.2⟫_ℝ
    have hφ_in_sm : StronglyMeasurable φ_in :=
      ((continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp ((hm_pair_sm.measurable.comp
        measurable_fst).prodMk (hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)))).stronglyMeasurable
    have hce := condExp_comp_eq_integral_of_condLaw (X := X_pair) (φ := φ_in)
      (κ := fun p : S_pair ↦ D p.2) (ℱ.le t) (hθt_ℱ.measurable.prodMk (hθ_ℱ t).measurable)
      (hz_meas t) (hD_meas.comp measurable_snd) (fun p ↦ hD_prob p.2) (hrect t) hφ_in_sm hmt_g_int
    have hmono := integral_mono (int_sub (hmd_sq_int.const_mul (1 / 2))
        ((herr.2 t).1.const_mul (L ^ 2 * γ ^ 2 / 2))) (integrable_condExp.congr hce) fun ω ↦ by
      dsimp only; have _ := hD_prob (θ t ω)
      rw [show (fun y ↦ φ_in (X_pair ω, y)) = fun y ↦ (innerSL ℝ (m_tilde ω)) (g (θ t ω) y) from
          funext fun _ ↦ by simp [φ_in, X_pair, m_tilde, innerSL_apply_apply],
        (innerSL ℝ (m_tilde ω)).integral_comp_comm (hg_int_pt (θ t ω) (θ t ω)),
        innerSL_apply_apply, ← expectedGrad_apply]; change _ ≤ ⟪m_tilde ω, m_diag ω⟫_ℝ
      have hdiff : ‖m_tilde ω - m_diag ω‖ ≤ L * γ * ‖e t ω‖ := by
        have h1 := norm_integral_sub_integral_le_of_pointwise (μ := D (θ t ω))
          (fun y ↦ by simpa only [dist_self, add_zero] using
            hLip.grad_sub_le (mem_univ (θ_tilde t ω)) (mem_univ (θ t ω)) y y)
          (hg_int_pt (θ_tilde t ω) (θ t ω)) (hg_int_pt (θ t ω) (θ t ω))
        rw [show θ_tilde t ω - θ t ω = -(γ • e t ω) by
          dsimp only [θ_tilde]; rw [diceVirtualIter_apply]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hγ_nn] at h1; exact h1.trans_eq (by ring)
      linarith [sq_nonneg ‖m_tilde ω‖, norm_sub_sq_real (m_tilde ω) (m_diag ω),
        (pow_le_pow_left₀ (norm_nonneg _) hdiff 2).trans_eq
          (show (L * γ * ‖e t ω‖) ^ 2 = L ^ 2 * γ ^ 2 * ‖e t ω‖ ^ 2 by ring)]
    rw [integral_sub (hmd_sq_int.const_mul _) ((herr.2 t).1.const_mul _),
      integral_const_mul (1 / 2 : ℝ), integral_const_mul (L ^ 2 * γ ^ 2 / 2)] at hmono
    have hm2 : _ ≤ ∫ a, ⟪m_tilde a, g_step a⟫_ℝ ∂P :=
      hmono.trans_eq ((integral_congr_ae hce.symm).trans (integral_condExp (ℱ.le t)))
    have _ := hLip.nonneg; rw [hmt_w_eq, integral_add hmt_ζ_int hmt_g_int, hmt_ζ_zero, zero_add]
    linarith [hm2, mul_le_mul_of_nonneg_left (herr.2 t).2 (by positivity : 0 ≤ L ^ 2 * γ ^ 2 / 2)]
  have htan_int := integral_mono hf1 (int_add (int_sub hf0 (hmt_w_int.const_mul γ))
      (hw_sq_int.const_mul (L * γ ^ 2 / 2))) fun ω ↦ by
    dsimp only [L_t1t, L_tt]; have _ := hD_prob (θ t ω)
    have h1 := hLip.expectedLoss_le_tangent (θ_tilde t ω) (θ_tilde (t + 1) ω) (θ t ω)
      (hℓ_int _ _) (hℓ_int _ _) (hg_int_pt _ _)
    rw [hvirt_diff ω, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_nn] at h1; dsimp only [m_tilde, w_step]
    linarith [show (L / 2) * (γ * ‖ζ (t + 1) ω + g_step ω‖) ^ 2 =
      (L * γ ^ 2 / 2) * ‖ζ (t + 1) ω + g_step ω‖ ^ 2 by ring]
  rw [integral_add (int_sub hf0 (hmt_w_int.const_mul γ)) (hw_sq_int.const_mul _), integral_sub hf0
    (hmt_w_int.const_mul γ), integral_const_mul γ, integral_const_mul (L * γ ^ 2 / 2)] at htan_int
  have hζ_norm_le : ∫ ω, ‖ζ (t + 1) ω‖ ∂P ≤ Real.sqrt (d : ℝ) * σ_DP := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let c : ℝ := Real.sqrt (d : ℝ) * σ_DP + ε
    have hc : 0 < c := add_pos_of_nonneg_of_pos (by positivity) hε
    have hm := integral_mono (hζ_int.norm.const_mul (2 * c))
      (int_add (integrable_const (c ^ 2)) hζ_sq_int) fun ω ↦ by
        dsimp only; nlinarith [sq_nonneg (‖ζ (t + 1) ω‖ - c)]
    rw [integral_const_mul, integral_add (integrable_const _) hζ_sq_int, integral_const,
      probReal_univ, one_smul, hmean_ζ] at hm
    have hA2 : (d : ℝ) * σ_DP ^ 2 ≤ c ^ 2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg d), ← mul_pow]; dsimp only [c]
      nlinarith [show 0 ≤ Real.sqrt (d : ℝ) * σ_DP by positivity]
    exact le_of_mul_le_mul_left (hm.trans (by linarith)) (mul_pos zero_lt_two hc)
  have hshift_le : ∫ ω, L_t1t1 ω ∂P - ∫ ω, L_t1t ω ∂P ≤
      γ * ℓ_max * β * (C₁ + C₂ + Real.sqrt (d : ℝ) * σ_DP) := by
    have hmono := integral_mono (int_sub hf2 hf1)
      ((int_add (integrable_const (C₁ + C₂)) hζ_int.norm).const_mul (γ * ℓ_max * β)) fun ω ↦ by
      dsimp only [L_t1t1, L_t1t]; have _ := hD_prob (θ (t + 1) ω); have _ := hD_prob (θ t ω)
      have htv := (le_abs_self _).trans (abs_expectedLoss_sub_expectedLoss_le_of_isTVSensitiveOn
        (θ := θ_tilde (t + 1) ω) (θ₁ := θ (t + 1) ω) (θ₂ := θ t ω) hTV hbd (mem_univ _)
        (mem_univ _) (hℓ_meas.comp (measurable_const.prodMk measurable_id)))
      have hstep_norm : ‖θ (t + 1) ω - θ t ω‖ ≤ γ * ((C₁ + C₂) + ‖ζ (t + 1) ω‖) := by
        rw [show θ (t + 1) ω - θ t ω =
          -(γ • (diceGradEst C₁ C₂ (g_step ω) (e t ω) + ζ (t + 1) ω)) by
            rw [hstep_θ t ω, diceParamStep_def]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hγ_nn]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_clipVec_le hC₁) (norm_clipVec_le hC₂)))
          le_rfl)) hγ_nn
      exact htv.trans
        ((mul_le_mul_of_nonneg_left hstep_norm (mul_nonneg hbd.1 hTV.1)).trans_eq (by ring))
    rw [integral_sub hf2 hf1, integral_const_mul, integral_add (integrable_const _) hζ_int.norm,
      integral_const, probReal_univ, one_smul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hζ_norm_le)
      (mul_nonneg (mul_nonneg hγ_nn hbd.1) hTV.1)).trans_eq (by ring))
  have _ := hLip.nonneg; have hcoef_md := mul_le_mul_of_nonneg_right
    (show γ / 4 ≤ γ * (1 / 2 - L * (1 + σ₁ ^ 2) * γ / 2) by nlinarith)
    (integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖m_diag ω‖)
  change (γ / 4) * ∫ ω, ‖m_diag ω‖ ^ 2 ∂P ≤ (∫ ω, (L_tt ω - L_t1t1 ω) ∂P) + _ + _ + _
  rw [integral_sub hf0 hf2]; linarith [htan_int, hcoef_md, hshift_le,
    mul_le_mul_of_nonneg_left hinner_ge hγ_nn,
    mul_le_mul_of_nonneg_left hw_sq_le (by positivity : 0 ≤ L * γ ^ 2 / 2)]
/-- **Repaired Formal Theorem 8 average stationarity bound (`thm:ncvx-dice`, line 1663)**. -/
theorem dicesgd_nonConvex_avg_grad_sq_le {γ : ℝ} {T : ℕ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ γ) θ e z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (herr : HasBoundedErrorSecondMoment P e M)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hg_meas : Measurable (Function.uncurry g))
    (hT : 1 ≤ T) (hγ_pos : 0 < γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1 / 2) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      4 * (∫ ω, (expectedLoss D ℓ (θ 0 ω - γ • e 0 ω) (θ 0 ω) - ℓ_star) ∂P) / ((T : ℝ) * γ) +
        dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP * β +
        2 * L * γ * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2) + 2 * L ^ 2 * M ^ 2 * γ ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let θ_tilde := fun k ω ↦ diceVirtualIter (fun _ ↦ γ) (θ · ω) (e · ω) k
  let F : ℕ → ℝ := fun k ↦ ∫ ω, expectedLoss D ℓ (θ_tilde k ω) (θ k ω) ∂P
  let G_t : ℕ → ℝ := fun t ↦ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P
  let Δ₀ : ℝ := ∫ ω, (expectedLoss D ℓ (θ 0 ω - γ • e 0 ω) (θ 0 ω) - ℓ_star) ∂P
  have hf_int (k : ℕ) : Integrable (fun ω ↦ expectedLoss D ℓ (θ_tilde k ω) (θ k ω)) P := by
    have hθk := (hrun.2.2.2.1 k).measurable.mono (ℱ.le k) le_rfl
    exact (integrable_expectedLoss_pair P hrun.2.1 hrun.2.2.1 hbd hℓ_meas
      (hθk.sub (((hrun.2.2.2.2.1 k).measurable.mono (ℱ.le k) le_rfl).const_smul γ)) hθk).2
  let R : ℝ := γ * ℓ_max * β * (C₁ + C₂ + Real.sqrt (d : ℝ) * σ_DP) +
    (L * γ ^ 2 / 2) * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2) + L ^ 2 * M ^ 2 * γ ^ 3 / 2
  have hsum : ∑ t ∈ Finset.range T, (γ / 4) * G_t t ≤
      ∑ t ∈ Finset.range T, ((F t - F (t + 1)) + R) := Finset.sum_le_sum fun t _ ↦ by
    have hst := dicesgd_nonConvex_step_le hrun hLip hvar hTV hbd herr hℓ_meas hg_meas
      hγ_pos.le hγ_le t
    rw [integral_sub (hf_int t) (hf_int (t + 1))] at hst; exact hst.trans_eq (by dsimp [F, R]; ring)
  have htele (n : ℕ) : ∑ t ∈ Finset.range n, (F t - F (t + 1)) = F 0 - F n := by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htele T, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hℓ_int := (integrable_expectedLoss_pair P hrun.2.1 hrun.2.2.1 hbd hℓ_meas (u := fun _ ↦ 0)
    (w := fun _ ↦ 0) measurable_const measurable_const).1
  have hFT_ge : ℓ_star ≤ F T := by
    simpa only [integral_const, probReal_univ, one_smul, F] using integral_mono
      (integrable_const ℓ_star) (hf_int T) fun ω ↦ by
        dsimp only; have _ := hrun.2.2.1 (θ T ω)
        simpa only [integral_const, probReal_univ, one_smul, expectedLoss_apply] using
          integral_mono (integrable_const ℓ_star) (hℓ_int (θ_tilde T ω) (θ T ω))
            (hLip.loss_ge (mem_univ _))
  have hΔ₀_eq : Δ₀ = F 0 - ℓ_star := by
    change ∫ ω, expectedLoss D ℓ (θ_tilde 0 ω) (θ 0 ω) - ℓ_star ∂P = F 0 - ℓ_star
    rw [integral_sub (hf_int 0) (integrable_const ℓ_star), integral_const, probReal_univ, one_smul]
  have hmul := mul_le_mul_of_nonneg_left (show (γ / 4) * ∑ t ∈ Finset.range T, G_t t ≤
    Δ₀ + (T : ℝ) * R by linarith) (by positivity : 0 ≤ 4 / ((T : ℝ) * γ))
  change (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G_t t ≤ 4 * Δ₀ / ((T : ℝ) * γ) + _ + _ + _
  rwa [show (4 / ((T : ℝ) * γ)) * ((γ / 4) * ∑ t ∈ Finset.range T, G_t t) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G_t t by field_simp [hT_pos.ne', hγ_pos.ne'],
    show (4 / ((T : ℝ) * γ)) * (Δ₀ + (T : ℝ) * R) = 4 * Δ₀ / ((T : ℝ) * γ) +
      dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP * β + 2 * L * γ * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2) +
        2 * L ^ 2 * M ^ 2 * γ ^ 2 by
      dsimp only [R, dicesgdNonConvexBias]; field_simp [hT_pos.ne', hγ_pos.ne']; ring] at hmul
/-- **Repaired Formal Theorem 8 minimum-iterate stationarity bound (`lines 702 & 1596`)**. -/
theorem dicesgd_nonConvex_min_grad_sq_le {γ : ℝ} {T : ℕ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ γ) θ e z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (herr : HasBoundedErrorSecondMoment P e M)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hg_meas : Measurable (Function.uncurry g))
    (hT : 1 ≤ T) (hγ_pos : 0 < γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1 / 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun t ↦ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P) ≤
      4 * (∫ ω, (expectedLoss D ℓ (θ 0 ω - γ • e 0 ω) (θ 0 ω) - ℓ_star) ∂P) / ((T : ℝ) * γ) +
        dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP * β +
        2 * L * γ * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2) + 2 * L ^ 2 * M ^ 2 * γ ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let hne := Finset.nonempty_range_iff.mpr (by omega : T ≠ 0)
  let f : ℕ → ℝ := fun t ↦ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P
  have hsum_ge : (T : ℝ) * (Finset.range T).inf' hne f ≤ ∑ t ∈ Finset.range T, f t := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum
      (f := fun _ ↦ (Finset.range T).inf' hne f) (g := f) fun _ ht ↦ Finset.inf'_le f ht
  exact ((le_div_iff₀' hT_pos).mpr hsum_ge |>.trans_eq (one_div_mul_eq_div (T : ℝ) _).symm).trans
    (dicesgd_nonConvex_avg_grad_sq_le hrun hLip hvar hTV hbd herr hℓ_meas hg_meas hT hγ_pos hγ_le)
/-- **Step-size specialization `γ = 1 / √T` of Formal Theorem 8 (`lines 700–704 & 1605`)**. -/
theorem dicesgd_nonConvex_sqrt_stepsize_le {T : ℕ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ 1 / Real.sqrt (T : ℝ)) θ e z ζ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hTV : IsTVSensitiveOn Set.univ D β)
    (hbd : HasBoundedLoss ℓ ℓ_max) (herr : HasBoundedErrorSecondMoment P e M)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hg_meas : Measurable (Function.uncurry g))
    (hT : 1 ≤ T) (hT_large : (2 * L * (1 + σ₁ ^ 2)) ^ 2 ≤ (T : ℝ)) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun t ↦ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P) ≤
      (4 * (∫ ω, (expectedLoss D ℓ (θ 0 ω - (1 / Real.sqrt (T : ℝ)) • e 0 ω) (θ 0 ω) - ℓ_star) ∂P) +
          2 * L * ((d : ℝ) * σ_DP ^ 2 + σ₀ ^ 2)) / Real.sqrt (T : ℝ) +
        2 * L ^ 2 * M ^ 2 / (T : ℝ) + dicesgdNonConvexBias d ℓ_max C₁ C₂ σ_DP * β := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hrt_pos := Real.sqrt_pos.mpr hT_pos
  have hγ_le : L * (1 + σ₁ ^ 2) * (1 / Real.sqrt (T : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hrt_pos]; have _ := hLip.nonneg
    linarith [(Real.sqrt_sq (by positivity : 0 ≤ 2 * L * (1 + σ₁ ^ 2))).symm.trans_le
      (Real.sqrt_le_sqrt hT_large)]
  refine (dicesgd_nonConvex_min_grad_sq_le hrun hLip hvar hTV hbd herr hℓ_meas hg_meas hT
    (div_pos zero_lt_one hrt_pos) hγ_le).trans_eq ?_
  rw [show (T : ℝ) * (1 / Real.sqrt (T : ℝ)) = Real.sqrt (T : ℝ) by
      field_simp [hrt_pos.ne']; exact (Real.sq_sqrt hT_pos.le).symm,
    show (1 / Real.sqrt (T : ℝ)) ^ 2 = 1 / (T : ℝ) by rw [one_div_pow, Real.sq_sqrt hT_pos.le]]
  field_simp [hrt_pos.ne', hT_pos.ne']; ring
end NonConvexConvergence
private noncomputable def sepCosLoss {d : ℕ} (s : ℝ) (θ z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (1 - Real.cos (θ i - s * z i)) / 2
private noncomputable def sepCosGrad {d : ℕ} (s : ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ Real.sin (θ i - s * z i) / 2
private lemma sepCos_properties {d : ℕ} {s : ℝ} (hs : |s| ≤ 1) :
    Continuous (Function.uncurry (sepCosLoss (d := d) s)) ∧
    Continuous (Function.uncurry (sepCosGrad (d := d) s)) ∧
    HasBoundedLoss (sepCosLoss (d := d) s) (d : ℝ) ∧
    HasLipschitzLossGrad univ (sepCosLoss (d := d) s) (sepCosGrad (d := d) s) 1 0 ∧
    ∀ θ z, ‖sepCosGrad (d := d) s θ z‖ ^ 2 ≤ (d : ℝ) / 4 := by
  let E := EuclideanSpace ℝ (Fin d)
  have harg_cont (i : Fin d) : Continuous (fun p : E × E ↦ p.1 i - s * p.2 i) := by
    have hp := (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous
    exact (hp.comp continuous_fst).sub (continuous_const.mul (hp.comp continuous_snd))
  have hℓ_cont : Continuous (Function.uncurry (sepCosLoss (d := d) s)) := by
    unfold Function.uncurry sepCosLoss; fun_prop
  have hg_cont := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <|
    continuous_pi fun i ↦ (Real.continuous_sin.comp (harg_cont i)).div_const 2
  have hbd : HasBoundedLoss (sepCosLoss (d := d) s) (d : ℝ) := ⟨Nat.cast_nonneg d, fun θ z ↦
    abs_le.mpr ⟨by
      linarith [show 0 ≤ sepCosLoss s θ z from Finset.sum_nonneg fun i _ ↦ by
        linarith [Real.cos_le_one (θ i - s * z i)], Nat.cast_nonneg (α := ℝ) d],
      (Finset.sum_le_sum fun i _ ↦ (by linarith [Real.neg_one_le_cos (θ i - s * z i)] :
        (1 - Real.cos (θ i - s * z i)) / 2 ≤ 1)).trans_eq (by simp)⟩⟩
  have hLip : HasLipschitzLossGrad univ (sepCosLoss (d := d) s) (sepCosGrad (d := d) s) 1 0 :=
    ⟨zero_le_one, fun θ z ↦ by
      have hcoord (i : Fin d) : HasFDerivAt (fun x : E ↦ (1 - Real.cos (x i - s * z i)) / 2)
          ((Real.sin (θ i - s * z i) / 2) • (EuclideanSpace.proj i : E →L[ℝ] ℝ)) θ := by
        have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos (u - s * z i)) / 2)
            (Real.sin (θ i - s * z i) / 2) (θ i) := ((((hasDerivAt_id (θ i)).sub_const
          (s * z i)).cos.const_sub 1).div_const 2).congr_deriv (by dsimp; ring)
        refine (hd1.comp_hasFDerivAt θ (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
          |>.congr_fderiv ?_); ext v; simp only [smul_apply, smul_eq_mul]
      refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).congr_fderiv ?_
      ext v; rw [sum_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_apply, smul_eq_mul, Pi.star_apply, star_trivial]; exact mul_comm _ _,
    fun θ₁ _ θ₂ _ z₁ z₂ ↦ by
      rw [one_mul]; have hsq : ‖sepCosGrad s θ₁ z₁ - sepCosGrad s θ₂ z₂‖ ^ 2 ≤
          (‖θ₁ - θ₂‖ + dist z₁ z₂) ^ 2 := by
        rw [dist_eq_norm]
        have hterm (i : Fin d) : ((sepCosGrad s θ₁ z₁ - sepCosGrad s θ₂ z₂) i) ^ 2 ≤
            (1 / 2 : ℝ) * (((θ₁ - θ₂) i) ^ 2 + ((z₁ - z₂) i) ^ 2) := by
          let ds := Real.sin (θ₁ i - s * z₁ i) - Real.sin (θ₂ i - s * z₂ i)
          have htri : |ds| ≤ |(θ₁ - θ₂) i| + |(z₁ - z₂) i| :=
            (Real.abs_sin_sub_sin_le _ _).trans <| by
              rw [show (θ₁ i - s * z₁ i) - (θ₂ i - s * z₂ i) = (θ₁ - θ₂) i - s * (z₁ - z₂) i by
                simp [PiLp.sub_apply]; ring]
              exact (abs_sub _ _).trans (add_le_add le_rfl
                ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) hs)))
          simp only [sepCosGrad]; rw [show ((WithLp.toLp 2 fun j ↦ Real.sin (θ₁ j - s * z₁ j) / 2)
            - WithLp.toLp 2 fun j ↦ Real.sin (θ₂ j - s * z₂ j) / 2) i = ds / 2 by
              simp [PiLp.sub_apply, ds]; ring]
          nlinarith [pow_le_pow_left₀ (abs_nonneg ds) htri 2, sq_abs ds, sq_abs ((θ₁ - θ₂) i),
            sq_nonneg (|(θ₁ - θ₂) i| - |(z₁ - z₂) i|), sq_abs ((z₁ - z₂) i)]
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq,
          ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq] at hsum_le
        nlinarith [sq_nonneg ‖θ₁ - θ₂‖, sq_nonneg ‖z₁ - z₂‖,
          mul_nonneg (norm_nonneg (θ₁ - θ₂)) (norm_nonneg (z₁ - z₂))]
      nlinarith [norm_nonneg (sepCosGrad s θ₁ z₁ - sepCosGrad s θ₂ z₂), norm_nonneg (θ₁ - θ₂),
        dist_nonneg (x := z₁) (y := z₂), hsq],
    fun θ _ z ↦ Finset.sum_nonneg fun i _ ↦ by linarith [Real.cos_le_one (θ i - s * z i)]⟩
  refine ⟨hℓ_cont, hg_cont, hbd, hLip, fun θ z ↦ ?_⟩; rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp; ring)
  have h1 := Real.abs_sin_le_one (θ i - s * z i); change (Real.sin _ / 2) ^ 2 ≤ 1 / 4
  nlinarith [sq_abs (Real.sin (θ i - s * z i)), pow_le_pow_left₀ (abs_nonneg _) h1 2]
private lemma integral_sin_sq_gaussian_ge (μ_val : ℝ) :
    (1 / 18 : ℝ) ≤ ∫ y, Real.sin (μ_val - y / 2) ^ 2 ∂gaussianReal 0 (1 / 4 : ℝ≥0) := by
  let μG : Measure ℝ := gaussianReal 0 (1 / 4 : ℝ≥0)
  have hcf := charFun_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0)) 1
  rw [charFun_apply_real, show Complex.exp ((1 : ℝ) * (0 : ℝ) * Complex.I -
    ((1 / 4 : ℝ≥0) : ℂ) * (1 : ℝ) ^ 2 / 2) = Complex.exp ((-1 / 8 : ℝ) : ℂ) by
      congr 1; push_cast; norm_num] at hcf
  have hcexp_int : Integrable (fun y : ℝ ↦ Complex.exp ((1 : ℝ) * y * Complex.I)) μG :=
    integrable_of_norm_le (B := 1) (by fun_prop) fun y ↦ by
      rw [show (1 : ℝ) * (y : ℂ) * Complex.I = ((1 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hre : ∫ y : ℝ, Real.cos y ∂μG = Real.exp (-1 / 8) := by
    have h := congrArg (⇑Complex.reCLM) hcf; rw [← Complex.reCLM.integral_comp_comm hcexp_int,
      Complex.reCLM_apply, Complex.exp_ofReal_re] at h
    exact (integral_congr_ae (ae_of_all _ fun y ↦ by
      simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im])).symm.trans h
  have him : ∫ y : ℝ, Real.sin y ∂μG = 0 := by
    have h := congrArg (⇑Complex.imCLM) hcf; rw [← Complex.imCLM.integral_comp_comm hcexp_int,
      Complex.imCLM_apply, Complex.exp_ofReal_im] at h
    exact (integral_congr_ae (ae_of_all _ fun y ↦ by
      simp [Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re])).symm.trans h
  have hcos_int := integrable_of_norm_le (μ := μG) Real.continuous_cos.measurable
    fun y ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one y)
  have hsin_int := integrable_of_norm_le (μ := μG) Real.continuous_sin.measurable
    fun y ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one y)
  let c2 : ℝ := Real.cos (2 * μ_val) / 2; let s2 : ℝ := Real.sin (2 * μ_val) / 2
  have hid : (fun y : ℝ ↦ Real.sin (μ_val - y / 2) ^ 2) =
      fun y ↦ (1 / 2 : ℝ) - (c2 * Real.cos y + s2 * Real.sin y) := funext fun y ↦ by
    have h1 := Real.sin_sq (μ_val - y / 2); dsimp only [c2, s2]
    rw [Real.cos_sq, show 2 * (μ_val - y / 2) = 2 * μ_val - y by ring, Real.cos_sub] at h1; linarith
  change (1 / 18 : ℝ) ≤ ∫ y, Real.sin (μ_val - y / 2) ^ 2 ∂μG; rw [hid,
    integral_sub (integrable_const _) (int_add (hcos_int.const_mul _) (hsin_int.const_mul _)),
    integral_const, probReal_univ, one_smul, integral_add (hcos_int.const_mul _)
      (hsin_int.const_mul _), integral_const_mul, integral_const_mul, hre, him, mul_zero, add_zero]
  have hexp : Real.exp (-1 / 8) ≤ 8 / 9 := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _)
      (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 / 8 : ℝ)])
  dsimp only [c2]; linarith [(mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.cos_le_one (2 * μ_val))).trans hexp]
/-- **Counterexample to the literal missing-`d` bound in Appendix G formal Theorem 8
(`lines 1596 & 1635`)**: on `d = 100`, the unscaled `σ_DP ^ 2` bound fails for every `t < T`. -/
theorem exists_thm_ncvx_dice_missing_dim_counterexample :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (D : EuclideanSpace ℝ (Fin 100) → Measure (EuclideanSpace ℝ (Fin 100)))
      (ℓ : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 100) → ℝ)
      (g : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 100))
      (L ℓ_star σ₀ σ₁ β ℓ_max M C₁ C₂ σ_DP γ : ℝ) (θ e z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin 100))
      (T : ℕ), IsProbabilityMeasure P ∧ 0 < L ∧ 0 < ℓ_max ∧ 0 < C₁ ∧ 0 < σ_DP ∧ 0 < γ ∧ 1 ≤ T ∧
      L * (1 + σ₁ ^ 2) * γ ≤ 1 / 2 ∧ IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ γ) θ e z ζ ∧
      HasLipschitzLossGrad Set.univ ℓ g L ℓ_star ∧ HasAffineGradVariance Set.univ D g σ₀ σ₁ ∧
      IsTVSensitiveOn Set.univ D β ∧ IsW1SensitiveOn Set.univ D β ∧ HasBoundedLoss ℓ ℓ_max ∧
      HasBoundedErrorSecondMoment P e M ∧ Measurable (Function.uncurry ℓ) ∧
      Measurable (Function.uncurry g) ∧ ∀ t < T,
        4 * (∫ ω, (expectedLoss D ℓ (θ 0 ω - γ • e 0 ω) (θ 0 ω) - ℓ_star) ∂P) / ((T : ℝ) * γ) +
            dicesgdNonConvexBias 100 ℓ_max C₁ C₂ σ_DP * β +
            2 * L * γ * (σ_DP ^ 2 + σ₀ ^ 2) + 2 * L ^ 2 * M ^ 2 * γ ^ 2 <
          ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
  let E100 := EuclideanSpace ℝ (Fin 100); let ℓ : E100 → E100 → ℝ := sepCosLoss 0
  let g : E100 → E100 → E100 := sepCosGrad 0; obtain ⟨hℓ_cont, hg_cont, hbd, hLip, hgnorm_sq⟩ :=
    sepCos_properties (d := 100) (s := 0) (by norm_num)
  have hg_le5 : ∀ x z, ‖g x z‖ ≤ 5 := fun x z ↦ by nlinarith [norm_nonneg (g x z), hgnorm_sq x z]
  let μ₀ : Measure PUnit.{u + 1} := .dirac PUnit.unit; let D : E100 → Measure E100 := fun _ ↦
    .dirac 0; let θ₀ : E100 := WithLp.toLp 2 fun _ : Fin 100 ↦ Real.pi / 2
  obtain ⟨Ω, mΩ, ℱ, P, hP, θ, e, z, ζ, hθ0, he0, hrun⟩ := exists_isDiceSGDRun_of_pushforward μ₀
    (S := fun _ _ ↦ 0) (g := g) (G₀ := 5) (B₀ := 0) (φ := fun _ ↦ 0) (C₁ := 10) (C₂ := 10)
    (σ_DP := 1 / 2) (γ := fun _ ↦ 1 / 2) measurable_const hg_cont.measurable (memLp_const 0)
    (fun x _ ↦ by simpa using hg_le5 x 0) (by norm_num) le_rfl (by norm_num) θ₀ 0
  rw [show (fun x : E100 ↦ μ₀.map (fun _ ↦ (0 : E100))) = D from
    funext fun _ ↦ Measure.map_dirac PUnit.unit] at hrun
  have ⟨_, _, _, hθ_ℱ, _, _, _, _, hζ_meas, hstep_θ, hstep_e, _, hζ_ind, hζ_law⟩ := hrun
  have he_zero : ∀ t ω, e t ω = 0 := fun t ↦ by
    induction t with | zero => exact he0 | succ k ih =>
      intro ω; rw [hstep_e k ω, ih ω, diceErrorStep_def, diceGradEst_def, clipVec_zero,
        clipVec_eq_self_of_norm_le (by norm_num) ((hg_le5 _ _).trans (by norm_num))]; abel
  have herr : HasBoundedErrorSecondMoment P e 0 := ⟨le_rfl, fun t ↦ by
    simp_rw [he_zero t, norm_zero, zero_pow two_ne_zero]; exact ⟨integrable_zero _ _ _, by simp⟩⟩
  have hvar : HasAffineGradVariance univ D g 0 0 := ⟨le_rfl, le_rfl, fun x₁ _ _ _ ↦ by
    rw [show (fun y : E100 ↦ ‖g x₁ y - expectedGrad D g x₁ _‖ ^ 2) = 0 from funext fun y ↦ by
      simp [D, expectedGrad_apply, show g x₁ y = g x₁ 0 by ext i; simp [g, sepCosGrad]]]
    exact ⟨integrable_zero _ _ _, by simp⟩⟩
  refine ⟨Ω, mΩ, ℱ, P, D, ℓ, g, 1, 0, 0, 0, 0, 100, 0, 10, 10, 1 / 2, 1 / 2, θ, e, z, ζ, 2000,
    hP, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num,
    hrun, hLip, hvar, ⟨le_rfl, fun _ _ _ _ ↦ by simp [D]⟩, ⟨le_rfl, fun _ _ _ _ ↦ by simp [D]⟩,
    hbd, herr, hℓ_cont.measurable, hg_cont.measurable, fun t _ ↦ ?_⟩
  have hrhs_le : 4 * (∫ ω, (expectedLoss D ℓ (θ 0 ω - (1 / 2 : ℝ) • e 0 ω) (θ 0 ω) - 0) ∂P) /
      ((2000 : ℝ) * (1 / 2)) + dicesgdNonConvexBias 100 100 10 10 (1 / 2) * 0 +
      2 * 1 * (1 / 2) * ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) + 2 * 1 ^ 2 * 0 ^ 2 * (1 / 2) ^ 2 ≤ 13 / 20 := by
    rw [show (fun ω ↦ expectedLoss D ℓ (θ 0 ω - (1 / 2 : ℝ) • e 0 ω) (θ 0 ω) - 0) =
      fun _ ↦ ℓ θ₀ 0 from funext fun ω ↦ by
        rw [hθ0 ω, he0 ω, smul_zero, sub_zero, sub_zero, expectedLoss_apply]
        dsimp only [D]; rw [integral_dirac], integral_const, probReal_univ, one_smul]
    have hbd0 : ℓ θ₀ 0 ≤ 100 := (abs_le.mp (hbd.2 θ₀ 0)).2; norm_num; linarith
  have hlhs_ge : (25 / 18 : ℝ) ≤ ∫ ω, ‖expectedGrad D g (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    simp_rw [show ∀ x : E100, expectedGrad D g x x = g x 0 from fun x ↦ by
      rw [expectedGrad_apply]; dsimp only [D]; rw [integral_dirac]]
    cases t with
    | zero =>
      simp_rw [show ∀ ω, ‖g (θ 0 ω) 0‖ ^ 2 = 25 from fun ω ↦ by
        rw [hθ0 ω, EuclideanSpace.real_norm_sq_eq]; simp [g, sepCosGrad, θ₀]; norm_num]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
    | succ k =>
      have _ : IsProbabilityMeasure P := hP; let μG : Measure ℝ := gaussianReal 0 (1 / 4 : ℝ≥0)
      let U : Ω → E100 := fun ω ↦ θ k ω - (1 / 2 : ℝ) • g (θ k ω) 0
      have hθ_succ (ω : Ω) : θ (k + 1) ω = U ω - (1 / 2 : ℝ) • ζ (k + 1) ω := by
        have hg_z : g (θ k ω) (z (k + 1) ω) = g (θ k ω) 0 := by ext i; simp [g, sepCosGrad]
        rw [hstep_θ k ω, he_zero k ω, hg_z, diceParamStep_def, diceGradEst_def, clipVec_zero,
          clipVec_eq_self_of_norm_le (by norm_num) ((hg_le5 _ _).trans (by norm_num))]
        dsimp only [U]; module
      have hU_ℱ : StronglyMeasurable[ℱ k] U := (hθ_ℱ k).sub
        ((hg_cont.stronglyMeasurable.comp_measurable ((hθ_ℱ k).measurable.prodMk
          (measurable_const (a := (0 : E100))))).const_smul (1 / 2 : ℝ))
      have hU_meas := hU_ℱ.measurable.mono (ℱ.le k) le_rfl
      have hcoord (i : Fin 100) : Integrable (fun ω ↦ ((g (θ (k + 1) ω) 0) i) ^ 2) P ∧
          (1 / 72 : ℝ) ≤ ∫ ω, ((g (θ (k + 1) ω) 0) i) ^ 2 ∂P := by
        let pi_i : E100 →L[ℝ] ℝ := EuclideanSpace.proj i; let hζk := hζ_meas k
        let Xi : Ω → ℝ := fun ω ↦ pi_i (U ω); let Yi : Ω → ℝ := fun ω ↦ pi_i (ζ (k + 1) ω)
        have hXi_meas : Measurable Xi := pi_i.measurable.comp hU_meas
        have hYi_meas : Measurable Yi := pi_i.measurable.comp hζk
        have hind_i : IndepFun Xi Yi P := indep_of_indep_of_le_right (indep_of_indep_of_le_left
          (hζ_ind k) ((Measurable.comap_le (pi_i.measurable.comp hU_ℱ.measurable)).trans
            le_sup_left)) (by rintro s ⟨A, hA, rfl⟩; exact ⟨pi_i ⁻¹' A, pi_i.measurable hA, rfl⟩)
        have hYi_law : P.map Yi = μG := by
          have hlaw := (hζ_law k).map_eq
          rw [show ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 100) (Fin 100) ℝ) =
            (((1 / 4 : ℝ≥0) : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ)) by push_cast; norm_num]
            at hlaw
          rw [show Yi = (fun f : Fin 100 → ℝ ↦ f i) ∘ WithLp.ofLp ∘ ζ (k + 1) from rfl,
            ← Measure.map_map (measurable_pi_apply i) ((WithLp.measurable_ofLp 2 _).comp hζk),
            ← Measure.map_map (WithLp.measurable_ofLp 2 _) hζk, hlaw,
            multivariateGaussian_smul_one_map_ofLp]
          exact (measurePreserving_eval (fun _ : Fin 100 ↦ μG) i).map_eq
        have _ : IsProbabilityMeasure (P.map Xi) :=
          (Measure.isProbabilityMeasure_map_iff hXi_meas.aemeasurable).mpr inferInstance
        let ψ : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * Real.sin (p.1 - p.2 / 2) ^ 2
        have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
        have hψ_bd (p : ℝ × ℝ) : ‖ψ p‖ ≤ 1 / 4 := by
          dsimp only [ψ]; let s := p.1 - p.2 / 2; rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_abs (Real.sin s), pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one s) 2]
        have hψ_int := integrable_of_norm_le (μ := (P.map Xi).prod μG) hψ_cont.measurable hψ_bd
        have hpt_eq : (fun ω ↦ ((g (θ (k + 1) ω) 0) i) ^ 2) = fun ω ↦ ψ (Xi ω, Yi ω) :=
          funext fun ω ↦ by
            rw [hθ_succ ω]; change
              (Real.sin (((U ω).ofLp i - (1 / 2 : ℝ) * (ζ (k + 1) ω).ofLp i) - 0 * 0) / 2) ^ 2 =
                (1 / 4 : ℝ) * Real.sin ((U ω).ofLp i - (ζ (k + 1) ω).ofLp i / 2) ^ 2
            rw [show ((U ω).ofLp i - (1 / 2 : ℝ) * (ζ (k + 1) ω).ofLp i) - 0 * 0 =
              (U ω).ofLp i - (ζ (k + 1) ω).ofLp i / 2 by ring]; ring
        rw [hpt_eq]; refine ⟨integrable_of_norm_le
          (hψ_cont.measurable.comp (hXi_meas.prodMk hYi_meas)) fun _ ↦ hψ_bd _, ?_⟩
        rw [← integral_map (hXi_meas.prodMk hYi_meas).aemeasurable
          hψ_cont.stronglyMeasurable.aestronglyMeasurable,
          hind_i.map_prod_eq_prod_map_map hXi_meas.aemeasurable hYi_meas.aemeasurable, hYi_law,
          integral_prod _ hψ_int]
        simpa using integral_mono (integrable_const (1 / 72 : ℝ)) hψ_int.integral_prod_left fun x ↦
          by dsimp only [ψ, μG]; rw [integral_const_mul]; linarith [integral_sin_sq_gaussian_ge x]
      rw [show (fun ω ↦ ‖g (θ (k + 1) ω) 0‖ ^ 2) = fun ω ↦
          ∑ i : Fin 100, ((g (θ (k + 1) ω) 0) i) ^ 2 from funext fun _ ↦
            EuclideanSpace.real_norm_sq_eq _, integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
      exact (show (25 / 18 : ℝ) = ∑ _i : Fin 100, (1 / 72 : ℝ) by simp; norm_num).trans_le
        (Finset.sum_le_sum fun i _ ↦ (hcoord i).2)
  linarith
private lemma integral_two_atoms {Z F : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a b : Z) (f : Z → F) : ∫ y, f y ∂(ENNReal.ofReal p • .dirac a + ENNReal.ofReal q • .dirac b) =
      p • f a + q • f b := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq]
/-- **Multi-dimensional (`d = 2`) joint intended-domain non-vacuity witness** on
`EuclideanSpace ℝ (Fin 2)` with positive performative sensitivity and gradient variance. -/
theorem exists_multidim_joint_nonvacuity_dicesgd :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (D : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L ℓ_star σ₀ σ₁ β ℓ_max M C₁ C₂ σ_DP γ : ℝ) (θ e z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < σ₀ ∧ 0 < σ_DP ∧ 0 < C₁ ∧ C₁ < C₂ ∧ 0 < M ∧ 0 < γ ∧
      L * (1 + σ₁ ^ 2) * γ ≤ 1 / 2 ∧ IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP (fun _ ↦ γ) θ e z ζ ∧
      HasLipschitzLossGrad Set.univ ℓ g L ℓ_star ∧ HasAffineGradVariance Set.univ D g σ₀ σ₁ ∧
      ¬ HasAffineGradVariance Set.univ D g 0 0 ∧ IsTVSensitiveOn Set.univ D β ∧
      ¬ IsTVSensitiveOn Set.univ D 0 ∧ IsW1SensitiveOn Set.univ D β ∧ HasBoundedLoss ℓ ℓ_max ∧
      HasBoundedErrorSecondMoment P e M ∧ Measurable (Function.uncurry ℓ) ∧
      Measurable (Function.uncurry g) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let zp : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let zn : E2 := -zp; let proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hzp0 : zp.ofLp (0 : Fin 2) = 1 := by rw [PiLp.ofLp_single, Pi.single_eq_same]
  have hzp_sq : ‖zp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [zp]
  have hz_dist : dist zp zn = 2 := by
    rw [dist_eq_norm, show zp - zn = (2 : ℝ) • zp by dsimp only [zn]; module, norm_smul,
      Real.norm_of_nonneg zero_le_two]; nlinarith [norm_nonneg zp, hzp_sq]
  let p : E2 → ℝ := fun x ↦ (1 + (1 / 2 : ℝ) * Real.sin (proj0 x)) / 2
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  have hp_01 (x : E2) : 0 ≤ p x ∧ p x ≤ 1 := ⟨by
    dsimp only [p]; linarith [Real.neg_one_le_sin (proj0 x)], by
    dsimp only [p]; linarith [Real.sin_le_one (proj0 x)]⟩
  have hp0_val : p 0 = 1 / 2 := by simp only [p, map_zero, Real.sin_zero]; norm_num
  have hp_lip (x y : E2) : |p x - p y| ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
    rw [show p x - p y = (1 / 4 : ℝ) * (Real.sin (proj0 x) - Real.sin (proj0 y)) by
      dsimp only [p]; ring, abs_mul, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans ?_) (by norm_num)
    change |(x - y) (0 : Fin 2)| ≤ ‖x - y‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let S (x : E2) (ξ : ℝ) := if ξ ≤ p x then zp else zn; let D (x : E2) := μ₀.map (S x)
  have hS_meas : Measurable (Function.uncurry S) := Measurable.ite (measurableSet_le measurable_snd
    (hp_cont.measurable.comp measurable_fst)) measurable_const measurable_const
  have hS_x (x : E2) : Measurable (S x) := hS_meas.comp (measurable_const.prodMk measurable_id)
  have hD_atoms (x : E2) : D x = ENNReal.ofReal (p x) • .dirac zp +
      ENNReal.ofReal (1 - p x) • .dirac zn := by
    obtain ⟨hp0, hp1⟩ := hp_01 x; ext A hA; rw [Measure.map_apply (hS_x x) hA]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    by_cases h1 : zp ∈ A <;> by_cases h2 : zn ∈ A
    · rw [show S x ⁻¹' A = univ by ext ξ; by_cases hξ : ξ ≤ p x <;> simp [S, hξ, h1, h2],
        measure_univ, indicator_of_mem h1, indicator_of_mem h2]
      simp only [Pi.one_apply, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]; norm_num
    · rw [show S x ⁻¹' A = Iic (p x) by ext ξ; by_cases hξ : ξ ≤ p x <;> simp [S, hξ, h1, h2],
        Measure.restrict_apply measurableSet_Iic, show Iic (p x) ∩ Icc (0 : ℝ) 1 = Icc 0 (p x) by
          ext ξ; simp only [mem_inter_iff, mem_Iic, mem_Icc]; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩,
            fun h ↦ ⟨h.2, h.1, h.2.trans hp1⟩⟩,
        Real.volume_Icc, sub_zero, indicator_of_mem h1, indicator_of_notMem h2]; simp
    · rw [show S x ⁻¹' A = Ioi (p x) by ext ξ; by_cases hξ : ξ ≤ p x <;>
          simp [S, hξ, h1, h2, lt_iff_not_ge], Measure.restrict_apply measurableSet_Ioi,
        show Ioi (p x) ∩ Icc (0 : ℝ) 1 = Ioc (p x) 1 by
          ext ξ; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
            fun h ↦ ⟨h.1, hp0.trans h.1.le, h.2⟩⟩,
        Real.volume_Ioc, indicator_of_notMem h1, indicator_of_mem h2]; simp
    · simp [show S x ⁻¹' A = ∅ by ext ξ; by_cases hξ : ξ ≤ p x <;> simp [S, hξ, h1, h2], h1, h2]
  let ℓ : E2 → E2 → ℝ := sepCosLoss 1; let g : E2 → E2 → E2 := sepCosGrad 1
  obtain ⟨hℓ_cont, hg_cont, hbd, hLip, hgnorm_sq⟩ := sepCos_properties (d := 2) (s := 1) (by simp)
  have hg_le : ∀ x z, ‖g x z‖ ≤ 3 / 4 := fun x z ↦ by nlinarith [norm_nonneg (g x z), hgnorm_sq x z]
  obtain ⟨Ω, mΩ, ℱ, P, hP, θ, e, z, ζ, _, he0, hrun⟩ := exists_isDiceSGDRun_of_pushforward μ₀
    (S := S) (g := g) (G₀ := 3 / 4) (B₀ := 0) (φ := fun _ ↦ 0) (C₁ := 1 / 4) (C₂ := 1)
    (σ_DP := 1 / 2) (γ := fun _ ↦ 1 / 4) hS_meas hg_cont.measurable (memLp_const 0)
    (fun x ξ ↦ by simpa using hg_le x (S x ξ)) (by norm_num) (by norm_num) (by norm_num) 0 0
  have _ : IsProbabilityMeasure P := hP; have hD_prob := hrun.2.2.1
  have he_le1 : ∀ t ω, ‖e t ω‖ ≤ 1 := fun t ↦ by
    induction t with | zero => intro ω; simp [he0 ω] | succ k ih =>
      intro ω; rw [hrun.2.2.2.2.2.2.2.2.2.2.1 k ω, diceErrorStep_def, diceGradEst_def,
        clipVec_eq_self_of_norm_le zero_le_one (ih ω),
        show e k ω + g (θ k ω) (z (k + 1) ω) - (clipVec (1 / 4) (g (θ k ω) (z (k + 1) ω)) + e k ω) =
          -(clipVec (1 / 4) (g (θ k ω) (z (k + 1) ω)) - g (θ k ω) (z (k + 1) ω)) by abel, norm_neg]
      exact (norm_clipVec_sub_self_le (by norm_num) (hg_le _ _)).trans (by norm_num)
  have herr : HasBoundedErrorSecondMoment P e 1 := ⟨zero_le_one, fun t ↦ by
    have hpt (ω : Ω) : ‖e t ω‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (he_le1 t ω) 2
    have hint := integrable_of_norm_le (μ := P) (B := 1)
      (((hrun.2.2.2.2.1 t).measurable.mono (ℱ.le t) le_rfl).norm.pow_const 2) fun ω ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le (by simpa using hpt ω)
    exact ⟨hint, (integral_mono hint (integrable_const (1 ^ 2)) hpt).trans_eq (by simp)⟩⟩
  have hvar : HasAffineGradVariance univ D g (3 / 2) 0 := ⟨by norm_num, le_rfl, fun x₁ _ x₂ _ ↦ by
    obtain ⟨hp0, hp1⟩ := hp_01 x₂; refine ⟨hD_atoms x₂ ▸
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), ?_⟩
    have hm_le : ‖expectedGrad D g x₁ x₂‖ ≤ 3 / 4 := by
      rw [expectedGrad_apply, hD_atoms x₂, integral_two_atoms hp0 (sub_nonneg.mpr hp1)]
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hp0,
        Real.norm_of_nonneg (sub_nonneg.mpr hp1)]; nlinarith [hg_le x₁ zp, hg_le x₁ zn]
    rw [hD_atoms x₂, integral_two_atoms hp0 (sub_nonneg.mpr hp1), smul_eq_mul, smul_eq_mul]
    have hsub (z : E2) : ‖g x₁ z - expectedGrad D g x₁ x₂‖ ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hg_le x₁ z])) 2
    nlinarith [hsub zp, hsub zn]⟩
  have hsin1_pos := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hnot_var0 : ¬ HasAffineGradVariance univ D g 0 0 := by
    intro hv0; have h00 := (hv0.2.2 0 (mem_univ 0) 0 (mem_univ 0)).2
    have hD0 : D 0 = ENNReal.ofReal (1 / 2) • .dirac zp + ENNReal.ofReal (1 / 2) • .dirac zn := by
      rw [hD_atoms 0, hp0_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hg0_add : g 0 zp + g 0 zn = 0 := by
      ext i; change Real.sin (0 - 1 * zp.ofLp i) / 2 + Real.sin (0 - 1 * (-zp.ofLp i)) / 2 = 0
      rw [one_mul, one_mul, zero_sub, zero_sub, neg_neg, Real.sin_neg]; ring
    have hm0 : expectedGrad D g 0 0 = 0 := by rw [expectedGrad_apply, hD0,
      integral_two_atoms (by norm_num) (by norm_num), ← smul_add, hg0_add, smul_zero]
    rw [hm0, hD0, integral_two_atoms (by norm_num) (by norm_num)] at h00
    simp only [sq (0 : ℝ), zero_mul, add_zero, sub_zero, smul_eq_mul] at h00
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h00
    have h0 : 0 < ((g 0 zp) (0 : Fin 2)) ^ 2 := by
      change 0 < (Real.sin (0 - 1 * zp.ofLp (0 : Fin 2)) / 2) ^ 2
      rw [hzp0, one_mul, zero_sub, Real.sin_neg]; nlinarith [hsin1_pos]
    linarith [sq_nonneg ((g 0 zp) (1 : Fin 2)), sq_nonneg ‖g 0 zn‖]
  have hTV : IsTVSensitiveOn univ D (1 / 2) := ⟨by norm_num, fun x _ y _ ↦ by
    have _ := hD_prob x; have _ := hD_prob y
    obtain ⟨hx0, hx1⟩ := hp_01 x; obtain ⟨hy0, hy1⟩ := hp_01 y
    have hetv : etvDist (D x) (D y) ≤ 2 * ENNReal.ofReal |p x - p y| := by
      rw [etvDist_le_two_mul_iff (by simp)]; intro A hA; rw [hD_atoms x, hD_atoms y]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases h1 : zp ∈ A <;> by_cases h2 : zn ∈ A
      · simp only [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one,
          ← ENNReal.ofReal_add hx0 (sub_nonneg.mpr hx1),
          ← ENNReal.ofReal_add hy0 (sub_nonneg.mpr hy1)]; ring_nf; exact le_self_add
      · simp only [indicator_of_mem h1, indicator_of_notMem h2, Pi.one_apply, mul_one, mul_zero,
          add_zero, ← ENNReal.ofReal_add hy0 (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (p x - p y)])
      · simp only [indicator_of_notMem h1, indicator_of_mem h2, Pi.one_apply, mul_zero, mul_one,
          zero_add, ← ENNReal.ofReal_add (sub_nonneg.mpr hy1) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (p x - p y)])
      · simp [h1, h2]
    have htv : tvDist (D x) (D y) ≤ 2 * |p x - p y| := by
      rw [tvDist]; simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    linarith [hp_lip x y]⟩
  have hnot_TV0 : ¬ IsTVSensitiveOn univ D 0 := fun h0 ↦ by
    have htv0 : tvDist (D zp) (D 0) ≤ 0 := by simpa using h0.2 zp (mem_univ _) 0 (mem_univ _)
    have hne : zn ≠ zp := fun h ↦ by linarith [hz_dist, show dist zp zn = 0 by simp [h]]
    have hr (x : E2) : (D x).real {zp} = p x := by
      simp [Measure.real, hD_atoms x, hne, ENNReal.toReal_ofReal (hp_01 x).1]
    have hp_tv := abs_measureReal_sub_le_tvDist (μ := D zp) (ν := D 0) (measurableSet_singleton zp)
    rw [hr zp, hr 0, hp0_val] at hp_tv; dsimp only [p] at hp_tv
    rw [show proj0 zp = 1 from hzp0] at hp_tv
    linarith [le_abs_self ((1 + (1 / 2 : ℝ) * Real.sin 1) / 2 - 1 / 2), hsin1_pos]
  have hW1 : IsW1SensitiveOn univ D (1 / 2) := ⟨by norm_num, fun x _ y _ ↦ by
    have hw_ord (u v : E2) (huv : p u ≤ p v) :
        TauCeti.wassersteinEDist 1 (D u) (D v) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖u - v‖) := by
      let π : Measure (E2 × E2) := μ₀.map (fun ξ ↦ (S u ξ, S v ξ))
      have hπ : TauCeti.IsCoupling π (D u) (D v) :=
        ⟨by rw [Measure.fst, Measure.map_map measurable_fst ((hS_x u).prodMk (hS_x v))]; rfl,
          by rw [Measure.snd, Measure.map_map measurable_snd ((hS_x u).prodMk (hS_x v))]; rfl⟩
      have hle1 := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 1) measurable_edist
        one_ne_zero ENNReal.one_ne_top hπ; simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle1
      rw [lintegral_map measurable_edist ((hS_x u).prodMk (hS_x v))] at hle1
      have hpt (ξ : ℝ) : edist (S u ξ) (S v ξ) ≤
          (Ioc (p u) (p v)).indicator (fun _ ↦ ENNReal.ofReal 2) ξ := by
        by_cases h1 : ξ ≤ p u; · simp [S, h1, h1.trans huv]
        by_cases h2 : ξ ≤ p v
        · rw [indicator_of_mem (mem_Ioc.mpr ⟨lt_of_not_ge h1, h2⟩)]
          exact le_of_eq (by simp [S, h1, h2, edist_dist, dist_comm zn zp, hz_dist])
        · simp [S, h1, h2]
      have hsub : Ioc (p u) (p v) ⊆ Icc (0 : ℝ) 1 := fun _ h ↦
        ⟨(hp_01 u).1.trans h.1.le, h.2.trans (hp_01 v).2⟩
      have hlin : ∫⁻ ξ, edist (S u ξ) (S v ξ) ∂μ₀ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (p v - p u) :=
        (lintegral_mono (μ := μ₀) hpt).trans_eq (by
          rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
            Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc])
      refine hle1.trans (hlin.trans ?_); rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [hp_lip u v, abs_sub_comm (p u) (p v) ▸ le_abs_self (p v - p u)])
    rcases le_total (p x) (p y) with hxy | hyx; · exact hw_ord x y hxy
    rw [TauCeti.wassersteinEDist_comm measurable_edist, norm_sub_rev]; exact hw_ord y x hyx⟩
  exact ⟨Ω, mΩ, ℱ, P, D, ℓ, g, 1, 0, 3 / 2, 0, 1 / 2, 2, 1, 1 / 4, 1, 1 / 2, 1 / 4, θ, e, z, ζ,
    hP, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one, by norm_num,
    by norm_num, hrun, hLip, hvar, hnot_var0, hTV, hnot_TV0, hW1, hbd, herr, hℓ_cont.measurable,
    hg_cont.measurable⟩
end Papers.arxiv_2404_10995
