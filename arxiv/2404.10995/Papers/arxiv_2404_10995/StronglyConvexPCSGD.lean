module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_10995.AppendixA
public import Papers.arxiv_2404_10995.Rollout

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Strongly Convex PCSGD Convergence and Clipping Bias Upper Bound

Formalizes Appendix B (`\label{app:pf_scvx}`, Lemmas 3 and 4) and Theorem 3 of
Qiang Li, Michal Yemini, and Hoi-To Wai, `arXiv:2404.10995v2`, establishing finite-time expected
squared distance bounds and `O(1 / (μ - L * β) ^ 2)` asymptotic clipping bias upper bounds for
Projected Clipped SGD (`PCSGD`) with Gaussian DP noise under `μ`-strong convexity.

## Formalization Notes
- **Full step-size regime in Theorem 3 (`arXiv:2404.10995v2`)**: Appendix B
  invokes Lemma 1 (`lem:aux`) with `p = 1` for `γ_t ≤ 2 / (μ - L * β)`, where
  `1 - (μ - L * β) * γ_t` can be negative above `1 / (μ - L * β)`; Theorem 3 still holds across
  `(0, 2 / (μ - L * β)]` via `norm_sub_performativeStable_le` and unrolling from the last excursion.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995
open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Lemma 4 (`lem:inner`): expected clipping bias and distribution-shift inner product -/

section ClippedBiasBounds
variable {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Z]

private lemma integrable_grad_diag_of_coupled {X : Set E} {D : E → Measure Z} {g : E → Z → E}
    {G : ℝ} (hG : HasCoupledBoundedLossGrad X D g G) {θ_val : E} (hθ : θ_val ∈ X)
    (hg_meas : Measurable (g θ_val)) [IsProbabilityMeasure (D θ_val)] :
    Integrable (g θ_val) (D θ_val) :=
  (integrable_const G).mono' hg_meas.stronglyMeasurable.aestronglyMeasurable
    ((hasCoupledBoundedLossGrad_iff.mp hG).2 θ_val hθ)

/-- **Expected clipping bias bound (`eq:lb_clip_ell`, lines 978–986)** under decision-coupled A3. -/
theorem norm_integral_clipVec_sub_expectedGrad_le_of_coupled [NormedSpace ℝ E] {X : Set E}
    {D : E → Measure Z} {g : E → Z → E} {c G : ℝ} (hc : 0 ≤ c)
    (hG : HasCoupledBoundedLossGrad X D g G) {θ_val : E} (hθ : θ_val ∈ X)
    (hg_meas : Measurable (g θ_val)) [IsProbabilityMeasure (D θ_val)] :
    ‖(∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_val‖ ≤
      max (G - c) 0 := by
  rw [expectedGrad_apply]
  exact norm_integral_clipVec_sub_le hc (integrable_grad_diag_of_coupled hG hθ hg_meas)
    ((hasCoupledBoundedLossGrad_iff.mp hG).2 θ_val hθ)

/-- **Expected clipping bias bound (`eq:lb_clip_ell`)** under uncoupled A3. -/
theorem norm_integral_clipVec_sub_expectedGrad_le [NormedSpace ℝ E] {X : Set E}
    {D : E → Measure Z} {g : E → Z → E} {c G : ℝ} (hc : 0 ≤ c) (hG : HasBoundedLossGrad X g G)
    {θ_val : E} (hθ : θ_val ∈ X) (hg_meas : Measurable (g θ_val))
    [IsProbabilityMeasure (D θ_val)] :
    ‖(∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_val‖ ≤
      max (G - c) 0 :=
  norm_integral_clipVec_sub_expectedGrad_le_of_coupled hc (hG.hasCoupledBoundedLossGrad D) hθ
    hg_meas

variable [InnerProductSpace ℝ E] [PseudoMetricSpace Z]

private lemma integrable_grad_offDiag_of_coupled {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {L ℓ_star G : ℝ} (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star)
    (hG : HasCoupledBoundedLossGrad X D g G) {θ₁ θ₂ : E} (h₁ : θ₁ ∈ X) (h₂ : θ₂ ∈ X)
    (hg_meas : Measurable (Function.uncurry g)) [IsProbabilityMeasure (D θ₂)] :
    Integrable (g θ₁) (D θ₂) :=
  (integrable_const (L * ‖θ₁ - θ₂‖ + G)).mono'
    (hg_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
    (((hasCoupledBoundedLossGrad_iff.mp hG).2 θ₂ h₂).mono fun z hz ↦ by
      have := hLip.grad_sub_le h₁ h₂ z z; rw [dist_self, add_zero] at this
      linarith [norm_le_norm_sub_add (g θ₁ z) (g θ₂ z)])

/-- **Lemma 4 (`lem:inner`, lines 879–886, 960–997)** under A2, coupled A3, A5, and `L * β < μ`. -/
theorem inner_clipVec_bias_lower_bound_of_coupled {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ L ℓ_star c G β : ℝ} (hc : 0 ≤ c)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hG : HasCoupledBoundedLossGrad X D g G)
    (hW1 : IsW1SensitiveOn X D β) (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hg_meas : Measurable (Function.uncurry g)) (hβL : L * β < μ) {θ_val θ_PS : E}
    (hθ : θ_val ∈ X) (hθ_PS : θ_PS ∈ X) [IsProbabilityMeasure (D θ_val)]
    [IsProbabilityMeasure (D θ_PS)] :
    -(L * β + (μ - L * β) / 2) * ‖θ_val - θ_PS‖ ^ 2 - 2 * max (G - c) 0 ^ 2 / (μ - L * β) ≤
      ⟪θ_val - θ_PS,
        (∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_PS⟫_ℝ := by
  set μ_tilde : ℝ := μ - L * β; have hμ_tilde : 0 < μ_tilde := sub_pos.mpr hβL
  set M : ℝ := max (G - c) 0
  have hg_val_meas : Measurable (g θ_val) := hg_meas.comp (measurable_const.prodMk measurable_id)
  have hclip_le := norm_integral_clipVec_sub_expectedGrad_le_of_coupled hc hG hθ hg_val_meas
  have hshift_le : ‖expectedGrad D g θ_val θ_val - expectedGrad D g θ_val θ_PS‖ ≤
      L * β * ‖θ_val - θ_PS‖ := by
    rw [expectedGrad_apply, expectedGrad_apply]
    linarith [norm_integral_sub_integral_le_of_wassersteinEDist_le hLip.nonneg
      (mul_nonneg (isW1SensitiveOn_iff.mp hW1).1 (norm_nonneg _))
      (fun z₁ z₂ ↦ by simpa only [sub_self, norm_zero, zero_add] using hLip.grad_sub_le hθ hθ z₁ z₂)
      (integrable_grad_diag_of_coupled hG hθ hg_val_meas)
      (integrable_grad_offDiag_of_coupled hLip hG hθ hθ_PS hg_meas)
      hd ((isW1SensitiveOn_iff.mp hW1).2 θ_val hθ θ_PS hθ_PS)]
  have htot : ‖(∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_PS‖ ≤
      M + L * β * ‖θ_val - θ_PS‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val))
      (expectedGrad D g θ_val θ_val) (expectedGrad D g θ_val θ_PS)]
  have hcs : -(‖θ_val - θ_PS‖ * (M + L * β * ‖θ_val - θ_PS‖)) ≤ ⟪θ_val - θ_PS,
      (∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_PS⟫_ℝ := by
    have := (neg_le_abs _).trans (abs_real_inner_le_norm (θ_val - θ_PS)
      ((∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_PS))
    linarith [mul_le_mul_of_nonneg_left htot (norm_nonneg (θ_val - θ_PS))]
  have hyoung : 0 ≤ (μ_tilde / 2) * ‖θ_val - θ_PS‖ ^ 2 + 2 * M ^ 2 / μ_tilde -
      ‖θ_val - θ_PS‖ * M :=
    (show 0 ≤ ((μ_tilde * ‖θ_val - θ_PS‖ - M) ^ 2 + 3 * M ^ 2) / (2 * μ_tilde) by positivity
      ).trans_eq (by field_simp [hμ_tilde.ne']; ring)
  nlinarith

/-- **Lemma 4 (`lem:inner`)** under uncoupled A3 (`HasBoundedLossGrad`). -/
theorem inner_clipVec_bias_lower_bound {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ L ℓ_star c G β : ℝ} (hc : 0 ≤ c)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hG : HasBoundedLossGrad X g G)
    (hW1 : IsW1SensitiveOn X D β) (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hg_meas : Measurable (Function.uncurry g)) (hβL : L * β < μ) {θ_val θ_PS : E}
    (hθ : θ_val ∈ X) (hθ_PS : θ_PS ∈ X) [IsProbabilityMeasure (D θ_val)]
    [IsProbabilityMeasure (D θ_PS)] :
    -(L * β + (μ - L * β) / 2) * ‖θ_val - θ_PS‖ ^ 2 - 2 * max (G - c) 0 ^ 2 / (μ - L * β) ≤
      ⟪θ_val - θ_PS,
        (∫ z_val, clipVec c (g θ_val z_val) ∂(D θ_val)) - expectedGrad D g θ_val θ_PS⟫_ℝ :=
  inner_clipVec_bias_lower_bound_of_coupled hc hLip (hG.hasCoupledBoundedLossGrad D) hW1 hd
    hg_meas hβL hθ hθ_PS

end ClippedBiasBounds

/-! ### Lemma 3 (`lem:onedes`): one-step conditional and unconditional PCSGD descent -/

section OneStepDescent
variable {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Set (EuclideanSpace ℝ (Fin d))} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
  {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {μ c G σ_DP : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {z : ℕ → Ω → Z}
  {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_PS : EuclideanSpace ℝ (Fin d)}

private lemma extendKernelOnClosed (hX_closed : IsClosed X) (hD_meas : Measurable D)
    (hD_prob : ∀ x ∈ X, IsProbabilityMeasure (D x)) {θ_ref : EuclideanSpace ℝ (Fin d)}
    (hθ_ref : θ_ref ∈ X) :
    ∃ κ : EuclideanSpace ℝ (Fin d) → Measure Z,
      Measurable κ ∧ (∀ x, IsProbabilityMeasure (κ x)) ∧ ∀ x ∈ X, κ x = D x := by
  classical
  let κ : EuclideanSpace ℝ (Fin d) → Measure Z := fun x ↦ if x ∈ X then D x else D θ_ref
  refine ⟨κ, Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_,
    fun x ↦ by by_cases hx : x ∈ X <;> simp only [κ, hx, ↓reduceIte] <;>
      first | exact hD_prob x hx | exact hD_prob θ_ref hθ_ref, fun x hx ↦ by simp [κ, hx]⟩
  rw [show (fun x ↦ κ x A) = X.piecewise (fun x ↦ D x A) (fun _ ↦ D θ_ref A) from
    funext fun x ↦ by by_cases hx : x ∈ X <;> simp [κ, Set.piecewise, hx]]
  exact Measurable.piecewise hX_closed.measurableSet ((Measure.measurable_coe hA).comp hD_meas)
    measurable_const

omit [IsProbabilityMeasure P] in
private lemma integrable_inner_of_memLp_two {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f₁ f₂ : Ω → F} (h₁ : MemLp f₁ 2 P) (h₂ : MemLp f₂ 2 P) :
    Integrable (fun ω ↦ ⟪f₁ ω, f₂ ω⟫_ℝ) P :=
  (h₁.norm.integrable_mul h₂.norm).mono' (h₁.aestronglyMeasurable.inner h₂.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

omit [IsProbabilityMeasure P] in
private lemma integrable_clipVec_grad (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ)
    (hg_meas : Measurable (Function.uncurry g)) {θ_val : EuclideanSpace ℝ (Fin d)}
    [IsProbabilityMeasure (D θ_val)] :
    Integrable (fun z_val ↦ clipVec c (g θ_val z_val)) (D θ_val) :=
  (integrable_const c).mono' (((measurable_clipVec hrun.1.1).comp hg_meas).comp
    (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_clipVec_le hrun.1.1)

omit [IsProbabilityMeasure P] in
private lemma aesm_inner_expectedGrad (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ)
    (hg_meas : Measurable (Function.uncurry g)) (t : ℕ) [IsProbabilityMeasure (D θ_PS)] :
    AEStronglyMeasurable (fun ω ↦ ⟪θ t ω - θ_PS, expectedGrad D g (θ t ω) θ_PS⟫_ℝ) P := by
  have hθ_meas : Measurable (θ t) := (hrun.2.2.2.2.1 t).measurable.mono (ℱ.le t) le_rfl
  have hexp_sm : StronglyMeasurable (fun x ↦ expectedGrad D g x θ_PS) :=
    hg_meas.stronglyMeasurable.integral_prod_right'
  exact (continuous_inner.stronglyMeasurable.comp_measurable
    ((hθ_meas.sub_const θ_PS).prodMk (hexp_sm.measurable.comp hθ_meas))).aestronglyMeasurable

section OneStepShared
variable (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ) (hX_closed : IsClosed X)
  (hμ : IsExpectedStronglyConvex X D ℓ g μ) (hps : IsPerformativeStableOn X D ℓ θ_PS)
  (hg_meas : Measurable (Function.uncurry g))
include hrun hX_closed hμ hps hg_meas

/-- **Conditional Lemma 3 (`lem:onedes`, `lemeq:onedes-pcsgd`, lines 865–877, 905–958)** under
A1 and decision-coupled A3 (`0 ≤ γ (t + 1)`). -/
theorem condExp_pcsgd_sq_dist_le_of_coupled (hG : HasCoupledBoundedLossGrad X D g G) {t : ℕ}
    (hγ : 0 ≤ γ (t + 1)) :
    P[fun ω ↦ ‖θ (t + 1) ω - θ_PS‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
      (1 - 2 * μ * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2 - 2 * γ (t + 1) * ⟪θ t ω - θ_PS,
        (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ +
      (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 := by
  have hc := hrun.1.1; have hθ_mem := hrun.mem_set hX_closed hμ.convex
  have hθ_sm := hrun.2.2.2.2.1 t; have hz_meas := hrun.2.2.2.2.2.2.1 t
  have hζ_meas := hrun.2.2.2.2.2.2.2.1 t; have hindep := hrun.2.2.2.2.2.2.2.2.2.2.1 t
  have hζ_law := hrun.2.2.2.2.2.2.2.2.2.2.2 t
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  obtain ⟨κ, hκ_meas, hκ_prob, hκ_eq⟩ := extendKernelOnClosed hX_closed hrun.2.1 hrun.2.2.1 hps'.1
  have hrect_κ : ∀ B, MeasurableSet[ℱ t] B → ∀ A, MeasurableSet A →
      P (B ∩ z (t + 1) ⁻¹' A) = ∫⁻ ω in B, κ (θ t ω) A ∂P := fun B hB A hA ↦ by
    rw [hrun.2.2.2.2.2.2.2.2.2.1 t B hB A hA]
    exact lintegral_congr fun ω ↦ by rw [hκ_eq (θ t ω) (hθ_mem t ω)]
  let φ_clip : EuclideanSpace ℝ (Fin d) × Z → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ clipVec c (g p.1 p.2)
  have hφ_clip_meas : Measurable φ_clip := (measurable_clipVec hc).comp hg_meas
  let U_clip : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ φ_clip (θ t ω, z (t + 1) ω)
  have hU_clip_lp : MemLp U_clip 2 P := (memLp_const c).mono'
    (hφ_clip_meas.comp ((hθ_sm.measurable.mono (ℱ.le t) le_rfl).prodMk
      hz_meas)).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun _ ↦ norm_clipVec_le hc)
  have hdiff_sm : StronglyMeasurable[ℱ t] (fun ω ↦ θ t ω - θ_PS) :=
    hθ_sm.sub stronglyMeasurable_const
  have hdiff_lp : MemLp (fun ω ↦ θ t ω - θ_PS) 2 P := (hrun.2.2.2.2.2.1 t).sub (memLp_const θ_PS)
  have hζ_lp := memLp_two_multivariateGaussianNoise hζ_meas hζ_law
  have hdiff_sq_int : Integrable (fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2) P :=
    hdiff_lp.integrable_norm_pow two_ne_zero
  have h_in_clip_int := integrable_inner_of_memLp_two hdiff_lp hU_clip_lp
  have h_clip_sq_int := hU_clip_lp.integrable_norm_pow two_ne_zero
  have hce_diff_sq : P[fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2 :=
    ae_of_all _ (congrFun (condExp_of_stronglyMeasurable (ℱ.le t) (hdiff_sm.norm.pow 2)
      hdiff_sq_int))
  have hce_in_clip : P[fun ω ↦ ⟪θ t ω - θ_PS, U_clip ω⟫_ℝ | ℱ t] =ᵐ[P] fun ω ↦
      ⟪θ t ω - θ_PS, ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))⟫_ℝ := by
    let φ_in : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ⟪p.1 - θ_PS, φ_clip p⟫_ℝ
    have hφ_in_sm : StronglyMeasurable φ_in := (continuous_inner.measurable.comp
      ((measurable_fst.sub_const θ_PS).prodMk hφ_clip_meas)).stronglyMeasurable
    refine (condExp_comp_eq_integral_of_condLaw (ℱ.le t) hθ_sm.measurable hz_meas hκ_meas hκ_prob
      hrect_κ hφ_in_sm h_in_clip_int).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢; rw [hω, hκ_eq (θ t ω) (hθ_mem t ω)]
    have _ : IsProbabilityMeasure (D (θ t ω)) := hrun.2.2.1 (θ t ω) (hθ_mem t ω)
    simpa only [φ_in, φ_clip, innerSL_apply_apply] using
      (innerSL ℝ (θ t ω - θ_PS)).integral_comp_comm (integrable_clipVec_grad hrun hg_meas)
  have hm₁_le := sup_le (ℱ.le t) hz_meas.comap_le
  have hU_clip_sm₁ :
      StronglyMeasurable[ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance] U_clip :=
    (hφ_clip_meas.comp ((hθ_sm.measurable.mono le_sup_left le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl))).stronglyMeasurable
  have hce_clip_sq : P[fun ω ↦ ‖U_clip ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ min (c ^ 2) (G ^ 2) := by
    refine (condExp_comp_eq_integral_of_condLaw (ℱ.le t) hθ_sm.measurable hz_meas hκ_meas hκ_prob
      hrect_κ (hφ_clip_meas.norm.pow_const 2).stronglyMeasurable h_clip_sq_int).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢; rw [hω, hκ_eq (θ t ω) (hθ_mem t ω)]
    have _ : IsProbabilityMeasure (D (θ t ω)) := hrun.2.2.1 (θ t ω) (hθ_mem t ω)
    refine (integral_mono_ae ((integrable_const (c ^ 2)).mono' ((hφ_clip_meas.norm.pow_const 2).comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]; gcongr
        exact norm_clipVec_le hc))
      (integrable_const _) (((hasCoupledBoundedLossGrad_iff.mp hG).2 (θ t ω) (hθ_mem t ω)).mono
        fun _ hz ↦ le_min (pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le hc) 2)
          (pow_le_pow_left₀ (norm_nonneg _) ((norm_clipVec_le_norm hc).trans hz) 2))).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  let a₁ := -2 * γ (t + 1); let a₂ := γ (t + 1) ^ 2; let a₃ := 2 * γ (t + 1) ^ 2
  have h_in_ζ_int := integrable_inner_of_memLp_two hdiff_lp hζ_lp
  have h_clip_ζ_int := integrable_inner_of_memLp_two hU_clip_lp hζ_lp
  have hζ_sq_int := hζ_lp.integrable_norm_pow two_ne_zero
  let f1 : Ω → ℝ := (fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2) + a₁ • (fun ω ↦ ⟪θ t ω - θ_PS, U_clip ω⟫_ℝ)
  let f2 : Ω → ℝ := f1 + a₁ • (fun ω ↦ ⟪θ t ω - θ_PS, ζ (t + 1) ω⟫_ℝ)
  let f3 : Ω → ℝ := a₂ • (fun ω ↦ ‖U_clip ω‖ ^ 2) + a₃ • (fun ω ↦ ⟪U_clip ω, ζ (t + 1) ω⟫_ℝ)
  let f4 : Ω → ℝ := f3 + a₂ • (fun ω ↦ ‖ζ (t + 1) ω‖ ^ 2)
  have hi1 := hdiff_sq_int.add (h_in_clip_int.smul a₁); have hi2 := hi1.add (h_in_ζ_int.smul a₁)
  have hi3 := (h_clip_sq_int.smul a₂).add (h_clip_ζ_int.smul a₃)
  have hi4 := hi3.add (hζ_sq_int.smul a₂)
  have hce_mono : P[fun ω ↦ ‖θ (t + 1) ω - θ_PS‖ ^ 2 | ℱ t] ≤ᵐ[P] P[f2 + f4 | ℱ t] := by
    refine condExp_mono (((hrun.2.2.2.2.2.1 (t + 1)).sub (memLp_const θ_PS)).integrable_norm_pow
      two_ne_zero) (hi2.add hi4) (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [hrun.2.2.2.2.2.2.2.2.1 t ω]
    have hproj : ‖pcsgdStep X c (γ (t + 1)) (θ t ω) (g (θ t ω) (z (t + 1) ω))
        (ζ (t + 1) ω) - θ_PS‖ ≤ ‖(θ t ω - θ_PS) - γ (t + 1) • (U_clip ω + ζ (t + 1) ω)‖ := by
      have hrew : (θ t ω - γ (t + 1) • (U_clip ω + ζ (t + 1) ω)) - θ_PS =
          (θ t ω - θ_PS) - γ (t + 1) • (U_clip ω + ζ (t + 1) ω) := by abel
      simpa only [U_clip, φ_clip, hrew] using norm_pcsgdStep_sub_le (X := X) (c := c)
        (γ := γ (t + 1)) (θ := θ t ω) (g_val := g (θ t ω) (z (t + 1) ω)) (ζ := ζ (t + 1) ω) hps'.1
    refine (pow_le_pow_left₀ (norm_nonneg _) hproj 2).trans_eq ?_
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
      inner_smul_right, inner_add_right]
    simp only [f1, f2, f3, f4, a₁, a₂, a₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hopt_ps := isFirstOrderOptimalOn_of_isMinOn hμ.convex hps'.1 hps'.2
    (hμ.hasFDerivAt hps'.1 hps'.1)
  filter_upwards [hce_mono, condExp_add hi2 hi4 (ℱ t), condExp_add hi1 (h_in_ζ_int.smul a₁) (ℱ t),
    condExp_add hdiff_sq_int (h_in_clip_int.smul a₁) (ℱ t),
    condExp_add (h_clip_sq_int.smul a₂) (h_clip_ζ_int.smul a₃) (ℱ t),
    condExp_add hi3 (hζ_sq_int.smul a₂) (ℱ t),
    condExp_smul a₁ (fun ω ↦ ⟪θ t ω - θ_PS, U_clip ω⟫_ℝ) (ℱ t),
    condExp_smul a₁ (fun ω ↦ ⟪θ t ω - θ_PS, ζ (t + 1) ω⟫_ℝ) (ℱ t),
    condExp_smul a₂ (fun ω ↦ ‖U_clip ω‖ ^ 2) (ℱ t),
    condExp_smul a₃ (fun ω ↦ ⟪U_clip ω, ζ (t + 1) ω⟫_ℝ) (ℱ t),
    condExp_smul a₂ (fun ω ↦ ‖ζ (t + 1) ω‖ ^ 2) (ℱ t), hce_diff_sq, hce_in_clip,
    condExp_inner_noise_ae_eq_zero le_sup_left hm₁_le (hdiff_sm.mono le_sup_left)
      (hdiff_lp.integrable one_le_two) hindep hζ_law,
    condExp_inner_noise_ae_eq_zero le_sup_left hm₁_le hU_clip_sm₁
      (hU_clip_lp.integrable one_le_two) hindep hζ_law,
    condExp_norm_sq_noise_ae_eq le_sup_left hm₁_le hζ_meas hindep hζ_law, hce_clip_sq] with ω
    hm ea eb1 eb2 eb3 eb4 ec1 ec2 ec3 ec4 ec5 v1 v2 v3 v4 v5 hcsq
  dsimp only [f1, f2, f3, f4, a₁, a₂, a₃, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at *
  have hsc : μ * ‖θ t ω - θ_PS‖ ^ 2 ≤ ⟪θ t ω - θ_PS, expectedGrad D g (θ t ω) θ_PS⟫_ℝ := by
    have hmono := hμ.grad_inner_le hps'.1 (hθ_mem t ω) hps'.1
    rw [inner_sub_left] at hmono; rw [real_inner_comm]; linarith [hopt_ps.2 (θ t ω) (hθ_mem t ω)]
  have hsplit : ⟪θ t ω - θ_PS, ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))⟫_ℝ =
      ⟪θ t ω - θ_PS, (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) -
        expectedGrad D g (θ t ω) θ_PS⟫_ℝ + ⟪θ t ω - θ_PS, expectedGrad D g (θ t ω) θ_PS⟫_ℝ := by
    rw [inner_sub_right]; ring
  nlinarith [sq_nonneg (γ (t + 1))]

/-- **Conditional Lemma 3 (`lem:onedes`)** under uncoupled A3 (`HasBoundedLossGrad`). -/
theorem condExp_pcsgd_sq_dist_le (hG : HasBoundedLossGrad X g G) {t : ℕ} (hγ : 0 ≤ γ (t + 1)) :
    P[fun ω ↦ ‖θ (t + 1) ω - θ_PS‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
      (1 - 2 * μ * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2 - 2 * γ (t + 1) * ⟪θ t ω - θ_PS,
        (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ +
      (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 :=
  condExp_pcsgd_sq_dist_le_of_coupled hrun hX_closed hμ hps hg_meas
    (hG.hasCoupledBoundedLossGrad D) hγ

private lemma integrate_condExp_pcsgd_le (hG : HasCoupledBoundedLossGrad X D g G) {t : ℕ}
    (hγ : 0 ≤ γ (t + 1))
    (hint_ps : Integrable (fun ω ↦ ⟪θ t ω - θ_PS, expectedGrad D g (θ t ω) θ_PS⟫_ℝ) P) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (1 - 2 * μ * γ (t + 1)) * ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P - 2 * γ (t + 1) * ∫ ω, ⟪θ t ω - θ_PS,
        (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ ∂P +
      (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 := by
  have hc := hrun.1.1; have hθ_mem := hrun.mem_set hX_closed hμ.convex t
  have hθ_meas : Measurable (θ t) := (hrun.2.2.2.2.1 t).measurable.mono (ℱ.le t) le_rfl
  have hdiff_lp : MemLp (fun ω ↦ θ t ω - θ_PS) 2 P := (hrun.2.2.2.2.2.1 t).sub (memLp_const θ_PS)
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  obtain ⟨κ, hκ_meas, hκ_prob, hκ_eq⟩ := extendKernelOnClosed hX_closed hrun.2.1 hrun.2.2.1 hps'.1
  let K : Kernel (EuclideanSpace ℝ (Fin d)) Z := ⟨κ, hκ_meas⟩
  have _ : IsMarkovKernel K := ⟨hκ_prob⟩
  have hdrift_sm : StronglyMeasurable (fun ω ↦
      ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) := by
    rw [show (fun ω ↦ ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) =
      fun ω ↦ ∫ y, clipVec c (g (θ t ω) y) ∂(K (θ t ω)) from
        funext fun ω ↦ by dsimp only [K, Kernel.coe_mk]; rw [hκ_eq (θ t ω) (hθ_mem ω)]]
    exact (StronglyMeasurable.integral_kernel_prod_right'
      ((measurable_clipVec hc).comp hg_meas).stronglyMeasurable).comp_measurable hθ_meas
  have hclip_int : Integrable (fun ω ↦ ⟪θ t ω - θ_PS,
      ∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))⟫_ℝ) P :=
    ((hdiff_lp.integrable one_le_two).norm.mul_const c).mono'
      (continuous_inner.stronglyMeasurable.comp_measurable
        ((hθ_meas.sub_const θ_PS).prodMk hdrift_sm.measurable)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have _ : IsProbabilityMeasure (D (θ t ω)) := hrun.2.2.1 (θ t ω) (hθ_mem ω)
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans ((integral_mono
            (integrable_clipVec_grad hrun hg_meas).norm (integrable_const _)
            fun _ ↦ norm_clipVec_le hc).trans_eq (by rw [integral_const, probReal_univ, one_smul])))
          (norm_nonneg _)))
  let t1 : Ω → ℝ := fun ω ↦ (1 - 2 * μ * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2
  let t2 : Ω → ℝ := fun ω ↦ 2 * γ (t + 1) * ⟪θ t ω - θ_PS,
    (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ
  let c3 : ℝ := (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2
  have ht1 : Integrable t1 P := (hdiff_lp.integrable_norm_pow two_ne_zero).const_mul _
  have ht2 : Integrable t2 P :=
    ((hclip_int.sub hint_ps).congr (ae_of_all _ fun _ ↦ (inner_sub_right _ _ _).symm)).const_mul _
  have hmono : ∫ ω, P[fun ω' ↦ ‖θ (t + 1) ω' - θ_PS‖ ^ 2 | ℱ t] ω ∂P ≤
      ∫ ω, ((t1 ω - t2 ω) + c3) ∂P :=
    integral_mono_ae integrable_condExp ((ht1.sub ht2).add (integrable_const c3))
      (condExp_pcsgd_sq_dist_le_of_coupled hrun hX_closed hμ hps hg_meas hG hγ)
  rw [integral_condExp (ℱ.le t),
    integral_add (f := fun ω ↦ t1 ω - t2 ω) (g := fun _ ↦ c3) (ht1.sub ht2) (integrable_const c3),
    integral_sub ht1 ht2, integral_const, probReal_univ, one_smul] at hmono
  dsimp only [t1, t2, c3] at hmono; rw [integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Unconditional Lemma 3 (`lem:onedes`, lines 865–877)** under A1, A2, and coupled A3. -/
theorem pcsgd_one_step_sq_dist_le_of_coupled [PseudoMetricSpace Z] {L ℓ_star : ℝ}
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hG : HasCoupledBoundedLossGrad X D g G) {t : ℕ}
    (hγ : 0 ≤ γ (t + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (1 - 2 * μ * γ (t + 1)) * ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P - 2 * γ (t + 1) * ∫ ω, ⟪θ t ω - θ_PS,
        (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ ∂P +
      (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 := by
  refine integrate_condExp_pcsgd_le hrun hX_closed hμ hps hg_meas hG hγ ?_
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  have _ : IsProbabilityMeasure (D θ_PS) := hrun.2.2.1 θ_PS hps'.1
  have hθ_mem := hrun.mem_set hX_closed hμ.convex t
  have hdiff_lp : MemLp (fun ω ↦ θ t ω - θ_PS) 2 P := (hrun.2.2.2.2.2.1 t).sub (memLp_const θ_PS)
  refine (((hdiff_lp.integrable_norm_pow two_ne_zero).const_mul L).add
    (((hdiff_lp.integrable one_le_two).norm).const_mul G)).mono'
      (aesm_inner_expectedGrad hrun hg_meas t) (ae_of_all _ fun ω ↦ ?_)
  have hdiff_g : ‖expectedGrad D g (θ t ω) θ_PS - expectedGrad D g θ_PS θ_PS‖ ≤
      L * ‖θ t ω - θ_PS‖ := by
    rw [expectedGrad_apply, expectedGrad_apply]
    exact norm_integral_sub_integral_le_of_pointwise (fun z_val ↦ by
        simpa only [dist_self, add_zero] using hLip.grad_sub_le (hθ_mem ω) hps'.1 z_val z_val)
      (integrable_grad_offDiag_of_coupled hLip hG (hθ_mem ω) hps'.1 hg_meas)
      (integrable_grad_diag_of_coupled hG hps'.1
        (hg_meas.comp (measurable_const.prodMk measurable_id)))
  have hnorm_g : ‖expectedGrad D g (θ t ω) θ_PS‖ ≤ L * ‖θ t ω - θ_PS‖ + G := by
    linarith [norm_expectedGrad_diag_le_of_hasCoupledBoundedLossGrad hG hps'.1,
      norm_le_norm_sub_add (expectedGrad D g (θ t ω) θ_PS) (expectedGrad D g θ_PS θ_PS)]
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hnorm_g (norm_nonneg _))).trans_eq (by ring)

/-- **Unconditional Lemma 3 (`lem:onedes`, lines 865–877)** under A1 and uncoupled A3. -/
theorem pcsgd_one_step_sq_dist_le (hG : HasBoundedLossGrad X g G) {t : ℕ} (hγ : 0 ≤ γ (t + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (1 - 2 * μ * γ (t + 1)) * ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P - 2 * γ (t + 1) * ∫ ω, ⟪θ t ω - θ_PS,
        (∫ z_val, clipVec c (g (θ t ω) z_val) ∂(D (θ t ω))) - expectedGrad D g (θ t ω) θ_PS⟫_ℝ ∂P +
      (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 := by
  refine integrate_condExp_pcsgd_le hrun hX_closed hμ hps hg_meas
    (hG.hasCoupledBoundedLossGrad D) hγ ?_
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  have _ : IsProbabilityMeasure (D θ_PS) := hrun.2.2.1 θ_PS hps'.1
  refine ((((hrun.2.2.2.2.2.1 t).sub (memLp_const θ_PS)).integrable one_le_two).norm.mul_const
    G).mono' (aesm_inner_expectedGrad hrun hg_meas t) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_expectedGrad_le_of_hasBoundedLossGrad hG (hrun.mem_set hX_closed hμ.convex t ω))
        (norm_nonneg _)))

end OneStepShared
end OneStepDescent

/-! ### One-step Lyapunov recurrence (`eq:dd`), Theorem 3 (`thm1`), and step-size schedules -/

section StronglyConvexConvergence
private lemma unroll_tail_contraction_le {u γ : ℕ → ℝ} {μ_tilde B C₁ : ℝ}
    (hμ_tilde : 0 < μ_tilde) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) {m t : ℕ} (hm : m ≤ t)
    (hγ_pos : ∀ j ∈ Finset.Icc (m + 1) (t + 1), 0 ≤ γ j)
    (hγ_one : ∀ j ∈ Finset.Icc (m + 1) (t + 1), μ_tilde * γ j ≤ 1)
    (hγ_ratio : ∀ j ∈ Finset.Icc (m + 1) t, γ j ≤ (1 + (μ_tilde / 2) * γ (j + 1)) * γ (j + 1))
    (hrec : ∀ k ∈ Finset.Icc m t, u (k + 1) ≤ (1 - μ_tilde * γ (k + 1)) * u k +
      B * γ (k + 1) ^ 2 + (4 * C₁ / μ_tilde) * γ (k + 1)) :
    u (t + 1) ≤ (∏ j ∈ Finset.Icc (m + 1) (t + 1), (1 - μ_tilde * γ j)) * u m +
      (2 * B / μ_tilde) * γ (t + 1) + 8 * C₁ / μ_tilde ^ 2 := by
  set n : ℕ := t + 1 - m; have hn : 1 ≤ n := (by omega); have hmn : m + n = t + 1 := by omega
  let γ' : ℕ → ℝ := fun j ↦ γ (m + j)
  let q_ext : ℕ → ℝ := fun j ↦ if j ≤ n then 1 - μ_tilde * γ' j else 0
  let b_ext : ℕ → ℝ := fun j ↦ if j ≤ n then B * γ' j ^ 2 + (4 * C₁ / μ_tilde) * γ' j else 0
  let u_ext : ℕ → ℝ := fun k ↦ if k ≤ n then u (m + k) else 0
  have hmem : ∀ j ∈ Finset.Icc 1 n, m + j ∈ Finset.Icc (m + 1) (t + 1) := fun j hj ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hq_eq : ∀ a, ∏ l ∈ Finset.Icc a n, q_ext l = ∏ l ∈ Finset.Icc a n, (1 - μ_tilde * γ' l) :=
    fun _ ↦ Finset.prod_congr rfl fun l hl ↦ by simp [q_ext, (Finset.mem_Icc.mp hl).2]
  have hunroll := unroll_linear_recurrence_Icc (u := u_ext) (γ_q := q_ext) (b := b_ext)
    (fun k ↦ by
      dsimp only [q_ext]; split_ifs with hk
      · exact sub_nonneg.mpr (hγ_one _ (hmem _ (Finset.mem_Icc.mpr ⟨by omega, hk⟩)))
      · exact le_rfl)
    (fun k ↦ by
      dsimp only [u_ext, q_ext, b_ext]; by_cases hk : k + 1 ≤ n
      · simp only [hk, Nat.le_of_succ_le hk, ↓reduceIte]
        simpa only [γ', add_assoc] using hrec (m + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp only [hk, ↓reduceIte, zero_mul, add_zero, le_rfl]) n
  have hprod_eq : ∏ j ∈ Finset.Icc 1 n, q_ext j =
      ∏ j ∈ Finset.Icc (m + 1) (t + 1), (1 - μ_tilde * γ j) := by
    rw [hq_eq 1]; exact Finset.prod_bij (fun j _ ↦ m + j) hmem (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have hsum_split : ∑ j ∈ Finset.Icc 1 n, b_ext j * ∏ l ∈ Finset.Icc (j + 1) n, q_ext l =
      B * (∑ j ∈ Finset.Icc 1 n, γ' j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) n, (1 - μ_tilde * γ' l)) +
        (4 * C₁ / μ_tilde) *
          (∑ j ∈ Finset.Icc 1 n, γ' j * ∏ l ∈ Finset.Icc (j + 1) n, (1 - μ_tilde * γ' l)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl ?_
    intro j hj; rw [hq_eq (j + 1)]; simp only [b_ext, (Finset.mem_Icc.mp hj).2, ↓reduceIte]; ring
  have hγ'_nn : ∀ j ∈ Finset.Icc 1 n, 0 ≤ γ' j := fun j hj ↦ hγ_pos _ (hmem j hj)
  have hγ'_le1 : ∀ j ∈ Finset.Icc 1 n, γ' j ≤ 1 / μ_tilde := fun j hj ↦
    (le_div_iff₀' hμ_tilde).mpr (hγ_one _ (hmem j hj))
  have hsum_sq : ∑ j ∈ Finset.Icc 1 n,
      γ' j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) n, (1 - μ_tilde * γ' l) ≤ (2 / μ_tilde) * γ (t + 1) := by
    simpa only [γ', pow_one, hmn] using sum_step_pow_mul_prod_le (a := μ_tilde) (γ := γ') (p := 1)
      hμ_tilde hn hγ'_nn (fun j hj ↦ by simpa using hγ'_le1 j hj) (fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; simpa only [γ', pow_one, add_assoc] using
          hγ_ratio (m + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hsum_lin := sum_mul_prod_one_sub_le hμ_tilde hγ'_nn fun j hj ↦
    (hγ'_le1 j hj).trans (by gcongr; norm_num)
  rw [show u_ext n = u (t + 1) by simp [u_ext, hmn], show u_ext 0 = u m by simp [u_ext],
    hprod_eq, hsum_split] at hunroll
  have h1 := (mul_le_mul_of_nonneg_left hsum_sq hB).trans_eq (by ring :
    B * (2 / μ_tilde * γ (t + 1)) = (2 * B / μ_tilde) * γ (t + 1))
  have h2 := (mul_le_mul_of_nonneg_left hsum_lin (div_nonneg (by positivity) hμ_tilde.le)).trans_eq
    (by ring : (4 * C₁ / μ_tilde) * (2 / μ_tilde) = 8 * C₁ / μ_tilde ^ 2)
  linarith

private lemma prod_tail_le_two_mul_step {γ : ℕ → ℝ} {μ_tilde : ℝ} (hμ_tilde : 0 < μ_tilde)
    {m t : ℕ} (hm_gt : 1 < μ_tilde * γ m) (hγ_pos : ∀ j ∈ Finset.Icc (m + 1) (t + 1), 0 < γ j)
    (hγ_one : ∀ j ∈ Finset.Icc (m + 1) (t + 1), μ_tilde * γ j ≤ 1)
    (hγ_ratio : ∀ j ∈ Finset.Icc m t, γ j ≤ (1 + (μ_tilde / 2) * γ (j + 1)) * γ (j + 1))
    {k : ℕ} (hmk : m + 1 ≤ k) (hkt : k ≤ t + 1) :
    ∏ j ∈ Finset.Icc (m + 1) k, (1 - μ_tilde * γ j) ≤ 2 * μ_tilde * γ k := by
  induction k, hmk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    nlinarith [hγ_one (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hkt⟩),
      mul_le_mul_of_nonneg_left (hγ_ratio m (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hμ_tilde.le,
      mul_pos hμ_tilde (hγ_pos (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hkt⟩))]
  | succ k hmk ih =>
    rw [show Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
    nlinarith [ih (Nat.le_of_succ_le hkt), sq_nonneg (μ_tilde * γ (k + 1)),
      hγ_one (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkt⟩),
      mul_pos hμ_tilde (hγ_pos (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkt⟩)),
      mul_le_mul_of_nonneg_left (hγ_ratio k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hμ_tilde.le]

private lemma unroll_full_regime_le {u γ : ℕ → ℝ} {μ_tilde B c₁ C₁ G : ℝ}
    (hμ_tilde : 0 < μ_tilde) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (h2G : 2 * G ^ 2 ≤ c₁)
    (hslack_coeff : 2 * B + 4 * G ^ 2 ≤ 2 * c₁) (hu_nn : ∀ s, 0 ≤ u s)
    (hu_diam : ∀ s, u s ≤ G ^ 2 / μ_tilde ^ 2) {t : ℕ}
    (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_le : ∀ j ∈ Finset.Icc 1 (t + 1), γ j ≤ 2 / μ_tilde)
    (hγ_ratio : ∀ j ∈ Finset.Icc 1 t, γ j / γ (j + 1) ≤ 1 + (μ_tilde / 2) * γ (j + 1))
    (hrec : ∀ k ∈ Finset.Icc 0 t, u (k + 1) ≤ (1 - μ_tilde * γ (k + 1)) * u k +
      B * γ (k + 1) ^ 2 + (4 * C₁ / μ_tilde) * γ (k + 1)) :
    u (t + 1) ≤ (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i)) * u 0 +
      (2 * c₁ / μ_tilde) * γ (t + 1) + 8 * C₁ / μ_tilde ^ 2 := by
  have hratio_mul : ∀ j ∈ Finset.Icc 1 t, γ j ≤ (1 + (μ_tilde / 2) * γ (j + 1)) * γ (j + 1) :=
    fun j hj ↦ (div_le_iff₀ (hγ_pos (j + 1) (Finset.mem_Icc.mpr
      ⟨by omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩))).mp (hγ_ratio j hj)
  have habs_fac : ∀ i ∈ Finset.Icc 1 (t + 1), |1 - μ_tilde * γ i| ≤ 1 := fun i hi ↦
    abs_le.mpr ⟨by linarith [(le_div_iff₀' hμ_tilde).mp (hγ_le i hi)],
      by linarith [mul_nonneg hμ_tilde.le (hγ_pos i hi).le]⟩
  by_cases hlast : 1 < μ_tilde * γ (t + 1)
  · have habs_prod : |∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i)| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) habs_fac
    have hmid_ge : 4 * (G ^ 2 / μ_tilde ^ 2) ≤ (2 * c₁ / μ_tilde) * γ (t + 1) :=
      (by field_simp [hμ_tilde.ne']; ring :
        4 * (G ^ 2 / μ_tilde ^ 2) = (2 * (2 * G ^ 2) / μ_tilde) * (1 / μ_tilde)).trans_le
        (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hμ_tilde.le)
          ((div_lt_iff₀' hμ_tilde).mpr hlast).le (by positivity)
          (div_nonneg (by nlinarith [sq_nonneg G]) hμ_tilde.le))
    nlinarith [(abs_le.mp habs_prod).1, hu_nn 0, hu_diam 0, hu_diam (t + 1),
      show 0 ≤ 8 * C₁ / μ_tilde ^ 2 by positivity, show 0 ≤ G ^ 2 / μ_tilde ^ 2 by positivity]
  · push Not at hlast; let S_big : Finset ℕ := (Finset.Icc 1 t).filter fun i ↦ 1 < μ_tilde * γ i
    by_cases hS : S_big.Nonempty
    · set m : ℕ := S_big.max' hS
      obtain ⟨hm_Icc, hm_gt⟩ := Finset.mem_filter.mp (Finset.max'_mem S_big hS)
      obtain ⟨hm1, hmt⟩ := Finset.mem_Icc.mp hm_Icc
      have hsub : ∀ {a b j}, 1 ≤ a → b ≤ t + 1 → j ∈ Finset.Icc a b → j ∈ Finset.Icc 1 (t + 1) :=
        fun ha hb hj ↦ Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans hb⟩
      have htail_le1 : ∀ j ∈ Finset.Icc (m + 1) (t + 1), μ_tilde * γ j ≤ 1 := fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; rcases eq_or_lt_of_le hj2 with rfl | hjlt
        · exact hlast
        · by_contra hgt; push Not at hgt; have := Finset.le_max' S_big j
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ hjlt⟩, hgt⟩)
          omega
      have ht1_pos := hγ_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hunroll_m := unroll_tail_contraction_le hμ_tilde hB hC₁ hmt
        (fun j hj ↦ (hγ_pos j (hsub (by omega) le_rfl hj)).le) htail_le1
        (fun j hj ↦ hratio_mul j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          (Finset.mem_Icc.mp hj).2⟩))
        (fun k hk ↦ hrec k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Icc.mp hk).2⟩))
      set P_tail : ℝ := ∏ j ∈ Finset.Icc (m + 1) (t + 1), (1 - μ_tilde * γ j)
      have hP_nn : 0 ≤ P_tail := Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (htail_le1 j hj)
      have hP_diam : P_tail * (G ^ 2 / μ_tilde ^ 2) ≤ (2 * G ^ 2 / μ_tilde) * γ (t + 1) :=
        (mul_le_mul_of_nonneg_right (prod_tail_le_two_mul_step hμ_tilde hm_gt
          (fun j hj ↦ hγ_pos j (hsub (by omega) le_rfl hj)) htail_le1
          (fun j hj ↦ hratio_mul j (Finset.mem_Icc.mpr
            ⟨hm1.trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩))
          (by omega) le_rfl) (by positivity)).trans_eq (by field_simp [hμ_tilde.ne'])
      have hprod_split : ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i) =
          (∏ i ∈ Finset.Icc 1 m, (1 - μ_tilde * γ i)) * P_tail := by
        rw [show Finset.Icc 1 (t + 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (t + 1) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
          Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
      have habs_head : |∏ i ∈ Finset.Icc 1 m, (1 - μ_tilde * γ i)| ≤ 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
          habs_fac i (hsub le_rfl (by omega) hi)
      have hterm_0 : -((2 * G ^ 2 / μ_tilde) * γ (t + 1)) ≤
          (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i)) * u 0 := by
        have : -P_tail ≤ ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i) := by
          rw [hprod_split]; nlinarith [(abs_le.mp habs_head).1]
        nlinarith [hu_nn 0, hu_diam 0]
      have hslack : (2 * B / μ_tilde) * γ (t + 1) + 2 * ((2 * G ^ 2 / μ_tilde) * γ (t + 1)) ≤
          (2 * c₁ / μ_tilde) * γ (t + 1) :=
        (by ring : _ = ((2 * B + 4 * G ^ 2) / μ_tilde) * γ (t + 1)).trans_le
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hslack_coeff hμ_tilde.le) ht1_pos.le)
      linarith [(mul_le_mul_of_nonneg_left (hu_diam m) hP_nn).trans hP_diam]
    · have hall_le1 : ∀ j ∈ Finset.Icc 1 (t + 1), μ_tilde * γ j ≤ 1 := fun j hj ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hjlt
        · exact hlast
        · by_contra hgt; push Not at hgt; exact hS ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hjlt⟩, hgt⟩⟩
      linarith [unroll_tail_contraction_le hμ_tilde hB hC₁ (Nat.zero_le t)
        (fun j hj ↦ (hγ_pos j hj).le) hall_le1 hratio_mul hrec,
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (show 2 * B ≤ 2 * c₁ by nlinarith [sq_nonneg G]) hμ_tilde.le)
          (hγ_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le]

/-- **Polynomial step-size verification (`main_arxiv.tex` line 355)** for `γ j = a₀ / (a₁ + j)`. -/
theorem polyStepSize_mem_stronglyConvex_regime {μ_tilde a₀ a₁ : ℝ} (hμ : 0 < μ_tilde)
    (ha₀ : 4 / μ_tilde ≤ a₀) (ha₁ : μ_tilde * a₀ ≤ a₁) :
    let γ : ℕ → ℝ := fun j ↦ a₀ / (a₁ + (j : ℝ))
    (∀ j ≥ 1, 0 < γ j) ∧ (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧ (∀ j ≥ 1, γ j ≤ 2 / μ_tilde) ∧
    (∀ j ≥ 1, γ j / γ (j + 1) ≤ 1 + (μ_tilde / 2) * γ (j + 1)) ∧
    (∀ t : ℕ, ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μ_tilde * γ i) ≤ a₁ / (a₁ + (t + 1 : ℝ))) := by
  intro γ; have ha₀_pos : 0 < a₀ := (div_pos (by norm_num) hμ).trans_le ha₀
  have hμa₀ : 4 ≤ μ_tilde * a₀ := (div_le_iff₀' hμ).mp ha₀; have ha₁_ge4 : 4 ≤ a₁ := hμa₀.trans ha₁
  refine ⟨fun j _ ↦ div_pos ha₀_pos (by positivity),
    fun j _ ↦ div_le_div_of_nonneg_left ha₀_pos.le (by positivity) (by push_cast; linarith),
    fun j hj ↦ by
      have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      dsimp only [γ]; rw [div_le_div_iff₀ (by positivity) hμ]; nlinarith,
    fun j hj ↦ by
      dsimp only [γ]; have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      have hd1 : 0 < a₁ + (j : ℝ) := by positivity
      have hd2 : 0 < a₁ + ((j + 1 : ℕ) : ℝ) := by positivity
      rw [show (a₀ / (a₁ + (j : ℝ))) / (a₀ / (a₁ + ((j + 1 : ℕ) : ℝ))) = 1 + 1 / (a₁ + (j : ℝ)) by
          have := ha₀_pos.ne'; have := hd1.ne'; have := hd2.ne'; push_cast; field_simp; ring,
        show (μ_tilde / 2) * (a₀ / (a₁ + ((j + 1 : ℕ) : ℝ))) =
          (μ_tilde * a₀ / 2) / (a₁ + (j : ℝ) + 1) by push_cast; ring]
      have : 1 / (a₁ + (j : ℝ)) ≤ (μ_tilde * a₀ / 2) / (a₁ + (j : ℝ) + 1) := by
        rw [div_le_div_iff₀ hd1 (by positivity)]; nlinarith
      linarith,
    fun t ↦ by
      induction t with
      | zero =>
        simp only [Nat.zero_add, Finset.Icc_self, Finset.prod_singleton, γ]; push_cast
        rw [zero_add]; exact (by field_simp : _ = (a₁ + 1 - μ_tilde * a₀) / (a₁ + 1)).trans_le
          (div_le_div_of_nonneg_right (by linarith) (by linarith))
      | succ t ih =>
        rw [show Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
        dsimp only [γ]; have hd2 : 0 < a₁ + ((t + 2 : ℕ) : ℝ) := by positivity
        have hfac : 1 - μ_tilde * (a₀ / (a₁ + ((t + 2 : ℕ) : ℝ))) ≤
            (a₁ + (t + 1 : ℝ)) / (a₁ + ((t + 2 : ℕ) : ℝ)) :=
          (by field_simp : _ = (a₁ + ((t + 2 : ℕ) : ℝ) - μ_tilde * a₀) /
            (a₁ + ((t + 2 : ℕ) : ℝ))).trans_le
            (div_le_div_of_nonneg_right (by push_cast; linarith) hd2.le)
        refine (mul_le_mul hfac ih (Finset.prod_nonneg fun i _ ↦ by
          dsimp only [γ]; rw [sub_nonneg, mul_div_assoc', div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)).trans_eq ?_
        have : a₁ + (t + 1 : ℝ) ≠ 0 := (by positivity); have := hd2.ne'
        push_cast; field_simp; ring⟩

variable {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Set (EuclideanSpace ℝ (Fin d))} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
  {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {μ L ℓ_star c G β σ_DP : ℝ} {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {z : ℕ → Ω → Z} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_PS : EuclideanSpace ℝ (Fin d)}
  (hX_closed : IsClosed X) (hμ : IsExpectedStronglyConvex X D ℓ g μ)
  (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
  (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hg_meas : Measurable (Function.uncurry g))
  (hps : IsPerformativeStableOn X D ℓ θ_PS) (hβL : L * β < μ)
include hX_closed hμ hLip hW1 hd hg_meas hps hβL

/-- **One-step expected Lyapunov recurrence (`eq:dd`, line 892)** under coupled A3. -/
theorem pcsgd_lyapunov_step_le_of_coupled (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ)
    (hG : HasCoupledBoundedLossGrad X D g G) {t : ℕ} (hγ : 0 ≤ γ (t + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (1 - (μ - L * β) * γ (t + 1)) * ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P +
        (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 +
        (4 * max (G - c) 0 ^ 2 / (μ - L * β)) * γ (t + 1) := by
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  have _ : IsProbabilityMeasure (D θ_PS) := hrun.2.2.1 θ_PS hps'.1
  have hθ_mem := hrun.mem_set hX_closed hμ.convex t
  have hsq_int : Integrable (fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2) P :=
    ((hrun.2.2.2.2.2.1 t).sub (memLp_const θ_PS)).integrable_norm_pow two_ne_zero
  let c_const : ℝ := (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 +
    (4 * max (G - c) 0 ^ 2 / (μ - L * β)) * γ (t + 1)
  have hce_le : P[fun ω ↦ ‖θ (t + 1) ω - θ_PS‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
      (1 - (μ - L * β) * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2 + c_const :=
    (condExp_pcsgd_sq_dist_le_of_coupled hrun hX_closed hμ hps hg_meas hG hγ).mono fun ω hω ↦ by
      have _ : IsProbabilityMeasure (D (θ t ω)) := hrun.2.2.1 (θ t ω) (hθ_mem ω)
      have hmul := mul_le_mul_of_nonneg_left (inner_clipVec_bias_lower_bound_of_coupled hrun.1.1
        hLip hG hW1 hd hg_meas hβL (hθ_mem ω) hps'.1) (show 0 ≤ 2 * γ (t + 1) by positivity)
      have halg : -(2 * γ (t + 1) * (-(L * β + (μ - L * β) / 2) * ‖θ t ω - θ_PS‖ ^ 2 -
          2 * max (G - c) 0 ^ 2 / (μ - L * β))) =
          2 * L * β * γ (t + 1) * ‖θ t ω - θ_PS‖ ^ 2 +
          (μ - L * β) * γ (t + 1) * ‖θ t ω - θ_PS‖ ^ 2 +
          (4 * max (G - c) 0 ^ 2 / (μ - L * β)) * γ (t + 1) := by ring
      dsimp only [c_const] at hω ⊢; linarith
  have ht1 : Integrable (fun ω ↦ (1 - (μ - L * β) * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2) P :=
    hsq_int.const_mul _
  have hmono : ∫ ω, P[fun ω' ↦ ‖θ (t + 1) ω' - θ_PS‖ ^ 2 | ℱ t] ω ∂P ≤
      ∫ ω, ((1 - (μ - L * β) * γ (t + 1)) * ‖θ t ω - θ_PS‖ ^ 2 + c_const) ∂P :=
    integral_mono_ae integrable_condExp (ht1.add (integrable_const c_const)) hce_le
  rw [integral_condExp (ℱ.le t), integral_add ht1 (integrable_const c_const), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  dsimp only [c_const] at hmono; linarith

variable (hG : HasBoundedLossGrad X g G)
include hG

/-- **One-step expected Lyapunov recurrence (`eq:dd`)** under uncoupled A3. -/
theorem pcsgd_lyapunov_step_le (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ) {t : ℕ}
    (hγ : 0 ≤ γ (t + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (1 - (μ - L * β) * γ (t + 1)) * ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P +
        (min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 +
        (4 * max (G - c) 0 ^ 2 / (μ - L * β)) * γ (t + 1) :=
  pcsgd_lyapunov_step_le_of_coupled hX_closed hμ hLip hW1 hd hg_meas hps hβL hrun
    (hG.hasCoupledBoundedLossGrad D) hγ

/-- **Theorem 3 (`thm1`, `eq:thm1`, lines 334–342, 847–855)**: finite-time convergence and
clipping-bias upper bound for `PCSGD` across `0 < γ j ≤ 2 / (μ - L * β)`. -/
theorem pcsgd_stronglyConvex_sq_dist_le (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ) {t : ℕ}
    (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_le : ∀ j ∈ Finset.Icc 1 (t + 1), γ j ≤ 2 / (μ - L * β))
    (hγ_ratio : ∀ j ∈ Finset.Icc 1 t, γ j / γ (j + 1) ≤ 1 + ((μ - L * β) / 2) * γ (j + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ i)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 := by
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hLβ_nn : 0 ≤ L * β := mul_nonneg hLip.nonneg (isW1SensitiveOn_iff.mp hW1).1
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  have _ : IsProbabilityMeasure (D θ_PS) := hrun.2.2.1 θ_PS hps'.1
  refine unroll_full_regime_le (u := fun s ↦ ∫ ω, ‖θ s ω - θ_PS‖ ^ 2 ∂P)
    (B := min (c ^ 2) (G ^ 2) + (d : ℝ) * σ_DP ^ 2)
    (c₁ := 2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) (C₁ := max (G - c) 0 ^ 2) (G := G) hμ_tilde
    (add_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (by positivity)) (sq_nonneg _)
    (by nlinarith [sq_nonneg c, sq_nonneg σ_DP])
    (by linarith [min_le_left (c ^ 2) (G ^ 2), sq_nonneg c])
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun s ↦ ?_) hγ_pos hγ_le hγ_ratio
    (fun k hk ↦ pcsgd_lyapunov_step_le hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hrun
      (hγ_pos (k + 1) (Finset.mem_Icc.mpr
        ⟨by omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩)).le)
  have hsq_s : Integrable (fun ω ↦ ‖θ s ω - θ_PS‖ ^ 2) P :=
    ((hrun.2.2.2.2.2.1 s).sub (memLp_const θ_PS)).integrable_norm_pow two_ne_zero
  refine (integral_mono hsq_s (integrable_const _) fun ω ↦
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_performativeStable_le hμ hG
        (hrun.mem_set hX_closed hμ.convex s ω) hps).trans
        (div_le_div_of_nonneg_left (hasBoundedLossGrad_iff.mp hG).1 hμ_tilde (by linarith))) 2
      ).trans_eq (div_pow G (μ - L * β) 2)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- **Theorem 3 (`thm1`, lines 334–342)** for non-increasing step sizes. -/
theorem pcsgd_stronglyConvex_sq_dist_le_of_antitone (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ)
    {t : ℕ} (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_anti : ∀ j ∈ Finset.Icc 1 t, γ (j + 1) ≤ γ j) (hγ1 : γ 1 ≤ 2 / (μ - L * β))
    (hγ_ratio : ∀ j ∈ Finset.Icc 1 t, γ j / γ (j + 1) ≤ 1 + ((μ - L * β) / 2) * γ (j + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ i)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 :=
  pcsgd_stronglyConvex_sq_dist_le hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hrun hγ_pos
    (fun j hj ↦ by
      obtain ⟨hj1, hjt1⟩ := Finset.mem_Icc.mp hj
      induction j, hj1 using Nat.le_induction with
      | base => exact hγ1
      | succ k hk ih =>
        exact (hγ_anti k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)).trans
          (ih (Finset.mem_Icc.mpr ⟨hk, Nat.le_of_succ_le hjt1⟩) (Nat.le_of_succ_le hjt1))) hγ_ratio

/-- **Zero asymptotic clipping bias corollary (`G ≤ c`)**. -/
theorem pcsgd_stronglyConvex_sq_dist_le_of_le_threshold
    (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ) (hGc : G ≤ c) {t : ℕ}
    (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_le : ∀ j ∈ Finset.Icc 1 (t + 1), γ j ≤ 2 / (μ - L * β))
    (hγ_ratio : ∀ j ∈ Finset.Icc 1 t, γ j / γ (j + 1) ≤ 1 + ((μ - L * β) / 2) * γ (j + 1)) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - (μ - L * β) * γ i)) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) := by
  have hmain := pcsgd_stronglyConvex_sq_dist_le hX_closed hμ hLip hW1 hd hg_meas hps hβL hG hrun
    hγ_pos hγ_le hγ_ratio
  rw [max_eq_right (sub_nonpos.mpr hGc)] at hmain; simpa using hmain

/-- **Explicit `O(1 / (t + 1))` convergence** under polynomial step sizes `γ j = a₀ / (a₁ + j)`. -/
theorem pcsgd_stronglyConvex_sq_dist_le_polyStep {a₀ a₁ : ℝ} (ha₀ : 4 / (μ - L * β) ≤ a₀)
    (ha₁ : (μ - L * β) * a₀ ≤ a₁)
    (hrun : IsPCSGDRun ℱ P X D g c σ_DP (fun j ↦ a₀ / (a₁ + (j : ℝ))) θ z ζ) (t : ℕ) :
    ∫ ω, ‖θ (t + 1) ω - θ_PS‖ ^ 2 ∂P ≤
      (a₁ / (a₁ + (t + 1 : ℝ))) * (∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P) +
        (2 * (2 * (c ^ 2 + G ^ 2) + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) *
          (a₀ / (a₁ + (t + 1 : ℝ))) +
        8 * max (G - c) 0 ^ 2 / (μ - L * β) ^ 2 := by
  have hpoly := polyStepSize_mem_stronglyConvex_regime (sub_pos.mpr hβL) ha₀ ha₁
  have hmain := pcsgd_stronglyConvex_sq_dist_le (t := t) hX_closed hμ hLip hW1 hd hg_meas hps
    hβL hG hrun (fun j hj ↦ hpoly.1 j (Finset.mem_Icc.mp hj).1)
    (fun j hj ↦ hpoly.2.2.1 j (Finset.mem_Icc.mp hj).1)
    (fun j hj ↦ hpoly.2.2.2.1 j (Finset.mem_Icc.mp hj).1)
  have hu0_nn : 0 ≤ ∫ ω, ‖θ 0 ω - θ_PS‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_le := mul_le_mul_of_nonneg_right (hpoly.2.2.2.2 t) hu0_nn
  push_cast at hmain; linarith

end StronglyConvexConvergence
end Papers.arxiv_2404_10995
