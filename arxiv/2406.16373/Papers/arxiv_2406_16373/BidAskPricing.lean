module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373 (v1), https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16373.Pricing
public import Papers.arxiv_2406_16373.Processes

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Discounted Conic-Finance Pricing and Bid–Ask Stieltjes Formulas

This module completes Section 2 (acceptability monotonicity and discounted two-price formulas)
and formalizes Section 3b of B. L. S. Prakasa Rao's paper *Estimation of bid and ask pricing for
European option under mixed fractional Brownian motion environment with superimposed jumps*
(`arXiv:2406.16373v1`) under standard Lean axioms:

1. **Acceptability monotonicity and discounted bid/ask pricing**: `isAcceptableByMeasures_antitone`,
   the Lebesgue–Stieltjes acceptability equivalence `isWangAcceptable_iff_stieltjes_nonneg`, and the
   discounted conic-finance prices `discountedBidPrice` and `discountedAskPrice` with closed-form,
   dual-distortion, monotonicity, and zero-stress identities.
2. **General option-payoff Stieltjes chains**: shifted, reflected, and interval-restricted
   Lebesgue–Stieltjes chains for European call and put bid/ask payoffs, together with atomlessness
   and half-line vanishing criteria for distorted Stieltjes measures of nonnegative atomless laws.
3. **Jump-mixed-fBM SDE European option pricing**: specialization to `sdeJumpStock` covering the
   terminal distribution function `cdf_sdeJumpStock_eq`, the call and put bid/ask Stieltjes chains
   `sdeJumpCallBid_eq_stieltjes_chain`, `sdeJumpCallAsk_eq_stieltjes_chain`,
   `sdeJumpPutBid_eq_stieltjes_chain`, `sdeJumpPutAsk_eq_stieltjes_chain`, atomless endpoint
   equivalences on `[K, ∞)` and `(0, K]`, bid–ask ordering `sdeJumpCallBid_le_callAsk` and
   `sdeJumpPutBid_le_putAsk` for `γ ≥ 0`, and zero-stress collapse to the one-price expectation
   (`sdeJumpCall_zero_eq_onePrice`, `sdeJumpPut_zero_eq_onePrice`).

## Main declarations

* `Papers.«arxiv-2406.16373».isAcceptableByMeasures_antitone`,
  `Papers.«arxiv-2406.16373».isWangAcceptable_iff_stieltjes_nonneg`
* `Papers.«arxiv-2406.16373».discountedBidPrice`,
  `Papers.«arxiv-2406.16373».discountedAskPrice`,
  `Papers.«arxiv-2406.16373».discountedBidPrice_eq`,
  `Papers.«arxiv-2406.16373».discountedAskPrice_eq`,
  `Papers.«arxiv-2406.16373».discountedAskPrice_eq_dual`,
  `Papers.«arxiv-2406.16373».discountedBidPrice_le_discountedAskPrice`,
  `Papers.«arxiv-2406.16373».discountedBidPrice_zero_eq_discountedAskPrice_zero`
* `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_callPayoff_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».distortedExpectation_putPayoff_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_putPayoff_stieltjes_chain`
* `Papers.«arxiv-2406.16373».cdf_sdeJumpStock_eq`,
  `Papers.«arxiv-2406.16373».sdeJumpCallBid_eq_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».sdeJumpCallAsk_eq_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».sdeJumpPutBid_eq_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».sdeJumpPutAsk_eq_stieltjes_chain`,
  `Papers.«arxiv-2406.16373».sdeJumpCallBid_le_callAsk`,
  `Papers.«arxiv-2406.16373».sdeJumpPutBid_le_putAsk`,
  `Papers.«arxiv-2406.16373».sdeJumpCall_zero_eq_onePrice`,
  `Papers.«arxiv-2406.16373».sdeJumpPut_zero_eq_onePrice`

## Source correspondence

* Section 2 (`arXiv:2406.16373v1`, lines 236–250): `isAcceptableByMeasures_antitone`,
  `setOf_isAcceptableByMeasures_antitone`, `isWangAcceptable_iff_stieltjes_nonneg`,
  `discountedBidPrice`, `discountedAskPrice`, and Equations (2.1)–(2.2).
* Section 3b (`arXiv:2406.16373v1`, lines 319–364): `cdf_sdeJumpStock_eq`,
  `sdeJumpCallBid_eq_stieltjes_chain`, `sdeJumpCallAsk_eq_stieltjes_chain`,
  `sdeJumpPutBid_eq_stieltjes_chain`, `sdeJumpPutAsk_eq_stieltjes_chain`,
  `sdeJumpCallBid_le_callAsk`, `sdeJumpPutBid_le_putAsk`, `sdeJumpCall_zero_eq_onePrice`,
  and `sdeJumpPut_zero_eq_onePrice`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_16373

/-! ### 1. Acceptability monotonicity and discounted conic-finance two-price formulas -/

section DiscountedPricing

/-- Antitonicity of conic acceptability in the test-measure family: enlarging `𝓜₁ ⊆ 𝓜₂` imposes
more expectation tests and yields a smaller class of acceptable cash flows. -/
theorem isAcceptableByMeasures_antitone {Ω : Type*} [MeasurableSpace Ω]
    {𝓜₁ 𝓜₂ : Set (Measure Ω)} (hsub : 𝓜₁ ⊆ 𝓜₂) {X : Ω → ℝ}
    (hacc : IsAcceptableByMeasures 𝓜₂ X) : IsAcceptableByMeasures 𝓜₁ X :=
  fun Q hQ ↦ hacc Q (hsub hQ)

/-- Set-level antitonicity of the acceptable-risk cone under inclusion of test-measure sets. -/
theorem setOf_isAcceptableByMeasures_antitone {Ω : Type*} [MeasurableSpace Ω]
    {𝓜₁ 𝓜₂ : Set (Measure Ω)} (hsub : 𝓜₁ ⊆ 𝓜₂) :
    {X : Ω → ℝ | IsAcceptableByMeasures 𝓜₂ X} ⊆
      {X : Ω → ℝ | IsAcceptableByMeasures 𝓜₁ X} :=
  fun _ hacc ↦ isAcceptableByMeasures_antitone hsub hacc

/-- Lebesgue–Stieltjes characterization of Wang-distortion acceptability: a Wang-integrable
cash flow `X` is acceptable at stress level `γ` if and only if its Stieltjes integral against
`df_γ(F_X)` is nonnegative. -/
theorem isWangAcceptable_iff_stieltjes_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ : ℝ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hint : IsDistortedIntegrable (wangTransform γ) P X) :
    IsWangAcceptable P γ X ↔
      0 ≤ ∫ᵛ x, x ∂<•(bv_comp_cdf (instIsMonotoneDistortionWangTransform γ)
        (P.map X)).vectorMeasure := by
  rw [isWangAcceptable_def, and_iff_right hint,
    distortedExpectation_eq_stieltjes_of_isDistortionFun (isDistortionFun_wangTransform γ)
      hX hint]

/-- Discounted two-price conic-finance bid price of a terminal claim `X` maturing at time `T`
under continuously compounded interest rate `r` and Wang stress level `γ`. -/
def discountedBidPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) : ℝ :=
  bidPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω)

/-- Function-level unfolding of `discountedBidPrice`. -/
theorem discountedBidPrice_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedBidPrice P r T γ X = bidPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
  rfl

/-- Pointwise evaluation formula for `discountedBidPrice`. -/
@[simp, grind =]
theorem discountedBidPrice_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedBidPrice P r T γ X = bidPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
  rfl

/-- Discounted two-price conic-finance ask price of a terminal claim `X` maturing at time `T`
under continuously compounded interest rate `r` and Wang stress level `γ`. -/
def discountedAskPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) : ℝ :=
  askPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω)

/-- Function-level unfolding of `discountedAskPrice`. -/
theorem discountedAskPrice_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedAskPrice P r T γ X = askPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
  rfl

/-- Pointwise evaluation formula for `discountedAskPrice`. -/
@[simp, grind =]
theorem discountedAskPrice_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedAskPrice P r T γ X = askPrice P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
  rfl

/-- Variational supremum formulation of the discounted bid price. -/
theorem discountedBidPrice_eq_sSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedBidPrice P r T γ X =
      sSup {b : ℝ | IsWangAcceptable P γ (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω - b)} :=
  rfl

/-- Variational infimum formulation of the discounted ask price. -/
theorem discountedAskPrice_eq_sInf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (T : ℝ≥0) (γ : ℝ) (X : Ω → ℝ) :
    discountedAskPrice P r T γ X =
      sInf {a : ℝ | IsWangAcceptable P γ (fun ω ↦ a - Real.exp (-r * (T : ℝ)) * X ω)} :=
  rfl

/-- Closed-form discounted bid price `e^{-r T} E_{f_γ}[X]`. -/
theorem discountedBidPrice_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (T : ℝ≥0) {γ : ℝ} {X : Ω → ℝ}
    (hint : IsDistortedIntegrable (wangTransform γ) P X) :
    discountedBidPrice P r T γ X =
      Real.exp (-r * (T : ℝ)) * distortedExpectation (wangTransform γ) P X := by
  have hint_disc :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
    isDistortedIntegrable_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform γ) P hint
      (Real.exp_pos _).le
  rw [discountedBidPrice_apply, bidPrice_eq P hint_disc,
    distortedExpectation_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform γ) P _
      (Real.exp_pos _).le]

/-- Closed-form discounted ask price `-e^{-r T} E_{f_γ}[-X]`. -/
theorem discountedAskPrice_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (T : ℝ≥0) {γ : ℝ} {X : Ω → ℝ}
    (hint_neg : IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ -X ω)) :
    discountedAskPrice P r T γ X =
      -Real.exp (-r * (T : ℝ)) * distortedExpectation (wangTransform γ) P (fun ω ↦ -X ω) := by
  have hneg_eq : (fun ω ↦ -(Real.exp (-r * (T : ℝ)) * X ω)) =
      fun ω ↦ Real.exp (-r * (T : ℝ)) * (-X ω) := by
    ext ω; ring
  have hint_disc_neg :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ -(Real.exp (-r * (T : ℝ)) * X ω)) := by
    rw [hneg_eq]
    exact isDistortedIntegrable_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform γ) P
      hint_neg (Real.exp_pos _).le
  rw [discountedAskPrice_apply, askPrice_eq P hint_disc_neg, hneg_eq,
    distortedExpectation_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform γ) P _
      (Real.exp_pos _).le]
  ring

/-- Dual-distortion closed-form discounted ask price `e^{-r T} E_{f_{-γ}}[X]`. -/
theorem discountedAskPrice_eq_dual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (T : ℝ≥0) {γ : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hint_dual : IsDistortedIntegrable (wangTransform (-γ)) P X) :
    discountedAskPrice P r T γ X =
      Real.exp (-r * (T : ℝ)) * distortedExpectation (wangTransform (-γ)) P X := by
  have hX_disc : AEMeasurable (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) P :=
    hX.const_mul _
  have hint_disc :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
    isDistortedIntegrable_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform (-γ)) P
      hint_dual (Real.exp_pos _).le
  rw [discountedAskPrice_apply, askPrice_eq_dual P hX_disc hint_disc,
    distortedExpectation_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform (-γ)) P _
      (Real.exp_pos _).le]

/-- Discounted bid–ask ordering: for `0 ≤ γ`, the discounted bid price never exceeds the
discounted ask price. -/
theorem discountedBidPrice_le_discountedAskPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (T : ℝ≥0) {γ : ℝ} (hγ : 0 ≤ γ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hint_pos : IsDistortedIntegrable (wangTransform γ) P X)
    (hint_neg : IsDistortedIntegrable (wangTransform (-γ)) P X) :
    discountedBidPrice P r T γ X ≤ discountedAskPrice P r T γ X := by
  have hint_disc_pos :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
    isDistortedIntegrable_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform γ) P
      hint_pos (Real.exp_pos _).le
  have hint_disc_neg :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ Real.exp (-r * (T : ℝ)) * X ω) :=
    isDistortedIntegrable_const_mul_of_nonneg (instIsMonotoneDistortionWangTransform (-γ)) P
      hint_neg (Real.exp_pos _).le
  exact bidPrice_le_askPrice P (hX.const_mul _) hγ hint_disc_pos hint_disc_neg

/-- Zero-stress collapse: at `γ = 0`, discounted bid and ask prices both equal the discounted
physical expectation `e^{-r T} E[X]`. -/
theorem discountedBidPrice_zero_eq_discountedAskPrice_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) (T : ℝ≥0) {X : Ω → ℝ}
    (hX : Integrable X P) :
    discountedBidPrice P r T 0 X = Real.exp (-r * (T : ℝ)) * ∫ ω, X ω ∂P ∧
      discountedAskPrice P r T 0 X = Real.exp (-r * (T : ℝ)) * ∫ ω, X ω ∂P := by
  have h := bidPrice_zero_eq_askPrice_zero P (hX.const_mul (Real.exp (-r * (T : ℝ))))
  simpa only [discountedBidPrice_apply, discountedAskPrice_apply, integral_const_mul] using h

end DiscountedPricing

/-! ### 2. General option-payoff Stieltjes chains and atomless/nonnegative helpers -/

section GeneralStieltjesChains

private lemma vectorMeasure_one_sub_eq_neg {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    (hneg_bv : BoundedVariationOn (fun x ↦ 1 - g x) Set.univ) :
    hneg_bv.vectorMeasure = -hg_bv.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have hr : (fun x ↦ 1 - g x).rightLim b = 1 - g.rightLim b :=
    rightLim_eq_of_tendsto (tendsto_const_nhds.sub (hg_bv.tendsto_rightLim b))
  have hl : (fun x ↦ 1 - g x).leftLim a = 1 - g.leftLim a :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.sub (hg_bv.tendsto_leftLim a))
  rw [hneg_bv.vectorMeasure_Icc hab, hr, hl, neg_apply, hg_bv.vectorMeasure_Icc hab]
  ring

private lemma vectorMeasure_one_sub_cdf_eq_neg_dual {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) (ν : Measure ℝ) :
    (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure =
      -(bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) ν).vectorMeasure := by
  have heq : (fun x ↦ f (1 - cdf ν x)) =
      fun x ↦ 1 - ProbabilityTheory.dualDistortion f (cdf ν x) := by
    ext x; simp [ProbabilityTheory.dualDistortion_apply]
  let hbv1 := bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) ν
  let hbv2 : BoundedVariationOn (fun x ↦ 1 - ProbabilityTheory.dualDistortion f (cdf ν x))
      Set.univ := heq ▸ bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν
  have hbv_eq : hbv2.vectorMeasure = -hbv1.vectorMeasure :=
    vectorMeasure_one_sub_eq_neg hbv1 hbv2
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have h1 := (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure_Icc hab
  have h2 := hbv2.vectorMeasure_Icc hab
  have h3 := congrArg (fun μ : SignedMeasure ℝ ↦ μ (Set.Icc a b)) hbv_eq
  rw [h2, neg_apply] at h3
  rw [neg_apply, h1]
  simpa only [heq] using h3

private lemma vectorMeasure_sub_eq_neg_map {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    (K : ℝ) (hsub_bv : BoundedVariationOn (fun x ↦ g (K - x)) Set.univ) :
    hsub_bv.vectorMeasure =
      -(hg_bv.vectorMeasure.map ((Homeomorph.subLeft K).toMeasurableEquiv)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft K).toMeasurableEquiv
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have he_pre : e ⁻¹' Set.Icc a b = Set.Icc (K - b) (K - a) := by
    ext y
    simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply, Set.mem_preimage,
      Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hr : (fun x ↦ g (K - x)).rightLim b = g.leftLim (K - b) := by
    apply rightLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K - x) (𝓝[>] b) (𝓝[<] (K - b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
        exact sub_lt_sub_left hx K
    exact (hg_bv.tendsto_leftLim (K - b)).comp hcont
  have hl : (fun x ↦ g (K - x)).leftLim a = g.rightLim (K - a) := by
    apply leftLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K - x) (𝓝[<] a) (𝓝[>] (K - a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
        exact sub_lt_sub_left hx K
    exact (hg_bv.tendsto_rightLim (K - a)).comp hcont
  rw [hsub_bv.vectorMeasure_Icc hab, hr, hl, neg_apply,
    VectorMeasure.map_apply _ e.measurable measurableSet_Icc, he_pre,
    hg_bv.vectorMeasure_Icc (sub_le_sub_left hab K)]
  ring

private lemma vectorMeasure_add_eq_map {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    (K : ℝ) (hadd_bv : BoundedVariationOn (fun x ↦ g (K + x)) Set.univ) :
    hadd_bv.vectorMeasure =
      hg_bv.vectorMeasure.map ((Homeomorph.subRight K).toMeasurableEquiv) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight K).toMeasurableEquiv
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have he_pre : e ⁻¹' Set.Icc a b = Set.Icc (K + a) (K + b) := by
    ext y
    simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.subRight_apply, Set.mem_preimage,
      Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hr : (fun x ↦ g (K + x)).rightLim b = g.rightLim (K + b) := by
    apply rightLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K + x) (𝓝[>] b) (𝓝[>] (K + b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.add continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
        exact add_lt_add_right hx K
    exact (hg_bv.tendsto_rightLim (K + b)).comp hcont
  have hl : (fun x ↦ g (K + x)).leftLim a = g.leftLim (K + a) := by
    apply leftLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K + x) (𝓝[<] a) (𝓝[<] (K + a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.add continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
        exact add_lt_add_right hx K
    exact (hg_bv.tendsto_leftLim (K + a)).comp hcont
  rw [hadd_bv.vectorMeasure_Icc hab, hr, hl,
    VectorMeasure.map_apply _ e.measurable measurableSet_Icc, he_pre,
    hg_bv.vectorMeasure_Icc (add_le_add_right hab K)]

private lemma vectorMeasure_neg_map (μ : SignedMeasure ℝ) (e : ℝ ≃ᵐ ℝ) :
    (-μ).map e = -(μ.map e) := by
  ext s hs
  simp [VectorMeasure.map_apply _ e.measurable hs]

private lemma setIntegral_neg_vectorMeasure (μ : SignedMeasure ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    ∫ᵛ x in s, f x ∂<•(-μ) = -∫ᵛ x in s, f x ∂<•μ := by
  change ∫ᵛ x, f x ∂<•((-μ).restrict s) = -∫ᵛ x, f x ∂<•(μ.restrict s)
  rw [VectorMeasure.restrict_neg, VectorMeasure.integral_neg_vectorMeasure]

private lemma setIntegral_fun_neg (μ : SignedMeasure ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    ∫ᵛ x in s, -f x ∂<•μ = -∫ᵛ x in s, f x ∂<•μ :=
  VectorMeasure.integral_fun_neg (μ.restrict s) _ f

private lemma bv_comp_cdf_dual_wangTransform (γ : ℝ) (ν : Measure ℝ) :
    (bv_comp_cdf (.of_isDistortionFun (isDistortionFun_wangTransform γ).dualDistortion)
      ν).vectorMeasure =
      (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-γ)) ν).vectorMeasure := by
  have hfun : ProbabilityTheory.dualDistortion (wangTransform γ) = wangTransform (-γ) :=
    dualDistortion_wangTransform γ
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  rw [(bv_comp_cdf (.of_isDistortionFun (isDistortionFun_wangTransform γ).dualDistortion)
      ν).vectorMeasure_Icc hab,
    (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-γ)) ν).vectorMeasure_Icc hab]
  simp only [hfun]

private lemma setIntegral_Iic_eq_Icc_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) (K : ℝ)
    (g : ℝ → ℝ) :
    ∫ᵛ x in Set.Iic K, g x ∂<•(bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure =
      ∫ᵛ x in Set.Icc 0 K, g x ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure := by
  let ν := (bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure
  have hIio : ν.variation (Set.Iio 0) = 0 :=
    isDistortionFun_stieltjes_measure_Iio_zero hf hY hY_nonneg
  have hae : (Set.Iic K : Set ℝ) =ᵐ[ν.variation] Set.Icc 0 K := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hIio
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Icc, not_and, not_le] at hx
      exact lt_of_not_ge fun hx0 ↦ (hx.2 hx0).not_ge hx.1
    · have hemp : Set.Icc (0 : ℝ) K \ Set.Iic K = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hx, hnot⟩ ↦ hnot hx.2
      rw [hemp, measure_empty]
  exact VectorMeasure.setIntegral_congr_set measurableSet_Iic measurableSet_Icc hae

private lemma stieltjes_Icc_sub {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f)
    (ν : Measure ℝ) (K : ℝ) :
    ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure =
      (∫ᵛ _ in Set.Icc 0 K, K ∂<•(bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure) -
        ∫ᵛ x in Set.Icc 0 K, x ∂<•(bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf ν).comp_isDistortionFun hf
  let μ := hCdf.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  rw [isCdf_vectorMeasure_eq_bv hf ν]
  simp only [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Icc]
  exact integral_sub integrableOn_const continuous_id.integrableOn_Icc

/-- Atomlessness of the distorted Stieltjes variation measure associated with an atomless real
probability distribution. -/
theorem nullSingletonClass_variation_bv_comp_cdf {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : NullSingletonClass ν) :
    NullSingletonClass (bv_comp_cdf (.of_isDistortionFun hf) ν).vectorMeasure.variation := by
  refine ⟨fun x ↦ ?_⟩
  have hcdf_eq : (cdf ν).measure {x} = 0 := by
    rw [measure_cdf ν]
    exact @measure_singleton ℝ _ ν hν x
  have hleft : Function.leftLim (cdf ν : ℝ → ℝ) x = cdf ν x := by
    have hle : Function.leftLim (cdf ν : ℝ → ℝ) x ≤ cdf ν x :=
      (cdf ν).mono.leftLim_le le_rfl
    have h0 : ENNReal.ofReal (cdf ν x - Function.leftLim (cdf ν : ℝ → ℝ) x) = 0 := by
      simpa [StieltjesFunction.measure_singleton] using hcdf_eq
    have hnonpos : cdf ν x - Function.leftLim (cdf ν : ℝ → ℝ) x ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp h0
    linarith
  have hcont_cdf : ContinuousAt (cdf ν) x := by
    have hleft_lim : Tendsto (cdf ν) (𝓝[<] x) (𝓝 (cdf ν x)) := by
      simpa [hleft] using (cdf ν).mono.tendsto_leftLim x
    have hright_lim : Tendsto (cdf ν) (𝓝[≥] x) (𝓝 (cdf ν x)) :=
      (cdf ν).right_continuous x
    have hsup : 𝓝[<] x ⊔ 𝓝[≥] x = 𝓝 x := by
      rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
    rw [ContinuousAt, ← hsup]
    exact hleft_lim.sup hright_lim
  have hcont_comp : ContinuousAt (fun y ↦ f (cdf ν y)) x := by
    have hf_cont : ContinuousWithinAt f (Set.Icc 0 1) (cdf ν x) :=
      hf.continuousOn (cdf ν x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩
    rw [← continuousWithinAt_univ]
    exact hf_cont.comp hcont_cdf.continuousWithinAt fun y _ ↦ ⟨cdf_nonneg ν y, cdf_le_one ν y⟩
  have hbv := bv_comp_cdf (.of_isDistortionFun hf) ν
  exact hbv.variation_vectorMeasure_singleton_eq_zero_of_continuousAt hcont_comp

/-- Atomlessness of the complementary distorted Stieltjes variation measure associated with an
atomless real probability distribution. -/
theorem nullSingletonClass_variation_bv_comp_one_sub_cdf {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : NullSingletonClass ν) :
    NullSingletonClass
      (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure.variation := by
  have hvar :
      (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure.variation =
        (bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) ν).vectorMeasure.variation := by
    rw [vectorMeasure_one_sub_cdf_eq_neg_dual hf ν, VectorMeasure.variation_neg]
  rw [hvar]
  exact nullSingletonClass_variation_bv_comp_cdf hf.dualDistortion hν

/-- Shifted-argument Stieltjes representation of `-E_f[-(Y - K)^+]` over `(0, ∞)` with
`x ↦ f (1 - F_Y (K + x))`. -/
theorem neg_distortedExpectation_neg_callPayoff_eq_stieltjes_add {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    -distortedExpectation f P (fun ω ↦ -max (Y ω - K) 0) =
      -∫ᵛ x in Set.Ioi 0, x ∂<•(bv_comp_one_sub_cdf_add (.of_isDistortionFun hf)
        (P.map Y) K).vectorMeasure := by
  rw [neg_distortedExpectation_neg_callPayoff_eq_stieltjes hf hY hint_dual K]
  have h1 := vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y)
  have hadd := vectorMeasure_add_eq_map (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y))
    K (bv_comp_one_sub_cdf_add (.of_isDistortionFun hf) (P.map Y) K)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight K).toMeasurableEquiv
  have hpre : e ⁻¹' Set.Ioi 0 = Set.Ioi K := by
    ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
  rw [hadd, h1, vectorMeasure_neg_map, setIntegral_neg_vectorMeasure, neg_neg,
    VectorMeasure.setIntegral_map_equiv measurableSet_Ioi, hpre]
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.subRight_apply]

/-- Unshifted Stieltjes representation of `-E_f[-(Y - K)^+]` over `(K, ∞)` with
`x ↦ f (1 - F_Y(x))`. -/
theorem neg_distortedExpectation_neg_callPayoff_eq_stieltjes_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    -distortedExpectation f P (fun ω ↦ -max (Y ω - K) 0) =
      -∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure := by
  rw [neg_distortedExpectation_neg_callPayoff_eq_stieltjes hf hY hint_dual K,
    vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y), setIntegral_neg_vectorMeasure, neg_neg]

/-- Split Stieltjes representation of `-E_f[-(Y - K)^+]` over `(K, ∞)` with `x ↦ f (1 - F_Y(x))`.
-/
theorem neg_distortedExpectation_neg_callPayoff_eq_stieltjes_one_sub_split {Ω : Type*}
    [MeasurableSpace Ω] {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    -∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure =
      (-∫ᵛ x in Set.Ioi K, x ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
          (P.map Y)).vectorMeasure) +
        ∫ᵛ _ in Set.Ioi K, K ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
          (P.map Y)).vectorMeasure := by
  rw [vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y)]
  simp only [setIntegral_neg_vectorMeasure, neg_neg]
  rw [stieltjes_callPayoff_sub hf.dualDistortion hY hint_dual K]
  ring

/-- Complete Call-Ask Stieltjes transformation chain for `-E_f[-(Y - K)^+]`. -/
theorem neg_distortedExpectation_neg_callPayoff_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    let μ_sub := (bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf) (P.map Y) K).vectorMeasure
    let μ_add := (bv_comp_one_sub_cdf_add (.of_isDistortionFun hf) (P.map Y) K).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure
    (-distortedExpectation f P (fun ω ↦ -max (Y ω - K) 0) =
        -∫ᵛ x in Set.Iic 0, x ∂<•μ_sub) ∧
      (-∫ᵛ x in Set.Iic 0, x ∂<•μ_sub =
        -∫ᵛ x in Set.Ioi 0, x ∂<•μ_add) ∧
      (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_add =
        -∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m) ∧
      (-∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m =
        (-∫ᵛ x in Set.Ioi K, x ∂<•μ_1m) + (∫ᵛ _ in Set.Ioi K, K ∂<•μ_1m)) := by
  have h1 := neg_distortedExpectation_neg_callPayoff_eq_stieltjes_sub hf hY hint_dual K
  have h2 := neg_distortedExpectation_neg_callPayoff_eq_stieltjes_add hf hY hint_dual K
  have h3 := neg_distortedExpectation_neg_callPayoff_eq_stieltjes_one_sub hf hY hint_dual K
  have h4 := neg_distortedExpectation_neg_callPayoff_eq_stieltjes_one_sub_split hf hY hint_dual K
  refine ⟨h1, h1.symm.trans h2, h2.symm.trans h3, h4⟩

/-- Shifted-reflected Stieltjes representation of the European put Choquet expectation
`E_f[(K - Y)^+]` over `(0, ∞)` with `x ↦ f (1 - F_Y (K - x))`. -/
theorem distortedExpectation_putPayoff_eq_stieltjes_sub {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    distortedExpectation f P (fun ω ↦ max (K - Y ω) 0) =
      ∫ᵛ x in Set.Ioi 0, x ∂<•(bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf)
        (P.map Y) K).vectorMeasure := by
  rw [distortedExpectation_putPayoff_eq_stieltjes hf hY hint_dual K]
  have h1 := vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y)
  have hsub := vectorMeasure_sub_eq_neg_map (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y))
    K (bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf) (P.map Y) K)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft K).toMeasurableEquiv
  have hpre : e ⁻¹' Set.Ioi 0 = Set.Iio K := by
    ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
  rw [hsub, h1, vectorMeasure_neg_map, neg_neg,
    VectorMeasure.setIntegral_map_equiv measurableSet_Ioi, hpre]
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply]
  rw [VectorMeasure.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Iio (a := K)) (measurableSet_Iic (a := K)) Set.Iio_subset_Iic_self]
  intro x hx
  simp [le_antisymm hx.1 (not_lt.mp hx.2)]

/-- Complete Put-Bid Stieltjes transformation chain for `E_f[(K - Y)^+]` of an almost surely
nonnegative random variable `Y`. -/
theorem distortedExpectation_putPayoff_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    let μ_sub := (bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf) (P.map Y) K).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure
    distortedExpectation f P (fun ω ↦ max (K - Y ω) 0) =
        ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub ∧
      ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
        -∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m ∧
      -∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m =
        (-∫ᵛ _ in Set.Icc 0 K, K ∂<•μ_1m) + ∫ᵛ x in Set.Icc 0 K, x ∂<•μ_1m := by
  have h1 := distortedExpectation_putPayoff_eq_stieltjes hf hY hint_dual K
  have h2 := distortedExpectation_putPayoff_eq_stieltjes_sub hf hY hint_dual K
  have hIcc : ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf.dualDistortion)
      (P.map Y)).vectorMeasure =
      -∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure := by
    rw [vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y), setIntegral_neg_vectorMeasure, neg_neg]
    exact setIntegral_Iic_eq_Icc_of_ae_nonneg hf.dualDistortion hY hY_nonneg K _
  have hsplit :
      -∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
          (P.map Y)).vectorMeasure =
        (-∫ᵛ _ in Set.Icc 0 K, K ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
            (P.map Y)).vectorMeasure) +
          ∫ᵛ x in Set.Icc 0 K, x ∂<•(bv_comp_one_sub_cdf (.of_isDistortionFun hf)
            (P.map Y)).vectorMeasure := by
    rw [vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y)]
    simp only [setIntegral_neg_vectorMeasure, neg_neg]
    rw [stieltjes_Icc_sub hf.dualDistortion (P.map Y) K]
    ring
  refine ⟨h2, h2.symm.trans (h1.trans hIcc), hsplit⟩

/-- Complete Put-Ask Stieltjes transformation chain for `-E_f[-(K - Y)^+]` of an almost surely
nonnegative random variable `Y`. -/
theorem neg_distortedExpectation_neg_putPayoff_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    let μ_add := (bv_comp_cdf_add (.of_isDistortionFun hf) (P.map Y) K).vectorMeasure
    let μ_sub := (bv_comp_cdf_sub (.of_isDistortionFun hf) (P.map Y) K).vectorMeasure
    let μ := (bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure
    (-distortedExpectation f P (fun ω ↦ -max (K - Y ω) 0) =
        -∫ᵛ x in Set.Iic 0, x ∂<•μ_add) ∧
      (-∫ᵛ x in Set.Iic 0, x ∂<•μ_add =
        -∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub) ∧
      (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
        ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ) ∧
      (∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ =
        (∫ᵛ _ in Set.Icc 0 K, K ∂<•μ) - (∫ᵛ x in Set.Icc 0 K, x ∂<•μ)) := by
  have hbase := neg_distortedExpectation_neg_putPayoff_eq_stieltjes hf hY hint K
  have hadd_eq : ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
      (P.map Y)).vectorMeasure =
      -∫ᵛ x in Set.Iic 0, x ∂<•(bv_comp_cdf_add (.of_isDistortionFun hf)
        (P.map Y) K).vectorMeasure := by
    rw [vectorMeasure_add_eq_map (bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)) K
      (bv_comp_cdf_add (.of_isDistortionFun hf) (P.map Y) K)]
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight K).toMeasurableEquiv
    have hpre : e ⁻¹' Set.Iic 0 = Set.Iic K := by
      ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
    rw [VectorMeasure.setIntegral_map_equiv measurableSet_Iic, hpre]
    have he_neg : (fun y : ℝ ↦ e y) = fun y ↦ -(K - y) := by
      ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
    change ∫ᵛ x in Set.Iic K, (K - x) ∂<•_ = -∫ᵛ y in Set.Iic K, e y ∂<•_
    rw [he_neg, setIntegral_fun_neg, neg_neg]
  have hsub_eq : ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
      (P.map Y)).vectorMeasure =
      -∫ᵛ x in Set.Ioi 0, x ∂<•(bv_comp_cdf_sub (.of_isDistortionFun hf)
        (P.map Y) K).vectorMeasure := by
    rw [vectorMeasure_sub_eq_neg_map (bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)) K
      (bv_comp_cdf_sub (.of_isDistortionFun hf) (P.map Y) K), setIntegral_neg_vectorMeasure,
      neg_neg]
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft K).toMeasurableEquiv
    have hpre : e ⁻¹' Set.Ioi 0 = Set.Iio K := by
      ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
    rw [VectorMeasure.setIntegral_map_equiv measurableSet_Ioi, hpre]
    simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply]
    exact VectorMeasure.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Iio (a := K)) (measurableSet_Iic (a := K)) Set.Iio_subset_Iic_self
      fun x hx ↦ by
        have hxk : x = K := le_antisymm hx.1 (not_lt.mp hx.2)
        simp [hxk]
  have hIcc := setIntegral_Iic_eq_Icc_of_ae_nonneg hf hY hY_nonneg K (fun x ↦ K - x)
  have hsplit := stieltjes_Icc_sub hf (P.map Y) K
  refine ⟨hbase.trans hadd_eq, hadd_eq.symm.trans hsub_eq, hsub_eq.symm.trans hIcc, hsplit⟩

end GeneralStieltjesChains

/-! ### 3. Jump-mixed-fBM SDE European call and put bid/ask pricing -/

section SDEJumpBidAsk

/-- Terminal distribution function of the SDE jump-mixed-fBM stock price `sdeJumpStock`:
`F_{S_T}(x) = P(S_0 exp(r T + σ W_T + ε W_T^H - (1/2) σ² T - (1/2) ε² T^{2 H}) J(T) ≤ x)`. -/
theorem cdf_sdeJumpStock_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s₀ r σ ε H : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : AEMeasurable (N T) P) (hJ : ∀ i, AEMeasurable (J i) P) (x : ℝ) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x =
        P.real {ω | sdeJumpStock s₀ r σ ε H W W_H N J T ω ≤ x} ∧
      P.real {ω | sdeJumpStock s₀ r σ ε H W W_H N J T ω ≤ x} =
        P.real {ω | s₀ * Real.exp (r * (T : ℝ) + σ * W T ω + ε * W_H T ω -
          (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H)) *
          jumpMultiplier N J T ω ≤ x} := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS : AEMeasurable (sdeJumpStock s₀ r σ ε H W W_H N J T) P :=
    aemeasurable_sdeJumpStock s₀ r σ ε hW hWH hN hJ
  refine ⟨Measure.cdf_map P _ hS x, ?_⟩
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, sdeJumpStock_apply, sdeGeomMixedFBM_apply]
  have hexp :
      r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
          σ * W T ω + ε * W_H T ω =
        r * (T : ℝ) + σ * W T ω + ε * W_H T ω - (1 / 2) * σ ^ 2 * (T : ℝ) -
          (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) := by
    ring
  rw [hexp]

/-- Atomlessness of the distorted Stieltjes variation measures of `sdeJumpStock` at time `T > 0`
when `0 < s₀`, `0 < H`, `(σ, ε) ≠ (0, 0)`, and jumps are almost surely positive. -/
theorem nullSingletonClass_variation_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (hσε : (σ, ε) ≠ (0, 0)) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} (hN : AEMeasurable (N T) P)
    (hJ_meas : ∀ i, AEMeasurable (J i) P) (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W T) (W_H T) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    NullSingletonClass
        (bv_comp_cdf (instIsMonotoneDistortionWangTransform γ)
          (P.map (S T))).vectorMeasure.variation ∧
      NullSingletonClass
        (bv_comp_one_sub_cdf (instIsMonotoneDistortionWangTransform γ)
          (P.map (S T))).vectorMeasure.variation := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hnull : NullSingletonClass (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) :=
    nullSingletonClass_map_sdeJumpStock hH hs₀ r σ ε hT hσε hW hWH hN hJ_meas hJ_pos hind_BM
      hind_split
  exact ⟨nullSingletonClass_variation_bv_comp_cdf (isDistortionFun_wangTransform γ) hnull,
    nullSingletonClass_variation_bv_comp_one_sub_cdf (isDistortionFun_wangTransform γ) hnull⟩

/-- **European call option bid price** under `sdeJumpStock`: full variational-to-Stieltjes
chain matching `b_γ(C) = e^{-r T} E_{f_γ}[(S_T - K)^+] = e^{-r T} ∫_K^∞ (x - K) df_γ(F) =`
`e^{-r T} ∫_K^∞ x df_γ(F) - e^{-r T} ∫_K^∞ K df_γ(F)`. -/
theorem sdeJumpCallBid_eq_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ := (bv_comp_cdf (instIsMonotoneDistortionWangTransform γ) (P.map (S T))).vectorMeasure
    discountedBidPrice P r T γ (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ max (S T ω - K) 0) ∧
      Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ ∧
      Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ =
        Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Ioi K, x ∂<•μ) -
          Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Ioi K, K ∂<•μ) := by
  intro S μ
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hint_S : IsDistortedIntegrable (wangTransform γ) P (S T) :=
    isDistortedIntegrable_wangTransform_of_memLp_two hS_mem γ
  have hint_call : IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ max (S T ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform γ) hint_S K
  have h1 := discountedBidPrice_eq P r T hint_call
  have h2 := congrArg (Real.exp (-r * (T : ℝ)) * ·)
    (distortedExpectation_callPayoff_eq_stieltjes (isDistortionFun_wangTransform γ) hS_meas
      hint_S K)
  have h3 := congrArg (Real.exp (-r * (T : ℝ)) * ·)
    (stieltjes_callPayoff_sub (isDistortionFun_wangTransform γ) hS_meas hint_S K)
  rw [mul_sub] at h3
  exact ⟨h1, h2, h3⟩

/-- **European call option ask price** under `sdeJumpStock`: full variational-to-Stieltjes
chain matching `-e^{-r T} E_{f_γ}[-(S_T - K)^+]` through `(-∞, 0]`, `(0, ∞)`, and `(K, ∞)`
against `df_γ(1 - F)`, together with the dual `wangTransform (-γ)` representation. -/
theorem sdeJumpCallAsk_eq_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ_sub := (bv_comp_one_sub_cdf_sub (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T)) K).vectorMeasure
    let μ_add := (bv_comp_one_sub_cdf_add (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T)) K).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T))).vectorMeasure
    let μ_dual := (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-γ))
      (P.map (S T))).vectorMeasure
    discountedAskPrice P r T γ (fun ω ↦ max (S T ω - K) 0) =
        -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0) ∧
      -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0) =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m =
        -Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Ioi K, x ∂<•μ_1m) +
          Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Ioi K, K ∂<•μ_1m) ∧
      discountedAskPrice P r T γ (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform (-γ)) P (fun ω ↦ max (S T ω - K) 0) ∧
      Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform (-γ)) P (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_dual := by
  intro S μ_sub μ_add μ_1m μ_dual
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hint_dual : IsDistortedIntegrable (wangTransform (-γ)) P (S T) :=
    isDistortedIntegrable_wangTransform_of_memLp_two hS_mem (-γ)
  have hint_dual' :
      IsDistortedIntegrable (ProbabilityTheory.dualDistortion (wangTransform γ)) P (S T) := by
    rwa [dualDistortion_wangTransform γ]
  have hint_neg_call :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0) :=
    isDistortedIntegrable_neg_callPayoff (instIsMonotoneDistortionWangTransform γ) hS_meas
      hint_dual' K
  have hint_call_dual :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ max (S T ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform (-γ)) hint_dual K
  have hcall_meas : AEMeasurable (fun ω ↦ max (S T ω - K) 0) P :=
    (hS_meas.sub aemeasurable_const).max aemeasurable_const
  have h1 := discountedAskPrice_eq P r T hint_neg_call
  have hchain := neg_distortedExpectation_neg_callPayoff_stieltjes_chain
    (isDistortionFun_wangTransform γ) hS_meas hint_dual' K
  have h2 : -Real.exp (-r * (T : ℝ)) *
      distortedExpectation (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0) =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub := by
    calc -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0)
        = Real.exp (-r * (T : ℝ)) *
            (-distortedExpectation (wangTransform γ) P (fun ω ↦ -max (S T ω - K) 0)) := by ring
      _ = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Iic 0, x ∂<•μ_sub) := by rw [hchain.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub := by ring
  have h3 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_sub
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Iic 0, x ∂<•μ_sub) := by ring
      _ = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_add) := by rw [hchain.2.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add := by ring
  have h4 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_add
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_add) := by ring
      _ = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m) := by rw [hchain.2.2.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m := by ring
  have h5 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m =
      -Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Ioi K, x ∂<•μ_1m) +
        Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Ioi K, K ∂<•μ_1m) := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi K, (x - K) ∂<•μ_1m) := by ring
      _ = Real.exp (-r * (T : ℝ)) *
            ((-∫ᵛ x in Set.Ioi K, x ∂<•μ_1m) + ∫ᵛ _ in Set.Ioi K, K ∂<•μ_1m) := by
          rw [hchain.2.2.2]
      _ = -Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Ioi K, x ∂<•μ_1m) +
            Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Ioi K, K ∂<•μ_1m) := by ring
  have h6 := discountedAskPrice_eq_dual P r T hcall_meas hint_call_dual
  have h7 := congrArg (Real.exp (-r * (T : ℝ)) * ·)
    (distortedExpectation_callPayoff_eq_stieltjes (isDistortionFun_wangTransform (-γ)) hS_meas
      hint_dual K)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **European put option bid price** under `sdeJumpStock`: full variational-to-Stieltjes
chain matching `e^{-r T} E_{f_γ}[(K - S_T)^+]` through `(0, ∞)` and `[0, K]` against
`df_γ(1 - F)`, together with the dual `wangTransform (-γ)` Stieltjes representation. -/
theorem sdeJumpPutBid_eq_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0}
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P) (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ_sub := (bv_comp_one_sub_cdf_sub (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T)) K).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T))).vectorMeasure
    let μ_dual := (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-γ))
      (P.map (S T))).vectorMeasure
    discountedBidPrice P r T γ (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ max (K - S T ω) 0) ∧
      Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub ∧
      Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m =
        -Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Icc 0 K, K ∂<•μ_1m) +
          Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Icc 0 K, x ∂<•μ_1m) ∧
      discountedBidPrice P r T γ (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_dual := by
  intro S μ_sub μ_1m μ_dual
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S T ω :=
    (ae_sdeJumpStock_pos hs₀ r σ ε H W W_H N hJ_pos T).mono fun _ h ↦ h.le
  have hint_dual : IsDistortedIntegrable (wangTransform (-γ)) P (S T) :=
    isDistortedIntegrable_wangTransform_of_memLp_two hS_mem (-γ)
  have hint_dual' :
      IsDistortedIntegrable (ProbabilityTheory.dualDistortion (wangTransform γ)) P (S T) := by
    rwa [dualDistortion_wangTransform γ]
  have hint_put : IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ max (K - S T ω) 0) :=
    isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform γ) hS_meas hint_dual' K
  have h1 := discountedBidPrice_eq P r T hint_put
  have hchain := distortedExpectation_putPayoff_stieltjes_chain
    (isDistortionFun_wangTransform γ) hS_meas hS_nn hint_dual' K
  have h2 := congrArg (Real.exp (-r * (T : ℝ)) * ·) hchain.1
  have h3 : Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m := by
    calc Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m) := by rw [hchain.2.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m := by ring
  have h4 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m =
      -Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Icc 0 K, K ∂<•μ_1m) +
        Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Icc 0 K, x ∂<•μ_1m) := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_1m) := by ring
      _ = Real.exp (-r * (T : ℝ)) *
            ((-∫ᵛ _ in Set.Icc 0 K, K ∂<•μ_1m) + ∫ᵛ x in Set.Icc 0 K, x ∂<•μ_1m) := by
          rw [hchain.2.2]
      _ = -Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Icc 0 K, K ∂<•μ_1m) +
            Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Icc 0 K, x ∂<•μ_1m) := by ring
  have hdual : discountedBidPrice P r T γ (fun ω ↦ max (K - S T ω) 0) =
      Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ_dual := by
    dsimp only [μ_dual] at *
    rw [h1, h2, h3]
    dsimp only [μ_1m]
    rw [vectorMeasure_one_sub_cdf_eq_neg_dual (isDistortionFun_wangTransform γ) (P.map (S T)),
      setIntegral_neg_vectorMeasure, bv_comp_cdf_dual_wangTransform]
    ring
  exact ⟨h1, h2, h3, h4, hdual⟩

/-- **European put option ask price** under `sdeJumpStock`: full variational-to-Stieltjes
chain matching `-e^{-r T} E_{f_γ}[-(K - S_T)^+]` through `(-∞, 0]`, `(0, ∞)`, and `[0, K]`
against `df_γ(F)`, together with the dual `wangTransform (-γ)` representation. -/
theorem sdeJumpPutAsk_eq_stieltjes_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0}
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P) (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ_add := (bv_comp_cdf_add (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T)) K).vectorMeasure
    let μ_sub := (bv_comp_cdf_sub (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T)) K).vectorMeasure
    let μ := (bv_comp_cdf (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T))).vectorMeasure
    discountedAskPrice P r T γ (fun ω ↦ max (K - S T ω) 0) =
        -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0) ∧
      -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0) =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add =
        -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub ∧
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
        Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ ∧
      Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ =
        Real.exp (-r * (T : ℝ)) * (∫ᵛ _ in Set.Icc 0 K, K ∂<•μ) -
          Real.exp (-r * (T : ℝ)) * (∫ᵛ x in Set.Icc 0 K, x ∂<•μ) ∧
      discountedAskPrice P r T γ (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform (-γ)) P (fun ω ↦ max (K - S T ω) 0) := by
  intro S μ_add μ_sub μ
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S T ω :=
    (ae_sdeJumpStock_pos hs₀ r σ ε H W W_H N hJ_pos T).mono fun _ h ↦ h.le
  have hint_S : IsDistortedIntegrable (wangTransform γ) P (S T) :=
    isDistortedIntegrable_wangTransform_of_memLp_two hS_mem γ
  have hint_neg_put :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0) :=
    isDistortedIntegrable_neg_putPayoff (instIsMonotoneDistortionWangTransform γ) hS_meas hint_S K
  have hint_put_dual :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ max (K - S T ω) 0) := by
    refine isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform (-γ)) hS_meas ?_ K
    simpa [dualDistortion_wangTransform] using hint_S
  have hput_meas : AEMeasurable (fun ω ↦ max (K - S T ω) 0) P :=
    (aemeasurable_const.sub hS_meas).max aemeasurable_const
  have h1 := discountedAskPrice_eq P r T hint_neg_put
  have hchain := neg_distortedExpectation_neg_putPayoff_stieltjes_chain
    (isDistortionFun_wangTransform γ) hS_meas hS_nn hint_S K
  have h2 : -Real.exp (-r * (T : ℝ)) *
      distortedExpectation (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0) =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add := by
    calc -Real.exp (-r * (T : ℝ)) *
          distortedExpectation (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0)
        = Real.exp (-r * (T : ℝ)) *
            (-distortedExpectation (wangTransform γ) P (fun ω ↦ -max (K - S T ω) 0)) := by ring
      _ = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Iic 0, x ∂<•μ_add) := by rw [hchain.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add := by ring
  have h3 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add =
      -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Iic 0, x ∂<•μ_add
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Iic 0, x ∂<•μ_add) := by ring
      _ = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub) := by rw [hchain.2.1]
      _ = -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub := by ring
  have h4 : -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub =
      Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ := by
    calc -Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub
        = Real.exp (-r * (T : ℝ)) * (-∫ᵛ x in Set.Ioi 0, x ∂<•μ_sub) := by ring
      _ = Real.exp (-r * (T : ℝ)) * ∫ᵛ x in Set.Icc 0 K, (K - x) ∂<•μ := by rw [hchain.2.2.1]
  have h5 := congrArg (Real.exp (-r * (T : ℝ)) * ·) hchain.2.2.2
  rw [mul_sub] at h5
  have h6 := discountedAskPrice_eq_dual P r T hput_meas hint_put_dual
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma setIntegral_Ioi_eq_Ici_of_nullSingleton {μ : SignedMeasure ℝ}
    [NullSingletonClass μ.variation] (K : ℝ) (g : ℝ → ℝ) :
    ∫ᵛ x in Set.Ioi K, g x ∂<•μ = ∫ᵛ x in Set.Ici K, g x ∂<•μ := by
  have hsing : μ.variation {K} = 0 := measure_singleton K
  have hae : (Set.Ioi K : Set ℝ) =ᵐ[μ.variation] Set.Ici K := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hemp : Set.Ioi K \ Set.Ici K = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨h1, h2⟩ ↦ h2 h1.le
      rw [hemp, measure_empty]
    · refine measure_mono_null (fun x hx ↦ ?_) hsing
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, not_lt] at hx
      exact le_antisymm hx.2 hx.1
  exact VectorMeasure.setIntegral_congr_set measurableSet_Ioi measurableSet_Ici hae

private lemma setIntegral_Icc_eq_Ioc_of_nullSingleton {μ : SignedMeasure ℝ}
    [NullSingletonClass μ.variation] (K : ℝ) (g : ℝ → ℝ) :
    ∫ᵛ x in Set.Icc 0 K, g x ∂<•μ = ∫ᵛ x in Set.Ioc 0 K, g x ∂<•μ := by
  have hsing : μ.variation {0} = 0 := measure_singleton 0
  have hae : (Set.Icc 0 K : Set ℝ) =ᵐ[μ.variation] Set.Ioc 0 K := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hsing
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, not_and] at hx
      have hx0 : x ≤ 0 := le_of_not_gt fun hxpos ↦ hx.2 hxpos hx.1.2
      exact (le_antisymm hx.1.1 hx0).symm
    · have hemp : Set.Ioc (0 : ℝ) K \ Set.Icc 0 K = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨h1, h2⟩ ↦ h2 ⟨h1.1.le, h1.2⟩
      rw [hemp, measure_empty]
  exact VectorMeasure.setIntegral_congr_set measurableSet_Icc measurableSet_Ioc hae

/-- Atomless endpoint equivalence on `[K, ∞)` for the call bid and ask Stieltjes integrals of
`sdeJumpStock` when `0 < T`, `0 < s₀`, `(σ, ε) ≠ (0, 0)`, and jumps are almost surely positive. -/
theorem sdeJumpCall_stieltjes_Ioi_eq_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hσε : (σ, ε) ≠ (0, 0)) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : AEMeasurable (N T) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (hind_BM : IndepFun (W T) (W_H T) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) (g : ℝ → ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ := (bv_comp_cdf (instIsMonotoneDistortionWangTransform γ) (P.map (S T))).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T))).vectorMeasure
    ∫ᵛ x in Set.Ioi K, g x ∂<•μ = ∫ᵛ x in Set.Ici K, g x ∂<•μ ∧
      ∫ᵛ x in Set.Ioi K, g x ∂<•μ_1m = ∫ᵛ x in Set.Ici K, g x ∂<•μ_1m := by
  have hnull := nullSingletonClass_variation_sdeJumpStock hH hs₀ r σ ε hT hσε hW hWH hN hJ_meas
    hJ_pos hind_BM hind_split γ
  have := hnull.1
  have := hnull.2
  exact ⟨setIntegral_Ioi_eq_Ici_of_nullSingleton K g, setIntegral_Ioi_eq_Ici_of_nullSingleton K g⟩

/-- Atomless endpoint equivalence on `(0, K]` for the put bid and ask Stieltjes integrals of
`sdeJumpStock` when `0 < T`, `0 < s₀`, `(σ, ε) ≠ (0, 0)`, and jumps are almost surely positive. -/
theorem sdeJumpPut_stieltjes_Icc_eq_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hσε : (σ, ε) ≠ (0, 0)) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : AEMeasurable (N T) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (hind_BM : IndepFun (W T) (W_H T) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (γ K : ℝ) (g : ℝ → ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    let μ := (bv_comp_cdf (instIsMonotoneDistortionWangTransform γ) (P.map (S T))).vectorMeasure
    let μ_1m := (bv_comp_one_sub_cdf (instIsMonotoneDistortionWangTransform γ)
      (P.map (S T))).vectorMeasure
    ∫ᵛ x in Set.Icc 0 K, g x ∂<•μ = ∫ᵛ x in Set.Ioc 0 K, g x ∂<•μ ∧
      ∫ᵛ x in Set.Icc 0 K, g x ∂<•μ_1m = ∫ᵛ x in Set.Ioc 0 K, g x ∂<•μ_1m := by
  have hnull := nullSingletonClass_variation_sdeJumpStock hH hs₀ r σ ε hT hσε hW hWH hN hJ_meas
    hJ_pos hind_BM hind_split γ
  have := hnull.1
  have := hnull.2
  exact ⟨setIntegral_Icc_eq_Ioc_of_nullSingleton K g, setIntegral_Icc_eq_Ioc_of_nullSingleton K g⟩

/-- **Bid–ask ordering for European call options** under `sdeJumpStock`: for `0 ≤ γ`, the
discounted call bid price is at most the discounted call ask price. -/
theorem sdeJumpCallBid_le_callAsk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    {γ : ℝ} (hγ : 0 ≤ γ) (K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    discountedBidPrice P r T γ (fun ω ↦ max (S T ω - K) 0) ≤
      discountedAskPrice P r T γ (fun ω ↦ max (S T ω - K) 0) := by
  intro S
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hcall_meas : AEMeasurable (fun ω ↦ max (S T ω - K) 0) P :=
    (hS_meas.sub aemeasurable_const).max aemeasurable_const
  have hint_pos :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ max (S T ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform γ)
      (isDistortedIntegrable_wangTransform_of_memLp_two hS_mem γ) K
  have hint_neg :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ max (S T ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform (-γ))
      (isDistortedIntegrable_wangTransform_of_memLp_two hS_mem (-γ)) K
  exact discountedBidPrice_le_discountedAskPrice P r T hγ hcall_meas hint_pos hint_neg

/-- **Bid–ask ordering for European put options** under `sdeJumpStock`: for `0 ≤ γ`, the
discounted put bid price is at most the discounted put ask price. -/
theorem sdeJumpPutBid_le_putAsk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    {γ : ℝ} (hγ : 0 ≤ γ) (K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    discountedBidPrice P r T γ (fun ω ↦ max (K - S T ω) 0) ≤
      discountedAskPrice P r T γ (fun ω ↦ max (K - S T ω) 0) := by
  intro S
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_mem : MemLp (S T) 2 P :=
    memLp_two_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_mem hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable (S T) P := hS_mem.aestronglyMeasurable.aemeasurable
  have hput_meas : AEMeasurable (fun ω ↦ max (K - S T ω) 0) P :=
    (aemeasurable_const.sub hS_meas).max aemeasurable_const
  have hint_pos :
      IsDistortedIntegrable (wangTransform γ) P (fun ω ↦ max (K - S T ω) 0) := by
    refine isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform γ) hS_meas ?_ K
    rw [dualDistortion_wangTransform]
    exact isDistortedIntegrable_wangTransform_of_memLp_two hS_mem (-γ)
  have hint_neg :
      IsDistortedIntegrable (wangTransform (-γ)) P (fun ω ↦ max (K - S T ω) 0) := by
    refine isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform (-γ)) hS_meas
      ?_ K
    rw [dualDistortion_wangTransform, neg_neg]
    exact isDistortedIntegrable_wangTransform_of_memLp_two hS_mem γ
  exact discountedBidPrice_le_discountedAskPrice P r T hγ hput_meas hint_pos hint_neg

/-- **Zero-stress one-price reduction for European call options** under `sdeJumpStock`: at `γ = 0`,
bid and ask prices coincide with `e^{-r T} E[(S_T - K)_+] = jumpEuropeanCallPrice r K S P T`. -/
theorem sdeJumpCall_zero_eq_onePrice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    discountedBidPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ ω, max (S T ω - K) 0 ∂P ∧
      discountedAskPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ ω, max (S T ω - K) 0 ∂P ∧
      Real.exp (-r * (T : ℝ)) * ∫ ω, max (S T ω - K) 0 ∂P =
        jumpEuropeanCallPrice r K S P T := by
  intro S
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_int : Integrable (S T) P :=
    integrable_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_int hind_BM hind_NJ hind_split
  have hcall_int : Integrable (fun ω ↦ max (S T ω - K) 0) P :=
    (hS_int.sub (integrable_const K)).pos_part
  have h0 := discountedBidPrice_zero_eq_discountedAskPrice_zero P r T hcall_int
  exact ⟨h0.1, h0.2, (jumpEuropeanCallPrice_apply r K S P T).symm⟩

/-- Risk-neutral Yu–Yan conditioning connection at `γ = 0` for positive strike `0 < K`: when the
drift rate of `sdeJumpStock` is shifted by `-lam * (E[J_0] - 1)` for no-arbitrage, the zero-stress
bid and ask call prices equal the discounted Yu–Yan integral against the jump multiplier law. -/
theorem sdeJumpCall_zero_riskNeutral_eq_integral_yuYanCallPrice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H r s₀ K σ ε : ℝ} (hH : 0 < H) (hs₀ : 0 < s₀) (hK : 0 < K)
    {T : ℝ≥0} (hT : 0 < T) (hσε : (σ, ε) ≠ (0, 0)) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0}
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P) (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P) :
    let E_J : ℝ := ∫ ω, J 0 ω ∂P
    let r' : ℝ := r - (lam : ℝ) * (E_J - 1)
    let S := sdeJumpStock s₀ r' σ ε H W W_H N J
    discountedBidPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-(lam : ℝ) * (E_J - 1) * (T : ℝ)) *
          ∫ j, yuYanCallPrice (s₀ * j) K r' ε σ H T ∂P.map (jumpMultiplier N J T) ∧
      discountedAskPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
        Real.exp (-(lam : ℝ) * (E_J - 1) * (T : ℝ)) *
          ∫ j, yuYanCallPrice (s₀ * j) K r' ε σ H T ∂P.map (jumpMultiplier N J T) := by
  intro E_J r' S
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_eq : S = jumpMixedFBMStock s₀ (riskNeutralDrift r ε σ H (lam : ℝ) E_J)
      ε σ W_H W N J := by
    ext t ω
    simp only [S, sdeJumpStock_apply, jumpMixedFBMStock_apply, sdeGeomMixedFBM_apply,
      geomMixedFBM_apply, riskNeutralDrift_apply, r']
    ring_nf
  have hε_ne : (ε, σ) ≠ (0, 0) := fun h ↦
    hσε (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
  have hyy := jumpEuropeanCallPrice_eq_integral_yuYanCallPrice (r := r) hH hs₀ hK hT hε_ne hWH hW hN
    hJ_ind hJ_id hJ_int hJ_pos hind_BM.symm hind_NJ (hind_split.comp measurable_swap measurable_id)
  have hS_int : Integrable (S T) P :=
    integrable_sdeJumpStock hH s₀ r' σ ε hW hWH hN hJ_ind hJ_id hJ_int hind_BM hind_NJ hind_split
  have hcall_int : Integrable (fun ω ↦ max (S T ω - K) 0) P :=
    (hS_int.sub (integrable_const K)).pos_part
  have h0 := discountedBidPrice_zero_eq_discountedAskPrice_zero P r T hcall_int
  have hbid : discountedBidPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
      Real.exp (-(lam : ℝ) * (E_J - 1) * (T : ℝ)) *
        ∫ j, yuYanCallPrice (s₀ * j) K r' ε σ H T ∂P.map (jumpMultiplier N J T) := by
    rw [h0.1, ← jumpEuropeanCallPrice_apply, hS_eq]
    exact hyy
  have hask : discountedAskPrice P r T 0 (fun ω ↦ max (S T ω - K) 0) =
      Real.exp (-(lam : ℝ) * (E_J - 1) * (T : ℝ)) *
        ∫ j, yuYanCallPrice (s₀ * j) K r' ε σ H T ∂P.map (jumpMultiplier N J T) := by
    rw [h0.2, ← jumpEuropeanCallPrice_apply, hS_eq]
    exact hyy
  exact ⟨hbid, hask⟩

/-- **Zero-stress one-price reduction for European put options** under `sdeJumpStock`: at `γ = 0`,
bid and ask prices coincide with `e^{-r T} E[(K - S_T)_+]`. -/
theorem sdeJumpPut_zero_eq_onePrice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWH : IsFractionalBrownianMotion H W_H P) {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hN : IsPoissonCountingProcess lam N P) (hJ_ind : iIndepFun J P)
    (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P) (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W T) (W_H T) P) (hind_NJ : IndepFun (N T) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω ↦ (N T ω, fun i ↦ J i ω)) P)
    (K : ℝ) :
    let S := sdeJumpStock s₀ r σ ε H W W_H N J
    discountedBidPrice P r T 0 (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ ω, max (K - S T ω) 0 ∂P ∧
      discountedAskPrice P r T 0 (fun ω ↦ max (K - S T ω) 0) =
        Real.exp (-r * (T : ℝ)) * ∫ ω, max (K - S T ω) 0 ∂P := by
  intro S
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hS_int : Integrable (S T) P :=
    integrable_sdeJumpStock hH s₀ r σ ε hW hWH hN hJ_ind hJ_id hJ_int hind_BM hind_NJ hind_split
  have hput_int : Integrable (fun ω ↦ max (K - S T ω) 0) P :=
    ((integrable_const K).sub hS_int).pos_part
  exact discountedBidPrice_zero_eq_discountedAskPrice_zero P r T hput_int

end SDEJumpBidAsk

end Papers.arxiv_2406_16373
