module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Ravi Kant, Yan Chen, Brendan
   Kitts, San Gultekin, Aaron Flores, Jose Blanchet, "Double Distributionally Robust Bid Shading
   for First Price Auctions", arXiv:2410.14864 (v1), https://arxiv.org/abs/2410.14864. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.EventProjection
public import PaperLib.Probability.Cdf.LogConcave

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double Distributionally Robust Bid Shading: Problem Formulation

This module formalizes the two-ambiguity-set Kullback–Leibler distributionally robust bid
shading (DRBS) formulation for first-price auctions:

* Scaled Bernoulli click-based valuation distributions $V = a \cdot \mathrm{Ber}(p)$ and
  Kullback–Leibler divergence balls $\mathcal{P}(\delta_V)$ and $\mathcal{Q}(\delta_X)$ centered
  at the estimated valuation law $\bar{P}$ and minimum-winning-price law $\bar{Q}$.
* The non-robust baseline expected surplus $(v - b)\,\mathrm{cdf}\ \bar{Q}\ b$, its first-order
  shading ratio `baselineShadeRatio`, and its unique global maximizer `baselineOptimalBid` under
  log-concavity of $\mathrm{cdf}\ \bar{Q}$.
* The joint product-measure expected surplus $\mathbb{E}_{P \otimes Q}[(V - b)\mathbf{1}_{X \le b}]$
  and its Fubini product factorization $(\mathbb{E}_P[V] - b)\,\mathrm{cdf}\ Q\ b$.
* The binary KL valuation rate function $r(p)$, worst-case click probability $\tilde{p}$, and
  worst-case expected value
  $\bar{v} = a\tilde{p} = \min_{P \in \mathcal{P}(\delta_V)} \mathbb{E}_P[V]$.
* Reduction of the inner adversarial minimization in the max-min DRBS objective to
  $(\bar{v} - b)\,\mathrm{binaryKLMin}\ (\mathrm{cdf}\ \bar{Q}\ b)\ \delta_X$ for
  $b \in [0, \bar{v}]$, together with the non-positivity upper bound on $(\bar{v}, \infty)$.

## Main declarations

* `Papers.«arxiv-2410.14864».scaledBernoulliLaw`, `Papers.«arxiv-2410.14864».klBall`:
  scaled Bernoulli valuation measures and Kullback–Leibler ambiguity sets.
* `Papers.«arxiv-2410.14864».baselineShadeRatio`, `Papers.«arxiv-2410.14864».baselineOptimalBid`,
  `Papers.«arxiv-2410.14864».baselineSurplus`, `Papers.«arxiv-2410.14864».baselineSurplus_isMaxOn`,
  `Papers.«arxiv-2410.14864».jointExpectedSurplus`,
  `Papers.«arxiv-2410.14864».jointExpectedSurplus_prod`: baseline optimal bid shading, baseline and
  joint expected surplus objectives, and product factorization.
* `Papers.«arxiv-2410.14864».valueKLRate`, `Papers.«arxiv-2410.14864».drbsWorstCaseClickProb`,
  `Papers.«arxiv-2410.14864».drbsWorstCaseValue`: binary KL rate function and worst-case valuation.
* `Papers.«arxiv-2410.14864».drbsWorstCaseSurplus`,
  `Papers.«arxiv-2410.14864».drbsWorstCaseSurplus_eq_of_le_vbar`,
  `Papers.«arxiv-2410.14864».drbsWorstCaseSurplus_nonpos_of_vbar_le`: worst-case DRBS expected
  surplus objective and its inner saddle-point reduction.

## Source correspondence

* Section 2.1 (`Problem formulation`) and Section 2.2 (`Computable solution` setup) of
  Qu et al., *Double Distributionally Robust Bid Shading for First Price Auctions*
  (`arXiv:2410.14864v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_14864

/-! ### Scaled Bernoulli valuation laws and Kullback–Leibler balls -/

/-- Scaled Bernoulli valuation distribution $V = a \cdot \mathrm{Ber}(p)$ supported on
$\{0, a\}$. -/
@[expose] def scaledBernoulliLaw (a : ℝ) (p : unitInterval) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure a 0 p

/-- Defining formula for `scaledBernoulliLaw`. -/
theorem scaledBernoulliLaw_def (a : ℝ) (p : unitInterval) :
    scaledBernoulliLaw a p = ProbabilityTheory.bernoulliMeasure a 0 p := rfl

/-- Every scaled Bernoulli valuation law `scaledBernoulliLaw a p` is a probability measure. -/
instance instIsProbabilityMeasureScaledBernoulliLaw (a : ℝ) (p : unitInterval) :
    IsProbabilityMeasure (scaledBernoulliLaw a p) := by
  rw [scaledBernoulliLaw_def]
  infer_instance

/-- Expected value of a scaled Bernoulli random variable $V \sim a \cdot \mathrm{Ber}(p)$. -/
@[simp, grind =]
theorem integral_id_scaledBernoulliLaw (a : ℝ) (p : unitInterval) :
    ∫ x, x ∂(scaledBernoulliLaw a p) = a * (p : ℝ) := by
  rw [scaledBernoulliLaw_def,
    ProbabilityTheory.integral_bernoulliMeasure a 0 p (fun x : ℝ ↦ x)]
  simp [mul_comm]

private lemma integrable_id_scaledBernoulliLaw (a : ℝ) (p : unitInterval) :
    Integrable (fun x : ℝ ↦ x) (scaledBernoulliLaw a p) := by
  rw [scaledBernoulliLaw_def, ProbabilityTheory.bernoulliMeasure_def]
  have ha_int : Integrable (fun x : ℝ ↦ x) (Measure.dirac a) := integrable_dirac eNorm_lt_top
  have h0_int : Integrable (fun x : ℝ ↦ x) (Measure.dirac (0 : ℝ)) := integrable_dirac eNorm_lt_top
  exact (ha_int.smul_measure ENNReal.coe_ne_top).add_measure
    (h0_int.smul_measure ENNReal.coe_ne_top)

/-- Kullback–Leibler divergence ambiguity set
$\{Q \mid D_{\mathrm{KL}}(Q \parallel \bar{Q}) \le \delta\}$ of probability measures centered at
$\bar{Q}$. -/
@[expose] def klBall (Qbar : Measure ℝ) (δ : ℝ) : Set (Measure ℝ) :=
  {Q : Measure ℝ |
    IsProbabilityMeasure Q ∧ InformationTheory.klDiv Q Qbar ≤ ENNReal.ofReal δ}

/-- Defining formula for `klBall`. -/
theorem klBall_def (Qbar : Measure ℝ) (δ : ℝ) :
    klBall Qbar δ =
      {Q : Measure ℝ |
        IsProbabilityMeasure Q ∧ InformationTheory.klDiv Q Qbar ≤ ENNReal.ofReal δ} :=
  rfl

@[simp]
theorem mem_klBall_iff {Qbar Q : Measure ℝ} {δ : ℝ} :
    Q ∈ klBall Qbar δ ↔
      IsProbabilityMeasure Q ∧ InformationTheory.klDiv Q Qbar ≤ ENNReal.ofReal δ :=
  Iff.rfl

/-- Every reference probability measure belongs to its own Kullback–Leibler ball. -/
theorem self_mem_klBall (Qbar : Measure ℝ) [IsProbabilityMeasure Qbar] (δ : ℝ) :
    Qbar ∈ klBall Qbar δ :=
  ⟨inferInstance, by simp⟩

/-- Monotonicity of Kullback–Leibler balls with respect to the radius $\delta$. -/
theorem klBall_mono {Qbar : Measure ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    klBall Qbar δ₁ ⊆ klBall Qbar δ₂ :=
  fun _ hQ ↦ ⟨hQ.1, hQ.2.trans (ENNReal.ofReal_le_ofReal hδ)⟩

/-! ### Baseline bid shading optimality and uniqueness -/

private lemma continuous_cdf_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Continuous (cdf μ) := by
  have : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms μ

private lemma hasDerivAt_cdf_of_gt_of_cdf_lt_one {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hx : cdfPosThreshold μ < x) (hx1 : cdf μ x < 1) :
    HasDerivAt (cdf μ) (f x) x := by
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx hx1
  let f_pos : ℝ → ℝ := fun t ↦ max (f t) 0
  have hμ' : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f_pos t)) := by
    rw [hμ]
    congr 1
    funext t
    rcases le_total (f t) 0 with ht | ht
    · simp [f_pos, max_eq_right ht, ENNReal.ofReal_of_nonpos ht]
    · simp [f_pos, max_eq_left ht]
  have hf_pos_meas : AEMeasurable f_pos := hf_meas.sup aemeasurable_const
  have hf_pos_nn : 0 ≤ᵐ[volume] f_pos := ae_of_all _ fun t ↦ le_max_right _ _
  have hf_pos_cont : ContinuousAt f_pos x :=
    (hf_cont.sup continuousOn_const).continuousAt (Ioi_mem_nhds hx0)
  simpa [f_pos, max_eq_left hfx.le] using
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ' hf_pos_meas hf_pos_nn hf_pos_cont

/-- Baseline shading ratio $L(b) = \frac{\mathrm{cdf}\ \mu\ b}{(\bar{v} - b) f(b)}$ associated with
valuation $\bar{v}$ and bid price $b$. -/
@[expose] def baselineShadeRatio (μ : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) : ℝ :=
  cdf μ b / ((vbar - b) * f b)

/-- Defining formula for `baselineShadeRatio`. -/
theorem baselineShadeRatio_def (μ : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    baselineShadeRatio μ f vbar b = cdf μ b / ((vbar - b) * f b) := rfl

/-- Baseline optimal bid
$\underline{v} = \sup \{b \in (c, \bar{v}) \mid
\mathrm{baselineShadeRatio}\ \mu\ f\ \bar{v}\ b \le 1\}$. -/
@[expose] def baselineOptimalBid (μ : Measure ℝ) (f : ℝ → ℝ) (vbar : ℝ) : ℝ :=
  sSup {b ∈ Set.Ioo (cdfPosThreshold μ) vbar | baselineShadeRatio μ f vbar b ≤ 1}

/-- Defining formula for `baselineOptimalBid`. -/
theorem baselineOptimalBid_def (μ : Measure ℝ) (f : ℝ → ℝ) (vbar : ℝ) :
    baselineOptimalBid μ f vbar =
      sSup {b ∈ Set.Ioo (cdfPosThreshold μ) vbar | baselineShadeRatio μ f vbar b ≤ 1} := rfl

/-- Evaluating `baselineShadeRatio μ f vbar` at the upper endpoint `vbar` yields `0`. -/
@[simp, grind =]
theorem baselineShadeRatio_self (μ : Measure ℝ) (f : ℝ → ℝ) (vbar : ℝ) :
    baselineShadeRatio μ f vbar vbar = 0 := by
  rw [baselineShadeRatio_def, sub_self, zero_mul, div_zero]

/-- When `vbar ≤ cdfPosThreshold μ`, the feasible bid set is empty and
`baselineOptimalBid μ f vbar = 0`. -/
@[simp, grind =]
theorem baselineOptimalBid_of_le {μ : Measure ℝ} {f : ℝ → ℝ} {vbar : ℝ}
    (hv : vbar ≤ cdfPosThreshold μ) : baselineOptimalBid μ f vbar = 0 := by
  rw [baselineOptimalBid_def]
  have hempty :
      {b ∈ Set.Ioo (cdfPosThreshold μ) vbar | baselineShadeRatio μ f vbar b ≤ 1} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hb
    exact absurd (hb.1.trans hb.2) hv.not_gt
  rw [hempty, Real.sSup_empty]

/-- On $(c, \bar{v})$, `baselineShadeRatio μ f vbar` is strictly increasing. -/
theorem strictMonoOn_baselineShadeRatio {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hF_lt : cdf μ vbar < 1) :
    StrictMonoOn (baselineShadeRatio μ f vbar) (Set.Ioo (cdfPosThreshold μ) vbar) := by
  intro x hx y hy hxy
  have hx1 : cdf μ x < 1 := (monotone_cdf μ hx.2.le).trans_lt hF_lt
  have hy1 : cdf μ y < 1 := (monotone_cdf μ hy.2.le).trans_lt hF_lt
  have hFx : 0 < cdf μ x := cdf_pos_of_gt_cdfPosThreshold hx.1
  have hFy : 0 < cdf μ y := cdf_pos_of_gt_cdfPosThreshold hy.1
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx1
  have hfy : 0 < f y := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hy.1 hy1
  have hanti : f y / cdf μ y ≤ f x / cdf μ x :=
    antitoneOn_pdf_div_cdf_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0
      ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy.le
  have hden_lt : (vbar - y) * (f y / cdf μ y) < (vbar - x) * (f x / cdf μ x) := by
    have h2 : vbar - y < vbar - x := by linarith
    have h3 : 0 < f y / cdf μ y := div_pos hfy hFy
    exact (mul_lt_mul_of_pos_right h2 h3).trans_le
      (mul_le_mul_of_nonneg_left hanti (sub_pos.mpr hx.2).le)
  have heq : ∀ b, cdf μ b ≠ 0 →
      baselineShadeRatio μ f vbar b = ((vbar - b) * (f b / cdf μ b))⁻¹ := by
    intro b hb
    rw [baselineShadeRatio_def]
    field_simp [hb]
  rw [heq x hFx.ne', heq y hFy.ne']
  exact inv_strictAnti₀ (mul_pos (sub_pos.mpr hy.2) (div_pos hfy hFy)) hden_lt

/-- On $(c, \bar{v})$, `baselineShadeRatio μ f vbar` is continuous. -/
theorem continuousOn_baselineShadeRatio {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hF_lt : cdf μ vbar < 1) :
    ContinuousOn (baselineShadeRatio μ f vbar) (Set.Ioo (cdfPosThreshold μ) vbar) := by
  have hsub : Set.Ioo (cdfPosThreshold μ) vbar ⊆ Set.Ioi 0 :=
    fun b hb ↦ (cdfPosThreshold_nonneg hF0).trans_lt hb.1
  have hcont_num : ContinuousOn (cdf μ) (Set.Ioo (cdfPosThreshold μ) vbar) :=
    (continuous_cdf_of_eq_withDensity hμ).continuousOn
  have hcont_den : ContinuousOn (fun b ↦ (vbar - b) * f b) (Set.Ioo (cdfPosThreshold μ) vbar) :=
    (continuousOn_const.sub continuousOn_id).mul (hf_cont.mono hsub)
  refine hcont_num.div hcont_den fun b hb ↦ ?_
  have hb1 : cdf μ b < 1 := (monotone_cdf μ hb.2.le).trans_lt hF_lt
  have hfb : 0 < f b := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hb.1 hb1
  exact mul_ne_zero (sub_pos.mpr hb.2).ne' hfb.ne'

/-- As $b \to c^+$ from the right of $c = \mathrm{cdfPosThreshold}\ \mu$,
`baselineShadeRatio μ f vbar b` converges to $0$. -/
theorem tendsto_baselineShadeRatio_nhdsGT {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    Filter.Tendsto (baselineShadeRatio μ f vbar) (𝓝[>] (cdfPosThreshold μ)) (𝓝 0) := by
  set c := cdfPosThreshold μ
  have hcv : c < vbar := cdfPosThreshold_lt hμ hF0 hF_pos
  have h1 : Tendsto (fun b ↦ (vbar - b)⁻¹) (𝓝[>] c) (𝓝 (vbar - c)⁻¹) :=
    ((continuousAt_const.sub continuousAt_id).inv₀
      (sub_pos.mpr hcv).ne').tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun b ↦ (f b / cdf μ b)⁻¹) (𝓝[>] c) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pdf_div_cdf_nhdsGT hμ hf_meas hf_cont hF_lc hF0)
  have hmul : Tendsto (fun b ↦ (vbar - b)⁻¹ * (f b / cdf μ b)⁻¹) (𝓝[>] c) (𝓝 0) := by
    simpa only [mul_zero] using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hcv] with b hb
  have hb1 : cdf μ b < 1 := (monotone_cdf μ hb.2.le).trans_lt hF_lt
  have hFb : 0 < cdf μ b := cdf_pos_of_gt_cdfPosThreshold hb.1
  have hfb : 0 < f b := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hb.1 hb1
  rw [baselineShadeRatio_def]
  field_simp [sub_pos.mpr hb.2 |>.ne', hFb.ne', hfb.ne']

/-- As $b \to \bar{v}^-$ from the left of $\bar{v}$, `baselineShadeRatio μ f vbar b` diverges to
$+\infty$. -/
theorem tendsto_baselineShadeRatio_nhdsLT {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    Filter.Tendsto (baselineShadeRatio μ f vbar) (𝓝[<] vbar) Filter.atTop := by
  have hcv : cdfPosThreshold μ < vbar := cdfPosThreshold_lt hμ hF0 hF_pos
  have hfv : 0 < f vbar := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hcv hF_lt
  have hcont_f : ContinuousAt f vbar := hf_cont.continuousAt (Ioi_mem_nhds hvbar)
  have hcont_F : ContinuousAt (cdf μ) vbar := (continuous_cdf_of_eq_withDensity hμ).continuousAt
  have h1 : Tendsto (fun b ↦ cdf μ b / f b) (𝓝[<] vbar) (𝓝 (cdf μ vbar / f vbar)) :=
    (hcont_F.div hcont_f hfv.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun b ↦ vbar - b) (𝓝[<] vbar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun b hb ↦ sub_pos.mpr hb⟩
    have h : Tendsto (fun b : ℝ ↦ vbar - b) (𝓝[<] vbar) (𝓝 (vbar - vbar)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h
  have h2 : Tendsto (fun b ↦ (vbar - b)⁻¹) (𝓝[<] vbar) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hmul : Tendsto (fun b ↦ (cdf μ b / f b) * (vbar - b)⁻¹) (𝓝[<] vbar) atTop :=
    h1.pos_mul_atTop (div_pos hF_pos hfv) h2
  refine hmul.congr fun b ↦ ?_
  rw [baselineShadeRatio_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc,
    mul_comm (f b)⁻¹]

/-- There exists a unique $b \in (c, \bar{v})$ satisfying `baselineShadeRatio μ f vbar b = 1`. -/
theorem existsUnique_baselineShadeRatio_eq_one {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    ∃! b ∈ Set.Ioo (cdfPosThreshold μ) vbar, baselineShadeRatio μ f vbar b = 1 := by
  set c := cdfPosThreshold μ
  set g := baselineShadeRatio μ f vbar
  have hcv : c < vbar := cdfPosThreshold_lt hμ hF0 hF_pos
  have hmono := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hF_lt
  have hcont := continuousOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hF_lt
  have hgt := tendsto_baselineShadeRatio_nhdsGT hμ hf_meas hf_cont hF_lc hF0 hF_pos hF_lt
  have hlt := tendsto_baselineShadeRatio_nhdsLT hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  obtain ⟨b₁, hb₁_lt, hb₁_mem⟩ :=
    ((hgt.eventually (eventually_lt_nhds zero_lt_one)).and (Ioo_mem_nhdsGT hcv)).exists
  obtain ⟨b₂, hb₂_gt, hb₂_mem⟩ :=
    ((hlt.eventually (eventually_gt_atTop 1)).and (Ioo_mem_nhdsLT hcv)).exists
  have hb₁₂ : b₁ ≤ b₂ := by
    by_contra! h21
    have hlt' := hmono hb₂_mem hb₁_mem h21
    linarith
  have hsub : Set.Icc b₁ b₂ ⊆ Set.Ioo c vbar :=
    fun b hb ↦ ⟨hb₁_mem.1.trans_le hb.1, hb.2.trans_lt hb₂_mem.2⟩
  obtain ⟨b, hb_icc, hgb⟩ := intermediate_value_Icc hb₁₂ (hcont.mono hsub) ⟨hb₁_lt.le, hb₂_gt.le⟩
  refine ⟨b, ⟨hsub hb_icc, hgb⟩, fun b' ⟨hb'_mem, hgb'⟩ ↦ ?_⟩
  exact hmono.injOn hb'_mem (hsub hb_icc) (hgb'.trans hgb.symm)

private lemma baselineOptimalBid_eq_of_mem_Ioo_of_eq_one {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar b₀ : ℝ} (hF_lt : cdf μ vbar < 1)
    (hb₀_mem : b₀ ∈ Set.Ioo (cdfPosThreshold μ) vbar)
    (hb₀_eq : baselineShadeRatio μ f vbar b₀ = 1) :
    baselineOptimalBid μ f vbar = b₀ := by
  have hmono := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hF_lt
  rw [baselineOptimalBid_def]
  have hub : ∀ b ∈ {b ∈ Set.Ioo (cdfPosThreshold μ) vbar | baselineShadeRatio μ f vbar b ≤ 1},
      b ≤ b₀ := by
    intro b hb
    by_contra! hlt
    have hgt := hmono hb₀_mem hb.1 hlt
    linarith [hb.2]
  exact le_antisymm (csSup_le ⟨b₀, hb₀_mem, hb₀_eq.le⟩ hub)
    (le_csSup ⟨b₀, hub⟩ ⟨hb₀_mem, hb₀_eq.le⟩)

/-- The optimal bid `baselineOptimalBid μ f vbar` lies strictly inside $(c, \bar{v})$. -/
theorem baselineOptimalBid_mem_Ioo {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    baselineOptimalBid μ f vbar ∈ Set.Ioo (cdfPosThreshold μ) vbar := by
  obtain ⟨b₀, ⟨hb₀_mem, hb₀_eq⟩, _⟩ :=
    existsUnique_baselineShadeRatio_eq_one hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  rwa [baselineOptimalBid_eq_of_mem_Ioo_of_eq_one hμ hf_meas hf_cont hF_lc hF0 hF_lt
    hb₀_mem hb₀_eq]

/-- At the optimal bid $b_* = \mathrm{baselineOptimalBid}\ \mu\ f\ \bar{v}$, the baseline shading
ratio equals $1$. -/
theorem baselineShadeRatio_baselineOptimalBid {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    baselineShadeRatio μ f vbar (baselineOptimalBid μ f vbar) = 1 := by
  obtain ⟨b₀, ⟨hb₀_mem, hb₀_eq⟩, _⟩ :=
    existsUnique_baselineShadeRatio_eq_one hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  rwa [baselineOptimalBid_eq_of_mem_Ioo_of_eq_one hμ hf_meas hf_cont hF_lc hF0 hF_lt
    hb₀_mem hb₀_eq]

/-- First-order optimality equation at $b_* = \mathrm{baselineOptimalBid}\ \mu\ f\ \bar{v}$:
$\mathrm{cdf}\ \mu\ b_* = (\bar{v} - b_*) f(b_*)$. -/
theorem cdf_baselineOptimalBid_eq {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    cdf μ (baselineOptimalBid μ f vbar) =
      (vbar - baselineOptimalBid μ f vbar) * f (baselineOptimalBid μ f vbar) := by
  have hb_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hrat := baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hb1 : cdf μ (baselineOptimalBid μ f vbar) < 1 :=
    (monotone_cdf μ hb_mem.2.le).trans_lt hF_lt
  have hfb : 0 < f (baselineOptimalBid μ f vbar) :=
    pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hb_mem.1 hb1
  have hden : (vbar - baselineOptimalBid μ f vbar) * f (baselineOptimalBid μ f vbar) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hb_mem.2).ne' hfb.ne'
  rw [baselineShadeRatio_def, div_eq_one_iff_eq hden] at hrat
  exact hrat

private lemma baselineObjective_lt_of_ne {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1)
    {b : ℝ} (hbb : b ≠ baselineOptimalBid μ f vbar) :
    (vbar - b) * cdf μ b <
      (vbar - baselineOptimalBid μ f vbar) * cdf μ (baselineOptimalBid μ f vbar) := by
  set c := cdfPosThreshold μ
  set b_star := baselineOptimalBid μ f vbar
  set obj : ℝ → ℝ := fun x ↦ (vbar - x) * cdf μ x
  have hb_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hrat_eq :=
    baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hmono_rat := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hF_lt
  have hobj_pos : 0 < obj b_star :=
    mul_pos (sub_pos.mpr hb_mem.2) (cdf_pos_of_gt_cdfPosThreshold hb_mem.1)
  have hcont_obj : Continuous obj :=
    (continuous_const.sub continuous_id).mul (continuous_cdf_of_eq_withDensity hμ)
  have hderiv_obj : ∀ x ∈ Set.Ioo c vbar,
      HasDerivAt obj ((vbar - x) * f x * (1 - baselineShadeRatio μ f vbar x)) x := by
    intro x hx
    have hx1 : cdf μ x < 1 := (monotone_cdf μ hx.2.le).trans_lt hF_lt
    have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx1
    have hdF := hasDerivAt_cdf_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx1
    have hd_sub : HasDerivAt (fun t : ℝ ↦ vbar - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub vbar
    refine (hd_sub.fun_mul hdF).congr_deriv ?_
    rw [baselineShadeRatio_def]
    have hvx : vbar - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hfx_ne : f x ≠ 0 := hfx.ne'
    field_simp
    ring
  rcases le_or_gt b c with hbc | hcb
  · have hFb0 : cdf μ b = 0 := by
      rcases eq_or_lt_of_le hbc with rfl | hlt
      · exact cdf_cdfPosThreshold_eq_zero hμ hF0
      · exact cdf_eq_zero_of_lt_cdfPosThreshold hF0 hlt
    simpa [obj, hFb0] using hobj_pos
  rcases le_or_gt vbar b with hvb | hbv
  · have hle0 : obj b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvb) (cdf_nonneg μ b)
    exact hle0.trans_lt hobj_pos
  rcases lt_or_gt_of_ne hbb with hlt | hgt
  · have hstrict : StrictMonoOn obj (Set.Icc c b_star) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c b_star)
        (f' := fun x ↦ (vbar - x) * f x * (1 - baselineShadeRatio μ f vbar x))
        hcont_obj.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hderiv_obj x ⟨hx.1, hx.2.trans hb_mem.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have hx_mem : x ∈ Set.Ioo c vbar := ⟨hx.1, hx.2.trans hb_mem.2⟩
        have hx1 : cdf μ x < 1 := (monotone_cdf μ hx_mem.2.le).trans_lt hF_lt
        have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx1
        have hrat_lt : baselineShadeRatio μ f vbar x < 1 := by
          rw [← hrat_eq]
          exact hmono_rat hx_mem hb_mem hx.2
        exact mul_pos (mul_pos (sub_pos.mpr hx_mem.2) hfx) (sub_pos.mpr hrat_lt)
    exact hstrict ⟨hcb.le, hlt.le⟩ ⟨hb_mem.1.le, le_rfl⟩ hlt
  · have hstrict : StrictAntiOn obj (Set.Icc b_star vbar) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc b_star vbar)
        (f' := fun x ↦ (vbar - x) * f x * (1 - baselineShadeRatio μ f vbar x))
        hcont_obj.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hderiv_obj x ⟨hb_mem.1.trans hx.1, hx.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have hx_mem : x ∈ Set.Ioo c vbar := ⟨hb_mem.1.trans hx.1, hx.2⟩
        have hx1 : cdf μ x < 1 := (monotone_cdf μ hx.2.le).trans_lt hF_lt
        have hfx : 0 < f x :=
          pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx_mem.1 hx1
        have hrat_gt : 1 < baselineShadeRatio μ f vbar x := by
          rw [← hrat_eq]
          exact hmono_rat hb_mem hx_mem hx.1
        exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hx.2) hfx) (sub_neg.mpr hrat_gt)
    exact hstrict ⟨le_rfl, hb_mem.2.le⟩ ⟨hgt.le, hbv.le⟩ hgt

/-- **Global optimality of `baselineOptimalBid`**:
$b_* = \mathrm{baselineOptimalBid}\ \mu\ f\ \bar{v}$ maximizes the expected payoff
$b \mapsto (\bar{v} - b)\,\mathrm{cdf}\ \mu\ b$ over $[0, \infty)$. -/
theorem isMaxOn_baselineObjective {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1) :
    IsMaxOn (fun b ↦ (vbar - b) * cdf μ b) (Set.Ici 0) (baselineOptimalBid μ f vbar) := by
  intro b _
  rcases eq_or_ne b (baselineOptimalBid μ f vbar) with rfl | hne
  · exact le_rfl
  · exact (baselineObjective_lt_of_ne hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hne).le

/-- **Uniqueness of the baseline maximizer**: any maximizer of
$b \mapsto (\bar{v} - b)\,\mathrm{cdf}\ \mu\ b$ over $[0, \infty)$ equals
`baselineOptimalBid μ f vbar`. -/
theorem eq_baselineOptimalBid_of_isMaxOn {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {vbar : ℝ} (hvbar : 0 < vbar) (hF_pos : 0 < cdf μ vbar) (hF_lt : cdf μ vbar < 1)
    {b : ℝ} (hmax : IsMaxOn (fun x ↦ (vbar - x) * cdf μ x) (Set.Ici 0) b) :
    b = baselineOptimalBid μ f vbar := by
  by_contra hne
  have hb_star_mem : baselineOptimalBid μ f vbar ∈ Set.Ici 0 :=
    (cdfPosThreshold_nonneg hF0).trans
      (baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt).1.le
  exact (baselineObjective_lt_of_ne hμ hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hne).not_ge
    (hmax hb_star_mem)

/-- **Strict monotonicity of baseline optimal bids**:
$\bar{v} \mapsto \mathrm{baselineOptimalBid}\ \mu\ f\ \bar{v}$ is strictly increasing on
$\{\bar{v} > 0 \mid 0 < \mathrm{cdf}\ \mu\ \bar{v} < 1\}$. -/
theorem strictMonoOn_baselineOptimalBid {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0) :
    StrictMonoOn (baselineOptimalBid μ f)
      {vbar : ℝ | 0 < vbar ∧ 0 < cdf μ vbar ∧ cdf μ vbar < 1} := by
  rintro v₁ ⟨hv₁, hF₁_pos, hF₁_lt⟩ v₂ ⟨hv₂, hF₂_pos, hF₂_lt⟩ hv₁₂
  set c := cdfPosThreshold μ
  set b₁ := baselineOptimalBid μ f v₁
  set b₂ := baselineOptimalBid μ f v₂
  have hb₁_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hv₁ hF₁_pos hF₁_lt
  have hb₂_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hv₂ hF₂_pos hF₂_lt
  have hrat₁ :=
    baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 hv₁ hF₁_pos hF₁_lt
  have hrat₂ :=
    baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 hv₂ hF₂_pos hF₂_lt
  have hmono₂ := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hF₂_lt
  have hb₁_mem₂ : b₁ ∈ Set.Ioo c v₂ := ⟨hb₁_mem.1, hb₁_mem.2.trans hv₁₂⟩
  have hb₁_lt1 : cdf μ b₁ < 1 := (monotone_cdf μ hb₁_mem.2.le).trans_lt hF₁_lt
  have hFb₁ : 0 < cdf μ b₁ := cdf_pos_of_gt_cdfPosThreshold hb₁_mem.1
  have hfb₁ : 0 < f b₁ := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hb₁_mem.1 hb₁_lt1
  have hrat_lt : baselineShadeRatio μ f v₂ b₁ < baselineShadeRatio μ f v₂ b₂ := by
    rw [hrat₂, ← hrat₁, baselineShadeRatio_def, baselineShadeRatio_def]
    refine div_lt_div_of_pos_left hFb₁ (mul_pos (sub_pos.mpr hb₁_mem.2) hfb₁) ?_
    exact mul_lt_mul_of_pos_right (by linarith) hfb₁
  by_contra! hle
  rcases eq_or_lt_of_le hle with h_eq | h_lt
  · rw [h_eq] at hrat_lt
    exact lt_irrefl _ hrat_lt
  · exact hrat_lt.not_gt (hmono₂ hb₂_mem hb₁_mem₂ h_lt)

/-- **Left-continuity of baseline optimal bids**: as $\bar{v} \to a^-$ from the left,
$\mathrm{baselineOptimalBid}\ \mu\ f\ \bar{v}$ converges to
$\mathrm{baselineOptimalBid}\ \mu\ f\ a$. -/
theorem tendsto_baselineOptimalBid_nhdsLT {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {a : ℝ} (ha : 0 < a) (hFa_pos : 0 < cdf μ a) (hFa_lt : cdf μ a < 1) :
    Filter.Tendsto (baselineOptimalBid μ f) (𝓝[<] a) (𝓝 (baselineOptimalBid μ f a)) := by
  set c := cdfPosThreshold μ
  set bₐ := baselineOptimalBid μ f a
  have hca : c < a := cdfPosThreshold_lt hμ hF0 hFa_pos
  have hba_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 ha hFa_pos hFa_lt
  have hrat_a :=
    baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 ha hFa_pos hFa_lt
  have hmono_a := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hFa_lt
  have hmono_bid := strictMonoOn_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set b₁ := max (bₐ - ε / 2) ((c + bₐ) / 2)
  have hcb₁ : c < b₁ := lt_max_of_lt_right (by linarith [hba_mem.1])
  have hb₁a : b₁ < bₐ := max_lt (by linarith) (by linarith [hba_mem.1])
  have hb₁_mem : b₁ ∈ Set.Ioo c a := ⟨hcb₁, hb₁a.trans hba_mem.2⟩
  have hb₁_lt1 : cdf μ b₁ < 1 := (monotone_cdf μ hb₁_mem.2.le).trans_lt hFa_lt
  have hfb₁ : 0 < f b₁ := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hcb₁ hb₁_lt1
  have hrat_lt : baselineShadeRatio μ f a b₁ < 1 := by
    rw [← hrat_a]
    exact hmono_a hb₁_mem hba_mem hb₁a
  have hcont_v : ContinuousAt (fun v ↦ cdf μ b₁ / ((v - b₁) * f b₁)) a := by
    refine ContinuousAt.div continuousAt_const
      ((continuousAt_id.sub continuousAt_const).mul continuousAt_const) ?_
    exact mul_ne_zero (sub_pos.mpr hb₁_mem.2).ne' hfb₁.ne'
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_v (1 - baselineShadeRatio μ f a b₁)
    (sub_pos.mpr hrat_lt)
  set v₀ := max (max bₐ (max c 0)) (a - δ₁)
  have hv₀a : v₀ < a := max_lt (max_lt hba_mem.2 (max_lt hca ha)) (by linarith)
  refine ⟨a - v₀, sub_pos.mpr hv₀a, fun v hv_lt hv_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt)] at hv_dist
  have hv₀v : v₀ < v := by linarith
  have hv_pos : 0 < v := ((le_max_right c 0).trans (le_max_right bₐ _)).trans_lt
    ((le_max_left _ (a - δ₁)).trans_lt hv₀v)
  have hcv : c < v := ((le_max_left c 0).trans (le_max_right bₐ _)).trans_lt
    ((le_max_left _ (a - δ₁)).trans_lt hv₀v)
  have hFv_pos : 0 < cdf μ v := cdf_pos_of_gt_cdfPosThreshold hcv
  have hFv_lt : cdf μ v < 1 := (monotone_cdf μ hv_lt.le).trans_lt hFa_lt
  have hbid_lt : baselineOptimalBid μ f v < bₐ :=
    hmono_bid ⟨hv_pos, hFv_pos, hFv_lt⟩ ⟨ha, hFa_pos, hFa_lt⟩ hv_lt
  have hv_dist₁ : dist v a < δ₁ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt)]
    linarith [(le_max_right (max bₐ (max c 0)) (a - δ₁)).trans_lt hv₀v]
  have hrat_v_lt : baselineShadeRatio μ f v b₁ < 1 := by
    have hlt := (abs_lt.mp (Real.dist_eq _ _ ▸ hball hv_dist₁)).2
    rw [baselineShadeRatio_def]
    linarith [baselineShadeRatio_def μ f a b₁]
  have hrat_v_eq :=
    baselineShadeRatio_baselineOptimalBid hμ hf_meas hf_cont hF_lc hF0 hv_pos hFv_pos hFv_lt
  have hbv_mem := baselineOptimalBid_mem_Ioo hμ hf_meas hf_cont hF_lc hF0 hv_pos hFv_pos hFv_lt
  have hmono_v := strictMonoOn_baselineShadeRatio hμ hf_meas hf_cont hF_lc hF0 hFv_lt
  have hb₁_mem_v : b₁ ∈ Set.Ioo c v :=
    ⟨hcb₁, hb₁a.trans (((le_max_left bₐ (max c 0)).trans (le_max_left _ (a - δ₁))).trans_lt hv₀v)⟩
  have hb₁_lt_bid : b₁ < baselineOptimalBid μ f v := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [← h_eq, hrat_v_eq] at hrat_v_lt
      exact lt_irrefl _ hrat_v_lt
    · have hgt := hmono_v hbv_mem hb₁_mem_v h_lt
      linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hε_lt : bₐ - ε < b₁ := (by linarith : bₐ - ε < bₐ - ε / 2).trans_le (le_max_left _ _)
  linarith

/-! ### Baseline and joint expected surplus objectives -/

/-- Non-robust baseline expected surplus $(v - b)\,\mathrm{cdf}\ \bar{Q}\ b$ as a function of
bid price $b$. -/
@[expose] def baselineSurplus (Qbar : Measure ℝ) (v b : ℝ) : ℝ :=
  (v - b) * cdf Qbar b

/-- Defining formula for `baselineSurplus`. -/
theorem baselineSurplus_def (Qbar : Measure ℝ) (v b : ℝ) :
    baselineSurplus Qbar v b = (v - b) * cdf Qbar b := rfl

/-- Global optimality of `baselineOptimalBid` for the baseline surplus objective on
$[0, \infty)$. -/
theorem baselineSurplus_isMaxOn {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v : ℝ} (hv : 0 < v)
    (hF_pos : 0 < cdf Qbar v) (hF_lt : cdf Qbar v < 1) :
    IsMaxOn (baselineSurplus Qbar v) (Set.Ici 0) (baselineOptimalBid Qbar f v) := by
  change IsMaxOn (fun b ↦ (v - b) * cdf Qbar b) (Set.Ici 0) (baselineOptimalBid Qbar f v)
  exact isMaxOn_baselineObjective hQbar hf_meas hf_cont hF_lc hF0 hv hF_pos hF_lt

/-- Uniqueness of the baseline optimal bid over $[0, \infty)$. -/
theorem eq_baselineOptimalBid_of_isMaxOn_surplus {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v : ℝ} (hv : 0 < v)
    (hF_pos : 0 < cdf Qbar v) (hF_lt : cdf Qbar v < 1)
    {b : ℝ} (hmax : IsMaxOn (baselineSurplus Qbar v) (Set.Ici 0) b) :
    b = baselineOptimalBid Qbar f v := by
  change IsMaxOn (fun x ↦ (v - x) * cdf Qbar x) (Set.Ici 0) b at hmax
  exact eq_baselineOptimalBid_of_isMaxOn hQbar hf_meas hf_cont hF_lc hF0 hv hF_pos hF_lt hmax

/-- Joint expected auction surplus $\mathbb{E}_{P \otimes Q}[(V - b)\mathbf{1}_{X \le b}]$ under
independent valuation distribution $P$ and competitor minimum-winning-price distribution $Q$. -/
@[expose] def jointExpectedSurplus (P Q : Measure ℝ) (b : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, (x.1 - b) * (if x.2 ≤ b then 1 else 0) ∂(P.prod Q)

/-- Defining formula for `jointExpectedSurplus`. -/
theorem jointExpectedSurplus_def (P Q : Measure ℝ) (b : ℝ) :
    jointExpectedSurplus P Q b =
      ∫ x : ℝ × ℝ, (x.1 - b) * (if x.2 ≤ b then 1 else 0) ∂(P.prod Q) := rfl

/-- Product factorization of `jointExpectedSurplus`: when $V \sim P$ and $X \sim Q$ are
independent with $\mathbb{E}_P[\lvert V\rvert] < \infty$,
$\mathbb{E}_{P \otimes Q}[(V - b)\mathbf{1}_{X \le b}] = (\mathbb{E}_P[V] - b)\,\mathrm{cdf}\ Q\ b$.
-/
theorem jointExpectedSurplus_prod (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable (fun v : ℝ ↦ v) P) (b : ℝ) :
    jointExpectedSurplus P Q b = ((∫ v, v ∂P) - b) * cdf Q b := by
  rw [jointExpectedSurplus_def,
    MeasureTheory.integral_prod_mul (f := fun v ↦ v - b)
      (g := fun x ↦ if x ≤ b then (1 : ℝ) else 0)]
  have h1 : ∫ v, (v - b) ∂P = (∫ v, v ∂P) - b := by
    rw [integral_sub hP (integrable_const b), integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 : ∫ x, (if x ≤ b then (1 : ℝ) else 0) ∂Q = cdf Q b := by
    have hind : (fun x : ℝ ↦ if x ≤ b then (1 : ℝ) else 0) =
        (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp [Set.indicator_apply]
    rw [hind, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      cdf_eq_real Q b]
  rw [h1, h2]

/-! ### Valuation KL rate function and worst-case expected value -/

/-- Binary Kullback–Leibler divergence rate function
$r(p) = p \log(p / \bar{p}) + (1 - p) \log((1 - p) / (1 - \bar{p}))$ relative to click
probability $\bar{p}$. -/
@[expose] def valueKLRate (pbar p : ℝ) : ℝ :=
  p * Real.log (p / pbar) + (1 - p) * Real.log ((1 - p) / (1 - pbar))

/-- Defining formula for `valueKLRate`. -/
theorem valueKLRate_def (pbar p : ℝ) :
    valueKLRate pbar p = p * Real.log (p / pbar) + (1 - p) * Real.log ((1 - p) / (1 - pbar)) := rfl

@[simp, grind =]
theorem valueKLRate_zero (pbar : ℝ) : valueKLRate pbar 0 = -Real.log (1 - pbar) := by
  simp [valueKLRate]

@[simp]
theorem valueKLRate_self {pbar : ℝ} (hp0 : pbar ≠ 0) (hp1 : 1 - pbar ≠ 0) :
    valueKLRate pbar pbar = 0 := by
  simp [valueKLRate, div_self hp0, div_self hp1]

private lemma valueKLRate_eq_expanded {pbar p : ℝ} (hpbar0 : 0 < pbar) (hpbar1 : pbar < 1)
    (hp : p ≤ pbar) :
    valueKLRate pbar p =
      p * Real.log p + (1 - p) * Real.log (1 - p) -
        p * Real.log pbar - (1 - p) * Real.log (1 - pbar) := by
  have h1p : 1 - p ≠ 0 := by linarith
  have h1pbar : 1 - pbar ≠ 0 := by linarith
  rw [valueKLRate, Real.log_div h1p h1pbar]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Real.log_div hp0 hpbar0.ne']
    ring

private lemma valueKLRate_eq_binaryKL {pbar p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpbar0 : 0 < pbar) (hpbar1 : pbar < 1) :
    ENNReal.ofReal (valueKLRate pbar p) =
      InformationTheory.binaryKL ⟨p, hp⟩ ⟨pbar, hpbar0.le, hpbar1.le⟩ := by
  let pbar_u : unitInterval := ⟨pbar, hpbar0.le, hpbar1.le⟩
  rcases hp.1.eq_or_lt with rfl | hp0
  · rw [valueKLRate_zero, show (⟨0, hp⟩ : unitInterval) = 0 from rfl,
      InformationTheory.binaryKL_zero_left hpbar1]
  · rcases hp.2.eq_or_lt with rfl | hp1
    · simp only [valueKLRate, sub_self, zero_mul, add_zero]
      rw [show (⟨1, hp⟩ : unitInterval) = 1 from rfl, InformationTheory.binaryKL_one_left hpbar0,
        one_mul, one_div, Real.log_inv]
    · exact (@InformationTheory.binaryKL_of_pos_of_lt_one ⟨p, hp⟩ pbar_u hpbar0 hpbar1).symm

/-- Strict antimonotonicity of `valueKLRate pbar` on $[0, \bar{p}]$ for $0 < \bar{p} < 1$. -/
theorem strictAntiOn_valueKLRate {pbar : ℝ} (hpbar0 : 0 < pbar) (hpbar1 : pbar < 1) :
    StrictAntiOn (valueKLRate pbar) (Set.Icc 0 pbar) := by
  have hcont : ContinuousOn (valueKLRate pbar) (Set.Icc 0 pbar) := by
    refine (by fun_prop : Continuous fun p : ℝ ↦
      p * Real.log p + (1 - p) * Real.log (1 - p) -
        p * Real.log pbar - (1 - p) * Real.log (1 - pbar)).continuousOn.congr ?_
    intro p hp
    exact valueKLRate_eq_expanded hpbar0 hpbar1 hp.2
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 pbar) hcont fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp1 : p < 1 := hp.2.trans hpbar1
  have heq : (fun q ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
      q * Real.log pbar - (1 - q) * Real.log (1 - pbar)) =ᶠ[𝓝 p] valueKLRate pbar := by
    filter_upwards [Iio_mem_nhds hp.2] with q hq
    exact (valueKLRate_eq_expanded hpbar0 hpbar1 hq.le).symm
  have d1 := Real.hasDerivAt_mul_log hp.1.ne'
  have d2 := (Real.hasDerivAt_mul_log (sub_pos.mpr hp1).ne').comp p ((hasDerivAt_id p).const_sub 1)
  have d3 := (hasDerivAt_id p).mul_const (Real.log pbar)
  have d4 := ((hasDerivAt_id p).const_sub 1).mul_const (Real.log (1 - pbar))
  have hd_exp : HasDerivAt
      (fun q ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
        q * Real.log pbar - (1 - q) * Real.log (1 - pbar))
      (Real.log p - Real.log (1 - p) - Real.log pbar + Real.log (1 - pbar)) p := by
    have hsum := ((d1.add d2).sub d3).sub d4
    have hfun : ((fun x ↦ x * Real.log x) + (fun x ↦ x * Real.log x) ∘ HSub.hSub 1 -
        fun y ↦ id y * Real.log pbar) - (fun y ↦ (1 - id y) * Real.log (1 - pbar)) =
        fun q ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
          q * Real.log pbar - (1 - q) * Real.log (1 - pbar) := by
      ext q
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    rw [hfun] at hsum
    exact hsum.congr_deriv (by ring)
  have hd : HasDerivAt (valueKLRate pbar)
      (Real.log p - Real.log (1 - p) - Real.log pbar + Real.log (1 - pbar)) p :=
    hd_exp.congr_of_eventuallyEq heq.symm
  rw [hd.deriv]
  have hlog1 : Real.log p < Real.log pbar := Real.log_lt_log hp.1 hp.2
  have hlog2 : Real.log (1 - pbar) < Real.log (1 - p) :=
    Real.log_lt_log (sub_pos.mpr hpbar1) (sub_lt_sub_left hp.2 1)
  linarith

/-- Worst-case click probability $\tilde{p} = \mathrm{binaryKLMin}\ \bar{p}\ \delta_V$ over the
valuation Kullback–Leibler ball. -/
@[expose] def drbsWorstCaseClickProb (pbar deltaV : ℝ) : ℝ :=
  InformationTheory.binaryKLMin pbar deltaV

/-- Defining formula for `drbsWorstCaseClickProb`. -/
theorem drbsWorstCaseClickProb_def (pbar deltaV : ℝ) :
    drbsWorstCaseClickProb pbar deltaV = InformationTheory.binaryKLMin pbar deltaV := rfl

/-- Nonnegativity of `drbsWorstCaseClickProb pbar deltaV`. -/
theorem drbsWorstCaseClickProb_nonneg (pbar deltaV : ℝ) :
    0 ≤ drbsWorstCaseClickProb pbar deltaV :=
  InformationTheory.binaryKLMin_nonneg pbar deltaV

/-- Upper bound `drbsWorstCaseClickProb pbar deltaV ≤ 1`. -/
theorem drbsWorstCaseClickProb_le_one (pbar deltaV : ℝ) :
    drbsWorstCaseClickProb pbar deltaV ≤ 1 :=
  InformationTheory.binaryKLMin_le_one pbar deltaV

/-- For $\bar{p} \in [0, 1]$ and every $\delta_V \in \mathbb{R}$, the worst-case click probability
is at most $\bar{p}$. -/
theorem drbsWorstCaseClickProb_le_self {pbar deltaV : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar ≤ 1) :
    drbsWorstCaseClickProb pbar deltaV ≤ pbar :=
  InformationTheory.binaryKLMin_le_self hp0 hp1

/-- For $\bar{p} \in (0, 1)$ and $\delta_V > 0$, the worst-case click probability is strictly below
$\bar{p}$. -/
theorem drbsWorstCaseClickProb_lt_self {pbar deltaV : ℝ} (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδ : 0 < deltaV) :
    drbsWorstCaseClickProb pbar deltaV < pbar :=
  InformationTheory.binaryKLMin_lt_self hp0 hp1 hδ

/-- For $\bar{p} \in (0, 1)$ and $0 \le \delta_V < -\log(1 - \bar{p})$, the worst-case click
probability is strictly positive. -/
theorem drbsWorstCaseClickProb_pos {pbar deltaV : ℝ} (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδ0 : 0 ≤ deltaV) (hδ1 : deltaV < -Real.log (1 - pbar)) :
    0 < drbsWorstCaseClickProb pbar deltaV :=
  InformationTheory.binaryKLMin_pos hp0 hp1 hδ0 hδ1

@[simp, grind =]
theorem drbsWorstCaseClickProb_zero_right {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar ≤ 1) :
    drbsWorstCaseClickProb pbar 0 = pbar :=
  InformationTheory.binaryKLMin_zero_right hp0 hp1

/-- When $\delta_V \ge -\log(1 - \bar{p})$, the worst-case click probability vanishes. -/
theorem drbsWorstCaseClickProb_eq_zero_of_le {pbar deltaV : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1)
    (hδ : -Real.log (1 - pbar) ≤ deltaV) :
    drbsWorstCaseClickProb pbar deltaV = 0 :=
  InformationTheory.binaryKLMin_eq_zero_of_neg_log_le hp0 hp1 hδ

/-- Rate-equation identity $r(\tilde{p}) = \delta_V$ on $[0, \bar{p}]$ for
$0 \le \delta_V < -\log(1 - \bar{p})$. -/
theorem valueKLRate_drbsWorstCaseClickProb_eq {pbar deltaV : ℝ} (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδ0 : 0 ≤ deltaV) (hδ1 : deltaV < -Real.log (1 - pbar)) :
    valueKLRate pbar (drbsWorstCaseClickProb pbar deltaV) = deltaV := by
  set q := drbsWorstCaseClickProb pbar deltaV
  have hq0 : 0 < q := drbsWorstCaseClickProb_pos hp0 hp1 hδ0 hδ1
  have hqp : q ≤ pbar := drbsWorstCaseClickProb_le_self hp0.le hp1.le
  have hq1 : q ≤ 1 := hqp.trans hp1.le
  have hrate_nonneg : 0 ≤ valueKLRate pbar q := by
    have hanti := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn ⟨hq0.le, hqp⟩ ⟨hp0.le, le_rfl⟩ hqp
    rwa [valueKLRate_self hp0.ne' (sub_pos.mpr hp1).ne'] at hanti
  have hkl : ENNReal.ofReal (valueKLRate pbar q) = ENNReal.ofReal deltaV := by
    rw [valueKLRate_eq_binaryKL ⟨hq0.le, hq1⟩ hp0 hp1]
    exact InformationTheory.binaryKL_binaryKLMin_eq hp0 hp1 hδ0 hδ1
  exact (ENNReal.ofReal_eq_ofReal_iff hrate_nonneg hδ0).mp hkl

/-- Characterization of `drbsWorstCaseClickProb pbar deltaV` as the inverse $r^{-1}(\delta_V)$
on $[0, \bar{p}]$. -/
theorem drbsWorstCaseClickProb_eq_iff_valueKLRate {pbar deltaV p : ℝ} (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδ0 : 0 ≤ deltaV) (hδ1 : deltaV < -Real.log (1 - pbar))
    (hp : p ∈ Set.Icc 0 pbar) :
    drbsWorstCaseClickProb pbar deltaV = p ↔ valueKLRate pbar p = deltaV := by
  have hq_mem : drbsWorstCaseClickProb pbar deltaV ∈ Set.Icc 0 pbar :=
    ⟨drbsWorstCaseClickProb_nonneg pbar deltaV,
      drbsWorstCaseClickProb_le_self hp0.le hp1.le⟩
  have hrate := valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδ0 hδ1
  constructor
  · rintro rfl
    exact hrate
  · intro hp_eq
    exact (strictAntiOn_valueKLRate hp0 hp1).injOn hq_mem hp (hrate.trans hp_eq.symm)

/-- Strict antimonotonicity of $\tilde{p}$ with respect to the valuation KL radius $\delta_V$. -/
theorem strictAntiOn_drbsWorstCaseClickProb_right {pbar : ℝ} (hp0 : 0 < pbar) (hp1 : pbar < 1) :
    StrictAntiOn (drbsWorstCaseClickProb pbar) (Set.Icc 0 (-Real.log (1 - pbar))) :=
  InformationTheory.strictAntiOn_binaryKLMin_right hp0 hp1

/-- Strict monotonicity of $\tilde{p}$ with respect to the estimated click probability $\bar{p}$. -/
theorem strictMonoOn_drbsWorstCaseClickProb_left {deltaV : ℝ} (hδ : 0 < deltaV) :
    StrictMonoOn (fun pbar ↦ drbsWorstCaseClickProb pbar deltaV)
      (Set.Ico (1 - Real.exp (-deltaV)) 1) :=
  InformationTheory.strictMonoOn_binaryKLMin_left hδ

/-- Left-limit $\tilde{p}(\bar{p}) \to 1$ as $\bar{p} \to 1^-$. -/
theorem tendsto_drbsWorstCaseClickProb_nhdsLT_one {deltaV : ℝ} (hδ : 0 ≤ deltaV) :
    Filter.Tendsto (fun pbar ↦ drbsWorstCaseClickProb pbar deltaV) (𝓝[<] 1) (𝓝 1) :=
  InformationTheory.tendsto_binaryKLMin_left_nhdsLT_one hδ

/-- Worst-case expected value $\bar{v} = a \cdot \mathrm{drbsWorstCaseClickProb}\ \bar{p}\ \delta_V$
over the valuation Kullback–Leibler ball. -/
@[expose] def drbsWorstCaseValue (a pbar deltaV : ℝ) : ℝ :=
  a * drbsWorstCaseClickProb pbar deltaV

/-- Defining formula for `drbsWorstCaseValue`. -/
theorem drbsWorstCaseValue_def (a pbar deltaV : ℝ) :
    drbsWorstCaseValue a pbar deltaV = a * drbsWorstCaseClickProb pbar deltaV := rfl

/-- Compatibility with the paper's formula $\bar{v} = (v / \bar{p}) r^{-1}(\delta_V)$ when
$v = a \bar{p}$. -/
theorem drbsWorstCaseValue_eq_mul_div {a pbar deltaV v : ℝ} (hp : pbar ≠ 0) (hv : v = a * pbar) :
    drbsWorstCaseValue a pbar deltaV = (v / pbar) * drbsWorstCaseClickProb pbar deltaV := by
  rw [drbsWorstCaseValue_def, hv, mul_div_cancel_right₀ a hp]

/-- Nonnegativity of `drbsWorstCaseValue a pbar deltaV` when $a \ge 0$. -/
theorem drbsWorstCaseValue_nonneg {a : ℝ} (ha : 0 ≤ a) (pbar deltaV : ℝ) :
    0 ≤ drbsWorstCaseValue a pbar deltaV :=
  mul_nonneg ha (drbsWorstCaseClickProb_nonneg pbar deltaV)

/-- Strict positivity of `drbsWorstCaseValue a pbar deltaV` when $a > 0$, $\bar{p} \in (0, 1)$, and
$0 \le \delta_V < -\log(1 - \bar{p})$. -/
theorem drbsWorstCaseValue_pos {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδ0 : 0 ≤ deltaV) (hδ1 : deltaV < -Real.log (1 - pbar)) :
    0 < drbsWorstCaseValue a pbar deltaV :=
  mul_pos ha (drbsWorstCaseClickProb_pos hp0 hp1 hδ0 hδ1)

/-- For $a \ge 0$, $\bar{p} \in [0, 1]$, and every $\delta_V \in \mathbb{R}$, the worst-case
expected valuation is at most the nominal expected valuation $a \bar{p}$. -/
theorem drbsWorstCaseValue_le_self {a pbar deltaV : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ pbar)
    (hp1 : pbar ≤ 1) :
    drbsWorstCaseValue a pbar deltaV ≤ a * pbar :=
  mul_le_mul_of_nonneg_left (drbsWorstCaseClickProb_le_self hp0 hp1) ha

/-- For $a > 0$, $\bar{p} \in (0, 1)$, and $\delta_V > 0$, the worst-case expected valuation is
strictly below the nominal expected valuation $a \bar{p}$. -/
theorem drbsWorstCaseValue_lt_self {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδ : 0 < deltaV) :
    drbsWorstCaseValue a pbar deltaV < a * pbar :=
  mul_lt_mul_of_pos_left (drbsWorstCaseClickProb_lt_self hp0 hp1 hδ) ha

@[simp, grind =]
theorem drbsWorstCaseValue_zero_right {a pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar ≤ 1) :
    drbsWorstCaseValue a pbar 0 = a * pbar := by
  rw [drbsWorstCaseValue_def, drbsWorstCaseClickProb_zero_right hp0 hp1]

/-- When $\delta_V \ge -\log(1 - \bar{p})$, the worst-case expected valuation vanishes. -/
theorem drbsWorstCaseValue_eq_zero_of_le {a pbar deltaV : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1)
    (hδ : -Real.log (1 - pbar) ≤ deltaV) :
    drbsWorstCaseValue a pbar deltaV = 0 := by
  rw [drbsWorstCaseValue_def, drbsWorstCaseClickProb_eq_zero_of_le hp0 hp1 hδ, mul_zero]

/-- Variational identity $\bar{v} = \inf_{P \in \mathcal{P}(\delta_V)} \mathbb{E}_P[V]$. -/
theorem drbsWorstCaseValue_eq_sInf {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδ : 0 ≤ deltaV) :
    drbsWorstCaseValue a pbar deltaV =
      sInf {u : ℝ | ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp0.le, hp1.le⟩) deltaV,
        u = ∫ x, x ∂P} := by
  have h := InformationTheory.sInf_integral_bernoulliMeasure_klBall ha ⟨pbar, hp0.le, hp1.le⟩ hδ
  rw [drbsWorstCaseValue_def, drbsWorstCaseClickProb_def, ← h]
  congr 1
  ext u
  simp [scaledBernoulliLaw_def, and_assoc]

/-- Existence of a worst-case valuation measure $P_* \in \mathcal{P}(\delta_V)$ attaining
$\mathbb{E}_{P_*}[V] = \bar{v}$. -/
theorem exists_min_expectedValue {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδ : 0 ≤ deltaV) :
    ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp0.le, hp1.le⟩) deltaV,
      Integrable (fun x : ℝ ↦ x) P ∧ ∫ x, x ∂P = drbsWorstCaseValue a pbar deltaV := by
  let p_unit : unitInterval :=
    ⟨drbsWorstCaseClickProb pbar deltaV,
      drbsWorstCaseClickProb_nonneg pbar deltaV,
      drbsWorstCaseClickProb_le_one pbar deltaV⟩
  refine ⟨scaledBernoulliLaw a p_unit, ⟨inferInstance, ?_⟩,
    integrable_id_scaledBernoulliLaw a p_unit, ?_⟩
  · rw [scaledBernoulliLaw_def, scaledBernoulliLaw_def,
      InformationTheory.klDiv_bernoulliMeasure_scaled ha.ne' p_unit ⟨pbar, hp0.le, hp1.le⟩]
    obtain ⟨P, hP, hkl, hint⟩ :=
      InformationTheory.exists_isProbabilityMeasure_min_integral_bernoulliMeasure
        ha ⟨pbar, hp0.le, hp1.le⟩ hδ
    obtain ⟨p', rfl, hp'_kl⟩ :=
      InformationTheory.exists_eq_bernoulliMeasure_of_klDiv_le ha hkl
    have hint' : a * (p' : ℝ) = a * (p_unit : ℝ) := by
      rw [ProbabilityTheory.integral_bernoulliMeasure a 0 p' (fun x : ℝ ↦ x)] at hint
      simpa [p_unit, drbsWorstCaseClickProb_def, mul_comm] using hint
    have hp'_eq : p' = p_unit := Subtype.ext (mul_left_cancel₀ ha.ne' hint')
    rwa [← hp'_eq]
  · rw [integral_id_scaledBernoulliLaw, drbsWorstCaseValue_def]

/-! ### Worst-case DRBS expected surplus objective and inner saddle-point reduction -/

/-- Worst-case expected surplus
$\inf_{P \in \mathcal{P}(\delta_V),\, Q \in \mathcal{Q}(\delta_X)}
\mathbb{E}_{P \otimes Q}[(V - b)\mathbf{1}_{X \le b}]$ in the double Kullback–Leibler
distributionally robust bid shading game. -/
@[expose] def drbsWorstCaseSurplus (Qbar : Measure ℝ) (a pbar deltaV deltaX b : ℝ) : ℝ :=
  sInf {u : ℝ | ∃ hp : pbar ∈ Set.Icc (0 : ℝ) 1,
    ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp⟩) deltaV,
    ∃ Q ∈ klBall Qbar deltaX,
    u = jointExpectedSurplus P Q b}

/-- Defining formula for `drbsWorstCaseSurplus`. -/
theorem drbsWorstCaseSurplus_def (Qbar : Measure ℝ) (a pbar deltaV deltaX b : ℝ) :
    drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b =
      sInf {u : ℝ | ∃ hp : pbar ∈ Set.Icc (0 : ℝ) 1,
        ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp⟩) deltaV,
        ∃ Q ∈ klBall Qbar deltaX,
        u = jointExpectedSurplus P Q b} := rfl

/-- Attainment of the inner saddle point
$(P_*, Q_*) \in \mathcal{P}(\delta_V) \times \mathcal{Q}(\delta_X)$ for $b \in [0, \bar{v}]$. -/
theorem exists_min_jointExpectedSurplus_of_le_vbar
    {Qbar : Measure ℝ} [IsProbabilityMeasure Qbar]
    {a pbar deltaV deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδV : 0 ≤ deltaV) (hδX : 0 ≤ deltaX) (b : ℝ) :
    ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp0.le, hp1.le⟩) deltaV,
      ∃ Q ∈ klBall Qbar deltaX,
        jointExpectedSurplus P Q b =
          (drbsWorstCaseValue a pbar deltaV - b) *
            InformationTheory.binaryKLMin (cdf Qbar b) deltaX := by
  obtain ⟨P, hP_ball, hP_int, hP_exp⟩ := exists_min_expectedValue ha hp0 hp1 hδV
  obtain ⟨Q, hQ_prob, hQ_kl, hQs⟩ :=
    InformationTheory.exists_isProbabilityMeasure_klEventMin Qbar measurableSet_Iic hδX
  have hQ_cdf : cdf Q b = InformationTheory.binaryKLMin (cdf Qbar b) deltaX := by
    rw [cdf_eq_real Q b, hQs,
      InformationTheory.klEventMin_eq_binaryKLMin Qbar measurableSet_Iic hδX,
      cdf_eq_real Qbar b]
  refine ⟨P, hP_ball, Q, ⟨hQ_prob, hQ_kl⟩, ?_⟩
  have _ : IsProbabilityMeasure P := hP_ball.1
  rw [jointExpectedSurplus_prod P Q hP_int b, hP_exp, hQ_cdf]

/-- **Inner saddle-point reduction**: for every bid price $b \in [0, \bar{v}]$, the worst-case DRBS
expected surplus equals $(\bar{v} - b)\,\mathrm{binaryKLMin}\ (\mathrm{cdf}\ \bar{Q}\ b)\ \delta_X$.
-/
theorem drbsWorstCaseSurplus_eq_of_le_vbar {Qbar : Measure ℝ} [IsProbabilityMeasure Qbar]
    {a pbar deltaV deltaX b : ℝ} (ha : 0 < a) (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδV : 0 ≤ deltaV) (hδX : 0 ≤ deltaX) (hb_le : b ≤ drbsWorstCaseValue a pbar deltaV) :
    drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b =
      (drbsWorstCaseValue a pbar deltaV - b) *
        InformationTheory.binaryKLMin (cdf Qbar b) deltaX := by
  set S : Set ℝ := {u : ℝ | ∃ hp : pbar ∈ Set.Icc (0 : ℝ) 1,
    ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp⟩) deltaV,
    ∃ Q ∈ klBall Qbar deltaX,
    u = jointExpectedSurplus P Q b}
  set target : ℝ := (drbsWorstCaseValue a pbar deltaV - b) *
    InformationTheory.binaryKLMin (cdf Qbar b) deltaX
  obtain ⟨P_min, hP_min, Q_min, hQ_min, h_attain⟩ :=
    exists_min_jointExpectedSurplus_of_le_vbar (Qbar := Qbar) ha hp0 hp1 hδV hδX b
  have hmem : target ∈ S := ⟨⟨hp0.le, hp1.le⟩, P_min, hP_min, Q_min, hQ_min, h_attain.symm⟩
  have hlow : target ∈ lowerBounds S := by
    intro u ⟨hp, P, hP_ball, Q, hQ_ball, hu⟩
    have _ : IsProbabilityMeasure P := hP_ball.1
    have _ : IsProbabilityMeasure Q := hQ_ball.1
    have hP_kl : InformationTheory.klDiv P
        (ProbabilityTheory.bernoulliMeasure a 0 ⟨pbar, hp⟩) ≤ ENNReal.ofReal deltaV := by
      simpa only [scaledBernoulliLaw_def] using hP_ball.2
    obtain ⟨p', rfl, hp'_kl⟩ :=
      InformationTheory.exists_eq_bernoulliMeasure_of_klDiv_le ha hP_kl
    have hP_int : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.bernoulliMeasure a 0 p') := by
      simpa only [scaledBernoulliLaw_def] using integrable_id_scaledBernoulliLaw a p'
    have hP_ge : drbsWorstCaseValue a pbar deltaV ≤
        ∫ x, x ∂(ProbabilityTheory.bernoulliMeasure a 0 p') := by
      rw [drbsWorstCaseValue_eq_sInf ha hp0 hp1 hδV]
      refine csInf_le ⟨0, ?_⟩ ⟨ProbabilityTheory.bernoulliMeasure a 0 p', ⟨inferInstance, ?_⟩, rfl⟩
      · rintro y ⟨Q', hQ', rfl⟩
        have _ : IsProbabilityMeasure Q' := hQ'.1
        have hQ'_kl : InformationTheory.klDiv Q'
            (ProbabilityTheory.bernoulliMeasure a 0 ⟨pbar, hp0.le, hp1.le⟩) ≤
            ENNReal.ofReal deltaV := by
          simpa only [scaledBernoulliLaw_def] using hQ'.2
        obtain ⟨q', rfl, _⟩ :=
          InformationTheory.exists_eq_bernoulliMeasure_of_klDiv_le ha hQ'_kl
        rw [ProbabilityTheory.integral_bernoulliMeasure a 0 q' (fun x : ℝ ↦ x)]
        simp only [smul_eq_mul, mul_zero, add_zero]
        exact mul_nonneg (unitInterval.nonneg q') ha.le
      · rw [scaledBernoulliLaw_def,
          InformationTheory.klDiv_bernoulliMeasure_scaled ha.ne' p' ⟨pbar, hp0.le, hp1.le⟩]
        exact hp'_kl
    have hQ_ge : InformationTheory.binaryKLMin (cdf Qbar b) deltaX ≤ cdf Q b := by
      rw [cdf_eq_real Q b, cdf_eq_real Qbar b,
        ← InformationTheory.klEventMin_eq_binaryKLMin Qbar measurableSet_Iic hδX,
        InformationTheory.klEventMin_def]
      exact csInf_le ⟨0, fun _ ⟨_, _, _, hy⟩ ↦ hy ▸ measureReal_nonneg⟩
        ⟨Q, hQ_ball.1, hQ_ball.2, rfl⟩
    rw [hu, jointExpectedSurplus_prod _ Q hP_int b]
    have h1 : 0 ≤ drbsWorstCaseValue a pbar deltaV - b := sub_nonneg.mpr hb_le
    have h2 : 0 ≤ InformationTheory.binaryKLMin (cdf Qbar b) deltaX :=
      InformationTheory.binaryKLMin_nonneg (cdf Qbar b) deltaX
    exact mul_le_mul (sub_le_sub_right hP_ge b) hQ_ge h2 (by linarith)
  rw [drbsWorstCaseSurplus_def]
  exact le_antisymm (csInf_le ⟨target, hlow⟩ hmem) (le_csInf ⟨target, hmem⟩ hlow)

/-- For any bid price $b \ge \bar{v}$, the worst-case DRBS expected surplus is at most
$(\bar{v} - b)\,\mathrm{cdf}\ \bar{Q}\ b \le 0$. -/
theorem drbsWorstCaseSurplus_le_of_vbar_le {Qbar : Measure ℝ} [IsProbabilityMeasure Qbar]
    {a pbar deltaV deltaX b : ℝ} (ha : 0 < a) (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδV : 0 ≤ deltaV) (hb_ge : 0 ≤ b) :
    drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b ≤
      (drbsWorstCaseValue a pbar deltaV - b) * cdf Qbar b := by
  set S : Set ℝ := {u : ℝ | ∃ hp : pbar ∈ Set.Icc (0 : ℝ) 1,
    ∃ P ∈ klBall (scaledBernoulliLaw a ⟨pbar, hp⟩) deltaV,
    ∃ Q ∈ klBall Qbar deltaX,
    u = jointExpectedSurplus P Q b}
  obtain ⟨P_min, hP_min, hP_int, hP_exp⟩ := exists_min_expectedValue ha hp0 hp1 hδV
  have _ : IsProbabilityMeasure P_min := hP_min.1
  have hmem : (drbsWorstCaseValue a pbar deltaV - b) * cdf Qbar b ∈ S := by
    refine ⟨⟨hp0.le, hp1.le⟩, P_min, hP_min, Qbar, self_mem_klBall Qbar deltaX, ?_⟩
    rw [jointExpectedSurplus_prod P_min Qbar hP_int b, hP_exp]
  have hbdd : BddBelow S := by
    refine ⟨-b, ?_⟩
    rintro u ⟨hp, P, hP_ball, Q, hQ_ball, rfl⟩
    have _ : IsProbabilityMeasure P := hP_ball.1
    have _ : IsProbabilityMeasure Q := hQ_ball.1
    have hP_kl : InformationTheory.klDiv P
        (ProbabilityTheory.bernoulliMeasure a 0 ⟨pbar, hp⟩) ≤ ENNReal.ofReal deltaV := by
      simpa only [scaledBernoulliLaw_def] using hP_ball.2
    obtain ⟨p', rfl, _⟩ :=
      InformationTheory.exists_eq_bernoulliMeasure_of_klDiv_le ha hP_kl
    have hP_int' : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.bernoulliMeasure a 0 p') := by
      simpa only [scaledBernoulliLaw_def] using integrable_id_scaledBernoulliLaw a p'
    rw [jointExpectedSurplus_prod _ Q hP_int' b]
    have hEv : 0 ≤ ∫ v, v ∂(ProbabilityTheory.bernoulliMeasure a 0 p') := by
      rw [ProbabilityTheory.integral_bernoulliMeasure a 0 p' (fun x : ℝ ↦ x)]
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact mul_nonneg (unitInterval.nonneg p') ha.le
    have hQb_nonneg : 0 ≤ cdf Q b := cdf_nonneg Q b
    have hQb_le : cdf Q b ≤ 1 := cdf_le_one Q b
    nlinarith
  rw [drbsWorstCaseSurplus_def]
  exact csInf_le hbdd hmem

/-- Non-positivity of worst-case DRBS expected surplus for $b \ge \bar{v}$. -/
theorem drbsWorstCaseSurplus_nonpos_of_vbar_le {Qbar : Measure ℝ} [IsProbabilityMeasure Qbar]
    {a pbar deltaV deltaX b : ℝ} (ha : 0 < a) (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδV : 0 ≤ deltaV) (hb_ge : 0 ≤ b) (hb_vbar : drbsWorstCaseValue a pbar deltaV ≤ b) :
    drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b ≤ 0 :=
  (drbsWorstCaseSurplus_le_of_vbar_le ha hp0 hp1 hδV hb_ge).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb_vbar) (cdf_nonneg Qbar b))

end Papers.arxiv_2410_14864

end

end
