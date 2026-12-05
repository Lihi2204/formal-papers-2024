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

public import Papers.arxiv_2410_14864.MainSolution

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double Distributionally Robust Bid Shading: Comparative Statics and Regimes

This module establishes the comparative statics of the double distributionally robust bid shading
(DRBS) optimal bid with respect to the two Kullback–Leibler ambiguity radii $(\delta_X, \delta_V)$,
continuity of the DRBS optimal bid with respect to the worst-case value $\bar{v}$ and valuation
radius $\delta_V$, and the small-$\bar{p}$ and large-$\bar{p}$ click-probability regimes comparing
DRBS against the non-robust baseline policy:

* **Comparative statics in $\delta_X$ and $\delta_V$**: for fixed valuation ambiguity radius
  $\delta_V$, the DRBS optimal bid $b^*$ is strictly increasing in the competitor ambiguity radius
  $\delta_X$; for fixed competitor ambiguity radius $\delta_X$, $b^*$ is strictly increasing in the
  worst-case value $\bar{v}$ and hence strictly decreasing in $\delta_V$.
* **Single-ambiguity comparisons against baseline**: when $\delta_V = 0$ and $\delta_X > 0$, DRBS
  bids strictly higher than the baseline policy; when $\delta_V > 0$ and $\delta_X = 0$, DRBS bids
  strictly lower than the baseline policy.
* **Continuity in $\bar{v}$ and $\delta_V$**: continuity of the worst-case click probability
  $\tilde{p}(\delta_V)$ on $[0, -\log(1 - \bar{p})]$, left-continuity and full continuity of
  $\bar{v} \mapsto \mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ \bar{v}\ \delta_X$, and continuity
  of $\delta_V \mapsto b^*(a, \bar{p}, \delta_V, \delta_X)$.
* **Small-$\bar{p}$ and large-$\bar{p}$ regimes**: when $\bar{p} \le 1 - e^{-\delta_V}$ (and in
  particular for $\bar{p}$ near $0^+$ when $\mathrm{cdfPosThreshold}\ \bar{Q} = 0$), DRBS stops
  bidding ($b^* = 0$) and bids strictly below the baseline policy; as $\bar{p} \to 1^-$, DRBS bids
  strictly above the baseline policy.

## Main declarations

* `Papers.«arxiv-2410.14864».strictMonoOn_drbsOptimalBidForValue_right`,
  `Papers.«arxiv-2410.14864».strictMonoOn_drbsOptimalBid_deltaX`: strict monotonicity of $b^*$ in
  $\delta_X$.
* `Papers.«arxiv-2410.14864».strictMonoOn_drbsOptimalBidForValue_left`,
  `Papers.«arxiv-2410.14864».strictAntiOn_drbsOptimalBid_deltaV`: strict monotonicity of $b^*$ in
  $\bar{v}$ and strict antimonotonicity in $\delta_V$.
* `Papers.«arxiv-2410.14864».baselineOptimalBid_lt_drbsOptimalBid_zero_deltaV`,
  `Papers.«arxiv-2410.14864».drbsOptimalBid_zero_deltaX_lt_baselineOptimalBid`: single-ambiguity
  comparisons against the baseline optimal bid.
* `Papers.«arxiv-2410.14864».continuousWithinAt_drbsOptimalBidForValue_nhdsLT`,
  `Papers.«arxiv-2410.14864».continuousAt_drbsOptimalBidForValue`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsOptimalBidForValue`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsWorstCaseClickProb_right`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsOptimalBid_deltaV`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsOptimalBid_deltaV_Icc`: continuity of worst-case
  click probability and DRBS optimal bids.
* `Papers.«arxiv-2410.14864».drbsOptimalBid_eq_zero_of_le_one_sub_exp`,
  `Papers.«arxiv-2410.14864».drbsOptimalBid_lt_baselineOptimalBid_small_pbar`,
  `Papers.«arxiv-2410.14864».eventually_drbsOptimalBid_lt_baselineOptimalBid_nhdsGT_zero`:
  small-$\bar{p}$ regime.
* `Papers.«arxiv-2410.14864».eventually_baselineOptimalBid_lt_drbsOptimalBid_nhdsLT_one`,
  `Papers.«arxiv-2410.14864».drbs_prop_large_and_small_pbar`: large-$\bar{p}$ regime and combined
  click-probability regime comparison.

## Source correspondence

* Section 2.2 (`Computable solution`), Section 3.3 (`Choice of radii`), and Section 6 (`Proofs`)
  of Qu et al., *Double Distributionally Robust Bid Shading for First Price Auctions*
  (`arXiv:2410.14864v1`).

## Formalization notes

See `README.md#formalization-notes` and `Papers.«arxiv-2410.14864».ClickProbRegimes` for the
domain clarifications (`cdfPosThreshold Qbar = 0`, `cdf Qbar a < 1 / 2`, and
`deltaX < -Real.log (1 - cdf Qbar a)`) made explicit in `drbs_prop_large_and_small_pbar` together
with compiling counterexample and sharpness theorems.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_14864

/-! ### Auxiliary structural and continuity lemmas -/

private lemma cdf_pos_of_lt_neg_log {Qbar : Measure ℝ} {vbar deltaX : ℝ}
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    0 < cdf Qbar vbar := by
  by_contra! hle
  have h0 : cdf Qbar vbar = 0 := le_antisymm hle (cdf_nonneg Qbar vbar)
  rw [h0, sub_zero, Real.log_one, neg_zero] at hδX_lt
  linarith

private lemma continuous_cdf_of_withDensity {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Continuous (cdf Qbar) := by
  have : NullSingletonClass Qbar := by rw [hQbar]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms Qbar

private lemma hasDerivAt_cdf_of_gt_of_cdf_lt_one {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {x : ℝ} (hx : cdfPosThreshold Qbar < x) (hx1 : cdf Qbar x < 1) :
    HasDerivAt (cdf Qbar) (f x) x := by
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx hx1
  let f_pos : ℝ → ℝ := fun t ↦ max (f t) 0
  have hQbar' : Qbar = volume.withDensity (fun t ↦ ENNReal.ofReal (f_pos t)) := by
    rw [hQbar]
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
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hQbar' hf_pos_meas hf_pos_nn hf_pos_cont

private lemma strictMonoOn_cdf_Icc {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hF_lt : cdf Qbar vbar < 1) :
    StrictMonoOn (cdf Qbar) (Set.Icc (cdfPosThreshold Qbar) vbar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (cdfPosThreshold Qbar) vbar)
    (continuous_cdf_of_withDensity hQbar).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx1 : cdf Qbar x < 1 := (monotone_cdf Qbar hx.2.le).trans_lt hF_lt
  rw [(hasDerivAt_cdf_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx.1 hx1).deriv]
  exact pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx.1 hx1

private lemma drbsKernelG_J_pos {p η : ℝ} (hp1 : p < 1) (hη : 1 ≤ η) :
    0 < p + η - p * η := by
  have hid : p + η - p * η = 1 + (1 - p) * (η - 1) := by ring
  rw [hid]
  have h1 : 0 ≤ (1 - p) * (η - 1) := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hη)
  linarith

private lemma drbsKernelG_eq_valueKLRate {p η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hη : 1 ≤ η) :
    let J := p + η - p * η
    let q := p / J
    0 < q ∧ q ≤ p ∧ q < 1 ∧ drbsKernelG p η = valueKLRate p q := by
  intro J q
  have hJ_ge : 1 ≤ J := by
    have hid : J = 1 + (1 - p) * (η - 1) := by dsimp [J]; ring
    rw [hid]
    have h1 : 0 ≤ (1 - p) * (η - 1) := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hη)
    linarith
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ_ge
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq0 : 0 < q := div_pos hp0 hJ0
  have hqp : q ≤ p := div_le_self hp0.le hJ_ge
  have hq1 : q < 1 := hqp.trans_lt hp1
  refine ⟨hq0, hqp, hq1, ?_⟩
  have hq_div_p : q / p = J⁻¹ := by
    dsimp [q]
    field_simp [hp0.ne', hJ0.ne']
  have h1q_div : (1 - q) / (1 - p) = η / J := by
    rw [div_eq_div_iff h1p.ne' hJ0.ne']
    have hqJ : q * J = p := div_mul_cancel₀ p hJ0.ne'
    dsimp [J]
    linear_combination -hqJ
  rw [valueKLRate_def, hq_div_p, h1q_div, Real.log_inv, Real.log_div hη0.ne' hJ0.ne',
    drbsKernelG_def]
  change Real.log η - Real.log J - (p * Real.log η) / J =
    q * (-Real.log J) + (1 - q) * (Real.log η - Real.log J)
  dsimp [q]
  field_simp [hJ0.ne']
  ring

private lemma baselineOptimalBid_nonneg {Qbar : Measure ℝ} {f : ℝ → ℝ}
    (hF0 : cdf Qbar 0 = 0) (vbar : ℝ) :
    0 ≤ baselineOptimalBid Qbar f vbar := by
  rw [baselineOptimalBid_def]
  set B : Set ℝ := {b ∈ Set.Ioo (cdfPosThreshold Qbar) vbar | baselineShadeRatio Qbar f vbar b ≤ 1}
  rcases Set.eq_empty_or_nonempty B with hB | ⟨b, hb⟩
  · rw [hB, Real.sSup_empty]
  · have hbdd : BddAbove B := ⟨vbar, fun _ hx ↦ hx.1.2.le⟩
    exact (cdfPosThreshold_nonneg hF0).trans (hb.1.1.le.trans (le_csSup hbdd hb))

private lemma drbsOptimalBidForValue_nonneg {Qbar : Measure ℝ} {f : ℝ → ℝ}
    (hF0 : cdf Qbar 0 = 0) (vbar deltaX : ℝ) :
    0 ≤ drbsOptimalBidForValue Qbar f vbar deltaX := by
  rcases le_or_gt vbar 0 with hv | hv
  · rw [drbsOptimalBidForValue_of_le hF0 hv deltaX]
  · rw [drbsOptimalBidForValue_def]
    set D : Set ℝ :=
      {b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar | drbsCharG Qbar f vbar b ≤ deltaX}
    rcases Set.eq_empty_or_nonempty D with hD | ⟨b, hb⟩
    · rw [hD, Real.sSup_empty]
    · have hbdd : BddAbove D := ⟨vbar, fun _ hx ↦ hx.1.2.le⟩
      exact (baselineOptimalBid_nonneg hF0 vbar).trans (hb.1.1.trans (le_csSup hbdd hb))

private lemma drbsOptimalBidForValue_le_self {Qbar : Measure ℝ} {f : ℝ → ℝ}
    {vbar : ℝ} (hvbar : 0 ≤ vbar) (deltaX : ℝ) :
    drbsOptimalBidForValue Qbar f vbar deltaX ≤ vbar := by
  rw [drbsOptimalBidForValue_def]
  set D : Set ℝ :=
    {b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar | drbsCharG Qbar f vbar b ≤ deltaX}
  rcases Set.eq_empty_or_nonempty D with hD | hD
  · rw [hD, Real.sSup_empty]
    exact hvbar
  · exact csSup_le hD fun _ hb ↦ hb.1.2.le

private lemma drbsOptimalBidForValue_zero_right_of_lt_one {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1) :
    drbsOptimalBidForValue Qbar f vbar 0 = baselineOptimalBid Qbar f vbar := by
  set vunder := baselineOptimalBid Qbar f vbar
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hrat_eq :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hmono_L :=
    strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hF_lt
  have hg0 :=
    drbsCharG_baselineOptimalBid_eq_zero hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  rw [drbsOptimalBidForValue_def]
  set D : Set ℝ := {b ∈ Set.Ico vunder vbar | drbsCharG Qbar f vbar b ≤ 0}
  have hvunder_mem : vunder ∈ D := ⟨⟨le_rfl, hunder_mem.2⟩, hg0.le⟩
  have hub : ∀ b ∈ D, b ≤ vunder := by
    intro b hb
    by_contra! hlt
    have hb_mem : b ∈ Set.Ioo (cdfPosThreshold Qbar) vbar :=
      ⟨hunder_mem.1.trans hlt, hb.1.2⟩
    have hL_gt : 1 < baselineShadeRatio Qbar f vbar b := by
      rw [← hrat_eq]
      exact hmono_L hunder_mem hb_mem hlt
    have hη_gt : 1 < drbsEta Qbar f vbar b := Real.one_lt_logMeanOneInv hL_gt
    have hp0 : 0 < cdf Qbar b := cdf_pos_of_gt_cdfPosThreshold hb_mem.1
    have hp1 : cdf Qbar b < 1 := (monotone_cdf Qbar hb.1.2.le).trans_lt hF_lt
    have hkl := drbsKernelG_eq_valueKLRate hp0 hp1 hη_gt.le
    set J := cdf Qbar b + drbsEta Qbar f vbar b - cdf Qbar b * drbsEta Qbar f vbar b
    set q := cdf Qbar b / J
    have hJ_gt : 1 < J := by
      have hid : J = 1 + (1 - cdf Qbar b) * (drbsEta Qbar f vbar b - 1) := by dsimp [J]; ring
      rw [hid]
      linarith [mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hη_gt)]
    have hqp : q < cdf Qbar b := div_lt_self hp0 hJ_gt
    have hrate_pos : 0 < valueKLRate (cdf Qbar b) q := by
      have hanti := strictAntiOn_valueKLRate hp0 hp1 ⟨hkl.1.le, hkl.2.1⟩ ⟨hp0.le, le_rfl⟩ hqp
      rwa [valueKLRate_self hp0.ne' (sub_pos.mpr hp1).ne'] at hanti
    have hg_pos : 0 < drbsCharG Qbar f vbar b := by
      rw [drbsCharG_eq_kernelG, hkl.2.2.2]
      exact hrate_pos
    linarith [hb.2]
  exact le_antisymm (csSup_le ⟨vunder, hvunder_mem⟩ hub) (le_csSup ⟨vunder, hub⟩ hvunder_mem)

private lemma drbsOptimalBidForValue_eq_self_of_neg_log_le {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 ≤ vbar)
    (hF_half : cdf Qbar vbar < 1 / 2) (hδX0 : 0 ≤ deltaX)
    (hlog_le : -Real.log (1 - cdf Qbar vbar) ≤ deltaX) :
    drbsOptimalBidForValue Qbar f vbar deltaX = vbar := by
  rcases hvbar.eq_or_lt with rfl | hv_pos
  · exact drbsOptimalBidForValue_of_le hF0 le_rfl deltaX
  · rw [drbsOptimalBidForValue_def]
    set u := baselineOptimalBid Qbar f vbar
    have hu_lt : u < vbar := by
      rcases le_or_gt vbar (cdfPosThreshold Qbar) with hvc | hcv
      · dsimp [u]
        rw [baselineOptimalBid_of_le hvc]
        exact hv_pos
      · exact (baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv_pos
          (cdf_pos_of_gt_cdfPosThreshold hcv) (hF_half.trans (by norm_num))).2
    have hset : {b ∈ Set.Ico u vbar | drbsCharG Qbar f vbar b ≤ deltaX} = Set.Ico u vbar := by
      ext b
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hb
      rcases le_or_gt vbar (cdfPosThreshold Qbar) with hvc | hcv
      · have hFb0 : cdf Qbar b = 0 :=
          cdf_eq_zero_of_lt_cdfPosThreshold hF0 (hb.2.trans_le hvc)
        have hL0 : baselineShadeRatio Qbar f vbar b = 0 := by
          rw [baselineShadeRatio_def, hFb0, zero_div]
        have hg0 : drbsCharG Qbar f vbar b = 0 := by
          rw [drbsCharG_eq_kernelG, drbsEta_def, hL0, Real.logMeanOneInv_of_le_one zero_le_one,
            drbsKernelG_def, hFb0]
          simp
        linarith
      · have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_gt_cdfPosThreshold hcv
        have hF_lt1 : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
        have hmono := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv_pos hF_pos hF_half
        have hlim := tendsto_drbsCharG_nhdsLT hQbar hf_meas hf_cont hF_lc hF0 hv_pos hF_pos hF_lt1
        let b' : ℝ := (b + vbar) / 2
        have hbb' : b < b' := by dsimp [b']; linarith [hb.2]
        have hb'v : b' < vbar := by dsimp [b']; linarith [hb.2]
        have hb'_mem : b' ∈ Set.Ico u vbar := ⟨hb.1.trans hbb'.le, hb'v⟩
        have hg_lt : drbsCharG Qbar f vbar b < drbsCharG Qbar f vbar b' :=
          hmono hb hb'_mem hbb'
        have hle_lim : drbsCharG Qbar f vbar b' ≤ -Real.log (1 - cdf Qbar vbar) := by
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hb'v] with x hx
          exact hmono.monotoneOn hb'_mem ⟨hb'_mem.1.trans hx.1.le, hx.2⟩ hx.1.le
        linarith
    rw [hset, csSup_Ico hu_lt]

/-! ### Corollary 1: Strict monotonicity in $\delta_X$ and strict antimonotonicity in $\delta_V$ -/

/-- Strict monotonicity of `drbsOptimalBidForValue Qbar f vbar` with respect to the competitor KL
ambiguity radius $\delta_X \in [0, -\log(1 - F(\bar{v})))$ when $F$ is log-concave with
$F(0) = 0$ and $0 < F(\bar{v}) < 1 / 2$. -/
theorem strictMonoOn_drbsOptimalBidForValue_right {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2) :
    StrictMonoOn (drbsOptimalBidForValue Qbar f vbar)
      (Set.Ico 0 (-Real.log (1 - cdf Qbar vbar))) := by
  have hmono := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hspec₁ := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδ₁.1 hδ₁.2
  have hspec₂ := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδ₂.1 hδ₂.2
  have hg_lt : drbsCharG Qbar f vbar (drbsOptimalBidForValue Qbar f vbar δ₁) <
      drbsCharG Qbar f vbar (drbsOptimalBidForValue Qbar f vbar δ₂) := by
    rw [hspec₁.2, hspec₂.2]
    exact hlt
  exact (hmono.lt_iff_lt hspec₁.1 hspec₂.1).mp hg_lt

/-- **Strict monotonicity in $\delta_X$**: for fixed $a > 0$, $\bar{p} \in (0, 1)$, and
$0 \le \delta_V < -\log(1 - \bar{p})$ with $F(\bar{v}) < 1 / 2$, the DRBS optimal bid
$\delta_X \mapsto b^*(a, \bar{p}, \delta_V, \delta_X)$ is strictly increasing on
$[0, -\log(1 - F(\bar{v})))$. -/
theorem strictMonoOn_drbsOptimalBid_deltaX {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 ≤ deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2) :
    StrictMonoOn (fun deltaX ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      (Set.Ico 0 (-Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))) := by
  set vbar := drbsWorstCaseValue a pbar deltaV
  have hvbar : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hδ₂_pos : 0 < δ₂ := hδ₁.1.trans_lt hlt
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδ₂_pos hδ₂.2
  exact strictMonoOn_drbsOptimalBidForValue_right hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδ₁ hδ₂ hlt

/-- Strict monotonicity of
$\bar{v} \mapsto \mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ \bar{v}\ \delta_X$ with respect to
the worst-case value $\bar{v}$ for fixed $\delta_X \ge 0$. -/
theorem strictMonoOn_drbsOptimalBidForValue_left {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {deltaX : ℝ} (hδX0 : 0 ≤ deltaX) :
    StrictMonoOn (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
      {vbar : ℝ | 0 < vbar ∧ 0 < cdf Qbar vbar ∧ cdf Qbar vbar < 1 / 2 ∧
        deltaX < -Real.log (1 - cdf Qbar vbar)} := by
  rintro v₁ ⟨hv₁, hF₁_pos, hF₁_half, hδX₁⟩ v₂ ⟨hv₂, hF₂_pos, hF₂_half, hδX₂⟩ hv₁₂
  set b₁ := drbsOptimalBidForValue Qbar f v₁ deltaX
  set b₂ := drbsOptimalBidForValue Qbar f v₂ deltaX
  rcases hδX0.eq_or_lt with rfl | hδX_pos
  · dsimp only
    rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0 hv₁ hF₁_pos hF₁_half,
      drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0 hv₂ hF₂_pos hF₂_half]
    exact strictMonoOn_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      ⟨hv₁, hF₁_pos, hF₁_half.trans (by norm_num)⟩
      ⟨hv₂, hF₂_pos, hF₂_half.trans (by norm_num)⟩ hv₁₂
  · have hb₂_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hv₂ hF₂_pos hF₂_half hδX_pos hδX₂
    rcases le_or_gt b₁ (baselineOptimalBid Qbar f v₂) with hb₁_le | hb₁_gt
    · exact hb₁_le.trans_lt hb₂_mem.1
    · have hb₁_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
        hv₁ hF₁_pos hF₁_half hδX_pos hδX₁
      have hspec₁ := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
        hv₁ hF₁_pos hF₁_half hδX_pos.le hδX₁
      have hspec₂ := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
        hv₂ hF₂_pos hF₂_half hδX_pos.le hδX₂
      have hF₂_lt1 : cdf Qbar v₂ < 1 := hF₂_half.trans (by norm_num)
      have hu₂_mem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
        hv₂ hF₂_pos hF₂_lt1
      have hcb₁ : cdfPosThreshold Qbar < b₁ := hu₂_mem.1.trans hb₁_gt
      have hFb₁_pos : 0 < cdf Qbar b₁ := cdf_pos_of_gt_cdfPosThreshold hcb₁
      have hFb₁_lt1 : cdf Qbar b₁ < 1 :=
        (monotone_cdf Qbar hb₁_mem.2.le).trans_lt (hF₁_half.trans (by norm_num))
      have hfb₁ : 0 < f b₁ :=
        pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hcb₁ hFb₁_lt1
      have hb₁_v₂ : b₁ < v₂ := hb₁_mem.2.trans hv₁₂
      have hL₂_gt : 1 < baselineShadeRatio Qbar f v₂ b₁ := by
        rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
          hv₂ hF₂_pos hF₂_lt1]
        exact strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
          hF₂_lt1 hu₂_mem ⟨hcb₁, hb₁_v₂⟩ hb₁_gt
      have hL_lt : baselineShadeRatio Qbar f v₂ b₁ < baselineShadeRatio Qbar f v₁ b₁ := by
        rw [baselineShadeRatio_def, baselineShadeRatio_def]
        refine div_lt_div_of_pos_left hFb₁_pos (mul_pos (sub_pos.mpr hb₁_mem.2) hfb₁) ?_
        exact mul_lt_mul_of_pos_right (by linarith) hfb₁
      have hη₂_gt : 1 < drbsEta Qbar f v₂ b₁ := Real.one_lt_logMeanOneInv hL₂_gt
      have hη_lt : drbsEta Qbar f v₂ b₁ < drbsEta Qbar f v₁ b₁ :=
        Real.strictMonoOn_logMeanOneInv hL₂_gt.le (hL₂_gt.le.trans hL_lt.le) hL_lt
      have hg_lt : drbsCharG Qbar f v₂ b₁ < drbsCharG Qbar f v₁ b₁ := by
        rw [drbsCharG_eq_kernelG, drbsCharG_eq_kernelG]
        exact strictMonoOn_drbsKernelG_right hFb₁_pos hFb₁_lt1 hη₂_gt.le
          (hη₂_gt.le.trans hη_lt.le) hη_lt
      have hg₂_lt : drbsCharG Qbar f v₂ b₁ < drbsCharG Qbar f v₂ b₂ := by
        rw [hspec₁.2, ← hspec₂.2] at hg_lt
        exact hg_lt
      exact (strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv₂ hF₂_pos hF₂_half).lt_iff_lt
        ⟨hb₁_gt.le, hb₁_v₂⟩ hspec₂.1 |>.mp hg₂_lt

/-- **Strict antimonotonicity in $\delta_V$**: for fixed $a > 0$, $\bar{p} \in (0, 1)$, and
$\delta_X \ge 0$, the DRBS optimal bid $\delta_V \mapsto b^*(a, \bar{p}, \delta_V, \delta_X)$ is
strictly decreasing across radii $0 \le \delta_V < -\log(1 - \bar{p})$ satisfying
$0 < F(\bar{v}) < 1 / 2$ and $\delta_X < -\log(1 - F(\bar{v}))$. -/
theorem strictAntiOn_drbsOptimalBid_deltaV {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 ≤ deltaX) :
    StrictAntiOn (fun deltaV ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      {deltaV : ℝ | 0 ≤ deltaV ∧ deltaV < -Real.log (1 - pbar) ∧
        0 < cdf Qbar (drbsWorstCaseValue a pbar deltaV) ∧
        cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2 ∧
        deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV))} := by
  have hmono := strictMonoOn_drbsOptimalBidForValue_left hQbar hf_meas hf_cont hF_lc hF0 hδX0
  have hanti_p := strictAntiOn_drbsWorstCaseClickProb_right hp0 hp1
  rintro δ₁ ⟨hδ₁0, hδ₁_lt, hF₁_pos, hF₁_half, hX₁⟩
    δ₂ ⟨hδ₂0, hδ₂_lt, hF₂_pos, hF₂_half, hX₂⟩ hlt
  have hv₁ : 0 < drbsWorstCaseValue a pbar δ₁ := drbsWorstCaseValue_pos ha hp0 hp1 hδ₁0 hδ₁_lt
  have hv₂ : 0 < drbsWorstCaseValue a pbar δ₂ := drbsWorstCaseValue_pos ha hp0 hp1 hδ₂0 hδ₂_lt
  have hv_lt : drbsWorstCaseValue a pbar δ₂ < drbsWorstCaseValue a pbar δ₁ :=
    mul_lt_mul_of_pos_left (hanti_p ⟨hδ₁0, hδ₁_lt.le⟩ ⟨hδ₂0, hδ₂_lt.le⟩ hlt) ha
  exact hmono ⟨hv₂, hF₂_pos, hF₂_half, hX₂⟩ ⟨hv₁, hF₁_pos, hF₁_half, hX₁⟩ hv_lt

/-- **Pure competitor ambiguity raises the optimal bid**: when $\delta_V = 0$,
$0 < \delta_X < -\log(1 - F(a\bar{p}))$, and $F(a\bar{p}) < 1 / 2$, the DRBS policy bids strictly
higher than the baseline policy. -/
theorem baselineOptimalBid_lt_drbsOptimalBid_zero_deltaV {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 < deltaX)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (a * pbar)))
    (hF_half : cdf Qbar (a * pbar) < 1 / 2) :
    baselineOptimalBid Qbar f (a * pbar) < drbsOptimalBid Qbar f a pbar 0 deltaX := by
  have hv : drbsWorstCaseValue a pbar 0 = a * pbar :=
    drbsWorstCaseValue_zero_right hp0.le hp1.le
  have hF_pos : 0 < cdf Qbar (a * pbar) := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  rw [drbsOptimalBid_def, hv]
  exact (drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    (mul_pos ha hp0) hF_pos hF_half hδX0 hδX_lt).1

/-- **Pure valuation ambiguity lowers the optimal bid**: when $\delta_V > 0$ and $\delta_X = 0$ with
$\delta_V < -\log(1 - \bar{p})$ and $0 < F(a\bar{p}) < 1$, the DRBS policy bids strictly lower
than the baseline policy. -/
theorem drbsOptimalBid_zero_deltaX_lt_baselineOptimalBid {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 < deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hF_pos : 0 < cdf Qbar (a * pbar)) (hF_lt : cdf Qbar (a * pbar) < 1) :
    drbsOptimalBid Qbar f a pbar deltaV 0 < baselineOptimalBid Qbar f (a * pbar) := by
  set vbar := drbsWorstCaseValue a pbar deltaV
  have hvbar_pos : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0.le hδV_lt
  have hvbar_lt : vbar < a * pbar := drbsWorstCaseValue_lt_self ha hp0 hp1 hδV0
  have hap_pos : 0 < a * pbar := mul_pos ha hp0
  have hap_mem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hap_pos hF_pos hF_lt
  rcases le_or_gt vbar (cdfPosThreshold Qbar) with hvc | hcv
  · have hle : drbsOptimalBid Qbar f a pbar deltaV 0 ≤ vbar := by
      rw [drbsOptimalBid_def]
      exact drbsOptimalBidForValue_le_self hvbar_pos.le 0
    exact hle.trans_lt (hvc.trans_lt hap_mem.1)
  · have hFv_pos : 0 < cdf Qbar vbar := cdf_pos_of_gt_cdfPosThreshold hcv
    have hFv_lt : cdf Qbar vbar < 1 := (monotone_cdf Qbar hvbar_lt.le).trans_lt hF_lt
    rw [drbsOptimalBid_def,
      drbsOptimalBidForValue_zero_right_of_lt_one hQbar hf_meas hf_cont hF_lc hF0
        hvbar_pos hFv_pos hFv_lt]
    exact strictMonoOn_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      ⟨hvbar_pos, hFv_pos, hFv_lt⟩ ⟨hap_pos, hF_pos, hF_lt⟩ hvbar_lt

/-! ### Continuity in worst-case value $\bar{v}$ and valuation radius $\delta_V$ -/

private lemma continuousAt_baselineShadeRatio_left {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v₀ b : ℝ}
    (hFv₀_lt : cdf Qbar v₀ < 1) (hcb : cdfPosThreshold Qbar < b) (hbv₀ : b < v₀) :
    ContinuousAt (fun v ↦ baselineShadeRatio Qbar f v b) v₀ := by
  have hb1 : cdf Qbar b < 1 := (monotone_cdf Qbar hbv₀.le).trans_lt hFv₀_lt
  have hfb : 0 < f b := pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hcb hb1
  have hden : (v₀ - b) * f b ≠ 0 := mul_ne_zero (sub_pos.mpr hbv₀).ne' hfb.ne'
  change ContinuousAt (fun v ↦ cdf Qbar b / ((v - b) * f b)) v₀
  exact continuousAt_const.div
    ((continuousAt_id.sub continuousAt_const).mul continuousAt_const) hden

private lemma continuousAt_drbsCharG_left {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v₀ b : ℝ} (hv₀ : 0 < v₀)
    (hFv₀_pos : 0 < cdf Qbar v₀) (hFv₀_lt : cdf Qbar v₀ < 1)
    (hu_lt : baselineOptimalBid Qbar f v₀ < b) (hbv₀ : b < v₀) :
    ContinuousAt (fun v ↦ drbsCharG Qbar f v b) v₀ := by
  have hu₀_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_lt
  have hcb : cdfPosThreshold Qbar < b := hu₀_mem.1.trans hu_lt
  have hFb_lt : cdf Qbar b < 1 := (monotone_cdf Qbar hbv₀.le).trans_lt hFv₀_lt
  have hL_gt : 1 < baselineShadeRatio Qbar f v₀ b := by
    rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      hv₀ hFv₀_pos hFv₀_lt]
    exact strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
      hFv₀_lt hu₀_mem ⟨hcb, hbv₀⟩ hu_lt
  have hcont_L :=
    continuousAt_baselineShadeRatio_left hQbar hf_meas hf_cont hF_lc hF0 hFv₀_lt hcb hbv₀
  have hcont_η : ContinuousAt (fun v ↦ drbsEta Qbar f v b) v₀ :=
    ContinuousAt.comp (g := Real.logMeanOneInv) (f := fun v ↦ baselineShadeRatio Qbar f v b)
      (Real.continuousAt_logMeanOneInv hL_gt) hcont_L
  have hη_gt : 1 < drbsEta Qbar f v₀ b := Real.one_lt_logMeanOneInv hL_gt
  have hη_pos : 0 < drbsEta Qbar f v₀ b := zero_lt_one.trans hη_gt
  have hcont_J : ContinuousAt (fun v ↦ drbsCharJ Qbar f v b) v₀ :=
    (continuousAt_const.add hcont_η).sub (continuousAt_const.mul hcont_η)
  have hJ_pos : 0 < drbsCharJ Qbar f v₀ b := by
    rw [drbsCharJ_def]
    have hid : cdf Qbar b + drbsEta Qbar f v₀ b - cdf Qbar b * drbsEta Qbar f v₀ b =
        1 + (1 - cdf Qbar b) * (drbsEta Qbar f v₀ b - 1) := by ring
    rw [hid]
    linarith [mul_pos (sub_pos.mpr hFb_lt) (sub_pos.mpr hη_gt)]
  change ContinuousAt (fun v ↦ Real.log (drbsEta Qbar f v b) - Real.log (drbsCharJ Qbar f v b) -
    (cdf Qbar b * Real.log (drbsEta Qbar f v b)) / drbsCharJ Qbar f v b) v₀
  exact ((hcont_η.log hη_pos.ne').sub (hcont_J.log hJ_pos.ne')).sub
    (((continuousAt_const (y := cdf Qbar b)).mul (hcont_η.log hη_pos.ne')).div hcont_J
      hJ_pos.ne')

private lemma lt_drbsOptimalBidForValue_of_drbsCharG_lt {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v deltaX b₁ : ℝ} (hv : 0 < v)
    (hFv_pos : 0 < cdf Qbar v) (hFv_half : cdf Qbar v < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v))
    (hb₁_lt : b₁ < v) (hg_lt : drbsCharG Qbar f v b₁ < deltaX) :
    b₁ < drbsOptimalBidForValue Qbar f v deltaX := by
  have hb_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hv hFv_pos hFv_half hδX0 hδX_lt
  have hb_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    hv hFv_pos hFv_half hδX0.le hδX_lt).2
  rcases le_or_gt b₁ (baselineOptimalBid Qbar f v) with hle | hgt
  · exact hle.trans_lt hb_mem.1
  · have hmono := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv hFv_pos hFv_half
    have hg_lt' : drbsCharG Qbar f v b₁ <
        drbsCharG Qbar f v (drbsOptimalBidForValue Qbar f v deltaX) := by
      linarith
    exact (hmono.lt_iff_lt ⟨hgt.le, hb₁_lt⟩ ⟨hb_mem.1.le, hb_mem.2⟩).mp hg_lt'

private lemma drbsOptimalBidForValue_lt_of_lt_drbsCharG {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v deltaX b₂ : ℝ} (hv : 0 < v)
    (hFv_pos : 0 < cdf Qbar v) (hFv_half : cdf Qbar v < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v))
    (hcb₂ : cdfPosThreshold Qbar < b₂) (hb₂_lt : b₂ < v)
    (hL_gt : 1 < baselineShadeRatio Qbar f v b₂) (hg_gt : deltaX < drbsCharG Qbar f v b₂) :
    drbsOptimalBidForValue Qbar f v deltaX < b₂ := by
  have hFv_lt1 : cdf Qbar v < 1 := hFv_half.trans (by norm_num)
  have hu_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv hFv_pos hFv_lt1
  have hrat_u :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hv hFv_pos hFv_lt1
  have hmono_L :=
    strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hFv_lt1
  have hu_lt_b₂ : baselineOptimalBid Qbar f v < b₂ :=
    (hmono_L.lt_iff_lt hu_mem ⟨hcb₂, hb₂_lt⟩).mp (by linarith)
  have hb_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hv hFv_pos hFv_half hδX0 hδX_lt
  have hb_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    hv hFv_pos hFv_half hδX0.le hδX_lt).2
  have hmono := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv hFv_pos hFv_half
  have hg_lt' : drbsCharG Qbar f v (drbsOptimalBidForValue Qbar f v deltaX) <
      drbsCharG Qbar f v b₂ := by
    linarith
  exact (hmono.lt_iff_lt ⟨hb_mem.1.le, hb_mem.2⟩ ⟨hu_lt_b₂.le, hb₂_lt⟩).mp hg_lt'

/-- **Left-continuity of `drbsOptimalBidForValue` in $\bar{v}$**: for fixed $\delta_X > 0$ and
$a > 0$ with $0 < F(a) < 1 / 2$ and $\delta_X < -\log(1 - F(a))$,
$\mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ \bar{v}\ \delta_X \to
\mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ a\ \delta_X$ as $\bar{v} \to a^-$. -/
theorem continuousWithinAt_drbsOptimalBidForValue_nhdsLT {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {deltaX a : ℝ} (hδX0 : 0 < deltaX) (ha : 0 < a)
    (hFa_pos : 0 < cdf Qbar a) (hFa_half : cdf Qbar a < 1 / 2)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar a)) :
    Filter.Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
      (𝓝[<] a) (𝓝 (drbsOptimalBidForValue Qbar f a deltaX)) := by
  set uₐ := baselineOptimalBid Qbar f a
  set bₐ := drbsOptimalBidForValue Qbar f a deltaX
  have hFa_lt1 : cdf Qbar a < 1 := hFa_half.trans (by norm_num)
  have huₐ_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 ha hFa_pos hFa_lt1
  have hbₐ_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    ha hFa_pos hFa_half hδX0 hδX_lt
  have hbₐ_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    ha hFa_pos hFa_half hδX0.le hδX_lt).2
  have hmono_a := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 ha hFa_pos hFa_half
  have hmono_bid := strictMonoOn_drbsOptimalBidForValue_left hQbar hf_meas hf_cont hF_lc hF0 hδX0.le
  refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · set b₁ := max y ((uₐ + bₐ) / 2)
    have huₐ_b₁ : uₐ < b₁ := lt_max_of_lt_right (by linarith [hbₐ_mem.1])
    have hb₁_bₐ : b₁ < bₐ := max_lt hy (by linarith [hbₐ_mem.1])
    have hb₁_a : b₁ < a := hb₁_bₐ.trans hbₐ_mem.2
    have hg_lt : drbsCharG Qbar f a b₁ < deltaX := by
      rw [← hbₐ_eq]
      exact hmono_a ⟨huₐ_b₁.le, hb₁_a⟩ ⟨hbₐ_mem.1.le, hbₐ_mem.2⟩ hb₁_bₐ
    have hcont_g := continuousAt_drbsCharG_left hQbar hf_meas hf_cont hF_lc hF0
      ha hFa_pos hFa_lt1 huₐ_b₁ hb₁_a
    have hcont_log : ContinuousAt (fun v ↦ -Real.log (1 - cdf Qbar v)) a :=
      (((continuousAt_const.sub
        (continuous_cdf_of_withDensity hQbar).continuousAt).log (sub_pos.mpr hFa_lt1).ne')).neg
    have hev_g : ∀ᶠ v in 𝓝[<] a, drbsCharG Qbar f v b₁ < deltaX :=
      (hcont_g.tendsto.eventually (eventually_lt_nhds hg_lt)).filter_mono nhdsWithin_le_nhds
    have hev_log : ∀ᶠ v in 𝓝[<] a, deltaX < -Real.log (1 - cdf Qbar v) :=
      (hcont_log.tendsto.eventually (eventually_gt_nhds hδX_lt)).filter_mono nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT hbₐ_mem.2, hev_g, hev_log] with v hv hgv hlogv
    have hcv : cdfPosThreshold Qbar < v := huₐ_mem.1.trans (hbₐ_mem.1.trans hv.1)
    have hv_pos : 0 < v := (cdfPosThreshold_nonneg hF0).trans_lt hcv
    have hFv_pos : 0 < cdf Qbar v := cdf_pos_of_gt_cdfPosThreshold hcv
    have hFv_half : cdf Qbar v < 1 / 2 := (monotone_cdf Qbar hv.2.le).trans_lt hFa_half
    have hb₁_bid := lt_drbsOptimalBidForValue_of_drbsCharG_lt hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0 hlogv (hb₁_bₐ.trans hv.1) hgv
    exact (le_max_left y ((uₐ + bₐ) / 2)).trans_lt hb₁_bid
  · filter_upwards [Ioo_mem_nhdsLT hbₐ_mem.2,
      (((continuousAt_const.sub
        (continuous_cdf_of_withDensity hQbar).continuousAt).log
        (sub_pos.mpr hFa_lt1).ne').neg.tendsto.eventually
        (eventually_gt_nhds hδX_lt)).filter_mono nhdsWithin_le_nhds] with v hv hlog_v
    have hcv : cdfPosThreshold Qbar < v := huₐ_mem.1.trans (hbₐ_mem.1.trans hv.1)
    have hv_pos : 0 < v := (cdfPosThreshold_nonneg hF0).trans_lt hcv
    have hFv_pos : 0 < cdf Qbar v := cdf_pos_of_gt_cdfPosThreshold hcv
    have hFv_half : cdf Qbar v < 1 / 2 := (monotone_cdf Qbar hv.2.le).trans_lt hFa_half
    have hbid_lt := hmono_bid ⟨hv_pos, hFv_pos, hFv_half, hlog_v⟩
      ⟨ha, hFa_pos, hFa_half, hδX_lt⟩ hv.2
    exact hbid_lt.trans hy

private lemma continuousWithinAt_drbsOptimalBidForValue_nhdsGT {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {deltaX v₀ : ℝ} (hδX0 : 0 < deltaX) (hv₀ : 0 < v₀)
    (hFv₀_pos : 0 < cdf Qbar v₀) (hFv₀_half : cdf Qbar v₀ < 1 / 2)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v₀)) :
    Filter.Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
      (𝓝[>] v₀) (𝓝 (drbsOptimalBidForValue Qbar f v₀ deltaX)) := by
  set u₀ := baselineOptimalBid Qbar f v₀
  set b₀ := drbsOptimalBidForValue Qbar f v₀ deltaX
  have hFv₀_lt1 : cdf Qbar v₀ < 1 := hFv₀_half.trans (by norm_num)
  have hu₀_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_lt1
  have hb₀_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hv₀ hFv₀_pos hFv₀_half hδX0 hδX_lt
  have hb₀_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
    hv₀ hFv₀_pos hFv₀_half hδX0.le hδX_lt).2
  have hmono_0 := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_half
  have hmono_bid := strictMonoOn_drbsOptimalBidForValue_left hQbar hf_meas hf_cont hF_lc hF0 hδX0.le
  refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : v₀ < v₀ + 1),
      ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
        (eventually_lt_nhds hFv₀_half)).filter_mono nhdsWithin_le_nhds] with v hv hFv_half
    have hv_pos : 0 < v := hv₀.trans hv.1
    have hFv_pos : 0 < cdf Qbar v := hFv₀_pos.trans_le (monotone_cdf Qbar hv.1.le)
    have hFv_lt1 : cdf Qbar v < 1 := hFv_half.trans (by norm_num)
    have hlog_v : deltaX < -Real.log (1 - cdf Qbar v) := by
      have h1F_pos : 0 < 1 - cdf Qbar v := sub_pos.mpr hFv_lt1
      have h1F_le : 1 - cdf Qbar v ≤ 1 - cdf Qbar v₀ :=
        sub_le_sub_left (monotone_cdf Qbar hv.1.le) 1
      have hlog_le : Real.log (1 - cdf Qbar v) ≤ Real.log (1 - cdf Qbar v₀) :=
        Real.log_le_log h1F_pos h1F_le
      exact hδX_lt.trans_le (neg_le_neg hlog_le)
    have hbid_gt := hmono_bid ⟨hv₀, hFv₀_pos, hFv₀_half, hδX_lt⟩
      ⟨hv_pos, hFv_pos, hFv_half, hlog_v⟩ hv.1
    exact hy.trans hbid_gt
  · set b₂ := min y ((b₀ + v₀) / 2)
    have hb₀_b₂ : b₀ < b₂ := lt_min hy (by linarith [hb₀_mem.2])
    have hb₂_v₀ : b₂ < v₀ := min_lt_of_right_lt (by linarith [hb₀_mem.2])
    have hu₀_b₂ : u₀ < b₂ := hb₀_mem.1.trans hb₀_b₂
    have hcb₂ : cdfPosThreshold Qbar < b₂ := hu₀_mem.1.trans hu₀_b₂
    have hL_gt : 1 < baselineShadeRatio Qbar f v₀ b₂ := by
      rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
        hv₀ hFv₀_pos hFv₀_lt1]
      exact strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
        hFv₀_lt1 hu₀_mem ⟨hcb₂, hb₂_v₀⟩ hu₀_b₂
    have hg_gt : deltaX < drbsCharG Qbar f v₀ b₂ := by
      rw [← hb₀_eq]
      exact hmono_0 ⟨hb₀_mem.1.le, hb₀_mem.2⟩ ⟨hu₀_b₂.le, hb₂_v₀⟩ hb₀_b₂
    have hcont_L :=
      continuousAt_baselineShadeRatio_left hQbar hf_meas hf_cont hF_lc hF0 hFv₀_lt1 hcb₂ hb₂_v₀
    have hcont_g := continuousAt_drbsCharG_left hQbar hf_meas hf_cont hF_lc hF0
      hv₀ hFv₀_pos hFv₀_lt1 hu₀_b₂ hb₂_v₀
    have hev_L : ∀ᶠ v in 𝓝[>] v₀, 1 < baselineShadeRatio Qbar f v b₂ :=
      (hcont_L.tendsto.eventually (eventually_gt_nhds hL_gt)).filter_mono nhdsWithin_le_nhds
    have hev_g : ∀ᶠ v in 𝓝[>] v₀, deltaX < drbsCharG Qbar f v b₂ :=
      (hcont_g.tendsto.eventually (eventually_gt_nhds hg_gt)).filter_mono nhdsWithin_le_nhds
    have hev_F : ∀ᶠ v in 𝓝[>] v₀, cdf Qbar v < 1 / 2 :=
      ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
        (eventually_lt_nhds hFv₀_half)).filter_mono nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT (by linarith : v₀ < v₀ + 1), hev_L, hev_g, hev_F] with
      v hv hLv hgv hFv_half
    have hv_pos : 0 < v := hv₀.trans hv.1
    have hFv_pos : 0 < cdf Qbar v := hFv₀_pos.trans_le (monotone_cdf Qbar hv.1.le)
    have hFv_lt1 : cdf Qbar v < 1 := hFv_half.trans (by norm_num)
    have hlog_v : deltaX < -Real.log (1 - cdf Qbar v) := by
      have h1F_pos : 0 < 1 - cdf Qbar v := sub_pos.mpr hFv_lt1
      have h1F_le : 1 - cdf Qbar v ≤ 1 - cdf Qbar v₀ :=
        sub_le_sub_left (monotone_cdf Qbar hv.1.le) 1
      have hlog_le : Real.log (1 - cdf Qbar v) ≤ Real.log (1 - cdf Qbar v₀) :=
        Real.log_le_log h1F_pos h1F_le
      exact hδX_lt.trans_le (neg_le_neg hlog_le)
    have hbid_lt := drbsOptimalBidForValue_lt_of_lt_drbsCharG hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0 hlog_v hcb₂ (hb₂_v₀.trans hv.1) hLv hgv
    exact hbid_lt.trans_le (min_le_left y ((b₀ + v₀) / 2))

/-- **Pointwise continuity of `drbsOptimalBidForValue` in $\bar{v}$**: for fixed $\delta_X \ge 0$,
$\bar{v} \mapsto \mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ \bar{v}\ \delta_X$ is continuous at
every $\bar{v}_0 > 0$ satisfying $0 < F(\bar{v}_0) < 1 / 2$ and
$\delta_X < -\log(1 - F(\bar{v}_0))$. -/
theorem continuousAt_drbsOptimalBidForValue {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {deltaX v₀ : ℝ} (hδX0 : 0 ≤ deltaX) (hv₀ : 0 < v₀)
    (hFv₀_pos : 0 < cdf Qbar v₀) (hFv₀_half : cdf Qbar v₀ < 1 / 2)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v₀)) :
    ContinuousAt (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX) v₀ := by
  rcases hδX0.eq_or_lt with rfl | hδX_pos
  · have hFv₀_lt1 : cdf Qbar v₀ < 1 := hFv₀_half.trans (by norm_num)
    have hca : cdfPosThreshold Qbar < v₀ := cdfPosThreshold_lt hQbar hF0 hFv₀_pos
    have hu₀_mem :=
      baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_lt1
    have hleft : Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar 0)
        (𝓝[<] v₀) (𝓝 (drbsOptimalBidForValue Qbar f v₀ 0)) := by
      rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_half]
      refine (tendsto_baselineOptimalBid_nhdsLT hQbar hf_meas hf_cont hF_lc hF0
        hv₀ hFv₀_pos hFv₀_lt1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hca,
        ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
          (eventually_lt_nhds hFv₀_half)).filter_mono nhdsWithin_le_nhds] with v hv hFv_half
      exact (drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0
        ((cdfPosThreshold_nonneg hF0).trans_lt hv.1)
        (cdf_pos_of_gt_cdfPosThreshold hv.1) hFv_half).symm
    have hright : Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar 0)
        (𝓝[>] v₀) (𝓝 (drbsOptimalBidForValue Qbar f v₀ 0)) := by
      set u₀ := baselineOptimalBid Qbar f v₀
      rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_half]
      refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT (by linarith : v₀ < v₀ + 1),
          ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
            (eventually_lt_nhds hFv₀_half)).filter_mono nhdsWithin_le_nhds] with v hv hFv_half
        have hv_pos : 0 < v := hv₀.trans hv.1
        have hFv_pos : 0 < cdf Qbar v := hFv₀_pos.trans_le (monotone_cdf Qbar hv.1.le)
        rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0
          hv_pos hFv_pos hFv_half]
        exact hy.trans (strictMonoOn_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
          ⟨hv₀, hFv₀_pos, hFv₀_lt1⟩ ⟨hv_pos, hFv_pos, hFv_half.trans (by norm_num)⟩ hv.1)
      · set b₂ := min y ((u₀ + v₀) / 2)
        have hu₀_b₂ : u₀ < b₂ := lt_min hy (by linarith [hu₀_mem.2])
        have hb₂_v₀ : b₂ < v₀ := min_lt_of_right_lt (by linarith [hu₀_mem.2])
        have hcb₂ : cdfPosThreshold Qbar < b₂ := hu₀_mem.1.trans hu₀_b₂
        have hL_gt : 1 < baselineShadeRatio Qbar f v₀ b₂ := by
          rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
            hv₀ hFv₀_pos hFv₀_lt1]
          exact strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
            hFv₀_lt1 hu₀_mem ⟨hcb₂, hb₂_v₀⟩ hu₀_b₂
        have hcont_L :=
          continuousAt_baselineShadeRatio_left hQbar hf_meas hf_cont hF_lc hF0 hFv₀_lt1 hcb₂ hb₂_v₀
        filter_upwards [Ioo_mem_nhdsGT (by linarith : v₀ < v₀ + 1),
          (hcont_L.tendsto.eventually (eventually_gt_nhds hL_gt)).filter_mono nhdsWithin_le_nhds,
          ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
            (eventually_lt_nhds hFv₀_half)).filter_mono nhdsWithin_le_nhds] with
          v hv hLv hFv_half
        have hv_pos : 0 < v := hv₀.trans hv.1
        have hFv_pos : 0 < cdf Qbar v := hFv₀_pos.trans_le (monotone_cdf Qbar hv.1.le)
        have hFv_lt1 : cdf Qbar v < 1 := hFv_half.trans (by norm_num)
        rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0
          hv_pos hFv_pos hFv_half]
        have hu_mem :=
          baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv_pos hFv_pos hFv_lt1
        have hrat_u :=
          baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
            hv_pos hFv_pos hFv_lt1
        have hmono_L :=
          strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hFv_lt1
        have hlt_b₂ : baselineOptimalBid Qbar f v < b₂ :=
          (hmono_L.lt_iff_lt hu_mem ⟨hcb₂, hb₂_v₀.trans hv.1⟩).mp (by linarith)
        exact hlt_b₂.trans_le (min_le_left y ((u₀ + v₀) / 2))
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩
  · exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨continuousWithinAt_drbsOptimalBidForValue_nhdsLT hQbar hf_meas hf_cont hF_lc hF0
        hδX_pos hv₀ hFv₀_pos hFv₀_half hδX_lt,
       continuousWithinAt_drbsOptimalBidForValue_nhdsGT hQbar hf_meas hf_cont hF_lc hF0
        hδX_pos hv₀ hFv₀_pos hFv₀_half hδX_lt⟩

/-- **Global continuity of `drbsOptimalBidForValue` in $\bar{v}$**: for every fixed
$\delta_X \ge 0$, $\bar{v} \mapsto \mathrm{drbsOptimalBidForValue}\ \bar{Q}\ f\ \bar{v}\ \delta_X$
is continuous on $\{\bar{v} \ge 0 \mid F(\bar{v}) < 1/2\}$. -/
theorem continuousOn_drbsOptimalBidForValue {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {deltaX : ℝ} (hδX0 : 0 ≤ deltaX) :
    ContinuousOn (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
      {vbar : ℝ | 0 ≤ vbar ∧ cdf Qbar vbar < 1 / 2} := by
  set S : Set ℝ := {vbar : ℝ | 0 ≤ vbar ∧ cdf Qbar vbar < 1 / 2}
  intro v₀ hv₀
  rcases hv₀.1.eq_or_lt with rfl | hv₀_pos
  · rw [ContinuousWithinAt, drbsOptimalBidForValue_of_le hF0 le_rfl deltaX]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      continuousWithinAt_id ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v _
      exact drbsOptimalBidForValue_nonneg hF0 v deltaX
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact drbsOptimalBidForValue_le_self hv.1 deltaX
  · have hFv₀_lt1 : cdf Qbar v₀ < 1 := hv₀.2.trans (by norm_num)
    rcases lt_trichotomy deltaX (-Real.log (1 - cdf Qbar v₀)) with hlt | heq | hgt
    · have hFv₀_pos : 0 < cdf Qbar v₀ := by
        rcases hδX0.eq_or_lt with rfl | hδX_pos
        · by_contra! hle
          have h0 : cdf Qbar v₀ = 0 := le_antisymm hle (cdf_nonneg Qbar v₀)
          rw [h0, sub_zero, Real.log_one, neg_zero] at hlt
          linarith
        · exact cdf_pos_of_lt_neg_log hδX_pos hlt
      exact (continuousAt_drbsOptimalBidForValue hQbar hf_meas hf_cont hF_lc hF0
        hδX0 hv₀_pos hFv₀_pos hv₀.2 hlt).continuousWithinAt
    · have hv₀_eq : drbsOptimalBidForValue Qbar f v₀ deltaX = v₀ :=
        drbsOptimalBidForValue_eq_self_of_neg_log_le hQbar hf_meas hf_cont hF_lc hF0
          hv₀.1 hv₀.2 hδX0 heq.ge
      have hleft : Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
          (𝓝[<] v₀) (𝓝 (drbsOptimalBidForValue Qbar f v₀ deltaX)) := by
        rw [hv₀_eq]
        refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hv₀_pos] with v hv
        have hFv_half : cdf Qbar v < 1 / 2 := (monotone_cdf Qbar hv.2.le).trans_lt hv₀.2
        have h1F_pos : 0 < 1 - cdf Qbar v₀ := sub_pos.mpr hFv₀_lt1
        have hlog_le : -Real.log (1 - cdf Qbar v) ≤ deltaX := by
          have hle := Real.log_le_log h1F_pos (sub_le_sub_left (monotone_cdf Qbar hv.2.le) 1)
          linarith
        exact (drbsOptimalBidForValue_eq_self_of_neg_log_le hQbar hf_meas hf_cont hF_lc hF0
          hv.1.le hFv_half hδX0 hlog_le).symm
      have hright : Tendsto (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX)
          (𝓝[>] v₀) (𝓝 (drbsOptimalBidForValue Qbar f v₀ deltaX)) := by
        rw [hv₀_eq]
        rcases hδX0.eq_or_lt with rfl | hδX_pos
        · have hFv₀_zero : cdf Qbar v₀ = 0 := by
            have h1F_pos : 0 < 1 - cdf Qbar v₀ := sub_pos.mpr hFv₀_lt1
            have hlog0 : Real.log (1 - cdf Qbar v₀) = 0 := by linarith
            have h1F_one : 1 - cdf Qbar v₀ = 1 := (Real.log_eq_zero.mp hlog0).resolve_left
              h1F_pos.ne' |>.resolve_right (by linarith)
            linarith
          have hv₀_le_c : v₀ ≤ cdfPosThreshold Qbar := by
            by_contra! hlt_c
            linarith [cdf_pos_of_gt_cdfPosThreshold hlt_c]
          rcases hv₀_le_c.eq_or_lt with rfl | hv₀_lt_c
          · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
            · filter_upwards [Ioo_mem_nhdsGT (by linarith :
                cdfPosThreshold Qbar < cdfPosThreshold Qbar + 1),
                ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
                  (eventually_lt_nhds hv₀.2)).filter_mono nhdsWithin_le_nhds] with v hv hFv_half
              have hv_pos : 0 < v := (cdfPosThreshold_nonneg hF0).trans_lt hv.1
              have hFv_pos : 0 < cdf Qbar v := cdf_pos_of_gt_cdfPosThreshold hv.1
              rw [drbsOptimalBidForValue_zero_right hQbar hf_meas hf_cont hF_lc hF0
                hv_pos hFv_pos hFv_half]
              exact (baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
                hv_pos hFv_pos (hFv_half.trans (by norm_num))).1.le
            · filter_upwards [self_mem_nhdsWithin] with v hv
              exact drbsOptimalBidForValue_le_self ((cdfPosThreshold_nonneg hF0).trans hv.le) 0
          · refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hv₀_lt_c] with v hv
            have hFv0 : cdf Qbar v = 0 := cdf_eq_zero_of_lt_cdfPosThreshold hF0 hv.2
            have hlog0 : -Real.log (1 - cdf Qbar v) ≤ 0 := by simp [hFv0]
            exact (drbsOptimalBidForValue_eq_self_of_neg_log_le hQbar hf_meas hf_cont hF_lc hF0
              (hv₀_pos.trans hv.1).le (by simp [hFv0]) le_rfl hlog0).symm
        · have hFv₀_pos : 0 < cdf Qbar v₀ :=
            cdf_pos_of_lt_neg_log (half_pos hδX_pos) ((half_lt_self hδX_pos).trans_eq heq)
          have hcv₀ : cdfPosThreshold Qbar < v₀ := cdfPosThreshold_lt hQbar hF0 hFv₀_pos
          have hu₀_mem :=
            baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_lt1
          have hmono_0 :=
            strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hv₀.2
          have hlim_0 :=
            tendsto_drbsCharG_nhdsLT hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_lt1
          refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
          · set b₁ := max y ((baselineOptimalBid Qbar f v₀ + v₀) / 2)
            have hu₀_b₁ : baselineOptimalBid Qbar f v₀ < b₁ :=
              lt_max_of_lt_right (by linarith [hu₀_mem.2])
            have hb₁_v₀ : b₁ < v₀ := max_lt hy (by linarith [hu₀_mem.2])
            let b' : ℝ := (b₁ + v₀) / 2
            have hbb' : b₁ < b' := by dsimp [b']; linarith
            have hb'v : b' < v₀ := by dsimp [b']; linarith
            have hb'_mem : b' ∈ Set.Ico (baselineOptimalBid Qbar f v₀) v₀ :=
              ⟨hu₀_b₁.le.trans hbb'.le, hb'v⟩
            have hg_lt' : drbsCharG Qbar f v₀ b₁ < drbsCharG Qbar f v₀ b' :=
              hmono_0 ⟨hu₀_b₁.le, hb₁_v₀⟩ hb'_mem hbb'
            have hle_lim : drbsCharG Qbar f v₀ b' ≤ -Real.log (1 - cdf Qbar v₀) := by
              refine ge_of_tendsto hlim_0 ?_
              filter_upwards [Ioo_mem_nhdsLT hb'v] with x hx
              exact hmono_0.monotoneOn hb'_mem ⟨hb'_mem.1.trans hx.1.le, hx.2⟩ hx.1.le
            have hg_lt : drbsCharG Qbar f v₀ b₁ < deltaX := by linarith
            have hcont_g := continuousAt_drbsCharG_left hQbar hf_meas hf_cont hF_lc hF0
              hv₀_pos hFv₀_pos hFv₀_lt1 hu₀_b₁ hb₁_v₀
            filter_upwards [Ioo_mem_nhdsGT (by linarith : v₀ < v₀ + 1),
              (hcont_g.tendsto.eventually (eventually_lt_nhds hg_lt)).filter_mono
                nhdsWithin_le_nhds,
              ((continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
                (eventually_lt_nhds hv₀.2)).filter_mono nhdsWithin_le_nhds] with
              v hv hgv hFv_half
            have hv_pos : 0 < v := hv₀_pos.trans hv.1
            have hFv_pos : 0 < cdf Qbar v := hFv₀_pos.trans_le (monotone_cdf Qbar hv.1.le)
            have hFv_lt1 : cdf Qbar v < 1 := hFv_half.trans (by norm_num)
            have hF_lt_F : cdf Qbar v₀ < cdf Qbar v :=
              strictMonoOn_cdf_Icc hQbar hf_meas hf_cont hF_lc hF0 hFv_lt1
                ⟨hcv₀.le, hv.1.le⟩ ⟨(hcv₀.trans hv.1).le, le_rfl⟩ hv.1
            have hlog_v : deltaX < -Real.log (1 - cdf Qbar v) := by
              have hlt_log := Real.log_lt_log (sub_pos.mpr hFv_lt1) (sub_lt_sub_left hF_lt_F 1)
              linarith
            have hb₁_bid := lt_drbsOptimalBidForValue_of_drbsCharG_lt hQbar hf_meas hf_cont
              hF_lc hF0 hv_pos hFv_pos hFv_half hδX_pos hlog_v (hb₁_v₀.trans hv.1) hgv
            exact (le_max_left y ((baselineOptimalBid Qbar f v₀ + v₀) / 2)).trans_lt hb₁_bid
          · filter_upwards [Ioo_mem_nhdsGT hy] with v hv
            exact (drbsOptimalBidForValue_le_self (hv₀_pos.trans hv.1).le deltaX).trans_lt hv.2
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hcont_log : ContinuousAt (fun v ↦ -Real.log (1 - cdf Qbar v)) v₀ :=
        (((continuousAt_const.sub
          (continuous_cdf_of_withDensity hQbar).continuousAt).log
          (sub_pos.mpr hFv₀_lt1).ne')).neg
      have hcont_at : ContinuousAt (fun vbar ↦ drbsOptimalBidForValue Qbar f vbar deltaX) v₀ := by
        refine continuousAt_id.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hv₀_pos,
          hcont_log.tendsto.eventually (eventually_lt_nhds hgt),
          (continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.eventually
            (eventually_lt_nhds hv₀.2)] with v hv hlog_v hFv_half
        exact drbsOptimalBidForValue_eq_self_of_neg_log_le hQbar hf_meas hf_cont hF_lc hF0
          hv.le hFv_half hδX0 hlog_v.le
      exact hcont_at.continuousWithinAt

private noncomputable def valueKLRateOrderIso {pbar : ℝ} (hp0 : 0 < pbar) (hp1 : pbar < 1) :
    Set.Icc (0 : ℝ) pbar ≃o (Set.Icc (0 : ℝ) (-Real.log (1 - pbar)))ᵒᵈ where
  toFun p := OrderDual.toDual ⟨valueKLRate pbar p.1, by
    have hanti := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn
    have hlo : valueKLRate pbar pbar ≤ valueKLRate pbar p.1 := hanti p.2 ⟨hp0.le, le_rfl⟩ p.2.2
    have hhi : valueKLRate pbar p.1 ≤ valueKLRate pbar 0 := hanti ⟨le_rfl, hp0.le⟩ p.2 p.2.1
    rw [valueKLRate_self hp0.ne' (sub_pos.mpr hp1).ne'] at hlo
    rw [valueKLRate_zero] at hhi
    exact ⟨hlo, hhi⟩⟩
  invFun δ := ⟨drbsWorstCaseClickProb pbar (OrderDual.ofDual δ).1,
    drbsWorstCaseClickProb_nonneg pbar (OrderDual.ofDual δ).1,
    drbsWorstCaseClickProb_le_self hp0.le hp1.le⟩
  left_inv p := by
    ext
    dsimp only [OrderDual.ofDual_toDual]
    rcases p.2.1.eq_or_lt with hp_eq | hp_pos
    · rw [← hp_eq, valueKLRate_zero]
      exact drbsWorstCaseClickProb_eq_zero_of_le hp0.le hp1 le_rfl
    · have hlt : valueKLRate pbar p.1 < -Real.log (1 - pbar) := by
        rw [← valueKLRate_zero]
        exact strictAntiOn_valueKLRate hp0 hp1 ⟨le_rfl, hp0.le⟩ p.2 hp_pos
      have hnonneg : 0 ≤ valueKLRate pbar p.1 := by
        have hlo := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn p.2 ⟨hp0.le, le_rfl⟩ p.2.2
        rwa [valueKLRate_self hp0.ne' (sub_pos.mpr hp1).ne'] at hlo
      exact (drbsWorstCaseClickProb_eq_iff_valueKLRate hp0 hp1 hnonneg hlt p.2).mpr rfl
  right_inv δ := by
    apply OrderDual.ofDual.injective
    ext
    change valueKLRate pbar (drbsWorstCaseClickProb pbar (OrderDual.ofDual δ).1) =
      (OrderDual.ofDual δ).1
    have hδ0 : 0 ≤ (OrderDual.ofDual δ).1 := (OrderDual.ofDual δ).2.1
    have hδ_le : (OrderDual.ofDual δ).1 ≤ -Real.log (1 - pbar) := (OrderDual.ofDual δ).2.2
    rcases hδ_le.eq_or_lt with hδ_eq | hδ_lt
    · rw [hδ_eq, drbsWorstCaseClickProb_eq_zero_of_le hp0.le hp1 le_rfl, valueKLRate_zero]
    · exact valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδ0 hδ_lt
  map_rel_iff' {p₁ p₂} := by
    change valueKLRate pbar p₂.1 ≤ valueKLRate pbar p₁.1 ↔ p₁ ≤ p₂
    exact (strictAntiOn_valueKLRate hp0 hp1).le_iff_ge p₂.2 p₁.2

/-- **Continuity of the worst-case click probability $\tilde{p}(\delta_V)$**: for fixed
$\bar{p} \in (0, 1)$, $\delta_V \mapsto \mathrm{drbsWorstCaseClickProb}\ \bar{p}\ \delta_V$ is
continuous on $[0, -\log(1 - \bar{p})]$. -/
theorem continuousOn_drbsWorstCaseClickProb_right {pbar : ℝ} (hp0 : 0 < pbar)
    (hp1 : pbar < 1) :
    ContinuousOn (drbsWorstCaseClickProb pbar) (Set.Icc 0 (-Real.log (1 - pbar))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp
    ((valueKLRateOrderIso hp0 hp1).toHomeomorph.symm.continuous.comp continuous_toDual)

/-- **Continuity of the DRBS optimal bid in $\delta_V$**: for fixed $a > 0$, $\bar{p} \in (0, 1)$,
and $\delta_X \ge 0$, $\delta_V \mapsto b^*(a, \bar{p}, \delta_V, \delta_X)$ is continuous on
$\{\delta_V \in [0, -\log(1 - \bar{p})] \mid F(\bar{v}(\delta_V)) < 1/2\}$. -/
theorem continuousOn_drbsOptimalBid_deltaV {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 ≤ deltaX) :
    ContinuousOn (fun deltaV ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      {deltaV ∈ Set.Icc 0 (-Real.log (1 - pbar)) |
        cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2} := by
  have hcont_v : ContinuousOn (fun deltaV ↦ drbsWorstCaseValue a pbar deltaV)
      (Set.Icc 0 (-Real.log (1 - pbar))) :=
    continuousOn_const.mul (continuousOn_drbsWorstCaseClickProb_right hp0 hp1)
  have hcont_b := continuousOn_drbsOptimalBidForValue hQbar hf_meas hf_cont hF_lc hF0 hδX0
  refine hcont_b.comp (hcont_v.mono fun _ h ↦ h.1) fun _ h ↦ ?_
  exact ⟨drbsWorstCaseValue_nonneg ha.le pbar _, h.2⟩

/-- **Continuity of the DRBS optimal bid on $[0, -\log(1 - \bar{p})]$**: when
$F(a\bar{p}) < 1/2$, $\delta_V \mapsto b^*(a, \bar{p}, \delta_V, \delta_X)$ is continuous on the
entire closed interval $[0, -\log(1 - \bar{p})]$. -/
theorem continuousOn_drbsOptimalBid_deltaV_Icc {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 ≤ deltaX) (hF_half : cdf Qbar (a * pbar) < 1 / 2) :
    ContinuousOn (fun deltaV ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      (Set.Icc 0 (-Real.log (1 - pbar))) := by
  refine (continuousOn_drbsOptimalBid_deltaV hQbar hf_meas hf_cont hF_lc hF0
    ha hp0 hp1 hδX0).mono fun δ hδ ↦ ⟨hδ, ?_⟩
  have hv_le := drbsWorstCaseValue_le_self (deltaV := δ) ha.le hp0.le hp1.le
  exact (monotone_cdf Qbar hv_le).trans_lt hF_half

/-! ### Small-$\bar{p}$ and large-$\bar{p}$ regimes -/

/-- **Zero-bid regime for small click probabilities**: whenever
$0 \le \bar{p} \le 1 - e^{-\delta_V}$ (equivalently $\delta_V \ge r(0) = -\log(1 - \bar{p})$), the
worst-case value vanishes and the DRBS optimal bid is $0$. -/
theorem drbsOptimalBid_eq_zero_of_le_one_sub_exp {Qbar : Measure ℝ} {f : ℝ → ℝ}
    (hF0 : cdf Qbar 0 = 0) (a : ℝ) {pbar deltaV : ℝ}
    (hp0 : 0 ≤ pbar) (hp_le : pbar ≤ 1 - Real.exp (-deltaV)) (deltaX : ℝ) :
    drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 := by
  have hp1 : pbar < 1 := hp_le.trans_lt (sub_lt_self 1 (Real.exp_pos (-deltaV)))
  have hexp_le : Real.exp (-deltaV) ≤ 1 - pbar := by linarith
  have hlog : -Real.log (1 - pbar) ≤ deltaV := by
    have h := Real.log_le_log (Real.exp_pos (-deltaV)) hexp_le
    rw [Real.log_exp] at h
    linarith
  have hv0 : drbsWorstCaseValue a pbar deltaV = 0 :=
    drbsWorstCaseValue_eq_zero_of_le hp0 hp1 hlog
  exact drbsOptimalBid_of_worstCaseValue_eq_zero hF0 hv0 deltaX

/-- **Small-$\bar{p}$ regime**: when $0 < \bar{p} \le 1 - e^{-\delta_V}$ and
$0 < F(a\bar{p}) < 1$, the DRBS policy stops bidding ($b^* = 0$) while the non-robust baseline
policy bids strictly positively. -/
theorem drbsOptimalBid_lt_baselineOptimalBid_small_pbar {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV : ℝ} (ha : 0 < a)
    (hp0 : 0 < pbar) (hp_le : pbar ≤ 1 - Real.exp (-deltaV))
    (hF_pos : 0 < cdf Qbar (a * pbar)) (hF_lt : cdf Qbar (a * pbar) < 1) (deltaX : ℝ) :
    drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 ∧
      drbsOptimalBid Qbar f a pbar deltaV deltaX < baselineOptimalBid Qbar f (a * pbar) := by
  have h_eq := drbsOptimalBid_eq_zero_of_le_one_sub_exp (f := f) hF0 a hp0.le hp_le deltaX
  have hmem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    (mul_pos ha hp0) hF_pos hF_lt
  have hpos : 0 < baselineOptimalBid Qbar f (a * pbar) :=
    (cdfPosThreshold_nonneg hF0).trans_lt hmem.1
  exact ⟨h_eq, h_eq ▸ hpos⟩

/-- **Asymptotic small-$\bar{p}$ regime**: when $\mathrm{cdfPosThreshold}\ \bar{Q} = 0$ and
$F(a) < 1$, for all sufficiently small $\bar{p} > 0$ ($\bar{p} \to 0^+$), the DRBS policy bids $0$
and strictly lower than the baseline policy. -/
theorem eventually_drbsOptimalBid_lt_baselineOptimalBid_nhdsGT_zero {Qbar : Measure ℝ}
    {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) (hc0 : cdfPosThreshold Qbar = 0) {a deltaV : ℝ}
    (ha : 0 < a) (hFa_lt : cdf Qbar a < 1) (hδV : 0 < deltaV) (deltaX : ℝ) :
    ∀ᶠ pbar in 𝓝[>] 0,
      drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 ∧
        drbsOptimalBid Qbar f a pbar deltaV deltaX < baselineOptimalBid Qbar f (a * pbar) := by
  have hthr_pos : 0 < 1 - Real.exp (-deltaV) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδV))
  set m := min (1 - Real.exp (-deltaV)) 1
  have hm_pos : 0 < m := lt_min hthr_pos zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT hm_pos] with pbar hp
  have hp_le : pbar ≤ 1 - Real.exp (-deltaV) := hp.2.le.trans (min_le_left _ _)
  have hp1 : pbar ≤ 1 := hp.2.le.trans (min_le_right _ _)
  have hap_pos : 0 < a * pbar := mul_pos ha hp.1
  have hF_pos : 0 < cdf Qbar (a * pbar) :=
    cdf_pos_of_gt_cdfPosThreshold (hc0.symm ▸ hap_pos)
  have hF_lt : cdf Qbar (a * pbar) < 1 :=
    (monotone_cdf Qbar (mul_le_of_le_one_right ha.le hp1)).trans_lt hFa_lt
  exact drbsOptimalBid_lt_baselineOptimalBid_small_pbar hQbar hf_meas hf_cont hF_lc hF0
    ha hp.1 hp_le hF_pos hF_lt deltaX

/-- **Large-$\bar{p}$ regime**: when $0 < F(a) < 1 / 2$ and
$0 < \delta_X < -\log(1 - F(a))$, as $\bar{p} \to 1^-$, the DRBS policy bids strictly higher than
the non-robust baseline policy. -/
theorem eventually_baselineOptimalBid_lt_drbsOptimalBid_nhdsLT_one {Qbar : Measure ℝ}
    {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a deltaV deltaX : ℝ} (ha : 0 < a) (hδV : 0 ≤ deltaV)
    (hδX0 : 0 < deltaX) (hF_pos_a : 0 < cdf Qbar a) (hF_half_a : cdf Qbar a < 1 / 2)
    (hδX_lt_a : deltaX < -Real.log (1 - cdf Qbar a)) :
    ∀ᶠ pbar in 𝓝[<] 1,
      baselineOptimalBid Qbar f (a * pbar) < drbsOptimalBid Qbar f a pbar deltaV deltaX := by
  have hFa_lt1 : cdf Qbar a < 1 := hF_half_a.trans (by norm_num)
  have h_ap_tendsto : Tendsto (fun pbar : ℝ ↦ a * pbar) (𝓝[<] 1) (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun pbar : ℝ ↦ a * pbar) (𝓝[<] 1) (𝓝 (a * 1)) :=
        (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_one] using h
    · filter_upwards [self_mem_nhdsWithin] with pbar hp
      exact mul_lt_of_lt_one_right ha hp
  have h_base_tendsto : Tendsto (fun pbar : ℝ ↦ baselineOptimalBid Qbar f (a * pbar))
      (𝓝[<] 1) (𝓝 (baselineOptimalBid Qbar f a)) :=
    (tendsto_baselineOptimalBid_nhdsLT hQbar hf_meas hf_cont hF_lc hF0
      ha hF_pos_a hFa_lt1).comp h_ap_tendsto
  have h_vbar_tendsto : Tendsto (fun pbar : ℝ ↦ drbsWorstCaseValue a pbar deltaV)
      (𝓝[<] 1) (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun pbar : ℝ ↦ a * drbsWorstCaseClickProb pbar deltaV)
          (𝓝[<] 1) (𝓝 (a * 1)) :=
        tendsto_const_nhds.mul (tendsto_drbsWorstCaseClickProb_nhdsLT_one hδV)
      simpa only [drbsWorstCaseValue_def, mul_one] using h
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with pbar hp
      have hle : drbsWorstCaseValue a pbar deltaV ≤ a * pbar :=
        drbsWorstCaseValue_le_self ha.le hp.1.le hp.2.le
      exact hle.trans_lt (mul_lt_of_lt_one_right ha hp.2)
  have h_drbs_tendsto : Tendsto (fun pbar : ℝ ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      (𝓝[<] 1) (𝓝 (drbsOptimalBidForValue Qbar f a deltaX)) := by
    change Tendsto (fun pbar : ℝ ↦ drbsOptimalBidForValue Qbar f
      (drbsWorstCaseValue a pbar deltaV) deltaX) (𝓝[<] 1)
      (𝓝 (drbsOptimalBidForValue Qbar f a deltaX))
    exact (continuousWithinAt_drbsOptimalBidForValue_nhdsLT hQbar hf_meas hf_cont hF_lc hF0
      hδX0 ha hF_pos_a hF_half_a hδX_lt_a).comp h_vbar_tendsto
  have h_lim_lt : baselineOptimalBid Qbar f a < drbsOptimalBidForValue Qbar f a deltaX :=
    (drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      ha hF_pos_a hF_half_a hδX0 hδX_lt_a).1
  exact h_base_tendsto.eventually_lt h_drbs_tendsto h_lim_lt

/-- **Click-probability regimes**: with everything fixed except the estimated click probability
$\bar{p}$, the DRBS policy bids strictly lower (in fact $0$) than the baseline policy when $\bar{p}$
is sufficiently close to $0^+$, and bids strictly higher than the baseline policy when $\bar{p}$ is
sufficiently close to $1^-$. -/
theorem drbs_prop_large_and_small_pbar {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) (hc0 : cdfPosThreshold Qbar = 0)
    {a deltaV deltaX : ℝ} (ha : 0 < a) (hδV : 0 < deltaV) (hδX0 : 0 < deltaX)
    (hF_half_a : cdf Qbar a < 1 / 2)
    (hδX_lt_a : deltaX < -Real.log (1 - cdf Qbar a)) :
    (∀ᶠ pbar in 𝓝[>] 0,
      drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 ∧
        drbsOptimalBid Qbar f a pbar deltaV deltaX < baselineOptimalBid Qbar f (a * pbar)) ∧
      (∀ᶠ pbar in 𝓝[<] 1,
        baselineOptimalBid Qbar f (a * pbar) < drbsOptimalBid Qbar f a pbar deltaV deltaX) := by
  have hF_pos_a : 0 < cdf Qbar a := cdf_pos_of_gt_cdfPosThreshold (hc0.symm ▸ ha)
  have hFa_lt1 : cdf Qbar a < 1 := hF_half_a.trans (by norm_num)
  exact ⟨eventually_drbsOptimalBid_lt_baselineOptimalBid_nhdsGT_zero hQbar hf_meas hf_cont
      hF_lc hF0 hc0 ha hFa_lt1 hδV deltaX,
    eventually_baselineOptimalBid_lt_drbsOptimalBid_nhdsLT_one hQbar hf_meas hf_cont
      hF_lc hF0 ha hδV.le hδX0 hF_pos_a hF_half_a hδX_lt_a⟩

end Papers.arxiv_2410_14864

end

end
