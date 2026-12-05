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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Double Distributionally Robust Bid Shading: Implementation, Metrics, and Witnesses

This module formalizes the computational implementation, auction performance metrics, spend-equating
calibration, win-exchange analysis, and concrete distribution witnesses for double distributionally
robust bid shading (DRBS):

* Closed-form representation of the likelihood-ratio multiplier $\eta(b)$ via the lower real
  branch $W_{-1}$ (`Real.lambertWLower`), Chatzigeorgiou's two-sided algebraic--logarithmic
  enclosures `Real.chatzigeorgiouApprox` for $\eta(b)$ and the characteristic function
  `drbsCharGApprox`, and extension of the characteristic root-finding problem to $[0, \bar{v})$
  without computing $\underline{v}$.
* Finite-horizon auction evaluation metrics: winning value `auctionWinningValue`, winning spend
  `auctionWinningSpend`, effective value per dollar spent `effectiveValuePerSpend`, line-level
  percentage improvement `lineImprovementPct`, and spend-weighted improvement
  `weightedImprovementPct`.
* Existence and uniqueness of the spend-equating valuation KL radius
  `existsUnique_spendEquating_deltaV` across a nonempty finite portfolio of ad opportunities.
* The $V/B$ win-exchange theorem (`effectiveValuePerSpend_gt_of_winExchange` and its value-to-spend
  threshold corollary) and positivity of spend-weighted improvements.
* Concrete joint-satisfiability witnesses of all main-theorem hypotheses and strict positivity of
  optimal worst-case surplus on both exponential (`expMeasure 1`) and log-normal
  (`TauCeti.Probability.logNormalMeasure 0 1`) minimum-winning-price distributions, together with
  limit-regime witnesses at $a = 3 / 4$ for `TauCeti.Probability.logNormalMeasure 0 1`.

## Main declarations

* `Papers.«arxiv-2410.14864».drbsEta_eq_neg_mul_lambertWLower`,
  `Papers.«arxiv-2410.14864».chatzigeorgiouApprox_le_drbsEta`,
  `Papers.«arxiv-2410.14864».drbsEta_le_chatzigeorgiouApprox`,
  `Papers.«arxiv-2410.14864».drbsCharGApprox`,
  `Papers.«arxiv-2410.14864».drbsCharGApprox_two_thirds_le_drbsCharG`,
  `Papers.«arxiv-2410.14864».drbsCharG_le_drbsCharGApprox_one`: Lambert $W_{-1}$ formula and
  Chatzigeorgiou bounds.
* `Papers.«arxiv-2410.14864».baselineOptimalBid_le_iff_one_le_baselineShadeRatio`,
  `Papers.«arxiv-2410.14864».drbsCharG_eq_zero_of_le_baselineOptimalBid`,
  `Papers.«arxiv-2410.14864».monotoneOn_drbsCharG_Ico_zero`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsCharG_Ico_zero`,
  `Papers.«arxiv-2410.14864».existsUnique_drbsCharG_eq_Icc_zero`,
  `Papers.«arxiv-2410.14864».drbsOptimalBidForValue_eq_sSup_zero`: extended $[0, \bar{v})$
  bisection formulation.
* `Papers.«arxiv-2410.14864».auctionWinningValue`,
  `Papers.«arxiv-2410.14864».auctionWinningSpend`,
  `Papers.«arxiv-2410.14864».effectiveValuePerSpend`,
  `Papers.«arxiv-2410.14864».lineImprovementPct`,
  `Papers.«arxiv-2410.14864».weightedImprovementPct`,
  `Papers.«arxiv-2410.14864».existsUnique_spendEquating_deltaV`,
  `Papers.«arxiv-2410.14864».effectiveValuePerSpend_gt_of_winExchange`,
  `Papers.«arxiv-2410.14864».weightedImprovementPct_pos_of_pos`: evaluation metrics, spend
  equating, and win-exchange analysis.
* `Papers.«arxiv-2410.14864».drbs_hypotheses_witness_expMeasure`,
  `Papers.«arxiv-2410.14864».drbs_hypotheses_witness_logNormalMeasure`: concrete joint
  satisfiability witnesses on exponential and log-normal distributions.

## Source correspondence

* Section 2.3 (`Efficient implementation`), Section 3.2 (`Metric`), Section 3.3 (`Choice of radii`),
  and Section 4.2 (`V/B analysis`) of Qu et al., *Double Distributionally Robust Bid Shading for
  First Price Auctions* (`arXiv:2410.14864v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_14864

/-! ### Lambert $W_{-1}$ representation and Chatzigeorgiou bounds -/

/-- Closed-form expression for the likelihood-ratio multiplier $\eta(b)$ in terms of the lower real
branch $W_{-1}$ (`Real.lambertWLower`) whenever $1 < L(b)$. -/
theorem drbsEta_eq_neg_mul_lambertWLower {Qbar : Measure ℝ} {f : ℝ → ℝ} {vbar b : ℝ}
    (hL : 1 < baselineShadeRatio Qbar f vbar b) :
    drbsEta Qbar f vbar b =
      -baselineShadeRatio Qbar f vbar b *
        Real.lambertWLower
          (-Real.exp (-1 / baselineShadeRatio Qbar f vbar b) /
            baselineShadeRatio Qbar f vbar b) :=
  Real.logMeanOneInv_eq_neg_mul_lambertWLower hL

/-- Chatzigeorgiou's lower algebraic--logarithmic bound on $\eta(b)$ for $1 \le L(b)$. -/
theorem chatzigeorgiouApprox_le_drbsEta {Qbar : Measure ℝ} {f : ℝ → ℝ} {vbar b : ℝ}
    (hL : 1 ≤ baselineShadeRatio Qbar f vbar b) :
    Real.chatzigeorgiouApprox (2 / 3) (baselineShadeRatio Qbar f vbar b) ≤
      drbsEta Qbar f vbar b :=
  Real.chatzigeorgiouApprox_le_logMeanOneInv_of_one_le hL

/-- Chatzigeorgiou's upper algebraic--logarithmic bound on $\eta(b)$ for $1 \le L(b)$. -/
theorem drbsEta_le_chatzigeorgiouApprox {Qbar : Measure ℝ} {f : ℝ → ℝ} {vbar b : ℝ}
    (hL : 1 ≤ baselineShadeRatio Qbar f vbar b) :
    drbsEta Qbar f vbar b ≤
      Real.chatzigeorgiouApprox 1 (baselineShadeRatio Qbar f vbar b) :=
  Real.logMeanOneInv_le_chatzigeorgiouApprox_of_one_le hL

private lemma one_le_baselineShadeRatio_of_mem_Ico {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :
    1 ≤ baselineShadeRatio Qbar f vbar b := by
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt]
  exact (strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
    hF_lt).monotoneOn hunder ⟨hunder.1.trans_le hb.1, hb.2⟩ hb.1

/-- Chatzigeorgiou's lower bound on $\eta(b)$ for every $b \in [\underline{v}, \bar{v})$. -/
theorem chatzigeorgiouApprox_le_drbsEta_of_mem_Ico {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :
    Real.chatzigeorgiouApprox (2 / 3) (baselineShadeRatio Qbar f vbar b) ≤
      drbsEta Qbar f vbar b :=
  chatzigeorgiouApprox_le_drbsEta
    (one_le_baselineShadeRatio_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb)

/-- Chatzigeorgiou's upper bound on $\eta(b)$ for every $b \in [\underline{v}, \bar{v})$. -/
theorem drbsEta_le_chatzigeorgiouApprox_of_mem_Ico {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :
    drbsEta Qbar f vbar b ≤
      Real.chatzigeorgiouApprox 1 (baselineShadeRatio Qbar f vbar b) :=
  drbsEta_le_chatzigeorgiouApprox
    (one_le_baselineShadeRatio_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb)

private lemma one_le_chatzigeorgiouApprox_of_nonneg {c y : ℝ} (hc : 0 ≤ c) (hy : 1 ≤ y) :
    1 ≤ Real.chatzigeorgiouApprox c y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hlog : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
  rw [Real.log_inv, inv_eq_one_div] at hlog
  have h1 : 1 ≤ 1 + √2 * √(1 / y + Real.log y - 1) + c * (1 / y + Real.log y - 1) := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / y + Real.log y - 1)]
  rw [Real.chatzigeorgiouApprox_def]
  nlinarith

/-- Parametric approximation of the characteristic function $g(b)$ obtained by replacing $\eta(b)$
with Chatzigeorgiou's family `Real.chatzigeorgiouApprox c (baselineShadeRatio Qbar f vbar b)`. -/
@[expose] def drbsCharGApprox (c : ℝ) (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) : ℝ :=
  drbsKernelG (cdf Qbar b) (Real.chatzigeorgiouApprox c (baselineShadeRatio Qbar f vbar b))

/-- Defining formula for `drbsCharGApprox`. -/
theorem drbsCharGApprox_def (c : ℝ) (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    drbsCharGApprox c Qbar f vbar b =
      drbsKernelG (cdf Qbar b) (Real.chatzigeorgiouApprox c (baselineShadeRatio Qbar f vbar b)) :=
  rfl

private lemma drbsKernelG_cdf_le_of_le {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b η₁ η₂ : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) (hη₁ : 1 ≤ η₁) (hη : η₁ ≤ η₂) :
    drbsKernelG (cdf Qbar b) η₁ ≤ drbsKernelG (cdf Qbar b) η₂ := by
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  exact (strictMonoOn_drbsKernelG_right (cdf_pos_of_gt_cdfPosThreshold (hunder.1.trans_le hb.1))
    ((monotone_cdf Qbar hb.2.le).trans_lt hF_lt)).monotoneOn hη₁ (hη₁.trans hη) hη

/-- Lower Chatzigeorgiou bracket (`c = 2 / 3`) on the characteristic function $g(b)$ for
$b \in [\underline{v}, \bar{v})$. -/
theorem drbsCharGApprox_two_thirds_le_drbsCharG {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :
    drbsCharGApprox (2 / 3) Qbar f vbar b ≤ drbsCharG Qbar f vbar b := by
  have hL1 :=
    one_le_baselineShadeRatio_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb
  rw [drbsCharGApprox_def, drbsCharG_eq_kernelG]
  exact drbsKernelG_cdf_le_of_le hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb
    (one_le_chatzigeorgiouApprox_of_nonneg (by norm_num) hL1) (chatzigeorgiouApprox_le_drbsEta hL1)

/-- Upper Chatzigeorgiou bracket (`c = 1`) on the characteristic function $g(b)$ for
$b \in [\underline{v}, \bar{v})$. -/
theorem drbsCharG_le_drbsCharGApprox_one {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :
    drbsCharG Qbar f vbar b ≤ drbsCharGApprox 1 Qbar f vbar b := by
  have hL1 :=
    one_le_baselineShadeRatio_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb
  rw [drbsCharG_eq_kernelG, drbsCharGApprox_def]
  exact drbsKernelG_cdf_le_of_le hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt hb
    (Real.one_le_logMeanOneInv hL1) (drbsEta_le_chatzigeorgiouApprox hL1)

/-! ### Extended $[0, \bar{v})$ bisection without computing $\underline{v}$ -/

/-- Order equivalence $\underline{v} \le b \iff 1 \le L(b)$ on $(c, \bar{v})$ allowing bisection on
$[0, \bar{v})$ to detect the active region without precomputing $\underline{v}$. -/
theorem baselineOptimalBid_le_iff_one_le_baselineShadeRatio {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ∈ Set.Ioo (cdfPosThreshold Qbar) vbar) :
    baselineOptimalBid Qbar f vbar ≤ b ↔ 1 ≤ baselineShadeRatio Qbar f vbar b := by
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hiff := (strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
    hF_lt).le_iff_le hunder hb
  rwa [baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt,
    iff_comm] at hiff

/-- Vanishing of the characteristic function $g(b) = 0$ for all $b \le \underline{v}$. -/
theorem drbsCharG_eq_zero_of_le_baselineOptimalBid {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar b : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1)
    (hb : b ≤ baselineOptimalBid Qbar f vbar) :
    drbsCharG Qbar f vbar b = 0 := by
  set c := cdfPosThreshold Qbar
  have hη1 : drbsEta Qbar f vbar b = 1 := by
    rcases le_or_gt b c with hbc | hcb
    · have hFb0 : cdf Qbar b = 0 := by
        rcases eq_or_lt_of_le hbc with rfl | hlt
        · exact cdf_cdfPosThreshold_eq_zero hQbar hF0
        · exact cdf_eq_zero_of_lt_cdfPosThreshold hF0 hlt
      rw [drbsEta_def, baselineShadeRatio_def, hFb0, zero_div, Real.logMeanOneInv_of_le_one
        zero_le_one]
    · have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
      have hL_le : baselineShadeRatio Qbar f vbar b ≤ 1 := by
        rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
          hvbar hF_pos hF_lt]
        exact (strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
          hF_lt).monotoneOn ⟨hcb, hb.trans_lt hunder.2⟩ hunder hb
      exact Real.logMeanOneInv_of_le_one hL_le
  rw [drbsCharG_eq_kernelG, hη1, drbsKernelG_one]

/-- Global monotonicity of the extended characteristic function $g$ on $[0, \bar{v})$. -/
theorem monotoneOn_drbsCharG_Ico_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2) :
    MonotoneOn (drbsCharG Qbar f vbar) (Set.Ico 0 vbar) := by
  have hF_lt : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  set vunder := baselineOptimalBid Qbar f vbar
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hstrict := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
  have hg_under :=
    drbsCharG_baselineOptimalBid_eq_zero hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hzero : ∀ x ≤ vunder, drbsCharG Qbar f vbar x = 0 := fun x hx ↦
    drbsCharG_eq_zero_of_le_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      hvbar hF_pos hF_lt hx
  intro b₁ hb₁ b₂ hb₂ h12
  rcases le_or_gt b₂ vunder with hle₂ | hlt₂
  · rw [hzero b₁ (h12.trans hle₂), hzero b₂ hle₂]
  · rcases le_or_gt b₁ vunder with hle₁ | hlt₁
    · rw [hzero b₁ hle₁, ← hg_under]
      exact (hstrict ⟨le_rfl, hunder.2⟩ ⟨hlt₂.le, hb₂.2⟩ hlt₂).le
    · exact hstrict.monotoneOn ⟨hlt₁.le, hb₁.2⟩ ⟨hlt₂.le, hb₂.2⟩ h12

/-- Global continuity of the extended characteristic function $g$ on $[0, \bar{v})$. -/
theorem continuousOn_drbsCharG_Ico_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1) :
    ContinuousOn (drbsCharG Qbar f vbar) (Set.Ico 0 vbar) := by
  set vunder := baselineOptimalBid Qbar f vbar
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hcont_right := continuousOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hzero_le : ∀ x ≤ vunder, drbsCharG Qbar f vbar x = 0 := fun x hx ↦
    drbsCharG_eq_zero_of_le_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      hvbar hF_pos hF_lt hx
  intro b hb
  rcases lt_trichotomy b vunder with hlt | rfl | hgt
  · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact (hzero_le x hx.le).symm
  · have hleft : ContinuousWithinAt (drbsCharG Qbar f vbar) (Set.Iic vunder) vunder :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x hx ↦ hzero_le x hx)
        (hzero_le vunder le_rfl)
    have hright : ContinuousWithinAt (drbsCharG Qbar f vbar) (Set.Ici vunder) vunder :=
      (hcont_right vunder (left_mem_Ico.mpr hunder.2)).mono_left
        (nhdsWithin_le_of_mem (Ico_mem_nhdsGE hunder.2))
    exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  · exact ((hcont_right.mono Ioo_subset_Ico_self).continuousAt
      (Ioo_mem_nhds hgt hb.2)).continuousWithinAt

/-- Existence and uniqueness of the solution to $g(b) = \delta_X$ on the entire closed interval
$[0, \bar{v}]$ for $0 < \delta_X < -\log(1 - F(\bar{v}))$, eliminating the need to compute
$\underline{v}$. -/
theorem existsUnique_drbsCharG_eq_Icc_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    ∃! b ∈ Set.Icc (0 : ℝ) vbar, drbsCharG Qbar f vbar b = deltaX := by
  have hF_lt : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hunder_nn : 0 ≤ baselineOptimalBid Qbar f vbar :=
    (cdfPosThreshold_nonneg hF0).trans hunder.1.le
  obtain ⟨b, ⟨hb_icc, hgb⟩, hb_uniq⟩ :=
    existsUnique_drbsCharG_eq hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half hδX0 hδX_lt
  refine ⟨b, ⟨⟨hunder_nn.trans hb_icc.1, hb_icc.2⟩, hgb⟩, fun b' ⟨hb'_icc, hgb'⟩ ↦ ?_⟩
  have hle : baselineOptimalBid Qbar f vbar ≤ b' := by
    by_contra! hlt
    have hg0 := drbsCharG_eq_zero_of_le_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      hvbar hF_pos hF_lt hlt.le
    linarith
  exact hb_uniq b' ⟨⟨hle, hb'_icc.2⟩, hgb'⟩

/-- Characterization of `drbsOptimalBidForValue` as the supremum over $[0, \bar{v})$ rather than
$[\underline{v}, \bar{v})$. -/
theorem drbsOptimalBidForValue_eq_sSup_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 ≤ deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    drbsOptimalBidForValue Qbar f vbar deltaX =
      sSup {b ∈ Set.Ico (0 : ℝ) vbar | drbsCharG Qbar f vbar b ≤ deltaX} := by
  have hF_lt : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hunder_nn : 0 ≤ baselineOptimalBid Qbar f vbar :=
    (cdfPosThreshold_nonneg hF0).trans hunder.1.le
  set b_star := drbsOptimalBidForValue Qbar f vbar deltaX
  have hspec := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
    hδX0 hδX_lt
  have hmem : b_star ∈ {b ∈ Set.Ico (0 : ℝ) vbar | drbsCharG Qbar f vbar b ≤ deltaX} :=
    ⟨⟨hunder_nn.trans hspec.1.1, hspec.1.2⟩, hspec.2.le⟩
  have hstrict := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
  have hub : ∀ b ∈ {b ∈ Set.Ico (0 : ℝ) vbar | drbsCharG Qbar f vbar b ≤ deltaX},
      b ≤ b_star := by
    intro b hb
    by_contra! hlt
    have hgt := hstrict hspec.1 ⟨hspec.1.1.trans hlt.le, hb.1.2⟩ hlt
    linarith [hb.2, hspec.2]
  exact le_antisymm (le_csSup ⟨b_star, hub⟩ hmem) (csSup_le ⟨b_star, hmem⟩ hub)

/-! ### Evaluation metrics, spend-equating calibration, and $V/B$ win-exchange theorem -/

/-- Total winning valuation $\sum_{i \in s} v_i \mathbf{1}_{x_i \le b_i}$ collected across a
finite set of ad opportunities. -/
@[expose] def auctionWinningValue {ι : Type*} (s : Finset ι) (v b x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if x i ≤ b i then v i else 0

/-- Defining formula for `auctionWinningValue`. -/
theorem auctionWinningValue_def {ι : Type*} (s : Finset ι) (v b x : ι → ℝ) :
    auctionWinningValue s v b x = ∑ i ∈ s, if x i ≤ b i then v i else 0 := rfl

/-- Total winning spend $\sum_{i \in s} b_i \mathbf{1}_{x_i \le b_i}$ paid across a finite set of
ad opportunities. -/
@[expose] def auctionWinningSpend {ι : Type*} (s : Finset ι) (b x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if x i ≤ b i then b i else 0

/-- Defining formula for `auctionWinningSpend`. -/
theorem auctionWinningSpend_def {ι : Type*} (s : Finset ι) (b x : ι → ℝ) :
    auctionWinningSpend s b x = ∑ i ∈ s, if x i ≤ b i then b i else 0 := rfl

/-- Effective value per unit spend $R = \frac{\sum_i v_i \mathbf{1}_{x_i \le b_i}}
{\sum_i b_i \mathbf{1}_{x_i \le b_i}}$ (reciprocal of effective cost per action). -/
@[expose] def effectiveValuePerSpend {ι : Type*} (s : Finset ι) (v b x : ι → ℝ) : ℝ :=
  auctionWinningValue s v b x / auctionWinningSpend s b x

/-- Defining formula for `effectiveValuePerSpend`. -/
theorem effectiveValuePerSpend_def {ι : Type*} (s : Finset ι) (v b x : ι → ℝ) :
    effectiveValuePerSpend s v b x =
      auctionWinningValue s v b x / auctionWinningSpend s b x := rfl

/-- Line-level percentage improvement $\Delta R_k = (R^D_k / R^B_k - 1) \times 100$ of the DRBS
policy over the baseline policy. -/
@[expose] def lineImprovementPct (rD rB : ℝ) : ℝ :=
  (rD / rB - 1) * 100

/-- Defining formula for `lineImprovementPct`. -/
theorem lineImprovementPct_def (rD rB : ℝ) :
    lineImprovementPct rD rB = (rD / rB - 1) * 100 := rfl

/-- Spend-weighted overall percentage improvement
$\Delta R = \frac{\sum_{k \in K} s_k \Delta R_k}{\sum_{k \in K} s_k}$ across lines. -/
@[expose] def weightedImprovementPct {κ : Type*} (K : Finset κ) (spend dR : κ → ℝ) : ℝ :=
  (∑ k ∈ K, spend k * dR k) / ∑ k ∈ K, spend k

/-- Defining formula for `weightedImprovementPct`. -/
theorem weightedImprovementPct_def {κ : Type*} (K : Finset κ) (spend dR : κ → ℝ) :
    weightedImprovementPct K spend dR =
      (∑ k ∈ K, spend k * dR k) / ∑ k ∈ K, spend k := rfl

private lemma cdf_pos_of_lt_neg_log' {Qbar : Measure ℝ} {vbar deltaX : ℝ}
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    0 < cdf Qbar vbar := by
  by_contra! hle
  have h0 : cdf Qbar vbar = 0 := le_antisymm hle (cdf_nonneg Qbar vbar)
  rw [h0, sub_zero, Real.log_one, neg_zero] at hδX_lt
  linarith

private lemma neg_log_one_sub_mono {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    -Real.log (1 - p₁) ≤ -Real.log (1 - p₂) :=
  neg_le_neg (Real.log_le_log (sub_pos.mpr hp₂) (sub_le_sub_left hp₁₂ 1))

private lemma continuousOn_Icc_of_strictMonoOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn g (Set.Icc a b))
    (hright : ∀ x ∈ Set.Ico a b, ∀ y > g x, ∃ z ∈ Set.Ico x b, g z ∈ Set.Ioc (g x) y)
    (hleft : ∀ x ∈ Set.Ioc a b, ∀ y < g x, ∃ z ∈ Set.Ioc a x, g z ∈ Set.Ico y (g x)) :
    ContinuousOn g (Set.Icc a b) := by
  have hr : ∀ x ∈ Set.Ico a b, ContinuousWithinAt g (Set.Ici x) x := fun x hx ↦
    (hmono.mono (Set.Ico_subset_Icc_self.trans
      (Set.Icc_subset_Icc_left hx.1))).continuousWithinAt_right_of_exists_between
      (Ico_mem_nhdsGE hx.2) (hright x hx)
  have hl : ∀ x ∈ Set.Ioc a b, ContinuousWithinAt g (Set.Iic x) x := fun x hx ↦
    (hmono.mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right hx.2))).continuousWithinAt_left_of_exists_between
      (Ioc_mem_nhdsLE hx.1) (hleft x hx)
  intro x hx
  rcases hx.1.eq_or_lt with hax | hax
  · rw [← hax]
    exact (hr a ⟨le_rfl, hab⟩).mono_left (nhdsWithin_mono a Set.Icc_subset_Ici_self)
  · rcases hx.2.eq_or_lt with hxb | hxb
    · rw [hxb]
      exact (hl b ⟨hab, le_rfl⟩).mono_left (nhdsWithin_mono b Set.Icc_subset_Iic_self)
    · exact (continuousAt_iff_continuous_left_right.mpr
        ⟨hl x ⟨hax, hxb.le⟩, hr x ⟨hax.le, hxb⟩⟩).continuousWithinAt

private lemma strictMonoOn_drbsOptimalBidForValue {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v₁ v₂ deltaX : ℝ} (hv₁ : 0 < v₁)
    (hF₁_pos : 0 < cdf Qbar v₁) (hF₂_half : cdf Qbar v₂ < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v₁)) :
    StrictMonoOn (fun v ↦ drbsOptimalBidForValue Qbar f v deltaX) (Set.Icc v₁ v₂) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₁_pos : 0 < u₁ := hv₁.trans_le hu₁.1
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hlt
  have hFu₁_pos : 0 < cdf Qbar u₁ := hF₁_pos.trans_le (monotone_cdf Qbar hu₁.1)
  have hFu₂_pos : 0 < cdf Qbar u₂ := hFu₁_pos.trans_le (monotone_cdf Qbar hlt.le)
  have hFu₂_half : cdf Qbar u₂ < 1 / 2 := (monotone_cdf Qbar hu₂.2).trans_lt hF₂_half
  have hFu₁_half : cdf Qbar u₁ < 1 / 2 := (monotone_cdf Qbar hlt.le).trans_lt hFu₂_half
  have hFu₁_lt : cdf Qbar u₁ < 1 := hFu₁_half.trans (by norm_num)
  have hFu₂_lt : cdf Qbar u₂ < 1 := hFu₂_half.trans (by norm_num)
  have hδX_u₁ : deltaX < -Real.log (1 - cdf Qbar u₁) :=
    hδX_lt.trans_le (neg_log_one_sub_mono (monotone_cdf Qbar hu₁.1) hFu₁_lt)
  have hδX_u₂ : deltaX < -Real.log (1 - cdf Qbar u₂) :=
    hδX_u₁.trans_le (neg_log_one_sub_mono (monotone_cdf Qbar hlt.le) hFu₂_lt)
  set b₁ := drbsOptimalBidForValue Qbar f u₁ deltaX
  set b₂ := drbsOptimalBidForValue Qbar f u₂ deltaX
  have hb₁_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hu₁_pos hFu₁_pos hFu₁_half hδX0 hδX_u₁
  have hb₂_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hu₂_pos hFu₂_pos hFu₂_half hδX0 hδX_u₂
  rcases le_or_gt b₁ (baselineOptimalBid Qbar f u₂) with hle | hgt
  · exact hle.trans_lt hb₂_mem.1
  · have hunder₁ :=
      baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hu₁_pos hFu₁_pos hFu₁_lt
    have hb₁_c : cdfPosThreshold Qbar < b₁ := hunder₁.1.trans hb₁_mem.1
    have hFb₁_pos : 0 < cdf Qbar b₁ := cdf_pos_of_gt_cdfPosThreshold hb₁_c
    have hFb₁_lt : cdf Qbar b₁ < 1 := (monotone_cdf Qbar hb₁_mem.2.le).trans_lt hFu₁_lt
    have hfb₁_pos : 0 < f b₁ :=
      pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hb₁_c hFb₁_lt
    have hb₁_u₂ : b₁ < u₂ := hb₁_mem.2.trans hlt
    have hrat_u₂ := one_le_baselineShadeRatio_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0
      hu₂_pos hFu₂_pos hFu₂_lt ⟨hgt.le, hb₁_u₂⟩
    have hrat_lt : baselineShadeRatio Qbar f u₂ b₁ < baselineShadeRatio Qbar f u₁ b₁ := by
      rw [baselineShadeRatio_def, baselineShadeRatio_def]
      refine div_lt_div_of_pos_left hFb₁_pos (mul_pos (sub_pos.mpr hb₁_mem.2) hfb₁_pos) ?_
      exact mul_lt_mul_of_pos_right (by linarith) hfb₁_pos
    have hη_lt := Real.strictMonoOn_logMeanOneInv hrat_u₂ (hrat_u₂.trans hrat_lt.le) hrat_lt
    have hη₂_ge : 1 ≤ drbsEta Qbar f u₂ b₁ := Real.one_le_logMeanOneInv hrat_u₂
    have hg_lt : drbsCharG Qbar f u₂ b₁ < drbsCharG Qbar f u₁ b₁ := by
      rw [drbsCharG_eq_kernelG, drbsCharG_eq_kernelG]
      exact strictMonoOn_drbsKernelG_right hFb₁_pos hFb₁_lt hη₂_ge (hη₂_ge.trans hη_lt.le) hη_lt
    have hg₁ := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
      hu₁_pos hFu₁_pos hFu₁_half hδX0.le hδX_u₁).2
    have hg₂ := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
      hu₂_pos hFu₂_pos hFu₂_half hδX0.le hδX_u₂).2
    exact ((strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hu₂_pos hFu₂_pos
      hFu₂_half).lt_iff_lt ⟨hgt.le, hb₁_u₂⟩ ⟨hb₂_mem.1.le, hb₂_mem.2⟩).mp (by linarith)

private lemma continuousAt_drbsCharG_left {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v₀ b' : ℝ} (hv₀ : 0 < v₀)
    (hFv₀_pos : 0 < cdf Qbar v₀) (hFv₀_lt : cdf Qbar v₀ < 1)
    (hb' : b' ∈ Set.Ioo (baselineOptimalBid Qbar f v₀) v₀) :
    ContinuousAt (fun v ↦ drbsCharG Qbar f v b') v₀ := by
  have hunder := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀ hFv₀_pos hFv₀_lt
  have hb'_c : cdfPosThreshold Qbar < b' := hunder.1.trans hb'.1
  have hFb'_lt : cdf Qbar b' < 1 := (monotone_cdf Qbar hb'.2.le).trans_lt hFv₀_lt
  have hfb'_pos : 0 < f b' :=
    pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hb'_c hFb'_lt
  have hcont_L : ContinuousAt (fun v ↦ baselineShadeRatio Qbar f v b') v₀ := by
    change ContinuousAt (fun v ↦ cdf Qbar b' / ((v - b') * f b')) v₀
    exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
      (mul_ne_zero (sub_pos.mpr hb'.2).ne' hfb'_pos.ne')
  have hL_gt : 1 < baselineShadeRatio Qbar f v₀ b' := by
    rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
      hv₀ hFv₀_pos hFv₀_lt]
    exact strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hFv₀_lt
      hunder ⟨hb'_c, hb'.2⟩ hb'.1
  have hcont_η : ContinuousAt (fun v ↦ drbsEta Qbar f v b') v₀ :=
    (Real.continuousAt_logMeanOneInv hL_gt).comp
      (f := fun v ↦ baselineShadeRatio Qbar f v b') hcont_L
  have hcont_J : ContinuousAt (fun v ↦ drbsCharJ Qbar f v b') v₀ := by
    change ContinuousAt
      (fun v ↦ cdf Qbar b' + drbsEta Qbar f v b' - cdf Qbar b' * drbsEta Qbar f v b') v₀
    exact (continuousAt_const.add hcont_η).sub (continuousAt_const.mul hcont_η)
  have hη_pos : 0 < drbsEta Qbar f v₀ b' := Real.logMeanOneInv_pos _
  have hJ_pos : 0 < drbsCharJ Qbar f v₀ b' := by
    rw [drbsCharJ_def]
    have hη_ge : 1 ≤ drbsEta Qbar f v₀ b' := Real.one_le_logMeanOneInv hL_gt.le
    have h1 := mul_nonneg (sub_nonneg.mpr hFb'_lt.le) (sub_nonneg.mpr hη_ge)
    nlinarith
  change ContinuousAt
    (fun v ↦ Real.log (drbsEta Qbar f v b') - Real.log (drbsCharJ Qbar f v b') -
      (cdf Qbar b' * Real.log (drbsEta Qbar f v b')) / drbsCharJ Qbar f v b') v₀
  exact ((hcont_η.log hη_pos.ne').sub (hcont_J.log hJ_pos.ne')).sub
    ((continuousAt_const.mul (hcont_η.log hη_pos.ne')).div hcont_J hJ_pos.ne')

private lemma continuousOn_drbsOptimalBidForValue {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {v₁ v₂ deltaX : ℝ} (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂)
    (hF₁_pos : 0 < cdf Qbar v₁) (hF₂_half : cdf Qbar v₂ < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar v₁)) :
    ContinuousOn (fun v ↦ drbsOptimalBidForValue Qbar f v deltaX) (Set.Icc v₁ v₂) := by
  set b_star : ℝ → ℝ := fun v ↦ drbsOptimalBidForValue Qbar f v deltaX
  have hmono := strictMonoOn_drbsOptimalBidForValue hQbar hf_meas hf_cont hF_lc hF0
    hv₁ hF₁_pos hF₂_half hδX0 hδX_lt
  have hreg : ∀ v ∈ Set.Icc v₁ v₂,
      0 < v ∧ 0 < cdf Qbar v ∧ cdf Qbar v < 1 / 2 ∧ cdf Qbar v < 1 ∧
        deltaX < -Real.log (1 - cdf Qbar v) := fun v hv ↦ by
    have hFh : cdf Qbar v < 1 / 2 := (monotone_cdf Qbar hv.2).trans_lt hF₂_half
    have hFl : cdf Qbar v < 1 := hFh.trans (by norm_num)
    exact ⟨hv₁.trans_le hv.1, hF₁_pos.trans_le (monotone_cdf Qbar hv.1), hFh, hFl,
      hδX_lt.trans_le (neg_log_one_sub_mono (monotone_cdf Qbar hv.1) hFl)⟩
  refine continuousOn_Icc_of_strictMonoOn hv₁₂ hmono ?_ ?_
  · intro v₀ hv₀ b hb
    obtain ⟨hv₀_pos, hFv₀_pos, hFv₀_half, hFv₀_lt, hδv₀⟩ := hreg v₀ ⟨hv₀.1, hv₀.2.le⟩
    have hb₀_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hv₀_pos hFv₀_pos hFv₀_half hδX0 hδv₀
    have hunder₀ :=
      baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_lt
    set b' := min b ((b_star v₀ + v₀) / 2)
    have hb_gt : b_star v₀ < b' := lt_min hb (by linarith [hb₀_mem.2])
    have hb'_v₀ : b' < v₀ := (min_le_right _ _).trans_lt (by linarith [hb₀_mem.2])
    have hb'_mem : b' ∈ Set.Ioo (baselineOptimalBid Qbar f v₀) v₀ :=
      ⟨hb₀_mem.1.trans hb_gt, hb'_v₀⟩
    have hg_gt : deltaX < drbsCharG Qbar f v₀ b' := by
      have hg0 := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
        hv₀_pos hFv₀_pos hFv₀_half hδX0.le hδv₀).2
      rw [← hg0]
      exact strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_half
        ⟨hb₀_mem.1.le, hb₀_mem.2⟩ ⟨hb'_mem.1.le, hb'_v₀⟩ hb_gt
    have hcont_v := continuousAt_drbsCharG_left hQbar hf_meas hf_cont hF_lc hF0
      hv₀_pos hFv₀_pos hFv₀_lt hb'_mem
    obtain ⟨v, hgv, hv_mem⟩ :=
      ((hcont_v.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds hg_gt)).and
        (Ioo_mem_nhdsGT hv₀.2) |>.exists
    have hv_icc : v ∈ Set.Icc v₁ v₂ := ⟨hv₀.1.trans hv_mem.1.le, hv_mem.2.le⟩
    obtain ⟨hv_pos, hFv_pos, hFv_half, hFv_lt, hδv⟩ := hreg v hv_icc
    have hbv_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0 hδv
    have hgv_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0.le hδv).2
    have hbv_lt : b_star v < b' := by
      by_contra! hle
      have hunder_v :=
        baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv_pos hFv_pos hFv_lt
      have hle_g := monotoneOn_drbsCharG_Ico_zero hQbar hf_meas hf_cont hF_lc hF0
        hv_pos hFv_pos hFv_half
        ⟨(cdfPosThreshold_nonneg hF0).trans (hunder₀.1.trans hb'_mem.1).le,
          hb'_v₀.trans hv_mem.1⟩
        ⟨(cdfPosThreshold_nonneg hF0).trans (hunder_v.1.trans hbv_mem.1).le, hbv_mem.2⟩ hle
      linarith
    exact ⟨v, ⟨hv_mem.1.le, hv_mem.2⟩,
      hmono ⟨hv₀.1, hv₀.2.le⟩ hv_icc hv_mem.1, hbv_lt.le.trans (min_le_left _ _)⟩
  · intro v₀ hv₀ b hb
    obtain ⟨hv₀_pos, hFv₀_pos, hFv₀_half, hFv₀_lt, hδv₀⟩ := hreg v₀ ⟨hv₀.1.le, hv₀.2⟩
    have hb₀_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hv₀_pos hFv₀_pos hFv₀_half hδX0 hδv₀
    have hunder₀ :=
      baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_lt
    set b' := max b ((baselineOptimalBid Qbar f v₀ + b_star v₀) / 2)
    have hunder_lt : baselineOptimalBid Qbar f v₀ < b' :=
      lt_max_of_lt_right (by linarith [hb₀_mem.1])
    have hb'_lt : b' < b_star v₀ := max_lt hb (by linarith [hb₀_mem.1])
    have hb'_v₀ : b' < v₀ := hb'_lt.trans hb₀_mem.2
    have hb'_mem : b' ∈ Set.Ioo (baselineOptimalBid Qbar f v₀) v₀ := ⟨hunder_lt, hb'_v₀⟩
    have hg_lt : drbsCharG Qbar f v₀ b' < deltaX := by
      have hg0 := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
        hv₀_pos hFv₀_pos hFv₀_half hδX0.le hδv₀).2
      rw [← hg0]
      exact strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hv₀_pos hFv₀_pos hFv₀_half
        ⟨hunder_lt.le, hb'_v₀⟩ ⟨hb₀_mem.1.le, hb₀_mem.2⟩ hb'_lt
    have hcont_v := continuousAt_drbsCharG_left hQbar hf_meas hf_cont hF_lc hF0
      hv₀_pos hFv₀_pos hFv₀_lt hb'_mem
    obtain ⟨v, hgv, hv_mem⟩ :=
      ((hcont_v.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hg_lt)).and
        (Ioo_mem_nhdsLT (max_lt hv₀.1 hb'_v₀)) |>.exists
    have hv₁_lt : v₁ < v := (le_max_left v₁ b').trans_lt hv_mem.1
    have hb'_lt_v : b' < v := (le_max_right v₁ b').trans_lt hv_mem.1
    have hv_icc : v ∈ Set.Icc v₁ v₂ := ⟨hv₁_lt.le, hv_mem.2.le.trans hv₀.2⟩
    obtain ⟨hv_pos, hFv_pos, hFv_half, hFv_lt, hδv⟩ := hreg v hv_icc
    have hbv_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0 hδv
    have hgv_eq := (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0
      hv_pos hFv_pos hFv_half hδX0.le hδv).2
    have hb'_lt_bv : b' < b_star v := by
      by_contra! hle
      have hunder_v :=
        baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hv_pos hFv_pos hFv_lt
      have hle_g := monotoneOn_drbsCharG_Ico_zero hQbar hf_meas hf_cont hF_lc hF0
        hv_pos hFv_pos hFv_half
        ⟨(cdfPosThreshold_nonneg hF0).trans (hunder_v.1.trans hbv_mem.1).le, hbv_mem.2⟩
        ⟨(cdfPosThreshold_nonneg hF0).trans (hunder₀.1.trans hunder_lt).le, hb'_lt_v⟩ hle
      linarith
    exact ⟨v, ⟨hv₁_lt, hv_mem.2.le⟩,
      (le_max_left _ _).trans hb'_lt_bv.le, hmono hv_icc ⟨hv₀.1.le, hv₀.2⟩ hv_mem.2⟩

private lemma continuousOn_drbsWorstCaseClickProb {pbar deltaV_max : ℝ}
    (hp0 : 0 < pbar) (hp1 : pbar < 1)
    (hδV_max0 : 0 < deltaV_max) (hδV_max_lt : deltaV_max < -Real.log (1 - pbar)) :
    ContinuousOn (drbsWorstCaseClickProb pbar) (Set.Icc 0 deltaV_max) := by
  set p_star : ℝ → ℝ := drbsWorstCaseClickProb pbar
  set q_star : ℝ → ℝ := fun δ ↦ -p_star δ
  have hanti : StrictAntiOn p_star (Set.Icc 0 deltaV_max) :=
    (strictAntiOn_drbsWorstCaseClickProb_right hp0 hp1).mono
      (Set.Icc_subset_Icc_right hδV_max_lt.le)
  have hmono : StrictMonoOn q_star (Set.Icc 0 deltaV_max) := fun x hx y hy hxy ↦
    neg_lt_neg (hanti hx hy hxy)
  have hp_max_pos : 0 < p_star deltaV_max :=
    drbsWorstCaseClickProb_pos hp0 hp1 hδV_max0.le hδV_max_lt
  have hrateM := valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδV_max0.le hδV_max_lt
  have hanti_r := strictAntiOn_valueKLRate hp0 hp1
  have hp_inv : ∀ p' ∈ Set.Ioo (p_star deltaV_max) pbar,
      ∃ δ' ∈ Set.Ioo 0 deltaV_max, p_star δ' = p' := by
    intro p' hp'
    have hp'_pos : 0 < p' := hp_max_pos.trans hp'.1
    set δ' := valueKLRate pbar p'
    have h0_δ' : 0 < δ' := by
      rw [← valueKLRate_self hp0.ne' (sub_pos.mpr hp1).ne']
      exact hanti_r ⟨hp'_pos.le, hp'.2.le⟩ ⟨hp0.le, le_rfl⟩ hp'.2
    have hδ'_M : δ' < deltaV_max := by
      rw [← hrateM]
      exact hanti_r ⟨hp_max_pos.le, hp'.1.le.trans hp'.2.le⟩ ⟨hp'_pos.le, hp'.2.le⟩ hp'.1
    exact ⟨δ', ⟨h0_δ', hδ'_M⟩, (drbsWorstCaseClickProb_eq_iff_valueKLRate hp0 hp1 h0_δ'.le
      (hδ'_M.trans hδV_max_lt) ⟨hp'_pos.le, hp'.2.le⟩).mpr rfl⟩
  have hcont_q : ContinuousOn q_star (Set.Icc 0 deltaV_max) := by
    refine continuousOn_Icc_of_strictMonoOn hδV_max0 hmono ?_ ?_
    · intro δ₀ hδ₀ y hy
      have hp_lt : p_star deltaV_max < p_star δ₀ :=
        hanti ⟨hδ₀.1, hδ₀.2.le⟩ ⟨hδV_max0.le, le_rfl⟩ hδ₀.2
      have hp₀_le : p_star δ₀ ≤ pbar := drbsWorstCaseClickProb_le_self hp0.le hp1.le
      set p' := max (-y) ((p_star deltaV_max + p_star δ₀) / 2)
      have hp'_gt : p_star deltaV_max < p' := lt_max_of_lt_right (by linarith)
      have hp'_lt : p' < p_star δ₀ :=
        max_lt (by linarith [show -p_star δ₀ < y from hy]) (by linarith)
      obtain ⟨δ', hδ', hp_eq⟩ := hp_inv p' ⟨hp'_gt, hp'_lt.trans_le hp₀_le⟩
      have hδ₀_δ' : δ₀ < δ' := by
        by_contra! hle
        have := hanti.antitoneOn ⟨hδ'.1.le, hδ'.2.le⟩ ⟨hδ₀.1, hδ₀.2.le⟩ hle
        linarith
      refine ⟨δ', ⟨hδ₀_δ'.le, hδ'.2⟩, ?_, ?_⟩
      · change -p_star δ₀ < -p_star δ'
        linarith
      · change -p_star δ' ≤ y
        linarith [le_max_left (-y) ((p_star deltaV_max + p_star δ₀) / 2)]
    · intro δ₀ hδ₀ y hy
      have hp_le : p_star deltaV_max ≤ p_star δ₀ :=
        hanti.antitoneOn ⟨hδ₀.1.le, hδ₀.2⟩ ⟨hδV_max0.le, le_rfl⟩ hδ₀.2
      have hp₀_lt : p_star δ₀ < pbar := drbsWorstCaseClickProb_lt_self hp0 hp1 hδ₀.1
      set p' := min (-y) ((p_star δ₀ + pbar) / 2)
      have hp'_gt : p_star δ₀ < p' :=
        lt_min (by linarith [show y < -p_star δ₀ from hy]) (by linarith)
      have hp'_lt : p' < pbar := (min_le_right _ _).trans_lt (by linarith)
      obtain ⟨δ', hδ', hp_eq⟩ := hp_inv p' ⟨hp_le.trans_lt hp'_gt, hp'_lt⟩
      have hδ'_δ₀ : δ' < δ₀ := by
        by_contra! hle
        have := hanti.antitoneOn ⟨hδ₀.1.le, hδ₀.2⟩ ⟨hδ'.1.le, hδ'.2.le⟩ hle
        linarith
      refine ⟨δ', ⟨hδ'.1, hδ'_δ₀.le⟩, ?_, ?_⟩
      · change y ≤ -p_star δ'
        linarith [min_le_left (-y) ((p_star δ₀ + pbar) / 2)]
      · change -p_star δ' < -p_star δ₀
        linarith
  exact hcont_q.neg.congr fun δ _ ↦ (neg_neg (p_star δ)).symm

private lemma strictAntiOn_drbsOptimalBid_deltaV {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX deltaV_max : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 < deltaX) (hδV_max0 : 0 < deltaV_max)
    (hδV_max_lt : deltaV_max < -Real.log (1 - pbar))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar 0) < 1 / 2)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV_max))) :
    StrictAntiOn (fun deltaV ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      (Set.Icc 0 deltaV_max) := by
  set v₁ := drbsWorstCaseValue a pbar deltaV_max
  set v₂ := drbsWorstCaseValue a pbar 0
  have hmono_b := strictMonoOn_drbsOptimalBidForValue hQbar hf_meas hf_cont hF_lc hF0
    (drbsWorstCaseValue_pos ha hp0 hp1 hδV_max0.le hδV_max_lt)
    (cdf_pos_of_lt_neg_log' hδX0 hδX_lt) hF_half hδX0 hδX_lt
  have hanti_p := (strictAntiOn_drbsWorstCaseClickProb_right hp0 hp1).mono
    (Set.Icc_subset_Icc_right hδV_max_lt.le)
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  exact hmono_b
    ⟨mul_le_mul_of_nonneg_left (hanti_p.antitoneOn hδ₂ ⟨hδV_max0.le, le_rfl⟩ hδ₂.2) ha.le,
      mul_le_mul_of_nonneg_left (hanti_p.antitoneOn ⟨le_rfl, hδV_max0.le⟩ hδ₂ hδ₂.1) ha.le⟩
    ⟨mul_le_mul_of_nonneg_left (hanti_p.antitoneOn hδ₁ ⟨hδV_max0.le, le_rfl⟩ hδ₁.2) ha.le,
      mul_le_mul_of_nonneg_left (hanti_p.antitoneOn ⟨le_rfl, hδV_max0.le⟩ hδ₁ hδ₁.1) ha.le⟩
    (mul_lt_mul_of_pos_left (hanti_p hδ₁ hδ₂ hlt) ha)

private lemma continuousOn_drbsOptimalBid_deltaV {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaX deltaV_max : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδX0 : 0 < deltaX) (hδV_max0 : 0 < deltaV_max)
    (hδV_max_lt : deltaV_max < -Real.log (1 - pbar))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar 0) < 1 / 2)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV_max))) :
    ContinuousOn (fun deltaV ↦ drbsOptimalBid Qbar f a pbar deltaV deltaX)
      (Set.Icc 0 deltaV_max) := by
  have hanti_p := (strictAntiOn_drbsWorstCaseClickProb_right hp0 hp1).mono
    (Set.Icc_subset_Icc_right hδV_max_lt.le)
  have hcont_b := continuousOn_drbsOptimalBidForValue hQbar hf_meas hf_cont hF_lc hF0
    (drbsWorstCaseValue_pos ha hp0 hp1 hδV_max0.le hδV_max_lt)
    (mul_lt_mul_of_pos_left (hanti_p ⟨le_rfl, hδV_max0.le⟩ ⟨hδV_max0.le, le_rfl⟩ hδV_max0) ha)
    (cdf_pos_of_lt_neg_log' hδX0 hδX_lt) hF_half hδX0 hδX_lt
  have hcont_v : ContinuousOn (drbsWorstCaseValue a pbar) (Set.Icc 0 deltaV_max) :=
    continuousOn_const.mul (continuousOn_drbsWorstCaseClickProb hp0 hp1 hδV_max0 hδV_max_lt)
  refine hcont_b.comp hcont_v fun δ hδ ↦ ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hanti_p.antitoneOn hδ ⟨hδV_max0.le, le_rfl⟩ hδ.2) ha.le
  · exact mul_le_mul_of_nonneg_left (hanti_p.antitoneOn ⟨le_rfl, hδV_max0.le⟩ hδ hδ.1) ha.le

/-- **Existence and uniqueness of the spend-equating valuation KL radius**: on any nonempty finite
portfolio of ad opportunities satisfying the standing log-concavity and uncertainty-radius
assumptions on $[0, \delta_{V,\max}]$, if the total DRBS bid sum at $\delta_{V,\max}$ is at most
the total baseline bid sum, there exists a unique $\delta_V \in (0, \delta_{V,\max}]$ equating
total DRBS bids to total baseline bids. -/
theorem existsUnique_spendEquating_deltaV {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Q : ι → Measure ℝ) (f : ι → ℝ → ℝ) (a p : ι → ℝ) (deltaX deltaV_max : ℝ)
    (hQ_prob : ∀ i ∈ s, IsProbabilityMeasure (Q i))
    (hQ : ∀ i ∈ s, Q i = volume.withDensity (fun x ↦ ENNReal.ofReal (f i x)))
    (hf_meas : ∀ i ∈ s, AEMeasurable (f i))
    (hf_cont : ∀ i ∈ s, ContinuousOn (f i) (Set.Ioi 0))
    (hF_lc : ∀ i ∈ s, TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf (Q i) x)))
    (hF0 : ∀ i ∈ s, cdf (Q i) 0 = 0)
    (ha : ∀ i ∈ s, 0 < a i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hδX0 : 0 < deltaX) (hδV_max0 : 0 < deltaV_max)
    (hδV_max_lt : ∀ i ∈ s, deltaV_max < -Real.log (1 - p i))
    (hF_half : ∀ i ∈ s, cdf (Q i) (drbsWorstCaseValue (a i) (p i) 0) < 1 / 2)
    (hδX_lt : ∀ i ∈ s,
      deltaX < -Real.log (1 - cdf (Q i) (drbsWorstCaseValue (a i) (p i) deltaV_max)))
    (hsum_le : ∑ i ∈ s, drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV_max deltaX ≤
      ∑ i ∈ s, baselineOptimalBid (Q i) (f i) (a i * p i)) :
    ∃! deltaV ∈ Set.Ioc 0 deltaV_max,
      ∑ i ∈ s, drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV deltaX =
        ∑ i ∈ s, baselineOptimalBid (Q i) (f i) (a i * p i) := by
  set S : ℝ → ℝ := fun deltaV ↦
    ∑ i ∈ s, drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV deltaX
  set B : ℝ := ∑ i ∈ s, baselineOptimalBid (Q i) (f i) (a i * p i)
  have hcont_i : ∀ i ∈ s,
      ContinuousOn (fun deltaV ↦ drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV deltaX)
        (Set.Icc 0 deltaV_max) := fun i hi ↦ by
    have _ := hQ_prob i hi
    exact continuousOn_drbsOptimalBid_deltaV (hQ i hi) (hf_meas i hi) (hf_cont i hi)
      (hF_lc i hi) (hF0 i hi) (ha i hi) (hp0 i hi) (hp1 i hi) hδX0 hδV_max0
      (hδV_max_lt i hi) (hF_half i hi) (hδX_lt i hi)
  have hanti_i : ∀ i ∈ s,
      StrictAntiOn (fun deltaV ↦ drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV deltaX)
        (Set.Icc 0 deltaV_max) := fun i hi ↦ by
    have _ := hQ_prob i hi
    exact strictAntiOn_drbsOptimalBid_deltaV (hQ i hi) (hf_meas i hi) (hf_cont i hi)
      (hF_lc i hi) (hF0 i hi) (ha i hi) (hp0 i hi) (hp1 i hi) hδX0 hδV_max0
      (hδV_max_lt i hi) (hF_half i hi) (hδX_lt i hi)
  have hcont_sum : ∀ t : Finset ι, t ⊆ s →
      ContinuousOn (fun deltaV ↦
        ∑ i ∈ t, drbsOptimalBid (Q i) (f i) (a i) (p i) deltaV deltaX)
        (Set.Icc 0 deltaV_max) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa using continuousOn_const
    | @insert i t hi ih =>
      intro hsub
      simp_rw [Finset.sum_insert hi]
      exact (hcont_i i (hsub (Finset.mem_insert_self i t))).add
        (ih (Finset.Subset.trans (Finset.subset_insert i t) hsub))
  have hcont_S : ContinuousOn S (Set.Icc 0 deltaV_max) := hcont_sum s Finset.Subset.rfl
  have hanti_S : StrictAntiOn S (Set.Icc 0 deltaV_max) := fun x hx y hy hxy ↦
    Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ hanti_i i hi hx hy hxy
  have hzero_lt : B < S 0 := by
    refine Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ ?_
    have _ := hQ_prob i hi
    have hv0 : drbsWorstCaseValue (a i) (p i) 0 = a i * p i :=
      drbsWorstCaseValue_zero_right (hp0 i hi).le (hp1 i hi).le
    have hle_v : drbsWorstCaseValue (a i) (p i) deltaV_max ≤ a i * p i :=
      drbsWorstCaseValue_le_self (ha i hi).le (hp0 i hi).le (hp1 i hi).le
    have hF_half0 : cdf (Q i) (a i * p i) < 1 / 2 := by simpa only [hv0] using hF_half i hi
    have hmem := drbsOptimalBidForValue_mem_Ioo (hQ i hi) (hf_meas i hi) (hf_cont i hi)
      (hF_lc i hi) (hF0 i hi) (mul_pos (ha i hi) (hp0 i hi))
      ((cdf_pos_of_lt_neg_log' hδX0 (hδX_lt i hi)).trans_le (monotone_cdf (Q i) hle_v))
      hF_half0 hδX0
      ((hδX_lt i hi).trans_le
        (neg_log_one_sub_mono (monotone_cdf (Q i) hle_v) (hF_half0.trans (by norm_num))))
    simpa only [drbsOptimalBid_def, hv0] using hmem.1
  obtain ⟨deltaV, hδV_icc, hS_eq⟩ :=
    intermediate_value_Icc' hδV_max0.le hcont_S ⟨hsum_le, hzero_lt.le⟩
  have hδV_pos : 0 < deltaV := by
    refine lt_of_le_of_ne hδV_icc.1 fun heq ↦ ?_
    rw [← heq] at hS_eq
    linarith
  refine ⟨deltaV, ⟨⟨hδV_pos, hδV_icc.2⟩, hS_eq⟩, fun deltaV' ⟨hδV'_ioc, hS_eq'⟩ ↦ ?_⟩
  exact hanti_S.injOn ⟨hδV'_ioc.1.le, hδV'_ioc.2⟩ hδV_icc (hS_eq'.trans hS_eq.symm)

private lemma auctionWinningValue_sub_eq_filter {ι : Type*} (s : Finset ι) (v bD bB x : ι → ℝ) :
    auctionWinningValue s v bD x - auctionWinningValue s v bB x =
      (∑ i ∈ s with x i ≤ bD i ∧ ¬ x i ≤ bB i, v i) -
        (∑ i ∈ s with ¬ x i ≤ bD i ∧ x i ≤ bB i, v i) := by
  classical
  rw [auctionWinningValue_def, auctionWinningValue_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hD : x i ≤ bD i <;> by_cases hB : x i ≤ bB i <;> simp [hD, hB]

/-- **$V/B$ win-exchange theorem**: when the DRBS and baseline policies incur equal positive total
winning spend on a finite set of opportunities, if DRBS-exclusive wins generate strictly more value
than baseline-exclusive wins, then DRBS achieves strictly higher effective value per dollar spent.
-/
theorem effectiveValuePerSpend_gt_of_winExchange {ι : Type*} (s : Finset ι) (v bD bB x : ι → ℝ)
    (hspend_eq : auctionWinningSpend s bD x = auctionWinningSpend s bB x)
    (hspend_pos : 0 < auctionWinningSpend s bB x)
    (hval_gt : ∑ i ∈ s with ¬ x i ≤ bD i ∧ x i ≤ bB i, v i <
      ∑ i ∈ s with x i ≤ bD i ∧ ¬ x i ≤ bB i, v i) :
    effectiveValuePerSpend s v bB x < effectiveValuePerSpend s v bD x := by
  have hdiff : 0 < auctionWinningValue s v bD x - auctionWinningValue s v bB x := by
    rw [auctionWinningValue_sub_eq_filter]
    linarith
  have hspendD_pos : 0 < auctionWinningSpend s bD x := hspend_eq ▸ hspend_pos
  rw [effectiveValuePerSpend_def, effectiveValuePerSpend_def, ← hspend_eq]
  exact div_lt_div_of_pos_right (by linarith) hspendD_pos

/-- Positivity of line-level percentage improvement $\Delta R_k = (R^D_k / R^B_k - 1) \times 100$
whenever $0 < R^B_k < R^D_k$. -/
theorem lineImprovementPct_pos_of_lt {rD rB : ℝ} (hrB : 0 < rB) (hlt : rB < rD) :
    0 < lineImprovementPct rD rB := by
  rw [lineImprovementPct_def]
  have h1 : 1 < rD / rB := (one_lt_div hrB).mpr hlt
  linarith

/-- Positivity of line-level percentage improvement $\Delta R_k$ under win exchange when baseline
winning value is positive. -/
theorem lineImprovementPct_pos_of_winExchange {ι : Type*} (s : Finset ι) (v bD bB x : ι → ℝ)
    (hspend_eq : auctionWinningSpend s bD x = auctionWinningSpend s bB x)
    (hspend_pos : 0 < auctionWinningSpend s bB x)
    (hvalB_pos : 0 < auctionWinningValue s v bB x)
    (hval_gt : ∑ i ∈ s with ¬ x i ≤ bD i ∧ x i ≤ bB i, v i <
      ∑ i ∈ s with x i ≤ bD i ∧ ¬ x i ≤ bB i, v i) :
    0 < lineImprovementPct (effectiveValuePerSpend s v bD x)
      (effectiveValuePerSpend s v bB x) :=
  lineImprovementPct_pos_of_lt (div_pos hvalB_pos hspend_pos)
    (effectiveValuePerSpend_gt_of_winExchange s v bD bB x hspend_eq hspend_pos hval_gt)

private lemma auctionWinningSpend_filter_D {ι : Type*} (s : Finset ι) (bD bB x : ι → ℝ) :
    auctionWinningSpend {i ∈ s | x i ≤ bD i ∧ ¬ x i ≤ bB i} bD x =
      ∑ i ∈ s with x i ≤ bD i ∧ ¬ x i ≤ bB i, bD i := by
  rw [auctionWinningSpend_def]
  refine Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2.1

private lemma auctionWinningSpend_filter_B {ι : Type*} (s : Finset ι) (bD bB x : ι → ℝ) :
    auctionWinningSpend {i ∈ s | ¬ x i ≤ bD i ∧ x i ≤ bB i} bB x =
      ∑ i ∈ s with ¬ x i ≤ bD i ∧ x i ≤ bB i, bB i := by
  rw [auctionWinningSpend_def]
  refine Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2.2

/-- **$V/B$ threshold corollary**: if every DRBS-exclusive win has $v_i / b^D_i \ge \theta_H$ and
every baseline-exclusive win has $v_i / b^B_i \le \theta_L$ for thresholds
$0 \le \theta_L < \theta_H$, with at least as much exclusive spend won by DRBS as by baseline, then
DRBS strictly improves effective value per spend. -/
theorem effectiveValuePerSpend_gt_of_winExchange_of_threshold {ι : Type*}
    (s : Finset ι) (v bD bB x : ι → ℝ) (θL θH : ℝ)
    (hspend_eq : auctionWinningSpend s bD x = auctionWinningSpend s bB x)
    (hspend_pos : 0 < auctionWinningSpend s bB x)
    (hθ : θL < θH) (hθL : 0 ≤ θL)
    (hD_val : ∀ i ∈ {i ∈ s | x i ≤ bD i ∧ ¬ x i ≤ bB i}, θH * bD i ≤ v i)
    (hB_val : ∀ i ∈ {i ∈ s | ¬ x i ≤ bD i ∧ x i ≤ bB i}, v i ≤ θL * bB i)
    (hspend_ex : auctionWinningSpend {i ∈ s | ¬ x i ≤ bD i ∧ x i ≤ bB i} bB x ≤
      auctionWinningSpend {i ∈ s | x i ≤ bD i ∧ ¬ x i ≤ bB i} bD x)
    (hspend_D_pos : 0 < auctionWinningSpend {i ∈ s | x i ≤ bD i ∧ ¬ x i ≤ bB i} bD x) :
    effectiveValuePerSpend s v bB x < effectiveValuePerSpend s v bD x := by
  set sD := {i ∈ s | x i ≤ bD i ∧ ¬ x i ≤ bB i}
  set sB := {i ∈ s | ¬ x i ≤ bD i ∧ x i ≤ bB i}
  have hsumB : ∑ i ∈ sB, v i ≤ θL * auctionWinningSpend sB bB x := by
    calc ∑ i ∈ sB, v i
        ≤ ∑ i ∈ sB, θL * bB i := Finset.sum_le_sum hB_val
      _ = θL * ∑ i ∈ sB, bB i := by rw [← Finset.mul_sum]
      _ = θL * auctionWinningSpend sB bB x := by rw [auctionWinningSpend_filter_B]
  have hsumD : θH * auctionWinningSpend sD bD x ≤ ∑ i ∈ sD, v i := by
    calc θH * auctionWinningSpend sD bD x
        = θH * ∑ i ∈ sD, bD i := by rw [auctionWinningSpend_filter_D]
      _ = ∑ i ∈ sD, θH * bD i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ sD, v i := Finset.sum_le_sum hD_val
  have hmid1 := mul_le_mul_of_nonneg_left hspend_ex hθL
  have hmid2 := mul_lt_mul_of_pos_right hθ hspend_D_pos
  exact effectiveValuePerSpend_gt_of_winExchange s v bD bB x hspend_eq hspend_pos (by linarith)

/-- Positivity of spend-weighted percentage improvement $\Delta R$ across campaign lines when every
line has positive spend, nonnegative improvement, and at least one strictly positive improvement.
-/
theorem weightedImprovementPct_pos_of_pos {κ : Type*} (K : Finset κ) (spend dR : κ → ℝ)
    (hspend : ∀ k ∈ K, 0 < spend k) (hdR_nn : ∀ k ∈ K, 0 ≤ dR k)
    (hk₀ : ∃ k₀ ∈ K, 0 < dR k₀) :
    0 < weightedImprovementPct K spend dR := by
  obtain ⟨k₀, hk₀_mem, hk₀_pos⟩ := hk₀
  have hden_pos : 0 < ∑ k ∈ K, spend k := Finset.sum_pos hspend ⟨k₀, hk₀_mem⟩
  have hnum_pos : 0 < ∑ k ∈ K, spend k * dR k :=
    Finset.sum_pos' (fun k hk ↦ mul_nonneg (hspend k hk).le (hdR_nn k hk))
      ⟨k₀, hk₀_mem, mul_pos (hspend k₀ hk₀_mem) hk₀_pos⟩
  rw [weightedImprovementPct_def]
  exact div_pos hnum_pos hden_pos

/-! ### Concrete joint-satisfiability witnesses on non-degenerate distributions -/

private lemma one_twentieth_lt_neg_log_one_sub_half :
    (1 / 20 : ℝ) < -Real.log (1 - 1 / 2) := by
  have h1 : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos zero_lt_two
  have h2 : -Real.log (1 - 1 / 2 : ℝ) = Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  linarith

/-- Joint non-vacuity witness on the standard exponential distribution `expMeasure 1`:
all standing assumptions hold simultaneously for $(a, \bar{p}, \delta_V, \delta_X) =
(1/2, 1/2, 1/20, 1/10)$ and the optimal worst-case DRBS expected surplus is strictly positive. -/
theorem drbs_hypotheses_witness_expMeasure :
    let Qbar : Measure ℝ := expMeasure 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    let a : ℝ := 1 / 2
    let pbar : ℝ := 1 / 2
    let deltaV : ℝ := 1 / 20
    let deltaX : ℝ := 1 / 10
    IsProbabilityMeasure Qbar ∧
      Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧
      ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧
      0 < a ∧ 0 < pbar ∧ pbar < 1 ∧ 0 ≤ deltaV ∧ deltaV < -Real.log (1 - pbar) ∧
      0 < deltaX ∧ deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)) ∧
      cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2 ∧
      0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX
        (drbsOptimalBid Qbar f a pbar deltaV deltaX) := by
  dsimp only
  set Qbar : Measure ℝ := expMeasure 1
  set f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have hprob : IsProbabilityMeasure Qbar := isProbabilityMeasure_expMeasure zero_lt_one
  have hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    simpa [Qbar, f] using expMeasure_eq_withDensity_ite 1
  have hf_meas : AEMeasurable f :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aemeasurable
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    simpa [f] using continuousOn_exponentialPDFReal 1
  have hF_lc := logConcave_cdf_expMeasure zero_lt_one
  have hF0 := cdf_expMeasure_zero zero_lt_one
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hδV0 : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have hδV_lt := one_twentieth_lt_neg_log_one_sub_half
  have hδX0 : (0 : ℝ) < 1 / 10 := by norm_num
  set vbar : ℝ := drbsWorstCaseValue (1 / 2) (1 / 2) (1 / 20)
  have hvbar_pos : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hvbar_le : vbar ≤ 1 / 4 := by
    have h1 := drbsWorstCaseValue_le_self (deltaV := 1 / 20) ha.le hp0.le hp1.le
    linarith
  have hcdf_eq : cdf Qbar vbar = 1 - Real.exp (-vbar) := by
    rw [cdf_expMeasure_eq' zero_lt_one, ite_eq_left hvbar_pos, neg_one_mul]
  have hF_half : cdf Qbar vbar < 1 / 2 := by
    have h1 : (-1 / 4 : ℝ) + 1 ≤ Real.exp (-1 / 4) := Real.add_one_le_exp (-1 / 4)
    have h2 : Real.exp (-1 / 4) ≤ Real.exp (-vbar) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hδX_lt : (1 / 10 : ℝ) < -Real.log (1 - cdf Qbar vbar) := by
    have hneg_log_eq : -Real.log (1 - cdf Qbar vbar) = vbar := by
      rw [hcdf_eq, sub_sub_cancel, Real.log_exp, neg_neg]
    have hrate_gt : (1 / 20 : ℝ) < valueKLRate (1 / 2) (1 / 5) := by
      have hcalc : valueKLRate (1 / 2) (1 / 5) = (1 / 5 : ℝ) * Real.log (8192 / 3125) := by
        rw [valueKLRate_def, show ((1 / 5 : ℝ) / (1 / 2)) = 2 / 5 by norm_num,
          show ((1 - (1 / 5 : ℝ)) / (1 - 1 / 2)) = 8 / 5 by norm_num]
        have hpow : 4 * Real.log (8 / 5) = Real.log ((8 / 5) ^ 4) := by
          simp [Real.log_pow]
        have hmul := (Real.log_mul (by norm_num : (2 / 5 : ℝ) ≠ 0)
          (by norm_num : (8 / 5 : ℝ) ^ 4 ≠ 0)).symm
        calc (1 / 5 : ℝ) * Real.log (2 / 5) + (1 - 1 / 5) * Real.log (8 / 5)
            = (1 / 5 : ℝ) * (Real.log (2 / 5) + 4 * Real.log (8 / 5)) := by ring
          _ = (1 / 5 : ℝ) * Real.log (8192 / 3125) := by
            rw [hpow, hmul, show (2 / 5 : ℝ) * (8 / 5 : ℝ) ^ 4 = 8192 / 3125 by norm_num]
      have hlog_lb := Real.one_sub_inv_le_log_of_pos (x := (8192 / 3125 : ℝ)) (by norm_num)
      linarith
    have hprob_gt : (1 / 5 : ℝ) < drbsWorstCaseClickProb (1 / 2) (1 / 20) := by
      rw [← valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδV0 hδV_lt] at hrate_gt
      by_contra! hle
      have hle_r := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn
        ⟨drbsWorstCaseClickProb_nonneg (1 / 2) (1 / 20),
          drbsWorstCaseClickProb_le_self hp0.le hp1.le⟩
        ⟨by norm_num, by norm_num⟩ hle
      linarith
    have hvbar_gt : (1 / 10 : ℝ) < vbar := by
      rw [show vbar = (1 / 2 : ℝ) * drbsWorstCaseClickProb (1 / 2) (1 / 20) from rfl]
      linarith
    linarith
  exact ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0,
    ha, hp0, hp1, hδV0, hδV_lt, hδX0, hδX_lt, hF_half,
    drbsWorstCaseSurplus_drbsOptimalBid_pos hQbar hf_meas hf_cont hF_lc hF0
      ha hp0 hp1 hδV0 hδV_lt hδX0 hδX_lt hF_half⟩

private lemma logNormalMeasure_zero_one_withDensity :
    TauCeti.Probability.logNormalMeasure 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal 0 1 x)) := by
  have hpdf : TauCeti.Probability.logNormalPDF 0 1 =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal 0 1 x) :=
    funext (TauCeti.Probability.logNormalPDF_eq_ofReal 0 1)
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity 0 one_ne_zero, hpdf]

private lemma cdf_logNormalMeasure_zero_one_pos_lt_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < cdf (TauCeti.Probability.logNormalMeasure 0 1) x ∧
      cdf (TauCeti.Probability.logNormalMeasure 0 1) x < 1 / 2 := by
  have hcdf_eq : cdf (TauCeti.Probability.logNormalMeasure 0 1) x =
      cdf (gaussianReal 0 1) (Real.log x) := by
    rw [TauCeti.Probability.cdf_logNormalMeasure_eq 0 one_ne_zero x,
      ite_eq_right (not_le.mpr hx0),
      ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (Real.log x)]
  rw [hcdf_eq]
  refine ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (Real.log x), ?_⟩
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (Real.log_neg hx0 hx1)

/-- Joint non-vacuity witness on the standard log-normal distribution
`TauCeti.Probability.logNormalMeasure 0 1`: all standing assumptions hold simultaneously for
$(a, \bar{p}, \delta_V) = (1, 1/2, 1/20)$ and $\delta_X = -\frac{1}{2}\log(1 - F(\bar{v}))$,
and the optimal worst-case DRBS expected surplus is strictly positive. -/
theorem drbs_hypotheses_witness_logNormalMeasure :
    let Qbar : Measure ℝ := TauCeti.Probability.logNormalMeasure 0 1
    let f : ℝ → ℝ := TauCeti.Probability.logNormalPDFReal 0 1
    let a : ℝ := 1
    let pbar : ℝ := 1 / 2
    let deltaV : ℝ := 1 / 20
    let deltaX : ℝ := -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)) / 2
    IsProbabilityMeasure Qbar ∧
      Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧
      ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧
      0 < a ∧ 0 < pbar ∧ pbar < 1 ∧ 0 ≤ deltaV ∧ deltaV < -Real.log (1 - pbar) ∧
      0 < deltaX ∧ deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)) ∧
      cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2 ∧
      0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX
        (drbsOptimalBid Qbar f a pbar deltaV deltaX) := by
  dsimp only
  have hprob := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 1
  have hQbar := logNormalMeasure_zero_one_withDensity
  have hf_meas : AEMeasurable (TauCeti.Probability.logNormalPDFReal 0 1) :=
    (TauCeti.Probability.measurable_logNormalPDFReal 0 1).aemeasurable
  have hf_cont := continuousOn_logNormalPDFReal 0 1
  have hF_lc := logConcave_cdf_logNormalMeasure 0 one_ne_zero
  have hF0 := cdf_logNormalMeasure_zero 0 1
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hδV0 : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have hδV_lt := one_twentieth_lt_neg_log_one_sub_half
  set vbar : ℝ := drbsWorstCaseValue 1 (1 / 2) (1 / 20)
  have hvbar_pos : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hvbar_lt1 : vbar < 1 := by
    have h1 := drbsWorstCaseValue_le_self (deltaV := 1 / 20) ha.le hp0.le hp1.le
    linarith
  obtain ⟨hF_pos, hF_half⟩ := cdf_logNormalMeasure_zero_one_pos_lt_half hvbar_pos hvbar_lt1
  have hneg_log_pos :
      0 < -Real.log (1 - cdf (TauCeti.Probability.logNormalMeasure 0 1) vbar) := by
    linarith [Real.log_neg
      (by linarith : 0 < 1 - cdf (TauCeti.Probability.logNormalMeasure 0 1) vbar)
      (by linarith : 1 - cdf (TauCeti.Probability.logNormalMeasure 0 1) vbar < 1)]
  have hδX0 := half_pos hneg_log_pos
  have hδX_lt := half_lt_self hneg_log_pos
  exact ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0,
    ha, hp0, hp1, hδV0, hδV_lt, hδX0, hδX_lt, hF_half,
    drbsWorstCaseSurplus_drbsOptimalBid_pos hQbar hf_meas hf_cont hF_lc hF0
      ha hp0 hp1 hδV0 hδV_lt hδX0 hδX_lt hF_half⟩

/-- Limit-regime witness at $a = 3 / 4$ on `TauCeti.Probability.logNormalMeasure 0 1`:
because $3 / 4 < 1$, the log-normal CDF satisfies $0 < F(a) < 1 / 2$ at the $\bar{p} \to 1^-$ limit
valuation $a = 3 / 4$, every $0 < \delta_X < -\log(1 - F(a))$ yields
$\underline{v}(a) < b^*(a)$, and for every $\delta_V > 0$ all main-theorem hypotheses hold
eventually as $\bar{p} \to 1^-$. -/
theorem drbs_prop1_limit_witness_logNormalMeasure :
    let Qbar : Measure ℝ := TauCeti.Probability.logNormalMeasure 0 1
    let f : ℝ → ℝ := TauCeti.Probability.logNormalPDFReal 0 1
    let a : ℝ := 3 / 4
    let deltaX : ℝ := -Real.log (1 - cdf Qbar a) / 2
    0 < a ∧
      0 < cdf Qbar a ∧
      cdf Qbar a < 1 / 2 ∧
      0 < deltaX ∧
      deltaX < -Real.log (1 - cdf Qbar a) ∧
      baselineOptimalBid Qbar f a < drbsOptimalBidForValue Qbar f a deltaX ∧
      ∀ deltaV : ℝ, 0 < deltaV →
        ∀ᶠ pbar in 𝓝[<] (1 : ℝ),
          deltaV < -Real.log (1 - pbar) ∧
            deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)) ∧
            cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2 := by
  dsimp only
  have hQbar := logNormalMeasure_zero_one_withDensity
  have hf_meas : AEMeasurable (TauCeti.Probability.logNormalPDFReal 0 1) :=
    (TauCeti.Probability.measurable_logNormalPDFReal 0 1).aemeasurable
  have hf_cont := continuousOn_logNormalPDFReal 0 1
  have hF_lc := logConcave_cdf_logNormalMeasure 0 one_ne_zero
  have hF0 := cdf_logNormalMeasure_zero 0 1
  set Qbar : Measure ℝ := TauCeti.Probability.logNormalMeasure 0 1
  set f : ℝ → ℝ := TauCeti.Probability.logNormalPDFReal 0 1
  set a : ℝ := 3 / 4
  have ha : 0 < a := by norm_num [a]
  obtain ⟨hFa_pos, hFa_half⟩ := cdf_logNormalMeasure_zero_one_pos_lt_half ha (by norm_num [a])
  have hneg_log_pos : 0 < -Real.log (1 - cdf Qbar a) := by
    linarith [Real.log_neg (by linarith : 0 < 1 - cdf Qbar a)
      (by linarith : 1 - cdf Qbar a < 1)]
  set deltaX : ℝ := -Real.log (1 - cdf Qbar a) / 2
  have hδX0 : 0 < deltaX := half_pos hneg_log_pos
  have hδX_lt : deltaX < -Real.log (1 - cdf Qbar a) := half_lt_self hneg_log_pos
  have hbid_lt : baselineOptimalBid Qbar f a < drbsOptimalBidForValue Qbar f a deltaX :=
    (drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      ha hFa_pos hFa_half hδX0 hδX_lt).1
  refine ⟨ha, hFa_pos, hFa_half, hδX0, hδX_lt, hbid_lt, fun deltaV hδV ↦ ?_⟩
  have hc_lt1 : 1 - Real.exp (-deltaV) < 1 := sub_lt_self 1 (Real.exp_pos (-deltaV))
  have hlim_v : Tendsto (fun pbar ↦ drbsWorstCaseValue a pbar deltaV) (𝓝[<] 1) (𝓝 a) := by
    simpa [drbsWorstCaseValue_def] using
      tendsto_const_nhds.mul (tendsto_drbsWorstCaseClickProb_nhdsLT_one hδV.le)
  have hcont_cdf : Continuous (cdf Qbar) := by
    have : NullSingletonClass Qbar := by rw [hQbar]; infer_instance
    exact Measure.continuous_cdf_of_noAtoms Qbar
  have hlim_F : Tendsto (fun pbar ↦ cdf Qbar (drbsWorstCaseValue a pbar deltaV))
      (𝓝[<] 1) (𝓝 (cdf Qbar a)) := hcont_cdf.continuousAt.tendsto.comp hlim_v
  have hlim_log : Tendsto (fun pbar ↦ -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))
      (𝓝[<] 1) (𝓝 (-Real.log (1 - cdf Qbar a))) :=
    ((Real.continuousAt_log (by linarith : (1 - cdf Qbar a) ≠ 0)).comp
      (continuousAt_const.sub continuousAt_id)).neg.tendsto.comp hlim_F
  filter_upwards [Ioo_mem_nhdsLT hc_lt1, hlim_log.eventually (eventually_gt_nhds hδX_lt)]
    with pbar hpbar hpbar_log
  have hδV_p : deltaV < -Real.log (1 - pbar) := by
    have hlog : Real.log (1 - pbar) < -deltaV := by
      rw [← Real.log_exp (-deltaV)]
      exact Real.log_lt_log (sub_pos.mpr hpbar.2) (by linarith [hpbar.1])
    linarith
  have hv_le : drbsWorstCaseValue a pbar deltaV ≤ a := by
    have hle1 := drbsWorstCaseValue_le_self (deltaV := deltaV) ha.le
      ((sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδV))).trans hpbar.1).le
      hpbar.2.le
    nlinarith [hpbar.2]
  exact ⟨hδV_p, hpbar_log, (monotone_cdf Qbar hv_le).trans_lt hFa_half⟩

end Papers.arxiv_2410_14864

end
