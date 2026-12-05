module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibaut Mastrolia, Tianrui Xu, "Clearing
   time randomization and transaction fees for auction market design", arXiv:2405.09764 (v1),
   https://arxiv.org/abs/2405.09764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09764.ClearingPrice
public import Papers.arxiv_2405_09764.MarketModel
public import Papers.arxiv_2405_09764.CanonicalModel
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Market Quality, Full-Information Optimality, and Disintegration

This module formalizes quadratic and risk-averse market quality disutilities, strategic price
impact, the exact Poisson closed-form formula and arrival-intensity monotonicity of no-trader
market quality, the full-information two-sided optimality theorem reducing market quality disutility
by a factor of four, one-sided strategic seller payoff bounds and symmetry properties, and the
conditional disintegration of expected squared clearing spreads.

## Main declarations

* **Market quality and price impact**: `noTraderTerminalPrice`, `strategicTerminalPrice`,
  `noTraderMarketQuality`, `marketQuality`, `riskAverseMarketQuality`, `priceImpact`.
* **No-trader market quality formula and monotonicity**: `integral_inv_add_one_poissonMeasure`,
  `integral_inv_add_one_poissonMeasure_zero`, `noTraderMarketQuality_eq`,
  `noTraderMarketQuality_strictAnti_lam`.
* **Two-sided full-information optimality**: `twoSidedTerminalPrice`, `twoSidedTerminalPayoff`,
  `fullInfoStratMean`, `measurable_fullInfoStratMean`,
  `twoSidedTerminalPayoff_le_fullInfoStratMean`,
  `integral_twoSidedTerminalPayoff_le_fullInfoStratMean`, `twoSided_fullInfo_marketQuality`.
* **One-sided strategic seller payoff analysis**: `oneSided_neg_of_noTrader_lt_PStar`,
  `oneSided_strictMono_of_noTrader_lt_PStar`, `oneSided_shift_ge_fullInfoOptMean`.
* **Conditional spread disintegration**: `integrable_sq_spread_of_memLp`,
  `condExp_sq_spread_ae_eq`, `condExp_sq_spread_poisson_gaussian_ae_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09764

/-! ### Section 1: Market Quality Measures and Price Impact -/

section MarketQualityDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Terminal auction clearing price at horizon `T` in the absence of a strategic trader. -/
def noTraderTerminalPrice (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (ω : Ω) : ℝ :=
  noTraderClearingPrice (𝒜.N T ω) (fun i ↦ 𝒜.P i ω)

/-- Definitional unfolding of `noTraderTerminalPrice`. -/
theorem noTraderTerminalPrice_def (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (ω : Ω) :
    noTraderTerminalPrice 𝒜 T ω = noTraderClearingPrice (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) := by rfl

/-- Expression of `noTraderTerminalPrice` as `currentPriceSum T ω / N T ω`. -/
theorem noTraderTerminalPrice_eq_div (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (ω : Ω) :
    noTraderTerminalPrice 𝒜 T ω = 𝒜.currentPriceSum T ω / (𝒜.N T ω : ℝ) := by
  rw [noTraderTerminalPrice_def, noTraderClearingPrice_def,
    AuctionSpace.currentPriceSum_def, AuctionSpace.priceSum_def]

/-- Terminal auction clearing price at horizon `T` when the strategic seller submits `P_sub ω`. -/
def strategicTerminalPrice (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) (ω : Ω) : ℝ :=
  clearingPrice (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (P_sub ω)

/-- Definitional unfolding of `strategicTerminalPrice`. -/
theorem strategicTerminalPrice_def (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) (ω : Ω) :
    strategicTerminalPrice 𝒜 T P_sub ω =
      clearingPrice (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (P_sub ω) := by rfl

/-- Expression of `strategicTerminalPrice` via `clearingPriceOfSum` and `currentPriceSum`. -/
theorem strategicTerminalPrice_eq_clearingPriceOfSum (𝒜 : AuctionSpace Ω) (T : ℝ≥0)
    (P_sub : Ω → ℝ) (ω : Ω) :
    strategicTerminalPrice 𝒜 T P_sub ω =
      clearingPriceOfSum (𝒜.N T ω) (𝒜.currentPriceSum T ω) (P_sub ω) := by
  rw [strategicTerminalPrice_def, clearingPrice_eq_clearingPriceOfSum,
    AuctionSpace.currentPriceSum_def, AuctionSpace.priceSum_def]

/-- Quadratic market quality disutility `E[(P^{cl,∅}_T - P^*)^2]` without a strategic trader. -/
def noTraderMarketQuality (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) : ℝ :=
  ∫ ω, (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2 ∂P

/-- Definitional unfolding of `noTraderMarketQuality`. -/
theorem noTraderMarketQuality_def (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) :
    noTraderMarketQuality P 𝒜 T =
      ∫ ω, (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2 ∂P := by rfl

/-- Quadratic market quality disutility `E[(P^{cl}_T(P_{sub}) - P^*)^2]` under `P_sub`. -/
def marketQuality (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) : ℝ :=
  ∫ ω, (strategicTerminalPrice 𝒜 T P_sub ω - 𝒜.PStar ω) ^ 2 ∂P

/-- Definitional unfolding of `marketQuality`. -/
theorem marketQuality_def (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) :
    marketQuality P 𝒜 T P_sub =
      ∫ ω, (strategicTerminalPrice 𝒜 T P_sub ω - 𝒜.PStar ω) ^ 2 ∂P := by rfl

/-- Exponential risk-averse market quality disutility `E[exp(ρ |P^{cl}_T(P_{sub}) - P^*|)]`. -/
def riskAverseMarketQuality (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (ρ : ℝ)
    (P_sub : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (ρ * |strategicTerminalPrice 𝒜 T P_sub ω - 𝒜.PStar ω|) ∂P

/-- Definitional unfolding of `riskAverseMarketQuality`. -/
theorem riskAverseMarketQuality_def (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (ρ : ℝ)
    (P_sub : Ω → ℝ) :
    riskAverseMarketQuality P 𝒜 T ρ P_sub =
      ∫ ω, Real.exp (ρ * |strategicTerminalPrice 𝒜 T P_sub ω - 𝒜.PStar ω|) ∂P := by rfl

/-- Expected squared price impact `E[(P^{cl,∅}_T - P^{cl}_T(P_{sub}))^2]` of `P_sub`. -/
def priceImpact (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) : ℝ :=
  ∫ ω, (noTraderTerminalPrice 𝒜 T ω - strategicTerminalPrice 𝒜 T P_sub ω) ^ 2 ∂P

/-- Definitional unfolding of `priceImpact`. -/
theorem priceImpact_def (P : Measure Ω) (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (P_sub : Ω → ℝ) :
    priceImpact P 𝒜 T P_sub =
      ∫ ω, (noTraderTerminalPrice 𝒜 T ω - strategicTerminalPrice 𝒜 T P_sub ω) ^ 2 ∂P := by rfl

end MarketQualityDefs

/-! ### Section 2: Exact Formula and Monotonicity of No-Trader Market Quality -/

section NoTraderMarketQuality

/-- Expected reciprocal of `k + 1` under a Poisson distribution of zero rate equals `1`. -/
theorem integral_inv_add_one_poissonMeasure_zero :
    ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂poissonMeasure 0 = 1 := by
  rw [TauCeti.Probability.poissonMeasure_zero, integral_dirac]
  simp

/-- Expected reciprocal of `k + 1` under a Poisson distribution of positive rate `r > 0` equals
`(1 - exp (-r)) / r`. -/
theorem integral_inv_add_one_poissonMeasure (r : ℝ≥0) (hr : 0 < r) :
    ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂poissonMeasure r = (1 - Real.exp (-(r : ℝ))) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hexp : HasSum (fun k : ℕ ↦ (r : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (Real.exp (r : ℝ) - 1) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one, ← Real.exp_eq_exp_ℝ] using h0
  have hscaled := hexp.mul_left (Real.exp (-(r : ℝ)) / (r : ℝ))
  have hterm : (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) / (r : ℝ)) *
      ((r : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) =
      fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        ((k : ℝ) + 1)⁻¹ := by
    funext k
    have hk_fac : (Nat.factorial (k + 1) : ℝ) = (Nat.factorial k : ℝ) * ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    rw [hk_fac, pow_succ]
    field_simp
  rw [hterm] at hscaled
  rw [hscaled.tsum_eq]
  have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (Real.exp (-(r : ℝ)) / (r : ℝ)) * (Real.exp (r : ℝ) - 1)
        = (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) - Real.exp (-(r : ℝ))) / (r : ℝ) := by ring
    _ = (1 - Real.exp (-(r : ℝ))) / (r : ℝ) := by rw [hexp_mul]

private lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := m) (v := v) 1)

private lemma integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) :=
  (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq

private lemma integral_sub_mean_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  exact hvar

private lemma integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal m v = (v : ℝ) + m ^ 2 := by
  have hint := integrable_id_gaussianReal m v
  have hint2 := integrable_sq_gaussianReal m v
  have hsub := integral_sub_mean_sq_gaussianReal m v
  have hlin1 : ∫ x, (x ^ 2 - 2 * m * x) ∂gaussianReal m v =
      (∫ x, x ^ 2 ∂gaussianReal m v) - 2 * m * (∫ x, x ∂gaussianReal m v) := by
    rw [integral_sub hint2 (hint.const_mul (2 * m)), integral_const_mul]
  have hlin2 : ∫ x, (x ^ 2 - 2 * m * x + m ^ 2) ∂gaussianReal m v =
      (∫ x, (x ^ 2 - 2 * m * x) ∂gaussianReal m v) +
        ∫ _ : ℝ, m ^ 2 ∂gaussianReal m v :=
    integral_add (hint2.sub (hint.const_mul (2 * m))) (integrable_const (m ^ 2))
  have hsub' : ∫ x, (x ^ 2 - 2 * m * x + m ^ 2) ∂gaussianReal m v = (v : ℝ) := by
    rw [← hsub]; congr 1; funext x; ring
  rw [hlin2, hlin1, integral_id_gaussianReal, integral_const, probReal_univ, one_smul] at hsub'
  linarith

private lemma hasLaw_sum_range_infinitePi (n : ℕ) (muMM sigma : ℝ) :
    HasLaw (fun p : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, p i)
      (gaussianReal ((n : ℝ) * muMM) ((n : ℝ≥0) * sigmaSq sigma))
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))) := by
  let P₀ := canonicalAuctionMeasure (homogeneousIntensity 1) muMM muMM sigma
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))
  have hcan_law := isAuctionLaw_homogeneous 1 muMM muMM sigma
  have := hcan_law.isProbability
  have : IsProbabilityMeasure (P₀.map canonicalAuctionSpace.M) :=
    ⟨by rw [Measure.map_apply canonicalAuctionSpace.measurable_M MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hcan := hcan_law.hasLaw_priceSum_gaussian n
  let ψ : CanonicalAuctionOmega → Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ :=
    fun ω ↦ (canonicalAuctionSpace.M ω, (fun i ↦ canonicalAuctionSpace.P i ω),
      canonicalAuctionSpace.PStar ω, canonicalAuctionSpace.Z ω)
  have hψ : Measurable ψ := by fun_prop
  have hmap_P : P₀.map (fun ω : CanonicalAuctionOmega ↦ fun i ↦ canonicalAuctionSpace.P i ω) =
      μP := by
    have hcompP : (fun ω : CanonicalAuctionOmega ↦ fun i ↦ canonicalAuctionSpace.P i ω) =
        (Prod.fst ∘ Prod.snd) ∘ ψ := rfl
    rw [hcompP, ← Measure.map_map (measurable_fst.comp measurable_snd) hψ, hcan_law.joint_law_eq,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp : canonicalAuctionSpace.priceSum n =
      (fun p : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, p i) ∘
        (fun ω : CanonicalAuctionOmega ↦ fun i ↦ canonicalAuctionSpace.P i ω) := by
    funext ω
    exact AuctionSpace.priceSum_def canonicalAuctionSpace n ω
  refine ⟨(Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i).aemeasurable,
    ?_⟩
  change Measure.map (fun p : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, p i) μP = _
  rw [← hmap_P, Measure.map_map (by fun_prop) (by fun_prop), ← hcomp]
  exact hcan.map_eq

private lemma integral_noTrader_sub_muStar_sq (n : ℕ) (hn : 0 < n) (muStar sigma : ℝ) :
    ∫ p : ℕ → ℝ, (noTraderClearingPrice n p - muStar) ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muStar (sigmaSq sigma))) =
      sigma ^ 2 * ((n : ℝ))⁻¹ := by
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muStar (sigmaSq sigma))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_law := hasLaw_sum_range_infinitePi n muStar sigma
  have hdiv_law : HasLaw (fun p : ℕ → ℝ ↦ noTraderClearingPrice n p)
      (gaussianReal muStar (((n : ℝ≥0) * sigmaSq sigma) / ((n : ℝ≥0) ^ 2))) μP := by
    have h1 := gaussianReal_div_const hsum_law (n : ℝ)
    have hmean : (n : ℝ) * muStar / (n : ℝ) = muStar := by field_simp
    rwa [hmean] at h1
  change ∫ p : ℕ → ℝ,
    ((fun x : ℝ ↦ (x - muStar) ^ 2) ∘ fun p ↦ noTraderClearingPrice n p) p ∂μP = _
  have hm_sq : Measurable fun x : ℝ ↦ (x - muStar) ^ 2 := by fun_prop
  rw [hdiv_law.integral_comp hm_sq.aestronglyMeasurable, integral_sub_mean_sq_gaussianReal]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, coe_sigmaSq]
  field_simp

private lemma lintegral_const_sub_gaussian_sq (c muStar sigma : ℝ) :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((c - z.1) ^ 2)
        ∂((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))) =
      ENNReal.ofReal ((c - muStar) ^ 2 + sigma ^ 2) := by
  let μStar := gaussianReal muStar (sigmaSq sigma)
  let μZ := gaussianReal 0 (sigmaSq sigma)
  have hm_int : Integrable (fun x : ℝ ↦ (c - x) ^ 2) μStar := by
    have heq : (fun x : ℝ ↦ (c - x) ^ 2) = fun x : ℝ ↦ c ^ 2 - 2 * c * x + x ^ 2 := by
      funext x; ring
    rw [heq]
    exact ((integrable_const _).sub ((integrable_id_gaussianReal _ _).const_mul _)).add
      (integrable_sq_gaussianReal _ _)
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ (c - z.1) ^ 2) (μStar.prod μZ) :=
    hm_int.comp_fst μZ
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), integral_prod _ hprod_int]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  have h1 : Integrable (fun x : ℝ ↦ x - muStar) μStar :=
    (integrable_id_gaussianReal _ _).sub (integrable_const _)
  have h2 : Integrable (fun x : ℝ ↦ (x - muStar) ^ 2) μStar := by
    have hsq : (fun x : ℝ ↦ (x - muStar) ^ 2) =
        fun x : ℝ ↦ x ^ 2 - 2 * muStar * x + muStar ^ 2 := by
      funext x; ring
    rw [hsq]
    exact ((integrable_sq_gaussianReal _ _).sub
      ((integrable_id_gaussianReal _ _).const_mul _)).add (integrable_const _)
  have hlin1 : ∫ x, ((c - muStar) ^ 2 - 2 * (c - muStar) * (x - muStar)) ∂μStar =
      (∫ _ : ℝ, (c - muStar) ^ 2 ∂μStar) -
        2 * (c - muStar) * (∫ x, (x - muStar) ∂μStar) := by
    rw [integral_sub (integrable_const ((c - muStar) ^ 2)) (h1.const_mul (2 * (c - muStar))),
      integral_const_mul]
  have hlin2 : ∫ x, ((c - muStar) ^ 2 - 2 * (c - muStar) * (x - muStar) +
      (x - muStar) ^ 2) ∂μStar =
      (∫ x, ((c - muStar) ^ 2 - 2 * (c - muStar) * (x - muStar)) ∂μStar) +
        ∫ x, (x - muStar) ^ 2 ∂μStar :=
    integral_add ((integrable_const ((c - muStar) ^ 2)).sub (h1.const_mul (2 * (c - muStar)))) h2
  have heq_int : ∫ x, (c - x) ^ 2 ∂μStar =
      ∫ x, ((c - muStar) ^ 2 - 2 * (c - muStar) * (x - muStar) + (x - muStar) ^ 2) ∂μStar := by
    congr 1; funext x; ring
  rw [heq_int, hlin2, hlin1,
    integral_sub (integrable_id_gaussianReal _ _) (integrable_const _),
    integral_id_gaussianReal, integral_const, integral_const, probReal_univ, one_smul,
    integral_sub_mean_sq_gaussianReal, coe_sigmaSq]
  ring

private lemma lintegral_noTrader_spread_sq {n : ℕ} (hn : 0 < n) (muStar sigma : ℝ) :
    ∫⁻ y : (ℕ → ℝ) × ℝ × ℝ, ENNReal.ofReal ((noTraderClearingPrice n y.1 - y.2.1) ^ 2)
        ∂((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muStar (sigmaSq sigma))).prod
          ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))) =
      ENNReal.ofReal (sigma ^ 2 * (1 + ((n : ℝ))⁻¹)) := by
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muStar (sigmaSq sigma))
  let μStar := gaussianReal muStar (sigmaSq sigma)
  let μZ := gaussianReal 0 (sigmaSq sigma)
  have hm_meas : AEMeasurable (fun y : (ℕ → ℝ) × ℝ × ℝ ↦
      ENNReal.ofReal ((noTraderClearingPrice n y.1 - y.2.1) ^ 2)) (μP.prod (μStar.prod μZ)) := by
    simp only [noTraderClearingPrice_def]
    fun_prop
  rw [lintegral_prod _ hm_meas]
  dsimp only [μStar, μZ]
  simp_rw [lintegral_const_sub_gaussian_sq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv_law : HasLaw (fun p : ℕ → ℝ ↦ noTraderClearingPrice n p)
      (gaussianReal muStar (((n : ℝ≥0) * sigmaSq sigma) /
        ⟨(n : ℝ) ^ 2, sq_nonneg _⟩)) μP := by
    have h1 := gaussianReal_div_const (hasLaw_sum_range_infinitePi n muStar sigma) (n : ℝ)
    have hmean : (n : ℝ) * muStar / (n : ℝ) = muStar := by field_simp
    rwa [hmean] at h1
  have hsub_lp : MemLp (fun p : ℕ → ℝ ↦ noTraderClearingPrice n p - muStar) 2 μP :=
    (hdiv_law.memLp (memLp_id_gaussianReal 2)).sub (memLp_const muStar)
  have hp_int : Integrable (fun p : ℕ → ℝ ↦
      (noTraderClearingPrice n p - muStar) ^ 2 + sigma ^ 2) μP :=
    hsub_lp.integrable_sq.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int
    (Filter.Eventually.of_forall fun _ ↦ by positivity),
    integral_add hsub_lp.integrable_sq (integrable_const _),
    integral_noTrader_sub_muStar_sq n hn muStar sigma,
    integral_const, probReal_univ, one_smul]
  congr 1
  ring

/-- Under a homogeneous Poisson arrival law of rate `λ > 0` over horizon `T > 0` with equal mean
`muMM = muStar` and common standard deviation `sigma`, the no-trader market quality disutility
equals `sigma ^ 2 * (1 + (1 - exp (-T * λ)) / (T * λ))`. -/
theorem noTraderMarketQuality_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {T lam : ℝ≥0} {muStar sigma : ℝ}
    (hLaw : IsAuctionLaw P 𝒜 (homogeneousIntensity lam) muStar muStar sigma)
    (hT : 0 < T) (hlam : 0 < lam) :
    noTraderMarketQuality P 𝒜 T =
      sigma ^ 2 * (1 + (1 - Real.exp (-(T : ℝ) * (lam : ℝ))) / ((T : ℝ) * (lam : ℝ))) := by
  have := hLaw.isProbability
  let μM := P.map 𝒜.M
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muStar (sigmaSq sigma))
  let μStar := gaussianReal muStar (sigmaSq sigma)
  let μZ := gaussianReal 0 (sigmaSq sigma)
  have hm_tuple : Measurable (fun ω ↦ (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω)) := by
    fun_prop
  let g : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ → ℝ :=
    fun x ↦ (noTraderClearingPrice (⌊(x.1 (Ioc 0 T)).toNNReal⌋₊ + 1) x.2.1 - x.2.2.1) ^ 2
  have hg : Measurable g := by
    have hn : Measurable (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1) :=
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor).add_const 1
    have hcp : Measurable (fun x : ℕ × (ℕ → ℝ) ↦ noTraderClearingPrice x.1 x.2) := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      simp only [noTraderClearingPrice_def]
      fun_prop
    exact ((hcp.comp ((hn.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).pow_const 2
  have hcomp : (fun ω ↦ (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2) =
      g ∘ (fun ω ↦ (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω)) := by
    funext ω
    simp only [Function.comp_apply, g, noTraderTerminalPrice_def, AuctionSpace.N_def]
  have hN_law : HasLaw (fun ω ↦ 𝒜.N T ω - 1) (poissonMeasure (lam * T)) P := by
    have h := hLaw.hasLaw_N_sub_one_poisson T
    simpa [homogeneousIntensity_Ioc] using h
  have hM_law : HasLaw (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊)
      (poissonMeasure (lam * T)) μM := by
    refine ⟨((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor).aemeasurable,
      ?_⟩
    rw [Measure.map_map ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
      𝒜.measurable_M]
    have hfn : ((fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊) ∘ 𝒜.M) =
        fun ω ↦ 𝒜.N T ω - 1 := by
      funext ω; simp [AuctionSpace.N_def]
    rw [hfn]
    exact hN_law.map_eq
  have hinv_int : Integrable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) (poissonMeasure (lam * T)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpois_int : Integrable (fun k : ℕ ↦ sigma ^ 2 * (1 + ((k : ℝ) + 1)⁻¹))
      (poissonMeasure (lam * T)) :=
    ((integrable_const (1 : ℝ)).add hinv_int).const_mul (sigma ^ 2)
  have hc : (fun m : Measure ℝ≥0 ↦
      sigma ^ 2 * (1 + ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ)⁻¹)) =
      (fun k : ℕ ↦ sigma ^ 2 * (1 + ((k : ℝ) + 1)⁻¹)) ∘
        (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊) := by
    funext m; simp
  have hM_int : Integrable (fun m : Measure ℝ≥0 ↦
      sigma ^ 2 * (1 + ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ)⁻¹)) μM := by
    rw [hc]
    exact (integrable_map_measure (by fun_prop) hM_law.aemeasurable).mp
      (hM_law.map_eq ▸ hpois_int)
  have hlint : ∫⁻ ω, ENNReal.ofReal ((noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2) ∂P =
      ENNReal.ofReal (sigma ^ 2 *
        (1 + (1 - Real.exp (-(T : ℝ) * (lam : ℝ))) / ((T : ℝ) * (lam : ℝ)))) := by
    have hmap_l : ∫⁻ ω, ENNReal.ofReal ((noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2) ∂P =
        ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (fun ω ↦
          (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω))) := by
      rw [lintegral_map (Measurable.ennreal_ofReal hg) hm_tuple]
      congr 1; funext ω; exact congrArg ENNReal.ofReal (congrFun hcomp ω)
    rw [hmap_l, hLaw.joint_law_eq, lintegral_prod _ (by fun_prop)]
    dsimp only [g]
    simp_rw [lintegral_noTrader_spread_sq (Nat.succ_pos _) muStar sigma]
    rw [← ofReal_integral_eq_lintegral_ofReal hM_int
      (Filter.Eventually.of_forall fun _ ↦ by positivity), hc]
    have hmap_int : ∫ m : Measure ℝ≥0,
        ((fun k : ℕ ↦ sigma ^ 2 * (1 + ((k : ℝ) + 1)⁻¹)) ∘
          (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊)) m ∂μM =
        ∫ k : ℕ, sigma ^ 2 * (1 + ((k : ℝ) + 1)⁻¹) ∂(poissonMeasure (lam * T)) := by
      rw [← hM_law.map_eq, integral_map hM_law.aemeasurable (by fun_prop)]
      rfl
    rw [hmap_int,
      integral_const_mul, integral_add (integrable_const 1) hinv_int,
      integral_const, probReal_univ, one_smul,
      integral_inv_add_one_poissonMeasure (lam * T) (mul_pos hlam hT)]
    congr 1
    simp only [NNReal.coe_mul, neg_mul]
    ring_nf
  have hint_main : Integrable (fun ω ↦ (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2) P := by
    have hmeas : Measurable (fun ω ↦ (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2) := by
      rw [hcomp]; exact hg.comp hm_tuple
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hlint]
    exact ENNReal.ofReal_lt_top
  rw [noTraderMarketQuality_def,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_main.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (by
      have hpos : 0 < (T : ℝ) * (lam : ℝ) :=
        mul_pos (NNReal.coe_pos.mpr hT) (NNReal.coe_pos.mpr hlam)
      have hexp : Real.exp (-(T : ℝ) * (lam : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      positivity)]

private lemma one_sub_exp_neg_div_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (1 - Real.exp (-y)) / y < (1 - Real.exp (-x)) / x := by
  have hy : 0 < y := hx.trans hxy
  let t : ℝ := x / y
  have ht0 : 0 < t := div_pos hx hy
  have ht1 : t < 1 := (div_lt_one hy).mpr hxy
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-y))
    (by linarith : (0 : ℝ) ≠ -y) h1t ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have htx : t * (-y) = -x := by dsimp only [t]; field_simp
  rw [htx] at hconv
  have hmul : y * Real.exp (-x) < y * (1 - t + t * Real.exp (-y)) :=
    mul_lt_mul_of_pos_left hconv hy
  have hrhs : y * (1 - t + t * Real.exp (-y)) = (y - x) + x * Real.exp (-y) := by
    dsimp only [t]; field_simp
  rw [hrhs] at hmul
  rw [div_lt_div_iff₀ hy hx]
  linarith

/-- No-trader market quality disutility strictly decreases with the arrival intensity `λ > 0`. -/
theorem noTraderMarketQuality_strictAnti_lam
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {𝒜₁ : AuctionSpace Ω₁} {𝒜₂ : AuctionSpace Ω₂}
    {T lam₁ lam₂ : ℝ≥0} {muStar sigma : ℝ}
    (hLaw₁ : IsAuctionLaw P₁ 𝒜₁ (homogeneousIntensity lam₁) muStar muStar sigma)
    (hLaw₂ : IsAuctionLaw P₂ 𝒜₂ (homogeneousIntensity lam₂) muStar muStar sigma)
    (hT : 0 < T) (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hsigma : 0 < sigma) :
    noTraderMarketQuality P₂ 𝒜₂ T < noTraderMarketQuality P₁ 𝒜₁ T := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  rw [noTraderMarketQuality_eq hLaw₁ hT hlam₁, noTraderMarketQuality_eq hLaw₂ hT hlam₂]
  refine mul_lt_mul_of_pos_left (add_lt_add_right ?_ 1) (sq_pos_of_pos hsigma)
  have hx : 0 < (T : ℝ) * (lam₁ : ℝ) :=
    mul_pos (NNReal.coe_pos.mpr hT) (NNReal.coe_pos.mpr hlam₁)
  have hxy : (T : ℝ) * (lam₁ : ℝ) < (T : ℝ) * (lam₂ : ℝ) :=
    mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hlam) (NNReal.coe_pos.mpr hT)
  simpa [neg_mul] using one_sub_exp_neg_div_strictAnti hx hxy

end NoTraderMarketQuality

/-! ### Section 3: Full-Information Two-Sided Optimality -/

section FullInfoTwoSided

variable {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω) (T : ℝ≥0)

/-- Two-sided terminal clearing price at horizon `T` when the strategic trader submits `μ ω`. -/
def twoSidedTerminalPrice (μ : Ω → ℝ) (ω : Ω) : ℝ :=
  twoSidedClearingPrice (𝒜.N T ω) (𝒜.currentPriceSum T ω) (μ ω)

/-- Definitional unfolding of `twoSidedTerminalPrice`. -/
theorem twoSidedTerminalPrice_def (μ : Ω → ℝ) (ω : Ω) :
    twoSidedTerminalPrice 𝒜 T μ ω =
      twoSidedClearingPrice (𝒜.N T ω) (𝒜.currentPriceSum T ω) (μ ω) := by rfl

/-- Two-sided terminal payoff at horizon `T` with slope `K` and submitted price `μ ω`. -/
def twoSidedTerminalPayoff (K : ℝ) (μ : Ω → ℝ) (ω : Ω) : ℝ :=
  twoSidedPayoff K (𝒜.N T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω) (μ ω)

/-- Definitional unfolding of `twoSidedTerminalPayoff`. -/
theorem twoSidedTerminalPayoff_def (K : ℝ) (μ : Ω → ℝ) (ω : Ω) :
    twoSidedTerminalPayoff 𝒜 T K μ ω =
      twoSidedPayoff K (𝒜.N T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω) (μ ω) := by rfl

/-- Full-information optimal two-sided strategic price `μ̄_T` at horizon `T`. -/
def fullInfoStratMean (ω : Ω) : ℝ :=
  fullInfoOptMean (𝒜.N T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω)

/-- Definitional unfolding of `fullInfoStratMean`. -/
theorem fullInfoStratMean_def (ω : Ω) :
    fullInfoStratMean 𝒜 T ω =
      fullInfoOptMean (𝒜.N T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω) := by rfl

/-- The full-information optimal strategy `fullInfoStratMean 𝒜 T` is measurable with respect to
`fullInfoSigma 𝒜 T`. -/
theorem measurable_fullInfoStratMean :
    Measurable[fullInfoSigma 𝒜 T] (fullInfoStratMean 𝒜 T) := by
  have hN0 : Measurable[fullInfoSigma 𝒜 T] (𝒜.N T) :=
    (measurable_N_history 𝒜 T).mono (historyFiltration_le_fullInfoSigma 𝒜 T) le_rfl
  have hN : Measurable[fullInfoSigma 𝒜 T] (fun ω ↦ (𝒜.N T ω : ℝ)) :=
    measurable_from_top.comp hN0
  have hS : Measurable[fullInfoSigma 𝒜 T] (𝒜.currentPriceSum T) :=
    (measurable_currentPriceSum_history 𝒜 T).mono (historyFiltration_le_fullInfoSigma 𝒜 T) le_rfl
  have hP : Measurable[fullInfoSigma 𝒜 T] 𝒜.PStar := measurable_PStar_fullInfo 𝒜 T
  have heq : fullInfoStratMean 𝒜 T = fun ω ↦
      ((𝒜.N T ω : ℝ) * ((𝒜.N T ω : ℝ) + 1) * 𝒜.PStar ω -
        ((𝒜.N T ω : ℝ) - 1) * 𝒜.currentPriceSum T ω) / (2 * (𝒜.N T ω : ℝ)) := by
    funext ω; rfl
  rw [heq]
  exact (((hN.mul (hN.add_const 1)).mul hP).sub ((hN.sub_const 1).mul hS)).div
    (hN.const_mul 2)

/-- Pointwise dominance of `fullInfoStratMean 𝒜 T` over any strategy `μ` for `0 ≤ K`. -/
theorem twoSidedTerminalPayoff_le_fullInfoStratMean {K : ℝ} (hK : 0 ≤ K) (μ : Ω → ℝ) (ω : Ω) :
    twoSidedTerminalPayoff 𝒜 T K μ ω ≤
      twoSidedTerminalPayoff 𝒜 T K (fullInfoStratMean 𝒜 T) ω :=
  twoSidedPayoff_le_fullInfoOptMean hK (𝒜.N_pos T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω) (μ ω)

/-- Strict pointwise dominance of `fullInfoStratMean 𝒜 T` whenever `0 < K` and
`μ ω ≠ fullInfoStratMean 𝒜 T ω`. -/
theorem twoSidedTerminalPayoff_lt_fullInfoStratMean {K : ℝ} (hK : 0 < K) (μ : Ω → ℝ) {ω : Ω}
    (hμ : μ ω ≠ fullInfoStratMean 𝒜 T ω) :
    twoSidedTerminalPayoff 𝒜 T K μ ω <
      twoSidedTerminalPayoff 𝒜 T K (fullInfoStratMean 𝒜 T) ω :=
  twoSidedPayoff_lt_fullInfoOptMean hK (𝒜.N_pos T ω) (𝒜.currentPriceSum T ω) (𝒜.PStar ω) hμ

/-- Conditional and expected dominance of `fullInfoStratMean 𝒜 T` over any `fullInfoSigma 𝒜 t`-
measurable strategy `μ` (`t ≤ T`) when `0 ≤ K`. -/
theorem integral_twoSidedTerminalPayoff_le_fullInfoStratMean {P : Measure Ω} [IsFiniteMeasure P]
    {t : ℝ≥0} (htT : t ≤ T) {K : ℝ} (hK : 0 ≤ K) {μ : Ω → ℝ}
    (hμ : Measurable[fullInfoSigma 𝒜 t] μ)
    (hint₁ : Integrable (twoSidedTerminalPayoff 𝒜 T K μ) P)
    (hint₂ : Integrable (twoSidedTerminalPayoff 𝒜 T K (fullInfoStratMean 𝒜 T)) P) :
    ∫ ω, twoSidedTerminalPayoff 𝒜 T K μ ω ∂P ≤
      ∫ ω, twoSidedTerminalPayoff 𝒜 T K (fullInfoStratMean 𝒜 T) ω ∂P := by
  have _ : Measurable[fullInfoSigma 𝒜 T] μ := hμ.mono (fullInfoSigma_le 𝒜 htT) le_rfl
  have hcond : P[twoSidedTerminalPayoff 𝒜 T K μ | fullInfoSigma 𝒜 T] ≤ᵐ[P]
      P[twoSidedTerminalPayoff 𝒜 T K (fullInfoStratMean 𝒜 T) | fullInfoSigma 𝒜 T] :=
    condExp_mono hint₁ hint₂
      (Filter.Eventually.of_forall (twoSidedTerminalPayoff_le_fullInfoStratMean 𝒜 T hK μ))
  conv_lhs => rw [← integral_condExp (fullInfoSigma_le_ambient 𝒜 T)]
  conv_rhs => rw [← integral_condExp (fullInfoSigma_le_ambient 𝒜 T)]
  exact integral_mono_ae integrable_condExp integrable_condExp hcond

/-- At `fullInfoStratMean 𝒜 T`, the two-sided clearing spread equals half the no-trader
clearing spread at every outcome `ω`. -/
theorem twoSidedTerminalPrice_fullInfoStratMean_sub (ω : Ω) :
    twoSidedTerminalPrice 𝒜 T (fullInfoStratMean 𝒜 T) ω - 𝒜.PStar ω =
      (1 / 2 : ℝ) * (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) := by
  rw [twoSidedTerminalPrice_def, fullInfoStratMean_def,
    twoSidedClearingPrice_fullInfoOptMean_sub (𝒜.N_pos T ω), noTraderTerminalPrice_eq_div]
  ring

/-- Under a homogeneous Poisson arrival law (`λ > 0`, `T > 0`, `σ > 0`), the full-information
two-sided market quality disutility equals `(1 / 4) * noTraderMarketQuality P 𝒜 T` and is strictly
smaller than `noTraderMarketQuality P 𝒜 T`. -/
theorem twoSided_fullInfo_marketQuality {P : Measure Ω} {lam : ℝ≥0} {muStar sigma : ℝ}
    (hLaw : IsAuctionLaw P 𝒜 (homogeneousIntensity lam) muStar muStar sigma)
    (hT : 0 < T) (hlam : 0 < lam) (hsigma : 0 < sigma) :
    (∫ ω, (twoSidedTerminalPrice 𝒜 T (fullInfoStratMean 𝒜 T) ω - 𝒜.PStar ω) ^ 2 ∂P =
        (1 / 4 : ℝ) * noTraderMarketQuality P 𝒜 T) ∧
      (∫ ω, (twoSidedTerminalPrice 𝒜 T (fullInfoStratMean 𝒜 T) ω - 𝒜.PStar ω) ^ 2 ∂P <
        noTraderMarketQuality P 𝒜 T) := by
  have hsq_eq : (fun ω ↦ (twoSidedTerminalPrice 𝒜 T (fullInfoStratMean 𝒜 T) ω - 𝒜.PStar ω) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) * (noTraderTerminalPrice 𝒜 T ω - 𝒜.PStar ω) ^ 2 := by
    funext ω
    rw [twoSidedTerminalPrice_fullInfoStratMean_sub 𝒜 T ω]
    ring
  have heq : ∫ ω, (twoSidedTerminalPrice 𝒜 T (fullInfoStratMean 𝒜 T) ω - 𝒜.PStar ω) ^ 2 ∂P =
      (1 / 4 : ℝ) * noTraderMarketQuality P 𝒜 T := by
    rw [hsq_eq, integral_const_mul, noTraderMarketQuality_def]
  refine ⟨heq, ?_⟩
  rw [heq, noTraderMarketQuality_eq hLaw hT hlam]
  have hpos : 0 < (T : ℝ) * (lam : ℝ) :=
    mul_pos (NNReal.coe_pos.mpr hT) (NNReal.coe_pos.mpr hlam)
  have hexp : Real.exp (-(T : ℝ) * (lam : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmq_pos : 0 < sigma ^ 2 *
      (1 + (1 - Real.exp (-(T : ℝ) * (lam : ℝ))) / ((T : ℝ) * (lam : ℝ))) := by
    have h1 : 0 < 1 - Real.exp (-(T : ℝ) * (lam : ℝ)) := sub_pos.mpr hexp
    have h2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
    positivity
  linarith

end FullInfoTwoSided

/-! ### Section 4: One-Sided Strategic Seller Payoff Analysis -/

section OneSidedAnalysis

private lemma integrable_stratPayoffOfSum_gaussian (K : ℝ) {n : ℕ} (hn : 0 < n)
    (S xStar μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + z)) (gaussianReal 0 v) := by
  have hmeas : Measurable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + z)) := by
    simp only [stratPayoffOfSum_def]
    exact Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      (by fun_prop) measurable_const
  let C : ℝ := 2 * |K| * ((|S / n - μ| + 1) * (|S / n| + |μ| + |xStar| + 1))
  have hmajor : Integrable (fun z : ℝ ↦ C * (1 + z ^ 2)) (gaussianReal 0 v) :=
    ((integrable_const (1 : ℝ)).add (integrable_sq_gaussianReal 0 v)).const_mul C
  refine hmajor.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hb := stratPayoffOfSum_bound K hn S xStar (μ + z)
  have h1 : |S / n - (μ + z)| ≤ |S / n - μ| + |z| := by
    have : S / n - (μ + z) = (S / n - μ) - z := by ring
    rw [this]; exact abs_sub _ _
  have h2 : |S / n| + |μ + z| + |xStar| ≤ |S / n| + |μ| + |xStar| + |z| := by
    linarith [abs_add_le μ z]
  have hprod1 : |S / n - (μ + z)| ≤ (|S / n - μ| + 1) * (1 + |z|) := by
    nlinarith [abs_nonneg (S / n - μ), abs_nonneg z]
  have hprod2 : |S / n| + |μ + z| + |xStar| ≤ (|S / n| + |μ| + |xStar| + 1) * (1 + |z|) := by
    nlinarith [abs_nonneg (S / n), abs_nonneg μ, abs_nonneg xStar, abs_nonneg z]
  have h1z : (1 + |z|) * (1 + |z|) ≤ 2 * (1 + z ^ 2) := by
    have habs2 : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith [sq_nonneg (|z| - 1)]
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hA0 : 0 ≤ |S / n - μ| + 1 := by positivity
  have hB0 : 0 ≤ |S / n| + |μ| + |xStar| + 1 := by positivity
  have hprod12 : |S / n - (μ + z)| * (|S / n| + |μ + z| + |xStar|) ≤
      ((|S / n - μ| + 1) * (|S / n| + |μ| + |xStar| + 1)) * (2 * (1 + z ^ 2)) := by
    calc
      |S / n - (μ + z)| * (|S / n| + |μ + z| + |xStar|)
          ≤ ((|S / n - μ| + 1) * (1 + |z|)) *
              ((|S / n| + |μ| + |xStar| + 1) * (1 + |z|)) :=
            mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
      _ = ((|S / n - μ| + 1) * (|S / n| + |μ| + |xStar| + 1)) *
            ((1 + |z|) * (1 + |z|)) := by ring
      _ ≤ ((|S / n - μ| + 1) * (|S / n| + |μ| + |xStar| + 1)) * (2 * (1 + z ^ 2)) :=
            mul_le_mul_of_nonneg_left h1z (mul_nonneg hA0 hB0)
  have hfin : |K| * (|S / n - (μ + z)| * (|S / n| + |μ + z| + |xStar|)) ≤ C * (1 + z ^ 2) := by
    dsimp only [C]; linarith [mul_le_mul_of_nonneg_left hprod12 hK0]
  exact hb.trans hfin

private lemma stratPayoffOfSum_neg_of_lt_of_div_lt {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {S xStar s : ℝ} (hdiv : S / n < xStar) (hs : s < S / n) :
    stratPayoffOfSum K n S xStar s < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [stratPayoffOfSum_def]
  split_ifs
  have h1 : 0 < (S + s) / ((n : ℝ) + 1) - s := by
    rw [sub_pos, lt_div_iff₀ hn1_pos]
    rw [lt_div_iff₀ hn_pos] at hs
    linarith
  have h2 : (S + s) / ((n : ℝ) + 1) - xStar < 0 := by
    have hlt_div : (S + s) / ((n : ℝ) + 1) < S / n := by
      rw [div_lt_div_iff₀ hn1_pos hn_pos]
      rw [lt_div_iff₀ hn_pos] at hs
      linarith
    linarith
  exact mul_neg_of_pos_of_neg (mul_pos hK h1) h2

private lemma stratPayoffOfSum_eq_zero_of_ge (K : ℝ) (n : ℕ) (S xStar s : ℝ) (hs : S / n ≤ s) :
    stratPayoffOfSum K n S xStar s = 0 := by
  rw [stratPayoffOfSum_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hs)
  · rfl

private lemma stratPayoffOfSum_nonpos_of_div_lt {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {S xStar : ℝ} (hdiv : S / n < xStar) (s : ℝ) :
    stratPayoffOfSum K n S xStar s ≤ 0 := by
  by_cases hs : s < S / n
  · exact (stratPayoffOfSum_neg_of_lt_of_div_lt hK hn hdiv hs).le
  · rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar s (not_lt.mp hs)]

private lemma integral_pos_of_pos_on_Iio {f : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hint : Integrable f (gaussianReal 0 v)) (hnonneg : ∀ z : ℝ, 0 ≤ f z)
    {b : ℝ} (hpos : ∀ z < b, 0 < f z) :
    0 < ∫ z, f z ∂gaussianReal 0 v := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  let g : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 v z * f z
  have hg_nonneg : 0 ≤ g := fun z ↦ mul_nonneg (gaussianPDFReal_nonneg 0 v z) (hnonneg z)
  have hg_int : Integrable g volume := by
    have hw : Integrable f (volume.withDensity (gaussianPDF 0 v)) := by
      rwa [gaussianReal_of_var_ne_zero 0 hv] at hint
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hw
    simpa [g, smul_eq_mul, mul_comm] using hw
  rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
  have hsub : Iio b ⊆ Function.support g := by
    intro z hz
    simp only [Function.mem_support, ne_eq, g]
    exact (mul_pos (gaussianPDFReal_pos 0 v z hv) (hpos z hz)).ne'
  calc
    (0 : ℝ≥0∞) < volume (Iio b) := by simp
    _ ≤ volume (Function.support g) := measure_mono hsub

/-- When the no-trader benchmark price sits strictly below the efficient price (`S / n < xStar`),
the one-sided strategic seller payoff is nonpositive everywhere, strictly negative on
`(-∞, S / n)`, and strictly negative in Gaussian expectation for every target mean `μ : ℝ`. -/
theorem oneSided_neg_of_noTrader_lt_PStar {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {S xStar sigma : ℝ} (hsigma : 0 < sigma) (hdiv : S / n < xStar) :
    (∀ s : ℝ, stratPayoffOfSum K n S xStar s ≤ 0) ∧
      (∀ s < S / n, stratPayoffOfSum K n S xStar s < 0) ∧
      (∀ μ : ℝ, ∫ z, stratPayoffOfSum K n S xStar (μ + z) ∂gaussianReal 0 (sigmaSq sigma) < 0) := by
  refine ⟨stratPayoffOfSum_nonpos_of_div_lt hK hn hdiv,
    fun s hs ↦ stratPayoffOfSum_neg_of_lt_of_div_lt hK hn hdiv hs, fun μ ↦ ?_⟩
  have hint := (integrable_stratPayoffOfSum_gaussian K hn S xStar μ (sigmaSq sigma)).neg
  have hpos : 0 < ∫ z, (-stratPayoffOfSum K n S xStar (μ + z)) ∂gaussianReal 0 (sigmaSq sigma) :=
    integral_pos_of_pos_on_Iio (sigmaSq_ne_zero hsigma) hint
      (fun z ↦ neg_nonneg.mpr (stratPayoffOfSum_nonpos_of_div_lt hK hn hdiv (μ + z)))
      (b := S / n - μ)
      (fun z hz ↦ neg_pos.mpr (stratPayoffOfSum_neg_of_lt_of_div_lt hK hn hdiv (by linarith)))
  rw [integral_neg] at hpos
  linarith

/-- When `S / n < xStar`, the expected one-sided seller payoff is strictly increasing in the
chosen target mean `μ : ℝ` (so no finite `μ` attains the supremum `0`, and on any compact
`[a, b]` the maximum is uniquely attained at `b`). -/
theorem oneSided_strictMono_of_noTrader_lt_PStar {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {S xStar sigma : ℝ} (hsigma : 0 < sigma) (hdiv : S / n < xStar) :
    StrictMono (fun μ : ℝ ↦
      ∫ z, stratPayoffOfSum K n S xStar (μ + z) ∂gaussianReal 0 (sigmaSq sigma)) := by
  have hbar : S / n ≤ fullInfoOptMean n S xStar := by
    by_contra hlt
    push Not at hlt
    exact (not_lt.mpr hdiv.le) ((fullInfoOptMean_lt_div_iff hn S xStar).mp hlt)
  have hmono_pt : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      stratPayoffOfSum K n S xStar s₁ ≤ stratPayoffOfSum K n S xStar s₂ := by
    intro s₁ s₂ hs12
    by_cases hs2 : s₂ < S / n
    · have hs1 : s₁ < S / n := hs12.trans_lt hs2
      rw [stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s₁ hs1,
        stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s₂ hs2]
      have hsq1 := twoSidedPayoff_sub_eq_sq K hn S xStar s₁
      have hsq2 := twoSidedPayoff_sub_eq_sq K hn S xStar s₂
      have hc : 0 < K * (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by positivity
      have hdist : (s₂ - fullInfoOptMean n S xStar) ^ 2 ≤ (s₁ - fullInfoOptMean n S xStar) ^ 2 := by
        nlinarith [hs1.trans_le hbar, hs2.trans_le hbar]
      nlinarith
    · rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar s₂ (not_lt.mp hs2)]
      exact stratPayoffOfSum_nonpos_of_div_lt hK hn hdiv s₁
  have hstrict_pt : ∀ s₁ s₂ : ℝ, s₁ < s₂ → s₁ < S / n →
      stratPayoffOfSum K n S xStar s₁ < stratPayoffOfSum K n S xStar s₂ := by
    intro s₁ s₂ hs12 hs1
    by_cases hs2 : s₂ < S / n
    · rw [stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s₁ hs1,
        stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s₂ hs2]
      have hsq1 := twoSidedPayoff_sub_eq_sq K hn S xStar s₁
      have hsq2 := twoSidedPayoff_sub_eq_sq K hn S xStar s₂
      have hc : 0 < K * (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by positivity
      have hdist : (s₂ - fullInfoOptMean n S xStar) ^ 2 < (s₁ - fullInfoOptMean n S xStar) ^ 2 := by
        nlinarith [hs1.trans_le hbar, hs2.trans_le hbar]
      nlinarith
    · rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar s₂ (not_lt.mp hs2)]
      exact stratPayoffOfSum_neg_of_lt_of_div_lt hK hn hdiv hs1
  intro μ₁ μ₂ hμ
  have hint1 := integrable_stratPayoffOfSum_gaussian K hn S xStar μ₁ (sigmaSq sigma)
  have hint2 := integrable_stratPayoffOfSum_gaussian K hn S xStar μ₂ (sigmaSq sigma)
  have hdiff_pos : 0 < ∫ z,
      (stratPayoffOfSum K n S xStar (μ₂ + z) - stratPayoffOfSum K n S xStar (μ₁ + z))
      ∂gaussianReal 0 (sigmaSq sigma) :=
    integral_pos_of_pos_on_Iio (sigmaSq_ne_zero hsigma) (hint2.sub hint1)
      (fun z ↦ sub_nonneg.mpr (hmono_pt _ _ (by linarith)))
      (b := S / n - μ₁)
      (fun z hz ↦ sub_pos.mpr (hstrict_pt _ _ (by linarith) (by linarith)))
  rw [integral_sub hint2 hint1] at hdiff_pos
  linarith

private lemma twoSidedPayoff_div_eq_zero {K : ℝ} {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    twoSidedPayoff K n S xStar (S / n) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [twoSidedPayoff_def, twoSidedClearingPrice_def]
  field_simp
  ring

private lemma stratPayoffOfSum_eq_twoSidedPayoff_of_le {K : ℝ} {n : ℕ} (hn : 0 < n)
    (S xStar s : ℝ) (hs : s ≤ S / n) :
    stratPayoffOfSum K n S xStar s = twoSidedPayoff K n S xStar s := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s hlt
  · rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar (S / n) le_rfl,
      twoSidedPayoff_div_eq_zero hn S xStar]

/-- When `xStar ≤ S / n`, shifting the one-sided strategic seller's mean below `fullInfoOptMean`
cannot improve expected payoff over `fullInfoOptMean` (the one-sided truncation `{s < S / n}`
cuts off the upper tail `s ≥ S / n ≥ fullInfoOptMean`, shifting the optimal mean upward). -/
theorem oneSided_shift_ge_fullInfoOptMean {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {S xStar sigma : ℝ} (hdiv : xStar ≤ S / n)
    {μ : ℝ} (hμ : μ ≤ fullInfoOptMean n S xStar) :
    ∫ z, stratPayoffOfSum K n S xStar (μ + z) ∂gaussianReal 0 (sigmaSq sigma) ≤
      ∫ z, stratPayoffOfSum K n S xStar (fullInfoOptMean n S xStar + z)
        ∂gaussianReal 0 (sigmaSq sigma) := by
  let mBar : ℝ := fullInfoOptMean n S xStar
  let δ : ℝ := mBar - μ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hμ
  have hμ_eq : μ = mBar - δ := by dsimp only [δ]; ring
  have hmBar_le : mBar ≤ S / n := (fullInfoOptMean_le_div_iff hn S xStar).mpr hdiv
  let c : ℝ := K * (n : ℝ) / ((n : ℝ) + 1) ^ 2
  have hc : 0 < c := by positivity
  have hq_sq : ∀ s : ℝ, twoSidedPayoff K n S xStar s =
      twoSidedPayoff K n S xStar mBar - c * (s - mBar) ^ 2 := by
    intro s
    have h := twoSidedPayoff_sub_eq_sq K hn S xStar s
    dsimp only [mBar, c] at h ⊢
    linarith
  have hqmBar : twoSidedPayoff K n S xStar mBar = c * (S / n - mBar) ^ 2 := by
    have h0 := hq_sq (S / n)
    rw [twoSidedPayoff_div_eq_zero hn S xStar] at h0
    linarith
  have heven_le : ∀ z : ℝ,
      stratPayoffOfSum K n S xStar (μ + z) + stratPayoffOfSum K n S xStar (μ + -z) ≤
        stratPayoffOfSum K n S xStar (mBar + z) + stratPayoffOfSum K n S xStar (mBar + -z) := by
    suffices hnonneg : ∀ z : ℝ, 0 ≤ z →
        stratPayoffOfSum K n S xStar (μ + z) + stratPayoffOfSum K n S xStar (μ + -z) ≤
          stratPayoffOfSum K n S xStar (mBar + z) + stratPayoffOfSum K n S xStar (mBar + -z) by
      intro z
      rcases le_total 0 z with hz | hz
      · exact hnonneg z hz
      · have h := hnonneg (-z) (neg_nonneg.mpr hz)
        rw [neg_neg] at h
        linarith
    intro z hz
    have h1 : stratPayoffOfSum K n S xStar (μ + -z) =
        twoSidedPayoff K n S xStar (mBar - δ - z) := by
      have heq : μ + -z = mBar - δ - z := by rw [hμ_eq]; ring
      rw [heq]
      exact stratPayoffOfSum_eq_twoSidedPayoff_of_le hn S xStar _ (by linarith)
    have h2 : stratPayoffOfSum K n S xStar (mBar + -z) =
        twoSidedPayoff K n S xStar (mBar - z) := by
      have heq : mBar + -z = mBar - z := by ring
      rw [heq]
      exact stratPayoffOfSum_eq_twoSidedPayoff_of_le hn S xStar _ (by linarith)
    rw [h1, h2]
    by_cases htop : mBar + z ≤ S / n
    · have hbot : μ + z ≤ S / n := by linarith
      rw [stratPayoffOfSum_eq_twoSidedPayoff_of_le hn S xStar (μ + z) hbot,
        stratPayoffOfSum_eq_twoSidedPayoff_of_le hn S xStar (mBar + z) htop,
        hq_sq (μ + z), hq_sq (mBar - δ - z), hq_sq (mBar + z), hq_sq (mBar - z)]
      have hsq_id : ((μ + z) - mBar) ^ 2 + ((mBar - δ - z) - mBar) ^ 2 -
          (((mBar + z) - mBar) ^ 2 + ((mBar - z) - mBar) ^ 2) = 2 * δ ^ 2 := by
        rw [hμ_eq]; ring
      nlinarith [sq_nonneg δ]
    · push Not at htop
      rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar (mBar + z) htop.le]
      by_cases hmid : μ + z ≤ S / n
      · rw [stratPayoffOfSum_eq_twoSidedPayoff_of_le hn S xStar (μ + z) hmid,
          hq_sq (μ + z), hq_sq (mBar - δ - z), hq_sq (mBar - z), hqmBar]
        have hsq_id : ((μ + z) - mBar) ^ 2 + ((mBar - δ - z) - mBar) ^ 2 -
            ((mBar - z) - mBar) ^ 2 = z ^ 2 + 2 * δ ^ 2 := by
          rw [hμ_eq]; ring
        have hz_ge : S / n - mBar ≤ z := by linarith
        have hsq_z : (S / n - mBar) ^ 2 ≤ z ^ 2 := by nlinarith [sub_nonneg.mpr hmBar_le]
        nlinarith [sq_nonneg δ]
      · push Not at hmid
        rw [stratPayoffOfSum_eq_zero_of_ge K n S xStar (μ + z) hmid.le,
          hq_sq (mBar - δ - z), hq_sq (mBar - z)]
        have hsq_id : ((mBar - δ - z) - mBar) ^ 2 - ((mBar - z) - mBar) ^ 2 =
            δ ^ 2 + 2 * δ * z := by ring
        nlinarith [sq_nonneg δ, mul_nonneg hδ hz]
  let γ := gaussianReal 0 (sigmaSq sigma)
  have hsymm : γ.map Neg.neg = γ := by
    simpa [γ] using gaussianReal_map_neg (μ := 0) (v := sigmaSq sigma)
  have hmeas_μ : Measurable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + z)) := by
    simp only [stratPayoffOfSum_def]
    exact Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      (by fun_prop) measurable_const
  have hmeas_mBar : Measurable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (mBar + z)) := by
    simp only [stratPayoffOfSum_def]
    exact Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      (by fun_prop) measurable_const
  have hint_μ : Integrable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + z)) γ :=
    integrable_stratPayoffOfSum_gaussian K hn S xStar μ (sigmaSq sigma)
  have hint_mBar : Integrable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (mBar + z)) γ :=
    integrable_stratPayoffOfSum_gaussian K hn S xStar mBar (sigmaSq sigma)
  have hint_μ_neg : Integrable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + -z)) γ := by
    have hcomp : (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + -z)) =
        (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (μ + z)) ∘ Neg.neg := rfl
    rw [hcomp]
    refine (integrable_map_measure hmeas_μ.aestronglyMeasurable measurable_neg.aemeasurable).mp ?_
    rw [hsymm]
    exact hint_μ
  have hint_mBar_neg : Integrable (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (mBar + -z)) γ := by
    have hcomp : (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (mBar + -z)) =
        (fun z : ℝ ↦ stratPayoffOfSum K n S xStar (mBar + z)) ∘ Neg.neg := rfl
    rw [hcomp]
    refine (integrable_map_measure hmeas_mBar.aestronglyMeasurable
      measurable_neg.aemeasurable).mp ?_
    rw [hsymm]
    exact hint_mBar
  have heq_μ : ∫ z, stratPayoffOfSum K n S xStar (μ + -z) ∂γ =
      ∫ z, stratPayoffOfSum K n S xStar (μ + z) ∂γ := by
    have h := integral_map measurable_neg.aemeasurable hmeas_μ.aestronglyMeasurable (μ := γ)
    rw [hsymm] at h
    exact h.symm
  have heq_mBar : ∫ z, stratPayoffOfSum K n S xStar (mBar + -z) ∂γ =
      ∫ z, stratPayoffOfSum K n S xStar (mBar + z) ∂γ := by
    have h := integral_map measurable_neg.aemeasurable hmeas_mBar.aestronglyMeasurable (μ := γ)
    rw [hsymm] at h
    exact h.symm
  have hint_le : ∫ z, (stratPayoffOfSum K n S xStar (μ + z) +
      stratPayoffOfSum K n S xStar (μ + -z)) ∂γ ≤
      ∫ z, (stratPayoffOfSum K n S xStar (mBar + z) +
      stratPayoffOfSum K n S xStar (mBar + -z)) ∂γ :=
    integral_mono (hint_μ.add hint_μ_neg) (hint_mBar.add hint_mBar_neg) heven_le
  rw [integral_add hint_μ hint_μ_neg, integral_add hint_mBar hint_mBar_neg, heq_μ, heq_mBar]
    at hint_le
  change ∫ z, stratPayoffOfSum K n S xStar (μ + z) ∂γ ≤
    ∫ z, stratPayoffOfSum K n S xStar (mBar + z) ∂γ
  linarith

end OneSidedAnalysis

/-! ### Section 5: Conditional Disintegration of Market Quality -/

section Disintegration

private lemma abs_clearingPriceOfSum_sub_le {n : ℕ} (hn : 0 < n) (S s xStar : ℝ) :
    |clearingPriceOfSum n S s - xStar| ≤ |S| + |s| + |xStar| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hcp : |clearingPriceOfSum n S s| ≤ |S| + |s| := by
    rw [clearingPriceOfSum_def]
    split_ifs
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) hn2).trans (abs_add_le S s)
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
      exact (div_le_self (abs_nonneg _) hn1).trans (le_add_of_nonneg_right (abs_nonneg s))
  exact (abs_sub _ _).trans (add_le_add hcp le_rfl)

private lemma memLp_currentPriceSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muStar muMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muStar muMM sigma) (T : ℝ≥0) :
    MemLp (𝒜.currentPriceSum T) 2 P := by
  have := hLaw.isProbability
  let μM := P.map 𝒜.M
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))
  let μStar := gaussianReal muStar (sigmaSq sigma)
  let μZ := gaussianReal 0 (sigmaSq sigma)
  have hm_tuple : Measurable (fun ω ↦ (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω)) := by
    fun_prop
  let g : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ → ℝ :=
    fun x ↦ (∑ i ∈ Finset.range (⌊(x.1 (Ioc 0 T)).toNNReal⌋₊ + 1), x.2.1 i) ^ 2
  have hg : Measurable g := by
    have hn : Measurable (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1) :=
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor).add_const 1
    have hs : Measurable (fun z : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i
    exact (hs.comp
      ((hn.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).pow_const 2
  have hcomp : (fun ω ↦ (𝒜.currentPriceSum T ω) ^ 2) =
      g ∘ (fun ω ↦ (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω)) := by
    funext ω
    simp only [Function.comp_apply, g, AuctionSpace.currentPriceSum_def,
      AuctionSpace.priceSum_def, AuctionSpace.N_def]
  have hinner (m : Measure ℝ≥0) :
      ∫⁻ y : (ℕ → ℝ) × ℝ × ℝ, ENNReal.ofReal
          ((∑ i ∈ Finset.range (⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1), y.1 i) ^ 2)
          ∂(μP.prod (μStar.prod μZ)) ≤
        ENNReal.ofReal ((sigma ^ 2 + muMM ^ 2) *
          ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ) ^ 2) := by
    let n := ⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1
    have hsum_law := hasLaw_sum_range_infinitePi n muMM sigma
    have hsum_int : Integrable (fun p : ℕ → ℝ ↦ (∑ i ∈ Finset.range n, p i) ^ 2) μP :=
      (hsum_law.memLp (memLp_id_gaussianReal 2)).integrable_sq
    have hprod_int : Integrable (fun y : (ℕ → ℝ) × ℝ × ℝ ↦
        (∑ i ∈ Finset.range n, y.1 i) ^ 2) (μP.prod (μStar.prod μZ)) :=
      hsum_int.comp_fst (μStar.prod μZ)
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_prod _ hprod_int]
    simp only [integral_const, probReal_univ, one_smul]
    change ENNReal.ofReal (∫ x : ℕ → ℝ,
      ((fun y : ℝ ↦ y ^ 2) ∘ fun p : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, p i) x ∂μP) ≤ _
    rw [hsum_law.integral_comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable,
      integral_sq_gaussianReal]
    simp only [NNReal.coe_mul, NNReal.coe_natCast, coe_sigmaSq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul_eq : ((n : ℝ) * muMM) ^ 2 = muMM ^ 2 * (n : ℝ) ^ 2 := by ring
    rw [hmul_eq]
    nlinarith [sq_nonneg sigma, sq_nonneg muMM]
  have hN_law : HasLaw (fun ω ↦ 𝒜.N T ω - 1)
      (poissonMeasure (Λ (Ioc 0 T)).toNNReal) P := hLaw.hasLaw_N_sub_one_poisson T
  have hM_law : HasLaw (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊)
      (poissonMeasure (Λ (Ioc 0 T)).toNNReal) μM := by
    refine ⟨((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor).aemeasurable,
      ?_⟩
    rw [Measure.map_map ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
      𝒜.measurable_M]
    have hfn : ((fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊) ∘ 𝒜.M) =
        fun ω ↦ 𝒜.N T ω - 1 := by
      funext ω
      simp [AuctionSpace.N_def]
    rw [hfn]
    exact hN_law.map_eq
  have hpois_int : Integrable (fun k : ℕ ↦ (sigma ^ 2 + muMM ^ 2) * ((k : ℝ) + 1) ^ 2)
      (poissonMeasure (Λ (Ioc 0 T)).toNNReal) := by
    have h2 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      (Λ (Ioc 0 T)).toNNReal (p := 2) (by norm_num)
    have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      (Λ (Ioc 0 T)).toNNReal (p := 1) (by norm_num)
    have heq : (fun k : ℕ ↦ (sigma ^ 2 + muMM ^ 2) * ((k : ℝ) + 1) ^ 2) =
        fun k : ℕ ↦ (sigma ^ 2 + muMM ^ 2) * ((k : ℝ) ^ (2 : ℝ) + 2 * (k : ℝ) ^ (1 : ℝ) + 1) := by
      funext k
      rw [Real.rpow_two, Real.rpow_one]
      ring
    rw [heq]
    exact ((h2.add (h1.const_mul 2)).add (integrable_const 1)).const_mul _
  have hc : (fun m : Measure ℝ≥0 ↦
      (sigma ^ 2 + muMM ^ 2) * ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ) ^ 2) =
      (fun k : ℕ ↦ (sigma ^ 2 + muMM ^ 2) * ((k : ℝ) + 1) ^ 2) ∘
        (fun m : Measure ℝ≥0 ↦ ⌊(m (Ioc 0 T)).toNNReal⌋₊) := by
    funext m; simp
  have hM_int : Integrable (fun m : Measure ℝ≥0 ↦
      (sigma ^ 2 + muMM ^ 2) * ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ) ^ 2) μM := by
    rw [hc]
    exact (integrable_map_measure (by fun_prop) hM_law.aemeasurable).mp
      (hM_law.map_eq ▸ hpois_int)
  have hlint_fin : ∫⁻ ω, ENNReal.ofReal ((𝒜.currentPriceSum T ω) ^ 2) ∂P < ⊤ := by
    have hmap_l : ∫⁻ ω, ENNReal.ofReal ((𝒜.currentPriceSum T ω) ^ 2) ∂P =
        ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (fun ω ↦
          (𝒜.M ω, (fun i ↦ 𝒜.P i ω), 𝒜.PStar ω, 𝒜.Z ω))) := by
      rw [lintegral_map (Measurable.ennreal_ofReal hg) hm_tuple]
      congr 1; funext ω; exact congrArg ENNReal.ofReal (congrFun hcomp ω)
    rw [hmap_l, hLaw.joint_law_eq, lintegral_prod _ (by fun_prop)]
    calc
      ∫⁻ m, ∫⁻ y, ENNReal.ofReal (g (m, y)) ∂(μP.prod (μStar.prod μZ)) ∂μM
          ≤ ∫⁻ m, ENNReal.ofReal ((sigma ^ 2 + muMM ^ 2) *
              ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ) ^ 2) ∂μM := lintegral_mono hinner
      _ = ENNReal.ofReal (∫ m, (sigma ^ 2 + muMM ^ 2) *
            ((⌊(m (Ioc 0 T)).toNNReal⌋₊ + 1 : ℕ) : ℝ) ^ 2 ∂μM) :=
          (ofReal_integral_eq_lintegral_ofReal hM_int
            (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun ω ↦ (𝒜.currentPriceSum T ω) ^ 2) P := by
    refine ⟨((𝒜.measurable_currentPriceSum T).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_fin
  exact (memLp_two_iff_integrable_sq
    (𝒜.measurable_currentPriceSum T).aestronglyMeasurable).mpr hint_sq

/-- Square-integrability of the terminal clearing spread `P^{cl}_T(μ + Z) - P^*` whenever `μ`
belongs to `L^2(P)`. -/
theorem integrable_sq_spread_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muStar muMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muStar muMM sigma)
    (T : ℝ≥0) {μ : Ω → ℝ} (hμ_meas : Measurable μ) (hμ_lp : MemLp μ 2 P) :
    Integrable (fun ω ↦
      (strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) ^ 2) P := by
  have hdom_lp : MemLp (fun ω ↦
      |𝒜.currentPriceSum T ω| + |μ ω| + |𝒜.Z ω| + |𝒜.PStar ω|) 2 P :=
    (((memLp_currentPriceSum hLaw T).abs.add hμ_lp.abs).add
      (hLaw.memLp_Z 2).abs).add (hLaw.memLp_PStar 2).abs
  have hmeas : Measurable (fun ω ↦
      strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) := by
    have hcp : Measurable (fun z : ℕ × ℝ × ℝ ↦ clearingPriceOfSum z.1 z.2.1 z.2.2) := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      simp only [clearingPriceOfSum_def]
      exact Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.div_const _))
        ((measurable_fst.add measurable_snd).div_const _) (measurable_fst.div_const _)
    have heq : (fun ω ↦ strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) =
        fun ω ↦ clearingPriceOfSum (𝒜.N T ω) (𝒜.currentPriceSum T ω) (μ ω + 𝒜.Z ω) -
          𝒜.PStar ω := by
      funext ω; rw [strategicTerminalPrice_eq_clearingPriceOfSum]
    rw [heq]
    exact (hcp.comp ((𝒜.measurable_N T).prodMk
      ((𝒜.measurable_currentPriceSum T).prodMk (hμ_meas.add 𝒜.measurable_Z)))).sub
      𝒜.measurable_PStar
  have hspread_lp : MemLp (fun ω ↦
      strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) 2 P := by
    refine hdom_lp.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, strategicTerminalPrice_eq_clearingPriceOfSum]
    have h1 := abs_clearingPriceOfSum_sub_le (𝒜.N_pos T ω)
      (𝒜.currentPriceSum T ω) (μ ω + 𝒜.Z ω) (𝒜.PStar ω)
    have h2 : |μ ω + 𝒜.Z ω| ≤ |μ ω| + |𝒜.Z ω| := abs_add_le _ _
    linarith
  exact hspread_lp.integrable_sq

/-- Disintegration of the conditional expected squared clearing spread given
`historyFiltration 𝒜 t` (`t ≤ T`): conditioning freezes `(N_t, currentPriceSum t, μ)` and
integrates over the independent future market observables and efficient price `P^*`. -/
theorem condExp_sq_spread_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muStar muMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muStar muMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) {μ : Ω → ℝ}
    (hμ : Measurable[historyFiltration 𝒜 t] μ) (hμ_lp : MemLp μ 2 P) :
    P[fun ω ↦ (strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) ^ 2 |
        historyFiltration 𝒜 t] =ᵐ[P]
      fun ω ↦ ∫ y,
        (clearingPriceOfSum
          (𝒜.N t ω + ⌊(y.1 (Ioc t T)).toNNReal⌋₊)
          (𝒜.currentPriceSum t ω +
            ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j)
          (μ ω + y.2.2.2) - y.2.2.1) ^ 2
        ∂(P.map (futureCoord 𝒜 t)) := by
  let X : Ω → ℕ × ℝ × ℝ := fun ω ↦ (𝒜.N t ω, 𝒜.currentPriceSum t ω, μ ω)
  have hX : Measurable[historyFiltration 𝒜 t] X :=
    (measurable_N_history 𝒜 t).prodMk ((measurable_currentPriceSum_history 𝒜 t).prodMk hμ)
  let f : (ℕ × ℝ × ℝ) × (Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ) → ℝ := fun z ↦
    (clearingPriceOfSum (z.1.1 + ⌊(z.2.1 (Ioc t T)).toNNReal⌋₊)
      (z.1.2.1 + ∑ j ∈ Finset.range ⌊(z.2.1 (Ioc t T)).toNNReal⌋₊, z.2.2.1 j)
      (z.1.2.2 + z.2.2.2.2) - z.2.2.2.1) ^ 2
  have hf : Measurable f := by
    have hcp : Measurable (fun w : ℕ × ℝ × ℝ ↦ clearingPriceOfSum w.1 w.2.1 w.2.2) := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      simp only [clearingPriceOfSum_def]
      exact Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.div_const _))
        ((measurable_fst.add measurable_snd).div_const _) (measurable_fst.div_const _)
    have hm_cnt : Measurable (fun y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ ↦
        ⌊(y.1 (Ioc t T)).toNNReal⌋₊) :=
      ((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).ennreal_toNNReal.nat_floor
    have hm_sum : Measurable (fun y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ ↦
        ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j) := by
      have hs : Measurable (fun w : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range w.1, w.2 j) :=
        measurable_from_prod_countable_right fun n ↦
          Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
      exact hs.comp (hm_cnt.prodMk (measurable_fst.comp measurable_snd))
    have hn_arg : Measurable (fun z : (ℕ × ℝ × ℝ) × (Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ) ↦
        z.1.1 + ⌊(z.2.1 (Ioc t T)).toNNReal⌋₊) :=
      (measurable_fst.comp measurable_fst).add (hm_cnt.comp measurable_snd)
    have hS_arg : Measurable (fun z : (ℕ × ℝ × ℝ) × (Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ) ↦
        z.1.2.1 + ∑ j ∈ Finset.range ⌊(z.2.1 (Ioc t T)).toNNReal⌋₊, z.2.2.1 j) :=
      (measurable_fst.comp (measurable_snd.comp measurable_fst)).add (hm_sum.comp measurable_snd)
    have hs_arg : Measurable (fun z : (ℕ × ℝ × ℝ) × (Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ) ↦
        z.1.2.2 + z.2.2.2.2) :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact ((hcp.comp (hn_arg.prodMk (hS_arg.prodMk hs_arg))).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).pow_const 2
  have hae : (fun ω ↦ (strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) ^ 2)
      =ᵐ[P] fun ω ↦ f (X ω, futureCoord 𝒜 t ω) := by
    filter_upwards [ae_N_add_futureCount hLaw htT, ae_currentPriceSum_add_futureSum hLaw htT]
      with ω hN hS
    simp only [f, X, futureCoord_def]
    rw [strategicTerminalPrice_eq_clearingPriceOfSum, hN, hS]
  have hint : Integrable (fun ω ↦ f (X ω, futureCoord 𝒜 t ω)) P :=
    (integrable_sq_spread_of_memLp hLaw T (hμ.mono (historyFiltration_le_ambient 𝒜 t) le_rfl)
      hμ_lp).congr hae
  exact (condExp_congr_ae hae).trans
    (condExp_comp_futureCoord_ae_eq hLaw t hX hf.stronglyMeasurable hint)

private lemma integrable_triple_gaussian_bound (n₀ m : ℕ) (hn₀ : 0 < n₀)
    (S₀ μ₀ muMM muStar sigma : ℝ) :
    let μw := (gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod
      ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))
    let B := 4 * ((|S₀| + |μ₀|) ^ 2 + (sigma ^ 2 + muMM ^ 2) + sigma ^ 2 +
      (muStar ^ 2 + sigma ^ 2))
    Integrable (fun w : ℝ × ℝ × ℝ ↦
      (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2) μw ∧
    ∫ w : ℝ × ℝ × ℝ,
      (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2 ∂μw ≤
      B * ((m : ℝ) + 1) ^ 2 := by
  intro μw B
  have hi1 : Integrable (fun w : ℝ × ℝ × ℝ ↦ w.1 ^ 2) μw :=
    (integrable_sq_gaussianReal _ _).comp_fst _
  have hi23 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))) :=
    (integrable_sq_gaussianReal _ _).comp_fst _
  have hi32 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))) :=
    (integrable_sq_gaussianReal _ _).comp_snd _
  have hi2 : Integrable (fun w : ℝ × ℝ × ℝ ↦ w.2.1 ^ 2) μw := hi23.comp_snd _
  have hi3 : Integrable (fun w : ℝ × ℝ × ℝ ↦ w.2.2 ^ 2) μw := hi32.comp_snd _
  have hint_dom : Integrable (fun w : ℝ × ℝ × ℝ ↦
      4 * ((|S₀| + |μ₀|) ^ 2 + w.1 ^ 2 + w.2.2 ^ 2 + w.2.1 ^ 2)) μw :=
    ((((integrable_const _).add hi1).add hi3).add hi2).const_mul 4
  have hpt_le : ∀ w : ℝ × ℝ × ℝ,
      (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2 ≤
        4 * ((|S₀| + |μ₀|) ^ 2 + w.1 ^ 2 + w.2.2 ^ 2 + w.2.1 ^ 2) := by
    intro w
    have hb := abs_clearingPriceOfSum_sub_le (Nat.add_pos_left hn₀ m)
      (S₀ + w.1) (μ₀ + w.2.2) w.2.1
    have hS := abs_add_le S₀ w.1
    have hs := abs_add_le μ₀ w.2.2
    have hsum_le : |clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1| ≤
        (|S₀| + |μ₀|) + |w.1| + |w.2.2| + |w.2.1| := by linarith
    have ha1 : |w.1| ^ 2 = w.1 ^ 2 := sq_abs _
    have ha2 : |w.2.1| ^ 2 = w.2.1 ^ 2 := sq_abs _
    have ha3 : |w.2.2| ^ 2 = w.2.2 ^ 2 := sq_abs _
    have habs_sq : (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2 =
        |clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1| ^ 2 := (sq_abs _).symm
    rw [habs_sq]
    nlinarith [abs_nonneg (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1),
      abs_nonneg S₀, abs_nonneg μ₀, abs_nonneg w.1, abs_nonneg w.2.2, abs_nonneg w.2.1,
      sq_nonneg ((|S₀| + |μ₀|) - |w.1|), sq_nonneg ((|S₀| + |μ₀|) - |w.2.2|),
      sq_nonneg ((|S₀| + |μ₀|) - |w.2.1|), sq_nonneg (|w.1| - |w.2.2|),
      sq_nonneg (|w.1| - |w.2.1|), sq_nonneg (|w.2.2| - |w.2.1|)]
  have hmeas_w : Measurable (fun w : ℝ × ℝ × ℝ ↦
      (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2) := by
    have hcp : Measurable (fun z : ℝ × ℝ ↦ clearingPriceOfSum (n₀ + m) z.1 z.2) := by
      simp only [clearingPriceOfSum_def]
      exact Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.div_const _))
        ((measurable_fst.add measurable_snd).div_const _) (measurable_fst.div_const _)
    exact ((hcp.comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.add (measurable_snd.comp measurable_snd)))).sub
      (measurable_fst.comp measurable_snd)).pow_const 2
  have hint_w : Integrable (fun w : ℝ × ℝ × ℝ ↦
      (clearingPriceOfSum (n₀ + m) (S₀ + w.1) (μ₀ + w.2.2) - w.2.1) ^ 2) μw := by
    refine hint_dom.mono' hmeas_w.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_le w
  refine ⟨hint_w, ?_⟩
  have h1e : ∫ w : ℝ × ℝ × ℝ, w.1 ^ 2 ∂μw = (m : ℝ) * sigma ^ 2 + ((m : ℝ) * muMM) ^ 2 := by
    rw [integral_prod _ hi1]
    simp [integral_sq_gaussianReal, coe_sigmaSq]
  have h2e : ∫ w : ℝ × ℝ × ℝ, w.2.1 ^ 2 ∂μw = muStar ^ 2 + sigma ^ 2 := by
    rw [integral_prod _ hi2]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_prod _ hi23]
    simp [integral_sq_gaussianReal, coe_sigmaSq, add_comm]
  have h3e : ∫ w : ℝ × ℝ × ℝ, w.2.2 ^ 2 ∂μw = sigma ^ 2 := by
    rw [integral_prod _ hi3]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_prod _ hi32]
    simp [integral_sq_gaussianReal, coe_sigmaSq]
  have ha1 : Integrable (fun w : ℝ × ℝ × ℝ ↦ (|S₀| + |μ₀|) ^ 2 + w.1 ^ 2) μw :=
    (integrable_const _).add hi1
  have ha2 : Integrable (fun w : ℝ × ℝ × ℝ ↦
      (|S₀| + |μ₀|) ^ 2 + w.1 ^ 2 + w.2.2 ^ 2) μw := ha1.add hi3
  have hint_dom_val : ∫ w : ℝ × ℝ × ℝ,
      4 * ((|S₀| + |μ₀|) ^ 2 + w.1 ^ 2 + w.2.2 ^ 2 + w.2.1 ^ 2) ∂μw =
      4 * ((|S₀| + |μ₀|) ^ 2 + ((m : ℝ) * sigma ^ 2 + ((m : ℝ) * muMM) ^ 2) +
        sigma ^ 2 + (muStar ^ 2 + sigma ^ 2)) := by
    rw [integral_const_mul, integral_add ha2 hi2, integral_add ha1 hi3,
      integral_add (integrable_const _) hi1, integral_const, probReal_univ, one_smul,
      h1e, h2e, h3e]
  have hbound_m : 4 * ((|S₀| + |μ₀|) ^ 2 + ((m : ℝ) * sigma ^ 2 + ((m : ℝ) * muMM) ^ 2) +
      sigma ^ 2 + (muStar ^ 2 + sigma ^ 2)) ≤ B * ((m : ℝ) + 1) ^ 2 := by
    dsimp only [B]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hm2_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hmul_eq : ((m : ℝ) * muMM) ^ 2 = muMM ^ 2 * (m : ℝ) ^ 2 := by ring
    rw [hmul_eq]
    nlinarith [sq_nonneg sigma, sq_nonneg muMM, sq_nonneg muStar, sq_nonneg (|S₀| + |μ₀|)]
  exact (integral_mono hint_w hint_dom hpt_le).trans (hint_dom_val.le.trans hbound_m)

/-- Explicit Poisson–Gaussian disintegration of the conditional expected squared clearing spread
given `historyFiltration 𝒜 t` (`t ≤ T`), integrating over the future arrival count
`m ~ Poisson(Λ(t, T])` and the independent Gaussian block sum, efficient price `P^*`, and
submission noise `Z`. -/
theorem condExp_sq_spread_poisson_gaussian_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muStar muMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muStar muMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) {μ : Ω → ℝ}
    (hμ : Measurable[historyFiltration 𝒜 t] μ) (hμ_lp : MemLp μ 2 P) :
    P[fun ω ↦ (strategicTerminalPrice 𝒜 T (fun ω' ↦ μ ω' + 𝒜.Z ω') ω - 𝒜.PStar ω) ^ 2 |
        historyFiltration 𝒜 t] =ᵐ[P]
      fun ω ↦ ∫ m : ℕ,
        (∫ w : ℝ × ℝ × ℝ,
          (clearingPriceOfSum (𝒜.N t ω + m) (𝒜.currentPriceSum t ω + w.1)
            (μ ω + w.2.2) - w.2.1) ^ 2
          ∂((gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod
            ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))))
        ∂(poissonMeasure (Λ (Ioc t T)).toNNReal) := by
  have := hLaw.isProbability
  let μM_fut := P.map (fun ω ↦ (𝒜.M ω).restrict (Ioi t))
  let μP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))
  let μStar := gaussianReal muStar (sigmaSq sigma)
  let μZ := gaussianReal 0 (sigmaSq sigma)
  let r := (Λ (Ioc t T)).toNNReal
  have hm_cnt : Measurable (fun mFut : Measure ℝ≥0 ↦ ⌊(mFut (Ioc t T)).toNNReal⌋₊) :=
    ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
  have hM_fut_law : HasLaw (fun mFut : Measure ℝ≥0 ↦ ⌊(mFut (Ioc t T)).toNNReal⌋₊)
      (poissonMeasure r) μM_fut := by
    refine ⟨hm_cnt.aemeasurable, ?_⟩
    have hm_res : Measurable (fun ω ↦ (𝒜.M ω).restrict (Ioi t)) :=
      (Measure.measurable_measure.mpr fun A hA ↦ by
        change Measurable fun b : Measure ℝ≥0 ↦ b.restrict (Ioi t) A
        have heq : (fun m : Measure ℝ≥0 ↦ m.restrict (Ioi t) A) = fun m ↦ m (A ∩ Ioi t) := by
          funext m; exact Measure.restrict_apply hA
        rw [heq]
        exact Measure.measurable_coe (hA.inter measurableSet_Ioi)).comp 𝒜.measurable_M
    rw [Measure.map_map hm_cnt hm_res]
    have hcomp : (fun mFut : Measure ℝ≥0 ↦ ⌊(mFut (Ioc t T)).toNNReal⌋₊) ∘
        (fun ω ↦ (𝒜.M ω).restrict (Ioi t)) =
        fun ω ↦ ⌊(𝒜.M ω (Ioc t T)).toNNReal⌋₊ := by
      funext ω
      simp [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [hcomp]
    exact (hLaw.isPoissonRM.hasLaw_nat_count_Ioc t T).map_eq
  filter_upwards [condExp_sq_spread_ae_eq hLaw htT hμ hμ_lp] with ω hω
  rw [hω, map_futureCoord hLaw t]
  let n₀ := 𝒜.N t ω
  let S₀ := 𝒜.currentPriceSum t ω
  let μ₀ := μ ω
  let φ : ℕ × ℝ × ℝ × ℝ → ℝ := fun w ↦
    (clearingPriceOfSum (n₀ + w.1) (S₀ + w.2.1) (μ₀ + w.2.2.2) - w.2.2.1) ^ 2
  have hφ_meas : Measurable φ := by
    have hcp : Measurable (fun w : ℕ × ℝ × ℝ ↦ clearingPriceOfSum w.1 w.2.1 w.2.2) := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      simp only [clearingPriceOfSum_def]
      exact Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.div_const _))
        ((measurable_fst.add measurable_snd).div_const _) (measurable_fst.div_const _)
    exact ((hcp.comp ((measurable_const.add measurable_fst).prodMk
      ((measurable_const.add (measurable_fst.comp measurable_snd)).prodMk
        (measurable_const.add (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).sub
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).pow_const 2
  have hinner_m (m : ℕ) :
      ∫ y : (ℕ → ℝ) × ℝ × ℝ, φ (m, ∑ j ∈ Finset.range m, y.1 j, y.2.1, y.2.2)
          ∂(μP.prod (μStar.prod μZ)) =
        ∫ w : ℝ × ℝ × ℝ, φ (m, w)
          ∂((gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod
            (μStar.prod μZ)) := by
    let ψ : (ℕ → ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun y ↦ (∑ j ∈ Finset.range m, y.1 j, y.2.1, y.2.2)
    have hψ : Measurable ψ :=
      ((Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j).comp
        measurable_fst).prodMk measurable_snd
    have hmap_ψ : (μP.prod (μStar.prod μZ)).map ψ =
        (gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod (μStar.prod μZ) := by
      have h1 : ψ = Prod.map (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, p j) id := rfl
      rw [h1, ← Measure.map_prod_map μP (μStar.prod μZ)
        (Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j) measurable_id,
        Measure.map_id, (hasLaw_sum_range_infinitePi m muMM sigma).map_eq]
    have hφ_m : Measurable (fun w : ℝ × ℝ × ℝ ↦ φ (m, w)) :=
      hφ_meas.comp (measurable_const.prodMk measurable_id)
    rw [← hmap_ψ, integral_map hψ.aemeasurable hφ_m.aestronglyMeasurable]
  have hm_sum_meas : Measurable (fun y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ ↦
      ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j) := by
    have hs : Measurable (fun w : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range w.1, w.2 j) :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
    exact hs.comp ((hm_cnt.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm_all : Measurable (fun y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ ↦
      φ (⌊(y.1 (Ioc t T)).toNNReal⌋₊,
        ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j, y.2.2.1, y.2.2.2)) :=
    hφ_meas.comp ((hm_cnt.comp measurable_fst).prodMk
      (hm_sum_meas.prodMk (measurable_snd.comp measurable_snd)))
  let F : ℕ → ℝ := fun m ↦ ∫ w : ℝ × ℝ × ℝ, φ (m, w)
    ∂((gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod (μStar.prod μZ))
  have hF_meas : Measurable F := by fun_prop
  have hlint_eq :
      ∫⁻ y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ,
        ENNReal.ofReal (φ (⌊(y.1 (Ioc t T)).toNNReal⌋₊,
          ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j, y.2.2.1, y.2.2.2))
        ∂(μM_fut.prod (μP.prod (μStar.prod μZ))) =
      ∫⁻ m : ℕ, ENNReal.ofReal (F m) ∂(poissonMeasure r) := by
    rw [lintegral_prod _ (Measurable.ennreal_ofReal hm_all).aemeasurable]
    have hstep (mFut : Measure ℝ≥0) :
        ∫⁻ y : (ℕ → ℝ) × ℝ × ℝ, ENNReal.ofReal (φ (⌊(mFut (Ioc t T)).toNNReal⌋₊,
            ∑ j ∈ Finset.range ⌊(mFut (Ioc t T)).toNNReal⌋₊, y.1 j, y.2.1, y.2.2))
            ∂(μP.prod (μStar.prod μZ)) =
          ENNReal.ofReal (F ⌊(mFut (Ioc t T)).toNNReal⌋₊) := by
      let m := ⌊(mFut (Ioc t T)).toNNReal⌋₊
      let ψ : (ℕ → ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun y ↦ (∑ j ∈ Finset.range m, y.1 j, y.2.1, y.2.2)
      have hψ : Measurable ψ :=
        ((Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j).comp
          measurable_fst).prodMk measurable_snd
      have hmap_ψ : (μP.prod (μStar.prod μZ)).map ψ =
          (gaussianReal ((m : ℝ) * muMM) ((m : ℝ≥0) * sigmaSq sigma)).prod (μStar.prod μZ) := by
        have h1 : ψ = Prod.map (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, p j) id := rfl
        rw [h1, ← Measure.map_prod_map μP (μStar.prod μZ)
          (Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j) measurable_id,
          Measure.map_id, (hasLaw_sum_range_infinitePi m muMM sigma).map_eq]
      have hφ_m : Measurable (fun w : ℝ × ℝ × ℝ ↦ φ (m, w)) :=
        hφ_meas.comp (measurable_const.prodMk measurable_id)
      have hint_y : Integrable (fun y : (ℕ → ℝ) × ℝ × ℝ ↦
          φ (m, ∑ j ∈ Finset.range m, y.1 j, y.2.1, y.2.2)) (μP.prod (μStar.prod μZ)) := by
        have hcomp_y : (fun y : (ℕ → ℝ) × ℝ × ℝ ↦
            φ (m, ∑ j ∈ Finset.range m, y.1 j, y.2.1, y.2.2)) =
            (fun w : ℝ × ℝ × ℝ ↦ φ (m, w)) ∘ ψ := rfl
        rw [hcomp_y]
        refine (integrable_map_measure hφ_m.aestronglyMeasurable hψ.aemeasurable).mp ?_
        rw [hmap_ψ]
        exact (integrable_triple_gaussian_bound n₀ m (𝒜.N_pos t ω) S₀ μ₀ muMM muStar sigma).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hinner_m m]
    simp_rw [hstep]
    rw [← lintegral_map (Measurable.ennreal_ofReal hF_meas) hm_cnt, hM_fut_law.map_eq]
  have hint_rhs : Integrable F (poissonMeasure r) := by
    let B := 4 * ((|S₀| + |μ₀|) ^ 2 + (sigma ^ 2 + muMM ^ 2) + sigma ^ 2 +
      (muStar ^ 2 + sigma ^ 2))
    have hpois_dom : Integrable (fun m : ℕ ↦ B * ((m : ℝ) + 1) ^ 2) (poissonMeasure r) := by
      have h2 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
      have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
      have heq : (fun m : ℕ ↦ B * ((m : ℝ) + 1) ^ 2) =
          fun m : ℕ ↦ B * ((m : ℝ) ^ (2 : ℝ) + 2 * (m : ℝ) ^ (1 : ℝ) + 1) := by
        funext m; rw [Real.rpow_two, Real.rpow_one]; ring
      rw [heq]
      exact ((h2.add (h1.const_mul 2)).add (integrable_const 1)).const_mul B
    refine hpois_dom.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integrable_triple_gaussian_bound n₀ m (𝒜.N_pos t ω) S₀ μ₀ muMM muStar sigma).2
  have hint_lhs : Integrable (fun y : Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ ↦
      φ (⌊(y.1 (Ioc t T)).toNNReal⌋₊,
        ∑ j ∈ Finset.range ⌊(y.1 (Ioc t T)).toNNReal⌋₊, y.2.1 j, y.2.2.1, y.2.2.2))
      (μM_fut.prod (μP.prod (μStar.prod μZ))) := by
    refine ⟨hm_all.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_lhs.aestronglyMeasurable,
    hlint_eq,
    ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hint_rhs.aestronglyMeasurable]

end Disintegration

end Papers.arxiv_2405_09764

end
