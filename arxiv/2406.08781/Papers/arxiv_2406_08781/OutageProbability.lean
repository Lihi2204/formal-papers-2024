module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Benamira, Fatiha Merazka, Güneş
   Karabulut Kurt, "Outage Probability in Network Coding Based Cooperative Wireless Networks
   over Nakagami-m Fading Channels", arXiv:2406.08781 (v1), https://arxiv.org/abs/2406.08781.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_08781/README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2406_08781.SystemModel
public import Papers.arxiv_2406_08781.NakagamiLink

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Outage Probability over Nakagami-m Fading Channels

This module formalizes the cooperative Nakagami-$m$ wireless channel ensemble, the
independent-link outage event calculus, the exact and union-sum analytical outage probability
expressions for the two-source-destination-pair, two-relay network and its extended $N$-pair,
$M$-relay generalization, strict upper-bound and counterexample comparisons, and the high-SNR
asymptotic equivalence from Section 3 of Benamira, Merazka, and Karabulut Kurt (*Outage
Probability in Network Coding Based Cooperative Wireless Networks over Nakagami-$m$ Fading
Channels*, `arXiv:2406.08781v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_08781.CooperativeNakagamiChannel`,
  `Papers.arxiv_2406_08781.CooperativeNakagamiChannel.snr`,
  `Papers.arxiv_2406_08781.CooperativeNakagamiChannel.avgSnr`,
  `Papers.arxiv_2406_08781.CooperativeNakagamiChannel.snr_law`,
  `Papers.arxiv_2406_08781.CooperativeNakagamiChannel.snr_indep`,
  `Papers.arxiv_2406_08781.canonicalNakagamiChannel`: cooperative Nakagami-$m$ fading ensemble
  with independent Gamma-distributed link SNRs and its canonical product-measure realization.
* `Papers.arxiv_2406_08781.linkOutageEvent`,
  `Papers.arxiv_2406_08781.prob_iInter_linkOutage`,
  `Papers.arxiv_2406_08781.prob_iInter_compl_linkOutage`,
  `Papers.arxiv_2406_08781.prob_inter_compl_iInter_linkOutage`: independent-link outage event
  intersection and complement probability calculus.
* `Papers.arxiv_2406_08781.twoPairOutageEvent`,
  `Papers.arxiv_2406_08781.twoPairOutageExact`,
  `Papers.arxiv_2406_08781.twoPairOutageExactIID`,
  `Papers.arxiv_2406_08781.twoPairOutageApproxThresh`,
  `Papers.arxiv_2406_08781.twoPairOutageApprox`,
  `Papers.arxiv_2406_08781.twoPairOutageApproxIID`,
  `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_eq`,
  `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_iid_eq`,
  `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_lt_approx`,
  `Papers.arxiv_2406_08781.twoPairOutageApproxIID_gt_one_at_zero_dB`,
  `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_ne_approx_at_zero_dB`,
  `Papers.arxiv_2406_08781.twoPairOutageApprox_rate_mismatch`: exact and union-sum outage
  formulas, strict inequality, and low-SNR / rate-mismatch witnesses for the two-pair network.
* `Papers.arxiv_2406_08781.extOutageEvent`,
  `Papers.arxiv_2406_08781.extOutageExact`,
  `Papers.arxiv_2406_08781.extOutageExactIID`,
  `Papers.arxiv_2406_08781.extOutageApprox`,
  `Papers.arxiv_2406_08781.extOutageApproxHetero`,
  `Papers.arxiv_2406_08781.extOutageApproxIID`,
  `Papers.arxiv_2406_08781.prob_extOutageEvent_eq`,
  `Papers.arxiv_2406_08781.prob_extOutageEvent_iid_eq`,
  `Papers.arxiv_2406_08781.prob_extOutageEvent_lt_approx`,
  `Papers.arxiv_2406_08781.tendsto_prob_extOutageEvent_div_approx_one`: extended $N$-pair,
  $M$-relay outage probability, strict comparison, and high-SNR asymptotic ratio limit.

## Source correspondence

* Section 3, Eq. (5)–(8) and Eq. (14)–(17): `twoPairOutageEvent`, `twoPairOutageExact`,
  `twoPairOutageExactIID`, `twoPairOutageApproxThresh`, `twoPairOutageApprox`,
  `twoPairOutageApproxIID`, `twoPairOutageApproxIID_eq_three_sub`,
  `twoPairOutageApproxIID_eq_poly`, `twoPairOutageExactIID_eq`, `twoPairOutageApprox_iid`,
  `prob_twoPairOutageEvent_eq`, `prob_twoPairOutageEvent_iid_eq`,
  `prob_twoPairOutageEvent_lt_approx`.
* Section 3, Theorem 1 (Eq. (21)–(23)) and Theorem 2 (Eq. (24)): `extOutageEvent`,
  `extOutageExact`, `extOutageExactIID`, `extOutageApprox`, `extOutageApproxHetero`,
  `extOutageApproxIID`, `extOutageApprox_two_two`, `extOutageApprox_const_shape`,
  `extOutageApproxIID_two_relays`, `extOutageApproxIID_two_two`, `extOutageApproxIID_eq_add`,
  `prob_extOutageEvent_eq`, `prob_extOutageEvent_iid_eq`, `prob_extOutageEvent_lt_approx`,
  `tendsto_prob_extOutageEvent_div_approx_one`.

## Modeling notes

* Section 3, Eq. (7)–(8), Eq. (14)–(17), Theorem 1 (Eq. (21)–(23)), and Theorem 2 (Eq. (24)):
  in passing from the outage event decomposition Eq. (5) (and its extended $N$-pair, $M$-relay
  analogue) to closed-form outage probabilities under independent fading, the paper replaces the
  probability of the union of mutually independent, non-disjoint link and path outage events by
  the sum of their individual probabilities (`twoPairOutageApproxThresh`, `twoPairOutageApprox`,
  `twoPairOutageApproxIID`, `extOutageApprox`, `extOutageApproxIID`) rather than the exact
  inclusion-exclusion product (`twoPairOutageExact`, `twoPairOutageExactIID`, `extOutageExact`,
  `extOutageExactIID`). For link outage probabilities in $(0, 1)$, the union-sum formula strictly
  exceeds the exact outage probability (`prob_twoPairOutageEvent_lt_approx`,
  `prob_extOutageEvent_lt_approx`) and can exceed $1$ at low SNR (`m = 1`, `γ_bar = 1`, `R_t = 1`,
  where $p = 1 - e^{-1} > 0.618$; `twoPairOutageApproxIID_gt_one_at_zero_dB`,
  `prob_twoPairOutageEvent_ne_approx_at_zero_dB`), though its ratio to the exact outage
  probability tends to $1$ as $\bar{\gamma} \to \infty$
  (`tendsto_prob_extOutageEvent_div_approx_one`).
* Section 3, Eq. (15): the heterogeneous two-pair closed-form formula writes the SNR threshold
  factor as $2^{R_1} - 1$ in all five terms rather than $2^{R_t} - 1$ (compare Eq. (12), Eq. (14),
  and Eq. (16)), which changes the value whenever $R_1 \neq R_t$
  (`twoPairOutageApprox_rate_mismatch`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_08781

/-! ### 1. Cooperative Nakagami-m Channel Ensemble and Product Realization -/

/-- A cooperative wireless channel ensemble indexed by directed links `ι` over a probability
space `Ω`, with independent Nakagami-$m$ fading envelope random variables `amp ℓ` and positive
transmit powers, noise variances, shape parameters, and spread parameters. -/
structure CooperativeNakagamiChannel (ι : Type*) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Underlying probability measure on channel realizations. -/
  ℙ : Measure Ω
  /-- Proof that `ℙ` is a probability measure. -/
  isProb : MeasureTheory.IsProbabilityMeasure ℙ
  /-- Fading envelope amplitude random variable on each link `ℓ`. -/
  amp : ι → Ω → ℝ
  /-- Transmit power allocated to each link `ℓ`. -/
  power : ι → ℝ
  /-- Additive noise variance on each link `ℓ`. -/
  noiseVar : ι → ℝ
  /-- Nakagami-$m$ fading shape parameter on each link `ℓ`. -/
  shape : ι → ℝ
  /-- Nakagami-$m$ mean-square spread parameter on each link `ℓ`. -/
  spread : ι → ℝ
  /-- Positivity of every link shape parameter. -/
  shape_pos : ∀ ℓ, 0 < shape ℓ
  /-- Positivity of every link spread parameter. -/
  spread_pos : ∀ ℓ, 0 < spread ℓ
  /-- Positivity of every link transmit power. -/
  power_pos : ∀ ℓ, 0 < power ℓ
  /-- Positivity of every link noise variance. -/
  noiseVar_pos : ∀ ℓ, 0 < noiseVar ℓ
  /-- Marginal Nakagami-$m$ distribution of each link amplitude. -/
  amp_law : ∀ ℓ,
    ProbabilityTheory.HasLaw (amp ℓ) (TauCeti.Probability.nakagamiMeasure (shape ℓ) (spread ℓ)) ℙ
  /-- Mutual independence of the fading amplitudes across all links. -/
  amp_indep : ProbabilityTheory.iIndepFun amp ℙ

instance {ι Ω : Type*} [MeasurableSpace Ω] (ch : CooperativeNakagamiChannel ι Ω) :
    MeasureTheory.IsProbabilityMeasure ch.ℙ :=
  ch.isProb

/-- Instantaneous received SNR `linkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.amp ℓ ω)` on link `ℓ`
at sample `ω`. -/
def CooperativeNakagamiChannel.snr {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) (ω : Ω) : ℝ :=
  linkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.amp ℓ ω)

/-- Unfolding lemma for `CooperativeNakagamiChannel.snr`. -/
theorem CooperativeNakagamiChannel.snr_def {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) (ω : Ω) :
    ch.snr ℓ ω = linkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.amp ℓ ω) := by rfl

/-- Average received SNR `avgLinkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.spread ℓ)` on link `ℓ`. -/
def CooperativeNakagamiChannel.avgSnr {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) : ℝ :=
  avgLinkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.spread ℓ)

/-- Unfolding lemma for `CooperativeNakagamiChannel.avgSnr`. -/
theorem CooperativeNakagamiChannel.avgSnr_def {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) :
    ch.avgSnr ℓ = avgLinkSNR (ch.power ℓ) (ch.noiseVar ℓ) (ch.spread ℓ) := by rfl

/-- Positivity of the average link SNR on every link of a `CooperativeNakagamiChannel`. -/
theorem CooperativeNakagamiChannel.avgSnr_pos {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) :
    0 < ch.avgSnr ℓ :=
  avgLinkSNR_pos (ch.power_pos ℓ) (ch.noiseVar_pos ℓ) (ch.spread_pos ℓ)

/-- Nonnegativity of the instantaneous link SNR on every link and sample. -/
theorem CooperativeNakagamiChannel.snr_nonneg {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) (ω : Ω) :
    0 ≤ ch.snr ℓ ω :=
  linkSNR_nonneg (ch.power_pos ℓ).le (ch.noiseVar_pos ℓ).le (ch.amp ℓ ω)

/-- On every link `ℓ` of a `CooperativeNakagamiChannel`, the instantaneous SNR follows a Gamma
distribution with shape `ch.shape ℓ` and rate `ch.shape ℓ / ch.avgSnr ℓ`. -/
theorem CooperativeNakagamiChannel.snr_law {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) :
    ProbabilityTheory.HasLaw (ch.snr ℓ)
      (ProbabilityTheory.gammaMeasure (ch.shape ℓ) (ch.shape ℓ / ch.avgSnr ℓ)) ch.ℙ :=
  hasLaw_linkSNR_gammaMeasure (ch.shape_pos ℓ) (ch.spread_pos ℓ)
    (ch.power_pos ℓ) (ch.noiseVar_pos ℓ) (ch.amp_law ℓ)

/-- Almost-everywhere measurability of the instantaneous SNR on each link `ℓ`. -/
theorem CooperativeNakagamiChannel.snr_aemeasurable {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) (ℓ : ι) :
    AEMeasurable (ch.snr ℓ) ch.ℙ :=
  (ch.snr_law ℓ).aemeasurable

/-- Mutual independence of the instantaneous link SNRs across all links `ℓ` of a
`CooperativeNakagamiChannel`. -/
theorem CooperativeNakagamiChannel.snr_indep {ι Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel ι Ω) :
    ProbabilityTheory.iIndepFun ch.snr ch.ℙ := by
  have hmeas : ∀ ℓ : ι, Measurable (fun x : ℝ ↦ linkSNR (ch.power ℓ) (ch.noiseVar ℓ) x) := by
    intro ℓ
    simp only [funext (linkSNR_def (ch.power ℓ) (ch.noiseVar ℓ))]
    fun_prop
  exact ch.amp_indep.comp (fun ℓ x ↦ linkSNR (ch.power ℓ) (ch.noiseVar ℓ) x) hmeas

/-- Canonical product-measure realization of a `CooperativeNakagamiChannel` on `ι → ℝ` for any
finite link index type `ι` and positive parameter families `m`, `μ`, `P`, and `σ_sq`. -/
def canonicalNakagamiChannel {ι : Type*} [Fintype ι] (m μ P σ_sq : ι → ℝ)
    (hm : ∀ ℓ, 0 < m ℓ) (hμ : ∀ ℓ, 0 < μ ℓ)
    (hP : ∀ ℓ, 0 < P ℓ) (hσ : ∀ ℓ, 0 < σ_sq ℓ) :
    CooperativeNakagamiChannel ι (ι → ℝ) where
  ℙ := MeasureTheory.Measure.pi (fun ℓ ↦ TauCeti.Probability.nakagamiMeasure (m ℓ) (μ ℓ))
  isProb := by
    let _ : ∀ ℓ, MeasureTheory.IsProbabilityMeasure
        (TauCeti.Probability.nakagamiMeasure (m ℓ) (μ ℓ)) :=
      fun ℓ ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm ℓ) (hμ ℓ)
    infer_instance
  amp := fun ℓ ω ↦ ω ℓ
  power := P
  noiseVar := σ_sq
  shape := m
  spread := μ
  shape_pos := hm
  spread_pos := hμ
  power_pos := hP
  noiseVar_pos := hσ
  amp_law ℓ := by
    let _ : ∀ j, MeasureTheory.IsProbabilityMeasure
        (TauCeti.Probability.nakagamiMeasure (m j) (μ j)) :=
      fun j ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm j) (hμ j)
    exact {
      aemeasurable := (measurable_pi_apply ℓ).aemeasurable
      map_eq := (MeasureTheory.measurePreserving_eval
        (fun j ↦ TauCeti.Probability.nakagamiMeasure (m j) (μ j)) ℓ).map_eq
    }
  amp_indep := by
    let _ : ∀ j, MeasureTheory.IsProbabilityMeasure
        (TauCeti.Probability.nakagamiMeasure (m j) (μ j)) :=
      fun j ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm j) (hμ j)
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)

@[simp]
theorem canonicalNakagamiChannel_ℙ {ι : Type*} [Fintype ι] (m μ P σ_sq : ι → ℝ)
    (hm : ∀ ℓ, 0 < m ℓ) (hμ : ∀ ℓ, 0 < μ ℓ) (hP : ∀ ℓ, 0 < P ℓ) (hσ : ∀ ℓ, 0 < σ_sq ℓ) :
    (canonicalNakagamiChannel m μ P σ_sq hm hμ hP hσ).ℙ =
      MeasureTheory.Measure.pi (fun ℓ ↦ TauCeti.Probability.nakagamiMeasure (m ℓ) (μ ℓ)) := rfl

@[simp]
theorem canonicalNakagamiChannel_amp {ι : Type*} [Fintype ι] (m μ P σ_sq : ι → ℝ)
    (hm : ∀ ℓ, 0 < m ℓ) (hμ : ∀ ℓ, 0 < μ ℓ) (hP : ∀ ℓ, 0 < P ℓ) (hσ : ∀ ℓ, 0 < σ_sq ℓ)
    (ℓ : ι) (ω : ι → ℝ) :
    (canonicalNakagamiChannel m μ P σ_sq hm hμ hP hσ).amp ℓ ω = ω ℓ := rfl

@[simp]
theorem canonicalNakagamiChannel_shape {ι : Type*} [Fintype ι] (m μ P σ_sq : ι → ℝ)
    (hm : ∀ ℓ, 0 < m ℓ) (hμ : ∀ ℓ, 0 < μ ℓ) (hP : ∀ ℓ, 0 < P ℓ) (hσ : ∀ ℓ, 0 < σ_sq ℓ) :
    (canonicalNakagamiChannel m μ P σ_sq hm hμ hP hσ).shape = m := rfl

@[simp]
theorem canonicalNakagamiChannel_avgSnr {ι : Type*} [Fintype ι] (m μ P σ_sq : ι → ℝ)
    (hm : ∀ ℓ, 0 < m ℓ) (hμ : ∀ ℓ, 0 < μ ℓ) (hP : ∀ ℓ, 0 < P ℓ) (hσ : ∀ ℓ, 0 < σ_sq ℓ)
    (ℓ : ι) :
    (canonicalNakagamiChannel m μ P σ_sq hm hμ hP hσ).avgSnr ℓ =
      avgLinkSNR (P ℓ) (σ_sq ℓ) (μ ℓ) := rfl

/-! ### 2. Independent-Link Outage Event Probability Calculus -/

/-- Single-link SNR outage event `{ω | γ ℓ ω < γ_th}` on link `ℓ` at threshold `γ_th`. -/
def linkOutageEvent {ι Ω : Type*} (γ : ι → Ω → ℝ) (γ_th : ℝ) (ℓ : ι) : Set Ω :=
  {ω | γ ℓ ω < γ_th}

/-- Unfolding lemma for `linkOutageEvent`. -/
theorem linkOutageEvent_def {ι Ω : Type*} (γ : ι → Ω → ℝ) (γ_th : ℝ) (ℓ : ι) :
    linkOutageEvent γ γ_th ℓ = {ω | γ ℓ ω < γ_th} := by rfl

private lemma linkOutageEvent_eq_preimage {ι Ω : Type*} (γ : ι → Ω → ℝ) (γ_th : ℝ) (ℓ : ι) :
    linkOutageEvent γ γ_th ℓ = γ ℓ ⁻¹' Set.Iio γ_th := rfl

/-- For mutually independent link SNRs `γ`, the probability that all links in a finite set `S`
experience outage simultaneously equals the product of the individual link outage probabilities. -/
theorem prob_iInter_linkOutage {ι Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : ι → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ) (γ_th : ℝ) (S : Finset ι) :
    ℙ.real (⋂ ℓ ∈ S, linkOutageEvent γ γ_th ℓ) =
      ∏ ℓ ∈ S, ℙ.real (linkOutageEvent γ γ_th ℓ) := by
  have hmeas : ℙ (⋂ ℓ ∈ S, γ ℓ ⁻¹' Set.Iio γ_th) =
      ∏ ℓ ∈ S, ℙ (γ ℓ ⁻¹' Set.Iio γ_th) :=
    hγ.measure_inter_preimage_eq_mul S (sets := fun _ ↦ Set.Iio γ_th) (fun _ _ ↦ measurableSet_Iio)
  simp only [linkOutageEvent_eq_preimage, MeasureTheory.measureReal_def, hmeas, ENNReal.toReal_prod]

/-- For mutually independent, almost-everywhere measurable link SNRs `γ`, the probability that
none of the links in a finite set `S` experiences outage equals the product of the complementary
probabilities `1 - ℙ.real (linkOutageEvent γ γ_th ℓ)`. -/
theorem prob_iInter_compl_linkOutage {ι Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : ι → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th : ℝ) (S : Finset ι) :
    ℙ.real (⋂ ℓ ∈ S, (linkOutageEvent γ γ_th ℓ)ᶜ) =
      ∏ ℓ ∈ S, (1 - ℙ.real (linkOutageEvent γ γ_th ℓ)) := by
  have hprob : MeasureTheory.IsProbabilityMeasure ℙ := hγ.isProbabilityMeasure
  have hmeas : ℙ (⋂ ℓ ∈ S, γ ℓ ⁻¹' (Set.Iio γ_th)ᶜ) =
      ∏ ℓ ∈ S, ℙ (γ ℓ ⁻¹' (Set.Iio γ_th)ᶜ) :=
    hγ.measure_inter_preimage_eq_mul S (sets := fun _ ↦ (Set.Iio γ_th)ᶜ)
      (fun _ _ ↦ measurableSet_Iio.compl)
  have hcompl : ∀ ℓ : ι, (linkOutageEvent γ γ_th ℓ)ᶜ = γ ℓ ⁻¹' (Set.Iio γ_th)ᶜ := fun _ ↦ rfl
  simp only [hcompl, MeasureTheory.measureReal_def, hmeas, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have h1 : (ℙ (γ ℓ ⁻¹' (Set.Iio γ_th)ᶜ)).toReal = ℙ.real (γ ℓ ⁻¹' Set.Iio γ_th)ᶜ := rfl
  rw [h1, probReal_compl_eq_one_sub₀ ((hm ℓ).nullMeasurable measurableSet_Iio)]
  rfl

/-- For disjoint finite link sets `S` and `T` with mutually independent, almost-everywhere
measurable link SNRs `γ`, the probability that no link in `S` is in outage while not all links in
`T` are in outage factors into `(∏ ℓ ∈ S, (1 - p ℓ)) * (1 - ∏ ℓ ∈ T, p ℓ)`. -/
theorem prob_inter_compl_iInter_linkOutage {ι Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : ι → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th : ℝ) {S T : Finset ι} (hST : Disjoint S T) :
    ℙ.real ((⋂ ℓ ∈ S, (linkOutageEvent γ γ_th ℓ)ᶜ) ∩
        (⋂ ℓ ∈ T, linkOutageEvent γ γ_th ℓ)ᶜ) =
      (∏ ℓ ∈ S, (1 - ℙ.real (linkOutageEvent γ γ_th ℓ))) *
        (1 - ∏ ℓ ∈ T, ℙ.real (linkOutageEvent γ γ_th ℓ)) := by
  classical
  have hprob : MeasureTheory.IsProbabilityMeasure ℙ := hγ.isProbabilityMeasure
  let U : Set Ω := ⋂ ℓ ∈ S, (linkOutageEvent γ γ_th ℓ)ᶜ
  let V : Set Ω := ⋂ ℓ ∈ T, linkOutageEvent γ γ_th ℓ
  let sets : ι → Set ℝ := fun ℓ ↦ if ℓ ∈ S then (Set.Iio γ_th)ᶜ else Set.Iio γ_th
  have hsets_meas : ∀ ℓ ∈ S ∪ T, MeasurableSet (sets ℓ) := by
    intro ℓ _
    dsimp [sets]
    split_ifs
    · exact measurableSet_Iio.compl
    · exact measurableSet_Iio
  have hUV_eq : U ∩ V = ⋂ ℓ ∈ S ∪ T, γ ℓ ⁻¹' sets ℓ := by
    ext ω
    simp only [U, V, sets, linkOutageEvent_def, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_union, Set.mem_preimage]
    constructor
    · rintro ⟨hU, hV⟩ ℓ (hℓS | hℓT)
      · rw [ite_eq_left hℓS]
        exact hU ℓ hℓS
      · have hnotS : ℓ ∉ S := Finset.disjoint_right.1 hST hℓT
        rw [ite_eq_right hnotS]
        exact hV ℓ hℓT
    · intro h
      refine ⟨fun ℓ hℓS ↦ ?_, fun ℓ hℓT ↦ ?_⟩
      · have h1 := h ℓ (Or.inl hℓS)
        rwa [ite_eq_left hℓS] at h1
      · have hnotS : ℓ ∉ S := Finset.disjoint_right.1 hST hℓT
        have h1 := h ℓ (Or.inr hℓT)
        rwa [ite_eq_right hnotS] at h1
  have hUV_null : NullMeasurableSet (U ∩ V) ℙ := by
    rw [hUV_eq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (S ∪ T))
      fun ℓ hℓ ↦ (hm ℓ).nullMeasurable (hsets_meas ℓ hℓ)
  have hUV_meas : ℙ (U ∩ V) =
      (∏ ℓ ∈ S, ℙ ((linkOutageEvent γ γ_th ℓ)ᶜ)) * (∏ ℓ ∈ T, ℙ (linkOutageEvent γ γ_th ℓ)) := by
    rw [hUV_eq, hγ.measure_inter_preimage_eq_mul (S ∪ T) hsets_meas, Finset.prod_union hST]
    congr 1
    · refine Finset.prod_congr rfl fun ℓ hℓS ↦ ?_
      dsimp [sets]
      rw [ite_eq_left hℓS]
      rfl
    · refine Finset.prod_congr rfl fun ℓ hℓT ↦ ?_
      dsimp [sets]
      rw [ite_eq_right (Finset.disjoint_right.1 hST hℓT)]
      rfl
  have hU_meas : ℙ U = ∏ ℓ ∈ S, ℙ ((linkOutageEvent γ γ_th ℓ)ᶜ) :=
    hγ.measure_inter_preimage_eq_mul S (sets := fun _ ↦ (Set.Iio γ_th)ᶜ)
      (fun _ _ ↦ measurableSet_Iio.compl)
  have hV_meas : ℙ V = ∏ ℓ ∈ T, ℙ (linkOutageEvent γ γ_th ℓ) :=
    hγ.measure_inter_preimage_eq_mul T (sets := fun _ ↦ Set.Iio γ_th)
      (fun _ _ ↦ measurableSet_Iio)
  have hUV_real : ℙ.real (U ∩ V) = ℙ.real U * ℙ.real V := by
    simp only [MeasureTheory.measureReal_def, hUV_meas, hU_meas, hV_meas, ENNReal.toReal_mul]
  have hsdiff : U ∩ Vᶜ = U \ (U ∩ V) := by
    ext ω
    simp
  have hdiff_meas : ℙ (U \ (U ∩ V)) = ℙ U - ℙ (U ∩ V) :=
    MeasureTheory.measure_sdiff Set.inter_subset_left hUV_null (measure_ne_top ℙ _)
  have hdiff_real : ℙ.real (U ∩ Vᶜ) = ℙ.real U - ℙ.real (U ∩ V) := by
    rw [hsdiff, MeasureTheory.measureReal_def, hdiff_meas,
      ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) (measure_ne_top ℙ _)]
    rfl
  rw [hdiff_real, hUV_real, ← mul_one_sub,
    prob_iInter_compl_linkOutage hγ hm γ_th S, prob_iInter_linkOutage hγ γ_th T]

/-- For pairwise disjoint finite link sets `R`, `S`, and `T` with mutually independent,
almost-everywhere measurable link SNRs `γ`, the probability of the intersection of `⋂ r ∈ R, E r`
with the complement of `(⋂ s ∈ S, (E s)ᶜ) ∩ (⋂ t ∈ T, E t)ᶜ` factors into the product of
`∏ r ∈ R, p r` and `1 - (∏ s ∈ S, (1 - p s)) * (1 - ∏ t ∈ T, p t)`. -/
theorem prob_iInter_inter_compl_inter_compl_linkOutage {ι Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : ι → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th : ℝ) {R S T : Finset ι}
    (hRS : Disjoint R S) (hRT : Disjoint R T) (hST : Disjoint S T) :
    ℙ.real ((⋂ r ∈ R, linkOutageEvent γ γ_th r) ∩
        ((⋂ s ∈ S, (linkOutageEvent γ γ_th s)ᶜ) ∩
          (⋂ t ∈ T, linkOutageEvent γ γ_th t)ᶜ)ᶜ) =
      (∏ r ∈ R, ℙ.real (linkOutageEvent γ γ_th r)) *
        (1 - (∏ s ∈ S, (1 - ℙ.real (linkOutageEvent γ γ_th s))) *
          (1 - ∏ t ∈ T, ℙ.real (linkOutageEvent γ γ_th t))) := by
  classical
  have hprob : MeasureTheory.IsProbabilityMeasure ℙ := hγ.isProbabilityMeasure
  let W : Set Ω := ⋂ r ∈ R, linkOutageEvent γ γ_th r
  let B : Set Ω :=
    (⋂ s ∈ S, (linkOutageEvent γ γ_th s)ᶜ) ∩ (⋂ t ∈ T, linkOutageEvent γ γ_th t)ᶜ
  let X_R : Ω → ({r : ι // r ∈ R} → ℝ) := fun ω r ↦ γ r.1 ω
  let X_ST : Ω → ({j : ι // j ∈ S ∪ T} → ℝ) := fun ω j ↦ γ j.1 ω
  have hind : ProbabilityTheory.IndepFun X_R X_ST ℙ :=
    hγ.indepFun_finset₀ R (S ∪ T) (Finset.disjoint_union_right.2 ⟨hRS, hRT⟩) hm
  let A_R : Set ({r : ι // r ∈ R} → ℝ) := ⋂ r : {r : ι // r ∈ R}, {x | x r < γ_th}
  let A_ST : Set ({j : ι // j ∈ S ∪ T} → ℝ) :=
    (⋂ s : {s : ι // s ∈ S}, {y | ¬ y ⟨s.1, Finset.mem_union_left T s.2⟩ < γ_th}) ∩
      (⋂ t : {t : ι // t ∈ T}, {y | y ⟨t.1, Finset.mem_union_right S t.2⟩ < γ_th})ᶜ
  have hA_R : MeasurableSet A_R :=
    MeasurableSet.iInter fun r ↦ (measurable_pi_apply r) measurableSet_Iio
  have hA_ST : MeasurableSet A_ST :=
    (MeasurableSet.iInter fun s ↦ ((measurable_pi_apply _) measurableSet_Iio).compl).inter
      (MeasurableSet.iInter fun t ↦ (measurable_pi_apply _) measurableSet_Iio).compl
  have hW_pre : W = X_R ⁻¹' A_R := by
    ext ω
    simp [W, A_R, X_R, linkOutageEvent_def]
  have hB_pre : B = X_ST ⁻¹' A_ST := by
    ext ω
    simp [B, A_ST, X_ST, linkOutageEvent_def]
  have hBc_pre : Bᶜ = X_ST ⁻¹' A_STᶜ := by
    rw [hB_pre]
    rfl
  have hmeas_inter : ℙ (W ∩ Bᶜ) = ℙ W * ℙ Bᶜ := by
    rw [hW_pre, hBc_pre]
    exact hind.measure_inter_preimage_eq_mul A_R A_STᶜ hA_R hA_ST.compl
  have hB_null : NullMeasurableSet B ℙ := by
    rw [hB_pre]
    exact (AEMeasurable.of_eval fun j ↦ hm j.1).nullMeasurable hA_ST
  have hreal : ℙ.real (W ∩ Bᶜ) = ℙ.real W * (1 - ℙ.real B) := by
    rw [MeasureTheory.measureReal_def, hmeas_inter, ENNReal.toReal_mul,
      ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
      probReal_compl_eq_one_sub₀ hB_null]
  rw [hreal, prob_iInter_linkOutage hγ γ_th R,
    prob_inter_compl_iInter_linkOutage hγ hm γ_th hST]

/-! ### 3. Two S-D Pairs Two Relays Outage Probability -/

/-- End-to-end outage event for destination `D_1` in the two-pair, two-relay cooperative network
at SNR threshold `γ_th`. -/
def twoPairOutageEvent {Ω : Type*} (γ : TwoPairLink → Ω → ℝ) (γ_th : ℝ) : Set Ω :=
  linkOutageEvent γ γ_th .S2D1 ∩
    (linkOutageEvent γ γ_th .R2D1 ∪ linkOutageEvent γ γ_th .R1R2 ∪
      (linkOutageEvent γ γ_th .S1R1 ∩ linkOutageEvent γ γ_th .S2R1))

/-- Unfolding lemma for `twoPairOutageEvent`. -/
theorem twoPairOutageEvent_def {Ω : Type*} (γ : TwoPairLink → Ω → ℝ) (γ_th : ℝ) :
    twoPairOutageEvent γ γ_th =
      linkOutageEvent γ γ_th .S2D1 ∩
        (linkOutageEvent γ γ_th .R2D1 ∪ linkOutageEvent γ γ_th .R1R2 ∪
          (linkOutageEvent γ γ_th .S1R1 ∩ linkOutageEvent γ γ_th .S2R1)) := by rfl

/-- Exact inclusion-exclusion outage probability for the two-pair, two-relay cooperative network
as a function of the five participating link outage probabilities. -/
def twoPairOutageExact (p_S2D1 p_R2D1 p_R1R2 p_S1R1 p_S2R1 : ℝ) : ℝ :=
  p_S2D1 * (1 - (1 - p_R2D1) * (1 - p_R1R2) * (1 - p_S1R1 * p_S2R1))

/-- Unfolding lemma for `twoPairOutageExact`. -/
theorem twoPairOutageExact_def (p_S2D1 p_R2D1 p_R1R2 p_S1R1 p_S2R1 : ℝ) :
    twoPairOutageExact p_S2D1 p_R2D1 p_R1R2 p_S1R1 p_S2R1 =
      p_S2D1 * (1 - (1 - p_R2D1) * (1 - p_R1R2) * (1 - p_S1R1 * p_S2R1)) := by rfl

/-- Exact i.i.d. outage probability `p^2 * (2 - 2 * p^2 + p^3)` for the two-pair, two-relay
cooperative network when all five participating links have equal outage probability `p`. -/
def twoPairOutageExactIID (p : ℝ) : ℝ :=
  p ^ 2 * (2 - 2 * p ^ 2 + p ^ 3)

/-- Unfolding lemma for `twoPairOutageExactIID`. -/
theorem twoPairOutageExactIID_def (p : ℝ) :
    twoPairOutageExactIID p = p ^ 2 * (2 - 2 * p ^ 2 + p ^ 3) := by rfl

/-- Union-sum analytical outage probability expression for the two-pair, two-relay cooperative
network parameterized by link Nakagami shape parameters, average link SNRs, and SNR threshold
`γ_th`. -/
def twoPairOutageApproxThresh
    (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 γ_th : ℝ) : ℝ :=
  linkOutageProb m_S2D1 γ_S2D1 γ_th *
    (linkOutageProb m_R2D1 γ_R2D1 γ_th +
      linkOutageProb m_R1R2 γ_R1R2 γ_th +
      linkOutageProb m_S1R1 γ_S1R1 γ_th * linkOutageProb m_S2R1 γ_S2R1 γ_th)

/-- Unfolding lemma for `twoPairOutageApproxThresh`. -/
theorem twoPairOutageApproxThresh_def
    (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 γ_th : ℝ) :
    twoPairOutageApproxThresh m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 γ_th =
      linkOutageProb m_S2D1 γ_S2D1 γ_th *
        (linkOutageProb m_R2D1 γ_R2D1 γ_th +
          linkOutageProb m_R1R2 γ_R1R2 γ_th +
          linkOutageProb m_S1R1 γ_S1R1 γ_th * linkOutageProb m_S2R1 γ_S2R1 γ_th) := by rfl

/-- Union-sum analytical outage probability expression for the two-pair, two-relay cooperative
network evaluated at the target spectral efficiency threshold `snrThreshold R_t`. -/
def twoPairOutageApprox
    (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t : ℝ) : ℝ :=
  twoPairOutageApproxThresh m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
    γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 (snrThreshold R_t)

/-- Unfolding lemma for `twoPairOutageApprox`. -/
theorem twoPairOutageApprox_def
    (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t : ℝ) :
    twoPairOutageApprox m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t =
      twoPairOutageApproxThresh m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 (snrThreshold R_t) := by rfl

/-- Union-sum i.i.d. outage probability expression `p^2 * (2 + p)` for the two-pair, two-relay
network with common Nakagami shape `m`, average SNR `γ_bar`, and target rate `R_t`. -/
def twoPairOutageApproxIID (m γ_bar R_t : ℝ) : ℝ :=
  let p := linkOutageProb m γ_bar (snrThreshold R_t)
  p ^ 2 * (2 + p)

/-- Unfolding lemma for `twoPairOutageApproxIID`. -/
theorem twoPairOutageApproxIID_def (m γ_bar R_t : ℝ) :
    twoPairOutageApproxIID m γ_bar R_t =
      let p := linkOutageProb m γ_bar (snrThreshold R_t)
      p ^ 2 * (2 + p) := by rfl

/-- Equivalent upper-incomplete-Gamma factored form `p^2 * (3 - Γ(m, m(2^{R_t}-1)/γ_bar)/Γ(m))`
of `twoPairOutageApproxIID`. -/
theorem twoPairOutageApproxIID_eq_three_sub (m γ_bar R_t : ℝ) :
    twoPairOutageApproxIID m γ_bar R_t =
      (linkOutageProb m γ_bar (snrThreshold R_t)) ^ 2 *
        (3 - Real.upperIncompleteGamma m (m * ((2 : ℝ) ^ R_t - 1) / γ_bar) / Real.Gamma m) := by
  rw [twoPairOutageApproxIID_def]
  dsimp only
  congr 1
  rw [linkOutageProb_def, snrThreshold_def]
  ring

/-- Polynomial expansion `2 * p^2 + p^3` of `twoPairOutageApproxIID`. -/
theorem twoPairOutageApproxIID_eq_poly (m γ_bar R_t : ℝ) :
    twoPairOutageApproxIID m γ_bar R_t =
      2 * (linkOutageProb m γ_bar (snrThreshold R_t)) ^ 2 +
        (linkOutageProb m γ_bar (snrThreshold R_t)) ^ 3 := by
  rw [twoPairOutageApproxIID_def]
  dsimp only
  ring

/-- Specialization of `twoPairOutageExact` to identical single-link outage probabilities `p`. -/
theorem twoPairOutageExactIID_eq (p : ℝ) :
    twoPairOutageExact p p p p p = twoPairOutageExactIID p := by
  rw [twoPairOutageExact_def, twoPairOutageExactIID_def]
  ring

/-- Specialization of `twoPairOutageApprox` to equal shape `m` and average SNR `γ_bar` across all
five participating links. -/
theorem twoPairOutageApprox_iid (m γ_bar R_t : ℝ) :
    twoPairOutageApprox m m m m m γ_bar γ_bar γ_bar γ_bar γ_bar R_t =
      twoPairOutageApproxIID m γ_bar R_t := by
  rw [twoPairOutageApprox_def, twoPairOutageApproxThresh_def, twoPairOutageApproxIID_def]
  dsimp only
  ring

/-- Exact end-to-end outage probability of `twoPairOutageEvent` under mutually independent,
almost-everywhere measurable link SNRs. -/
theorem prob_twoPairOutageEvent_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : TwoPairLink → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th : ℝ) :
    ℙ.real (twoPairOutageEvent γ γ_th) =
      twoPairOutageExact
        (ℙ.real (linkOutageEvent γ γ_th .S2D1))
        (ℙ.real (linkOutageEvent γ γ_th .R2D1))
        (ℙ.real (linkOutageEvent γ γ_th .R1R2))
        (ℙ.real (linkOutageEvent γ γ_th .S1R1))
        (ℙ.real (linkOutageEvent γ γ_th .S2R1)) := by
  let R : Finset TwoPairLink := {.S2D1}
  let S : Finset TwoPairLink := {.R2D1, .R1R2}
  let T : Finset TwoPairLink := {.S1R1, .S2R1}
  have hRS : Disjoint R S := by decide
  have hRT : Disjoint R T := by decide
  have hST : Disjoint S T := by decide
  have hevent : twoPairOutageEvent γ γ_th =
      (⋂ r ∈ R, linkOutageEvent γ γ_th r) ∩
        ((⋂ s ∈ S, (linkOutageEvent γ γ_th s)ᶜ) ∩
          (⋂ t ∈ T, linkOutageEvent γ γ_th t)ᶜ)ᶜ := by
    ext ω
    simp only [twoPairOutageEvent_def, R, S, T, Finset.mem_singleton, Finset.mem_insert,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iInter, forall_eq_or_imp, forall_eq]
    tauto
  rw [hevent, prob_iInter_inter_compl_inter_compl_linkOutage hγ hm γ_th hRS hRT hST,
    twoPairOutageExact_def]
  simp only [R, S, T, Finset.prod_singleton,
    Finset.prod_pair (show (TwoPairLink.R2D1 : TwoPairLink) ≠ .R1R2 by decide),
    Finset.prod_pair (show (TwoPairLink.S1R1 : TwoPairLink) ≠ .S2R1 by decide)]

/-- Exact i.i.d. outage probability of `twoPairOutageEvent` when every link has outage
probability `p`. -/
theorem prob_twoPairOutageEvent_iid_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : TwoPairLink → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th p : ℝ)
    (hp : ∀ ℓ, ℙ.real (linkOutageEvent γ γ_th ℓ) = p) :
    ℙ.real (twoPairOutageEvent γ γ_th) = twoPairOutageExactIID p := by
  rw [prob_twoPairOutageEvent_eq hγ hm γ_th,
    hp .S2D1, hp .R2D1, hp .R1R2, hp .S1R1, hp .S2R1, twoPairOutageExactIID_eq]

/-- Exact end-to-end outage probability of `twoPairOutageEvent` for a `CooperativeNakagamiChannel`
over `TwoPairLink` at target rate `R_t`. -/
theorem CooperativeNakagamiChannel.prob_twoPairOutageEvent_eq {Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel TwoPairLink Ω) (R_t : ℝ) :
    ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold R_t)) =
      twoPairOutageExact
        (linkOutageProb (ch.shape .S2D1) (ch.avgSnr .S2D1) (snrThreshold R_t))
        (linkOutageProb (ch.shape .R2D1) (ch.avgSnr .R2D1) (snrThreshold R_t))
        (linkOutageProb (ch.shape .R1R2) (ch.avgSnr .R1R2) (snrThreshold R_t))
        (linkOutageProb (ch.shape .S1R1) (ch.avgSnr .S1R1) (snrThreshold R_t))
        (linkOutageProb (ch.shape .S2R1) (ch.avgSnr .S2R1) (snrThreshold R_t)) := by
  rw [Papers.arxiv_2406_08781.prob_twoPairOutageEvent_eq ch.snr_indep ch.snr_aemeasurable]
  have hlink : ∀ ℓ : TwoPairLink,
      ch.ℙ.real (linkOutageEvent ch.snr (snrThreshold R_t) ℓ) =
        linkOutageProb (ch.shape ℓ) (ch.avgSnr ℓ) (snrThreshold R_t) := fun ℓ ↦ by
    rw [linkOutageEvent_def]
    exact prob_snr_lt_eq_linkOutageProb (ch.shape_pos ℓ) (ch.avgSnr_pos ℓ)
      (ch.snr_law ℓ) (snrThreshold R_t)
  rw [hlink .S2D1, hlink .R2D1, hlink .R1R2, hlink .S1R1, hlink .S2R1]

/-- Exact i.i.d. outage probability of `twoPairOutageEvent` for a `CooperativeNakagamiChannel`
with uniform shape `m` and average SNR `γ_bar`. -/
theorem CooperativeNakagamiChannel.prob_twoPairOutageEvent_iid_eq {Ω : Type*} [MeasurableSpace Ω]
    (ch : CooperativeNakagamiChannel TwoPairLink Ω) {m γ_bar : ℝ}
    (hm : ∀ ℓ, ch.shape ℓ = m) (hγ : ∀ ℓ, ch.avgSnr ℓ = γ_bar) (R_t : ℝ) :
    ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold R_t)) =
      twoPairOutageExactIID (linkOutageProb m γ_bar (snrThreshold R_t)) := by
  rw [ch.prob_twoPairOutageEvent_eq R_t,
    hm .S2D1, hm .R2D1, hm .R1R2, hm .S1R1, hm .S2R1,
    hγ .S2D1, hγ .R2D1, hγ .R1R2, hγ .S1R1, hγ .S2R1, twoPairOutageExactIID_eq]

/-- Strict inequality showing that the union-sum expression `twoPairOutageApprox` strictly
exceeds the exact two-pair outage probability for positive link parameters and target rate
`R_t > 0`. -/
theorem prob_twoPairOutageEvent_lt_approx {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : TwoPairLink → Ω → ℝ} (hγ : ProbabilityTheory.iIndepFun γ ℙ)
    (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ)
    {m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t : ℝ}
    (hm_S2D1 : 0 < m_S2D1) (hm_R2D1 : 0 < m_R2D1) (hm_R1R2 : 0 < m_R1R2)
    (hm_S1R1 : 0 < m_S1R1) (hm_S2R1 : 0 < m_S2R1)
    (hγ_S2D1 : 0 < γ_S2D1) (hγ_R2D1 : 0 < γ_R2D1) (hγ_R1R2 : 0 < γ_R1R2)
    (hγ_S1R1 : 0 < γ_S1R1) (hγ_S2R1 : 0 < γ_S2R1)
    (hR : 0 < R_t)
    (hlaw_S2D1 : ProbabilityTheory.HasLaw (γ .S2D1)
      (ProbabilityTheory.gammaMeasure m_S2D1 (m_S2D1 / γ_S2D1)) ℙ)
    (hlaw_R2D1 : ProbabilityTheory.HasLaw (γ .R2D1)
      (ProbabilityTheory.gammaMeasure m_R2D1 (m_R2D1 / γ_R2D1)) ℙ)
    (hlaw_R1R2 : ProbabilityTheory.HasLaw (γ .R1R2)
      (ProbabilityTheory.gammaMeasure m_R1R2 (m_R1R2 / γ_R1R2)) ℙ)
    (hlaw_S1R1 : ProbabilityTheory.HasLaw (γ .S1R1)
      (ProbabilityTheory.gammaMeasure m_S1R1 (m_S1R1 / γ_S1R1)) ℙ)
    (hlaw_S2R1 : ProbabilityTheory.HasLaw (γ .S2R1)
      (ProbabilityTheory.gammaMeasure m_S2R1 (m_S2R1 / γ_S2R1)) ℙ) :
    ℙ.real (twoPairOutageEvent γ (snrThreshold R_t)) <
      twoPairOutageApprox m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t := by
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  have hp_S2D1 : ℙ.real (linkOutageEvent γ (snrThreshold R_t) .S2D1) =
      linkOutageProb m_S2D1 γ_S2D1 (snrThreshold R_t) :=
    prob_snr_lt_eq_linkOutageProb hm_S2D1 hγ_S2D1 hlaw_S2D1 (snrThreshold R_t)
  have hp_R2D1 : ℙ.real (linkOutageEvent γ (snrThreshold R_t) .R2D1) =
      linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R_t) :=
    prob_snr_lt_eq_linkOutageProb hm_R2D1 hγ_R2D1 hlaw_R2D1 (snrThreshold R_t)
  have hp_R1R2 : ℙ.real (linkOutageEvent γ (snrThreshold R_t) .R1R2) =
      linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R_t) :=
    prob_snr_lt_eq_linkOutageProb hm_R1R2 hγ_R1R2 hlaw_R1R2 (snrThreshold R_t)
  have hp_S1R1 : ℙ.real (linkOutageEvent γ (snrThreshold R_t) .S1R1) =
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R_t) :=
    prob_snr_lt_eq_linkOutageProb hm_S1R1 hγ_S1R1 hlaw_S1R1 (snrThreshold R_t)
  have hp_S2R1 : ℙ.real (linkOutageEvent γ (snrThreshold R_t) .S2R1) =
      linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R_t) :=
    prob_snr_lt_eq_linkOutageProb hm_S2R1 hγ_S2R1 hlaw_S2R1 (snrThreshold R_t)
  rw [prob_twoPairOutageEvent_eq hγ hm (snrThreshold R_t),
    hp_S2D1, hp_R2D1, hp_R1R2, hp_S1R1, hp_S2R1,
    twoPairOutageExact_def, twoPairOutageApprox_def, twoPairOutageApproxThresh_def]
  set p1 := linkOutageProb m_S2D1 γ_S2D1 (snrThreshold R_t)
  set p2 := linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R_t)
  set p3 := linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R_t)
  set p4 := linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R_t)
  set p5 := linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R_t)
  have hp1_pos : 0 < p1 := linkOutageProb_pos hm_S2D1 hγ_S2D1 hth
  have hp2_pos : 0 < p2 := linkOutageProb_pos hm_R2D1 hγ_R2D1 hth
  have hp3_pos : 0 < p3 := linkOutageProb_pos hm_R1R2 hγ_R1R2 hth
  have hp4_pos : 0 < p4 := linkOutageProb_pos hm_S1R1 hγ_S1R1 hth
  have hp5_pos : 0 < p5 := linkOutageProb_pos hm_S2R1 hγ_S2R1 hth
  have hp4_lt : p4 < 1 := linkOutageProb_lt_one hm_S1R1 γ_S1R1 (snrThreshold R_t)
  have hp5_lt : p5 < 1 := linkOutageProb_lt_one hm_S2R1 γ_S2R1 (snrThreshold R_t)
  have hc_lt : p4 * p5 < 1 := by nlinarith
  have hrem_pos : 0 < p2 * p3 * (1 - p4 * p5) + p2 * (p4 * p5) + p3 * (p4 * p5) := by
    have h1 : 0 < p2 * p3 * (1 - p4 * p5) := mul_pos (mul_pos hp2_pos hp3_pos) (sub_pos.2 hc_lt)
    have h2 : 0 < p2 * (p4 * p5) := mul_pos hp2_pos (mul_pos hp4_pos hp5_pos)
    have h3 : 0 < p3 * (p4 * p5) := mul_pos hp3_pos (mul_pos hp4_pos hp5_pos)
    linarith
  have hid : (p2 + p3 + p4 * p5) - (1 - (1 - p2) * (1 - p3) * (1 - p4 * p5)) =
      p2 * p3 * (1 - p4 * p5) + p2 * (p4 * p5) + p3 * (p4 * p5) := by ring
  exact mul_lt_mul_of_pos_left (by linarith) hp1_pos

/-- Strict inequality showing that `twoPairOutageApprox` strictly exceeds the exact two-pair
outage probability on any `CooperativeNakagamiChannel` at positive target rate `R_t > 0`. -/
theorem CooperativeNakagamiChannel.prob_twoPairOutageEvent_lt_approx {Ω : Type*}
    [MeasurableSpace Ω] (ch : CooperativeNakagamiChannel TwoPairLink Ω) {R_t : ℝ}
    (hR : 0 < R_t) :
    ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold R_t)) <
      twoPairOutageApprox
        (ch.shape .S2D1) (ch.shape .R2D1) (ch.shape .R1R2) (ch.shape .S1R1) (ch.shape .S2R1)
        (ch.avgSnr .S2D1) (ch.avgSnr .R2D1) (ch.avgSnr .R1R2) (ch.avgSnr .S1R1)
        (ch.avgSnr .S2R1) R_t :=
  Papers.arxiv_2406_08781.prob_twoPairOutageEvent_lt_approx ch.snr_indep ch.snr_aemeasurable
    (ch.shape_pos .S2D1) (ch.shape_pos .R2D1) (ch.shape_pos .R1R2)
    (ch.shape_pos .S1R1) (ch.shape_pos .S2R1)
    (ch.avgSnr_pos .S2D1) (ch.avgSnr_pos .R2D1) (ch.avgSnr_pos .R1R2)
    (ch.avgSnr_pos .S1R1) (ch.avgSnr_pos .S2R1)
    hR (ch.snr_law .S2D1) (ch.snr_law .R2D1) (ch.snr_law .R1R2)
    (ch.snr_law .S1R1) (ch.snr_law .S2R1)

/-- Concrete low-SNR witness showing that `twoPairOutageApproxIID 1 1 1 > 1` (at `0 dB` average
SNR and target rate `1 bps/Hz`, where `p = 1 - exp (-1) > 0.618`). -/
theorem twoPairOutageApproxIID_gt_one_at_zero_dB :
    1 < twoPairOutageApproxIID 1 1 1 := by
  rw [twoPairOutageApproxIID_def]
  dsimp only
  have hth : snrThreshold 1 = 1 := by
    rw [snrThreshold_def]
    norm_num
  have hp : linkOutageProb 1 1 (snrThreshold 1) = 1 - Real.exp (-1) := by
    rw [hth, linkOutageProb_one zero_lt_one zero_le_one]
    norm_num
  rw [hp]
  have hexp : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  nlinarith

/-- Concrete channel witness on `canonicalNakagamiChannel` showing that at `m = 1`, `μ = 1`,
`P = 1`, `σ_sq = 1`, and `R_t = 1`, the exact outage probability is strictly less than `1` while
`twoPairOutageApproxIID 1 1 1` exceeds `1`, so the two quantities are unequal. -/
theorem prob_twoPairOutageEvent_ne_approx_at_zero_dB :
    let ch := canonicalNakagamiChannel (ι := TwoPairLink)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold 1)) < 1 ∧
      1 < twoPairOutageApproxIID 1 1 1 ∧
      ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold 1)) ≠ twoPairOutageApproxIID 1 1 1 := by
  dsimp only
  set ch := canonicalNakagamiChannel (ι := TwoPairLink)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  have havg : ∀ ℓ : TwoPairLink, ch.avgSnr ℓ = 1 := fun ℓ ↦ by
    rw [canonicalNakagamiChannel_avgSnr, avgLinkSNR_def]
    norm_num
  have hexact : ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold 1)) =
      twoPairOutageExactIID (linkOutageProb 1 1 (snrThreshold 1)) :=
    ch.prob_twoPairOutageEvent_iid_eq (fun _ ↦ rfl) havg 1
  set p := linkOutageProb 1 1 (snrThreshold 1)
  have hp_pos : 0 < p := linkOutageProb_pos zero_lt_one zero_lt_one (snrThreshold_pos zero_lt_one)
  have hp_lt : p < 1 := linkOutageProb_lt_one zero_lt_one 1 (snrThreshold 1)
  have hlt1 : ch.ℙ.real (twoPairOutageEvent ch.snr (snrThreshold 1)) < 1 := by
    rw [hexact, ← twoPairOutageExactIID_eq, twoPairOutageExact_def]
    have hprod_pos : 0 < (1 - p) * (1 - p) * (1 - p * p) :=
      mul_pos (mul_pos (sub_pos.2 hp_lt) (sub_pos.2 hp_lt)) (sub_pos.2 (by nlinarith))
    have hfac_lt : 1 - (1 - p) * (1 - p) * (1 - p * p) < 1 := by linarith
    calc
      p * (1 - (1 - p) * (1 - p) * (1 - p * p)) ≤ p * 1 :=
        mul_le_mul_of_nonneg_left hfac_lt.le hp_pos.le
      _ < 1 := by linarith
  have hgt1 : 1 < twoPairOutageApproxIID 1 1 1 := twoPairOutageApproxIID_gt_one_at_zero_dB
  exact ⟨hlt1, hgt1, (hlt1.trans hgt1).ne⟩

/-- Strict monotonicity of `twoPairOutageApprox` with respect to nonnegative target spectral
efficiency `R_t ∈ Set.Ici 0`. -/
theorem strictMonoOn_twoPairOutageApprox_rate
    {m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 : ℝ}
    (hm_S2D1 : 0 < m_S2D1) (hm_R2D1 : 0 < m_R2D1) (hm_R1R2 : 0 < m_R1R2)
    (hm_S1R1 : 0 < m_S1R1) (hm_S2R1 : 0 < m_S2R1)
    (hγ_S2D1 : 0 < γ_S2D1) (hγ_R2D1 : 0 < γ_R2D1) (hγ_R1R2 : 0 < γ_R1R2)
    (hγ_S1R1 : 0 < γ_S1R1) (hγ_S2R1 : 0 < γ_S2R1) :
    StrictMonoOn
      (twoPairOutageApprox m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1)
      (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  rw [twoPairOutageApprox_def, twoPairOutageApprox_def,
    twoPairOutageApproxThresh_def, twoPairOutageApproxThresh_def]
  have h1 : linkOutageProb m_S2D1 γ_S2D1 (snrThreshold R1) <
      linkOutageProb m_S2D1 γ_S2D1 (snrThreshold R2) :=
    strictMonoOn_linkOutageProb_rate hm_S2D1 hγ_S2D1 hR1 hR2 hlt
  have h2 : linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R1) <
      linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R2) :=
    strictMonoOn_linkOutageProb_rate hm_R2D1 hγ_R2D1 hR1 hR2 hlt
  have h3 : linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R1) <
      linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R2) :=
    strictMonoOn_linkOutageProb_rate hm_R1R2 hγ_R1R2 hR1 hR2 hlt
  have h4 : linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R1) <
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R2) :=
    strictMonoOn_linkOutageProb_rate hm_S1R1 hγ_S1R1 hR1 hR2 hlt
  have h5 : linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R1) <
      linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R2) :=
    strictMonoOn_linkOutageProb_rate hm_S2R1 hγ_S2R1 hR1 hR2 hlt
  have hn1 : 0 ≤ linkOutageProb m_S2D1 γ_S2D1 (snrThreshold R1) :=
    linkOutageProb_nonneg hm_S2D1 _ _
  have hn4 : 0 ≤ linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R1) :=
    linkOutageProb_nonneg hm_S1R1 _ _
  have hn5 : 0 ≤ linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R1) :=
    linkOutageProb_nonneg hm_S2R1 _ _
  have hp4 : 0 < linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R2) := hn4.trans_lt h4
  have hprod : linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R1) *
      linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R1) <
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R2) *
      linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R2) :=
    mul_lt_mul'' h4 h5 hn4 hn5
  have hsum : linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R1) +
      linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R1) +
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R1) *
        linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R1) <
      linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R2) +
      linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R2) +
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R2) *
        linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R2) := by linarith
  have hsum_nonneg : 0 ≤ linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R1) +
      linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R1) +
      linkOutageProb m_S1R1 γ_S1R1 (snrThreshold R1) *
        linkOutageProb m_S2R1 γ_S2R1 (snrThreshold R1) := by
    have hn2 : 0 ≤ linkOutageProb m_R2D1 γ_R2D1 (snrThreshold R1) :=
      linkOutageProb_nonneg hm_R2D1 _ _
    have hn3 : 0 ≤ linkOutageProb m_R1R2 γ_R1R2 (snrThreshold R1) :=
      linkOutageProb_nonneg hm_R1R2 _ _
    exact add_nonneg (add_nonneg hn2 hn3) (mul_nonneg hn4 hn5)
  exact mul_lt_mul'' h1 hsum hn1 hsum_nonneg

/-- Rate-mismatch witness: evaluating `twoPairOutageApprox` at two distinct nonnegative spectral
efficiencies `R_1 ≠ R_t` yields strictly different values. -/
theorem twoPairOutageApprox_rate_mismatch
    {m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
     γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_1 R_t : ℝ}
    (hm_S2D1 : 0 < m_S2D1) (hm_R2D1 : 0 < m_R2D1) (hm_R1R2 : 0 < m_R1R2)
    (hm_S1R1 : 0 < m_S1R1) (hm_S2R1 : 0 < m_S2R1)
    (hγ_S2D1 : 0 < γ_S2D1) (hγ_R2D1 : 0 < γ_R2D1) (hγ_R1R2 : 0 < γ_R1R2)
    (hγ_S1R1 : 0 < γ_S1R1) (hγ_S2R1 : 0 < γ_S2R1)
    (hR1 : 0 ≤ R_1) (hRt : 0 ≤ R_t) (hne : R_1 ≠ R_t) :
    twoPairOutageApprox m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_1 ≠
      twoPairOutageApprox m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1
        γ_S2D1 γ_R2D1 γ_R1R2 γ_S1R1 γ_S2R1 R_t := by
  have hmono := strictMonoOn_twoPairOutageApprox_rate
    hm_S2D1 hm_R2D1 hm_R1R2 hm_S1R1 hm_S2R1
    hγ_S2D1 hγ_R2D1 hγ_R1R2 hγ_S1R1 hγ_S2R1
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hmono hR1 hRt h).ne
  · exact (hmono hRt hR1 h).ne'

/-! ### 4. Extended N S-D Pairs M Relays Outage Probability -/

/-- End-to-end outage event for destination `D_1` in the extended `N`-pair, `M`-relay
cooperative network at SNR threshold `γ_th`. -/
def extOutageEvent {Ω : Type*} (N M : ℕ) (γ : ExtendedPairLink N M → Ω → ℝ)
    (γ_th : ℝ) : Set Ω :=
  (⋂ i : Fin (N - 1), linkOutageEvent γ γ_th (.partnerDirect i)) ∩
    (linkOutageEvent γ γ_th .relayToDest ∪
      (⋃ j : Fin (M - 1), linkOutageEvent γ γ_th (.interRelay j)) ∪
      (⋂ k : Fin N, linkOutageEvent γ γ_th (.sourceToRelay k)))

/-- Unfolding lemma for `extOutageEvent`. -/
theorem extOutageEvent_def {Ω : Type*} (N M : ℕ) (γ : ExtendedPairLink N M → Ω → ℝ)
    (γ_th : ℝ) :
    extOutageEvent N M γ γ_th =
      (⋂ i : Fin (N - 1), linkOutageEvent γ γ_th (.partnerDirect i)) ∩
        (linkOutageEvent γ γ_th .relayToDest ∪
          (⋃ j : Fin (M - 1), linkOutageEvent γ γ_th (.interRelay j)) ∪
          (⋂ k : Fin N, linkOutageEvent γ γ_th (.sourceToRelay k))) := by rfl

/-- Exact inclusion-exclusion outage probability for the extended `N`-pair, `M`-relay cooperative
network as a function of individual link outage probabilities `p`. -/
def extOutageExact (N M : ℕ) (p : ExtendedPairLink N M → ℝ) : ℝ :=
  (∏ i : Fin (N - 1), p (.partnerDirect i)) *
    (1 - (1 - p .relayToDest) *
      (∏ j : Fin (M - 1), (1 - p (.interRelay j))) *
      (1 - ∏ k : Fin N, p (.sourceToRelay k)))

/-- Unfolding lemma for `extOutageExact`. -/
theorem extOutageExact_def (N M : ℕ) (p : ExtendedPairLink N M → ℝ) :
    extOutageExact N M p =
      (∏ i : Fin (N - 1), p (.partnerDirect i)) *
        (1 - (1 - p .relayToDest) *
          (∏ j : Fin (M - 1), (1 - p (.interRelay j))) *
          (1 - ∏ k : Fin N, p (.sourceToRelay k))) := by rfl

/-- Exact i.i.d. outage probability `p ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N))` for the
extended `N`-pair, `M`-relay network. -/
def extOutageExactIID (N M : ℕ) (p : ℝ) : ℝ :=
  p ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N))

/-- Unfolding lemma for `extOutageExactIID`. -/
theorem extOutageExactIID_def (N M : ℕ) (p : ℝ) :
    extOutageExactIID N M p = p ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N)) := by rfl

/-- Specialization of `extOutageExact` to uniform link outage probability `p` when `1 ≤ M`. -/
theorem extOutageExact_const {N M : ℕ} (hM : 1 ≤ M) (p : ℝ) :
    extOutageExact N M (fun _ ↦ p) = extOutageExactIID N M p := by
  rw [extOutageExact_def, extOutageExactIID_def]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel hM
  have hpow : (1 - p) * (1 - p) ^ (M - 1) = (1 - p) ^ M := by
    calc
      (1 - p) * (1 - p) ^ (M - 1) = (1 - p) ^ ((M - 1) + 1) := (pow_succ' (1 - p) (M - 1)).symm
      _ = (1 - p) ^ M := by rw [hM_eq]
  rw [hpow]

/-- Union-sum analytical outage probability expression for the extended `N`-pair, `M`-relay
network with link-dependent shape parameters `m` and link-dependent average SNRs `γ_bar`. -/
def extOutageApproxHetero (N M : ℕ) (m γ_bar : ExtendedPairLink N M → ℝ) (R_t : ℝ) : ℝ :=
  (∏ i : Fin (N - 1),
    linkOutageProb (m (.partnerDirect i)) (γ_bar (.partnerDirect i)) (snrThreshold R_t)) *
    (linkOutageProb (m .relayToDest) (γ_bar .relayToDest) (snrThreshold R_t) +
      (∑ j : Fin (M - 1),
        linkOutageProb (m (.interRelay j)) (γ_bar (.interRelay j)) (snrThreshold R_t)) +
      (∏ k : Fin N,
        linkOutageProb (m (.sourceToRelay k)) (γ_bar (.sourceToRelay k)) (snrThreshold R_t)))

/-- Unfolding lemma for `extOutageApproxHetero`. -/
theorem extOutageApproxHetero_def (N M : ℕ) (m γ_bar : ExtendedPairLink N M → ℝ) (R_t : ℝ) :
    extOutageApproxHetero N M m γ_bar R_t =
      (∏ i : Fin (N - 1),
        linkOutageProb (m (.partnerDirect i)) (γ_bar (.partnerDirect i)) (snrThreshold R_t)) *
        (linkOutageProb (m .relayToDest) (γ_bar .relayToDest) (snrThreshold R_t) +
          (∑ j : Fin (M - 1),
            linkOutageProb (m (.interRelay j)) (γ_bar (.interRelay j)) (snrThreshold R_t)) +
          (∏ k : Fin N,
            linkOutageProb (m (.sourceToRelay k)) (γ_bar (.sourceToRelay k))
              (snrThreshold R_t))) := by rfl

/-- Union-sum analytical outage probability expression for the extended `N`-pair, `M`-relay
network with link-dependent shape parameters `m` and common average SNR `γ_bar`. -/
def extOutageApprox (N M : ℕ) (m : ExtendedPairLink N M → ℝ) (γ_bar R_t : ℝ) : ℝ :=
  extOutageApproxHetero N M m (fun _ ↦ γ_bar) R_t

/-- Unfolding lemma for `extOutageApprox`. -/
theorem extOutageApprox_def (N M : ℕ) (m : ExtendedPairLink N M → ℝ) (γ_bar R_t : ℝ) :
    extOutageApprox N M m γ_bar R_t = extOutageApproxHetero N M m (fun _ ↦ γ_bar) R_t := by rfl

/-- Union-sum i.i.d. outage probability expression `p ^ N * (M + p ^ (N - 1))` for the extended
`N`-pair, `M`-relay network. -/
def extOutageApproxIID (N M : ℕ) (m γ_bar R_t : ℝ) : ℝ :=
  let p := linkOutageProb m γ_bar (snrThreshold R_t)
  p ^ N * ((M : ℝ) + p ^ (N - 1))

/-- Unfolding lemma for `extOutageApproxIID`. -/
theorem extOutageApproxIID_def (N M : ℕ) (m γ_bar R_t : ℝ) :
    extOutageApproxIID N M m γ_bar R_t =
      let p := linkOutageProb m γ_bar (snrThreshold R_t)
      p ^ N * ((M : ℝ) + p ^ (N - 1)) := by rfl

private lemma prod_fin_one {α : Type*} [CommMonoid α] (f : Fin 1 → α) :
    ∏ i : Fin 1, f i = f 0 := by
  simp

private lemma sum_fin_one {α : Type*} [AddCommMonoid α] (f : Fin 1 → α) :
    ∑ i : Fin 1, f i = f 0 := by
  simp

private lemma prod_fin_two {α : Type*} [CommMonoid α] (f : Fin 2 → α) :
    ∏ i : Fin 2, f i = f 0 * f 1 := by
  rw [Fin.prod_univ_two]

/-- Specialization of `extOutageApprox` to `N = 2` pairs and `M = 2` relays, recovering
`twoPairOutageApprox`. -/
theorem extOutageApprox_two_two (m : ExtendedPairLink 2 2 → ℝ) (γ_bar R_t : ℝ) :
    extOutageApprox 2 2 m γ_bar R_t =
      twoPairOutageApprox
        (m (.partnerDirect 0)) (m .relayToDest) (m (.interRelay 0))
        (m (.sourceToRelay 0)) (m (.sourceToRelay 1))
        γ_bar γ_bar γ_bar γ_bar γ_bar R_t := by
  rw [extOutageApprox_def, extOutageApproxHetero_def,
    twoPairOutageApprox_def, twoPairOutageApproxThresh_def]
  simp only [Nat.reduceSub, prod_fin_one, sum_fin_one, prod_fin_two]

/-- Specialization of `extOutageApprox` to a uniform Nakagami shape parameter `m` across all
links when `1 ≤ N` and `1 ≤ M`. -/
theorem extOutageApprox_const_shape {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (m γ_bar R_t : ℝ) :
    extOutageApprox N M (fun _ ↦ m) γ_bar R_t = extOutageApproxIID N M m γ_bar R_t := by
  rw [extOutageApprox_def, extOutageApproxHetero_def, extOutageApproxIID_def]
  dsimp only
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set p := linkOutageProb m γ_bar (snrThreshold R_t)
  have hM_cast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hM
  have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  have hpow : p ^ (N - 1) * p = p ^ N := by
    calc
      p ^ (N - 1) * p = p ^ ((N - 1) + 1) := (pow_succ p (N - 1)).symm
      _ = p ^ N := by rw [hN_eq]
  calc
    p ^ (N - 1) * (p + ((M - 1 : ℕ) : ℝ) * p + p ^ N)
        = (p ^ (N - 1) * p) * (((M - 1 : ℕ) : ℝ) + 1) + p ^ (N - 1) * p ^ N := by ring
    _ = p ^ N * (M : ℝ) + p ^ (N - 1) * p ^ N := by rw [hpow, hM_cast]
    _ = p ^ N * ((M : ℝ) + p ^ (N - 1)) := by ring

/-- Two-relay specialization (`M = 2`) of `extOutageApproxIID`. -/
theorem extOutageApproxIID_two_relays (N : ℕ) (m γ_bar R_t : ℝ) :
    extOutageApproxIID N 2 m γ_bar R_t =
      (linkOutageProb m γ_bar (snrThreshold R_t)) ^ N *
        (2 + (linkOutageProb m γ_bar (snrThreshold R_t)) ^ (N - 1)) := by
  rw [extOutageApproxIID_def]
  norm_num

/-- Two-pair, two-relay specialization (`N = 2`, `M = 2`) of `extOutageApproxIID`, recovering
`twoPairOutageApproxIID`. -/
theorem extOutageApproxIID_two_two (m γ_bar R_t : ℝ) :
    extOutageApproxIID 2 2 m γ_bar R_t = twoPairOutageApproxIID m γ_bar R_t := by
  rw [extOutageApproxIID_def, twoPairOutageApproxIID_def]
  dsimp only
  norm_num [add_comm]

/-- Expanded two-term form `M * p ^ N + p ^ (2 * N - 1)` of `extOutageApproxIID` for `1 ≤ N`. -/
theorem extOutageApproxIID_eq_add {N M : ℕ} (hN : 1 ≤ N) (m γ_bar R_t : ℝ) :
    extOutageApproxIID N M m γ_bar R_t =
      (M : ℝ) * (linkOutageProb m γ_bar (snrThreshold R_t)) ^ N +
        (linkOutageProb m γ_bar (snrThreshold R_t)) ^ (2 * N - 1) := by
  rw [extOutageApproxIID_def]
  dsimp only
  set p := linkOutageProb m γ_bar (snrThreshold R_t)
  have hexp : N + (N - 1) = 2 * N - 1 := by omega
  calc
    p ^ N * ((M : ℝ) + p ^ (N - 1)) = (M : ℝ) * p ^ N + p ^ N * p ^ (N - 1) := by ring
    _ = (M : ℝ) * p ^ N + p ^ (N + (N - 1)) := by rw [← pow_add]
    _ = (M : ℝ) * p ^ N + p ^ (2 * N - 1) := by rw [hexp]

/-- Exact end-to-end outage probability of `extOutageEvent` under mutually independent,
almost-everywhere measurable link SNRs. -/
theorem prob_extOutageEvent_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {N M : ℕ} {γ : ExtendedPairLink N M → Ω → ℝ}
    (hγ : ProbabilityTheory.iIndepFun γ ℙ) (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ) (γ_th : ℝ) :
    ℙ.real (extOutageEvent N M γ γ_th) =
      extOutageExact N M (fun ℓ ↦ ℙ.real (linkOutageEvent γ γ_th ℓ)) := by
  classical
  let R : Finset (ExtendedPairLink N M) := Finset.univ.image ExtendedPairLink.partnerDirect
  let S : Finset (ExtendedPairLink N M) :=
    insert ExtendedPairLink.relayToDest (Finset.univ.image ExtendedPairLink.interRelay)
  let T : Finset (ExtendedPairLink N M) := Finset.univ.image ExtendedPairLink.sourceToRelay
  have hRS : Disjoint R S := by
    rw [Finset.disjoint_left]
    simp only [R, S, Finset.mem_image, Finset.mem_insert]
    rintro _ ⟨i, _, rfl⟩ (h | ⟨j, _, h⟩) <;> cases h
  have hRT : Disjoint R T := by
    rw [Finset.disjoint_left]
    simp only [R, T, Finset.mem_image]
    rintro _ ⟨i, _, rfl⟩ ⟨k, _, h⟩
    cases h
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    simp only [S, T, Finset.mem_image, Finset.mem_insert]
    rintro _ (rfl | ⟨j, _, rfl⟩) ⟨k, _, h⟩ <;> cases h
  have hevent : extOutageEvent N M γ γ_th =
      (⋂ r ∈ R, linkOutageEvent γ γ_th r) ∩
        ((⋂ s ∈ S, (linkOutageEvent γ γ_th s)ᶜ) ∩
          (⋂ t ∈ T, linkOutageEvent γ γ_th t)ᶜ)ᶜ := by
    ext ω
    simp only [extOutageEvent_def, R, S, T, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨hW, hB⟩
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hW i
      · rintro ⟨hS, hT⟩
        rcases hB with (hR2 | ⟨j, hj⟩) | hS1
        · exact hS .relayToDest (Or.inl rfl) hR2
        · exact hS (.interRelay j) (Or.inr ⟨j, rfl⟩) hj
        · exact hT (fun _ ⟨k, hk⟩ ↦ hk ▸ hS1 k)
    · rintro ⟨hW, hBc⟩
      refine ⟨fun i ↦ hW (.partnerDirect i) ⟨i, rfl⟩, ?_⟩
      by_cases hR2 : ω ∈ linkOutageEvent γ γ_th .relayToDest
      · exact Or.inl (Or.inl hR2)
      by_cases hJ : ∃ j : Fin (M - 1), ω ∈ linkOutageEvent γ γ_th (.interRelay j)
      · exact Or.inl (Or.inr hJ)
      by_cases hK : ∀ k : Fin N, ω ∈ linkOutageEvent γ γ_th (.sourceToRelay k)
      · exact Or.inr hK
      exfalso
      apply hBc
      refine ⟨?_, ?_⟩
      · rintro _ (rfl | ⟨j, rfl⟩)
        · exact hR2
        · exact fun hj ↦ hJ ⟨j, hj⟩
      · intro hT
        exact hK fun k ↦ hT (.sourceToRelay k) ⟨k, rfl⟩
  rw [hevent, prob_iInter_inter_compl_inter_compl_linkOutage hγ hm γ_th hRS hRT hST,
    extOutageExact_def]
  have hprodR :
      (∏ r ∈ R, ℙ.real (linkOutageEvent γ γ_th r)) =
        ∏ i : Fin (N - 1), ℙ.real (linkOutageEvent γ γ_th (.partnerDirect i)) := by
    dsimp [R]
    exact Finset.prod_image fun a _ b _ h ↦ ExtendedPairLink.partnerDirect.inj h
  have hprodS :
      (∏ s ∈ S, (1 - ℙ.real (linkOutageEvent γ γ_th s))) =
        (1 - ℙ.real (linkOutageEvent γ γ_th .relayToDest)) *
          ∏ j : Fin (M - 1), (1 - ℙ.real (linkOutageEvent γ γ_th (.interRelay j))) := by
    dsimp [S]
    rw [Finset.prod_insert (by simp)]
    congr 1
    exact Finset.prod_image fun a _ b _ h ↦ ExtendedPairLink.interRelay.inj h
  have hprodT :
      (∏ t ∈ T, ℙ.real (linkOutageEvent γ γ_th t)) =
        ∏ k : Fin N, ℙ.real (linkOutageEvent γ γ_th (.sourceToRelay k)) := by
    dsimp [T]
    exact Finset.prod_image fun a _ b _ h ↦ ExtendedPairLink.sourceToRelay.inj h
  rw [hprodR, hprodS, hprodT]

/-- Exact i.i.d. outage probability of `extOutageEvent` when `1 ≤ M` and every link has outage
probability `p`. -/
theorem prob_extOutageEvent_iid_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {N M : ℕ} (hM : 1 ≤ M) {γ : ExtendedPairLink N M → Ω → ℝ}
    (hγ : ProbabilityTheory.iIndepFun γ ℙ) (hm : ∀ ℓ, AEMeasurable (γ ℓ) ℙ)
    (R_t p : ℝ) (hp : ∀ ℓ, ℙ.real (linkOutageEvent γ (snrThreshold R_t) ℓ) = p) :
    ℙ.real (extOutageEvent N M γ (snrThreshold R_t)) = extOutageExactIID N M p := by
  rw [prob_extOutageEvent_eq hγ hm (snrThreshold R_t)]
  have hfun : (fun ℓ ↦ ℙ.real (linkOutageEvent γ (snrThreshold R_t) ℓ)) = fun _ ↦ p :=
    funext hp
  rw [hfun, extOutageExact_const hM p]

/-- Exact end-to-end outage probability of `extOutageEvent` for a `CooperativeNakagamiChannel`
over `ExtendedPairLink N M` at target rate `R_t`. -/
theorem CooperativeNakagamiChannel.prob_extOutageEvent_eq {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (ch : CooperativeNakagamiChannel (ExtendedPairLink N M) Ω) (R_t : ℝ) :
    ch.ℙ.real (extOutageEvent N M ch.snr (snrThreshold R_t)) =
      extOutageExact N M
        (fun ℓ ↦ linkOutageProb (ch.shape ℓ) (ch.avgSnr ℓ) (snrThreshold R_t)) := by
  rw [Papers.arxiv_2406_08781.prob_extOutageEvent_eq ch.snr_indep ch.snr_aemeasurable]
  congr 1
  ext ℓ
  rw [linkOutageEvent_def]
  exact prob_snr_lt_eq_linkOutageProb (ch.shape_pos ℓ) (ch.avgSnr_pos ℓ)
    (ch.snr_law ℓ) (snrThreshold R_t)

/-- Exact i.i.d. outage probability of `extOutageEvent` for a `CooperativeNakagamiChannel`
with `1 ≤ M`, uniform shape `m`, and uniform average SNR `γ_bar`. -/
theorem CooperativeNakagamiChannel.prob_extOutageEvent_iid_eq {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (hM : 1 ≤ M) (ch : CooperativeNakagamiChannel (ExtendedPairLink N M) Ω)
    {m γ_bar : ℝ} (hm : ∀ ℓ, ch.shape ℓ = m) (hγ : ∀ ℓ, ch.avgSnr ℓ = γ_bar) (R_t : ℝ) :
    ch.ℙ.real (extOutageEvent N M ch.snr (snrThreshold R_t)) =
      extOutageExactIID N M (linkOutageProb m γ_bar (snrThreshold R_t)) := by
  rw [ch.prob_extOutageEvent_eq R_t]
  have hfun : (fun ℓ ↦ linkOutageProb (ch.shape ℓ) (ch.avgSnr ℓ) (snrThreshold R_t)) =
      fun _ ↦ linkOutageProb m γ_bar (snrThreshold R_t) := by
    ext ℓ
    rw [hm ℓ, hγ ℓ]
  rw [hfun, extOutageExact_const hM]

private lemma one_sub_prod_le_sum :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ j, 0 < x j) → (∀ j, x j < 1) →
      0 < ∏ j : Fin n, (1 - x j) ∧
        ∏ j : Fin n, (1 - x j) ≤ 1 ∧
        1 - ∏ j : Fin n, (1 - x j) ≤ ∑ j : Fin n, x j
  | 0, _, _, _ => by simp
  | n + 1, x, hx_pos, hx_lt => by
    have ih := one_sub_prod_le_sum n (fun j ↦ x j.succ)
      (fun j ↦ hx_pos j.succ) (fun j ↦ hx_lt j.succ)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    set P := ∏ j : Fin n, (1 - x j.succ)
    have h0_pos : 0 < 1 - x 0 := sub_pos.2 (hx_lt 0)
    have h0_le : 1 - x 0 ≤ 1 := by linarith [hx_pos 0]
    refine ⟨mul_pos h0_pos ih.1,
      (mul_le_mul_of_nonneg_right h0_le ih.1.le).trans (by simpa using ih.2.1), ?_⟩
    have h1 : (1 - x 0) * (1 - P) ≤ 1 * (1 - P) :=
      mul_le_mul_of_nonneg_right h0_le (sub_nonneg.2 ih.2.1)
    linarith [ih.2.2]

/-- Strict inequality showing that `extOutageApproxHetero` strictly exceeds the exact extended
outage probability for `1 ≤ N`, positive link parameters, and target rate `R_t > 0`. -/
theorem prob_extOutageEvent_lt_approxHetero {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {N M : ℕ} (hN : 1 ≤ N) {γ : ExtendedPairLink N M → Ω → ℝ}
    (hγ : ProbabilityTheory.iIndepFun γ ℙ) (hm_meas : ∀ ℓ, AEMeasurable (γ ℓ) ℙ)
    {m γ_bar : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hγ_bar : ∀ ℓ, 0 < γ_bar ℓ) (hR : 0 < R_t)
    (hlaw : ∀ ℓ, ProbabilityTheory.HasLaw (γ ℓ)
      (ProbabilityTheory.gammaMeasure (m ℓ) (m ℓ / γ_bar ℓ)) ℙ) :
    ℙ.real (extOutageEvent N M γ (snrThreshold R_t)) <
      extOutageApproxHetero N M m γ_bar R_t := by
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  let p : ExtendedPairLink N M → ℝ := fun ℓ ↦ linkOutageProb (m ℓ) (γ_bar ℓ) (snrThreshold R_t)
  have hp_eq : (fun ℓ ↦ ℙ.real (linkOutageEvent γ (snrThreshold R_t) ℓ)) = p := by
    ext ℓ
    exact prob_snr_lt_eq_linkOutageProb (hm ℓ) (hγ_bar ℓ) (hlaw ℓ) (snrThreshold R_t)
  have hp_pos : ∀ ℓ, 0 < p ℓ := fun ℓ ↦ linkOutageProb_pos (hm ℓ) (hγ_bar ℓ) hth
  have hp_lt : ∀ ℓ, p ℓ < 1 := fun ℓ ↦ linkOutageProb_lt_one (hm ℓ) (γ_bar ℓ) (snrThreshold R_t)
  rw [prob_extOutageEvent_eq hγ hm_meas (snrThreshold R_t), hp_eq,
    extOutageExact_def, extOutageApproxHetero_def]
  have hpart_pos : 0 < ∏ i : Fin (N - 1), p (.partnerDirect i) :=
    Finset.prod_pos fun i _ ↦ hp_pos (.partnerDirect i)
  have hinter := one_sub_prod_le_sum (M - 1) (fun j ↦ p (.interRelay j))
    (fun j ↦ hp_pos (.interRelay j)) (fun j ↦ hp_lt (.interRelay j))
  set a := p .relayToDest
  set P := ∏ j : Fin (M - 1), (1 - p (.interRelay j))
  set c := ∏ k : Fin N, p (.sourceToRelay k)
  have ha_pos : 0 < a := hp_pos .relayToDest
  have ha_lt : a < 1 := hp_lt .relayToDest
  have hc_pos : 0 < c := Finset.prod_pos fun k _ ↦ hp_pos (.sourceToRelay k)
  have hc_lt : c < 1 := by
    obtain ⟨N', hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    subst hN_eq
    have hall := one_sub_prod_le_sum N' (fun k ↦ 1 - p (.sourceToRelay k.succ))
      (fun k ↦ sub_pos.2 (hp_lt (.sourceToRelay k.succ)))
      (fun k ↦ by linarith [hp_pos (.sourceToRelay k.succ)])
    have hprod_eq : (∏ k : Fin N', (1 - (1 - p (.sourceToRelay k.succ)))) =
        ∏ k : Fin N', p (.sourceToRelay k.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring
    have htail_le : ∏ k : Fin N', p (.sourceToRelay k.succ) ≤ 1 := by
      rw [← hprod_eq]
      exact hall.2.1
    change ∏ k : Fin (N' + 1), p (.sourceToRelay k) < 1
    rw [Fin.prod_univ_succ]
    calc
      p (.sourceToRelay 0) * ∏ k : Fin N', p (.sourceToRelay k.succ)
          ≤ p (.sourceToRelay 0) * 1 :=
        mul_le_mul_of_nonneg_left htail_le (hp_pos (.sourceToRelay 0)).le
      _ < 1 := by linarith [hp_lt (.sourceToRelay 0)]
  have haP_lt : (1 - a) * P < 1 := by
    have h1 : (1 - a) * P ≤ (1 - a) * 1 :=
      mul_le_mul_of_nonneg_left hinter.2.1 (sub_nonneg.2 ha_lt.le)
    linarith
  have hstep1 : 1 - (1 - a) * P * (1 - c) < (1 - (1 - a) * P) + c := by
    have hmul : (1 - a) * P * c < 1 * c := mul_lt_mul_of_pos_right haP_lt hc_pos
    linarith
  have hstep2 : 1 - (1 - a) * P ≤ a + ∑ j : Fin (M - 1), p (.interRelay j) := by
    have hmul : (1 - a) * (1 - P) ≤ 1 * (1 - P) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hinter.2.1)
    linarith [hinter.2.2]
  exact mul_lt_mul_of_pos_left (by linarith) hpart_pos

/-- Strict inequality showing that `extOutageApprox` strictly exceeds the exact extended
outage probability for `1 ≤ N`, positive link shape parameters, positive average SNR `γ_bar`,
and target rate `R_t > 0`. -/
theorem prob_extOutageEvent_lt_approx {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {N M : ℕ} (hN : 1 ≤ N) {γ : ExtendedPairLink N M → Ω → ℝ}
    (hγ : ProbabilityTheory.iIndepFun γ ℙ) (hm_meas : ∀ ℓ, AEMeasurable (γ ℓ) ℙ)
    {m : ExtendedPairLink N M → ℝ} {γ_bar R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hγ_bar : 0 < γ_bar) (hR : 0 < R_t)
    (hlaw : ∀ ℓ, ProbabilityTheory.HasLaw (γ ℓ)
      (ProbabilityTheory.gammaMeasure (m ℓ) (m ℓ / γ_bar)) ℙ) :
    ℙ.real (extOutageEvent N M γ (snrThreshold R_t)) <
      extOutageApprox N M m γ_bar R_t :=
  prob_extOutageEvent_lt_approxHetero hN hγ hm_meas hm (fun _ ↦ hγ_bar) hR hlaw

/-- Strict inequality showing that `extOutageApproxHetero` strictly exceeds the exact extended
outage probability on any `CooperativeNakagamiChannel` for `1 ≤ N` and `0 < R_t`. -/
theorem CooperativeNakagamiChannel.prob_extOutageEvent_lt_approx {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (hN : 1 ≤ N) (ch : CooperativeNakagamiChannel (ExtendedPairLink N M) Ω)
    {R_t : ℝ} (hR : 0 < R_t) :
    ch.ℙ.real (extOutageEvent N M ch.snr (snrThreshold R_t)) <
      extOutageApproxHetero N M ch.shape ch.avgSnr R_t :=
  prob_extOutageEvent_lt_approxHetero hN ch.snr_indep ch.snr_aemeasurable
    ch.shape_pos ch.avgSnr_pos hR ch.snr_law

/-- High-SNR single-link outage decay: for fixed shape `m > 0` and threshold `γ_th`, the
single-link outage probability tends to `0` as `γ_bar → ∞`. -/
theorem tendsto_linkOutageProb_atTop_zero {m : ℝ} (hm : 0 < m) (γ_th : ℝ) :
    Filter.Tendsto (fun γ_bar : ℝ ↦ linkOutageProb m γ_bar γ_th) Filter.atTop (nhds 0) := by
  have hcont : Continuous (fun x : ℝ ↦ TauCeti.regularizedGamma m x) :=
    TauCeti.continuous_regularizedGamma m
  have hdiv : Filter.Tendsto (fun γ_bar : ℝ ↦ m * γ_th / γ_bar) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcomp : Filter.Tendsto
      (fun γ_bar : ℝ ↦ TauCeti.regularizedGamma m (m * γ_th / γ_bar))
      Filter.atTop (nhds (TauCeti.regularizedGamma m 0)) :=
    hcont.continuousAt.tendsto.comp hdiv
  rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right m le_rfl] at hcomp
  simpa only [← linkOutageProb_eq_regularizedGamma hm] using hcomp

private lemma one_sub_one_sub_pow (p : ℝ) :
    ∀ M : ℕ, 1 - (1 - p) ^ M = p * ∑ j ∈ Finset.range M, (1 - p) ^ j
  | 0 => by simp
  | M + 1 => by
    rw [pow_succ, Finset.sum_range_succ, mul_add, ← one_sub_one_sub_pow p M]
    ring

/-- High-SNR asymptotic equivalence between the exact extended i.i.d. outage probability and
the union-sum approximation `extOutageApproxIID`: for `1 ≤ N`, `1 ≤ M`, `0 < m`, and `0 < R_t`,
their ratio tends to `1` as `γ_bar → ∞`. -/
theorem tendsto_prob_extOutageEvent_div_approx_one {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    Filter.Tendsto
      (fun γ_bar : ℝ ↦
        extOutageExactIID N M (linkOutageProb m γ_bar (snrThreshold R_t)) /
          extOutageApproxIID N M m γ_bar R_t)
      Filter.atTop (nhds 1) := by
  let N' : ℕ := N - 1
  have hN_eq : N' + 1 = N := Nat.sub_add_cancel hN
  let Q : ℝ → ℝ := fun p ↦ (∑ j ∈ Finset.range M, (1 - p) ^ j) + (1 - p) ^ M * p ^ N'
  let D : ℝ → ℝ := fun p ↦ (M : ℝ) + p ^ N'
  have hratio : ∀ {p : ℝ}, p ≠ 0 →
      extOutageExactIID N M p / (p ^ N * ((M : ℝ) + p ^ (N - 1))) = Q p / D p := by
    intro p hp
    rw [extOutageExactIID_def]
    have hnum : p ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N)) = p ^ N * Q p := by
      have hid : 1 - (1 - p) ^ M * (1 - p ^ N) =
          (1 - (1 - p) ^ M) + (1 - p) ^ M * p ^ (N' + 1) := by
        rw [hN_eq]
        ring
      rw [hid, one_sub_one_sub_pow p M, pow_succ p N']
      calc
        p ^ (N - 1) * (p * (∑ j ∈ Finset.range M, (1 - p) ^ j) +
            (1 - p) ^ M * (p ^ N' * p))
            = (p ^ N' * p) * ((∑ j ∈ Finset.range M, (1 - p) ^ j) + (1 - p) ^ M * p ^ N') := by
          dsimp [N']
          ring
        _ = p ^ N * Q p := by rw [← pow_succ p N', hN_eq]
    rw [hnum]
    exact mul_div_mul_left (Q p) (D p) (pow_ne_zero N hp)
  have hQ_cont : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hD_cont : Continuous D := by
    dsimp [D]
    fun_prop
  have hD0_ne : D 0 ≠ 0 := by
    dsimp [D]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM
    have hpow0 : (0 : ℝ) ≤ (0 : ℝ) ^ N' := pow_nonneg le_rfl N'
    linarith
  have hQD0 : Q 0 / D 0 = 1 := by
    have hQ0 : Q 0 = D 0 := by
      dsimp [Q, D]
      simp
    rw [hQ0, div_self hD0_ne]
  have hlim_zero : Filter.Tendsto (fun p : ℝ ↦ Q p / D p) (nhds 0) (nhds 1) := by
    rw [← hQD0]
    exact (hQ_cont.continuousAt.div hD_cont.continuousAt hD0_ne).tendsto
  have hp_lim : Filter.Tendsto
      (fun γ_bar : ℝ ↦ linkOutageProb m γ_bar (snrThreshold R_t)) Filter.atTop (nhds 0) :=
    tendsto_linkOutageProb_atTop_zero hm (snrThreshold R_t)
  have hcomp : Filter.Tendsto
      (fun γ_bar : ℝ ↦
        Q (linkOutageProb m γ_bar (snrThreshold R_t)) /
          D (linkOutageProb m γ_bar (snrThreshold R_t)))
      Filter.atTop (nhds 1) :=
    hlim_zero.comp hp_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_bar hγ_bar
  have hp_pos : 0 < linkOutageProb m γ_bar (snrThreshold R_t) :=
    linkOutageProb_pos hm hγ_bar (snrThreshold_pos hR)
  rw [extOutageApproxIID_def]
  exact (hratio hp_pos.ne').symm

end Papers.arxiv_2406_08781

end
