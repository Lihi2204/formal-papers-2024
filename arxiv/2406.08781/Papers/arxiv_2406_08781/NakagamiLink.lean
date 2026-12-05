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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Nakagami.Moments
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Nakagami-m Fading Link SNR and Single-Link Outage Probability

This module formalizes the single-link channel fading model, instantaneous signal-to-noise ratio
(SNR) distribution, mutual information threshold equivalence, and single-link outage probability
from Sections 2–3 of Benamira, Merazka, and Karabulut Kurt (*Outage Probability in Network Coding
Based Cooperative Wireless Networks over Nakagami-$m$ Fading Channels*, `arXiv:2406.08781v1`), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_08781.nakagamiPDFReal_eq_paper`: paper form of the Nakagami-$m$ fading
  envelope probability density function.
* `Papers.arxiv_2406_08781.nakagami_second_moment`,
  `Papers.arxiv_2406_08781.nakagami_sq_variance`,
  `Papers.arxiv_2406_08781.nakagami_shape_eq_mean_sq_div_variance`: mean-square spread
  $\mu = E[\mathcal{X}^2]$, variance $\mathrm{Var}(\mathcal{X}^2) = \mu^2 / m$, and the
  shape-parameter identity $m = \mu^2 / E[(\mathcal{X}^2 - \mu)^2]$.
* `Papers.arxiv_2406_08781.nakagami_pointwise_ratio_ne_shape`: support witness showing that
  omitting the expectation operator in $m = \mu^2 / (\mathcal{X}^2 - \mu)^2$ fails pointwise.
* `Papers.arxiv_2406_08781.linkSNR`, `Papers.arxiv_2406_08781.avgLinkSNR`,
  `Papers.arxiv_2406_08781.hasLaw_linkSNR_gammaMeasure`,
  `Papers.arxiv_2406_08781.integral_linkSNR_eq`,
  `Papers.arxiv_2406_08781.gammaPDFReal_snr_eq_paper`: instantaneous link SNR
  $\gamma = P |\mathcal{X}|^2 / \sigma^2$, its Gamma law $\mathrm{Gamma}(m, m / \bar{\gamma})$,
  its mean $\bar{\gamma} = P \mu / \sigma^2$, and its probability density function.
* `Papers.arxiv_2406_08781.ricianShapeFactor`,
  `Papers.arxiv_2406_08781.one_le_ricianShapeFactor`,
  `Papers.arxiv_2406_08781.half_le_ricianShapeFactor`,
  `Papers.arxiv_2406_08781.rayleigh_snr_law`: Rician shape factor $m = (K + 1)^2 / (2 K + 1)$
  and Rayleigh ($m = 1$) exponential SNR specialization.
* `Papers.arxiv_2406_08781.linkMutualInfo`, `Papers.arxiv_2406_08781.snrThreshold`,
  `Papers.arxiv_2406_08781.linkMutualInfo_lt_iff_snr_lt`: link mutual information
  $\log_2(1 + \gamma)$ and its outage equivalence with $\gamma < 2^{R_t} - 1$.
* `Papers.arxiv_2406_08781.linkOutageProb`,
  `Papers.arxiv_2406_08781.linkOutageProb_eq_regularizedGamma`,
  `Papers.arxiv_2406_08781.linkOutageProb_eq_integral`,
  `Papers.arxiv_2406_08781.prob_snr_lt_eq_linkOutageProb`,
  `Papers.arxiv_2406_08781.prob_mutualInfo_lt_eq_linkOutageProb`: exact single-link outage
  probability $1 - \Gamma(m, m \gamma_{\mathrm{th}} / \bar{\gamma}) / \Gamma(m)$, integral form,
  and distributional outage identities.
* `Papers.arxiv_2406_08781.linkOutageProb_nonneg`,
  `Papers.arxiv_2406_08781.linkOutageProb_lt_one`,
  `Papers.arxiv_2406_08781.linkOutageProb_pos`,
  `Papers.arxiv_2406_08781.linkOutageProb_one`,
  `Papers.arxiv_2406_08781.linkOutageProb_natCast`,
  `Papers.arxiv_2406_08781.strictMonoOn_linkOutageProb_rate`,
  `Papers.arxiv_2406_08781.strictAntiOn_linkOutageProb_snr`,
  `Papers.arxiv_2406_08781.linkOutageProb_nat_succ_lt`: range bounds, Rayleigh/Erlang closed
  forms, and strict monotonicity in rate, average SNR, and integer fading order $m$.

## Source correspondence

* Section 2, Eq. (3): `nakagamiPDFReal_eq_paper`.
* Section 2, unnumbered display after Eq. (3): `nakagami_second_moment`, `nakagami_sq_variance`,
  `nakagami_shape_eq_mean_sq_div_variance`, `nakagami_pointwise_ratio_ne_shape`.
* Section 2, Eq. (4) and Rician/Rayleigh remarks: `linkSNR`, `avgLinkSNR`,
  `hasLaw_linkSNR_gammaMeasure`, `integral_linkSNR_eq`, `gammaPDFReal_snr_eq_paper`,
  `ricianShapeFactor`, `one_le_ricianShapeFactor`, `half_le_ricianShapeFactor`, `rayleigh_snr_law`.
* Section 3, Eq. (9)–(13): `linkMutualInfo`, `snrThreshold`, `linkMutualInfo_lt_iff_snr_lt`,
  `linkOutageProb`, `linkOutageProb_eq_regularizedGamma`, `linkOutageProb_eq_integral`,
  `prob_snr_lt_eq_linkOutageProb`, `prob_mutualInfo_lt_eq_linkOutageProb`, closed forms, and
  monotonicity theorems.

## Modeling notes

* Section 2, unnumbered display following Eq. (3): the paper writes
  $m = \mu^2 / (\mathcal{X}^2 - \mu)^2$, omitting the expectation operator $E[\cdot]$ in the
  denominator. The exact moment relation is $m = \mu^2 / E[(\mathcal{X}^2 - \mu)^2]$
  (`nakagami_shape_eq_mean_sq_div_variance`), whereas the pointwise ratio fails on the support of
  the Nakagami-$m$ distribution (`nakagami_pointwise_ratio_ne_shape`).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2406_08781

/-! ### Nakagami-m Fading Envelope PDF and Moments -/

/-- The Nakagami-$m$ fading envelope probability density function with shape `m > 0` and
second-moment spread `μ > 0` evaluated at `x > 0`. -/
theorem nakagamiPDFReal_eq_paper {m μ x : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hx : 0 < x) :
    TauCeti.Probability.nakagamiPDFReal m μ x =
      2 * m ^ m * x ^ (2 * m - 1) / (Real.Gamma m * μ ^ m) * Real.exp (-m * x ^ 2 / μ) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hμ hx, Real.div_rpow hm.le hμ.le]
  have hμm : μ ^ m ≠ 0 := (Real.rpow_pos_of_pos hμ m).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hexp : -(m / μ * x ^ 2) = -m * x ^ 2 / μ := by ring
  rw [hexp]
  congr 1
  field_simp [hμm, hGm]

/-- The spread parameter `μ` of a Nakagami-$m$ fading envelope equals its second moment
`E[X^2]`. -/
theorem nakagami_second_moment {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ x, x ^ 2 ∂TauCeti.Probability.nakagamiMeasure m μ = μ :=
  TauCeti.Probability.integral_sq_nakagamiMeasure hm hμ

/-- The variance of the squared Nakagami-$m$ envelope `X^2` equals `μ^2 / m`. -/
theorem nakagami_sq_variance {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ProbabilityTheory.variance (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.nakagamiMeasure m μ) = μ ^ 2 / m := by
  have hvar : ProbabilityTheory.variance (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.nakagamiMeasure m μ) =
      ProbabilityTheory.variance id
        ((TauCeti.Probability.nakagamiMeasure m μ).map (fun x : ℝ ↦ x ^ 2)) := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.variance_id_map
        (μ := TauCeti.Probability.nakagamiMeasure m μ)
        (X := fun x : ℝ ↦ x ^ 2) (by fun_prop)).symm
  rw [hvar, TauCeti.Probability.nakagamiMeasure_map_sq hm hμ,
    TauCeti.Probability.variance_id_gammaMeasure hm (div_pos hm hμ)]
  field_simp [hm.ne', hμ.ne']

/-- The Nakagami-$m$ shape parameter satisfies `m = μ^2 / Var(X^2)`. -/
theorem nakagami_shape_eq_mean_sq_div_variance {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    m = μ ^ 2 / ProbabilityTheory.variance (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.nakagamiMeasure m μ) := by
  rw [nakagami_sq_variance hm hμ]
  field_simp [hm.ne', hμ.ne']

/-- Counterexample showing that `m = μ^2 / (x^2 - μ)^2` fails pointwise on the support of the
Nakagami-$m$ law when the expectation operator is omitted: for `m = 2` and `μ > 0`, the point
`x = √(2 * μ)` lies in the support and gives `μ^2 / (x^2 - μ)^2 = 1 ≠ 2`. -/
theorem nakagami_pointwise_ratio_ne_shape {μ : ℝ} (hμ : 0 < μ) :
    Real.sqrt (2 * μ) ∈ (TauCeti.Probability.nakagamiMeasure 2 μ).support ∧
      μ ^ 2 / (Real.sqrt (2 * μ) ^ 2 - μ) ^ 2 = 1 ∧
      μ ^ 2 / (Real.sqrt (2 * μ) ^ 2 - μ) ^ 2 ≠ 2 := by
  have hsupp : Real.sqrt (2 * μ) ∈ (TauCeti.Probability.nakagamiMeasure 2 μ).support := by
    rw [TauCeti.Probability.support_nakagamiMeasure, ite_eq_left ⟨by norm_num, hμ⟩]
    exact Set.mem_Ici.2 (Real.sqrt_nonneg _)
  have hval : μ ^ 2 / (Real.sqrt (2 * μ) ^ 2 - μ) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), show 2 * μ - μ = μ by ring]
    exact div_self (sq_pos_of_pos hμ).ne'
  refine ⟨hsupp, hval, ?_⟩
  rw [hval]
  norm_num

/-! ### Instantaneous Link SNR Distribution, PDF, and Special Cases -/

/-- Instantaneous received SNR `γ = P * x^2 / σ^2` for transmit power `P`, noise variance
`σ_sq`, and fading channel amplitude `x`. -/
def linkSNR (P σ_sq x : ℝ) : ℝ :=
  P * x ^ 2 / σ_sq

/-- Unfolding lemma for `linkSNR`. -/
theorem linkSNR_def (P σ_sq x : ℝ) :
    linkSNR P σ_sq x = P * x ^ 2 / σ_sq := by rfl

/-- Average received SNR `γ_bar = P * μ / σ^2` for transmit power `P`, noise variance `σ_sq`,
and mean-square channel gain `μ`. -/
def avgLinkSNR (P σ_sq μ : ℝ) : ℝ :=
  P * μ / σ_sq

/-- Unfolding lemma for `avgLinkSNR`. -/
theorem avgLinkSNR_def (P σ_sq μ : ℝ) :
    avgLinkSNR P σ_sq μ = P * μ / σ_sq := by rfl

/-- Nonnegativity of `linkSNR` for nonnegative transmit power and noise variance. -/
theorem linkSNR_nonneg {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σ_sq) (x : ℝ) :
    0 ≤ linkSNR P σ_sq x := by
  rw [linkSNR_def]
  exact div_nonneg (mul_nonneg hP (sq_nonneg x)) hσ

/-- Strict positivity of `linkSNR` for positive transmit power, noise variance, and amplitude. -/
theorem linkSNR_pos {P σ_sq x : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) (hx : 0 < x) :
    0 < linkSNR P σ_sq x := by
  rw [linkSNR_def]
  exact div_pos (mul_pos hP (sq_pos_of_pos hx)) hσ

/-- Strict positivity of `avgLinkSNR` for positive transmit power, noise variance, and spread. -/
theorem avgLinkSNR_pos {P σ_sq μ : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) (hμ : 0 < μ) :
    0 < avgLinkSNR P σ_sq μ := by
  rw [avgLinkSNR_def]
  exact div_pos (mul_pos hP hμ) hσ

/-- If `X` has a Nakagami-$m$ fading envelope law with shape `m > 0` and spread `μ > 0`, then
the instantaneous link SNR `linkSNR P σ_sq (X ω)` follows a Gamma law with shape `m` and rate
`m / avgLinkSNR P σ_sq μ`. -/
theorem hasLaw_linkSNR_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {m μ P σ_sq : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hP : 0 < P) (hσ : 0 < σ_sq)
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.nakagamiMeasure m μ) ℙ) :
    ProbabilityTheory.HasLaw (fun ω ↦ linkSNR P σ_sq (X ω))
      (ProbabilityTheory.gammaMeasure m (m / avgLinkSNR P σ_sq μ)) ℙ := by
  have hsq : ProbabilityTheory.HasLaw (fun ω ↦ X ω ^ 2)
      (ProbabilityTheory.gammaMeasure m (m / μ)) ℙ :=
    TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm hμ hX
  have hc : 0 < P / σ_sq := div_pos hP hσ
  have hscale : ProbabilityTheory.HasLaw (fun ω ↦ (P / σ_sq) * (X ω ^ 2))
      ((ProbabilityTheory.gammaMeasure m (m / μ)).map ((P / σ_sq) * ·)) ℙ :=
    (ProbabilityTheory.hasLaw_map (by fun_prop)).fun_comp hsq
  have hrate : (m / μ) / (P / σ_sq) = m / avgLinkSNR P σ_sq μ := by
    rw [avgLinkSNR_def]
    field_simp [hμ.ne', hP.ne', hσ.ne']
  rw [TauCeti.Probability.gammaMeasure_map_const_mul hc, hrate] at hscale
  have hfun : (fun ω ↦ (P / σ_sq) * (X ω ^ 2)) = (fun ω ↦ linkSNR P σ_sq (X ω)) := by
    funext ω
    rw [linkSNR_def]
    ring
  rwa [← hfun]

/-- The expected instantaneous link SNR equals `avgLinkSNR P σ_sq μ`. -/
theorem integral_linkSNR_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {m μ P σ_sq : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hP : 0 < P) (hσ : 0 < σ_sq)
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.nakagamiMeasure m μ) ℙ) :
    ∫ ω, linkSNR P σ_sq (X ω) ∂ℙ = avgLinkSNR P σ_sq μ := by
  have hγ := hasLaw_linkSNR_gammaMeasure hm hμ hP hσ hX
  have hγ_bar : 0 < avgLinkSNR P σ_sq μ := avgLinkSNR_pos hP hσ hμ
  rw [← Function.id_comp (fun ω ↦ linkSNR P σ_sq (X ω)),
    hγ.integral_comp aestronglyMeasurable_id]
  simp only [id_eq]
  rw [TauCeti.Probability.integral_id_gammaMeasure hm (div_pos hm hγ_bar)]
  field_simp [hm.ne']

/-- Paper form of the Gamma probability density function for the instantaneous link SNR `γ > 0`
with shape `m > 0` and average SNR `γ_bar > 0`. -/
theorem gammaPDFReal_snr_eq_paper {m γ_bar γ : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar)
    (hγ : 0 < γ) :
    ProbabilityTheory.gammaPDFReal m (m / γ_bar) γ =
      m ^ m * γ ^ (m - 1) / (γ_bar ^ m * Real.Gamma m) * Real.exp (-m * γ / γ_bar) := by
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hγ.le, Real.div_rpow hm.le hγ_bar.le]
  have hγm : γ_bar ^ m ≠ 0 := (Real.rpow_pos_of_pos hγ_bar m).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hexp : -(m / γ_bar * γ) = -m * γ / γ_bar := by ring
  rw [hexp]
  congr 1
  field_simp [hγm, hGm]

/-- Effective Nakagami-$m$ shape parameter `(K + 1)^2 / (2 * K + 1)` approximating Rician fading
with Rician factor `K`. -/
def ricianShapeFactor (K : ℝ) : ℝ :=
  (K + 1) ^ 2 / (2 * K + 1)

/-- Unfolding lemma for `ricianShapeFactor`. -/
theorem ricianShapeFactor_def (K : ℝ) :
    ricianShapeFactor K = (K + 1) ^ 2 / (2 * K + 1) := by rfl

/-- For every nonnegative Rician factor `K ≥ 0`, the effective Nakagami shape factor is at
least `1`. -/
theorem one_le_ricianShapeFactor {K : ℝ} (hK : 0 ≤ K) :
    1 ≤ ricianShapeFactor K := by
  rw [ricianShapeFactor_def, one_le_div (by linarith)]
  nlinarith [sq_nonneg K]

/-- For every nonnegative Rician factor `K ≥ 0`, the effective Nakagami shape factor lies in the
valid Nakagami domain `[1 / 2, ∞)`. -/
theorem half_le_ricianShapeFactor {K : ℝ} (hK : 0 ≤ K) :
    1 / 2 ≤ ricianShapeFactor K := by
  linarith [one_le_ricianShapeFactor hK]

/-- Under Rayleigh fading (`m = 1`), the SNR distribution `gammaMeasure 1 (1 / γ_bar)` coincides
with the exponential distribution `expMeasure (1 / γ_bar)`. -/
theorem rayleigh_snr_law (γ_bar : ℝ) :
    ProbabilityTheory.gammaMeasure 1 (1 / γ_bar) = ProbabilityTheory.expMeasure (1 / γ_bar) :=
  rfl

/-- Under Rayleigh fading (`m = 1`), the instantaneous link SNR has an exponential law with rate
`1 / avgLinkSNR P σ_sq μ`. -/
theorem hasLaw_linkSNR_rayleigh {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ P σ_sq : ℝ} (hμ : 0 < μ) (hP : 0 < P) (hσ : 0 < σ_sq)
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.nakagamiMeasure 1 μ) ℙ) :
    ProbabilityTheory.HasLaw (fun ω ↦ linkSNR P σ_sq (X ω))
      (ProbabilityTheory.expMeasure (1 / avgLinkSNR P σ_sq μ)) ℙ := by
  simpa only [rayleigh_snr_law] using
    hasLaw_linkSNR_gammaMeasure zero_lt_one hμ hP hσ hX

/-! ### Mutual Information, SNR Threshold, and Single-Link Outage Probability -/

/-- Instantaneous single-link mutual information `log_2(1 + γ)` in bits per channel use. -/
def linkMutualInfo (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- Unfolding lemma for `linkMutualInfo`. -/
theorem linkMutualInfo_def (γ : ℝ) :
    linkMutualInfo γ = Real.logb 2 (1 + γ) := by rfl

/-- Outage SNR threshold `2 ^ R_t - 1` corresponding to target spectral efficiency `R_t`. -/
def snrThreshold (R_t : ℝ) : ℝ :=
  (2 : ℝ) ^ R_t - 1

/-- Unfolding lemma for `snrThreshold`. -/
theorem snrThreshold_def (R_t : ℝ) :
    snrThreshold R_t = (2 : ℝ) ^ R_t - 1 := by rfl

/-- Nonnegativity of `snrThreshold` for nonnegative target rates `R_t ≥ 0`. -/
theorem snrThreshold_nonneg {R_t : ℝ} (hR : 0 ≤ R_t) : 0 ≤ snrThreshold R_t := by
  rw [snrThreshold_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R_t := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  linarith

/-- Strict positivity of `snrThreshold` for positive target rates `R_t > 0`. -/
theorem snrThreshold_pos {R_t : ℝ} (hR : 0 < R_t) : 0 < snrThreshold R_t := by
  rw [snrThreshold_def]
  have h1 : (1 : ℝ) < (2 : ℝ) ^ R_t := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
  linarith

/-- `snrThreshold` is strictly increasing on `ℝ`. -/
theorem strictMono_snrThreshold : StrictMono snrThreshold := fun _ _ h ↦ by
  rw [snrThreshold_def, snrThreshold_def]
  exact sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two h) 1

/-- Equivalence between the mutual information outage event `linkMutualInfo γ < R_t` and the SNR
threshold event `γ < snrThreshold R_t` for `γ > -1`. -/
theorem linkMutualInfo_lt_iff_snr_lt {γ : ℝ} (hγ : -1 < γ) (R_t : ℝ) :
    linkMutualInfo γ < R_t ↔ γ < snrThreshold R_t := by
  rw [linkMutualInfo_def, snrThreshold_def,
    Real.logb_lt_iff_lt_rpow one_lt_two (by linarith : 0 < 1 + γ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Single-link outage probability `1 - Γ(m, m * γ_th / γ_bar) / Γ(m)` for Nakagami shape `m`,
average link SNR `γ_bar`, and SNR threshold `γ_th`. -/
def linkOutageProb (m γ_bar γ_th : ℝ) : ℝ :=
  1 - Real.upperIncompleteGamma m (m * γ_th / γ_bar) / Real.Gamma m

/-- Unfolding lemma for `linkOutageProb`. -/
theorem linkOutageProb_def (m γ_bar γ_th : ℝ) :
    linkOutageProb m γ_bar γ_th =
      1 - Real.upperIncompleteGamma m (m * γ_th / γ_bar) / Real.Gamma m := by rfl

/-- For `m > 0`, `linkOutageProb` equals the regularized lower incomplete Gamma function
`TauCeti.regularizedGamma m (m * γ_th / γ_bar)`. -/
theorem linkOutageProb_eq_regularizedGamma {m : ℝ} (hm : 0 < m) (γ_bar γ_th : ℝ) :
    linkOutageProb m γ_bar γ_th = TauCeti.regularizedGamma m (m * γ_th / γ_bar) := by
  rw [linkOutageProb_def, ← Real.regularizedUpperGamma_of_pos_left hm,
    Real.regularizedUpperGamma_eq_one_sub hm, sub_sub_cancel]

/-- Integral representation of the single-link outage probability for `m > 0`, `γ_bar > 0`, and
`γ_th ≥ 0`. -/
theorem linkOutageProb_eq_integral {m γ_bar γ_th : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar)
    (hγ_th : 0 ≤ γ_th) :
    linkOutageProb m γ_bar γ_th =
      1 - (∫ t in Set.Ioi (m * γ_th / γ_bar), t ^ (m - 1) * Real.exp (-t)) / Real.Gamma m := by
  rw [linkOutageProb_def,
    Real.upperIncompleteGamma_eq_integral (div_nonneg (mul_nonneg hm.le hγ_th) hγ_bar.le)]

/-- Distributional single-link SNR outage identity: if `γ` has law `gammaMeasure m (m / γ_bar)`
with `m > 0` and `γ_bar > 0`, then `ℙ.real {ω | γ ω < γ_th} = linkOutageProb m γ_bar γ_th` for
every real threshold `γ_th`. -/
theorem prob_snr_lt_eq_linkOutageProb {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : Ω → ℝ} {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar)
    (hγ : ProbabilityTheory.HasLaw γ (ProbabilityTheory.gammaMeasure m (m / γ_bar)) ℙ)
    (γ_th : ℝ) :
    ℙ.real {ω | γ ω < γ_th} = linkOutageProb m γ_bar γ_th := by
  rw [hγ.measureReal_eq (p := fun y : ℝ ↦ y < γ_th) measurableSet_Iio]
  have h_eq : (ProbabilityTheory.gammaMeasure m (m / γ_bar)).real {y : ℝ | y < γ_th} =
      (ProbabilityTheory.gammaMeasure m (m / γ_bar)).real (Set.Iic γ_th) := by
    simp only [MeasureTheory.measureReal_def]
    congr 1
    have h_union : Set.Iio γ_th ∪ {γ_th} = Set.Iic γ_th := Set.Iio_union_right
    have h_disj : Disjoint (Set.Iio γ_th) {γ_th} :=
      Set.disjoint_singleton_right.2 (lt_irrefl γ_th)
    change (ProbabilityTheory.gammaMeasure m (m / γ_bar)) (Set.Iio γ_th) =
      (ProbabilityTheory.gammaMeasure m (m / γ_bar)) (Set.Iic γ_th)
    rw [← h_union, MeasureTheory.measure_union h_disj (measurableSet_singleton γ_th),
      MeasureTheory.measure_singleton, add_zero]
  rw [h_eq, TauCeti.Probability.measureReal_Iic_gammaMeasure hm (div_pos hm hγ_bar) γ_th,
    linkOutageProb_eq_regularizedGamma hm γ_bar γ_th, div_mul_eq_mul_div]

/-- Distributional mutual-information outage identity: if `γ` has law
`gammaMeasure m (m / γ_bar)` with `m > 0` and `γ_bar > 0`, then
`ℙ.real {ω | linkMutualInfo (γ ω) < R_t} = linkOutageProb m γ_bar (snrThreshold R_t)` for every
real target rate `R_t`. -/
theorem prob_mutualInfo_lt_eq_linkOutageProb {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : Ω → ℝ} {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar)
    (hγ : ProbabilityTheory.HasLaw γ (ProbabilityTheory.gammaMeasure m (m / γ_bar)) ℙ)
    (R_t : ℝ) :
    ℙ.real {ω | linkMutualInfo (γ ω) < R_t} = linkOutageProb m γ_bar (snrThreshold R_t) := by
  have hae : ∀ᵐ ω ∂ℙ, 0 < γ ω := by
    have h1 : ∀ᵐ x ∂(ProbabilityTheory.gammaMeasure m (m / γ_bar)), x ∈ Set.Ioi (0 : ℝ) :=
      TauCeti.Probability.ae_pos_gammaMeasure m (m / γ_bar)
    rw [← hγ.map_eq] at h1
    exact (MeasureTheory.ae_map_iff hγ.aemeasurable measurableSet_Ioi).1 h1
  have hset : {ω | linkMutualInfo (γ ω) < R_t} =ᵐ[ℙ] {ω | γ ω < snrThreshold R_t} := by
    filter_upwards [hae] with ω hω
    exact linkMutualInfo_lt_iff_snr_lt (by linarith : -1 < γ ω) R_t
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr hset,
    ← MeasureTheory.measureReal_def,
    prob_snr_lt_eq_linkOutageProb hm hγ_bar hγ (snrThreshold R_t)]

/-! ### Range Bounds, Closed Forms, and Monotonicity -/

/-- Nonnegativity of `linkOutageProb` for positive shape `m > 0`. -/
theorem linkOutageProb_nonneg {m : ℝ} (hm : 0 < m) (γ_bar γ_th : ℝ) :
    0 ≤ linkOutageProb m γ_bar γ_th := by
  rw [linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.regularizedGamma_nonneg m (m * γ_th / γ_bar)

/-- Strict upper bound `linkOutageProb m γ_bar γ_th < 1` for positive shape `m > 0`. -/
theorem linkOutageProb_lt_one {m : ℝ} (hm : 0 < m) (γ_bar γ_th : ℝ) :
    linkOutageProb m γ_bar γ_th < 1 := by
  rw [linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.regularizedGamma_lt_one m (m * γ_th / γ_bar)

/-- Strict positivity of `linkOutageProb` for `m > 0`, `γ_bar > 0`, and `γ_th > 0`. -/
theorem linkOutageProb_pos {m γ_bar γ_th : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar)
    (hγ_th : 0 < γ_th) :
    0 < linkOutageProb m γ_bar γ_th := by
  rw [linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.regularizedGamma_pos hm (div_pos (mul_pos hm hγ_th) hγ_bar)

/-- Closed-form Rayleigh (`m = 1`) single-link outage probability `1 - exp(-γ_th / γ_bar)` for
`γ_bar > 0` and `γ_th ≥ 0`. -/
theorem linkOutageProb_one {γ_bar γ_th : ℝ} (hγ_bar : 0 < γ_bar) (hγ_th : 0 ≤ γ_th) :
    linkOutageProb 1 γ_bar γ_th = 1 - Real.exp (-γ_th / γ_bar) := by
  rw [linkOutageProb_eq_regularizedGamma zero_lt_one, one_mul,
    TauCeti.regularizedGamma_one (div_nonneg hγ_th hγ_bar.le), neg_div]

/-- Closed-form Erlang sum for the single-link outage probability at positive integer shape
`k ≠ 0` when `γ_bar > 0` and `γ_th ≥ 0`. -/
theorem linkOutageProb_natCast {k : ℕ} (hk : k ≠ 0) {γ_bar γ_th : ℝ}
    (hγ_bar : 0 < γ_bar) (hγ_th : 0 ≤ γ_th) :
    linkOutageProb k γ_bar γ_th =
      1 - Real.exp (-(k : ℝ) * γ_th / γ_bar) *
        ∑ j ∈ Finset.range k, ((k : ℝ) * γ_th / γ_bar) ^ j / (j.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  rw [linkOutageProb_eq_regularizedGamma hk_pos,
    TauCeti.regularizedGamma_natCast hk (div_nonneg (mul_nonneg hk_pos.le hγ_th) hγ_bar.le)]
  have hexp : -((k : ℝ) * γ_th / γ_bar) = -(k : ℝ) * γ_th / γ_bar := by ring
  rw [hexp]

/-- For fixed `m > 0` and `γ_bar > 0`, the single-link outage probability is monotone in the
target rate `R_t : ℝ`. -/
theorem monotone_linkOutageProb_rate {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    Monotone (fun R_t : ℝ ↦ linkOutageProb m γ_bar (snrThreshold R_t)) := by
  intro R1 R2 hle
  dsimp only
  rw [linkOutageProb_eq_regularizedGamma hm, linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.regularizedGamma_monotone m
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (strictMono_snrThreshold.monotone hle) hm.le) hγ_bar.le)

/-- For fixed `m > 0` and `γ_bar > 0`, the single-link outage probability is strictly increasing
in the target rate `R_t ∈ Set.Ici 0`. -/
theorem strictMonoOn_linkOutageProb_rate {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn (fun R_t : ℝ ↦ linkOutageProb m γ_bar (snrThreshold R_t)) (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  dsimp only
  have h1 : 0 ≤ m * snrThreshold R1 / γ_bar :=
    div_nonneg (mul_nonneg hm.le (snrThreshold_nonneg hR1)) hγ_bar.le
  have h2 : 0 ≤ m * snrThreshold R2 / γ_bar :=
    div_nonneg (mul_nonneg hm.le (snrThreshold_nonneg hR2)) hγ_bar.le
  have hlt' : m * snrThreshold R1 / γ_bar < m * snrThreshold R2 / γ_bar :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (strictMono_snrThreshold hlt) hm) hγ_bar
  rw [linkOutageProb_eq_regularizedGamma hm, linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.strictMonoOn_regularizedGamma hm h1 h2 hlt'

/-- For fixed `m > 0` and `γ_th > 0`, the single-link outage probability is strictly decreasing
in the average link SNR `γ_bar ∈ Set.Ioi 0`. -/
theorem strictAntiOn_linkOutageProb_snr {m γ_th : ℝ} (hm : 0 < m) (hγ_th : 0 < γ_th) :
    StrictAntiOn (fun γ_bar : ℝ ↦ linkOutageProb m γ_bar γ_th) (Set.Ioi 0) := by
  intro γ1 hγ1 γ2 hγ2 hlt
  dsimp only
  have hnum : 0 < m * γ_th := mul_pos hm hγ_th
  have h1 : 0 ≤ m * γ_th / γ1 := div_nonneg hnum.le (Set.mem_Ioi.1 hγ1).le
  have h2 : 0 ≤ m * γ_th / γ2 := div_nonneg hnum.le (Set.mem_Ioi.1 hγ2).le
  have hlt' : m * γ_th / γ2 < m * γ_th / γ1 :=
    div_lt_div_of_pos_left hnum (Set.mem_Ioi.1 hγ1) hlt
  rw [linkOutageProb_eq_regularizedGamma hm, linkOutageProb_eq_regularizedGamma hm]
  exact TauCeti.strictMonoOn_regularizedGamma hm h2 h1 hlt'

/-- Channel-hardening monotonicity in integer fading order: for `1 ≤ k`, `γ_bar > 0`,
`γ_th > 0`, and `Real.exp 1 * (γ_th / γ_bar) ≤ 1`, increasing the fading shape parameter from
`k` to `k + 1` strictly decreases the single-link outage probability. -/
theorem linkOutageProb_nat_succ_lt {k : ℕ} (hk : 1 ≤ k) {γ_bar γ_th : ℝ}
    (hγ_bar : 0 < γ_bar) (hγ_th : 0 < γ_th) (hle : Real.exp 1 * (γ_th / γ_bar) ≤ 1) :
    linkOutageProb (k + 1 : ℕ) γ_bar γ_th < linkOutageProb k γ_bar γ_th := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  rw [linkOutageProb_eq_regularizedGamma hk1_pos, linkOutageProb_eq_regularizedGamma hk_pos,
    mul_div_assoc, mul_div_assoc]
  exact Real.strictAntiOn_regularizedGamma_nat_mul (div_pos hγ_th hγ_bar) hle hk
    (Set.mem_Ici.2 (Nat.le_add_left 1 k)) (Nat.lt_succ_self k)

end Papers.arxiv_2406_08781

end
