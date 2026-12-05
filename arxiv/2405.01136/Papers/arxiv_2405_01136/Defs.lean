module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Yanshi
   Sun, Ibrahim Hemadeh, Yingming Tsai, Arman Shojaeifard, Lajos Hanzo, "Achievable Rate
   Analysis of Intelligent Omni-Surface Assisted NOMA Holographic MIMO Systems",
   arXiv:2405.01136 (v1), https://arxiv.org/abs/2405.01136, DOI:
   https://doi.org/10.1109/TVT.2023.3346791. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Channel Model, and NOMA/OMA Rate Definitions (`arXiv:2405.01136v1`, Sections II–III)

Formalizes the intelligent omni-surface (IOS) assisted holographic MIMO (HMIMO) system model,
near-field feed-to-IOS and far-field Nakagami-`m` IOS-to-UE channel models, phase-shift alignment
optimality, non-orthogonal multiple access (NOMA) and orthogonal multiple access (OMA) signal and
achievable rate expressions under transceiver hardware impairments (HWIs), and the moment-matching
cumulant and ergodic rate lower-bound functionals from Sections II and III of `arXiv:2405.01136v1`.

## Main declarations

* `Papers.arxiv_2405_01136.iosElementCount`, `Papers.arxiv_2405_01136.iosCoefficient`,
  `Papers.arxiv_2405_01136.norm_iosCoefficient`,
  `Papers.arxiv_2405_01136.normSq_iosCoefficient_add_eq_one`: IOS element array count
  `N = N_x * N_y`, reflection/refraction complex coefficient `ζ_{i,n} = β_i e^{j θ_{i,n}}`, and
  energy-splitting conservation `|ζ_{1,n}|^2 + |ζ_{2,n}|^2 = 1` under `β₁^2 + β₂^2 = 1`.
* `Papers.arxiv_2405_01136.feedToElementDistance`, `Papers.arxiv_2405_01136.elementRegion`,
  `Papers.arxiv_2405_01136.apertureRegion`, `Papers.arxiv_2405_01136.feedPowerDensity`,
  `Papers.arxiv_2405_01136.impingingEnergy`, `Papers.arxiv_2405_01136.feedToElementChannel`:
  Euclidean distance `d_n`, element region `𝓓_n`, full aperture region `𝓓`, radiation power
  density `ω(x, y)`, impinging energy `γ_n = ∬_{𝓓_n} ω(x, y) dx dy`, and near-field link `g_n`.
* `Papers.arxiv_2405_01136.elementToUserChannel`,
  `Papers.arxiv_2405_01136.nakagamiPDFReal_unit_eq_source`: far-field IOS-to-UE channel link
  `h_{i,n}` and identification of `TauCeti.Probability.nakagamiPDFReal m 1` with the source
  Nakagami-`m` density `f_i(x) = 2 m^m / Γ(m) * x^{2m - 1} e^{-m x^2}`.
* `Papers.arxiv_2405_01136.rawEquivalentChannel`,
  `Papers.arxiv_2405_01136.optimalPhaseShift`,
  `Papers.arxiv_2405_01136.equivalentChannel`,
  `Papers.arxiv_2405_01136.rawEquivalentChannel_optimalPhaseShift`,
  `Papers.arxiv_2405_01136.norm_rawEquivalentChannel_le_equivalentChannel`: complex equivalent
  channel before phase alignment, optimal phase shift `θ_{i,n} = (2π / λ) d_n - ψ_{i,n}`, aligned
  real channel gain `h_i`, and proof that `optimalPhaseShift` achieves the global maximum of
  `|h_i|` over all phase configurations.
* `Papers.arxiv_2405_01136.superpositionSignal`,
  `Papers.arxiv_2405_01136.nomaReceivedSignalUE1`,
  `Papers.arxiv_2405_01136.nomaReceivedSignalUE2`,
  `Papers.arxiv_2405_01136.hwi_distortion_power_add`,
  `Papers.arxiv_2405_01136.nomaRateUE1`, `Papers.arxiv_2405_01136.nomaRateUE2`,
  `Papers.arxiv_2405_01136.omaRateUE1`, `Papers.arxiv_2405_01136.omaRateUE2`: NOMA transmit
  and received signals with BS/UE hardware impairments and NOMA/OMA achievable rates.
* `Papers.arxiv_2405_01136.nomaRateUE1Inv`, `Papers.arxiv_2405_01136.nomaRateUE2Inv`,
  `Papers.arxiv_2405_01136.nomaRateUE1_eq_nomaRateUE1Inv`,
  `Papers.arxiv_2405_01136.nomaRateUE2_eq_nomaRateUE2Inv`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE1`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE2`,
  `Papers.arxiv_2405_01136.geometricMeanRate`: reciprocal-channel rate representations, Jensen
  ergodic rate lower-bound functionals, and geometric-mean rate `R_GM = √(R₁ R₂)`.
* `Papers.arxiv_2405_01136.nakagamiRawMoment1`, `Papers.arxiv_2405_01136.nakagamiRawMoment2`,
  `Papers.arxiv_2405_01136.nakagamiRawMoment3`, `Papers.arxiv_2405_01136.nakagamiRawMoment4`,
  `Papers.arxiv_2405_01136.nakagamiCumulant1`, `Papers.arxiv_2405_01136.nakagamiCumulant2`,
  `Papers.arxiv_2405_01136.nakagamiCumulant3`, `Papers.arxiv_2405_01136.nakagamiCumulant4`,
  `Papers.arxiv_2405_01136.gammaPowerSum1`, `Papers.arxiv_2405_01136.gammaPowerSum2`,
  `Papers.arxiv_2405_01136.gammaPowerSum3`, `Papers.arxiv_2405_01136.gammaPowerSum4`,
  `Papers.arxiv_2405_01136.apertureIntegralA1`, `Papers.arxiv_2405_01136.apertureIntegralA2`,
  `Papers.arxiv_2405_01136.apertureIntegralA3`, `Papers.arxiv_2405_01136.apertureIntegralA4`,
  `Papers.arxiv_2405_01136.channelSecondMomentPoly`,
  `Papers.arxiv_2405_01136.channelFourthMomentPoly`,
  `Papers.arxiv_2405_01136.etaFactor`,
  `Papers.arxiv_2405_01136.rateLowerBoundUE1`,
  `Papers.arxiv_2405_01136.rateLowerBoundUE2`: Nakagami-`m` raw moments `μ_{i,1}..μ_{i,4}` and
  cumulants `ι_{i,1}..ι_{i,4}`, discrete power sums `S_1..S_4`, continuous aperture integrals
  `A_1..A_4`, polynomial moment expressions, moment-matched noise factor `η_i`, and closed-form
  ergodic rate lower bounds `\overline{R}_1` and `\overline{R}_2`.

## Source correspondence

* `TAMS.tex` (`\label{System_Model}` and
  `\label{Performance_Analysis}`):
  - `\label{System_Model_1}` (`TAMS.tex:108-111`): `iosElementCount`, `iosCoefficient`,
    `norm_iosCoefficient`, `normSq_iosCoefficient_add_eq_one`.
  - `\label{Channel_Model_1}` (`TAMS.tex:122-124`): `feedToElementDistance`.
  - `\label{Channel_Model_2}` (`TAMS.tex:126-130`): `elementRegion`, `apertureRegion`,
    `feedPowerDensity`, `impingingEnergy`.
  - `\label{Channel_Model_3}` (`TAMS.tex:132-136`): `feedToElementChannel`.
  - `\label{Channel_Model_4}` (`TAMS.tex:140-144`): `elementToUserChannel`,
    `nakagamiPDFReal_unit_eq_source`.
  - `\label{Channel_Model_8}` (`TAMS.tex:146-151`): `rawEquivalentChannel`, `optimalPhaseShift`,
    `equivalentChannel`, `rawEquivalentChannel_optimalPhaseShift`,
    `norm_rawEquivalentChannel_le_equivalentChannel`.
  - `\label{NOMA_Design_1}` (`TAMS.tex:157-170`) and `\label{NOMA_Design_2}`
    (`TAMS.tex:172-184`): `superpositionSignal`, `nomaReceivedSignalUE1`,
    `nomaReceivedSignalUE2`, `hwi_distortion_power_add`.
  - `TAMS.tex:187-194`: `nomaRateUE1`, `nomaRateUE2`, `omaRateUE1`, `omaRateUE2`.
  - `\label{NOMA_Design_3}` (`TAMS.tex:204-214`) and `\label{NOMA_Design_4}`
    (`TAMS.tex:216-225`): `nomaRateUE1Inv`, `nomaRateUE2Inv`, `nomaRateUE1_eq_nomaRateUE1Inv`,
    `nomaRateUE2_eq_nomaRateUE2Inv`.
  - `\label{NOMA_Design_5}` (`TAMS.tex:227-233`) and `\label{NOMA_Design_6}`
    (`TAMS.tex:235-239`): `ergodicRateLowerBoundUE1`, `ergodicRateLowerBoundUE2`.
  - `\label{lemma_1}`, `\label{NOMA_Design_8}` (`TAMS.tex:242-279`):
    `nakagamiRawMoment1`..`nakagamiRawMoment4`, `gammaPowerSum1`..`gammaPowerSum4`,
    `apertureIntegralA1`..`apertureIntegralA4`, `channelSecondMomentPoly`,
    `channelFourthMomentPoly`.
  - `\label{NOMA_Design_14_1}`, `\label{NOMA_Design_15}`
    (`TAMS.tex:296-315`): `nakagamiCumulant1`..`nakagamiCumulant4`, `etaFactor`,
    `rateLowerBoundUE1`, `rateLowerBoundUE2`.
  - `TAMS.tex:461`: `geometricMeanRate`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01136

open Complex MeasureTheory Real Set TauCeti.Probability

/-! ### Section II.A: Intelligent Omni-Surface (IOS) Energy-Splitting Model -/

/-- Total number of IOS elements `N = N_x * N_y` in a uniform rectangular planar array with `N_x`
and `N_y` elements along the `x` and `y` axes. -/
def iosElementCount (Nx Ny : ℕ) : ℕ := Nx * Ny

theorem iosElementCount_def (Nx Ny : ℕ) : iosElementCount Nx Ny = Nx * Ny := by rfl

@[simp]
theorem iosElementCount_apply (Nx Ny : ℕ) : iosElementCount Nx Ny = Nx * Ny := by rfl

/-- Complex reflection (`i = 1`) or refraction (`i = 2`) coefficient `ζ_{i,n} = β_i e^{j θ_{i,n}}`
of the `n`-th IOS element under the uniform amplitude energy-splitting protocol. -/
def iosCoefficient (β θ : ℝ) : ℂ :=
  (β : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem iosCoefficient_def (β θ : ℝ) :
    iosCoefficient β θ = (β : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- For non-negative amplitude splitting factor `β ≥ 0`, the complex modulus of
`iosCoefficient β θ` is `β`. -/
@[simp]
theorem norm_iosCoefficient {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    ‖iosCoefficient β θ‖ = β := by
  rw [iosCoefficient_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Squared modulus `Complex.normSq (iosCoefficient β θ) = β ^ 2`. -/
@[simp]
theorem normSq_iosCoefficient (β θ : ℝ) :
    Complex.normSq (iosCoefficient β θ) = β ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, iosCoefficient_def, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

/-- Energy-splitting conservation law: when the reflection and refraction amplitude factors satisfy
`β₁ ^ 2 + β₂ ^ 2 = 1`, the sum of reflected and refracted squared moduli on each IOS element equals
`1` for any phase shifts `θ₁, θ₂`. -/
theorem normSq_iosCoefficient_add_eq_one {β₁ β₂ : ℝ} (hβ : β₁ ^ 2 + β₂ ^ 2 = 1) (θ₁ θ₂ : ℝ) :
    Complex.normSq (iosCoefficient β₁ θ₁) + Complex.normSq (iosCoefficient β₂ θ₂) = 1 := by
  rw [normSq_iosCoefficient, normSq_iosCoefficient, hβ]

/-! ### Section II.B: Near-Field Feed-to-IOS and Far-Field Nakagami-`m` Channel Model -/

/-- Euclidean distance `d_n = √(x_n^2 + y_n^2 + d_0^2)` between the feed at `(0, 0, -d_0)` and the
center `(x_n, y_n, 0)` of the `n`-th IOS element. -/
def feedToElementDistance (xn yn d0 : ℝ) : ℝ :=
  √(xn ^ 2 + yn ^ 2 + d0 ^ 2)

theorem feedToElementDistance_def (xn yn d0 : ℝ) :
    feedToElementDistance xn yn d0 = √(xn ^ 2 + yn ^ 2 + d0 ^ 2) := by rfl

@[simp]
theorem feedToElementDistance_nonneg (xn yn d0 : ℝ) :
    0 ≤ feedToElementDistance xn yn d0 :=
  Real.sqrt_nonneg _

/-- Strict positivity of the feed-to-element distance `d_n` when `d_0 > 0`. -/
theorem feedToElementDistance_pos (xn yn : ℝ) {d0 : ℝ} (hd0 : 0 < d0) :
    0 < feedToElementDistance xn yn d0 := by
  rw [feedToElementDistance_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Rectangular planar region
`𝓓_n = [x_n - δ_x / 2, x_n + δ_x / 2] × [y_n - δ_y / 2, y_n + δ_y / 2]` occupied by the `n`-th
IOS element. -/
def elementRegion (xn yn δx δy : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (xn - δx / 2) (xn + δx / 2) ×ˢ Set.Icc (yn - δy / 2) (yn + δy / 2)

theorem elementRegion_def (xn yn δx δy : ℝ) :
    elementRegion xn yn δx δy =
      Set.Icc (xn - δx / 2) (xn + δx / 2) ×ˢ Set.Icc (yn - δy / 2) (yn + δy / 2) := by rfl

@[simp]
theorem mem_elementRegion_iff {xn yn δx δy : ℝ} {p : ℝ × ℝ} :
    p ∈ elementRegion xn yn δx δy ↔
      (xn - δx / 2 ≤ p.1 ∧ p.1 ≤ xn + δx / 2) ∧
        (yn - δy / 2 ≤ p.2 ∧ p.2 ≤ yn + δy / 2) :=
  Set.mem_prod

/-- Total rectangular planar aperture region
`𝓓 = [-N_x δ_x / 2, N_x δ_x / 2] × [-N_y δ_y / 2, N_y δ_y / 2]` spanned by all `N = N_x * N_y`
compactly placed IOS elements. -/
def apertureRegion (Nx Ny : ℕ) (δx δy : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-(Nx : ℝ) * δx / 2) ((Nx : ℝ) * δx / 2) ×ˢ
    Set.Icc (-(Ny : ℝ) * δy / 2) ((Ny : ℝ) * δy / 2)

theorem apertureRegion_def (Nx Ny : ℕ) (δx δy : ℝ) :
    apertureRegion Nx Ny δx δy =
      Set.Icc (-(Nx : ℝ) * δx / 2) ((Nx : ℝ) * δx / 2) ×ˢ
        Set.Icc (-(Ny : ℝ) * δy / 2) ((Ny : ℝ) * δy / 2) := by rfl

/-- Near-field radiation power density
`ω(x, y) = ((α + 1) d_0^{α + 1} / (2π)) (d_0^2 + x^2 + y^2)^{-(α + 3) / 2}` of a feed with gain
`2(α + 1)` at distance `d_0` from the IOS plane. -/
def feedPowerDensity (α d0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  (α + 1) * d0 ^ (α + 1) / (2 * Real.pi) * (d0 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(α + 3) / 2)

theorem feedPowerDensity_def (α d0 : ℝ) (p : ℝ × ℝ) :
    feedPowerDensity α d0 p =
      (α + 1) * d0 ^ (α + 1) / (2 * Real.pi) *
        (d0 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(α + 3) / 2) := by rfl

/-- Strict positivity of `feedPowerDensity α d0 p` for `α > -1` and `d0 > 0`. -/
theorem feedPowerDensity_pos {α d0 : ℝ} (hα : -1 < α) (hd0 : 0 < d0) (p : ℝ × ℝ) :
    0 < feedPowerDensity α d0 p := by
  rw [feedPowerDensity_def]
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < d0 ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  positivity

/-- Non-negativity of `feedPowerDensity α d0 p` for `α ≥ -1` and `d0 ≥ 0`. -/
theorem feedPowerDensity_nonneg {α d0 : ℝ} (hα : -1 ≤ α) (hd0 : 0 ≤ d0) (p : ℝ × ℝ) :
    0 ≤ feedPowerDensity α d0 p := by
  rw [feedPowerDensity_def]
  have h1 : 0 ≤ α + 1 := by linarith
  have h2 : 0 ≤ d0 ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  positivity

/-- Energy `γ_n = ∬_{𝓓_n} ω(x, y) dx dy` impinging on the `n`-th IOS element from the feed. -/
def impingingEnergy (α d0 xn yn δx δy : ℝ) : ℝ :=
  ∫ p in elementRegion xn yn δx δy, feedPowerDensity α d0 p

theorem impingingEnergy_def (α d0 xn yn δx δy : ℝ) :
    impingingEnergy α d0 xn yn δx δy =
      ∫ p in elementRegion xn yn δx δy, feedPowerDensity α d0 p := by rfl

/-- Non-negativity of the impinging energy `γ_n` for `α ≥ -1` and `d0 ≥ 0`. -/
theorem impingingEnergy_nonneg {α d0 : ℝ} (hα : -1 ≤ α) (hd0 : 0 ≤ d0) (xn yn δx δy : ℝ) :
    0 ≤ impingingEnergy α d0 xn yn δx δy :=
  integral_nonneg (fun p ↦ feedPowerDensity_nonneg hα hd0 p)

/-- Near-field complex channel coefficient
`g_n = √γ_n e^{-j (2π / λ) √(x_n^2 + y_n^2 + d_0^2)}` spanning from the feed to the `n`-th IOS
element. -/
def feedToElementChannel (γn lam xn yn d0 : ℝ) : ℂ :=
  (√γn : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * feedToElementDistance xn yn d0 : ℝ) : ℂ))

theorem feedToElementChannel_def (γn lam xn yn d0 : ℝ) :
    feedToElementChannel γn lam xn yn d0 =
      (√γn : ℂ) *
        Complex.exp
          (-Complex.I * ((2 * Real.pi / lam * feedToElementDistance xn yn d0 : ℝ) : ℂ)) := by rfl

@[simp]
theorem norm_feedToElementChannel (γn lam xn yn d0 : ℝ) :
    ‖feedToElementChannel γn lam xn yn d0‖ = √γn := by
  rw [feedToElementChannel_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg γn)]
  have hexp :
      -Complex.I * ((2 * Real.pi / lam * feedToElementDistance xn yn d0 : ℝ) : ℂ) =
        (-(2 * Real.pi / lam * feedToElementDistance xn yn d0) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Far-field complex channel coefficient `h_{i,n} = √ϱ_i q_{i,n} e^{j ψ_{i,n}}` spanning from
the `n`-th IOS element to UE-`i`, with large-scale fading `ϱ_i`, Nakagami-`m_i` fading amplitude
`q_{i,n}`, and phase shift `ψ_{i,n}`. -/
def elementToUserChannel (ϱi qin ψin : ℝ) : ℂ :=
  ((√ϱi * qin : ℝ) : ℂ) * Complex.exp (Complex.I * (ψin : ℂ))

theorem elementToUserChannel_def (ϱi qin ψin : ℝ) :
    elementToUserChannel ϱi qin ψin =
      ((√ϱi * qin : ℝ) : ℂ) * Complex.exp (Complex.I * (ψin : ℂ)) := by rfl

@[simp]
theorem norm_elementToUserChannel {qin : ℝ} (hq : 0 ≤ qin) (ϱi ψin : ℝ) :
    ‖elementToUserChannel ϱi qin ψin‖ = √ϱi * qin := by
  rw [elementToUserChannel_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg ϱi) hq),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The canonical Nakagami probability density `TauCeti.Probability.nakagamiPDFReal m 1 x` with unit
spread parameter `Ω = 1` agrees on `x > 0` (`m > 0`) with the source paper's Nakagami-`m` fading
density `f_i(x) = (2 m^m / Γ(m)) x^{2m - 1} e^{-m x^2}`. -/
theorem nakagamiPDFReal_unit_eq_source {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    nakagamiPDFReal m 1 x =
      2 * m ^ m / Real.Gamma m * x ^ (2 * m - 1) * Real.exp (-m * x ^ 2) := by
  rw [nakagamiPDFReal_of_pos hm zero_lt_one hx, div_one, neg_mul]

/-! ### Section II.B.3: Equivalent Channel and Phase-Alignment Optimality -/

/-- Unaligned complex equivalent channel
`h_i = ∑_{n=1}^N g_n ζ_{i,n} h_{i,n}` spanning from the feed to UE-`i` across `N` IOS elements. -/
def rawEquivalentChannel {N : ℕ} (ϱi βi lam d0 : ℝ) (x y γ θi qi ψi : Fin N → ℝ) : ℂ :=
  ∑ n : Fin N,
    feedToElementChannel (γ n) lam (x n) (y n) d0 *
      iosCoefficient βi (θi n) *
      elementToUserChannel ϱi (qi n) (ψi n)

theorem rawEquivalentChannel_def {N : ℕ} (ϱi βi lam d0 : ℝ) (x y γ θi qi ψi : Fin N → ℝ) :
    rawEquivalentChannel ϱi βi lam d0 x y γ θi qi ψi =
      ∑ n : Fin N,
        feedToElementChannel (γ n) lam (x n) (y n) d0 *
          iosCoefficient βi (θi n) *
          elementToUserChannel ϱi (qi n) (ψi n) := by rfl

/-- Optimal phase shift configuration
`θ_{i,n} = (2π / λ) √(x_n^2 + y_n^2 + d_0^2) - ψ_{i,n}` that co-phases the `n`-th IOS element path
between the feed and UE-`i`. -/
def optimalPhaseShift (lam xn yn d0 ψin : ℝ) : ℝ :=
  2 * Real.pi / lam * feedToElementDistance xn yn d0 - ψin

theorem optimalPhaseShift_def (lam xn yn d0 ψin : ℝ) :
    optimalPhaseShift lam xn yn d0 ψin =
      2 * Real.pi / lam * feedToElementDistance xn yn d0 - ψin := by rfl

/-- Co-phased real equivalent channel gain
`h_i = √ϱ_i β_i ∑_{n=1}^N √γ_n q_{i,n}` between the feed and UE-`i`. -/
def equivalentChannel {N : ℕ} (ϱi βi : ℝ) (γ qi : Fin N → ℝ) : ℝ :=
  √ϱi * βi * ∑ n : Fin N, √(γ n) * qi n

theorem equivalentChannel_def {N : ℕ} (ϱi βi : ℝ) (γ qi : Fin N → ℝ) :
    equivalentChannel ϱi βi γ qi = √ϱi * βi * ∑ n : Fin N, √(γ n) * qi n := by rfl

/-- Non-negativity of the aligned equivalent channel `h_i` for non-negative `β_i` and `q_{i,n}`. -/
theorem equivalentChannel_nonneg {N : ℕ} {βi : ℝ} (hβ : 0 ≤ βi) (ϱi : ℝ)
    (γ : Fin N → ℝ) {qi : Fin N → ℝ} (hq : ∀ n, 0 ≤ qi n) :
    0 ≤ equivalentChannel ϱi βi γ qi := by
  rw [equivalentChannel_def]
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ) ?_
  exact Finset.sum_nonneg (fun n _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hq n))

/-- Under the co-phasing configuration `θ_i n = optimalPhaseShift lam (x n) (y n) d0 (ψ_i n)`, the
complex equivalent channel `rawEquivalentChannel` simplifies to the positive real channel gain
`equivalentChannel ϱi βi γ qi`. -/
theorem rawEquivalentChannel_optimalPhaseShift {N : ℕ} (ϱi βi lam d0 : ℝ)
    (x y γ qi ψi : Fin N → ℝ) :
    rawEquivalentChannel ϱi βi lam d0 x y γ
        (fun n ↦ optimalPhaseShift lam (x n) (y n) d0 (ψi n)) qi ψi =
      (equivalentChannel ϱi βi γ qi : ℂ) := by
  rw [rawEquivalentChannel_def, equivalentChannel_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [feedToElementChannel_def, iosCoefficient_def, elementToUserChannel_def,
    optimalPhaseShift_def]
  let φ : ℝ := 2 * Real.pi / lam * feedToElementDistance (x n) (y n) d0
  have hexp :
      Complex.exp (-Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * ((φ - ψi n : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ψi n : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero :
        -Complex.I * (φ : ℂ) + Complex.I * ((φ - ψi n : ℝ) : ℂ) +
          Complex.I * (ψi n : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  calc
    (√(γ n) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        ((βi : ℂ) * Complex.exp (Complex.I * ((φ - ψi n : ℝ) : ℂ))) *
        (((√ϱi * qi n : ℝ) : ℂ) * Complex.exp (Complex.I * (ψi n : ℂ)))
      = ((√ϱi : ℂ) * (βi : ℂ) * ((√(γ n) : ℂ) * (qi n : ℂ))) *
          (Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * ((φ - ψi n : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (ψi n : ℂ))) := by
        push_cast
        ring
    _ = (√ϱi : ℂ) * (βi : ℂ) * ((√(γ n) : ℂ) * (qi n : ℂ)) := by
        rw [hexp, mul_one]

/-- Phase-alignment optimality: for any IOS phase configuration `θ_i : Fin N → ℝ` (with `β_i ≥ 0`
and `q_{i,n} ≥ 0`), the magnitude of `rawEquivalentChannel` is bounded above by the co-phased
channel gain `equivalentChannel ϱi βi γ qi`. -/
theorem norm_rawEquivalentChannel_le_equivalentChannel {N : ℕ} {βi : ℝ} (hβ : 0 ≤ βi)
    (ϱi lam d0 : ℝ) (x y γ θi : Fin N → ℝ) {qi : Fin N → ℝ} (hq : ∀ n, 0 ≤ qi n)
    (ψi : Fin N → ℝ) :
    ‖rawEquivalentChannel ϱi βi lam d0 x y γ θi qi ψi‖ ≤ equivalentChannel ϱi βi γ qi := by
  rw [rawEquivalentChannel_def, equivalentChannel_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun n _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_feedToElementChannel, norm_iosCoefficient hβ,
    norm_elementToUserChannel (hq n)]
  ring_nf
  rfl

/-! ### Section II.C: NOMA and OMA Signal and Achievable Rate Model under Hardware Impairments -/

/-- Superposition-coded downlink transmit signal `s = √κ₁ s₁ + √κ₂ s₂` at the BS feed. -/
def superpositionSignal (κ1 κ2 : ℝ) (s1 s2 : ℂ) : ℂ :=
  (√κ1 : ℂ) * s1 + (√κ2 : ℂ) * s2

theorem superpositionSignal_def (κ1 κ2 : ℝ) (s1 s2 : ℂ) :
    superpositionSignal κ1 κ2 s1 s2 = (√κ1 : ℂ) * s1 + (√κ2 : ℂ) * s2 := by rfl

/-- Composite signal `y₁` received by UE-1 (reflecting region) under transmit power `ρ`, power
allocation coefficients `κ₁, κ₂`, hardware quality factors `ε_{u^{(1)}}, ε_v`, BS/UE-1 HWI
distortion symbols `v₁, v₂, u₁^{(1)}, u₂^{(1)}`, channel gain `h₁`, and additive noise `w₁`
(Eq. (6)). -/
def nomaReceivedSignalUE1 (ρ κ1 κ2 εu1 εv h1 : ℝ) (s1 s2 v1 v2 u11 u12 w1 : ℂ) : ℂ :=
  ((√(ρ * κ1 * εu1 * εv) * h1 : ℝ) : ℂ) * s1 +
    ((√(ρ * κ1 * εu1 * (1 - εv)) * h1 : ℝ) : ℂ) * v1 +
    ((√(ρ * κ1 * (1 - εu1)) * h1 : ℝ) : ℂ) * u11 +
    ((√(ρ * κ2 * εu1 * εv) * h1 : ℝ) : ℂ) * s2 +
    ((√(ρ * κ2 * εu1 * (1 - εv)) * h1 : ℝ) : ℂ) * v2 +
    ((√(ρ * κ2 * (1 - εu1)) * h1 : ℝ) : ℂ) * u12 +
    w1

theorem nomaReceivedSignalUE1_def (ρ κ1 κ2 εu1 εv h1 : ℝ) (s1 s2 v1 v2 u11 u12 w1 : ℂ) :
    nomaReceivedSignalUE1 ρ κ1 κ2 εu1 εv h1 s1 s2 v1 v2 u11 u12 w1 =
      ((√(ρ * κ1 * εu1 * εv) * h1 : ℝ) : ℂ) * s1 +
        ((√(ρ * κ1 * εu1 * (1 - εv)) * h1 : ℝ) : ℂ) * v1 +
        ((√(ρ * κ1 * (1 - εu1)) * h1 : ℝ) : ℂ) * u11 +
        ((√(ρ * κ2 * εu1 * εv) * h1 : ℝ) : ℂ) * s2 +
        ((√(ρ * κ2 * εu1 * (1 - εv)) * h1 : ℝ) : ℂ) * v2 +
        ((√(ρ * κ2 * (1 - εu1)) * h1 : ℝ) : ℂ) * u12 +
        w1 := by rfl

/-- Composite signal `y₂` received by UE-2 (refracting region) under transmit power `ρ`, power
allocation coefficients `κ₁, κ₂`, hardware quality factors `ε_{u^{(2)}}, ε_v`, BS/UE-2 HWI
distortion symbols `v₁, v₂, u₁^{(2)}, u₂^{(2)}`, channel gain `h₂`, and additive noise `w₂`
(Eq. (7)). -/
def nomaReceivedSignalUE2 (ρ κ1 κ2 εu2 εv h2 : ℝ) (s1 s2 v1 v2 u21 u22 w2 : ℂ) : ℂ :=
  ((√(ρ * κ1 * εu2 * εv) * h2 : ℝ) : ℂ) * s1 +
    ((√(ρ * κ1 * εu2 * (1 - εv)) * h2 : ℝ) : ℂ) * v1 +
    ((√(ρ * κ1 * (1 - εu2)) * h2 : ℝ) : ℂ) * u21 +
    ((√(ρ * κ2 * εu2 * εv) * h2 : ℝ) : ℂ) * s2 +
    ((√(ρ * κ2 * εu2 * (1 - εv)) * h2 : ℝ) : ℂ) * v2 +
    ((√(ρ * κ2 * (1 - εu2)) * h2 : ℝ) : ℂ) * u22 +
    w2

theorem nomaReceivedSignalUE2_def (ρ κ1 κ2 εu2 εv h2 : ℝ) (s1 s2 v1 v2 u21 u22 w2 : ℂ) :
    nomaReceivedSignalUE2 ρ κ1 κ2 εu2 εv h2 s1 s2 v1 v2 u21 u22 w2 =
      ((√(ρ * κ1 * εu2 * εv) * h2 : ℝ) : ℂ) * s1 +
        ((√(ρ * κ1 * εu2 * (1 - εv)) * h2 : ℝ) : ℂ) * v1 +
        ((√(ρ * κ1 * (1 - εu2)) * h2 : ℝ) : ℂ) * u21 +
        ((√(ρ * κ2 * εu2 * εv) * h2 : ℝ) : ℂ) * s2 +
        ((√(ρ * κ2 * εu2 * (1 - εv)) * h2 : ℝ) : ℂ) * v2 +
        ((√(ρ * κ2 * (1 - εu2)) * h2 : ℝ) : ℂ) * u22 +
        w2 := by rfl

/-- Combined BS and UE hardware impairment variance identity on symbol `s_k`: for `0 ≤ ε_u ≤ 1` and
`0 ≤ ε_v ≤ 1`, the sum of BS HWI distortion power `ρ κ_k ε_u (1 - ε_v) |h|^2` and UE HWI
distortion power `ρ κ_k (1 - ε_u) |h|^2` equals `ρ κ_k (1 - ε_u ε_v) |h|^2`. -/
theorem hwi_distortion_power_add (ρ κk εu εv hSq : ℝ) :
    ρ * κk * εu * (1 - εv) * hSq + ρ * κk * (1 - εu) * hSq =
      ρ * κk * (1 - εu * εv) * hSq := by
  ring

/-- Achievable rate `R₁` of UE-1 under NOMA with successive interference cancellation (SIC):
`R₁ = log₂(1 + (ρ κ₁ ε_{u^{(1)}} ε_v |h₁|^2) / (ρ κ₁ (1 - ε_{u^{(1)}} ε_v) |h₁|^2 +
ρ κ₂ (1 - ε_{u^{(2)}} ε_v) |h₁|^2 + σ_{w₁}^2))` (`TAMS.tex:187-189`). -/
def nomaRateUE1 (ρ κ1 κ2 εu1 εu2 εv σw1Sq h1 : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * κ1 * εu1 * εv * h1 ^ 2) /
        (ρ * κ1 * (1 - εu1 * εv) * h1 ^ 2 +
          ρ * κ2 * (1 - εu2 * εv) * h1 ^ 2 + σw1Sq))

theorem nomaRateUE1_def (ρ κ1 κ2 εu1 εu2 εv σw1Sq h1 : ℝ) :
    nomaRateUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq h1 =
      Real.logb 2
        (1 +
          (ρ * κ1 * εu1 * εv * h1 ^ 2) /
            (ρ * κ1 * (1 - εu1 * εv) * h1 ^ 2 +
              ρ * κ2 * (1 - εu2 * εv) * h1 ^ 2 + σw1Sq)) := by rfl

/-- Achievable rate `R₂` of UE-2 under NOMA decoding `s₂` while treating `s₁` as interference:
`R₂ = log₂(1 + (ρ κ₂ ε_{u^{(2)}} ε_v |h₂|^2) / (ρ κ₂ (1 - ε_{u^{(2)}} ε_v) |h₂|^2 +
ρ κ₁ |h₂|^2 + σ_{w₂}^2))` (`TAMS.tex:189-190`). -/
def nomaRateUE2 (ρ κ1 κ2 εu2 εv σw2Sq h2 : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * κ2 * εu2 * εv * h2 ^ 2) /
        (ρ * κ2 * (1 - εu2 * εv) * h2 ^ 2 + ρ * κ1 * h2 ^ 2 + σw2Sq))

theorem nomaRateUE2_def (ρ κ1 κ2 εu2 εv σw2Sq h2 : ℝ) :
    nomaRateUE2 ρ κ1 κ2 εu2 εv σw2Sq h2 =
      Real.logb 2
        (1 +
          (ρ * κ2 * εu2 * εv * h2 ^ 2) /
            (ρ * κ2 * (1 - εu2 * εv) * h2 ^ 2 + ρ * κ1 * h2 ^ 2 + σw2Sq)) := by rfl

/-- Achievable rate `R_i'` of UE-`i` in the orthogonal multiple access (OMA) benchmark with
orthogonal time/frequency resource allocation ratio `κ_i'`:
`R_i' = κ_i' log₂(1 + (ρ ε_{u^{(i)}} ε_v |h_i|^2) / (ρ (1 - ε_{u^{(i)}} ε_v) |h_i|^2 + σ_{w_i}^2))`
(`TAMS.tex:192-194`). -/
def omaRate (ρ κiPrime εui εv σwiSq hi : ℝ) : ℝ :=
  κiPrime *
    Real.logb 2
      (1 + (ρ * εui * εv * hi ^ 2) / (ρ * (1 - εui * εv) * hi ^ 2 + σwiSq))

theorem omaRate_def (ρ κiPrime εui εv σwiSq hi : ℝ) :
    omaRate ρ κiPrime εui εv σwiSq hi =
      κiPrime *
        Real.logb 2
          (1 + (ρ * εui * εv * hi ^ 2) / (ρ * (1 - εui * εv) * hi ^ 2 + σwiSq)) := by rfl

/-- OMA achievable rate `R₁'` for UE-1 (`TAMS.tex:192-193`). -/
abbrev omaRateUE1 (ρ κ1Prime εu1 εv σw1Sq h1 : ℝ) : ℝ :=
  omaRate ρ κ1Prime εu1 εv σw1Sq h1

/-- OMA achievable rate `R₂'` for UE-2 (`TAMS.tex:193-194`). -/
abbrev omaRateUE2 (ρ κ2Prime εu2 εv σw2Sq h2 : ℝ) : ℝ :=
  omaRate ρ κ2Prime εu2 εv σw2Sq h2

/-! ### Section III: Reciprocal-Channel Rate Functional and Moment-Matching Definitions -/

/-- Reciprocal-channel representation of UE-1's NOMA achievable rate as a function of
`z = 1 / |h₁|^2`:
`log₂(1 + (ρ κ₁ ε_{u^{(1)}} ε_v) / (ρ (1 - κ₁ ε_{u^{(1)}} ε_v - κ₂ ε_{u^{(2)}} ε_v) + σ_{w₁}^2 z))`
(Eq., `TAMS.tex:210-213`). -/
def nomaRateUE1Inv (ρ κ1 κ2 εu1 εu2 εv σw1Sq invH1Sq : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * κ1 * εu1 * εv) /
        (ρ * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + σw1Sq * invH1Sq))

theorem nomaRateUE1Inv_def (ρ κ1 κ2 εu1 εu2 εv σw1Sq invH1Sq : ℝ) :
    nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq invH1Sq =
      Real.logb 2
        (1 +
          (ρ * κ1 * εu1 * εv) /
            (ρ * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + σw1Sq * invH1Sq)) := by rfl

/-- Reciprocal-channel representation of UE-2's NOMA achievable rate as a function of
`z = 1 / |h₂|^2`:
`log₂(1 + (ρ κ₂ ε_{u^{(2)}} ε_v) / (ρ (1 - κ₂ ε_{u^{(2)}} ε_v) + σ_{w₂}^2 z))`
(Eq., `TAMS.tex:222-224`). -/
def nomaRateUE2Inv (ρ κ2 εu2 εv σw2Sq invH2Sq : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * κ2 * εu2 * εv) /
        (ρ * (1 - κ2 * εu2 * εv) + σw2Sq * invH2Sq))

theorem nomaRateUE2Inv_def (ρ κ2 εu2 εv σw2Sq invH2Sq : ℝ) :
    nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq invH2Sq =
      Real.logb 2
        (1 +
          (ρ * κ2 * εu2 * εv) /
            (ρ * (1 - κ2 * εu2 * εv) + σw2Sq * invH2Sq)) := by rfl

/-- Algebraic reduction in Eq.: under the power-allocation constraint
`κ₁ + κ₂ = 1` and `h₁ ≠ 0`, `nomaRateUE1` equals `nomaRateUE1Inv` evaluated at `(h₁ ^ 2)⁻¹`. -/
theorem nomaRateUE1_eq_nomaRateUE1Inv {ρ κ1 κ2 εu1 εu2 εv σw1Sq h1 : ℝ}
    (hκ : κ1 + κ2 = 1) (hh1 : h1 ≠ 0) :
    nomaRateUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq h1 =
      nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ^ 2)⁻¹ := by
  rw [nomaRateUE1_def, nomaRateUE1Inv_def]
  have hhSq : h1 ^ 2 ≠ 0 := pow_ne_zero 2 hh1
  congr 1
  congr 1
  have hdenom :
      ρ * κ1 * (1 - εu1 * εv) * h1 ^ 2 + ρ * κ2 * (1 - εu2 * εv) * h1 ^ 2 + σw1Sq =
        (ρ * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + σw1Sq * (h1 ^ 2)⁻¹) * h1 ^ 2 := by
    have h1eq : (1 : ℝ) - κ1 * εu1 * εv - κ2 * εu2 * εv =
        κ1 * (1 - εu1 * εv) + κ2 * (1 - εu2 * εv) := by
      linarith
    rw [h1eq, add_mul, inv_mul_cancel_right₀ hhSq]
    ring
  rw [hdenom, mul_div_mul_right _ _ hhSq]

/-- Algebraic reduction in Eq.: under the power-allocation constraint
`κ₁ + κ₂ = 1` and `h₂ ≠ 0`, `nomaRateUE2` equals `nomaRateUE2Inv` evaluated at `(h₂ ^ 2)⁻¹`. -/
theorem nomaRateUE2_eq_nomaRateUE2Inv {ρ κ1 κ2 εu2 εv σw2Sq h2 : ℝ}
    (hκ : κ1 + κ2 = 1) (hh2 : h2 ≠ 0) :
    nomaRateUE2 ρ κ1 κ2 εu2 εv σw2Sq h2 =
      nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq (h2 ^ 2)⁻¹ := by
  rw [nomaRateUE2_def, nomaRateUE2Inv_def]
  have hhSq : h2 ^ 2 ≠ 0 := pow_ne_zero 2 hh2
  congr 1
  congr 1
  have hdenom :
      ρ * κ2 * (1 - εu2 * εv) * h2 ^ 2 + ρ * κ1 * h2 ^ 2 + σw2Sq =
        (ρ * (1 - κ2 * εu2 * εv) + σw2Sq * (h2 ^ 2)⁻¹) * h2 ^ 2 := by
    have h1eq : (1 : ℝ) - κ2 * εu2 * εv = κ2 * (1 - εu2 * εv) + κ1 := by
      linarith
    rw [h1eq, add_mul, inv_mul_cancel_right₀ hhSq]
    ring
  rw [hdenom, mul_div_mul_right _ _ hhSq]

/-- Jensen ergodic rate lower bound `\overline{R}_1` of UE-1 as a function of
`𝔼[1 / |h₁|^2]` (Eq., `TAMS.tex:227-233`). -/
abbrev ergodicRateLowerBoundUE1 (ρ κ1 κ2 εu1 εu2 εv σw1Sq meanInvH1Sq : ℝ) : ℝ :=
  nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq meanInvH1Sq

/-- Jensen ergodic rate lower bound `\overline{R}_2` of UE-2 as a function of
`𝔼[1 / |h₂|^2]` (Eq., `TAMS.tex:235-239`). -/
abbrev ergodicRateLowerBoundUE2 (ρ κ2 εu2 εv σw2Sq meanInvH2Sq : ℝ) : ℝ :=
  nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq meanInvH2Sq

/-- First raw moment `μ_{i,1} = (Γ(m_i + 1/2) / Γ(m_i)) (1 / m_i)^{1/2}` of a unit-spread
Nakagami-`m_i` random variable (`TAMS.tex:270-271`). -/
def nakagamiRawMoment1 (m : ℝ) : ℝ :=
  Real.Gamma (m + 1 / 2) / Real.Gamma m * (1 / m) ^ ((1 : ℝ) / 2)

theorem nakagamiRawMoment1_def (m : ℝ) :
    nakagamiRawMoment1 m =
      Real.Gamma (m + 1 / 2) / Real.Gamma m * (1 / m) ^ ((1 : ℝ) / 2) := by rfl

/-- Second raw moment `μ_{i,2} = 1` of a unit-spread Nakagami-`m_i` random variable
(`TAMS.tex:271`). -/
def nakagamiRawMoment2 : ℝ := 1

theorem nakagamiRawMoment2_def : nakagamiRawMoment2 = 1 := by rfl

@[simp]
theorem nakagamiRawMoment2_eq_one : nakagamiRawMoment2 = 1 := by rfl

/-- Third raw moment `μ_{i,3} = (Γ(m_i + 3/2) / Γ(m_i)) (1 / m_i)^{3/2}` of a unit-spread
Nakagami-`m_i` random variable (`TAMS.tex:271-272`). -/
def nakagamiRawMoment3 (m : ℝ) : ℝ :=
  Real.Gamma (m + 3 / 2) / Real.Gamma m * (1 / m) ^ ((3 : ℝ) / 2)

theorem nakagamiRawMoment3_def (m : ℝ) :
    nakagamiRawMoment3 m =
      Real.Gamma (m + 3 / 2) / Real.Gamma m * (1 / m) ^ ((3 : ℝ) / 2) := by rfl

/-- Fourth raw moment `μ_{i,4} = 1 + 1 / m_i` of a unit-spread Nakagami-`m_i` random variable
(`TAMS.tex:272`). -/
def nakagamiRawMoment4 (m : ℝ) : ℝ :=
  1 + 1 / m

theorem nakagamiRawMoment4_def (m : ℝ) :
    nakagamiRawMoment4 m = 1 + 1 / m := by rfl

/-- First cumulant `ι_{i,1} = μ_{i,1}` of `q_{i,n}` (`TAMS.tex:314`). -/
def nakagamiCumulant1 (m : ℝ) : ℝ :=
  nakagamiRawMoment1 m

theorem nakagamiCumulant1_def (m : ℝ) :
    nakagamiCumulant1 m = nakagamiRawMoment1 m := by rfl

/-- Second cumulant (variance) `ι_{i,2} = μ_{i,2} - μ_{i,1}^2` of `q_{i,n}` (`TAMS.tex:314`). -/
def nakagamiCumulant2 (m : ℝ) : ℝ :=
  nakagamiRawMoment2 - nakagamiRawMoment1 m ^ 2

theorem nakagamiCumulant2_def (m : ℝ) :
    nakagamiCumulant2 m = nakagamiRawMoment2 - nakagamiRawMoment1 m ^ 2 := by rfl

/-- Third cumulant `ι_{i,3} = μ_{i,3} - 3 μ_{i,2} μ_{i,1} + 2 μ_{i,1}^3` of `q_{i,n}`
(`TAMS.tex:314`). -/
def nakagamiCumulant3 (m : ℝ) : ℝ :=
  nakagamiRawMoment3 m - 3 * nakagamiRawMoment2 * nakagamiRawMoment1 m +
    2 * nakagamiRawMoment1 m ^ 3

theorem nakagamiCumulant3_def (m : ℝ) :
    nakagamiCumulant3 m =
      nakagamiRawMoment3 m - 3 * nakagamiRawMoment2 * nakagamiRawMoment1 m +
        2 * nakagamiRawMoment1 m ^ 3 := by rfl

/-- Fourth cumulant
`ι_{i,4} = μ_{i,4} - 4 μ_{i,3} μ_{i,1} - 3 μ_{i,2}^2 + 12 μ_{i,2} μ_{i,1}^2 - 6 μ_{i,1}^4` of
`q_{i,n}` (`TAMS.tex:314`). -/
def nakagamiCumulant4 (m : ℝ) : ℝ :=
  nakagamiRawMoment4 m - 4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m -
    3 * nakagamiRawMoment2 ^ 2 +
    12 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 -
    6 * nakagamiRawMoment1 m ^ 4

theorem nakagamiCumulant4_def (m : ℝ) :
    nakagamiCumulant4 m =
      nakagamiRawMoment4 m - 4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m -
        3 * nakagamiRawMoment2 ^ 2 +
        12 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 -
        6 * nakagamiRawMoment1 m ^ 4 := by rfl

/-- Discrete half-power sum `S₁ = ∑_{n=1}^N √γ_n` of the element impinging energies. -/
def gammaPowerSum1 {N : ℕ} (γ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, √(γ n)

theorem gammaPowerSum1_def {N : ℕ} (γ : Fin N → ℝ) :
    gammaPowerSum1 γ = ∑ n : Fin N, √(γ n) := by rfl

/-- Discrete first-power sum `S₂ = ∑_{n=1}^N γ_n` of the element impinging energies. -/
def gammaPowerSum2 {N : ℕ} (γ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, γ n

theorem gammaPowerSum2_def {N : ℕ} (γ : Fin N → ℝ) :
    gammaPowerSum2 γ = ∑ n : Fin N, γ n := by rfl

/-- Discrete `3/2`-power sum `S₃ = ∑_{n=1}^N (√γ_n)^3` of the element impinging energies. -/
def gammaPowerSum3 {N : ℕ} (γ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, √(γ n) ^ 3

theorem gammaPowerSum3_def {N : ℕ} (γ : Fin N → ℝ) :
    gammaPowerSum3 γ = ∑ n : Fin N, √(γ n) ^ 3 := by rfl

/-- Discrete second-power sum `S₄ = ∑_{n=1}^N γ_n^2` of the element impinging energies. -/
def gammaPowerSum4 {N : ℕ} (γ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, γ n ^ 2

theorem gammaPowerSum4_def {N : ℕ} (γ : Fin N → ℝ) :
    gammaPowerSum4 γ = ∑ n : Fin N, γ n ^ 2 := by rfl

/-- Continuous aperture integral
`A₁ = (δ_x δ_y / λ^2)^{-1/2} ∬_𝓓 ω(x, y)^{1/2} dx dy` (`TAMS.tex:272-273`). -/
def apertureIntegralA1 (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
    ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ ((1 : ℝ) / 2)

theorem apertureIntegralA1_def (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) :
    apertureIntegralA1 Nx Ny δx δy lam α d0 =
      (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
        ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ ((1 : ℝ) / 2) := by rfl

/-- Continuous aperture integral `A₂ = ∬_𝓓 ω(x, y) dx dy` (`TAMS.tex:273`). -/
def apertureIntegralA2 (Nx Ny : ℕ) (δx δy α d0 : ℝ) : ℝ :=
  ∫ p in apertureRegion Nx Ny δx δy, feedPowerDensity α d0 p

theorem apertureIntegralA2_def (Nx Ny : ℕ) (δx δy α d0 : ℝ) :
    apertureIntegralA2 Nx Ny δx δy α d0 =
      ∫ p in apertureRegion Nx Ny δx δy, feedPowerDensity α d0 p := by rfl

/-- Continuous aperture integral
`A₃ = (δ_x δ_y / λ^2)^{1/2} ∬_𝓓 ω(x, y)^{3/2} dx dy` (`TAMS.tex:273-274`). -/
def apertureIntegralA3 (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) ^ ((1 : ℝ) / 2) *
    ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ ((3 : ℝ) / 2)

theorem apertureIntegralA3_def (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) :
    apertureIntegralA3 Nx Ny δx δy lam α d0 =
      (δx * δy / lam ^ 2) ^ ((1 : ℝ) / 2) *
        ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ ((3 : ℝ) / 2) := by rfl

/-- Continuous aperture integral
`A₄ = (δ_x δ_y / λ^2) ∬_𝓓 ω(x, y)^2 dx dy` (`TAMS.tex:274-275`). -/
def apertureIntegralA4 (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) *
    ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ 2

theorem apertureIntegralA4_def (Nx Ny : ℕ) (δx δy lam α d0 : ℝ) :
    apertureIntegralA4 Nx Ny δx δy lam α d0 =
      (δx * δy / lam ^ 2) *
        ∫ p in apertureRegion Nx Ny δx δy, (feedPowerDensity α d0 p) ^ 2 := by rfl

/-- Polynomial formula for the first moment `𝔼[|h_i|^2]` in terms of `(A₁, A₂)`
(Eq., `TAMS.tex:249`). -/
def channelSecondMomentPoly (ϱi βi m A1 A2 : ℝ) : ℝ :=
  ϱi * βi ^ 2 * (nakagamiRawMoment2 * A2 + nakagamiRawMoment1 m ^ 2 * (A1 ^ 2 - A2))

theorem channelSecondMomentPoly_def (ϱi βi m A1 A2 : ℝ) :
    channelSecondMomentPoly ϱi βi m A1 A2 =
      ϱi * βi ^ 2 * (nakagamiRawMoment2 * A2 + nakagamiRawMoment1 m ^ 2 * (A1 ^ 2 - A2)) := by
  rfl

/-- Polynomial formula for the second moment `𝔼[|h_i|^4]` in terms of `(A₁, A₂, A₃, A₄)`
(Eq., `TAMS.tex:265-268`). -/
def channelFourthMomentPoly (ϱi βi m A1 A2 A3 A4 : ℝ) : ℝ :=
  ϱi ^ 2 * βi ^ 4 *
    (nakagamiRawMoment4 m * A4 +
      4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m * (A3 * A1 - A4) +
      3 * nakagamiRawMoment2 ^ 2 * (A2 ^ 2 - A4) +
      6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
        (A2 * A1 ^ 2 - 2 * A3 * A1 - A2 ^ 2 + 2 * A4) +
      nakagamiRawMoment1 m ^ 4 *
        (A1 ^ 4 - 6 * A2 * A1 ^ 2 + 3 * A2 ^ 2 + 8 * A3 * A1 - 6 * A4))

theorem channelFourthMomentPoly_def (ϱi βi m A1 A2 A3 A4 : ℝ) :
    channelFourthMomentPoly ϱi βi m A1 A2 A3 A4 =
      ϱi ^ 2 * βi ^ 4 *
        (nakagamiRawMoment4 m * A4 +
          4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m * (A3 * A1 - A4) +
          3 * nakagamiRawMoment2 ^ 2 * (A2 ^ 2 - A4) +
          6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
            (A2 * A1 ^ 2 - 2 * A3 * A1 - A2 ^ 2 + 2 * A4) +
          nakagamiRawMoment1 m ^ 4 *
            (A1 ^ 4 - 6 * A2 * A1 ^ 2 + 3 * A2 ^ 2 + 8 * A3 * A1 - 6 * A4)) := by rfl

/-- Moment-matched inverse-channel noise factor
`η_i = (ι_{i,1}^2 A₁^2 + ι_{i,2} A₂) / (ι_{i,1}^4 A₁^4 - 2 ι_{i,2} ι_{i,1}^2 A₂ A₁^2 -
ι_{i,2}^2 A₂^2 - 4 ι_{i,3} ι_{i,1} A₃ A₁ - ι_{i,4} A₄)`
(Eq., `TAMS.tex:309-312`). -/
def etaFactor (m A1 A2 A3 A4 : ℝ) : ℝ :=
  (nakagamiCumulant1 m ^ 2 * A1 ^ 2 + nakagamiCumulant2 m * A2) /
    (nakagamiCumulant1 m ^ 4 * A1 ^ 4 -
      2 * nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2 * A2 * A1 ^ 2 -
      nakagamiCumulant2 m ^ 2 * A2 ^ 2 -
      4 * nakagamiCumulant3 m * nakagamiCumulant1 m * A3 * A1 -
      nakagamiCumulant4 m * A4)

theorem etaFactor_def (m A1 A2 A3 A4 : ℝ) :
    etaFactor m A1 A2 A3 A4 =
      (nakagamiCumulant1 m ^ 2 * A1 ^ 2 + nakagamiCumulant2 m * A2) /
        (nakagamiCumulant1 m ^ 4 * A1 ^ 4 -
          2 * nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2 * A2 * A1 ^ 2 -
          nakagamiCumulant2 m ^ 2 * A2 ^ 2 -
          4 * nakagamiCumulant3 m * nakagamiCumulant1 m * A3 * A1 -
          nakagamiCumulant4 m * A4) := by rfl

/-- Closed-form theoretical ergodic rate lower bound `\overline{R}_1` of UE-1 parameterized by the
noise factor `η₁` (Eq., `TAMS.tex:296-300`). -/
def rateLowerBoundUE1 (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
        (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + η1 * σw1Sq))

theorem rateLowerBoundUE1_def (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq : ℝ) :
    rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq =
      Real.logb 2
        (1 +
          (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
            (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + η1 * σw1Sq)) := by rfl

/-- Closed-form theoretical ergodic rate lower bound `\overline{R}_2` of UE-2 parameterized by the
noise factor `η₂` (Eq., `TAMS.tex:303-307`). -/
def rateLowerBoundUE2 (ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq : ℝ) : ℝ :=
  Real.logb 2
    (1 +
      (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
        (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + η2 * σw2Sq))

theorem rateLowerBoundUE2_def (ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq : ℝ) :
    rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq =
      Real.logb 2
        (1 +
          (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
            (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + η2 * σw2Sq)) := by rfl

/-- Geometric-mean rate `R_GM = √(R₁ R₂)` measuring multi-user rate fairness (`TAMS.tex:461`). -/
def geometricMeanRate (R1 R2 : ℝ) : ℝ :=
  √(R1 * R2)

theorem geometricMeanRate_def (R1 R2 : ℝ) :
    geometricMeanRate R1 R2 = √(R1 * R2) := by rfl

@[simp]
theorem geometricMeanRate_nonneg (R1 R2 : ℝ) :
    0 ≤ geometricMeanRate R1 R2 :=
  Real.sqrt_nonneg _

end Papers.arxiv_2405_01136
