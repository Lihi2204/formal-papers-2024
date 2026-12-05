module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.Rayleigh
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.Levy.Cdf
public import TauCeti.Probability.Distributions.Levy.CharFun
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Fading Channel Densities and Analytical Benchmarks for Left-Tail Convolution

This module formalizes the probability density functions, boundary derivative behavior at the
origin, and exact sum-distribution benchmarks from Table 1, Remark 1, and Section 4 of
Ben Rached, Hoel, and Meo (arXiv:2405.01465v1), building on the canonical probability
distributions and special functions in `TauCeti` and `PaperLib` (including `Real.besselI` from
`TauCeti.Analysis.SpecialFunctions.BesselI` and `ProbabilityTheory.rayleighPDFReal` from
`PaperLib.Probability.Distributions.Rayleigh`).

## Main declarations

* `Papers.arxiv_2405_01465.rayleighPDFReal`,
  `Papers.arxiv_2405_01465.rayleighPDFReal_eq_canonical`,
  `Papers.arxiv_2405_01465.rayleighPDFReal_eq_nakagamiPDFReal`,
  `Papers.arxiv_2405_01465.rayleighPDFReal_zero`,
  `Papers.arxiv_2405_01465.tendsto_rayleighPDFReal_zero`,
  `Papers.arxiv_2405_01465.hasDerivWithinAt_rayleighPDFReal_zero`:
  Rayleigh fading density (Table 1 row 1), canonical bridge to `ProbabilityTheory.rayleighPDFReal`
  and `TauCeti.Probability.nakagamiPDFReal 1 Ω`, vanishing and right-limit at `x = 0`, and
  non-zero right derivative `2 / Ω` at `0`.
* `Papers.arxiv_2405_01465.nakagamiSmoothPDF`,
  `Papers.arxiv_2405_01465.tendsto_nakagamiPDFReal_zero`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_eq_nakagamiPDFReal`,
  `Papers.arxiv_2405_01465.contDiff_nakagamiSmoothPDF`,
  `Papers.arxiv_2405_01465.iteratedDeriv_nakagamiSmoothPDF_zero_of_lt`,
  `Papers.arxiv_2405_01465.deriv_nakagamiSmoothPDF_one_zero`,
  `Papers.arxiv_2405_01465.iteratedDeriv_nakagamiSmoothPDF_two_zero`,
  `Papers.arxiv_2405_01465.iteratedDeriv_three_nakagamiSmoothPDF_two_zero_ne_zero`,
  `Papers.arxiv_2405_01465.iteratedDeriv_nakagamiSmoothPDF_three_zero`,
  `Papers.arxiv_2405_01465.iteratedDeriv_five_nakagamiSmoothPDF_three_zero_ne_zero`:
  Nakagami-`m` smooth density extension (Table 1 row 2 and Section 4.4), right-limit at `0`,
  bridge to `TauCeti.Probability.nakagamiPDFReal`, and exact vanishing/non-vanishing derivatives
  at `x = 0` for `m = 1, 2, 3`.
* `Papers.arxiv_2405_01465.ricePDFReal`,
  `Papers.arxiv_2405_01465.riceParamK`,
  `Papers.arxiv_2405_01465.riceParamOmega`,
  `Papers.arxiv_2405_01465.ricePDFReal_zero`,
  `Papers.arxiv_2405_01465.tendsto_ricePDFReal_zero`,
  `Papers.arxiv_2405_01465.hasDerivWithinAt_ricePDFReal_zero`,
  `Papers.arxiv_2405_01465.hasDerivWithinAt_ricePDFReal_param_zero`:
  Rice fading density using canonical `Real.besselI 0` (Table 1 row 3 and Section 4.4),
  vanishing and right-limit at `x = 0`, and non-zero right derivative at `0`.
* `Papers.arxiv_2405_01465.tableWeibullBeta`,
  `Papers.arxiv_2405_01465.tableWeibullPDFReal`,
  `Papers.arxiv_2405_01465.tendsto_tableWeibullPDFReal_zero_of_one_lt`,
  `Papers.arxiv_2405_01465.tableGenGammaBeta`,
  `Papers.arxiv_2405_01465.tableGenGammaPDFReal`,
  `Papers.arxiv_2405_01465.tendsto_generalizedGammaPDFReal_zero`,
  `Papers.arxiv_2405_01465.tendsto_tableGenGammaPDFReal_zero`,
  `Papers.arxiv_2405_01465.logNormalPDFReal_zero`,
  `Papers.arxiv_2405_01465.tendsto_logNormalPDFReal_zero`,
  `Papers.arxiv_2405_01465.nonIidLogNormalSigma`,
  `Papers.arxiv_2405_01465.kappaMuPDFReal`,
  `Papers.arxiv_2405_01465.tendsto_kappaMuPDFReal_zero`:
  Table 1 Weibull, generalized Gamma, Log-Normal (with origin vanishing and right-limit
  $f(x) \to 0$ as $x \to 0^+$ for Section 4.3), and `κ`–`μ` (via `Real.besselI (μ - 1)`)
  fading densities, all with verified right-limits $f(x) \to 0$ as $x \to 0^+$.
* `Papers.arxiv_2405_01465.chiSquaredMeasure_finSum_conv`,
  `Papers.arxiv_2405_01465.chiSquaredMeasure_iid_conv`,
  `Papers.arxiv_2405_01465.tendsto_chiSquaredPDFReal_two_zero`,
  `Papers.arxiv_2405_01465.tendsto_deriv_chiSquaredPDFReal_two_zero`,
  `Papers.arxiv_2405_01465.tendsto_chiSquaredPDFReal_three_zero`,
  `Papers.arxiv_2405_01465.tendsto_deriv_chiSquaredPDFReal_three_zero`,
  `Papers.arxiv_2405_01465.tendsto_chiSquaredPDFReal_four_zero`,
  `Papers.arxiv_2405_01465.tendsto_deriv_chiSquaredPDFReal_four_zero`,
  `Papers.arxiv_2405_01465.tendsto_chiSquaredPDFReal_six_zero`,
  `Papers.arxiv_2405_01465.tendsto_deriv_chiSquaredPDFReal_six_zero`,
  `Papers.arxiv_2405_01465.tendsto_iteratedDeriv_two_chiSquaredPDFReal_six_zero`:
  Section 4.2 `χ²` sum distribution closure and exact boundary derivative behavior at `x = 0⁺`
  for `df ∈ {2, 3, 4, 6}`.
* `Papers.arxiv_2405_01465.levyMeasure_conv_levyMeasure`,
  `Papers.arxiv_2405_01465.levyMeasure_finSum_conv`,
  `Papers.arxiv_2405_01465.levyMeasure_sixteen_iid_hasLaw`,
  `Papers.arxiv_2405_01465.cdf_levyMeasure_sixteen_iid`:
  Section 4.1.2 and Section 4.2 Lévy convolution closure, finite-sum distribution law, and exact
  16-variable rare-event CDF `erfc(√(12.8 / γ))`.

## Source correspondence

* Table 1 (`\label{table1}`, lines 247–264) & Remark 1 (lines 266–267):
  `rayleighPDFReal`, `rayleighPDFReal_eq_canonical`, `tendsto_rayleighPDFReal_zero`,
  `nakagamiSmoothPDF`, `tendsto_nakagamiPDFReal_zero`, `ricePDFReal`, `tendsto_ricePDFReal_zero`,
  `tableWeibullPDFReal`, `tendsto_tableWeibullPDFReal_zero_of_one_lt`, `logNormalPDFReal_zero`,
  `tendsto_logNormalPDFReal_zero`, `tableGenGammaPDFReal`, `tendsto_generalizedGammaPDFReal_zero`,
  `tendsto_tableGenGammaPDFReal_zero`, `kappaMuPDFReal`, `tendsto_kappaMuPDFReal_zero`.
* Section 4.1.2 (lines 829–864): `levyMeasure_sixteen_iid_hasLaw`, `cdf_levyMeasure_sixteen_iid`.
* Section 4.2 (`\label{sec:estKnownDistr}`, Table 3 `\label{tab:density_known}`, lines 866–900):
  `chiSquaredMeasure_finSum_conv`, `chiSquaredMeasure_iid_conv`, `levyMeasure_conv_levyMeasure`,
  `levyMeasure_finSum_conv`, and the `df ∈ {2, 3, 4, 6}` boundary derivative theorems for
  `TauCeti.Probability.chiSquaredPDFReal`.
* Section 4.3 (`\label{sec:Lognormal}`, lines 901–970): `tendsto_logNormalPDFReal_zero`,
  `nonIidLogNormalSigma`, `nonIidLogNormalSigma_periodic`, `nonIidLogNormalSigma_pos`.
* Section 4.4 (`\label{sec:estUnknownDistr}`, lines 972–988):
  `deriv_nakagamiSmoothPDF_one_zero`, `iteratedDeriv_nakagamiSmoothPDF_two_zero`,
  `iteratedDeriv_three_nakagamiSmoothPDF_two_zero_ne_zero`,
  `iteratedDeriv_nakagamiSmoothPDF_three_zero`,
  `iteratedDeriv_five_nakagamiSmoothPDF_three_zero_ne_zero`,
  `hasDerivWithinAt_ricePDFReal_zero`, `hasDerivWithinAt_ricePDFReal_param_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01465

open Filter MeasureTheory Real Set
open ProbabilityTheory hiding rayleighPDFReal rayleighPDFReal_def rayleighPDFReal_nonneg
open scoped ENNReal NNReal Topology

/-! ### Helper calculus lemma for products vanishing at the origin -/

/-- If `g : ℝ → ℝ` is continuous at `0`, then `x ↦ x * g x` has derivative `g 0` at `0`. -/
private theorem hasDerivAt_id_mul_of_continuousAt_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun x : ℝ ↦ x * g x) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * g (0 + t) - 0 * g 0)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
    exact inv_mul_cancel_left₀ ht (g t)
  exact (hg.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

/-! ### 1. Table 1 Fading Channel PDFs and Boundary Vanishing at `x = 0` -/

/-! #### 1.1 Rayleigh Fading Density (Table 1 row 1) -/

/-- The Rayleigh fading channel probability density function (Table 1, row 1):
`f(x) = (2 x / Ω) exp(-x² / Ω)` for `Ω > 0` and `x ≥ 0`, and `0` otherwise. -/
noncomputable def rayleighPDFReal (Ω x : ℝ) : ℝ :=
  if 0 < Ω ∧ 0 ≤ x then (2 * x / Ω) * Real.exp (-x ^ 2 / Ω) else 0

/-- Defining equation for `rayleighPDFReal`. -/
theorem rayleighPDFReal_def (Ω x : ℝ) :
    rayleighPDFReal Ω x = if 0 < Ω ∧ 0 ≤ x then (2 * x / Ω) * Real.exp (-x ^ 2 / Ω) else 0 :=
  rfl

/-- Evaluation of `rayleighPDFReal` on the valid nonnegative domain. -/
@[simp, grind =]
theorem rayleighPDFReal_of_nonneg {Ω x : ℝ} (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    rayleighPDFReal Ω x = (2 * x / Ω) * Real.exp (-x ^ 2 / Ω) := by
  simp [rayleighPDFReal, hΩ, hx]

/-- The Rayleigh density vanishes at `x = 0` (Table 1, Remark 1). -/
@[simp, grind =]
theorem rayleighPDFReal_zero (Ω : ℝ) : rayleighPDFReal Ω 0 = 0 := by
  simp [rayleighPDFReal]

/-- The Rayleigh density is nonnegative everywhere. -/
theorem rayleighPDFReal_nonneg (Ω x : ℝ) : 0 ≤ rayleighPDFReal Ω x := by
  unfold rayleighPDFReal
  split_ifs with h
  · obtain ⟨hΩ, hx⟩ := h
    positivity
  · exact le_rfl

/-- The Rayleigh density with spread `Ω > 0` coincides on `(0, ∞)` with the canonical
`TauCeti.Probability.nakagamiPDFReal` of shape `m = 1` and spread `Ω`. -/
theorem rayleighPDFReal_eq_nakagamiPDFReal {Ω x : ℝ} (hΩ : 0 < Ω) (hx : 0 < x) :
    rayleighPDFReal Ω x = TauCeti.Probability.nakagamiPDFReal 1 Ω x := by
  rw [rayleighPDFReal_of_nonneg hΩ hx.le,
    TauCeti.Probability.nakagamiPDFReal_of_pos one_pos hΩ hx]
  have h1 : (2 : ℝ) * 1 - 1 = 1 := by ring
  rw [h1, Real.rpow_one, Real.rpow_one, Real.Gamma_one]
  ring_nf

/-- The Rayleigh density has right derivative `2 / Ω` at `x = 0`. -/
theorem hasDerivWithinAt_rayleighPDFReal_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    HasDerivWithinAt (rayleighPDFReal Ω) (2 / Ω) (Set.Ici 0) 0 := by
  let g : ℝ → ℝ := fun x ↦ (2 / Ω) * Real.exp (-x ^ 2 / Ω)
  have hg : ContinuousAt g 0 := by
    unfold g
    fun_prop
  have hg0 : g 0 = 2 / Ω := by
    simp [g]
  have hderiv : HasDerivWithinAt (fun x ↦ x * g x) (2 / Ω) (Set.Ici 0) 0 := by
    rw [← hg0]
    exact (hasDerivAt_id_mul_of_continuousAt_zero hg).hasDerivWithinAt
  refine hderiv.congr (fun x hx ↦ ?_) (by simp [rayleighPDFReal_zero])
  rw [rayleighPDFReal_of_nonneg hΩ hx]
  dsimp [g]
  ring

/-- The right derivative of `rayleighPDFReal Ω` at `x = 0` equals `2 / Ω` for `Ω > 0`. -/
theorem derivWithin_rayleighPDFReal_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    derivWithin (rayleighPDFReal Ω) (Set.Ici 0) 0 = 2 / Ω :=
  (hasDerivWithinAt_rayleighPDFReal_zero hΩ).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The right derivative of the Rayleigh density at `x = 0` is non-zero for `Ω > 0`. -/
theorem derivWithin_rayleighPDFReal_zero_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    derivWithin (rayleighPDFReal Ω) (Set.Ici 0) 0 ≠ 0 := by
  rw [derivWithin_rayleighPDFReal_zero hΩ]
  exact div_ne_zero two_ne_zero hΩ.ne'

/-- Exact bridge between the Table 1 Rayleigh density `rayleighPDFReal Ω` and the canonical
`PaperLib` density `ProbabilityTheory.rayleighPDFReal (√(Ω / 2))` for `Ω > 0`. -/
theorem rayleighPDFReal_eq_canonical {Ω x : ℝ} (hΩ : 0 < Ω) :
    rayleighPDFReal Ω x = ProbabilityTheory.rayleighPDFReal (Real.sqrt (Ω / 2)) x := by
  have hσ : 0 < Real.sqrt (Ω / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (Ω / 2) ^ 2 = Ω / 2 := Real.sq_sqrt (by positivity)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [rayleighPDFReal_def, ite_eq_right (fun h ↦ not_le.mpr hx h.2),
      ProbabilityTheory.rayleighPDFReal_of_nonpos hx.le]
  · rw [rayleighPDFReal_zero, ProbabilityTheory.rayleighPDFReal_of_nonpos le_rfl]
  · rw [rayleighPDFReal_of_nonneg hΩ hx.le,
      ProbabilityTheory.rayleighPDFReal_of_pos hσ hx, hsq]
    have hΩne : Ω ≠ 0 := hΩ.ne'
    have h1 : 2 * x / Ω = x / (Ω / 2) := by field_simp
    have h2 : -x ^ 2 / Ω = -x ^ 2 / (2 * (Ω / 2)) := by field_simp
    rw [h1, h2]

/-- Table 1 row 1: as `x → 0⁺`, the Rayleigh density tends to `0`. -/
theorem tendsto_rayleighPDFReal_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    Filter.Tendsto (rayleighPDFReal Ω) (𝓝[>] 0) (𝓝 0) := by
  have heq : rayleighPDFReal Ω = ProbabilityTheory.rayleighPDFReal (Real.sqrt (Ω / 2)) :=
    funext fun _ ↦ rayleighPDFReal_eq_canonical hΩ
  rw [heq]
  have h0 : ProbabilityTheory.rayleighPDFReal (Real.sqrt (Ω / 2)) 0 = 0 :=
    ProbabilityTheory.rayleighPDFReal_of_nonpos le_rfl
  exact (h0 ▸ (ProbabilityTheory.continuous_rayleighPDFReal _).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-! #### 1.2 Nakagami-`m` Fading Density and Section 4.4 Boundary Derivatives -/

/-- The canonical `TauCeti.Probability.nakagamiPDFReal` vanishes at `x = 0` (Table 1, row 2). -/
theorem nakagamiPDFReal_zero (m Ω : ℝ) :
    TauCeti.Probability.nakagamiPDFReal m Ω 0 = 0 :=
  TauCeti.Probability.nakagamiPDFReal_of_nonpos le_rfl

/-- Table 1 row 2: for `m > 1 / 2` and `Ω > 0`, the Nakagami-`m` density tends to `0` as
`x → 0⁺`. -/
theorem tendsto_nakagamiPDFReal_zero {m Ω : ℝ} (hm : 1 / 2 < m) (hΩ : 0 < Ω) :
    Filter.Tendsto (TauCeti.Probability.nakagamiPDFReal m Ω) (𝓝[>] 0) (𝓝 0) := by
  have hm0 : 0 < m := by linarith
  have hexp_pos : 0 < 2 * m - 1 := by linarith
  have hpow : Continuous (fun x : ℝ ↦ x ^ (2 * m - 1)) :=
    Real.continuous_rpow_const hexp_pos.le
  have hcont : Continuous
      (fun x : ℝ ↦ 2 * (m / Ω) ^ m / Real.Gamma m * x ^ (2 * m - 1) *
        Real.exp (-(m / Ω * x ^ 2))) := by
    fun_prop
  have hlim : Tendsto
      (fun x : ℝ ↦ 2 * (m / Ω) ^ m / Real.Gamma m * x ^ (2 * m - 1) *
        Real.exp (-(m / Ω * x ^ 2))) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hexp_pos.ne'] using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (TauCeti.Probability.nakagamiPDFReal_of_pos hm0 hΩ hx).symm

/-- Smooth polynomial-exponential expression for the Nakagami-`m` density on `ℝ` for integer
shape parameter `m ≥ 1` (Table 1 row 2 and Section 4.4):
`f(x) = (2 (m / Ω)^m / (m - 1)!) x^(2m - 1) exp(-(m / Ω) x²)`. -/
noncomputable def nakagamiSmoothPDF (m : ℕ) (Ω x : ℝ) : ℝ :=
  (2 * ((m : ℝ) / Ω) ^ m / (Nat.factorial (m - 1) : ℝ)) * x ^ (2 * m - 1) *
    Real.exp (-((m : ℝ) / Ω) * x ^ 2)

/-- Defining equation for `nakagamiSmoothPDF`. -/
theorem nakagamiSmoothPDF_def (m : ℕ) (Ω x : ℝ) :
    nakagamiSmoothPDF m Ω x =
      (2 * ((m : ℝ) / Ω) ^ m / (Nat.factorial (m - 1) : ℝ)) * x ^ (2 * m - 1) *
        Real.exp (-((m : ℝ) / Ω) * x ^ 2) :=
  rfl

/-- For integer `m ≥ 1`, `Ω > 0`, and `x > 0`, `nakagamiSmoothPDF m Ω x` agrees with the canonical
`TauCeti.Probability.nakagamiPDFReal (m : ℝ) Ω x`. -/
theorem nakagamiSmoothPDF_eq_nakagamiPDFReal {m : ℕ} {Ω x : ℝ}
    (hm : 1 ≤ m) (hΩ : 0 < Ω) (hx : 0 < x) :
    nakagamiSmoothPDF m Ω x = TauCeti.Probability.nakagamiPDFReal (m : ℝ) Ω x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ( Nat.pos_of_ne_zero (by omega) )
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm_pos hΩ hx, nakagamiSmoothPDF]
  have hGamma : Real.Gamma (m : ℝ) = (Nat.factorial (m - 1) : ℝ) := by
    have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
    rw [hm_eq, Real.Gamma_nat_eq_factorial]
  have hexp_pow : (2 : ℝ) * (m : ℝ) - 1 = ((2 * m - 1 : ℕ) : ℝ) := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2m, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rw [hGamma, hexp_pow, Real.rpow_natCast, Real.rpow_natCast]
  ring_nf

/-- `nakagamiSmoothPDF m Ω` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_nakagamiSmoothPDF (m : ℕ) (Ω : ℝ) :
    ContDiff ℝ ⊤ (nakagamiSmoothPDF m Ω) := by
  unfold nakagamiSmoothPDF
  fun_prop

/-- For `m ≥ 1`, `nakagamiSmoothPDF m Ω` vanishes at `x = 0`. -/
@[simp, grind =]
theorem nakagamiSmoothPDF_zero {m : ℕ} (hm : 1 ≤ m) (Ω : ℝ) :
    nakagamiSmoothPDF m Ω 0 = 0 := by
  have hpow : 2 * m - 1 ≠ 0 := by omega
  simp [nakagamiSmoothPDF, zero_pow hpow]

/-- Derivative of `x ↦ x ^ (p + 1) * h x` factored as `x ^ p * ((p + 1) * h x + x * deriv h x)`. -/
private theorem deriv_pow_succ_mul (p : ℕ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    deriv (fun x : ℝ ↦ x ^ (p + 1) * h x) =
      fun x : ℝ ↦ x ^ p * (((p + 1 : ℕ) : ℝ) * h x + x * deriv h x) := by
  ext x
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * x ^ p) x := by
    simpa using hasDerivAt_pow (p + 1) x
  have hd2 : HasDerivAt h (deriv h x) x :=
    (hh.differentiable (by decide)).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ (p + 1) * h y)
      (x ^ p * (((p + 1 : ℕ) : ℝ) * h x + x * deriv h x)) x :=
    (hd1.mul hd2).congr_deriv (by ring)
  exact hd.deriv

/-- For a smooth function `h : ℝ → ℝ`, all derivatives of `x ↦ x ^ p * h x` at `0` of order
`k < p` vanish, and the `p`-th derivative at `0` equals `p! * h 0`. -/
private theorem iteratedDeriv_pow_mul_zero (p : ℕ) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      (∀ k < p, iteratedDeriv k (fun x : ℝ ↦ x ^ p * h x) 0 = 0) ∧
        iteratedDeriv p (fun x : ℝ ↦ x ^ p * h x) 0 = (Nat.factorial p : ℝ) * h 0 := by
  induction p with
  | zero =>
    intro h _
    refine ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, ?_⟩
    simp
  | succ p ih =>
    intro h hh
    let h' : ℝ → ℝ := fun x ↦ ((p + 1 : ℕ) : ℝ) * h x + x * deriv h x
    have hh' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h' := by
      dsimp [h']
      have hderiv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv h) := by
        simpa using hh.iterate_deriv 1
      fun_prop
    have hderiv_eq : deriv (fun x : ℝ ↦ x ^ (p + 1) * h x) = fun x : ℝ ↦ x ^ p * h' x :=
      deriv_pow_succ_mul p hh
    obtain ⟨ih_lt, ih_eq⟩ := ih hh'
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · cases k with
      | zero =>
        simp
      | succ k =>
        rw [iteratedDeriv_succ', hderiv_eq]
        exact ih_lt k (Nat.lt_of_succ_lt_succ hk)
    · rw [iteratedDeriv_succ', hderiv_eq, ih_eq]
      dsimp [h']
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring

/-- For integer shape `m ≥ 1`, all derivatives of `nakagamiSmoothPDF m Ω` at `x = 0` of order
`k < 2 * m - 1` vanish. -/
theorem iteratedDeriv_nakagamiSmoothPDF_zero_of_lt {m k : ℕ}
    (hk : k < 2 * m - 1) (Ω : ℝ) :
    iteratedDeriv k (nakagamiSmoothPDF m Ω) 0 = 0 := by
  let h : ℝ → ℝ := fun x ↦
    (2 * ((m : ℝ) / Ω) ^ m / (Nat.factorial (m - 1) : ℝ)) *
      Real.exp (-((m : ℝ) / Ω) * x ^ 2)
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := by
    dsimp [h]
    fun_prop
  have heq : nakagamiSmoothPDF m Ω = fun x ↦ x ^ (2 * m - 1) * h x := by
    ext x
    dsimp [nakagamiSmoothPDF, h]
    ring
  rw [heq]
  exact (iteratedDeriv_pow_mul_zero (2 * m - 1) hh).1 k hk

/-- Explicit value of the first non-vanishing derivative of `nakagamiSmoothPDF m Ω` at `x = 0`,
which occurs at order `2 * m - 1`. -/
theorem iteratedDeriv_nakagamiSmoothPDF_zero_eq {m : ℕ} (Ω : ℝ) :
    iteratedDeriv (2 * m - 1) (nakagamiSmoothPDF m Ω) 0 =
      (Nat.factorial (2 * m - 1) : ℝ) *
        (2 * ((m : ℝ) / Ω) ^ m / (Nat.factorial (m - 1) : ℝ)) := by
  let h : ℝ → ℝ := fun x ↦
    (2 * ((m : ℝ) / Ω) ^ m / (Nat.factorial (m - 1) : ℝ)) *
      Real.exp (-((m : ℝ) / Ω) * x ^ 2)
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := by
    dsimp [h]
    fun_prop
  have heq : nakagamiSmoothPDF m Ω = fun x ↦ x ^ (2 * m - 1) * h x := by
    ext x
    dsimp [nakagamiSmoothPDF, h]
    ring
  rw [heq, (iteratedDeriv_pow_mul_zero (2 * m - 1) hh).2]
  simp [h]

/-- For `m ≥ 1` and `Ω > 0`, the `(2 * m - 1)`-th derivative of `nakagamiSmoothPDF m Ω` at `x = 0`
is strictly positive (and hence non-zero). -/
theorem iteratedDeriv_nakagamiSmoothPDF_zero_ne_zero {m : ℕ} {Ω : ℝ}
    (hm : 1 ≤ m) (hΩ : 0 < Ω) :
    iteratedDeriv (2 * m - 1) (nakagamiSmoothPDF m Ω) 0 ≠ 0 := by
  rw [iteratedDeriv_nakagamiSmoothPDF_zero_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (Nat.factorial (2 * m - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Section 4.4 (`m = 1`): `nakagamiSmoothPDF 1 Ω 0 = 0`. -/
theorem nakagamiSmoothPDF_one_zero (Ω : ℝ) : nakagamiSmoothPDF 1 Ω 0 = 0 :=
  nakagamiSmoothPDF_zero le_rfl Ω

/-- Section 4.4 (`m = 1`, line 979): the first derivative of `nakagamiSmoothPDF 1 Ω` at `x = 0`
is `2 / Ω` (non-zero for `Ω > 0`). -/
theorem deriv_nakagamiSmoothPDF_one_zero (Ω : ℝ) :
    deriv (nakagamiSmoothPDF 1 Ω) 0 = 2 / Ω := by
  have h := iteratedDeriv_nakagamiSmoothPDF_zero_eq (m := 1) Ω
  have h1 : (2 * 1 - 1 : ℕ) = 1 := rfl
  rw [h1, iteratedDeriv_one] at h
  rw [h]
  norm_num
  ring

/-- Section 4.4 (`m = 1`, line 979): the first derivative of `nakagamiSmoothPDF 1 Ω` at `x = 0`
is non-zero for `Ω > 0`. -/
theorem deriv_nakagamiSmoothPDF_one_zero_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    deriv (nakagamiSmoothPDF 1 Ω) 0 ≠ 0 := by
  rw [deriv_nakagamiSmoothPDF_one_zero]
  exact div_ne_zero two_ne_zero hΩ.ne'

/-- Section 4.4 (`m = 2`, line 979): for `k ≤ 2`, the `k`-th derivative of `nakagamiSmoothPDF 2 Ω`
at `x = 0` vanishes (`f(0) = f'(0) = f''(0) = 0`). -/
theorem iteratedDeriv_nakagamiSmoothPDF_two_zero {k : ℕ} (hk : k ≤ 2) (Ω : ℝ) :
    iteratedDeriv k (nakagamiSmoothPDF 2 Ω) 0 = 0 :=
  iteratedDeriv_nakagamiSmoothPDF_zero_of_lt (by omega) Ω

/-- Section 4.4 (`m = 2`, line 979): the third derivative of `nakagamiSmoothPDF 2 Ω` at `x = 0`
is non-zero for `Ω > 0`. -/
theorem iteratedDeriv_three_nakagamiSmoothPDF_two_zero_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    iteratedDeriv 3 (nakagamiSmoothPDF 2 Ω) 0 ≠ 0 :=
  iteratedDeriv_nakagamiSmoothPDF_zero_ne_zero (m := 2) (by decide) hΩ

/-- Section 4.4 (`m = 3`, line 978): for `k ≤ 4`, the `k`-th derivative of `nakagamiSmoothPDF 3 Ω`
at `x = 0` vanishes (`f^{(k)}(0) = 0` up to and including the fourth derivative). -/
theorem iteratedDeriv_nakagamiSmoothPDF_three_zero {k : ℕ} (hk : k ≤ 4) (Ω : ℝ) :
    iteratedDeriv k (nakagamiSmoothPDF 3 Ω) 0 = 0 :=
  iteratedDeriv_nakagamiSmoothPDF_zero_of_lt (by omega) Ω

/-- Section 4.4 (`m = 3`, line 978): the fifth derivative of `nakagamiSmoothPDF 3 Ω` at `x = 0`
is non-zero for `Ω > 0`. -/
theorem iteratedDeriv_five_nakagamiSmoothPDF_three_zero_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    iteratedDeriv 5 (nakagamiSmoothPDF 3 Ω) 0 ≠ 0 :=
  iteratedDeriv_nakagamiSmoothPDF_zero_ne_zero (m := 3) (by decide) hΩ

/-! #### 1.3 Rice Fading Density and Section 4.4 First Derivative at `0` -/

/-- The Rice fading channel probability density function (Table 1, row 3):
`f(x) = (2(K + 1)x / Ω) exp(-K - (K + 1)x² / Ω) I₀(2 √(K(K + 1) / Ω) x)` for
`K ≥ 0`, `Ω > 0`, and `x ≥ 0`, and `0` otherwise, using canonical `Real.besselI 0`. -/
noncomputable def ricePDFReal (K Ω x : ℝ) : ℝ :=
  if 0 ≤ K ∧ 0 < Ω ∧ 0 ≤ x then
    (2 * (K + 1) * x / Ω) * Real.exp (-K - (K + 1) / Ω * x ^ 2) *
      Real.besselI 0 (2 * Real.sqrt (K * (K + 1) / Ω) * x)
  else 0

/-- Defining equation for `ricePDFReal`. -/
theorem ricePDFReal_def (K Ω x : ℝ) :
    ricePDFReal K Ω x =
      if 0 ≤ K ∧ 0 < Ω ∧ 0 ≤ x then
        (2 * (K + 1) * x / Ω) * Real.exp (-K - (K + 1) / Ω * x ^ 2) *
          Real.besselI 0 (2 * Real.sqrt (K * (K + 1) / Ω) * x)
      else 0 :=
  rfl

/-- Evaluation of `ricePDFReal` on the valid nonnegative domain. -/
@[simp, grind =]
theorem ricePDFReal_of_nonneg {K Ω x : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    ricePDFReal K Ω x =
      (2 * (K + 1) * x / Ω) * Real.exp (-K - (K + 1) / Ω * x ^ 2) *
        Real.besselI 0 (2 * Real.sqrt (K * (K + 1) / Ω) * x) := by
  simp [ricePDFReal, hK, hΩ, hx]

/-- The Rice density vanishes at `x = 0` (Table 1, Remark 1). -/
@[simp, grind =]
theorem ricePDFReal_zero (K Ω : ℝ) : ricePDFReal K Ω 0 = 0 := by
  simp [ricePDFReal]

/-- The Rice density is nonnegative everywhere. -/
theorem ricePDFReal_nonneg (K Ω x : ℝ) : 0 ≤ ricePDFReal K Ω x := by
  unfold ricePDFReal
  split_ifs with h
  · obtain ⟨hK, hΩ, hx⟩ := h
    have hI0 : 0 ≤ Real.besselI 0 (2 * Real.sqrt (K * (K + 1) / Ω) * x) :=
      (Real.besselI_zero_left_pos _).le
    positivity
  · exact le_rfl

/-- Section 4.4 (line 980): the Rice density has right derivative
`(2 * (K + 1) / Ω) * exp(-K)` at `x = 0`. -/
theorem hasDerivWithinAt_ricePDFReal_zero {K Ω : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) :
    HasDerivWithinAt (ricePDFReal K Ω) ((2 * (K + 1) / Ω) * Real.exp (-K)) (Set.Ici 0) 0 := by
  let c : ℝ := 2 * Real.sqrt (K * (K + 1) / Ω)
  let g : ℝ → ℝ := fun x ↦
    (2 * (K + 1) / Ω) * Real.exp (-K - (K + 1) / Ω * x ^ 2) * Real.besselI 0 (c * x)
  have hg1 : ContinuousAt (fun x : ℝ ↦ (2 * (K + 1) / Ω) * Real.exp (-K - (K + 1) / Ω * x ^ 2))
      0 := by
    fun_prop
  have hg2 : ContinuousAt (fun x : ℝ ↦ Real.besselI 0 (c * x)) 0 := by
    have hcontI0 : Continuous (Real.besselI (0 : ℕ)) := Real.continuous_besselI_natCast 0
    have hcomp : Continuous (fun x : ℝ ↦ Real.besselI (0 : ℕ) (c * x)) :=
      hcontI0.comp (continuous_const.mul continuous_id)
    simpa using hcomp.continuousAt
  have hg : ContinuousAt g 0 := hg1.mul hg2
  have hg0 : g 0 = (2 * (K + 1) / Ω) * Real.exp (-K) := by
    simp [g]
  have hderiv : HasDerivWithinAt (fun x ↦ x * g x) ((2 * (K + 1) / Ω) * Real.exp (-K))
      (Set.Ici 0) 0 := by
    rw [← hg0]
    exact (hasDerivAt_id_mul_of_continuousAt_zero hg).hasDerivWithinAt
  refine hderiv.congr (fun x hx ↦ ?_) (by simp [ricePDFReal_zero])
  rw [ricePDFReal_of_nonneg hK hΩ hx]
  dsimp [g, c]
  ring

/-- Section 4.4 (line 980): the right derivative of `ricePDFReal K Ω` at `x = 0` equals
`(2 * (K + 1) / Ω) * exp(-K)` for `K ≥ 0` and `Ω > 0`. -/
theorem derivWithin_ricePDFReal_zero {K Ω : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) :
    derivWithin (ricePDFReal K Ω) (Set.Ici 0) 0 = (2 * (K + 1) / Ω) * Real.exp (-K) :=
  (hasDerivWithinAt_ricePDFReal_zero hK hΩ).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Section 4.4 (line 980): the right derivative of `ricePDFReal K Ω` at `x = 0` is non-zero
for `K ≥ 0` and `Ω > 0`. -/
theorem derivWithin_ricePDFReal_zero_ne_zero {K Ω : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) :
    derivWithin (ricePDFReal K Ω) (Set.Ici 0) 0 ≠ 0 := by
  rw [derivWithin_ricePDFReal_zero hK hΩ]
  have hpos : 0 < (2 * (K + 1) / Ω) * Real.exp (-K) := by positivity
  exact hpos.ne'

/-- Table 1 row 3: for `K ≥ 0` and `Ω > 0`, the Rice density tends to `0` as `x → 0⁺`. -/
theorem tendsto_ricePDFReal_zero {K Ω : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) :
    Filter.Tendsto (ricePDFReal K Ω) (𝓝[>] 0) (𝓝 0) := by
  have hcont := (hasDerivWithinAt_ricePDFReal_zero hK hΩ).continuousWithinAt
  rw [ContinuousWithinAt, ricePDFReal_zero] at hcont
  exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Section 4.4 Rice shape parameterization `K(ν) = ν² / 2` (line 974). -/
noncomputable def riceParamK (ν : ℝ) : ℝ := ν ^ 2 / 2

/-- Defining equation for `riceParamK`. -/
theorem riceParamK_def (ν : ℝ) : riceParamK ν = ν ^ 2 / 2 := rfl

/-- Section 4.4 Rice spread parameterization `Ω(ν) = ν² + 2` (line 974). -/
noncomputable def riceParamOmega (ν : ℝ) : ℝ := ν ^ 2 + 2

/-- Defining equation for `riceParamOmega`. -/
theorem riceParamOmega_def (ν : ℝ) : riceParamOmega ν = ν ^ 2 + 2 := rfl

/-- `riceParamK ν ≥ 0` for all `ν : ℝ`. -/
theorem riceParamK_nonneg (ν : ℝ) : 0 ≤ riceParamK ν := by
  unfold riceParamK
  positivity

/-- `riceParamOmega ν > 0` for all `ν : ℝ`. -/
theorem riceParamOmega_pos (ν : ℝ) : 0 < riceParamOmega ν := by
  unfold riceParamOmega
  positivity

/-- Under the Section 4.4 parameterization `K = ν² / 2`, `Ω = ν² + 2`, the right derivative of
the Rice density at `x = 0` simplifies to `exp(-ν² / 2) > 0` (line 980). -/
theorem hasDerivWithinAt_ricePDFReal_param_zero (ν : ℝ) :
    HasDerivWithinAt (ricePDFReal (riceParamK ν) (riceParamOmega ν))
      (Real.exp (-ν ^ 2 / 2)) (Set.Ici 0) 0 := by
  have h := hasDerivWithinAt_ricePDFReal_zero (riceParamK_nonneg ν) (riceParamOmega_pos ν)
  have hcoef : (2 * (riceParamK ν + 1) / riceParamOmega ν) * Real.exp (-riceParamK ν) =
      Real.exp (-ν ^ 2 / 2) := by
    unfold riceParamK riceParamOmega
    have hdenom : ν ^ 2 + 2 ≠ 0 := (riceParamOmega_pos ν).ne'
    have hdiv : 2 * (ν ^ 2 / 2 + 1) / (ν ^ 2 + 2) = 1 := by
      field_simp
    rw [hdiv, one_mul, neg_div]
  rwa [hcoef] at h

/-- Under the Section 4.4 parameterization, the right derivative of the Rice density at `x = 0`
is strictly positive. -/
theorem derivWithin_ricePDFReal_param_zero_pos (ν : ℝ) :
    0 < derivWithin (ricePDFReal (riceParamK ν) (riceParamOmega ν)) (Set.Ici 0) 0 := by
  rw [(hasDerivWithinAt_ricePDFReal_param_zero ν).derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact Real.exp_pos _

/-! #### 1.4 Weibull, Generalized Gamma, Log-Normal, and `κ`–`μ` PDFs (Table 1 rows 4–7) -/

/-- The Weibull normalizing factor `β = Γ(1 + 1 / k)` from Table 1, row 4. -/
noncomputable def tableWeibullBeta (k : ℝ) : ℝ := Real.Gamma (1 + 1 / k)

/-- Defining equation for `tableWeibullBeta`. -/
theorem tableWeibullBeta_def (k : ℝ) : tableWeibullBeta k = Real.Gamma (1 + 1 / k) := rfl

/-- For `k > 0`, `tableWeibullBeta k > 0`. -/
theorem tableWeibullBeta_pos {k : ℝ} (hk : 0 < k) : 0 < tableWeibullBeta k := by
  unfold tableWeibullBeta
  exact Real.Gamma_pos_of_pos (by positivity)

/-- The Table 1 Weibull fading density (row 4) with shape `k` and mean parameter `Ω`, defined via
`TauCeti.Probability.weibullPDFReal k (Ω / tableWeibullBeta k)`. -/
noncomputable def tableWeibullPDFReal (k Ω x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal k (Ω / tableWeibullBeta k) x

/-- Defining equation for `tableWeibullPDFReal`. -/
theorem tableWeibullPDFReal_def (k Ω x : ℝ) :
    tableWeibullPDFReal k Ω x =
      TauCeti.Probability.weibullPDFReal k (Ω / tableWeibullBeta k) x :=
  rfl

/-- The Table 1 Weibull density vanishes at `x = 0`. -/
@[simp, grind =]
theorem tableWeibullPDFReal_zero (k Ω : ℝ) : tableWeibullPDFReal k Ω 0 = 0 :=
  TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl k (Ω / tableWeibullBeta k)

/-- On the positive half-line with `k > 0` and `Ω > 0`, `tableWeibullPDFReal` matches the explicit
formula `k (β / Ω)^k x^(k - 1) exp(-(x β / Ω)^k)` in Table 1, row 4. -/
theorem tableWeibullPDFReal_of_pos {k Ω x : ℝ} (hk : 0 < k) (hΩ : 0 < Ω) (hx : 0 < x) :
    tableWeibullPDFReal k Ω x =
      k * (tableWeibullBeta k / Ω) ^ k * x ^ (k - 1) *
        Real.exp (-(x * tableWeibullBeta k / Ω) ^ k) := by
  have hβ : 0 < tableWeibullBeta k := tableWeibullBeta_pos hk
  have hlam : 0 < Ω / tableWeibullBeta k := div_pos hΩ hβ
  rw [tableWeibullPDFReal, TauCeti.Probability.weibullPDFReal_of_pos hk hlam hx]
  have hdiv : x / (Ω / tableWeibullBeta k) = (tableWeibullBeta k / Ω) * x := by
    rw [div_div_eq_mul_div, mul_comm x, div_mul_eq_mul_div]
  have hdiv_k : k / (Ω / tableWeibullBeta k) = k * (tableWeibullBeta k / Ω) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  have hdiv2 : x * tableWeibullBeta k / Ω = (tableWeibullBeta k / Ω) * x := by ring
  rw [hdiv, hdiv_k, hdiv2, Real.mul_rpow (div_nonneg hβ.le hΩ.le) hx.le]
  have hpow : (tableWeibullBeta k / Ω) * (tableWeibullBeta k / Ω) ^ (k - 1) =
      (tableWeibullBeta k / Ω) ^ k := by
    rw [Real.rpow_sub (div_pos hβ hΩ), Real.rpow_one,
      mul_div_cancel₀ _ (div_pos hβ hΩ).ne']
  calc
    k * (tableWeibullBeta k / Ω) * ((tableWeibullBeta k / Ω) ^ (k - 1) * x ^ (k - 1)) *
        Real.exp (-(tableWeibullBeta k / Ω * x) ^ k) =
      k * ((tableWeibullBeta k / Ω) * (tableWeibullBeta k / Ω) ^ (k - 1)) * x ^ (k - 1) *
        Real.exp (-(tableWeibullBeta k / Ω * x) ^ k) := by ring
    _ = k * (tableWeibullBeta k / Ω) ^ k * x ^ (k - 1) *
        Real.exp (-(tableWeibullBeta k / Ω * x) ^ k) := by rw [hpow]

/-- For shape `k > 1` and `Ω > 0`, the Table 1 Weibull density tends to `0` as `x → 0⁺`. -/
theorem tendsto_tableWeibullPDFReal_zero_of_one_lt {k Ω : ℝ} (hk : 1 < k) (hΩ : 0 < Ω) :
    Filter.Tendsto (tableWeibullPDFReal k Ω) (𝓝[>] 0) (𝓝 0) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hβ : 0 < tableWeibullBeta k := tableWeibullBeta_pos hk0
  let lam := Ω / tableWeibullBeta k
  have hlam : 0 < lam := div_pos hΩ hβ
  have h1 : Continuous (fun x : ℝ ↦ (x / lam) ^ (k - 1)) :=
    (Real.continuous_rpow_const (sub_pos.mpr hk).le).comp (continuous_id.div_const lam)
  have h2 : Continuous (fun x : ℝ ↦ (x / lam) ^ k) :=
    (Real.continuous_rpow_const hk0.le).comp (continuous_id.div_const lam)
  have hcont : Continuous
      (fun x : ℝ ↦ (k / lam) * (x / lam) ^ (k - 1) * Real.exp (-(x / lam) ^ k)) := by
    fun_prop
  have hprod : Tendsto
      (fun x : ℝ ↦ (k / lam) * (x / lam) ^ (k - 1) * Real.exp (-(x / lam) ^ k))
      (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hk).ne'] using hcont.tendsto 0
  refine (hprod.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hx).symm

/-- The generalized Gamma normalizing factor `β = Γ((d + 1) / p) / Γ(d / p)` from Table 1, row 6. -/
noncomputable def tableGenGammaBeta (d p : ℝ) : ℝ :=
  Real.Gamma ((d + 1) / p) / Real.Gamma (d / p)

/-- Defining equation for `tableGenGammaBeta`. -/
theorem tableGenGammaBeta_def (d p : ℝ) :
    tableGenGammaBeta d p = Real.Gamma ((d + 1) / p) / Real.Gamma (d / p) :=
  rfl

/-- The Table 1 generalized Gamma fading density (row 6), bridged to
`TauCeti.Probability.generalizedGammaPDFReal`. -/
noncomputable def tableGenGammaPDFReal (d p Ω x : ℝ) : ℝ :=
  TauCeti.Probability.generalizedGammaPDFReal (d / p) p (Ω / tableGenGammaBeta d p) x

/-- Defining equation for `tableGenGammaPDFReal`. -/
theorem tableGenGammaPDFReal_def (d p Ω x : ℝ) :
    tableGenGammaPDFReal d p Ω x =
      TauCeti.Probability.generalizedGammaPDFReal (d / p) p (Ω / tableGenGammaBeta d p) x :=
  rfl

/-- The Table 1 generalized Gamma density vanishes at `x = 0`. -/
@[simp, grind =]
theorem tableGenGammaPDFReal_zero (d p Ω : ℝ) : tableGenGammaPDFReal d p Ω 0 = 0 :=
  TauCeti.Probability.generalizedGammaPDFReal_of_nonpos le_rfl

/-- For `d > 0` and `p > 0`, `tableGenGammaBeta d p > 0`. -/
theorem tableGenGammaBeta_pos {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    0 < tableGenGammaBeta d p := by
  unfold tableGenGammaBeta
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- On the positive half-line with `d > 0`, `p > 0`, and `Ω > 0`, `tableGenGammaPDFReal` matches
the explicit formula `(p (β / Ω)^d / Γ(d / p)) x^(d - 1) exp(-((β / Ω) x)^p)` in Table 1, row 6. -/
theorem tableGenGammaPDFReal_of_pos {d p Ω x : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hΩ : 0 < Ω) (hx : 0 < x) :
    tableGenGammaPDFReal d p Ω x =
      (p * (tableGenGammaBeta d p / Ω) ^ d / Real.Gamma (d / p)) * x ^ (d - 1) *
        Real.exp (-((tableGenGammaBeta d p / Ω) * x) ^ p) := by
  have hβ : 0 < tableGenGammaBeta d p := tableGenGammaBeta_pos hd hp
  have hs : 0 < Ω / tableGenGammaBeta d p := div_pos hΩ hβ
  rw [tableGenGammaPDFReal,
    TauCeti.Probability.generalizedGammaPDFReal_of_pos (div_pos hd hp) hp.ne' hs hx,
    abs_of_pos hp, div_mul_cancel₀ d hp.ne']
  have hdiv : x / (Ω / tableGenGammaBeta d p) = (tableGenGammaBeta d p / Ω) * x := by
    rw [div_div_eq_mul_div, mul_comm x, div_mul_eq_mul_div]
  have hdiv_p : p / (Ω / tableGenGammaBeta d p * Real.Gamma (d / p)) =
      (p / Real.Gamma (d / p)) * (tableGenGammaBeta d p / Ω) := by
    field_simp
  rw [hdiv, hdiv_p, Real.mul_rpow (div_nonneg hβ.le hΩ.le) hx.le]
  have hpow : (tableGenGammaBeta d p / Ω) * (tableGenGammaBeta d p / Ω) ^ (d - 1) =
      (tableGenGammaBeta d p / Ω) ^ d := by
    rw [Real.rpow_sub (div_pos hβ hΩ), Real.rpow_one,
      mul_div_cancel₀ _ (div_pos hβ hΩ).ne']
  calc
    p / Real.Gamma (d / p) * (tableGenGammaBeta d p / Ω) *
        ((tableGenGammaBeta d p / Ω) ^ (d - 1) * x ^ (d - 1)) *
        Real.exp (-(tableGenGammaBeta d p / Ω * x) ^ p) =
      (p * ((tableGenGammaBeta d p / Ω) * (tableGenGammaBeta d p / Ω) ^ (d - 1)) /
        Real.Gamma (d / p)) * x ^ (d - 1) *
        Real.exp (-(tableGenGammaBeta d p / Ω * x) ^ p) := by ring
    _ = (p * (tableGenGammaBeta d p / Ω) ^ d / Real.Gamma (d / p)) * x ^ (d - 1) *
        Real.exp (-((tableGenGammaBeta d p / Ω) * x) ^ p) := by rw [hpow]

/-- Table 1 row 6 (canonical `TauCeti` parameterization): for `a * c > 1`, `c > 0`, and `s > 0`,
`TauCeti.Probability.generalizedGammaPDFReal a c s` tends to `0` as `x → 0⁺`. -/
theorem tendsto_generalizedGammaPDFReal_zero {a c s : ℝ}
    (hac : 1 < a * c) (hc : 0 < c) (hs : 0 < s) :
    Filter.Tendsto (TauCeti.Probability.generalizedGammaPDFReal a c s) (𝓝[>] 0) (𝓝 0) := by
  have ha : 0 < a := by nlinarith
  have hpow1 : Continuous (fun x : ℝ ↦ (x / s) ^ (a * c - 1)) :=
    (Real.continuous_rpow_const (sub_pos.mpr hac).le).comp (continuous_id.div_const s)
  have hpow2 : Continuous (fun x : ℝ ↦ (x / s) ^ c) :=
    (Real.continuous_rpow_const hc.le).comp (continuous_id.div_const s)
  have hcont : Continuous
      (fun x : ℝ ↦ |c| / (s * Real.Gamma a) * (x / s) ^ (a * c - 1) *
        Real.exp (-(x / s) ^ c)) := by
    fun_prop
  have hlim : Tendsto
      (fun x : ℝ ↦ |c| / (s * Real.Gamma a) * (x / s) ^ (a * c - 1) *
        Real.exp (-(x / s) ^ c)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hac).ne'] using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hs hx).symm

/-- Table 1 row 6: for `d > 1`, `p > 0`, and `Ω > 0`, the Table 1 generalized Gamma density
`tableGenGammaPDFReal d p Ω` tends to `0` as `x → 0⁺`. -/
theorem tendsto_tableGenGammaPDFReal_zero {d p Ω : ℝ}
    (hd : 1 < d) (hp : 0 < p) (hΩ : 0 < Ω) :
    Filter.Tendsto (tableGenGammaPDFReal d p Ω) (𝓝[>] 0) (𝓝 0) := by
  have hβ : 0 < tableGenGammaBeta d p := tableGenGammaBeta_pos (zero_lt_one.trans hd) hp
  have hac : 1 < (d / p) * p := by rwa [div_mul_cancel₀ d hp.ne']
  exact tendsto_generalizedGammaPDFReal_zero hac hp (div_pos hΩ hβ)

/-- The canonical `TauCeti.Probability.logNormalPDFReal` vanishes at `x = 0` (Table 1, row 5). -/
theorem logNormalPDFReal_zero (μ : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.logNormalPDFReal μ v 0 = 0 :=
  TauCeti.Probability.logNormalPDFReal_of_nonpos le_rfl μ v

/-- As `x → 0⁺`, the Log-Normal density `TauCeti.Probability.logNormalPDFReal μ v x` tends to `0`
(Table 1 row 5 and Section 4.3, line 932). -/
theorem tendsto_logNormalPDFReal_zero {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    Filter.Tendsto (TauCeti.Probability.logNormalPDFReal μ v) (𝓝[>] 0) (𝓝 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  -- Substitute `u = μ - log x`, which tends to `+∞` as `x → 0⁺`.
  have hneg_log : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hu : Tendsto (fun x : ℝ ↦ μ + -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop hneg_log
  have hquad : Tendsto (fun u : ℝ ↦ u * (u / (2 * (v : ℝ)) - 1)) atTop atTop :=
    Tendsto.atTop_mul_atTop₀ tendsto_id
      ((tendsto_id.atTop_div_const h2v).atTop_add tendsto_const_nhds)
  have hquad_comp : Tendsto
      (fun x : ℝ ↦ -((μ + -Real.log x) * ((μ + -Real.log x) / (2 * (v : ℝ)) - 1)))
      (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (hquad.comp hu)
  have hexp_arg : Tendsto
      (fun x : ℝ ↦ -μ + -((μ + -Real.log x) * ((μ + -Real.log x) / (2 * (v : ℝ)) - 1)))
      (𝓝[>] 0) atBot :=
    tendsto_const_nhds.add_atBot hquad_comp
  have hexp : Tendsto
      (fun x : ℝ ↦ (√(2 * π * (v : ℝ)))⁻¹ *
        Real.exp (-μ + -((μ + -Real.log x) * ((μ + -Real.log x) / (2 * (v : ℝ)) - 1))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hexp_arg)
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_inv : x⁻¹ = Real.exp (-Real.log x) := by
    rw [Real.exp_neg, Real.exp_log hx]
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hx, mul_inv, hx_inv,
    mul_comm (Real.exp (-Real.log x)) ((√(2 * π * (v : ℝ)))⁻¹),
    mul_assoc ((√(2 * π * (v : ℝ)))⁻¹), ← Real.exp_add]
  congr 2
  ring

/-- The non-i.i.d. Log-Normal parameter schedule from Section 4.3 (line 970):
`σ_i = 1 / 2^(2 + (i mod 4))`. -/
noncomputable def nonIidLogNormalSigma (i : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (2 + (i % 4))

/-- Defining equation for `nonIidLogNormalSigma`. -/
theorem nonIidLogNormalSigma_def (i : ℕ) :
    nonIidLogNormalSigma i = 1 / (2 : ℝ) ^ (2 + (i % 4)) :=
  rfl

/-- The non-i.i.d. Log-Normal parameter schedule is periodic with period `4`. -/
@[simp, grind =]
theorem nonIidLogNormalSigma_periodic (i : ℕ) :
    nonIidLogNormalSigma (i + 4) = nonIidLogNormalSigma i := by
  simp [nonIidLogNormalSigma, Nat.add_mod_right]

/-- Every value in the non-i.i.d. Log-Normal parameter schedule is strictly positive. -/
theorem nonIidLogNormalSigma_pos (i : ℕ) : 0 < nonIidLogNormalSigma i := by
  unfold nonIidLogNormalSigma
  positivity

/-- The `κ`–`μ` fading channel probability density function from Table 1, row 7, expressed using
canonical `Real.besselI (μ - 1)` and vanishing at `x ≤ 0`.
(Note: in Table 1 row 7, `κ` appears in the prefactor denominator `κ^((μ - 1)/2)` while the text
writes `K` inside `exp` and `I_{μ-1}`; our formula tracks the written expression with both
`(κ, μ, K, Ω)` and `Real.besselI (μ - 1) (2 * μ * √(K * (K + 1) / Ω) * x)`.) -/
noncomputable def kappaMuPDFReal (κ μ K Ω x : ℝ) : ℝ :=
  if 0 < κ ∧ 0 < μ ∧ 0 ≤ K ∧ 0 < Ω ∧ 0 < x then
    (2 * μ * (K + 1) ^ ((1 + μ) / 2) * x ^ μ /
      (Ω ^ ((1 + μ) / 2) * κ ^ ((μ - 1) / 2))) *
      Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2) *
      Real.besselI (μ - 1) (2 * μ * Real.sqrt (K * (K + 1) / Ω) * x)
  else 0

/-- Defining equation for `kappaMuPDFReal`. -/
theorem kappaMuPDFReal_def (κ μ K Ω x : ℝ) :
    kappaMuPDFReal κ μ K Ω x =
      if 0 < κ ∧ 0 < μ ∧ 0 ≤ K ∧ 0 < Ω ∧ 0 < x then
        (2 * μ * (K + 1) ^ ((1 + μ) / 2) * x ^ μ /
          (Ω ^ ((1 + μ) / 2) * κ ^ ((μ - 1) / 2))) *
          Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2) *
          Real.besselI (μ - 1) (2 * μ * Real.sqrt (K * (K + 1) / Ω) * x)
      else 0 :=
  rfl

/-- The Table 1 `κ`–`μ` density vanishes at `x = 0`. -/
@[simp, grind =]
theorem kappaMuPDFReal_zero (κ μ K Ω : ℝ) : kappaMuPDFReal κ μ K Ω 0 = 0 := by
  simp [kappaMuPDFReal]

/-- On the valid positive domain (`κ > 0, μ > 0, K ≥ 0, Ω > 0, x > 0`), `kappaMuPDFReal` is
non-negative (`> 0` when `K > 0`). -/
theorem kappaMuPDFReal_nonneg (κ μ K Ω x : ℝ) : 0 ≤ kappaMuPDFReal κ μ K Ω x := by
  unfold kappaMuPDFReal
  split_ifs with h
  · obtain ⟨hκ, hμ, hK, hΩ, hx⟩ := h
    have hI : 0 ≤ Real.besselI (μ - 1) (2 * μ * Real.sqrt (K * (K + 1) / Ω) * x) := by
      rcases eq_or_lt_of_le hK with rfl | hK_pos
      · simp [Real.besselI_zero]
        split_ifs <;> norm_num
      · exact (Real.besselI_pos (by linarith) (by positivity)).le
    positivity
  · exact le_rfl

/-- Table 1 row 7: for `κ > 0`, `μ > 1 / 2`, `K ≥ 0`, and `Ω > 0`, the `κ`–`μ` fading density
tends to `0` as `x → 0⁺`. -/
theorem tendsto_kappaMuPDFReal_zero {κ μ K Ω : ℝ}
    (hκ : 0 < κ) (hμ : 1 / 2 < μ) (hK : 0 ≤ K) (hΩ : 0 < Ω) :
    Filter.Tendsto (kappaMuPDFReal κ μ K Ω) (𝓝[>] 0) (𝓝 0) := by
  have hμ0 : 0 < μ := by linarith
  let C : ℝ := 2 * μ * (K + 1) ^ ((1 + μ) / 2) / (Ω ^ ((1 + μ) / 2) * κ ^ ((μ - 1) / 2))
  let c : ℝ := 2 * μ * Real.sqrt (K * (K + 1) / Ω)
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hpow : Continuous (fun x : ℝ ↦ x ^ μ) := Real.continuous_rpow_const hμ0.le
    have hcont : Continuous (fun x : ℝ ↦
        C * x ^ μ * Real.exp (-μ * 0 - (0 + 1) / Ω * μ * x ^ 2) * Real.besselI (μ - 1) 0) := by
      fun_prop
    have hlim : Tendsto (fun x : ℝ ↦
        C * x ^ μ * Real.exp (-μ * 0 - (0 + 1) / Ω * μ * x ^ 2) * Real.besselI (μ - 1) 0)
        (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hμ0.ne'] using hcont.tendsto 0
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [kappaMuPDFReal_def, ite_eq_left ⟨hκ, hμ0, le_rfl, hΩ, hx⟩]
    have hmul : 2 * μ * Real.sqrt (0 * (0 + 1) / Ω) * x = 0 := by simp
    rw [hmul]
    dsimp only [C]
    ring
  · have hc_pos : 0 < c := by dsimp only [c]; positivity
    have h2μ1 : 0 < 2 * μ - 1 := by linarith
    have hcx : Tendsto (fun x : ℝ ↦ c * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun x : ℝ ↦ c * x) := continuous_const.mul continuous_id
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos hc_pos hx
    have hbessel : Tendsto
        (fun x : ℝ ↦ (c * x / 2) ^ (-(μ - 1)) * Real.besselI (μ - 1) (c * x))
        (𝓝[>] 0) (𝓝 (Real.Gamma ((μ - 1) + 1))⁻¹) :=
      (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero (μ - 1)).comp hcx
    have hpow_cont : Continuous (fun x : ℝ ↦ x ^ (2 * μ - 1)) :=
      Real.continuous_rpow_const h2μ1.le
    have hpref_cont : Continuous (fun x : ℝ ↦
        C * (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) *
          Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2)) := by
      fun_prop
    have hpref_lim : Tendsto (fun x : ℝ ↦
        C * (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) *
          Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦
          C * (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) *
            Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow h2μ1.ne'] using hpref_cont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ ↦
        C * (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) *
          Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2) *
          ((c * x / 2) ^ (-(μ - 1)) * Real.besselI (μ - 1) (c * x)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpref_lim.mul hbessel
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [kappaMuPDFReal_def, ite_eq_left ⟨hκ, hμ0, hK, hΩ, hx⟩]
    have hcancel : (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) * (c * x / 2) ^ (-(μ - 1)) = x ^ μ := by
      have hx' : 0 < x := hx
      have hc2_pos : 0 < c / 2 := div_pos hc_pos two_pos
      have hsplit : (c * x / 2) ^ (-(μ - 1)) = (c / 2) ^ (-(μ - 1)) * x ^ (-(μ - 1)) := by
        rw [mul_div_right_comm, Real.mul_rpow hc2_pos.le hx'.le]
      rw [hsplit]
      have h1 : (c / 2) ^ (μ - 1) * (c / 2) ^ (-(μ - 1)) = 1 := by
        rw [← Real.rpow_add hc2_pos, add_neg_cancel, Real.rpow_zero]
      have h2 : x ^ (2 * μ - 1) * x ^ (-(μ - 1)) = x ^ μ := by
        rw [← Real.rpow_add hx']
        congr 1
        ring
      calc
        (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) * ((c / 2) ^ (-(μ - 1)) * x ^ (-(μ - 1))) =
            ((c / 2) ^ (μ - 1) * (c / 2) ^ (-(μ - 1))) * (x ^ (2 * μ - 1) * x ^ (-(μ - 1))) := by
          ring
        _ = x ^ μ := by rw [h1, h2, one_mul]
    have hrearr :
        C * (c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) *
            Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2) *
            ((c * x / 2) ^ (-(μ - 1)) * Real.besselI (μ - 1) (c * x)) =
          C * ((c / 2) ^ (μ - 1) * x ^ (2 * μ - 1) * (c * x / 2) ^ (-(μ - 1))) *
            Real.exp (-μ * K - (K + 1) / Ω * μ * x ^ 2) * Real.besselI (μ - 1) (c * x) := by
      ring
    rw [hrearr, hcancel]
    dsimp only [C, c]
    ring

/-! ### 2. Section 4.2 Known Sum Distributions: Chi-Squared (`χ²`) and Lévy -/

/-! #### 2.1 Chi-Squared (`χ²`) Sum Law and Boundary Derivative Analysis -/

/-- Section 4.2 (line 869): if `X₁, …, Xₙ` are independent with `Xᵢ ~ χ²(rᵢ)`, then
their sum `Y = ∑_{i=1}^n Xᵢ` has distribution `χ²(∑_{i=1}^n rᵢ)`. -/
theorem chiSquaredMeasure_finSum_conv {n : ℕ} {r : Fin n → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiSquaredMeasure (r i)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (TauCeti.Probability.chiSquaredMeasure (∑ i : Fin n, r i)) P :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw

/-- Section 4.2 (lines 869, 894): if `X₁, …, Xₙ` are i.i.d. with `Xᵢ ~ χ²(r)`, then
their sum `Y = ∑_{i=1}^n Xᵢ` has distribution `χ²(n · r)`. -/
theorem chiSquaredMeasure_iid_conv (r : ℝ) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiSquaredMeasure r) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) * r)) P := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw

/-- Section 4.2 (`df = 2`, line 898): for `x ≥ 0`, the `χ²(2)` density equals
`(1 / 2) * exp(-x / 2)`. -/
theorem chiSquaredPDFReal_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Probability.chiSquaredPDFReal 2 x = (1 / 2) * Real.exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx]
  have h1 : (2 : ℝ) / 2 - 1 = 0 := by ring
  have h2 : (2 : ℝ) / 2 = 1 := by ring
  rw [h1, h2, Real.rpow_zero, Real.rpow_one, Real.Gamma_one]
  ring

/-- Section 4.2 (`df = 2`, line 898): for `x > 0`, the `χ²(2)` density equals
`(1 / 2) * exp(-x / 2)`. -/
theorem chiSquaredPDFReal_two_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 2 x = (1 / 2) * Real.exp (-x / 2) :=
  chiSquaredPDFReal_two_of_nonneg hx.le

/-- Section 4.2 (`df = 2`, line 898): `f₂(0) = 1 / 2 ≠ 0`. -/
theorem chiSquaredPDFReal_two_zero :
    TauCeti.Probability.chiSquaredPDFReal 2 0 = 1 / 2 := by
  rw [chiSquaredPDFReal_two_of_nonneg le_rfl]
  simp

/-- Section 4.2 (`df = 2`, line 898): `lim_{x → 0⁺} f₂(x) = 1 / 2`. -/
theorem tendsto_chiSquaredPDFReal_two_zero :
    Filter.Tendsto (TauCeti.Probability.chiSquaredPDFReal 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x / 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x / 2)) (𝓝 0) (𝓝 (1 / 2)) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (chiSquaredPDFReal_two_of_pos hx).symm

/-- Derivative of `y ↦ exp(-y / 2)` at `x`. -/
private theorem hasDerivAt_exp_neg_half (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y / 2)) (-(1 / 2 : ℝ) * Real.exp (-x / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2 : ℝ)) x := by
    simpa [neg_div] using (hasDerivAt_id x).neg.div_const (2 : ℝ)
  exact hlin.exp.congr_deriv (by ring)

/-- For `x > 0`, the derivative of `chiSquaredPDFReal 2` is `-(1 / 4) * exp(-x / 2)`. -/
theorem deriv_chiSquaredPDFReal_two_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (TauCeti.Probability.chiSquaredPDFReal 2) x = -(1 / 4) * Real.exp (-x / 2) := by
  have heq : TauCeti.Probability.chiSquaredPDFReal 2 =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-y / 2) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact chiSquaredPDFReal_two_of_pos hy
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-y / 2))
      (-(1 / 4) * Real.exp (-x / 2)) x :=
    ((hasDerivAt_exp_neg_half x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd.deriv

/-- Section 4.2 (`df = 2`, line 897): `lim_{x → 0⁺} f₂'(x) = -1 / 4`. -/
theorem tendsto_deriv_chiSquaredPDFReal_two_zero :
    Filter.Tendsto (deriv (TauCeti.Probability.chiSquaredPDFReal 2)) (𝓝[>] 0) (𝓝 (-(1 / 4))) := by
  have hcont : Continuous (fun x : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-x / 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-x / 2)) (𝓝 0) (𝓝 (-(1 / 4))) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_chiSquaredPDFReal_two_of_pos hx).symm

/-- Section 4.2 (`df = 3`, line 897): for `x > 0`, the `χ²(3)` density equals
`(1 / √(2π)) * x^(1 / 2) * exp(-x / 2)`. -/
theorem chiSquaredPDFReal_three_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 3 x =
      (1 / Real.sqrt (2 * Real.pi)) * x ^ ((1 : ℝ) / 2) * Real.exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
  have h1 : (3 : ℝ) / 2 - 1 = 1 / 2 := by ring
  have h2 : (3 : ℝ) / 2 = 1 / 2 + 1 := by ring
  have hGamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [h2, Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  rw [h1, hGamma, hpow2]
  have hsqrt : (2 * Real.sqrt 2) * (1 / 2 * Real.sqrt Real.pi) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul two_pos.le]
    ring
  rw [hsqrt]
  ring

/-- Section 4.2 (`df = 3`, line 897): `lim_{x → 0⁺} f₃(x) = 0`. -/
theorem tendsto_chiSquaredPDFReal_three_zero :
    Filter.Tendsto (TauCeti.Probability.chiSquaredPDFReal 3) (𝓝[>] 0) (𝓝 0) := by
  have hrpow_cont : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    Real.continuous_rpow_const one_half_pos.le
  have hcont : Continuous
      (fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * x ^ ((1 : ℝ) / 2) * Real.exp (-x / 2)) := by
    fun_prop
  have hlim : Tendsto
      (fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * x ^ ((1 : ℝ) / 2) * Real.exp (-x / 2))
      (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow one_half_pos.ne'] using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (chiSquaredPDFReal_three_of_pos hx).symm

/-- For `x > 0`, the derivative of `chiSquaredPDFReal 3` is
`(1 / (2 * √(2π))) * (x^(-1 / 2) - x^(1 / 2)) * exp(-x / 2)`. -/
theorem deriv_chiSquaredPDFReal_three_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (TauCeti.Probability.chiSquaredPDFReal 3) x =
      (1 / (2 * Real.sqrt (2 * Real.pi))) *
        (x ^ (-(1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2)) * Real.exp (-x / 2) := by
  have heq : TauCeti.Probability.chiSquaredPDFReal 3 =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * (y ^ ((1 : ℝ) / 2) * Real.exp (-y / 2)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [chiSquaredPDFReal_three_of_pos hy, mul_assoc]
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2)) x := by
    refine (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hd : HasDerivAt
      (fun y : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * (y ^ ((1 : ℝ) / 2) * Real.exp (-y / 2)))
      ((1 / (2 * Real.sqrt (2 * Real.pi))) *
        (x ^ (-(1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2)) * Real.exp (-x / 2)) x :=
    ((hd1.mul (hasDerivAt_exp_neg_half x)).const_mul
      (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)
  exact hd.deriv

/-- Section 4.2 (`df = 3`, line 897): `lim_{x → 0⁺} f₃'(x) = +∞`. -/
theorem tendsto_deriv_chiSquaredPDFReal_three_zero :
    Filter.Tendsto (deriv (TauCeti.Probability.chiSquaredPDFReal 3)) (𝓝[>] 0) Filter.atTop := by
  have hrpow_cont : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    Real.continuous_rpow_const one_half_pos.le
  have hrpow_lim : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow one_half_pos.ne'] using hrpow_cont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hrpow_top : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2)) (𝓝[>] 0) atTop := by
    have hinv : (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2)) =ᶠ[𝓝[>] 0]
        fun x : ℝ ↦ (x ^ ((1 : ℝ) / 2))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [neg_div, Real.rpow_neg hx.le]
    have hpos : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrpow_lim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos hx _
    exact (tendsto_inv_nhdsGT_zero.comp hpos).congr' hinv.symm
  have hrpow_zero : Tendsto (fun x : ℝ ↦ -x ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hrpow_lim.neg
  have hdiff : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2))
      (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using hrpow_top.atTop_add hrpow_zero
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x / 2)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hconst : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  have hmul : Tendsto
      (fun x : ℝ ↦ (1 / (2 * Real.sqrt (2 * Real.pi))) *
        (x ^ (-(1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2)) * Real.exp (-x / 2))
      (𝓝[>] 0) atTop :=
    Tendsto.atTop_mul_pos one_pos (hdiff.const_mul_atTop hconst) hexp
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_chiSquaredPDFReal_three_of_pos hx).symm

/-- Section 4.2 (`df = 4`, line 897): for `x > 0`, the `χ²(4)` density equals
`(1 / 4) * x * exp(-x / 2)`. -/
theorem chiSquaredPDFReal_four_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 4 x = (1 / 4) * x * Real.exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
  have h1 : (4 : ℝ) / 2 - 1 = 1 := by ring
  have h2 : (4 : ℝ) / 2 = 2 := by ring
  rw [h1, h2, Real.rpow_one, Real.Gamma_two]
  norm_num
  ring

/-- Section 4.2 (`df = 4`, line 897): `lim_{x → 0⁺} f₄(x) = 0`. -/
theorem tendsto_chiSquaredPDFReal_four_zero :
    Filter.Tendsto (TauCeti.Probability.chiSquaredPDFReal 4) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / 4 : ℝ) * x * Real.exp (-x / 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * x * Real.exp (-x / 2)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (chiSquaredPDFReal_four_of_pos hx).symm

/-- For `x > 0`, the derivative of `chiSquaredPDFReal 4` is
`(1 / 4) * (1 - x / 2) * exp(-x / 2)`. -/
theorem deriv_chiSquaredPDFReal_four_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (TauCeti.Probability.chiSquaredPDFReal 4) x =
      (1 / 4) * (1 - x / 2) * Real.exp (-x / 2) := by
  have heq : TauCeti.Probability.chiSquaredPDFReal 4 =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / 4 : ℝ) * (y * Real.exp (-y / 2)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [chiSquaredPDFReal_four_of_pos hy, mul_assoc]
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * (y * Real.exp (-y / 2)))
      ((1 / 4) * (1 - x / 2) * Real.exp (-x / 2)) x :=
    (((hasDerivAt_id x).mul (hasDerivAt_exp_neg_half x)).const_mul
      (1 / 4 : ℝ)).congr_deriv (by simp; ring)
  exact hd.deriv

/-- Section 4.2 (`df = 4`, line 897): `lim_{x → 0⁺} f₄'(x) = 1 / 4 ≠ 0`. -/
theorem tendsto_deriv_chiSquaredPDFReal_four_zero :
    Filter.Tendsto (deriv (TauCeti.Probability.chiSquaredPDFReal 4)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x / 2) * Real.exp (-x / 2)) := by
    fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x / 2) * Real.exp (-x / 2))
      (𝓝 0) (𝓝 (1 / 4)) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_chiSquaredPDFReal_four_of_pos hx).symm

/-- Section 4.2 (`df = 6`, line 897): for `x > 0`, the `χ²(6)` density equals
`(1 / 16) * x² * exp(-x / 2)`. -/
theorem chiSquaredPDFReal_six_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 6 x = (1 / 16) * x ^ 2 * Real.exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
  have h1 : (6 : ℝ) / 2 - 1 = ((2 : ℕ) : ℝ) := by norm_num
  have h2 : (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  have hGamma : Real.Gamma 3 = 2 := by
    have h3 : (3 : ℝ) = (2 : ℕ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  norm_num [hGamma]
  ring

/-- Section 4.2 (`df = 6`, line 897): `lim_{x → 0⁺} f₆(x) = 0`. -/
theorem tendsto_chiSquaredPDFReal_six_zero :
    Filter.Tendsto (TauCeti.Probability.chiSquaredPDFReal 6) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / 16 : ℝ) * x ^ 2 * Real.exp (-x / 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 16 : ℝ) * x ^ 2 * Real.exp (-x / 2)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (chiSquaredPDFReal_six_of_pos hx).symm

/-- For `x > 0`, the first derivative of `chiSquaredPDFReal 6` is
`(1 / 16) * (2 * x - x² / 2) * exp(-x / 2)`. -/
theorem deriv_chiSquaredPDFReal_six_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (TauCeti.Probability.chiSquaredPDFReal 6) x =
      (1 / 16) * (2 * x - x ^ 2 / 2) * Real.exp (-x / 2) := by
  have heq : TauCeti.Probability.chiSquaredPDFReal 6 =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / 16 : ℝ) * (y ^ 2 * Real.exp (-y / 2)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [chiSquaredPDFReal_six_of_pos hy, mul_assoc]
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 16 : ℝ) * (y ^ 2 * Real.exp (-y / 2)))
      ((1 / 16) * (2 * x - x ^ 2 / 2) * Real.exp (-x / 2)) x :=
    ((hd1.mul (hasDerivAt_exp_neg_half x)).const_mul (1 / 16 : ℝ)).congr_deriv (by ring)
  exact hd.deriv

/-- Section 4.2 (`df = 6`, line 897): `lim_{x → 0⁺} f₆'(x) = 0`. -/
theorem tendsto_deriv_chiSquaredPDFReal_six_zero :
    Filter.Tendsto (deriv (TauCeti.Probability.chiSquaredPDFReal 6)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 / 16 : ℝ) * (2 * x - x ^ 2 / 2) * Real.exp (-x / 2)) := by
    fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 16 : ℝ) * (2 * x - x ^ 2 / 2) * Real.exp (-x / 2))
      (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_chiSquaredPDFReal_six_of_pos hx).symm

/-- For `x > 0`, the second derivative of `chiSquaredPDFReal 6` is
`(1 / 16) * (2 - 2 * x + x² / 4) * exp(-x / 2)`. -/
theorem iteratedDeriv_two_chiSquaredPDFReal_six_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (TauCeti.Probability.chiSquaredPDFReal 6) x =
      (1 / 16) * (2 - 2 * x + x ^ 2 / 4) * Real.exp (-x / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (TauCeti.Probability.chiSquaredPDFReal 6) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / 16 : ℝ) * ((2 * y - y ^ 2 / 2) * Real.exp (-y / 2)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [deriv_chiSquaredPDFReal_six_of_pos hy, mul_assoc]
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y - y ^ 2 / 2) (2 - x) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      refine ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact hlin.sub hpow
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 16 : ℝ) * ((2 * y - y ^ 2 / 2) * Real.exp (-y / 2)))
      ((1 / 16) * (2 - 2 * x + x ^ 2 / 4) * Real.exp (-x / 2)) x :=
    ((hd1.mul (hasDerivAt_exp_neg_half x)).const_mul (1 / 16 : ℝ)).congr_deriv (by ring)
  exact hd.deriv

/-- Section 4.2 (`df = 6`, line 897): `lim_{x → 0⁺} f₆''(x) = 1 / 8 ≠ 0`. -/
theorem tendsto_iteratedDeriv_two_chiSquaredPDFReal_six_zero :
    Filter.Tendsto (iteratedDeriv 2 (TauCeti.Probability.chiSquaredPDFReal 6))
      (𝓝[>] 0) (𝓝 (1 / 8)) := by
  have hcont : Continuous
      (fun x : ℝ ↦ (1 / 16 : ℝ) * (2 - 2 * x + x ^ 2 / 4) * Real.exp (-x / 2)) := by
    fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 16 : ℝ) * (2 - 2 * x + x ^ 2 / 4) * Real.exp (-x / 2))
      (𝓝 0) (𝓝 (1 / 8)) := by
    have h0 : (1 / 16 : ℝ) * (2 - 2 * 0 + (0 : ℝ) ^ 2 / 4) * Real.exp (-0 / 2) = 1 / 8 := by
      norm_num
    exact h0 ▸ hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (iteratedDeriv_two_chiSquaredPDFReal_six_of_pos hx).symm

/-! #### 2.2 Lévy Distribution Sum Law and Exact Rare-Event CDF -/

/-- Principal complex square root factorization for the Lévy characteristic exponent with
nonnegative scale `c ≥ 0`. -/
private theorem complex_sqrt_neg_two_I_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    Complex.sqrt (-2 * Complex.I * (c : ℂ) * t) =
      (Real.sqrt c : ℂ) * Complex.sqrt (-2 * Complex.I * t) := by
  have hrew : -2 * Complex.I * (c : ℂ) * (t : ℂ) = (c : ℂ) * (-2 * Complex.I * (t : ℂ)) := by
    ring
  rw [hrew]
  exact (TauCeti.ofReal_mul_cpow hc (-2 * Complex.I * (t : ℂ)) 2⁻¹).trans
    (congrArg (· * Complex.sqrt (-2 * Complex.I * (t : ℂ)))
      (Complex.sqrt_of_nonneg (Complex.zero_le_real.2 hc)))

/-- Binary convolution closure of the Lévy distribution (Section 4.2, line 871):
`Lévy(m₁, c₁) ∗ Lévy(m₂, c₂) = Lévy(m₁ + m₂, (√c₁ + √c₂)²)`. -/
theorem levyMeasure_conv_levyMeasure {m₁ c₁ m₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (TauCeti.Probability.levyMeasure m₁ c₁).conv (TauCeti.Probability.levyMeasure m₂ c₂) =
      TauCeti.Probability.levyMeasure (m₁ + m₂) ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc₁ m₁
  let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc₂ m₂
  have hc12 : 0 < (Real.sqrt c₁ + Real.sqrt c₂) ^ 2 := by positivity
  let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc12 (m₁ + m₂)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, TauCeti.Probability.charFun_levyMeasure hc₁,
    TauCeti.Probability.charFun_levyMeasure hc₂,
    TauCeti.Probability.charFun_levyMeasure hc12, ← Complex.exp_add,
    complex_sqrt_neg_two_I_mul_of_nonneg hc₁.le,
    complex_sqrt_neg_two_I_mul_of_nonneg hc₂.le,
    complex_sqrt_neg_two_I_mul_of_nonneg hc12.le,
    Real.sqrt_sq (by positivity)]
  congr 1
  push_cast
  ring

/-- Finite-family sum law for independent Lévy random variables over any nonempty finite index set
`s : Finset ι`. -/
private theorem hasLaw_finsetSum_levyMeasure {ι : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.levyMeasure (μ i) (c i)) P)
    {s : Finset ι} (hs : s.Nonempty) :
    HasLaw (∑ i ∈ s, X i)
      (TauCeti.Probability.levyMeasure (∑ i ∈ s, μ i)
        ((∑ i ∈ s, Real.sqrt (c i)) ^ 2)) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sum_singleton, Real.sq_sqrt (hc a).le]
    exact hlaw a
  | cons a s ha hs ih =>
    have hsum_pos : 0 < ∑ j ∈ s, Real.sqrt (c j) :=
      Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (hc j)) hs
    have hsq_pos : 0 < (∑ j ∈ s, Real.sqrt (c j)) ^ 2 := sq_pos_of_pos hsum_pos
    let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure (hc a) (μ a)
    let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hsq_pos (∑ j ∈ s, μ j)
    have hadd :=
      (hindep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hlaw j).aemeasurable) ha).symm.hasLaw_add
        (hlaw a) ih
    rw [levyMeasure_conv_levyMeasure (hc a) hsq_pos,
      Real.sqrt_sq hsum_pos.le] at hadd
    simpa only [Finset.sum_cons] using hadd

/-- Section 4.2 (line 871): if `X₁, …, X_{n+1}` are independent with `Xᵢ ~ Lévy(μᵢ, cᵢ)` (`cᵢ > 0`),
then `Y = ∑_{i=1}^{n+1} Xᵢ` has law `Lévy(∑ μᵢ, (∑ √cᵢ)²)`. -/
theorem levyMeasure_finSum_conv {n : ℕ} {μ c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin (n + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.levyMeasure (μ i) (c i)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin (n + 1), X i ω)
      (TauCeti.Probability.levyMeasure (∑ i : Fin (n + 1), μ i)
        ((∑ i : Fin (n + 1), Real.sqrt (c i)) ^ 2)) P := by
  have hY : (fun ω ↦ ∑ i : Fin (n + 1), X i ω) = ∑ i : Fin (n + 1), X i := by
    funext ω
    exact (Fintype.sum_apply ω X).symm
  rw [hY]
  exact hasLaw_finsetSum_levyMeasure hc hindep hlaw Finset.univ_nonempty

/-- Section 4.2 i.i.d. Lévy sum law: for `n + 1` i.i.d. variables `Xᵢ ~ Lévy(m, c)` (`c > 0`),
their sum has law `Lévy((n + 1) m, (n + 1)² c)`. -/
theorem levyMeasure_iid_conv {m c : ℝ} (hc : 0 < c) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin (n + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.levyMeasure m c) P) :
    HasLaw (fun ω ↦ ∑ i : Fin (n + 1), X i ω)
      (TauCeti.Probability.levyMeasure (((n + 1 : ℕ) : ℝ) * m)
        ((((n + 1 : ℕ) : ℝ) ^ 2) * c)) P := by
  have h := levyMeasure_finSum_conv (μ := fun _ ↦ m) (c := fun _ ↦ c) (fun _ ↦ hc) hindep hlaw
  have hsum_m : (∑ _i : Fin (n + 1), m) = ((n + 1 : ℕ) : ℝ) * m := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hscale : (∑ _i : Fin (n + 1), Real.sqrt c) ^ 2 = (((n + 1 : ℕ) : ℝ) ^ 2) * c := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt hc.le]
  rwa [hsum_m, hscale] at h

/-- Section 4.1.2 (lines 831–832): for 16 i.i.d. random variables `Xᵢ ~ Lévy(0, 1 / 10)`, their
sum `Y = ∑_{i=1}^{16} Xᵢ` has exact law `Lévy(0, 256 / 10)` (i.e., `Lévy(0, 25.6)`). -/
theorem levyMeasure_sixteen_iid_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 16 → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.levyMeasure 0 (1 / 10)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin 16, X i ω)
      (TauCeti.Probability.levyMeasure 0 (256 / 10)) P := by
  have h := levyMeasure_iid_conv (m := 0) (c := 1 / 10) (by norm_num) 15 hindep hlaw
  have hm : (((15 + 1 : ℕ) : ℝ) * 0) = 0 := by norm_num
  have hc : ((((15 + 1 : ℕ) : ℝ) ^ 2) * (1 / 10)) = 256 / 10 := by norm_num
  rwa [hm, hc] at h

/-- Section 4.1.2 (line 833): the exact left-tail rare-event probability for the sum
`Y ~ Lévy(0, 25.6)` of 16 i.i.d. `Lévy(0, 0.1)` variables at threshold `γ > 0` is
`cdf(Y)(γ) = erfc(√(12.8 / γ))`. -/
theorem cdf_levyMeasure_sixteen_iid {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.cdf (TauCeti.Probability.levyMeasure 0 (256 / 10)) γ =
      TauCeti.Real.erfc (Real.sqrt ((128 / 10) / γ)) := by
  rw [TauCeti.Probability.cdf_levyMeasure_eq (by norm_num : (0 : ℝ) < 256 / 10) 0 γ,
    ite_eq_right (not_le.mpr hγ)]
  congr 2
  ring

end Papers.arxiv_2405_01465
