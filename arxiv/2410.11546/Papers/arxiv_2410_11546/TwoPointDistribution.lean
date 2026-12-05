module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.HypergeometricAsymptotics
public import Papers.arxiv_2410_11546.WienerConstruction

import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2410_11546.MandelbrotIntegral
import Papers.arxiv_2410_11546.Preliminaries
import Papers.arxiv_2410_11546.RandomExponentFBM
import Papers.arxiv_2410_11546.RandomExponentRLFBM
import Papers.arxiv_2410_11546.RiemannLiouvilleFBM
import TauCeti.Probability.Moments.Covariance

/-!
# Two-Point Hurst Distribution and Concrete Witness (`arXiv:2410.11546`, Section V)

This module formalizes Section V of Woszczek, Wyłomańska, and Chechkin (`arXiv:2410.11546v1`)
when the random Hurst exponent `H` has the two-point law
`twoPointLaw H₁ H₂ p = p • δ_{H₁} + (1 - p) • δ_{H₂}` (`0 < H₁ < H₂ < 1`, `0 < p < 1`),
constructs a concrete product-space witness jointly inhabiting every standing assumption of
Sections IV–V, and exhibits a concrete counterexample to the missing normalization prefactors in
the printed autocovariance equation `\label{coviitp}` alongside its repaired exact identity. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isProbabilityMeasure_twoPointLaw`, `integral_twoPointLaw`, `integral_comp_twoPointLaw`,
  `momentGenFun_twoPointLaw`, `not_ae_const_of_twoPointLaw`: two-point probability law,
  moment-generating function, and non-degeneracy (`H₁ < H₂`, `0 < p < 1`).
* `not_isErgodicProcess_unitIncrementSeq_fbmRE_twoPoint`,
  `not_isStationaryProcess_unitIncrementSeq_rlFbmRE_twoPoint`,
  `not_isErgodicProcess_unitIncrementSeq_rlFbmRE_twoPoint`: non-ergodicity and non-stationarity of
  unit increments under a non-degenerate two-point Hurst law.
* `longRatioSmallLagFilter`, `longRatioLargeLagFilter`, `shortRatioSmallLagFilter`,
  `shortRatioLargeLagFilter`: joint non-vacuous (`NeBot`) ratio/lag asymptotic filters.
* `integral_fbmRE_sq_twoPoint`, `integral_rlFbmRE_sq_twoPoint`,
  `isEquivalent_integral_fbmRE_sq_twoPoint_short`, `isEquivalent_integral_fbmRE_sq_twoPoint_long`,
  `isEquivalent_integral_rlFbmRE_sq_twoPoint_short`,
  `isEquivalent_integral_rlFbmRE_sq_twoPoint_long`: second moments and accelerating-diffusion
  asymptotics.
* `covariance_fbmRE_twoPoint`, `covariance_rlFbmRE_twoPoint`, `covariance_rlFbmRE_twoPoint_eq_sqrt`,
  `isEquivalent_covariance_fbmRE_twoPoint_short`, `isEquivalent_covariance_fbmRE_twoPoint_long`,
  `isEquivalent_covariance_rlFbmRE_twoPoint_short`,
  `isEquivalent_covariance_rlFbmRE_twoPoint_long`: exact and asymptotic autocovariances
  (`\label{covtp}`, repaired `\label{coviitp}`).
* `integral_tamsd_fbmRE_twoPoint`, `integral_tamsd_rlFbmRE_twoPoint`,
  `isEquivalent_integral_tamsd_fbmRE_twoPoint_short`,
  `isEquivalent_integral_tamsd_fbmRE_twoPoint_long`,
  `isEquivalent_integral_tamsd_rlFbmRE_twoPoint_short`,
  `isEquivalent_integral_tamsd_rlFbmRE_twoPoint_long`: expected TAMSD formulas and asymptotics.
* `integral_increment_sq_fbmRE_twoPoint`, `integral_increment_sq_rlFbmRE_twoPoint`,
  `isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short`,
  `isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long`: increment second moments and
  asymptotics.
* `TwoPointSpace`, `twoPointMeasure`, `twoPointB₁`, `twoPointB₂`, `twoPointH`,
  `exists_twoPoint_joint_witness`, `coviitp_printed_eq_false_counterexample`: concrete
  intended-domain witness and counterexample to Eq. `\label{coviitp}`.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Two-point law and MGF (`\label{tppdf}`, `main.tex:539-547`):
    `isProbabilityMeasure_twoPointLaw`, `integral_twoPointLaw`, `momentGenFun_twoPointLaw`.
  - Section V.1 (`\label{msdfbmretpasympt}`, `main.tex:548-563`):
    `integral_fbmRE_sq_twoPoint`, `integral_rlFbmRE_sq_twoPoint`,
    `isEquivalent_integral_fbmRE_sq_twoPoint_short`, `isEquivalent_integral_fbmRE_sq_twoPoint_long`,
    `isEquivalent_integral_rlFbmRE_sq_twoPoint_short`,
    `isEquivalent_integral_rlFbmRE_sq_twoPoint_long`.
  - Section V.2 (`\label{covtp}`, `main.tex:564-613`):
    `covariance_fbmRE_twoPoint`, `covariance_rlFbmRE_twoPoint`,
    `covariance_rlFbmRE_twoPoint_eq_sqrt`, `isEquivalent_covariance_fbmRE_twoPoint_short`,
    `isEquivalent_covariance_fbmRE_twoPoint_long`, `isEquivalent_covariance_rlFbmRE_twoPoint_short`,
    `isEquivalent_covariance_rlFbmRE_twoPoint_long`, `coviitp_printed_eq_false_counterexample`.
  - Section V.3 (`\label{emtamsdtp}`,
    `main.tex:630-660`): `integral_tamsd_fbmRE_twoPoint`, `integral_tamsd_rlFbmRE_twoPoint`,
    `isEquivalent_integral_tamsd_fbmRE_twoPoint_short`,
    `isEquivalent_integral_tamsd_fbmRE_twoPoint_long`,
    `isEquivalent_integral_tamsd_rlFbmRE_twoPoint_short`,
    `isEquivalent_integral_tamsd_rlFbmRE_twoPoint_long`.
  - Section V.4 (`\label{tpincrementsvarfbmre}`, `main.tex:676-699`):
    `integral_increment_sq_fbmRE_twoPoint`,
    `isEquivalent_integral_increment_sq_fbmRE_twoPoint_short`,
    `isEquivalent_integral_increment_sq_fbmRE_twoPoint_long`,
    `integral_increment_sq_rlFbmRE_twoPoint`,
    `isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short`,
    `isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long`.

## Formalization Notes

* Equation `\label{coviitp}` (`main.tex:570-574`) omits the factor `2 * Hᵢ / (Hᵢ + 1 / 2)` from
  both terms `i = 1, 2`. We exhibit a concrete counterexample in
  `coviitp_printed_eq_false_counterexample` (`H₁ = 1 / 4`, `H₂ = 1 / 3`, `p = 1 / 2`, `t = 1`,
  `τ = 1`) and prove the repaired identity in `covariance_rlFbmRE_twoPoint` and
  `covariance_rlFbmRE_twoPoint_eq_sqrt`. Note also the typographical slip in `main.tex:655`
  (`for \frac{1}{2}, \tau >> 1`, meaning `for \tau >> 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Two-Point Law Integration, MGF, and Non-Degeneracy -/

/-- For `0 ≤ p ≤ 1`, `twoPointLaw H₁ H₂ p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointLaw {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointLaw H₁ H₂ p) := by
  refine ⟨?_⟩
  rw [twoPointLaw_def, add_apply, smul_apply, smul_apply]
  have h1 : (Measure.dirac H₁) Set.univ = 1 := measure_univ
  have h2 : (Measure.dirac H₂) Set.univ = 1 := measure_univ
  rw [h1, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Integration against `twoPointLaw H₁ H₂ p`: `∫ h, f h ∂(twoPointLaw H₁ H₂ p) =
p * f H₁ + (1 - p) * f H₂`. -/
theorem integral_twoPointLaw {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ h, f h ∂(twoPointLaw H₁ H₂ p) = p * f H₁ + (1 - p) * f H₂ := by
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac H₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac H₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [twoPointLaw_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Integration of `ω ↦ f (H ω)` when `P.map H = twoPointLaw H₁ H₂ p` (`0 ≤ p ≤ 1`). -/
theorem integral_comp_twoPointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (hH_meas : Measurable H) {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmapH : P.map H = twoPointLaw H₁ H₂ p) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (H ω) ∂P = p * f H₁ + (1 - p) * f H₂ := by
  rw [← integral_map hH_meas.aemeasurable hf.aestronglyMeasurable, hmapH]
  exact integral_twoPointLaw hp0 hp1 f

/-- Moment-generating function (`\label{tppdf}`, `main.tex:545-547`): when `H` has two-point law
`twoPointLaw H₁ H₂ p`, `momentGenFun P H s = p * Real.exp (H₁ * s) + (1 - p) * Real.exp (H₂ * s)`.
-/
theorem momentGenFun_twoPointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (hH_meas : Measurable H) {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmapH : P.map H = twoPointLaw H₁ H₂ p) (s : ℝ) :
    momentGenFun P H s = p * Real.exp (H₁ * s) + (1 - p) * Real.exp (H₂ * s) := by
  rw [momentGenFun_apply]
  have hf : Measurable (fun h : ℝ ↦ Real.exp (s * h)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  rw [integral_comp_twoPointLaw hH_meas hp0 hp1 hmapH hf]
  simp only [mul_comm s]

/-- A two-point random variable with `H₁ ≠ H₂` and `0 < p < 1` is not almost-surely constant. -/
theorem not_ae_const_of_twoPointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (hH_meas : Measurable H) {H₁ H₂ p : ℝ} (hH₁₂ : H₁ ≠ H₂)
    (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p) :
    ¬ ∃ c : ℝ, H =ᵐ[P] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hzero : (P.map H) {c}ᶜ = 0 := by
    rw [Measure.map_apply hH_meas (measurableSet_singleton c).compl]
    exact ae_iff.mp hc
  rw [hmapH, twoPointLaw_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul] at hzero
  have hleft : ENNReal.ofReal p * Measure.dirac H₁ {c}ᶜ = 0 :=
    le_antisymm (hzero ▸ le_self_add) zero_le
  have hright : ENNReal.ofReal (1 - p) * Measure.dirac H₂ {c}ᶜ = 0 :=
    le_antisymm (hzero ▸ le_add_self) zero_le
  rcases mul_eq_zero.mp hleft with hp_z | hd1
  · exact absurd (ENNReal.ofReal_eq_zero.mp hp_z) (not_le.mpr hp0)
  · rcases mul_eq_zero.mp hright with h1p_z | hd2
    · exact absurd (ENNReal.ofReal_eq_zero.mp h1p_z) (not_le.mpr (sub_pos.mpr hp1))
    · have h1c : H₁ = c := by
        by_contra hne
        rw [Measure.dirac_apply' _ (measurableSet_singleton c).compl,
          Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hne)] at hd1
        exact one_ne_zero hd1
      have h2c : H₂ = c := by
        by_contra hne
        rw [Measure.dirac_apply' _ (measurableSet_singleton c).compl,
          Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hne)] at hd2
        exact one_ne_zero hd2
      exact hH₁₂ (h1c.trans h2c.symm)

/-- Under a non-degenerate two-point law (`H₁ < H₂`, `0 < p < 1`), the unit-increment sequence of
`fbmRE B₁ B₂ H` is not ergodic. -/
theorem not_isErgodicProcess_unitIncrementSeq_fbmRE_twoPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) {H₁ H₂ p : ℝ}
    (hH₁₂ : H₁ < H₂) (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p) :
    ¬ IsErgodicProcess (unitIncrementSeq (fbmRE B₁ B₂ H)) P := by
  intro herg
  exact not_ae_const_of_twoPointLaw hH_meas hH₁₂.ne hp0 hp1 hmapH
    ((isErgodicProcess_unitIncrementSeq_fbmRE_iff hB₁ hB₂ hindepB hH_meas hH_mem hindepH).mp herg)

/-- Under a non-degenerate two-point law (`H₁ < H₂`, `0 < p < 1`), the unit-increment sequence of
`rlFbmRE B H` is neither strictly stationary nor ergodic. -/
theorem not_isStationaryProcess_and_not_isErgodicProcess_unitIncrementSeq_rlFbmRE_twoPoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {H₁ H₂ p : ℝ} (hH₁₂ : H₁ < H₂) (hp0 : 0 < p) (hp1 : p < 1)
    (hmapH : P.map H = twoPointLaw H₁ H₂ p) :
    ¬ IsStationaryProcess (unitIncrementSeq (rlFbmRE B H)) P ∧
      ¬ IsErgodicProcess (unitIncrementSeq (rlFbmRE B H)) P := by
  have hne : ¬ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := fun hae ↦
    not_ae_const_of_twoPointLaw hH_meas hH₁₂.ne hp0 hp1 hmapH ⟨1 / 2, hae⟩
  exact ⟨not_isStationaryProcess_unitIncrementSeq_rlFbmRE hB hH_meas hH_mem hindep hne,
    not_isErgodicProcess_unitIncrementSeq_rlFbmRE hB hH_meas hH_mem hindep hne⟩

/-! ### 2. Joint Asymptotic Filters and Power-Law Dominance Helpers -/

/-- Joint long-time ratio and small-lag filter (`T / τ → +∞` and `τ → 0⁺` with `0 < τ, T`). -/
noncomputable def longRatioSmallLagFilter : Filter (ℝ × ℝ) :=
  longRatioFilter ⊓ Filter.comap Prod.snd (𝓝[>] 0)

/-- Definitional expansion of `longRatioSmallLagFilter`. -/
theorem longRatioSmallLagFilter_def : longRatioSmallLagFilter =
    longRatioFilter ⊓ Filter.comap Prod.snd (𝓝[>] 0) := by rfl

/-- Joint long-time ratio and large-lag filter (`T / τ → +∞` and `τ → +∞` with `0 < τ, T`). -/
noncomputable def longRatioLargeLagFilter : Filter (ℝ × ℝ) :=
  longRatioFilter ⊓ Filter.comap Prod.snd atTop

/-- Definitional expansion of `longRatioLargeLagFilter`. -/
theorem longRatioLargeLagFilter_def : longRatioLargeLagFilter =
    longRatioFilter ⊓ Filter.comap Prod.snd atTop := by rfl

/-- Joint short-time ratio and small-lag filter (`t / τ → 0⁺` and `τ → 0⁺` with `0 < t, τ`). -/
noncomputable def shortRatioSmallLagFilter : Filter (ℝ × ℝ) :=
  shortRatioFilter ⊓ Filter.comap Prod.snd (𝓝[>] 0)

/-- Definitional expansion of `shortRatioSmallLagFilter`. -/
theorem shortRatioSmallLagFilter_def : shortRatioSmallLagFilter =
    shortRatioFilter ⊓ Filter.comap Prod.snd (𝓝[>] 0) := by rfl

/-- Joint short-time ratio and large-lag filter (`t / τ → 0⁺` and `τ → +∞` with `0 < t, τ`). -/
noncomputable def shortRatioLargeLagFilter : Filter (ℝ × ℝ) :=
  shortRatioFilter ⊓ Filter.comap Prod.snd atTop

/-- Definitional expansion of `shortRatioLargeLagFilter`. -/
theorem shortRatioLargeLagFilter_def : shortRatioLargeLagFilter =
    shortRatioFilter ⊓ Filter.comap Prod.snd atTop := by rfl

private lemma tendsto_longRatioFilter {α : Type*} {l : Filter α} {f : α → ℝ × ℝ}
    (hratio : Tendsto (fun x ↦ (f x).1 / (f x).2) l atTop)
    (hpos : ∀ᶠ x in l, 0 < (f x).1 ∧ 0 < (f x).2) :
    Tendsto f l longRatioFilter := by
  rw [longRatioFilter_def]
  exact Filter.tendsto_inf.mpr
    ⟨Filter.tendsto_comap_iff.mpr hratio, Filter.tendsto_principal.mpr hpos⟩

private lemma tendsto_shortRatioFilter {α : Type*} {l : Filter α} {f : α → ℝ × ℝ}
    (hratio : Tendsto (fun x ↦ (f x).1 / (f x).2) l (𝓝[>] 0))
    (hpos : ∀ᶠ x in l, 0 < (f x).1 ∧ 0 < (f x).2) :
    Tendsto f l shortRatioFilter := by
  rw [shortRatioFilter_def]
  exact Filter.tendsto_inf.mpr
    ⟨Filter.tendsto_comap_iff.mpr hratio, Filter.tendsto_principal.mpr hpos⟩

/-- Non-vacuity (`NeBot`) of `longRatioSmallLagFilter`, witnessed by `x ↦ (1, x)` as `x → 0⁺`. -/
instance instNeBotLongRatioSmallLagFilter : longRatioSmallLagFilter.NeBot := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have ht_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hratio : Tendsto (fun x : ℝ ↦ ((1 : ℝ), x).1 / ((1 : ℝ), x).2) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun x : ℝ ↦ ((1 : ℝ), x)) (𝓝[>] 0) longRatioFilter :=
    tendsto_longRatioFilter hratio (ht_pos.mono fun x hx ↦ ⟨zero_lt_one, hx⟩)
  rw [longRatioSmallLagFilter_def]
  exact (Filter.tendsto_inf.mpr ⟨h1, Filter.tendsto_comap_iff.mpr
    (show Tendsto (Prod.snd ∘ fun x : ℝ ↦ ((1 : ℝ), x)) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)⟩).neBot

/-- Non-vacuity (`NeBot`) of `longRatioLargeLagFilter`, witnessed by `x ↦ (x ^ 2, x)` as `x → +∞`.
-/
instance instNeBotLongRatioLargeLagFilter : longRatioLargeLagFilter.NeBot := by
  have ht_pos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hratio : Tendsto (fun x : ℝ ↦ (x ^ 2, x).1 / (x ^ 2, x).2) atTop atTop :=
    tendsto_id.congr' (ht_pos.mono fun x hx ↦ by
      dsimp only [id_eq]; rw [sq, mul_div_cancel_right₀ x hx.ne'])
  have h1 : Tendsto (fun x : ℝ ↦ (x ^ 2, x)) atTop longRatioFilter :=
    tendsto_longRatioFilter hratio (ht_pos.mono fun x hx ↦ ⟨sq_pos_of_pos hx, hx⟩)
  rw [longRatioLargeLagFilter_def]
  exact (Filter.tendsto_inf.mpr ⟨h1, Filter.tendsto_comap_iff.mpr
    (show Tendsto (Prod.snd ∘ fun x : ℝ ↦ (x ^ 2, x)) atTop atTop from tendsto_id)⟩).neBot

/-- Non-vacuity (`NeBot`) of `shortRatioSmallLagFilter`, witnessed by `x ↦ (x ^ 2, x)` as `x → 0⁺`.
-/
instance instNeBotShortRatioSmallLagFilter : shortRatioSmallLagFilter.NeBot := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have ht_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hratio : Tendsto (fun x : ℝ ↦ (x ^ 2, x).1 / (x ^ 2, x).2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_id.congr' (ht_pos.mono fun x hx ↦ by
      dsimp only [id_eq]; rw [sq, mul_div_cancel_right₀ x hx.ne'])
  have h1 : Tendsto (fun x : ℝ ↦ (x ^ 2, x)) (𝓝[>] 0) shortRatioFilter :=
    tendsto_shortRatioFilter hratio (ht_pos.mono fun x hx ↦ ⟨sq_pos_of_pos hx, hx⟩)
  rw [shortRatioSmallLagFilter_def]
  exact (Filter.tendsto_inf.mpr ⟨h1, Filter.tendsto_comap_iff.mpr
    (show Tendsto (Prod.snd ∘ fun x : ℝ ↦ (x ^ 2, x)) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)⟩).neBot

/-- Non-vacuity (`NeBot`) of `shortRatioLargeLagFilter`, witnessed by `x ↦ (1, x)` as `x → +∞`. -/
instance instNeBotShortRatioLargeLagFilter : shortRatioLargeLagFilter.NeBot := by
  have ht_pos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hratio : Tendsto (fun x : ℝ ↦ ((1 : ℝ), x).1 / ((1 : ℝ), x).2) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ht_pos.mono fun x hx ↦ by dsimp only; exact div_pos zero_lt_one hx⟩
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x : ℝ ↦ ((1 : ℝ), x)) atTop shortRatioFilter :=
    tendsto_shortRatioFilter hratio (ht_pos.mono fun x hx ↦ ⟨zero_lt_one, hx⟩)
  rw [shortRatioLargeLagFilter_def]
  exact (Filter.tendsto_inf.mpr ⟨h1, Filter.tendsto_comap_iff.mpr
    (show Tendsto (Prod.snd ∘ fun x : ℝ ↦ ((1 : ℝ), x)) atTop atTop from tendsto_id)⟩).neBot

private lemma longRatioSmallLagFilter_le : longRatioSmallLagFilter ≤ longRatioFilter :=
  inf_le_left

private lemma longRatioLargeLagFilter_le : longRatioLargeLagFilter ≤ longRatioFilter :=
  inf_le_left

private lemma shortRatioSmallLagFilter_le : shortRatioSmallLagFilter ≤ shortRatioFilter :=
  inf_le_left

private lemma shortRatioLargeLagFilter_le : shortRatioLargeLagFilter ≤ shortRatioFilter :=
  inf_le_left

private lemma tendsto_snd_longRatioSmallLagFilter :
    Tendsto Prod.snd longRatioSmallLagFilter (𝓝[>] 0) :=
  tendsto_comap.mono_left inf_le_right

private lemma tendsto_snd_longRatioLargeLagFilter :
    Tendsto Prod.snd longRatioLargeLagFilter atTop :=
  tendsto_comap.mono_left inf_le_right

private lemma tendsto_snd_shortRatioSmallLagFilter :
    Tendsto Prod.snd shortRatioSmallLagFilter (𝓝[>] 0) :=
  tendsto_comap.mono_left inf_le_right

private lemma tendsto_snd_shortRatioLargeLagFilter :
    Tendsto Prod.snd shortRatioLargeLagFilter atTop :=
  tendsto_comap.mono_left inf_le_right

private lemma isLittleO_rpow_nhdsGT {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ b) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ a) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hpos : (0 : ℝ) < b - a := sub_pos.mpr hab
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (b - a)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hpos.le).continuousAt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hpos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_sub ht]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht _).ne'

private lemma isLittleO_rpow_atTop {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ a) =o[atTop] (fun t : ℝ ↦ t ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun t : ℝ ↦ t ^ (a - b)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (show (0 : ℝ) < -(a - b) by linarith) |>.congr fun t ↦ by
        simp
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub ht]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    exact absurd h0 (Real.rpow_pos_of_pos ht _).ne'

private lemma isEquivalent_const_mul {α : Type*} {l : Filter α} {f g : α → ℝ} (c : ℝ)
    (h : f ~[l] g) : (fun x ↦ c * f x) ~[l] (fun x ↦ c * g x) :=
  Asymptotics.IsEquivalent.refl.mul h

private lemma isEquivalent_twoPoint_rpow_nhdsGT {c₁ c₂ a b : ℝ} (hc₁ : c₁ ≠ 0) (hab : a < b) :
    (fun t : ℝ ↦ c₁ * t ^ a + c₂ * t ^ b) ~[𝓝[>] 0] (fun t : ℝ ↦ c₁ * t ^ a) :=
  isEquivalent_add_left_of_isLittleO (Asymptotics.IsEquivalent.refl)
    (Asymptotics.IsEquivalent.refl)
    (((isLittleO_rpow_nhdsGT hab).const_mul_left c₂).const_mul_right hc₁)

private lemma isEquivalent_twoPoint_rpow_atTop {c₁ c₂ a b : ℝ} (hc₂ : c₂ ≠ 0) (hab : a < b) :
    (fun t : ℝ ↦ c₁ * t ^ a + c₂ * t ^ b) ~[atTop] (fun t : ℝ ↦ c₂ * t ^ b) :=
  isEquivalent_add_right_of_isLittleO (Asymptotics.IsEquivalent.refl)
    (Asymptotics.IsEquivalent.refl)
    (((isLittleO_rpow_atTop hab).const_mul_left c₁).const_mul_right hc₂)

private lemma rlIncrementIntegral_two_mul_tendsto_twoPoint {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H)) := by
  have hlim := (tendsto_rlIncrementIntegral_one_atTop hH0 hH1).const_mul (2 * H)
  have heq : 2 * H * (Real.Gamma (H + 1 / 2) ^ 2 /
      (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))) = rlAsymptoticConst H := by
    rw [rlAsymptoticConst_apply, mul_div_assoc']
  rwa [heq] at hlim

private lemma isEquivalent_rlCovFormula_long {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ rlCovFormula H p.1 p.2) ~[longRatioFilter]
      (fun p ↦ rlCovLongAsymptotic H p.1 p.2) :=
  isEquivalent_rlCovFormula_long_of_tendsto hH0
    (rlIncrementIntegral_two_mul_tendsto_twoPoint hH0 hH1)

private lemma isEquivalent_rlTamsdFormula_long {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ rlTamsdFormula H p.1 p.2) ~[longRatioFilter]
      (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) :=
  isEquivalent_rlTamsdFormula_long_of_tendsto hH0 hH1
    (rlIncrementIntegral_two_mul_tendsto_twoPoint hH0 hH1)

private lemma isEquivalent_rlIncrementVarFormula_long {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ rlIncrementVarFormula H p.1 p.2) ~[longRatioFilter]
      (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) := by
  have hc_pos : 0 < rlAsymptoticConst H := rlAsymptoticConst_pos hH0 hH1
  rw [isEquivalent_iff_tendsto_one]
  · have htend := ((rlIncrementIntegral_two_mul_tendsto_twoPoint hH0 hH1).comp
      tendsto_ratio_longRatioFilter).div_const (rlAsymptoticConst H)
    rw [div_self hc_pos.ne'] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_pos_longRatioFilter] with p hp
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [rlIncrementVarFormula_eq_incrementIntegral hH0 hp.1.le hp.2, ← rlIncrementIntegral_eq_div]
    field_simp [(Real.rpow_pos_of_pos hp.2 (2 * H)).ne', hc_pos.ne']
  · filter_upwards [eventually_pos_longRatioFilter] with p hp
    exact (mul_pos hc_pos (Real.rpow_pos_of_pos hp.2 (2 * H))).ne'

/-! ### 3. Section V.1: Second Moment of the Process and Accelerating Diffusion -/

section SecondMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
  (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
  {H₁ H₂ p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p)
include hH_meas hH_mem hp0 hp1 hmapH

/-- Second moment of FBMRE under a two-point Hurst exponent (`main.tex:550-552`):
`∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = p * t ^ (2 * H₁) + (1 - p) * t ^ (2 * H₂)`. -/
theorem integral_fbmRE_sq_twoPoint {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (t : ℝ≥0) :
    ∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = p * (t : ℝ) ^ (2 * H₁) + (1 - p) * (t : ℝ) ^ (2 * H₂) := by
  rw [integral_fbmRE_sq hB₁ hB₂ hindepB hH_meas hH_mem hindepH t]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_const.pow (measurable_const.mul measurable_id))

/-- Second moment of RL FBMRE under a two-point Hurst exponent (`main.tex:550-552`):
`∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = p * t ^ (2 * H₁) + (1 - p) * t ^ (2 * H₂)`. -/
theorem integral_rlFbmRE_sq_twoPoint {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (t : ℝ≥0) :
    ∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = p * (t : ℝ) ^ (2 * H₁) + (1 - p) * (t : ℝ) ^ (2 * H₂) := by
  rw [integral_rlFbmRE_sq hB hH_meas hH_mem hindep t]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_const.pow (measurable_const.mul measurable_id))

/-- Short-time second-moment asymptotics for FBMRE (`\label{msdfbmretpasympt}`, `main.tex:557`):
for `H₁ < H₂`, `∫ ω, (fbmRE B₁ B₂ H (Real.toNNReal t) ω) ^ 2 ∂P ~[𝓝[>] 0] p * t ^ (2 * H₁)`. -/
theorem isEquivalent_integral_fbmRE_sq_twoPoint_short {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (hH₁₂ : H₁ < H₂) :
    (fun t : ℝ ↦ ∫ ω, (fbmRE B₁ B₂ H (Real.toNNReal t) ω) ^ 2 ∂P) ~[𝓝[>] 0]
      (fun t ↦ p * t ^ (2 * H₁)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_nhdsGT (c₂ := 1 - p) hp0.ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [integral_fbmRE_sq_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
    (Real.toNNReal t), Real.coe_toNNReal t ht.le]

/-- Long-time second-moment asymptotics for FBMRE (`\label{msdfbmretpasympt}`, `main.tex:558`):
for `H₁ < H₂`, `∫ ω, (fbmRE B₁ B₂ H (Real.toNNReal t) ω) ^ 2 ∂P ~[atTop] (1 - p) * t ^ (2 * H₂)`.
-/
theorem isEquivalent_integral_fbmRE_sq_twoPoint_long {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (hH₁₂ : H₁ < H₂) :
    (fun t : ℝ ↦ ∫ ω, (fbmRE B₁ B₂ H (Real.toNNReal t) ω) ^ 2 ∂P) ~[atTop]
      (fun t ↦ (1 - p) * t ^ (2 * H₂)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_atTop (c₁ := p) (sub_pos.mpr hp1).ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [integral_fbmRE_sq_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
    (Real.toNNReal t), Real.coe_toNNReal t ht]

/-- Short-time second-moment asymptotics for RL FBMRE (`\label{msdfbmretpasympt}`, `main.tex:557`):
for `H₁ < H₂`, `∫ ω, (rlFbmRE B H (Real.toNNReal t) ω) ^ 2 ∂P ~[𝓝[>] 0] p * t ^ (2 * H₁)`. -/
theorem isEquivalent_integral_rlFbmRE_sq_twoPoint_short {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun t : ℝ ↦ ∫ ω, (rlFbmRE B H (Real.toNNReal t) ω) ^ 2 ∂P) ~[𝓝[>] 0]
      (fun t ↦ p * t ^ (2 * H₁)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_nhdsGT (c₂ := 1 - p) hp0.ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [integral_rlFbmRE_sq_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep (Real.toNNReal t),
    Real.coe_toNNReal t ht.le]

/-- Long-time second-moment asymptotics for RL FBMRE (`\label{msdfbmretpasympt}`, `main.tex:558`):
for `H₁ < H₂`, `∫ ω, (rlFbmRE B H (Real.toNNReal t) ω) ^ 2 ∂P ~[atTop] (1 - p) * t ^ (2 * H₂)`. -/
theorem isEquivalent_integral_rlFbmRE_sq_twoPoint_long {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun t : ℝ ↦ ∫ ω, (rlFbmRE B H (Real.toNNReal t) ω) ^ 2 ∂P) ~[atTop]
      (fun t ↦ (1 - p) * t ^ (2 * H₂)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_atTop (c₁ := p) (sub_pos.mpr hp1).ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [integral_rlFbmRE_sq_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep (Real.toNNReal t),
    Real.coe_toNNReal t ht]

end SecondMoment

/-! ### 4. Section V.2: Autocovariance Function and Asymptotics -/

section Autocovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
  (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
  {H₁ H₂ p : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
  (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p)
include hH_meas hH_mem hp0 hp1 hmapH

/-- Exact autocovariance of FBMRE under a two-point Hurst exponent (`\label{covtp}`,
`main.tex:566-568`). -/
theorem covariance_fbmRE_twoPoint {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (t τ : ℝ≥0) :
    cov[fbmRE B₁ B₂ H t, fbmRE B₁ B₂ H (t + τ); P] =
      (1 / 2 : ℝ) *
        (p * (((t : ℝ) + (τ : ℝ)) ^ (2 * H₁) + (t : ℝ) ^ (2 * H₁) - (τ : ℝ) ^ (2 * H₁)) +
         (1 - p) * (((t : ℝ) + (τ : ℝ)) ^ (2 * H₂) + (t : ℝ) ^ (2 * H₂) - (τ : ℝ) ^ (2 * H₂))) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t τ]
  have hf : Measurable (fun h : ℝ ↦
      ((t : ℝ) + (τ : ℝ)) ^ (2 * h) + (t : ℝ) ^ (2 * h) - (τ : ℝ) ^ (2 * h)) :=
    ((measurable_const.pow (measurable_const.mul measurable_id)).add
      (measurable_const.pow (measurable_const.mul measurable_id))).sub
      (measurable_const.pow (measurable_const.mul measurable_id))
  rw [integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH hf]

omit hH_meas hH_mem hp0 hp1 hmapH in
private lemma measurable_rlCovFormula_in_H (t τ : ℝ) :
    Measurable (fun h : ℝ ↦ rlCovFormula h t τ) := by
  have heq : (fun h : ℝ ↦ rlCovFormula h t τ) = fun h ↦
      2 * h * (t + τ) ^ (h - 1 / 2) * t ^ (h + 1 / 2) / (h + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 - h) 1 (3 / 2 + h) (t / (t + τ)) :=
    funext fun h ↦ rlCovFormula_apply h t τ
  rw [heq]
  have hm1 : Measurable (fun h : ℝ ↦ (t + τ) ^ (h - 1 / 2)) :=
    measurable_const.pow (measurable_id.sub measurable_const)
  have hm2 : Measurable (fun h : ℝ ↦ t ^ (h + 1 / 2)) :=
    measurable_const.pow (measurable_id.add measurable_const)
  have hm3 : Measurable (fun h : ℝ ↦
      Real.hypergeometricAnalytic (1 / 2 - h) 1 (3 / 2 + h) (t / (t + τ))) :=
    Real.measurable_hypergeometricAnalytic_param (measurable_const.sub measurable_id)
      measurable_const (measurable_const.add measurable_id) measurable_const
  exact (((((measurable_const.mul measurable_id).mul hm1).mul hm2).div
    (measurable_id.add measurable_const))).mul hm3

/-- Repaired exact autocovariance of RL FBMRE under a two-point Hurst exponent (fixing the missing
`2 * Hᵢ / (Hᵢ + 1 / 2)` prefactors in `\label{coviitp}`, `main.tex:570-574`) in terms of
`rlCovFormula`. -/
theorem covariance_rlFbmRE_twoPoint {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbmRE B H t, rlFbmRE B H (t + τ); P] =
      p * rlCovFormula H₁ (t : ℝ) (τ : ℝ) + (1 - p) * rlCovFormula H₂ (t : ℝ) (τ : ℝ) := by
  rw [covariance_rlFbmRE hB hH_meas hH_mem hindep t τ hτ]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_rlCovFormula_in_H (t : ℝ) (τ : ℝ))

omit hH_meas hH_mem hp0 hp1 hmapH in
private lemma rlCovFormula_eq_sqrt_mul_twoPoint {h t τ : ℝ} (hh0 : 0 < h) (ht : 0 ≤ t)
    (hτ : 0 < τ) :
    rlCovFormula h t τ = Real.sqrt (t / (t + τ)) *
      (2 * h / (h + 1 / 2) * (t * (t + τ)) ^ h *
        Real.hypergeometricAnalytic (1 / 2 - h) 1 (3 / 2 + h) (t / (t + τ))) := by
  have htτ : 0 < t + τ := add_pos_of_nonneg_of_pos ht hτ
  rw [rlCovFormula_apply, Real.sqrt_div ht, Real.sqrt_eq_rpow t, Real.sqrt_eq_rpow (t + τ),
    Real.mul_rpow ht htτ.le]
  have h1 : (t + τ) ^ (h - 1 / 2) = (t + τ) ^ (-(1 / 2 : ℝ)) * (t + τ) ^ h := by
    rw [← Real.rpow_add htτ]; congr 1; ring
  have h2 : t ^ (h + 1 / 2) = t ^ (1 / 2 : ℝ) * t ^ h := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [Real.zero_rpow (by positivity : h + 1 / 2 ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul]
    · rw [← Real.rpow_add ht_pos]; congr 1; ring
  rw [h1, h2, Real.rpow_neg htτ.le]
  ring

include hH₁0 hH₂0 in
/-- Repaired `√(t / (t + τ))` hypergeometric form of Eq. `\label{coviitp}` (`main.tex:570-574`)
with the omitted `2 * Hᵢ / (Hᵢ + 1 / 2)` prefactors restored on both terms. -/
theorem covariance_rlFbmRE_twoPoint_eq_sqrt {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbmRE B H t, rlFbmRE B H (t + τ); P] =
      Real.sqrt ((t : ℝ) / ((t : ℝ) + (τ : ℝ))) *
        (p * (2 * H₁ / (H₁ + 1 / 2) * ((t : ℝ) * ((t : ℝ) + (τ : ℝ))) ^ H₁ *
          Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁)
            ((t : ℝ) / ((t : ℝ) + (τ : ℝ)))) +
         (1 - p) * (2 * H₂ / (H₂ + 1 / 2) * ((t : ℝ) * ((t : ℝ) + (τ : ℝ))) ^ H₂ *
          Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂)
            ((t : ℝ) / ((t : ℝ) + (τ : ℝ))))) := by
  rw [covariance_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep t τ hτ,
    rlCovFormula_eq_sqrt_mul_twoPoint hH₁0 t.coe_nonneg hτ,
    rlCovFormula_eq_sqrt_mul_twoPoint hH₂0 t.coe_nonneg hτ]
  ring

include hH₁0 hH₂0 in
/-- Short-time (`t / τ → 0⁺`) autocovariance asymptotics for FBMRE under a two-point Hurst
exponent (`\label{covfbmretpasympt}`, `main.tex:595`). -/
theorem isEquivalent_covariance_fbmRE_twoPoint_short {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) :
    (fun q : ℝ × ℝ ↦
        cov[fbmRE B₁ B₂ H (Real.toNNReal q.1), fbmRE B₁ B₂ H (Real.toNNReal (q.1 + q.2)); P])
      ~[shortRatioFilter]
      (fun q ↦ p * fbmCovShortAsymptotic H₁ q.1 q.2 +
        (1 - p) * fbmCovShortAsymptotic H₂ q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ cov[fbmRE B₁ B₂ H (Real.toNNReal q.1),
        fbmRE B₁ B₂ H (Real.toNNReal (q.1 + q.2)); P]) =ᶠ[shortRatioFilter]
      fun q ↦ p * fbmCov H₁ (Real.toNNReal q.1) (Real.toNNReal (q.1 + q.2)) +
        (1 - p) * fbmCov H₂ (Real.toNNReal q.1) (Real.toNNReal (q.1 + q.2)) := by
    filter_upwards [eventually_pos_shortRatioFilter] with q hq
    have hadd : Real.toNNReal (q.1 + q.2) = Real.toNNReal q.1 + Real.toNNReal q.2 :=
      Real.toNNReal_add hq.1.le hq.2.le
    rw [hadd, covariance_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH,
      fbmCov_apply, fbmCov_apply, NNReal.coe_add, add_sub_cancel_left,
      abs_of_nonneg (Real.toNNReal q.2).coe_nonneg,
      Real.coe_toNNReal q.1 hq.1.le, Real.coe_toNNReal q.2 hq.2.le]
    ring
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  exact isEquivalent_add_of_eventually_pos
    (isEquivalent_const_mul p (isEquivalent_fbmCov_short hH₁0))
    (isEquivalent_const_mul (1 - p) (isEquivalent_fbmCov_short hH₂0))
    ((eventually_pos_fbmCovShortAsymptotic hH₁0).mono fun _ h ↦ mul_pos hp0 h)
    ((eventually_pos_fbmCovShortAsymptotic hH₂0).mono fun _ h ↦ mul_pos (sub_pos.mpr hp1) h)

include hH₁0 hH₂0 in
/-- Long-time (`t / τ → +∞`) autocovariance asymptotics for FBMRE under a two-point Hurst
exponent (`\label{covfbmretpasympt}`, `main.tex:596`). -/
theorem isEquivalent_covariance_fbmRE_twoPoint_long {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) :
    (fun q : ℝ × ℝ ↦
        cov[fbmRE B₁ B₂ H (Real.toNNReal q.1), fbmRE B₁ B₂ H (Real.toNNReal (q.1 + q.2)); P])
      ~[longRatioFilter]
      (fun q ↦ p * fbmCovLongAsymptotic H₁ q.1 q.2 +
        (1 - p) * fbmCovLongAsymptotic H₂ q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ cov[fbmRE B₁ B₂ H (Real.toNNReal q.1),
        fbmRE B₁ B₂ H (Real.toNNReal (q.1 + q.2)); P]) =ᶠ[longRatioFilter]
      fun q ↦ p * fbmCov H₁ (Real.toNNReal q.1) (Real.toNNReal (q.1 + q.2)) +
        (1 - p) * fbmCov H₂ (Real.toNNReal q.1) (Real.toNNReal (q.1 + q.2)) := by
    filter_upwards [eventually_pos_longRatioFilter] with q hq
    have hadd : Real.toNNReal (q.1 + q.2) = Real.toNNReal q.1 + Real.toNNReal q.2 :=
      Real.toNNReal_add hq.1.le hq.2.le
    rw [hadd, covariance_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH,
      fbmCov_apply, fbmCov_apply, NNReal.coe_add, add_sub_cancel_left,
      abs_of_nonneg (Real.toNNReal q.2).coe_nonneg,
      Real.coe_toNNReal q.1 hq.1.le, Real.coe_toNNReal q.2 hq.2.le]
    ring
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  exact isEquivalent_add_of_eventually_pos
    (isEquivalent_const_mul p (isEquivalent_fbmCov_long hH₁0))
    (isEquivalent_const_mul (1 - p) (isEquivalent_fbmCov_long hH₂0))
    ((eventually_pos_fbmCovLongAsymptotic hH₁0).mono fun _ h ↦ mul_pos hp0 h)
    ((eventually_pos_fbmCovLongAsymptotic hH₂0).mono fun _ h ↦ mul_pos (sub_pos.mpr hp1) h)

include hH₁0 hH₂0 in
/-- Short-time (`t / τ → 0⁺`) autocovariance asymptotics for RL FBMRE under a two-point Hurst
exponent (`\label{covfbmreiitpasymptshort}`, `main.tex:600-605`). -/
theorem isEquivalent_covariance_rlFbmRE_twoPoint_short {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    (fun q : ℝ × ℝ ↦
        cov[rlFbmRE B H (Real.toNNReal q.1), rlFbmRE B H (Real.toNNReal (q.1 + q.2)); P])
      ~[shortRatioFilter]
      (fun q ↦ p * rlCovShortAsymptotic H₁ q.1 q.2 +
        (1 - p) * rlCovShortAsymptotic H₂ q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ cov[rlFbmRE B H (Real.toNNReal q.1),
        rlFbmRE B H (Real.toNNReal (q.1 + q.2)); P]) =ᶠ[shortRatioFilter]
      fun q ↦ p * rlCovFormula H₁ q.1 q.2 + (1 - p) * rlCovFormula H₂ q.1 q.2 := by
    filter_upwards [eventually_pos_shortRatioFilter] with q hq
    have hadd : Real.toNNReal (q.1 + q.2) = Real.toNNReal q.1 + Real.toNNReal q.2 :=
      Real.toNNReal_add hq.1.le hq.2.le
    have hτ : 0 < ((Real.toNNReal q.2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal q.2 hq.2.le]; exact hq.2
    rw [hadd, covariance_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      (Real.toNNReal q.1) (Real.toNNReal q.2) hτ, Real.coe_toNNReal q.1 hq.1.le,
      Real.coe_toNNReal q.2 hq.2.le]
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  exact isEquivalent_add_of_eventually_pos
    (isEquivalent_const_mul p (isEquivalent_rlCovFormula_short hH₁0))
    (isEquivalent_const_mul (1 - p) (isEquivalent_rlCovFormula_short hH₂0))
    ((eventually_pos_rlCovShortAsymptotic hH₁0).mono fun _ h ↦ mul_pos hp0 h)
    ((eventually_pos_rlCovShortAsymptotic hH₂0).mono fun _ h ↦ mul_pos (sub_pos.mpr hp1) h)

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Long-time (`t / τ → +∞`) autocovariance asymptotics for RL FBMRE under a two-point Hurst
exponent (`\label{covfbmreiitpasymptlong}`, `main.tex:607-612`). -/
theorem isEquivalent_covariance_rlFbmRE_twoPoint_long {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    (fun q : ℝ × ℝ ↦
        cov[rlFbmRE B H (Real.toNNReal q.1), rlFbmRE B H (Real.toNNReal (q.1 + q.2)); P])
      ~[longRatioFilter]
      (fun q ↦ p * rlCovLongAsymptotic H₁ q.1 q.2 + (1 - p) * rlCovLongAsymptotic H₂ q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ cov[rlFbmRE B H (Real.toNNReal q.1),
        rlFbmRE B H (Real.toNNReal (q.1 + q.2)); P]) =ᶠ[longRatioFilter]
      fun q ↦ p * rlCovFormula H₁ q.1 q.2 + (1 - p) * rlCovFormula H₂ q.1 q.2 := by
    filter_upwards [eventually_pos_longRatioFilter] with q hq
    have hadd : Real.toNNReal (q.1 + q.2) = Real.toNNReal q.1 + Real.toNNReal q.2 :=
      Real.toNNReal_add hq.1.le hq.2.le
    have hτ : 0 < ((Real.toNNReal q.2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal q.2 hq.2.le]; exact hq.2
    rw [hadd, covariance_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      (Real.toNNReal q.1) (Real.toNNReal q.2) hτ, Real.coe_toNNReal q.1 hq.1.le,
      Real.coe_toNNReal q.2 hq.2.le]
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  exact isEquivalent_add_of_eventually_pos
    (isEquivalent_const_mul p (isEquivalent_rlCovFormula_long hH₁0 hH₁1))
    (isEquivalent_const_mul (1 - p) (isEquivalent_rlCovFormula_long hH₂0 hH₂1))
    ((eventually_pos_rlCovLongAsymptotic hH₁0).mono fun _ h ↦ mul_pos hp0 h)
    ((eventually_pos_rlCovLongAsymptotic hH₂0).mono fun _ h ↦ mul_pos (sub_pos.mpr hp1) h)

end Autocovariance

/-! ### 5. Section V.3: Expectation of TAMSD and Asymptotics -/

section TamsdExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
  (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
  {H₁ H₂ p : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
  (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p)
include hH_meas hH_mem hp0 hp1 hmapH

/-- Expectation of TAMSD for FBMRE under a two-point Hurst exponent (`\label{emtamsdtp}`,
`main.tex:632-634`): for `0 ≤ τ < T`,
`∫ ω, tamsd (fbmRE B₁ B₂ H) T τ ω ∂P = p * τ ^ (2 * H₁) + (1 - p) * τ ^ (2 * H₂)`. -/
theorem integral_tamsd_fbmRE_twoPoint {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) {T τ : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ < T) :
    ∫ ω, tamsd (fbmRE B₁ B₂ H) T τ ω ∂P = p * τ ^ (2 * H₁) + (1 - p) * τ ^ (2 * H₂) := by
  rw [integral_tamsd_fbmRE_eq hB₁ hB₂ hindepB hH_meas hH_mem hindepH hτ hτT]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_const.pow (measurable_const.mul measurable_id))

omit hH_meas hH_mem hp0 hp1 hmapH in
private lemma measurable_rlTamsdFormula_in_H (T τ : ℝ) :
    Measurable (fun h : ℝ ↦ rlTamsdFormula h T τ) := by
  have heq : (fun h : ℝ ↦ rlTamsdFormula h T τ) = fun h ↦
      1 / (2 * h + 1) * ((T ^ (2 * h + 1) - τ ^ (2 * h + 1)) / (T - τ)) +
        1 / (2 * h + 1) * (T - τ) ^ (2 * h) -
        4 * h / ((h + 1 / 2) * (h + 3 / 2)) * ((T - τ) ^ (h + 1 / 2) / τ ^ (1 / 2 - h)) *
          Real.hypergeometricAnalytic (1 / 2 + h) (1 / 2 - h) (5 / 2 + h) ((τ - T) / τ) :=
    funext fun h ↦ rlTamsdFormula_apply h T τ
  rw [heq]
  have hm1 : Measurable (fun h : ℝ ↦ 1 / (2 * h + 1) *
      ((T ^ (2 * h + 1) - τ ^ (2 * h + 1)) / (T - τ))) := by
    have hp1 : Measurable (fun h : ℝ ↦ T ^ (2 * h + 1)) :=
      measurable_const.pow ((measurable_const.mul measurable_id).add measurable_const)
    have hp2 : Measurable (fun h : ℝ ↦ τ ^ (2 * h + 1)) :=
      measurable_const.pow ((measurable_const.mul measurable_id).add measurable_const)
    exact (measurable_const.div ((measurable_const.mul measurable_id).add measurable_const)).mul
      ((hp1.sub hp2).div_const (T - τ))
  have hm2 : Measurable (fun h : ℝ ↦ 1 / (2 * h + 1) * (T - τ) ^ (2 * h)) :=
    (measurable_const.div ((measurable_const.mul measurable_id).add measurable_const)).mul
      (measurable_const.pow (measurable_const.mul measurable_id))
  have hm3 : Measurable (fun h : ℝ ↦ 4 * h / ((h + 1 / 2) * (h + 3 / 2)) *
      ((T - τ) ^ (h + 1 / 2) / τ ^ (1 / 2 - h))) :=
    ((measurable_const.mul measurable_id).div
      ((measurable_id.add measurable_const).mul (measurable_id.add measurable_const))).mul
      ((measurable_const.pow (measurable_id.add measurable_const)).div
        (measurable_const.pow (measurable_const.sub measurable_id)))
  have hm4 : Measurable (fun h : ℝ ↦
      Real.hypergeometricAnalytic (1 / 2 + h) (1 / 2 - h) (5 / 2 + h) ((τ - T) / τ)) :=
    Real.measurable_hypergeometricAnalytic_param (measurable_const.add measurable_id)
      (measurable_const.sub measurable_id) (measurable_const.add measurable_id) measurable_const
  exact (hm1.add hm2).sub (hm3.mul hm4)

/-- Expectation of TAMSD for RL FBMRE under a two-point Hurst exponent (`\label{etamsdiitp}`,
`main.tex:636-640`): for `0 < τ < T`,
`∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P = p * rlTamsdFormula H₁ T τ + (1 - p) * rlTamsdFormula H₂ T τ`.
-/
theorem integral_tamsd_rlFbmRE_twoPoint {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P =
      p * rlTamsdFormula H₁ T τ + (1 - p) * rlTamsdFormula H₂ T τ := by
  rw [integral_tamsd_rlFbmRE_eq_expectation_formula hB hH_meas hH_mem hindep hτ hτT]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH (measurable_rlTamsdFormula_in_H T τ)

/-- Short-lag expectation of TAMSD asymptotics for FBMRE under a two-point Hurst exponent
(`\label{tamsdfbmretpasympt}`, `main.tex:645`): along `longRatioSmallLagFilter`
(`T / τ → +∞`, `τ → 0⁺`), `𝔼[tamsd (fbmRE B₁ B₂ H) T τ] ~ p * τ ^ (2 * H₁)` when `H₁ < H₂`. -/
theorem isEquivalent_integral_tamsd_fbmRE_twoPoint_short {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (fbmRE B₁ B₂ H) q.1 q.2 ω ∂P) ~[longRatioSmallLagFilter]
      (fun q ↦ p * q.2 ^ (2 * H₁)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (fbmRE B₁ B₂ H) q.1 q.2 ω ∂P)
      =ᶠ[longRatioSmallLagFilter] fun q ↦ p * q.2 ^ (2 * H₁) + (1 - p) * q.2 ^ (2 * H₂) := by
    have hpos := eventually_pos_longRatioFilter.filter_mono longRatioSmallLagFilter_le
    have hgt1 :=
      (tendsto_ratio_longRatioFilter.mono_left longRatioSmallLagFilter_le).eventually
        (eventually_gt_atTop 1)
    filter_upwards [hpos, hgt1] with q hq hrat1
    exact integral_tamsd_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
      hq.2.le ((one_lt_div hq.2).mp hrat1)
  exact (Filter.EventuallyEq.isEquivalent heq).trans
    ((isEquivalent_twoPoint_rpow_nhdsGT (c₂ := 1 - p) hp0.ne'
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_longRatioSmallLagFilter)

/-- Large-lag expectation of TAMSD asymptotics for FBMRE under a two-point Hurst exponent
(`\label{tamsdfbmretpasympt}`, `main.tex:646`): along `longRatioLargeLagFilter`
(`T / τ → +∞`, `τ → +∞`), `𝔼[tamsd (fbmRE B₁ B₂ H) T τ] ~ (1 - p) * τ ^ (2 * H₂)` when
`H₁ < H₂`. -/
theorem isEquivalent_integral_tamsd_fbmRE_twoPoint_long {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (fbmRE B₁ B₂ H) q.1 q.2 ω ∂P) ~[longRatioLargeLagFilter]
      (fun q ↦ (1 - p) * q.2 ^ (2 * H₂)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (fbmRE B₁ B₂ H) q.1 q.2 ω ∂P)
      =ᶠ[longRatioLargeLagFilter] fun q ↦ p * q.2 ^ (2 * H₁) + (1 - p) * q.2 ^ (2 * H₂) := by
    have hpos := eventually_pos_longRatioFilter.filter_mono longRatioLargeLagFilter_le
    have hgt1 :=
      (tendsto_ratio_longRatioFilter.mono_left longRatioLargeLagFilter_le).eventually
        (eventually_gt_atTop 1)
    filter_upwards [hpos, hgt1] with q hq hrat1
    exact integral_tamsd_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
      hq.2.le ((one_lt_div hq.2).mp hrat1)
  exact (Filter.EventuallyEq.isEquivalent heq).trans
    ((isEquivalent_twoPoint_rpow_atTop (c₁ := p) (sub_pos.mpr hp1).ne'
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_longRatioLargeLagFilter)

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Short-lag expectation of TAMSD asymptotics for RL FBMRE under a two-point Hurst exponent
(`main.tex:654`): along `longRatioSmallLagFilter` (`T / τ → +∞`, `τ → 0⁺`),
`𝔼[tamsd (rlFbmRE B H) T τ] ~ p * rlAsymptoticConst H₁ * τ ^ (2 * H₁)` when `H₁ < H₂`. -/
theorem isEquivalent_integral_tamsd_rlFbmRE_twoPoint_short {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (rlFbmRE B H) q.1 q.2 ω ∂P) ~[longRatioSmallLagFilter]
      (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (rlFbmRE B H) q.1 q.2 ω ∂P)
      =ᶠ[longRatioSmallLagFilter]
      fun q ↦ p * rlTamsdFormula H₁ q.1 q.2 + (1 - p) * rlTamsdFormula H₂ q.1 q.2 := by
    have hpos := eventually_pos_longRatioFilter.filter_mono longRatioSmallLagFilter_le
    have hgt1 :=
      (tendsto_ratio_longRatioFilter.mono_left longRatioSmallLagFilter_le).eventually
        (eventually_gt_atTop 1)
    filter_upwards [hpos, hgt1] with q hq hrat1
    exact integral_tamsd_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      hq.2 ((one_lt_div hq.2).mp hrat1)
  have hf1 : (fun q : ℝ × ℝ ↦ p * rlTamsdFormula H₁ q.1 q.2) ~[longRatioSmallLagFilter]
      (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) := by
    simpa only [mul_assoc] using isEquivalent_const_mul p
      ((isEquivalent_rlTamsdFormula_long hH₁0 hH₁1).mono longRatioSmallLagFilter_le)
  have hf2 : (fun q : ℝ × ℝ ↦ (1 - p) * rlTamsdFormula H₂ q.1 q.2) ~[longRatioSmallLagFilter]
      (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
    simpa only [mul_assoc] using isEquivalent_const_mul (1 - p)
      ((isEquivalent_rlTamsdFormula_long hH₂0 hH₂1).mono longRatioSmallLagFilter_le)
  have hc1 : p * rlAsymptoticConst H₁ ≠ 0 := (mul_pos hp0 (rlAsymptoticConst_pos hH₁0 hH₁1)).ne'
  have ho : (fun q : ℝ × ℝ ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂))
      =o[longRatioSmallLagFilter] (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) :=
    (((isLittleO_rpow_nhdsGT (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto
      tendsto_snd_longRatioSmallLagFilter).const_mul_left
        ((1 - p) * rlAsymptoticConst H₂)).const_mul_right hc1
  exact (Filter.EventuallyEq.isEquivalent heq).trans (isEquivalent_add_left_of_isLittleO hf1 hf2 ho)

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Large-lag expectation of TAMSD asymptotics for RL FBMRE under a two-point Hurst exponent
(`main.tex:655`): along `longRatioLargeLagFilter` (`T / τ → +∞`, `τ → +∞`),
`𝔼[tamsd (rlFbmRE B H) T τ] ~ (1 - p) * rlAsymptoticConst H₂ * τ ^ (2 * H₂)` when `H₁ < H₂`. -/
theorem isEquivalent_integral_tamsd_rlFbmRE_twoPoint_long {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (rlFbmRE B H) q.1 q.2 ω ∂P) ~[longRatioLargeLagFilter]
      (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, tamsd (rlFbmRE B H) q.1 q.2 ω ∂P)
      =ᶠ[longRatioLargeLagFilter]
      fun q ↦ p * rlTamsdFormula H₁ q.1 q.2 + (1 - p) * rlTamsdFormula H₂ q.1 q.2 := by
    have hpos := eventually_pos_longRatioFilter.filter_mono longRatioLargeLagFilter_le
    have hgt1 :=
      (tendsto_ratio_longRatioFilter.mono_left longRatioLargeLagFilter_le).eventually
        (eventually_gt_atTop 1)
    filter_upwards [hpos, hgt1] with q hq hrat1
    exact integral_tamsd_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      hq.2 ((one_lt_div hq.2).mp hrat1)
  have hf1 : (fun q : ℝ × ℝ ↦ p * rlTamsdFormula H₁ q.1 q.2) ~[longRatioLargeLagFilter]
      (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) := by
    simpa only [mul_assoc] using isEquivalent_const_mul p
      ((isEquivalent_rlTamsdFormula_long hH₁0 hH₁1).mono longRatioLargeLagFilter_le)
  have hf2 : (fun q : ℝ × ℝ ↦ (1 - p) * rlTamsdFormula H₂ q.1 q.2) ~[longRatioLargeLagFilter]
      (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
    simpa only [mul_assoc] using isEquivalent_const_mul (1 - p)
      ((isEquivalent_rlTamsdFormula_long hH₂0 hH₂1).mono longRatioLargeLagFilter_le)
  have hc2 : (1 - p) * rlAsymptoticConst H₂ ≠ 0 :=
    (mul_pos (sub_pos.mpr hp1) (rlAsymptoticConst_pos hH₂0 hH₂1)).ne'
  have ho : (fun q : ℝ × ℝ ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁))
      =o[longRatioLargeLagFilter] (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) :=
    (((isLittleO_rpow_atTop (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto
      tendsto_snd_longRatioLargeLagFilter).const_mul_left
        (p * rlAsymptoticConst H₁)).const_mul_right hc2
  exact (Filter.EventuallyEq.isEquivalent heq).trans
    (isEquivalent_add_right_of_isLittleO hf1 hf2 ho)

end TamsdExpectation

/-! ### 6. Section V.4: Second Moment of the Increment Process and Asymptotics -/

section Increments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
  (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
  {H₁ H₂ p : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
  (hp0 : 0 < p) (hp1 : p < 1) (hmapH : P.map H = twoPointLaw H₁ H₂ p)
include hH_meas hH_mem hp0 hp1 hmapH

/-- Second moment of the increment process of FBMRE under a two-point Hurst exponent
(`\label{tpincrementsvarfbmre}`, `main.tex:678-680`):
`∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P = p * τ ^ (2 * H₁) + (1 - p) * τ ^ (2 * H₂)`.
-/
theorem integral_increment_sq_fbmRE_twoPoint {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (t τ : ℝ≥0) :
    ∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P =
      p * (τ : ℝ) ^ (2 * H₁) + (1 - p) * (τ : ℝ) ^ (2 * H₂) := by
  rw [integral_increment_sq_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t τ]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_const.pow (measurable_const.mul measurable_id))

/-- Small-lag asymptotics of the increment second moment for FBMRE (`main.tex:687`):
for fixed `t : ℝ≥0` and `H₁ < H₂`, `𝔼[(b_H^τ(t))^2] ~[𝓝[>] 0] p * τ ^ (2 * H₁)`. -/
theorem isEquivalent_integral_increment_sq_fbmRE_twoPoint_short {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (t : ℝ≥0) (hH₁₂ : H₁ < H₂) :
    (fun τ : ℝ ↦ ∫ ω, (processIncrement (fbmRE B₁ B₂ H) (Real.toNNReal τ) t ω) ^ 2 ∂P)
      ~[𝓝[>] 0] (fun τ ↦ p * τ ^ (2 * H₁)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_nhdsGT (c₂ := 1 - p) hp0.ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [integral_increment_sq_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
    t (Real.toNNReal τ), Real.coe_toNNReal τ hτ.le]

/-- Large-lag asymptotics of the increment second moment for FBMRE (`main.tex:687`):
for fixed `t : ℝ≥0` and `H₁ < H₂`, `𝔼[(b_H^τ(t))^2] ~[atTop] (1 - p) * τ ^ (2 * H₂)`. -/
theorem isEquivalent_integral_increment_sq_fbmRE_twoPoint_long {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) (t : ℝ≥0) (hH₁₂ : H₁ < H₂) :
    (fun τ : ℝ ↦ ∫ ω, (processIncrement (fbmRE B₁ B₂ H) (Real.toNNReal τ) t ω) ^ 2 ∂P)
      ~[atTop] (fun τ ↦ (1 - p) * τ ^ (2 * H₂)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_twoPoint_rpow_atTop (c₁ := p) (sub_pos.mpr hp1).ne'
      (show 2 * H₁ < 2 * H₂ by linarith))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [integral_increment_sq_fbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindepB hindepH
    t (Real.toNNReal τ), Real.coe_toNNReal τ hτ]

omit hH_meas hH_mem hp0 hp1 hmapH in
private lemma measurable_rlIncrementVarFormula_in_H (t τ : ℝ) :
    Measurable (fun h : ℝ ↦ rlIncrementVarFormula h t τ) := by
  have heq : (fun h : ℝ ↦ rlIncrementVarFormula h t τ) =
      fun h ↦ (t + τ) ^ (2 * h) + t ^ (2 * h) - 2 * rlCovFormula h t τ :=
    funext fun h ↦ rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula h t τ
  rw [heq]
  exact ((measurable_const.pow (measurable_const.mul measurable_id)).add
    (measurable_const.pow (measurable_const.mul measurable_id))).sub
    (measurable_const.mul (measurable_rlCovFormula_in_H t τ))

/-- Second moment of the increment process of RL FBMRE under a two-point Hurst exponent
(`\label{tpincrementsvarfbmreii}`, `main.tex:682-686`): for `0 < τ`,
`∫ ω, (processIncrement (rlFbmRE B H) τ t ω) ^ 2 ∂P =
p * rlIncrementVarFormula H₁ t τ + (1 - p) * rlIncrementVarFormula H₂ t τ`. -/
theorem integral_increment_sq_rlFbmRE_twoPoint {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (rlFbmRE B H) τ t ω) ^ 2 ∂P =
      p * rlIncrementVarFormula H₁ (t : ℝ) (τ : ℝ) +
        (1 - p) * rlIncrementVarFormula H₂ (t : ℝ) (τ : ℝ) := by
  rw [integral_increment_sq_rlFbmRE hB hH_meas hH_mem hindep t τ hτ]
  exact integral_comp_twoPointLaw hH_meas hp0.le hp1.le hmapH
    (measurable_rlIncrementVarFormula_in_H (t : ℝ) (τ : ℝ))

include hH₁0 hH₂0 in
/-- Short-time (`t / τ → 0⁺`) asymptotics of the increment second moment for RL FBMRE under a
two-point Hurst exponent (`\label{varincfbmreiitpasymptshort}`, `main.tex:690-693`):
`𝔼[(b_H^{*τ}(t))^2] ~[shortRatioFilter] p * τ ^ (2 * H₁) + (1 - p) * τ ^ (2 * H₂)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[shortRatioFilter] (fun q ↦ p * q.2 ^ (2 * H₁) + (1 - p) * q.2 ^ (2 * H₂)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2)
        (Real.toNNReal q.1) ω) ^ 2 ∂P) =ᶠ[shortRatioFilter]
      fun q ↦ p * rlIncrementVarFormula H₁ q.1 q.2 +
        (1 - p) * rlIncrementVarFormula H₂ q.1 q.2 := by
    filter_upwards [eventually_pos_shortRatioFilter] with q hq
    have hτ : 0 < ((Real.toNNReal q.2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal q.2 hq.2.le]; exact hq.2
    rw [integral_increment_sq_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      (Real.toNNReal q.1) (Real.toNNReal q.2) hτ, Real.coe_toNNReal q.1 hq.1.le,
      Real.coe_toNNReal q.2 hq.2.le]
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  exact isEquivalent_add_of_eventually_pos
    (isEquivalent_const_mul p (isEquivalent_rlIncrementVarFormula_short hH₁0))
    (isEquivalent_const_mul (1 - p) (isEquivalent_rlIncrementVarFormula_short hH₂0))
    (eventually_pos_shortRatioFilter.mono fun _ h ↦
      mul_pos hp0 (Real.rpow_pos_of_pos h.2 _))
    (eventually_pos_shortRatioFilter.mono fun _ h ↦
      mul_pos (sub_pos.mpr hp1) (Real.rpow_pos_of_pos h.2 _))

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Long-time (`t / τ → +∞`) asymptotics of the increment second moment for RL FBMRE under a
two-point Hurst exponent (`\label{varincfbmreiitpasymptlonh}`, `main.tex:694-697`):
`𝔼[(b_H^{*τ}(t))^2] ~[longRatioFilter]
p * rlAsymptoticConst H₁ * τ ^ (2 * H₁) + (1 - p) * rlAsymptoticConst H₂ * τ ^ (2 * H₂)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[longRatioFilter]
      (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁) +
        (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2)
        (Real.toNNReal q.1) ω) ^ 2 ∂P) =ᶠ[longRatioFilter]
      fun q ↦ p * rlIncrementVarFormula H₁ q.1 q.2 +
        (1 - p) * rlIncrementVarFormula H₂ q.1 q.2 := by
    filter_upwards [eventually_pos_longRatioFilter] with q hq
    have hτ : 0 < ((Real.toNNReal q.2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal q.2 hq.2.le]; exact hq.2
    rw [integral_increment_sq_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB hindep
      (Real.toNNReal q.1) (Real.toNNReal q.2) hτ, Real.coe_toNNReal q.1 hq.1.le,
      Real.coe_toNNReal q.2 hq.2.le]
  refine (Filter.EventuallyEq.isEquivalent heq).trans ?_
  have hf1 : (fun q : ℝ × ℝ ↦ p * rlIncrementVarFormula H₁ q.1 q.2) ~[longRatioFilter]
      (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) := by
    simpa only [mul_assoc] using
      isEquivalent_const_mul p (isEquivalent_rlIncrementVarFormula_long hH₁0 hH₁1)
  have hf2 : (fun q : ℝ × ℝ ↦ (1 - p) * rlIncrementVarFormula H₂ q.1 q.2) ~[longRatioFilter]
      (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
    simpa only [mul_assoc] using
      isEquivalent_const_mul (1 - p) (isEquivalent_rlIncrementVarFormula_long hH₂0 hH₂1)
  exact isEquivalent_add_of_eventually_pos hf1 hf2
    (eventually_pos_longRatioFilter.mono fun _ h ↦
      mul_pos (mul_pos hp0 (rlAsymptoticConst_pos hH₁0 hH₁1)) (Real.rpow_pos_of_pos h.2 _))
    (eventually_pos_longRatioFilter.mono fun _ h ↦
      mul_pos (mul_pos (sub_pos.mpr hp1) (rlAsymptoticConst_pos hH₂0 hH₂1))
        (Real.rpow_pos_of_pos h.2 _))

include hH₁0 hH₂0 in
/-- Nested short-time, small-lag asymptotics (`t / τ → 0⁺`, `τ → 0⁺`) of the RL FBMRE increment
second moment (`main.tex:698`): `~[shortRatioSmallLagFilter] p * τ ^ (2 * H₁)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short_smallLag {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[shortRatioSmallLagFilter] (fun q ↦ p * q.2 ^ (2 * H₁)) :=
  ((isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short hH_meas hH_mem hH₁0 hH₂0 hp0 hp1
    hmapH hB hindep).mono shortRatioSmallLagFilter_le).trans
    ((isEquivalent_twoPoint_rpow_nhdsGT (c₂ := 1 - p) hp0.ne'
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_shortRatioSmallLagFilter)

include hH₁0 hH₂0 in
/-- Nested short-time, large-lag asymptotics (`t / τ → 0⁺`, `τ → +∞`) of the RL FBMRE increment
second moment (`main.tex:698`): `~[shortRatioLargeLagFilter] (1 - p) * τ ^ (2 * H₂)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short_largeLag {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[shortRatioLargeLagFilter] (fun q ↦ (1 - p) * q.2 ^ (2 * H₂)) :=
  ((isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_short hH_meas hH_mem hH₁0 hH₂0 hp0 hp1
    hmapH hB hindep).mono shortRatioLargeLagFilter_le).trans
    ((isEquivalent_twoPoint_rpow_atTop (c₁ := p) (sub_pos.mpr hp1).ne'
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_shortRatioLargeLagFilter)

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Nested long-time, small-lag asymptotics (`t / τ → +∞`, `τ → 0⁺`) of the RL FBMRE increment
second moment (`main.tex:698`):
`~[longRatioSmallLagFilter] p * rlAsymptoticConst H₁ * τ ^ (2 * H₁)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long_smallLag {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[longRatioSmallLagFilter] (fun q ↦ p * rlAsymptoticConst H₁ * q.2 ^ (2 * H₁)) := by
  have hc1 : p * rlAsymptoticConst H₁ ≠ 0 := (mul_pos hp0 (rlAsymptoticConst_pos hH₁0 hH₁1)).ne'
  exact ((isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long hH_meas hH_mem hH₁0 hH₁1 hH₂0
    hH₂1 hp0 hp1 hmapH hB hindep).mono longRatioSmallLagFilter_le).trans
    ((isEquivalent_twoPoint_rpow_nhdsGT (c₂ := (1 - p) * rlAsymptoticConst H₂) hc1
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_longRatioSmallLagFilter)

include hH₁0 hH₁1 hH₂0 hH₂1 in
/-- Nested long-time, large-lag asymptotics (`t / τ → +∞`, `τ → +∞`) of the RL FBMRE increment
second moment (`main.tex:698`):
`~[longRatioLargeLagFilter] (1 - p) * rlAsymptoticConst H₂ * τ ^ (2 * H₂)`. -/
theorem isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long_largeLag {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hH₁₂ : H₁ < H₂) :
    (fun q : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbmRE B H) (Real.toNNReal q.2) (Real.toNNReal q.1) ω) ^ 2 ∂P)
      ~[longRatioLargeLagFilter] (fun q ↦ (1 - p) * rlAsymptoticConst H₂ * q.2 ^ (2 * H₂)) := by
  have hc2 : (1 - p) * rlAsymptoticConst H₂ ≠ 0 :=
    (mul_pos (sub_pos.mpr hp1) (rlAsymptoticConst_pos hH₂0 hH₂1)).ne'
  exact ((isEquivalent_integral_increment_sq_rlFbmRE_twoPoint_long hH_meas hH_mem hH₁0 hH₁1 hH₂0
    hH₂1 hp0 hp1 hmapH hB hindep).mono longRatioLargeLagFilter_le).trans
    ((isEquivalent_twoPoint_rpow_atTop (c₁ := p * rlAsymptoticConst H₁) hc2
      (show 2 * H₁ < 2 * H₂ by linarith)).comp_tendsto tendsto_snd_longRatioLargeLagFilter)

end Increments

/-! ### 7. Concrete Product-Space Witness and Erratum `\label{coviitp}` Disproof -/

/-- Canonical product sample space `((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ℝ` carrying two independent
canonical Brownian paths and a real Hurst-exponent coordinate. -/
abbrev TwoPointSpace : Type := ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ℝ

/-- Product probability measure on `TwoPointSpace` combining two independent Wiener measures
`BrownianReal.canonicalLaw` with `twoPointLaw H₁ H₂ p`. -/
noncomputable def twoPointMeasure (H₁ H₂ p : ℝ) : Measure TwoPointSpace :=
  (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw).prod (twoPointLaw H₁ H₂ p)

/-- Definitional expansion of `twoPointMeasure`. -/
theorem twoPointMeasure_def (H₁ H₂ p : ℝ) : twoPointMeasure H₁ H₂ p =
    (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw).prod (twoPointLaw H₁ H₂ p) := by
  rfl

/-- First coordinate pre-Brownian motion on `TwoPointSpace`. -/
def twoPointB₁ (t : ℝ≥0) (ω : TwoPointSpace) : ℝ := ω.1.1 t

/-- Definitional expansion of `twoPointB₁`. -/
theorem twoPointB₁_def (t : ℝ≥0) : twoPointB₁ t = fun ω : TwoPointSpace ↦ ω.1.1 t := by rfl

@[simp]
theorem twoPointB₁_apply (t : ℝ≥0) (ω : TwoPointSpace) : twoPointB₁ t ω = ω.1.1 t := by rfl

/-- Second coordinate pre-Brownian motion on `TwoPointSpace`. -/
def twoPointB₂ (t : ℝ≥0) (ω : TwoPointSpace) : ℝ := ω.1.2 t

/-- Definitional expansion of `twoPointB₂`. -/
theorem twoPointB₂_def (t : ℝ≥0) : twoPointB₂ t = fun ω : TwoPointSpace ↦ ω.1.2 t := by rfl

@[simp]
theorem twoPointB₂_apply (t : ℝ≥0) (ω : TwoPointSpace) : twoPointB₂ t ω = ω.1.2 t := by rfl

/-- Everywhere-`(0, 1)`-valued random Hurst exponent on `TwoPointSpace` agreeing with the third
coordinate `ω.2` on `(0, 1)` and defaulting to `H₁` off `(0, 1)`. -/
noncomputable def twoPointH (H₁ : ℝ) (ω : TwoPointSpace) : ℝ :=
  if ω.2 ∈ Set.Ioo (0 : ℝ) 1 then ω.2 else H₁

/-- Definitional expansion of `twoPointH`. -/
theorem twoPointH_def (H₁ : ℝ) :
    twoPointH H₁ = fun ω : TwoPointSpace ↦ if ω.2 ∈ Set.Ioo (0 : ℝ) 1 then ω.2 else H₁ := by rfl

/-- `twoPointMeasure H₁ H₂ p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_twoPointMeasure {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure H₁ H₂ p) := by
  have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
  rw [twoPointMeasure_def]
  infer_instance

private lemma measurePreserving_isPreBrownianReal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P Q) {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B Q) :
    IsPreBrownianReal (fun t ω ↦ B t (π ω)) P :=
  ⟨fun I ↦ (hB.hasLaw I).comp hπ.hasLaw⟩

private lemma measurePreserving_twoPointB₁ {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (fun ω : TwoPointSpace ↦ ω.1.1) (twoPointMeasure H₁ H₂ p)
      BrownianReal.canonicalLaw := by
  have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
  have h1 : MeasurePreserving (Prod.fst : TwoPointSpace → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))
      (twoPointMeasure H₁ H₂ p) (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw) :=
    ⟨measurable_fst, by rw [twoPointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : MeasurePreserving (Prod.fst : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))
      (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw) BrownianReal.canonicalLaw :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact h2.comp h1

private lemma measurePreserving_twoPointB₂ {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (fun ω : TwoPointSpace ↦ ω.1.2) (twoPointMeasure H₁ H₂ p)
      BrownianReal.canonicalLaw := by
  have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
  have h1 : MeasurePreserving (Prod.fst : TwoPointSpace → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))
      (twoPointMeasure H₁ H₂ p) (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw) :=
    ⟨measurable_fst, by rw [twoPointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : MeasurePreserving (Prod.snd : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))
      (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw) BrownianReal.canonicalLaw :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact h2.comp h1

/-- `twoPointB₁` is a pre-Brownian motion under `twoPointMeasure H₁ H₂ p` (`0 ≤ p ≤ 1`). -/
theorem isPreBrownianReal_twoPointB₁ {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPreBrownianReal twoPointB₁ (twoPointMeasure H₁ H₂ p) :=
  measurePreserving_isPreBrownianReal (measurePreserving_twoPointB₁ hp0 hp1)
    BrownianReal.isPreBrownianReal_eval

/-- `twoPointB₂` is a pre-Brownian motion under `twoPointMeasure H₁ H₂ p` (`0 ≤ p ≤ 1`). -/
theorem isPreBrownianReal_twoPointB₂ {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPreBrownianReal twoPointB₂ (twoPointMeasure H₁ H₂ p) :=
  measurePreserving_isPreBrownianReal (measurePreserving_twoPointB₂ hp0 hp1)
    BrownianReal.isPreBrownianReal_eval

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  have hid : (fun p : α × β ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id]

/-- `twoPointB₁` and `twoPointB₂` are independent Brownian paths under `twoPointMeasure`. -/
theorem indepFun_twoPointB₁_twoPointB₂ {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IndepFun (fun ω t ↦ twoPointB₁ t ω) (fun ω t ↦ twoPointB₂ t ω) (twoPointMeasure H₁ H₂ p) := by
  have : IsProbabilityMeasure (twoPointMeasure H₁ H₂ p) :=
    isProbabilityMeasure_twoPointMeasure hp0 hp1
  let Q : Measure ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
    BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw
  have hindQ : IndepFun (Prod.fst : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))
      (Prod.snd : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ)) Q :=
    indepFun_fst_snd_prod _ _
  have hfst : MeasurePreserving (Prod.fst : TwoPointSpace → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))
      (twoPointMeasure H₁ H₂ p) Q :=
    ⟨measurable_fst, by
      have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
      rw [twoPointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have heq1 : (fun ω : TwoPointSpace ↦ fun t ↦ twoPointB₁ t ω) = Prod.fst ∘ Prod.fst := rfl
  have heq2 : (fun ω : TwoPointSpace ↦ fun t ↦ twoPointB₂ t ω) = Prod.snd ∘ Prod.fst := rfl
  have heq : (fun ω : TwoPointSpace ↦ ((Prod.fst ∘ Prod.fst) ω, (Prod.snd ∘ Prod.fst) ω)) =
      (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ (q.1, q.2)) ∘ Prod.fst := rfl
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable] at hindQ
  rw [heq1, heq2, indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.comp measurable_fst).aemeasurable
    (measurable_snd.comp measurable_fst).aemeasurable]
  rw [heq, ← Measure.map_map (measurable_fst.prodMk measurable_snd) measurable_fst,
    ← Measure.map_map measurable_fst measurable_fst,
    ← Measure.map_map measurable_snd measurable_fst, hfst.map_eq, hindQ]

/-- Measurability of `twoPointH H₁`. -/
theorem measurable_twoPointH (H₁ : ℝ) : Measurable (twoPointH H₁) := by
  rw [twoPointH_def]
  exact Measurable.ite (measurable_snd measurableSet_Ioo) measurable_snd measurable_const

/-- Pointwise containment `twoPointH H₁ ω ∈ Set.Ioo 0 1` whenever `H₁ ∈ Set.Ioo 0 1`. -/
theorem twoPointH_mem_Ioo {H₁ : ℝ} (hH₁ : H₁ ∈ Set.Ioo (0 : ℝ) 1) (ω : TwoPointSpace) :
    twoPointH H₁ ω ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [twoPointH_def]; dsimp only
  split_ifs with h
  · exact h
  · exact hH₁

/-- Independence of `(B₁, B₂)` from `twoPointH H₁` under `twoPointMeasure H₁ H₂ p`. -/
theorem indepFun_twoPointB_pair_twoPointH {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IndepFun (fun ω t ↦ (twoPointB₁ t ω, twoPointB₂ t ω)) (twoPointH H₁)
      (twoPointMeasure H₁ H₂ p) := by
  have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
  have hind : IndepFun (Prod.fst : TwoPointSpace → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))
      (Prod.snd : TwoPointSpace → ℝ) (twoPointMeasure H₁ H₂ p) :=
    indepFun_fst_snd_prod _ _
  have hf : Measurable (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ fun t : ℝ≥0 ↦ (q.1 t, q.2 t)) :=
    Measurable.of_eval fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  have hg : Measurable (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then x else H₁) :=
    Measurable.ite measurableSet_Ioo measurable_id measurable_const
  exact hind.comp hf hg

/-- Independence of `twoPointB₁` from `twoPointH H₁` under `twoPointMeasure H₁ H₂ p`. -/
theorem indepFun_twoPointB₁_twoPointH {H₁ H₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IndepFun (fun ω t ↦ twoPointB₁ t ω) (twoPointH H₁) (twoPointMeasure H₁ H₂ p) :=
  (indepFun_twoPointB_pair_twoPointH hp0 hp1).comp
    (Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)) measurable_id

/-- Pushforward law `(twoPointMeasure H₁ H₂ p).map (twoPointH H₁) = twoPointLaw H₁ H₂ p` whenever
`H₁, H₂ ∈ (0, 1)` and `0 ≤ p ≤ 1`. -/
theorem map_twoPointH_eq_twoPointLaw {H₁ H₂ p : ℝ} (hH₁ : H₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Set.Ioo (0 : ℝ) 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointMeasure H₁ H₂ p).map (twoPointH H₁) = twoPointLaw H₁ H₂ p := by
  have := isProbabilityMeasure_twoPointLaw (H₁ := H₁) (H₂ := H₂) hp0 hp1
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then x else H₁
  have hg : Measurable g := Measurable.ite measurableSet_Ioo measurable_id measurable_const
  have hsnd : MeasurePreserving (Prod.snd : TwoPointSpace → ℝ)
      (twoPointMeasure H₁ H₂ p) (twoPointLaw H₁ H₂ p) :=
    ⟨measurable_snd, by rw [twoPointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hcomp : twoPointH H₁ = g ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map hg measurable_snd, hsnd.map_eq]
  rw [twoPointLaw_def, Measure.map_add _ _ hg, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hg H₁, Measure.map_dirac' hg H₂]
  · simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hH₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hH₂ h]
  · exact hg.aemeasurable
  · exact hg.aemeasurable

/-- Joint intended-domain non-vacuity witness: for any `0 < H₁ < H₂ < 1` and `0 < p < 1`, there
exists a probability space `(Ω, P)` with independent pre-Brownian motions `B₁, B₂` and an
everywhere-`(0, 1)`-valued random Hurst exponent `H` independent of `(B₁, B₂)` with law
`twoPointLaw H₁ H₂ p`, jointly satisfying non-ergodicity of FBMRE increments, non-stationarity and
non-ergodicity of RL FBMRE increments, and the exact Section V moment, covariance, and TAMSD
identities. -/
theorem exists_twoPoint_joint_witness {H₁ H₂ p : ℝ} (hH₁0 : 0 < H₁) (hH₁₂ : H₁ < H₂)
    (hH₂1 : H₂ < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ),
      IsPreBrownianReal B₁ P ∧ IsPreBrownianReal B₂ P ∧
      IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P ∧
      Measurable H ∧ (∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P ∧ P.map H = twoPointLaw H₁ H₂ p ∧
      ¬ IsErgodicProcess (unitIncrementSeq (fbmRE B₁ B₂ H)) P ∧
      ¬ IsStationaryProcess (unitIncrementSeq (rlFbmRE B₁ H)) P ∧
      ¬ IsErgodicProcess (unitIncrementSeq (rlFbmRE B₁ H)) P ∧
      (∀ t : ℝ≥0, ∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P =
        p * (t : ℝ) ^ (2 * H₁) + (1 - p) * (t : ℝ) ^ (2 * H₂)) ∧
      (∀ t τ : ℝ≥0, 0 < (τ : ℝ) →
        cov[rlFbmRE B₁ H t, rlFbmRE B₁ H (t + τ); P] =
          p * rlCovFormula H₁ (t : ℝ) (τ : ℝ) + (1 - p) * rlCovFormula H₂ (t : ℝ) (τ : ℝ)) := by
  have hH₁ : H₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hH₁0, lt_trans hH₁₂ hH₂1⟩
  have hH₂ : H₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hH₁0 hH₁₂, hH₂1⟩
  let P : Measure TwoPointSpace := twoPointMeasure H₁ H₂ p
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoPointMeasure hp0.le hp1.le
  have hB₁ : IsPreBrownianReal twoPointB₁ P := isPreBrownianReal_twoPointB₁ hp0.le hp1.le
  have hB₂ : IsPreBrownianReal twoPointB₂ P := isPreBrownianReal_twoPointB₂ hp0.le hp1.le
  have hindB : IndepFun (fun ω t ↦ twoPointB₁ t ω) (fun ω t ↦ twoPointB₂ t ω) P :=
    indepFun_twoPointB₁_twoPointB₂ hp0.le hp1.le
  have hH_meas : Measurable (twoPointH H₁) := measurable_twoPointH H₁
  have hH_mem : ∀ ω, twoPointH H₁ ω ∈ Set.Ioo (0 : ℝ) 1 := twoPointH_mem_Ioo hH₁
  have hindH : IndepFun (fun ω t ↦ (twoPointB₁ t ω, twoPointB₂ t ω)) (twoPointH H₁) P :=
    indepFun_twoPointB_pair_twoPointH hp0.le hp1.le
  have hind1H : IndepFun (fun ω t ↦ twoPointB₁ t ω) (twoPointH H₁) P :=
    indepFun_twoPointB₁_twoPointH hp0.le hp1.le
  have hmapH : P.map (twoPointH H₁) = twoPointLaw H₁ H₂ p :=
    map_twoPointH_eq_twoPointLaw hH₁ hH₂ hp0.le hp1.le
  have hrl_erg := not_isStationaryProcess_and_not_isErgodicProcess_unitIncrementSeq_rlFbmRE_twoPoint
    hB₁ hH_meas hH_mem hind1H hH₁₂ hp0 hp1 hmapH
  refine ⟨TwoPointSpace, inferInstance, P, hP, twoPointB₁, twoPointB₂, twoPointH H₁,
    hB₁, hB₂, hindB, hH_meas, hH_mem, hindH, hmapH,
    not_isErgodicProcess_unitIncrementSeq_fbmRE_twoPoint hB₁ hB₂ hindB hH_meas hH_mem hindH
      hH₁₂ hp0 hp1 hmapH,
    hrl_erg.1, hrl_erg.2,
    fun t ↦ integral_fbmRE_sq_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hB₂ hindB hindH t,
    fun t τ hτ ↦ covariance_rlFbmRE_twoPoint hH_meas hH_mem hp0 hp1 hmapH hB₁ hind1H t τ hτ⟩

private lemma hypergeometricAnalytic_pos_of_pos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < Real.hypergeometricAnalytic a b c x := by
  have hc_ne : ∀ n : ℕ, c + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := fun kn ↦
    ⟨by linarith [show (0 : ℝ) ≤ kn by positivity],
     by linarith [show (0 : ℝ) ≤ kn by positivity],
     by linarith [show (0 : ℝ) ≤ kn by positivity]⟩
  rw [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc_ne
      (abs_lt.mpr ⟨by linarith, hx1⟩),
    ordinaryHypergeometric_eq_tsum]
  have hrad : (ordinaryHypergeometricSeries ℝ a b c).radius = 1 :=
    ordinaryHypergeometricSeries_radius_eq_one ℝ a b c habc
  have hx_eball : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [hrad, Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    exact ENNReal.ofReal_lt_one.mpr hx1
  have hsumm : Summable (fun n : ℕ ↦
      ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        ((ascPochhammer ℝ n).eval c)⁻¹) • x ^ n) := by
    simpa only [← ordinaryHypergeometricSeries_apply_eq' a b c x] using
      (ordinaryHypergeometricSeries ℝ a b c).summable hx_eball
  have hpoch_pos : ∀ (u : ℝ) (hu : 0 < u) (n : ℕ), 0 < (ascPochhammer ℝ n).eval u := by
    intro u hu n
    induction n with
    | zero => simp
    | succ k hk =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos hk (by positivity)
  have hnonneg : ∀ n : ℕ, 0 ≤ ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c)⁻¹) • x ^ n := fun n ↦ by
    rw [smul_eq_mul]
    have ha_p := hpoch_pos a ha n
    have hb_p := hpoch_pos b hb n
    have hc_p := hpoch_pos c hc n
    positivity
  have h0_le := hsumm.le_tsum 0 (fun n _ ↦ hnonneg n)
  have h0_eq : ((Nat.factorial 0 : ℝ)⁻¹ * (ascPochhammer ℝ 0).eval a *
      (ascPochhammer ℝ 0).eval b * ((ascPochhammer ℝ 0).eval c)⁻¹) • x ^ 0 = 1 := by simp
  linarith

/-- **Erratum counterexample for Eq. `\label{coviitp}` (`main.tex:570-574`)**: on the genuine
two-point probability space `(twoPointMeasure (1 / 4) (1 / 3) (1 / 2), twoPointB₁,
twoPointH (1 / 4))` satisfying all standing hypotheses (`0 < H₁ < H₂ < 1`, `0 < p < 1`), at
`t = 1` and `τ = 1`, the true autocovariance of `rlFbmRE` is strictly smaller than the formula
printed in `\label{coviitp}` (because both missing prefactors `2 * Hᵢ / (Hᵢ + 1 / 2)` equal
`2 / 3 < 1` and `4 / 5 < 1`). -/
theorem coviitp_printed_eq_false_counterexample :
    let H₁ : ℝ := 1 / 4
    let H₂ : ℝ := 1 / 3
    let p : ℝ := 1 / 2
    let P := twoPointMeasure H₁ H₂ p
    let B := twoPointB₁
    let H := twoPointH H₁
    IsPreBrownianReal B P ∧ Measurable H ∧ (∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      IndepFun (fun ω t ↦ B t ω) H P ∧ P.map H = twoPointLaw H₁ H₂ p ∧
      cov[rlFbmRE B H 1, rlFbmRE B H (1 + 1); P] <
        Real.sqrt ((1 : ℝ) / (1 + 1)) *
          (p * (1 * (1 + 1)) ^ H₁ *
            Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁) (1 / (1 + 1)) +
           (1 - p) * (1 * (1 + 1)) ^ H₂ *
            Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂) (1 / (1 + 1))) := by
  intro H₁ H₂ p P B H
  have hH₁ : H₁ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [H₁]; constructor <;> norm_num
  have hH₂ : H₂ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [H₂]; constructor <;> norm_num
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_twoPointMeasure (by norm_num) (by norm_num)
  have hB : IsPreBrownianReal B P := isPreBrownianReal_twoPointB₁ (by norm_num) (by norm_num)
  have hH_meas : Measurable H := measurable_twoPointH H₁
  have hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1 := twoPointH_mem_Ioo hH₁
  have hindep : IndepFun (fun ω t ↦ B t ω) H P :=
    indepFun_twoPointB₁_twoPointH (by norm_num) (by norm_num)
  have hmapH : P.map H = twoPointLaw H₁ H₂ p :=
    map_twoPointH_eq_twoPointLaw hH₁ hH₂ (by norm_num) (by norm_num)
  refine ⟨hB, hH_meas, hH_mem, hindep, hmapH, ?_⟩
  rw [covariance_rlFbmRE_twoPoint_eq_sqrt hH_meas hH_mem hH₁.1 hH₂.1 (by norm_num) (by norm_num)
    hmapH hB hindep 1 1 zero_lt_one]
  simp only [NNReal.coe_one]
  have hf1 : 0 < Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁) (1 / (1 + 1)) :=
    hypergeometricAnalytic_pos_of_pos (by dsimp [H₁]; norm_num) zero_lt_one
      (by dsimp [H₁]; norm_num) (by norm_num) (by norm_num)
  have hf2 : 0 < Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂) (1 / (1 + 1)) :=
    hypergeometricAnalytic_pos_of_pos (by dsimp [H₂]; norm_num) zero_lt_one
      (by dsimp [H₂]; norm_num) (by norm_num) (by norm_num)
  have hsqrt : 0 < Real.sqrt ((1 : ℝ) / (1 + 1)) := Real.sqrt_pos.mpr (by norm_num)
  have hpow1 : 0 < ((1 : ℝ) * (1 + 1)) ^ H₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hpow2 : 0 < ((1 : ℝ) * (1 + 1)) ^ H₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hc1 : 2 * H₁ / (H₁ + 1 / 2) < 1 := by dsimp [H₁]; norm_num
  have hc2 : 2 * H₂ / (H₂ + 1 / 2) < 1 := by dsimp [H₂]; norm_num
  have ht1 : p * (2 * H₁ / (H₁ + 1 / 2) * ((1 : ℝ) * (1 + 1)) ^ H₁ *
      Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁) (1 / (1 + 1))) <
      p * ((1 : ℝ) * (1 + 1)) ^ H₁ *
      Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁) (1 / (1 + 1)) := by
    have hpos : 0 < p * (((1 : ℝ) * (1 + 1)) ^ H₁ *
        Real.hypergeometricAnalytic (1 / 2 - H₁) 1 (3 / 2 + H₁) (1 / (1 + 1))) :=
      mul_pos (by dsimp [p]; norm_num) (mul_pos hpow1 hf1)
    nlinarith
  have ht2 : (1 - p) * (2 * H₂ / (H₂ + 1 / 2) * ((1 : ℝ) * (1 + 1)) ^ H₂ *
      Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂) (1 / (1 + 1))) <
      (1 - p) * ((1 : ℝ) * (1 + 1)) ^ H₂ *
      Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂) (1 / (1 + 1)) := by
    have hpos : 0 < (1 - p) * (((1 : ℝ) * (1 + 1)) ^ H₂ *
        Real.hypergeometricAnalytic (1 / 2 - H₂) 1 (3 / 2 + H₂) (1 / (1 + 1))) :=
      mul_pos (by dsimp [p]; norm_num) (mul_pos hpow2 hf2)
    nlinarith
  exact mul_lt_mul_of_pos_left (add_lt_add ht1 ht2) hsqrt

end Papers.arxiv_2410_11546
