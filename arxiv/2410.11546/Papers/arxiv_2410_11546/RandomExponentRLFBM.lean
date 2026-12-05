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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AnalyticContinuation
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.HypergeometricAsymptotics
public import Papers.arxiv_2410_11546.WienerConstruction

import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2410_11546.Preliminaries
import Papers.arxiv_2410_11546.RLKernel
import Papers.arxiv_2410_11546.WienerHalfLine
import TauCeti.Probability.Moments.Covariance

/-!
# Riemann–Liouville FBM with Random Hurst Exponent (`arXiv:2410.11546`, Section IV.B)

Formalizes Section IV.B of Woszczek, Wyłomańska, and Chechkin (`arXiv:2410.11546v1`) for
Riemann–Liouville fractional Brownian motion with random Hurst exponent `rlFbmRE B H`, where `B`
is a pre-Brownian motion independent of the `(0, 1)`-valued random variable `H`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `aemeasurable_rlFbmRE`, `integral_fun_rlFbmRE`, `integral_pair_rlFbmRE`: dyadic
  measurability and disintegration bridges.
* `map_rlFbmRE`, `hasLaw_rlFbmRE`, `map_rlFbmRE_eq_withDensity`, `hasPDF_rlFbmRE`,
  `pdf_rlFbmRE_ae_eq`, `pdf_rlFbmRE_eq_integral_gaussianDensity`,
  `pdf_rlFbmRE_ae_eq_integral_gaussianDensity`: Gaussian scale-mixture law and marginal PDF
  (`\label{pdffbmreeq}`, `main.tex:472`).
* `integrable_abs_rpow_rlFbmRE`, `integral_abs_rpow_rlFbmRE`, `integral_abs_rpow_rlFbmRE_mgf`,
  `memLp_two_rlFbmRE`, `integrable_rlFbmRE`, `integral_rlFbmRE_eq_zero`, `integral_rlFbmRE_sq`,
  `integral_rlFbmRE_sq_mgf`, `variance_rlFbmRE`, `variance_rlFbmRE_mgf`: mean zero, `q`-th
  absolute moments (`\label{q-momentfbmre}`, `main.tex:472`), second moments, and variance.
* `covariance_rlFbmRE`, `covariance_rlFbmRE_eq_sqrt_integral`: Proposition IV.6
  (`\label{acvffbmreii}`, `main.tex:473-487`).
* `integrable_tamsd_rlFbmRE`, `integral_tamsd_rlFbmRE`,
  `integral_tamsd_rlFbmRE_eq_expectation_formula`: Proposition IV.7 (`\label{tamsdsbmre}`,
  `main.tex:489-507`).
* `integrable_increment_sq_rlFbmRE`, `integral_increment_sq_rlFbmRE`: Proposition IV.8
  (`\label{eq1}`, `main.tex:508-526`).
* `isStationaryProcess_unitIncrementSeq_rlFbmRE_iff`,
  `isErgodicProcess_unitIncrementSeq_rlFbmRE_iff`,
  `not_isStationaryProcess_unitIncrementSeq_rlFbmRE`,
  `not_isErgodicProcess_unitIncrementSeq_rlFbmRE`,
  `not_isStationaryProcess_unitIncrementSeq_rlFbmRE_of_hasPDF`: Remark IV.1 (`main.tex:527-529`).
* `exists_holder_modification_rlFbmRE`: Theorem IV.3 (`main.tex:531-536`).

## Formalization Notes

None. Totalized boundary note: formulas using `momentGenFun P H (q * Real.log t)` require
`0 < t`, and non-stationarity in Remark IV.1 requires `¬ (H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ))` (which
holds automatically whenever `H` admits a Lebesgue density `fH`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Measurable Dyadic Bridge and Disintegration for `rlFbmRE` -/

private noncomputable def dyadicMkRL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (ω : Ω) (p : ℕ × ℕ) : ℝ :=
  (hB.aemeasurable (dyadicGridPt p.1 p.2)).mk (B (dyadicGridPt p.1 p.2)) ω

private lemma measurable_dyadicMkRL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) : Measurable (dyadicMkRL B hB) :=
  Measurable.of_eval fun p ↦ (hB.aemeasurable (dyadicGridPt p.1 p.2)).measurable_mk

private lemma dyadicSample_ae_eq_dyadicMkRL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) : dyadicSample B =ᵐ[P] dyadicMkRL B hB := by
  have hall : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, B (dyadicGridPt p.1 p.2) ω = dyadicMkRL B hB ω p :=
    ae_all_iff.mpr fun p ↦ (hB.aemeasurable (dyadicGridPt p.1 p.2)).ae_eq_mk
  exact hall.mono fun _ hω ↦ funext fun p ↦ by rw [dyadicSample_apply]; exact hω p

private lemma indepFun_dyadicMkRL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) : IndepFun (dyadicMkRL B hB) H P :=
  (indepFun_dyadicSample hindep).congr (dyadicSample_ae_eq_dyadicMkRL B hB) EventuallyEq.rfl

private noncomputable def rlFbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rlFbmFromPath (H ω) t (dyadicMkRL B hB ω)

private lemma measurable_rlFbmFromPath_curried (t : ℝ≥0) :
    Measurable (fun q : (ℕ × ℕ → ℝ) × ℝ ↦ rlFbmFromPath q.2 t q.1) :=
  measurable_rlFbmFromPath.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))

private lemma measurable_uncurry_rlFbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH : Measurable H) :
    Measurable (fun p : ℝ≥0 × Ω ↦ rlFbmREMk B hB H p.1 p.2) :=
  measurable_rlFbmFromPath.comp
    ((hH.comp measurable_snd).prodMk
      (measurable_fst.prodMk ((measurable_dyadicMkRL B hB).comp measurable_snd)))

private lemma measurable_rlFbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH : Measurable H)
    (t : ℝ≥0) : Measurable (rlFbmREMk B hB H t) :=
  (measurable_uncurry_rlFbmREMk hB hH).comp (measurable_const.prodMk measurable_id)

private lemma rlFbmRE_ae_eq_rlFbmREMk_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (H : Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, rlFbmRE B H t ω = rlFbmREMk B hB H t ω := by
  filter_upwards [dyadicSample_ae_eq_dyadicMkRL B hB] with ω hω t
  simp only [rlFbmRE_apply, rlFbm_apply, rlFbmREMk, hω]

private lemma rlFbm_ae_eq_rlFbmREMk_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (h : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, rlFbm B h t ω = rlFbmREMk B hB (fun _ ↦ h) t ω := by
  filter_upwards [rlFbmRE_ae_eq_rlFbmREMk_forall hB (fun _ ↦ h)] with _ hω t
  simpa only [rlFbmRE_apply] using hω t

private lemma ae_mem_Ioo_map_H_rl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {H : Ω → ℝ} (hH_meas : Measurable H) {a b : ℝ} (hH_mem : ∀ ω, H ω ∈ Set.Ioo a b) :
    ∀ᵐ h ∂(P.map H), h ∈ Set.Ioo a b := by
  rw [ae_iff]; change (P.map H) (Set.Ioo a b)ᶜ = 0
  rw [Measure.map_apply hH_meas measurableSet_Ioo.compl]
  have hemp : H ⁻¹' (Set.Ioo a b)ᶜ = ∅ := by ext ω; simp [hH_mem ω]
  rw [hemp, measure_empty]

private lemma measurable_rpow_mul_H_rl {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ}
    (hH_meas : Measurable H) (a q : ℝ) : Measurable (fun ω ↦ a ^ (q * H ω)) :=
  measurable_const.pow (measurable_const.mul hH_meas)

private lemma rpow_mul_H_le_max_rl {a q h : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) : a ^ (q * h) ≤ max 1 (a ^ q) := by
  rcases eq_or_lt_of_le ha with rfl | _
  · rw [Real.zero_rpow (mul_pos hq hh.1).ne']; exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt a 1 with ha1 | ha1
    · exact (Real.rpow_le_one ha ha1 (mul_pos hq hh.1).le).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le ha1.le
        (mul_le_of_le_one_right hq.le hh.2.le)).trans (le_max_right _ _)

private lemma rpow_two_mul_H_le_max_sq (a T : ℝ) {h : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) : a ^ (2 * h) ≤ max 1 (T ^ 2) := by
  refine (rpow_mul_H_le_max_rl ha zero_lt_two hh).trans (max_le_max le_rfl ?_)
  rw [Real.rpow_two]; exact sq_le_sq' (by linarith) haT

private lemma integrable_rpow_mul_H_rl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) {q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    Integrable (fun ω ↦ a ^ (q * H ω)) P := by
  refine Integrable.mono' (integrable_const (max 1 (a ^ q)))
    (measurable_rpow_mul_H_rl hH_meas a q).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha _)]
  exact rpow_mul_H_le_max_rl ha hq (hH_mem ω)

private lemma momentGenFun_mul_log {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ)
    {q a : ℝ} (ha : 0 < a) :
    momentGenFun P H (q * Real.log a) = ∫ ω, a ^ (q * H ω) ∂P := by
  rw [momentGenFun_apply]
  refine integral_congr_ae (ae_of_all P fun _ ↦ ?_)
  dsimp only; rw [Real.rpow_def_of_pos ha]; congr 1; ring

/-- Almost-everywhere measurability of `rlFbmRE B H t` when `B` is pre-Brownian and `H` is
measurable. -/
theorem aemeasurable_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH : Measurable H)
    (t : ℝ≥0) : AEMeasurable (rlFbmRE B H t) P :=
  AEMeasurable.congr (measurable_rlFbmREMk hB hH t).aemeasurable
    ((rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ (hω t).symm)

private lemma lintegral_comp_dyadicMkRL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) {Ψ : (ℕ × ℕ → ℝ) × ℝ → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (dyadicMkRL B hB ω, H ω) ∂P =
      ∫⁻ h, (∫⁻ ω, Ψ (dyadicMkRL B hB ω, h) ∂P) ∂(P.map H) :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  lintegral_comp_indepFun (measurable_dyadicMkRL B hB) hH_meas (indepFun_dyadicMkRL hB hindep) hΨ

private lemma integral_comp_dyadicMkRL {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {Φ : (ℕ × ℕ → ℝ) × ℝ → G} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (dyadicMkRL B hB ω, H ω)) P) :
    ∫ ω, Φ (dyadicMkRL B hB ω, H ω) ∂P =
      ∫ h, (∫ ω, Φ (dyadicMkRL B hB ω, h) ∂P) ∂(P.map H) :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  integral_comp_indepFun (measurable_dyadicMkRL B hB) hH_meas (indepFun_dyadicMkRL hB hindep)
    hΦ hint

private lemma integrable_comp_dyadicMkRL_of_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {Φ : (ℕ × ℕ → ℝ) × ℝ → ℝ} (hΦ : Measurable Φ) {S : Set ℝ} (hS : ∀ᵐ h ∂(P.map H), h ∈ S)
    {φ : ℝ → Ω → ℝ} (hφ_ae : ∀ h ∈ S, (fun ω ↦ Φ (dyadicMkRL B hB ω, h)) =ᵐ[P] φ h)
    (hφ_nn : ∀ h ∈ S, ∀ ω, 0 ≤ φ h ω) (hφ_int : ∀ h ∈ S, Integrable (φ h) P)
    {C : ℝ} (hφ_bd : ∀ h ∈ S, ∫ ω, φ h ω ∂P ≤ C) :
    Integrable (fun ω ↦ Φ (dyadicMkRL B hB ω, H ω)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  rw [integrable_comp_indepFun_iff (measurable_dyadicMkRL B hB) hH_meas
    (indepFun_dyadicMkRL hB hindep) hΦ]
  have hbound : ∀ᵐ h ∂(P.map H),
      (∫⁻ ω, ‖Φ (dyadicMkRL B hB ω, h)‖ₑ ∂P) ≤ ENNReal.ofReal C := by
    filter_upwards [hS] with h hh
    have hcongr : ∫⁻ ω, ‖Φ (dyadicMkRL B hB ω, h)‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (φ h ω) ∂P :=
      lintegral_congr_ae ((hφ_ae h hh).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn h hh ω)])
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hφ_int h hh)
      (ae_of_all _ (hφ_nn h hh))]
    exact ENNReal.ofReal_le_ofReal (hφ_bd h hh)
  exact (lintegral_mono_ae hbound).trans_lt
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)

/-- Disintegration (law of total expectation) for a measurable single-time observable
`φ (rlFbmRE B H t ω)` when `B` is independent of `H`. -/
theorem integral_fun_rlFbmRE {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} {φ : ℝ → G} (hφ : Measurable φ)
    (hint : Integrable (fun ω ↦ φ (rlFbmRE B H t ω)) P) :
    ∫ ω, φ (rlFbmRE B H t ω) ∂P = ∫ h, (∫ ω, φ (rlFbm B h t ω) ∂P) ∂(P.map H) := by
  let Φ : (ℕ × ℕ → ℝ) × ℝ → G := fun q ↦ φ (rlFbmFromPath q.2 t q.1)
  have hΦ : Measurable Φ := hφ.comp (measurable_rlFbmFromPath_curried t)
  have hae : (fun ω ↦ φ (rlFbmRE B H t ω)) =ᵐ[P] fun ω ↦ Φ (dyadicMkRL B hB ω, H ω) :=
    (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ congrArg φ (hω t)
  rw [integral_congr_ae hae, integral_comp_dyadicMkRL hB hH_meas hindep hΦ (hint.congr hae)]
  exact integral_congr_ae (ae_of_all _ fun h ↦ integral_congr_ae
    ((rlFbm_ae_eq_rlFbmREMk_forall hB h).mono fun _ hω ↦ congrArg φ (hω t).symm))

/-- Disintegration (law of total expectation) for a measurable two-time observable
`φ (rlFbmRE B H s ω) (rlFbmRE B H t ω)` when `B` is independent of `H`. -/
theorem integral_pair_rlFbmRE {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {s t : ℝ≥0} {φ : ℝ → ℝ → G} (hφ : Measurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (rlFbmRE B H s ω) (rlFbmRE B H t ω)) P) :
    ∫ ω, φ (rlFbmRE B H s ω) (rlFbmRE B H t ω) ∂P =
      ∫ h, (∫ ω, φ (rlFbm B h s ω) (rlFbm B h t ω) ∂P) ∂(P.map H) := by
  let Φ : (ℕ × ℕ → ℝ) × ℝ → G := fun q ↦ φ (rlFbmFromPath q.2 s q.1) (rlFbmFromPath q.2 t q.1)
  have hΦ : Measurable Φ :=
    hφ.comp ((measurable_rlFbmFromPath_curried s).prodMk (measurable_rlFbmFromPath_curried t))
  have hae : (fun ω ↦ φ (rlFbmRE B H s ω) (rlFbmRE B H t ω)) =ᵐ[P]
      fun ω ↦ Φ (dyadicMkRL B hB ω, H ω) :=
    (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ by
      change φ (rlFbmRE B H s _) (rlFbmRE B H t _) =
        φ (rlFbmREMk B hB H s _) (rlFbmREMk B hB H t _)
      rw [hω s, hω t]
  rw [integral_congr_ae hae, integral_comp_dyadicMkRL hB hH_meas hindep hΦ (hint.congr hae)]
  exact integral_congr_ae (ae_of_all _ fun h ↦ integral_congr_ae
    ((rlFbm_ae_eq_rlFbmREMk_forall hB h).mono fun _ hω ↦ by
      change φ (rlFbmREMk B hB (fun _ ↦ h) s _) (rlFbmREMk B hB (fun _ ↦ h) t _) =
        φ (rlFbm B h s _) (rlFbm B h t _)
      rw [hω s, hω t]))

/-! ### 2. Conditional Fixed-Exponent `rlFbm` Properties (`private`) -/

private lemma norm_toLp_rlFbmKernel {h : ℝ} (hh0 : 0 < h) (t : ℝ≥0) :
    ‖(memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel h t)‖ = (t : ℝ) ^ h := by
  have hsq : ‖(memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel h t)‖ ^ 2 = ((t : ℝ) ^ h) ^ 2 := by
    rw [norm_sq_toLp_halfLineMeasure (memLp_rlFbmKernel hh0 t), integral_rlFbmKernel_sq hh0 t,
      ← Real.rpow_natCast ((t : ℝ) ^ h) 2, ← Real.rpow_mul t.coe_nonneg]
    ring_nf
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (Real.rpow_nonneg t.coe_nonneg _)]

private lemma hasLaw_rlFbm_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (t : ℝ≥0) : HasLaw (rlFbm B h t) (gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) P := by
  have hlaw := hasLaw_wienerIntegralHalfLine hB ((memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel h t))
  have hv : ‖(memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel h t)‖₊ ^ 2 =
      ((t : ℝ) ^ (2 * h)).toNNReal := NNReal.coe_injective <| by
    rw [NNReal.coe_pow, coe_nnNorm, norm_sq_toLp_halfLineMeasure (memLp_rlFbmKernel hh0 t),
      integral_rlFbmKernel_sq hh0 t, Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _)]
  exact (hv ▸ hlaw).congr (rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh1 t)

private lemma integral_abs_rpow_rlFbm_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    Integrable (fun ω ↦ |rlFbm B h t ω| ^ q) P ∧
      ∫ ω, |rlFbm B h t ω| ^ q ∂P = absMomentConst q * (t : ℝ) ^ (q * h) := by
  have hlaw : HasLaw (rlFbm B h t) (gaussianReal 0 ((((t : ℝ) ^ h) ^ 2).toNNReal)) P := by
    have hpow : ((t : ℝ) ^ h) ^ 2 = (t : ℝ) ^ (2 * h) := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ h) 2, ← Real.rpow_mul t.coe_nonneg]; ring_nf
    simpa only [hpow] using hasLaw_rlFbm_cond hB hh0 hh1 t
  obtain ⟨hint, heq⟩ := integral_abs_rpow_gaussianReal (Real.rpow_nonneg t.coe_nonneg h) hq hlaw
  refine ⟨hint, heq.trans ?_⟩
  rw [← Real.rpow_mul t.coe_nonneg, mul_comm h q]

private lemma integral_rlFbm_eq_zero_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (t : ℝ≥0) : ∫ ω, rlFbm B h t ω ∂P = 0 := by
  rw [(hasLaw_rlFbm_cond hB hh0 hh1 t).integral_eq, integral_id_gaussianReal]

private lemma memLp_two_rlFbm_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (t : ℝ≥0) : MemLp (rlFbm B h t) 2 P :=
  (hasLaw_rlFbm_cond hB hh0 hh1 t).hasGaussianLaw.memLp_two

private lemma covariance_rlFbm_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbm B h t, rlFbm B h (t + τ); P] = rlCovFormula h (t : ℝ) (τ : ℝ) := by
  rw [TauCeti.covariance_congr_ae (rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh1 t)
      (rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh1 (t + τ)),
    covariance_wienerIntegralHalfLine,
    inner_toLp_halfLineMeasure (memLp_rlFbmKernel hh0 t) (memLp_rlFbmKernel hh0 (t + τ)),
    integral_rlFbmKernel_mul_hypergeometricAnalytic hh0 t τ hτ, rlCovFormula_apply]

private lemma integral_rlFbm_sub_sq_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (s t : ℝ≥0) :
    ∫ ω, (rlFbm B h t ω - rlFbm B h s ω) ^ 2 ∂P =
      ∫ u, (rlFbmKernel h t u - rlFbmKernel h s u) ^ 2 ∂halfLineMeasure := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let f₁ := (memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel h t)
  let f₀ := (memLp_rlFbmKernel hh0 s).toLp (rlFbmKernel h s)
  have hae : (fun ω ↦ rlFbm B h t ω - rlFbm B h s ω) =ᵐ[P]
      ⇑(wienerIntegralHalfLine hB (f₁ - f₀)) := by
    rw [map_sub]
    filter_upwards [rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh1 t,
      rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh1 s,
      Lp.coeFn_sub (wienerIntegralHalfLine hB f₁) (wienerIntegralHalfLine hB f₀)] with
      ω h1 h0 hsub
    rw [h1, h0, ← Pi.sub_apply, ← hsub]
  have hmean : ∫ ω, (rlFbm B h t ω - rlFbm B h s ω) ∂P = 0 := by
    rw [integral_congr_ae hae, integral_wienerIntegralHalfLine_eq_zero]
  have hm : MemLp (fun ω ↦ rlFbm B h t ω - rlFbm B h s ω) 2 P :=
    (memLp_two_rlFbm_cond hB hh0 hh1 t).sub (memLp_two_rlFbm_cond hB hh0 hh1 s)
  rw [← variance_of_integral_eq_zero hm.aestronglyMeasurable.aemeasurable hmean,
    variance_congr hae, variance_wienerIntegralHalfLine]
  have hker := (memLp_rlFbmKernel hh0 t).sub (memLp_rlFbmKernel hh0 s)
  rw [← (memLp_rlFbmKernel hh0 t).toLp_sub (memLp_rlFbmKernel hh0 s),
    norm_sq_toLp_halfLineMeasure hker]
  simp only [Pi.sub_apply]

private lemma integral_increment_sq_rlFbm_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (rlFbm B h) τ t ω) ^ 2 ∂P =
      rlIncrementVarFormula h (t : ℝ) (τ : ℝ) := by
  simpa only [processIncrement_def] using by
    rw [integral_rlFbm_sub_sq_cond hB hh0 hh1 t (t + τ),
      integral_rlFbmKernel_sub_sq_eq_incrementIntegral hh0 t τ hτ,
      rlIncrementVarFormula_eq_incrementIntegral hh0 t.coe_nonneg hτ]

/-! ### 3. Marginal Law, Mixture Density, and Moments of `rlFbmRE` -/

private lemma measurable_gaussianReal_rpow (t : ℝ≥0) :
    Measurable (fun h : ℝ ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) :=
  measurable_gaussianReal.comp (measurable_const.prodMk
    (continuous_real_toNNReal.measurable.comp
      (measurable_const.pow (measurable_const.mul measurable_id))))

/-- Exact Gaussian scale-mixture marginal law of `rlFbmRE B H t`:
`P.map (rlFbmRE B H t) = (P.map H).bind (fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal))`.
-/
theorem map_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) :
    P.map (rlFbmRE B H t) =
      (P.map H).bind fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) := by
  have hmk_meas : Measurable (rlFbmREMk B hB H t) := measurable_rlFbmREMk hB hH_meas t
  rw [Measure.map_congr ((rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ hω t)]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmk_meas hs,
    Measure.bind_apply hs (measurable_gaussianReal_rpow t).aemeasurable]
  let Ψ : (ℕ × ℕ → ℝ) × ℝ → ℝ≥0∞ :=
    fun q ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rlFbmFromPath q.2 t q.1)
  have hΨ : Measurable Ψ :=
    (measurable_const.indicator hs).comp (measurable_rlFbmFromPath_curried t)
  have hev : (fun ω ↦ Ψ (dyadicMkRL B hB ω, H ω)) =
      ((rlFbmREMk B hB H t) ⁻¹' s).indicator 1 := rfl
  rw [← lintegral_indicator_one (hs.preimage hmk_meas), ← hev,
    lintegral_comp_dyadicMkRL hB hH_meas hindep hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_map_H_rl P hH_meas hH_mem] with h hh
  have hm := measurable_rlFbmREMk hB (H := fun _ ↦ h) measurable_const t
  have hae_h : rlFbm B h t =ᵐ[P] rlFbmREMk B hB (fun _ ↦ h) t :=
    (rlFbm_ae_eq_rlFbmREMk_forall hB h).mono fun _ hω ↦ hω t
  rw [← (hasLaw_rlFbm_cond hB hh.1 hh.2 t).map_eq, Measure.map_congr hae_h,
    Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm)]
  rfl

/-- `HasLaw` version of `map_rlFbmRE`. -/
theorem hasLaw_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) :
    HasLaw (rlFbmRE B H t)
      ((P.map H).bind fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) P :=
  ⟨aemeasurable_rlFbmRE hB hH_meas t, map_rlFbmRE hB hH_meas hH_mem hindep t⟩

private lemma gaussianDensity_eq_gaussianPDFReal_rl (h : ℝ) (t : ℝ≥0) (x : ℝ) :
    gaussianDensity h (t : ℝ) x = gaussianPDFReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) x := by
  simp only [gaussianDensity_apply, gaussianPDFReal_def, sub_zero, one_div,
    Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _), neg_div]

private lemma measurable_gaussianDensity_uncurry_rl (t : ℝ≥0) :
    Measurable (fun q : ℝ × ℝ ↦ gaussianDensity q.1 (t : ℝ) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ gaussianDensity q.1 (t : ℝ) q.2) =
      fun q : ℝ × ℝ ↦ (1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ (2 * q.1))) *
        Real.exp (-q.2 ^ 2 / (2 * (t : ℝ) ^ (2 * q.1))) := by
    ext q; simp [gaussianDensity_apply]
  rw [heq]
  have htpow : Measurable (fun q : ℝ × ℝ ↦ (t : ℝ) ^ (2 * q.1)) :=
    measurable_const.pow (measurable_const.mul measurable_fst)
  exact (measurable_const.div
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul htpow))).mul
    (Real.continuous_exp.measurable.comp
      (((measurable_snd.pow_const 2).neg).div (measurable_const.mul htpow)))

private lemma gaussianDensity_nonneg_rl (h : ℝ) (t : ℝ≥0) (x : ℝ) :
    0 ≤ gaussianDensity h (t : ℝ) x := by
  rw [gaussianDensity_apply]; positivity

private lemma gaussianDensity_le_const_rl {t : ℝ≥0} (ht : 0 < (t : ℝ)) {h : ℝ}
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    gaussianDensity h (t : ℝ) x ≤ (Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)))⁻¹ := by
  have hpow_ge : min 1 ((t : ℝ) ^ 2) ≤ (t : ℝ) ^ (2 * h) := by
    rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
    · refine (min_le_right _ _).trans ?_; rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hh.2])
    · exact (min_le_left _ _).trans (Real.one_le_rpow ht1.le (by linarith [hh.1]))
  have hsqrt_le : Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)) ≤
      Real.sqrt (2 * Real.pi * (t : ℝ) ^ (2 * h)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
  have hexp_le : Real.exp (-x ^ 2 / (2 * (t : ℝ) ^ (2 * h))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  have hpos : 0 < Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (lt_min zero_lt_one (sq_pos_of_pos ht)))
  rw [gaussianDensity_apply, one_div]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
    (by rw [mul_one]; exact inv_anti₀ hpos hsqrt_le)

private lemma measurable_integral_gaussianDensity_H_rl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {H : Ω → ℝ} (hH_meas : Measurable H) (t : ℝ≥0) :
    Measurable (fun x : ℝ ↦ ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) :=
  (((measurable_gaussianDensity_uncurry_rl t).comp
    ((hH_meas.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable.integral_prod_left'
    (μ := P)).measurable

private lemma integrable_gaussianDensity_H_rl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (x : ℝ) :
    Integrable (fun ω ↦ gaussianDensity (H ω) (t : ℝ) x) P := by
  have hm : Measurable (fun ω ↦ gaussianDensity (H ω) (t : ℝ) x) :=
    (measurable_gaussianDensity_uncurry_rl t).comp (hH_meas.prodMk measurable_const)
  refine Integrable.mono'
    (integrable_const ((Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)))⁻¹))
    hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianDensity_nonneg_rl _ _ _)]
  exact gaussianDensity_le_const_rl ht (hH_mem ω) x

/-- Explicit Lebesgue-density mixture representation of the marginal law of `rlFbmRE B H t` for
`0 < (t : ℝ)`. -/
theorem map_rlFbmRE_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P.map (rlFbmRE B H t) =
      volume.withDensity fun x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  rw [map_rlFbmRE hB hH_meas hH_mem hindep t]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (measurable_gaussianReal_rpow t).aemeasurable, withDensity_apply _ hs]
  have hstep1 : ∫⁻ h, gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) s ∂(P.map H) =
      ∫⁻ h, (∫⁻ x in s, ENNReal.ofReal (gaussianDensity h (t : ℝ) x)) ∂(P.map H) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_map_H_rl P hH_meas hH_mem] with h _
    have hv : (((t : ℝ) ^ (2 * h)).toNNReal) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact (Real.rpow_pos_of_pos ht _).not_ge
    rw [gaussianReal_apply 0 hv s]
    exact setLIntegral_congr_fun hs fun x _ ↦
      by rw [gaussianPDF_def, gaussianDensity_eq_gaussianPDFReal_rl]
  have hswap_meas :
      Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (gaussianDensity q.1 (t : ℝ) q.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_gaussianDensity_uncurry_rl t)
  rw [hstep1, lintegral_lintegral_swap hswap_meas.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hmg : Measurable (fun h ↦ gaussianDensity h (t : ℝ) x) :=
    (measurable_gaussianDensity_uncurry_rl t).comp (measurable_id.prodMk measurable_const)
  have hint_H : Integrable (fun h ↦ gaussianDensity h (t : ℝ) x) (P.map H) :=
    (integrable_map_measure hmg.aestronglyMeasurable hH_meas.aemeasurable).mpr
      (integrable_gaussianDensity_H_rl hH_meas hH_mem ht x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_H
      (ae_of_all _ fun h ↦ gaussianDensity_nonneg_rl h t x)]
  congr 1; exact integral_map hH_meas.aemeasurable hmg.aestronglyMeasurable

/-- For `0 < (t : ℝ)`, `rlFbmRE B H t` admits a probability density function with respect to
Lebesgue measure `volume`. -/
theorem hasPDF_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) : HasPDF (rlFbmRE B H t) P volume :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  hasPDF_of_map_eq_withDensity (aemeasurable_rlFbmRE hB hH_meas t) _
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_integral_gaussianDensity_H_rl P hH_meas t)).aemeasurable
    (map_rlFbmRE_eq_withDensity hB hH_meas hH_mem hindep ht)

/-- Almost-everywhere identification of `pdf (rlFbmRE B H t) P volume` for `0 < (t : ℝ)`. -/
theorem pdf_rlFbmRE_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    pdf (rlFbmRE B H t) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [pdf_def, map_rlFbmRE_eq_withDensity hB hH_meas hH_mem hindep ht]
  exact Measure.rnDeriv_withDensity volume (ENNReal.continuous_ofReal.measurable.comp
    (measurable_integral_gaussianDensity_H_rl P hH_meas t))

private lemma integral_gaussianDensity_H_eq_rl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    {fH : ℝ → ℝ} (hfH_meas : Measurable fH) (hfH_nn : ∀ h, 0 ≤ fH h)
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) (t : ℝ≥0) (x : ℝ) :
    ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P =
      ∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h := by
  have hres : (P.map H).restrict (Set.Ioo (0 : ℝ) 1) = P.map H :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_map_H_rl P hH_meas hH_mem)
  have hmeas_g : Measurable (fun h ↦ gaussianDensity h (t : ℝ) x) :=
    (measurable_gaussianDensity_uncurry_rl t).comp (measurable_id.prodMk measurable_const)
  rw [← integral_map hH_meas.aemeasurable hmeas_g.aestronglyMeasurable, ← hres, hmapH]
  change ∫ h in Set.Ioo (0 : ℝ) 1,
      gaussianDensity h (t : ℝ) x ∂(volume.withDensity (ENNReal.ofReal ∘ fH)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (ENNReal.continuous_ofReal.measurable.comp hfH_meas)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun h _ ↦ ?_
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hfH_nn h), smul_eq_mul, mul_comm]

/-- Marginal PDF formula: when `H` has Lebesgue density `fH`, the marginal law of `rlFbmRE B H t`
(`0 < (t : ℝ)`) coincides with `volume.withDensity` against
`x ↦ ENNReal.ofReal (∫ h in Set.Ioo 0 1, gaussianDensity h t x * fH h)`. -/
theorem pdf_rlFbmRE_eq_integral_gaussianDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {fH : ℝ → ℝ} (hfH_meas : Measurable fH)
    (hfH_nn : ∀ h, 0 ≤ fH h) (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) :
    P.map (rlFbmRE B H t) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h) := by
  rw [map_rlFbmRE_eq_withDensity hB hH_meas hH_mem hindep ht]
  congr 1; ext x; congr 1
  exact integral_gaussianDensity_H_eq_rl hH_meas hH_mem hfH_meas hfH_nn hmapH t x

/-- Almost-everywhere `pdf` form of `pdf_rlFbmRE_eq_integral_gaussianDensity`. -/
theorem pdf_rlFbmRE_ae_eq_integral_gaussianDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {fH : ℝ → ℝ} (hfH_meas : Measurable fH)
    (hfH_nn : ∀ h, 0 ≤ fH h) (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) :
    pdf (rlFbmRE B H t) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h) := by
  have hsm : StronglyMeasurable (fun q : ℝ × ℝ ↦ gaussianDensity q.2 (t : ℝ) q.1 * fH q.2) :=
    (((measurable_gaussianDensity_uncurry_rl t).comp
      (measurable_snd.prodMk measurable_fst)).mul (hfH_meas.comp measurable_snd)).stronglyMeasurable
  have hmeas_int : Measurable
      (fun x : ℝ ↦ ∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h) :=
    (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).measurable
  rw [pdf_def, pdf_rlFbmRE_eq_integral_gaussianDensity hB hH_meas hH_mem hindep ht
    hfH_meas hfH_nn hmapH]
  exact Measure.rnDeriv_withDensity volume (ENNReal.continuous_ofReal.measurable.comp hmeas_int)

/-- `P`-integrability of `|rlFbmRE B H t ω| ^ q` for every `0 < q`. -/
theorem integrable_abs_rpow_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    Integrable (fun ω ↦ |rlFbmRE B H t ω| ^ q) P := by
  let Φ : (ℕ × ℕ → ℝ) × ℝ → ℝ := fun u ↦ |rlFbmFromPath u.2 t u.1| ^ q
  have hΦ : Measurable Φ :=
    (continuous_abs.measurable.comp (measurable_rlFbmFromPath_curried t)).pow_const q
  have hae : (fun ω ↦ |rlFbmRE B H t ω| ^ q) =ᵐ[P] fun ω ↦ Φ (dyadicMkRL B hB ω, H ω) :=
    (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ congrArg (fun x : ℝ ↦ |x| ^ q) (hω t)
  refine (integrable_congr hae).mpr (integrable_comp_dyadicMkRL_of_ae_bound hB hH_meas hindep hΦ
    (ae_mem_Ioo_map_H_rl P hH_meas hH_mem) (φ := fun h ω ↦ |rlFbm B h t ω| ^ q)
    (fun h _ ↦ (rlFbm_ae_eq_rlFbmREMk_forall hB h).mono fun _ hω ↦
      congrArg (fun x : ℝ ↦ |x| ^ q) (hω t).symm)
    (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun h hh ↦ (integral_abs_rpow_rlFbm_cond hB hh.1 hh.2 hq t).1)
    (C := absMomentConst q * max 1 ((t : ℝ) ^ q)) fun h hh ↦ ?_)
  rw [(integral_abs_rpow_rlFbm_cond hB hh.1 hh.2 hq t).2]
  exact mul_le_mul_of_nonneg_left (rpow_mul_H_le_max_rl t.coe_nonneg hq hh)
    (absMomentConst_pos (by linarith)).le

/-- `q`-th absolute moment of `rlFbmRE B H t` (`0 < q`, general `0 ≤ t` form):
`∫ ω, |rlFbmRE B H t ω| ^ q ∂P = absMomentConst q * ∫ ω, (t : ℝ) ^ (q * H ω) ∂P`. -/
theorem integral_abs_rpow_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    ∫ ω, |rlFbmRE B H t ω| ^ q ∂P = absMomentConst q * ∫ ω, (t : ℝ) ^ (q * H ω) ∂P := by
  have hint := integrable_abs_rpow_rlFbmRE hB hH_meas hH_mem hindep hq t
  let φ : ℝ → ℝ := fun x ↦ |x| ^ q
  have hφ : Measurable φ := (continuous_abs.measurable.pow_const q)
  change ∫ ω, φ (rlFbmRE B H t ω) ∂P = _
  rw [integral_fun_rlFbmRE hB hH_meas hindep hφ hint]
  have hcongr : (fun h : ℝ ↦ ∫ ω, |rlFbm B h t ω| ^ q ∂P) =ᵐ[P.map H]
      fun h ↦ absMomentConst q * (t : ℝ) ^ (q * h) :=
    (ae_mem_Ioo_map_H_rl P hH_meas hH_mem).mono fun h hh ↦
      (integral_abs_rpow_rlFbm_cond hB hh.1 hh.2 hq t).2
  change ∫ h, (∫ ω, |rlFbm B h t ω| ^ q ∂P) ∂(P.map H) = _
  rw [integral_congr_ae hcongr, integral_const_mul]
  exact congrArg (absMomentConst q * ·) (integral_map hH_meas.aemeasurable
    (measurable_rpow_mul_H_rl measurable_id _ q).aestronglyMeasurable)

/-- Moment-generating-function form of the `q`-th absolute moment of `rlFbmRE B H t` (`0 < q`,
`0 < (t : ℝ)`):
`∫ ω, |rlFbmRE B H t ω| ^ q ∂P = absMomentConst q * momentGenFun P H (q * Real.log (t : ℝ))`. -/
theorem integral_abs_rpow_rlFbmRE_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {q : ℝ} (hq : 0 < q) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω, |rlFbmRE B H t ω| ^ q ∂P =
      absMomentConst q * momentGenFun P H (q * Real.log (t : ℝ)) := by
  rw [integral_abs_rpow_rlFbmRE hB hH_meas hH_mem hindep hq t, momentGenFun_mul_log P H ht]

/-- Membership of `rlFbmRE B H t` in `L^2(P)`. -/
theorem memLp_two_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) : MemLp (rlFbmRE B H t) 2 P := by
  rw [memLp_two_iff_integrable_sq (aemeasurable_rlFbmRE hB hH_meas t).aestronglyMeasurable]
  simpa only [Real.rpow_two, sq_abs] using
    integrable_abs_rpow_rlFbmRE hB hH_meas hH_mem hindep zero_lt_two t

/-- `P`-integrability of `rlFbmRE B H t`. -/
theorem integrable_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) : Integrable (rlFbmRE B H t) P :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  (memLp_two_rlFbmRE hB hH_meas hH_mem hindep t).integrable one_le_two

/-- Mean-zero property `∫ ω, rlFbmRE B H t ω ∂P = 0` for every `t : ℝ≥0`. -/
theorem integral_rlFbmRE_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) : ∫ ω, rlFbmRE B H t ω ∂P = 0 := by
  have hint := integrable_rlFbmRE hB hH_meas hH_mem hindep t
  change ∫ ω, id (rlFbmRE B H t ω) ∂P = 0
  rw [integral_fun_rlFbmRE hB hH_meas hindep measurable_id hint]
  exact integral_eq_zero_of_ae ((ae_mem_Ioo_map_H_rl P hH_meas hH_mem).mono fun h hh ↦
    integral_rlFbm_eq_zero_cond hB hh.1 hh.2 t)

/-- Second moment of `rlFbmRE B H t` (general `0 ≤ t` form):
`∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P`. -/
theorem integral_rlFbmRE_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) : ∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P := by
  simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs] using
    integral_abs_rpow_rlFbmRE hB hH_meas hH_mem hindep zero_lt_two t

/-- Second moment of `rlFbmRE B H t` in MGF form (`0 < (t : ℝ)`):
`∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = momentGenFun P H (2 * Real.log (t : ℝ))`. -/
theorem integral_rlFbmRE_sq_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω, (rlFbmRE B H t ω) ^ 2 ∂P = momentGenFun P H (2 * Real.log (t : ℝ)) := by
  simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs] using
    integral_abs_rpow_rlFbmRE_mgf hB hH_meas hH_mem hindep zero_lt_two ht

/-- Variance of `rlFbmRE B H t` (general `0 ≤ t` form). -/
theorem variance_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t : ℝ≥0) : Var[rlFbmRE B H t; P] = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P := by
  rw [variance_of_integral_eq_zero (aemeasurable_rlFbmRE hB hH_meas t)
    (integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep t)]
  exact integral_rlFbmRE_sq hB hH_meas hH_mem hindep t

/-- Variance of `rlFbmRE B H t` in MGF form (`0 < (t : ℝ)`). -/
theorem variance_rlFbmRE_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    Var[rlFbmRE B H t; P] = momentGenFun P H (2 * Real.log (t : ℝ)) := by
  rw [variance_of_integral_eq_zero (aemeasurable_rlFbmRE hB hH_meas t)
    (integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep t)]
  exact integral_rlFbmRE_sq_mgf hB hH_meas hH_mem hindep ht

/-! ### 4. Proposition IV.6: Autocovariance of RL FBMRE -/

private lemma measurable_rlCovFormula_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ rlCovFormula p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ rlCovFormula p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ 2 * p.1 * (p.2.1 + p.2.2) ^ (p.1 - 1 / 2) *
        p.2.1 ^ (p.1 + 1 / 2) / (p.1 + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 - p.1) 1 (3 / 2 + p.1) (p.2.1 / (p.2.1 + p.2.2)) := by
    ext p; exact rlCovFormula_apply p.1 p.2.1 p.2.2
  rw [heq]
  have hp1 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.1) := measurable_fst
  have ht : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hτ : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hhg : Measurable (fun p : ℝ × ℝ × ℝ ↦
      Real.hypergeometricAnalytic (1 / 2 - p.1) 1 (3 / 2 + p.1) (p.2.1 / (p.2.1 + p.2.2))) :=
    Real.measurable_hypergeometricAnalytic_param (measurable_const.sub hp1) measurable_const
      (measurable_const.add hp1) (ht.div (ht.add hτ))
  exact ((((measurable_const.mul hp1).mul ((ht.add hτ).pow (hp1.sub measurable_const))).mul
    (ht.pow (hp1.add measurable_const))).div (hp1.add measurable_const)).mul hhg

private lemma measurable_rlCovFormula_H {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ}
    (hH_meas : Measurable H) (t τ : ℝ) : Measurable (fun ω ↦ rlCovFormula (H ω) t τ) :=
  measurable_rlCovFormula_uncurry.comp (hH_meas.prodMk (measurable_const.prodMk measurable_const))

private lemma measurable_rlIncrementVarFormula_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ rlIncrementVarFormula p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ rlIncrementVarFormula p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ (p.2.1 + p.2.2) ^ (2 * p.1) + p.2.1 ^ (2 * p.1) -
        2 * rlCovFormula p.1 p.2.1 p.2.2 := by
    ext p; exact rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula p.1 p.2.1 p.2.2
  rw [heq]
  have hp1 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.1) := measurable_fst
  have ht : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hτ : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := measurable_snd.comp measurable_snd
  exact (((ht.add hτ).pow (measurable_const.mul hp1)).add
    (ht.pow (measurable_const.mul hp1))).sub
    (measurable_const.mul measurable_rlCovFormula_uncurry)

private lemma rlCovFormula_eq_sqrt_mul {h t τ : ℝ} (hh0 : 0 < h) (ht : 0 ≤ t) (hτ : 0 < τ) :
    rlCovFormula h t τ = Real.sqrt (t / (t + τ)) *
      (2 * h * (t * (t + τ)) ^ h / (h + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 - h) 1 (3 / 2 + h) (t / (t + τ))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0p : (0 : ℝ) ^ (h + 1 / 2) = 0 := Real.zero_rpow (by positivity)
    have h0h : (0 * (0 + τ)) ^ h = 0 := by rw [zero_mul, Real.zero_rpow hh0.ne']
    rw [rlCovFormula_apply, h0p, h0h]; ring
  · have htτ : 0 < t + τ := add_pos ht_pos hτ
    rw [rlCovFormula_apply, Real.sqrt_div ht, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.mul_rpow ht htτ.le, Real.rpow_add ht_pos, Real.rpow_sub htτ]
    field_simp [(Real.rpow_pos_of_pos htτ (1 / 2)).ne', (by positivity : h + 1 / 2 ≠ 0)]

private lemma integral_rlCovFormula_eq_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {H : Ω → ℝ} (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) :
    ∫ ω, rlCovFormula (H ω) t τ ∂P = Real.sqrt (t / (t + τ)) *
      ∫ ω, (2 * H ω * (t * (t + τ)) ^ H ω / (H ω + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 - H ω) 1 (3 / 2 + H ω) (t / (t + τ))) ∂P := by
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all P fun ω ↦ rlCovFormula_eq_sqrt_mul (hH_mem ω).1 ht hτ)

private lemma abs_rlCovFormula_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {t τ : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) : |rlCovFormula h t τ| ≤ max 1 ((t + τ) ^ 2) := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  let τ₀ : ℝ≥0 := Real.toNNReal τ
  have hτ₀ : 0 < (τ₀ : ℝ) := by rw [Real.coe_toNNReal _ hτ.le]; exact hτ
  have h1 := memLp_rlFbmKernel hh0 t₀
  have h2 := memLp_rlFbmKernel hh0 (t₀ + τ₀)
  have hinner : rlCovFormula h t τ =
      ⟪h1.toLp (rlFbmKernel h t₀), h2.toLp (rlFbmKernel h (t₀ + τ₀))⟫_ℝ := by
    rw [inner_toLp_halfLineMeasure h1 h2,
      integral_rlFbmKernel_mul_hypergeometricAnalytic hh0 t₀ τ₀ hτ₀,
      Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hτ.le, rlCovFormula_apply]
  rw [hinner]
  have hcs := abs_real_inner_le_norm (h1.toLp (rlFbmKernel h t₀))
    (h2.toLp (rlFbmKernel h (t₀ + τ₀)))
  rw [norm_toLp_rlFbmKernel hh0 t₀, norm_toLp_rlFbmKernel hh0 (t₀ + τ₀), NNReal.coe_add,
    Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hτ.le] at hcs
  have ht_le : t ^ h ≤ (t + τ) ^ h := Real.rpow_le_rpow ht (by linarith) hh0.le
  have hmul_eq : (t + τ) ^ h * (t + τ) ^ h = (t + τ) ^ (2 * h) := by
    rw [← Real.rpow_add (add_pos_of_nonneg_of_pos ht hτ), two_mul]
  refine hcs.trans ((mul_le_mul_of_nonneg_right ht_le
    (Real.rpow_nonneg (add_nonneg ht hτ.le) _)).trans (hmul_eq ▸
      rpow_two_mul_H_le_max_sq (t + τ) (t + τ) (add_nonneg ht hτ.le) le_rfl ⟨hh0, hh1⟩))

private lemma abs_rlCovFormula_le_max_sq {h u τ : ℝ} (T : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (hu : 0 ≤ u) (hτ : 0 < τ) (huτT : u + τ ≤ T) :
    |rlCovFormula h u τ| ≤ max 1 (T ^ 2) :=
  (abs_rlCovFormula_le hh0 hh1 hu hτ).trans
    (max_le_max (le_refl (1 : ℝ)) (sq_le_sq' (by linarith) huτT))

/-- Autocovariance of `rlFbmRE B H` expressed as `∫ ω, rlCovFormula (H ω) t τ ∂P` for
`t, τ : ℝ≥0` with `0 < (τ : ℝ)`. -/
theorem covariance_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbmRE B H t, rlFbmRE B H (t + τ); P] = ∫ ω, rlCovFormula (H ω) (t : ℝ) (τ : ℝ) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm_t := memLp_two_rlFbmRE hB hH_meas hH_mem hindep t
  have hm_add := memLp_two_rlFbmRE hB hH_meas hH_mem hindep (t + τ)
  rw [covariance_eq_sub hm_t hm_add, integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep t,
    integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep (t + τ), mul_zero, sub_zero]
  let mulFun : ℝ → ℝ → ℝ := fun x y ↦ x * y
  have hmul : Measurable (Function.uncurry mulFun) := measurable_fst.mul measurable_snd
  change ∫ ω, mulFun (rlFbmRE B H t ω) (rlFbmRE B H (t + τ) ω) ∂P = _
  rw [integral_pair_rlFbmRE hB hH_meas hindep hmul (hm_t.integrable_mul hm_add)]
  have hcongr : (fun h : ℝ ↦ ∫ ω, rlFbm B h t ω * rlFbm B h (t + τ) ω ∂P) =ᵐ[P.map H]
      fun h ↦ rlCovFormula h (t : ℝ) (τ : ℝ) := by
    filter_upwards [ae_mem_Ioo_map_H_rl P hH_meas hH_mem] with h hh
    have hcov := covariance_eq_sub (memLp_two_rlFbm_cond hB hh.1 hh.2 t)
      (memLp_two_rlFbm_cond hB hh.1 hh.2 (t + τ))
    rw [integral_rlFbm_eq_zero_cond hB hh.1 hh.2 t,
      integral_rlFbm_eq_zero_cond hB hh.1 hh.2 (t + τ), mul_zero, sub_zero] at hcov
    change cov[rlFbm B h t, rlFbm B h (t + τ); P] =
      ∫ ω, rlFbm B h t ω * rlFbm B h (t + τ) ω ∂P at hcov
    rw [← hcov]; exact covariance_rlFbm_cond hB hh.1 hh.2 t τ hτ
  have hmeas_cov : Measurable (fun h : ℝ ↦ rlCovFormula h (t : ℝ) (τ : ℝ)) :=
    measurable_rlCovFormula_H measurable_id (t : ℝ) (τ : ℝ)
  change ∫ h, (∫ ω, rlFbm B h t ω * rlFbm B h (t + τ) ω ∂P) ∂(P.map H) = _
  rw [integral_congr_ae hcongr]
  exact integral_map hH_meas.aemeasurable hmeas_cov.aestronglyMeasurable

/-- Explicit `√(t / (t + τ))` hypergeometric integral form of the autocovariance of
`rlFbmRE B H` for `t, τ : ℝ≥0` with `0 < (τ : ℝ)`. -/
theorem covariance_rlFbmRE_eq_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbmRE B H t, rlFbmRE B H (t + τ); P] =
      Real.sqrt ((t : ℝ) / ((t : ℝ) + (τ : ℝ))) *
        ∫ ω, (2 * H ω * ((t : ℝ) * ((t : ℝ) + (τ : ℝ))) ^ H ω / (H ω + 1 / 2) *
          Real.hypergeometricAnalytic (1 / 2 - H ω) 1 (3 / 2 + H ω)
            ((t : ℝ) / ((t : ℝ) + (τ : ℝ)))) ∂P := by
  rw [covariance_rlFbmRE hB hH_meas hH_mem hindep t τ hτ]
  exact integral_rlCovFormula_eq_sqrt_mul P hH_mem t.coe_nonneg hτ

/-! ### 5. Proposition IV.7: Expected TAMSD of RL FBMRE -/

private lemma integrable_rlFbmRE_tamsd_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (T : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun q : ℝ × Ω ↦
        (rlFbmREMk B hB H (Real.toNNReal (q.1 + τ)) q.2 -
          rlFbmREMk B hB H (Real.toNNReal q.1) q.2) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (T - τ))).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let F : ℝ × Ω → ℝ := fun q ↦
    (rlFbmREMk B hB H (Real.toNNReal (q.1 + τ)) q.2 -
      rlFbmREMk B hB H (Real.toNNReal q.1) q.2) ^ 2
  have hF_meas : Measurable F :=
    (((measurable_uncurry_rlFbmREMk hB hH_meas).comp
      ((continuous_real_toNNReal.measurable.comp (measurable_fst.add measurable_const)).prodMk
        measurable_snd)).sub
      ((measurable_uncurry_rlFbmREMk hB hH_meas).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_snd))).pow_const 2
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ sq_nonneg _)]
  change (∫⁻ z, ENNReal.ofReal (F z)
    ∂((volume.restrict (Set.Ioc (0 : ℝ) (T - τ))).prod P)) < ∞
  rw [lintegral_prod (fun z ↦ ENNReal.ofReal (F z))
    (ENNReal.continuous_ofReal.measurable.comp hF_meas).aemeasurable]
  let M : ℝ := 4 * max 1 (T ^ 2)
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (T - τ),
      (∫⁻ ω, ENNReal.ofReal (F (u, ω)) ∂P) ≤ ENNReal.ofReal M := fun u hu ↦ by
    let s₀ : ℝ≥0 := Real.toNNReal u; let t₀ : ℝ≥0 := Real.toNNReal (u + τ)
    have hae_u : (fun ω ↦ F (u, ω)) =ᵐ[P] fun ω ↦ (rlFbmRE B H t₀ ω - rlFbmRE B H s₀ ω) ^ 2 :=
      (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ by simp only [F, s₀, t₀, hω]
    have hm_t := memLp_two_rlFbmRE hB hH_meas hH_mem hindep t₀
    have hm_s := memLp_two_rlFbmRE hB hH_meas hH_mem hindep s₀
    have hi_sub : Integrable (fun ω ↦ (rlFbmRE B H t₀ ω - rlFbmRE B H s₀ ω) ^ 2) P :=
      (hm_t.sub hm_s).integrable_sq
    have hi_sum : Integrable
        (fun ω ↦ 2 * (rlFbmRE B H t₀ ω) ^ 2 + 2 * (rlFbmRE B H s₀ ω) ^ 2) P :=
      (hm_t.integrable_sq.const_mul 2).add (hm_s.integrable_sq.const_mul 2)
    have hcongr : ∫⁻ ω, ENNReal.ofReal (F (u, ω)) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((rlFbmRE B H t₀ ω - rlFbmRE B H s₀ ω) ^ 2) ∂P :=
      lintegral_congr_ae (hae_u.mono fun _ hω ↦ congrArg ENNReal.ofReal hω)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hi_sub (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hint_le := integral_mono hi_sub hi_sum fun ω ↦ by
      nlinarith [sq_nonneg (rlFbmRE B H t₀ ω + rlFbmRE B H s₀ ω)]
    rw [integral_add (hm_t.integrable_sq.const_mul 2) (hm_s.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul, integral_rlFbmRE_sq hB hH_meas hH_mem hindep t₀,
      integral_rlFbmRE_sq hB hH_meas hH_mem hindep s₀] at hint_le
    have hbd_rpow (a : ℝ) (ha : 0 ≤ a) (haT : a ≤ T) : ∫ ω, a ^ (2 * H ω) ∂P ≤ max 1 (T ^ 2) :=
      (integral_mono (integrable_rpow_mul_H_rl P hH_meas hH_mem a ha zero_lt_two)
        (integrable_const (max 1 (T ^ 2))) fun ω ↦
          rpow_two_mul_H_le_max_sq a T ha haT (hH_mem ω)).trans_eq (by simp)
    have ht₀_val : (t₀ : ℝ) = u + τ := Real.coe_toNNReal _ (by linarith [hu.1])
    have hs₀_val : (s₀ : ℝ) = u := Real.coe_toNNReal _ hu.1.le
    refine ENNReal.ofReal_le_ofReal (hint_le.trans ?_)
    have h1 := hbd_rpow (t₀ : ℝ) t₀.coe_nonneg (by linarith [hu.2])
    have h2 := hbd_rpow (s₀ : ℝ) s₀.coe_nonneg (by linarith [hu.2])
    dsimp only [M]; linarith
  refine (setLIntegral_mono' measurableSet_Ioc hbound).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `P`-integrability of `tamsd (rlFbmRE B H) T τ` for `0 ≤ τ < T`. -/
theorem integrable_tamsd_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) : Integrable (tamsd (rlFbmRE B H) T τ) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hint_right :=
    (integrable_rlFbmRE_tamsd_prod hB hH_meas hH_mem hindep T hτ).integral_prod_right
  have hae : tamsd (rlFbmRE B H) T τ =ᵐ[P]
      fun ω ↦ (1 / (T - τ)) * ∫ u in Set.Ioc (0 : ℝ) (T - τ),
        (rlFbmREMk B hB H (Real.toNNReal (u + τ)) ω -
          rlFbmREMk B hB H (Real.toNNReal u) ω) ^ 2 := by
    filter_upwards [rlFbmRE_ae_eq_rlFbmREMk_forall hB H] with ω hω
    rw [tamsd_apply, intervalIntegral.integral_of_le (sub_pos.mpr hτT).le]
    congr 2; ext u; rw [hω, hω]
  exact (hint_right.const_mul (1 / (T - τ))).congr hae.symm

private lemma integrable_rlCovFormula_H {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) {u τ : ℝ} (T : ℝ) (hu : 0 ≤ u) (hτ : 0 < τ)
    (huτT : u + τ ≤ T) : Integrable (fun ω ↦ rlCovFormula (H ω) u τ) P := by
  refine Integrable.of_bound (measurable_rlCovFormula_H hH_meas u τ).aestronglyMeasurable
    (max 1 (T ^ 2)) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_rlCovFormula_le_max_sq T (hH_mem ω).1 (hH_mem ω).2 hu hτ huτT

private lemma integral_rlFbmRE_add_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (s τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (rlFbmRE B H (s + τ) ω - rlFbmRE B H s ω) ^ 2 ∂P =
      ∫ ω, rlIncrementVarFormula (H ω) (s : ℝ) (τ : ℝ) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm1 := memLp_two_rlFbmRE hB hH_meas hH_mem hindep (s + τ)
  have hm0 := memLp_two_rlFbmRE hB hH_meas hH_mem hindep s
  have hcov := covariance_eq_sub hm0 hm1
  simp only [Pi.mul_apply, integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep s,
    integral_rlFbmRE_eq_zero hB hH_meas hH_mem hindep (s + τ), mul_zero, sub_zero] at hcov
  have hexp : (fun ω ↦ (rlFbmRE B H (s + τ) ω - rlFbmRE B H s ω) ^ 2) =
      fun ω ↦ (rlFbmRE B H (s + τ) ω) ^ 2 + (rlFbmRE B H s ω) ^ 2 -
        2 * (rlFbmRE B H s ω * rlFbmRE B H (s + τ) ω) := by ext ω; ring
  have hi01 : Integrable (fun ω ↦ (rlFbmRE B H (s + τ) ω) ^ 2 + (rlFbmRE B H s ω) ^ 2) P :=
    hm1.integrable_sq.add hm0.integrable_sq
  have him2 : Integrable (fun ω ↦ 2 * (rlFbmRE B H s ω * rlFbmRE B H (s + τ) ω)) P :=
    (hm0.integrable_mul hm1).const_mul 2
  rw [hexp, integral_sub hi01 him2, integral_add hm1.integrable_sq hm0.integrable_sq,
    integral_const_mul, ← hcov, integral_rlFbmRE_sq hB hH_meas hH_mem hindep (s + τ),
    integral_rlFbmRE_sq hB hH_meas hH_mem hindep s,
    covariance_rlFbmRE hB hH_meas hH_mem hindep s τ hτ, NNReal.coe_add]
  have hg1 := integrable_rpow_mul_H_rl P hH_meas hH_mem ((s : ℝ) + (τ : ℝ))
    (add_nonneg s.coe_nonneg hτ.le) zero_lt_two
  have hg2 := integrable_rpow_mul_H_rl P hH_meas hH_mem (s : ℝ) s.coe_nonneg zero_lt_two
  have hg12 : Integrable (fun ω ↦ ((s : ℝ) + (τ : ℝ)) ^ (2 * H ω) + (s : ℝ) ^ (2 * H ω)) P :=
    hg1.add hg2
  have hg32 : Integrable (fun ω ↦ 2 * rlCovFormula (H ω) (s : ℝ) (τ : ℝ)) P :=
    (integrable_rlCovFormula_H P hH_meas hH_mem ((s : ℝ) + (τ : ℝ))
      s.coe_nonneg hτ le_rfl).const_mul 2
  rw [← integral_add hg1 hg2, ← integral_const_mul 2, ← integral_sub hg12 hg32]
  exact integral_congr_ae (ae_of_all P fun ω ↦
    (rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula (H ω) (s : ℝ) (τ : ℝ)).symm)

private lemma integral_tamsd_rlFbmRE_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P = (1 / (T - τ)) *
      ∫ u in Set.Ioc (0 : ℝ) (T - τ), ∫ ω, rlIncrementVarFormula (H ω) u τ ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hint_prod := integrable_rlFbmRE_tamsd_prod hB hH_meas hH_mem hindep T hτ.le
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T - τ))
  let F : ℝ × Ω → ℝ := fun q ↦
    (rlFbmREMk B hB H (Real.toNNReal (q.1 + τ)) q.2 -
      rlFbmREMk B hB H (Real.toNNReal q.1) q.2) ^ 2
  have hae : tamsd (rlFbmRE B H) T τ =ᵐ[P] fun ω ↦ (1 / (T - τ)) * ∫ u, F (u, ω) ∂ν := by
    filter_upwards [rlFbmRE_ae_eq_rlFbmREMk_forall hB H] with ω hω
    rw [tamsd_apply, intervalIntegral.integral_of_le (sub_pos.mpr hτT).le]
    congr 2; ext u; simp only [F, hω]
  rw [integral_congr_ae hae, integral_const_mul, ← integral_prod_symm F hint_prod,
    integral_prod F hint_prod]
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) (T - τ),
      ∫ ω, F (u, ω) ∂P = ∫ ω, rlIncrementVarFormula (H ω) u τ ∂P := by
    intro u hu
    let s₀ : ℝ≥0 := Real.toNNReal u
    let τ₀ : ℝ≥0 := Real.toNNReal τ
    have hadd : Real.toNNReal (u + τ) = s₀ + τ₀ := Real.toNNReal_add hu.1.le hτ.le
    have hτ₀ : 0 < (τ₀ : ℝ) := by rw [Real.coe_toNNReal _ hτ.le]; exact hτ
    have hae_u : (fun ω ↦ F (u, ω)) =ᵐ[P]
        fun ω ↦ (rlFbmRE B H (s₀ + τ₀) ω - rlFbmRE B H s₀ ω) ^ 2 :=
      (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ by simp only [F, hadd, s₀, hω]
    rw [integral_congr_ae hae_u,
      integral_rlFbmRE_add_sub_sq_eq hB hH_meas hH_mem hindep s₀ τ₀ hτ₀,
      Real.coe_toNNReal _ hu.1.le, Real.coe_toNNReal _ hτ.le]
  change (1 / (T - τ)) * ∫ u in Set.Ioc (0 : ℝ) (T - τ), (∫ ω, F (u, ω) ∂P) = _
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]

/-- Expectation of the TAMSD `tamsd (rlFbmRE B H) T τ` in terms of `momentGenFun` and the
hypergeometric autocovariance integral for `0 < τ < T`. -/
theorem integral_tamsd_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P =
      (1 / (T - τ)) * (∫ t in (0 : ℝ)..(T - τ),
          (momentGenFun P H (2 * Real.log (t + τ)) + momentGenFun P H (2 * Real.log t))) -
        (2 / (T - τ)) * ∫ t in (0 : ℝ)..(T - τ),
          Real.sqrt (t / (t + τ)) *
            ∫ ω, (2 * H ω * (t * (t + τ)) ^ H ω / (H ω + 1 / 2) *
              Real.hypergeometricAnalytic (1 / 2 - H ω) 1 (3 / 2 + H ω) (t / (t + τ))) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  rw [integral_tamsd_rlFbmRE_eq_setIntegral hB hH_meas hH_mem hindep hτ hτT]
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) (T - τ),
      ∫ ω, rlIncrementVarFormula (H ω) u τ ∂P =
        (momentGenFun P H (2 * Real.log (u + τ)) + momentGenFun P H (2 * Real.log u)) -
          2 * (Real.sqrt (u / (u + τ)) *
            ∫ ω, (2 * H ω * (u * (u + τ)) ^ H ω / (H ω + 1 / 2) *
              Real.hypergeometricAnalytic (1 / 2 - H ω) 1 (3 / 2 + H ω) (u / (u + τ))) ∂P) := by
    intro u hu
    have hg1 := integrable_rpow_mul_H_rl P hH_meas hH_mem (u + τ)
      (by linarith [hu.1, hτ]) zero_lt_two
    have hg2 := integrable_rpow_mul_H_rl P hH_meas hH_mem u hu.1.le zero_lt_two
    have hg12 : Integrable (fun ω ↦ (u + τ) ^ (2 * H ω) + u ^ (2 * H ω)) P := hg1.add hg2
    have hg32 : Integrable (fun ω ↦ 2 * rlCovFormula (H ω) u τ) P :=
      (integrable_rlCovFormula_H P hH_meas hH_mem T hu.1.le hτ (by linarith [hu.2])).const_mul 2
    have heq_int : (fun ω ↦ rlIncrementVarFormula (H ω) u τ) =
        fun ω ↦ ((u + τ) ^ (2 * H ω) + u ^ (2 * H ω)) - 2 * rlCovFormula (H ω) u τ :=
      funext fun ω ↦ rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula (H ω) u τ
    rw [heq_int, integral_sub hg12 hg32, integral_add hg1 hg2, integral_const_mul,
      ← momentGenFun_mul_log P H (add_pos hu.1 hτ), ← momentGenFun_mul_log P H hu.1,
      integral_rlCovFormula_eq_sqrt_mul P hH_mem hu.1.le hτ]
  have hint_mgf : IntervalIntegrable
      (fun u : ℝ ↦ momentGenFun P H (2 * Real.log (u + τ)) + momentGenFun P H (2 * Real.log u))
      volume 0 (T - τ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsub_pos.le]
    have hmeas_mgf (c : ℝ) : Measurable (fun u : ℝ ↦ momentGenFun P H (2 * Real.log (u + c))) := by
      have hsm : StronglyMeasurable (fun q : ℝ × Ω ↦ Real.exp (2 * Real.log (q.1 + c) * H q.2)) :=
        (((measurable_const.mul
          (Real.measurable_log.comp (measurable_fst.add measurable_const))).mul
          (hH_meas.comp measurable_snd))).exp.stronglyMeasurable
      simpa only [momentGenFun_apply] using (hsm.integral_prod_right' (ν := P)).measurable
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (((hmeas_mgf τ).add (hmeas_mgf 0)).aestronglyMeasurable.congr (ae_of_all _ fun u ↦ by simp))
      (2 * max 1 (T ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hbd (a : ℝ) (ha : 0 < a) (haT : a ≤ T) :
        ‖momentGenFun P H (2 * Real.log a)‖ ≤ max 1 (T ^ 2) := by
      rw [momentGenFun_mul_log P H ha,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg ha.le _)]
      exact (integral_mono (integrable_rpow_mul_H_rl P hH_meas hH_mem a ha.le zero_lt_two)
        (integrable_const (max 1 (T ^ 2))) fun ω ↦
          rpow_two_mul_H_le_max_sq a T ha.le haT (hH_mem ω)).trans_eq (by simp)
    have h1 := hbd (u + τ) (add_pos hu.1 hτ) (by linarith [hu.2])
    have h2 := hbd u hu.1 (by linarith [hu.2])
    exact (norm_add_le _ _).trans (by linarith)
  have hint_cov : IntervalIntegrable (fun u : ℝ ↦
      Real.sqrt (u / (u + τ)) *
        ∫ ω, (2 * H ω * (u * (u + τ)) ^ H ω / (H ω + 1 / 2) *
          Real.hypergeometricAnalytic (1 / 2 - H ω) 1 (3 / 2 + H ω) (u / (u + τ))) ∂P)
      volume 0 (T - τ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsub_pos.le]
    have hmeas_cov : Measurable (fun u : ℝ ↦ ∫ ω, rlCovFormula (H ω) u τ ∂P) :=
      ((measurable_rlCovFormula_uncurry.comp ((hH_meas.comp measurable_snd).prodMk
        (measurable_fst.prodMk measurable_const))).stronglyMeasurable.integral_prod_right'
        (ν := P)).measurable
    refine (IntegrableOn.of_bound measure_Ioc_lt_top hmeas_cov.aestronglyMeasurable
      (max 1 (T ^ 2)) ?_).congr_fun
      (fun u hu ↦ integral_rlCovFormula_eq_sqrt_mul P hH_mem hu.1.le hτ) measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hint_ω := integrable_rlCovFormula_H P hH_meas hH_mem T hu.1.le hτ (by linarith [hu.2])
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_ω.norm
      (integrable_const (max 1 (T ^ 2))) fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rlCovFormula_le_max_sq T (hH_mem ω).1 (hH_mem ω).2 hu.1.le hτ
          (by linarith [hu.2])).trans_eq (by simp))
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hsub_pos.le,
    intervalIntegral.integral_sub hint_mgf (hint_cov.const_mul 2),
    intervalIntegral.integral_const_mul]
  ring

/-- Closed-form expectation identity for the TAMSD of `rlFbmRE B H` (`0 < τ < T`):
`∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P = ∫ ω, rlTamsdFormula (H ω) T τ ∂P`. -/
theorem integral_tamsd_rlFbmRE_eq_expectation_formula {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (rlFbmRE B H) T τ ω ∂P = ∫ ω, rlTamsdFormula (H ω) T τ ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T - τ))
  let G : ℝ × Ω → ℝ := fun q ↦ rlIncrementVarFormula (H q.2) q.1 τ
  have hG_meas : Measurable G := measurable_rlIncrementVarFormula_uncurry.comp
    ((hH_meas.comp measurable_snd).prodMk (measurable_fst.prodMk measurable_const))
  have hG_bound : ∀ (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) (T - τ)) (ω : Ω),
      ‖G (u, ω)‖ ≤ 4 * max 1 (T ^ 2) := fun u hu ω ↦ by
    dsimp only [G]
    rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula, Real.norm_eq_abs]
    have h1 := rpow_two_mul_H_le_max_sq (u + τ) T (by linarith [hu.1, hτ]) (by linarith [hu.2])
      (hH_mem ω)
    have h2 := rpow_two_mul_H_le_max_sq u T hu.1.le (by linarith [hu.2]) (hH_mem ω)
    have h3 := abs_rlCovFormula_le_max_sq T (hH_mem ω).1 (hH_mem ω).2 hu.1.le hτ
      (by linarith [hu.2])
    have h1nn : 0 ≤ (u + τ) ^ (2 * H ω) := Real.rpow_nonneg (by linarith [hu.1, hτ]) _
    have h2nn : 0 ≤ u ^ (2 * H ω) := Real.rpow_nonneg hu.1.le _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (add_nonneg h1nn h2nn), abs_mul,
      abs_of_nonneg zero_le_two]; linarith)
  have hG_int : Integrable G (ν.prod P) := by
    have : IsFiniteMeasure ν := ⟨by
      dsimp only [ν]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (4 * max 1 (T ^ 2)) ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hG_meas.norm measurable_const)]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ae_of_all P fun ω ↦ hG_bound u hu ω
  rw [integral_tamsd_rlFbmRE_eq_setIntegral hB hH_meas hH_mem hindep hτ hτT]
  change (1 / (T - τ)) * ∫ u, (∫ ω, G (u, ω) ∂P) ∂ν = _
  rw [← integral_prod G hG_int, integral_prod_symm G hG_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only [G, ν]; rw [← intervalIntegral.integral_of_le hsub_pos.le]
  exact integral_rlIncrementVarFormula_eq_rlTamsdFormula (hH_mem ω).1 hτ hτT

/-! ### 6. Proposition IV.8: Second Moment of Increments of RL FBMRE -/

/-- `P`-integrability of `(processIncrement (rlFbmRE B H) τ t ω) ^ 2` for `t, τ : ℝ≥0`. -/
theorem integrable_increment_sq_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t τ : ℝ≥0) : Integrable (fun ω ↦ (processIncrement (rlFbmRE B H) τ t ω) ^ 2) P := by
  simp only [processIncrement_apply]
  exact ((memLp_two_rlFbmRE hB hH_meas hH_mem hindep (t + τ)).sub
    (memLp_two_rlFbmRE hB hH_meas hH_mem hindep t)).integrable_sq

/-- Second moment of the increment process `processIncrement (rlFbmRE B H) τ t` for
`t, τ : ℝ≥0` with `0 < (τ : ℝ)`. -/
theorem integral_increment_sq_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (rlFbmRE B H) τ t ω) ^ 2 ∂P =
      ∫ ω, rlIncrementVarFormula (H ω) (t : ℝ) (τ : ℝ) ∂P := by
  have hint := integrable_increment_sq_rlFbmRE hB hH_meas hH_mem hindep t τ
  let φ : ℝ → ℝ → ℝ := fun y x ↦ (y - x) ^ 2
  have hφ : Measurable (Function.uncurry φ) := (measurable_fst.sub measurable_snd).pow_const 2
  have heq_l : (fun ω ↦ (processIncrement (rlFbmRE B H) τ t ω) ^ 2) =
      fun ω ↦ φ (rlFbmRE B H (t + τ) ω) (rlFbmRE B H t ω) := by
    ext ω; simp [φ, processIncrement_apply]
  rw [heq_l, integral_pair_rlFbmRE hB hH_meas hindep hφ (heq_l ▸ hint)]
  have hcongr : (fun h : ℝ ↦ ∫ ω, φ (rlFbm B h (t + τ) ω) (rlFbm B h t ω) ∂P) =ᵐ[P.map H]
      fun h ↦ rlIncrementVarFormula h (t : ℝ) (τ : ℝ) :=
    (ae_mem_Ioo_map_H_rl P hH_meas hH_mem).mono fun h hh ↦ by
      simpa only [φ, processIncrement_apply] using
        integral_increment_sq_rlFbm_cond hB hh.1 hh.2 t τ hτ
  have hmeas_v : Measurable (fun h : ℝ ↦ rlIncrementVarFormula h (t : ℝ) (τ : ℝ)) :=
    measurable_rlIncrementVarFormula_uncurry.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  rw [integral_congr_ae hcongr]
  exact integral_map hH_meas.aemeasurable hmeas_v.aestronglyMeasurable

/-! ### 7. Remark IV.1: Non-Stationarity and Non-Ergodicity of RL FBMRE Increments -/

private lemma halfLineMeasure_singleton_eq_zero (t : ℝ≥0) : halfLineMeasure {t} = 0 := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(t : ℝ)} = {t} := by ext; simp
  rw [← hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.map_apply,
    map_coe_halfLineMeasure_eq_restrict_Ioi, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma rlFbm_half_ae_eq_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    rlFbm B (1 / 2) t =ᵐ[P] B t := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  let f : Lp ℝ 2 halfLineMeasure := indicatorConstLp 2 (s := Set.Ioc 0 t) measurableSet_Ioc
    (halfLineMeasure_Ioc_ne_top 0 t) (1 : ℝ)
  have hne_ae (a : ℝ≥0) : ∀ᵐ s : ℝ≥0 ∂halfLineMeasure, s ≠ a := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
      halfLineMeasure_singleton_eq_zero a
  have htoLp : (memLp_rlFbmKernel hh0 t).toLp (rlFbmKernel (1 / 2) t) = f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_rlFbmKernel hh0 t).coeFn_toLp,
      indicatorConstLp_coeFn (μ := halfLineMeasure) (p := 2) (hs := measurableSet_Ioc)
        (hμs := halfLineMeasure_Ioc_ne_top 0 t) (c := (1 : ℝ)),
      hne_ae 0, hne_ae t] with s hs1 hs2 hs0 hst_ne
    rw [hs1, hs2, rlFbmKernel_apply]
    by_cases hst : (s : ℝ) < (t : ℝ)
    · have hmem : s ∈ Set.Ioc 0 t := ⟨pos_iff_ne_zero.mpr hs0, (NNReal.coe_lt_coe.mp hst).le⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h, Set.indicator_of_mem hmem]
      norm_num [Real.rpow_zero]
    · have hnot : s ∉ Set.Ioc 0 t :=
        fun h ↦ hst (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne h.2 hst_ne))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst, Set.indicator_of_notMem hnot]
  have hw := rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 (by norm_num : (1 / 2 : ℝ) < 1) t
  rw [htoLp, wienerIntegralHalfLine_indicatorConstLp_Ioc_of_le hB (zero_le : (0 : ℝ≥0) ≤ t) 1,
    one_smul, hB.toL2_zero, sub_zero] at hw
  exact hw.trans (hB.coeFn_toL2 t)

private lemma integrable_rlIncrementVar_one_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun ω ↦ rlIncrementVarFormula (H ω) 1 1) P := by
  refine Integrable.of_bound ?_ (4 * 4) (ae_of_all P fun ω ↦ ?_)
  · have heq_v : (fun ω ↦ rlIncrementVarFormula (H ω) 1 1) =
        fun ω ↦ (2 : ℝ) ^ (2 * H ω) + (1 : ℝ) ^ (2 * H ω) - 2 * rlCovFormula (H ω) 1 1 := by
      ext ω; rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula]; norm_num
    rw [heq_v]
    exact (((measurable_const.pow (measurable_const.mul hH_meas)).add
      (measurable_const.pow (measurable_const.mul hH_meas))).sub
      (measurable_const.mul (measurable_rlCovFormula_H hH_meas 1 1))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula]
    have h1_le := rpow_two_mul_H_le_max_sq 2 2 zero_le_two le_rfl (hH_mem ω)
    have hcov_le : |rlCovFormula (H ω) 1 1| ≤ 4 :=
      (abs_rlCovFormula_le (hH_mem ω).1 (hH_mem ω).2 zero_le_one zero_lt_one).trans
        (by norm_num)
    norm_num at h1_le
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.one_rpow]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_mul,
      abs_of_nonneg zero_le_two]; linarith)

private lemma not_isStationaryProcess_of_ne_ae_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) (hindep : IndepFun (fun ω t ↦ B t ω) H P)
    (hne : ¬ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) :
    ¬ IsStationaryProcess (unitIncrementSeq (rlFbmRE B H)) P := by
  intro hstat
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsq_eq : ∫ ω, (unitIncrementSeq (rlFbmRE B H) 1 ω) ^ 2 ∂P =
      ∫ ω, (unitIncrementSeq (rlFbmRE B H) 0 ω) ^ 2 ∂P :=
    (hstat.identDistrib_coord 1).sq.integral_eq
  have h0 : ∫ ω, (unitIncrementSeq (rlFbmRE B H) 0 ω) ^ 2 ∂P = 1 := by
    have heq : (fun ω ↦ (unitIncrementSeq (rlFbmRE B H) 0 ω) ^ 2) =
        fun ω ↦ (rlFbmRE B H 1 ω) ^ 2 := by
      ext ω; simp only [unitIncrementSeq_apply, Nat.cast_zero, zero_add, rlFbmRE_zero, sub_zero]
    rw [heq, integral_rlFbmRE_sq hB hH_meas hH_mem hindep 1]
    simp
  let g : ℝ → ℝ := fun h ↦ 2 * h * rlIncrementIntegral 1 1 h
  have hrew_pt (ω : Ω) : rlIncrementVarFormula (H ω) 1 1 = 1 + g (H ω) := by
    have h2H : (2 * H ω : ℝ) ≠ 0 := by linarith [(hH_mem ω).1]
    rw [rlIncrementVarFormula_eq_incrementIntegral (hH_mem ω).1 zero_le_one zero_lt_one,
      Real.one_rpow, mul_one, mul_add, mul_one_div_cancel h2H, add_comm]
  have hg_int : Integrable (fun ω ↦ g (H ω)) P := by
    have heq_g : (fun ω ↦ g (H ω)) = fun ω ↦ rlIncrementVarFormula (H ω) 1 1 - 1 :=
      funext fun ω ↦ by rw [hrew_pt ω]; ring
    rw [heq_g]
    exact (integrable_rlIncrementVar_one_one P hH_meas hH_mem).sub (integrable_const 1)
  have h1 : ∫ ω, (unitIncrementSeq (rlFbmRE B H) 1 ω) ^ 2 ∂P = 1 + ∫ ω, g (H ω) ∂P := by
    have heq_inc : unitIncrementSeq (rlFbmRE B H) 1 = processIncrement (rlFbmRE B H) 1 1 := by
      simp [unitIncrementSeq_def]
    rw [heq_inc, integral_increment_sq_rlFbmRE hB hH_meas hH_mem hindep 1 1 zero_lt_one]
    simp only [NNReal.coe_one]
    rw [show (fun ω ↦ rlIncrementVarFormula (H ω) 1 1) = fun ω ↦ 1 + g (H ω) from
      funext hrew_pt, integral_add (integrable_const 1) hg_int, integral_const]
    simp
  have hg_pos : 0 < ∫ ω, g (H ω) ∂P := by
    have hg_nn : ∀ ω, 0 ≤ g (H ω) := fun ω ↦
      mul_nonneg (by linarith [(hH_mem ω).1]) (rlIncrementIntegral_nonneg zero_le_one zero_lt_one)
    rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
    have hsub : {ω | H ω ≠ 1 / 2} ⊆ Function.support (fun ω ↦ g (H ω)) := fun ω hω ↦ by
      rw [Function.mem_support]
      exact (mul_pos (by linarith [(hH_mem ω).1])
        (rlIncrementIntegral_pos_of_ne_half (hH_mem ω).1 zero_lt_one zero_lt_one hω)).ne'
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr fun hzero ↦ hne (ae_iff.mpr hzero))
      (measure_mono hsub)
  linarith

private lemma isErgodicProcess_unitIncrementSeq_of_ae_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hae_half : H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) :
    IsErgodicProcess (unitIncrementSeq (rlFbmRE B H)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hae_inc : ∀ n : ℕ, unitIncrementSeq (rlFbmRE B H) n =ᵐ[P]
      fun ω ↦ B (((n + 1 : ℕ) : ℝ≥0)) ω - B (n : ℝ≥0) ω := by
    intro n
    have hae_rl (t : ℝ≥0) : rlFbmRE B H t =ᵐ[P] rlFbm B (1 / 2) t :=
      hae_half.mono fun _ hω ↦ by simp only [rlFbmRE_apply, hω]
    filter_upwards [hae_rl ((n : ℝ≥0) + 1), hae_rl (n : ℝ≥0),
      rlFbm_half_ae_eq_brownian hB ((n : ℝ≥0) + 1),
      rlFbm_half_ae_eq_brownian hB (n : ℝ≥0)] with ω h1 h0 hb1 hb0
    simp only [unitIncrementSeq_apply, Nat.cast_add, Nat.cast_one, h1, h0, hb1, hb0]
  have hind : iIndepFun (fun (n : ℕ) ω ↦ B (((n + 1 : ℕ) : ℝ≥0)) ω - B (n : ℝ≥0) ω) P :=
    hB.hasIndepIncrements.nat fun m n hmn ↦ by exact_mod_cast hmn
  have hlaw (n : ℕ) : HasLaw (fun ω ↦ B (((n + 1 : ℕ) : ℝ≥0)) ω - B (n : ℝ≥0) ω)
      (gaussianReal 0 1) P := by
    have hsub := hB.hasLaw_sub ((n + 1 : ℕ) : ℝ≥0) (n : ℝ≥0)
    have hn : nndist (((n + 1 : ℕ) : ℝ≥0).1) ((n : ℝ≥0).1) = 1 := NNReal.coe_injective <| by
      rw [coe_nndist, Real.dist_eq, show (((n + 1 : ℕ) : ℝ≥0).1) = (n : ℝ) + 1 by simp,
        show ((n : ℝ≥0).1) = (n : ℝ) by simp]
      norm_num
    rwa [hn] at hsub
  exact (isErgodicProcess_of_iIndepFun_identDistrib hind
    fun n ↦ (hlaw n).identDistrib (hlaw 0)).congr_ae fun n ↦ (hae_inc n).symm

/-- Stationarity dichotomy: the unit-increment sequence `unitIncrementSeq (rlFbmRE B H)` is
strictly stationary under `P` if and only if `H = 1 / 2` `P`-almost surely. -/
theorem isStationaryProcess_unitIncrementSeq_rlFbmRE_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    IsStationaryProcess (unitIncrementSeq (rlFbmRE B H)) P ↔ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) :=
  ⟨fun hstat ↦ by_contra fun hne ↦
      not_isStationaryProcess_of_ne_ae_half hB hH_meas hH_mem hindep hne hstat,
    fun hae ↦ (isErgodicProcess_unitIncrementSeq_of_ae_half hB hae).isStationaryProcess⟩

/-- Ergodicity dichotomy: the unit-increment sequence `unitIncrementSeq (rlFbmRE B H)` is ergodic
under `P` if and only if `H = 1 / 2` `P`-almost surely. -/
theorem isErgodicProcess_unitIncrementSeq_rlFbmRE_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    IsErgodicProcess (unitIncrementSeq (rlFbmRE B H)) P ↔ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) :=
  ⟨fun herg ↦ (isStationaryProcess_unitIncrementSeq_rlFbmRE_iff hB hH_meas hH_mem hindep).mp
      herg.isStationaryProcess,
    isErgodicProcess_unitIncrementSeq_of_ae_half hB⟩

/-- Whenever `H` is not `P`-almost surely equal to `1 / 2`, the unit-increment sequence
`unitIncrementSeq (rlFbmRE B H)` is not strictly stationary under `P`. -/
theorem not_isStationaryProcess_unitIncrementSeq_rlFbmRE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hne : ¬ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) :
    ¬ IsStationaryProcess (unitIncrementSeq (rlFbmRE B H)) P :=
  fun hstat ↦ hne ((isStationaryProcess_unitIncrementSeq_rlFbmRE_iff hB hH_meas hH_mem hindep).mp
    hstat)

/-- Whenever `H` is not `P`-almost surely equal to `1 / 2`, the unit-increment sequence
`unitIncrementSeq (rlFbmRE B H)` is not ergodic under `P`. -/
theorem not_isErgodicProcess_unitIncrementSeq_rlFbmRE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hne : ¬ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) :
    ¬ IsErgodicProcess (unitIncrementSeq (rlFbmRE B H)) P :=
  fun herg ↦ hne ((isErgodicProcess_unitIncrementSeq_rlFbmRE_iff hB hH_meas hH_mem hindep).mp
    herg)

/-- When `H` has a probability density with respect to Lebesgue measure `volume`, `H` is not
`P`-a.s. equal to `1 / 2`, so the unit increments of `rlFbmRE B H` are neither stationary nor
ergodic. -/
theorem not_isStationaryProcess_unitIncrementSeq_rlFbmRE_of_hasPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ}
    (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) (hpdf : HasPDF H P volume) :
    ¬ IsStationaryProcess (unitIncrementSeq (rlFbmRE B H)) P ∧
      ¬ IsErgodicProcess (unitIncrementSeq (rlFbmRE B H)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hne : ¬ H =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    intro hae
    have hsingleton : P.map H {(1 / 2 : ℝ)} = 0 :=
      (hasPDF_iff.mp hpdf).2.2 Real.volume_singleton
    rw [Measure.map_apply hH_meas (measurableSet_singleton _)] at hsingleton
    have hprob : P (H ⁻¹' {(1 / 2 : ℝ)}) = 1 :=
      (prob_compl_eq_zero_iff (hH_meas (measurableSet_singleton _))).mp (ae_iff.mp hae)
    rw [hprob] at hsingleton
    exact one_ne_zero hsingleton
  exact ⟨not_isStationaryProcess_unitIncrementSeq_rlFbmRE hB hH_meas hH_mem hindep hne,
    not_isErgodicProcess_unitIncrementSeq_rlFbmRE hB hH_meas hH_mem hindep hne⟩

/-! ### 8. Theorem IV.3: Simultaneous Trajectory Hölder Continuity of RL FBMRE -/

/-- If `0 < H₁ < 1` and `H` takes values in `(H₁, 1)`, then `rlFbmRE B H` on `[0, 1]` admits a
coordinatewise measurable, everywhere continuous modification whose trajectories are `P`-almost
surely `κ`-Hölder continuous simultaneously for all `κ ∈ (0, H₁)`. -/
theorem exists_holder_modification_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : Ω → ℝ} (hH_meas : Measurable H)
    (hindep : IndepFun (fun ω t ↦ B t ω) H P) {H₁ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo H₁ 1) :
    ∃ Y : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t, Measurable (Y t)) ∧
      IsModification P (fun t : Set.Icc (0 : ℝ) 1 ↦ rlFbmRE B H (Real.toNNReal t)) Y ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ᵐ ω ∂P, ∀ κ : ℝ≥0, (κ : ℝ) ∈ Set.Ioo 0 H₁ →
        ∃ K : ℝ≥0, HolderWith K κ (fun t ↦ Y t ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  obtain ⟨C₀, hC₀_pos, hker_le⟩ := exists_rlFbmKernel_sub_sq_le_on_unit hH₁0 hH₁1
  let Xmk : Set.Icc (0 : ℝ) 1 → Ω → ℝ := fun t ω ↦ rlFbmREMk B hB H (Real.toNNReal t) ω
  have hXmk_ae (t : Set.Icc (0 : ℝ) 1) :
      (fun ω ↦ rlFbmRE B H (Real.toNNReal t) ω) =ᵐ[P] Xmk t :=
    (rlFbmRE_ae_eq_rlFbmREMk_forall hB H).mono fun _ hω ↦ hω (Real.toNNReal t)
  have hmom : ∀ q : ℝ, 1 / H₁ < q → ∃ C : ℝ, 0 < C ∧
      ∀ s t : Set.Icc (0 : ℝ) 1,
        Integrable (fun ω ↦ |Xmk t ω - Xmk s ω| ^ q) P ∧
        ∫ ω, |Xmk t ω - Xmk s ω| ^ q ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) := by
    intro q hq_gt
    have hq : 0 < q := lt_trans (one_div_pos.mpr hH₁0) hq_gt
    let C : ℝ := absMomentConst q * C₀ ^ (q / 2)
    have hC_pos : 0 < C :=
      mul_pos (absMomentConst_pos (by linarith)) (Real.rpow_pos_of_pos hC₀_pos _)
    refine ⟨C, hC_pos, fun s t ↦ ?_⟩
    let s₀ : ℝ≥0 := Real.toNNReal s
    let t₀ : ℝ≥0 := Real.toNNReal t
    have hs₀_le1 : s₀ ≤ 1 := by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr s.2.2
    have ht₀_le1 : t₀ ≤ 1 := by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr t.2.2
    have hts_eq : |(t₀ : ℝ) - (s₀ : ℝ)| = |(t : ℝ) - (s : ℝ)| := by
      rw [Real.coe_toNNReal _ t.2.1, Real.coe_toNNReal _ s.2.1]
    let Φ : (ℕ × ℕ → ℝ) × ℝ → ℝ := fun u ↦
      |rlFbmFromPath u.2 t₀ u.1 - rlFbmFromPath u.2 s₀ u.1| ^ q
    have hΦ : Measurable Φ := (continuous_abs.measurable.comp
      ((measurable_rlFbmFromPath_curried t₀).sub (measurable_rlFbmFromPath_curried s₀))).pow_const q
    have hae_diff : (fun ω ↦ |Xmk t ω - Xmk s ω| ^ q) =ᵐ[P]
        fun ω ↦ Φ (dyadicMkRL B hB ω, H ω) := ae_of_all P fun _ ↦ rfl
    have hae_h (h : ℝ) : (fun ω ↦ Φ (dyadicMkRL B hB ω, h)) =ᵐ[P]
        fun ω ↦ |rlFbm B h t₀ ω - rlFbm B h s₀ ω| ^ q :=
      (rlFbm_ae_eq_rlFbmREMk_forall hB h).mono fun _ hω ↦
        congrArg (fun x : ℝ ↦ |x| ^ q) (congrArg₂ HSub.hSub (hω t₀).symm (hω s₀).symm)
    have hcond_mom : ∀ h ∈ Set.Ioo H₁ 1,
        Integrable (fun ω ↦ |rlFbm B h t₀ ω - rlFbm B h s₀ ω| ^ q) P ∧
        ∫ ω, |rlFbm B h t₀ ω - rlFbm B h s₀ ω| ^ q ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) := by
      intro h hh
      have hh0 : 0 < h := lt_trans hH₁0 hh.1
      let σ2 : ℝ := ∫ u, (rlFbmKernel h t₀ u - rlFbmKernel h s₀ u) ^ 2 ∂halfLineMeasure
      let σ : ℝ := Real.sqrt σ2
      have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hσ2_le : σ2 ≤ C₀ * |(t : ℝ) - (s : ℝ)| ^ (2 * H₁) := by
        simpa only [hts_eq] using hker_le hh.1 hh.2 hs₀_le1 ht₀_le1
      have hlaw : HasLaw (fun ω ↦ rlFbm B h t₀ ω - rlFbm B h s₀ ω)
          (gaussianReal 0 ((σ ^ 2).toNNReal)) P := by
        let f₁ := (memLp_rlFbmKernel hh0 t₀).toLp (rlFbmKernel h t₀)
        let f₀ := (memLp_rlFbmKernel hh0 s₀).toLp (rlFbmKernel h s₀)
        have hae_w : (fun ω ↦ rlFbm B h t₀ ω - rlFbm B h s₀ ω) =ᵐ[P]
            ⇑(wienerIntegralHalfLine hB (f₁ - f₀)) := by
          rw [map_sub]
          filter_upwards [rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh.2 t₀,
            rlFbm_ae_eq_wienerIntegralHalfLine hB hh0 hh.2 s₀,
            Lp.coeFn_sub (wienerIntegralHalfLine hB f₁) (wienerIntegralHalfLine hB f₀)] with
            ω h1 h0 hsub
          rw [h1, h0, ← Pi.sub_apply, ← hsub]
        have hv : ‖f₁ - f₀‖₊ ^ 2 = (σ ^ 2).toNNReal := NNReal.coe_injective <| by
          rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _ (sq_nonneg σ), Real.sq_sqrt hσ2_nn,
            ← (memLp_rlFbmKernel hh0 t₀).toLp_sub (memLp_rlFbmKernel hh0 s₀),
            norm_sq_toLp_halfLineMeasure]
          rfl
        exact (hv ▸ hasLaw_wienerIntegralHalfLine hB (f₁ - f₀)).congr hae_w
      obtain ⟨hint_h, heq_h⟩ := integral_abs_rpow_gaussianReal (Real.sqrt_nonneg σ2) hq hlaw
      have hσq : σ ^ q = σ2 ^ (q / 2) := by
        rw [show σ = σ2 ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow σ2, ← Real.rpow_mul hσ2_nn]
        congr 1; ring
      have hbd_pow : σ2 ^ (q / 2) ≤ C₀ ^ (q / 2) * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) := by
        refine (Real.rpow_le_rpow hσ2_nn hσ2_le (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        congr 2; ring
      refine ⟨hint_h, ?_⟩
      rw [heq_h, hσq]
      exact (mul_le_mul_of_nonneg_left hbd_pow (absMomentConst_pos (by linarith)).le).trans_eq
        (by dsimp only [C]; ring)
    have hae_map_H1 : ∀ᵐ h ∂(P.map H), h ∈ Set.Ioo H₁ 1 := ae_mem_Ioo_map_H_rl P hH_meas hH_mem
    have hts_le1 : |(t : ℝ) - (s : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.2.1, s.2.2], by linarith [t.2.2, s.2.1]⟩
    have hC_bd : C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) ≤ C :=
      mul_le_of_le_one_right hC_pos.le (Real.rpow_le_one (abs_nonneg _) hts_le1 (by positivity))
    have hint_diff : Integrable (fun ω ↦ |Xmk t ω - Xmk s ω| ^ q) P :=
      (integrable_congr hae_diff).mpr (integrable_comp_dyadicMkRL_of_ae_bound hB hH_meas hindep
        hΦ hae_map_H1 (φ := fun h ω ↦ |rlFbm B h t₀ ω - rlFbm B h s₀ ω| ^ q)
        (fun h _ ↦ hae_h h) (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun h hh ↦ (hcond_mom h hh).1) fun h hh ↦ (hcond_mom h hh).2.trans hC_bd)
    refine ⟨hint_diff, ?_⟩
    rw [integral_congr_ae hae_diff,
      integral_comp_dyadicMkRL hB hH_meas hindep hΦ (hint_diff.congr hae_diff)]
    have hcongr_le : (fun h : ℝ ↦ ∫ ω, Φ (dyadicMkRL B hB ω, h) ∂P) ≤ᵐ[P.map H]
        fun _ ↦ C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) :=
      hae_map_H1.mono fun h hh ↦ by
        dsimp only; rw [integral_congr_ae (hae_h h)]; exact (hcond_mom h hh).2
    have hint_outer : Integrable (fun h : ℝ ↦ ∫ ω, Φ (dyadicMkRL B hB ω, h) ∂P) (P.map H) := by
      have hW_meas := measurable_dyadicMkRL B hB
      have : IsProbabilityMeasure (P.map (dyadicMkRL B hB)) :=
        (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable
        hH_meas.aemeasurable).mp (indepFun_dyadicMkRL hB hindep)
      have hint_prod : Integrable Φ ((P.map (dyadicMkRL B hB)).prod (P.map H)) :=
        hprod ▸ (integrable_map_measure hΦ.aestronglyMeasurable
          (hW_meas.prodMk hH_meas).aemeasurable).mpr (hint_diff.congr hae_diff)
      have heq_f : (fun h ↦ ∫ w, Φ (w, h) ∂(P.map (dyadicMkRL B hB))) =
          fun h ↦ ∫ ω, Φ (dyadicMkRL B hB ω, h) ∂P := funext fun _ ↦
        integral_map hW_meas.aemeasurable
          (hΦ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      exact heq_f ▸ hint_prod.integral_prod_right
    exact (integral_mono_ae hint_outer (integrable_const _) hcongr_le).trans_eq (by simp)
  obtain ⟨Y, hY_meas, hY_mod, hY_cont, hY_hold⟩ := exists_modification_holder_lt
    (fun t ↦ measurable_rlFbmREMk hB hH_meas (Real.toNNReal t)) hH₁0 hmom
  exact ⟨Y, hY_meas, (isModification_iff.mpr hXmk_ae).trans hY_mod, hY_cont, hY_hold⟩

end Papers.arxiv_2410_11546
