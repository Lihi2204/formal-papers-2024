module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.PoissonFuncRepBase
public import TauCeti.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Poisson Functional Representation Lemma

Formalizes the finite-alphabet **Poisson Functional Representation (PFR) Lemma**
(Li–El Gamal 2018) on a single canonical common-randomness probability measure
`commonRandMeasure` on `ℝ`, independent of the alphabet `A` and distributions `(r, q)`.

## Main declarations
* `commonRandMeasure`, `instIsProbabilityMeasure_commonRandMeasure`.
* `quantilePMF`, `measurable_quantilePMF`, `map_volume_restrict_Ioc_quantilePMF`.
* `pfrEncode`, `pfrDecode`, `pfrEncode_pos`, `measurable_pfrEncode`, `measurable_pfrDecode`,
  `map_pfrDecode_pfrEncode`, `lintegral_log_pfrEncode_le`, `integral_log_pfrEncode_le`.

## Source correspondence (`main.tex`)
* `\label{subsec:literature_review}` (`line 107`) & Section II-A (`lines 141–197`):
  common-randomness functional representation used for achievability in Theorem 1.

## Formalization notes
* None in this module; see `Papers/arxiv-2408.15015/CodingTheorem.lean` for the source
  common-randomness independence note on `main.tex` line 156. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

section PoissonFuncRep

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

/-- Pushing forward `commonRandMeasure` along `pfrDecode r (pfrEncode r q u) u` yields
`q.toMeasure`. -/
theorem map_pfrDecode_pfrEncode {r q : PMF A} (hsupp : q.support ⊆ r.support) :
    commonRandMeasure.map (fun u ↦ pfrDecode r (pfrEncode r q u) u) = q.toMeasure := by
  let Ystar : PFROmega → A := fun ω ↦ pfrDecodeOmega r (pfrEncodeOmega r q ω) ω
  have hY_eq : (fun u ↦ pfrDecode r (pfrEncode r q u) u) ∘ pfrCommonRandEquiv = Ystar := by
    ext ω; dsimp [Ystar]
    rw [pfrDecode_def, pfrEncode_def, pfrCommonRandEquiv.symm_apply_apply]
  have hm_dec : Measurable fun u ↦ pfrDecode r (pfrEncode r q u) u :=
    (measurable_pfrDecode r).comp ((measurable_pfrEncode r q).prodMk measurable_id)
  have hm_Y : Measurable Ystar := hY_eq ▸ hm_dec.comp pfrCommonRandEquiv.measurable
  rw [commonRandMeasure_def, Measure.map_map hm_dec pfrCommonRandEquiv.measurable, hY_eq]
  refine Measure.ext_of_singleton fun y₀ ↦ ?_
  rw [Measure.map_apply hm_Y (measurableSet_singleton y₀),
    q.toMeasure_apply_singleton y₀ (measurableSet_singleton y₀)]
  have hle : ∀ y : A, q y ≤ pfrOmegaMeasure (Ystar ⁻¹' {y}) := fun y ↦ by
    rw [← lintegral_minInd_eq r q hsupp y,
      ← lintegral_indicator_one (hm_Y (measurableSet_singleton y))]
    exact lintegral_mono fun ω ↦ minInd_le_indicator_decode r q y ω
  have hsum_P : ∑ y : A, (pfrOmegaMeasure (Ystar ⁻¹' {y})).toReal = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun y : A ↦ Ystar ⁻¹' {y}) := fun a b hab ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (Eq.symm h1 |>.trans h2)
    have hts : ∑ y : A, pfrOmegaMeasure (Ystar ⁻¹' {y}) = 1 := by
      have htf : ∑' y : A, pfrOmegaMeasure (Ystar ⁻¹' {y}) =
          ∑ y : A, pfrOmegaMeasure (Ystar ⁻¹' {y}) := tsum_fintype _
      rw [← htf, ← measure_iUnion hdisj fun y ↦ hm_Y (measurableSet_singleton y),
        show (⋃ y : A, Ystar ⁻¹' {y}) = Set.univ by ext ω; simp, measure_univ]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), hts, ENNReal.toReal_one]
  have heq_real := (Finset.sum_eq_sum_iff_of_le (fun y _ ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (hle y))).mp
      ((PMF.sum_toReal_eq_one q).trans hsum_P.symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (q.apply_ne_top y₀)).mp
    (heq_real y₀ (Finset.mem_univ y₀)).symm

private lemma ae_exists_isUniqueMin (r q : PMF A) (hsupp : q.support ⊆ r.support) :
    ∀ᵐ ω ∂pfrOmegaMeasure,
      ∃ k₀ j₀, j₀ < (ω k₀).1 ∧ isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k₀ j₀) := by
  classical
  let S : PFROmega → ℝ≥0∞ := fun ω ↦ ∑ y₀ : A, minInd r q y₀ ω
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun y₀ _ ↦ measurable_minInd r q y₀
  have hS_le : ∀ ω, S ω ≤ 1 := fun ω ↦
    (Finset.sum_le_sum fun y₀ _ ↦ minInd_le_indicator_decode r q y₀ ω).trans_eq
      (by simp [Set.indicator_apply])
  have hS_int : ∫⁻ ω, S ω ∂pfrOmegaMeasure = 1 := by
    simp_rw [S, lintegral_finsetSum _ fun y₀ _ ↦ measurable_minInd r q y₀,
      lintegral_minInd_eq r q hsupp]
    have htf : ∑' y : A, q y = ∑ y : A, q y := tsum_fintype _
    rw [← htf, q.tsum_coe]
  have hsub0 : ∫⁻ ω, (1 - S ω) ∂pfrOmegaMeasure = 0 := by
    rw [lintegral_sub hS_meas (by rw [hS_int]; exact ENNReal.one_ne_top)
      (Filter.Eventually.of_forall hS_le), lintegral_one, measure_univ, hS_int, tsub_self]
  have hae1 : ∀ᵐ ω ∂pfrOmegaMeasure, S ω = 1 := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hS_meas)).mp hsub0] with ω hω
    exact le_antisymm (hS_le ω) (tsub_eq_zero_iff_le.mp hω)
  filter_upwards [hae1] with ω hω
  by_contra hex; push Not at hex
  have hzero : S ω = 0 := Finset.sum_eq_zero fun y₀ _ ↦ by
    rcases minInd_eq_zero_or_exists r q y₀ ω with h0 | ⟨k₀, j₀, hj₀, _, hu₀, _⟩
    · exact h0
    · exact absurd hu₀ (hex k₀ j₀ hj₀)
  rw [hzero] at hω; simp at hω

private lemma lintegral_eval_markedPFRPP (r : PMF A) {B : Set (ℝ × A)} (hB : MeasurableSet B) :
    ∫⁻ ω, markedPFRPP r ω B ∂pfrOmegaMeasure = markedIntensity r B := by
  have hm := (isPoissonRandomMeasure_markedPFRPP r).lintegral_mecke
    ((measurable_one.indicator hB).comp measurable_fst)
  change ∫⁻ ω, ∫⁻ p, B.indicator 1 p ∂(markedPFRPP r ω) ∂pfrOmegaMeasure =
      ∫⁻ p, ∫⁻ _, B.indicator 1 p ∂pfrOmegaMeasure ∂(markedIntensity r) at hm
  simpa [lintegral_const, measure_univ, lintegral_indicator_one hB] using hm

private lemma log_add_le_tangent {c x m : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    Real.log (c + x) + m / (c + m) ≤ Real.log (c + m) + x / (c + m) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < c + x)
    (by positivity : 0 < c + m))
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hdiv : (c + x) / (c + m) - 1 = x / (c + m) - m / (c + m) := by
    field_simp [(by positivity : c + m ≠ 0)]; ring
  linarith

private lemma lintegral_log_one_add_le (r : PMF A) {B : Set (ℝ × A)} (hB : MeasurableSet B)
    (hB_fin : markedIntensity r B ≠ ∞) (hω_fin : ∀ ω, markedPFRPP r ω B < ∞) :
    ∫⁻ ω, ENNReal.ofReal (Real.log (1 + (markedPFRPP r ω B).toReal)) ∂pfrOmegaMeasure ≤
      ENNReal.ofReal (Real.log (1 + (markedIntensity r B).toReal)) := by
  set m := (markedIntensity r B).toReal
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hpt : ∀ ω : PFROmega,
      ENNReal.ofReal (Real.log (1 + (markedPFRPP r ω B).toReal)) + ENNReal.ofReal (m / (1 + m)) ≤
        ENNReal.ofReal (Real.log (1 + m)) + ENNReal.ofReal (1 + m)⁻¹ * markedPFRPP r ω B :=
    fun ω ↦ by
      have hineq := log_add_le_tangent (c := 1) (x := (markedPFRPP r ω B).toReal) (m := m)
        one_pos ENNReal.toReal_nonneg hm_nn
      rw [div_eq_inv_mul (markedPFRPP r ω B).toReal (1 + m)] at hineq
      have hle := ENNReal.ofReal_le_ofReal hineq
      have h1x : 1 ≤ 1 + (markedPFRPP r ω B).toReal :=
        by linarith [ENNReal.toReal_nonneg (a := markedPFRPP r ω B)]
      rwa [ENNReal.ofReal_add (Real.log_nonneg h1x) (by positivity),
        ENNReal.ofReal_add (Real.log_nonneg (by linarith)) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hω_fin ω).ne] at hle
  have hm_meas : Measurable fun ω ↦ markedPFRPP r ω B :=
    (Measure.measurable_coe hB).comp (measurable_markedPFRPP r)
  have hint := lintegral_mono (μ := pfrOmegaMeasure) hpt
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
    lintegral_const_mul _ hm_meas, lintegral_eval_markedPFRPP r hB,
    ← ENNReal.ofReal_toReal hB_fin, lintegral_const, lintegral_const, measure_univ,
    mul_one, mul_one, ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul] at hint
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hint

private lemma lintegral_expNeg_Ioi_one :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    setIntegral_congr_fun measurableSet_Ioi (f := fun t ↦ Real.exp (-t))
      (g := fun t ↦ Real.exp ((-1 : ℝ) * t)) fun _ _ ↦ by simp,
    integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0]
  norm_num

private lemma lintegral_t_mul_expNeg_Ioi_one :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) ∂volume = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (by norm_num) one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (le_of_lt ht) (Real.exp_pos _).le),
    setIntegral_congr_fun measurableSet_Ioi (f := fun t ↦ t * Real.exp (-t))
      (g := fun t ↦ t ^ (1 : ℝ) * Real.exp (-t ^ (1 : ℝ))) fun _ _ ↦ by simp [Real.rpow_one],
    integral_rpow_mul_exp_neg_rpow one_pos (by norm_num : (-1 : ℝ) < 1)]
  norm_num [Real.Gamma_two]

private lemma lintegral_exp_neg_mul_log_add_le {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
        ENNReal.ofReal (Real.log (2 + τ * w)) ∂volume ≤ ENNReal.ofReal (Real.log (2 + w)) := by
  have hpt : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-τ)) * ENNReal.ofReal (Real.log (2 + τ * w)) +
        ENNReal.ofReal (w / (2 + w)) * ENNReal.ofReal (Real.exp (-τ)) ≤
      ENNReal.ofReal (Real.log (2 + w)) * ENNReal.ofReal (Real.exp (-τ)) +
        ENNReal.ofReal (w / (2 + w)) * ENNReal.ofReal (τ * Real.exp (-τ)) := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    have hineq := mul_le_mul_of_nonneg_right
      (log_add_le_tangent (by norm_num : (0 : ℝ) < 2) (mul_nonneg hτ0 hw) hw)
      (Real.exp_pos (-τ)).le
    have h1 : (Real.log (2 + τ * w) + w / (2 + w)) * Real.exp (-τ) =
        Real.exp (-τ) * Real.log (2 + τ * w) + (w / (2 + w)) * Real.exp (-τ) := by ring
    have h2 : (Real.log (2 + w) + (τ * w) / (2 + w)) * Real.exp (-τ) =
        Real.log (2 + w) * Real.exp (-τ) + (w / (2 + w)) * (τ * Real.exp (-τ)) := by ring
    rw [h1, h2] at hineq
    have hle := ENNReal.ofReal_le_ofReal hineq
    rwa [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by nlinarith)))
        (mul_nonneg (by positivity) (Real.exp_pos _).le),
      ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (mul_nonneg hτ0 (Real.exp_pos _).le)),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.log_nonneg (by linarith)),
      ENNReal.ofReal_mul (by positivity)] at hle
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_expNeg_Ioi_one, lintegral_t_mul_expNeg_Ioi_one,
    mul_one, mul_one] at hint
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hint

omit [Nonempty A] in
private lemma klDiv_pmf_eq_sum_pfrWeight (r q : PMF A) (hsupp : q.support ⊆ r.support) :
    klDiv q.toMeasure r.toMeasure = ENNReal.ofReal
      (∑ y : A, if r y = 0 then 0 else (r y).toReal * klFun (pfrWeight r q y)) := by
  have hac : q.toMeasure ≪ r.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hry : r y = 0 := by
      simpa [PMF.toMeasure_apply_singleton] using
        measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
    have hqy : q y = 0 := by
      by_contra hne; exact absurd hry (by simpa using hsupp ((PMF.mem_support_iff q y).mpr hne))
    simp [hqy]
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (pfrWeight_nonneg r q y))])]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton r y (measurableSet_singleton y)]
  by_cases hry : r y = 0
  · simp [hry]
  · simp only [hry, ↓reduceIte]
    have hset : q y = q.toMeasure.rnDeriv r.toMeasure y * r y := by
      have h := Measure.setLIntegral_rnDeriv hac {y}
      rwa [lintegral_singleton, PMF.toMeasure_apply_singleton q y (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton r y (measurableSet_singleton y), eq_comm] at h
    have hrn_real : (q.toMeasure.rnDeriv r.toMeasure y).toReal = pfrWeight r q y := by
      have htr := congrArg ENNReal.toReal hset; rw [ENNReal.toReal_mul] at htr
      rw [pfrWeight_def]
      exact eq_div_of_mul_eq (ENNReal.toReal_pos hry (r.apply_ne_top y)).ne' htr.symm
    rw [hrn_real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (r.apply_ne_top y), mul_comm]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
private lemma pfr_sum_log2w_le_kl (r q : PMF A) (hsupp : q.support ⊆ r.support) :
    (∑ y : A, if r y = 0 ∨ q y = 0 then 0 else (q y).toReal * Real.log (2 + pfrWeight r q y)) ≤
      (∑ y : A, if r y = 0 then 0 else (r y).toReal * klFun (pfrWeight r q y)) + 2 := by
  have hpt : ∀ y : A,
      (if r y = 0 ∨ q y = 0 then 0 else (q y).toReal * Real.log (2 + pfrWeight r q y)) +
          (r y).toReal ≤
        (if r y = 0 then 0 else (r y).toReal * klFun (pfrWeight r q y)) +
          (q y).toReal + (q y).toReal * Real.log 3 + (r y).toReal * Real.exp (-1) := fun y ↦ by
    by_cases hry : r y = 0
    · have hqy : q y = 0 := by
        by_contra hne; exact absurd hry (by simpa using hsupp ((PMF.mem_support_iff q y).mpr hne))
      simp [hry, hqy]
    · by_cases hqy : q y = 0
      · simp only [hry, hqy, or_true, ↓reduceIte, zero_add, ENNReal.toReal_zero, add_zero]
        rw [show pfrWeight r q y = 0 by simp [pfrWeight_def, hqy], klFun_zero, mul_one]
        linarith [mul_nonneg (ENNReal.toReal_nonneg (a := r y)) (Real.exp_pos (-1)).le]
      · simp only [hry, hqy, or_self, ↓reduceIte]
        set w := pfrWeight r q y
        have hw_pos : 0 < w := pfrWeight_pos ((pfrHasWeight_def r q y).mpr ⟨hqy, hry⟩)
        have hr_pos : 0 < (r y).toReal := ENNReal.toReal_pos hry (r.apply_ne_top y)
        have hq_eq : (q y).toReal = (r y).toReal * w := by
          dsimp [w]; rw [pfrWeight_def, mul_div_cancel₀ _ hr_pos.ne']
        have hkl : klFun w + w - 1 = w * Real.log w := by rw [klFun_apply]; ring
        have hineq : w * Real.log (2 + w) + 1 ≤ klFun w + w + w * Real.log 3 + Real.exp (-1) := by
          rcases le_or_gt 1 w with hw1 | hw1
          · have h2w : Real.log (2 + w) ≤ Real.log w + Real.log 3 := by
              rw [← Real.log_mul hw_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
              exact Real.log_le_log (by positivity) (by linarith)
            linarith [mul_le_mul_of_nonneg_left h2w hw_pos.le, (Real.exp_pos (-1)).le]
          · have hneg : w * (-Real.log w) ≤ Real.exp (-1) := by
              have h1 := Real.add_one_le_exp (-1 + -Real.log w)
              rw [add_right_comm (-1) (-Real.log w) 1, neg_add_cancel, zero_add,
                Real.exp_add, Real.exp_neg (Real.log w), Real.exp_log hw_pos] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 hw_pos.le
              rw [mul_comm (Real.exp (-1)), ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
                at h2
              linarith
            linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
              (by linarith : 2 + w ≤ 3)) hw_pos.le]
        have hm := mul_le_mul_of_nonneg_left hineq hr_pos.le
        rw [mul_add, mul_add, mul_add, mul_add, mul_one, ← mul_assoc, ← hq_eq,
          ← mul_assoc (r y).toReal w (Real.log 3), ← hq_eq] at hm; linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt y
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one r,
    PMF.sum_toReal_eq_one q, one_mul] at hsum
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog3 : Real.log 3 < 3 / 2 := by
    have hpow : (3 : ℝ) ^ 2 < (Real.exp 1) ^ 3 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
    have hlp := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlp; norm_num at hlp; linarith
  have hexpm1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  linarith

private lemma lintegral_pfrGLog_inner_le (r q : PMF A) (hsupp : q.support ⊆ r.support)
    {y : A} (hy : pfrHasWeight r q y) {t : ℝ} (ht0 : 0 < t) :
    (∫⁻ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y)) ∂pfrOmegaMeasure) ≤
      (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
        ENNReal.ofReal (Real.log (2 + t)) := by
  classical
  let SA : Set (ℝ × A) := leSet r q t y
  let SB : Set (ℝ × A) := (Set.Ioc 0 (t + 1) ×ˢ Set.univ) \ SA
  have hSA : MeasurableSet SA := measurableSet_leSet r q t y
  have hSB : MeasurableSet SB := (measurableSet_Ioc.prod MeasurableSet.univ).diff hSA
  have hind_eval : (fun ω ↦ markedPFRPP r ω SA) ⟂ᵢ[pfrOmegaMeasure]
      (fun ω ↦ markedPFRPP r ω SB) := by
    let fA : Bool → Set (ℝ × A) := fun b ↦ if b then SA else SB
    have hfA : ∀ b, MeasurableSet (fA b) := fun b ↦ by cases b <;> assumption
    have hpd : Pairwise (Function.onFun Disjoint fA) := fun b₁ b₂ hne ↦ by
      cases b₁ <;> cases b₂ <;> first
        | exact absurd rfl hne | exact disjoint_sdiff_self_left | exact disjoint_sdiff_self_right
    exact ((isPoissonRandomMeasure_markedPFRPP r).iIndepFun_eval hfA hpd).indepFun
      (show true ≠ false by decide)
  let g1 : ℝ≥0∞ → ℝ≥0∞ := fun m ↦ if m = 0 then 1 else 0
  let g2 : ℝ≥0∞ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (Real.log (1 + m.toReal))
  have hg1 : Measurable g1 :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hg2 : Measurable g2 := by fun_prop
  have hpt_le : ∀ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y)) ≤
      g1 (markedPFRPP r ω SA) * g2 (markedPFRPP r ω SB) := fun ω ↦ by
    rw [pfrGLog_def]
    by_cases hA0 : markedPFRPP r ω SA = 0
    · have hu : isUniqueMin r q (markedPFRPP r ω + Measure.dirac (t, y)) (t, y) :=
        (isUniqueMin_add_dirac_iff r q _ (isSliceFinite_markedPFRPP r ω) ht0 hy).mpr hA0
      rw [Set.indicator_of_mem hu, ite_eq_left_iff.mpr fun h ↦
        absurd (isSliceFinite_add_dirac (isSliceFinite_markedPFRPP r ω) (t, y)) h]
      have hmem : (t, y) ∈ Set.Ioc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set A) :=
        ⟨⟨ht0, by linarith⟩, Set.mem_univ _⟩
      have hdirac : Measure.dirac (t, y) (Set.Ioc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set A)) = 1 := by
        rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
          Set.indicator_of_mem hmem, Pi.one_apply]
      have hle_b : markedPFRPP r ω (Set.Ioc 0 (t + 1) ×ˢ Set.univ) ≤ markedPFRPP r ω SB :=
        calc markedPFRPP r ω (Set.Ioc 0 (t + 1) ×ˢ Set.univ)
          _ ≤ markedPFRPP r ω (SA ∪ SB) :=
              measure_mono fun p hp ↦ by by_cases hpA : p ∈ SA <;> simp [SB, hp, hpA]
          _ ≤ markedPFRPP r ω SA + markedPFRPP r ω SB := measure_union_le _ _
          _ = markedPFRPP r ω SB := by rw [hA0, zero_add]
      have hbox_le : (markedPFRPP r ω + Measure.dirac (t, y))
          (Set.Ioc 0 (t + 1) ×ˢ Set.univ) ≤ markedPFRPP r ω SB + 1 := by
        rw [add_apply, hdirac]; exact add_le_add_left hle_b 1
      have hB_fin : markedPFRPP r ω SB < ∞ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) (markedPFRPP_Ioc_lt_top r ω (t + 1))
      have hbox_fin : (markedPFRPP r ω + Measure.dirac (t, y))
          (Set.Ioc 0 (t + 1) ×ˢ Set.univ) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB_fin.ne, ENNReal.one_ne_top⟩) hbox_le
      have htr_le : ((markedPFRPP r ω + Measure.dirac (t, y))
          (Set.Ioc 0 (t + 1) ×ˢ Set.univ)).toReal ≤ 1 + (markedPFRPP r ω SB).toReal := by
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB_fin.ne, ENNReal.one_ne_top⟩)
          hbox_le
        rw [ENNReal.toReal_add hB_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one] at htr; linarith
      have hpos_box : 0 < ((markedPFRPP r ω + Measure.dirac (t, y))
          (Set.Ioc 0 (t + 1) ×ˢ Set.univ)).toReal := by
        have h1_le : (1 : ℝ≥0∞) ≤ (markedPFRPP r ω + Measure.dirac (t, y))
            (Set.Ioc 0 (t + 1) ×ˢ Set.univ) := by rw [add_apply, hdirac]; exact le_add_self
        exact lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hbox_fin h1_le)
      simp only [g1, g2, hA0, ↓reduceIte, one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log hpos_box htr_le)
    · have hu : ¬ isUniqueMin r q (markedPFRPP r ω + Measure.dirac (t, y)) (t, y) := by
        rwa [isUniqueMin_add_dirac_iff r q _ (isSliceFinite_markedPFRPP r ω) ht0 hy]
      rw [Set.indicator_of_notMem hu]; exact bot_le
  calc ∫⁻ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y)) ∂pfrOmegaMeasure
    _ ≤ ∫⁻ ω, g1 (markedPFRPP r ω SA) * g2 (markedPFRPP r ω SB) ∂pfrOmegaMeasure :=
        lintegral_mono hpt_le
    _ = (∫⁻ ω, g1 (markedPFRPP r ω SA) ∂pfrOmegaMeasure) *
          (∫⁻ ω, g2 (markedPFRPP r ω SB) ∂pfrOmegaMeasure) :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (hg1.comp ((Measure.measurable_coe hSA).comp (measurable_markedPFRPP r)))
          (hg2.comp ((Measure.measurable_coe hSB).comp (measurable_markedPFRPP r)))
          (hind_eval.comp hg1 hg2)
    _ ≤ (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (2 + t)) := by
        have hSA_set : MeasurableSet {ω : PFROmega | markedPFRPP r ω SA = 0} :=
          measurableSet_eq_fun ((Measure.measurable_coe hSA).comp (measurable_markedPFRPP r))
            measurable_const
        have hf1_eq : ∫⁻ ω, g1 (markedPFRPP r ω SA) ∂pfrOmegaMeasure =
            (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) := by
          rw [show (fun ω ↦ g1 (markedPFRPP r ω SA)) =
              {ω : PFROmega | markedPFRPP r ω SA = 0}.indicator 1 from
            funext fun ω ↦ by simp [g1, Set.indicator], lintegral_indicator_one hSA_set]
          have hvoid := (isPoissonRandomMeasure_markedPFRPP r).voidProb_eq hSA
          rw [Measure.voidProb_def] at hvoid; rw [hvoid, markedIntensity_leSet r q hsupp ht0 hy]
        have hIB_le : markedIntensity r SB ≤ ENNReal.ofReal (t + 1) := by
          refine le_trans (measure_mono Set.sdiff_subset) ?_
          rw [markedIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero,
            measure_univ, mul_one]
        have hf2_le : ∫⁻ ω, g2 (markedPFRPP r ω SB) ∂pfrOmegaMeasure ≤
            ENNReal.ofReal (Real.log (2 + t)) := by
          refine (lintegral_log_one_add_le r hSB
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIB_le) fun ω ↦
            lt_of_le_of_lt (measure_mono Set.sdiff_subset)
              (markedPFRPP_Ioc_lt_top r ω (t + 1))).trans ?_
          refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hIB_le
          rw [ENNReal.toReal_ofReal (by linarith)] at this; linarith
        rw [hf1_eq]; gcongr

/-- **Expected-logarithm bound for PFR**:
$\mathbb{E}[\log K] \le D_{\mathrm{KL}}(q \Vert r) + 2$. -/
theorem lintegral_log_pfrEncode_le {r q : PMF A} (hsupp : q.support ⊆ r.support) :
    ∫⁻ u, ENNReal.ofReal (Real.log (pfrEncode r q u : ℝ)) ∂commonRandMeasure ≤
      klDiv q.toMeasure r.toMeasure + 2 := by
  classical
  have hm_enc : Measurable fun u ↦ ENNReal.ofReal (Real.log (pfrEncode r q u : ℝ)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp ((measurable_of_countable _).comp (measurable_pfrEncode r q)))
  rw [commonRandMeasure_def, lintegral_map hm_enc pfrCommonRandEquiv.measurable]
  simp_rw [show ∀ ω, ENNReal.ofReal (Real.log (pfrEncode r q (pfrCommonRandEquiv ω) : ℝ)) =
    ENNReal.ofReal (Real.log (pfrEncodeOmega r q ω : ℝ)) from
      fun ω ↦ by rw [pfrEncode_def]; simp]
  have hgLog : Measurable (pfrGLog r q) := measurable_pfrGLog r q
  have hle_mecke : ∫⁻ ω, ENNReal.ofReal (Real.log (pfrEncodeOmega r q ω : ℝ)) ∂pfrOmegaMeasure ≤
      ∫⁻ ω, ∫⁻ p, pfrGLog r q (p, markedPFRPP r ω) ∂(markedPFRPP r ω) ∂pfrOmegaMeasure := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_exists_isUniqueMin r q hsupp] with ω ⟨k₀, j₀, hj₀, hu₀⟩
    obtain ⟨_, _, hle_enc⟩ := pfrEncode_bound_of_isUniqueMin r q ω hj₀ hu₀
    have hreal_le : (pfrEncodeOmega r q ω : ℝ) ≤
        (markedPFRPP r ω (Set.Ioc 0 ((pfrPt r ω k₀ j₀).1 + 1) ×ˢ Set.univ)).toReal := by
      simpa using ENNReal.toReal_mono (markedPFRPP_Ioc_lt_top r ω _).ne hle_enc
    have hpos_enc : (0 : ℝ) < (pfrEncodeOmega r q ω : ℝ) := by
      have : 1 ≤ pfrEncodeOmega r q ω := by
        simpa [pfrEncode_def] using pfrEncode_pos r q (pfrCommonRandEquiv ω)
      exact_mod_cast (by omega : 0 < pfrEncodeOmega r q ω)
    have hlog_le : ENNReal.ofReal (Real.log (pfrEncodeOmega r q ω : ℝ)) ≤
        pfrGLog r q (pfrPt r ω k₀ j₀, markedPFRPP r ω) := by
      rw [pfrGLog_def, Set.indicator_of_mem hu₀,
        ite_eq_left_iff.mpr (fun h ↦ absurd (isSliceFinite_markedPFRPP r ω) h)]
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log hpos_enc hreal_le)
    refine le_trans hlog_le ?_
    rw [lintegral_markedPFRPP r ω (f := fun p ↦ pfrGLog r q (p, markedPFRPP r ω))
      (hgLog.comp (measurable_id.prodMk measurable_const))]
    refine le_trans (Finset.single_le_sum (f := fun j ↦ pfrGLog r q (pfrPt r ω k₀ j,
      markedPFRPP r ω)) (fun _ _ ↦ bot_le) (Finset.mem_range.mpr hj₀)) ?_
    exact le_tsum (f := fun k ↦ ∑ j ∈ Finset.range (ω k).1,
      pfrGLog r q (pfrPt r ω k j, markedPFRPP r ω)) k₀
  refine hle_mecke.trans ?_
  rw [(isPoissonRandomMeasure_markedPFRPP r).lintegral_mecke hgLog]
  have hm_int : Measurable fun p : ℝ × A ↦
      ∫⁻ ω, pfrGLog r q (p, markedPFRPP r ω + Measure.dirac p) ∂pfrOmegaMeasure :=
    Measurable.lintegral_prod_right'
      (hgLog.comp (measurable_fst.prodMk (measurable_markedPFRPP_add_dirac r)))
  rw [markedIntensity_def, lintegral_prod_symm _ hm_int.aemeasurable, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hterm_y : ∀ y : A,
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y))
        ∂pfrOmegaMeasure ∂volume) * r y ≤
      if r y = 0 ∨ q y = 0 then 0 else
        ENNReal.ofReal ((q y).toReal * Real.log (2 + pfrWeight r q y)) := fun y ↦ by
    by_cases hry : r y = 0
    · simp [hry]
    · by_cases hqy : q y = 0
      · have hnot : ¬ pfrHasWeight r q y := fun h ↦ (pfrHasWeight_def r q y |>.mp h).1 hqy
        have hz : ∀ t ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y)) = 0 :=
          fun t ω ↦ by
            rw [pfrGLog_def]
            exact Set.indicator_of_notMem (fun (h : ((t, y), _) ∈
              {z : (ℝ × A) × Measure (ℝ × A) | isUniqueMin r q z.2 z.1}) ↦ hnot h.hasWeight) _
        simp [hry, hqy, hz]
      · simp only [hry, hqy, or_self, ↓reduceIte]
        have hy : pfrHasWeight r q y := (pfrHasWeight_def r q y).mpr ⟨hqy, hry⟩
        have hw_pos : 0 < pfrWeight r q y := pfrWeight_pos hy
        have hch : ∫⁻ t in Set.Ioi (0 : ℝ),
            (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
              ENNReal.ofReal (Real.log (2 + t)) ∂volume =
            ENNReal.ofReal (pfrWeight r q y) *
              ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
                ENNReal.ofReal (Real.log (2 + τ * pfrWeight r q y)) ∂volume := by
          let g0 : ℝ → ℝ≥0∞ := fun t ↦
            (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
              ENNReal.ofReal (Real.log (2 + t))
          have hcov := TauCeti.setLIntegral_comp_mul_left_mul_rpow g0 hw_pos
            (S := Set.Ioi 0) (T := Set.Ioi 0) measurableSet_Ioi
            (fun s ↦ ⟨mul_pos hw_pos, (mul_pos_iff_of_pos_left hw_pos).mp⟩)
            Set.Ioi_subset_Ici_self 0
          simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add,
            Real.rpow_neg_one] at hcov
          have hτ_eq : (fun τ : ℝ ↦ g0 (pfrWeight r q y * τ)) =ᵐ[volume.restrict (Set.Ioi 0)]
              fun τ ↦ ENNReal.ofReal (Real.exp (-τ)) *
                ENNReal.ofReal (Real.log (2 + τ * pfrWeight r q y)) :=
            ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
              dsimp [g0]
              have hcoe : (ENNReal.expNeg (ENNReal.ofReal τ) : ℝ≥0∞) =
                  ENNReal.ofReal (Real.exp (-τ)) := by
                rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hτ), ENNReal.expNeg_coe]; rfl
              rw [mul_div_cancel_left₀ _ hw_pos.ne', hcoe, mul_comm τ]
          rw [lintegral_congr_ae hτ_eq] at hcov
          have hmul := congrArg (ENNReal.ofReal (pfrWeight r q y) * ·) hcov
          rw [← mul_assoc, ← ENNReal.ofReal_mul hw_pos.le, mul_inv_cancel₀ hw_pos.ne',
            ENNReal.ofReal_one, one_mul] at hmul; exact hmul.symm
        have hle_t : (∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y))
              ∂pfrOmegaMeasure ∂volume) ≤
            ∫⁻ t in Set.Ioi (0 : ℝ),
              (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
                ENNReal.ofReal (Real.log (2 + t)) ∂volume :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            lintegral_pfrGLog_inner_le r q hsupp hy ht)
        calc (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω,
              pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y))
                ∂pfrOmegaMeasure ∂volume) * r y
          _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ),
                (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y)) : ℝ≥0∞) *
                  ENNReal.ofReal (Real.log (2 + t)) ∂volume) * r y := mul_le_mul' hle_t le_rfl
          _ ≤ (ENNReal.ofReal (pfrWeight r q y) *
                ENNReal.ofReal (Real.log (2 + pfrWeight r q y))) * r y := by
              rw [hch]; gcongr; exact lintegral_exp_neg_mul_log_add_le hw_pos.le
          _ = ENNReal.ofReal ((q y).toReal * Real.log (2 + pfrWeight r q y)) := by
              rw [mul_assoc, mul_comm (ENNReal.ofReal (Real.log _)), ← mul_assoc,
                ← ENNReal.ofReal_toReal (r.apply_ne_top y), ← ENNReal.ofReal_mul hw_pos.le,
                show pfrWeight r q y * (r y).toReal = (q y).toReal from by
                  rw [pfrWeight_def]
                  exact div_mul_cancel₀ _ (ENNReal.toReal_pos hry (r.apply_ne_top y)).ne',
                ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hsum_le : ∑' y : A, (∫⁻ t in Set.Ioi (0 : ℝ),
      ∫⁻ ω, pfrGLog r q ((t, y), markedPFRPP r ω + Measure.dirac (t, y))
        ∂pfrOmegaMeasure ∂volume) * r y ≤
      ∑ y : A, if r y = 0 ∨ q y = 0 then 0 else
        ENNReal.ofReal ((q y).toReal * Real.log (2 + pfrWeight r q y)) := by
    rw [tsum_fintype]; exact Finset.sum_le_sum fun y _ ↦ hterm_y y
  refine hsum_le.trans ?_
  have hlhs_eq : (∑ y : A, if r y = 0 ∨ q y = 0 then 0 else
        ENNReal.ofReal ((q y).toReal * Real.log (2 + pfrWeight r q y))) =
      ENNReal.ofReal (∑ y : A, if r y = 0 ∨ q y = 0 then 0 else
        (q y).toReal * Real.log (2 + pfrWeight r q y)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
        (Real.log_nonneg (by linarith [pfrWeight_nonneg r q y]))]]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hlhs_eq, klDiv_pmf_eq_sum_pfrWeight r q hsupp,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun y _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (pfrWeight_nonneg r q y))]) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (pfr_sum_log2w_le_kl r q hsupp)

/-- Real-valued expected-logarithm bound and integrability for PFR. -/
theorem integral_log_pfrEncode_le {r q : PMF A} (hsupp : q.support ⊆ r.support) :
    Integrable (fun u ↦ Real.log (pfrEncode r q u : ℝ)) commonRandMeasure ∧
      ∫ u, Real.log (pfrEncode r q u : ℝ) ∂commonRandMeasure ≤
        (klDiv q.toMeasure r.toMeasure).toReal + 2 := by
  have hm : Measurable fun u ↦ Real.log (pfrEncode r q u : ℝ) :=
    Real.measurable_log.comp ((measurable_of_countable _).comp (measurable_pfrEncode r q))
  have hnn : 0 ≤ᵐ[commonRandMeasure] fun u ↦ Real.log (pfrEncode r q u : ℝ) :=
    Filter.Eventually.of_forall fun u ↦ Real.log_nonneg (by exact_mod_cast pfrEncode_pos r q u)
  have hkl_fin : klDiv q.toMeasure r.toMeasure ≠ ∞ := by
    rw [klDiv_pmf_eq_sum_pfrWeight r q hsupp]; exact ENNReal.ofReal_ne_top
  have hle := lintegral_log_pfrEncode_le hsupp
  have hfin : ∫⁻ u, ENNReal.ofReal (Real.log (pfrEncode r q u : ℝ)) ∂commonRandMeasure ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hkl_fin, by norm_num⟩) hle
  have hint : Integrable (fun u ↦ Real.log (pfrEncode r q u : ℝ)) commonRandMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnn).mp hfin
  refine ⟨hint, ?_⟩
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hkl_fin, by norm_num⟩) hle
  rwa [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦
      Real.log_nonneg (by exact_mod_cast pfrEncode_pos r q u)),
    ENNReal.toReal_add hkl_fin (by norm_num),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num] at htr

end PoissonFuncRep
end Papers.arxiv_2408_15015
end
