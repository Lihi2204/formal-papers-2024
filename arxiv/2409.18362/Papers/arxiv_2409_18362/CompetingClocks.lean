module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Competing Exponential Clocks in the On-State Race (Section 4.1)

This module formalizes the competing-exponential clock calculation in Section 4.1 of Xinlong Du and
Harsha Honnappa, *Renewal Processes Represented as Doubly Stochastic Poisson Processes*
(`arXiv:2409.18362v1`):

* Racing an independent event-arrival clock `E_event ~ Exp(lam)` against a switch-off clock
  `E_off ~ Exp(k)` (`lam > 0`, `k > 0`) produces a cycle duration
  `min E_event E_off ~ Exp(lam + k)`.
* Failure (`E_off ≤ E_event`, intensity drops to `0` before an event occurs) has probability
  `k / (lam + k)`, while success (`E_event < E_off`, an event occurs before switch-off) has
  probability `lam / (lam + k)`.
* The race outcome `decide (E_off ≤ E_event)` is independent of the cycle duration
  `min E_event E_off`.

## Main declarations

* `Papers.arxiv_2409_18362.competingExp_min_hasLaw`
* `Papers.arxiv_2409_18362.competingExp_prob_off_le_event`
* `Papers.arxiv_2409_18362.competingExp_prob_event_lt_off`
* `Papers.arxiv_2409_18362.competingExp_indepFun_winner_min`

## Source correspondence

* Section 4.1 of `main.tex`: failure probability
  `k / (lam + k)`, success probability `lam / (lam + k)`, and `Exp(lam + k)` race durations.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Competing exponential clocks -/

section CompetingExponentials

/-- The minimum of independent exponential clocks `E_event ~ Exp(lam)` and `E_off ~ Exp(k)` has
exponential distribution `Exp(lam + k)`. -/
theorem competingExp_min_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {E_event E_off : Ω → ℝ}
    (hind : IndepFun E_event E_off P) (hE : HasLaw E_event (expMeasure lam) P)
    (hO : HasLaw E_off (expMeasure k) P) :
    HasLaw (fun ω ↦ min (E_event ω) (E_off ω)) (expMeasure (lam + k)) P :=
  TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun hlam hk hind hE hO

private lemma prod_expMeasure_off_le_and_min_Iic {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (x : ℝ) :
    ((expMeasure lam).prod (expMeasure k)) ({p : ℝ × ℝ | p.2 ≤ p.1} ∩
      {p : ℝ × ℝ | min p.1 p.2 ∈ Set.Iic x}) =
      ENNReal.ofReal (k / (lam + k)) * (expMeasure (lam + k)) (Set.Iic x) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hk
  let _ := isProbabilityMeasure_expMeasure (add_pos hlam hk)
  by_cases hx : x < 0
  · have hempty : ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.Iic x}) ⊆
        {p : ℝ × ℝ | p.2 ≤ 0} := by
      rintro ⟨u, v⟩ ⟨hvu, hmin⟩
      simp only [Set.mem_ofPred_eq, mem_Iic, min_le_iff] at hvu hmin
      rcases hmin with hu | hv
      · have : v ≤ 0 := by linarith
        exact this
      · have : v ≤ 0 := by linarith
        exact this
    have hnull : ((expMeasure lam).prod (expMeasure k)) {p : ℝ × ℝ | p.2 ≤ 0} = 0 := by
      have hpre : {p : ℝ × ℝ | p.2 ≤ 0} = Set.univ ×ˢ Set.Iic (0 : ℝ) := by
        ext ⟨u, v⟩; simp
      rw [hpre, Measure.prod_prod, ← compl_Ioi,
        measure_compl measurableSet_Ioi (measure_ne_top _ _),
        TauCeti.Probability.measure_Ioi_expMeasure hk 0, ite_eq_left le_rfl]
      simp
    have hIic0 : (expMeasure (lam + k)) (Set.Iic x) = 0 := by
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
        TauCeti.Probability.measure_Ioi_expMeasure (add_pos hlam hk) x,
        ite_eq_right (not_le.mpr hx)]
      simp
    rw [measure_mono_null hempty hnull, hIic0, mul_zero]
  · push Not at hx
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.Iic x}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_Iic.preimage (measurable_fst.min measurable_snd))
    have hprod_eq : ((expMeasure lam).prod (expMeasure k)) S =
        ∫⁻ v : ℝ, (expMeasure lam) {u : ℝ | (u, v) ∈ S} ∂(expMeasure k) := by
      rw [← lintegral_indicator_one hS_meas]
      refine (lintegral_prod_symm (fun p : ℝ × ℝ ↦ S.indicator 1 p)
        (measurable_const.indicator hS_meas).aemeasurable).trans ?_
      refine lintegral_congr fun v ↦ ?_
      have hsec : (fun u : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, v)) =
          {u : ℝ | (u, v) ∈ S}.indicator 1 := by
        ext u; by_cases hu : (u, v) ∈ S <;> simp [hu]
      rw [hsec]
      exact lintegral_indicator_one (hS_meas.preimage (measurable_id.prodMk measurable_const))
    have hsec_val : ∀ v ∈ Set.Ioi (0 : ℝ),
        (expMeasure lam) {u : ℝ | (u, v) ∈ S} =
          (Set.Iic x).indicator (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * t))) v := by
      intro v (hv : 0 < v)
      by_cases hvx : v ≤ x
      · have hset : {u : ℝ | (u, v) ∈ S} = Set.Ici v := by
          ext u
          simp only [S, Set.mem_ofPred_eq, mem_inter_iff, mem_Iic, min_le_iff, mem_Ici]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr hvx⟩⟩
        have hdiff : Set.Ici v = Set.Ioi v ∪ {v} := by
          ext u; simp [le_iff_lt_or_eq, or_comm]
        rw [hset, hdiff, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl v))
          (measurableSet_singleton v), measure_singleton, add_zero,
          TauCeti.Probability.measure_Ioi_expMeasure hlam v, ite_eq_left hv.le,
          Set.indicator_of_mem (Set.mem_Iic.mpr hvx), neg_mul]
      · have hset : {u : ℝ | (u, v) ∈ S} = ∅ := by
          ext u
          simp only [S, Set.mem_ofPred_eq, mem_inter_iff, mem_Iic, min_le_iff, mem_empty_iff_false,
            iff_false, not_and, not_or, not_le]
          intro hvu
          exact ⟨lt_of_lt_of_le (not_le.mp hvx) hvu, not_le.mp hvx⟩
        rw [hset, measure_empty, Set.indicator_of_notMem (fun h ↦ hvx (Set.mem_Iic.mp h))]
    have hsec_meas : Measurable fun v : ℝ ↦ (expMeasure lam) {u : ℝ | (u, v) ∈ S} := by
      have heq : (fun v : ℝ ↦ (expMeasure lam) {u : ℝ | (u, v) ∈ S}) =
          fun v ↦ ∫⁻ u, S.indicator 1 (u, v) ∂(expMeasure lam) := by
        ext v
        have hm : MeasurableSet {u : ℝ | (u, v) ∈ S} :=
          hS_meas.preimage (measurable_id.prodMk measurable_const)
        rw [← lintegral_indicator_one hm]
        exact lintegral_congr fun u ↦ by simp [Set.indicator_apply]
      rw [heq]
      exact (measurable_const.indicator hS_meas).lintegral_prod_left'
    have hpdf_meas : Measurable (exponentialPDF k) :=
      (measurable_exponentialPDFReal k).ennreal_ofReal
    rw [hprod_eq, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi k,
      lintegral_withDensity_eq_lintegral_mul _ hpdf_meas hsec_meas]
    have hcongr : (exponentialPDF k * fun v : ℝ ↦ (expMeasure lam) {u : ℝ | (u, v) ∈ S}) =ᵐ[
        volume.restrict (Set.Ioi 0)]
        fun v : ℝ ↦ (Set.Iic x).indicator
          (fun t : ℝ ↦ ENNReal.ofReal (k * Real.exp (-(lam + k) * t))) v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      simp only [Pi.mul_apply, exponentialPDF_of_nonneg hv.le, hsec_val v hv]
      by_cases hvx : v ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hvx),
          Set.indicator_of_mem (Set.mem_Iic.mpr hvx), ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, ← Real.exp_add]
        congr 3; ring
      · simp [hvx]
    rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    let c : ℝ := -(lam + k)
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr (add_pos hlam hk).ne'
    have hint_on : IntegrableOn (fun v : ℝ ↦ k * Real.exp (c * v)) (Set.Ioc 0 x) volume :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const_mul c))).integrableOn_Icc
        ).mono_set Set.Ioc_subset_Icc_self
    have hint_int : IntervalIntegrable (fun v : ℝ ↦ k * Real.exp (c * v)) volume 0 x :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const_mul c))).intervalIntegrable
        0 x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ ↦ by positivity),
      ← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ (k / c) * Real.exp (c * t)) (k * Real.exp (c * v)) v := by
      intro v _
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * v)) v := by
        simpa [mul_comm] using ((hasDerivAt_id v).const_mul c).exp
      convert hd.const_mul (k / c) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int,
      mul_zero, Real.exp_zero, mul_one]
    have hval : (k / c) * Real.exp (c * x) - k / c =
        (k / (lam + k)) * (1 - Real.exp (-(lam + k) * x)) := by
      dsimp only [c]
      have hlk : lam + k ≠ 0 := (add_pos hlam hk).ne'
      field_simp
      ring
    rw [hval, ← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      TauCeti.Probability.measure_Ioi_expMeasure (add_pos hlam hk) x, ite_eq_left hx,
      measure_univ, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
      ENNReal.ofReal_mul (div_nonneg hk.le (add_pos hlam hk).le)]
    ring_nf

private lemma prod_expMeasure_off_le_and_min_eq {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((expMeasure lam).prod (expMeasure k)) ({p : ℝ × ℝ | p.2 ≤ p.1} ∩
      {p : ℝ × ℝ | min p.1 p.2 ∈ B}) =
      ENNReal.ofReal (k / (lam + k)) * (expMeasure (lam + k)) B := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hk
  let _ := isProbabilityMeasure_expMeasure (add_pos hlam hk)
  let μ₁ : Measure ℝ := (((expMeasure lam).prod (expMeasure k)).restrict
    {p : ℝ × ℝ | p.2 ≤ p.1}).map (fun p : ℝ × ℝ ↦ min p.1 p.2)
  let μ₂ : Measure ℝ := ENNReal.ofReal (k / (lam + k)) • expMeasure (lam + k)
  have hfin₁ : IsFiniteMeasure μ₁ := by
    rw [isFiniteMeasure_iff,
      Measure.map_apply (measurable_fst.min measurable_snd) MeasurableSet.univ]
    exact measure_lt_top _ _
  have hfin₂ : IsFiniteMeasure μ₂ := by
    rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have heq : μ₁ = μ₂ := by
    refine Measure.ext_of_Iic μ₁ μ₂ fun x ↦ ?_
    rw [Measure.map_apply (measurable_fst.min measurable_snd) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (measurable_fst.min measurable_snd)),
      Set.inter_comm]
    exact prod_expMeasure_off_le_and_min_Iic hlam hk x
  have hB_eq := congrArg (fun m : Measure ℝ ↦ m B) heq
  rw [Measure.map_apply (measurable_fst.min measurable_snd) hB,
    Measure.restrict_apply (hB.preimage (measurable_fst.min measurable_snd)),
    Set.inter_comm, smul_apply, smul_eq_mul] at hB_eq
  exact hB_eq

/-- Failure probability in the competing-exponential race: for independent `E_event ~ Exp(lam)`
and `E_off ~ Exp(k)`, `P(E_off ≤ E_event) = k / (lam + k)`. -/
theorem competingExp_prob_off_le_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {E_event E_off : Ω → ℝ}
    (hind : IndepFun E_event E_off P) (hE : HasLaw E_event (expMeasure lam) P)
    (hO : HasLaw E_off (expMeasure k) P) :
    P.real {ω | E_off ω ≤ E_event ω} = k / (lam + k) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hk
  let _ := isProbabilityMeasure_expMeasure (add_pos hlam hk)
  have hpair : HasLaw (fun ω ↦ (E_event ω, E_off ω)) ((expMeasure lam).prod (expMeasure k)) P :=
    hind.hasLaw_prod hE hO
  have hset : {ω | E_off ω ≤ E_event ω} = (fun ω ↦ (E_event ω, E_off ω)) ⁻¹'
      ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.univ}) := by
    ext ω; simp
  have hmeas : MeasurableSet ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.univ}) :=
    (measurableSet_le measurable_snd measurable_fst).inter MeasurableSet.univ
  have hmap_apply : P ((fun ω ↦ (E_event ω, E_off ω)) ⁻¹'
      ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.univ})) =
      ((expMeasure lam).prod (expMeasure k))
        ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.univ}) := by
    rw [← Measure.map_apply_of_aemeasurable hpair.aemeasurable hmeas, hpair.map_eq]
  rw [measureReal_def, hset, hmap_apply,
    prod_expMeasure_off_le_and_min_eq hlam hk MeasurableSet.univ, measure_univ,
    mul_one, ENNReal.toReal_ofReal (div_nonneg hk.le (add_pos hlam hk).le)]

/-- Success probability in the competing-exponential race: for independent `E_event ~ Exp(lam)`
and `E_off ~ Exp(k)`, `P(E_event < E_off) = lam / (lam + k)`. -/
theorem competingExp_prob_event_lt_off {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {E_event E_off : Ω → ℝ}
    (hind : IndepFun E_event E_off P) (hE : HasLaw E_event (expMeasure lam) P)
    (hO : HasLaw E_off (expMeasure k) P) :
    P.real {ω | E_event ω < E_off ω} = lam / (lam + k) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hk
  have hcompl : {ω | E_event ω < E_off ω} = {ω | E_off ω ≤ E_event ω}ᶜ := by
    ext ω; simp [not_le]
  have hmeas : MeasurableSet {ω | hO.aemeasurable.mk E_off ω ≤ hE.aemeasurable.mk E_event ω} :=
    measurableSet_le hO.aemeasurable.measurable_mk hE.aemeasurable.measurable_mk
  have hae : {ω | E_off ω ≤ E_event ω} =ᵐ[P]
      {ω | hO.aemeasurable.mk E_off ω ≤ hE.aemeasurable.mk E_event ω} := by
    filter_upwards [hO.aemeasurable.ae_eq_mk, hE.aemeasurable.ae_eq_mk] with ω h1 h2
    simp [h1, h2]
  have hnull : NullMeasurableSet {ω | E_off ω ≤ E_event ω} P :=
    hmeas.nullMeasurableSet.congr hae.symm
  rw [hcompl, measureReal_compl₀ hnull, probReal_univ,
    competingExp_prob_off_le_event hlam hk hind hE hO]
  have hne : lam + k ≠ 0 := (add_pos hlam hk).ne'
  field_simp; ring

/-- Independence of the race winner `decide (E_off ≤ E_event)` and the race completion time
`min E_event E_off` for independent exponential clocks `E_event ~ Exp(lam)` and
`E_off ~ Exp(k)`. -/
theorem competingExp_indepFun_winner_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {E_event E_off : Ω → ℝ}
    (hind : IndepFun E_event E_off P) (hE : HasLaw E_event (expMeasure lam) P)
    (hO : HasLaw E_off (expMeasure k) P) :
    IndepFun (fun ω ↦ decide (E_off ω ≤ E_event ω)) (fun ω ↦ min (E_event ω) (E_off ω)) P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hk
  let _ := isProbabilityMeasure_expMeasure (add_pos hlam hk)
  have hpair : HasLaw (fun ω ↦ (E_event ω, E_off ω)) ((expMeasure lam).prod (expMeasure k)) P :=
    hind.hasLaw_prod hE hO
  have hmin_law := competingExp_min_hasLaw hlam hk hind hE hO
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ ht
  have hpre_t : (fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t =
      (fun ω ↦ (E_event ω, E_off ω)) ⁻¹' {p : ℝ × ℝ | min p.1 p.2 ∈ t} := rfl
  have hmin_meas : MeasurableSet {p : ℝ × ℝ | min p.1 p.2 ∈ t} :=
    ht.preimage (measurable_fst.min measurable_snd)
  have hle_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hprob_true : P ((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) =
      ENNReal.ofReal (k / (lam + k)) := by
    have h1 : (fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true} =
        (fun ω ↦ (E_event ω, E_off ω)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1} := by
      ext ω; simp
    have huniv_inter : {p : ℝ × ℝ | p.2 ≤ p.1} =
        {p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ Set.univ} := by
      ext p; simp
    rw [h1, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hle_meas, hpair.map_eq,
      huniv_inter, prod_expMeasure_off_le_and_min_eq hlam hk MeasurableSet.univ, measure_univ,
      mul_one]
  have hinter_true : P (((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) ∩
      ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t)) =
      ENNReal.ofReal (k / (lam + k)) * (expMeasure (lam + k)) t := by
    have h1 : ((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) ∩
        ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t) =
        (fun ω ↦ (E_event ω, E_off ω)) ⁻¹'
          ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | min p.1 p.2 ∈ t}) := by
      ext ω; simp
    rw [h1, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable
      (hle_meas.inter hmin_meas), hpair.map_eq]
    exact prod_expMeasure_off_le_and_min_eq hlam hk ht
  have hmt : P ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t) = (expMeasure (lam + k)) t := by
    rw [← Measure.map_apply_of_aemeasurable hmin_law.aemeasurable ht, hmin_law.map_eq]
  have hs_cases : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
    by_cases htrue : true ∈ s <;> by_cases hfalse : false ∈ s
    · right; right; right; ext b; cases b <;> simp [htrue, hfalse]
    · right; left; ext b; cases b <;> simp [htrue, hfalse]
    · right; right; left; ext b; cases b <;> simp [htrue, hfalse]
    · left; ext b; cases b <;> simp [htrue, hfalse]
  rcases hs_cases with rfl | rfl | rfl | rfl
  · simp
  · rw [hinter_true, hprob_true, hmt]
  · have htrue_eq : (fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true} =
        {ω | E_off ω ≤ E_event ω} := by ext ω; simp
    have hA_meas : NullMeasurableSet
        ((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) P := by
      rw [htrue_eq]
      have hae : {ω | E_off ω ≤ E_event ω} =ᵐ[P]
          {ω | hO.aemeasurable.mk E_off ω ≤ hE.aemeasurable.mk E_event ω} := by
        filter_upwards [hO.aemeasurable.ae_eq_mk, hE.aemeasurable.ae_eq_mk] with ω h1 h2
        simp [h1, h2]
      exact (measurableSet_le hO.aemeasurable.measurable_mk
        hE.aemeasurable.measurable_mk).nullMeasurableSet.congr hae.symm
    have hB_meas : NullMeasurableSet
        ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t) P := by
      rw [hpre_t]
      exact (hmin_meas.preimage hpair.aemeasurable.measurable_mk).nullMeasurableSet.congr
        (Filter.EventuallyEq.preimage hpair.aemeasurable.ae_eq_mk _).symm
    have hfalse_pre : (fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {false} =
        ((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true})ᶜ := by
      ext ω; cases decide (E_off ω ≤ E_event ω) <;> simp
    have hpart := measure_inter_add_sdiff₀
      ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t) hA_meas
    rw [Set.inter_comm] at hpart
    have hsub1 : P (((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true})ᶜ ∩
        ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t)) =
        P ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t) -
        P (((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) ∩
          ((fun ω ↦ min (E_event ω) (E_off ω)) ⁻¹' t)) := by
      rw [← Set.sdiff_eq_compl_inter, ← hpart,
        ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    have hsub2 : P (((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true})ᶜ) =
        1 - P ((fun ω ↦ decide (E_off ω ≤ E_event ω)) ⁻¹' {true}) := by
      rw [measure_compl₀ hA_meas (measure_ne_top _ _), measure_univ]
    rw [hfalse_pre, hsub1, hsub2, hinter_true, hprob_true, hmt]
    rw [ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul]
  · simp only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul]

end CompetingExponentials

end Papers.arxiv_2409_18362

end

end
