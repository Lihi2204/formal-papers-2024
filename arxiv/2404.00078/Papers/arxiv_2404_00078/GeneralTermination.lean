module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ClearIntervals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 6.4, Recurrent-Region Algebra, and Theorem 7 (Unconditional Termination)

This module completes Section 6 (`paper-ids-bcy.tex:3827–4318`) of `arXiv:2404.00078`
(*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Recurrent-region algebra** (`IsRecurrentRegion`, `IsRecurrentRegion.measurePreserving`,
  `IsRecurrentRegion.union`, `IsRecurrentRegion.inter`, `IsRecurrentRegion.sdiff`,
  `IsRecurrentRegion.ae_subset_of_inter_pos`, `paper-ids-bcy.tex:4104–4126`): closure of invariant
  recurrent regions under union, intersection, and set difference up to null sets, and absorption
  of every recurrent region by one meeting every positive-measure recurrent region non-trivially.
- **Lemma 6.4 (`lem64`, eq. `(6.22)`, `paper-ids-bcy.tex:4075–4102`, `4157–4318`)**: dichotomy for
  any `k`-clear interval `I ⊆ [0, 1)` between generating an invariant exact polygonal recurrent
  region of area `|σ_{k, I}(M)|` in finitely many steps and shrinking to a `k*`-clear subinterval
  `I* ⊆ I` (`k < k*`) with `|σ_{k*, I*}(M)| + 1 ≤ |σ_{k, I}(M)|`.
- **Theorem 7 (`thm7`, `paper-ids-bcy.tex:3827–3840`, `4128–4153`)**: unconditional finite
  termination `∃ N, extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)` of the extension process
  and slope-`α` polygonality of both `P.recurrentSet α` and `P.transientSet α` for every
  `P : DissipativeSystem Sq` with nonempty `openBarrierSet` and positive irrational slope `α`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section RecurrentRegionAlgebra

/-- Every open subset of `P.SystemDomain` (in `systemTopology P`) is measurable in the canonical
product Borel `σ`-algebra on `P.SystemDomain`. -/
theorem measurableSet_of_isOpen_systemDomain {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {P : DissipativeSystem Sq} {U : Set P.SystemDomain}
    (hU : IsOpen U) : MeasurableSet U := by
  have hm_dom : MeasurableSet P.systemDomain := by
    rw [P.systemDomain_def]
    exact MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)
  have hme : MeasurableEmbedding (Subtype.val : P.SystemDomain → P.PhaseSpace) :=
    MeasurableEmbedding.subtype_coe hm_dom
  rw [← hme.measurableSet_image]
  let Box : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  let S (c : Sq) : Set (ℝ × ℝ) := { z : ℝ × ℝ | (c, z) ∈ Subtype.val '' U }
  let O (c : Sq) : Set (ℝ × ℝ) :=
    ⋃ (z : ℝ × ℝ) (_ : z ∈ S c)
      (r : ℝ) (_ : 0 < r ∧ Metric.ball z r ∩ Box ⊆ S c), Metric.ball z r
  have hO_open (c : Sq) : IsOpen (O c) :=
    isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hS_eq (c : Sq) : S c = O c ∩ Box := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun w ⟨hwO, hwB⟩ ↦ ?_)
    · have ⟨p, hpU, hp_eq⟩ := hz
      have hdom := DissipativeSystem.mem_systemDomain_iff.mp p.2
      have hz_eq : z = p.1.2 := (congrArg Prod.snd hp_eq).symm
      have hzB : z ∈ Box := by
        rw [hz_eq]
        exact ⟨⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩
      obtain ⟨r, hr, hsub⟩ := isOpen_systemDomain_iff.mp hU p hpU
      refine ⟨mem_iUnion₂.mpr ⟨z, hz, mem_iUnion₂.mpr ⟨r, ⟨hr, fun w ⟨hw_ball, hw_box⟩ ↦ ?_⟩,
        Metric.mem_ball_self hr⟩⟩, hzB⟩
      let q : P.SystemDomain := ⟨(c, w), DissipativeSystem.mem_systemDomain_iff.mpr
        ⟨hw_box.1.1, hw_box.1.2, hw_box.2.1, hw_box.2.2⟩⟩
      have hq_ball : q ∈ surfaceBall P p r := Or.inl
        ⟨(congrArg Prod.fst hp_eq).symm,
         by simpa [q, ← hz_eq] using Metric.mem_ball.mp hw_ball⟩
      exact ⟨q, hsub hq_ball, rfl⟩
    · simp only [O, mem_iUnion, exists_prop] at hwO
      obtain ⟨z, _, r, ⟨_, hsub⟩, hw_ball⟩ := hwO
      exact hsub ⟨hw_ball, hwB⟩
  have himg : Subtype.val '' U = ⋃ c : Sq, {c} ×ˢ S c := by
    ext ⟨c, z⟩
    exact ⟨fun h ↦ mem_iUnion.mpr ⟨c, rfl, h⟩,
      fun h ↦ by obtain ⟨c', rfl, hm⟩ := mem_iUnion.mp h; exact hm⟩
  rw [himg]
  exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod
    (hS_eq c ▸ (hO_open c).measurableSet.inter (measurableSet_Ico.prod measurableSet_Ico))

/-- A measurable region `R ⊆ P.SystemDomain` is a *recurrent region* (`paper-ids-bcy.tex:4104`) if
it is contained a.e. in `P.recurrentSet α` and is forward-invariant a.e. under
`P.dissipativeFlowDom α t ht` for all `t ≥ 0`. -/
def IsRecurrentRegion {Sq : Type*} [MeasurableSpace Sq] (P : DissipativeSystem Sq) (α : ℝ)
    (R : Set P.SystemDomain) : Prop :=
  MeasurableSet R ∧ R ≤ᵐ[P.phaseMeasure] P.recurrentSet α ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ᵐ p ∂P.phaseMeasure,
      p ∈ R → P.dissipativeFlowDom α t ht p ∈ R

lemma isRecurrentRegion_def {Sq : Type*} [MeasurableSpace Sq] (P : DissipativeSystem Sq) (α : ℝ)
    (R : Set P.SystemDomain) :
    IsRecurrentRegion P α R ↔
      MeasurableSet R ∧ R ≤ᵐ[P.phaseMeasure] P.recurrentSet α ∧
        ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ᵐ p ∂P.phaseMeasure,
          p ∈ R → P.dissipativeFlowDom α t ht p ∈ R := by rfl

private lemma phaseMeasure_finite {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    (P : DissipativeSystem Sq) :
    IsFiniteMeasure P.phaseMeasure := ⟨by
  have := Fintype.ofFinite Sq
  rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  exact ENNReal.natCast_lt_top _⟩

private lemma recurrentRegion_preimage_ae_eq_infStrip {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {R : Set P.SystemDomain} (hR : IsRecurrentRegion P α R) (t : ℝ) (ht : 0 ≤ t) :
    P.dissipativeFlowDom α t ht ⁻¹' R =ᵐ[P.phaseMeasure.restrict (infStrip P α)] R := by
  have := phaseMeasure_finite P
  let μ₀ := P.phaseMeasure.restrict (infStrip P α)
  let T := P.dissipativeFlowDom α t ht
  have hmp₀ := measurePreserving_dissipativeFlowDom_infStrip P hα0 hα hne ht
  have hfwd_null : μ₀ (R \ T ⁻¹' R) = 0 := by
    rw [Measure.restrict_apply
      (hR.1.diff (hR.1.preimage (measurable_dissipativeFlowDom P hα0.le ht)))]
    refine measure_mono_null inter_subset_left ?_
    have hae := hR.2.2 t ht
    rwa [ae_iff, show { p | ¬ (p ∈ R → T p ∈ R) } = R \ T ⁻¹' R from by ext; simp] at hae
  have hmeas_eq : μ₀ (T ⁻¹' R) = μ₀ R := hmp₀.measure_preimage hR.1.nullMeasurableSet
  have hfin : μ₀ R ≠ ∞ := measure_ne_top μ₀ R
  have h1 : μ₀ (R ∩ T ⁻¹' R) = μ₀ R := by
    have hsp := measure_inter_add_sdiff (μ := μ₀) R
      (hR.1.preimage (measurable_dissipativeFlowDom P hα0.le ht))
    change μ₀ (R ∩ T ⁻¹' R) + μ₀ (R \ T ⁻¹' R) = μ₀ R at hsp
    rwa [hfwd_null, add_zero] at hsp
  have h2 := measure_inter_add_sdiff (μ := μ₀) (T ⁻¹' R) hR.1
  rw [inter_comm, h1, hmeas_eq] at h2
  have hbwd_null : μ₀ (T ⁻¹' R \ R) = 0 :=
    (ENNReal.add_right_inj hfin).mp (h2.trans (add_zero _).symm)
  exact measure_symmDiff_eq_zero_iff.mp (by
    rw [Set.symmDiff_def]; exact measure_union_null hbwd_null hfwd_null)

/-- On any recurrent region `R`, `P.dissipativeFlowDom α t ht` preserves
`P.phaseMeasure.restrict R`. -/
theorem IsRecurrentRegion.measurePreserving {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {R : Set P.SystemDomain} (hR : IsRecurrentRegion P α R) (t : ℝ) (ht : 0 ≤ t) :
    MeasurePreserving (P.dissipativeFlowDom α t ht)
      (P.phaseMeasure.restrict R) (P.phaseMeasure.restrict R) := by
  let T := P.dissipativeFlowDom α t ht
  have hmT := measurable_dissipativeFlowDom P hα0.le ht
  have hmp₀ := measurePreserving_dissipativeFlowDom_infStrip P hα0 hα hne ht
  have hrec_ae : P.recurrentSet α =ᵐ[P.phaseMeasure] infStrip P α := by
    rw [infStrip_def, infEdgeA_def]; exact (thm4 P hα0 hα hne).1
  have hR_sub_S : P.phaseMeasure (R \ infStrip P α) = 0 := by
    have h1 : ∀ᵐ p ∂P.phaseMeasure, p ∈ R → p ∈ infStrip P α := by
      filter_upwards [hR.2.1, hrec_ae] with p hp hEq hR_mem
      exact hEq.mp (hp hR_mem)
    rwa [ae_iff, show { p | ¬ (p ∈ R → p ∈ infStrip P α) } = R \ infStrip P α from by ext; simp]
      at h1
  have hres_eq (A : Set P.SystemDomain) :
      P.phaseMeasure (A ∩ R) = (P.phaseMeasure.restrict (infStrip P α)) (A ∩ R) := by
    rw [Measure.restrict_apply' (measurableSet_infStrip P hα0 hα hne)]
    have hdiff0 : P.phaseMeasure ((A ∩ R) \ (A ∩ R ∩ infStrip P α)) = 0 :=
      measure_mono_null (by rintro _ ⟨h1, h2⟩; exact ⟨h1.2, fun hs ↦ h2 ⟨h1, hs⟩⟩) hR_sub_S
    have hsp := measure_inter_add_sdiff (μ := P.phaseMeasure) (A ∩ R)
      (measurableSet_infStrip P hα0 hα hne)
    rw [show (A ∩ R) \ infStrip P α = (A ∩ R) \ (A ∩ R ∩ infStrip P α) from by ext; simp,
      hdiff0, add_zero] at hsp
    exact hsp.symm
  have hpre_ae := recurrentRegion_preimage_ae_eq_infStrip P hα0 hα hne hR t ht
  refine ⟨hmT, Measure.ext fun U hUm ↦ ?_⟩
  rw [Measure.map_apply hmT hUm, Measure.restrict_apply (hmT hUm), Measure.restrict_apply hUm,
    hres_eq (T ⁻¹' U), hres_eq U]
  have hcongr : (T ⁻¹' U ∩ R : Set P.SystemDomain) =ᵐ[P.phaseMeasure.restrict (infStrip P α)]
      T ⁻¹' (U ∩ R) := by
    filter_upwards [hpre_ae] with p hp
    change (T p ∈ U ∧ p ∈ R) ↔ (T p ∈ U ∧ T p ∈ R)
    exact and_congr_right fun _ ↦ hp.symm
  rw [measure_congr hcongr, hmp₀.measure_preimage (hUm.inter hR.1).nullMeasurableSet]

/-- Remark (`paper-ids-bcy.tex:4115–4117`): union of two recurrent regions is a recurrent region. -/
theorem IsRecurrentRegion.union {Sq : Type*} [MeasurableSpace Sq] {P : DissipativeSystem Sq}
    {α : ℝ} {R₁ R₂ : Set P.SystemDomain}
    (h₁ : IsRecurrentRegion P α R₁) (h₂ : IsRecurrentRegion P α R₂) :
    IsRecurrentRegion P α (R₁ ∪ R₂) :=
  ⟨h₁.1.union h₂.1,
    by filter_upwards [h₁.2.1, h₂.2.1] with _ hp1 hp2 hp using hp.elim hp1 hp2,
    fun t ht ↦ by
      filter_upwards [h₁.2.2 t ht, h₂.2.2 t ht] with _ hp1 hp2 hp
      exact hp.elim (fun h ↦ Or.inl (hp1 h)) (fun h ↦ Or.inr (hp2 h))⟩

/-- Remark (`paper-ids-bcy.tex:4115–4117`): intersection of two recurrent regions is a recurrent
region. -/
theorem IsRecurrentRegion.inter {Sq : Type*} [MeasurableSpace Sq] {P : DissipativeSystem Sq}
    {α : ℝ} {R₁ R₂ : Set P.SystemDomain}
    (h₁ : IsRecurrentRegion P α R₁) (h₂ : IsRecurrentRegion P α R₂) :
    IsRecurrentRegion P α (R₁ ∩ R₂) :=
  ⟨h₁.1.inter h₂.1,
    by filter_upwards [h₁.2.1] with _ hp1 hp using hp1 hp.1,
    fun t ht ↦ by
      filter_upwards [h₁.2.2 t ht, h₂.2.2 t ht] with _ hp1 hp2 hp
      exact ⟨hp1 hp.1, hp2 hp.2⟩⟩

/-- Remark (`paper-ids-bcy.tex:4115–4124`): set difference `R₁ \ R₂` of two recurrent regions is a
recurrent region. -/
theorem IsRecurrentRegion.sdiff {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {P : DissipativeSystem Sq} {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {R₁ R₂ : Set P.SystemDomain} (h₁ : IsRecurrentRegion P α R₁)
    (h₂ : IsRecurrentRegion P α R₂) :
    IsRecurrentRegion P α (R₁ \ R₂) := by
  refine ⟨h₁.1.diff h₂.1,
    by filter_upwards [h₁.2.1] with _ hp1 hp using hp1 hp.1, fun t ht ↦ ?_⟩
  let T := P.dissipativeFlowDom α t ht
  have hrec_ae : P.recurrentSet α =ᵐ[P.phaseMeasure] infStrip P α := by
    rw [infStrip_def, infEdgeA_def]; exact (thm4 P hα0 hα hne).1
  have h₁_S : R₁ ≤ᵐ[P.phaseMeasure] infStrip P α := by
    filter_upwards [h₁.2.1, hrec_ae] with p hp hEq hR₁
    exact hEq.mp (hp hR₁)
  have hpre₂ := recurrentRegion_preimage_ae_eq_infStrip P hα0 hα hne h₂ t ht
  have hbwd_null : P.phaseMeasure ((T ⁻¹' R₂ \ R₂) ∩ infStrip P α) = 0 := by
    rw [← Measure.restrict_apply' (measurableSet_infStrip P hα0 hα hne)]
    exact measure_mono_null (fun _ h ↦ Or.inl h) (measure_symmDiff_eq_zero_iff.mpr hpre₂)
  have hae_not : ∀ᵐ p ∂P.phaseMeasure, p ∉ (T ⁻¹' R₂ \ R₂) ∩ infStrip P α :=
    compl_mem_ae_iff.mpr hbwd_null
  filter_upwards [h₁.2.2 t ht, h₁_S, hae_not] with p hp1 hpS hnb ⟨hpR₁, hp_notR₂⟩
  exact ⟨hp1 hpR₁, fun hTR₂ ↦ hnb ⟨⟨hTR₂, hp_notR₂⟩, hpS hpR₁⟩⟩

/-- Remark (`paper-ids-bcy.tex:4106–4114`): if a recurrent region `R` intersects every positive-
measure recurrent region in positive measure, then `R` contains every recurrent region `R'` up to a
set of measure `0`. -/
theorem IsRecurrentRegion.ae_subset_of_inter_pos {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {P : DissipativeSystem Sq} {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {R : Set P.SystemDomain} (hR : IsRecurrentRegion P α R)
    (hinter : ∀ R'' : Set P.SystemDomain, IsRecurrentRegion P α R'' →
      0 < P.phaseMeasure R'' → 0 < P.phaseMeasure (R ∩ R''))
    {R' : Set P.SystemDomain} (hR' : IsRecurrentRegion P α R') :
    R' ≤ᵐ[P.phaseMeasure] R := by
  have hdiff_reg : IsRecurrentRegion P α (R' \ R) := hR'.sdiff hα0 hα hne hR
  have hdiff_zero : P.phaseMeasure (R' \ R) = 0 := by
    by_contra hne0
    have hpos := hinter (R' \ R) hdiff_reg (pos_iff_ne_zero.mpr hne0)
    rw [show R ∩ (R' \ R) = ∅ from by ext; simp, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  change ∀ᵐ p ∂P.phaseMeasure, p ∈ R' → p ∈ R
  rwa [ae_iff, show { p | ¬ (p ∈ R' → p ∈ R) } = R' \ R from by ext; simp]

end RecurrentRegionAlgebra

section Lemma64AndTheorem7

private lemma exists_goodY_avoiding {α : ℝ} {N : Set ℝ} (hN : volume N = 0) :
    ∃ GoodY : Set ℝ, MeasurableSet GoodY ∧ GoodY ⊆ Ico 0 1 ∧ volume (Ico 0 1 \ GoodY) = 0 ∧
      MapsTo (circleRot α) GoodY GoodY ∧ MapsTo (circleRotInv α) GoodY GoodY ∧
      Disjoint GoodY N := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
  let BadY : Set ℝ := (⋃ k : ℕ, (circleRot α)^[k] ⁻¹' M ∩ Ico 0 1) ∪
    (⋃ k : ℕ, (circleRotInv α)^[k] ⁻¹' M ∩ Ico 0 1)
  have hm_rotInv : Measurable (circleRotInv α) :=
    (show circleRotInv α = fun y ↦ Int.fract (y - α) from funext (circleRotInv_def α)) ▸
      measurable_fract.comp (measurable_id.sub_const α)
  have hpre_null {f : ℝ → ℝ} (hfm : Measurable f) (hmp : MeasurePreserving f
      (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1))) :
      volume (f ⁻¹' M ∩ Ico 0 1) = 0 := by
    rw [← Measure.restrict_apply (hMm.preimage hfm), hmp.measure_preimage hMm.nullMeasurableSet,
      Measure.restrict_apply hMm]
    exact measure_mono_null inter_subset_left hM0
  refine ⟨Ico 0 1 \ BadY, measurableSet_Ico.diff
      ((MeasurableSet.iUnion fun k ↦ (hMm.preimage ((measurable_circleRot α).iterate k)).inter
          measurableSet_Ico).union
        (MeasurableSet.iUnion fun k ↦ (hMm.preimage (hm_rotInv.iterate k)).inter
          measurableSet_Ico)),
    sdiff_subset,
    measure_mono_null (fun _ ⟨hyI, hnot⟩ ↦ by_contra fun h ↦ hnot ⟨hyI, h⟩) <|
      measure_union_null
        (measure_iUnion_null fun k ↦ hpre_null ((measurable_circleRot α).iterate k)
          ((measurePreserving_circleRot α).iterate k))
        (measure_iUnion_null fun k ↦ hpre_null (hm_rotInv.iterate k)
          ((measurePreserving_circleRotInv α).iterate k)),
    fun y hy ↦ ⟨circleRot_mem_Ico α y, fun hr ↦ hy.2 <| by
      simp only [BadY, mem_union, mem_iUnion, mem_inter_iff, mem_preimage] at hr ⊢
      rcases hr with ⟨k, hk, _⟩ | ⟨_ | m, hm, _⟩
      · exact Or.inl ⟨k + 1, by rwa [Function.iterate_succ_apply], hy.1⟩
      · exact Or.inl ⟨1, by rwa [Function.iterate_one], hy.1⟩
      · rw [Function.iterate_succ_apply, circleRotInv_circleRot α hy.1] at hm
        exact Or.inr ⟨m, hm, hy.1⟩⟩,
    fun y hy ↦ ⟨circleRotInv_mem_Ico α y, fun hr ↦ hy.2 <| by
      simp only [BadY, mem_union, mem_iUnion, mem_inter_iff, mem_preimage] at hr ⊢
      rcases hr with ⟨_ | m, hm, _⟩ | ⟨k, hk, _⟩
      · exact Or.inr ⟨1, by rwa [Function.iterate_one], hy.1⟩
      · rw [Function.iterate_succ_apply, circleRot_circleRotInv α hy.1] at hm
        exact Or.inl ⟨m, hm, hy.1⟩
      · exact Or.inr ⟨k + 1, by rwa [Function.iterate_succ_apply], hy.1⟩⟩,
    disjoint_left.mpr fun y hy hyN ↦ hy.2 (Or.inl (mem_iUnion.mpr ⟨0, hNM hyN, hy.1⟩))⟩

private lemma Ioo_subset_or_disjoint_Ioo {u v a₁ b₁ : ℝ}
    (hdisj : Disjoint (Ioo u v) {a₁, b₁}) :
    Ioo u v ⊆ Ioo a₁ b₁ ∨ Disjoint (Ioo u v) (Ioo a₁ b₁) := by
  by_cases hne : (Ioo u v ∩ Ioo a₁ b₁).Nonempty
  · obtain ⟨z₀, hz₀_uv, hz₀_ab⟩ := hne
    refine Or.inl fun z hz ↦ ?_
    have ha : a₁ < z := by
      by_contra! hle
      have ha_mem : a₁ ∈ Ioo u v := ⟨lt_of_lt_of_le hz.1 hle, lt_of_lt_of_le hz₀_ab.1 hz₀_uv.2.le⟩
      exact disjoint_left.mp hdisj ha_mem (Or.inl rfl)
    have hb : z < b₁ := by
      by_contra! hge
      have hb_mem : b₁ ∈ Ioo u v := ⟨lt_of_le_of_lt hz₀_uv.1.le hz₀_ab.2, lt_of_le_of_lt hge hz.2⟩
      exact disjoint_left.mp hdisj hb_mem (Or.inr rfl)
    exact ⟨ha, hb⟩
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne |> disjoint_iff_inter_eq_empty.mpr)

/-- **Lemma 6.4 (`paper-ids-bcy.tex:4075–4102`, `4157–4318`)**: for any `k`-clear interval
`I ⊆ [0, 1)`, either
(i) `⋃_{c ∈ σ_{k, I}(M)} ({c} × g^k(I))` generates in finitely many steps of `dissipativeEdgeMap` an
exact slope-`α` polygonal recurrent region `R` of area `|σ_{k, I}(M)|` that absorbs almost every
left-edge orbit in uniformly bounded time, or
(ii) there exist `k* > k` and a `k*`-clear subinterval `I* ⊆ I` with
`|σ_{k*, I*}(M)| + 1 ≤ |σ_{k, I}(M)|`. -/
theorem lem64 {Sq : Type*} [Finite Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    {k : ℕ} {I : Set ℝ} (hI : IsKClear P α k I) :
    (∃ (S_edge : Set (Sq × ℝ)) (R : Set P.SystemDomain) (N_abs : ℕ)
        (GoodY : Set ℝ),
      HasFiniteIntervalUnionFibers P S_edge ∧
      { c | c ∈ Set.range (sheetMap P α k I) } ×ˢ ((circleRot α)^[k] '' I) ⊆ S_edge ∧
      R = { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } ∧
      P.IsExactSlopePolygonUnion α R ∧
      IsRecurrentRegion P α R ∧
      P.phaseMeasure R = ((Set.range (sheetMap P α k I)).ncard : ℝ≥0∞) ∧
      MeasurableSet GoodY ∧ GoodY ⊆ Ico 0 1 ∧ volume (Ico 0 1 \ GoodY) = 0 ∧
      MapsTo (circleRot α) GoodY GoodY ∧ MapsTo (circleRotInv α) GoodY GoodY ∧
      (∀ c₀ : Sq, ∀ y₀ ∈ GoodY, ∀ r ≥ N_abs,
        (P.dissipativeEdgeMap α)^[r] (c₀, y₀) ∈ S_edge ∩ (univ ×ˢ GoodY))) ∨
    (∃ (k_star : ℕ) (I_star : Set ℝ),
      k < k_star ∧ I_star ⊆ I ∧ IsKClear P α k_star I_star ∧
      (Set.range (sheetMap P α k_star I_star)).ncard + 1 ≤
        (Set.range (sheetMap P α k I)).ncard) := by
  have := Fintype.ofFinite Sq
  classical
  obtain ⟨hI_st, _⟩ := (isKClear_def P α k I).mp hI
  rcases (isKStable_def P α k I).mp hI_st with ⟨⟨a, b, hab, rfl, _⟩, hI_disj⟩
  obtain ⟨δ_k, hval_k, hJ_eq, hJ_01⟩ := hI_st.iterate_rigid_translation hab k le_rfl
  let a₁ : ℝ := a + δ_k
  let b₁ : ℝ := b + δ_k
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
  let J : Set ℝ := Ioo a₁ b₁
  have hJ_img : (circleRot α)^[k] '' Ioo a b = J := hJ_eq
  obtain ⟨N_J, hNJ1, hfwd_J, hbij_J⟩ :=
    circleRot_uniform_hitting_of_Ioo hα0 hα (hJ_01.trans Ioo_subset_Ico_self) hab₁ hJ_01 Subset.rfl
  obtain ⟨n, hn1, x, hx0, hxl, hx_mono, hD_spec, hD_diff⟩ :=
    exists_kStable_partition_avoiding P α N_J hab₁ (hJ_01.trans Ioo_subset_Ico_self)
      (E := {a₁, b₁}) (by simp)
  let D (ℓ : Fin n) : Set ℝ := Ioo (x ℓ.castSucc) (x ℓ.succ)
  have hD_lt (ℓ : Fin n) : x ℓ.castSucc < x ℓ.succ := hx_mono ℓ.castSucc_lt_succ
  have hD_sub_J (ℓ : Fin n) : D ℓ ⊆ J := fun y hy ↦
    ⟨lt_of_le_of_lt (hx0 ▸ hx_mono.monotone (Fin.zero_le ℓ.castSucc)) hy.1,
     lt_of_lt_of_le hy.2 (hxl ▸ hx_mono.monotone (Fin.le_last ℓ.succ))⟩
  let midD (ℓ : Fin n) : ℝ := (x ℓ.castSucc + x ℓ.succ) / 2
  have hmidD_mem (ℓ : Fin n) : midD ℓ ∈ D ℓ :=
    ⟨by dsimp only [midD]; linarith [hD_lt ℓ], by dsimp only [midD]; linarith [hD_lt ℓ]⟩
  let k_fn (ℓ : Fin n) : ℕ := firstReturnTime (circleRot α) J (midD ℓ)
  have hk_fn_bounds (ℓ : Fin n) : 1 ≤ k_fn ℓ ∧ k_fn ℓ ≤ N_J := by
    have hm := hfwd_J (midD ℓ) ((hD_sub_J ℓ (hmidD_mem ℓ)) |> hJ_01 |> Ioo_subset_Ico_self)
    exact ⟨hm.1, hm.2.1⟩
  have hD_ret (ℓ : Fin n) :
      ((circleRot α)^[k_fn ℓ] '' D ℓ ⊆ J) ∧
      (∀ m : ℕ, 1 ≤ m → m < k_fn ℓ → Disjoint ((circleRot α)^[m] '' D ℓ) J) ∧
      (∀ y ∈ D ℓ, firstReturnTime (circleRot α) J y = k_fn ℓ) := by
    have hm_mid := hfwd_J (midD ℓ) ((hD_sub_J ℓ (hmidD_mem ℓ)) |> hJ_01 |> Ioo_subset_Ico_self)
    have hhit_sub : (circleRot α)^[k_fn ℓ] '' D ℓ ⊆ J := by
      obtain ⟨u', v', _, himg', _⟩ := (hD_spec ℓ).1.iterate_eq_Ioo (hk_fn_bounds ℓ).2
      have hdisj_ab := himg' ▸ (hD_spec ℓ).2 (k_fn ℓ) (hk_fn_bounds ℓ).2
      rcases Ioo_subset_or_disjoint_Ioo hdisj_ab with hsub | hdisj
      · exact himg'.symm ▸ hsub
      · exfalso
        exact disjoint_left.mp (himg' ▸ hdisj) (mem_image_of_mem _ (hmidD_mem ℓ)) hm_mid.2.2
    have hmiss_disj : ∀ m : ℕ, 1 ≤ m → m < k_fn ℓ → Disjoint ((circleRot α)^[m] '' D ℓ) J := by
      intro m hm1 hmlt
      obtain ⟨u', v', _, himg', _⟩ := (hD_spec ℓ).1.iterate_eq_Ioo
        (hmlt.le.trans (hk_fn_bounds ℓ).2)
      have hdisj_ab := himg' ▸ (hD_spec ℓ).2 m (hmlt.le.trans (hk_fn_bounds ℓ).2)
      rcases Ioo_subset_or_disjoint_Ioo hdisj_ab with hsub | hdisj
      · exfalso
        exact not_mem_of_lt_firstReturnTime hm1 hmlt
          ((himg'.symm ▸ hsub) (mem_image_of_mem _ (hmidD_mem ℓ)))
      · exact himg'.symm ▸ hdisj
    refine ⟨hhit_sub, hmiss_disj, fun y hy ↦ ?_⟩
    refine le_antisymm (Nat.sInf_le ⟨(hk_fn_bounds ℓ).1, hhit_sub (mem_image_of_mem _ hy)⟩) ?_
    by_contra! hlt
    have hs := Nat.sInf_mem (⟨k_fn ℓ, (hk_fn_bounds ℓ).1,
      hhit_sub (mem_image_of_mem _ hy)⟩ : { m | 1 ≤ m ∧ (circleRot α)^[m] y ∈ J }.Nonempty)
    exact disjoint_left.mp (hmiss_disj _ hs.1 hlt) (mem_image_of_mem _ hy) hs.2
  let P_iv (ℓ : Fin n) : Set ℝ := Ioo (x ℓ.castSucc - δ_k) (x ℓ.succ - δ_k)
  have hP_sub (ℓ : Fin n) : P_iv ℓ ⊆ Ioo a b := fun y hy ↦ by
    dsimp only [P_iv, mem_Ioo] at hy
    have hd : y + δ_k ∈ Ioo a₁ b₁ :=
      hD_sub_J ℓ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp only [a₁, b₁, mem_Ioo] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hP_img (ℓ : Fin n) : (circleRot α)^[k] '' P_iv ℓ = D ℓ := by
    ext z; simp only [P_iv, D, mem_image, mem_Ioo]
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ⟨z - δ_k, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩⟩
    · rw [← hyz, hval_k y (hP_sub ℓ hy)]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [hval_k (z - δ_k) (hP_sub ℓ ⟨by linarith [hz.1], by linarith [hz.2]⟩)]; ring
  have hP_stable (ℓ : Fin n) : IsKStable P α (k + k_fn ℓ) (P_iv ℓ) := by
    refine (isKStable_def P α (k + k_fn ℓ) (P_iv ℓ)).mpr
      ⟨⟨x ℓ.castSucc - δ_k, x ℓ.succ - δ_k, by linarith [hD_lt ℓ], rfl,
        (hP_sub ℓ).trans hI_st.subset_Ico⟩, fun j hj ↦ ?_⟩
    by_cases hjk : j ≤ k
    · exact (hI_disj j hjk).mono_left (image_mono (hP_sub ℓ))
    · rw [show j = (j - k) + k by omega, Function.iterate_add, image_comp, hP_img ℓ]
      exact ((isKStable_def P α N_J (D ℓ)).mp (hD_spec ℓ).1).2 (j - k)
        (by have := (hk_fn_bounds ℓ).2; omega)
  let M₁ : Set Sq := Set.range (sheetMap P α k (Ioo a b))
  have hM₁_fin : M₁.Finite := Set.toFinite M₁
  have hD_mapsTo_M₁ (ℓ : Fin n) : MapsTo (sheetMap P α (k_fn ℓ) (D ℓ)) M₁ M₁ := by
    intro c₁ hc₁
    by_contra hc₂
    have hdisj := disjoint_iterate_image_of_mem_not_mem_range_sheetMap hI hc₁ hc₂ (k_fn ℓ)
    rw [hJ_img] at hdisj
    have hmid_img : (P.dissipativeEdgeMap α)^[k_fn ℓ] (c₁, midD ℓ) ∈
        {sheetMap P α (k_fn ℓ) (D ℓ) c₁} ×ˢ J := by
      rw [dissipativeEdgeMap_iterate_eq_sheetMap
        ((hD_spec ℓ).1.of_le (hk_fn_bounds ℓ).2) c₁ (hmidD_mem ℓ)]
      exact ⟨rfl, (hD_ret ℓ).1 (mem_image_of_mem _ (hmidD_mem ℓ))⟩
    exact disjoint_left.mp hdisj
      ⟨(c₁, midD ℓ), ⟨rfl, hD_sub_J ℓ (hmidD_mem ℓ)⟩, rfl⟩ hmid_img
  have hP_range_eq (ℓ : Fin n) :
      Set.range (sheetMap P α (k + k_fn ℓ) (P_iv ℓ)) =
        sheetMap P α (k_fn ℓ) (D ℓ) '' M₁ := by
    have heq_fn : sheetMap P α (k + k_fn ℓ) (P_iv ℓ) =
        sheetMap P α (k_fn ℓ) (D ℓ) ∘ sheetMap P α k (Ioo a b) := by
      funext c
      rw [sheetMap_add (hP_stable ℓ) c, hP_img ℓ, Function.comp_apply,
        sheetMap_eq_of_subset ((hP_stable ℓ).of_le (Nat.le_add_right _ _)) hI_st (hP_sub ℓ)]
    rw [heq_fn, Set.range_comp]
  by_cases h_all : ∀ ℓ : Fin n, sheetMap P α (k_fn ℓ) (D ℓ) '' M₁ = M₁
  · left
    let M₁_fs : Finset Sq := hM₁_fin.toFinset
    have hbij_D (ℓ : Fin n) : Set.BijOn (sheetMap P α (k_fn ℓ) (D ℓ)) M₁ M₁ := by
      have hsurj : Set.SurjOn (sheetMap P α (k_fn ℓ) (D ℓ)) M₁ M₁ := by
        rw [Set.SurjOn, h_all ℓ]
      have hinj : Set.InjOn (sheetMap P α (k_fn ℓ) (D ℓ)) M₁ := by
        have him_fs : M₁_fs.image (sheetMap P α (k_fn ℓ) (D ℓ)) = M₁_fs := by
          ext c
          simp only [M₁_fs, Finset.mem_image, Set.Finite.mem_toFinset]
          change c ∈ sheetMap P α (k_fn ℓ) (D ℓ) '' M₁ ↔ c ∈ M₁
          rw [h_all ℓ]
        have hcard : (M₁_fs.image (sheetMap P α (k_fn ℓ) (D ℓ))).card = M₁_fs.card := by
          rw [him_fs]
        exact fun c₁ hc₁ c₂ hc₂ heq ↦ Finset.injOn_of_card_image_eq hcard
          (hM₁_fin.mem_toFinset.mpr hc₁) (hM₁_fin.mem_toFinset.mpr hc₂) heq
      exact ⟨hD_mapsTo_M₁ ℓ, hinj, hsurj⟩
    have hinj_step (ℓ : Fin n) {m : ℕ} (hm : m ≤ k_fn ℓ) :
        Set.InjOn (sheetMap P α m (D ℓ)) M₁ := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hst_tot : IsKStable P α (m + (k_fn ℓ - m)) (D ℓ) := by
        rw [Nat.add_sub_cancel' hm]
        exact (hD_spec ℓ).1.of_le (hk_fn_bounds ℓ).2
      have hcomp (c : Sq) :
          sheetMap P α (k_fn ℓ) (D ℓ) c =
            sheetMap P α (k_fn ℓ - m) ((circleRot α)^[m] '' D ℓ) (sheetMap P α m (D ℓ) c) := by
        conv_lhs => rw [show k_fn ℓ = m + (k_fn ℓ - m) from (Nat.add_sub_cancel' hm).symm]
        exact sheetMap_add hst_tot c
      exact (hbij_D ℓ).injOn hc₁ hc₂ (by rw [hcomp c₁, hcomp c₂, heq])
    let S_edge : Set (Sq × ℝ) :=
      ⋃ (ℓ ∈ (Finset.univ : Finset (Fin n))) (j ∈ Finset.range (k_fn ℓ)) (c ∈ M₁_fs),
        (P.dissipativeEdgeMap α)^[j] '' ({c} ×ˢ D ℓ)
    have hpiece_eq (ℓ : Fin n) {j : ℕ} (hj : j ≤ k_fn ℓ) (c : Sq) :
        (P.dissipativeEdgeMap α)^[j] '' ({c} ×ˢ D ℓ) =
          {sheetMap P α j (D ℓ) c} ×ˢ ((circleRot α)^[j] '' D ℓ) :=
      dissipativeEdgeMap_iterate_image_eq_sheetMap
        ((hD_spec ℓ).1.of_le (hj.trans (hk_fn_bounds ℓ).2)) c
    have hpiece_fib (ℓ : Fin n) {j : ℕ} (hj : j ≤ k_fn ℓ) (c : Sq) :
        HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α)^[j] '' ({c} ×ˢ D ℓ)) := by
      rw [hpiece_eq ℓ hj c]
      obtain ⟨u', v', _, himg', hsub'⟩ :=
        (hD_spec ℓ).1.iterate_eq_Ioo (hj.trans (hk_fn_bounds ℓ).2)
      rw [himg']
      exact HasFiniteIntervalUnionFibers.singleton_prod _
        (IsFiniteIntervalUnion.single ordConnected_Ioo (hsub'.trans Ioo_subset_Ico_self))
    have hS_fib : HasFiniteIntervalUnionFibers P S_edge :=
      HasFiniteIntervalUnionFibers.biUnion_finset Finset.univ fun ℓ _ ↦
        HasFiniteIntervalUnionFibers.biUnion_finset (Finset.range (k_fn ℓ)) fun j hj ↦
          HasFiniteIntervalUnionFibers.biUnion_finset M₁_fs fun c _ ↦
            hpiece_fib ℓ (Finset.mem_range.mp hj).le c
    let S_full : Set (Sq × ℝ) :=
      { c | c ∈ M₁ } ×ˢ J ∪ S_edge
    have hS_full_fib : HasFiniteIntervalUnionFibers P S_full := by
      have hbase_fib : HasFiniteIntervalUnionFibers P ({ c | c ∈ M₁ } ×ˢ J) := by
        rw [show ({ c | c ∈ M₁ } ×ˢ J : Set (Sq × ℝ)) =
            ⋃ c ∈ M₁_fs, {c} ×ˢ J from by
          ext ⟨c, y⟩
          simp only [mem_prod, mem_ofPred_eq, mem_iUnion, exists_prop, mem_singleton_iff]
          exact ⟨fun ⟨hc, hy⟩ ↦ ⟨c, hM₁_fin.mem_toFinset.mpr hc, rfl, hy⟩,
            fun ⟨c', hc', heq, hy⟩ ↦ ⟨heq ▸ hM₁_fin.mem_toFinset.mp hc', hy⟩⟩]
        exact HasFiniteIntervalUnionFibers.biUnion_finset M₁_fs fun c _ ↦
          HasFiniteIntervalUnionFibers.singleton_prod c
            (IsFiniteIntervalUnion.single ordConnected_Ioo (hJ_01.trans Ioo_subset_Ico_self))
      exact hbase_fib.union hS_fib
    have hNull_x : volume (Set.range x) = 0 := (Set.finite_range x).countable.measure_zero volume
    obtain ⟨GoodY, hGood_m, hGood_Ico, hGood_full, hGood_fwd, hGood_bwd, hGood_disj⟩ :=
      exists_goodY_avoiding (α := α) hNull_x
    have hJ_good_sub : J ∩ GoodY ⊆ ⋃ ℓ : Fin n, D ℓ := fun y ⟨hyJ, hyG⟩ ↦ by
      by_contra hnot
      exact disjoint_left.mp hGood_disj hyG (hD_diff ⟨hyJ, hnot⟩)
    have hS_full_good_eq :
        S_full ∩ (univ ×ˢ GoodY) = S_edge ∩ (univ ×ˢ GoodY) := by
      refine Subset.antisymm (fun ⟨c, y⟩ ⟨hmem, _, hyG⟩ ↦ ?_)
        (inter_subset_inter_left _ subset_union_right)
      refine ⟨?_, trivial, hyG⟩
      rcases hmem with ⟨hcM, hyJ⟩ | hS
      · obtain ⟨ℓ, hyD⟩ := mem_iUnion.mp (hJ_good_sub ⟨hyJ, hyG⟩)
        exact mem_iUnion₂.mpr ⟨ℓ, Finset.mem_univ ℓ,
          mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (hk_fn_bounds ℓ).1,
            mem_iUnion₂.mpr ⟨c, hM₁_fin.mem_toFinset.mpr hcM, ⟨(c, y), ⟨rfl, hyD⟩, rfl⟩⟩⟩⟩
      · exact hS
    have hGood_cover : ∀ z ∈ GoodY, ∃! p : Σ ℓ : Fin n, Fin (k_fn ℓ),
        z ∈ (circleRot α)^[p.2.1] '' (D p.1 ∩ GoodY) := by
      intro z hzG
      have hzI : z ∈ Ico 0 1 := hGood_Ico hzG
      have huniq : ∀ (p₁ p₂ : Σ ℓ : Fin n, Fin (k_fn ℓ)),
          z ∈ (circleRot α)^[p₁.2.1] '' (D p₁.1 ∩ GoodY) →
          z ∈ (circleRot α)^[p₂.2.1] '' (D p₂.1 ∩ GoodY) → p₁ = p₂ := by
        rintro ⟨ℓ₁, j₁, hj₁⟩ ⟨ℓ₂, j₂, hj₂⟩ hp₁ hp₂
        dsimp only at hp₁ hp₂
        rcases hp₁ with ⟨y₁, ⟨hy₁D, _⟩, rfl⟩
        rcases hp₂ with ⟨y₂, ⟨hy₂D, _⟩, heq⟩
        have hy₁I : y₁ ∈ Ico 0 1 := Ioo_subset_Ico_self (hJ_01 (hD_sub_J ℓ₁ hy₁D))
        have hy₂I : y₂ ∈ Ico 0 1 := Ioo_subset_Ico_self (hJ_01 (hD_sub_J ℓ₂ hy₂D))
        have hj_eq : j₁ = j₂ := by
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exfalso
            have hsub : (circleRot α)^[j₂ - j₁] y₂ = y₁ := by
              have h := congrArg ((circleRotInv α)^[j₁]) heq
              rw [circleRotInv_iterate_circleRot_iterate α j₁ hy₁I,
                show j₂ = j₁ + (j₂ - j₁) from (Nat.add_sub_cancel' hlt.le).symm,
                Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α j₁
                  (circleRot_iterate_mem_Ico α _ hy₂I)] at h
              exact h
            exact disjoint_left.mp ((hD_ret ℓ₂).2.1 (j₂ - j₁) (by omega) (by omega))
              (mem_image_of_mem _ hy₂D) (hsub ▸ hD_sub_J ℓ₁ hy₁D)
          · rfl
          · exfalso
            have hsub : (circleRot α)^[j₁ - j₂] y₁ = y₂ := by
              have h := congrArg ((circleRotInv α)^[j₂]) heq
              rw [circleRotInv_iterate_circleRot_iterate α j₂ hy₂I,
                show j₁ = j₂ + (j₁ - j₂) from (Nat.add_sub_cancel' hgt.le).symm,
                Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α j₂
                  (circleRot_iterate_mem_Ico α _ hy₁I)] at h
              exact h.symm
            exact disjoint_left.mp ((hD_ret ℓ₁).2.1 (j₁ - j₂) (by omega) (by omega))
              (mem_image_of_mem _ hy₁D) (hsub ▸ hD_sub_J ℓ₂ hy₂D)
        subst hj_eq
        have hy_eq : y₁ = y₂ := circleRot_iterate_injOn_Ico α j₁ hy₁I hy₂I heq.symm
        subst hy_eq
        have hℓ_eq : ℓ₁ = ℓ₂ := by
          dsimp only [D, mem_Ioo] at hy₁D hy₂D
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : x ℓ₁.succ ≤ x ℓ₂.castSucc := hx_mono.monotone (by
              rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
              exact Nat.succ_le_of_lt hlt)
            linarith [hy₁D.2, hy₂D.1]
          · have hle : x ℓ₂.succ ≤ x ℓ₁.castSucc := hx_mono.monotone (by
              rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
              exact Nat.succ_le_of_lt hgt)
            linarith [hy₂D.2, hy₁D.1]
        subst hℓ_eq; rfl
      obtain ⟨hcov, _⟩ := circleRot_eq6_7_exact (hJ_01.trans Ioo_subset_Ico_self) hfwd_J
        hbij_J.surjOn
      by_cases hzJ : z ∈ J
      · obtain ⟨ℓ, hzD⟩ := mem_iUnion.mp (hJ_good_sub ⟨hzJ, hzG⟩)
        refine ⟨⟨ℓ, ⟨0, (hk_fn_bounds ℓ).1⟩⟩, ⟨z, ⟨hzD, hzG⟩, rfl⟩, fun p hp ↦
          huniq p _ hp ⟨z, ⟨hzD, hzG⟩, rfl⟩⟩
      · have hz_mem := hcov.symm ▸ hzI
        simp only [mem_iUnion, Finset.mem_Icc, mem_image, mem_sep_iff] at hz_mem
        obtain ⟨m, ⟨_, _⟩, j, ⟨_, hjm⟩, y, ⟨hyJ, hfr_y⟩, hyz⟩ := hz_mem
        have hj_lt : j < m := lt_of_le_of_ne hjm fun heq ↦ hzJ (hyz ▸ heq ▸ hfr_y ▸
          (hfwd_J y (Ioo_subset_Ico_self (hJ_01 hyJ))).2.2)
        have hyG : y ∈ GoodY := by
          have hinv : y = (circleRotInv α)^[j] z := by
            rw [← hyz, circleRotInv_iterate_circleRot_iterate α j
              (Ioo_subset_Ico_self (hJ_01 hyJ))]
          rw [hinv]; exact hGood_bwd.iterate j hzG
        obtain ⟨ℓ, hyD⟩ := mem_iUnion.mp (hJ_good_sub ⟨hyJ, hyG⟩)
        have hm_eq : m = k_fn ℓ := hfr_y.symm.trans ((hD_ret ℓ).2.2 y hyD)
        subst hm_eq
        refine ⟨⟨ℓ, ⟨j, hj_lt⟩⟩, ⟨y, ⟨hyD, hyG⟩, hyz⟩, fun p hp ↦
          huniq p _ hp ⟨y, ⟨hyD, hyG⟩, hyz⟩⟩
    let fibAt (z : ℝ) : Finset Sq :=
      Finset.univ.filter fun c' ↦ (c', z) ∈ S_edge
    have hfibAt_eq {z : ℝ} (hzG : z ∈ GoodY) :
        let p := (hGood_cover z hzG).choose
        fibAt z = M₁_fs.image (sheetMap P α p.2.1 (D p.1)) ∧
          (fibAt z).card = M₁.ncard := by
      intro p
      obtain ⟨y, ⟨hyD, hyG⟩, hyz⟩ := (hGood_cover z hzG).choose_spec.1
      have hset : fibAt z = M₁_fs.image (sheetMap P α p.2.1 (D p.1)) := by
        ext c'; simp only [fibAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hmem ↦ ?_, fun ⟨c, hcM, hc'⟩ ↦ ?_⟩
        · simp only [S_edge, mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_prop,
            true_and] at hmem
          obtain ⟨ℓ', j', hj', c, hcM, hpt⟩ := hmem
          rw [hpiece_eq ℓ' hj'.le c] at hpt
          rcases hpt with ⟨hc'_eq, y', hy'D, hy'z⟩
          dsimp only at hc'_eq hy'z
          have hy'G : y' ∈ GoodY := by
            have hinv : y' = (circleRotInv α)^[j'] z := by
              rw [← hy'z, circleRotInv_iterate_circleRot_iterate α j'
                (Ioo_subset_Ico_self (hJ_01 (hD_sub_J ℓ' hy'D)))]
            rw [hinv]; exact hGood_bwd.iterate j' hzG
          have hp_eq : (⟨ℓ', ⟨j', hj'⟩⟩ : Σ ℓ : Fin n, Fin (k_fn ℓ)) = p :=
            (hGood_cover z hzG).choose_spec.2 ⟨ℓ', ⟨j', hj'⟩⟩ ⟨y', ⟨hy'D, hy'G⟩, hy'z⟩
          have hp_fst : ℓ' = p.1 := congrArg Sigma.fst hp_eq
          subst hp_fst
          have hp_snd : j' = p.2.1 := by
            simpa using congrArg (fun q : Σ ℓ : Fin n, Fin (k_fn ℓ) ↦ q.2.1) hp_eq
          exact ⟨c, hcM, by rw [← hp_snd, ← hc'_eq]⟩
        · refine mem_iUnion₂.mpr ⟨p.1, Finset.mem_univ _,
            mem_iUnion₂.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2,
              mem_iUnion₂.mpr ⟨c, hcM, ?_⟩⟩⟩
          rw [hpiece_eq p.1 p.2.2.le c]
          exact ⟨hc'.symm, y, hyD, hyz⟩
      refine ⟨hset, ?_⟩
      rw [hset, Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ heq ↦
        hinj_step p.1 p.2.2.le (hM₁_fin.mem_toFinset.mp hc₁) (hM₁_fin.mem_toFinset.mp hc₂) heq),
        Set.ncard_eq_toFinset_card M₁ hM₁_fin]
    have hstep_maps_fib {z : ℝ} (hzG : z ∈ GoodY) :
        Set.BijOn (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1)
          (fibAt z : Set Sq)
          (fibAt (circleRot α z) : Set Sq) := by
      let p := (hGood_cover z hzG).choose
      obtain ⟨y, ⟨hyD, hyG⟩, hyz⟩ := (hGood_cover z hzG).choose_spec.1
      have hmaps : MapsTo (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1)
          (fibAt z : Set Sq)
          (fibAt (circleRot α z) : Set Sq) := by
        intro c' hc'
        have hc'_im : c' ∈ M₁_fs.image (sheetMap P α p.2.1 (D p.1)) :=
          (hfibAt_eq hzG).1 ▸ hc'
        obtain ⟨c, hcM, rfl⟩ := Finset.mem_image.mp hc'_im
        have heq_step : P.dissipativeEdgeMap α
            (sheetMap P α p.2.1 (D p.1) c, (circleRot α)^[p.2.1] y) =
            (sheetMap P α (p.2.1 + 1) (D p.1) c, (circleRot α)^[p.2.1 + 1] y) := by
          rw [← dissipativeEdgeMap_iterate_eq_sheetMap
              ((hD_spec p.1).1.of_le (p.2.2.le.trans (hk_fn_bounds p.1).2)) c hyD,
            ← Function.iterate_succ_apply' (P.dissipativeEdgeMap α) p.2.1 (c, y),
            dissipativeEdgeMap_iterate_eq_sheetMap
              ((hD_spec p.1).1.of_le ((Nat.succ_le_of_lt p.2.2).trans (hk_fn_bounds p.1).2)) c hyD]
        change (P.dissipativeEdgeMap α (sheetMap P α p.2.1 (D p.1) c, z)).1 ∈
          fibAt (circleRot α z)
        simp only [fibAt, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hyz] at heq_step
        have hfst_step : (P.dissipativeEdgeMap α (sheetMap P α p.2.1 (D p.1) c, z)).1 =
            sheetMap P α (p.2.1 + 1) (D p.1) c := congrArg Prod.fst heq_step
        have hz_succ : circleRot α z = (circleRot α)^[p.2.1 + 1] y := by
          rw [← hyz, ← Function.iterate_succ_apply' (circleRot α) p.2.1 y]
        rw [hfst_step, hz_succ]
        by_cases hlt : p.2.1 + 1 < k_fn p.1
        · refine mem_iUnion₂.mpr ⟨p.1, Finset.mem_univ _,
            mem_iUnion₂.mpr ⟨p.2.1 + 1, Finset.mem_range.mpr hlt,
              mem_iUnion₂.mpr ⟨c, hcM, ?_⟩⟩⟩
          rw [hpiece_eq p.1 hlt.le c]
          exact ⟨rfl, y, hyD, rfl⟩
        · have heq_k : p.2.1 + 1 = k_fn p.1 := by omega
          rw [heq_k]
          have hc_next : sheetMap P α (k_fn p.1) (D p.1) c ∈ M₁ :=
            hD_mapsTo_M₁ p.1 (hM₁_fin.mem_toFinset.mp hcM)
          have hy_next_J : (circleRot α)^[k_fn p.1] y ∈ J :=
            (hD_ret p.1).1 (mem_image_of_mem _ hyD)
          have hy_next_G : (circleRot α)^[k_fn p.1] y ∈ GoodY :=
            hGood_fwd.iterate (k_fn p.1) hyG
          obtain ⟨ℓ', hy_next_D⟩ := mem_iUnion.mp (hJ_good_sub ⟨hy_next_J, hy_next_G⟩)
          exact mem_iUnion₂.mpr ⟨ℓ', Finset.mem_univ _,
            mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (hk_fn_bounds ℓ').1,
              mem_iUnion₂.mpr ⟨_, hM₁_fin.mem_toFinset.mpr hc_next,
                ⟨(_, _), ⟨rfl, hy_next_D⟩, rfl⟩⟩⟩⟩
      have hinj : Set.InjOn (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1)
          (fibAt z : Set Sq) := by
        intro c₁' hc₁' c₂' hc₂' heq
        obtain ⟨c₁, hc₁M, rfl⟩ := Finset.mem_image.mp ((hfibAt_eq hzG).1 ▸ hc₁')
        obtain ⟨c₂, hc₂M, rfl⟩ := Finset.mem_image.mp ((hfibAt_eq hzG).1 ▸ hc₂')
        have heq_s (c : Sq) :
            (P.dissipativeEdgeMap α (sheetMap P α p.2.1 (D p.1) c, z)).1 =
              sheetMap P α (p.2.1 + 1) (D p.1) c := by
          rw [← hyz]
          have h1 := dissipativeEdgeMap_iterate_eq_sheetMap
            ((hD_spec p.1).1.of_le ((Nat.succ_le_of_lt p.2.2).trans (hk_fn_bounds p.1).2)) c hyD
          rw [Function.iterate_succ_apply', dissipativeEdgeMap_iterate_eq_sheetMap
            ((hD_spec p.1).1.of_le (p.2.2.le.trans (hk_fn_bounds p.1).2)) c hyD] at h1
          exact congrArg Prod.fst h1
        dsimp only at heq
        rw [heq_s c₁, heq_s c₂] at heq
        have hc_eq := hinj_step p.1 (Nat.succ_le_of_lt p.2.2)
          (hM₁_fin.mem_toFinset.mp hc₁M) (hM₁_fin.mem_toFinset.mp hc₂M) heq
        rw [hc_eq]
      have hcard_eq : (fibAt z).card = (fibAt (circleRot α z)).card := by
        rw [(hfibAt_eq hzG).2, (hfibAt_eq (hGood_fwd hzG)).2]
      have hsurj : Set.SurjOn (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1)
          (fibAt z : Set Sq)
          (fibAt (circleRot α z) : Set Sq) := by
        have him_sub : (fibAt z).image
            (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1) ⊆
            fibAt (circleRot α z) :=
          fun _ hc ↦ let ⟨c', hc', hce⟩ := Finset.mem_image.mp hc; hce ▸ hmaps hc'
        have him_eq := Finset.eq_of_subset_of_card_le him_sub
          (by rw [Finset.card_image_of_injOn hinj, hcard_eq])
        intro d hd
        obtain ⟨c', hc', hcd⟩ := Finset.mem_image.mp (him_eq.symm ▸ hd)
        exact ⟨c', hc', hcd⟩
      exact ⟨hmaps, hinj, hsurj⟩
    have hS_full_ae : S_full =ᵐ[Measure.count.prod volume] S_edge := by
      have h1 : (Measure.count.prod volume) (S_full \ (S_full ∩ (univ ×ˢ GoodY))) = 0 :=
        count_prod_sdiff_goodY_eq_zero P hS_full_fib.subset_Ico hGood_full
      have h2 : (Measure.count.prod volume) (S_edge \ (S_edge ∩ (univ ×ˢ GoodY))) = 0 :=
        count_prod_sdiff_goodY_eq_zero P hS_fib.subset_Ico hGood_full
      refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun q hq ↦ ?_)
        (measure_union_null h1 h2))
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · exact Or.inl ⟨hq1, fun hg ↦ hq2 (hS_full_good_eq ▸ hg).1⟩
      · exact Or.inr ⟨hq1, fun hg ↦ hq2 (hS_full_good_eq.symm ▸ hg).1⟩
    have hS_meas : (Measure.count.prod volume) S_edge = (M₁.ncard : ℝ≥0∞) := by
      rw [← count_prod_inter_goodY_eq P hS_fib.subset_Ico hGood_m hGood_full]
      have hSm : MeasurableSet (S_edge ∩ (univ ×ˢ GoodY)) :=
        hS_fib.measurableSet.inter (MeasurableSet.univ.prod hGood_m)
      rw [← Measure.prod_swap (μ := volume) (ν := Measure.count),
        Measure.map_apply measurable_swap hSm,
        Measure.prod_apply (hSm.preimage measurable_swap)]
      have hslice : ∀ z : ℝ,
          Measure.count (Prod.mk z ⁻¹' (Prod.swap ⁻¹' (S_edge ∩ (univ ×ˢ GoodY)))) =
            GoodY.indicator (fun _ ↦ (M₁.ncard : ℝ≥0∞)) z := fun z ↦ by
        by_cases hzG : z ∈ GoodY
        · rw [Set.indicator_of_mem hzG]
          have hset : Prod.mk z ⁻¹' (Prod.swap ⁻¹' (S_edge ∩ (univ ×ˢ GoodY))) =
              (fibAt z : Set Sq) := by
            ext c'; simp [fibAt, hzG]
          rw [hset, Measure.count_apply_finset, (hfibAt_eq hzG).2]
        · rw [Set.indicator_of_notMem hzG]
          have hemp : Prod.mk z ⁻¹' (Prod.swap ⁻¹' (S_edge ∩ (univ ×ˢ GoodY))) = ∅ := by
            ext c'; simp [hzG]
          rw [hemp, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator hGood_m, setLIntegral_const]
      have hG_vol : volume GoodY = 1 := by
        have hsp := measure_inter_add_sdiff (μ := volume) (Ico (0 : ℝ) 1) hGood_m
        rw [inter_eq_right.mpr hGood_Ico, hGood_full, add_zero, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one] at hsp
        exact hsp
      rw [hG_vol, mul_one]
    have hmp_S_edge : MeasurePreserving (P.dissipativeEdgeMap α)
        ((Measure.count.prod volume).restrict S_edge)
        ((Measure.count.prod volume).restrict S_edge) := by
      refine ⟨measurable_dissipativeEdgeMap P α, Measure.ext fun U hUm ↦ ?_⟩
      rw [Measure.map_apply (measurable_dissipativeEdgeMap P α) hUm,
        Measure.restrict_apply ((measurable_dissipativeEdgeMap P α) hUm),
        Measure.restrict_apply hUm]
      have hlhs_g : (Measure.count.prod volume) (P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) =
          (Measure.count.prod volume)
            ((P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY)) :=
        (count_prod_inter_goodY_eq P (inter_subset_right.trans hS_fib.subset_Ico)
          hGood_m hGood_full).symm
      have hrhs_g : (Measure.count.prod volume) (U ∩ S_edge) =
          (Measure.count.prod volume) ((U ∩ S_edge) ∩ (univ ×ˢ GoodY)) :=
        (count_prod_inter_goodY_eq P (inter_subset_right.trans hS_fib.subset_Ico)
          hGood_m hGood_full).symm
      rw [hlhs_g, hrhs_g]
      have hm1 : MeasurableSet ((P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY)) :=
        (((measurable_dissipativeEdgeMap P α) hUm).inter hS_fib.measurableSet).inter
          (MeasurableSet.univ.prod hGood_m)
      have hm2 : MeasurableSet ((U ∩ S_edge) ∩ (univ ×ˢ GoodY)) :=
        (hUm.inter hS_fib.measurableSet).inter (MeasurableSet.univ.prod hGood_m)
      rw [← Measure.prod_swap (μ := volume) (ν := Measure.count),
        Measure.map_apply measurable_swap hm1, Measure.prod_apply (hm1.preimage measurable_swap),
        Measure.map_apply measurable_swap hm2, Measure.prod_apply (hm2.preimage measurable_swap)]
      let g_fn (w : ℝ) : ℝ≥0∞ :=
        Measure.count { c'' : Sq | (c'', w) ∈ (U ∩ S_edge) ∩ (univ ×ˢ GoodY) }
      have hg_m : Measurable g_fn :=
        measurable_measure_prodMk_left (hm2.preimage measurable_swap)
      have hslice_eq (z : ℝ) :
          Measure.count { c' : Sq |
            (c', z) ∈ (P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY) } =
          (Ico (0 : ℝ) 1).indicator (fun w ↦ g_fn (circleRot α w)) z := by
        by_cases hzG : z ∈ GoodY
        · rw [Set.indicator_of_mem (hGood_Ico hzG)]
          have hbij := hstep_maps_fib hzG
          let A₁ : Finset Sq :=
            (fibAt z).filter fun c' ↦ P.dissipativeEdgeMap α (c', z) ∈ U
          let A₂ : Finset Sq :=
            (fibAt (circleRot α z)).filter fun c'' ↦ (c'', circleRot α z) ∈ U
          have hs1 : { c' : Sq |
              (c', z) ∈ (P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY) } =
              (A₁ : Set Sq) := by
            ext c'; simp [A₁, fibAt, hzG, and_comm]
          have hs2 : { c'' : Sq |
              (c'', circleRot α z) ∈ (U ∩ S_edge) ∩ (univ ×ˢ GoodY) } =
              (A₂ : Set Sq) := by
            ext c''; simp [A₂, fibAt, hGood_fwd hzG, and_comm]
          dsimp only [g_fn]
          rw [hs1, hs2, Measure.count_apply_finset, Measure.count_apply_finset]
          congr 1
          have him : A₁.image (fun c' ↦ (P.dissipativeEdgeMap α (c', z)).1) = A₂ := by
            ext c''; simp only [A₁, A₂, Finset.mem_image, Finset.mem_filter]
            refine ⟨fun ⟨c', ⟨hc'F, hc'U⟩, hce⟩ ↦ ⟨hce ▸ hbij.mapsTo hc'F, ?_⟩,
              fun ⟨hc''F, hc''U⟩ ↦ ?_⟩
            · rw [← hce, ← dissipativeEdgeMap_snd_eq P α (c', z), Prod.eta]; exact hc'U
            · obtain ⟨c', hc'F, hce⟩ := hbij.surjOn hc''F
              dsimp only at hce
              refine ⟨c', ⟨hc'F, ?_⟩, hce⟩
              rwa [← Prod.eta (P.dissipativeEdgeMap α (c', z)), hce,
                dissipativeEdgeMap_snd_eq P α (c', z)]
          rw [← him, Finset.card_image_of_injOn
            (hbij.injOn.mono fun _ h ↦ (Finset.mem_filter.mp h).1)]
        · by_cases hzI : z ∈ Ico (0 : ℝ) 1
          · rw [Set.indicator_of_mem hzI]
            have hz_rot_not : circleRot α z ∉ GoodY := fun hr ↦
              hzG (circleRotInv_circleRot α hzI ▸ hGood_bwd hr)
            have he1 : { c' : Sq |
                (c', z) ∈ (P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY) } = ∅ := by
              ext c'; simp [hzG]
            have he2 : { c'' : Sq |
                (c'', circleRot α z) ∈ (U ∩ S_edge) ∩ (univ ×ˢ GoodY) } = ∅ := by
              ext c''; simp [hz_rot_not]
            dsimp only [g_fn]; rw [he1, he2]
          · rw [Set.indicator_of_notMem hzI]
            have he1 : { c' : Sq |
                (c', z) ∈ (P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY) } = ∅ := by
              ext c'; simp [hzG]
            rw [he1, measure_empty]
      have hslice_rhs (w : ℝ) :
          g_fn w = (Ico (0 : ℝ) 1).indicator g_fn w := by
        by_cases hwI : w ∈ Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem hwI]
        · rw [Set.indicator_of_notMem hwI]
          have hwG : w ∉ GoodY := fun h ↦ hwI (hGood_Ico h)
          dsimp only [g_fn]
          rw [show { c'' : Sq | (c'', w) ∈ (U ∩ S_edge) ∩ (univ ×ˢ GoodY) } = ∅
            from by ext; simp [hwG], measure_empty]
      calc ∫⁻ z, Measure.count (Prod.mk z ⁻¹'
              (Prod.swap ⁻¹' ((P.dissipativeEdgeMap α ⁻¹' U ∩ S_edge) ∩ (univ ×ˢ GoodY)))) ∂volume
          = ∫⁻ z, (Ico (0 : ℝ) 1).indicator (fun w ↦ g_fn (circleRot α w)) z ∂volume :=
            lintegral_congr hslice_eq
        _ = ∫⁻ z, g_fn (circleRot α z) ∂(volume.restrict (Ico 0 1)) :=
            lintegral_indicator measurableSet_Ico _
        _ = ∫⁻ w, g_fn w ∂(volume.restrict (Ico 0 1)) :=
            (measurePreserving_circleRot α).lintegral_comp hg_m
        _ = ∫⁻ w, (Ico (0 : ℝ) 1).indicator g_fn w ∂volume :=
            (lintegral_indicator measurableSet_Ico _).symm
        _ = ∫⁻ w, Measure.count (Prod.mk w ⁻¹'
              (Prod.swap ⁻¹' ((U ∩ S_edge) ∩ (univ ×ˢ GoodY)))) ∂volume :=
            lintegral_congr fun w ↦ (hslice_rhs w).symm
    have hmp_S_full : MeasurePreserving (P.dissipativeEdgeMap α)
        ((Measure.count.prod volume).restrict S_full)
        ((Measure.count.prod volume).restrict S_full) := by
      have hres_eq : (Measure.count.prod volume).restrict S_full =
          (Measure.count.prod volume).restrict S_edge :=
        Measure.restrict_congr_set hS_full_ae
      rwa [hres_eq]
    let R : Set P.SystemDomain :=
      { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_full }
    have hR_poly : P.IsExactSlopePolygonUnion α R :=
      isExactSlopePolygonUnion_backwardStep_preimage P α hS_full_fib
    have hR_m : MeasurableSet R := by
      rw [show R = flowCoord P α ⁻¹' (S_full ×ˢ univ) from by ext p; simp [R, flowCoord_def]]
      exact (hS_full_fib.measurableSet.prod MeasurableSet.univ).preimage
        (measurable_flowCoord P α)
    have hR_mp : ∀ t : ℝ, ∀ ht : 0 ≤ t,
        MeasurePreserving (P.dissipativeFlowDom α t ht)
          (P.phaseMeasure.restrict R) (P.phaseMeasure.restrict R) :=
      fun t ht ↦ measurePreserving_dissipativeFlowDom_backwardPreimage P hα0 ht
        hS_full_fib.measurableSet hS_full_fib.subset_Ico hmp_S_full
    have hR_sub_rec : R ≤ᵐ[P.phaseMeasure] P.recurrentSet α := by
      have hae := ae_mem_recurrentSet_of_flow_invariant_measurePreserving P hα0.le hR_m hR_mp
      rw [ae_restrict_iff' hR_m] at hae
      exact hae
    have hR_reg : IsRecurrentRegion P α R := by
      refine ⟨hR_m, hR_sub_rec, fun t ht ↦ ?_⟩
      let T := P.dissipativeFlowDom α t ht
      have hpre_eq : P.phaseMeasure (T ⁻¹' R ∩ R) = P.phaseMeasure R := by
        have h1 := (hR_mp t ht).measure_preimage hR_m.nullMeasurableSet
        rwa [Measure.restrict_apply (hR_m.preimage (measurable_dissipativeFlowDom P hα0.le ht)),
          Measure.restrict_apply hR_m, inter_self] at h1
      have := phaseMeasure_finite P
      have hsp := measure_inter_add_sdiff (μ := P.phaseMeasure) R
        (hR_m.preimage (measurable_dissipativeFlowDom P hα0.le ht))
      rw [inter_comm, hpre_eq] at hsp
      have hdiff0 : P.phaseMeasure (R \ T ⁻¹' R) = 0 :=
        (ENNReal.add_right_inj (measure_ne_top P.phaseMeasure R)).mp
          (hsp.trans (add_zero _).symm)
      rw [ae_iff, show { p | ¬ (p ∈ R → T p ∈ R) } = R \ T ⁻¹' R from by ext; simp]
      exact hdiff0
    have hR_area : P.phaseMeasure R = (M₁.ncard : ℝ≥0∞) := by
      rw [show R = flowCoord P α ⁻¹' (S_full ×ˢ univ) from by ext p; simp [R, flowCoord_def],
        (measurePreserving_flowCoord P hα0.le).measure_preimage
          (hS_full_fib.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_one, mul_one, ← count_prod_eq_restrict_Ico hS_full_fib.measurableSet
          hS_full_fib.subset_Ico, measure_congr hS_full_ae, hS_meas]
    obtain ⟨N_I, hNI_hit⟩ := origamiEdgeMap_uniform_hitting_time Dynamics.Origami.trivial
      Dynamics.Origami.isConnected_trivial hα0 hα () hab hI_st.subset_Ioo
    have hS_good_maps : MapsTo (P.dissipativeEdgeMap α)
        (S_edge ∩ (univ ×ˢ GoodY)) (S_edge ∩ (univ ×ˢ GoodY)) := by
      rintro ⟨c', z⟩ ⟨hc'S, _, hzG⟩
      have hc'F : c' ∈ fibAt z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'S⟩
      have hnext := (hstep_maps_fib hzG).mapsTo hc'F
      have hsnd_eq : (P.dissipativeEdgeMap α (c', z)).2 = circleRot α z :=
        dissipativeEdgeMap_snd_eq P α (c', z)
      refine ⟨?_, trivial, hsnd_eq ▸ hGood_fwd hzG⟩
      rw [← Prod.eta (P.dissipativeEdgeMap α (c', z)), hsnd_eq]
      exact (Finset.mem_filter.mp hnext).2
    refine ⟨S_full, R, N_I + k, GoodY, hS_full_fib, by rw [hJ_img]; exact subset_union_left,
      rfl, hR_poly, hR_reg, hR_area, hGood_m, hGood_Ico, hGood_full, hGood_fwd, hGood_bwd,
      fun c₀ y₀ hy₀G r hr ↦ ?_⟩
    rw [hS_full_good_eq]
    obtain ⟨m, _, hm_le, hhit⟩ := hNI_hit () y₀ (hGood_Ico hy₀G)
    have hm_rot : (circleRot α)^[m] y₀ ∈ Ioo a b := by
      rw [circleRot_iterate_eq_origamiEdgeMap_trivial]; exact hhit.2
    let q_m := (P.dissipativeEdgeMap α)^[m] (c₀, y₀)
    have hqm_snd : q_m.2 = (circleRot α)^[m] y₀ :=
      dissipativeEdgeMap_iterate_snd_eq P α m (c₀, y₀)
    have hmk_mem : (P.dissipativeEdgeMap α)^[m + k] (c₀, y₀) ∈ S_edge ∩ (univ ×ˢ GoodY) := by
      rw [add_comm m k, Function.iterate_add_apply]
      change (P.dissipativeEdgeMap α)^[k] (q_m.1, q_m.2) ∈ S_edge ∩ (univ ×ˢ GoodY)
      rw [dissipativeEdgeMap_iterate_eq_sheetMap hI_st q_m.1 (hqm_snd ▸ hm_rot)]
      have hc_M₁ : sheetMap P α k (Ioo a b) q_m.1 ∈ M₁ := ⟨q_m.1, rfl⟩
      have hy_J : (circleRot α)^[k] q_m.2 ∈ J :=
        hJ_img ▸ mem_image_of_mem _ (hqm_snd ▸ hm_rot)
      have hy_G : (circleRot α)^[k] q_m.2 ∈ GoodY := by
        rw [hqm_snd, ← Function.iterate_add_apply]
        exact hGood_fwd.iterate (k + m) hy₀G
      have hbase : (sheetMap P α k (Ioo a b) q_m.1, (circleRot α)^[k] q_m.2) ∈
          S_full ∩ (univ ×ˢ GoodY) := ⟨Or.inl ⟨hc_M₁, hy_J⟩, trivial, hy_G⟩
      exact hS_full_good_eq ▸ hbase
    rw [show r = (r - (m + k)) + (m + k) by omega, Function.iterate_add_apply]
    exact hS_good_maps.iterate (r - (m + k)) hmk_mem
  · right
    push Not at h_all
    obtain ⟨ℓ, hne_ℓ⟩ := h_all
    have hsub_ℓ : sheetMap P α (k_fn ℓ) (D ℓ) '' M₁ ⊆ M₁ := (hD_mapsTo_M₁ ℓ).image_subset
    have hssub : sheetMap P α (k_fn ℓ) (D ℓ) '' M₁ ⊂ M₁ :=
      ssubset_iff_subset_ne.mpr ⟨hsub_ℓ, hne_ℓ⟩
    have hncard_lt : (sheetMap P α (k_fn ℓ) (D ℓ) '' M₁).ncard < M₁.ncard :=
      Set.ncard_lt_ncard hssub hM₁_fin
    obtain ⟨I_star, hI_star_sub, hI_star_clear, hI_star_eq⟩ :=
      exists_kClear_subset hα (hP_stable ℓ)
    refine ⟨k + k_fn ℓ, I_star, by have := (hk_fn_bounds ℓ).1; omega,
      hI_star_sub.trans (hP_sub ℓ), hI_star_clear, ?_⟩
    rw [hI_star_eq, hP_range_eq ℓ]
    exact Nat.succ_le_of_lt hncard_lt

private lemma exists_generating_clear_interval {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) :
    ∃ (k : ℕ) (I : Set ℝ) (S_edge : Set (Sq × ℝ)) (R : Set P.SystemDomain)
      (N_abs : ℕ) (GoodY : Set ℝ),
      IsKClear P α k I ∧
      HasFiniteIntervalUnionFibers P S_edge ∧
      { c | c ∈ Set.range (sheetMap P α k I) } ×ˢ ((circleRot α)^[k] '' I) ⊆ S_edge ∧
      R = { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } ∧
      P.IsExactSlopePolygonUnion α R ∧
      IsRecurrentRegion P α R ∧
      P.phaseMeasure R = ((Set.range (sheetMap P α k I)).ncard : ℝ≥0∞) ∧
      MeasurableSet GoodY ∧ GoodY ⊆ Ico 0 1 ∧ volume (Ico 0 1 \ GoodY) = 0 ∧
      MapsTo (circleRot α) GoodY GoodY ∧ MapsTo (circleRotInv α) GoodY GoodY ∧
      (∀ c₀ : Sq, ∀ y₀ ∈ GoodY, ∀ r ≥ N_abs,
        (P.dissipativeEdgeMap α)^[r] (c₀, y₀) ∈ S_edge ∩ (univ ×ˢ GoodY)) := by
  have := Fintype.ofFinite Sq
  have hdesc : ∀ (m : ℕ) (k : ℕ) (I : Set ℝ), IsKClear P α k I →
      (Set.range (sheetMap P α k I)).ncard ≤ m →
      ∃ (k' : ℕ) (I' : Set ℝ) (S_edge : Set (Sq × ℝ)) (R : Set P.SystemDomain)
        (N_abs : ℕ) (GoodY : Set ℝ),
        IsKClear P α k' I' ∧
        HasFiniteIntervalUnionFibers P S_edge ∧
        { c | c ∈ Set.range (sheetMap P α k' I') } ×ˢ ((circleRot α)^[k'] '' I') ⊆ S_edge ∧
        R = { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } ∧
        P.IsExactSlopePolygonUnion α R ∧
        IsRecurrentRegion P α R ∧
        P.phaseMeasure R = ((Set.range (sheetMap P α k' I')).ncard : ℝ≥0∞) ∧
        MeasurableSet GoodY ∧ GoodY ⊆ Ico 0 1 ∧ volume (Ico 0 1 \ GoodY) = 0 ∧
        MapsTo (circleRot α) GoodY GoodY ∧ MapsTo (circleRotInv α) GoodY GoodY ∧
        (∀ c₀ : Sq, ∀ y₀ ∈ GoodY, ∀ r ≥ N_abs,
          (P.dissipativeEdgeMap α)^[r] (c₀, y₀) ∈ S_edge ∩ (univ ×ˢ GoodY)) := by
    intro m
    induction m with
    | zero =>
      intro k I _ hle
      have : Nonempty Sq := P.isConnected_origami.nonempty
      have hpos : 0 < (Set.range (sheetMap P α k I)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
      omega
    | succ m ih =>
      intro k I hclear hle
      rcases lem64 P hα0 hα hclear with
        ⟨S_edge, R, N_abs, GoodY, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ |
        ⟨k_star, I_star, _, _, hclear_star, hcard_star⟩
      · exact ⟨k, I, S_edge, R, N_abs, GoodY, hclear, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          h11, h12⟩
      · exact ih k_star I_star hclear_star (by omega)
  obtain ⟨n, hn1, _, _, _, _, hst, _⟩ :=
    exists_kStable_partition P α 1 (by norm_num : (0 : ℝ) < 1) Ioo_subset_Ico_self
  let i₀ : Fin n := ⟨0, hn1⟩
  obtain ⟨I₀, _, hI₀_clear, _⟩ := exists_kClear_subset hα (hst i₀)
  refine hdesc (Fintype.card Sq) 1 I₀ hI₀_clear ?_
  exact (Set.ncard_le_ncard (subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

private lemma extStepSet_exists_dissipativeEdgeMap_iterate {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    ∀ (i : ℕ) {y : ℝ}, y ∈ extStepSet P α i →
      ∃ y₀ ∈ P.barrierSet, ∃ r ≥ i,
        (P.dissipativeEdgeMap α)^[r] (P.jumpTargetSquare, y₀) = (P.jumpTargetSquare, y)
  | 0, y, hy => ⟨y, extStepSet_zero P α ▸ hy, 0, le_rfl, rfl⟩
  | i + 1, y, hy => by
    obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
    rcases mem_extStepSet_succ_iff.mp hy with ⟨_, hA | hB⟩
    · obtain ⟨⟨_, y'⟩, ⟨rfl, hy'⟩, h_ind⟩ := hA
      obtain ⟨y₀, hy₀, r₀, hr₀, heq₀⟩ :=
        extStepSet_exists_dissipativeEdgeMap_iterate P hα0 hα hne i hy'
      let q' : Sq × ℝ := (P.jumpTargetSquare, y')
      have hq'AB : q' ∈ edgeSetAB P := edgeSetA_subset_edgeSetAB P
        (mem_edgeSetA_iff.mpr ⟨rfl, extStepSet_subset_barrierSet P α i hy'⟩)
      have hret := hfwd q' (edgeSetAB_subset_Ico P hq'AB).2
      let m := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q'
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hpre : ∀ t ≤ d,
          (P.dissipativeEdgeMap α)^[t] q' = (origamiEdgeMap P.origami α)^[t] q' := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht (by omega)]
          refine dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α fun hBt ↦ ?_
          rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) t q'] at hBt
          have hle : m ≤ t + 1 := Nat.sInf_le ⟨Nat.succ_pos _, edgeSetB_subset_edgeSetAB P hBt⟩
          omega
      have hm_step : (P.dissipativeEdgeMap α)^[m] q' = (P.jumpTargetSquare, y) := by
        have hhit : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[d] q') =
            inducedAB P α q' := by
          rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) d q', ← hd,
            inducedAB_def]
        have hnotB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[d] q') ∉
            edgeSetB P := fun hBm ↦
          P.distinctVertEdge ((congrArg Prod.fst h_ind).symm.trans
            (mem_edgeSetB_iff.mp (hhit ▸ hBm)).1)
        rw [hd, Function.iterate_succ_apply', hpre d le_rfl,
          dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hnotB, hhit, h_ind]
      exact ⟨y₀, hy₀, m + r₀, by omega,
        by rw [Function.iterate_add_apply, heq₀]; exact hm_step⟩
    · obtain ⟨⟨_, y'⟩, ⟨rfl, hy'⟩, h_ind⟩ := hB
      obtain ⟨y₀, hy₀, r₀, hr₀, heq₀⟩ :=
        extStepSet_exists_dissipativeEdgeMap_iterate P hα0 hα hne i hy'
      let q' : Sq × ℝ := (P.jumpTargetSquare, y')
      have hq'AB : q' ∈ edgeSetAB P := edgeSetA_subset_edgeSetAB P
        (mem_edgeSetA_iff.mpr ⟨rfl, extStepSet_subset_barrierSet P α i hy'⟩)
      have hret := hfwd q' (edgeSetAB_subset_Ico P hq'AB).2
      let m := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q'
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hpre : ∀ t ≤ d,
          (P.dissipativeEdgeMap α)^[t] q' = (origamiEdgeMap P.origami α)^[t] q' := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht (by omega)]
          refine dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α fun hBt ↦ ?_
          rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) t q'] at hBt
          have hle : m ≤ t + 1 := Nat.sInf_le ⟨Nat.succ_pos _, edgeSetB_subset_edgeSetAB P hBt⟩
          omega
      have hm_step : (P.dissipativeEdgeMap α)^[m] q' = (P.jumpTargetSquare, y) := by
        have hhit : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[d] q') =
            inducedAB P α q' := by
          rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) d q', ← hd,
            inducedAB_def]
        have hinB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[d] q') ∈
            edgeSetB P := by
          rw [hhit, h_ind]
          exact mem_edgeSetB_iff.mpr ⟨rfl,
            (mem_edgeSetAB_iff.mp (h_ind ▸ (bijOn_inducedAB P hα0 hα hne).mapsTo hq'AB)).2⟩
        rw [hd, Function.iterate_succ_apply', hpre d le_rfl,
          dissipativeEdgeMap_eq_jump_of_mem P α hinB, hhit, h_ind]
      exact ⟨y₀, hy₀, m + r₀, by omega,
        by rw [Function.iterate_add_apply, heq₀]; exact hm_step⟩

private lemma infSkyscraper_inter_edgeSetA_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    infSkyscraper P α ∩ edgeSetA P = infEdgeA P α := by
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  refine Subset.antisymm (fun q ⟨hq_sky, hqA⟩ ↦ ?_) fun q hq ↦ ⟨?_, infEdgeA_subset_edgeSetA P α hq⟩
  · rw [infSkyscraper_def, mem_iUnion] at hq_sky
    obtain ⟨⟨n, k⟩, p, ⟨hp, hret⟩, rfl⟩ := hq_sky
    by_cases hk0 : k.1 = 0
    · simpa [hk0] using hp
    · exfalso
      exact (mem_returnLevelSet_iff.mp hret).2.2.2 k.1 (Nat.pos_of_ne_zero hk0) k.is_lt
        (edgeSetA_subset_edgeSetAB P hqA)
  · have hqAB := (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq
    have hret := hfwd q (edgeSetAB_subset_Ico P hqAB).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (by omega : firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≠ 0)
    rw [infSkyscraper_def, mem_iUnion]
    exact ⟨⟨m, 0⟩, q, ⟨hq, (Nat.succ_eq_add_one m ▸ hm) ▸
      mem_returnLevelSet_firstReturnTime hqAB ⟨_, hret.1, hret.2.2⟩⟩, rfl⟩

/-- **Theorem 7 (`paper-ids-bcy.tex:3827–3840`, `4128–4153`)**: for any dissipative polysquare
system `P` with nonempty `openBarrierSet` and any positive irrational slope `α`, the iterative
extension process terminates in finitely many steps (`∃ N, extStepSet P α N =ᵐ ...`),
and both `P.recurrentSet α` and `P.transientSet α` are finite unions of slope-`α` polygons. -/
theorem thm7 {Sq : Type*} [Finite Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    (P.recurrentSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extInfSet P α)) ∧
    (P.transientSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α (edgeSetB P) ∪
        ⋃ i : ℕ, firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ
          (extStepSet P α i \ extStepSet P α (i + 1)))) ∧
    (∃ N : ℕ, extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)) ∧
    P.IsSlopePolygonUnion α (P.recurrentSet α) ∧
    P.IsSlopePolygonUnion α (P.transientSet α) := by
  obtain ⟨_, _, S_edge, R, N_abs, GoodY, _, hS_fib, _, rfl, _, hR_reg, _,
    hGood_m, hGood_Ico, hGood_full, _, hGood_bwd, habs⟩ :=
    exists_generating_clear_interval P hα0 hα
  obtain ⟨hrec_ae, htr_ae, hpoly_of_fin⟩ := thm4 P hα0 hα hne
  have hS_diff_sky : (Measure.count.prod volume) (S_edge \ infSkyscraper P α) = 0 := by
    have hR_sub_S : P.phaseMeasure
        ({ p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } \
          infStrip P α) = 0 := by
      have hinf_ae : P.recurrentSet α =ᵐ[P.phaseMeasure] infStrip P α := by
        rw [infStrip_def, infEdgeA_def]; exact hrec_ae
      have hle : ∀ᵐ p ∂P.phaseMeasure,
          origamiBackwardStep P.origami α p.1 ∈ S_edge → p ∈ infStrip P α := by
        filter_upwards [hR_reg.2.1, hinf_ae] with p hp hEq hS
        exact hEq.mp (hp hS)
      rwa [ae_iff, show { p : P.SystemDomain |
          ¬ (origamiBackwardStep P.origami α p.1 ∈ S_edge → p ∈ infStrip P α) } =
          { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } \
            infStrip P α from by ext; simp] at hle
    have hpre_eq : { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } \
        infStrip P α = flowCoord P α ⁻¹' ((S_edge \ infSkyscraper P α) ×ˢ univ) := by
      ext p
      rw [Set.mem_sdiff, infStrip_eq_preimage_infSkyscraper P hα0 hα hne, mem_preimage,
        mem_preimage, flowCoord_def]
      simp
    have hm_diff : MeasurableSet (S_edge \ infSkyscraper P α) :=
      hS_fib.measurableSet.diff (measurableSet_infSkyscraper P hα0 hα hne)
    rw [hpre_eq, (measurePreserving_flowCoord P hα0.le).measure_preimage
        (hm_diff.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one, mul_one, ← count_prod_eq_restrict_Ico hm_diff
        (sdiff_subset.trans hS_fib.subset_Ico)] at hR_sub_S
    exact hR_sub_S
  have hNA_null : volume (Prod.mk P.jumpTargetSquare ⁻¹' (S_edge \ infSkyscraper P α)) = 0 := by
    rw [← count_prod_singleton_prod P P.jumpTargetSquare]
    exact measure_mono_null (fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ by subst hc; exact hy) hS_diff_sky
  have hN_diff_null : volume (extStepSet P α N_abs \ extStepSet P α (N_abs + 1)) = 0 := by
    refine measure_mono_null (fun y ⟨hyN, hy_not⟩ ↦ ?_)
      (measure_union_null hGood_full hNA_null)
    have hy_bar : y ∈ P.barrierSet := extStepSet_subset_barrierSet P α N_abs hyN
    have hy_Ico : y ∈ Ico 0 1 := P.barrierFiniteUnion.subset_Ico hy_bar
    by_cases hyG : y ∈ GoodY
    · refine Or.inr ?_
      obtain ⟨y₀, hy₀_bar, r, hr_ge, heq_r⟩ :=
        extStepSet_exists_dissipativeEdgeMap_iterate P hα0 hα hne N_abs hyN
      have hy₀_Ico : y₀ ∈ Ico 0 1 := P.barrierFiniteUnion.subset_Ico hy₀_bar
      have hy_rot : (circleRot α)^[r] y₀ = y := by
        rw [← dissipativeEdgeMap_iterate_snd_eq P α r (P.jumpTargetSquare, y₀), heq_r]
      have hy₀G : y₀ ∈ GoodY := by
        rw [← circleRotInv_iterate_circleRot_iterate α r hy₀_Ico, hy_rot]
        exact hGood_bwd.iterate r hyG
      have hmem_S : (P.jumpTargetSquare, y) ∈ S_edge :=
        (heq_r ▸ habs P.jumpTargetSquare y₀ hy₀G r hr_ge).1
      refine ⟨hmem_S, fun hmem_sky ↦ hy_not ?_⟩
      have hmem_inf : (P.jumpTargetSquare, y) ∈ infEdgeA P α := by
        rw [← infSkyscraper_inter_edgeSetA_eq P hα0 hα hne]
        exact ⟨hmem_sky, mem_edgeSetA_iff.mpr ⟨rfl, hy_bar⟩⟩
      exact extInfSet_subset_extStepSet P α (N_abs + 1)
        (by simpa [infEdgeA_def] using hmem_inf)
    · exact Or.inl ⟨hy_Ico, hyG⟩
  have hstab : extStepSet P α N_abs =ᵐ[volume] extStepSet P α (N_abs + 1) :=
    measure_symmDiff_eq_zero_iff.mp (by
      rwa [show symmDiff (extStepSet P α N_abs) (extStepSet P α (N_abs + 1)) =
          extStepSet P α N_abs \ extStepSet P α (N_abs + 1) from by
        ext y; simp only [mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim id fun h2 ↦
          (h2.2 (extStepSet_succ_subset P α N_abs h2.1)).elim, Or.inl⟩])
  exact ⟨hrec_ae, htr_ae, ⟨N_abs, hstab⟩, hpoly_of_fin ⟨N_abs, hstab⟩⟩

/-- Integer area bounds for `P.recurrentSet α` (`paper-ids-bcy.tex:3084–3086`): for any dissipative
polysquare system `P` with nonempty `openBarrierSet` and positive irrational slope `α`,
`P.phaseMeasure (P.recurrentSet α)` is an integer `m` satisfying `1 ≤ m < Fintype.card Sq`. -/
theorem recurrentSet_phaseMeasure_card_bounds {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧ m < Fintype.card Sq ∧
      P.phaseMeasure (P.recurrentSet α) = (m : ℝ≥0∞) := by
  obtain ⟨k, I, S_edge, R, N_abs, GoodY, _, hS_fib, _, rfl, _, hR_reg, hR_area,
    hGood_m, _, hGood_full, _, hGood_bwd, habs⟩ :=
    exists_generating_clear_interval P hα0 hα
  obtain ⟨hrec_ae, htr_ae, _, _⟩ := thm7 P hα0 hα hne
  let m : ℕ := (Set.range (sheetMap P α k I)).ncard
  have hsky_sub_S : (Measure.count.prod volume) (infSkyscraper P α \ S_edge) = 0 := by
    have hbad_null :
        (Measure.count.prod volume) ((univ : Set Sq) ×ˢ (Ico 0 1 \ GoodY)) = 0 := by
      rw [Measure.prod_prod, hGood_full, mul_zero]
    refine measure_mono_null (fun ⟨c, z⟩ ⟨hsky, hnotS⟩ ↦ ?_) hbad_null
    have hz_Ico : z ∈ Ico 0 1 := (infSkyscraper_subset_Ico P α hsky).2
    refine ⟨trivial, hz_Ico, fun hzG ↦ hnotS ?_⟩
    rw [infSkyscraper_def, mem_iUnion] at hsky
    obtain ⟨⟨n, d⟩, p, ⟨hp_inf, hret⟩, heq_p⟩ := hsky
    have hp_eq : p = (P.jumpTargetSquare, p.2) := by
      rw [infEdgeA_def] at hp_inf
      exact Prod.ext hp_inf.1 rfl
    have hy_inf : p.2 ∈ extInfSet P α := by
      rw [infEdgeA_def] at hp_inf
      exact hp_inf.2
    have hy_N : p.2 ∈ extStepSet P α N_abs := extInfSet_subset_extStepSet P α N_abs hy_inf
    obtain ⟨y₀, hy₀_bar, r₀, hr₀_ge, heq₀⟩ :=
      extStepSet_exists_dissipativeEdgeMap_iterate P hα0 hα hne N_abs hy_N
    have hy₀_Ico : y₀ ∈ Ico 0 1 := P.barrierFiniteUnion.subset_Ico hy₀_bar
    have hpre_d : ∀ j ≤ d.1,
        (P.dissipativeEdgeMap α)^[j] p = (origamiEdgeMap P.origami α)^[j] p := by
      intro j hj; induction j with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj (by omega)]
        refine dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α fun hBm ↦ ?_
        rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) j p] at hBm
        exact (mem_returnLevelSet_iff.mp hret).2.2.2 (j + 1) (Nat.succ_pos j)
          (lt_of_le_of_lt hj d.is_lt) (edgeSetB_subset_edgeSetAB P hBm)
    have hcz_eq : (P.dissipativeEdgeMap α)^[d.1 + r₀] (P.jumpTargetSquare, y₀) = (c, z) := by
      rw [Function.iterate_add_apply, heq₀, ← hp_eq, hpre_d d.1 le_rfl, heq_p]
    have hy₀_rot : (circleRot α)^[d.1 + r₀] y₀ = z := by
      rw [← dissipativeEdgeMap_iterate_snd_eq P α (d.1 + r₀) (P.jumpTargetSquare, y₀), hcz_eq]
    have hy₀G : y₀ ∈ GoodY := by
      rw [← circleRotInv_iterate_circleRot_iterate α (d.1 + r₀) hy₀_Ico, hy₀_rot]
      exact hGood_bwd.iterate (d.1 + r₀) hzG
    exact (hcz_eq ▸ habs P.jumpTargetSquare y₀ hy₀G (d.1 + r₀) (by omega)).1
  have hinf_sub_R : P.phaseMeasure
      (infStrip P α \ { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge }) =
      0 := by
    have hpre_eq :
        infStrip P α \ { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_edge } =
        flowCoord P α ⁻¹' ((infSkyscraper P α \ S_edge) ×ˢ univ) := by
      ext p
      rw [Set.mem_sdiff, infStrip_eq_preimage_infSkyscraper P hα0 hα hne, mem_preimage,
        mem_preimage, flowCoord_def]
      simp
    have hm_diff : MeasurableSet (infSkyscraper P α \ S_edge) :=
      (measurableSet_infSkyscraper P hα0 hα hne).diff hS_fib.measurableSet
    rw [hpre_eq, (measurePreserving_flowCoord P hα0.le).measure_preimage
        (hm_diff.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one, mul_one, ← count_prod_eq_restrict_Ico hm_diff
        (fun _ h ↦ ⟨trivial, (infSkyscraper_subset_Ico P α h.1).2⟩)]
    exact hsky_sub_S
  have hm_rec : P.phaseMeasure (P.recurrentSet α) = (m : ℝ≥0∞) := by
    have hinf_ae : P.recurrentSet α =ᵐ[P.phaseMeasure] infStrip P α := by
      rw [infStrip_def, infEdgeA_def]; exact hrec_ae
    have hle1 : P.phaseMeasure (P.recurrentSet α) ≤ (m : ℝ≥0∞) := by
      rw [measure_congr hinf_ae, ← hR_area]
      have hsp := measure_inter_add_sdiff (μ := P.phaseMeasure) (infStrip P α) hR_reg.1
      rw [hinf_sub_R, add_zero] at hsp
      rw [← hsp]
      exact measure_mono inter_subset_right
    have hle2 : (m : ℝ≥0∞) ≤ P.phaseMeasure (P.recurrentSet α) := by
      rw [← hR_area]
      exact measure_mono_ae hR_reg.2.1
    exact le_antisymm hle1 hle2
  have hm_ge1 : 1 ≤ m := by
    have : Nonempty Sq := P.isConnected_origami.nonempty
    exact (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  have hm_lt : m < Fintype.card Sq := by
    have htot : P.phaseMeasure univ = Fintype.card Sq := by
      rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
        Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
        mul_one, mul_one]
    have h1_le_tr : (1 : ℝ≥0∞) ≤ P.phaseMeasure (P.transientSet α) :=
      (one_le_phaseMeasure_firstReturnStrip_edgeSetB P hα0 hα hne).trans
        ((measure_mono subset_union_left).trans_eq (measure_congr htr_ae).symm)
    have hsum : P.phaseMeasure (P.recurrentSet α) + P.phaseMeasure (P.transientSet α) =
        Fintype.card Sq := by
      rw [DissipativeSystem.recurrentSet_def, add_comm,
        measure_add_measure_compl (measurableSet_of_isOpen_systemDomain (P.transientSet_isOpen α)),
        htot]
    have hle : (m : ℝ≥0∞) + 1 ≤ Fintype.card Sq := by
      rw [← hm_rec, ← hsum]
      exact add_le_add le_rfl h1_le_tr
    have hle_nat : m + 1 ≤ Fintype.card Sq := by exact_mod_cast hle
    omega
  exact ⟨m, hm_ge1, hm_lt, hm_rec⟩

end Lemma64AndTheorem7

end Papers.arxiv_2404_00078
