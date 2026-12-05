module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v1), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.Cases

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shared Worked-Example Helpers and Example 1 (`arXiv:2405.11818v1`)

Finite-alphabet rate-distortion helper lemmas (shared with Examples 2 and 3) together with
Example 1 (`\label{exp:results.properties.omos}`, Section III-B) from Jiakun Liu, H. Vincent Poor,
Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources Under
Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v1`).

## Main declarations

- Shared helpers: `log_two_pos`, `negMulLog_half_add_half`, `measurable_of_finite_domain`,
  `pmf_sum_toReal_eq_one`, `pmf_toMeasure_real_set`, `pmf_map_snd_apply`,
  `optRD_le_of_channel`, `exists_channel_of_optRD_lt_top`, `channelMutualInfo_const`,
  `exists_const_channel_of_optRD_eq_zero`, `bitCondEntropyRV_eq_ofReal_condEntropyRVReal`,
  `bitEntropyRV_fin2_uniform`, `measure_eq_of_diff_subset_singleton`,
  `bitCondMutualInfoRV_sideInfoJointPMF_eq`.
- Example 1: `hammingDist`, `ex1PMF`, `ex1Subsource`,
  `ex1Dist`, `ex1OptDistLevel`, `ex1EqualDistLevel`, `ex1OptChannel`, `ex1_marginalS`,
  `ex1_subsourceProb`, `ex1_marginalX_toReal`, `ex1_activeCriteria`,
  `ex1_classicalRD_eq_sInf_optRD`, `ex1_classicalRD_eq`, `ex1_optRD_at_optDistLevel`,
  `ex1_optRD_unique_minimizer`, `ex1_classicalRD_lt_optRD_equal`, `ex1_classicalRD_two_fifths`.

## Source correspondence & errata

Formalizes Example 1 in Section III-B. Source discrepancies: None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section SharedHelpers

/-- Positivity of $\log 2$. -/
lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

/-- Binary entropy identity at $p = 1/2$: $\mathrm{negMulLog}(1/2) + \mathrm{negMulLog}(1/2) =
\log 2$. -/
lemma negMulLog_half_add_half :
    Real.negMulLog (2⁻¹ : ℝ) + Real.negMulLog (2⁻¹ : ℝ) = Real.log 2 := by
  have h := Real.binEntropy_two_inv
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at h; norm_num at h ⊢; exact h

/-- Every map from a finite discrete measurable space is measurable. -/
lemma measurable_of_finite_domain {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := fun s _ ↦ (s.preimage f).toFinite.measurableSet

/-- Real-valued probabilities of a `PMF` on a finite type sum to `1`. -/
lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), (tsum_fintype p).symm.trans p.tsum_coe,
    ENNReal.toReal_one]

/-- Finite-type evaluation of `p.toMeasure.real A` as a sum of point indicators. -/
lemma pmf_toMeasure_real_set {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = ∑ a : α, A.indicator (fun a ↦ (p a).toReal) a := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, p.apply_ne_top]]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

private lemma pmf_map_fst_apply {α β : Type*} [Finite α] [Fintype β]
    (p : PMF (α × β)) (a : α) : p.map Prod.fst a = ∑ b : β, p (a, b) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a
    (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Second marginal of a finite-alphabet joint `PMF`. -/
lemma pmf_map_snd_apply {α β : Type*} [Fintype α] [Finite β]
    (p : PMF (α × β)) (b : β) : p.map Prod.snd b = ∑ a : α, p (a, b) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma negMulLog_add_eq_binEntropy {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.negMulLog u + Real.negMulLog v =
      Real.negMulLog (u + v) + (u + v) * Real.binEntropy (u / (u + v)) := by
  rcases hu.eq_or_lt with rfl | hu_pos; · simp
  rcases hv.eq_or_lt with rfl | hv_pos; · simp [div_self hu_pos.ne']
  have hs : 0 < u + v := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - u / (u + v) = v / (u + v) by field_simp [hs.ne']; ring]
  simp only [Real.negMulLog_def]
  rw [Real.log_div hu_pos.ne' hs.ne', Real.log_div hv_pos.ne' hs.ne']; field_simp [hs.ne']; ring

private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) :
    μ = ν := by
  classical
  ext A _
  let sA : Finset α := A.toFinite.toFinset
  have hA : A = ⋃ a ∈ sA, ({a} : Set α) := by ext a; simp [sA]
  rw [hA, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

/-- Upper bound on `optRD pSX.toMeasure` from any feasible discrete test channel `W`. -/
lemma optRD_le_of_channel {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    [Fintype Λ] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    {pSX : PMF (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {W : DiscreteChannel X Xhat} (hfeas : IsFeasibleChannel pSX d S_sub D W) :
    optRD pSX.toMeasure d S_sub D ≤ ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W) := by
  rw [optRD_toMeasure_eq_sideInfoRD, sideInfoRD_def]; exact sInf_le ⟨W, hfeas, rfl⟩

/-- Attainment of `optRD pSX.toMeasure` by an optimal feasible test channel when finite. -/
lemma exists_channel_of_optRD_lt_top {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    [Fintype Λ] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (hlt : optRD pSX.toMeasure d S_sub D < ⊤) :
    ∃ W : DiscreteChannel X Xhat, IsFeasibleChannel pSX d S_sub D W ∧
      optRD pSX.toMeasure d S_sub D = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W) := by
  rw [optRD_toMeasure_eq_sideInfoRD] at hlt ⊢
  refine exists_channel_sideInfoRD_eq pSX (shiftedDistortion d S_sub D) D ?_
  by_contra hemp; push Not at hemp
  have hset : {r : ℝ≥0∞ | ∃ W : DiscreteChannel X Xhat,
      (∀ l : Λ, sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) ≤ D l) ∧
      r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨W, hW, _⟩ ↦
      let ⟨l, hl⟩ := hemp W; not_lt_of_ge (hW l) hl
  rw [sideInfoRD_def, hset, sInf_empty] at hlt; exact lt_irrefl ⊤ hlt

/-- A constant test channel has zero mutual information. -/
lemma channelMutualInfo_const {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (pX : PMF X) (q : PMF Xhat) : channelMutualInfo pX (fun _ ↦ q) = 0 := by
  rw [channelMutualInfo_def, show channelOutputPMF pX (fun _ ↦ q) = q by
    rw [channelOutputPMF_def, PMF.bind_const],
    ← Finset.sum_mul, pmf_sum_toReal_eq_one pX, one_mul, sub_self, zero_div]

/-- When `optRD pSX.toMeasure = 0` and `pSX.map Prod.snd` has full support, a constant channel
is feasible. -/
lemma exists_const_channel_of_optRD_eq_zero {S X Xhat Λ : Type*} [Fintype S] [Fintype X]
    [Fintype Xhat] [Fintype Λ] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    {pSX : PMF (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    (hpX : ∀ x : X, pSX.map Prod.snd x ≠ 0) (hzero : optRD pSX.toMeasure d S_sub D = 0) :
    ∃ q : PMF Xhat, IsFeasibleChannel pSX d S_sub D (fun _ ↦ q) := by
  obtain ⟨W, hW_feas, hW_eq⟩ := exists_channel_of_optRD_lt_top pSX d S_sub D
    (by rw [hzero]; exact ENNReal.zero_lt_top)
  rw [hzero] at hW_eq
  have hmi0 : channelMutualInfo (pSX.map Prod.snd) W = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hW_eq.symm) (channelMutualInfo_nonneg _ _)
  have hprod := bitMutualInfo_eq_zero_iff.mp
    (show bitMutualInfo (channelJointPMF (pSX.map Prod.snd) W).toMeasure = 0 by
      rw [bitMutualInfo_channelJointPMF, hmi0, ENNReal.ofReal_zero])
  rw [show (channelJointPMF (pSX.map Prod.snd) W).toMeasure.fst = (pSX.map Prod.snd).toMeasure by
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF],
    show (channelJointPMF (pSX.map Prod.snd) W).toMeasure.snd =
      (channelOutputPMF (pSX.map Prod.snd) W).toMeasure by
      rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]] at hprod
  refine ⟨channelOutputPMF (pSX.map Prod.snd) W, ?_⟩
  have hW_eq_q : W = fun _ ↦ channelOutputPMF (pSX.map Prod.snd) W := by
    funext x; ext xhat
    have hsing := congrArg (fun μ : Measure (X × Xhat) ↦ μ {(x, xhat)}) hprod
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hsing
    exact (ENNReal.mul_right_inj (hpX x) ((pSX.map Prod.snd).apply_ne_top x)).mp hsing
  rwa [← hW_eq_q]

/-- Evaluation of `bitCondEntropyRV` in terms of `condEntropyRVReal / log 2`. -/
lemma bitCondEntropyRV_eq_ofReal_condEntropyRVReal {Ω Z Y : Type*}
    [MeasurableSpace Ω] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Z_rv : Ω → Z} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z_rv) (hY : Measurable Y_rv) :
    bitCondEntropyRV Z_rv Y_rv P = ENNReal.ofReal (condEntropyRVReal Z_rv Y_rv P / Real.log 2) := by
  have hreal := congrArg ENNReal.toReal (bitMutualInfoRV_add_bitCondEntropyRV_eq hZ hY (P := P))
  have hce_fin : bitCondEntropyRV Z_rv Y_rv P ≠ ⊤ := bitCondEntropyRV_ne_top Z_rv hY
  rw [ENNReal.toReal_add (bitMutualInfoRV_ne_top_of_fintype _ _ _) hce_fin,
    toReal_bitMutualInfoRV_eq_sub hZ.aemeasurable hY.aemeasurable, toReal_bitEntropyRV] at hreal
  rw [← show (bitCondEntropyRV Z_rv Y_rv P).toReal = condEntropyRVReal Z_rv Y_rv P / Real.log 2 by
    linarith [sub_div (shannonEntropyRVReal Z_rv P) (condEntropyRVReal Z_rv Y_rv P) (Real.log 2)],
    ENNReal.ofReal_toReal hce_fin]

/-- A uniform binary random variable has bit-entropy `1`. -/
lemma bitEntropyRV_fin2_uniform {Ω : Type*} [MeasurableSpace Ω]
    {Z_rv : Ω → Fin 2} {P : Measure Ω} (hZ : Measurable Z_rv)
    (h0 : P.real (Z_rv ⁻¹' {0}) = 1 / 2) (h1 : P.real (Z_rv ⁻¹' {1}) = 1 / 2) :
    bitEntropyRV Z_rv P = 1 := by
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two,
    Measure.real, Measure.map_apply hZ (measurableSet_singleton 0),
    Measure.real, Measure.map_apply hZ (measurableSet_singleton 1)]
  change ENNReal.ofReal ((Real.negMulLog (P.real (Z_rv ⁻¹' {0})) +
    Real.negMulLog (P.real (Z_rv ⁻¹' {1}))) / Real.log 2) = 1
  rw [h0, h1, one_div, negMulLog_half_add_half, div_self log_two_pos.ne', ENNReal.ofReal_one]

/-- Two real Borel sets whose symmetric difference is finite-null have equal measure under any
atomless measure. -/
lemma measure_eq_of_diff_subset_singleton {μ : Measure ℝ} [NullSingletonClass μ]
    {s t : Set ℝ} {a b : ℝ} (hs : s \ t ⊆ {a}) (ht : t \ s ⊆ {b}) : μ s = μ t := by
  classical
  have hle : ∀ (u v : Set ℝ) (c : ℝ), u \ v ⊆ {c} → μ u ≤ μ v := fun u v c h ↦
    ((measure_mono fun x hx ↦ if hv : x ∈ v then Or.inl hv else Or.inr (h ⟨hx, hv⟩)).trans
      (measure_union_le _ _)).trans_eq (by simp)
  exact le_antisymm (hle s t a hs) (hle t s b ht)

/-- Evaluation of `bitCondMutualInfoRV` on `sideInfoJointPMF pSX W` as a weighted sum over
`activeLabels` of per-label `channelMutualInfo`. -/
lemma bitCondMutualInfoRV_sideInfoJointPMF_eq {S X Xhat U : Type*}
    [Fintype S] [Fintype X] [Fintype Xhat] [Fintype U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (cls : X → U) :
    bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
        (fun t ↦ cls t.2.1) (sideInfoJointPMF pSX W).toMeasure =
      ∑ u ∈ activeLabels pSX.toMeasure cls,
        ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
          ENNReal.ofReal (channelMutualInfo ((condLabelPMF pSX cls u).map Prod.snd) W) := by
  classical
  have hmarg : (sideInfoJointPMF pSX W).toMeasure.map (fun t : S × X × Xhat ↦ (t.1, t.2.1)) =
      pSX.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_fst.prodMk measurable_snd.fst),
      map_fst_snd_sideInfoJointPMF]
  have hmass : ∀ u : U,
      (sideInfoJointPMF pSX W).toMeasure ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
        ENNReal.ofReal (labelProb pSX.toMeasure cls u) := fun u ↦ by
    have hEu : MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) :=
      ((cls ∘ Prod.snd) ⁻¹' {u}).toFinite.measurableSet
    have h1 := Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) hEu
      (μ := (sideInfoJointPMF pSX W).toMeasure)
    change (sideInfoJointPMF pSX W).toMeasure.map _ _ =
      (sideInfoJointPMF pSX W).toMeasure ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) at h1
    rw [hmarg] at h1
    rw [← h1, labelProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsub :
      (∑ u : U, (sideInfoJointPMF pSX W).toMeasure ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) *
        bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
          ((sideInfoJointPMF pSX W).toMeasure[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}])) =
      ∑ u ∈ activeLabels pSX.toMeasure cls,
        (sideInfoJointPMF pSX W).toMeasure ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) *
          bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
            ((sideInfoJointPMF pSX W).toMeasure[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    have hp0 : labelProb pSX.toMeasure cls u = 0 :=
      le_antisymm (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _)
    rw [hmass u, hp0, ENNReal.ofReal_zero, zero_mul]
  rw [bitCondMutualInfoRV_def, hsub]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_pos : 0 < labelProb pSX.toMeasure cls u := (mem_activeLabels_iff _ _ _).mp hu
  have hEu_T : MeasurableSet ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) :=
    ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}).toFinite.measurableSet
  have hmap_eq :
      ((sideInfoJointPMF pSX W).toMeasure[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]).map
          Prod.snd =
        (channelJointPMF ((condLabelPMF pSX cls u).map Prod.snd) W).toMeasure := by
    refine measure_eq_of_singleton fun ⟨x, xhat⟩ ↦ ?_
    rw [Measure.map_apply measurable_snd (measurableSet_singleton _), cond_apply hEu_T,
      hmass u, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      channelJointPMF_apply, pmf_map_snd_apply]
    by_cases hx : cls x = u
    · have hmem_num : (sideInfoJointPMF pSX W).toMeasure
          ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.snd ⁻¹' {(x, xhat)}) =
          (∑ s : S, pSX (s, x)) * W x xhat := by
        rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single x
            (fun x' _ hne ↦ Finset.sum_eq_zero fun xhat' _ ↦ by simp [hne])
            (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
          Finset.sum_eq_single xhat
            (fun xhat' _ hne ↦ by simp [hne])
            (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
        simp [hx, sideInfoJointPMF_apply]
      have hcond_sum : (∑ s : S, condLabelPMF pSX cls u (s, x)) =
          (ENNReal.ofReal (labelProb pSX.toMeasure cls u))⁻¹ * ∑ s : S, pSX (s, x) := by
        simp_rw [condLabelPMF_apply_eq_div pSX cls hu_pos _ hx, div_eq_mul_inv, mul_comm,
          ← Finset.mul_sum]
      rw [hmem_num, hcond_sum, mul_assoc]
    · have hemp :
          (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.snd ⁻¹' {(x, xhat)} = ∅ := by
        ext ⟨s, x', xhat'⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hx' : x' = x := congrArg Prod.fst h2
        exact hx (hx' ▸ h1)
      have hzero : (∑ s : S, condLabelPMF pSX cls u (s, x)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ condLabelPMF_apply_of_ne pSX cls hu_pos hx
      rw [hemp, measure_empty, mul_zero, hzero, zero_mul]
  rw [hmass u, bitMutualInfoRV_def,
    show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl,
    hmap_eq, bitMutualInfo_channelJointPMF]

end SharedHelpers

section Example1

/-- Hamming distortion measure $d(x, \hat{x}) = \mathbf{1}_{x \ne \hat{x}}$. -/
@[expose] def hammingDist {α : Type*} [DecidableEq α] (x xhat : α) : ℝ :=
  if x = xhat then 0 else 1

/-- Definitional unfolding of `hammingDist`. -/
lemma hammingDist_def {α : Type*} [DecidableEq α] (x xhat : α) :
    hammingDist x xhat = if x = xhat then 0 else 1 := rfl

/-- Hamming distortion vanishes on equal symbols. -/
@[simp] lemma hammingDist_self {α : Type*} [DecidableEq α] (x : α) : hammingDist x x = 0 := by
  simp [hammingDist]

/-- Hamming distortion equals `1` on distinct symbols. -/
@[simp] lemma hammingDist_of_ne {α : Type*} [DecidableEq α] {x xhat : α} (h : x ≠ xhat) :
    hammingDist x xhat = 1 := by simp [hammingDist, h]

/-- Hamming distortion is non-negative. -/
lemma hammingDist_nonneg {α : Type*} [DecidableEq α] (x xhat : α) : 0 ≤ hammingDist x xhat := by
  dsimp only [hammingDist]; split_ifs <;> norm_num

/-- Binary source PMF: $P(0, 0) = 0.1$, $P(0, 1) = 0.4$, $P(1, 0) = 0.3$, $P(1, 1) = 0.2$. -/
def ex1PMF : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun p : Fin 2 × Fin 2 ↦ ENNReal.ofReal
    (if p.1 = 0 then (if p.2 = 0 then 1 / 10 else 4 / 10)
      else (if p.2 = 0 then 3 / 10 else 2 / 10))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    norm_num)

/-- Singleton subsource family $\mathcal{S}_0 = \{0\}$, $\mathcal{S}_1 = \{1\}$ for `ex1PMF`. -/
@[expose] def ex1Subsource : Fin 2 → Set (Fin 2) := fun l ↦ {l}

/-- Subsource-independent Hamming distortion family $d_0 = d_1 = d$ for `ex1PMF`. -/
@[expose] def ex1Dist : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ ↦ hammingDist

/-- Non-negativity of `ex1Dist`. -/
lemma ex1Dist_nonneg (l x xhat : Fin 2) : 0 ≤ ex1Dist l x xhat := hammingDist_nonneg x xhat

/-- Optimal distortion allocation $D^*(0) = 3/16$, $D^*(1) = 5/16$ minimizing $R^*(D)$ on
$\Pr[S = 0] D(0) + \Pr[S = 1] D(1) = 1/4$ for `ex1PMF`. -/
@[expose] def ex1OptDistLevel : Fin 2 → ℝ := fun l ↦ if l = 0 then 3 / 16 else 5 / 16

/-- Equal-distortion threshold $D(0) = D(1) = 1/4$ for `ex1PMF`. -/
@[expose] def ex1EqualDistLevel : Fin 2 → ℝ := fun _ ↦ 1 / 4

/-- Optimal test channel for `ex1PMF` at $\delta = 1/4$:
$W^*(0, 0) = 9/16$, $W^*(0, 1) = 7/16$, $W^*(1, 0) = 1/8$, $W^*(1, 1) = 7/8$. -/
def ex1OptChannel : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
  PMF.ofFintype (fun xhat : Fin 2 ↦ ENNReal.ofReal
    (if x = 0 then (if xhat = 0 then 9 / 16 else 7 / 16)
      else (if xhat = 0 then 1 / 8 else 7 / 8))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num)

private lemma ex1PMF_toReal (s x : Fin 2) :
    (ex1PMF (s, x)).toReal =
      if s = 0 then (if x = 0 then (1 : ℝ) / 10 else 4 / 10)
      else (if x = 0 then 3 / 10 else 2 / 10) := by
  dsimp only [ex1PMF]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

/-- Marginal subsource probabilities for `ex1PMF`: $\Pr[S = 0] = \Pr[S = 1] = 1/2$. -/
theorem ex1_marginalS (s : Fin 2) : (ex1PMF.map Prod.fst s).toReal = 1 / 2 := by
  rw [pmf_map_fst_apply, ENNReal.toReal_sum (fun x _ ↦ ex1PMF.apply_ne_top _), Fin.sum_univ_two]
  fin_cases s <;> simp [ex1PMF_toReal] <;> norm_num

/-- Subsource probabilities for `ex1PMF`: $\Pr[S \in \mathcal{S}_l] = 1/2$. -/
theorem ex1_subsourceProb (l : Fin 2) :
    subsourceProb ex1PMF.toMeasure (ex1Subsource l) = 1 / 2 := by
  rw [subsourceProb_toMeasure, Fintype.sum_prod_type]
  fin_cases l <;> simp [ex1Subsource, Fin.sum_univ_two, ex1PMF_toReal] <;> norm_num

/-- Marginal $X$-probabilities for `ex1PMF`: $\Pr[X = 0] = 2/5$ and $\Pr[X = 1] = 3/5$. -/
theorem ex1_marginalX_toReal :
    (ex1PMF.map Prod.snd 0).toReal = 2 / 5 ∧ (ex1PMF.map Prod.snd 1).toReal = 3 / 5 := by
  constructor <;>
  · rw [pmf_map_snd_apply, ENNReal.toReal_sum (fun s _ ↦ ex1PMF.apply_ne_top _),
      Fin.sum_univ_two, ex1PMF_toReal, ex1PMF_toReal]; norm_num

/-- All criteria are active for `ex1PMF`: $\bar{\Lambda} = \{0, 1\}$. -/
theorem ex1_activeCriteria : activeCriteria ex1PMF.toMeasure ex1Subsource = Finset.univ := by
  ext l; simp [mem_activeCriteria_iff, ex1_subsourceProb]

/-- Infimum representation $R^{\mathrm{O}}(\delta) = \inf_{D \in A(\delta)} R^*(D)$ for
`ex1PMF`. -/
theorem ex1_classicalRD_eq_sInf_optRD (δ : ℝ) :
    classicalRD Prod.snd ex1PMF.toMeasure hammingDist δ =
      sInf {r : ℝ≥0∞ | ∃ D : Fin 2 → ℝ, (∀ s : Fin 2, 0 ≤ D s) ∧
        (∑ s : Fin 2, (ex1PMF.map Prod.fst s).toReal * D s) ≤ δ ∧
        r = optRD ex1PMF.toMeasure ex1Dist ex1Subsource D} := by
  have hsub : ∀ s : Fin 2, subsourceProb ex1PMF.toMeasure {s} = (ex1PMF.map Prod.fst s).toReal :=
    fun s ↦ (ex1_subsourceProb s).trans (ex1_marginalS s).symm
  change classicalRD Prod.snd ex1PMF.toMeasure hammingDist δ =
    sInf {r : ℝ≥0∞ | ∃ D : Fin 2 → ℝ, (∀ s : Fin 2, 0 ≤ D s) ∧
      (∑ s : Fin 2, (ex1PMF.map Prod.fst s).toReal * D s) ≤ δ ∧
      r = optRD ex1PMF.toMeasure (fun _ ↦ hammingDist) (fun l ↦ {l}) D}
  simpa only [hsub] using
    classicalRD_eq_sInf_optRD ex1PMF.toMeasure hammingDist hammingDist_nonneg δ

private lemma ex1_channel_bounds (W : DiscreteChannel (Fin 2) (Fin 2)) :
    (W 0 0).toReal = 1 - (W 0 1).toReal ∧ (W 1 1).toReal = 1 - (W 1 0).toReal ∧
    0 ≤ (W 0 1).toReal ∧ 0 ≤ 1 - (W 0 1).toReal ∧
    0 ≤ (W 1 0).toReal ∧ 0 ≤ 1 - (W 1 0).toReal := by
  have h0 := pmf_sum_toReal_eq_one (W 0); rw [Fin.sum_univ_two] at h0
  have h1 := pmf_sum_toReal_eq_one (W 1); rw [Fin.sum_univ_two] at h1
  refine ⟨by linarith, by linarith, ENNReal.toReal_nonneg,
    by linarith [ENNReal.toReal_nonneg (a := W 0 0)], ENNReal.toReal_nonneg,
    by linarith [ENNReal.toReal_nonneg (a := W 1 1)]⟩

private lemma ex1_isFeasible_iff (D : Fin 2 → ℝ) (W : DiscreteChannel (Fin 2) (Fin 2)) :
    IsFeasibleChannel ex1PMF ex1Dist ex1Subsource D W ↔
      (1 / 5 : ℝ) * (W 0 1).toReal + (4 / 5) * (W 1 0).toReal ≤ D 0 ∧
      (3 / 5 : ℝ) * (W 0 1).toReal + (2 / 5) * (W 1 0).toReal ≤ D 1 := by
  have hd : ∀ l : Fin 2, (∑ s : Fin 2, ∑ x : Fin 2, ∑ xhat : Fin 2, (ex1Subsource l).indicator
      (fun _ ↦ (ex1PMF (s, x)).toReal * (W x xhat).toReal * ex1Dist l x xhat) s) =
      (1 / 2 : ℝ) * (if l = 0 then (1 / 5) * (W 0 1).toReal + (4 / 5) * (W 1 0).toReal
        else (3 / 5) * (W 0 1).toReal + (2 / 5) * (W 1 0).toReal) := fun l ↦ by
    fin_cases l <;> simp [Fin.sum_univ_two, ex1Subsource, ex1Dist, ex1PMF_toReal] <;> ring
  rw [isFeasibleChannel_iff_active, ex1_activeCriteria]; simp_rw [hd, ex1_subsourceProb]
  constructor
  · intro h
    have h0 := h 0 (Finset.mem_univ _); have h1 := h 1 (Finset.mem_univ _)
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ l _; fin_cases l <;> dsimp <;> linarith

private lemma ex1_channel_eval (W : DiscreteChannel (Fin 2) (Fin 2)) :
    let a := (W 0 1).toReal; let b := (W 1 0).toReal
    let q0 := (2 / 5 : ℝ) * (1 - a) + (3 / 5) * b; let q1 := (2 / 5 : ℝ) * a + (3 / 5) * (1 - b)
    channelMutualInfo (ex1PMF.map Prod.snd) W =
      (Real.binEntropy (2 / 5) -
        (q0 * Real.binEntropy ((3 / 5 * b) / q0) + q1 * Real.binEntropy ((2 / 5 * a) / q1))) /
        Real.log 2 := by
  intro a b q0 q1
  obtain ⟨hW00, hW11, ha0, ha1, hb0, hb1⟩ := ex1_channel_bounds W
  have hp0 := ex1_marginalX_toReal.1; have hp1 := ex1_marginalX_toReal.2
  have hE : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.negMulLog u + Real.negMulLog v =
      Real.negMulLog (u + v) + (u + v) * Real.binEntropy (u / (u + v)) :=
    fun _ _ hu hv ↦ negMulLog_add_eq_binEntropy hu hv
  have hr0 := hE ((2 / 5 : ℝ) * a) ((2 / 5) * (1 - a)) (by positivity) (by positivity)
  have hr1 := hE ((3 / 5 : ℝ) * b) ((3 / 5) * (1 - b)) (by positivity) (by positivity)
  have hc0 := hE ((3 / 5 : ℝ) * b) ((2 / 5) * (1 - a)) (by positivity) (by positivity)
  have hc1 := hE ((2 / 5 : ℝ) * a) ((3 / 5) * (1 - b)) (by positivity) (by positivity)
  rw [show (2 / 5 : ℝ) * a + (2 / 5) * (1 - a) = 2 / 5 by ring,
    show (2 / 5 : ℝ) * a / (2 / 5) = a by ring] at hr0
  rw [show (3 / 5 : ℝ) * b + (3 / 5) * (1 - b) = 3 / 5 by ring,
    show (3 / 5 : ℝ) * b / (3 / 5) = b by ring] at hr1
  rw [show (3 / 5 : ℝ) * b + (2 / 5) * (1 - a) = q0 by dsimp only [q0]; ring] at hc0
  rw [show (2 / 5 : ℝ) * a + (3 / 5) * (1 - b) = q1 from rfl] at hc1
  have hH_X : Real.negMulLog (2 / 5) + Real.negMulLog (3 / 5) = Real.binEntropy (2 / 5) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; norm_num
  rw [channelMutualInfo_def, pmfShannonEntropyReal_def, Fin.sum_univ_two, Fin.sum_univ_two,
    toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, hp0, hp1, hW00, hW11, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fin.sum_univ_two, Fin.sum_univ_two, hW00, hW11,
    show Real.negMulLog (1 - a) + Real.negMulLog a = Real.binEntropy a by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm],
    show Real.negMulLog b + Real.negMulLog (1 - b) = Real.binEntropy b by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]]
  change (Real.negMulLog q0 + Real.negMulLog q1 - _) / _ = _; congr 1; linarith

private lemma ex1_channel_mutualInfo_ge (W : DiscreteChannel (Fin 2) (Fin 2)) :
    let dbar := (2 / 5 : ℝ) * (W 0 1).toReal + (3 / 5) * (W 1 0).toReal
    (Real.binEntropy (2 / 5) - Real.binEntropy dbar) / Real.log 2 ≤
      channelMutualInfo (ex1PMF.map Prod.snd) W := by
  intro dbar
  obtain ⟨_, _, ha0, ha1, hb0, hb1⟩ := ex1_channel_bounds W
  set a := (W 0 1).toReal; set b := (W 1 0).toReal
  set q0 : ℝ := (2 / 5 : ℝ) * (1 - a) + (3 / 5) * b
  set q1 : ℝ := (2 / 5 : ℝ) * a + (3 / 5) * (1 - b)
  have hfrac : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      x / (x + y) ∈ Set.Icc (0 : ℝ) 1 ∧ (x + y) * (x / (x + y)) = x := fun {x y} hx hy ↦ by
    rcases (add_nonneg hx hy).eq_or_lt with h | h
    · exact ⟨by simp [← h], by simp [show x = 0 by linarith]⟩
    · exact ⟨⟨div_nonneg hx h.le, (div_le_one h).mpr (by linarith)⟩, mul_div_cancel₀ _ h.ne'⟩
  have h0 := hfrac (x := (3 / 5 : ℝ) * b) (y := (2 / 5) * (1 - a)) (by positivity) (by positivity)
  have h1 := hfrac (x := (2 / 5 : ℝ) * a) (y := (3 / 5) * (1 - b)) (by positivity) (by positivity)
  rw [show (3 / 5 : ℝ) * b + (2 / 5) * (1 - a) = q0 by dsimp only [q0]; ring] at h0
  rw [show (2 / 5 : ℝ) * a + (3 / 5) * (1 - b) = q1 from rfl] at h1
  rw [ex1_channel_eval W]
  refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) log_two_pos.le
  have hconc := Real.strictConcave_binEntropy.concaveOn.2 h0.1 h1.1
    (by positivity : 0 ≤ q0) (by positivity : 0 ≤ q1) (by dsimp only [q0, q1]; ring)
  simp only [smul_eq_mul, h0.2, h1.2] at hconc
  rwa [show (3 / 5 : ℝ) * b + (2 / 5) * a = dbar by dsimp only [dbar]; ring] at hconc

private lemma ex1OptChannel_toReal :
    (ex1OptChannel 0 1).toReal = 7 / 16 ∧ (ex1OptChannel 1 0).toReal = 1 / 8 := by
  constructor <;>
  · dsimp only [ex1OptChannel]; rw [PMF.ofFintype_apply]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    exact ENNReal.toReal_ofReal (by norm_num)

/-- Feasibility of `ex1OptChannel` for `ex1PMF` at distortion thresholds `ex1OptDistLevel`. -/
theorem ex1OptChannel_feasible :
    IsFeasibleChannel ex1PMF ex1Dist ex1Subsource ex1OptDistLevel ex1OptChannel := by
  rw [ex1_isFeasible_iff, ex1OptChannel_toReal.1, ex1OptChannel_toReal.2]
  norm_num [ex1OptDistLevel]

/-- Classical rate-distortion function $R^{\mathrm{O}}(\delta) = (h_{\mathrm{bin}}(2/5) -
h_{\mathrm{bin}}(\delta)) / \log 2$ for `ex1PMF` and $0 \le \delta \le 2/5$. -/
theorem ex1_classicalRD_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / 5) :
    classicalRD Prod.snd ex1PMF.toMeasure hammingDist δ =
      ENNReal.ofReal ((Real.binEntropy (2 / 5) - Real.binEntropy δ) / Real.log 2) := by
  rw [ex1_classicalRD_eq_sInf_optRD δ]; refine le_antisymm ?_ ?_
  · have hden_pos : 0 < 1 - 2 * δ := by linarith
    set a : ℝ := δ * (3 - 5 * δ) / (2 * (1 - 2 * δ))
    set b : ℝ := δ * (2 - 5 * δ) / (3 * (1 - 2 * δ))
    have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hδ0 (by linarith)) (by linarith)
    have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
    have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hδ0 (by linarith)) (by linarith)
    have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
    let D : Fin 2 → ℝ := fun l ↦
      if l = 0 then (1 / 5) * a + (4 / 5) * b else (3 / 5) * a + (2 / 5) * b
    let W : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
      PMF.ofFintype (fun xhat : Fin 2 ↦ ENNReal.ofReal
        (if x = 0 then (if xhat = 0 then 1 - a else a) else (if xhat = 0 then b else 1 - b))) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> linarith)]
        fin_cases x <;> simp [Fin.sum_univ_two])
    have hWa : (W 0 1).toReal = a := by simp [W, ENNReal.toReal_ofReal ha0]
    have hWb : (W 1 0).toReal = b := by simp [W, ENNReal.toReal_ofReal hb0]
    have hD_avg : (∑ s : Fin 2, (ex1PMF.map Prod.fst s).toReal * D s) ≤ δ := by
      simp only [Fin.sum_univ_two, ex1_marginalS, D, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      have : (2 / 5 : ℝ) * a + (3 / 5) * b = δ := by dsimp only [a, b]; field_simp; ring
      linarith
    refine le_trans (sInf_le (a := optRD ex1PMF.toMeasure ex1Dist ex1Subsource D)
      ⟨D, fun s ↦ by fin_cases s <;> dsimp [D] <;> positivity, hD_avg, rfl⟩) ?_
    refine (optRD_le_of_channel (W := W)
      (by rw [ex1_isFeasible_iff D W, hWa, hWb]; simp [D])).trans_eq ?_
    congr 1; rw [ex1_channel_eval W, hWa, hWb]
    have hq0 : (2 / 5 : ℝ) * (1 - a) + (3 / 5) * b = (2 / 5 - δ) / (1 - 2 * δ) := by
      dsimp only [a, b]; field_simp [hden_pos.ne']; ring
    have hq1 : (2 / 5 : ℝ) * a + (3 / 5) * (1 - b) = (3 / 5 - δ) / (1 - 2 * δ) := by
      dsimp only [a, b]; field_simp [hden_pos.ne']; ring
    have he1 : (2 / 5 * a) / ((3 / 5 - δ) / (1 - 2 * δ)) = δ := by
      rw [div_eq_iff (div_ne_zero (by linarith) hden_pos.ne')]
      dsimp only [a]; field_simp [hden_pos.ne']
    rcases hδ1.eq_or_lt with rfl | hδ1_lt
    · rw [hq0, hq1]; norm_num at he1 ⊢
    · have he0 : (3 / 5 * b) / ((2 / 5 - δ) / (1 - 2 * δ)) = δ := by
        rw [div_eq_iff (div_ne_zero (by linarith) hden_pos.ne')]
        dsimp only [b]; field_simp [hden_pos.ne']
      rw [hq0, hq1, he0, he1, ← add_mul,
        show (2 / 5 - δ) / (1 - 2 * δ) + (3 / 5 - δ) / (1 - 2 * δ) = 1 by
          field_simp [hden_pos.ne']; ring, one_mul]
  · refine le_sInf ?_; rintro _ ⟨D, _, hD_avg, rfl⟩
    rw [optRD_toMeasure_eq_sideInfoRD, sideInfoRD_def]; refine le_sInf ?_; rintro _ ⟨W, hfeas, rfl⟩
    obtain ⟨hd0, hd1⟩ := (ex1_isFeasible_iff D W).mp hfeas
    simp only [Fin.sum_univ_two, ex1_marginalS] at hD_avg
    have hdbar_le : (2 / 5 : ℝ) * (W 0 1).toReal + (3 / 5) * (W 1 0).toReal ≤ δ := by linarith
    exact ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right (sub_le_sub_left (Real.binEntropy_strictMonoOn.monotoneOn
        ⟨by positivity, by linarith⟩ ⟨hδ0, by linarith⟩ hdbar_le) _) log_two_pos.le).trans
        (ex1_channel_mutualInfo_ge W))

/-- At $D^* = (3/16, 5/16)$, `ex1OptChannel` attains $R^*(D^*) = R^{\mathrm{O}}(1/4)$. -/
theorem ex1_optRD_at_optDistLevel :
    optRD ex1PMF.toMeasure ex1Dist ex1Subsource ex1OptDistLevel =
      classicalRD Prod.snd ex1PMF.toMeasure hammingDist (1 / 4) := by
  refine le_antisymm ?_ ?_
  · rw [ex1_classicalRD_eq (by norm_num) (by norm_num)]
    refine (optRD_le_of_channel ex1OptChannel_feasible).trans_eq ?_
    congr 1; rw [ex1_channel_eval ex1OptChannel, ex1OptChannel_toReal.1, ex1OptChannel_toReal.2]
    norm_num; ring
  · rw [ex1_classicalRD_eq_sInf_optRD (1 / 4)]
    refine sInf_le ⟨ex1OptDistLevel, fun s ↦ by fin_cases s <;> norm_num [ex1OptDistLevel], ?_, rfl⟩
    simp only [Fin.sum_univ_two, ex1_marginalS]; norm_num [ex1OptDistLevel]

/-- Any $D$ with $(1/2) D(0) + (1/2) D(1) = 1/4$ achieving $R^*(D) = R^{\mathrm{O}}(1/4)$ for
`ex1PMF` satisfies $D = (3/16, 5/16)$. -/
theorem ex1_optRD_unique_minimizer {D : Fin 2 → ℝ}
    (havg : (1 / 2 : ℝ) * D 0 + (1 / 2) * D 1 = 1 / 4)
    (heq : optRD ex1PMF.toMeasure ex1Dist ex1Subsource D =
      classicalRD Prod.snd ex1PMF.toMeasure hammingDist (1 / 4)) :
    D = ex1OptDistLevel := by
  obtain ⟨W, hW_feas, hW_eq⟩ := exists_channel_of_optRD_lt_top ex1PMF ex1Dist ex1Subsource D
    (by rw [heq, ex1_classicalRD_eq (by norm_num) (by norm_num)]; exact ENNReal.ofReal_lt_top)
  rw [heq, ex1_classicalRD_eq (by norm_num) (by norm_num)] at hW_eq
  have hdiff_nn : 0 ≤ (Real.binEntropy (2 / 5) - Real.binEntropy (1 / 4)) / Real.log 2 :=
    div_nonneg (sub_nonneg.mpr (Real.binEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num : (1 : ℝ) / 4 < 2 / 5)).le) log_two_pos.le
  have hmi_eq : channelMutualInfo (ex1PMF.map Prod.snd) W =
      (Real.binEntropy (2 / 5) - Real.binEntropy (1 / 4)) / Real.log 2 :=
    ((ENNReal.ofReal_eq_ofReal_iff hdiff_nn (channelMutualInfo_nonneg _ _)).mp hW_eq).symm
  obtain ⟨hd0, hd1⟩ := (ex1_isFeasible_iff D W).mp hW_feas
  obtain ⟨_, _, ha0, ha1, hb0, hb1⟩ := ex1_channel_bounds W
  set a := (W 0 1).toReal; set b := (W 1 0).toReal
  set dbar : ℝ := (2 / 5 : ℝ) * a + (3 / 5) * b
  have hdbar_le : dbar ≤ 1 / 4 := by dsimp only [dbar]; linarith
  have hdbar_eq : dbar = 1 / 4 := by
    have hge := ex1_channel_mutualInfo_ge W; rw [hmi_eq] at hge
    have hbin_le : Real.binEntropy (1 / 4) ≤ Real.binEntropy dbar := by
      linarith [(div_le_div_iff_of_pos_right log_two_pos).mp hge]
    rcases hdbar_le.eq_or_lt with h | hlt; · exact h
    exfalso; linarith [Real.binEntropy_strictMonoOn ⟨by positivity, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hlt]
  set q0 : ℝ := (2 / 5 : ℝ) * (1 - a) + (3 / 5) * b
  set q1 : ℝ := (2 / 5 : ℝ) * a + (3 / 5) * (1 - b)
  have hq_sum : q0 + q1 = 1 := by dsimp only [q0, q1]; ring
  have hq0_pos : 0 < q0 := (show 0 ≤ q0 by positivity).lt_of_ne' fun h ↦ by
    dsimp only [q0, dbar] at h hdbar_eq; linarith
  have hq1_pos : 0 < q1 := (show 0 ≤ q1 by positivity).lt_of_ne' fun h ↦ by
    dsimp only [q1, dbar] at h hdbar_eq; linarith
  set e0 : ℝ := (3 / 5 * b) / q0; set e1 : ℝ := (2 / 5 * a) / q1
  have havg_e : q0 * e0 + q1 * e1 = 1 / 4 := by
    rw [mul_div_cancel₀ _ hq0_pos.ne', mul_div_cancel₀ _ hq1_pos.ne']
    dsimp only [dbar] at hdbar_eq; linarith
  have he_eq : e0 = e1 := by
    have h1 := (div_left_inj₀ log_two_pos.ne').mp (hmi_eq.symm.trans (ex1_channel_eval W))
    change Real.binEntropy (2 / 5) - Real.binEntropy (1 / 4) =
      Real.binEntropy (2 / 5) - (q0 * Real.binEntropy e0 + q1 * Real.binEntropy e1) at h1
    by_contra hne
    have hstrict := Real.strictConcave_binEntropy.2
      ⟨div_nonneg (by positivity) hq0_pos.le,
        (div_le_one hq0_pos).mpr (by dsimp only [q0]; linarith)⟩
      ⟨div_nonneg (by positivity) hq1_pos.le,
        (div_le_one hq1_pos).mpr (by dsimp only [q1]; linarith)⟩
      hne hq0_pos hq1_pos hq_sum
    change q0 * Real.binEntropy e0 + q1 * Real.binEntropy e1 <
      Real.binEntropy (q0 * e0 + q1 * e1) at hstrict
    rw [havg_e] at hstrict; linarith
  have he0_eq : e0 = 1 / 4 := by rw [← he_eq, ← add_mul, hq_sum, one_mul] at havg_e; exact havg_e
  have h0 := (div_eq_iff hq0_pos.ne').mp he0_eq
  have h1 := (div_eq_iff hq1_pos.ne').mp (he_eq.symm.trans he0_eq)
  dsimp only [q0, q1] at h0 h1
  funext l; fin_cases l <;> simp [ex1OptDistLevel] <;> linarith

/-- Enforcing $D(0) = D(1) = 1/4$ strictly increases the rate for `ex1PMF`:
$R^{\mathrm{O}}(1/4) < R^*(1/4, 1/4)$. -/
theorem ex1_classicalRD_lt_optRD_equal :
    classicalRD Prod.snd ex1PMF.toMeasure hammingDist (1 / 4) <
      optRD ex1PMF.toMeasure ex1Dist ex1Subsource ex1EqualDistLevel := by
  have hle : classicalRD Prod.snd ex1PMF.toMeasure hammingDist (1 / 4) ≤
      optRD ex1PMF.toMeasure ex1Dist ex1Subsource ex1EqualDistLevel := by
    rw [ex1_classicalRD_eq_sInf_optRD (1 / 4)]
    refine sInf_le ⟨ex1EqualDistLevel, fun _ ↦ by norm_num [ex1EqualDistLevel], ?_, rfl⟩
    simp only [Fin.sum_univ_two, ex1_marginalS]; norm_num [ex1EqualDistLevel]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h0 := congrFun (ex1_optRD_unique_minimizer (D := ex1EqualDistLevel)
    (by norm_num [ex1EqualDistLevel]) heq.symm) 0
  norm_num [ex1EqualDistLevel, ex1OptDistLevel] at h0

/-- At $\delta = 2/5$, $R^{\mathrm{O}}(2/5) = 0 = R^*(1/5, 3/5) < R^*(2/5, 2/5)$ for `ex1PMF`. -/
theorem ex1_classicalRD_two_fifths :
    classicalRD Prod.snd ex1PMF.toMeasure hammingDist (2 / 5) = 0 ∧
    optRD ex1PMF.toMeasure ex1Dist ex1Subsource (fun l ↦ if l = 0 then 1 / 5 else 3 / 5) = 0 ∧
    classicalRD Prod.snd ex1PMF.toMeasure hammingDist (2 / 5) <
      optRD ex1PMF.toMeasure ex1Dist ex1Subsource (fun _ ↦ 2 / 5) := by
  have hR0 : classicalRD Prod.snd ex1PMF.toMeasure hammingDist (2 / 5) = 0 := by
    rw [ex1_classicalRD_eq (by norm_num) le_rfl, sub_self, zero_div, ENNReal.ofReal_zero]
  have hopt_at : optRD ex1PMF.toMeasure ex1Dist ex1Subsource
      (fun l ↦ if l = 0 then 1 / 5 else 3 / 5) = 0 :=
    le_antisymm ((optRD_le_of_channel (W := fun (_ : Fin 2) ↦ PMF.pure (1 : Fin 2))
      (by rw [ex1_isFeasible_iff]; simp)).trans_eq
      (by rw [channelMutualInfo_const, ENNReal.ofReal_zero])) bot_le
  refine ⟨hR0, hopt_at, ?_⟩
  rw [hR0, pos_iff_ne_zero]; intro hzero
  have hpX_ne : ∀ x : Fin 2, ex1PMF.map Prod.snd x ≠ 0 := fun x h0 ↦ by
    have htr := congrArg ENNReal.toReal h0
    fin_cases x <;> dsimp at htr <;> linarith [ex1_marginalX_toReal.1, ex1_marginalX_toReal.2]
  obtain ⟨q, hq_feas⟩ := exists_const_channel_of_optRD_eq_zero hpX_ne hzero
  have hsum : (q 0).toReal + (q 1).toReal = 1 := by
    simpa [Fin.sum_univ_two] using pmf_sum_toReal_eq_one q
  obtain ⟨hd0, hd1⟩ := (ex1_isFeasible_iff (fun _ ↦ 2 / 5) (fun _ ↦ q)).mp hq_feas
  linarith

end Example1

end Papers.arxiv_2405_11818

end
