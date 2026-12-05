module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09091.NegativeBinomialModel
public import Papers.arxiv_2409_09091.NegativeBinomialRunoffSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Negative Binomial Claims Runoff Joint Witness and Non-Degeneracy

Constructs the concrete probability space `(NegBinRunoffOmega i₀ J c, μ)` supporting all axioms
of `IsClaimsRunoff`, `IsBacklogFirstSharing`, `IsStationaryClaimsRunoff`, period-`t` cell-vector
independence, exact negative binomial cell and aggregate marginal laws, positive-backlog
non-degeneracy, and the Section 6 numerical calibration witness.

## Main declarations

- `Papers.«arxiv-2409.09091».negBin_positive_backlog_prob`:
  positive-probability backlog generation at `t = i₀ + J + 1` under non-degenerate negative
  binomial reportings and deterministic capacity.
- `Papers.«arxiv-2409.09091».negBin_claimsRunoff_joint_witness`:
  general parametric joint witness satisfying every assumption of the runoff and conditional
  expectation theorems with positive backlog probability.
- `Papers.«arxiv-2409.09091».negBin_section6_calibration_joint_witness`:
  Section 6 calibration witness (`J = 3`, `α_vec = ![1, 3/5, 3/10, 1/10]`, `β = 2/1000`,
  `c = 1200`) with exact mean `1000`, variance `501000`, `0.70 < CV < 0.71`, and positive backlog
  probability.

## Source correspondence & errata

`Backlog_v5.tex:673-728` (Section 6 negative binomial model and numerical illustration). None; all
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators

section NegBinJointWitness

private lemma condExp_sup_eq_of_indep {Ω : Type*} {m_vec m_past m_R : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm_vec : m_vec ≤ mΩ) (hm_past : m_past ≤ mΩ) (hmR : m_R ≤ m_vec)
    (hInd : Indep m_vec m_past μ) {f : Ω → ℝ}
    (hf : Measurable[m_vec] f) (hint : Integrable f μ) :
    μ[f | m_R ⊔ m_past] =ᵐ[μ] μ[f | m_R] := by
  let g : Ω → ℝ := μ[f | m_R]
  have hm_R_le : m_R ≤ mΩ := hmR.trans hm_vec
  have hm_sup_le : m_R ⊔ m_past ≤ mΩ := sup_le hm_R_le hm_past
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_sup_le hint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left)).symm
  intro s hs _
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m_R m_past)
    (MeasurableSpace.isPiSystem_inter_measurableSet m_R m_past) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    let indB : Ω → ℝ := B.indicator fun _ ↦ (1 : ℝ)
    have hB_m : MeasurableSet B := hm_past _ hB
    have hA_m : MeasurableSet A := hm_R_le _ hA
    have h_indB_m : Measurable[m_past] indB := measurable_const.indicator hB
    have hrect (φ : Ω → ℝ) :
        ∫ x in A ∩ B, φ x ∂μ = ∫ x, (A.indicator φ x) * indB x ∂μ := by
      have hfn : (fun x ↦ A.indicator φ x * indB x) = (A ∩ B).indicator φ := by
        ext x; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [indB, hxA, hxB]
      rw [hfn, integral_indicator (hA_m.inter hB_m)]
    have hmul_ind (φ : Ω → ℝ) (hφ : Measurable[m_vec] φ) :
        ∫ x, φ x * indB x ∂μ = (∫ x, φ x ∂μ) * ∫ x, indB x ∂μ :=
      ((IndepFun_iff_Indep _ _ μ).mpr (indep_of_indep_of_le hInd
        (measurable_iff_comap_le.mp hφ)
        (measurable_iff_comap_le.mp h_indB_m))).integral_mul_eq_mul_integral
        (hφ.mono hm_vec le_rfl).aestronglyMeasurable
        (h_indB_m.mono hm_past le_rfl).aestronglyMeasurable
    have hg_m : Measurable[m_vec] (A.indicator g) :=
      (stronglyMeasurable_condExp.measurable.mono hmR le_rfl).indicator (hmR _ hA)
    rw [hrect g, hrect f, hmul_ind _ hg_m, hmul_ind _ (hf.indicator (hmR _ hA)),
      integral_indicator hA_m, integral_indicator hA_m, setIntegral_condExp hm_R_le hint hA]
  · intro u hu h_u
    linarith [integral_add_compl₀ (hm_sup_le _ hu).nullMeasurableSet
        (integrable_condExp : Integrable g μ),
      integral_add_compl₀ (hm_sup_le _ hu).nullMeasurableSet hint,
      (integral_condExp hm_R_le : ∫ x, g x ∂μ = ∫ x, f x ∂μ)]
  · intro ts hdisj htm hi_seq
    exact (hasSum_integral_iUnion (fun k ↦ hm_sup_le _ (htm k)) hdisj
      (integrable_condExp : Integrable g μ).integrableOn).unique
      ((funext hi_seq : (fun k ↦ ∫ x in ts k, g x ∂μ) = fun k ↦ ∫ x in ts k, f x ∂μ) ▸
        hasSum_integral_iUnion (fun k ↦ hm_sup_le _ (htm k)) hdisj hint.integrableOn)

private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : Ω → Ω'} (hmp : MeasurePreserving g μ ν) {f : ∀ i, Ω' → α i}
    (hfm : ∀ i, Measurable (f i)) (hf : iIndepFun f ν) :
    iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  change iIndepFun (fun i ↦ f i ∘ g) μ
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ (hfm i).comp hmp.measurable]
  have h1 : Measure.map (fun ω i ↦ f i (g ω)) μ = Measure.map (fun y i ↦ f i y) ν := by
    change Measure.map ((fun y i ↦ f i y) ∘ g) μ = _
    rw [← Measure.map_map (Measurable.of_eval hfm) hmp.measurable, hmp.map_eq]
  have h2 : ∀ i, Measure.map (f i ∘ g) μ = Measure.map (f i) ν := fun i ↦ by
    rw [← Measure.map_map (hfm i) hmp.measurable, hmp.map_eq]
  simp_rw [h2]; exact h1.trans ((iIndepFun_iff_map_fun_eq_infinitePi_map hfm).mp hf)

private lemma indep_comap_mp {Ω Ω' : Type*} [MeasurableSpace Ω] {m₁ m₂ : MeasurableSpace Ω'}
    [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (hmp : MeasurePreserving g μ ν) (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ')
    (hInd : Indep m₁ m₂ ν) :
    Indep (m₁.comap g) (m₂.comap g) μ := by
  rw [Indep_iff]; intro t₁ t₂ ht₁ ht₂
  obtain ⟨s₁, hs₁, rfl⟩ := (@MeasurableSpace.measurableSet_comap _ _ _ g m₁).mp ht₁
  obtain ⟨s₂, hs₂, rfl⟩ := (@MeasurableSpace.measurableSet_comap _ _ _ g m₂).mp ht₂
  have hs₁' : MeasurableSet s₁ := hm₁ s₁ hs₁
  have hs₂' : MeasurableSet s₂ := hm₂ s₂ hs₂
  rw [← Set.preimage_inter, hmp.measure_preimage (hs₁'.inter hs₂').nullMeasurableSet,
    hmp.measure_preimage hs₁'.nullMeasurableSet, hmp.measure_preimage hs₂'.nullMeasurableSet]
  exact (Indep_iff m₁ m₂ ν).mp hInd s₁ s₂ hs₁ hs₂

private lemma iIndepFun_const_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) : iIndepFun (fun (_ : ι) (_ : Ω) ↦ c) μ := by
  classical
  rw [iIndepFun_iff]; intro s f hf
  by_cases hbot : ∃ i ∈ s, f i = ∅
  · obtain ⟨i, hi, hfi⟩ := hbot
    have hinter : (⋂ j ∈ s, f j) = ∅ :=
      Set.eq_empty_of_subset_empty fun x hx ↦ hfi ▸ Set.mem_iInter₂.mp hx i hi
    rw [hinter, measure_empty, Finset.prod_eq_zero hi (by rw [hfi, measure_empty])]
  · push Not at hbot
    have huniv : ∀ i ∈ s, f i = Set.univ := fun i hi ↦ by
      have h := hf i hi
      rw [MeasurableSpace.comap_const, MeasurableSpace.measurableSet_bot_iff] at h
      exact h.resolve_left (hbot i hi).ne_empty
    have hinter : (⋂ j ∈ s, f j) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iInter₂.mpr fun i hi ↦
        (huniv i hi).symm ▸ Set.mem_univ x
    rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, measure_univ]]

private lemma detBacklogProcProb_eq {Ω : Type*} {i₀ : ℤ} {B : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {c : ℝ} (hC : ∀ t ω, C t ω = c) (t : ℤ) (ω : Ω) :
    backlogProcProb i₀ B C t ω = detBacklogProcProb (backlogAgg i₀ B t ω) c := by
  rw [backlogProcProb_apply, detBacklogProcProb_apply]
  by_cases h : backlogAgg i₀ B t ω ≤ c
  · have hm : ω ∈ scbEvent i₀ B C t := by rw [mem_scbEvent_iff, hC]; exact h
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), add_zero]
  · have hm : ω ∉ scbEvent i₀ B C t := by rw [mem_scbEvent_iff, hC]; exact h
    rw [Set.indicator_of_notMem hm, Set.indicator_of_mem (Set.mem_compl hm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), hC, zero_add]

private lemma detReportedProcProb_eq {Ω : Type*} {i₀ : ℤ} {J : ℕ} {B R : ℤ → ℕ → Ω → ℝ}
    {C : ℤ → Ω → ℝ} {c : ℝ} (hC : ∀ t ω, C t ω = c) (t : ℤ) (ω : Ω) :
    reportedProcProb i₀ J B R C t ω =
      detReportedProcProb (backlogAgg i₀ B t ω) (reportedAgg J R t ω) c := by
  rw [reportedProcProb_apply, detReportedProcProb_apply]
  by_cases h1 : backlogAgg i₀ B t ω + reportedAgg J R t ω ≤ c
  · have hm : ω ∈ scEvent i₀ J B R C t := by rw [mem_scEvent_iff, hC]; exact h1
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem
        (by rw [Set.mem_inter_iff, Set.mem_compl_iff]; exact fun h ↦ h.1 hm),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), add_zero]
  · have hm1 : ω ∉ scEvent i₀ J B R C t := by rw [mem_scEvent_iff, hC]; exact h1
    rw [Set.indicator_of_notMem hm1, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_add]
    by_cases h2 : backlogAgg i₀ B t ω ≤ c
    · have hm2 : ω ∈ scbEvent i₀ B C t := by rw [mem_scbEvent_iff, hC]; exact h2
      rw [Set.indicator_of_mem (by exact ⟨Set.mem_compl hm1, hm2⟩),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), hC]
    · have hm2 : ω ∉ scbEvent i₀ B C t := by rw [mem_scbEvent_iff, hC]; exact h2
      rw [Set.indicator_of_notMem (by exact fun h ↦ hm2 h.2),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]

private lemma calF_le_reportedAgg_sup_past {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    calF i₀ J B R P t ≤
      MeasurableSpace.comap (reportedAgg J R t) inferInstance ⊔
        (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) := by
  rw [calF_le_iff]; intro s hs
  by_cases hst : s < t
  · have hF_past : calF i₀ J B R P (t - 1) ≤
        calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance :=
      (calF_le_calH i₀ J B R P (t - 1)).trans le_sup_left
    exact ⟨⟨((measurable_reportedAgg_calF i₀ J B R P (by omega)).mono hF_past le_rfl).mono
        le_sup_right le_rfl,
      ((measurable_backlogAgg_calF i₀ J B R P (by omega)).mono hF_past le_rfl).mono
        le_sup_right le_rfl⟩,
      ((measurable_processedAgg_calF i₀ J B R P (by omega)).mono hF_past le_rfl).mono
        le_sup_right le_rfl⟩
  · obtain rfl : s = t := le_antisymm hs (not_lt.mp hst)
    have hRm :
        Measurable[MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          (calH B R P (s - 1) ⊔ MeasurableSpace.comap (C s) inferInstance)]
          (reportedAgg J R s) :=
      (measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl
    have hBm :
        Measurable[MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          (calH B R P (s - 1) ⊔ MeasurableSpace.comap (C s) inferInstance)]
          (backlogAgg i₀ B s) := by
      have hm := measurable_backlogAgg_add_one_calF hAx (s - 1)
      rw [show (s - 1) + 1 = s by omega] at hm
      exact hm.mono ((calF_le_calH i₀ J B R P (s - 1)).trans (le_sup_left.trans le_sup_right))
        le_rfl
    have hPm :
        Measurable[MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          (calH B R P (s - 1) ⊔ MeasurableSpace.comap (C s) inferInstance)]
          (processedAgg i₀ P s) := by
      by_cases hi : i₀ ≤ s
      · rw [show processedAgg i₀ P s =
          fun ω ↦ min (backlogAgg i₀ B s ω + reportedAgg J R s ω) (C s ω) from
          funext (hAx.processed_agg_eq s hi)]
        exact (hBm.add hRm).min ((measurable_iff_comap_le.mpr le_rfl).mono
          (le_sup_right.trans le_sup_right) le_rfl)
      · exact (show processedAgg i₀ P s = fun _ ↦ (0 : ℝ) from
          funext fun ω ↦ processedAgg_of_lt P ω (not_le.mp hi)).symm ▸
            @measurable_const _ _ _ _ 0
    exact ⟨⟨hRm, hBm⟩, hPm⟩

/-- Positive-backlog non-degeneracy for any claims runoff system whose aggregate reporting count
at `t = i₀ + J` follows a non-degenerate `NegBin(α_tot, β / (β + 1))` law under deterministic
capacity `C t ω = c`: the event `{ω | 0 < backlogAgg i₀ B (i₀ + J + 1) ω}` has strictly
positive probability. -/
theorem negBin_positive_backlog_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C) {c α_tot β : ℝ} (hC : ∀ t ω, C t ω = c)
    (hα : 0 < α_tot) (hβ : 0 < β)
    (hLaw : HasLaw (reportedAgg J R (i₀ + (J : ℤ)))
      ((negativeBinomialMeasure α_tot (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) μ) :
    0 < μ.real {ω | 0 < backlogAgg i₀ B (i₀ + (J : ℤ) + 1) ω} := by
  let k : ℕ := Nat.floor c + 1
  have hk_gt : c < (k : ℝ) := by rw [Nat.cast_succ]; exact Nat.lt_floor_add_one c
  have hsub : {ω | reportedAgg J R (i₀ + (J : ℤ)) ω = (k : ℝ)} ⊆
      {ω | 0 < backlogAgg i₀ B (i₀ + (J : ℤ) + 1) ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [backlogAgg_add_one_eq_max hAx (t := i₀ + (J : ℤ)) (by omega) ω, hω, hC]
    exact lt_max_of_lt_left (by linarith [backlogAgg_nonneg hAx (i₀ + (J : ℤ)) ω])
  have hmass : 0 < μ.real {ω | reportedAgg J R (i₀ + (J : ℤ)) ω = (k : ℝ)} := by
    have heq := hLaw.measureReal_eq (p := fun x : ℝ ↦ x = (k : ℝ)) (measurableSet_singleton _)
    rw [heq, measureReal_def, show {x : ℝ | x = (k : ℝ)} = {(k : ℝ)} from rfl,
      Measure.map_apply measurable_from_top (measurableSet_singleton _),
      show (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} from by ext m; simp [Nat.cast_inj],
      ← measureReal_def, negativeBinomialMeasure_real_singleton hα.le
        (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le]
    exact (negativeBinomialWeightReal_pos_iff hα.le (negBinSuccessProb_pos hβ)
      (negBinSuccessProb_lt_one hβ).le k).mpr (Or.inr ⟨hα, negBinSuccessProb_lt_one hβ⟩)
  exact lt_of_lt_of_le hmass (measureReal_mono hsub)

/-- Explicit non-degenerate negative binomial claims runoff system on a genuine probability space
`(Ω, μ)` jointly satisfying `IsClaimsRunoff`, `IsBacklogFirstSharing`, `IsStationaryClaimsRunoff`,
period-`t` cell-vector independence, deterministic capacity `C t ω = c`, exact negative binomial
marginal laws for every cell `R i j` (`i ≥ i₀, j ≤ J`) and aggregate `reportedAgg`, and strictly
positive backlog probability at `t = i₀ + J + 1`. -/
theorem negBin_claimsRunoff_joint_witness (i₀ : ℤ) (J : ℕ) (α_vec : Fin (J + 1) → ℝ)
    (hα : ∀ j, 0 < α_vec j) {β c : ℝ} (hβ : 0 < β)
    (hc : (∑ j : Fin (J + 1), α_vec j) / β < c) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (μ_dev : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsClaimsRunoff i₀ J B R P C ∧
      IsBacklogFirstSharing μ i₀ J B R P C ∧
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev ∧
      (∀ t ≥ i₀ + (J : ℤ),
        Indep (⨆ (l : ℕ) (_ : l ≤ J), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance)
          (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) μ) ∧
      (∀ t ω, C t ω = c) ∧
      (∀ j, μ_dev j = if hj : j ≤ J then α_vec ⟨j, Nat.lt_succ_of_le hj⟩ / β else 0) ∧
      (∀ i ≥ i₀, ∀ (j : ℕ) (hj : j ≤ J),
        HasLaw (R i j) ((negativeBinomialMeasure (α_vec ⟨j, Nat.lt_succ_of_le hj⟩)
          (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) μ) ∧
      (∀ t ≥ i₀ + (J : ℤ),
        HasLaw (reportedAgg J R t) ((negativeBinomialMeasure (∑ j : Fin (J + 1), α_vec j)
          (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) μ) ∧
      0 < μ.real {ω | 0 < backlogAgg i₀ B (i₀ + (J : ℤ) + 1) ω} := by
  let Ω := NegBinRunoffOmega i₀ J c; let ν := nbRawMeasure J α_vec β
  let μ : Measure Ω := ν.comap Subtype.val
  let B : ℤ → ℕ → Ω → ℝ := fun i j ω ↦ nbRawB i₀ J c i j ω.1
  let R : ℤ → ℕ → Ω → ℝ := fun i j ω ↦ nbRawR i₀ J i j ω.1
  let P : ℤ → ℕ → Ω → ℝ := fun i j ω ↦ nbRawP i₀ J c i j ω.1
  let C : ℤ → Ω → ℝ := fun _ _ ↦ c
  let μ_dev : ℕ → ℝ := fun j ↦ if hj : j ≤ J then α_vec ⟨j, Nat.lt_succ_of_le hj⟩ / β else 0
  have hα_nn : ∀ j, 0 ≤ α_vec j := fun j ↦ (hα j).le
  have hα_tot : 0 < ∑ j : Fin (J + 1), α_vec j :=
    lt_of_lt_of_le (hα 0) (Finset.single_le_sum (fun j _ ↦ hα_nn j) (Finset.mem_univ 0))
  have hc_pos : 0 < c := lt_trans (div_pos hα_tot hβ) hc
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_nbRawMeasure hα_nn hβ
  have hmp : MeasurePreserving (Subtype.val : Ω → NegBinCellSpace J) μ ν := by
    have h := measurePreserving_subtype_coe (μa := ν) (measurableSet_nbNullDriftEvent i₀ J c)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_nbNullDriftEvent i₀ J hα hβ hc)] at h
  have huniv : μ Set.univ = ν Set.univ := by
    rw [← Set.preimage_univ (f := (Subtype.val : Ω → NegBinCellSpace J)),
      hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by rw [huniv, measure_univ]⟩
  have hRagg_eq (t : ℤ) (ω : Ω) : reportedAgg J R t ω = reportedAgg J (nbRawR i₀ J) t ω.1 := by
    simp only [reportedAgg_apply, R]
  have hBagg_eq (t : ℤ) (ω : Ω) :
      backlogAgg i₀ B t ω = backlogAgg i₀ (nbRawB i₀ J c) t ω.1 := by
    simp only [backlogAgg_apply, B]
  have hPagg_eq (t : ℤ) (ω : Ω) :
      processedAgg i₀ P t ω = processedAgg i₀ (nbRawP i₀ J c) t ω.1 := by
    simp only [processedAgg_apply, P]
  have hAx : IsClaimsRunoff i₀ J B R P C :=
    { measurable_B := fun i j ↦ (measurable_nbRawB i₀ J c i j).comp measurable_subtype_coe
      measurable_R := fun i j ↦ (measurable_nbRawR i₀ J i j).comp measurable_subtype_coe
      measurable_P := fun i j ↦ (measurable_nbRawP i₀ J c i j).comp measurable_subtype_coe
      measurable_C := fun _ ↦ measurable_const
      zero_before_i₀ := fun i hi j ω ↦ nbRaw_lt_i₀ J c hi j ω.1
      reported_zero_gt_J := fun i j hj ω ↦ nbRawR_gt_J i₀ i hj ω.1
      capacity_pos := fun _ _ _ ↦ hc_pos
      nonneg_R := fun i j ω ↦ nbRawR_nonneg i₀ J i j ω.1
      nonneg_B := fun i j ω ↦ (nbRawB_nbRawP_nonneg i₀ J hc_pos i j ω.1).1
      backlog_zero := fun i ω ↦ nbRawB_zero i₀ J c i ω.1
      nonneg_P := fun i j ω ↦ (nbRawB_nbRawP_nonneg i₀ J hc_pos i j ω.1).2
      closed_claims := fun i hi ω ↦ nbRaw_closed_claims_of_mem_nbNullDriftEvent hc_pos ω.2 hi
      backlog_dynamics := fun i hi j ω ↦ nbRawB_succ J c hi j ω.1
      processed_agg_eq := fun t ht ω ↦ by
        rw [hPagg_eq, hBagg_eq, hRagg_eq]; exact processedAgg_nbRawP_eq_min i₀ J hc_pos ht ω.1 }
  have hLaw_coe : HasLaw (Subtype.val : Ω → NegBinCellSpace J) ν μ :=
    ⟨measurable_subtype_coe.aemeasurable, hmp.map_eq⟩
  have hLaw_R : ∀ i ≥ i₀, ∀ (j : ℕ) (hj : j ≤ J),
      HasLaw (R i j) ((negativeBinomialMeasure (α_vec ⟨j, Nat.lt_succ_of_le hj⟩)
        (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) μ := fun i hi j hj ↦ by
    rw [show R i j = fun ω : Ω ↦ (ω.1 (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ) from
      funext fun ω ↦ nbRawR_of_le hi hj ω.1]
    exact (hasLaw_map (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp
      ((hasLaw_eval_nbRawMeasure hα_nn hβ (i, ⟨j, Nat.lt_succ_of_le hj⟩)).fun_comp hLaw_coe)
  have hLaw_agg : ∀ t ≥ i₀ + (J : ℤ),
      HasLaw (reportedAgg J R t) ((negativeBinomialMeasure (∑ j : Fin (J + 1), α_vec j)
        (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) μ := fun t ht ↦ by
    rw [show reportedAgg J R t = fun ω : Ω ↦ reportedAgg J (nbRawR i₀ J) t ω.1 from
      funext (hRagg_eq t)]
    exact (hasLaw_reportedAgg_nbRawR i₀ J hα_nn hβ ht).fun_comp hLaw_coe
  have hInt_R : ∀ i j, Integrable (R i j) μ := fun i j ↦ by
    by_cases hi : i₀ ≤ i
    · by_cases hj : j ≤ J
      · exact (hLaw_R i hi j hj).integrable (memLp_one_iff_integrable.mp
          (memLp_id_map_cast_negativeBinomialMeasure 1))
      · exact (show R i j = 0 from funext fun ω ↦
          nbRawR_gt_J i₀ i (not_le.mp hj) ω.1).symm ▸ integrable_zero _ _ _
    · exact (show R i j = 0 from funext fun ω ↦
        nbRawR_lt_i₀ J (not_le.mp hi) j ω.1).symm ▸ integrable_zero _ _ _
  have hInt_rep : ∀ t : ℤ, Integrable (reportedAgg J R t) μ := fun t ↦ by
    change Integrable (fun ω ↦ reportedAgg J R t ω) μ; simp_rw [reportedAgg_apply]
    exact integrable_finsetSum _ fun j _ ↦ hInt_R (t - (j : ℤ)) j
  have hProc : IsBacklogFirstSharing μ i₀ J B R P C := by
    refine ⟨fun i hi t ht ↦ ?_⟩
    have hP_eq : P i (t - i).toNat = fun ω ↦
        B i (t - i).toNat ω * backlogProcProb i₀ B C t ω +
          R i (t - i).toNat ω * reportedProcProb i₀ J B R C t ω := by
      ext ω
      have hwait : backlogAgg i₀ B t ω = nbRawAggWait i₀ J c ω.1 (t - i₀).toNat := by
        rw [hBagg_eq]
        conv_lhs => rw [show t = i₀ + ((t - i₀).toNat : ℤ) by omega]
        exact backlogAgg_nbRawB_eq_wait i₀ J hc_pos ω.1 (t - i₀).toNat
      change nbRawP i₀ J c i (t - i).toNat ω.1 = _
      rw [nbRawP_eq J c hi (t - i).toNat ω.1, show i + ((t - i).toNat : ℤ) = t by omega,
        ← hwait, ← hRagg_eq, ← detBacklogProcProb_eq (fun _ _ ↦ rfl) t ω,
        ← detReportedProcProb_eq (fun _ _ ↦ rfl) t ω]
    have hm_FG := sup_le (calF_le hAx t) (calG_le hAx t)
    have hBm : Measurable[calF i₀ J B R P t ⊔ calG B R t] (B i (t - i).toNat) :=
      (measurable_B_calG B R (i := i) (j := (t - i).toNat) (t := t)
        (by omega)).mono le_sup_right le_rfl
    have hRm : Measurable[calF i₀ J B R P t ⊔ calG B R t] (R i (t - i).toNat) :=
      (measurable_R_calG B R (i := i) (j := (t - i).toNat) (t := t)
        (by omega)).mono le_sup_right le_rfl
    have hbm : Measurable[calF i₀ J B R P t ⊔ calG B R t] (backlogProcProb i₀ B C t) :=
      (measurable_backlogProcProb_calF hAx (by omega)).mono le_sup_left le_rfl
    have hrm : Measurable[calF i₀ J B R P t ⊔ calG B R t] (reportedProcProb i₀ J B R C t) :=
      (measurable_reportedProcProb_calF hAx (by omega)).mono le_sup_left le_rfl
    rw [hP_eq]
    exact Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hm_FG
      ((hBm.mul hbm).add (hRm.mul hrm)).stronglyMeasurable
      (hP_eq ▸ integrable_P_of_integrable_reportedAgg hAx (fun s _ ↦ hInt_rep s) i (t - i).toNat)
  have hcoe_m (S : Set (ℤ × Fin (J + 1))) {f : NegBinCellSpace J → ℝ}
      (hf : Measurable[cellBlockSigma J S] f) :
      Measurable[(cellBlockSigma J S).comap Subtype.val] (fun ω : Ω ↦ f ω.1) :=
    hf.comp (measurable_iff_comap_le.mpr le_rfl)
  have h_calH_le (t : ℤ) :
      calH B R P t ≤ (cellBlockSigma J (pastCellSet t J)).comap Subtype.val :=
    (calH_le_iff B R P t _).mpr fun i j hij ↦
      ⟨⟨hcoe_m _ (measurable_nbRawR_past i₀ J hij),
        hcoe_m _ ((measurable_nbRawBP_past i₀ J c i j).1.mono
          (cellBlockSigma_mono (pastCellSet_mono hij J)) le_rfl)⟩,
        hcoe_m _ ((measurable_nbRawBP_past i₀ J c i j).2.mono
          (cellBlockSigma_mono (pastCellSet_mono hij J)) le_rfl)⟩
  have h_fut_le (t : ℤ) :
      futureAggSigma J R C t ≤ (cellBlockSigma J (futureCellSet t J)).comap Subtype.val :=
    (futureAggSigma_le_iff J R C t _).mpr fun s hs ↦
      ⟨(show reportedAgg J R s = fun ω ↦ reportedAgg J (nbRawR i₀ J) s ω.1 from
          funext (hRagg_eq s)).symm ▸
        hcoe_m _ ((measurable_reportedAgg_nbRawR_slice i₀ J s).mono
          (cellBlockSigma_mono (sliceCellSet_subset_futureCellSet hs J)) le_rfl),
        measurable_const⟩
  have h_vec_le (t : ℤ) :
      (⨆ (l : ℕ) (_ : l ≤ J), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance) ≤
        (cellBlockSigma J (sliceCellSet t J)).comap Subtype.val :=
    iSup₂_le fun l hl ↦ measurable_iff_comap_le.mp <| by
      by_cases hi : i₀ ≤ t - (l : ℤ)
      · have hm := hcoe_m (sliceCellSet (t - (l : ℤ) + (l : ℤ)) J)
          (measurable_nbRawR_slice (i₀ := i₀) (J := J) hi hl)
        rwa [show t - (l : ℤ) + (l : ℤ) = t by ring] at hm
      · exact (show R (t - (l : ℤ)) l = 0 from funext fun ω ↦
          nbRawR_lt_i₀ J (not_le.mp hi) l ω.1).symm ▸ measurable_const
  have hIndep_cell (t : ℤ) : Indep ((cellBlockSigma J (sliceCellSet t J)).comap Subtype.val)
      (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) μ :=
    indep_of_indep_of_le_right (indep_comap_mp hmp (cellBlockSigma_le J _) (cellBlockSigma_le J _)
      (indep_cellBlockSigma_of_disjoint hα_nn hβ (disjoint_sliceCellSet_pastCellSet t J)))
      (sup_le (h_calH_le (t - 1)) (measurable_iff_comap_le.mp measurable_const))
  have hIndep_vec : ∀ t ≥ i₀ + (J : ℤ),
      Indep (⨆ (l : ℕ) (_ : l ≤ J), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance)
        (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) μ :=
    fun t _ ↦ indep_of_indep_of_le_left (hIndep_cell t) (h_vec_le t)
  have hIndep_raw_coord : iIndepFun (fun (p : ℤ × Fin (J + 1)) (ω : Ω) ↦ ω.1 p) μ :=
    iIndepFun_comp_mp hmp (fun p ↦ measurable_pi_apply p) (iIndepFun_eval_nbRawMeasure hα_nn hβ)
  have hLaw_coord (p : ℤ × Fin (J + 1)) : HasLaw (fun ω : Ω ↦ ω.1 p)
      (negativeBinomialMeasure (α_vec p.2) (negBinSuccessProb β)) μ :=
    (hasLaw_eval_nbRawMeasure hα_nn hβ p).fun_comp hLaw_coe
  have h_mu_pos : ∀ j ≤ J, 0 < μ_dev j := fun j hj ↦ by
    dsimp only [μ_dev]
    split_ifs
    exact div_pos (hα _) hβ
  have h_tot_eq : totalExpectedReported J μ_dev = (∑ j : Fin (J + 1), α_vec j) / β := by
    rw [totalExpectedReported_apply, ← Fin.sum_univ_eq_sum_range (fun j ↦ μ_dev j) (J + 1),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [μ_dev]
      split_ifs with h'
      · rfl
      · exact absurd (Nat.lt_succ_iff.mp l.isLt) h'
  have h_mean_eq : ∫ ω, reportedAgg J R (i₀ + (J : ℤ)) ω ∂μ = totalExpectedReported J μ_dev := by
    rw [h_tot_eq]; exact integral_of_hasLaw_negBinSuccessProb (hLaw_agg _ le_rfl) hα_tot.le hβ
  have hCondSelf : ∀ i ≥ i₀, ∀ j ≤ J, i₀ + (J : ℤ) ≤ i + (j : ℤ) →
      μ[R i j | MeasurableSpace.comap (reportedAgg J R (i + (j : ℤ))) inferInstance] =ᵐ[μ]
        fun ω ↦ (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i + (j : ℤ)) ω := by
    intro i hi j hj ht
    let t : ℤ := i + (j : ℤ)
    by_cases hJ : J = 0
    · subst hJ; obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [show reportedAgg 0 R (i + (0 : ℕ)) = R i 0 from
          funext fun ω ↦ by simp [reportedAgg_apply],
        show totalExpectedReported 0 μ_dev = μ_dev 0 by simp [totalExpectedReported_apply],
        div_self (ne_of_gt (h_mu_pos 0 le_rfl))]
      simp_rw [one_mul]
      exact Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable
        (measurable_iff_comap_le.mp (hAx.measurable_R i 0))
        (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable (hInt_R i 0)
    · let j₀ : Fin (J + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      let S_other : Finset (Fin (J + 1)) := Finset.univ.erase j₀
      let alt : Fin (J + 1) := ⟨if j = 0 then 1 else 0, by split_ifs <;> omega⟩
      have halt : alt ∈ S_other := Finset.mem_erase.mpr ⟨fun h ↦ by
        have hv := congrArg Fin.val h; simp only [alt, j₀] at hv; split_ifs at hv <;> omega,
        Finset.mem_univ _⟩
      let r₁ : ℝ := α_vec j₀; let r₂ : ℝ := ∑ l ∈ S_other, α_vec l
      have hr₁ : 0 < r₁ := hα j₀
      have hr₂ : 0 < r₂ :=
        lt_of_lt_of_le (hα alt) (Finset.single_le_sum (fun l _ ↦ hα_nn l) halt)
      have hind_slice : iIndepFun (fun (l : Fin (J + 1)) (ω : Ω) ↦ ω.1 (t - (l : ℤ), l)) μ :=
        hIndep_raw_coord.precomp fun _ _ h ↦ congrArg Prod.snd h
      let X : Ω → ℕ := fun ω ↦ ω.1 (t - (j₀ : ℤ), j₀)
      let Y : Ω → ℕ := fun ω ↦ ∑ l ∈ S_other, ω.1 (t - (l : ℤ), l)
      have hXm : Measurable X := (measurable_pi_apply _).comp measurable_subtype_coe
      have hYm : Measurable Y :=
        Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply _).comp measurable_subtype_coe
      have hXY : IndepFun X Y μ := by
        have h := (hind_slice.indepFun_finsetSum_of_notMem₀ (s := S_other) (i := j₀)
          (fun l ↦ ((measurable_pi_apply _).comp measurable_subtype_coe).aemeasurable)
          (Finset.notMem_erase j₀ Finset.univ)).symm
        rwa [show (∑ l ∈ S_other, fun ω : Ω ↦ ω.1 (t - (l : ℤ), l)) = Y from by
          ext ω; simp [Y, Finset.sum_apply]] at h
      have hce := condExp_natCast_left_eq_mul_add_of_negativeBinomial hXm hYm hXY
        (hLaw_coord (t - (j₀ : ℤ), j₀))
        (iIndepFun_hasLaw_sum_negativeBinomialMeasure hind_slice (negBinSuccessProb_pos hβ)
          (negBinSuccessProb_lt_one hβ).le S_other (fun l _ ↦ hα_nn l)
          (fun l _ ↦ hLaw_coord (t - (l : ℤ), l)))
        hr₁ hr₂ (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le
      have hX_eq : (fun ω : Ω ↦ (X ω : ℝ)) = R i j := by
        ext ω; dsimp only [X, R, t, j₀]
        rw [nbRawR_of_le hi hj ω.1, show i + (j : ℤ) - (j : ℤ) = i by ring]
      have hSum_eq : (fun ω : Ω ↦ ((X ω + Y ω : ℕ) : ℝ)) = reportedAgg J R t := by
        ext ω
        rw [Finset.add_sum_erase Finset.univ (fun l : Fin (J + 1) ↦ ω.1 (t - (l : ℤ), l))
            (Finset.mem_univ j₀),
          Nat.cast_sum, reportedAgg_apply, ← Fin.sum_univ_eq_sum_range
            (fun k ↦ R (t - (k : ℤ)) k ω) (J + 1)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl : (l : ℕ) ≤ J := Nat.lt_succ_iff.mp l.isLt
        have hli : i₀ ≤ t - ((l : ℕ) : ℤ) := by omega
        exact (nbRawR_of_le hli hl ω.1).symm
      have hcoef : r₁ / (r₁ + r₂) = μ_dev j / totalExpectedReported J μ_dev := by
        rw [Finset.add_sum_erase Finset.univ α_vec (Finset.mem_univ j₀), h_tot_eq]
        dsimp only [r₁, μ_dev, j₀]
        split_ifs
        field_simp [hβ.ne', hα_tot.ne']
      have hSum_pt (ω : Ω) : ((X ω + Y ω : ℕ) : ℝ) = reportedAgg J R t ω := congrFun hSum_eq ω
      rw [hX_eq, hSum_eq, hcoef] at hce
      simp_rw [hSum_pt] at hce
      exact hce
  have hdisj_fut (t : ℤ) := indep_comap_mp hmp (cellBlockSigma_le J _) (cellBlockSigma_le J _)
    (indep_cellBlockSigma_of_disjoint hα_nn hβ (disjoint_pastCellSet_futureCellSet t J))
  have hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev :=
    { reported_iid := by
        have hblk := iIndep_cellBlockSigma_of_disjoint hα_nn hβ
          (pairwise_disjoint_sliceCellSet (i₀ + (J : ℤ)) J)
        have hraw : iIndepFun (fun n : ℕ ↦ reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + n)) ν :=
          (iIndepFun_iff_iIndep _ _ _).mpr <| iIndep_of_iIndep_of_le hblk fun n ↦
            measurable_iff_comap_le.mp (measurable_reportedAgg_nbRawR_slice i₀ J _)
        rw [show (fun n : ℕ ↦ reportedAgg J R (i₀ + (J : ℤ) + n)) =
            fun (n : ℕ) (ω : Ω) ↦ reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + n) ω.1 from by
          ext n ω; exact hRagg_eq _ ω]
        exact iIndepFun_comp_mp hmp (fun n ↦ measurable_reportedAgg_nbRawR i₀ J _) hraw
      reported_ident := fun n ↦ ⟨(hLaw_agg _ (by omega)).aemeasurable,
        (hLaw_agg _ le_rfl).aemeasurable,
        (hLaw_agg _ (by omega)).map_eq.trans (hLaw_agg _ le_rfl).map_eq.symm⟩
      capacity_iid := iIndepFun_const_real c
      capacity_ident := fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      indep_reported_capacity := by
        rw [show (⨆ n : ℕ, MeasurableSpace.comap (C (i₀ + (J : ℤ) + n)) inferInstance) = ⊥ from
          le_bot_iff.mp (iSup_le fun _ ↦ measurable_iff_comap_le.mp measurable_const)]
        exact indep_bot_right _
      integrable_reported_all := fun t _ ↦ hInt_rep t
      integrable_capacity := integrable_const c
      reported_mean_pos := by rw [h_mean_eq, h_tot_eq]; exact div_pos hα_tot hβ
      reported_mean_lt_capacity := by
        rw [h_mean_eq, h_tot_eq, show (∫ ω, C (i₀ + (J : ℤ)) ω ∂μ) = c by
          simp [C, integral_const, smul_eq_mul, probReal_univ]]; exact hc
      indep_calH_futureAgg := fun t _ ↦
        indep_of_indep_of_le (hdisj_fut t) (h_calH_le t) (h_fut_le t)
      indep_calG_presentCapFutureAgg := fun t _ ↦
        indep_of_indep_of_le (hdisj_fut t) ((calG_le_calH B R P t).trans (h_calH_le t))
          ((presentCapFutureAggSigma_le_iff J R C t _).mpr
            ⟨measurable_const, (futureAggSigma_le_iff J R C t _).mp (h_fut_le t)⟩)
      mu_dev_pos := h_mu_pos
      mu_dev_zero_gt_J := fun j hj ↦ by simp [μ_dev, not_le.mpr hj]
      reported_mean_eq_sum_mu := h_mean_eq
      condExp_reported_calF := fun i hi j hj ht ↦ by
        let t : ℤ := i + (j : ℤ)
        change μ[R i j | calF i₀ J B R P t] =ᵐ[μ]
          fun ω ↦ (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R t ω
        have hm_vec : (cellBlockSigma J (sliceCellSet t J)).comap Subtype.val ≤
            (inferInstance : MeasurableSpace Ω) :=
          fun _ ⟨s, hs, hpre⟩ ↦
            hpre ▸ ((cellBlockSigma_le J _ _ hs).preimage measurable_subtype_coe)
        have hm_past : calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance ≤
            (inferInstance : MeasurableSpace Ω) :=
          sup_le (calH_le hAx (t - 1)) (measurable_iff_comap_le.mp (hAx.measurable_C t))
        have hmR : MeasurableSpace.comap (reportedAgg J R t) inferInstance ≤
            (cellBlockSigma J (sliceCellSet t J)).comap Subtype.val :=
          measurable_iff_comap_le.mp <|
            (show reportedAgg J R t = fun ω ↦ reportedAgg J (nbRawR i₀ J) t ω.1 from
              funext (hRagg_eq t)).symm ▸
            hcoe_m (sliceCellSet t J) (measurable_reportedAgg_nbRawR_slice i₀ J t)
        have hf_vec :
            Measurable[(cellBlockSigma J (sliceCellSet t J)).comap Subtype.val] (R i j) :=
          hcoe_m (sliceCellSet t J) (measurable_nbRawR_slice (i₀ := i₀) (J := J) hi hj)
        have hce_sup := condExp_sup_eq_of_indep hm_vec hm_past hmR (hIndep_cell t) hf_vec
          (hInt_R i j)
        exact (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le
          (measurable_iff_comap_le.mp (measurable_reportedAgg_calF i₀ J B R P le_rfl))
          (calF_le_reportedAgg_sup_past hAx t) (sup_le (hmR.trans hm_vec) hm_past) hce_sup).trans
          (hCondSelf i hi j hj ht)
      condExp_reported_self := hCondSelf }
  have hPosBacklog : 0 < μ.real {ω | 0 < backlogAgg i₀ B (i₀ + (J : ℤ) + 1) ω} :=
    negBin_positive_backlog_prob hAx (fun _ _ ↦ rfl) hα_tot hβ (hLaw_agg (i₀ + (J : ℤ)) le_rfl)
  exact ⟨Ω, inferInstance, μ, B, R, P, C, μ_dev, hμ_prob, hAx, hProc, hStat, hIndep_vec,
    fun _ _ ↦ rfl, fun _ ↦ rfl, hLaw_R, hLaw_agg, hPosBacklog⟩

/-- Section 6 paper calibration instantiation (`J = 3`, `α_vec = ![1, 3/5, 3/10, 1/10]`,
`β = 2/1000`, `c = 1200`): constructs a concrete probability space jointly satisfying every
runoff, backlog-first sharing, stationarity, cell-vector independence, Section 6 moment/CV
identity, and strictly positive backlog probability at `t = i₀ + 4`. -/
theorem negBin_section6_calibration_joint_witness (i₀ : ℤ) :
    let α_vec : Fin 4 → ℝ := ![1, 3 / 5, 3 / 10, 1 / 10]
    let c : ℝ := 1200
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (μ_dev : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsClaimsRunoff i₀ 3 B R P C ∧
      IsBacklogFirstSharing μ i₀ 3 B R P C ∧
      IsStationaryClaimsRunoff μ i₀ 3 B R P C μ_dev ∧
      (∀ t ≥ i₀ + 3,
        Indep (⨆ (l : ℕ) (_ : l ≤ 3), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance)
          (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) μ) ∧
      (∀ t ω, C t ω = c) ∧
      (∑ j : Fin 4, α_vec j = 2) ∧
      (μ_dev 0, μ_dev 1, μ_dev 2, μ_dev 3) = (500, 300, 150, 50) ∧
      (∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ = 1000) ∧
      (variance (reportedAgg 3 R (i₀ + 3)) μ = 501000) ∧
      (0.70 < Real.sqrt (variance (reportedAgg 3 R (i₀ + 3)) μ) /
        ∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ ∧
        Real.sqrt (variance (reportedAgg 3 R (i₀ + 3)) μ) /
          ∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ < 0.71) ∧
      0 < μ.real {ω | 0 < backlogAgg i₀ B (i₀ + 3 + 1) ω} := by
  intro α_vec c
  let β : ℝ := 2 / 1000
  have hα : ∀ j : Fin 4, 0 < α_vec j := fun j ↦ by fin_cases j <;> norm_num [α_vec]
  have hsum : ∑ j : Fin 4, α_vec j = 2 := by norm_num [α_vec, Fin.sum_univ_four]
  have hc : (∑ j : Fin 4, α_vec j) / β < c := by rw [hsum]; norm_num [β, c]
  obtain ⟨Ω, _, μ, B, R, P, C, μ_dev, hprob, hAx, hProc, hStat, hInd, hC, hμ, _, hAgg, hPos⟩ :=
    negBin_claimsRunoff_joint_witness i₀ 3 α_vec hα (by norm_num [β] : 0 < β) hc
  have hLaw := hAgg (i₀ + 3) le_rfl
  rw [hsum] at hLaw
  have hmean : ∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ = 1000 := by
    rw [integral_of_hasLaw_negBinSuccessProb hLaw (by norm_num) (by norm_num [β])]; norm_num [β]
  have hvar : variance (reportedAgg 3 R (i₀ + 3)) μ = 501000 := by
    rw [(variance_of_hasLaw_negBinSuccessProb hLaw (by norm_num) (by norm_num [β])).1]
    norm_num [β]
  have hcv := cv_of_hasLaw_negBinSuccessProb hLaw (by norm_num) (by norm_num [β])
  have hcv_low : (0.70 : ℝ) <
      Real.sqrt (variance (reportedAgg 3 R (i₀ + 3)) μ) / ∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ := by
    change (0.70 : ℝ) < Real.sqrt (variance _ μ) / μ[reportedAgg 3 R (i₀ + 3)]
    rw [hcv.1, show (0.70 : ℝ) = Real.sqrt (0.70 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [β])
  have hcv_high :
      Real.sqrt (variance (reportedAgg 3 R (i₀ + 3)) μ) / ∫ ω, reportedAgg 3 R (i₀ + 3) ω ∂μ <
        0.71 := by
    change Real.sqrt (variance _ μ) / μ[reportedAgg 3 R (i₀ + 3)] < 0.71
    rw [hcv.1, show (0.71 : ℝ) = Real.sqrt (0.71 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num [β]) (by norm_num [β])
  have hsplit : (μ_dev 0, μ_dev 1, μ_dev 2, μ_dev 3) = (500, 300, 150, 50) := by
    simp only [hμ, α_vec]; norm_num [β]
  exact ⟨Ω, inferInstance, μ, B, R, P, C, μ_dev, hprob, hAx, hProc, hStat, hInd, hC, hsum, hsplit,
    hmean, hvar, ⟨hcv_low, hcv_high⟩, hPos⟩

end NegBinJointWitness

end Papers.arxiv_2409_09091
