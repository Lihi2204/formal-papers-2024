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

public import Papers.arxiv_2409_09091.BacklogExpectations

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# General-Lag Conditional Backlog Expectations and Past-Cell Proportionality

This module formalizes the general-lag ($k \ge 0$) conditional backlog expectations of Section 5
of Lindskog and Wüthrich (`arXiv:2409.09091v1`): a sufficient independence condition for the
past-cell conditional proportionality hypothesis `hCellPast`, the repaired Theorem 5.6 in both
$\mathcal{E}_\tau$- and $\mathcal{G}_\tau$-conditioned forms, the simplification for future
occurrence periods $i > \tau$, and the repaired Corollary 5.9 under deterministic capacity.

## Main declarations

- `Papers.«arxiv-2409.09091».condExp_reported_calF_sup_calG_of_indep`:
  sufficient independence condition deriving `hCellPast` from independence of period-`t` cell
  reportings and `calH_{t-1} ⊔ σ(C_t)`.
- `Papers.«arxiv-2409.09091».thm_cond_backlog_exp`,
  `Papers.«arxiv-2409.09091».thm_cond_backlog_exp_calG`,
  `Papers.«arxiv-2409.09091».thm_cond_backlog_exp_of_lt`:
  repaired general-lag Theorem 5.6 and the future-occurrence case `τ < i`.
- `Papers.«arxiv-2409.09091».cor_cond_backlog_exp`:
  repaired general-lag Corollary 5.9 under deterministic capacity `C_t = c`.

## Source correspondence

- `Backlog_v5.tex:616-661` (`\label{thm:cond_backlog_exp}`, `\label{cor:cond_backlog_exp}`):
  `thm_cond_backlog_exp`, `thm_cond_backlog_exp_calG`, `thm_cond_backlog_exp_of_lt`,
  `cor_cond_backlog_exp`, `condExp_reported_calF_sup_calG_of_indep`.

Note on source statements:
1. Equations `(19)`–`(20)` of Theorem 5.6 (`Backlog_v5.tex:625-626`) factor
   $\mathbb{E}[F_\tau \prod_{l=1}^k G_{\tau+l} \mid \mathcal{E}_\tau]$ and
   $\mathbb{E}[G_\tau \prod_{l=1}^k G_{\tau+l} \mid \mathcal{E}_\tau]$ into products of
   conditional expectations when $C_\tau$ is random, which does not hold in general. The repaired
   results retain the joint conditional expectations, which factor as stated in Corollary 5.9 when
   $C_t = c$ is constant.
2. `Assumption 5.1(ii)` (`Backlog_v5.tex:459`) only conditions $R_{i,j}$ on $\mathcal{F}_{i+j}$
   and $R_{i+j}$, which does not control $\mathbb{E}[R_{i,j} \mid \mathcal{F}_{i+j} \vee
   \mathcal{G}_\tau]$ for $\tau < i+j$; general-lag theorems therefore assume `hCellPast`, which
   `condExp_reported_calF_sup_calG_of_indep` derives under standard cell independence.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

section ConditionalBacklogExpectations

private abbrev reportedVecSigma {Ω : Type*} (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    MeasurableSpace Ω :=
  ⨆ (l : ℕ) (_ : l ≤ J), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance

private abbrev pastSystemCapSigma {Ω : Type*} (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    MeasurableSpace Ω :=
  calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance

private abbrev reportedAggSigma {Ω : Type*} (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (reportedAgg J R t) inferInstance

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
    (MeasurableSpace.isPiSystem_inter_measurableSet m_R m_past)
    (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    let indB : Ω → ℝ := B.indicator fun _ ↦ (1 : ℝ)
    have hB_m : MeasurableSet B := hm_past _ hB
    have hA_m : MeasurableSet A := hm_R_le _ hA
    have h_indB_m : Measurable[m_past] indB := measurable_const.indicator hB
    have hrect : ∀ φ : Ω → ℝ,
        ∫ x in A ∩ B, φ x ∂μ = ∫ x, (A.indicator φ x) * indB x ∂μ := by
      intro φ
      have hfn : (fun x ↦ A.indicator φ x * indB x) = (A ∩ B).indicator φ := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [indB, hxA, hxB]
      rw [hfn, integral_indicator (hA_m.inter hB_m)]
    have hmul_ind : ∀ φ : Ω → ℝ, Measurable[m_vec] φ →
        ∫ x, φ x * indB x ∂μ = (∫ x, φ x ∂μ) * ∫ x, indB x ∂μ := fun φ hφ ↦
      ((IndepFun_iff_Indep _ _ μ).mpr (indep_of_indep_of_le hInd
        (measurable_iff_comap_le.mp hφ)
        (measurable_iff_comap_le.mp h_indB_m))).integral_mul_eq_mul_integral
        (hφ.mono hm_vec le_rfl).aestronglyMeasurable
        (h_indB_m.mono hm_past le_rfl).aestronglyMeasurable
    have hg_m : Measurable[m_vec] (A.indicator g) :=
      (stronglyMeasurable_condExp.measurable.mono hmR le_rfl).indicator (hmR _ hA)
    have hf_m : Measurable[m_vec] (A.indicator f) := hf.indicator (hmR _ hA)
    rw [hrect g, hrect f, hmul_ind _ hg_m, hmul_ind _ hf_m,
      integral_indicator hA_m, integral_indicator hA_m,
      setIntegral_condExp hm_R_le hint hA]
  · intro u hu h_u
    have hg_int : Integrable g μ := integrable_condExp
    linarith [integral_add_compl₀ (hm_sup_le _ hu).nullMeasurableSet hg_int,
      integral_add_compl₀ (hm_sup_le _ hu).nullMeasurableSet hint,
      (integral_condExp hm_R_le : ∫ x, g x ∂μ = ∫ x, f x ∂μ)]
  · intro ts hdisj htm hi_seq
    have hg_int : Integrable g μ := integrable_condExp
    exact (hasSum_integral_iUnion (fun k ↦ hm_sup_le _ (htm k)) hdisj hg_int.integrableOn).unique
      ((funext hi_seq : (fun k ↦ ∫ x in ts k, g x ∂μ) = fun k ↦ ∫ x in ts k, f x ∂μ) ▸
        hasSum_integral_iUnion (fun k ↦ hm_sup_le _ (htm k)) hdisj hint.integrableOn)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}

/-- Sufficient condition deriving the past-cell conditional proportionality hypothesis `hCellPast`
whenever the period-`t` reporting vector `(R_{t-l, l})_{l ≤ J}` is independent of
`calH_{t-1} ⊔ σ(C_t)`. -/
theorem condExp_reported_calF_sup_calG_of_indep [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (hIndep : ∀ t ≥ i₀ + (J : ℤ),
      Indep (⨆ (l : ℕ) (_ : l ≤ J), MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance)
        (calH B R P (t - 1) ⊔ MeasurableSpace.comap (C t) inferInstance) μ)
    {i : ℤ} (hi : i₀ ≤ i) {j : ℕ} (hj : j ≤ J) {t_p : ℤ}
    (htp : i₀ + (J : ℤ) ≤ t_p) (hlt : t_p < i + (j : ℤ)) :
    μ[R i j | calF i₀ J B R P (i + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
      (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i + (j : ℤ)) ω := by
  let t : ℤ := i + (j : ℤ)
  have ht : i₀ + (J : ℤ) ≤ t := by omega
  have hm_vec : reportedVecSigma J R t ≤ mΩ := by
    simp only [reportedVecSigma, iSup_le_iff, ← measurable_iff_comap_le]
    exact fun l _ ↦ hAx.measurable_R (t - (l : ℤ)) l
  have hm_past : pastSystemCapSigma B R P C t ≤ mΩ :=
    sup_le (calH_le hAx (t - 1)) (measurable_iff_comap_le.mp (hAx.measurable_C t))
  have hmR_vec : reportedAggSigma J R t ≤ reportedVecSigma J R t := by
    rw [← measurable_iff_comap_le, reportedAgg_def]
    refine Finset.measurable_sum _ fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun (l : ℕ) _ ↦
      MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance) l (by omega))
  have hm_mid_le :
      calF i₀ J B R P t ⊔ calG B R t_p ≤ reportedAggSigma J R t ⊔ pastSystemCapSigma B R P C t := by
    have hH_le :
        calH B R P (t - 1) ≤ reportedAggSigma J R t ⊔ pastSystemCapSigma B R P C t :=
      le_sup_left.trans le_sup_right
    refine sup_le ?_ ?_
    · rw [calF_le_iff]
      intro s hs
      by_cases hst : s < t
      · have hs1 : s ≤ t - 1 := by omega
        exact ⟨⟨(measurable_reportedAgg_calF i₀ J B R P hs1).mono
            ((calF_le_calH i₀ J B R P (t - 1)).trans hH_le) le_rfl,
          (measurable_backlogAgg_calF i₀ J B R P hs1).mono
            ((calF_le_calH i₀ J B R P (t - 1)).trans hH_le) le_rfl⟩,
          (measurable_processedAgg_calF i₀ J B R P hs1).mono
            ((calF_le_calH i₀ J B R P (t - 1)).trans hH_le) le_rfl⟩
      · have hseq : s = t := by omega
        subst hseq
        have hRmeas : Measurable[reportedAggSigma J R t ⊔ pastSystemCapSigma B R P C t]
            (reportedAgg J R t) :=
          (measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl
        have hBmeas : Measurable[reportedAggSigma J R t ⊔ pastSystemCapSigma B R P C t]
            (backlogAgg i₀ B t) := by
          have hb := measurable_backlogAgg_add_one_calF hAx (t - 1)
          rw [show (t - 1 : ℤ) + 1 = t by omega] at hb
          exact hb.mono ((calF_le_calH i₀ J B R P (t - 1)).trans hH_le) le_rfl
        have hCmeas : Measurable[reportedAggSigma J R t ⊔ pastSystemCapSigma B R P C t] (C t) :=
          (measurable_iff_comap_le.mpr le_rfl).mono (le_sup_right.trans le_sup_right) le_rfl
        have hPeq : processedAgg i₀ P t =
            fun ω ↦ min (backlogAgg i₀ B t ω + reportedAgg J R t ω) (C t ω) :=
          funext (hAx.processed_agg_eq t (by omega))
        refine ⟨⟨hRmeas, hBmeas⟩, ?_⟩
        rw [hPeq]
        exact (hBmeas.add hRmeas).min hCmeas
    · exact ((calG_mono B R (by omega : t_p ≤ t - 1)).trans (calG_le_calH B R P (t - 1))).trans
        (le_sup_left.trans le_sup_right)
  have hmR_mid : reportedAggSigma J R t ≤ calF i₀ J B R P t ⊔ calG B R t_p :=
    (measurable_iff_comap_le.mp (measurable_reportedAgg_calF i₀ J B R P le_rfl)).trans le_sup_left
  have hR_mvec : Measurable[reportedVecSigma J R t] (R i j) := by
    have heq : R i j = R (t - (j : ℤ)) j := by simp [t]
    rw [heq]
    exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun (l : ℕ) _ ↦
      MeasurableSpace.comap (R (t - (l : ℤ)) l) inferInstance) j hj)
  have hsup_eq := condExp_sup_eq_of_indep hm_vec hm_past hmR_vec (hIndep t ht) hR_mvec
    (hStat.integrable_R hAx i j)
  have hsand := TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le hmR_mid hm_mid_le
    (sup_le (hmR_vec.trans hm_vec) hm_past) hsup_eq
  exact hsand.trans (hStat.condExp_reported_self i hi j hj ht)

private lemma condExp_tower_calG (μ : Measure Ω)
    [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C) (t τ : ℤ) (Z : Ω → ℝ) :
    μ[μ[Z | calF i₀ J B R P t ⊔ calG B R τ] | calG B R τ] =ᵐ[μ] μ[Z | calG B R τ] :=
  condExp_condExp_of_le le_sup_right (sup_le (calF_le hAx t) (calG_le hAx τ))

private lemma condExp_backlog_succ_mul_future_step [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ)
    {k : ℕ} (hk : 1 ≤ k) (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω)
    {Y : Ω → ℝ} (hYm : Measurable[futureSystemSigma i₀ J B R C (τ + (k : ℤ))] Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) * Y | calG B R τ] =ᵐ[μ]
      (if i ≤ τ + (k : ℤ) - 1 then
        μ[B i ((τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1) *
          (fun ω ↦ backlogRetention i₀ B C (τ + (k : ℤ)) ω * Y ω) | calG B R τ]
      else 0) +
      (if τ + (k : ℤ) ≤ i + (J : ℤ) then
        fun ω ↦ (μ_dev (τ - i + (k : ℤ)).toNat / totalExpectedReported J μ_dev) *
          μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (k : ℤ)) ω' * Y ω' |
            calE i₀ J B R τ] ω
      else 0) := by
  let t : ℤ := τ + (k : ℤ)
  let j : ℕ := (τ - i + (k : ℤ)).toNat
  have hτt : τ < t := by omega
  have hti₀ : i₀ ≤ t := by omega
  have ht : i₀ + (J : ℤ) ≤ t := by omega
  have hij : i + (j : ℤ) = t := by simp only [j, t]; omega
  have hmF_mid : calF i₀ J B R P t ≤ calF i₀ J B R P t ⊔ calG B R τ := le_sup_left
  have hm_mid_H : calF i₀ J B R P t ⊔ calG B R τ ≤ calH B R P t :=
    sup_le (calF_le_calH i₀ J B R P t) ((calG_mono B R hτt.le).trans (calG_le_calH B R P t))
  have hm_mid_FG : calF i₀ J B R P t ⊔ calG B R τ ≤ calF i₀ J B R P t ⊔ calG B R t :=
    sup_le le_sup_left (le_sup_right.trans' (calG_mono B R hτt.le))
  have hmFG_le : calF i₀ J B R P t ⊔ calG B R t ≤ mΩ := sup_le (calF_le hAx t) (calG_le hAx t)
  have hYa : Measurable Y := hYm.mono (futureSystemSigma_le hAx t) le_rfl
  have hYint : Integrable Y μ := integrable_of_mem_Icc hYa hYb
  have hBm1 : Measurable[calH B R P t] (B i (j + 1)) := by
    have h := measurable_B_succ_calH hAx i j; rwa [hij] at h
  have hBint1 : Integrable (B i (j + 1)) μ := hStat.integrable_B hAx i (j + 1)
  have hsplit := condExp_mul_futureSystemSigma_of_bdd hAx hStat ht hmF_mid hm_mid_H hBm1 hYm
    hBint1 hYb
  have hGmeasF : Measurable[calF i₀ J B R P t] (backlogRetention i₀ B C t) :=
    measurable_backlogRetention_calF hAx hti₀
  have hGb : ∀ ω, backlogRetention i₀ B C t ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨backlogRetention_nonneg hAx hti₀ ω, backlogRetention_le_one hAx hti₀ ω⟩
  have hUmeasF : Measurable[calF i₀ J B R P t] (reportedUnprocProb i₀ J B R C t) :=
    measurable_reportedUnprocProb_calF hAx hti₀
  have hUb : ∀ ω, reportedUnprocProb i₀ J B R C t ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨reportedUnprocProb_nonneg hAx t ω, reportedUnprocProb_le_one hAx t ω⟩
  have hFmeasF : Measurable[calF i₀ J B R P t] (unprocessedReported i₀ J B R C t) :=
    measurable_unprocessedReported_calF hAx hti₀
  have hFint : Integrable (unprocessedReported i₀ J B R C t) μ :=
    integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all hti₀
  have hBint0 : Integrable (B i j) μ := hStat.integrable_B hAx i j
  have hRint0 : Integrable (R i j) μ := hStat.integrable_R hAx i j
  have hPint0 : Integrable (P i j) μ := hStat.integrable_P hAx i j
  have hnat : (t - i).toNat = j := by simp only [j, t]; omega
  have hstep := condExp_backlog_succ_eq hAx hProc hi (by omega : i ≤ t)
    (hnat ▸ hBint0) (hnat ▸ hRint0) (hnat ▸ hPint0)
  simp only [hnat] at hstep
  have hBGint : Integrable (B i j * backlogRetention i₀ B C t) μ :=
    integrable_mul_of_mem_Icc hBint0 (hGmeasF.mono (calF_le hAx t) le_rfl) hGb
  have hRUint : Integrable (R i j * reportedUnprocProb i₀ J B R C t) μ :=
    integrable_mul_of_mem_Icc hRint0 (hUmeasF.mono (calF_le hAx t) le_rfl) hUb
  have hce_mid : μ[B i (j + 1) | calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      μ[B i j * backlogRetention i₀ B C t | calF i₀ J B R P t ⊔ calG B R τ] +
        μ[R i j * reportedUnprocProb i₀ J B R C t | calF i₀ J B R P t ⊔ calG B R τ] :=
    (condExp_condExp_of_le hm_mid_FG hmFG_le).symm.trans
      ((condExp_congr_ae hstep).trans (condExp_add hBGint hRUint (calF i₀ J B R P t ⊔ calG B R τ)))
  have hBG_pull : μ[B i j * backlogRetention i₀ B C t | calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      μ[B i j | calF i₀ J B R P t ⊔ calG B R τ] * backlogRetention i₀ B C t :=
    condExp_mul_of_stronglyMeasurable_right
      (hGmeasF.mono hmF_mid le_rfl).stronglyMeasurable hBGint hBint0
  have hRU_pull : μ[R i j * reportedUnprocProb i₀ J B R C t | calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      μ[R i j | calF i₀ J B R P t ⊔ calG B R τ] * reportedUnprocProb i₀ J B R C t :=
    condExp_mul_of_stronglyMeasurable_right
      (hUmeasF.mono hmF_mid le_rfl).stronglyMeasurable hRUint hRint0
  have hBG_H : Measurable[calH B R P t] (B i j * backlogRetention i₀ B C t) :=
    (measurable_B_calH B R P hij.le).mul (hGmeasF.mono (calF_le_calH i₀ J B R P t) le_rfl)
  have hsplit_BG := condExp_mul_futureSystemSigma_of_bdd hAx hStat ht hmF_mid hm_mid_H hBG_H hYm
    hBGint hYb
  have hBG_mid : μ[B i j * (fun ω ↦ backlogRetention i₀ B C t ω * Y ω) |
      calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      (μ[B i j | calF i₀ J B R P t ⊔ calG B R τ] * backlogRetention i₀ B C t) *
        μ[Y | calF i₀ J B R P t ⊔ calG B R τ] := by
    have hassoc : B i j * (fun ω ↦ backlogRetention i₀ B C t ω * Y ω) =
        (B i j * backlogRetention i₀ B C t) * Y := by
      ext ω; simp only [Pi.mul_apply]; ring
    rw [hassoc]
    exact hsplit_BG.trans (Filter.EventuallyEq.mul hBG_pull .rfl)
  have hFY_pull : μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω |
      calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      unprocessedReported i₀ J B R C t * μ[Y | calF i₀ J B R P t ⊔ calG B R τ] :=
    condExp_mul_of_stronglyMeasurable_left (hFmeasF.mono hmF_mid le_rfl).stronglyMeasurable
      (integrable_mul_of_mem_Icc hFint hYa hYb) hYint
  have htower_G := (condExp_tower_calG μ hAx t τ (B i (j + 1) * Y)).symm
  have hFY_int : Integrable (fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω) μ :=
    integrable_mul_of_mem_Icc hFint hYa hYb
  have hFY_fut : Measurable[futureSystemSigma i₀ J B R C τ]
      (fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω) :=
    (measurable_unprocessedReported_futureSystemSigma i₀ J B R C hτt).mul
      (hYm.mono (by
        rw [futureSystemSigma_le_iff]
        intro s hs
        exact (futureSystemSigma_le_iff i₀ J B R C τ _).mp le_rfl s (by omega)) le_rfl)
  have hFY_calE : μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω | calG B R τ] =ᵐ[μ]
      μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω | calE i₀ J B R τ] :=
    condExp_calG_eq_calE_futureSystemSigma hAx hStat hτ hFY_fut hFY_int
  have hmid_eq : μ[B i (j + 1) * Y | calF i₀ J B R P t ⊔ calG B R τ] =ᵐ[μ]
      μ[B i j * (fun ω ↦ backlogRetention i₀ B C t ω * Y ω) | calF i₀ J B R P t ⊔ calG B R τ] +
        if τ + (k : ℤ) ≤ i + (J : ℤ) then
          (μ_dev j / totalExpectedReported J μ_dev) •
            μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω | calF i₀ J B R P t ⊔ calG B R τ]
        else 0 := by
    by_cases hjJ : τ + (k : ℤ) ≤ i + (J : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjJ h]
      have hj_le : j ≤ J := by omega
      have hcell := hCellPast i hi j hj_le τ hτ (by omega)
      simp only [hij] at hcell
      filter_upwards [hsplit, hce_mid, hBG_pull, hRU_pull, hBG_mid, hFY_pull, hcell] with
        ω h1 h2 h3 h4 h5 h6 h7
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 ⊢
      rw [h1, h2, h3, h4, h7, h5, h6, unprocessedReported_apply]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjJ]
      have hR0 : R i j = 0 := funext fun ω ↦ hAx.reported_zero_gt_J i j (by omega) ω
      have hceR0 : μ[R i j | calF i₀ J B R P t ⊔ calG B R τ] = 0 := by rw [hR0]; exact condExp_zero
      filter_upwards [hsplit, hce_mid, hBG_pull, hRU_pull, hBG_mid] with ω h1 h2 h3 h4 h5
      simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, hceR0, Pi.zero_apply, zero_mul, add_zero, h5, add_zero]
  by_cases hik1 : i ≤ τ + (k : ℤ) - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik1 h]
    have hj_succ : j = (τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1 := by simp only [j]; omega
    rw [show (τ - i + (k : ℤ)).toNat = (τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1 by omega]
    rw [hj_succ] at htower_G hmid_eq
    by_cases hjJ : τ + (k : ℤ) ≤ i + (J : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjJ h] at hmid_eq ⊢
      have htower1 := condExp_tower_calG μ hAx t τ (B i ((τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1) *
        fun ω ↦ backlogRetention i₀ B C t ω * Y ω)
      have htower2 := condExp_tower_calG μ hAx t τ
        (fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω)
      have hcongr := htower_G.trans (condExp_congr_ae hmid_eq)
      have hadd' := condExp_add
        (integrable_condExp : Integrable (μ[B i ((τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1) *
          (fun ω ↦ backlogRetention i₀ B C t ω * Y ω) | calF i₀ J B R P t ⊔ calG B R τ]) μ)
        ((integrable_condExp : Integrable (μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω |
          calF i₀ J B R P t ⊔ calG B R τ]) μ).smul (μ_dev j / totalExpectedReported J μ_dev))
        (calG B R τ)
      have hsmul' := condExp_smul (μ := μ) (μ_dev j / totalExpectedReported J μ_dev)
        (μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω | calF i₀ J B R P t ⊔ calG B R τ])
        (calG B R τ)
      rw [hj_succ] at hadd' hsmul'
      filter_upwards [hcongr, hadd', hsmul', htower1, htower2, hFY_calE] with ω hc ha hs ht1 ht2 he
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ha hs ht1 ht2 ⊢
      rw [hc, ha, hs, ht1, ht2, he]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjJ] at hmid_eq ⊢
      have htower1 := condExp_tower_calG μ hAx t τ (B i ((τ - i + ((k - 1 : ℕ) : ℤ)).toNat + 1) *
        fun ω ↦ backlogRetention i₀ B C t ω * Y ω)
      have hcongr := htower_G.trans (condExp_congr_ae hmid_eq)
      filter_upwards [hcongr, htower1] with ω hc ht1
      simp only [add_zero, Pi.add_apply, Pi.zero_apply] at hc ⊢
      rw [hc, ht1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik1]
    have hj0 : j = 0 := by simp only [j]; omega
    have hB0 : B i j = 0 := by rw [hj0]; exact funext (hAx.backlog_zero i)
    have hterm1_zero : B i j * (fun ω ↦ backlogRetention i₀ B C t ω * Y ω) = 0 := by
      rw [hB0]; simp
    rw [hterm1_zero, condExp_zero, zero_add] at hmid_eq
    have hjJ : τ + (k : ℤ) ≤ i + (J : ℤ) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hjJ h] at hmid_eq ⊢
    have htower2 := condExp_tower_calG μ hAx t τ
      (fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω)
    have hsmul' := condExp_smul (μ := μ) (μ_dev j / totalExpectedReported J μ_dev)
      (μ[fun ω ↦ unprocessedReported i₀ J B R C t ω * Y ω | calF i₀ J B R P t ⊔ calG B R τ])
      (calG B R τ)
    have hcongr := htower_G.trans (condExp_congr_ae hmid_eq)
    filter_upwards [hcongr, hsmul', htower2, hFY_calE] with ω hc hs ht2 he
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul] at hc hs ht2 ⊢
    rw [hc, hs, ht2, he]

private lemma condExp_backlog_prod_retention [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ)
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω)
    (k M : ℕ) (hkM : k ≤ M) (hik : i ≤ τ + (k : ℤ)) :
    μ[fun ω ↦ B i ((τ - i + (k : ℤ)).toNat + 1) ω *
        ∏ l ∈ Finset.Icc (k + 1) M, backlogRetention i₀ B C (τ + (l : ℤ)) ω | calG B R τ] =ᵐ[μ]
      fun ω ↦
        (∑ m ∈ Finset.Icc 1 k,
          if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
              μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
                ∏ l ∈ Finset.Icc (m + 1) M,
                  backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
          else 0) +
        (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
          (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' *
              ∏ l ∈ Finset.Icc 1 M,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
         else 0) +
        (if i ≤ τ then
          B i (τ - i).toNat ω *
            μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
              ∏ l ∈ Finset.Icc 1 M,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
         else 0) := by
  induction k with
  | zero =>
    have hiτ : i ≤ τ := by omega
    let Y₀ : Ω → ℝ := fun ω ↦ ∏ l ∈ Finset.Icc 1 M, backlogRetention i₀ B C (τ + (l : ℤ)) ω
    have hY₀m : Measurable[futureSystemSigma i₀ J B R C τ] Y₀ :=
      measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc 1 M) fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; omega
    have hY₀b : ∀ ω, Y₀ ω ∈ Set.Icc (0 : ℝ) 1 :=
      prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
    have hY₀a : Measurable Y₀ := hY₀m.mono (futureSystemSigma_le hAx τ) le_rfl
    have hY₀int : Integrable Y₀ μ := integrable_of_mem_Icc hY₀a hY₀b
    have hBm1 : Measurable[calH B R P τ] (B i ((τ - i).toNat + 1)) := by
      have h := measurable_B_succ_calH hAx i (τ - i).toNat
      rwa [show i + ((τ - i).toNat : ℤ) = τ by omega] at h
    have hBint1 : Integrable (B i ((τ - i).toNat + 1)) μ :=
      hStat.integrable_B hAx i ((τ - i).toNat + 1)
    have hsplit := condExp_mul_futureSystemSigma_of_bdd hAx hStat hτ le_sup_left
      (sup_le (calF_le_calH i₀ J B R P τ) (calG_le_calH B R P τ)) hBm1 hY₀m hBint1 hY₀b
    have hBint0 : Integrable (B i (τ - i).toNat) μ := hStat.integrable_B hAx i (τ - i).toNat
    have hRint0 : Integrable (R i (τ - i).toNat) μ := hStat.integrable_R hAx i (τ - i).toNat
    have hPint0 : Integrable (P i (τ - i).toNat) μ := hStat.integrable_P hAx i (τ - i).toNat
    have hstep := condExp_backlog_succ_eq_unprocessed hAx hProc hi hiτ hBint0 hRint0 hPint0
    have hGmeasF : Measurable[calF i₀ J B R P τ] (backlogRetention i₀ B C τ) :=
      measurable_backlogRetention_calF hAx (by omega)
    have hGb : ∀ ω, backlogRetention i₀ B C τ ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
      ⟨backlogRetention_nonneg hAx (by omega) ω, backlogRetention_le_one hAx (by omega) ω⟩
    have hFmeasF : Measurable[calF i₀ J B R P τ] (unprocessedReported i₀ J B R C τ) :=
      measurable_unprocessedReported_calF hAx (by omega)
    have hFint : Integrable (unprocessedReported i₀ J B R C τ) μ :=
      integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all
        (by omega)
    have hBmeasG : Measurable[calG B R τ] (B i (τ - i).toNat) :=
      measurable_B_calG B R (by omega : i + ((τ - i).toNat : ℤ) ≤ τ)
    have hRdiv_measG :
        Measurable[calG B R τ] (fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) :=
      (measurable_R_calG B R (by omega : i + ((τ - i).toNat : ℤ) ≤ τ)).div
        ((measurable_reportedAgg_calE i₀ J B R le_rfl).mono (calE_le_calG i₀ J B R τ) le_rfl)
    have hG_Y₀_meas : Measurable[calE i₀ J B R τ ⊔ presentCapFutureAggSigma J R C τ]
        (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω) :=
      (measurable_backlogRetention_calE_sup_presentCap i₀ J B R C τ).mul
        (hY₀m.mono (futureSystemSigma_le_calE_sup_presentCap hAx (by omega)) le_rfl)
    have hG_Y₀_b : ∀ ω, backlogRetention i₀ B C τ ω * Y₀ ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
      ⟨mul_nonneg (hGb ω).1 (hY₀b ω).1,
        (mul_le_of_le_one_left (hY₀b ω).1 (hGb ω).2).trans (hY₀b ω).2⟩
    have hG_Y₀_int : Integrable (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω) μ :=
      integrable_of_mem_Icc (hG_Y₀_meas.mono (sup_le (calE_le hAx τ)
        (presentCapFutureAggSigma_le hAx τ)) le_rfl) hG_Y₀_b
    have hF_Y₀_meas : Measurable[calE i₀ J B R τ ⊔ presentCapFutureAggSigma J R C τ]
        (fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω) :=
      (measurable_unprocessedReported_calE_sup_presentCap i₀ J B R C τ).mul
        (hY₀m.mono (futureSystemSigma_le_calE_sup_presentCap hAx (by omega)) le_rfl)
    have hF_Y₀_int : Integrable (fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω) μ :=
      integrable_mul_of_mem_Icc hFint hY₀a hY₀b
    have hleF : calF i₀ J B R P τ ≤ calF i₀ J B R P τ ⊔ calG B R τ := le_sup_left
    have hleG : calG B R τ ≤ calF i₀ J B R P τ ⊔ calG B R τ := le_sup_right
    have hGY_pull : μ[fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω |
        calF i₀ J B R P τ ⊔ calG B R τ] =ᵐ[μ]
        backlogRetention i₀ B C τ * μ[Y₀ | calF i₀ J B R P τ ⊔ calG B R τ] :=
      condExp_mul_of_stronglyMeasurable_left (hGmeasF.mono hleF le_rfl).stronglyMeasurable
        hG_Y₀_int hY₀int
    have hFY_pull : μ[fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω |
        calF i₀ J B R P τ ⊔ calG B R τ] =ᵐ[μ]
        unprocessedReported i₀ J B R C τ * μ[Y₀ | calF i₀ J B R P τ ⊔ calG B R τ] :=
      condExp_mul_of_stronglyMeasurable_left (hFmeasF.mono hleF le_rfl).stronglyMeasurable
        hF_Y₀_int hY₀int
    have hBGY_int : Integrable (B i (τ - i).toNat * (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω))
        μ := integrable_mul_of_mem_Icc hBint0 (hG_Y₀_meas.mono (sup_le (calE_le hAx τ)
      (presentCapFutureAggSigma_le hAx τ)) le_rfl) hG_Y₀_b
    have hRFY_int : Integrable (fun ω ↦
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
          (unprocessedReported i₀ J B R C τ ω * Y₀ ω)) μ := by
      refine hF_Y₀_int.mono' (((hRdiv_measG.mono (calG_le hAx τ) le_rfl).aestronglyMeasurable).mul
        hF_Y₀_int.aestronglyMeasurable) ?_
      filter_upwards with ω
      have hFY0 : 0 ≤ unprocessedReported i₀ J B R C τ ω * Y₀ ω :=
        mul_nonneg (unprocessedReported_nonneg hAx τ ω) (hY₀b ω).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFY0,
        abs_of_nonneg (div_nonneg (hAx.nonneg_R i (τ - i).toNat ω) (reportedAgg_nonneg hAx τ ω))]
      by_cases hR0 : reportedAgg J R τ ω = 0
      · rw [hR0, div_zero, zero_mul]; exact hFY0
      · have hle : R i (τ - i).toNat ω ≤ reportedAgg J R τ ω := by
          by_cases hj : (τ - i).toNat ≤ J
          · have h' := R_le_reportedAgg hAx (i := i) hj ω
            rwa [show i + ((τ - i).toNat : ℤ) = τ by omega] at h'
          · rw [hAx.reported_zero_gt_J i (τ - i).toNat (by omega) ω]
            exact reportedAgg_nonneg hAx τ ω
        exact mul_le_of_le_one_left hFY0 (div_le_one_of_le₀ hle (reportedAgg_nonneg hAx τ ω))
    have hBGY_pull : μ[B i (τ - i).toNat * (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω) |
        calG B R τ] =ᵐ[μ]
        B i (τ - i).toNat * μ[fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω | calG B R τ] :=
      condExp_mul_of_stronglyMeasurable_left hBmeasG.stronglyMeasurable hBGY_int hG_Y₀_int
    have hRFY_pull : μ[(fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
        (fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω) | calG B R τ] =ᵐ[μ]
        (fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
          μ[fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω | calG B R τ] :=
      condExp_mul_of_stronglyMeasurable_left hRdiv_measG.stronglyMeasurable hRFY_int hF_Y₀_int
    have hmid_eq : μ[B i ((τ - i).toNat + 1) * Y₀ | calF i₀ J B R P τ ⊔ calG B R τ] =ᵐ[μ]
        (B i (τ - i).toNat * μ[fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω |
          calF i₀ J B R P τ ⊔ calG B R τ]) +
          ((fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω |
              calF i₀ J B R P τ ⊔ calG B R τ]) := by
      filter_upwards [hsplit, hstep, hGY_pull, hFY_pull] with ω h1 h2 h3 h4
      simp only [Pi.mul_apply, Pi.add_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]; ring
    have hmid_eq' : μ[B i ((τ - i).toNat + 1) * Y₀ | calF i₀ J B R P τ ⊔ calG B R τ] =ᵐ[μ]
        μ[B i (τ - i).toNat * (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω) |
          calF i₀ J B R P τ ⊔ calG B R τ] +
          μ[(fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            (fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω) |
              calF i₀ J B R P τ ⊔ calG B R τ] := by
      have h1 := condExp_mul_of_stronglyMeasurable_left
        (hBmeasG.mono hleG le_rfl).stronglyMeasurable hBGY_int hG_Y₀_int
      have h2 := condExp_mul_of_stronglyMeasurable_left
        (hRdiv_measG.mono hleG le_rfl).stronglyMeasurable hRFY_int hF_Y₀_int
      exact hmid_eq.trans ((h1.symm).add (h2.symm))
    have htower_G := (condExp_tower_calG μ hAx τ τ (B i ((τ - i).toNat + 1) * Y₀)).symm
    have hadd_G := condExp_add
      (integrable_condExp : Integrable (μ[B i (τ - i).toNat *
        (fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω) | calF i₀ J B R P τ ⊔ calG B R τ]) μ)
      (integrable_condExp : Integrable (μ[(fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
        (fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω) |
          calF i₀ J B R P τ ⊔ calG B R τ]) μ) (calG B R τ)
    have ht1 := condExp_tower_calG μ hAx τ τ
      (B i (τ - i).toNat * fun ω ↦ backlogRetention i₀ B C τ ω * Y₀ ω)
    have ht2 := condExp_tower_calG μ hAx τ τ
      ((fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
        fun ω ↦ unprocessedReported i₀ J B R C τ ω * Y₀ ω)
    have hcalE1 := condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ hG_Y₀_meas hG_Y₀_int
    have hcalE2 := condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ hF_Y₀_meas hF_Y₀_int
    have hcomb := htower_G.trans ((condExp_congr_ae hmid_eq').trans hadd_G)
    simp only [Nat.cast_zero, add_zero, zero_add]
    change μ[B i ((τ - i).toNat + 1) * Y₀ | calG B R τ] =ᵐ[μ] _
    filter_upwards [hcomb, ht1, ht2, hBGY_pull, hRFY_pull, hcalE1, hcalE2] with
      ω hc h1 h2 h3 h4 h5 h6
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, Pi.add_apply,
      Pi.mul_apply, zero_add] at hc h1 h2 h3 h4 ⊢
    rw [hc, h1, h2, h3, h4, h5, h6, ite_eq_left_iff.mpr fun h ↦ absurd hiτ h]
    by_cases hj : i ≤ τ ∧ τ ≤ i + (J : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      have hR0 : R i (τ - i).toNat ω = 0 := hAx.reported_zero_gt_J i (τ - i).toNat (by omega) ω
      dsimp only [Y₀]; rw [hR0, zero_div, zero_mul, add_zero, zero_add]
  | succ k ih =>
    let Y : Ω → ℝ := fun ω ↦
      ∏ l ∈ Finset.Icc (k + 2) M, backlogRetention i₀ B C (τ + (l : ℤ)) ω
    have hYm : Measurable[futureSystemSigma i₀ J B R C (τ + ((k + 1 : ℕ) : ℤ))] Y :=
      measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc (k + 2) M)
        fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega
    have hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1 :=
      prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
    have hstep := condExp_backlog_succ_mul_future_step hAx hProc hStat hi hτ (k := k + 1)
      (by omega) hik hCellPast hYm hYb
    have hprod_eq : ∀ ω,
        backlogRetention i₀ B C (τ + ((k + 1 : ℕ) : ℤ)) ω * Y ω =
          ∏ l ∈ Finset.Icc (k + 1) M, backlogRetention i₀ B C (τ + (l : ℤ)) ω := fun ω ↦ by
      dsimp only [Y]; symm
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hkM⟩)]
      congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext l; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
    simp_rw [hprod_eq] at hstep
    change μ[B i ((τ - i + ((k + 1 : ℕ) : ℤ)).toNat + 1) * Y | calG B R τ] =ᵐ[μ] _
    by_cases hik1 : i ≤ τ + (k : ℤ)
    · have hik1' : i ≤ τ + ((k + 1 : ℕ) : ℤ) - 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hik1' h] at hstep
      have hih := ih (by omega) hik1
      have hRHS_eq : B i ((τ - i + (k : ℤ)).toNat + 1) *
          (fun ω ↦ ∏ l ∈ Finset.Icc (k + 1) M, backlogRetention i₀ B C (τ + (l : ℤ)) ω) =
          fun ω ↦ B i ((τ - i + (k : ℤ)).toNat + 1) ω *
            ∏ l ∈ Finset.Icc (k + 1) M, backlogRetention i₀ B C (τ + (l : ℤ)) ω := rfl
      filter_upwards [hstep, hih] with ω hs hiω
      simp only [Pi.add_apply, Nat.add_sub_cancel] at hs hiω ⊢
      rw [hRHS_eq] at hs; rw [hs, hiω]
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hcond1 : i ≤ τ + ((k + 1 : ℕ) : ℤ) := by omega
      by_cases hjJ : τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ)
      · rw [(ite_eq_left_iff (p := τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ))).mpr fun h ↦ absurd hjJ h,
          (ite_eq_left_iff (p := i ≤ τ + ((k + 1 : ℕ) : ℤ) ∧
            τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ))).mpr fun h ↦ absurd ⟨hcond1, hjJ⟩ h]
        dsimp only [Y]; rw [show k + 1 + 1 = k + 2 by omega]; ring
      · rw [(ite_eq_right_iff (p := τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ))).mpr fun h ↦ absurd h hjJ,
          (ite_eq_right_iff (p := i ≤ τ + ((k + 1 : ℕ) : ℤ) ∧
            τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ))).mpr fun h ↦ absurd h.2 hjJ]
        simp only [Pi.zero_apply]; ring
    · have hik1' : ¬ (i ≤ τ + ((k + 1 : ℕ) : ℤ) - 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik1'] at hstep
      have hcond1 : i ≤ τ + ((k + 1 : ℕ) : ℤ) := by omega
      have hjJ : τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjJ h] at hstep
      filter_upwards [hstep] with ω hs
      simp only [Pi.add_apply, Pi.zero_apply, zero_add] at hs ⊢
      rw [hs]
      have hsum0 : ∑ m ∈ Finset.Icc 1 k,
          (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
              μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
                ∏ l ∈ Finset.Icc (m + 1) M,
                  backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
          else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), hsum0,
        (ite_eq_left_iff (p := i ≤ τ + ((k + 1 : ℕ) : ℤ) ∧
          τ + ((k + 1 : ℕ) : ℤ) ≤ i + (J : ℤ))).mpr fun h ↦ absurd ⟨hcond1, hjJ⟩ h,
        (ite_eq_right_iff (p := i ≤ τ ∧ τ ≤ i + (J : ℤ))).mpr fun h ↦ by omega,
        (ite_eq_right_iff (p := i ≤ τ)).mpr fun h ↦ by omega]
      dsimp only [Y]; rw [show k + 1 + 1 = k + 2 by omega]; ring

/-- **Repaired Theorem 5.6 (`thm:cond_backlog_exp`)**: conditional expectation of `B_{i, τ-i+k+1}`
given `calG_τ` expressed via joint conditional expectations given `calE_τ`, under the past-cell
proportionality condition `hCellPast`. -/
theorem thm_cond_backlog_exp [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) {k : ℕ} (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 k,
        if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
              ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
        else 0) +
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
          μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' *
            ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
       else 0) +
      (if i ≤ τ then
        B i (τ - i).toNat ω *
          μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
            ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
       else 0) := by
  have h := condExp_backlog_prod_retention hAx hProc hStat hi hτ hCellPast k k le_rfl hik
  simpa [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k)] using h

/-- Equivalent formulation of repaired Theorem 5.6 with all inner conditional expectations
conditioned on `calG_τ` instead of `calE_τ`. -/
theorem thm_cond_backlog_exp_calG [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) {k : ℕ} (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 k,
        if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
              ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω
        else 0) +
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
          μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' *
            ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω
       else 0) +
      (if i ≤ τ then
        B i (τ - i).toNat ω *
          μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
            ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω
       else 0) := by
  have hprod_fut : Measurable[futureSystemSigma i₀ J B R C τ] (fun ω' ↦
      ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω') :=
    measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc 1 k) fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; omega
  have hprod_b : ∀ ω, (∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω) ∈
      Set.Icc (0 : ℝ) 1 := prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
  have h2 : μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' *
        ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] =ᵐ[μ]
      μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' *
        ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] :=
    condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ
      ((measurable_unprocessedReported_calE_sup_presentCap i₀ J B R C τ).mul
        (hprod_fut.mono (futureSystemSigma_le_calE_sup_presentCap hAx (by omega)) le_rfl))
      (integrable_mul_of_mem_Icc (integrable_unprocessedReported_of_integrable_reportedAgg hAx
        hStat.integrable_reported_all (by omega))
        (hprod_fut.mono (futureSystemSigma_le hAx τ) le_rfl) hprod_b)
  have h3 : μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
        ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] =ᵐ[μ]
      μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
        ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] :=
    condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ
      ((measurable_backlogRetention_calE_sup_presentCap i₀ J B R C τ).mul
        (hprod_fut.mono (futureSystemSigma_le_calE_sup_presentCap hAx (by omega)) le_rfl))
      (integrable_mul_of_mem_Icc (integrable_backlogRetention hAx (by omega))
        (hprod_fut.mono (futureSystemSigma_le hAx τ) le_rfl) hprod_b)
  have hall : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.Icc 1 k,
      μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω =
      μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
          calE i₀ J B R τ] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine condExp_calG_eq_calE_futureSystemSigma hAx hStat hτ
        ((measurable_unprocessedReported_futureSystemSigma i₀ J B R C (by omega)).mul
          (measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc (m + 1) k)
            fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega))
        (integrable_mul_of_mem_Icc (integrable_unprocessedReported_of_integrable_reportedAgg hAx
          hStat.integrable_reported_all (by omega))
          ((measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc (m + 1) k)
            (t := τ) fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega).mono
              (futureSystemSigma_le hAx τ) le_rfl)
          (prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega))
  filter_upwards [thm_cond_backlog_exp hAx hProc hStat hi hτ hik hCellPast, hall, h2, h3] with
    ω h0 ha hb hc
  rw [h0, hb, hc]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  split_ifs with hcond <;> [rw [ha m hm]; rfl]

/-- Remark on future occurrence periods `i > τ`: the period-`τ` reported and backlog terms
vanish, leaving only the sum over `m ∈ Finset.Icc 1 k`. -/
theorem thm_cond_backlog_exp_of_lt [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) (hτi : τ < i) {k : ℕ} (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      ∑ m ∈ Finset.Icc 1 k,
        if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
              ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
        else 0 := by
  filter_upwards [thm_cond_backlog_exp hAx hProc hStat (by omega) hτ hik hCellPast] with ω hω
  simpa [not_le.mpr hτi] using hω

/-- **Repaired Corollary 5.9 (`cor:cond_backlog_exp`)**: under deterministic capacity `C_t = c`
(positivity `0 < c` holds automatically from `IsClaimsRunoff.capacity_pos`) and `hCellPast`,
`F_τ` and `G_τ` factor out of the joint conditional expectations and `calE_τ` collapses to
`σ(B_{τ+1})`. -/
theorem cor_cond_backlog_exp [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) {k : ℕ} (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 k,
        if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
              ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
                MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω
        else 0) +
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
          μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
            MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω
       else 0) +
      (if i ≤ τ then
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
          μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
            MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω
       else 0) := by
  let Y_prod : Ω → ℝ := fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω'
  have hYm : Measurable[futureSystemSigma i₀ J B R C τ] Y_prod :=
    measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc 1 k) fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; omega
  have hYb : ∀ ω, Y_prod ω ∈ Set.Icc (0 : ℝ) 1 :=
    prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
  have hYa : Measurable Y_prod := hYm.mono (futureSystemSigma_le hAx τ) le_rfl
  have hYint : Integrable Y_prod μ := integrable_of_mem_Icc hYa hYb
  have hY_B := rem_constant_capacity_futureSystemSigma hAx hStat hτ (hC τ) hYm hYint
  have hFmeasE := measurable_unprocessedReported_calE_of_const i₀ J B R C (hC τ)
  have hGmeasE := measurable_backlogRetention_calE_of_const i₀ J B R C (hC τ)
  have hF_pull : μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' * Y_prod ω' |
      calE i₀ J B R τ] =ᵐ[μ]
      unprocessedReported i₀ J B R C τ * μ[Y_prod | calE i₀ J B R τ] :=
    condExp_mul_of_stronglyMeasurable_left hFmeasE.stronglyMeasurable
      (integrable_mul_of_mem_Icc (integrable_unprocessedReported_of_integrable_reportedAgg hAx
        hStat.integrable_reported_all (by omega)) hYa hYb) hYint
  have hG_pull : μ[fun ω' ↦ backlogRetention i₀ B C τ ω' * Y_prod ω' | calE i₀ J B R τ] =ᵐ[μ]
      backlogRetention i₀ B C τ * μ[Y_prod | calE i₀ J B R τ] :=
    condExp_mul_of_stronglyMeasurable_left hGmeasE.stronglyMeasurable
      (integrable_mul_of_mem_Icc (integrable_backlogRetention hAx (by omega)) hYa hYb) hYint
  have hall : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.Icc 1 k,
      μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
          calE i₀ J B R τ] ω =
      μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
          MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine rem_constant_capacity_futureSystemSigma hAx hStat hτ (hC τ)
        ((measurable_unprocessedReported_futureSystemSigma i₀ J B R C (by omega)).mul
          (measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc (m + 1) k)
            fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega))
        (integrable_mul_of_mem_Icc (integrable_unprocessedReported_of_integrable_reportedAgg hAx
          hStat.integrable_reported_all (by omega))
          ((measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc (m + 1) k)
            (t := τ) fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega).mono
              (futureSystemSigma_le hAx τ) le_rfl)
          (prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega))
  filter_upwards [thm_cond_backlog_exp hAx hProc hStat hi hτ hik hCellPast, hall, hF_pull, hG_pull,
    hY_B] with ω h0 ha hF hG hY
  simp only [Pi.mul_apply] at hF hG
  dsimp only [Y_prod] at hF hG hY
  rw [h0, hF, hG, hY]
  simp only [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  split_ifs <;> [rw [ha m hm]; rfl]

end ConditionalBacklogExpectations

end Papers.arxiv_2409_09091
