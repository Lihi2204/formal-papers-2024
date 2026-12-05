module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu, "Pediatric
   vaccine tender scheduling in low- and middle-income countries", arXiv:2403.07755 (v1),
   https://arxiv.org/abs/2403.07755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2403_07755.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Structural Feasibility Properties and Formulation Discrepancies

Formalizes structural properties of the multi-period pediatric vaccine tender scheduling MINLP
model from Section 2 of Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, and
Burak Eksioglu, *"Pediatric vaccine tender scheduling in low- and middle-income countries"*
(`arXiv:2403.07755v1`, `IISE_Short_paper_19FEB24.tex`), together
with formal counterexamples and repairs for two modeling discrepancies in the manuscript.

## Main declarations

- **Active tender coverage**: `Papers.arxiv_2403_07755.HasActiveTenderAt`,
  `Papers.arxiv_2403_07755.hasActiveTenderAt_iff_sum_filter_pos`,
  `Papers.arxiv_2403_07755.meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt`,
  `Papers.arxiv_2403_07755.MeetsActiveHorizonCoverage.toMeetsHorizonCoverage`,
  `Papers.arxiv_2403_07755.IsRepairedMINLPFeasible.toMINLPFeasible`.
- **Structural feasibility properties**:
  `Papers.arxiv_2403_07755.meetsNoSameStartOverlap_iff_sum_le_one`,
  `Papers.arxiv_2403_07755.meetsPortfolioLinking_iff_hasCommitment_eq_one_iff`,
  `Papers.arxiv_2403_07755.effectiveCapacity_ext_mono`,
  `Papers.arxiv_2403_07755.baseCapacity_le_effectiveCapacity`,
  `Papers.arxiv_2403_07755.effectiveCapacity_le_max`,
  `Papers.arxiv_2403_07755.delivery_eq_zero_of_produces_eq_zero`,
  `Papers.arxiv_2403_07755.commitment_eq_zero_of_hasCommitment_eq_zero`,
  `Papers.arxiv_2403_07755.sum_inventoryBalance_prefix`,
  `Papers.arxiv_2403_07755.sum_unvaxBalance_prefix`,
  `Papers.arxiv_2403_07755.producer_revenue_ge_roi_setup_of_produces_eq_one`.
- **Unfiltered horizon coverage discrepancy**:
  `Papers.arxiv_2403_07755.unitSupplyNetwork`, `Papers.arxiv_2403_07755.unitParams`,
  `Papers.arxiv_2403_07755.shortTenderSchedule2`,
  `Papers.arxiv_2403_07755.shortTenderSchedule2_feasible`,
  `Papers.arxiv_2403_07755.not_isRepairedMINLPFeasible_shortTenderSchedule2`,
  `Papers.arxiv_2403_07755.shortTenderSchedule10`,
  `Papers.arxiv_2403_07755.shortTenderSchedule10_feasible`,
  `Papers.arxiv_2403_07755.not_hasActiveTenderAt_shortTenderSchedule10`,
  `Papers.arxiv_2403_07755.shortTenderSchedule10_strictly_better_than_repaired`.
- **Aggregate vs. per-period tender supply**:
  `Papers.arxiv_2403_07755.MeetsStrictTenderSupply.toMeetsTenderSupply`,
  `Papers.arxiv_2403_07755.exists_producer_active_of_tender_eq_one`,
  `Papers.arxiv_2403_07755.meetsStrictTenderSupply_of_card_le_one`,
  `Papers.arxiv_2403_07755.twoProducerNetwork`, `Papers.arxiv_2403_07755.twoProducerParams`,
  `Papers.arxiv_2403_07755.twoProducerSchedule`,
  `Papers.arxiv_2403_07755.twoProducerSupplyGap_witness`.

## Source correspondence

- `IISE_Short_paper_19FEB24.tex` (Section 2, lines 111–130):
  - Aggregate vs. per-period tender supply `\label{eq:tender}`:
    `MeetsStrictTenderSupply.toMeetsTenderSupply`, `exists_producer_active_of_tender_eq_one`,
    `meetsStrictTenderSupply_of_card_le_one`, `twoProducerSupplyGap_witness`.
  - Same-start overlap `\label{eq:overlap}`: `meetsNoSameStartOverlap_iff_sum_le_one`.
  - Horizon coverage `\label{eq:1ab-newa}`: `HasActiveTenderAt`,
    `meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt`, `shortTenderSchedule2`,
    `shortTenderSchedule10`, `shortTenderSchedule10_strictly_better_than_repaired`.
  - Portfolio linking `\label{eq:2ab-newa}`–`\label{eq:2ab-newb}`:
    `meetsPortfolioLinking_iff_hasCommitment_eq_one_iff`.
  - Capacity and delivery linking `\label{eq:3_a-newa}`–`\label{eq:4_0-newa2}`:
    `effectiveCapacity_ext_mono`, `baseCapacity_le_effectiveCapacity`, `effectiveCapacity_le_max`,
    `delivery_eq_zero_of_produces_eq_zero`, `commitment_eq_zero_of_hasCommitment_eq_zero`.
  - Flow conservation `\label{eq:6-newa}`–`\label{eq:7-newa}`:
    `sum_inventoryBalance_prefix`, `sum_unvaxBalance_prefix`.
  - Producer ROI `\label{eq:9-newa}`: `producer_revenue_ge_roi_setup_of_produces_eq_one`.

## Formalization Notes

1. **Unfiltered horizon-coverage sum**: The manuscript writes
   `∑_{t = max{1, l-4}}^l ∑_{τ ∈ T'_t} F_{atτ} ≥ 1` without restricting `τ ≥ l`. Consequently,
   expired tenders with `τ < l` still contribute to the sum for up to four periods after ending,
   allowing a single 1-year tender (`F_{a,1,1} = 1`) over `T = 2` or two 1-year tenders
   (`F_{a,1,1} = F_{a,6,6} = 1`) over `T = 10` to satisfy all manuscript constraints while leaving
   later periods uncovered and achieving strictly lower objective value than any schedule with
   active coverage in every period (`shortTenderSchedule2`, `shortTenderSchedule10`, and
   `shortTenderSchedule10_strictly_better_than_repaired`).
2. **Aggregate multi-period tender supply**: The manuscript writes
   `(τ - t + 1) F_{atτ} ≤ ∑_{p ∈ P_a} ∑_{l=t}^τ Y_{pl}` instead of the per-period constraint
   `F_{atτ} ≤ ∑_{p ∈ P_a} Y_{pl}` for each `l ∈ {t, ..., τ}`. While both coincide when
   `|P_a| ≤ 1` (`meetsStrictTenderSupply_of_card_le_one`), with two or more producers
   (`twoProducerSupplyGap_witness`) two producers can both produce in period 1 (`Y_{p₁,1} =
   Y_{p₂,1} = 1`) and both shut down in period 2 (`Y_{p₁,2} = Y_{p₂,2} = 0`) while supporting a
   2-period tender `F_{a,1,2} = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07755

private lemma sum_Icc_le_sub_of_le_one_of_eq_zero {f : ℕ → ℝ} {t τ l : ℕ}
    (hl : l ∈ Finset.Icc t τ)
    (hle : ∀ k ∈ Finset.Icc t τ, f k ≤ 1)
    (hzero : f l = 0) :
    ∑ k ∈ Finset.Icc t τ, f k ≤ ((τ - t : ℕ) : ℝ) := by
  have htτ : t ≤ τ := (Finset.mem_Icc.mp hl).1.trans (Finset.mem_Icc.mp hl).2
  rw [← Finset.sum_erase_add (Finset.Icc t τ) f hl, hzero, add_zero]
  have hsum : ∑ k ∈ (Finset.Icc t τ).erase l, f k ≤
      ∑ _k ∈ (Finset.Icc t τ).erase l, (1 : ℝ) :=
    Finset.sum_le_sum fun k hk ↦ hle k (Finset.erase_subset l _ hk)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hl,
    Nat.card_Icc] at hsum
  have hcard : τ + 1 - t - 1 = τ - t := by omega
  rwa [hcard] at hsum

private lemma sum_Icc_one_two (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 2, f t = f 1 + f 2 := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h]
  simp

private lemma sum_Icc_one_ten (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 10, f t =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have h : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [h]
  simp [add_assoc]

/-! ### Active Tender Coverage Characterization -/

section ActiveCoverage

/-- Predicate asserting that antigen `a` is covered in period `l` by an active tender starting in
some period `t ≤ l` and ending in some valid period `τ ≥ l` with `F_{atτ} = 1`. -/
def HasActiveTenderAt {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (a : A) (l : ℕ) : Prop :=
  ∃ t ∈ horizonSet params.horizon, ∃ τ ∈ tenderEndSet params.horizon t,
    t ≤ l ∧ l ≤ τ ∧ sched.tender a t τ = 1

lemma hasActiveTenderAt_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (a : A) (l : ℕ) :
    HasActiveTenderAt params sched a l =
      (∃ t ∈ horizonSet params.horizon, ∃ τ ∈ tenderEndSet params.horizon t,
        t ≤ l ∧ l ≤ τ ∧ sched.tender a t τ = 1) := rfl

@[simp, grind =]
lemma hasActiveTenderAt_iff {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (a : A) (l : ℕ) :
    HasActiveTenderAt params sched a l ↔
      ∃ t ∈ horizonSet params.horizon, ∃ τ ∈ tenderEndSet params.horizon t,
        t ≤ l ∧ l ≤ τ ∧ sched.tender a t τ = 1 := Iff.rfl

/-- Under binary integrality, `HasActiveTenderAt params sched a l` holds for `l` in the planning
horizon if and only if the filtered active-tender sum over `t ∈ [max 1 (l - 4), l]` and
`τ ∈ tenderEndSet params.horizon t` with `l ≤ τ` is at least `1`. -/
theorem hasActiveTenderAt_iff_sum_filter_pos {V A P : Type*}
    {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hbin : MeetsBinaryIntegrality params sched)
    {a : A} {l : ℕ} (hl : l ∈ horizonSet params.horizon) :
    HasActiveTenderAt params sched a l ↔
      1 ≤ ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∑ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
          sched.tender a t τ := by
  have hF := (meetsBinaryIntegrality_def params sched).mp hbin |>.1
  have hl_mem := mem_horizonSet_iff.mp hl
  have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
      ∀ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
        0 ≤ sched.tender a t τ := by
    intro t ht τ hτ
    have ht_icc := Finset.mem_Icc.mp ht
    have ht_mem : t ∈ horizonSet params.horizon :=
      mem_horizonSet_iff.mpr ⟨(le_max_left 1 (l - 4)).trans ht_icc.1, ht_icc.2.trans hl_mem.2⟩
    exact (hF a t ht_mem τ (Finset.mem_filter.mp hτ).1).nonneg
  constructor
  · rintro ⟨t₀, ht₀, τ₀, hτ₀, htl, hlτ, hval⟩
    have hτ₀_le := (mem_tenderEndSet_iff_le.mp hτ₀).2.1
    have ht₀_win : t₀ ∈ Finset.Icc (max 1 (l - 4)) l :=
      Finset.mem_Icc.mpr ⟨max_le (mem_horizonSet_iff.mp ht₀).1 (by omega), htl⟩
    have hτ₀_filt : τ₀ ∈ (tenderEndSet params.horizon t₀).filter (fun τ ↦ l ≤ τ) :=
      Finset.mem_filter.mpr ⟨hτ₀, hlτ⟩
    have h1 : sched.tender a t₀ τ₀ ≤
        ∑ τ ∈ (tenderEndSet params.horizon t₀).filter (fun τ ↦ l ≤ τ),
          sched.tender a t₀ τ :=
      Finset.single_le_sum (hnonneg t₀ ht₀_win) hτ₀_filt
    have h2 : (∑ τ ∈ (tenderEndSet params.horizon t₀).filter (fun τ ↦ l ≤ τ),
          sched.tender a t₀ τ) ≤
        ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
          ∑ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
            sched.tender a t τ :=
      Finset.single_le_sum
        (fun t ht ↦ Finset.sum_nonneg fun τ hτ ↦ hnonneg t ht τ hτ) ht₀_win
    linarith
  · intro hsum
    by_contra hno
    have hzero : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
          sched.tender a t τ = 0 := by
      intro t ht τ hτ
      have ht_icc := Finset.mem_Icc.mp ht
      have hτ_filt := Finset.mem_filter.mp hτ
      have ht_mem : t ∈ horizonSet params.horizon :=
        mem_horizonSet_iff.mpr ⟨(le_max_left 1 (l - 4)).trans ht_icc.1, ht_icc.2.trans hl_mem.2⟩
      apply (hF a t ht_mem τ hτ_filt.1).eq_zero_of_ne_one
      intro hval
      exact hno ((hasActiveTenderAt_iff params sched a l).mpr
        ⟨t, ht_mem, τ, hτ_filt.1, ht_icc.2, hτ_filt.2, hval⟩)
    have hsum0 : (∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∑ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
          sched.tender a t τ) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun τ hτ ↦ hzero t ht τ hτ
    linarith

/-- Under binary integrality, `MeetsActiveHorizonCoverage params sched` holds if and only if every
antigen `a` has an active tender in every period `l` of the planning horizon. -/
theorem meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt {V A P : Type*}
    {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hbin : MeetsBinaryIntegrality params sched) :
    MeetsActiveHorizonCoverage params sched ↔
      ∀ a : A, ∀ l ∈ horizonSet params.horizon, HasActiveTenderAt params sched a l := by
  rw [meetsActiveHorizonCoverage_def]
  exact iff_of_eq (forall_congr fun a ↦ forall_congr fun l ↦ forall_congr fun hl ↦
    propext (hasActiveTenderAt_iff_sum_filter_pos hbin hl).symm)

/-- Every schedule satisfying the repaired active-tender horizon coverage constraint and binary
integrality also satisfies the manuscript's unfiltered horizon coverage constraint. -/
theorem MeetsActiveHorizonCoverage.toMeetsHorizonCoverage {V A P : Type*}
    {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hcov : MeetsActiveHorizonCoverage params sched)
    (hbin : MeetsBinaryIntegrality params sched) :
    MeetsHorizonCoverage params sched := by
  rw [meetsHorizonCoverage_def]
  have hcov' := (meetsActiveHorizonCoverage_def params sched).mp hcov
  have hF := (meetsBinaryIntegrality_def params sched).mp hbin |>.1
  intro a l hl
  have hl_le := (mem_horizonSet_iff.mp hl).2
  refine (hcov' a l hl).trans (Finset.sum_le_sum fun t ht ↦ ?_)
  have ht_icc := Finset.mem_Icc.mp ht
  have ht_mem : t ∈ horizonSet params.horizon :=
    mem_horizonSet_iff.mpr ⟨(le_max_left 1 (l - 4)).trans ht_icc.1, ht_icc.2.trans hl_le⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun τ hτ _ ↦ (hF a t ht_mem τ hτ).nonneg

/-- Every schedule feasible for the repaired MINLP formulation is also feasible for the
manuscript's original MINLP formulation. -/
theorem IsRepairedMINLPFeasible.toMINLPFeasible {V A P : Type*}
    [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (h : IsRepairedMINLPFeasible net params sched) :
    IsMINLPFeasible net params sched := by
  obtain ⟨hinit, hsup, hov, hcov, hlink, hccap, hbil, hpcap, hinv, hunvax, hroi, hnn, hbin⟩ :=
    (isRepairedMINLPFeasible_def net params sched).mp h
  exact (isMINLPFeasible_def net params sched).mpr
    ⟨hinit, hsup, hov, hcov.toMeetsHorizonCoverage hbin, hlink, hccap, hbil, hpcap, hinv,
      hunvax, hroi, hnn, hbin⟩

end ActiveCoverage

/-! ### Structural Feasibility Theorems for MINLP Constraints -/

section StructuralFeasibility

/-- For binary tender variables, pairwise same-start non-overlap `F_{atτ} + F_{atτ'} ≤ 1` is
equivalent to at most one tender starting in period `t` for each antigen `a`. -/
theorem meetsNoSameStartOverlap_iff_sum_le_one {V A P : Type*}
    {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hbin : ∀ a : A, ∀ t ∈ horizonSet params.horizon,
      ∀ τ ∈ tenderEndSet params.horizon t, Optimization.IsBinary (sched.tender a t τ)) :
    MeetsNoSameStartOverlap params sched ↔
      ∀ a : A, ∀ t ∈ horizonSet params.horizon,
        ∑ τ ∈ tenderEndSet params.horizon t, sched.tender a t τ ≤ 1 := by
  rw [meetsNoSameStartOverlap_def]
  refine iff_of_eq (forall_congr fun a ↦ forall_congr fun t ↦ forall_congr fun ht ↦ propext ?_)
  constructor
  · intro hov
    set S := tenderEndSet params.horizon t
    have hsplit : ∑ τ ∈ S, sched.tender a t τ =
        ∑ τ ∈ S.filter (fun τ ↦ sched.tender a t τ = 1), sched.tender a t τ := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun τ ↦ sched.tender a t τ = 1)]
      have h0 : ∑ τ ∈ S.filter (fun τ ↦ ¬ sched.tender a t τ = 1), sched.tender a t τ = 0 := by
        refine Finset.sum_eq_zero fun τ hτ ↦ ?_
        have hτ' := Finset.mem_filter.mp hτ
        exact (hbin a t ht τ hτ'.1).eq_zero_of_ne_one hτ'.2
      rw [h0, add_zero]
    have hones : ∑ τ ∈ S.filter (fun τ ↦ sched.tender a t τ = 1), sched.tender a t τ =
        ((S.filter (fun τ ↦ sched.tender a t τ = 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl fun τ hτ ↦ (Finset.mem_filter.mp hτ).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hcard : (S.filter (fun τ ↦ sched.tender a t τ = 1)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun τ hτ τ' hτ' ↦ ?_
      by_contra hne
      have hτ_f := Finset.mem_filter.mp hτ
      have hτ'_f := Finset.mem_filter.mp hτ'
      have hle := hov τ hτ_f.1 τ' hτ'_f.1 hne
      linarith [hτ_f.2, hτ'_f.2]
    rw [hsplit, hones]
    exact_mod_cast hcard
  · intro hsum τ hτ τ' hτ' hne
    have hsub : ({τ, τ'} : Finset ℕ) ⊆ tenderEndSet params.horizon t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hτ
      · rw [Finset.mem_singleton.mp hx']
        exact hτ'
    have hle : ∑ x ∈ ({τ, τ'} : Finset ℕ), sched.tender a t x ≤
        ∑ x ∈ tenderEndSet params.horizon t, sched.tender a t x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ (hbin a t ht x hx).nonneg
    rw [Finset.sum_pair hne] at hle
    exact hle.trans hsum

/-- For binary tender indicators `F_{atτ}` and producer commitment indicators `W_{ptτ}`, the
portfolio-linking inequalities hold if and only if `W_{ptτ} = 1` precisely when at least one
antigen `a` in producer `p`'s portfolio has an active tender `F_{atτ} = 1`. -/
theorem meetsPortfolioLinking_iff_hasCommitment_eq_one_iff {V A P : Type*} [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hF : ∀ a : A, ∀ t ∈ horizonSet params.horizon,
      ∀ τ ∈ tenderEndSet params.horizon t, Optimization.IsBinary (sched.tender a t τ))
    (hW : ∀ p : P, ∀ t ∈ horizonSet params.horizon,
      ∀ τ ∈ tenderEndSet params.horizon t, Optimization.IsBinary (sched.hasCommitment p t τ)) :
    MeetsPortfolioLinking net params sched ↔
      ∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        (sched.hasCommitment p t τ = 1 ↔ ∃ a ∈ net.producerAntigens p, sched.tender a t τ = 1) := by
  rw [meetsPortfolioLinking_def]
  refine iff_of_eq (forall_congr fun p ↦ forall_congr fun t ↦ forall_congr fun ht ↦
    forall_congr fun τ ↦ forall_congr fun hτ ↦ propext ?_)
  rcases (Optimization.isBinary_iff _).mp (hW p t ht τ hτ) with hW0 | hW1
  · rw [hW0]
    simp only [zero_ne_one, false_iff, not_exists, not_and]
    constructor
    · rintro ⟨_, hle⟩ a ha
      have hsum0 : ∑ x ∈ net.producerAntigens p, sched.tender x t τ = 0 :=
        le_antisymm (by simpa using hle)
          (Finset.sum_nonneg fun x hx ↦ (hF x t ht τ hτ).nonneg)
      have hax := (Finset.sum_eq_zero_iff_of_nonneg
        fun x hx ↦ (hF x t ht τ hτ).nonneg).mp hsum0 a ha
      linarith
    · intro hno
      have hsum0 : ∑ a ∈ net.producerAntigens p, sched.tender a t τ = 0 :=
        Finset.sum_eq_zero fun a ha ↦ (hF a t ht τ hτ).eq_zero_of_ne_one (hno a ha)
      rw [hsum0]
      simp
  · rw [hW1]
    simp only [true_iff, mul_one]
    constructor
    · rintro ⟨hle, _⟩
      by_contra hno
      push Not at hno
      have hsum0 : ∑ a ∈ net.producerAntigens p, sched.tender a t τ = 0 :=
        Finset.sum_eq_zero fun a ha ↦ (hF a t ht τ hτ).eq_zero_of_ne_one (hno a ha)
      linarith
    · rintro ⟨a, ha, ha1⟩
      refine ⟨?_, ?_⟩
      · have hle : sched.tender a t τ ≤ ∑ x ∈ net.producerAntigens p, sched.tender x t τ :=
          Finset.single_le_sum (fun x hx ↦ (hF x t ht τ hτ).nonneg) ha
        linarith
      · have hle : ∑ x ∈ net.producerAntigens p, sched.tender x t τ ≤
            ∑ _x ∈ net.producerAntigens p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ (hF x t ht τ hτ).le_one
        simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- Monotonicity of effective production capacity with respect to capacity-extension decisions
under admissible parameters. -/
theorem effectiveCapacity_ext_mono {V A P : Type*}
    (params : TenderParameters V A P) (sched₁ sched₂ : TenderSchedule V A P) (p : P) (t : ℕ)
    (hadm : IsAdmissibleParameters params)
    (hle : ∀ l ∈ Finset.Icc 1 t, sched₁.extendsCap p l ≤ sched₂.extendsCap p l) :
    effectiveCapacity params sched₁ p t ≤ effectiveCapacity params sched₂ p t := by
  obtain ⟨_, _, _, _, hcap, _, _, _, _, _, hrate, _⟩ := (isAdmissibleParameters_def params).mp hadm
  rw [effectiveCapacity_def, effectiveCapacity_def]
  refine add_le_add_right (Finset.sum_le_sum fun l hl ↦ ?_) _
  exact mul_le_mul_of_nonneg_left (hle l hl) (mul_nonneg (hcap p l) hrate)

/-- Effective production capacity is at least the base capacity whenever capacity-extension
decisions are nonnegative and parameters are admissible. -/
theorem baseCapacity_le_effectiveCapacity {V A P : Type*}
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) (p : P) (t : ℕ)
    (hadm : IsAdmissibleParameters params)
    (h0 : ∀ l ∈ Finset.Icc 1 t, 0 ≤ sched.extendsCap p l) :
    params.baseCapacity p t ≤ effectiveCapacity params sched p t := by
  obtain ⟨_, _, _, _, hcap, _, _, _, _, _, hrate, _⟩ := (isAdmissibleParameters_def params).mp hadm
  rw [effectiveCapacity_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun l hl ↦ ?_)
  exact mul_nonneg (mul_nonneg (hcap p l) hrate) (h0 l hl)

/-- Effective production capacity is bounded above by full capacity extension when `L_{pl} ≤ 1`
and parameters are admissible. -/
theorem effectiveCapacity_le_max {V A P : Type*}
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) (p : P) (t : ℕ)
    (hadm : IsAdmissibleParameters params)
    (h1 : ∀ l ∈ Finset.Icc 1 t, sched.extendsCap p l ≤ 1) :
    effectiveCapacity params sched p t ≤
      params.baseCapacity p t +
        ∑ l ∈ Finset.Icc 1 t, params.baseCapacity p l * params.capExtRate := by
  obtain ⟨_, _, _, _, hcap, _, _, _, _, _, hrate, _⟩ := (isAdmissibleParameters_def params).mp hadm
  rw [effectiveCapacity_def]
  refine add_le_add_right (Finset.sum_le_sum fun l hl ↦ ?_) _
  simpa using mul_le_mul_of_nonneg_left (h1 l hl) (mul_nonneg (hcap p l) hrate)

/-- Zero-production shutdown: if producer `p` has `Y_{pt} = 0` in period `t`, then `X_{vpt} = 0`
for every vaccine `v` manufactured by `p`. -/
theorem delivery_eq_zero_of_produces_eq_zero {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hcap : MeetsPeriodCapacity net params sched)
    (hnn : MeetsNonnegativity net params sched)
    {v : V} {p : P} {t : ℕ}
    (hp : p ∈ net.vaccineProducers v)
    (ht : t ∈ horizonSet params.horizon)
    (hY : sched.produces p t = 0) :
    sched.delivery v p t = 0 := by
  have hdel_nn := (meetsNonnegativity_def net params sched).mp hnn |>.1
  have hsum_le := (meetsPeriodCapacity_def net params sched).mp hcap p t ht
  rw [hY, zero_mul] at hsum_le
  have hterm_nn : ∀ u ∈ net.producerVaccines p, 0 ≤ sched.delivery u p t := fun u hu ↦
    (hdel_nn u p (SupplyNetwork.mem_vaccineProducers_iff.mpr hu) t ht).2
  have hsum_eq : ∑ u ∈ net.producerVaccines p, sched.delivery u p t = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nn)
  exact (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq v
    (SupplyNetwork.mem_vaccineProducers_iff.mp hp)

/-- Zero-commitment shutdown: if producer `p` has `W_{ptτ} = 0`, then `Q_{vptτ} = 0` for every
vaccine `v` manufactured by `p`. -/
theorem commitment_eq_zero_of_hasCommitment_eq_zero {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hcap : MeetsCommitmentCapacity net params sched)
    (hnn : MeetsNonnegativity net params sched)
    {v : V} {p : P} {t τ : ℕ}
    (hp : p ∈ net.vaccineProducers v)
    (ht : t ∈ horizonSet params.horizon)
    (hτ : τ ∈ tenderEndSet params.horizon t)
    (hW : sched.hasCommitment p t τ = 0) :
    sched.commitment v p t τ = 0 := by
  have hcom_nn := (meetsNonnegativity_def net params sched).mp hnn |>.1
  have hsum_le := (meetsCommitmentCapacity_def net params sched).mp hcap p t ht τ hτ
  rw [hW, zero_mul] at hsum_le
  have hterm_nn : ∀ u ∈ net.producerVaccines p, 0 ≤ sched.commitment u p t τ := fun u hu ↦
    (hcom_nn u p (SupplyNetwork.mem_vaccineProducers_iff.mpr hu) t ht).1 τ hτ
  have hsum_eq : ∑ u ∈ net.producerVaccines p, sched.commitment u p t τ = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nn)
  exact (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq v
    (SupplyNetwork.mem_vaccineProducers_iff.mp hp)

/-- Telescopic inventory conservation across any prefix `{1, ..., m}` of the planning horizon:
end-of-period inventory plus cumulative vaccinations equals initial inventory plus cumulative
deliveries. -/
theorem sum_inventoryBalance_prefix {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hinit : MeetsInitialState params sched)
    (hbal : MeetsInventoryBalance net params sched)
    (v : V) {m : ℕ} (hm : m ≤ params.horizon) :
    sched.inventory v m + ∑ t ∈ Finset.Icc 1 m, sched.vaccinated v t =
      params.initInventory v +
        ∑ t ∈ Finset.Icc 1 m, ∑ p ∈ net.vaccineProducers v, sched.delivery v p t := by
  have hinit_v := (meetsInitialState_def params sched).mp hinit |>.1 v
  have hbal' := (meetsInventoryBalance_def net params sched).mp hbal
  induction m with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, Finset.sum_empty, hinit_v]
  | succ k ih =>
    have hk_le : k ≤ params.horizon := Nat.le_of_succ_le hm
    have hk1_mem : k + 1 ∈ horizonSet params.horizon := mem_horizonSet_iff.mpr ⟨by omega, hm⟩
    have hstep := hbal' v (k + 1) hk1_mem
    simp only [Nat.add_sub_cancel] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linarith [ih hk_le]

/-- Cumulative unvaccinated-children carryover lower bound across any prefix `{1, ..., m}` of the
planning horizon: initial unvaccinated children plus cumulative demand is at most end-of-period
unvaccinated children plus cumulative vaccinations. -/
theorem sum_unvaxBalance_prefix {V A P : Type*} [Fintype V] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hinit : MeetsInitialState params sched)
    (hunvax : MeetsUnvaxBalance net params sched)
    (a : A) {m : ℕ} (hm : m ≤ params.horizon) :
    params.initUnvax a + ∑ t ∈ Finset.Icc 1 m, params.demand a t ≤
      sched.unvaccinated a m +
        ∑ t ∈ Finset.Icc 1 m, ∑ v ∈ net.antigenVaccines a, sched.vaccinated v t := by
  have hinit_a := (meetsInitialState_def params sched).mp hinit |>.2 a
  have hunvax' := (meetsUnvaxBalance_def net params sched).mp hunvax
  induction m with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, Finset.sum_empty, hinit_a]
  | succ k ih =>
    have hk_le : k ≤ params.horizon := Nat.le_of_succ_le hm
    have hk1_mem : k + 1 ∈ horizonSet params.horizon := mem_horizonSet_iff.mpr ⟨by omega, hm⟩
    have hstep := hunvax' a (k + 1) hk1_mem
    simp only [Nat.add_sub_cancel] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linarith [ih hk_le]

/-- When producer `p` produces in period `t` (`Y_{pt} = 1`), its total reservation-price revenue in
period `t` is at least the ROI-adjusted setup cost `∑_{v ∈ V_p} (1 + l_{vp}) f_{vpt}`. -/
theorem producer_revenue_ge_roi_setup_of_produces_eq_one {V A P : Type*}
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hroi : MeetsProducerROI net params sched)
    {p : P} {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    (hY : sched.produces p t = 1) :
    ∑ v ∈ net.producerVaccines p, (1 + params.roi v p) * params.prodSetupCost v p t ≤
      ∑ v ∈ net.producerVaccines p, params.reservationPrice v p t * sched.delivery v p t := by
  have h := (meetsProducerROI_def net params sched).mp hroi p t ht
  simp only [hY, mul_one] at h
  exact h

end StructuralFeasibility

/-! ### Discrepancy 1: Unfiltered Horizon Coverage Sum -/

section HorizonCoverageDiscrepancy

/-- Single-antigen, single-vaccine, single-producer supply network. -/
def unitSupplyNetwork : SupplyNetwork Unit Unit Unit where
  vaccineAntigens := fun _ ↦ {()}
  producerVaccines := fun _ ↦ {()}

lemma unitSupplyNetwork_def :
    unitSupplyNetwork =
      { vaccineAntigens := fun _ ↦ {()}, producerVaccines := fun _ ↦ {()} } := rfl

@[simp]
lemma unitSupplyNetwork_antigenVaccines (a : Unit) :
    unitSupplyNetwork.antigenVaccines a = {()} := by
  ext x; simp [SupplyNetwork.antigenVaccines_def, unitSupplyNetwork_def]

@[simp]
lemma unitSupplyNetwork_vaccineProducers (v : Unit) :
    unitSupplyNetwork.vaccineProducers v = {()} := by
  ext x; simp [SupplyNetwork.vaccineProducers_def, unitSupplyNetwork_def]

@[simp]
lemma unitSupplyNetwork_producerVaccines (p : Unit) :
    unitSupplyNetwork.producerVaccines p = {()} := rfl

@[simp]
lemma unitSupplyNetwork_producerAntigens (p : Unit) :
    unitSupplyNetwork.producerAntigens p = {()} := by
  simp [SupplyNetwork.producerAntigens_def, unitSupplyNetwork_def]

@[simp]
lemma unitSupplyNetwork_antigenProducers (a : Unit) :
    unitSupplyNetwork.antigenProducers a = {()} := by
  ext x; simp [SupplyNetwork.antigenProducers_def]

/-- `unitSupplyNetwork` satisfies `HasFullCoverage`. -/
theorem unitSupplyNetwork_hasFullCoverage : unitSupplyNetwork.HasFullCoverage := by
  rw [SupplyNetwork.hasFullCoverage_def]
  intro a
  simp

/-- Strictly positive admissible parameters on `unitSupplyNetwork` for horizon `T` and constant
per-period demand `d`. -/
noncomputable def unitParams (T : ℕ) (d : ℝ) : TenderParameters Unit Unit Unit where
  horizon := T
  roi := fun _ _ ↦ (1 : ℝ) / 5
  demand := fun _ _ ↦ d
  prodSetupCost := fun _ _ _ ↦ 1
  baseCapacity := fun _ _ ↦ 10
  holdingRate := fun _ ↦ (1 : ℝ) / 100
  tenderSetupCost := fun _ ↦ 1
  reservationPrice := fun _ _ _ ↦ 2
  capExtCost := fun _ ↦ 1
  avgPrice := fun _ _ ↦ 2
  capExtRate := (1 : ℝ) / 2
  initUnvax := fun _ ↦ d
  initInventory := fun _ ↦ d
  unvaxPenalty := 10
  discountFactor := (9 : ℝ) / 10

lemma unitParams_def (T : ℕ) (d : ℝ) :
    unitParams T d = {
      horizon := T, roi := fun _ _ ↦ (1 : ℝ) / 5, demand := fun _ _ ↦ d,
      prodSetupCost := fun _ _ _ ↦ 1, baseCapacity := fun _ _ ↦ 10,
      holdingRate := fun _ ↦ (1 : ℝ) / 100, tenderSetupCost := fun _ ↦ 1,
      reservationPrice := fun _ _ _ ↦ 2, capExtCost := fun _ ↦ 1,
      avgPrice := fun _ _ ↦ 2, capExtRate := (1 : ℝ) / 2, initUnvax := fun _ ↦ d,
      initInventory := fun _ ↦ d, unvaxPenalty := 10, discountFactor := (9 : ℝ) / 10
    } := rfl

/-- `unitParams T d` satisfies `IsAdmissibleParameters` for every positive horizon `T` and
nonnegative demand `d`. -/
theorem isAdmissibleParameters_unitParams {T : ℕ} {d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    IsAdmissibleParameters (unitParams T d) := by
  rw [isAdmissibleParameters_def, unitParams_def]
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> simp [hd]

/-- Two-period counterexample schedule initiating only a single 1-year tender `F_{a,1,1} = 1`
(with `F_{a,1,2} = 0` and `F_{a,2,2} = 0`). -/
def shortTenderSchedule2 : TenderSchedule Unit Unit Unit where
  tender := fun _ t τ ↦ if t = 1 ∧ τ = 1 then 1 else 0
  commitment := fun _ _ t τ ↦ if t = 1 ∧ τ = 1 then 5 else 0
  delivery := fun _ _ t ↦ if t = 1 then 5 else 0
  produces := fun _ t ↦ if t = 1 then 1 else 0
  hasCommitment := fun _ t τ ↦ if t = 1 ∧ τ = 1 then 1 else 0
  extendsCap := fun _ _ ↦ 0
  inventory := fun _ t ↦ if t = 0 then 5 else 0
  vaccinated := fun _ t ↦ if t = 1 then 10 else 0
  unvaccinated := fun _ t ↦ if t = 0 ∨ t = 2 then 5 else 0

lemma shortTenderSchedule2_def :
    shortTenderSchedule2 = {
      tender := fun _ t τ ↦ if t = 1 ∧ τ = 1 then 1 else 0,
      commitment := fun _ _ t τ ↦ if t = 1 ∧ τ = 1 then 5 else 0,
      delivery := fun _ _ t ↦ if t = 1 then 5 else 0,
      produces := fun _ t ↦ if t = 1 then 1 else 0,
      hasCommitment := fun _ t τ ↦ if t = 1 ∧ τ = 1 then 1 else 0,
      extendsCap := fun _ _ ↦ 0, inventory := fun _ t ↦ if t = 0 then 5 else 0,
      vaccinated := fun _ t ↦ if t = 1 then 10 else 0,
      unvaccinated := fun _ t ↦ if t = 0 ∨ t = 2 then 5 else 0
    } := rfl

private lemma isBinary_ite {P : Prop} [Decidable P] :
    Optimization.IsBinary (if P then (1 : ℝ) else 0) := by
  split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]

private lemma unitSupplyNetwork_meetsPortfolioLinking_of_eq
    (params : TenderParameters Unit Unit Unit) (sched : TenderSchedule Unit Unit Unit)
    (heq : ∀ t τ, sched.hasCommitment () t τ = sched.tender () t τ) :
    MeetsPortfolioLinking unitSupplyNetwork params sched := by
  rw [meetsPortfolioLinking_def]
  intro p t _ τ _
  simp only [unitSupplyNetwork_producerAntigens, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, one_mul, heq t τ]
  exact ⟨le_rfl, le_rfl⟩

/-- `shortTenderSchedule2` satisfies all constraints of the manuscript's MINLP formulation for
`T = 2` and `d = 5`. -/
theorem shortTenderSchedule2_feasible :
    IsMINLPFeasible unitSupplyNetwork (unitParams 2 5) shortTenderSchedule2 := by
  have hlink : MeetsPortfolioLinking unitSupplyNetwork (unitParams 2 5) shortTenderSchedule2 :=
    unitSupplyNetwork_meetsPortfolioLinking_of_eq _ _ (fun _ _ ↦ rfl)
  rw [isMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsHorizonCoverage_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  have hcap_ge : ∀ (p : Unit) (t : ℕ),
      5 ≤ effectiveCapacity (unitParams 2 5) shortTenderSchedule2 p t := by
    intro p t
    refine (baseCapacity_le_effectiveCapacity _ _ p t
      (isAdmissibleParameters_unitParams (by omega) (by norm_num)) fun l _ ↦ ?_).trans' ?_
    · rw [shortTenderSchedule2_def]
    · rw [unitParams_def]; norm_num
  rw [unitParams_def, shortTenderSchedule2_def]
  dsimp only
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, hlink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t _ τ _
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rw [mul_zero]
      exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num
  · intro a t _ τ _ τ' _ hne
    split_ifs with h1 h2 <;> [omega; norm_num; norm_num; norm_num]
  · intro a l hl
    have hl_mem := mem_horizonSet_iff.mp hl
    have h1_win : 1 ∈ Finset.Icc (max 1 (l - 4)) l :=
      Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), hl_mem.1⟩
    have h1_end : 1 ∈ tenderEndSet 2 1 :=
      self_mem_tenderEndSet (mem_horizonSet_iff.mpr ⟨le_rfl, by omega⟩)
    have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ tenderEndSet 2 t, 0 ≤ (if t = 1 ∧ τ = 1 then (1 : ℝ) else 0) :=
      fun t _ τ _ ↦ by split_ifs <;> norm_num
    have hle1 := Finset.single_le_sum (hnonneg 1 h1_win) h1_end
    have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h1_win
    have h11 : (1 : ℝ) = if 1 = 1 ∧ 1 = 1 then 1 else 0 := by norm_num
    linarith
  · intro p t _ τ _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp only [Finset.Icc_self, Finset.sum_singleton, one_mul]
      have hc := hcap_ge p 1
      rw [unitParams_def, shortTenderSchedule2_def] at hc
      exact hc
    · norm_num
  · intro v p _ t _ τ _
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · subst h
      simp only [one_mul]
      have hc := hcap_ge p 1
      rw [unitParams_def, shortTenderSchedule2_def] at hc
      exact hc
    · norm_num
  · intro v t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_vaccineProducers, Finset.sum_singleton]
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · intro a t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_antigenVaccines, Finset.sum_singleton]
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs <;> norm_num
  · refine ⟨fun v p _ t _ ↦ ⟨fun τ _ ↦ ?_, ?_⟩, fun v t _ ↦ ⟨?_, ?_⟩, fun a t _ ↦ ?_⟩ <;>
      split_ifs <;> norm_num
  · exact ⟨fun _ _ _ _ _ ↦ isBinary_ite, fun _ _ _ _ _ ↦ isBinary_ite,
      fun _ _ _ ↦ ⟨isBinary_ite, Optimization.isBinary_zero⟩⟩

/-- In period `2`, `shortTenderSchedule2` has no active tender covering antigen `a`. -/
theorem not_hasActiveTenderAt_shortTenderSchedule2 (a : Unit) :
    ¬ HasActiveTenderAt (unitParams 2 5) shortTenderSchedule2 a 2 := by
  rw [hasActiveTenderAt_iff, shortTenderSchedule2_def]
  rintro ⟨t, _, τ, _, _, hlτ, hval⟩
  dsimp only at hval
  split_ifs at hval with h
  · omega
  · norm_num at hval

/-- `shortTenderSchedule2` fails `MeetsActiveHorizonCoverage`. -/
theorem not_meetsActiveHorizonCoverage_shortTenderSchedule2 :
    ¬ MeetsActiveHorizonCoverage (unitParams 2 5) shortTenderSchedule2 := by
  intro hcov
  have h2 : 2 ∈ horizonSet (unitParams 2 5).horizon := by
    rw [unitParams_def]
    dsimp only
    exact mem_horizonSet_iff.mpr ⟨by omega, by omega⟩
  have hact := (meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt
    ((isMINLPFeasible_def _ _ _).mp shortTenderSchedule2_feasible).2.2.2.2.2.2.2.2.2.2.2.2).mp
    hcov () 2 h2
  exact not_hasActiveTenderAt_shortTenderSchedule2 () hact

/-- `shortTenderSchedule2` is not feasible for the repaired MINLP formulation. -/
theorem not_isRepairedMINLPFeasible_shortTenderSchedule2 :
    ¬ IsRepairedMINLPFeasible unitSupplyNetwork (unitParams 2 5) shortTenderSchedule2 := by
  intro hfeas
  exact not_meetsActiveHorizonCoverage_shortTenderSchedule2
    ((isRepairedMINLPFeasible_def _ _ _).mp hfeas).2.2.2.1

/-- Ten-period counterexample schedule initiating only two 1-year tenders `F_{a,1,1} = 1` and
`F_{a,6,6} = 1`, leaving periods `{2, 3, 4, 5, 7, 8, 9, 10}` without any active tender. -/
noncomputable def shortTenderSchedule10 : TenderSchedule Unit Unit Unit where
  tender := fun _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0
  commitment := fun _ _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0
  delivery := fun _ _ t ↦ if t = 1 ∨ t = 6 then 1 else 0
  produces := fun _ t ↦ if t = 1 ∨ t = 6 then 1 else 0
  hasCommitment := fun _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0
  extendsCap := fun _ _ ↦ 0
  inventory := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else ((5 - t % 5 : ℕ) : ℝ) / 5 -
    if t % 5 = 0 then 1 else 0
  vaccinated := fun _ t ↦ if t = 1 then (2 : ℝ) / 5 else (1 : ℝ) / 5
  unvaccinated := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0

lemma shortTenderSchedule10_def :
    shortTenderSchedule10 = {
      tender := fun _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0,
      commitment := fun _ _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0,
      delivery := fun _ _ t ↦ if t = 1 ∨ t = 6 then 1 else 0,
      produces := fun _ t ↦ if t = 1 ∨ t = 6 then 1 else 0,
      hasCommitment := fun _ t τ ↦ if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then 1 else 0,
      extendsCap := fun _ _ ↦ 0,
      inventory := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else ((5 - t % 5 : ℕ) : ℝ) / 5 -
        if t % 5 = 0 then 1 else 0,
      vaccinated := fun _ t ↦ if t = 1 then (2 : ℝ) / 5 else (1 : ℝ) / 5,
      unvaccinated := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0
    } := rfl

/-- `shortTenderSchedule10` satisfies all constraints of the manuscript's MINLP formulation for
`T = 10` and `d = 1 / 5`. -/
theorem shortTenderSchedule10_feasible :
    IsMINLPFeasible unitSupplyNetwork (unitParams 10 (1 / 5)) shortTenderSchedule10 := by
  have hlink : MeetsPortfolioLinking unitSupplyNetwork (unitParams 10 (1 / 5))
      shortTenderSchedule10 := unitSupplyNetwork_meetsPortfolioLinking_of_eq _ _ (fun _ _ ↦ rfl)
  rw [isMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsHorizonCoverage_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  have hcap_ge : ∀ (p : Unit) (t : ℕ),
      1 ≤ effectiveCapacity (unitParams 10 (1 / 5)) shortTenderSchedule10 p t := by
    intro p t
    refine (baseCapacity_le_effectiveCapacity _ _ p t
      (isAdmissibleParameters_unitParams (by omega) (by norm_num)) fun l _ ↦ ?_).trans' ?_
    · rw [shortTenderSchedule10_def]
    · rw [unitParams_def]; norm_num
  rw [unitParams_def, shortTenderSchedule10_def]
  dsimp only
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, hlink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t _ τ _
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [unitSupplyNetwork_antigenProducers, Finset.sum_singleton, Finset.Icc_self]
          norm_num
    · rw [mul_zero]
      exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num
  · intro a t _ τ _ τ' _ hne
    split_ifs with h1 h2 <;> [omega; norm_num; norm_num; norm_num]
  · intro a l hl
    have hl_mem := mem_horizonSet_iff.mp hl
    have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ tenderEndSet 10 t,
          0 ≤ (if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then (1 : ℝ) else 0) :=
      fun t _ τ _ ↦ by split_ifs <;> norm_num
    rcases le_or_gt l 5 with hl5 | hl6
    · have h1_win : 1 ∈ Finset.Icc (max 1 (l - 4)) l :=
        Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), hl_mem.1⟩
      have h1_end : 1 ∈ tenderEndSet 10 1 :=
        self_mem_tenderEndSet (mem_horizonSet_iff.mpr ⟨le_rfl, by omega⟩)
      have hle1 := Finset.single_le_sum (hnonneg 1 h1_win) h1_end
      have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h1_win
      have h11 : (1 : ℝ) = if (1 = 1 ∧ 1 = 1) ∨ (1 = 6 ∧ 1 = 6) then 1 else 0 := by norm_num
      linarith
    · have h6_win : 6 ∈ Finset.Icc (max 1 (l - 4)) l :=
        Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
      have h6_end : 6 ∈ tenderEndSet 10 6 :=
        self_mem_tenderEndSet (mem_horizonSet_iff.mpr ⟨by omega, by omega⟩)
      have hle1 := Finset.single_le_sum (hnonneg 6 h6_win) h6_end
      have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h6_win
      have h66 : (1 : ℝ) = if (6 = 1 ∧ 6 = 1) ∨ (6 = 6 ∧ 6 = 6) then 1 else 0 := by norm_num
      linarith
  · intro p t _ τ _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Finset.Icc_self, Finset.sum_singleton, one_mul]
        have hc := hcap_ge p 1
        rw [unitParams_def, shortTenderSchedule10_def] at hc
        exact hc
      · simp only [Finset.Icc_self, Finset.sum_singleton, one_mul]
        have hc := hcap_ge p 6
        rw [unitParams_def, shortTenderSchedule10_def] at hc
        exact hc
    · norm_num
  · intro v p _ t _ τ _
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [Finset.Icc_self, Finset.sum_singleton]
          norm_num
    · norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · rcases h with rfl | rfl
      · simp only [one_mul]
        have hc := hcap_ge p 1
        rw [unitParams_def, shortTenderSchedule10_def] at hc
        exact hc
      · simp only [one_mul]
        have hc := hcap_ge p 6
        rw [unitParams_def, shortTenderSchedule10_def] at hc
        exact hc
    · norm_num
  · intro v t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_vaccineProducers, Finset.sum_singleton]
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
        t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_antigenVaccines, Finset.sum_singleton]
    (split_ifs <;> try omega) <;> norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs <;> norm_num
  · refine ⟨fun v p _ t _ ↦ ⟨fun τ _ ↦ ?_, ?_⟩, fun v t ht ↦ ⟨?_, ?_⟩, fun a t _ ↦ ?_⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · have ht_mem := mem_horizonSet_iff.mp ht
      have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
          t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  · exact ⟨fun _ _ _ _ _ ↦ isBinary_ite, fun _ _ _ _ _ ↦ isBinary_ite,
      fun _ _ _ ↦ ⟨isBinary_ite, Optimization.isBinary_zero⟩⟩

/-- For every period `l ∈ horizonSet 10` other than `1` and `6` (8 of the 10 periods),
`shortTenderSchedule10` has no active tender covering antigen `a`. -/
theorem not_hasActiveTenderAt_shortTenderSchedule10 (a : Unit) {l : ℕ}
    (hl1 : l ≠ 1) (hl6 : l ≠ 6) :
    ¬ HasActiveTenderAt (unitParams 10 (1 / 5)) shortTenderSchedule10 a l := by
  rw [hasActiveTenderAt_iff, shortTenderSchedule10_def]
  rintro ⟨t, _, τ, _, htl, hlτ, hval⟩
  dsimp only at hval
  split_ifs at hval with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · norm_num at hval

/-- Repaired two-tender schedule over `T = 10` using two 5-year tenders `[1, 5]` and `[6, 10]`,
witnessing that the repaired MINLP feasible set is inhabited on `(unitSupplyNetwork,
unitParams 10 (1 / 5))`. -/
noncomputable def repairedTenderSchedule10 : TenderSchedule Unit Unit Unit where
  tender := fun _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 1 else 0
  commitment := fun _ _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 3 else 0
  delivery := fun _ _ _ ↦ (3 : ℝ) / 5
  produces := fun _ _ ↦ 1
  hasCommitment := fun _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 1 else 0
  extendsCap := fun _ _ ↦ 0
  inventory := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0
  vaccinated := fun _ t ↦ if t = 1 then (4 : ℝ) / 5 else (3 : ℝ) / 5
  unvaccinated := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0

lemma repairedTenderSchedule10_def :
    repairedTenderSchedule10 = {
      tender := fun _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 1 else 0,
      commitment := fun _ _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 3 else 0,
      delivery := fun _ _ _ ↦ (3 : ℝ) / 5, produces := fun _ _ ↦ 1,
      hasCommitment := fun _ t τ ↦ if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then 1 else 0,
      extendsCap := fun _ _ ↦ 0, inventory := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0,
      vaccinated := fun _ t ↦ if t = 1 then (4 : ℝ) / 5 else (3 : ℝ) / 5,
      unvaccinated := fun _ t ↦ if t = 0 then (1 : ℝ) / 5 else 0
    } := rfl

/-- `repairedTenderSchedule10` is feasible for the repaired MINLP formulation. -/
theorem repairedTenderSchedule10_feasible :
    IsRepairedMINLPFeasible unitSupplyNetwork (unitParams 10 (1 / 5)) repairedTenderSchedule10 := by
  have hlink : MeetsPortfolioLinking unitSupplyNetwork (unitParams 10 (1 / 5))
      repairedTenderSchedule10 := unitSupplyNetwork_meetsPortfolioLinking_of_eq _ _ (fun _ _ ↦ rfl)
  rw [isRepairedMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsActiveHorizonCoverage_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  have hcap3 : ∀ (p : Unit) (l : ℕ),
      3 ≤ effectiveCapacity (unitParams 10 (1 / 5)) repairedTenderSchedule10 p l := by
    intro p l
    refine (baseCapacity_le_effectiveCapacity _ _ p l
      (isAdmissibleParameters_unitParams (by omega) (by norm_num)) fun k _ ↦ ?_).trans' ?_
    · rw [repairedTenderSchedule10_def]
    · rw [unitParams_def]; norm_num
  rw [unitParams_def, repairedTenderSchedule10_def]
  dsimp only
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, hlink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t _ τ _
    simp only [unitSupplyNetwork_antigenProducers, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · rw [mul_zero]
      positivity
  · intro a t _ τ _ τ' _ hne
    split_ifs with h1 h2 <;> [omega; norm_num; norm_num; norm_num]
  · intro a l hl
    have hl_mem := mem_horizonSet_iff.mp hl
    have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ (tenderEndSet 10 t).filter (fun τ ↦ l ≤ τ),
          0 ≤ (if (t = 1 ∧ τ = 5) ∨ (t = 6 ∧ τ = 10) then (1 : ℝ) else 0) :=
      fun t _ τ _ ↦ by split_ifs <;> norm_num
    rcases le_or_gt l 5 with hl5 | hl6
    · have h1_win : 1 ∈ Finset.Icc (max 1 (l - 4)) l :=
        Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), hl_mem.1⟩
      have h5_end : 5 ∈ (tenderEndSet 10 1).filter (fun τ ↦ l ≤ τ) :=
        Finset.mem_filter.mpr ⟨mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, by omega⟩, hl5⟩
      have hle1 := Finset.single_le_sum (hnonneg 1 h1_win) h5_end
      have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h1_win
      have h15 : (1 : ℝ) = if (1 = 1 ∧ 5 = 5) ∨ (1 = 6 ∧ 5 = 10) then 1 else 0 := by norm_num
      linarith
    · have h6_win : 6 ∈ Finset.Icc (max 1 (l - 4)) l :=
        Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
      have h10_end : 10 ∈ (tenderEndSet 10 6).filter (fun τ ↦ l ≤ τ) :=
        Finset.mem_filter.mpr ⟨mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, by omega⟩, hl_mem.2⟩
      have hle1 := Finset.single_le_sum (hnonneg 6 h6_win) h10_end
      have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h6_win
      have h610 : (1 : ℝ) = if (6 = 1 ∧ 10 = 5) ∨ (6 = 6 ∧ 10 = 10) then 1 else 0 := by norm_num
      linarith
  · intro p t _ τ _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1_mem : 1 ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hsum := Finset.single_le_sum (fun l _ ↦ (by linarith [hcap3 p l] :
          0 ≤ effectiveCapacity (unitParams 10 (1 / 5)) repairedTenderSchedule10 p l)) h1_mem
        have hc := hcap3 p 1
        rw [unitParams_def, repairedTenderSchedule10_def] at hsum hc
        linarith
      · have h6_mem : 6 ∈ Finset.Icc 6 10 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hsum := Finset.single_le_sum (fun l _ ↦ (by linarith [hcap3 p l] :
          0 ≤ effectiveCapacity (unitParams 10 (1 / 5)) repairedTenderSchedule10 p l)) h6_mem
        have hc := hcap3 p 6
        rw [unitParams_def, repairedTenderSchedule10_def] at hsum hc
        linarith
    · norm_num
  · intro v p _ t _ τ _
    simp only [Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton, one_mul]
    have hc := hcap3 p t
    rw [unitParams_def, repairedTenderSchedule10_def] at hc
    linarith
  · intro v t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_vaccineProducers, Finset.sum_singleton]
    (split_ifs <;> try omega) <;> norm_num
  · intro a t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [unitSupplyNetwork_antigenVaccines, Finset.sum_singleton]
    (split_ifs <;> try omega) <;> norm_num
  · intro p t _
    simp only [unitSupplyNetwork_producerVaccines, Finset.sum_singleton]
    norm_num
  · refine ⟨fun v p _ t _ ↦ ⟨fun τ _ ↦ ?_, ?_⟩, fun v t _ ↦ ⟨?_, ?_⟩, fun a t _ ↦ ?_⟩ <;>
      (try split_ifs) <;> norm_num
  · exact ⟨fun _ _ _ _ _ ↦ isBinary_ite, fun _ _ _ _ _ ↦ isBinary_ite,
      fun _ _ _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩⟩

private lemma shortTenderSchedule10_periodTenderCost (t : ℕ) (ht : t ∈ horizonSet 10) :
    periodTenderCost (unitParams 10 (1 / 5)) shortTenderSchedule10 t =
      if t = 1 ∨ t = 6 then 1 else 0 := by
  have ht_mem := mem_horizonSet_iff.mp ht
  rw [periodTenderCost_def, unitParams_def, shortTenderSchedule10_def]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
  have hcases : t = 1 ∨ t = 6 ∨ (t ≠ 1 ∧ t ≠ 6) := by omega
  rcases hcases with rfl | rfl | ⟨ht1, ht6⟩
  · have h1_mem : 1 ∈ tenderEndSet 10 1 := self_mem_tenderEndSet ht
    have hsum : ∑ τ ∈ tenderEndSet 10 1,
        (if (1 = 1 ∧ τ = 1) ∨ (1 = 6 ∧ τ = 6) then (1 : ℝ) else 0) =
        ∑ τ ∈ tenderEndSet 10 1, (if τ = 1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> [rfl; omega; omega; rfl]
    rw [hsum, Finset.sum_ite_eq' (tenderEndSet 10 1) 1 (fun _ ↦ (1 : ℝ))]
    simp [h1_mem]
  · have h6_mem : 6 ∈ tenderEndSet 10 6 := self_mem_tenderEndSet ht
    have hsum : ∑ τ ∈ tenderEndSet 10 6,
        (if (6 = 1 ∧ τ = 1) ∨ (6 = 6 ∧ τ = 6) then (1 : ℝ) else 0) =
        ∑ τ ∈ tenderEndSet 10 6, (if τ = 6 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> [rfl; omega; omega; rfl]
    rw [hsum, Finset.sum_ite_eq' (tenderEndSet 10 6) 6 (fun _ ↦ (1 : ℝ))]
    simp [h6_mem]
  · have hsum : ∑ τ ∈ tenderEndSet 10 t,
        (if (t = 1 ∧ τ = 1) ∨ (t = 6 ∧ τ = 6) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun τ _ ↦ by split_ifs <;> [omega; rfl]
    rw [hsum]
    split_ifs <;> [omega; rfl]

/-- Strict suboptimality anomaly: `totalObjective` on `shortTenderSchedule10` is strictly less
than `totalObjective` on every schedule feasible for the repaired MINLP formulation. -/
theorem shortTenderSchedule10_strictly_better_than_repaired
    (sched' : TenderSchedule Unit Unit Unit)
    (hfeas' : IsRepairedMINLPFeasible unitSupplyNetwork (unitParams 10 (1 / 5)) sched') :
    totalObjective unitSupplyNetwork (unitParams 10 (1 / 5)) shortTenderSchedule10 <
      totalObjective unitSupplyNetwork (unitParams 10 (1 / 5)) sched' := by
  obtain ⟨_, hsup', _, hcov', _, _, _, _, _, _, hroi', hnn', hbin'⟩ :=
    (isRepairedMINLPFeasible_def unitSupplyNetwork (unitParams 10 (1 / 5)) sched').mp hfeas'
  have hY' : ∀ t ∈ horizonSet 10, sched'.produces () t = 1 := by
    intro t ht
    have hact := (meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt hbin').mp hcov' () t ht
    obtain ⟨t₀, ht₀, τ₀, hτ₀, htl, hlτ, hF⟩ := (hasActiveTenderAt_iff _ _ _ _).mp hact
    have hsup_t₀ := (meetsTenderSupply_def _ _ _).mp hsup' () t₀ ht₀ τ₀ hτ₀
    simp only [hF, mul_one, unitSupplyNetwork_antigenProducers, Finset.sum_singleton] at hsup_t₀
    by_contra hne
    have ht_icc : t ∈ Finset.Icc t₀ τ₀ := Finset.mem_Icc.mpr ⟨htl, hlτ⟩
    have ht₀_mem := mem_horizonSet_iff.mp ht₀
    have hτ₀_mem := (mem_tenderEndSet_iff_le.mp hτ₀).2.2
    have hbin_Y := (meetsBinaryIntegrality_def _ _).mp hbin' |>.2.2
    have hY0 : sched'.produces () t = 0 := (hbin_Y () t ht).1.eq_zero_of_ne_one hne
    have hle : ∑ l ∈ Finset.Icc t₀ τ₀, sched'.produces () l ≤ ((τ₀ - t₀ : ℕ) : ℝ) := by
      refine sum_Icc_le_sub_of_le_one_of_eq_zero ht_icc (fun l hl ↦ ?_) hY0
      have hl_icc := Finset.mem_Icc.mp hl
      have hl_mem : l ∈ horizonSet 10 :=
        mem_horizonSet_iff.mpr ⟨ht₀_mem.1.trans hl_icc.1, hl_icc.2.trans hτ₀_mem⟩
      exact (hbin_Y () l hl_mem).1.le_one
    have hlt : ((τ₀ - t₀ : ℕ) : ℝ) < ((τ₀ - t₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  have hpurch' : ∀ t ∈ horizonSet 10,
      (6 : ℝ) / 5 ≤ periodPurchaseCost unitSupplyNetwork (unitParams 10 (1 / 5)) sched' t := by
    intro t ht
    have hroi_t := producer_revenue_ge_roi_setup_of_produces_eq_one hroi' ht (hY' t ht)
    rw [periodPurchaseCost_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      unitSupplyNetwork_producerVaccines, unitSupplyNetwork_vaccineProducers] at hroi_t ⊢
    rw [unitParams_def] at hroi_t ⊢
    linarith
  have hlower : ∑ t ∈ horizonSet 10, (9 / 10 : ℝ) ^ t * (6 / 5) ≤
      totalObjective unitSupplyNetwork (unitParams 10 (1 / 5)) sched' := by
    rw [totalObjective_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hF_bin := (meetsBinaryIntegrality_def _ _).mp hbin' |>.1
    have hL_bin := (meetsBinaryIntegrality_def _ _).mp hbin' |>.2.2
    have hinv_nn := (meetsNonnegativity_def _ _ _).mp hnn' |>.2.1
    have hunvax_nn := (meetsNonnegativity_def _ _ _).mp hnn' |>.2.2
    have htend0 : 0 ≤ periodTenderCost (unitParams 10 (1 / 5)) sched' t := by
      rw [periodTenderCost_def]
      refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun τ hτ ↦ mul_nonneg ?_
        (hF_bin a t ht τ hτ).nonneg
      rw [unitParams_def]
      norm_num
    have hunvax0 : 0 ≤ periodUnvaxCost (unitParams 10 (1 / 5)) sched' t := by
      rw [periodUnvaxCost_def]
      refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (hunvax_nn a t ht)
      rw [unitParams_def]
      norm_num
    have hhold0 : 0 ≤ periodHoldingCost (unitParams 10 (1 / 5)) sched' t := by
      rw [periodHoldingCost_def]
      refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ?_ (hinv_nn v t ht).1
      rw [unitParams_def]
      norm_num
    have hcap0 : 0 ≤ periodCapExtCost (unitParams 10 (1 / 5)) sched' t := by
      rw [periodCapExtCost_def]
      refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ (hL_bin p t ht).2.nonneg
      rw [unitParams_def]
      norm_num
    have hp := hpurch' t ht
    have hdisc : (unitParams 10 (1 / 5)).discountFactor = 9 / 10 := by rw [unitParams_def]
    rw [hdisc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hshort_eq : totalObjective unitSupplyNetwork (unitParams 10 (1 / 5)) shortTenderSchedule10 =
      ∑ t ∈ Finset.Icc 1 10, (9 / 10 : ℝ) ^ t *
        ((if t = 1 ∨ t = 6 then (1 : ℝ) else 0) +
          2 * (if t = 1 ∨ t = 6 then (1 : ℝ) else 0) +
          (1 : ℝ) / 50 * shortTenderSchedule10.inventory () t) := by
    rw [totalObjective_def]
    have hhor : (unitParams 10 (1 / 5)).horizon = 10 := by rw [unitParams_def]
    rw [hhor, horizonSet_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_hor : t ∈ horizonSet 10 := by rwa [horizonSet_def]
    have ht0 : t ≠ 0 := by
      have hmem := Finset.mem_Icc.mp ht
      omega
    rw [shortTenderSchedule10_periodTenderCost t ht_hor]
    rw [periodPurchaseCost_def, periodUnvaxCost_def, periodHoldingCost_def, periodCapExtCost_def,
      unitParams_def, shortTenderSchedule10_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      unitSupplyNetwork_vaccineProducers, ht0, ↓reduceIte]
    ring
  have hrhs_eq : ∑ t ∈ horizonSet 10, (9 / 10 : ℝ) ^ t * (6 / 5) =
      ∑ t ∈ Finset.Icc 1 10, (9 / 10 : ℝ) ^ t * ((6 : ℝ) / 5) := by
    rw [horizonSet_def]
  rw [hshort_eq]
  rw [hrhs_eq] at hlower
  have hstrict : ∑ t ∈ Finset.Icc 1 10, (9 / 10 : ℝ) ^ t *
      ((if t = 1 ∨ t = 6 then (1 : ℝ) else 0) +
        2 * (if t = 1 ∨ t = 6 then (1 : ℝ) else 0) +
        (1 : ℝ) / 50 * shortTenderSchedule10.inventory () t) <
      ∑ t ∈ Finset.Icc 1 10, (9 / 10 : ℝ) ^ t * ((6 : ℝ) / 5) := by
    rw [shortTenderSchedule10_def, sum_Icc_one_ten, sum_Icc_one_ten]
    norm_num
  exact lt_of_lt_of_le hstrict hlower

end HorizonCoverageDiscrepancy

/-! ### Discrepancy 2: Aggregate vs. Per-Period Tender Supply -/

section TenderSupplyAnalysis

/-- Disaggregated per-period tender supply implies the manuscript's aggregate multi-period tender
supply inequality. -/
theorem MeetsStrictTenderSupply.toMeetsTenderSupply {V A P : Type*} [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hstrict : MeetsStrictTenderSupply net params sched) :
    MeetsTenderSupply net params sched := by
  rw [meetsTenderSupply_def]
  have hstrict' := (meetsStrictTenderSupply_def net params sched).mp hstrict
  intro a t ht τ hτ
  have htτ : t ≤ τ := (mem_tenderEndSet_iff_le.mp hτ).1
  have hsum : ∑ _l ∈ Finset.Icc t τ, sched.tender a t τ ≤
      ∑ l ∈ Finset.Icc t τ, ∑ p ∈ net.antigenProducers a, sched.produces p l :=
    Finset.sum_le_sum fun l hl ↦ hstrict' a t ht τ hτ l hl
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Finset.sum_comm] at hsum
  have hcard : τ + 1 - t = τ - t + 1 := by omega
  rwa [hcard] at hsum

/-- Under aggregate tender supply and binary integrality, any active tender `F_{atτ} = 1` requires
at least one producer `p ∈ P_a` to produce (`Y_{pl} = 1`) in at least one period `l ∈ {t, ..., τ}`.
-/
theorem exists_producer_active_of_tender_eq_one {V A P : Type*} [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hsup : MeetsTenderSupply net params sched)
    (hbin : MeetsBinaryIntegrality params sched)
    {a : A} {t τ : ℕ}
    (ht : t ∈ horizonSet params.horizon)
    (hτ : τ ∈ tenderEndSet params.horizon t)
    (hF : sched.tender a t τ = 1) :
    ∃ p ∈ net.antigenProducers a, ∃ l ∈ Finset.Icc t τ, sched.produces p l = 1 := by
  have hsup' := (meetsTenderSupply_def net params sched).mp hsup a t ht τ hτ
  rw [hF, mul_one] at hsup'
  have hpos : (1 : ℝ) ≤ ((τ - t + 1 : ℕ) : ℝ) := by exact_mod_cast tenderDuration_pos t τ
  by_contra hno
  push Not at hno
  have ht_mem := mem_horizonSet_iff.mp ht
  have hτ_mem := (mem_tenderEndSet_iff_le.mp hτ).2.2
  have hY_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.2.2
  have hsum0 : ∑ p ∈ net.antigenProducers a, ∑ l ∈ Finset.Icc t τ, sched.produces p l = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_icc := Finset.mem_Icc.mp hl
    have hl_mem : l ∈ horizonSet params.horizon :=
      mem_horizonSet_iff.mpr ⟨ht_mem.1.trans hl_icc.1, hl_icc.2.trans hτ_mem⟩
    exact (hY_bin p l hl_mem).1.eq_zero_of_ne_one (hno p hp l hl)
  linarith

/-- For any antigen `a` served by at most one producer (`|P_a| ≤ 1`), aggregate tender supply and
binary integrality force per-period production `F_{atτ} ≤ ∑_{p ∈ P_a} Y_{pl}` in every period
`l ∈ {t, ..., τ}`. -/
theorem meetsStrictTenderSupply_of_card_le_one {V A P : Type*} [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P}
    (hsup : MeetsTenderSupply net params sched)
    (hbin : MeetsBinaryIntegrality params sched)
    {a : A} (hcard : (net.antigenProducers a).card ≤ 1)
    {t τ : ℕ} (ht : t ∈ horizonSet params.horizon) (hτ : τ ∈ tenderEndSet params.horizon t)
    {l : ℕ} (hl : l ∈ Finset.Icc t τ) :
    sched.tender a t τ ≤ ∑ p ∈ net.antigenProducers a, sched.produces p l := by
  have hF_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.1
  have hY_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.2.2
  have ht_mem := mem_horizonSet_iff.mp ht
  have hτ_mem := (mem_tenderEndSet_iff_le.mp hτ).2.2
  have hl_icc := Finset.mem_Icc.mp hl
  have hl_mem : l ∈ horizonSet params.horizon :=
    mem_horizonSet_iff.mpr ⟨ht_mem.1.trans hl_icc.1, hl_icc.2.trans hτ_mem⟩
  rcases (Optimization.isBinary_iff _).mp (hF_bin a t ht τ hτ) with hF0 | hF1
  · rw [hF0]
    exact Finset.sum_nonneg fun p _ ↦ (hY_bin p l hl_mem).1.nonneg
  · have hsup' := (meetsTenderSupply_def net params sched).mp hsup a t ht τ hτ
    rw [hF1, mul_one] at hsup'
    have hcard_cases : (net.antigenProducers a).card = 0 ∨
        (net.antigenProducers a).card = 1 := by omega
    rcases hcard_cases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsup'
      have hpos : (1 : ℝ) ≤ ((τ - t + 1 : ℕ) : ℝ) := by exact_mod_cast tenderDuration_pos t τ
      linarith
    · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h1
      rw [hp₀, Finset.sum_singleton] at hsup' ⊢
      rw [hF1]
      by_contra hne_le
      have hY_ne : sched.produces p₀ l ≠ 1 := by
        intro hY1
        linarith
      have hY0 : sched.produces p₀ l = 0 := (hY_bin p₀ l hl_mem).1.eq_zero_of_ne_one hY_ne
      have hle : ∑ k ∈ Finset.Icc t τ, sched.produces p₀ k ≤ ((τ - t : ℕ) : ℝ) := by
        refine sum_Icc_le_sub_of_le_one_of_eq_zero hl (fun k hk ↦ ?_) hY0
        have hk_icc := Finset.mem_Icc.mp hk
        have hk_mem : k ∈ horizonSet params.horizon :=
          mem_horizonSet_iff.mpr ⟨ht_mem.1.trans hk_icc.1, hk_icc.2.trans hτ_mem⟩
        exact (hY_bin p₀ k hk_mem).1.le_one
      have hlt : ((τ - t : ℕ) : ℝ) < ((τ - t + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self _
      linarith

/-- Single-antigen, single-vaccine, two-producer supply network. -/
def twoProducerNetwork : SupplyNetwork Unit Unit (Fin 2) where
  vaccineAntigens := fun _ ↦ {()}
  producerVaccines := fun _ ↦ {()}

lemma twoProducerNetwork_def :
    twoProducerNetwork =
      { vaccineAntigens := fun _ ↦ {()}, producerVaccines := fun _ ↦ {()} } := rfl

@[simp]
lemma twoProducerNetwork_antigenVaccines (a : Unit) :
    twoProducerNetwork.antigenVaccines a = {()} := by
  rw [SupplyNetwork.antigenVaccines_def, twoProducerNetwork_def]
  ext x
  simp

@[simp]
lemma twoProducerNetwork_vaccineProducers (v : Unit) :
    twoProducerNetwork.vaccineProducers v = Finset.univ := by
  rw [SupplyNetwork.vaccineProducers_def, twoProducerNetwork_def]
  ext x
  simp

@[simp]
lemma twoProducerNetwork_producerVaccines (p : Fin 2) :
    twoProducerNetwork.producerVaccines p = {()} := by
  rw [twoProducerNetwork_def]

@[simp]
lemma twoProducerNetwork_producerAntigens (p : Fin 2) :
    twoProducerNetwork.producerAntigens p = {()} := by
  rw [SupplyNetwork.producerAntigens_def, twoProducerNetwork_def]
  simp

@[simp]
lemma twoProducerNetwork_antigenProducers (a : Unit) :
    twoProducerNetwork.antigenProducers a = Finset.univ := by
  rw [SupplyNetwork.antigenProducers_def]
  ext x
  simp

/-- Strictly positive admissible parameters on `twoProducerNetwork` for a 2-period horizon. -/
noncomputable def twoProducerParams : TenderParameters Unit Unit (Fin 2) where
  horizon := 2
  roi := fun _ _ ↦ (1 : ℝ) / 5
  demand := fun _ _ ↦ 5
  prodSetupCost := fun _ _ _ ↦ 1
  baseCapacity := fun _ _ ↦ 10
  holdingRate := fun _ ↦ (1 : ℝ) / 10
  tenderSetupCost := fun _ ↦ 1
  reservationPrice := fun _ _ _ ↦ 2
  capExtCost := fun _ ↦ 1
  avgPrice := fun _ _ ↦ 2
  capExtRate := (1 : ℝ) / 2
  initUnvax := fun _ ↦ 1
  initInventory := fun _ ↦ 1
  unvaxPenalty := 10
  discountFactor := (9 : ℝ) / 10

lemma twoProducerParams_def :
    twoProducerParams = {
      horizon := 2, roi := fun _ _ ↦ (1 : ℝ) / 5, demand := fun _ _ ↦ 5,
      prodSetupCost := fun _ _ _ ↦ 1, baseCapacity := fun _ _ ↦ 10,
      holdingRate := fun _ ↦ (1 : ℝ) / 10, tenderSetupCost := fun _ ↦ 1,
      reservationPrice := fun _ _ _ ↦ 2, capExtCost := fun _ ↦ 1,
      avgPrice := fun _ _ ↦ 2, capExtRate := (1 : ℝ) / 2, initUnvax := fun _ ↦ 1,
      initInventory := fun _ ↦ 1, unvaxPenalty := 10, discountFactor := (9 : ℝ) / 10 } := rfl

/-- `twoProducerParams` satisfies `IsAdmissibleParameters`. -/
theorem isAdmissibleParameters_twoProducerParams :
    IsAdmissibleParameters twoProducerParams := by
  rw [isAdmissibleParameters_def, twoProducerParams_def]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> simp

/-- Two-producer, two-period schedule with active 2-period tender `F_{a,1,2} = 1`, both producers
active in period 1 (`Y_{0,1} = Y_{1,1} = 1`), and neither producing in period 2
(`Y_{0,2} = Y_{1,2} = 0`). -/
def twoProducerSchedule : TenderSchedule Unit Unit (Fin 2) where
  tender := fun _ t τ ↦ if t = 1 ∧ τ = 2 then 1 else 0
  commitment := fun _ _ t τ ↦ if t = 1 ∧ τ = 2 then 5 else 0
  delivery := fun _ _ t ↦ if t = 1 then 5 else 0
  produces := fun _ t ↦ if t = 1 then 1 else 0
  hasCommitment := fun _ t τ ↦ if t = 1 ∧ τ = 2 then 1 else 0
  extendsCap := fun _ _ ↦ 0
  inventory := fun _ t ↦ if t = 0 then 1 else if t = 1 then 5 else 0
  vaccinated := fun _ t ↦ if t = 1 then 6 else 5
  unvaccinated := fun _ t ↦ if t = 0 then 1 else 0

lemma twoProducerSchedule_def :
    twoProducerSchedule = {
      tender := fun _ t τ ↦ if t = 1 ∧ τ = 2 then 1 else 0,
      commitment := fun _ _ t τ ↦ if t = 1 ∧ τ = 2 then 5 else 0,
      delivery := fun _ _ t ↦ if t = 1 then 5 else 0, produces := fun _ t ↦ if t = 1 then 1 else 0,
      hasCommitment := fun _ t τ ↦ if t = 1 ∧ τ = 2 then 1 else 0, extendsCap := fun _ _ ↦ 0,
      inventory := fun _ t ↦ if t = 0 then 1 else if t = 1 then 5 else 0,
      vaccinated := fun _ t ↦ if t = 1 then 6 else 5,
      unvaccinated := fun _ t ↦ if t = 0 then 1 else 0 } := rfl

private lemma twoProducerSchedule_repairedFeasible :
    IsRepairedMINLPFeasible twoProducerNetwork twoProducerParams twoProducerSchedule := by
  rw [isRepairedMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsActiveHorizonCoverage_def, meetsPortfolioLinking_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  have hcap1 : ∀ (p : Fin 2) (l : ℕ),
      5 ≤ effectiveCapacity twoProducerParams twoProducerSchedule p l := by
    intro p l
    refine (baseCapacity_le_effectiveCapacity _ _ p l
      isAdmissibleParameters_twoProducerParams fun k _ ↦ ?_).trans' ?_
    · rw [twoProducerSchedule_def]
    · rw [twoProducerParams_def]; norm_num
  rw [twoProducerParams_def, twoProducerSchedule_def]
  dsimp only
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t _ τ _
    simp only [twoProducerNetwork_antigenProducers, Fin.sum_univ_two]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [sum_Icc_one_two]
      norm_num
    · rw [mul_zero]
      exact add_nonneg (Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num)
  · intro a t _ τ _ τ' _ hne
    split_ifs with h1 h2 <;> [omega; norm_num; norm_num; norm_num]
  · intro a l hl
    have hl_mem := mem_horizonSet_iff.mp hl
    have h1_win : 1 ∈ Finset.Icc (max 1 (l - 4)) l :=
      Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), hl_mem.1⟩
    have h2_end : 2 ∈ (tenderEndSet 2 1).filter (fun τ ↦ l ≤ τ) :=
      Finset.mem_filter.mpr ⟨mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, by omega⟩, hl_mem.2⟩
    have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ (tenderEndSet 2 t).filter (fun τ ↦ l ≤ τ),
          0 ≤ (if t = 1 ∧ τ = 2 then (1 : ℝ) else 0) :=
      fun t _ τ _ ↦ by split_ifs <;> norm_num
    have hle1 := Finset.single_le_sum (hnonneg 1 h1_win) h2_end
    have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) h1_win
    have h12 : (1 : ℝ) = if 1 = 1 ∧ 2 = 2 then 1 else 0 := by norm_num
    linarith
  · intro p t _ τ _
    simp only [twoProducerNetwork_producerAntigens, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, one_mul]
    split_ifs <;> norm_num
  · intro p t _ τ _
    simp only [twoProducerNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have h1_mem : 1 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsum := Finset.single_le_sum (fun l _ ↦ (by linarith [hcap1 p l] :
        0 ≤ effectiveCapacity twoProducerParams twoProducerSchedule p l)) h1_mem
      have hc := hcap1 p 1
      rw [twoProducerParams_def, twoProducerSchedule_def] at hsum hc
      linarith
    · norm_num
  · intro v p _ t _ τ _
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [sum_Icc_one_two]
      norm_num
    · norm_num
  · intro p t _
    simp only [twoProducerNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs with h
    · subst h
      simp only [one_mul]
      have hc := hcap1 p 1
      rw [twoProducerParams_def, twoProducerSchedule_def] at hc
      exact hc
    · norm_num
  · intro v t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [twoProducerNetwork_vaccineProducers, Fin.sum_univ_two]
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · intro a t ht
    have ht_mem := mem_horizonSet_iff.mp ht
    simp only [twoProducerNetwork_antigenVaccines, Finset.sum_singleton]
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · intro p t _
    simp only [twoProducerNetwork_producerVaccines, Finset.sum_singleton]
    split_ifs <;> norm_num
  · refine ⟨fun v p _ t _ ↦ ⟨fun τ _ ↦ ?_, ?_⟩, fun v t _ ↦ ⟨?_, ?_⟩, fun a t _ ↦ ?_⟩ <;>
      split_ifs <;> norm_num
  · exact ⟨fun _ _ _ _ _ ↦ isBinary_ite, fun _ _ _ _ _ ↦ isBinary_ite,
      fun _ _ _ ↦ ⟨isBinary_ite, Optimization.isBinary_zero⟩⟩

/-- Two-producer aggregation counterexample witness: `twoProducerSchedule` satisfies
`IsRepairedMINLPFeasible` (and hence `MeetsTenderSupply`) with `F_{(),1,2} = 1`, `Y_{0,1} = 1`,
`Y_{1,1} = 1`, and `Y_{0,2} = Y_{1,2} = 0`, yet violates `MeetsStrictTenderSupply` in period `2`.
-/
theorem twoProducerSupplyGap_witness :
    IsAdmissibleParameters twoProducerParams ∧
      twoProducerNetwork.HasFullCoverage ∧
      IsRepairedMINLPFeasible twoProducerNetwork twoProducerParams twoProducerSchedule ∧
      MeetsTenderSupply twoProducerNetwork twoProducerParams twoProducerSchedule ∧
      twoProducerSchedule.tender () 1 2 = 1 ∧
      twoProducerSchedule.produces 0 1 = 1 ∧
      twoProducerSchedule.produces 1 1 = 1 ∧
      twoProducerSchedule.produces 0 2 = 0 ∧
      twoProducerSchedule.produces 1 2 = 0 ∧
      ¬ MeetsStrictTenderSupply twoProducerNetwork twoProducerParams twoProducerSchedule := by
  refine ⟨isAdmissibleParameters_twoProducerParams, ?_, twoProducerSchedule_repairedFeasible,
    ((isRepairedMINLPFeasible_def _ _ _).mp twoProducerSchedule_repairedFeasible).2.1, ?_⟩
  · rw [SupplyNetwork.hasFullCoverage_def]
    intro a
    simp
  · have hF12 : twoProducerSchedule.tender () 1 2 = 1 := by rw [twoProducerSchedule_def]; simp
    have hY01 : twoProducerSchedule.produces 0 1 = 1 := by rw [twoProducerSchedule_def]; simp
    have hY11 : twoProducerSchedule.produces 1 1 = 1 := by rw [twoProducerSchedule_def]; simp
    have hY02 : twoProducerSchedule.produces 0 2 = 0 := by rw [twoProducerSchedule_def]; simp
    have hY12 : twoProducerSchedule.produces 1 2 = 0 := by rw [twoProducerSchedule_def]; simp
    refine ⟨hF12, hY01, hY11, hY02, hY12, ?_⟩
    intro hstrict
    have h1_hor : 1 ∈ horizonSet twoProducerParams.horizon := by
      rw [twoProducerParams_def]; dsimp only; exact mem_horizonSet_iff.mpr ⟨le_rfl, by omega⟩
    have h2_end : 2 ∈ tenderEndSet twoProducerParams.horizon 1 := by
      rw [twoProducerParams_def]; dsimp only
      exact mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, by omega⟩
    have h2 := (meetsStrictTenderSupply_def twoProducerNetwork twoProducerParams
      twoProducerSchedule).mp hstrict () 1 h1_hor 2 h2_end 2
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [twoProducerNetwork_antigenProducers, Fin.sum_univ_two, hF12, hY02, hY12,
      add_zero] at h2
    linarith

end TenderSupplyAnalysis

end Papers.arxiv_2403_07755
