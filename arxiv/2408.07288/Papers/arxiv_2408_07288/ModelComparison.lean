module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07288.ExtendedModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# TIME vs. LINEARIZED Model Comparison and Case-Study Witnesses

Formalization of Section 4.2–4.3 model validation and case-study structure of Heleno, Lesur,
and Moreira (`arXiv:2408.07288`):

1. **Global TIME vs. LINEARIZED inequity objective error bound**:
   `time_vs_linearized_objective_error_le`, bounding the absolute difference between the
   population-weighted equity objectives of any TIME-feasible and LINEARIZED-feasible solutions
   sharing investment capacities and tight deviations by the sum of household-weighted
   approximation discrepancies `( |xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k| )` scaled
   by `|pel - pvRem| / income k`.
2. **Non-degenerate Table 1 case-study witnesses**: multi-tract, multi-archetype witnesses for
   both `IsLinearizedModelFeasible` (`exists_linearizedModelFeasible_caseStudy_witness`) and
   `IsTimeModelFeasible` (`exists_timeModelFeasible_caseStudy_witness`) instantiated with the exact
   economic parameters of Section 4.2 (`tab:intervention_costs_case_study`: `3%` discount rate,
   `pvRem = 0.6 * pel`, `4`-hour battery duration, `6%` energy-burden threshold, and lifetimes
   `35`/`20`/`20`/`15`/`5` years), where households start above the `6%` threshold and reach
   `baseObjective = 0`.

## Main declarations

- `time_vs_linearized_objective_error_le`
- `exists_linearizedModelFeasible_caseStudy_witness`
- `exists_timeModelFeasible_caseStudy_witness`

## Source correspondence

Corresponds to `arXiv:2408.07288v1`:
- Section 4.2 (`tab:intervention_costs_case_study`): Table 1 investment costs, lifetimes, discount
  rate (`3%`), and net-billing ratio (`PV_rem = 0.6 * P_el`) instantiated in
  `exists_linearizedModelFeasible_caseStudy_witness` and
  `exists_timeModelFeasible_caseStudy_witness`.
- Section 4.3 (`tab:table_T`): `time_vs_linearized_objective_error_le`.

## Formalization notes

- Both case-study witness theorems certify non-vacuity of the full county-wide MILP models on a
  representative 2-tract, 2-archetype instance with Table 1 economic parameters, verified surplus
  threshold `IsSurplusThreshold`, non-electric- and electric-heating weatherization, community solar
  and wind, no storage below $Z_0^1$, and positive PV + storage co-deployment above $Z_1^1$.
- Empirical solver runtimes and numerical table values (`tab:table_T`) from the 1,019-archetype
  Wayne County simulation lie outside pure algebraic verification.

-/

@[expose] public section

namespace Papers.arxiv_2408_07288

open PaperLib

/-! ### 1. TIME vs. LINEARIZED equity objective discrepancy bound -/

section ComparisonAndWitnesses

variable {τType kType : Type*}

private lemma abs_max_sub_zero_le (a b c : ℝ) :
    |max (a - c) 0 - max (b - c) 0| ≤ |a - b| := by
  rcases le_total (a - c) 0 with ha | ha <;> rcases le_total (b - c) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    have hba : 0 ≤ b - a := by linarith
    rw [abs_sub_comm, abs_of_nonneg hba]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    have hab : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg hab]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]
    have hEq : (a - c) - (b - c) = a - b := by ring
    rw [hEq]

/-- TIME vs. LINEARIZED equity objective discrepancy bound (Section 4.3, `tab:table_T`):
when a TIME-feasible decision `xTime` and a LINEARIZED-feasible decision `xLin` share identical
energy expenditures `ec`, rooftop PV capacities `gRts`, community solar/wind allocations `gCs`,
`gCw`, and tight excess burden deviations `deltaEbPos k = max (eb k - inst.ebThreshold) 0`, the
absolute difference between their population-weighted inequity objectives is bounded by the
population- and price-gap-weighted sum of `(|xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k|)`
over `inst.eligRts`. -/
theorem time_vs_linearized_objective_error_le [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {T : ℕ}
    {prof : kType → HouseholdTimeProfile T} {approx : kType → HouseholdApproxParams}
    {xTime : TimeResolvedDecision τType kType T} {xLin : LinearizedApproxDecision τType kType}
    (hxTime : IsTimeModelFeasible inst prof xTime)
    (hxLin : IsLinearizedModelFeasible inst approx xLin)
    (hTightTime : ∀ k, xTime.deltaEbPos k = max (xTime.eb k - inst.ebThreshold) 0)
    (hTightLin : ∀ k, xLin.deltaEbPos k = max (xLin.eb k - inst.ebThreshold) 0)
    (hEc : ∀ k, xTime.ec k = xLin.ec k)
    (hRts : ∀ k, xTime.gRts k = xLin.gRts k)
    (hCs : ∀ k, xTime.gCs k = xLin.gCs k)
    (hCw : ∀ k, xTime.gCw k = xLin.gCw k)
    (hInc : ∀ k, 0 < inst.income k)
    (hNb : ∀ k, 0 ≤ inst.nb k) :
    |baseObjective inst.toBaseInstance xTime.toBaseDecision -
        baseObjective inst.toBaseInstance xLin.toBaseDecision| ≤
      ∑ k ∈ inst.eligRts,
        inst.nb k * ((|inst.pel - inst.pvRem| / inst.income k) *
          (|xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k|)) := by
  classical
  rw [baseObjective_apply, baseObjective_apply, ← Finset.sum_sub_distrib]
  have hTri :
      |∑ k : kType, (xTime.deltaEbPos k * inst.nb k - xLin.deltaEbPos k * inst.nb k)| ≤
        ∑ k : kType, |xTime.deltaEbPos k * inst.nb k - xLin.deltaEbPos k * inst.nb k| :=
    Finset.abs_sum_le_sum_abs _ _
  have hTerm : ∀ k : kType,
      |xTime.deltaEbPos k * inst.nb k - xLin.deltaEbPos k * inst.nb k| ≤
        if k ∈ inst.eligRts then
          inst.nb k * ((|inst.pel - inst.pvRem| / inst.income k) *
            (|xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k|))
        else 0 := fun k ↦ by
    by_cases hk : k ∈ inst.eligRts
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← sub_mul, abs_mul, abs_of_nonneg (hNb k),
        hTightTime k, hTightLin k, mul_comm _ (inst.nb k)]
      refine mul_le_mul_of_nonneg_left ?_ (hNb k)
      have hEb := hxTime.core.abs_eb_sub_le_of_same_investments hxLin.core
        (hEc k) (hRts k) (hCs k) (hCw k) (hInc k)
      have hEq :
          (|xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k|) *
              |inst.pel - inst.pvRem| / inst.income k =
            |inst.pel - inst.pvRem| / inst.income k *
              (|xTime.sc k - xLin.sc k| + |xTime.st k - xLin.st k|) := by
        ring
      exact (abs_max_sub_zero_le _ _ _).trans (hEb.trans_eq hEq)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      obtain ⟨hSc₁, hSt₁, hSg₁⟩ := hxTime.core.rooftop_zero_of_not_mem k hk
      obtain ⟨hSc₂, hSt₂, hSg₂⟩ := hxLin.core.rooftop_zero_of_not_mem k hk
      have hEbEq : xTime.eb k = xLin.eb k := by
        rw [hxTime.core.eb_eq k, hxLin.core.eb_eq k, hEc k, hCs k, hCw k,
          hSc₁, hSt₁, hSg₁, hSc₂, hSt₂, hSg₂]
      rw [hTightTime k, hTightLin k, hEbEq, sub_self, abs_zero]
  have hSumLe := hTri.trans (Finset.sum_le_sum fun k _ ↦ hTerm k)
  simpa [Finset.sum_ite_mem, Finset.univ_inter] using hSumLe

/-! ### 2. Non-degenerate Section 4.2 Table 1 case-study witnesses -/

private noncomputable def sampleCaseStudyInstance : ExtendedInstance (Fin 2) (Fin 2) where
  tractOf := ![0, 1]
  eligW := {0, 1}
  eligWEl := {1}
  eligRts := {0, 1}
  eligCs := fun τ ↦ match τ with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1}
  eligCw := fun τ ↦ match τ with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1}
  nb := ![1, 1]
  zeta := ![4, 4]
  eta := ![4, 4]
  icW := ![4000, 4000]
  icRts := 2400
  icCs := 1600
  icCw := 2500
  lifeW := 35
  lifeRts := 20
  lifeCs := 20
  lifeCw := 15
  discountRate := 3 / 100
  pel := 15 / 100
  ws := ![3 / 10, 3 / 10]
  expEl := ![90, 270]
  expHf := ![200, 0]
  expOf := ![10, 10]
  rtsMax := ![5, 5]
  csMax := ![10, 10]
  cwMax := ![10, 10]
  budgetMax := 60000
  budgetShare := 1
  income := ![4000, 4000]
  ebThreshold := 6 / 100
  eligBatt := {0, 1}
  beta := 1 / 2
  icBatt := ![1200, 1200]
  lifeBatt := 5
  pvRem := 9 / 100
  dur := 4

private lemma sampleCaseStudy_crf_le (L : ℕ) (hL : 1 ≤ L) :
    Optimization.capitalRecoveryFactor (3 / 100) L ≤ 103 / 100 := by
  have hrPos : (0 : ℝ) < 3 / 100 := by norm_num
  have h1 : Optimization.capitalRecoveryFactor (3 / 100) 1 = 103 / 100 := by
    rw [Optimization.capitalRecoveryFactor_apply]
    norm_num
  exact (Optimization.capitalRecoveryFactor_antitone_lifetime hrPos Nat.one_pos hL).trans h1.le

private lemma sampleCaseStudy_zero_obj_pos :
    0 < baseObjective sampleCaseStudyInstance.toBaseInstance
      (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance) := by
  have hZ : IsBaseFeasible sampleCaseStudyInstance.toBaseInstance
      (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance) :=
    isBaseFeasible_zeroBaseDecision _
      (by norm_num [sampleCaseStudyInstance]) (by norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
      (by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance])
  have hEld0 : (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance).eld 0 = 600 := by
    rw [zeroBaseDecision_eld]
    norm_num [sampleCaseStudyInstance]
  have hEc0 : (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance).ec 0 = 300 := by
    have hEq := hZ.ec_nonEl_eq 0 (by decide) (by decide)
    rw [hEq, hEld0, zeroBaseDecision_dW]
    norm_num [sampleCaseStudyInstance]
  have hEb0 : (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance).eb 0 = 300 / 4000 := by
    rw [hZ.eb_eq 0, hEc0, zeroBaseDecision_eg]
    norm_num [sampleCaseStudyInstance]
  have hPos0 : (3 / 200 : ℝ) ≤
      (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance).deltaEbPos 0 := by
    have hMax := hZ.max_sub_le_deltaEbPos 0
    rw [hEb0] at hMax
    have hThr : sampleCaseStudyInstance.toBaseInstance.ebThreshold = 6 / 100 := rfl
    rw [hThr] at hMax
    linarith [le_max_left ((300 / 4000 : ℝ) - 6 / 100) 0]
  have hPos1 : 0 ≤ (zeroBaseDecision sampleCaseStudyInstance.toBaseInstance).deltaEbPos 1 :=
    hZ.deltaEbPos_nonneg 1
  rw [baseObjective_apply, Fin.sum_univ_two]
  have hNb0 : sampleCaseStudyInstance.toBaseInstance.nb 0 = 1 := rfl
  have hNb1 : sampleCaseStudyInstance.toBaseInstance.nb 1 = 1 := rfl
  rw [hNb0, hNb1]
  linarith

private lemma sampleCaseStudy_core_feasible (x : ExtendedDecision (Fin 2) (Fin 2))
    (hD : x.toBaseDecision =
      { dW := ![1, 1]
        dRts := ![1, 4]
        cW := ![4000 * Optimization.capitalRecoveryFactor (3 / 100) 35,
          4000 * Optimization.capitalRecoveryFactor (3 / 100) 35]
        cRts := ![2400 * Optimization.capitalRecoveryFactor (3 / 100) 20,
          2400 * 4 * Optimization.capitalRecoveryFactor (3 / 100) 20]
        gRts := ![4, 16]
        gCs := ![8, 8]
        gCw := ![8, 8]
        eg := ![20, 32]
        eld := ![600, 1260]
        ec := ![240, 199]
        eb := ![(240 - (4 + 0 + 8 + 8) * (15 / 100) - 0 * (9 / 100)) / 4000,
          (199 - (10 + 1 / 2 + 8 + 8) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
        deltaEbPos := ![0, 0]
        deltaEbNeg := ![6 / 100 - (240 - 20 * (15 / 100)) / 4000,
          6 / 100 - (199 - (53 / 2) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
        dCs := ![2, 2]
        dCw := ![2, 2]
        cCs := ![1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20,
          1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20]
        cCw := ![2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15,
          2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15] })
    (hDelta : x.deltaBatt = ![0, 1]) (hCap : x.capBatt = ![0, 2])
    (hcBatt : x.cBatt = ![0, 1200 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 5])
    (hSc : x.sc = ![4, 10]) (hSt : x.st = ![0, 1 / 2]) (hSg : x.sg = ![0, 11 / 2]) :
    IsExtendedCoreFeasible sampleCaseStudyInstance x := by
  have hdW : x.dW = ![1, 1] := congrArg BaseDecision.dW hD
  have hdRts : x.dRts = ![1, 4] := congrArg BaseDecision.dRts hD
  have hcW : x.cW = ![4000 * Optimization.capitalRecoveryFactor (3 / 100) 35,
      4000 * Optimization.capitalRecoveryFactor (3 / 100) 35] := congrArg BaseDecision.cW hD
  have hcRts : x.cRts = ![2400 * Optimization.capitalRecoveryFactor (3 / 100) 20,
      2400 * 4 * Optimization.capitalRecoveryFactor (3 / 100) 20] :=
    congrArg BaseDecision.cRts hD
  have hgRts : x.gRts = ![4, 16] := congrArg BaseDecision.gRts hD
  have hgCs : x.gCs = ![8, 8] := congrArg BaseDecision.gCs hD
  have hgCw : x.gCw = ![8, 8] := congrArg BaseDecision.gCw hD
  have heg : x.eg = ![20, 32] := congrArg BaseDecision.eg hD
  have held : x.eld = ![600, 1260] := congrArg BaseDecision.eld hD
  have hec : x.ec = ![240, 199] := congrArg BaseDecision.ec hD
  have heb : x.eb = ![(240 - (4 + 0 + 8 + 8) * (15 / 100) - 0 * (9 / 100)) / 4000,
      (199 - (10 + 1 / 2 + 8 + 8) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000] :=
    congrArg BaseDecision.eb hD
  have hPos : x.deltaEbPos = ![0, 0] := congrArg BaseDecision.deltaEbPos hD
  have hNeg : x.deltaEbNeg = ![6 / 100 - (240 - 20 * (15 / 100)) / 4000,
      6 / 100 - (199 - (53 / 2) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000] :=
    congrArg BaseDecision.deltaEbNeg hD
  have hdCs : x.dCs = ![2, 2] := congrArg BaseDecision.dCs hD
  have hdCw : x.dCw = ![2, 2] := congrArg BaseDecision.dCw hD
  have hcCs : x.cCs = ![1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20,
      1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20] :=
    congrArg BaseDecision.cCs hD
  have hcCw : x.cCw = ![2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15,
      2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15] :=
    congrArg BaseDecision.cCw hD
  refine
    { budget_le := by
        rw [extendedTotalCost_apply, baseTotalCost_apply]
        have hW :
            (∑ k ∈ sampleCaseStudyInstance.eligW,
              x.cW k * sampleCaseStudyInstance.nb k) =
              8000 * Optimization.capitalRecoveryFactor (3 / 100) 35 := by
          simp only [sampleCaseStudyInstance, hcW,
            Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
            Finset.sum_singleton]
          norm_num
        have hRts :
            (∑ k ∈ sampleCaseStudyInstance.eligRts,
              x.cRts k * sampleCaseStudyInstance.nb k) =
              12000 * Optimization.capitalRecoveryFactor (3 / 100) 20 := by
          simp only [sampleCaseStudyInstance, hcRts,
            Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
            Finset.sum_singleton]
          norm_num
        have hTract :
            (∑ τ : Fin 2, (x.cCs τ + x.cCw τ)) =
              6400 * Optimization.capitalRecoveryFactor (3 / 100) 20 +
                10000 * Optimization.capitalRecoveryFactor (3 / 100) 15 := by
          rw [Fin.sum_univ_two]
          simp only [hcCs, hcCw]
          norm_num
        have hBatt :
            (∑ k ∈ sampleCaseStudyInstance.eligBatt,
              x.cBatt k * sampleCaseStudyInstance.nb k) =
              2400 * Optimization.capitalRecoveryFactor (3 / 100) 5 := by
          simp only [sampleCaseStudyInstance, hcBatt,
            Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
            Finset.sum_singleton]
          norm_num
        rw [hW, hRts, hTract, hBatt]
        have h35 := sampleCaseStudy_crf_le 35 (by decide)
        have h20 := sampleCaseStudy_crf_le 20 (by decide)
        have h15 := sampleCaseStudy_crf_le 15 (by decide)
        have h5 := sampleCaseStudy_crf_le 5 (by decide)
        dsimp [sampleCaseStudyInstance]
        linarith
      cW_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by simp [sampleCaseStudyInstance, hcW, hdW],
          fun _ ↦ by simp [sampleCaseStudyInstance, hcW, hdW]⟩
      cRts_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by simp [sampleCaseStudyInstance, hcRts, hdRts],
          fun _ ↦ by simp [sampleCaseStudyInstance, hcRts, hdRts]⟩
      cCs_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨by simp [sampleCaseStudyInstance, hcCs, hdCs],
          by simp [sampleCaseStudyInstance, hcCs, hdCs]⟩
      cCw_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨by simp [sampleCaseStudyInstance, hcCw, hdCw],
          by simp [sampleCaseStudyInstance, hcCw, hdCw]⟩
      gRts_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by norm_num [sampleCaseStudyInstance, hgRts, hdRts],
          fun _ ↦ by norm_num [sampleCaseStudyInstance, hgRts, hdRts]⟩
      gRts_zero_of_not_mem := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd (by decide) h, fun h ↦ absurd (by decide) h⟩
      dW_nonneg := by rw [Fin.forall_fin_two]; norm_num [hdW]
      dW_le_one := by rw [Fin.forall_fin_two]; norm_num [hdW]
      dRts_nonneg := by rw [Fin.forall_fin_two]; norm_num [hdRts]
      dRts_le_max := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by norm_num [sampleCaseStudyInstance, hdRts],
          fun _ ↦ by norm_num [sampleCaseStudyInstance, hdRts]⟩
      dCs_nonneg := by rw [Fin.forall_fin_two]; norm_num [hdCs]
      dCs_le_max := by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance, hdCs]
      dCw_nonneg := by rw [Fin.forall_fin_two]; norm_num [hdCw]
      dCw_le_max := by rw [Fin.forall_fin_two]; norm_num [sampleCaseStudyInstance, hdCw]
      gCs_eq := by
        rw [Fin.forall_fin_two]
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
          subst hk; rw [tractCsPop_apply]; norm_num [sampleCaseStudyInstance, hgCs, hdCs]
        · simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
          subst hk; rw [tractCsPop_apply]; norm_num [sampleCaseStudyInstance, hgCs, hdCs]
      gCs_zero_of_not_mem := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd (by decide) (h 0), fun h ↦ absurd (by decide) (h 1)⟩
      gCw_eq := by
        rw [Fin.forall_fin_two]
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
          subst hk; rw [tractCwPop_apply]; norm_num [sampleCaseStudyInstance, hgCw, hdCw]
        · simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
          subst hk; rw [tractCwPop_apply]; norm_num [sampleCaseStudyInstance, hgCw, hdCw]
      gCw_zero_of_not_mem := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd (by decide) (h 0), fun h ↦ absurd (by decide) (h 1)⟩
      eg_eq := by rw [Fin.forall_fin_two]; norm_num [heg, hgRts, hgCs, hgCw]
      ec_nonEl_eq := fun k hk hnot ↦ by
        simp only [sampleCaseStudyInstance, Finset.mem_insert, Finset.mem_singleton] at hk hnot
        rcases hk with rfl | rfl
        · norm_num [sampleCaseStudyInstance, hec, held, hdW]
        · exact absurd rfl hnot
      eld_nonEl_eq := fun k hk hnot ↦ by
        simp only [sampleCaseStudyInstance, Finset.mem_insert, Finset.mem_singleton] at hk hnot
        rcases hk with rfl | rfl
        · norm_num [sampleCaseStudyInstance, held]
        · exact absurd rfl hnot
      eld_el_eq := fun k hk ↦ by
        simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
        subst hk; norm_num [sampleCaseStudyInstance, held, hdW]
      ec_el_eq := fun k hk ↦ by
        simp only [sampleCaseStudyInstance, Finset.mem_singleton] at hk
        subst hk; norm_num [sampleCaseStudyInstance, hec, held]
      eld_nonW_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h _ ↦ absurd (by decide) h, fun h _ ↦ absurd (by decide) h⟩
      ec_nonW_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h _ ↦ absurd (by decide) h, fun h _ ↦ absurd (by decide) h⟩
      batt_bin := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by rw [hDelta]; exact Optimization.isBinary_zero,
          fun _ ↦ by rw [hDelta]; exact Optimization.isBinary_one⟩
      batt_cap := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [isBatteryCapLinearized_iff]
          norm_num [sampleCaseStudyInstance, hdRts, hDelta, hCap]
        · rw [isBatteryCapLinearized_iff]
          norm_num [sampleCaseStudyInstance, hdRts, hDelta, hCap]
      cBatt_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by simp [sampleCaseStudyInstance, hcBatt, hCap],
          fun _ ↦ by simp [sampleCaseStudyInstance, hcBatt, hCap]⟩
      batt_zero_of_not_mem := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd (by decide) h, fun h ↦ absurd (by decide) h⟩
      rooftop_bal := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by norm_num [hgRts, hSc, hSt, hSg],
          fun _ ↦ by norm_num [hgRts, hSc, hSt, hSg]⟩
      sc_nonneg := by rw [Fin.forall_fin_two]; norm_num [hSc]
      st_nonneg := by rw [Fin.forall_fin_two]; norm_num [hSt]
      sg_nonneg := by rw [Fin.forall_fin_two]; norm_num [hSg]
      rooftop_zero_of_not_mem := by
        rw [Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd (by decide) h, fun h ↦ absurd (by decide) h⟩
      eb_eq := by
        rw [Fin.forall_fin_two]
        exact ⟨by simp [sampleCaseStudyInstance, heb, hec, hSc, hSt, hSg, hgCs, hgCw],
          by simp [sampleCaseStudyInstance, heb, hec, hSc, hSt, hSg, hgCs, hgCw]⟩
      eb_decomp := by
        rw [Fin.forall_fin_two]
        exact ⟨by norm_num [sampleCaseStudyInstance, heb, hPos, hNeg],
          by norm_num [sampleCaseStudyInstance, heb, hPos, hNeg]⟩
      deltaEbPos_nonneg := by rw [Fin.forall_fin_two]; norm_num [hPos]
      deltaEbNeg_nonneg := by rw [Fin.forall_fin_two]; norm_num [hNeg]
      eb_nonneg := by rw [Fin.forall_fin_two]; norm_num [heb] }

/-- Non-degenerate intended-domain witness for the full county-wide LINEARIZED Justice40 model
using Section 4.2 Table 1 economic parameters (`r = 3%`, `pvRem = 0.6 * pel`, `4`-hour battery
duration, `6%` energy-burden threshold, and lifetimes `35`/`20`/`20`/`15`/`5` years): archetype `0`
remains below its surplus threshold (`deltaBatt 0 = 0`) while archetype `1` deploys rooftop PV above
`Z_1^1` together with a behind-the-meter battery (`deltaBatt 1 = 1`, `st 1 > 0`, `sg 1 > 0`),
strictly reducing `baseObjective` from the status-quo `zeroBaseDecision` baseline to `0`. -/
theorem exists_linearizedModelFeasible_caseStudy_witness :
    ∃ (inst : ExtendedInstance (Fin 2) (Fin 2)) (approx : Fin 2 → HouseholdApproxParams)
      (x : LinearizedApproxDecision (Fin 2) (Fin 2)),
      IsLinearizedModelFeasible inst approx x ∧
      inst.pvRem = (6 / 10) * inst.pel ∧
      inst.discountRate = 3 / 100 ∧
      inst.dur = 4 ∧
      x.dRts 0 < (approx 0).z1 ∧
      (approx 1).z1 < x.dRts 1 ∧
      x.deltaBatt 0 = 0 ∧
      x.deltaBatt 1 = 1 ∧
      0 < x.st 1 ∧
      0 < x.sg 1 ∧
      baseObjective inst.toBaseInstance x.toBaseDecision = 0 ∧
      baseObjective inst.toBaseInstance x.toBaseDecision <
        baseObjective inst.toBaseInstance (zeroBaseDecision inst.toBaseInstance) := by
  let approx : Fin 2 → HouseholdApproxParams := fun _ ↦
    { zeta := 4, rtsMax := 5, z1 := 2, horizon := 4, sSc := 1, ySc := 6, sSt := 1 / 4,
      ySt := -1 / 2 }
  let x : LinearizedApproxDecision (Fin 2) (Fin 2) :=
    { dW := ![1, 1]
      dRts := ![1, 4]
      cW := ![4000 * Optimization.capitalRecoveryFactor (3 / 100) 35,
        4000 * Optimization.capitalRecoveryFactor (3 / 100) 35]
      cRts := ![2400 * Optimization.capitalRecoveryFactor (3 / 100) 20,
        2400 * 4 * Optimization.capitalRecoveryFactor (3 / 100) 20]
      gRts := ![4, 16]
      gCs := ![8, 8]
      gCw := ![8, 8]
      eg := ![20, 32]
      eld := ![600, 1260]
      ec := ![240, 199]
      eb := ![(240 - (4 + 0 + 8 + 8) * (15 / 100) - 0 * (9 / 100)) / 4000,
        (199 - (10 + 1 / 2 + 8 + 8) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
      deltaEbPos := ![0, 0]
      deltaEbNeg := ![6 / 100 - (240 - 20 * (15 / 100)) / 4000,
        6 / 100 - (199 - (53 / 2) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
      dCs := ![2, 2]
      dCw := ![2, 2]
      cCs := ![1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20,
        1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20]
      cCw := ![2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15,
        2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15]
      deltaBatt := ![0, 1]
      capBatt := ![0, 2]
      cBatt := ![0, 1200 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 5]
      sc := ![4, 10]
      st := ![0, 1 / 2]
      sg := ![0, 11 / 2]
      z := ![0, 1]
      stOpp := ![0, 1 / 2] }
  have hCore := sampleCaseStudy_core_feasible x.toExtendedDecision rfl rfl rfl rfl rfl rfl rfl
  have hFeas : IsLinearizedModelFeasible sampleCaseStudyInstance approx x :=
    { core := hCore
      z_binary := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_one⟩
      sc_disj := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [isSelfConsumptionDisj_iff]; norm_num [approx, x]
        · rw [isSelfConsumptionDisj_iff]; norm_num [approx, x]
      st_disj := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [isStorageDisjRepaired_iff]; norm_num [approx, x]
        · rw [isStorageDisjRepaired_iff]; norm_num [approx, x] }
  have hObj0 : baseObjective sampleCaseStudyInstance.toBaseInstance x.toBaseDecision = 0 := by
    rw [baseObjective_apply, Fin.sum_univ_two]
    norm_num [x]
  refine ⟨sampleCaseStudyInstance, approx, x, hFeas, ?_, rfl, rfl, ?_, ?_,
    rfl, rfl, ?_, ?_, hObj0, ?_⟩
  · norm_num [sampleCaseStudyInstance]
  · norm_num [approx, x]
  · norm_num [approx, x]
  · norm_num [x]
  · norm_num [x]
  · rw [hObj0]
    exact sampleCaseStudy_zero_obj_pos

/-- Non-degenerate intended-domain witness for the full county-wide TIME Justice40 model over
`T = 4` periods using the same Section 4.2 Table 1 economic parameters (`r = 3%`,
`pvRem = 0.6 * pel`, `dur = 4`, `ebThreshold = 6%`), with periodic battery state of charge,
verified `IsSurplusThreshold`, positive direct self-consumption, positive storage charging and
discharging, positive grid export, and strict equity improvement to `baseObjective = 0`. -/
theorem exists_timeModelFeasible_caseStudy_witness :
    ∃ (inst : ExtendedInstance (Fin 2) (Fin 2)) (prof : Fin 2 → HouseholdTimeProfile 4)
      (x : TimeResolvedDecision (Fin 2) (Fin 2) 4),
      IsTimeModelFeasible inst prof x ∧
      (∀ k, IsSurplusThreshold (prof k) 2) ∧
      inst.pvRem = (6 / 10) * inst.pel ∧
      inst.discountRate = 3 / 100 ∧
      inst.dur = 4 ∧
      x.deltaBatt 0 = 0 ∧
      x.deltaBatt 1 = 1 ∧
      0 < x.sc 1 ∧
      0 < x.st 1 ∧
      0 < x.sg 1 ∧
      baseObjective inst.toBaseInstance x.toBaseDecision = 0 ∧
      baseObjective inst.toBaseInstance x.toBaseDecision <
        baseObjective inst.toBaseInstance (zeroBaseDecision inst.toBaseInstance) := by
  let prof : Fin 2 → HouseholdTimeProfile 4 := fun _ ↦
    { zeta := ![1, 3, 0, 0], eld := ![5, 6, 4, 3] }
  let u0 : HourlyDispatch 4 :=
    { sc := ![1, 3, 0, 0]
      sg := ![0, 0, 0, 0]
      pc := ![0, 0, 0, 0]
      pd := ![0, 0, 0, 0]
      soc := ![0, 0, 0, 0, 0] }
  let u1 : HourlyDispatch 4 :=
    { sc := ![4, 6, 0, 0]
      sg := ![0, 11 / 2, 0, 0]
      pc := ![0, 1 / 2, 0, 0]
      pd := ![0, 0, 1 / 2, 0]
      soc := ![0, 0, 1 / 2, 0, 0] }
  let x : TimeResolvedDecision (Fin 2) (Fin 2) 4 :=
    { dW := ![1, 1]
      dRts := ![1, 4]
      cW := ![4000 * Optimization.capitalRecoveryFactor (3 / 100) 35,
        4000 * Optimization.capitalRecoveryFactor (3 / 100) 35]
      cRts := ![2400 * Optimization.capitalRecoveryFactor (3 / 100) 20,
        2400 * 4 * Optimization.capitalRecoveryFactor (3 / 100) 20]
      gRts := ![4, 16]
      gCs := ![8, 8]
      gCw := ![8, 8]
      eg := ![20, 32]
      eld := ![600, 1260]
      ec := ![240, 199]
      eb := ![(240 - (4 + 0 + 8 + 8) * (15 / 100) - 0 * (9 / 100)) / 4000,
        (199 - (10 + 1 / 2 + 8 + 8) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
      deltaEbPos := ![0, 0]
      deltaEbNeg := ![6 / 100 - (240 - 20 * (15 / 100)) / 4000,
        6 / 100 - (199 - (53 / 2) * (15 / 100) - (11 / 2) * (9 / 100)) / 4000]
      dCs := ![2, 2]
      dCw := ![2, 2]
      cCs := ![1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20,
        1600 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 20]
      cCw := ![2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15,
        2500 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 15]
      deltaBatt := ![0, 1]
      capBatt := ![0, 2]
      cBatt := ![0, 1200 * 2 * Optimization.capitalRecoveryFactor (3 / 100) 5]
      sc := ![4, 10]
      st := ![0, 1 / 2]
      sg := ![0, 11 / 2]
      dispatch := ![u0, u1] }
  have hCore := sampleCaseStudy_core_feasible x.toExtendedDecision rfl rfl rfl rfl rfl rfl rfl
  have hFeas : IsTimeModelFeasible sampleCaseStudyInstance prof x :=
    { core := hCore
      dispatch_feasible := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · refine
            { solar_balance := fun t ↦ by fin_cases t <;> norm_num [prof, u0, x]
              sc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              sg_nonneg := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              sc_le_eld := fun t ↦ by fin_cases t <;> norm_num [prof, u0, x]
              soc_transition := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              soc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              soc_le_cap := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              pc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              pc_mul_dur_le := fun t ↦ by
                fin_cases t <;> norm_num [sampleCaseStudyInstance, u0, x]
              pd_nonneg := fun t ↦ by fin_cases t <;> norm_num [u0, x]
              pd_mul_dur_le := fun t ↦ by
                fin_cases t <;> norm_num [sampleCaseStudyInstance, u0, x] }
        · refine
            { solar_balance := fun t ↦ by fin_cases t <;> norm_num [prof, u1, x]
              sc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              sg_nonneg := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              sc_le_eld := fun t ↦ by fin_cases t <;> norm_num [prof, u1, x]
              soc_transition := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              soc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              soc_le_cap := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              pc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              pc_mul_dur_le := fun t ↦ by
                fin_cases t <;> norm_num [sampleCaseStudyInstance, u1, x]
              pd_nonneg := fun t ↦ by fin_cases t <;> norm_num [u1, x]
              pd_mul_dur_le := fun t ↦ by
                fin_cases t <;> norm_num [sampleCaseStudyInstance, u1, x] }
      soc_periodic := by
        rw [Fin.forall_fin_two]
        exact ⟨fun _ ↦ by rfl, fun _ ↦ by rfl⟩
      sc_agg := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [HourlyDispatch.aggSc_apply, Fin.sum_univ_four]; norm_num [x, u0]
        · rw [HourlyDispatch.aggSc_apply, Fin.sum_univ_four]; norm_num [x, u1]
      st_agg := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [HourlyDispatch.aggSt_apply, Fin.sum_univ_four]; norm_num [x, u0]
        · rw [HourlyDispatch.aggSt_apply, Fin.sum_univ_four]; norm_num [x, u1]
      sg_agg := by
        rw [Fin.forall_fin_two]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [HourlyDispatch.aggSg_apply, Fin.sum_univ_four]; norm_num [x, u0]
        · rw [HourlyDispatch.aggSg_apply, Fin.sum_univ_four]; norm_num [x, u1] }
  have hThr : ∀ k, IsSurplusThreshold (prof k) 2 := fun _ ↦ by
    rw [isSurplusThreshold_iff]
    refine ⟨fun t ↦ by fin_cases t <;> norm_num [prof], fun d hd ↦ ⟨1, by
      dsimp [prof]
      linarith⟩⟩
  have hObj0 : baseObjective sampleCaseStudyInstance.toBaseInstance x.toBaseDecision = 0 := by
    rw [baseObjective_apply, Fin.sum_univ_two]
    norm_num [x]
  refine ⟨sampleCaseStudyInstance, prof, x, hFeas, hThr, ?_, rfl, rfl,
    rfl, rfl, ?_, ?_, ?_, hObj0, ?_⟩
  · norm_num [sampleCaseStudyInstance]
  · norm_num [x]
  · norm_num [x]
  · norm_num [x]
  · rw [hObj0]
    exact sampleCaseStudy_zero_obj_pos

end ComparisonAndWitnesses

end Papers.arxiv_2408_07288
