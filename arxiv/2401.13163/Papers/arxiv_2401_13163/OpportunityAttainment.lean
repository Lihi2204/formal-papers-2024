module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Silva, Alexandre Moreira, Miguel
   Heleno, Andre Luis Marcato, "Boundary Technology Costs for Economic Viability of
   Long-Duration Energy Storage Systems", arXiv:2401.13163 (v1), https://arxiv.org/abs/2401.13163v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13163.OpportunityValue

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Attainment, Overrun Regime, and Penalty-Threshold Sharpness

This module proves universal primal feasibility and polyhedral LP optimal attainment for the
opportunity value maximization model (`IsWellFormedGrid.exists_isOpportunityOptimal`), characterizes
optimal solutions in the budget-infeasible overrun regime (`¬ IsZeroOverrunFeasible`), and provides
compiling counterexamples on a well-formed power grid demonstrating the necessity of `0 ≤ qOver`
and of the strict penalty threshold `1 < cOver * ldesInstalledPower grid xStPowerPredef` for
Proposition II.1 of Silva, Moreira, Heleno, and Marcato (`arXiv:2401.13163v1`).

## Main declarations

- `Papers.arxiv_2401_13163.predefLdesSlackPlan`,
  `Papers.arxiv_2401_13163.IsWellFormedGrid.exists_isOpportunityFeasible`,
  `Papers.arxiv_2401_13163.IsWellFormedGrid.exists_isOpportunityOptimal`: universal feasibility
  and polyhedral LP attainment of an optimal opportunity-value plan.
- `Papers.arxiv_2401_13163.IsOpportunityOptimal.cBC_eq_zero_of_not_zeroOverrun`,
  `Papers.arxiv_2401_13163.IsOpportunityOptimal.qOver_eq_sub_of_not_zeroOverrun`: exact overrun
  minimization when `qStar` cannot be met with `qOver = 0`.
- `Papers.arxiv_2401_13163.IsLiteralOpportunityFeasible`,
  `Papers.arxiv_2401_13163.penaltySharpnessGrid`,
  `Papers.arxiv_2401_13163.not_bddAbove_literalOpportunityObj_of_ne_inv`,
  `Papers.arxiv_2401_13163.not_exists_isOpportunityOptimal_of_lt_inv`,
  `Papers.arxiv_2401_13163.exists_isOpportunityOptimal_critical_violates_prop1`: genuine
  well-formed grid counterexamples verifying the `README.md#formalization-notes` repairs.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-B, `\eqref{OpportunityValueMaximization_v1_1}`–
  `\eqref{OpportunityValueMaximization_v1_3}` and `\label{prop_1}` (lines 563–600): LP optimal
  attainment, positive-overrun relaxation behavior, and necessity of the exact penalty bound.

## Formalization Notes

- Without `0 ≤ qOver`, `not_bddAbove_literalOpportunityObj_of_ne_inv` shows that
  `\eqref{OpportunityValueMaximization_v1_1}` is unbounded above on `penaltySharpnessGrid` for all
  `cOver ≠ 1 / 10`.
- Even with `0 ≤ cBC` and `0 ≤ qOver` and zero-overrun feasibility,
  `not_exists_isOpportunityOptimal_of_lt_inv` and
  `exists_isOpportunityOptimal_critical_violates_prop1` show that `\label{prop_1}` fails whenever
  `cOver * ldesInstalledPower ≤ 1`, establishing sharpness of `1 < cOver * ldesInstalledPower`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2401_13163

/-! ### Universal feasibility and polyhedral LP attainment -/

section OpportunityAttainment
variable {G H : Type*} {T : ℕ}

/-- Explicit slack dispatch plan installing predefined candidate LDES power capacity
`xStPowerPredef` on `grid.longCandSt`, zero new capacity on `grid.shortCandSt` and `grid.candGen`,
and absorbing demand and reserve requirements into slack variables. -/
def predefLdesSlackPlan (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) :
    DispatchPlan G H T :=
  let _ := Classical.propDecidable
  { slackDispatchPlan grid with
    xStPower := fun h ↦ if h ∈ grid.longCandSt then xStPowerPredef h else 0
    xStEnergy := fun h ↦
      if h ∈ grid.longCandSt then xStPowerPredef h * grid.duration h else 0 }

/-- `predefLdesSlackPlan grid xStPowerPredef` is baseline-feasible and satisfies
`IsLdesCapacityFixed` for every well-formed grid and compatible `xStPowerPredef`. -/
theorem IsWellFormedGrid.isBaselineFeasible_predefLdesSlackPlan [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} (hgw : IsWellFormedGrid grid)
    (hCompat : IsPredefLdesCompatible grid xStPowerPredef) :
    IsBaselineFeasible grid (predefLdesSlackPlan grid xStPowerPredef) ∧
      IsLdesCapacityFixed grid xStPowerPredef (predefLdesSlackPlan grid xStPowerPredef) := by
  classical
  have hs₀ := hgw.isBaselineFeasible_slackDispatchPlan
  refine ⟨isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr (by
      simpa [predefLdesSlackPlan] using isBalanceFeasible_iff.mp hs₀.isBalanceFeasible),
    isReserveMarginFeasible_iff.mpr (by simp [predefLdesSlackPlan]), ?_,
    isGeneratorFeasible_iff.mpr (by
      simpa [predefLdesSlackPlan] using isGeneratorFeasible_iff.mp hs₀.isGeneratorFeasible)⟩,
    isLdesCapacityFixed_iff.mpr fun h hh ↦ by
      dsimp only [predefLdesSlackPlan]; simp [hh]⟩
  · refine isStorageFeasible_iff.mpr ⟨fun h ↦ by simp [predefLdesSlackPlan],
      fun h t _ ↦ by simp [predefLdesSlackPlan],
      fun h ↦ by simp [predefLdesSlackPlan],
      fun h hh t ↦ ⟨by simp [predefLdesSlackPlan],
        by simpa [predefLdesSlackPlan] using hgw.vMin_le_vMax hh⟩,
      fun h hh t ↦ ?_,
      fun h hh t ↦ ⟨by simp [predefLdesSlackPlan],
        by simpa [predefLdesSlackPlan] using hgw.pStMax_nonneg hh⟩,
      fun h hh t ↦ by simpa [predefLdesSlackPlan] using hgw.pStMax_nonneg hh,
      fun h hh t ↦ ?_,
      fun h hh t ↦ ?_,
      fun h t ↦ by simp [predefLdesSlackPlan],
      fun h _ ↦ by dsimp only [predefLdesSlackPlan]; split_ifs <;> ring,
      fun h hh ↦ ?_,
      fun h hh ↦ ?_,
      fun h t ↦ by simp [predefLdesSlackPlan]⟩
    · refine ⟨by simp [predefLdesSlackPlan], ?_⟩
      dsimp only [predefLdesSlackPlan]; rw [slackDispatchPlan_v]
      split_ifs with hlong
      · have hex := (isPredefLdesCompatible_iff.mp hCompat h hlong).1
        have hd := (hgw.duration_pos hh).le
        linarith [hgw.vMin_le_vIniMax hh, mul_nonneg hex hd]
      · linarith [hgw.vMin_le_vIniMax hh]
    · refine ⟨by simp [predefLdesSlackPlan], ?_⟩
      dsimp only [predefLdesSlackPlan]; rw [slackDispatchPlan_pStCh]; simp only [Pi.zero_apply]
      split_ifs with hlong
      · linarith [hgw.pStIni_nonneg hh, (isPredefLdesCompatible_iff.mp hCompat h hlong).1]
      · linarith [hgw.pStIni_nonneg hh]
    · dsimp only [predefLdesSlackPlan]
      rw [slackDispatchPlan_pStDis, slackDispatchPlan_rStUp]
      simp only [Pi.zero_apply, add_zero]
      refine ⟨le_rfl, ?_⟩
      split_ifs with hlong
      · linarith [hgw.pStIni_nonneg hh, (isPredefLdesCompatible_iff.mp hCompat h hlong).1]
      · linarith [hgw.pStIni_nonneg hh]
    · dsimp only [predefLdesSlackPlan]; split_ifs with hlong
      · exact ⟨(isPredefLdesCompatible_iff.mp hCompat h hlong).1,
          (isPredefLdesCompatible_iff.mp hCompat h hlong).2.1⟩
      · exact ⟨le_rfl, hgw.xStPowerMax_nonneg hh⟩
    · dsimp only [predefLdesSlackPlan]; split_ifs with hlong
      · exact ⟨mul_nonneg (isPredefLdesCompatible_iff.mp hCompat h hlong).1
            (hgw.duration_pos hh).le,
          (isPredefLdesCompatible_iff.mp hCompat h hlong).2.2⟩
      · exact ⟨le_rfl, hgw.xStEnergyMax_nonneg hh⟩

/-- Universal feasibility of the opportunity value maximization model for every `qStar : ℝ`. -/
theorem IsWellFormedGrid.exists_isOpportunityFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} (hgw : IsWellFormedGrid grid)
    (hCompat : IsPredefLdesCompatible grid xStPowerPredef) (qStar : ℝ) :
    ∃ p, IsOpportunityFeasible grid xStPowerPredef qStar p := by
  obtain ⟨hs, hFix⟩ := hgw.isBaselineFeasible_predefLdesSlackPlan hCompat
  let s₀ := predefLdesSlackPlan grid xStPowerPredef
  refine ⟨⟨s₀, 0, max (baselineCost grid s₀ - qStar) 0⟩,
    isOpportunityFeasible_iff.mpr ⟨?_, hs, hFix, le_rfl, le_max_right _ _⟩⟩
  simp only [opportunityValue_eq_mul_ldesInstalledPower, zero_mul, zero_add]
  linarith [le_max_left (baselineCost grid s₀ - qStar) 0]

/-- Row index type enumerating all scalar linear inequalities of `IsOpportunityFeasible`. -/
abbrev OpportunityRow (G H : Type*) (T : ℕ) :=
  BaselineRow G H T ⊕ (Fin 2 × H) ⊕ Fin 3

/-- Polyhedral LP attainment for the opportunity value maximization model: for every well-formed
grid with `cUp = 0` on non-provider renewables, compatible `xStPowerPredef`, positive
`ldesInstalledPower`, and `1 ≤ cOver * ldesInstalledPower`, an optimal opportunity-value plan
exists. -/
theorem IsWellFormedGrid.exists_isOpportunityOptimal [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} (hgw : IsWellFormedGrid grid)
    (hcUp : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t = 0)
    (hCompat : IsPredefLdesCompatible grid xStPowerPredef)
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    {cOver : ℝ} (hcOver : 1 ≤ cOver * ldesInstalledPower grid xStPowerPredef) (qStar : ℝ) :
    ∃ p, IsOpportunityOptimal grid xStPowerPredef qStar cOver p := by
  classical
  set X := ldesInstalledPower grid xStPowerPredef
  let dProj : OpportunityPlan G H T →ₗ[ℝ] DispatchPlan G H T :=
    { toFun := OpportunityPlan.dispatch, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let cBCProj : OpportunityPlan G H T →ₗ[ℝ] ℝ :=
    (LinearMap.proj (.inr 0)).comp OpportunityPlan.equivPi.toLinearMap
  let qOverProj : OpportunityPlan G H T →ₗ[ℝ] ℝ :=
    (LinearMap.proj (.inr 1)).comp OpportunityPlan.equivPi.toLinearMap
  let xStP (h : H) : OpportunityPlan G H T →ₗ[ℝ] ℝ :=
    ((LinearMap.proj (.inr (.inr (.inr (.inr (2, h)))))).comp DispatchPlan.equivPi.toLinearMap
      ).comp dProj
  let rowLM (r : OpportunityRow G H T) : OpportunityPlan G H T →ₗ[ℝ] ℝ :=
    match r with
    | .inl r₀ => (baselineRowLM grid r₀).comp dProj
    | .inr (.inl (i, h)) =>
        if h ∈ grid.longCandSt then (if i.val = 0 then xStP h else -xStP h) else 0
    | .inr (.inr i) => match i.val with
      | 0 => X • cBCProj + (variableCostLM grid).comp dProj - qOverProj
      | 1 => -cBCProj
      | _ => -qOverProj
  let rhs (r : OpportunityRow G H T) : ℝ := match r with
    | .inl r₀ => baselineRhs grid r₀
    | .inr (.inl (i, h)) =>
        if h ∈ grid.longCandSt then
          if i.val = 0 then xStPowerPredef h else -xStPowerPredef h
        else 0
    | .inr (.inr i) => if i.val = 0 then qStar - fixedFomCost grid else 0
  let AOpp : Matrix (OpportunityRow G H T) (OpportunityCoord G H T) ℝ :=
    Matrix.of fun r c ↦ rowLM r (OpportunityPlan.equivPi.symm (Pi.single c 1))
  have hmul : ∀ (p : OpportunityPlan G H T) (r : OpportunityRow G H T),
      (AOpp *ᵥ OpportunityPlan.equivPi p) r = rowLM r p := fun p r ↦ by
    let f : (OpportunityCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
      (rowLM r).comp OpportunityPlan.equivPi.symm.toLinearMap
    have hf := linearMap_apply_eq_dotProduct f (OpportunityPlan.equivPi p)
    have hrow : (fun c ↦ f (Pi.single c 1)) = fun c ↦ AOpp r c := by
      funext c; rfl
    change (fun c ↦ AOpp r c) ⬝ᵥ OpportunityPlan.equivPi p = rowLM r p
    rw [← hrow, ← hf]; simp [f]
  have hdProj : ∀ p : OpportunityPlan G H T, dProj p = p.dispatch := fun _ ↦ rfl
  have hcBCProj : ∀ p : OpportunityPlan G H T, cBCProj p = p.cBC := fun p ↦ by simp [cBCProj]
  have hqOverProj : ∀ p : OpportunityPlan G H T, qOverProj p = p.qOver := fun p ↦ by
    simp [qOverProj]
  have hxStP : ∀ (p : OpportunityPlan G H T) (h : H), xStP h p = p.dispatch.xStPower h :=
    fun p h ↦ by simp [xStP, hdProj]
  have hAOpp_iff : ∀ p : OpportunityPlan G H T,
      AOpp *ᵥ OpportunityPlan.equivPi p ≤ rhs ↔
        IsOpportunityFeasible grid xStPowerPredef qStar p := fun p ↦ by
    constructor
    · intro hle
      have hBase : IsBaselineFeasible grid p.dispatch :=
        (isBaselineFeasible_iff_mulVec_le grid p.dispatch).mpr fun r₀ ↦ by
          have h := hle (.inl r₀)
          rw [hmul] at h; rw [baselineMatrix_mulVec_equivPi]
          exact h
      have hFix : IsLdesCapacityFixed grid xStPowerPredef p.dispatch :=
        isLdesCapacityFixed_iff.mpr fun h hh ↦ by
          have h0 := hle (.inr (.inl (0, h))); have h1 := hle (.inr (.inl (1, h)))
          rw [hmul] at h0 h1
          dsimp only [rowLM, rhs] at h0 h1
          simp only [hh, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero, LinearMap.neg_apply,
            hxStP] at h0 h1
          linarith
      have hbud := hle (.inr (.inr 0)); rw [hmul] at hbud
      have hc0 := hle (.inr (.inr 1)); rw [hmul] at hc0
      have hq0 := hle (.inr (.inr 2)); rw [hmul] at hq0
      dsimp only [rowLM, rhs] at hbud hc0 hq0
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero,
        ↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.neg_apply, smul_eq_mul, hcBCProj, hqOverProj, hdProj]
        at hbud hc0 hq0
      refine isOpportunityFeasible_iff.mpr ⟨?_, hBase, hFix, by linarith, by linarith⟩
      rw [opportunityValue_eq_mul_ldesInstalledPower,
        baselineCost_eq_variableCostLM_add_fixedFomCost]
      linarith
    · rintro hp (r₀ | ⟨i, h⟩ | ⟨i, hi⟩)
      · rw [hmul]
        have h := (isBaselineFeasible_iff_mulVec_le grid p.dispatch).mp hp.isBaselineFeasible r₀
        rwa [baselineMatrix_mulVec_equivPi] at h
      · rw [hmul]; dsimp only [rowLM, rhs]
        by_cases hh : h ∈ grid.longCandSt
        · have hEq := isLdesCapacityFixed_iff.mp hp.isLdesCapacityFixed h hh
          rcases i with ⟨i, hi⟩; interval_cases i <;> simp [hh, hxStP, hEq]
        · simp [hh]
      · rw [hmul]
        interval_cases i
        · dsimp only [rowLM, rhs]
          simp only [↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, smul_eq_mul, hcBCProj, hqOverProj, hdProj]
          have hb := hp.budget_le
          rw [opportunityValue_eq_mul_ldesInstalledPower,
            baselineCost_eq_variableCostLM_add_fixedFomCost] at hb
          linarith
        · dsimp only [rowLM, rhs]
          simp only [one_ne_zero, ↓reduceIte, LinearMap.neg_apply, hcBCProj]
          linarith [hp.cBC_nonneg]
        · dsimp only [rowLM, rhs]
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, LinearMap.neg_apply, hqOverProj]
          linarith [hp.qOver_nonneg]
  let cLin : OpportunityCoord G H T → ℝ := fun coord ↦
    opportunityObjLM cOver (OpportunityPlan.equivPi.symm (Pi.single coord 1))
  have hobj : ∀ p : OpportunityPlan G H T,
      opportunityObj cOver p = cLin ⬝ᵥ OpportunityPlan.equivPi p := fun p ↦ by
    let f : (OpportunityCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
      (opportunityObjLM cOver).comp OpportunityPlan.equivPi.symm.toLinearMap
    have hf := linearMap_apply_eq_dotProduct f (OpportunityPlan.equivPi p)
    have hrow : (fun coord ↦ f (Pi.single coord 1)) = cLin := by funext coord; rfl
    rw [hrow] at hf
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, opportunityObjLM_apply] using hf
  have hfeas : ∃ z : OpportunityCoord G H T → ℝ, AOpp *ᵥ z ≤ rhs := by
    obtain ⟨p₀, hp₀⟩ := hgw.exists_isOpportunityFeasible hCompat qStar
    exact ⟨OpportunityPlan.equivPi p₀, (hAOpp_iff p₀).mpr hp₀⟩
  have hbdd : BddAbove ((cLin ⬝ᵥ ·) '' {z : OpportunityCoord G H T → ℝ | AOpp *ᵥ z ≤ rhs}) := by
    refine ⟨(qStar - baselineCostLowerBound grid) / X, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    let p := OpportunityPlan.equivPi.symm z
    have hEq : (OpportunityPlan.equivPi p : OpportunityCoord G H T → ℝ) = z := by simp [p]
    have hp : IsOpportunityFeasible grid xStPowerPredef qStar p :=
      (hAOpp_iff p).mp (by simpa [hEq] using hz)
    change cLin ⬝ᵥ z ≤ (qStar - baselineCostLowerBound grid) / X
    rw [← hEq, ← hobj, opportunityObj_def, le_div_iff₀ hX]
    have hlow := hgw.baselineCostLowerBound_le hp.isBaselineFeasible
      fun g hren hres t ↦ by rw [hcUp g hren hres t, zero_mul]
    have hb := hp.budget_le
    rw [opportunityValue_eq_mul_ldesInstalledPower] at hb
    have hpen : p.qOver ≤ (cOver * X) * p.qOver := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcOver hp.qOver_nonneg
    calc (p.cBC - cOver * p.qOver) * X
        = p.cBC * X - (cOver * X) * p.qOver := by ring
      _ ≤ (qStar + p.qOver - baselineCost grid p.dispatch) - p.qOver := by linarith
      _ = qStar - baselineCost grid p.dispatch := by ring
      _ ≤ qStar - baselineCostLowerBound grid := by linarith
  obtain ⟨zOpt, hzOpt, hmax⟩ := exists_max_of_polyhedron_bddAbove AOpp rhs cLin hfeas hbdd
  let pOpt := OpportunityPlan.equivPi.symm zOpt
  have hEq : (OpportunityPlan.equivPi pOpt : OpportunityCoord G H T → ℝ) = zOpt := by simp [pOpt]
  have hpOpt : IsOpportunityFeasible grid xStPowerPredef qStar pOpt :=
    (hAOpp_iff pOpt).mp (by simpa [hEq] using hzOpt)
  refine ⟨pOpt, isOpportunityOptimal_iff.mpr ⟨hpOpt, fun p' hp' ↦ ?_⟩⟩
  rw [hobj, hobj, hEq]
  exact hmax (OpportunityPlan.equivPi p') ((hAOpp_iff p').mpr hp')

end OpportunityAttainment

/-! ### Budget-infeasible positive-overrun regime -/

section PositiveOverrunRegime
variable {G H : Type*} {T : ℕ} [Fintype G] [Fintype H] [NeZero T]

/-- When zero-overrun feasibility fails (`¬ IsZeroOverrunFeasible`) and
`1 < cOver * ldesInstalledPower` with `0 < ldesInstalledPower`, every optimal opportunity-value plan
sets `p.cBC = 0`. -/
theorem IsOpportunityOptimal.cBC_eq_zero_of_not_zeroOverrun {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hInfeas : ¬ IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) : p.cBC = 0 := by
  set X := ldesInstalledPower grid xStPowerPredef
  have hFeas := hp.isOpportunityFeasible
  have hcost_gt : qStar < baselineCost grid p.dispatch := by
    by_contra hle
    push Not at hle
    exact hInfeas ((isZeroOverrunFeasible_iff_exists_baselineCost_le hX.le).mpr
      ⟨p.dispatch, hFeas.isBaselineFeasible, hFeas.isLdesCapacityFixed, hle⟩)
  by_contra hc_ne
  have hc_pos : 0 < p.cBC := lt_of_le_of_ne hFeas.cBC_nonneg (Ne.symm hc_ne)
  have hb := hFeas.budget_le
  rw [opportunityValue_eq_mul_ldesInstalledPower] at hb
  have hq_ge : p.cBC * X + (baselineCost grid p.dispatch - qStar) ≤ p.qOver := by linarith
  let p' : OpportunityPlan G H T := ⟨p.dispatch, 0, p.qOver - p.cBC * X⟩
  have hq'_nonneg : 0 ≤ p.qOver - p.cBC * X := by linarith
  have hFeas' : IsOpportunityFeasible grid xStPowerPredef qStar p' := by
    refine isOpportunityFeasible_iff.mpr ⟨?_, hFeas.isBaselineFeasible,
      hFeas.isLdesCapacityFixed, le_rfl, hq'_nonneg⟩
    dsimp only [p']
    rw [opportunityValue_eq_mul_ldesInstalledPower, zero_mul, zero_add]
    linarith
  have hopt := hp.opportunityObj_ge hFeas'
  simp only [p', opportunityObj_def, zero_sub] at hopt
  have hstrict : p.cBC < cOver * (p.cBC * X) := by
    calc p.cBC = 1 * p.cBC := (one_mul _).symm
      _ < (cOver * X) * p.cBC := mul_lt_mul_of_pos_right hcOver hc_pos
      _ = cOver * (p.cBC * X) := by ring
  linarith

/-- In the budget-infeasible regime (`¬ IsZeroOverrunFeasible`), every optimal opportunity-value
plan satisfies `p.qOver = baselineCost grid p.dispatch - qStar` and minimizes `baselineCost grid`
over feasible dispatch plans with fixed LDES capacity `xStPowerPredef`. -/
theorem IsOpportunityOptimal.qOver_eq_sub_of_not_zeroOverrun {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hInfeas : ¬ IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    p.qOver = baselineCost grid p.dispatch - qStar ∧
      ∀ s', IsBaselineFeasible grid s' → IsLdesCapacityFixed grid xStPowerPredef s' →
        baselineCost grid p.dispatch ≤ baselineCost grid s' := by
  have hc0 := hp.cBC_eq_zero_of_not_zeroOverrun hX hcOver hInfeas
  have hFeas := hp.isOpportunityFeasible
  have hcOver_pos : 0 < cOver := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hX.le]
  have hcost_gt : ∀ s', IsBaselineFeasible grid s' → IsLdesCapacityFixed grid xStPowerPredef s' →
      qStar < baselineCost grid s' := fun s' hs' hFix' ↦ by
    by_contra hle; push Not at hle
    exact hInfeas ((isZeroOverrunFeasible_iff_exists_baselineCost_le hX.le).mpr
      ⟨s', hs', hFix', hle⟩)
  have hq_ge : baselineCost grid p.dispatch - qStar ≤ p.qOver := by
    have hb := hFeas.budget_le
    rw [hc0, opportunityValue_eq_mul_ldesInstalledPower, zero_mul, zero_add] at hb
    linarith
  have hcand : ∀ s', IsBaselineFeasible grid s' → IsLdesCapacityFixed grid xStPowerPredef s' →
      p.qOver ≤ baselineCost grid s' - qStar := fun s' hs' hFix' ↦ by
    let p' : OpportunityPlan G H T := ⟨s', 0, baselineCost grid s' - qStar⟩
    have hFeas' : IsOpportunityFeasible grid xStPowerPredef qStar p' := by
      refine isOpportunityFeasible_iff.mpr ⟨?_, hs', hFix', le_rfl,
        sub_nonneg.mpr (hcost_gt s' hs' hFix').le⟩
      dsimp only [p']
      rw [opportunityValue_eq_mul_ldesInstalledPower, zero_mul, zero_add]; linarith
    have hopt := hp.opportunityObj_ge hFeas'
    simp only [p', opportunityObj_def, hc0, zero_sub, neg_le_neg_iff] at hopt
    exact le_of_mul_le_mul_left hopt hcOver_pos
  have hq_eq : p.qOver = baselineCost grid p.dispatch - qStar :=
    le_antisymm (hcand p.dispatch hFeas.isBaselineFeasible hFeas.isLdesCapacityFixed) hq_ge
  exact ⟨hq_eq, fun s' hs' hFix' ↦ by linarith [hcand s' hs' hFix']⟩

end PositiveOverrunRegime

/-! ### Genuine-carrier sharpness counterexamples for README.md#formalization-notes -/

section PenaltySharpness

/-- Literal opportunity-model feasibility omitting the sign constraints `0 ≤ cBC` and `0 ≤ qOver`.
-/
def IsLiteralOpportunityFeasible {G H : Type*} {T : ℕ} [Fintype G] [Fintype H] [NeZero T]
    (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) (qStar : ℝ)
    (p : OpportunityPlan G H T) : Prop :=
  opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch ≤ qStar + p.qOver ∧
    IsBaselineFeasible grid p.dispatch ∧
    IsLdesCapacityFixed grid xStPowerPredef p.dispatch

/-- Well-formed single-generator, single-LDES, two-period power grid used to demonstrate sharpness
of `0 ≤ qOver` and `1 < cOver * ldesInstalledPower`. -/
def penaltySharpnessGrid : PowerGrid (Fin 1) (Fin 1) 2 where
  candGen := ∅
  fixedGen := {0}
  firmGen := {0}
  renewGen := ∅
  resProviders := {0}
  candSt := {0}
  fixedSt := ∅
  longSt := {0}
  shortSt := ∅
  eta _ := 0.5
  cImbalance := 1000
  cShortage := 1000
  cInvGen _ := 100
  cFomGen _ := 0
  cFomStPower _ := 0
  cGen _ _ := 50
  cStEnergy _ := 0
  cStPower _ := 0
  cUp _ _ := 0
  fAvailable _ _ := 0
  demand _ := 10
  pMax _ := 20
  pStMax _ := 0
  pStIni _ := 0
  rUpFactor _ := 0.5
  rUpMin _ := 2
  rdFactor _ := 1
  ruFactor _ := 1
  duration _ := 100
  vMin _ := 0
  vMax _ := 0
  vIniMax _ := 0
  xInvGenMax _ := 0
  xRetGenMin _ := 0
  xRetGenMax _ := 0
  xStEnergyMax _ := 5000
  xStPowerMax _ := 50

/-- Predefined LDES installation of `10` MW on `penaltySharpnessGrid`. -/
def penaltyPredef : Fin 1 → ℝ := fun _ ↦ 10

/-- `penaltySharpnessGrid` satisfies all standing physical assumptions of `IsWellFormedGrid`. -/
theorem isWellFormedGrid_penaltySharpnessGrid : IsWellFormedGrid penaltySharpnessGrid := by
  rw [isWellFormedGrid_iff]
  refine ⟨fun g ↦ by fin_cases g; simp [penaltySharpnessGrid],
    fun g ↦ by fin_cases g; simp [penaltySharpnessGrid],
    fun h ↦ by fin_cases h; simp [penaltySharpnessGrid],
    fun h ↦ by fin_cases h; simp [penaltySharpnessGrid],
    fun _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun h hh ↦ by simp [penaltySharpnessGrid] at hh,
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun h hh ↦ by simp [penaltySharpnessGrid] at hh,
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun g hg ↦ by simp [penaltySharpnessGrid] at hg,
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    fun _ _ ↦ by norm_num [penaltySharpnessGrid],
    by norm_num [penaltySharpnessGrid],
    by norm_num [penaltySharpnessGrid]⟩

/-- `penaltyPredef` is compatible with `penaltySharpnessGrid` and gives `ldesInstalledPower = 10`.
-/
theorem ldesInstalledPower_penaltySharpnessGrid :
    IsPredefLdesCompatible penaltySharpnessGrid penaltyPredef ∧
      ldesInstalledPower penaltySharpnessGrid penaltyPredef = 10 := by
  refine ⟨isPredefLdesCompatible_iff.mpr fun h _ ↦ ?_, ?_⟩
  · fin_cases h; norm_num [penaltySharpnessGrid, penaltyPredef]
  · rw [ldesInstalledPower_def]
    have hset : penaltySharpnessGrid.longCandSt = {0} := by
      ext h; fin_cases h; simp [penaltySharpnessGrid]
    rw [hset]; norm_num [penaltyPredef]

/-- Explicit feasible firm-dispatch plan on `penaltySharpnessGrid` serving all demand and reserve
with total `baselineCost = 1000`. -/
def penaltyBasePlan : DispatchPlan (Fin 1) (Fin 1) 2 where
  deltaNeg _ := 0
  deltaPos _ := 0
  deltaUpShort _ := 0
  p _ _ := 10
  rUp _ _ := 2
  pStCh _ _ := 0
  pStDis _ _ := 0
  rStUp _ _ := 0
  v _ _ := 0
  vIni _ := 0
  pRem _ := 20
  xInvGen _ := 0
  xRetGen _ := 0
  xStEnergy _ := 1000
  xStPower _ := 10

/-- `penaltyBasePlan` is baseline-feasible, satisfies `IsLdesCapacityFixed`, and has
`baselineCost = 1000`. -/
theorem isBaselineFeasible_penaltyBasePlan :
    IsBaselineFeasible penaltySharpnessGrid penaltyBasePlan ∧
      IsLdesCapacityFixed penaltySharpnessGrid penaltyPredef penaltyBasePlan ∧
      baselineCost penaltySharpnessGrid penaltyBasePlan = 1000 := by
  refine ⟨isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ ?_⟩,
    isReserveMarginFeasible_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
    isStorageFeasible_iff.mpr ⟨fun _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ ↦ ?_, fun h hh _ ↦ ?_,
      fun _ _ _ ↦ ?_, fun h hh _ ↦ ?_, fun h hh _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩,
    isGeneratorFeasible_iff.mpr ⟨fun _ _ _ ↦ ?_, fun g hg _ _ ↦ ?_, fun g hg _ _ ↦ ?_,
      fun _ _ _ ↦ ?_, fun g hg _ _ ↦ ?_, fun g hg _ ↦ ?_, fun g hg _ _ ↦ ?_,
      fun g hg _ _ ↦ ?_, fun g hg _ ↦ ?_, fun g hg _ _ ↦ ?_, fun g hg ↦ ?_,
      fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, fun g hg _ _ ↦ ?_, fun g hg _ _ ↦ ?_,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩⟩,
    isLdesCapacityFixed_iff.mpr fun _ _ ↦ rfl, ?_⟩
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · rfl
  · simp [penaltySharpnessGrid] at hh
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · simp [penaltySharpnessGrid] at hh
  · simp [penaltySharpnessGrid] at hh
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltyBasePlan]
  · norm_num [penaltyBasePlan]
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, _⟩; simp [penaltySharpnessGrid] at hg1
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, _⟩; simp [penaltySharpnessGrid] at hg1
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, _⟩; simp [penaltySharpnessGrid] at hg1
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · simp [penaltySharpnessGrid] at hg
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩; simp [penaltySharpnessGrid] at hg2
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · norm_num [penaltySharpnessGrid, penaltyBasePlan]
  · simp [baselineCost_def, PowerGrid.renewFixedGen_def, PowerGrid.shortCandSt_def,
      PowerGrid.firmFixedGen_def, penaltySharpnessGrid, penaltyBasePlan]
    norm_num

/-- `penaltySharpnessGrid` is zero-overrun feasible at `qStar = 1500`. -/
theorem isZeroOverrunFeasible_penaltySharpnessGrid :
    IsZeroOverrunFeasible penaltySharpnessGrid penaltyPredef 1500 := by
  obtain ⟨hs, hFix, hcost⟩ := isBaselineFeasible_penaltyBasePlan
  rw [isZeroOverrunFeasible_iff_exists_baselineCost_le (by
    rw [ldesInstalledPower_penaltySharpnessGrid.2]; norm_num)]
  exact ⟨penaltyBasePlan, hs, hFix, by linarith⟩

/-- Without `0 ≤ qOver`, `opportunityObj cOver` is unbounded above on
`IsLiteralOpportunityFeasible penaltySharpnessGrid penaltyPredef 1500` for every `cOver ≠ 1 / 10`.
-/
theorem not_bddAbove_literalOpportunityObj_of_ne_inv {cOver : ℝ} (hne : cOver ≠ 1 / 10) :
    ¬ BddAbove (opportunityObj cOver ''
      {p | IsLiteralOpportunityFeasible penaltySharpnessGrid penaltyPredef 1500 p}) := by
  rintro ⟨U, hU⟩
  obtain ⟨hs, hFix, hcost⟩ := isBaselineFeasible_penaltyBasePlan
  have hX := ldesInstalledPower_penaltySharpnessGrid.2
  have hdiff : (1 : ℝ) / 10 - cOver ≠ 0 := sub_ne_zero.mpr hne.symm
  let t : ℝ := (|U| + 51) / (1 / 10 - cOver)
  let p : OpportunityPlan (Fin 1) (Fin 1) 2 := ⟨penaltyBasePlan, 50 + t / 10, t⟩
  have hp : IsLiteralOpportunityFeasible penaltySharpnessGrid penaltyPredef 1500 p := by
    refine ⟨?_, hs, hFix⟩
    dsimp only [p]
    rw [opportunityValue_eq_mul_ldesInstalledPower, hX, hcost]
    linarith
  have hle : opportunityObj cOver p ≤ U := hU ⟨p, hp, rfl⟩
  have hval : opportunityObj cOver p = 50 + (1 / 10 - cOver) * t := by
    rw [show p = ⟨penaltyBasePlan, 50 + t / 10, t⟩ from rfl, opportunityObj_mk]; ring
  have hmul : (1 / 10 - cOver) * t = |U| + 51 := mul_div_cancel₀ _ hdiff
  have habs : U ≤ |U| := le_abs_self U
  linarith

/-- Even with `0 ≤ cBC`, `0 ≤ qOver`, and `IsZeroOverrunFeasible`, if `cOver < 1 / 10` on
`penaltySharpnessGrid`, then no optimal opportunity-value plan exists. -/
theorem not_exists_isOpportunityOptimal_of_lt_inv {cOver : ℝ} (hlt : cOver < 1 / 10) :
    ¬ ∃ p, IsOpportunityOptimal penaltySharpnessGrid penaltyPredef 1500 cOver p := by
  rintro ⟨pOpt, hpOpt⟩
  obtain ⟨hs, hFix, hcost⟩ := isBaselineFeasible_penaltyBasePlan
  have hX := ldesInstalledPower_penaltySharpnessGrid.2
  have hpos : 0 < (1 : ℝ) / 10 - cOver := by linarith
  let M : ℝ := max ((opportunityObj cOver pOpt + 1) / (1 / 10 - cOver)) 0
  let pM : OpportunityPlan (Fin 1) (Fin 1) 2 := ⟨penaltyBasePlan, 50 + M / 10, M⟩
  have hM0 : 0 ≤ M := le_max_right _ _
  have hpM : IsOpportunityFeasible penaltySharpnessGrid penaltyPredef 1500 pM := by
    refine isOpportunityFeasible_iff.mpr ⟨?_, hs, hFix, by positivity, hM0⟩
    dsimp only [pM]
    rw [opportunityValue_eq_mul_ldesInstalledPower, hX, hcost]
    linarith
  have hle := hpOpt.opportunityObj_ge hpM
  have hMge : (opportunityObj cOver pOpt + 1) / (1 / 10 - cOver) ≤ M := le_max_left _ _
  have hmul : opportunityObj cOver pOpt + 1 ≤ (1 / 10 - cOver) * M := by
    rwa [div_le_iff₀ hpos, mul_comm] at hMge
  have hval : opportunityObj cOver pM = 50 + (1 / 10 - cOver) * M := by
    rw [show pM = ⟨penaltyBasePlan, 50 + M / 10, M⟩ from rfl, opportunityObj_mk]; ring
  linarith

/-- Lower bound `1000 ≤ baselineCost penaltySharpnessGrid s` for every baseline-feasible plan `s` on
`penaltySharpnessGrid`. -/
theorem baselineCost_ge_1000_penaltySharpnessGrid {s : DispatchPlan (Fin 1) (Fin 1) 2}
    (hs : IsBaselineFeasible penaltySharpnessGrid s) :
    1000 ≤ baselineCost penaltySharpnessGrid s := by
  have hsum := hs.sum_gen_eq_sum_demand_add_storageLoss_add_imbalance
  have hloss := hs.isStorageFeasible.sum_pStCh_sub_pStDis_nonneg
    isWellFormedGrid_penaltySharpnessGrid 0
  rw [hs.isStorageFeasible.sum_pStCh_sub_pStDis_eq 0] at hloss
  have hp0 : 0 ≤ s.p 0 0 := (isWellFormedGrid_penaltySharpnessGrid.p_nonneg_and_le_genCapBound
    hs.isGeneratorFeasible 0 0).1
  have hp1 : 0 ≤ s.p 0 1 := (isWellFormedGrid_penaltySharpnessGrid.p_nonneg_and_le_genCapBound
    hs.isGeneratorFeasible 0 1).1
  have hdN0 := hs.isBalanceFeasible.deltaNeg_nonneg 0
  have hdN1 := hs.isBalanceFeasible.deltaNeg_nonneg 1
  have hdP0 := hs.isBalanceFeasible.deltaPos_nonneg 0
  have hdP1 := hs.isBalanceFeasible.deltaPos_nonneg 1
  have hsh0 := hs.isReserveMarginFeasible.deltaUpShort_nonneg 0
  have hsh1 := hs.isReserveMarginFeasible.deltaUpShort_nonneg 1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, penaltySharpnessGrid] at hsum hloss
  simp only [baselineCost_def, PowerGrid.shortCandSt_def, PowerGrid.firmFixedGen_def,
    PowerGrid.renewFixedGen_def, Fin.sum_univ_one, Fin.sum_univ_two, penaltySharpnessGrid]
  norm_num at hsum hloss ⊢
  linarith

/-- At the critical penalty `cOver = 1 / 10` (`cOver * ldesInstalledPower = 1`), there exists an
optimal opportunity-value plan `p*` on `penaltySharpnessGrid` (despite `IsZeroOverrunFeasible`
holding) for which `p*.cBC = 100` strictly exceeds the true boundary cost `50`, so every feasible
dispatch plan incurs total system cost `> 1500` at `p*.cBC`. -/
theorem exists_isOpportunityOptimal_critical_violates_prop1 :
    IsZeroOverrunFeasible penaltySharpnessGrid penaltyPredef 1500 ∧
      ∃ p : OpportunityPlan (Fin 1) (Fin 1) 2,
        IsOpportunityOptimal penaltySharpnessGrid penaltyPredef 1500 (1 / 10) p ∧
        ∀ s, IsBaselineFeasible penaltySharpnessGrid s →
          IsLdesCapacityFixed penaltySharpnessGrid penaltyPredef s →
          1500 < opportunityValue penaltySharpnessGrid penaltyPredef p.cBC +
            baselineCost penaltySharpnessGrid s := by
  refine ⟨isZeroOverrunFeasible_penaltySharpnessGrid, ⟨⟨penaltyBasePlan, 100, 500⟩, ?_, ?_⟩⟩
  · obtain ⟨hs, hFix, hcost⟩ := isBaselineFeasible_penaltyBasePlan
    have hX := ldesInstalledPower_penaltySharpnessGrid.2
    refine isOpportunityOptimal_iff.mpr ⟨isOpportunityFeasible_iff.mpr ⟨?_, hs, hFix,
      by norm_num, by norm_num⟩, fun p' hp' ↦ ?_⟩
    · rw [opportunityValue_eq_mul_ldesInstalledPower, hX, hcost]; norm_num
    · have hb := hp'.budget_le
      rw [opportunityValue_eq_mul_ldesInstalledPower, hX] at hb
      have hlow := baselineCost_ge_1000_penaltySharpnessGrid hp'.isBaselineFeasible
      simp only [opportunityObj_def]
      linarith
  · intro s hs _
    have hX := ldesInstalledPower_penaltySharpnessGrid.2
    have hlow := baselineCost_ge_1000_penaltySharpnessGrid hs
    rw [opportunityValue_eq_mul_ldesInstalledPower, hX]
    linarith

end PenaltySharpness

end Papers.arxiv_2401_13163
