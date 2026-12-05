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

public import Papers.arxiv_2401_13163.SolutionFramework

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Technology Seasonal Power Grid Witness for Joint Non-Vacuity

This module constructs a four-period seasonal power grid (`californiaStyleGrid`) calibrated to the
technology specifications of Section III of Silva, Moreira, Heleno, and Marcato
(`arXiv:2401.13163v1`) — existing natural gas, dispatchable hydro, existing and candidate solar,
existing and candidate 4-hour SDES (`eta = 0.85`), candidate 100-hour LDES (`eta = 0.425`), and a
15% upward reserve margin — and proves that it jointly inhabits all hypotheses of
`sequential_decarbonization_framework` and `\label{prop_1}` with strictly positive LDES boundary
technology cost `10 ≤ pDecarb.cBC`.

## Main declarations

- `Papers.arxiv_2401_13163.californiaStyleGrid`,
  `Papers.arxiv_2401_13163.isWellFormedGrid_californiaStyleGrid`: four-period multi-technology
  seasonal grid with all six asset classes nonempty.
- `Papers.arxiv_2401_13163.calPredef`, `Papers.arxiv_2401_13163.calDecarbPlan`,
  `Papers.arxiv_2401_13163.isBaselineFeasible_calDecarbPlan`: explicit seasonal LDES charging and
  discharging dispatch replacing retired gas across spring/summer surplus and autumn/winter solar
  scarcity.
- `Papers.arxiv_2401_13163.californiaStyleGrid_joint_viability`: joint non-vacuity theorem proving
  Stage-1 and Stage-2 attainment, zero-overrun viability, 100% gas retirement, and strictly positive
  optimal LDES boundary cost `10 ≤ pDecarb.cBC`.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-C & Section III-B (lines 604–607, 721, 738, 849–850):
  `californiaStyleGrid`, `calDecarbPlan`, `californiaStyleGrid_joint_viability`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13163

/-- Four-period seasonal power grid with existing natural gas (`0`), existing dispatchable hydro
(`1`), existing solar (`2`), candidate solar (`3`), existing 4-hour SDES (`0`, `eta = 0.85`),
candidate 4-hour SDES (`1`, `eta = 0.85`), candidate 100-hour LDES (`2`, `eta = 0.425`), and a 15%
upward reserve margin. -/
def californiaStyleGrid : PowerGrid (Fin 4) (Fin 3) 4 where
  candGen := {3}
  fixedGen := {0, 1, 2}
  firmGen := {0, 1}
  renewGen := {2, 3}
  resProviders := {0, 1}
  candSt := {1, 2}
  fixedSt := {0}
  longSt := {2}
  shortSt := {0, 1}
  eta h := if h = 2 then 0.425 else 0.85
  cImbalance := 1000
  cShortage := 1000
  cInvGen g := if g = 3 then 1 else 100
  cFomGen g := if g = 0 then 20 else if g = 1 then 5 else if g = 2 then 2 else 0
  cFomStPower h := if h = 2 then 0 else 1
  cGen g _ := if g = 0 then 10 else 0
  cStEnergy h := if h = 2 then 0 else 5
  cStPower h := if h = 2 then 0 else 5
  cUp _ _ := 0
  fAvailable _ t := if t.val < 2 then 1 else 0
  demand _ := 100
  pMax g := if g = 0 then 100 else if g = 1 then 50 else if g = 2 then 100 else 0
  pStMax _ := 10
  pStIni _ := 0
  rUpFactor g := if g = 0 ∨ g = 1 then 1 else 0
  rUpMin _ := 15
  rdFactor _ := 1
  ruFactor _ := 1
  duration h := if h = 2 then 100 else 4
  vMin _ := 0
  vMax _ := 40
  vIniMax _ := 0
  xInvGenMax g := if g = 3 then 300 else 0
  xRetGenMin _ := 0
  xRetGenMax _ := 0
  xStEnergyMax h := if h = 2 then 20000 else 200
  xStPowerMax h := if h = 2 then 200 else 50

/-- Predefined installation of `180` MW of 100-hour LDES on `californiaStyleGrid`. -/
def calPredef : Fin 3 → ℝ := fun h ↦ if h = 2 then 180 else 0

/-- Explicit decarbonized seasonal dispatch plan charging 100-hour LDES at `160` MW during spring
and summer (`t = 0, 1`) from solar and discharging `68` MW during autumn and winter (`t = 2, 3`) at
`eta = 0.425` while dispatchable hydro provides `32` MW generation and `15` MW reserve. -/
def calDecarbPlan : DispatchPlan (Fin 4) (Fin 3) 4 where
  deltaNeg _ := 0
  deltaPos _ := 0
  deltaUpShort _ := 0
  p g t :=
    if g = 1 then 32
    else if g = 2 then (if t.val < 2 then 100 else 0)
    else if g = 3 then (if t.val < 2 then 128 else 0)
    else 0
  rUp g _ := if g = 1 then 15 else 0
  pStCh h t := if h = 2 ∧ t.val < 2 then 160 else 0
  pStDis h t := if h = 2 ∧ 2 ≤ t.val then 68 else 0
  rStUp _ _ := 0
  v h t :=
    if h = 2 then
      match t.val with
      | 0 => 68
      | 1 => 136
      | 2 => 68
      | _ => 0
    else 0
  vIni _ := 0
  pRem g := if g = 1 then 50 else 0
  xInvGen g := if g = 3 then 128 else 0
  xRetGen g := if g = 0 then 100 else 0
  xStEnergy h := if h = 2 then 18000 else 0
  xStPower h := if h = 2 then 180 else 0

/-- `californiaStyleGrid` is well-formed and has nonempty existing firm, existing renewable,
candidate renewable, existing SDES, candidate SDES, and candidate LDES asset classes. -/
theorem isWellFormedGrid_californiaStyleGrid :
    IsWellFormedGrid californiaStyleGrid ∧
      californiaStyleGrid.firmFixedGen.Nonempty ∧
      californiaStyleGrid.renewFixedGen.Nonempty ∧
      californiaStyleGrid.renewCandGen.Nonempty ∧
      californiaStyleGrid.shortFixedSt.Nonempty ∧
      californiaStyleGrid.shortCandSt.Nonempty ∧
      californiaStyleGrid.longCandSt.Nonempty := by
  refine ⟨isWellFormedGrid_iff.mpr ⟨fun g ↦ by fin_cases g <;> simp [californiaStyleGrid],
    fun g ↦ by fin_cases g <;> simp [californiaStyleGrid],
    fun h ↦ by fin_cases h <;> simp [californiaStyleGrid],
    fun h ↦ by fin_cases h <;> simp [californiaStyleGrid],
    fun h ↦ by fin_cases h <;> norm_num [californiaStyleGrid],
    fun g t ↦ by fin_cases t <;> norm_num [californiaStyleGrid],
    fun g ↦ by fin_cases g <;> norm_num [californiaStyleGrid],
    fun _ ↦ by norm_num [californiaStyleGrid],
    fun _ ↦ by norm_num [californiaStyleGrid],
    fun h _ ↦ by fin_cases h <;> norm_num [californiaStyleGrid],
    fun _ _ ↦ by norm_num [californiaStyleGrid],
    fun _ _ ↦ by norm_num [californiaStyleGrid],
    fun g _ ↦ by fin_cases g <;> norm_num [californiaStyleGrid],
    fun _ _ ↦ by norm_num [californiaStyleGrid],
    fun _ _ ↦ by norm_num [californiaStyleGrid],
    fun g _ ↦ by fin_cases g <;> norm_num [californiaStyleGrid],
    fun _ _ ↦ by norm_num [californiaStyleGrid],
    fun h _ ↦ by fin_cases h <;> norm_num [californiaStyleGrid],
    fun h _ ↦ by fin_cases h <;> norm_num [californiaStyleGrid],
    by norm_num [californiaStyleGrid],
    by norm_num [californiaStyleGrid]⟩,
    ⟨0, by simp [californiaStyleGrid]⟩,
    ⟨2, by simp [californiaStyleGrid]⟩,
    ⟨3, by simp [californiaStyleGrid]⟩,
    ⟨0, by simp [californiaStyleGrid]⟩,
    ⟨1, by simp [californiaStyleGrid]⟩,
    ⟨2, by simp [californiaStyleGrid]⟩⟩

/-- `calPredef` is compatible with `californiaStyleGrid` and has `ldesInstalledPower = 180`. -/
theorem ldesInstalledPower_californiaStyleGrid :
    IsPredefLdesCompatible californiaStyleGrid calPredef ∧
      ldesInstalledPower californiaStyleGrid calPredef = 180 := by
  refine ⟨isPredefLdesCompatible_iff.mpr fun h hh ↦ ?_, ?_⟩
  · fin_cases h
    · simp [californiaStyleGrid] at hh
    · simp [californiaStyleGrid] at hh
    · norm_num [californiaStyleGrid, calPredef]
  · rw [ldesInstalledPower_def]
    have hset : californiaStyleGrid.longCandSt = {2} := by
      ext h; fin_cases h <;> simp [californiaStyleGrid]
    rw [hset]; norm_num [calPredef]

/-- Every Stage-1 feasible dispatch plan on `noExpansionBaselineGrid californiaStyleGrid` incurs
annual cost at least `2460`. -/
theorem baselineCost_ge_2460_noExpansion_californiaStyleGrid {s : DispatchPlan (Fin 4) (Fin 3) 4}
    (hs : IsBaselineFeasible (noExpansionBaselineGrid californiaStyleGrid) s) :
    2460 ≤ baselineCost (noExpansionBaselineGrid californiaStyleGrid) s := by
  have hgw := isWellFormedGrid_californiaStyleGrid.1
  have hno := hs.isGeneratorFeasible.no_expansion_no_retirement hgw
  have hpRem0 : s.pRem 0 = 100 := (hno.2 0 (by simp [californiaStyleGrid])).2
  have hpRem1 : s.pRem 1 = 50 := (hno.2 1 (by simp [californiaStyleGrid])).2
  have hxInv3 : s.xInvGen 3 = 0 := (hno.1 3 (by simp [californiaStyleGrid])).1
  have hxEn1 : s.xStEnergy 1 = 0 :=
    hs.isStorageFeasible.xStEnergy_eq_zero_noExpansion (by simp [californiaStyleGrid])
  have hxPw1 : s.xStPower 1 = 0 :=
    hs.isStorageFeasible.xStPower_eq_zero_noExpansion hgw (by simp [californiaStyleGrid])
  have hxPw2 : s.xStPower 2 = 0 :=
    hs.isStorageFeasible.xStPower_eq_zero_noExpansion hgw (by simp [californiaStyleGrid])
  have hff : californiaStyleGrid.firmFixedGen = {0, 1} := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hrf : californiaStyleGrid.renewFixedGen = {2} := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hsc : californiaStyleGrid.shortCandSt = {1} := by
    ext h; fin_cases h <;> simp [californiaStyleGrid]
  have hop : 0 ≤ ∑ t : Fin 4,
      ((∑ g : Fin 4, ((noExpansionBaselineGrid californiaStyleGrid).cGen g t * s.p g t +
        (noExpansionBaselineGrid californiaStyleGrid).cUp g t * s.rUp g t)) +
        (noExpansionBaselineGrid californiaStyleGrid).cImbalance *
          (s.deltaNeg t + s.deltaPos t) +
        (noExpansionBaselineGrid californiaStyleGrid).cShortage * s.deltaUpShort t) :=
    Finset.sum_nonneg fun t _ ↦ by
      have hg0 : 0 ≤ ∑ g : Fin 4,
          ((noExpansionBaselineGrid californiaStyleGrid).cGen g t * s.p g t +
            (noExpansionBaselineGrid californiaStyleGrid).cUp g t * s.rUp g t) :=
        Finset.sum_nonneg fun g _ ↦ by
          have hp0 := ((isWellFormedGrid_noExpansionBaselineGrid hgw).p_nonneg_and_le_genCapBound
            hs.isGeneratorFeasible g t).1
          rw [noExpansionBaselineGrid_def]
          fin_cases g
          · exact add_nonneg (mul_nonneg (by norm_num [californiaStyleGrid]) hp0)
              (by norm_num [californiaStyleGrid])
          · norm_num [californiaStyleGrid]
          · norm_num [californiaStyleGrid]
          · norm_num [californiaStyleGrid]
      have hdN := hs.isBalanceFeasible.deltaNeg_nonneg t
      have hdP := hs.isBalanceFeasible.deltaPos_nonneg t
      have hsh := hs.isReserveMarginFeasible.deltaUpShort_nonneg t
      have himb : 0 ≤ (noExpansionBaselineGrid californiaStyleGrid).cImbalance *
          (s.deltaNeg t + s.deltaPos t) :=
        mul_nonneg (by rw [noExpansionBaselineGrid_def]; norm_num [californiaStyleGrid])
          (add_nonneg hdN hdP)
      have hshort : 0 ≤ (noExpansionBaselineGrid californiaStyleGrid).cShortage *
          s.deltaUpShort t :=
        mul_nonneg (by rw [noExpansionBaselineGrid_def]; norm_num [californiaStyleGrid]) hsh
      linarith
  rw [baselineCost_def, noExpansionBaselineGrid_firmFixedGen,
    noExpansionBaselineGrid_renewFixedGen, noExpansionBaselineGrid_shortCandSt, hff, hrf, hsc]
  rw [noExpansionBaselineGrid_def] at hop ⊢
  simp only [californiaStyleGrid, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hpRem0, hpRem1, hxInv3, hxEn1, hxPw1, hxPw2] at hop ⊢
  norm_num at hop ⊢
  linarith

/-- `calDecarbPlan` is Stage-2 baseline-feasible on `gasRetirementGrid californiaStyleGrid {0}`,
satisfies `IsLdesCapacityFixed`, and achieves total non-LDES annual cost `588`. -/
theorem isBaselineFeasible_calDecarbPlan :
    IsBaselineFeasible (gasRetirementGrid californiaStyleGrid {0}) calDecarbPlan ∧
      IsLdesCapacityFixed (gasRetirementGrid californiaStyleGrid {0}) calPredef calDecarbPlan ∧
      baselineCost (gasRetirementGrid californiaStyleGrid {0}) calDecarbPlan = 588 := by
  have hff : californiaStyleGrid.firmFixedGen = {0, 1} := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hrf : californiaStyleGrid.renewFixedGen = {2} := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hrc : californiaStyleGrid.renewCandGen = {3} := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hfc : californiaStyleGrid.firmCandGen = ∅ := by
    ext g; fin_cases g <;> simp [californiaStyleGrid]
  have hsc : californiaStyleGrid.shortCandSt = {1} := by
    ext h; fin_cases h <;> simp [californiaStyleGrid]
  refine ⟨isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr
      ⟨fun t ↦ by
         rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [Fin.sum_univ_four, Fin.sum_univ_three,
           californiaStyleGrid, calDecarbPlan],
       fun _ ↦ by norm_num [calDecarbPlan]⟩,
    isReserveMarginFeasible_iff.mpr
      ⟨fun t ↦ by
         rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [Fin.sum_univ_three, californiaStyleGrid, calDecarbPlan],
       fun _ ↦ by norm_num [calDecarbPlan]⟩,
    isStorageFeasible_iff.mpr
      ⟨fun h ↦ by
         rw [gasRetirementGrid_def]
         fin_cases h <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h t ht ↦ by
         rw [gasRetirementGrid_def]
         fin_cases h <;> fin_cases t <;> simp at ht ⊢ <;>
           norm_num [californiaStyleGrid, calDecarbPlan],
       fun h ↦ by fin_cases h <;> norm_num [calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_fixedSt] at hh
         have hh0 : h = 0 := Finset.mem_singleton.mp hh
         subst hh0; rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_fixedSt] at hh
         have hh0 : h = 0 := Finset.mem_singleton.mp hh
         subst hh0; rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_fixedSt] at hh
         have hh0 : h = 0 := Finset.mem_singleton.mp hh
         subst hh0; rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh t ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h t ↦ by
         rw [gasRetirementGrid_def]
         fin_cases h <;> fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · norm_num [californiaStyleGrid, calDecarbPlan],
       fun h hh ↦ by
         rw [gasRetirementGrid_candSt] at hh
         rw [gasRetirementGrid_def]
         fin_cases h
         · simp [californiaStyleGrid] at hh
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · norm_num [californiaStyleGrid, calDecarbPlan],
       fun h t ↦ by fin_cases h <;> fin_cases t <;> norm_num [calDecarbPlan]⟩,
    isGeneratorFeasible_iff.mpr
      ⟨fun g hg t ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         fin_cases g
         · fin_cases t <;> norm_num [calDecarbPlan]
         · fin_cases t <;> norm_num [calDecarbPlan]
         · simp at hg
         · simp at hg,
       fun g hg _ t ↦ by
         rw [gasRetirementGrid_renewFixedGen, hrf] at hg
         have hg2 : g = 2 := Finset.mem_singleton.mp hg
         subst hg2; rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun g hg hres _ ↦ by
         rw [gasRetirementGrid_renewFixedGen, hrf] at hg
         have hg2 : g = 2 := Finset.mem_singleton.mp hg
         subst hg2; simp [californiaStyleGrid] at hres,
       fun g hg t ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         rw [gasRetirementGrid_def]
         fin_cases g
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · simp at hg
         · simp at hg,
       fun g hg hres _ ↦ by
         rw [gasRetirementGrid_renewFixedGen, hrf] at hg
         have hg2 : g = 2 := Finset.mem_singleton.mp hg
         subst hg2; simp [californiaStyleGrid] at hres,
       fun g hg _ ↦ by rw [gasRetirementGrid_firmCandGen, hfc] at hg; simp at hg,
       fun g hg _ t ↦ by
         rw [gasRetirementGrid_renewCandGen, hrc] at hg
         have hg3 : g = 3 := Finset.mem_singleton.mp hg
         subst hg3; rw [gasRetirementGrid_def]
         fin_cases t <;> norm_num [californiaStyleGrid, calDecarbPlan],
       fun g hg hres _ ↦ by
         rw [gasRetirementGrid_renewCandGen, hrc] at hg
         have hg3 : g = 3 := Finset.mem_singleton.mp hg
         subst hg3; simp [californiaStyleGrid] at hres,
       fun g hg _ ↦ by rw [gasRetirementGrid_firmCandGen, hfc] at hg; simp at hg,
       fun g hg hres _ ↦ by
         rw [gasRetirementGrid_renewCandGen, hrc] at hg
         have hg3 : g = 3 := Finset.mem_singleton.mp hg
         subst hg3; simp [californiaStyleGrid] at hres,
       fun g hg ↦ by
         rw [gasRetirementGrid_candGen] at hg
         have hg3 : g = 3 := Finset.mem_singleton.mp hg
         subst hg3; rw [gasRetirementGrid_def, hfc]
         norm_num [californiaStyleGrid, calDecarbPlan],
       fun g hg t ht ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         rw [gasRetirementGrid_def]
         fin_cases g
         · fin_cases t <;> simp at ht ⊢ <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> simp at ht ⊢ <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · simp at hg
         · simp at hg,
       fun g hg t ht ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         rw [gasRetirementGrid_def]
         fin_cases g
         · fin_cases t <;> simp at ht ⊢ <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · fin_cases t <;> simp at ht ⊢ <;> norm_num [californiaStyleGrid, calDecarbPlan]
         · simp at hg
         · simp at hg,
       fun g hg _ _ ↦ by rw [gasRetirementGrid_firmCandGen, hfc] at hg; simp at hg,
       fun g hg _ _ ↦ by rw [gasRetirementGrid_firmCandGen, hfc] at hg; simp at hg,
       fun g hg ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         rw [gasRetirementGrid_def]
         fin_cases g
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · simp at hg
         · simp at hg,
       fun g hg ↦ by
         rw [gasRetirementGrid_firmFixedGen, hff] at hg
         rw [gasRetirementGrid_def]
         fin_cases g
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · norm_num [californiaStyleGrid, calDecarbPlan]
         · simp at hg
         · simp at hg⟩⟩,
    isLdesCapacityFixed_iff.mpr fun h hh ↦ by
      rw [gasRetirementGrid_longCandSt] at hh
      fin_cases h
      · simp [californiaStyleGrid] at hh
      · simp [californiaStyleGrid] at hh
      · norm_num [calDecarbPlan, calPredef],
    ?_⟩
  rw [baselineCost_def, gasRetirementGrid_firmFixedGen, gasRetirementGrid_renewFixedGen,
    gasRetirementGrid_shortCandSt, hff, hrf, hsc, gasRetirementGrid_def]
  norm_num [Fin.sum_univ_four, californiaStyleGrid, calDecarbPlan]

/-- Intended-domain joint non-vacuity check: `californiaStyleGrid` jointly inhabits all hypotheses
of `sequential_decarbonization_framework` and the boundary cost characterization, attaining a
zero-overrun decarbonized optimal plan `pDecarb` that retires 100% of gas generation and yields a
strictly positive LDES boundary technology cost `10 ≤ pDecarb.cBC`. -/
theorem californiaStyleGrid_joint_viability :
    ∃ (sBase : DispatchPlan (Fin 4) (Fin 3) 4) (pDecarb : OpportunityPlan (Fin 4) (Fin 3) 4),
      IsBaselineOptimal (noExpansionBaselineGrid californiaStyleGrid) sBase ∧
      IsZeroOverrunFeasible (gasRetirementGrid californiaStyleGrid {0}) calPredef
        (baselineCost (noExpansionBaselineGrid californiaStyleGrid) sBase) ∧
      IsOpportunityOptimal (gasRetirementGrid californiaStyleGrid {0}) calPredef
        (baselineCost (noExpansionBaselineGrid californiaStyleGrid) sBase) 1 pDecarb ∧
      pDecarb.qOver = 0 ∧
      10 ≤ pDecarb.cBC ∧
      (∀ t, pDecarb.dispatch.p 0 t = 0 ∧ pDecarb.dispatch.rUp 0 t = 0) ∧
      ∀ c : ℝ,
        (∃ s, IsBaselineFeasible (gasRetirementGrid californiaStyleGrid {0}) s ∧
          IsLdesCapacityFixed (gasRetirementGrid californiaStyleGrid {0}) calPredef s ∧
          opportunityValue californiaStyleGrid calPredef c +
            baselineCost (gasRetirementGrid californiaStyleGrid {0}) s ≤
              baselineCost (noExpansionBaselineGrid californiaStyleGrid) sBase) ↔
          c ≤ pDecarb.cBC := by
  have hgw := isWellFormedGrid_californiaStyleGrid.1
  obtain ⟨hCompat, hXEq⟩ := ldesInstalledPower_californiaStyleGrid
  have hX : 0 < ldesInstalledPower californiaStyleGrid calPredef := by rw [hXEq]; norm_num
  have hcOver : 1 < (1 : ℝ) * ldesInstalledPower californiaStyleGrid calPredef := by
    rw [hXEq]; norm_num
  have hgas : ({0} : Finset (Fin 4)) ⊆ californiaStyleGrid.firmFixedGen := by
    intro g hg
    have hg0 : g = 0 := Finset.mem_singleton.mp hg
    subst hg0; simp [californiaStyleGrid]
  obtain ⟨sBase, pDecarb, hsBase, hpDecarb, hret, himp⟩ :=
    sequential_decarbonization_framework hgw (fun _ _ _ _ ↦ rfl) {0} hgas hCompat hX hcOver
  have hqGe : 2460 ≤ baselineCost (noExpansionBaselineGrid californiaStyleGrid) sBase :=
    baselineCost_ge_2460_noExpansion_californiaStyleGrid hsBase.isBaselineFeasible
  obtain ⟨hsDec, hFixDec, hcostDec⟩ := isBaselineFeasible_calDecarbPlan
  have hZero : IsZeroOverrunFeasible (gasRetirementGrid californiaStyleGrid {0}) calPredef
      (baselineCost (noExpansionBaselineGrid californiaStyleGrid) sBase) :=
    (isZeroOverrunFeasible_iff_exists_baselineCost_le (by simp [hXEq])).mpr
      ⟨calDecarbPlan, hsDec, hFixDec, by linarith⟩
  obtain ⟨hq0, hiff⟩ := himp hZero
  have hcBC_ge : 10 ≤ pDecarb.cBC := (hiff 10).mp ⟨calDecarbPlan, hsDec, hFixDec, by
    rw [opportunityValue_eq_mul_ldesInstalledPower, hXEq, hcostDec]; linarith⟩
  exact ⟨sBase, pDecarb, hsBase, hZero, hpDecarb, hq0, hcBC_ge,
    (hret 0 (Finset.mem_singleton_self 0)).2, hiff⟩

end Papers.arxiv_2401_13163
