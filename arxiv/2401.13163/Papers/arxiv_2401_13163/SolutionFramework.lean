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

public import Papers.arxiv_2401_13163.OpportunityAttainment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential Decarbonization Solution Framework and LDES Capacity Comparative Statics

This module formalizes the two-stage sequential decarbonization solution framework from Section II-C
of Silva, Moreira, Heleno, and Marcato (`arXiv:2401.13163v1`) and proves comparative statics of
zero-overrun viability and maximum LDES opportunity value with respect to predefined LDES power
capacity.

## Main declarations

- `Papers.arxiv_2401_13163.noExpansionBaselineGrid`,
  `Papers.arxiv_2401_13163.isWellFormedGrid_noExpansionBaselineGrid`,
  `Papers.arxiv_2401_13163.IsStorageFeasible.xStPower_eq_zero_noExpansion`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible.no_expansion_no_retirement`: Stage-1 baseline
  parameter specialization forbidding storage/generator expansion and firm retirement.
- `Papers.arxiv_2401_13163.gasRetirementGrid`,
  `Papers.arxiv_2401_13163.isWellFormedGrid_gasRetirementGrid`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible.gas_retired_and_firm_cand_zero`: Stage-2
  decarbonization parameter specialization enforcing 100% gas retirement, non-gas firm retention,
  and zero candidate firm investment.
- `Papers.arxiv_2401_13163.sequential_decarbonization_framework`: end-to-end sequential existence
  and boundary-cost threshold theorem linking Stage-1 benchmark cost `qStar` to Stage-2 LDES
  viability.
- `Papers.arxiv_2401_13163.expandLdesCapacityPlan`,
  `Papers.arxiv_2401_13163.opportunityValue_mono_ldesCapacity`: comparative statics proving
  monotonicity of zero-overrun feasibility and maximum opportunity value in predefined LDES power
  capacity.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-C (`\subsection{Solution framework}`, lines 604–607):
  `noExpansionBaselineGrid`, `gasRetirementGrid`, `sequential_decarbonization_framework`.
- `arXiv:2401.13163v1`, Section III-C (lines 782–785, 812): `expandLdesCapacityPlan`,
  `opportunityValue_mono_ldesCapacity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13163

/-! ### Stage 1: No-expansion, no-retirement baseline specialization -/

section Stage1Baseline
variable {G H : Type*} {T : ℕ}

/-- Stage-1 baseline parameter configuration setting `xStEnergyMax = 0`, `xInvGenMax = 0`, and
`xRetGenMin = xRetGenMax = 0` so no storage/generator investments or firm retirements occur. -/
def noExpansionBaselineGrid (grid : PowerGrid G H T) : PowerGrid G H T :=
  { grid with
    xStEnergyMax := 0
    xInvGenMax := 0
    xRetGenMin := 0
    xRetGenMax := 0 }

lemma noExpansionBaselineGrid_def (grid : PowerGrid G H T) :
    noExpansionBaselineGrid grid =
      { grid with
        xStEnergyMax := 0
        xInvGenMax := 0
        xRetGenMin := 0
        xRetGenMax := 0 } := by rfl

@[simp] lemma noExpansionBaselineGrid_candGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).candGen = grid.candGen := by rfl
@[simp] lemma noExpansionBaselineGrid_fixedGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).fixedGen = grid.fixedGen := by rfl
@[simp] lemma noExpansionBaselineGrid_firmGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).firmGen = grid.firmGen := by rfl
@[simp] lemma noExpansionBaselineGrid_renewGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).renewGen = grid.renewGen := by rfl
@[simp] lemma noExpansionBaselineGrid_resProviders (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).resProviders = grid.resProviders := by rfl
@[simp] lemma noExpansionBaselineGrid_candSt (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).candSt = grid.candSt := by rfl
@[simp] lemma noExpansionBaselineGrid_fixedSt (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).fixedSt = grid.fixedSt := by rfl
@[simp] lemma noExpansionBaselineGrid_shortSt (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).shortSt = grid.shortSt := by rfl
@[simp] lemma noExpansionBaselineGrid_longSt (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).longSt = grid.longSt := by rfl
@[simp] lemma noExpansionBaselineGrid_firmFixedGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).firmFixedGen = grid.firmFixedGen := by
  ext g; simp
@[simp] lemma noExpansionBaselineGrid_renewFixedGen (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).renewFixedGen = grid.renewFixedGen := by
  ext g; simp
@[simp] lemma noExpansionBaselineGrid_shortCandSt (grid : PowerGrid G H T) :
    (noExpansionBaselineGrid grid).shortCandSt = grid.shortCandSt := by
  ext h; simp

/-- `noExpansionBaselineGrid` preserves `IsWellFormedGrid`. -/
theorem isWellFormedGrid_noExpansionBaselineGrid {grid : PowerGrid G H T}
    (hgw : IsWellFormedGrid grid) : IsWellFormedGrid (noExpansionBaselineGrid grid) := by
  rw [isWellFormedGrid_iff]
  refine ⟨hgw.mem_candGen_iff, hgw.mem_firmGen_iff, hgw.mem_candSt_iff, hgw.mem_longSt_iff,
    fun h ↦ ⟨hgw.eta_nonneg h, hgw.eta_le_one h⟩,
    fun g t ↦ ⟨hgw.fAvailable_nonneg g t, hgw.fAvailable_le_one g t⟩,
    fun g ↦ ⟨hgw.rUpFactor_nonneg g, hgw.rUpFactor_le_one g⟩,
    fun g ↦ ⟨hgw.rdFactor_nonneg g, hgw.rdFactor_le_one g⟩,
    fun g ↦ ⟨hgw.ruFactor_nonneg g, hgw.ruFactor_le_one g⟩,
    fun _ hh ↦ hgw.duration_pos hh,
    fun _ hh ↦ hgw.vMin_le_vMax hh,
    fun _ hh ↦ hgw.vMin_le_vIniMax hh,
    fun _ hg ↦ hgw.pMax_nonneg hg,
    fun _ hh ↦ hgw.pStMax_nonneg hh,
    fun _ hh ↦ hgw.pStIni_nonneg hh,
    fun _ _ ↦ le_rfl,
    fun _ _ ↦ ⟨le_rfl, le_rfl, zero_le_one⟩,
    fun _ hh ↦ hgw.xStPowerMax_nonneg hh,
    fun _ _ ↦ le_rfl,
    hgw.cImbalance_nonneg, hgw.cShortage_nonneg⟩

/-- Under `noExpansionBaselineGrid`, every storage-feasible dispatch plan installs zero candidate
storage energy capacity. -/
theorem IsStorageFeasible.xStEnergy_eq_zero_noExpansion [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hSt : IsStorageFeasible (noExpansionBaselineGrid grid) s) {h : H}
    (hh : h ∈ grid.candSt) : s.xStEnergy h = 0 := by
  have hb := hSt.xStEnergy_bounds (by simpa using hh)
  dsimp only [noExpansionBaselineGrid] at hb
  exact le_antisymm hb.2 hb.1

/-- Under `noExpansionBaselineGrid` on a well-formed grid, positive storage duration forces zero
candidate storage power capacity investment on all `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.xStPower_eq_zero_noExpansion [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hgw : IsWellFormedGrid grid)
    (hSt : IsStorageFeasible (noExpansionBaselineGrid grid) s) {h : H} (hh : h ∈ grid.candSt) :
    s.xStPower h = 0 := by
  have hdur : grid.duration h ≠ 0 := (hgw.duration_pos hh).ne'
  have hEq : s.xStEnergy h = s.xStPower h * grid.duration h :=
    hSt.xStEnergy_eq_mul_duration (by simpa using hh)
  rw [hSt.xStEnergy_eq_zero_noExpansion hh] at hEq
  exact (mul_eq_zero.mp hEq.symm).resolve_right hdur

/-- Under `noExpansionBaselineGrid`, every generator-feasible plan has zero candidate generator
investment and generation, zero existing firm retirement, and full remaining firm capacity. -/
theorem IsGeneratorFeasible.no_expansion_no_retirement {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hgw : IsWellFormedGrid grid)
    (hGen : IsGeneratorFeasible (noExpansionBaselineGrid grid) s) :
    (∀ g ∈ grid.candGen, s.xInvGen g = 0 ∧ ∀ t, s.p g t = 0) ∧
      ∀ g ∈ grid.firmFixedGen, s.xRetGen g = 0 ∧ s.pRem g = grid.pMax g := by
  refine ⟨fun g hgc ↦ ?_, fun g hgf ↦ ?_⟩
  · have hx := hGen.xInvGen_bounds (by simpa using hgc)
    dsimp only [noExpansionBaselineGrid] at hx
    have hx0 : s.xInvGen g = 0 := le_antisymm hx.2 hx.1
    refine ⟨hx0, fun t ↦ ?_⟩
    by_cases hfirm : g ∈ grid.firmGen
    · have hfc : g ∈ (noExpansionBaselineGrid grid).firmCandGen :=
        PowerGrid.mem_firmCandGen.mpr ⟨hfirm, hgc⟩
      have hp := hGen.p_bounds_firmCandGen hfc t
      have hr := (hGen.rUp_bounds_firmCandGen hfc t).1
      linarith
    · have hren : g ∈ grid.renewGen := by simpa [hgw.mem_firmGen_iff g] using hfirm
      have hrc : g ∈ (noExpansionBaselineGrid grid).renewCandGen :=
        PowerGrid.mem_renewCandGen.mpr ⟨hren, hgc⟩
      by_cases hres : g ∈ grid.resProviders
      · have hp := hGen.p_bounds_renewCandGen_res hrc hres t
        have hr := (hGen.rUp_bounds_renewCandGen_res hrc hres t).1
        dsimp only [noExpansionBaselineGrid] at hp
        rw [hx0, zero_mul] at hp
        linarith
      · have hp := hGen.p_bounds_renewCandGen_not_res hrc hres t
        dsimp only [noExpansionBaselineGrid] at hp
        rw [hx0, zero_mul] at hp
        linarith
  · have hgf' : g ∈ (noExpansionBaselineGrid grid).firmFixedGen := by simpa using hgf
    have hret := hGen.xRetGen_bounds hgf'
    dsimp only [noExpansionBaselineGrid] at hret
    simp only [Pi.zero_apply, zero_mul] at hret
    have hret0 : s.xRetGen g = 0 := le_antisymm hret.2 hret.1
    have hpRem := hGen.pRem_eq hgf'
    dsimp only [noExpansionBaselineGrid] at hpRem
    exact ⟨hret0, by linarith⟩

/-- Existence of an optimal Stage-1 baseline plan attaining the benchmark expenditure `qStar`. -/
theorem exists_isBaselineOptimal_noExpansionBaselineGrid [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (hcUp : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t = 0) :
    ∃ s, IsBaselineOptimal (noExpansionBaselineGrid grid) s :=
  (isWellFormedGrid_noExpansionBaselineGrid hgw).exists_isBaselineOptimal hcUp

end Stage1Baseline

/-! ### Stage 2: Full gas retirement and renewable/SDES expansion specialization -/

section Stage2Decarbonization
variable {G H : Type*} {T : ℕ}

/-- Stage-2 decarbonization parameter configuration forbidding candidate firm generator investment
(`xInvGenMax g = 0` on `grid.firmCandGen`), retiring 100% of `gasFixedGen` (`xRetGenMin = xRetGenMax
= 1`), and retaining non-gas firm generators (`xRetGenMin = xRetGenMax = 0` outside `gasFixedGen`).
-/
def gasRetirementGrid (grid : PowerGrid G H T) (gasFixedGen : Finset G) : PowerGrid G H T :=
  let _ := Classical.propDecidable
  { grid with
    xInvGenMax := fun g ↦ if g ∈ grid.firmCandGen then 0 else grid.xInvGenMax g
    xRetGenMin := fun g ↦ if g ∈ gasFixedGen then 1 else 0
    xRetGenMax := fun g ↦ if g ∈ gasFixedGen then 1 else 0 }

lemma gasRetirementGrid_def (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    gasRetirementGrid grid gasFixedGen =
      let _ := Classical.propDecidable
      { grid with
        xInvGenMax := fun g ↦ if g ∈ grid.firmCandGen then 0 else grid.xInvGenMax g
        xRetGenMin := fun g ↦ if g ∈ gasFixedGen then 1 else 0
        xRetGenMax := fun g ↦ if g ∈ gasFixedGen then 1 else 0 } := by rfl

@[simp] lemma gasRetirementGrid_candGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).candGen = grid.candGen := by rfl
@[simp] lemma gasRetirementGrid_fixedGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).fixedGen = grid.fixedGen := by rfl
@[simp] lemma gasRetirementGrid_firmGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).firmGen = grid.firmGen := by rfl
@[simp] lemma gasRetirementGrid_renewGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).renewGen = grid.renewGen := by rfl
@[simp] lemma gasRetirementGrid_resProviders (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).resProviders = grid.resProviders := by rfl
@[simp] lemma gasRetirementGrid_candSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).candSt = grid.candSt := by rfl
@[simp] lemma gasRetirementGrid_fixedSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).fixedSt = grid.fixedSt := by rfl
@[simp] lemma gasRetirementGrid_longSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).longSt = grid.longSt := by rfl
@[simp] lemma gasRetirementGrid_shortSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).shortSt = grid.shortSt := by rfl
@[simp] lemma gasRetirementGrid_longCandSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).longCandSt = grid.longCandSt := by
  ext h; simp
@[simp] lemma gasRetirementGrid_shortCandSt (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).shortCandSt = grid.shortCandSt := by
  ext h; simp
@[simp] lemma gasRetirementGrid_firmFixedGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).firmFixedGen = grid.firmFixedGen := by
  ext g; simp
@[simp] lemma gasRetirementGrid_renewFixedGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).renewFixedGen = grid.renewFixedGen := by
  ext g; simp
@[simp] lemma gasRetirementGrid_renewCandGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).renewCandGen = grid.renewCandGen := by
  ext g; simp
@[simp] lemma gasRetirementGrid_firmCandGen (grid : PowerGrid G H T) (gasFixedGen : Finset G) :
    (gasRetirementGrid grid gasFixedGen).firmCandGen = grid.firmCandGen := by
  ext g; simp
@[simp] lemma gasRetirementGrid_ldesInstalledPower (grid : PowerGrid G H T) (gasFixedGen : Finset G)
    (xStPowerPredef : H → ℝ) :
    ldesInstalledPower (gasRetirementGrid grid gasFixedGen) xStPowerPredef =
      ldesInstalledPower grid xStPowerPredef := by
  rw [ldesInstalledPower_def, ldesInstalledPower_def, gasRetirementGrid_longCandSt]
lemma gasRetirementGrid_opportunityValue (grid : PowerGrid G H T) (gasFixedGen : Finset G)
    (xStPowerPredef : H → ℝ) (c : ℝ) :
    opportunityValue (gasRetirementGrid grid gasFixedGen) xStPowerPredef c =
      opportunityValue grid xStPowerPredef c := by
  rw [opportunityValue_def, opportunityValue_def, gasRetirementGrid_longCandSt]
lemma isPredefLdesCompatible_gasRetirementGrid {grid : PowerGrid G H T}
    {gasFixedGen : Finset G} {xStPowerPredef : H → ℝ} :
    IsPredefLdesCompatible (gasRetirementGrid grid gasFixedGen) xStPowerPredef ↔
      IsPredefLdesCompatible grid xStPowerPredef := by
  rw [isPredefLdesCompatible_iff, isPredefLdesCompatible_iff, gasRetirementGrid_longCandSt]
  rfl

/-- `gasRetirementGrid` preserves `IsWellFormedGrid` for every `gasFixedGen : Finset G`. -/
theorem isWellFormedGrid_gasRetirementGrid {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (gasFixedGen : Finset G) : IsWellFormedGrid (gasRetirementGrid grid gasFixedGen) := by
  classical
  rw [isWellFormedGrid_iff]
  refine ⟨hgw.mem_candGen_iff, hgw.mem_firmGen_iff, hgw.mem_candSt_iff, hgw.mem_longSt_iff,
    fun h ↦ ⟨hgw.eta_nonneg h, hgw.eta_le_one h⟩,
    fun g t ↦ ⟨hgw.fAvailable_nonneg g t, hgw.fAvailable_le_one g t⟩,
    fun g ↦ ⟨hgw.rUpFactor_nonneg g, hgw.rUpFactor_le_one g⟩,
    fun g ↦ ⟨hgw.rdFactor_nonneg g, hgw.rdFactor_le_one g⟩,
    fun g ↦ ⟨hgw.ruFactor_nonneg g, hgw.ruFactor_le_one g⟩,
    fun _ hh ↦ hgw.duration_pos hh,
    fun _ hh ↦ hgw.vMin_le_vMax hh,
    fun _ hh ↦ hgw.vMin_le_vIniMax hh,
    fun _ hg ↦ hgw.pMax_nonneg hg,
    fun _ hh ↦ hgw.pStMax_nonneg hh,
    fun _ hh ↦ hgw.pStIni_nonneg hh,
    fun g hg ↦ by
      dsimp only [gasRetirementGrid]
      split_ifs with hfc
      · exact le_rfl
      · exact hgw.xInvGenMax_nonneg hg,
    fun g _ ↦ by
      dsimp only [gasRetirementGrid]
      split_ifs <;> exact ⟨by norm_num, le_rfl, by norm_num⟩,
    fun _ hh ↦ hgw.xStPowerMax_nonneg hh,
    fun _ hh ↦ hgw.xStEnergyMax_nonneg hh,
    hgw.cImbalance_nonneg, hgw.cShortage_nonneg⟩

/-- Every generator-feasible dispatch plan on `gasRetirementGrid grid gasFixedGen` retires 100% of
existing firm gas generators (forcing zero remaining capacity, generation, and reserve), retains
100% of non-gas existing firm generators, and installs zero candidate firm generation. -/
theorem IsGeneratorFeasible.gas_retired_and_firm_cand_zero {grid : PowerGrid G H T}
    {gasFixedGen : Finset G} {s : DispatchPlan G H T}
    (hGen : IsGeneratorFeasible (gasRetirementGrid grid gasFixedGen) s) :
    (∀ g ∈ gasFixedGen, g ∈ grid.firmFixedGen →
      s.xRetGen g = grid.pMax g ∧ s.pRem g = 0 ∧ ∀ t, s.p g t = 0 ∧ s.rUp g t = 0) ∧
    (∀ g ∈ grid.firmFixedGen, g ∉ gasFixedGen → s.xRetGen g = 0 ∧ s.pRem g = grid.pMax g) ∧
    ∀ g ∈ grid.firmCandGen, s.xInvGen g = 0 ∧ ∀ t, s.p g t = 0 ∧ s.rUp g t = 0 := by
  classical
  refine ⟨fun g hgas hgf ↦ ?_, fun g hgf hngas ↦ ?_, fun g hfc ↦ ?_⟩
  · have hgf' : g ∈ (gasRetirementGrid grid gasFixedGen).firmFixedGen := by simpa using hgf
    have hret := hGen.xRetGen_bounds hgf'
    dsimp only [gasRetirementGrid] at hret
    simp only [hgas, ↓reduceIte, one_mul] at hret
    have hretEq : s.xRetGen g = grid.pMax g := le_antisymm hret.2 hret.1
    have hpRem : s.pRem g = 0 := by
      have h := hGen.pRem_eq hgf'
      dsimp only [gasRetirementGrid] at h; linarith
    refine ⟨hretEq, hpRem, fun t ↦ ?_⟩
    have hr := hGen.rUp_bounds_firmFixedGen hgf' t
    dsimp only [gasRetirementGrid] at hr
    rw [hpRem, zero_mul] at hr
    have hr0 : s.rUp g t = 0 := le_antisymm hr.2 hr.1
    have hp := hGen.p_bounds_firmFixedGen hgf' t
    rw [hpRem, hr0, sub_zero] at hp
    exact ⟨le_antisymm hp.2 hp.1, hr0⟩
  · have hgf' : g ∈ (gasRetirementGrid grid gasFixedGen).firmFixedGen := by simpa using hgf
    have hret := hGen.xRetGen_bounds hgf'
    dsimp only [gasRetirementGrid] at hret
    simp only [hngas, ↓reduceIte, zero_mul] at hret
    have hret0 : s.xRetGen g = 0 := le_antisymm hret.2 hret.1
    have hpRem := hGen.pRem_eq hgf'
    dsimp only [gasRetirementGrid] at hpRem
    exact ⟨hret0, by linarith⟩
  · have hfc' : g ∈ (gasRetirementGrid grid gasFixedGen).firmCandGen := by simpa using hfc
    have hcand : g ∈ (gasRetirementGrid grid gasFixedGen).candGen :=
      (PowerGrid.mem_firmCandGen.mp hfc').2
    have hx := hGen.xInvGen_bounds hcand
    dsimp only [gasRetirementGrid] at hx
    simp only [hfc, ↓reduceIte] at hx
    have hx0 : s.xInvGen g = 0 := le_antisymm hx.2 hx.1
    refine ⟨hx0, fun t ↦ ?_⟩
    have hr := hGen.rUp_bounds_firmCandGen hfc' t
    dsimp only [gasRetirementGrid] at hr
    rw [hx0, zero_mul] at hr
    have hr0 : s.rUp g t = 0 := le_antisymm hr.2 hr.1
    have hp := hGen.p_bounds_firmCandGen hfc' t
    rw [hx0, hr0, sub_zero] at hp
    exact ⟨le_antisymm hp.2 hp.1, hr0⟩

/-- End-to-end sequential decarbonization solution framework:
1. Stage 1 attains an optimal no-expansion, no-retirement baseline plan `sBase` defining the
   benchmark system cost `qStar = baselineCost (noExpansionBaselineGrid grid) sBase`.
2. Stage 2 attains an optimal decarbonization opportunity plan `pDecarb` on
   `gasRetirementGrid grid gasFixedGen` retiring 100% of `gasFixedGen`.
3. Whenever Stage 2 is zero-overrun feasible at `qStar`, `pDecarb.cBC` is the exact threshold unit
   power cost below which predefined LDES capacity `xStPowerPredef` achieves full gas retirement
   without exceeding `qStar`. -/
theorem sequential_decarbonization_framework [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (hcUp : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t = 0)
    (gasFixedGen : Finset G) (hgas : gasFixedGen ⊆ grid.firmFixedGen)
    {xStPowerPredef : H → ℝ} (hCompat : IsPredefLdesCompatible grid xStPowerPredef)
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    {cOver : ℝ} (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef) :
    ∃ (sBase : DispatchPlan G H T) (pDecarb : OpportunityPlan G H T),
      IsBaselineOptimal (noExpansionBaselineGrid grid) sBase ∧
      IsOpportunityOptimal (gasRetirementGrid grid gasFixedGen) xStPowerPredef
        (baselineCost (noExpansionBaselineGrid grid) sBase) cOver pDecarb ∧
      (∀ g ∈ gasFixedGen, pDecarb.dispatch.pRem g = 0 ∧
        ∀ t, pDecarb.dispatch.p g t = 0 ∧ pDecarb.dispatch.rUp g t = 0) ∧
      (IsZeroOverrunFeasible (gasRetirementGrid grid gasFixedGen) xStPowerPredef
          (baselineCost (noExpansionBaselineGrid grid) sBase) →
        pDecarb.qOver = 0 ∧
        ∀ c : ℝ,
          (∃ s, IsBaselineFeasible (gasRetirementGrid grid gasFixedGen) s ∧
            IsLdesCapacityFixed (gasRetirementGrid grid gasFixedGen) xStPowerPredef s ∧
            opportunityValue grid xStPowerPredef c +
              baselineCost (gasRetirementGrid grid gasFixedGen) s ≤
                baselineCost (noExpansionBaselineGrid grid) sBase) ↔ c ≤ pDecarb.cBC) := by
  obtain ⟨sBase, hsBase⟩ := exists_isBaselineOptimal_noExpansionBaselineGrid hgw hcUp
  let qStar := baselineCost (noExpansionBaselineGrid grid) sBase
  have hX' : 0 < ldesInstalledPower (gasRetirementGrid grid gasFixedGen) xStPowerPredef := by
    simpa using hX
  have hcOver' :
      1 < cOver * ldesInstalledPower (gasRetirementGrid grid gasFixedGen) xStPowerPredef := by
    simpa using hcOver
  obtain ⟨pDecarb, hpDecarb⟩ :=
    (isWellFormedGrid_gasRetirementGrid hgw gasFixedGen).exists_isOpportunityOptimal
      hcUp (isPredefLdesCompatible_gasRetirementGrid.mpr hCompat) hX' hcOver'.le qStar
  have hGen :=
    (hpDecarb.isOpportunityFeasible.isBaselineFeasible.isGeneratorFeasible
      ).gas_retired_and_firm_cand_zero
  refine ⟨sBase, pDecarb, hsBase, hpDecarb,
    fun g hg ↦ ⟨(hGen.1 g hg (hgas hg)).2.1, (hGen.1 g hg (hgas hg)).2.2⟩, fun hZero ↦ ?_⟩
  refine ⟨hpDecarb.qOver_eq_zero hX' hcOver' hZero, fun c ↦ ?_⟩
  simpa only [gasRetirementGrid_opportunityValue] using
    (proposition_1_boundary_cost_iff (c := c) hX' hcOver' hZero hpDecarb)

end Stage2Decarbonization

/-! ### Comparative statics in predefined LDES power capacity -/

section ComparativeStatics
variable {G H : Type*} {T : ℕ}

/-- Dispatch plan updating candidate LDES power and energy capacities to `x₂` while preserving all
operational trajectories and non-LDES investments of `s`. -/
def expandLdesCapacityPlan (grid : PowerGrid G H T) (x₂ : H → ℝ) (s : DispatchPlan G H T) :
    DispatchPlan G H T :=
  let _ := Classical.propDecidable
  { s with
    xStPower := fun h ↦ if h ∈ grid.longCandSt then x₂ h else s.xStPower h
    xStEnergy := fun h ↦ if h ∈ grid.longCandSt then x₂ h * grid.duration h else s.xStEnergy h }

/-- Increasing predefined LDES power capacity `x₁ ≤ x₂` on `grid.longCandSt` preserves baseline
feasibility and, when `cFomStPower = 0` on `grid.longCandSt`, leaves `baselineCost` unchanged. -/
theorem isBaselineFeasible_expandLdesCapacityPlan [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {x₁ x₂ : H → ℝ} {s : DispatchPlan G H T}
    (hgw : IsWellFormedGrid grid) (hCompat₂ : IsPredefLdesCompatible grid x₂)
    (hle : ∀ h ∈ grid.longCandSt, x₁ h ≤ x₂ h)
    (hcFom : ∀ h ∈ grid.longCandSt, grid.cFomStPower h = 0)
    (hs : IsBaselineFeasible grid s) (hFix₁ : IsLdesCapacityFixed grid x₁ s) :
    IsBaselineFeasible grid (expandLdesCapacityPlan grid x₂ s) ∧
      IsLdesCapacityFixed grid x₂ (expandLdesCapacityPlan grid x₂ s) ∧
      baselineCost grid (expandLdesCapacityPlan grid x₂ s) = baselineCost grid s := by
  classical
  have hSt := hs.isStorageFeasible
  refine ⟨isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr (by
      simpa [expandLdesCapacityPlan] using isBalanceFeasible_iff.mp hs.isBalanceFeasible),
    isReserveMarginFeasible_iff.mpr (by
      simpa [expandLdesCapacityPlan] using
        isReserveMarginFeasible_iff.mp hs.isReserveMarginFeasible), ?_,
    isGeneratorFeasible_iff.mpr (by
      simpa [expandLdesCapacityPlan] using isGeneratorFeasible_iff.mp hs.isGeneratorFeasible)⟩,
    isLdesCapacityFixed_iff.mpr fun h hh ↦ by
      dsimp only [expandLdesCapacityPlan]; simp [hh],
    ?_⟩
  · refine isStorageFeasible_iff.mpr
      ⟨fun h ↦ by simpa [expandLdesCapacityPlan] using hSt.soc_zero h,
       fun h t ht ↦ by simpa [expandLdesCapacityPlan] using hSt.soc_succ h t ht,
       fun h ↦ by simpa [expandLdesCapacityPlan] using hSt.soc_cyclic h,
       fun h hh t ↦ by simpa [expandLdesCapacityPlan] using hSt.v_bounds_fixedSt hh t,
       fun h hh t ↦ ?_,
       fun h hh t ↦ by simpa [expandLdesCapacityPlan] using hSt.pStCh_bounds_fixedSt hh t,
       fun h hh t ↦ by
         simpa [expandLdesCapacityPlan] using hSt.pStDis_add_rStUp_bounds_fixedSt hh t,
       fun h hh t ↦ ?_, fun h hh t ↦ ?_,
       fun h t ↦ by simpa [expandLdesCapacityPlan] using hSt.soc_reserve_headroom h t,
       fun h hh ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ?_,
       fun h t ↦ ⟨by simpa [expandLdesCapacityPlan] using hSt.pStCh_nonneg h t,
         by simpa [expandLdesCapacityPlan] using hSt.pStDis_nonneg h t,
         by simpa [expandLdesCapacityPlan] using hSt.rStUp_nonneg h t⟩⟩
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · have hv := hSt.v_bounds_candSt hh t
        have hEn := (isLdesCapacityFixed_iff_xStEnergy_eq hgw hSt).mp hFix₁ h hlong
        have hmul := mul_le_mul_of_nonneg_right (hle h hlong) (hgw.duration_pos hh).le
        exact ⟨hv.1, by linarith⟩
      · exact hSt.v_bounds_candSt hh t
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · have hp := hSt.pStCh_bounds_candSt hh t
        have hP := isLdesCapacityFixed_iff.mp hFix₁ h hlong
        exact ⟨hp.1, by linarith [hle h hlong]⟩
      · exact hSt.pStCh_bounds_candSt hh t
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · have hp := hSt.pStDis_add_rStUp_bounds_candSt hh t
        have hP := isLdesCapacityFixed_iff.mp hFix₁ h hlong
        exact ⟨hp.1, by linarith [hle h hlong]⟩
      · exact hSt.pStDis_add_rStUp_bounds_candSt hh t
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · rfl
      · exact hSt.xStEnergy_eq_mul_duration hh
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · exact ⟨(isPredefLdesCompatible_iff.mp hCompat₂ h hlong).1,
          (isPredefLdesCompatible_iff.mp hCompat₂ h hlong).2.1⟩
      · exact hSt.xStPower_bounds hh
    · dsimp only [expandLdesCapacityPlan]
      split_ifs with hlong
      · exact ⟨mul_nonneg (isPredefLdesCompatible_iff.mp hCompat₂ h hlong).1
            (hgw.duration_pos hh).le,
          (isPredefLdesCompatible_iff.mp hCompat₂ h hlong).2.2⟩
      · exact hSt.xStEnergy_bounds hh
  · rw [baselineCost_def, baselineCost_def]
    have hshort : (∑ h ∈ grid.shortCandSt,
          (grid.cStEnergy h * (expandLdesCapacityPlan grid x₂ s).xStEnergy h +
            grid.cStPower h * (expandLdesCapacityPlan grid x₂ s).xStPower h)) =
        ∑ h ∈ grid.shortCandSt,
          (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h) :=
      Finset.sum_congr rfl fun h hh ↦ by
        have hnlong : h ∉ grid.longCandSt := fun hlong ↦
          (hgw.mem_longSt_iff h).mp (PowerGrid.mem_longCandSt.mp hlong).1
            (PowerGrid.mem_shortCandSt.mp hh).1
        dsimp only [expandLdesCapacityPlan]
        simp [hnlong]
    have hcand : (∑ h ∈ grid.candSt,
          grid.cFomStPower h * (grid.pStIni h + (expandLdesCapacityPlan grid x₂ s).xStPower h)) =
        ∑ h ∈ grid.candSt, grid.cFomStPower h * (grid.pStIni h + s.xStPower h) :=
      Finset.sum_congr rfl fun h _ ↦ by
        dsimp only [expandLdesCapacityPlan]
        split_ifs with hlong
        · rw [hcFom h hlong, zero_mul, zero_mul]
        · rfl
    dsimp only [expandLdesCapacityPlan] at hshort hcand ⊢
    rw [hshort, hcand]

/-- Monotonicity of zero-overrun viability and maximum LDES opportunity value with respect to
predefined LDES power capacity `x₁ ≤ x₂` when candidate LDES power FO&M is zero. -/
theorem opportunityValue_mono_ldesCapacity [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {x₁ x₂ : H → ℝ} {qStar cOver₁ cOver₂ : ℝ}
    {p₁ p₂ : OpportunityPlan G H T} (hgw : IsWellFormedGrid grid)
    (hCompat₂ : IsPredefLdesCompatible grid x₂) (hle : ∀ h ∈ grid.longCandSt, x₁ h ≤ x₂ h)
    (hcFom : ∀ h ∈ grid.longCandSt, grid.cFomStPower h = 0)
    (hX₁ : 0 < ldesInstalledPower grid x₁)
    (hcOver₁ : 1 < cOver₁ * ldesInstalledPower grid x₁)
    (hcOver₂ : 1 < cOver₂ * ldesInstalledPower grid x₂)
    (hZero₁ : IsZeroOverrunFeasible grid x₁ qStar)
    (hp₁ : IsOpportunityOptimal grid x₁ qStar cOver₁ p₁)
    (hp₂ : IsOpportunityOptimal grid x₂ qStar cOver₂ p₂) :
    IsZeroOverrunFeasible grid x₂ qStar ∧
      opportunityValue grid x₁ p₁.cBC ≤ opportunityValue grid x₂ p₂.cBC := by
  have hX₂ : 0 < ldesInstalledPower grid x₂ :=
    hX₁.trans_le (by
      rw [ldesInstalledPower_def, ldesInstalledPower_def]
      exact Finset.sum_le_sum hle)
  obtain ⟨s₁, hs₁, hFix₁, hcost₁⟩ :=
    (isZeroOverrunFeasible_iff_exists_baselineCost_le hX₁.le).mp hZero₁
  obtain ⟨hs₁', hFix₁', hEq₁⟩ :=
    isBaselineFeasible_expandLdesCapacityPlan hgw hCompat₂ hle hcFom hs₁ hFix₁
  have hZero₂ : IsZeroOverrunFeasible grid x₂ qStar :=
    (isZeroOverrunFeasible_iff_exists_baselineCost_le hX₂.le).mpr
      ⟨expandLdesCapacityPlan grid x₂ s₁, hs₁', hFix₁', by linarith⟩
  refine ⟨hZero₂, ?_⟩
  obtain ⟨hsOpt, hFixOpt, hEqOpt⟩ := isBaselineFeasible_expandLdesCapacityPlan hgw hCompat₂ hle
    hcFom hp₁.isOpportunityFeasible.isBaselineFeasible
    hp₁.isOpportunityFeasible.isLdesCapacityFixed
  have hmin₂ := hp₂.baselineCost_le hX₂ hcOver₂ hZero₂ hsOpt hFixOpt
  rw [hp₁.opportunityValue_eq_sub hX₁ hcOver₁ hZero₁,
    hp₂.opportunityValue_eq_sub hX₂ hcOver₂ hZero₂]
  linarith

end ComparativeStatics

end Papers.arxiv_2401_13163
