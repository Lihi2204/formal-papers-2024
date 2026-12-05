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

public import Papers.arxiv_2401_13163.Polyhedron

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Baseline Primal Feasibility, Optimal Attainment, and Reserve-Cost Sharpness

This module establishes universal primal feasibility, boundedness below, and existence of an optimal
baseline dispatch plan attaining the reference expenditure $q^*$ for the baseline capacity expansion
and dispatch linear program in Section II-A of Silva, Moreira, Heleno, and Marcato
(`arXiv:2401.13163v1`), together with a genuine-grid counterexample showing why upward reserve on
non-reserve-providing renewable generators must either have zero reserve cost or be restricted to
zero.

## Main declarations

- `Papers.arxiv_2401_13163.slackDispatchPlan`,
  `Papers.arxiv_2401_13163.IsWellFormedGrid.isBaselineFeasible_slackDispatchPlan`,
  `Papers.arxiv_2401_13163.IsWellFormedGrid.exists_isBaselineFeasible`: explicit slack-variable
  dispatch plan and universal primal feasibility of well-formed grids.
- `Papers.arxiv_2401_13163.IsWellFormedGrid.bddBelow_baselineCost`,
  `Papers.arxiv_2401_13163.IsWellFormedGrid.exists_isBaselineOptimal`: boundedness below and
  existence of an optimal baseline dispatch plan when $C^{\mathrm{up}}_{gt} = 0$ on
  $G^{\mathrm{renew}} \setminus G^{\mathrm{res,providers}}$.
- `Papers.arxiv_2401_13163.IsWellFormedGrid.exists_isBaselineOptimal_zeroNonProviderReserve`:
  optimal attainment over `{s | IsBaselineFeasible grid s ∧ IsZeroNonProviderReserve grid s}` for
  arbitrary reserve cost parameters.
- `Papers.arxiv_2401_13163.unconstrainedReserveGrid`,
  `Papers.arxiv_2401_13163.isWellFormedGrid_unconstrainedReserveGrid`,
  `Papers.arxiv_2401_13163.not_bddBelow_baselineCost_unconstrainedReserveGrid`,
  `Papers.arxiv_2401_13163.not_exists_isBaselineOptimal_unconstrainedReserveGrid`: well-formed
  power grid counterexample demonstrating unboundedness below when a non-reserve-providing renewable
  unit has positive `cUp`.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-A, `\eqref{BaselineModel_v1_1}`–
  `\eqref{BaselineModel_v1_36}`: primal feasibility, boundedness below, and attainment of the
  benchmark expenditure $q^*$.

## Formalization Notes

- In `\eqref{BaselineModel_v1_1}`, $\sum_{g \in G} C^{\mathrm{up}}_{gt} r^{\mathrm{up}}_{gt}$
  ranges over all $g \in G$, whereas `\eqref{BaselineModel_v1_23}`–`\eqref{BaselineModel_v1_24}` and
  `\eqref{BaselineModel_v1_28}`–`\eqref{BaselineModel_v1_29}` constrain $r^{\mathrm{up}}_{gt}$ only
  for $g \in G^{\mathrm{firm}} \cup (G^{\mathrm{renew}} \cap G^{\mathrm{res,providers}})`.
  `not_exists_isBaselineOptimal_unconstrainedReserveGrid` proves that without either
  $C^{\mathrm{up}}_{gt} = 0$ on $G^{\mathrm{renew}} \setminus G^{\mathrm{res,providers}}$ or
  `IsZeroNonProviderReserve`, no optimal baseline plan exists on a well-formed grid; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2401_13163

/-! ### Universal primal feasibility of well-formed grids -/

section SlackFeasibility
variable {G H : Type*} {T : ℕ}

/-- Explicit slack-variable dispatch plan setting all generation, reserve, storage power, and new
investments to zero, keeping storage at `vMin`, retiring existing firm generators at minimum rate
`xRetGenMin g * pMax g`, and absorbing demand and reserve requirements into `deltaNeg`, `deltaPos`,
and `deltaUpShort`. -/
def slackDispatchPlan (grid : PowerGrid G H T) : DispatchPlan G H T where
  deltaNeg t := max (grid.demand t) 0
  deltaPos t := max (-grid.demand t) 0
  deltaUpShort t := max (grid.rUpMin t) 0
  p := 0
  rUp := 0
  pStCh := 0
  pStDis := 0
  rStUp := 0
  v h _ := grid.vMin h
  vIni h := grid.vMin h
  pRem g := (1 - grid.xRetGenMin g) * grid.pMax g
  xInvGen := 0
  xRetGen g := grid.xRetGenMin g * grid.pMax g
  xStEnergy := 0
  xStPower := 0

@[simp] lemma slackDispatchPlan_deltaNeg (grid : PowerGrid G H T) (t : Fin T) :
    (slackDispatchPlan grid).deltaNeg t = max (grid.demand t) 0 := by rfl
@[simp] lemma slackDispatchPlan_deltaPos (grid : PowerGrid G H T) (t : Fin T) :
    (slackDispatchPlan grid).deltaPos t = max (-grid.demand t) 0 := by rfl
@[simp] lemma slackDispatchPlan_deltaUpShort (grid : PowerGrid G H T) (t : Fin T) :
    (slackDispatchPlan grid).deltaUpShort t = max (grid.rUpMin t) 0 := by rfl
@[simp] lemma slackDispatchPlan_p (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).p = 0 := by rfl
@[simp] lemma slackDispatchPlan_rUp (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).rUp = 0 := by rfl
@[simp] lemma slackDispatchPlan_pStCh (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).pStCh = 0 := by rfl
@[simp] lemma slackDispatchPlan_pStDis (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).pStDis = 0 := by rfl
@[simp] lemma slackDispatchPlan_rStUp (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).rStUp = 0 := by rfl
@[simp] lemma slackDispatchPlan_v (grid : PowerGrid G H T) (h : H) (t : Fin T) :
    (slackDispatchPlan grid).v h t = grid.vMin h := by rfl
@[simp] lemma slackDispatchPlan_vIni (grid : PowerGrid G H T) (h : H) :
    (slackDispatchPlan grid).vIni h = grid.vMin h := by rfl
@[simp] lemma slackDispatchPlan_pRem (grid : PowerGrid G H T) (g : G) :
    (slackDispatchPlan grid).pRem g = (1 - grid.xRetGenMin g) * grid.pMax g := by rfl
@[simp] lemma slackDispatchPlan_xInvGen (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).xInvGen = 0 := by rfl
@[simp] lemma slackDispatchPlan_xRetGen (grid : PowerGrid G H T) (g : G) :
    (slackDispatchPlan grid).xRetGen g = grid.xRetGenMin g * grid.pMax g := by rfl
@[simp] lemma slackDispatchPlan_xStEnergy (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).xStEnergy = 0 := by rfl
@[simp] lemma slackDispatchPlan_xStPower (grid : PowerGrid G H T) :
    (slackDispatchPlan grid).xStPower = 0 := by rfl

/-- `slackDispatchPlan grid` satisfies `IsZeroNonProviderReserve`. -/
theorem isZeroNonProviderReserve_slackDispatchPlan (grid : PowerGrid G H T) :
    IsZeroNonProviderReserve grid (slackDispatchPlan grid) := by
  simp [isZeroNonProviderReserve_iff]

/-- `slackDispatchPlan grid` is baseline-feasible for every well-formed grid. -/
theorem IsWellFormedGrid.isBaselineFeasible_slackDispatchPlan [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) :
    IsBaselineFeasible grid (slackDispatchPlan grid) := by
  refine isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr ⟨fun t ↦ ?_,
    fun t ↦ ⟨le_max_right _ _, le_max_right _ _⟩⟩,
    isReserveMarginFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ le_max_right _ _⟩,
    isStorageFeasible_iff.mpr ⟨fun h ↦ by simp,
      fun h t _ ↦ by simp, fun h ↦ by simp,
      fun h hh t ↦ ⟨by simp, by simpa using hg.vMin_le_vMax hh⟩,
      fun h hh t ↦ ⟨by simp, by simpa using hg.vMin_le_vIniMax hh⟩,
      fun h hh t ↦ ⟨by simp, by simpa using hg.pStMax_nonneg hh⟩,
      fun h hh t ↦ by simpa using hg.pStMax_nonneg hh,
      fun h hh t ↦ ⟨by simp, by simpa using hg.pStIni_nonneg hh⟩,
      fun h hh t ↦ by simpa using hg.pStIni_nonneg hh,
      fun h t ↦ by simp,
      fun h _ ↦ by simp,
      fun h hh ↦ ⟨by simp, by simpa using hg.xStPowerMax_nonneg hh⟩,
      fun h hh ↦ ⟨by simp, by simpa using hg.xStEnergyMax_nonneg hh⟩,
      fun h t ↦ by simp⟩, ?_⟩
  · simp only [slackDispatchPlan_p, slackDispatchPlan_pStCh, slackDispatchPlan_pStDis,
      slackDispatchPlan_deltaNeg, slackDispatchPlan_deltaPos, Pi.zero_apply, Finset.sum_const_zero,
      sub_zero, add_zero]
    rcases le_total 0 (grid.demand t) with hd | hd
    · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)]; ring
    · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd)]; ring
  · simp only [slackDispatchPlan_deltaUpShort, slackDispatchPlan_rUp, slackDispatchPlan_rStUp,
      Pi.zero_apply, Finset.sum_const_zero, add_zero]
    linarith [le_max_left (grid.rUpMin t) 0]
  · have hpRem : ∀ {g}, g ∈ grid.firmFixedGen → 0 ≤ (1 - grid.xRetGenMin g) * grid.pMax g :=
      fun hgf ↦ mul_nonneg
        (sub_nonneg.mpr ((hg.xRetGenMin_le_xRetGenMax hgf).trans (hg.xRetGenMax_le_one hgf)))
        (hg.pMax_nonneg (PowerGrid.mem_firmFixedGen.mp hgf).2)
    exact isGeneratorFeasible_iff.mpr
      ⟨fun g hgf _ ↦ ⟨by simp, by simpa using hpRem hgf⟩,
      fun g hgr _ t ↦ ⟨by simp, by
        simpa using mul_nonneg (hg.pMax_nonneg (PowerGrid.mem_renewFixedGen.mp hgr).2)
          (hg.fAvailable_nonneg g t)⟩,
      fun g hgr _ t ↦ ⟨by simp, by
        simpa using mul_nonneg (hg.pMax_nonneg (PowerGrid.mem_renewFixedGen.mp hgr).2)
          (hg.fAvailable_nonneg g t)⟩,
      fun g hgf _ ↦ ⟨by simp, by simpa using mul_nonneg (hpRem hgf) (hg.rUpFactor_nonneg g)⟩,
      fun g hgr _ t ↦ ⟨by simp, by
        simpa using mul_nonneg
          (mul_nonneg (hg.pMax_nonneg (PowerGrid.mem_renewFixedGen.mp hgr).2)
            (hg.fAvailable_nonneg g t)) (hg.rUpFactor_nonneg g)⟩,
      fun _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp,
      fun _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp,
      fun g hgc ↦ ⟨by simp, by simpa using hg.xInvGenMax_nonneg hgc⟩,
      fun g hgf _ _ ↦ by simpa using mul_nonneg (hg.ruFactor_nonneg g) (hpRem hgf),
      fun g hgf _ _ ↦ by simpa using mul_nonneg (hg.rdFactor_nonneg g) (hpRem hgf),
      fun _ _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp,
      fun g _ ↦ by simp; ring,
      fun g hgf ↦ ⟨by simp, by
        simpa using mul_le_mul_of_nonneg_right (hg.xRetGenMin_le_xRetGenMax hgf)
          (hg.pMax_nonneg (PowerGrid.mem_firmFixedGen.mp hgf).2)⟩⟩

/-- Every well-formed grid admits a baseline-feasible dispatch plan. -/
theorem IsWellFormedGrid.exists_isBaselineFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) :
    ∃ s, IsBaselineFeasible grid s :=
  ⟨slackDispatchPlan grid, hg.isBaselineFeasible_slackDispatchPlan⟩

end SlackFeasibility

/-! ### Boundedness below and existence of a baseline optimal dispatch plan -/

section Attainment
variable {G H : Type*} {T : ℕ}

/-- Generator capacity upper bound selecting `xInvGenMax g` on candidate units and `pMax g` on
existing units. -/
def genCapBound (grid : PowerGrid G H T) (g : G) : ℝ :=
  let _ := Classical.propDecidable
  if g ∈ grid.candGen then grid.xInvGenMax g else grid.pMax g

/-- Nonnegativity of `genCapBound grid g` on a well-formed grid. -/
theorem IsWellFormedGrid.genCapBound_nonneg {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (g : G) : 0 ≤ genCapBound grid g := by
  classical
  dsimp only [genCapBound]
  split_ifs with hcand
  · exact hgw.xInvGenMax_nonneg hcand
  · exact hgw.pMax_nonneg (by simpa [hgw.mem_candGen_iff g] using hcand)

/-- Every generator-feasible dispatch plan has `0 ≤ s.p g t ≤ genCapBound grid g`. -/
theorem IsWellFormedGrid.p_nonneg_and_le_genCapBound {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hgw : IsWellFormedGrid grid) (hGen : IsGeneratorFeasible grid s)
    (g : G) (t : Fin T) : 0 ≤ s.p g t ∧ s.p g t ≤ genCapBound grid g := by
  classical
  dsimp only [genCapBound]
  split_ifs with hcand
  · have hx := hGen.xInvGen_bounds hcand
    by_cases hfirm : g ∈ grid.firmGen
    · have hfc := PowerGrid.mem_firmCandGen.mpr ⟨hfirm, hcand⟩
      have hp := hGen.p_bounds_firmCandGen hfc t
      have hr := (hGen.rUp_bounds_firmCandGen hfc t).1
      exact ⟨hp.1, by linarith⟩
    · have hren : g ∈ grid.renewGen := by simpa [hgw.mem_firmGen_iff g] using hfirm
      have hrc := PowerGrid.mem_renewCandGen.mpr ⟨hren, hcand⟩
      have hfav : s.xInvGen g * grid.fAvailable g t ≤ grid.xInvGenMax g :=
        (mul_le_mul_of_nonneg_left (hgw.fAvailable_le_one g t) hx.1).trans
          ((mul_one _).trans_le hx.2)
      by_cases hres : g ∈ grid.resProviders
      · have hp := hGen.p_bounds_renewCandGen_res hrc hres t
        have hr := (hGen.rUp_bounds_renewCandGen_res hrc hres t).1
        exact ⟨hp.1, by linarith⟩
      · have hp := hGen.p_bounds_renewCandGen_not_res hrc hres t
        exact ⟨hp.1, by linarith⟩
  · have hfix : g ∈ grid.fixedGen := by simpa [hgw.mem_candGen_iff g] using hcand
    have hpMax0 := hgw.pMax_nonneg hfix
    by_cases hfirm : g ∈ grid.firmGen
    · have hff := PowerGrid.mem_firmFixedGen.mpr ⟨hfirm, hfix⟩
      have hp := hGen.p_bounds_firmFixedGen hff t
      have hr := (hGen.rUp_bounds_firmFixedGen hff t).1
      have hpRem := hGen.pRem_eq hff
      have hxRet : 0 ≤ s.xRetGen g :=
        (mul_nonneg (hgw.xRetGenMin_nonneg hff) hpMax0).trans (hGen.xRetGen_bounds hff).1
      exact ⟨hp.1, by linarith⟩
    · have hren : g ∈ grid.renewGen := by simpa [hgw.mem_firmGen_iff g] using hfirm
      have hrf := PowerGrid.mem_renewFixedGen.mpr ⟨hren, hfix⟩
      have hfav : grid.pMax g * grid.fAvailable g t ≤ grid.pMax g :=
        (mul_le_mul_of_nonneg_left (hgw.fAvailable_le_one g t) hpMax0).trans (mul_one _).le
      by_cases hres : g ∈ grid.resProviders
      · have hp := hGen.p_bounds_renewFixedGen_res hrf hres t
        have hr := (hGen.rUp_bounds_renewFixedGen_res hrf hres t).1
        exact ⟨hp.1, by linarith⟩
      · have hp := hGen.p_bounds_renewFixedGen_not_res hrf hres t
        exact ⟨hp.1, by linarith⟩

private lemma mul_bounded_ge_neg_abs {c x U : ℝ} (hx0 : 0 ≤ x) (hxU : x ≤ U) :
    -|c| * U ≤ c * x := by
  have h1 := mul_le_mul_of_nonneg_right (neg_abs_le c) hx0
  have h2 := mul_le_mul_of_nonneg_left hxU (abs_nonneg c)
  linarith

private lemma cUp_mul_rUp_ge_neg_abs {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hgw : IsWellFormedGrid grid) (hGen : IsGeneratorFeasible grid s)
    (hnonprov : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t * s.rUp g t = 0)
    (g : G) (t : Fin T) :
    -|grid.cUp g t| * genCapBound grid g ≤ grid.cUp g t * s.rUp g t := by
  classical
  dsimp only [genCapBound]
  split_ifs with hcand
  · have hx := hGen.xInvGen_bounds hcand
    by_cases hfirm : g ∈ grid.firmGen
    · have hfc := PowerGrid.mem_firmCandGen.mpr ⟨hfirm, hcand⟩
      have hr := hGen.rUp_bounds_firmCandGen hfc t
      have hU : s.xInvGen g * grid.rUpFactor g ≤ grid.xInvGenMax g :=
        (mul_le_mul_of_nonneg_left (hgw.rUpFactor_le_one g) hx.1).trans ((mul_one _).trans_le hx.2)
      exact mul_bounded_ge_neg_abs hr.1 (hr.2.trans hU)
    · have hren : g ∈ grid.renewGen := by simpa [hgw.mem_firmGen_iff g] using hfirm
      by_cases hres : g ∈ grid.resProviders
      · have hrc := PowerGrid.mem_renewCandGen.mpr ⟨hren, hcand⟩
        have hr := hGen.rUp_bounds_renewCandGen_res hrc hres t
        have hfav : s.xInvGen g * grid.fAvailable g t ≤ grid.xInvGenMax g :=
          (mul_le_mul_of_nonneg_left (hgw.fAvailable_le_one g t) hx.1).trans
            ((mul_one _).trans_le hx.2)
        have hU : s.xInvGen g * grid.fAvailable g t * grid.rUpFactor g ≤ grid.xInvGenMax g :=
          (mul_le_mul_of_nonneg_left (hgw.rUpFactor_le_one g)
            (mul_nonneg hx.1 (hgw.fAvailable_nonneg g t))).trans ((mul_one _).trans_le hfav)
        exact mul_bounded_ge_neg_abs hr.1 (hr.2.trans hU)
      · rw [hnonprov g hren hres t]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
          (hgw.xInvGenMax_nonneg hcand)
  · have hfix : g ∈ grid.fixedGen := by simpa [hgw.mem_candGen_iff g] using hcand
    have hpMax0 := hgw.pMax_nonneg hfix
    by_cases hfirm : g ∈ grid.firmGen
    · have hff := PowerGrid.mem_firmFixedGen.mpr ⟨hfirm, hfix⟩
      have hr := hGen.rUp_bounds_firmFixedGen hff t
      have hpRem0 : 0 ≤ s.pRem g := by
        rw [hGen.pRem_eq hff]
        have hxRet := (hGen.xRetGen_bounds hff).2
        have h1 : grid.xRetGenMax g * grid.pMax g ≤ 1 * grid.pMax g :=
          mul_le_mul_of_nonneg_right (hgw.xRetGenMax_le_one hff) hpMax0
        linarith
      have hpRem_le : s.pRem g ≤ grid.pMax g := by
        rw [hGen.pRem_eq hff]
        have hxRet : 0 ≤ s.xRetGen g :=
          (mul_nonneg (hgw.xRetGenMin_nonneg hff) hpMax0).trans (hGen.xRetGen_bounds hff).1
        linarith
      have hU : s.pRem g * grid.rUpFactor g ≤ grid.pMax g :=
        (mul_le_mul_of_nonneg_left (hgw.rUpFactor_le_one g) hpRem0).trans
          ((mul_one _).trans_le hpRem_le)
      exact mul_bounded_ge_neg_abs hr.1 (hr.2.trans hU)
    · have hren : g ∈ grid.renewGen := by simpa [hgw.mem_firmGen_iff g] using hfirm
      by_cases hres : g ∈ grid.resProviders
      · have hrf := PowerGrid.mem_renewFixedGen.mpr ⟨hren, hfix⟩
        have hr := hGen.rUp_bounds_renewFixedGen_res hrf hres t
        have hfav : grid.pMax g * grid.fAvailable g t ≤ grid.pMax g :=
          (mul_le_mul_of_nonneg_left (hgw.fAvailable_le_one g t) hpMax0).trans (mul_one _).le
        have hU : grid.pMax g * grid.fAvailable g t * grid.rUpFactor g ≤ grid.pMax g :=
          (mul_le_mul_of_nonneg_left (hgw.rUpFactor_le_one g)
            (mul_nonneg hpMax0 (hgw.fAvailable_nonneg g t))).trans ((mul_one _).trans_le hfav)
        exact mul_bounded_ge_neg_abs hr.1 (hr.2.trans hU)
      · rw [hnonprov g hren hres t]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hpMax0

/-- Explicit lower bound for `baselineCost grid s` on any baseline-feasible dispatch plan `s` whose
non-reserve-providing renewable units satisfy `cUp g t * s.rUp g t = 0`. -/
def baselineCostLowerBound [Fintype G] (grid : PowerGrid G H T) : ℝ :=
  (∑ g ∈ grid.candGen, -|grid.cInvGen g| * grid.xInvGenMax g) +
    (∑ h ∈ grid.shortCandSt,
      (-|grid.cStEnergy h| * grid.xStEnergyMax h + -|grid.cStPower h| * grid.xStPowerMax h)) +
    (∑ t : Fin T, ∑ g : G,
      (-|grid.cGen g t| * genCapBound grid g + -|grid.cUp g t| * genCapBound grid g)) +
    (∑ g ∈ grid.firmFixedGen, -|grid.cFomGen g| * grid.pMax g) +
    (∑ g ∈ grid.candGen, -|grid.cFomGen g| * grid.xInvGenMax g) +
    (∑ h ∈ grid.candSt, -|grid.cFomStPower h| * grid.xStPowerMax h) + fixedFomCost grid

/-- Pointwise lower bound `baselineCostLowerBound grid ≤ baselineCost grid s` for any
baseline-feasible dispatch plan `s` with `cUp g t * s.rUp g t = 0` on non-provider renewables. -/
theorem IsWellFormedGrid.baselineCostLowerBound_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid) {s : DispatchPlan G H T}
    (hs : IsBaselineFeasible grid s)
    (hnonprov : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t * s.rUp g t = 0) :
    baselineCostLowerBound grid ≤ baselineCost grid s := by
  have hBal := hs.isBalanceFeasible; have hRes := hs.isReserveMarginFeasible
  have hSt := hs.isStorageFeasible; have hGen := hs.isGeneratorFeasible
  have h1 : (∑ g ∈ grid.candGen, -|grid.cInvGen g| * grid.xInvGenMax g) ≤
      ∑ g ∈ grid.candGen, grid.cInvGen g * s.xInvGen g :=
    Finset.sum_le_sum fun g hg ↦
      mul_bounded_ge_neg_abs (hGen.xInvGen_bounds hg).1 (hGen.xInvGen_bounds hg).2
  have h2 : (∑ h ∈ grid.shortCandSt,
        (-|grid.cStEnergy h| * grid.xStEnergyMax h + -|grid.cStPower h| * grid.xStPowerMax h)) ≤
      ∑ h ∈ grid.shortCandSt, (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h) :=
    Finset.sum_le_sum fun h hh ↦ by
      have hh' := (PowerGrid.mem_shortCandSt.mp hh).2
      exact add_le_add
        (mul_bounded_ge_neg_abs (hSt.xStEnergy_bounds hh').1 (hSt.xStEnergy_bounds hh').2)
        (mul_bounded_ge_neg_abs (hSt.xStPower_bounds hh').1 (hSt.xStPower_bounds hh').2)
  have h3 : (∑ t : Fin T, ∑ g : G,
        (-|grid.cGen g t| * genCapBound grid g + -|grid.cUp g t| * genCapBound grid g)) ≤
      ∑ t : Fin T, ((∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t)) +
        grid.cImbalance * (s.deltaNeg t + s.deltaPos t) + grid.cShortage * s.deltaUpShort t) :=
    Finset.sum_le_sum fun t _ ↦ by
      have hgsum : (∑ g : G, (-|grid.cGen g t| * genCapBound grid g +
            -|grid.cUp g t| * genCapBound grid g)) ≤
          ∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t) :=
        Finset.sum_le_sum fun g _ ↦ by
          obtain ⟨hp0, hpU⟩ := hgw.p_nonneg_and_le_genCapBound hGen g t
          exact add_le_add (mul_bounded_ge_neg_abs hp0 hpU)
            (cUp_mul_rUp_ge_neg_abs hgw hGen hnonprov g t)
      have himb : 0 ≤ grid.cImbalance * (s.deltaNeg t + s.deltaPos t) := mul_nonneg
        hgw.cImbalance_nonneg (add_nonneg (hBal.deltaNeg_nonneg t) (hBal.deltaPos_nonneg t))
      have hsh : 0 ≤ grid.cShortage * s.deltaUpShort t :=
        mul_nonneg hgw.cShortage_nonneg (hRes.deltaUpShort_nonneg t)
      linarith
  have h4 : (∑ g ∈ grid.firmFixedGen, -|grid.cFomGen g| * grid.pMax g) ≤
      ∑ g ∈ grid.firmFixedGen, grid.cFomGen g * s.pRem g :=
    Finset.sum_le_sum fun g hg ↦ by
      have hpMax0 := hgw.pMax_nonneg (PowerGrid.mem_firmFixedGen.mp hg).2
      have hxRet := hGen.xRetGen_bounds hg
      have hpRem0 : 0 ≤ s.pRem g := by
        rw [hGen.pRem_eq hg]
        have h : grid.xRetGenMax g * grid.pMax g ≤ 1 * grid.pMax g :=
          mul_le_mul_of_nonneg_right (hgw.xRetGenMax_le_one hg) hpMax0
        linarith
      have hpRemU : s.pRem g ≤ grid.pMax g := by
        rw [hGen.pRem_eq hg]
        have h : 0 ≤ s.xRetGen g := (mul_nonneg (hgw.xRetGenMin_nonneg hg) hpMax0).trans hxRet.1
        linarith
      exact mul_bounded_ge_neg_abs hpRem0 hpRemU
  have h5 : (∑ g ∈ grid.candGen, -|grid.cFomGen g| * grid.xInvGenMax g) ≤
      ∑ g ∈ grid.candGen, grid.cFomGen g * s.xInvGen g :=
    Finset.sum_le_sum fun g hg ↦
      mul_bounded_ge_neg_abs (hGen.xInvGen_bounds hg).1 (hGen.xInvGen_bounds hg).2
  have h6 : (∑ h ∈ grid.candSt, -|grid.cFomStPower h| * grid.xStPowerMax h) ≤
      ∑ h ∈ grid.candSt, grid.cFomStPower h * s.xStPower h :=
    Finset.sum_le_sum fun h hh ↦
      mul_bounded_ge_neg_abs (hSt.xStPower_bounds hh).1 (hSt.xStPower_bounds hh).2
  dsimp only [baselineCostLowerBound]
  rw [baselineCost_eq_variableCostLM_add_fixedFomCost, variableCostLM_apply]
  linarith

/-- For every well-formed grid whose non-reserve-providing renewable generators have zero upward
reserve cost `cUp`, the image of `baselineFeasibleSet grid` under `baselineCost grid` is bounded
below. -/
theorem IsWellFormedGrid.bddBelow_baselineCost [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (hcUp : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t = 0) :
    BddBelow (baselineCost grid '' baselineFeasibleSet grid) := by
  refine ⟨baselineCostLowerBound grid, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hgw.baselineCostLowerBound_le (mem_baselineFeasibleSet_iff.mp hs)
    fun g hren hres t ↦ by rw [hcUp g hren hres t, zero_mul]

/-- For every well-formed grid whose non-reserve-providing renewable generators have zero upward
reserve cost `cUp`, the baseline capacity expansion and dispatch LP admits an optimal solution. -/
theorem IsWellFormedGrid.exists_isBaselineOptimal [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid)
    (hcUp : ∀ g ∈ grid.renewGen, g ∉ grid.resProviders → ∀ t, grid.cUp g t = 0) :
    ∃ s, IsBaselineOptimal grid s := by
  classical
  let cLin : PlanCoord G H T → ℝ := fun coord ↦
    variableCostLM grid (DispatchPlan.equivPi.symm (Pi.single coord 1))
  have hcost : ∀ s : DispatchPlan G H T,
      variableCostLM grid s = cLin ⬝ᵥ DispatchPlan.equivPi s := fun s ↦ by
    let f : (PlanCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
      (variableCostLM grid).comp DispatchPlan.equivPi.symm.toLinearMap
    have hf := linearMap_apply_eq_dotProduct f (DispatchPlan.equivPi s)
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using hf
  have hfeas : ∃ z : PlanCoord G H T → ℝ, baselineMatrix grid *ᵥ z ≤ baselineRhs grid := by
    obtain ⟨s₀, hs₀⟩ := hgw.exists_isBaselineFeasible
    exact ⟨DispatchPlan.equivPi s₀, (isBaselineFeasible_iff_mulVec_le grid s₀).mp hs₀⟩
  obtain ⟨δ, hδ⟩ := hgw.bddBelow_baselineCost hcUp
  have hbdd : BddBelow ((cLin ⬝ᵥ ·) ''
      {z : PlanCoord G H T → ℝ | baselineMatrix grid *ᵥ z ≤ baselineRhs grid}) := by
    refine ⟨δ - fixedFomCost grid, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    let s := DispatchPlan.equivPi.symm z
    have hs : IsBaselineFeasible grid s := (isBaselineFeasible_iff_mulVec_le grid s).mpr (by
      simpa [s] using hz)
    have hlow := hδ ⟨s, mem_baselineFeasibleSet_iff.mpr hs, rfl⟩
    rw [baselineCost_eq_variableCostLM_add_fixedFomCost, hcost] at hlow
    have hEq : (DispatchPlan.equivPi s : PlanCoord G H T → ℝ) = z := by simp [s]
    rw [hEq] at hlow; linarith
  obtain ⟨zOpt, hzOpt, hmin⟩ :=
    exists_min_of_polyhedron_bddBelow (baselineMatrix grid) (baselineRhs grid) cLin hfeas hbdd
  let sOpt := DispatchPlan.equivPi.symm zOpt
  have hsOpt : IsBaselineFeasible grid sOpt :=
    (isBaselineFeasible_iff_mulVec_le grid sOpt).mpr (by simpa [sOpt] using hzOpt)
  refine ⟨sOpt, isBaselineOptimal_iff.mpr ⟨hsOpt, fun s' hs' ↦ ?_⟩⟩
  have hle := hmin (DispatchPlan.equivPi s') ((isBaselineFeasible_iff_mulVec_le grid s').mp hs')
  rw [baselineCost_eq_variableCostLM_add_fixedFomCost,
    baselineCost_eq_variableCostLM_add_fixedFomCost, hcost, hcost]
  have hEq : (DispatchPlan.equivPi sOpt : PlanCoord G H T → ℝ) = zOpt := by simp [sOpt]
  linarith [hEq ▸ hle]

/-- Under `IsZeroNonProviderReserve`, every well-formed grid admits an optimal baseline dispatch
plan regardless of `cUp` values outside `grid.resProviders`. -/
theorem IsWellFormedGrid.exists_isBaselineOptimal_zeroNonProviderReserve
    [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T} (hgw : IsWellFormedGrid grid) :
    ∃ s, IsBaselineFeasible grid s ∧ IsZeroNonProviderReserve grid s ∧
      ∀ s', IsBaselineFeasible grid s' → IsZeroNonProviderReserve grid s' →
        baselineCost grid s ≤ baselineCost grid s' := by
  classical
  let RowZ := BaselineRow G H T ⊕ (Fin 2 × G × Fin T)
  let AZ : Matrix RowZ (PlanCoord G H T) ℝ := Matrix.of fun r c ↦ match r with
    | .inl r₀ => baselineMatrix grid r₀ c
    | .inr (i, g, t) =>
        if g ∉ grid.resProviders then
          let s1 := DispatchPlan.equivPi.symm (Pi.single c 1)
          if i.val = 0 then s1.rUp g t else -s1.rUp g t
        else 0
  let bZ : RowZ → ℝ := Sum.elim (baselineRhs grid) 0
  have hAZ_iff : ∀ s : DispatchPlan G H T,
      AZ *ᵥ DispatchPlan.equivPi s ≤ bZ ↔
        IsBaselineFeasible grid s ∧ IsZeroNonProviderReserve grid s := fun s ↦ by
    have hmul_inr : ∀ (i : Fin 2) (g : G) (t : Fin T),
        (AZ *ᵥ DispatchPlan.equivPi s) (.inr (i, g, t)) =
          if g ∉ grid.resProviders then (if i.val = 0 then s.rUp g t else -s.rUp g t) else 0 := by
      intro i g t
      let f : (PlanCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦
            if g ∉ grid.resProviders then
              if i.val = 0 then z (.inr (.inl (1, g, t))) else -z (.inr (.inl (1, g, t)))
            else 0
          map_add' := fun z₁ z₂ ↦ by split_ifs <;> simp; ring
          map_smul' := fun a z ↦ by split_ifs <;> simp }
      have hf := linearMap_apply_eq_dotProduct f (DispatchPlan.equivPi s)
      have hrow : (fun c ↦ f (Pi.single c 1)) = fun c ↦ AZ (.inr (i, g, t)) c := by
        funext c; dsimp only [f, AZ, Matrix.of_apply]
        split_ifs with hres hi <;>
          simp [← DispatchPlan.equivPi_rUp]
      change (fun c ↦ AZ (.inr (i, g, t)) c) ⬝ᵥ DispatchPlan.equivPi s = _
      rw [← hrow, ← hf]; dsimp only [f]; simp
    constructor
    · intro hle
      refine ⟨(isBaselineFeasible_iff_mulVec_le grid s).mpr fun r₀ ↦ hle (.inl r₀),
        isZeroNonProviderReserve_iff.mpr fun g hres t ↦ ?_⟩
      have h0 := hle (.inr (0, g, t)); have h1 := hle (.inr (1, g, t))
      rw [hmul_inr] at h0 h1; simp [bZ, hres] at h0 h1; linarith
    · rintro ⟨hs, hz⟩ (r₀ | ⟨i, g, t⟩)
      · exact (isBaselineFeasible_iff_mulVec_le grid s).mp hs r₀
      · rw [hmul_inr]; simp only [bZ, Sum.elim_inr, Pi.zero_apply]
        by_cases hres : g ∈ grid.resProviders
        · simp [hres]
        · simp [hres, (isZeroNonProviderReserve_iff.mp hz) g hres t]
  let cLin : PlanCoord G H T → ℝ := fun coord ↦
    variableCostLM grid (DispatchPlan.equivPi.symm (Pi.single coord 1))
  have hcost : ∀ s : DispatchPlan G H T,
      variableCostLM grid s = cLin ⬝ᵥ DispatchPlan.equivPi s := fun s ↦ by
    let f : (PlanCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
      (variableCostLM grid).comp DispatchPlan.equivPi.symm.toLinearMap
    have hf := linearMap_apply_eq_dotProduct f (DispatchPlan.equivPi s)
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using hf
  have hfeas : ∃ z : PlanCoord G H T → ℝ, AZ *ᵥ z ≤ bZ :=
    ⟨DispatchPlan.equivPi (slackDispatchPlan grid), (hAZ_iff (slackDispatchPlan grid)).mpr
      ⟨hgw.isBaselineFeasible_slackDispatchPlan, isZeroNonProviderReserve_slackDispatchPlan grid⟩⟩
  have hbdd : BddBelow ((cLin ⬝ᵥ ·) '' {z : PlanCoord G H T → ℝ | AZ *ᵥ z ≤ bZ}) := by
    refine ⟨baselineCostLowerBound grid - fixedFomCost grid, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    let s := DispatchPlan.equivPi.symm z
    have hEq : (DispatchPlan.equivPi s : PlanCoord G H T → ℝ) = z := by simp [s]
    obtain ⟨hs, hz0⟩ := (hAZ_iff s).mp (by simpa [hEq] using hz)
    have hlow := hgw.baselineCostLowerBound_le hs fun g _ hres t ↦ by
      rw [(isZeroNonProviderReserve_iff.mp hz0) g hres t, mul_zero]
    rw [baselineCost_eq_variableCostLM_add_fixedFomCost, hcost, hEq] at hlow; linarith
  obtain ⟨zOpt, hzOpt, hmin⟩ := exists_min_of_polyhedron_bddBelow AZ bZ cLin hfeas hbdd
  let sOpt := DispatchPlan.equivPi.symm zOpt
  have hEq : (DispatchPlan.equivPi sOpt : PlanCoord G H T → ℝ) = zOpt := by simp [sOpt]
  obtain ⟨hsOpt, hzOpt0⟩ := (hAZ_iff sOpt).mp (by simpa [hEq] using hzOpt)
  refine ⟨sOpt, hsOpt, hzOpt0, fun s' hs' hz' ↦ ?_⟩
  have hle := hmin (DispatchPlan.equivPi s') ((hAZ_iff s').mpr ⟨hs', hz'⟩)
  rw [baselineCost_eq_variableCostLM_add_fixedFomCost,
    baselineCost_eq_variableCostLM_add_fixedFomCost, hcost, hcost]
  linarith [hEq ▸ hle]

end Attainment

/-! ### Genuine-carrier counterexample for unconstrained non-provider reserve cost -/

section UnconstrainedReserveCounterexample

/-- Well-formed two-generator, two-period power grid with one existing firm reserve provider (`0`)
and one existing non-reserve-providing solar generator (`1`) carrying positive reserve cost
`cUp 1 t = 1`. -/
def unconstrainedReserveGrid : PowerGrid (Fin 2) (Fin 1) 2 where
  candGen := ∅
  fixedGen := {0, 1}
  firmGen := {0}
  renewGen := {1}
  resProviders := {0}
  candSt := ∅
  fixedSt := {0}
  longSt := ∅
  shortSt := {0}
  eta _ := 0.85
  cImbalance := 1000
  cShortage := 1000
  cInvGen _ := 100
  cFomGen _ := 10
  cFomStPower _ := 5
  cGen g _ := if g = 0 then 50 else 0
  cStEnergy _ := 10
  cStPower _ := 10
  cUp _ _ := 1
  fAvailable _ _ := 0.5
  demand _ := 10
  pMax _ := 20
  pStMax _ := 5
  pStIni _ := 0
  rUpFactor _ := 0.5
  rUpMin _ := 2
  rdFactor _ := 1
  ruFactor _ := 1
  duration _ := 4
  vMin _ := 0
  vMax _ := 20
  vIniMax _ := 0
  xInvGenMax _ := 0
  xRetGenMin _ := 0
  xRetGenMax _ := 0
  xStEnergyMax _ := 0
  xStPowerMax _ := 0

/-- `unconstrainedReserveGrid` satisfies all standing physical assumptions of `IsWellFormedGrid`. -/
theorem isWellFormedGrid_unconstrainedReserveGrid : IsWellFormedGrid unconstrainedReserveGrid := by
  rw [isWellFormedGrid_iff]
  refine ⟨fun g ↦ by fin_cases g <;> simp [unconstrainedReserveGrid],
    fun g ↦ by fin_cases g <;> simp [unconstrainedReserveGrid],
    fun h ↦ by fin_cases h; simp [unconstrainedReserveGrid],
    fun h ↦ by fin_cases h; simp [unconstrainedReserveGrid],
    fun _ ↦ by norm_num [unconstrainedReserveGrid],
    fun _ _ ↦ by norm_num [unconstrainedReserveGrid],
    fun _ ↦ by norm_num [unconstrainedReserveGrid],
    fun _ ↦ by norm_num [unconstrainedReserveGrid],
    fun _ ↦ by norm_num [unconstrainedReserveGrid],
    fun h hh ↦ by simp [unconstrainedReserveGrid] at hh,
    fun _ _ ↦ by norm_num [unconstrainedReserveGrid],
    fun h hh ↦ by simp [unconstrainedReserveGrid] at hh,
    fun _ _ ↦ by norm_num [unconstrainedReserveGrid],
    fun _ _ ↦ by norm_num [unconstrainedReserveGrid],
    fun h hh ↦ by simp [unconstrainedReserveGrid] at hh,
    fun g hg ↦ by simp [unconstrainedReserveGrid] at hg,
    fun _ _ ↦ by norm_num [unconstrainedReserveGrid],
    fun h hh ↦ by simp [unconstrainedReserveGrid] at hh,
    fun h hh ↦ by simp [unconstrainedReserveGrid] at hh,
    by norm_num [unconstrainedReserveGrid],
    by norm_num [unconstrainedReserveGrid]⟩

/-- Without either `cUp = 0` on non-reserve-providing renewables or `IsZeroNonProviderReserve`,
`baselineCost unconstrainedReserveGrid` is unbounded below on `baselineFeasibleSet`. -/
theorem not_bddBelow_baselineCost_unconstrainedReserveGrid :
    ¬ BddBelow
      (baselineCost unconstrainedReserveGrid '' baselineFeasibleSet unconstrainedReserveGrid) := by
  rintro ⟨B, hB⟩
  let s₀ := slackDispatchPlan unconstrainedReserveGrid
  have hs₀ : IsBaselineFeasible unconstrainedReserveGrid s₀ :=
    isWellFormedGrid_unconstrainedReserveGrid.isBaselineFeasible_slackDispatchPlan
  let M : ℝ := baselineCost unconstrainedReserveGrid s₀ - B + 1
  let sM : DispatchPlan (Fin 2) (Fin 1) 2 :=
    { s₀ with rUp := fun g t ↦ if g = 1 ∧ t = 0 then -M else 0 }
  have hsM : IsBaselineFeasible unconstrainedReserveGrid sM := by
    refine isBaselineFeasible_iff.mpr ⟨isBalanceFeasible_iff.mpr ?_, ?_,
      isStorageFeasible_iff.mpr ?_, ?_⟩
    · simpa [sM] using isBalanceFeasible_iff.mp hs₀.isBalanceFeasible
    · refine isReserveMarginFeasible_iff.mpr ⟨fun t ↦ ?_,
        hs₀.isReserveMarginFeasible.deltaUpShort_nonneg⟩
      have hres : (∑ g ∈ unconstrainedReserveGrid.resProviders, sM.rUp g t) =
          ∑ g ∈ unconstrainedReserveGrid.resProviders, s₀.rUp g t := by
        simp [unconstrainedReserveGrid, sM, s₀]
      rw [hres]; exact hs₀.isReserveMarginFeasible.reserve_margin t
    · simpa [sM] using isStorageFeasible_iff.mp hs₀.isStorageFeasible
    · have hG := hs₀.isGeneratorFeasible
      refine isGeneratorFeasible_iff.mpr ⟨fun g hg t ↦ ?_,
        fun g hg hres t ↦ by simpa [sM] using hG.p_bounds_renewFixedGen_not_res hg hres t,
        fun g hg hres _ ↦ by
          rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, _⟩
          simp [unconstrainedReserveGrid] at hg1 hres; omega,
        fun g hg t ↦ ?_,
        fun g hg hres _ ↦ by
          rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, _⟩
          simp [unconstrainedReserveGrid] at hg1 hres; omega,
        fun g hg _ ↦ by
          rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩
          simp [unconstrainedReserveGrid] at hg2,
        fun g hg hres t ↦ by simpa [sM] using hG.p_bounds_renewCandGen_not_res hg hres t,
        fun g hg _ _ ↦ by
          rcases PowerGrid.mem_renewCandGen.mp hg with ⟨_, hg2⟩
          simp [unconstrainedReserveGrid] at hg2,
        fun g hg _ ↦ by
          rcases PowerGrid.mem_firmCandGen.mp hg with ⟨_, hg2⟩
          simp [unconstrainedReserveGrid] at hg2,
        fun g hg _ _ ↦ by
          rcases PowerGrid.mem_renewCandGen.mp hg with ⟨_, hg2⟩
          simp [unconstrainedReserveGrid] at hg2,
        fun g hg ↦ by simpa [sM] using hG.xInvGen_bounds hg,
        fun g hg t ht ↦ by simpa [sM] using hG.ramp_up_firmFixedGen hg t ht,
        fun g hg t ht ↦ by simpa [sM] using hG.ramp_down_firmFixedGen hg t ht,
        fun g hg t ht ↦ by simpa [sM] using hG.ramp_up_firmCandGen hg t ht,
        fun g hg t ht ↦ by simpa [sM] using hG.ramp_down_firmCandGen hg t ht,
        fun g hg ↦ by simpa [sM] using hG.pRem_eq hg,
        fun g hg ↦ by simpa [sM] using hG.xRetGen_bounds hg⟩
      · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, _⟩
        have hg0 : g = 0 := by simpa [unconstrainedReserveGrid] using hg1
        subst hg0; simpa [sM, s₀] using hG.p_bounds_firmFixedGen hg t
      · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, _⟩
        have hg0 : g = 0 := by simpa [unconstrainedReserveGrid] using hg1
        subst hg0; simpa [sM, s₀] using hG.rUp_bounds_firmFixedGen hg t
  have hcost : baselineCost unconstrainedReserveGrid sM =
      baselineCost unconstrainedReserveGrid s₀ - M := by
    simp [baselineCost_def, Fin.sum_univ_two, unconstrainedReserveGrid, sM, s₀]
    ring
  have hle : B ≤ baselineCost unconstrainedReserveGrid sM :=
    hB ⟨sM, mem_baselineFeasibleSet_iff.mpr hsM, rfl⟩
  linarith

/-- `unconstrainedReserveGrid` admits no optimal baseline dispatch plan when non-provider `rUp` is
unconstrained and carries positive `cUp`. -/
theorem not_exists_isBaselineOptimal_unconstrainedReserveGrid :
    ¬ ∃ s, IsBaselineOptimal unconstrainedReserveGrid s := by
  rintro ⟨s, hs⟩
  apply not_bddBelow_baselineCost_unconstrainedReserveGrid
  refine ⟨baselineCost unconstrainedReserveGrid s, ?_⟩
  rintro _ ⟨s', hs', rfl⟩
  exact hs.baselineCost_le (mem_baselineFeasibleSet_iff.mp hs')

end UnconstrainedReserveCounterexample

end Papers.arxiv_2401_13163
