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

public import Papers.arxiv_2401_13163.Baseline

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opportunity Value Maximization Model and Boundary Cost Characterization

This module formalizes the opportunity value maximization linear program and proves the boundary
technology cost characterization from Section II-B of Silva, Moreira, Heleno, and Marcato
(`arXiv:2401.13163v1`), including convexity and every intermediate step of the proof of
`\label{prop_1}`.

## Main declarations

- `Papers.arxiv_2401_13163.OpportunityPlan`, `Papers.arxiv_2401_13163.OpportunityCoord`,
  `Papers.arxiv_2401_13163.OpportunityPlan.equivPi`: opportunity-value decision vector bundling a
  `DispatchPlan` with LDES boundary cost `cBC` and budget overrun `qOver`.
- `Papers.arxiv_2401_13163.ldesInstalledPower`, `Papers.arxiv_2401_13163.opportunityValue`,
  `Papers.arxiv_2401_13163.opportunityObj`, `Papers.arxiv_2401_13163.opportunityObjLM`:
  predefined LDES installed power, LDES opportunity value, and penalized objective functional.
- `Papers.arxiv_2401_13163.IsPredefLdesCompatible`,
  `Papers.arxiv_2401_13163.IsLdesCapacityFixed`,
  `Papers.arxiv_2401_13163.IsOpportunityFeasible`,
  `Papers.arxiv_2401_13163.IsZeroOverrunFeasible`,
  `Papers.arxiv_2401_13163.IsOpportunityOptimal`: feasibility, zero-overrun viability, and
  optimality for the opportunity value maximization model.
- `Papers.arxiv_2401_13163.IsOpportunityOptimal.qOver_eq_zero`,
  `Papers.arxiv_2401_13163.IsOpportunityOptimal.opportunityValue_add_baselineCost_eq`,
  `Papers.arxiv_2401_13163.IsOpportunityOptimal.baselineCost_le`,
  `Papers.arxiv_2401_13163.IsOpportunityOptimal.isGreatest_costReduction`,
  `Papers.arxiv_2401_13163.proposition_1_viable_of_le_cBC`,
  `Papers.arxiv_2401_13163.proposition_1_exceeds_of_gt_cBC`,
  `Papers.arxiv_2401_13163.proposition_1_boundary_cost_iff`: complete proof of the boundary cost
  characterization and every intermediate step of its proof.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-B:
  - `\label{OpportunityValueMaximization_v1_1}`: `opportunityObj`, `opportunityObjLM`.
  - `\label{OpportunityValueMaximization_v1_2}`–`\label{OpportunityValueMaximization_v1_3}`:
    `opportunityValue`, `IsLdesCapacityFixed`, `IsOpportunityFeasible`, `IsZeroOverrunFeasible`,
    `IsOpportunityOptimal`.
  - `\label{prop_1}` and proof (lines 591–600): `IsOpportunityOptimal.qOver_eq_zero`,
    `IsOpportunityOptimal.opportunityValue_add_baselineCost_eq`,
    `IsOpportunityOptimal.baselineCost_le`, `IsOpportunityOptimal.opportunityValue_eq_sub`,
    `IsOpportunityOptimal.isGreatest_costReduction`, `proposition_1_viable_of_le_cBC`,
    `proposition_1_exceeds_of_gt_cBC`, `proposition_1_boundary_cost_iff`.

## Formalization Notes

- Equations `\eqref{OpportunityValueMaximization_v1_1}`–`\eqref{OpportunityValueMaximization_v1_3}`
  omit the nonnegativity constraints $c^{\mathrm{BC}} \ge 0$ and $q^{\mathrm{over}} \ge 0$, and the
  statement of `\label{prop_1}` omits $\sum_{h \in H^{\mathrm{long,cand}}}
  x^{\mathrm{st,power}\ddagger}_h > 0$ and the exact penalty condition
  $C^{\mathrm{over}} \sum_{h \in H^{\mathrm{long,cand}}} x^{\mathrm{st,power}\ddagger}_h > 1$
  (referred to in the proof on line 599 as "$C^{\mathrm{over}}$ is high enough"). Polyhedral LP
  attainment and sharpness counterexamples on well-formed grids are formalized in
  `Papers.arxiv_2401_13163.OpportunityAttainment`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2401_13163

/-! ### Opportunity-value decision vector space and objective -/

/-- Decision vector of the opportunity value maximization model, bundling a `DispatchPlan` with the
LDES boundary cost `cBC` ($c^{\mathrm{BC}}$) and budget overrun `qOver` ($q^{\mathrm{over}}$). -/
@[ext]
structure OpportunityPlan (G H : Type*) (T : ℕ) where
  /-- Underlying investment, retirement, and hourly operational dispatch plan. -/
  dispatch : DispatchPlan G H T
  /-- Boundary unit power cost $c^{\mathrm{BC}}$ of newly installed LDES capacity. -/
  cBC : ℝ
  /-- Budget overrun $q^{\mathrm{over}}$ relative to the reference cost $q^*$. -/
  qOver : ℝ

section OpportunityPlanModule
variable {G H : Type*} {T : ℕ}

/-- Coordinatewise zero opportunity-value plan. -/
instance OpportunityPlan.instZero : Zero (OpportunityPlan G H T) := ⟨⟨0, 0, 0⟩⟩
/-- Coordinatewise addition of opportunity-value plans. -/
instance OpportunityPlan.instAdd : Add (OpportunityPlan G H T) :=
  ⟨fun p₁ p₂ ↦ ⟨p₁.dispatch + p₂.dispatch, p₁.cBC + p₂.cBC, p₁.qOver + p₂.qOver⟩⟩
/-- Coordinatewise negation of opportunity-value plans. -/
instance OpportunityPlan.instNeg : Neg (OpportunityPlan G H T) :=
  ⟨fun p ↦ ⟨-p.dispatch, -p.cBC, -p.qOver⟩⟩
/-- Coordinatewise subtraction of opportunity-value plans. -/
instance OpportunityPlan.instSub : Sub (OpportunityPlan G H T) :=
  ⟨fun p₁ p₂ ↦ ⟨p₁.dispatch - p₂.dispatch, p₁.cBC - p₂.cBC, p₁.qOver - p₂.qOver⟩⟩
/-- Coordinatewise real scalar multiplication of opportunity-value plans. -/
instance OpportunityPlan.instSMulReal : SMul ℝ (OpportunityPlan G H T) :=
  ⟨fun a p ↦ ⟨a • p.dispatch, a • p.cBC, a • p.qOver⟩⟩

@[simp] lemma OpportunityPlan.zero_dispatch : (0 : OpportunityPlan G H T).dispatch = 0 := by rfl
@[simp] lemma OpportunityPlan.zero_cBC : (0 : OpportunityPlan G H T).cBC = 0 := by rfl
@[simp] lemma OpportunityPlan.zero_qOver : (0 : OpportunityPlan G H T).qOver = 0 := by rfl
@[simp] lemma OpportunityPlan.add_dispatch (p₁ p₂ : OpportunityPlan G H T) :
    (p₁ + p₂).dispatch = p₁.dispatch + p₂.dispatch := by rfl
@[simp] lemma OpportunityPlan.add_cBC (p₁ p₂ : OpportunityPlan G H T) :
    (p₁ + p₂).cBC = p₁.cBC + p₂.cBC := by rfl
@[simp] lemma OpportunityPlan.add_qOver (p₁ p₂ : OpportunityPlan G H T) :
    (p₁ + p₂).qOver = p₁.qOver + p₂.qOver := by rfl
@[simp] lemma OpportunityPlan.smul_dispatch (a : ℝ) (p : OpportunityPlan G H T) :
    (a • p).dispatch = a • p.dispatch := by rfl
@[simp] lemma OpportunityPlan.smul_cBC (a : ℝ) (p : OpportunityPlan G H T) :
    (a • p).cBC = a • p.cBC := by rfl
@[simp] lemma OpportunityPlan.smul_qOver (a : ℝ) (p : OpportunityPlan G H T) :
    (a • p).qOver = a • p.qOver := by rfl

/-- Coordinatewise additive commutative group structure on `OpportunityPlan G H T`. -/
instance OpportunityPlan.instAddCommGroup : AddCommGroup (OpportunityPlan G H T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Coordinatewise real vector space structure on `OpportunityPlan G H T`. -/
instance OpportunityPlan.instModuleReal : Module ℝ (OpportunityPlan G H T) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul a b _ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a _ _ := by ext <;> exact smul_add a _ _
  add_smul a b _ := by ext <;> exact add_smul a b _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Coordinate index type enumerating all scalar variables of an `OpportunityPlan G H T`. -/
abbrev OpportunityCoord (G H : Type*) (T : ℕ) := PlanCoord G H T ⊕ Fin 2

/-- Real linear equivalence identifying `OpportunityPlan G H T` with
`OpportunityCoord G H T → ℝ`. -/
def OpportunityPlan.equivPi : OpportunityPlan G H T ≃ₗ[ℝ] (OpportunityCoord G H T → ℝ) where
  toFun p c := match c with
    | .inl c₀ => DispatchPlan.equivPi p.dispatch c₀
    | .inr i => if i.val = 0 then p.cBC else p.qOver
  map_add' p₁ p₂ := by
    funext c; rcases c with c₀ | ⟨i, hi⟩
    · exact congr_fun (DispatchPlan.equivPi.map_add p₁.dispatch p₂.dispatch) c₀
    · interval_cases i <;> rfl
  map_smul' a p := by
    funext c; rcases c with c₀ | ⟨i, hi⟩
    · exact congr_fun (DispatchPlan.equivPi.map_smul a p.dispatch) c₀
    · interval_cases i <;> rfl
  invFun z := ⟨DispatchPlan.equivPi.symm (z ∘ Sum.inl), z (.inr 0), z (.inr 1)⟩
  left_inv p := by
    ext1
    · exact DispatchPlan.equivPi.symm_apply_apply p.dispatch
    · rfl
    · rfl
  right_inv z := by
    funext c; rcases c with c₀ | ⟨i, hi⟩
    · exact congr_fun (DispatchPlan.equivPi.apply_symm_apply (z ∘ Sum.inl)) c₀
    · interval_cases i <;> rfl

@[simp, grind =] lemma OpportunityPlan.equivPi_inl (p : OpportunityPlan G H T)
    (c₀ : PlanCoord G H T) :
    OpportunityPlan.equivPi p (.inl c₀) = DispatchPlan.equivPi p.dispatch c₀ := by rfl
@[simp, grind =] lemma OpportunityPlan.equivPi_cBC (p : OpportunityPlan G H T) :
    OpportunityPlan.equivPi p (.inr 0) = p.cBC := by rfl
@[simp, grind =] lemma OpportunityPlan.equivPi_qOver (p : OpportunityPlan G H T) :
    OpportunityPlan.equivPi p (.inr 1) = p.qOver := by rfl
@[simp] lemma OpportunityPlan.equivPi_symm_dispatch (z : OpportunityCoord G H T → ℝ) :
    (OpportunityPlan.equivPi.symm z).dispatch = DispatchPlan.equivPi.symm (z ∘ Sum.inl) := by rfl
@[simp] lemma OpportunityPlan.equivPi_symm_cBC (z : OpportunityCoord G H T → ℝ) :
    (OpportunityPlan.equivPi.symm z).cBC = z (.inr 0) := by rfl
@[simp] lemma OpportunityPlan.equivPi_symm_qOver (z : OpportunityCoord G H T → ℝ) :
    (OpportunityPlan.equivPi.symm z).qOver = z (.inr 1) := by rfl

end OpportunityPlanModule

/-! ### Opportunity value, objective, and feasibility predicates -/

section OpportunityDefs
variable {G H : Type*} {T : ℕ}

/-- Aggregate predefined newly installed LDES power capacity
$\sum_{h \in H^{\mathrm{long,cand}}} x^{\mathrm{st,power}\ddagger}_h$. -/
def ldesInstalledPower (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) : ℝ :=
  ∑ h ∈ grid.longCandSt, xStPowerPredef h

lemma ldesInstalledPower_def (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) :
    ldesInstalledPower grid xStPowerPredef = ∑ h ∈ grid.longCandSt, xStPowerPredef h := by rfl

/-- Opportunity value $\sum_{h \in H^{\mathrm{long,cand}}} c^{\mathrm{BC}}
x^{\mathrm{st,power}\ddagger}_h$ of newly installed LDES capacity at unit power cost `cBC`. -/
def opportunityValue (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) (cBC : ℝ) : ℝ :=
  ∑ h ∈ grid.longCandSt, cBC * xStPowerPredef h

lemma opportunityValue_def (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) (cBC : ℝ) :
    opportunityValue grid xStPowerPredef cBC =
      ∑ h ∈ grid.longCandSt, cBC * xStPowerPredef h := by rfl

/-- Factorization `opportunityValue grid xStPowerPredef cBC = cBC * ldesInstalledPower`. -/
@[simp]
theorem opportunityValue_eq_mul_ldesInstalledPower (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (cBC : ℝ) :
    opportunityValue grid xStPowerPredef cBC = cBC * ldesInstalledPower grid xStPowerPredef := by
  rw [opportunityValue_def, ldesInstalledPower_def, ← Finset.mul_sum]

/-- Penalized boundary-cost objective $c^{\mathrm{BC}} - C^{\mathrm{over}} q^{\mathrm{over}}$ of the
opportunity value maximization model. -/
def opportunityObj (cOver : ℝ) (p : OpportunityPlan G H T) : ℝ :=
  p.cBC - cOver * p.qOver

lemma opportunityObj_def (cOver : ℝ) (p : OpportunityPlan G H T) :
    opportunityObj cOver p = p.cBC - cOver * p.qOver := by rfl

@[simp]
lemma opportunityObj_mk (cOver : ℝ) (s : DispatchPlan G H T) (cBC qOver : ℝ) :
    opportunityObj cOver ⟨s, cBC, qOver⟩ = cBC - cOver * qOver := by rfl

/-- Linear functional representation of `opportunityObj cOver`. -/
def opportunityObjLM (cOver : ℝ) : OpportunityPlan G H T →ₗ[ℝ] ℝ where
  toFun := opportunityObj cOver
  map_add' _ _ := by simp only [opportunityObj_def, OpportunityPlan.add_cBC,
    OpportunityPlan.add_qOver]; ring
  map_smul' _ _ := by simp only [opportunityObj_def, OpportunityPlan.smul_cBC,
    OpportunityPlan.smul_qOver, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma opportunityObjLM_apply (cOver : ℝ) (p : OpportunityPlan G H T) :
    opportunityObjLM cOver p = opportunityObj cOver p := by rfl

/-- Compatibility of predefined candidate LDES power capacities `xStPowerPredef` with candidate
storage investment caps `xStPowerMax` and `xStEnergyMax`. -/
def IsPredefLdesCompatible (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) : Prop :=
  ∀ h ∈ grid.longCandSt, 0 ≤ xStPowerPredef h ∧ xStPowerPredef h ≤ grid.xStPowerMax h ∧
    xStPowerPredef h * grid.duration h ≤ grid.xStEnergyMax h

lemma isPredefLdesCompatible_def (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ) :
    IsPredefLdesCompatible grid xStPowerPredef =
      (∀ h ∈ grid.longCandSt, 0 ≤ xStPowerPredef h ∧ xStPowerPredef h ≤ grid.xStPowerMax h ∧
        xStPowerPredef h * grid.duration h ≤ grid.xStEnergyMax h) := by rfl

@[simp, grind =] lemma isPredefLdesCompatible_iff {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} : IsPredefLdesCompatible grid xStPowerPredef ↔
      ∀ h ∈ grid.longCandSt, 0 ≤ xStPowerPredef h ∧ xStPowerPredef h ≤ grid.xStPowerMax h ∧
        xStPowerPredef h * grid.duration h ≤ grid.xStEnergyMax h := by rfl

/-- Nonnegativity of `ldesInstalledPower` when `xStPowerPredef` is nonnegative on `longCandSt`. -/
theorem ldesInstalledPower_nonneg {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    (hnonneg : ∀ h ∈ grid.longCandSt, 0 ≤ xStPowerPredef h) :
    0 ≤ ldesInstalledPower grid xStPowerPredef := by
  rw [ldesInstalledPower_def]
  exact Finset.sum_nonneg hnonneg

/-- Constraint fixing newly installed candidate LDES power capacity `s.xStPower h` to its
predefined value `xStPowerPredef h` for every `h ∈ grid.longCandSt`. -/
def IsLdesCapacityFixed (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ)
    (s : DispatchPlan G H T) : Prop :=
  ∀ h ∈ grid.longCandSt, s.xStPower h = xStPowerPredef h

lemma isLdesCapacityFixed_def (grid : PowerGrid G H T) (xStPowerPredef : H → ℝ)
    (s : DispatchPlan G H T) :
    IsLdesCapacityFixed grid xStPowerPredef s =
      (∀ h ∈ grid.longCandSt, s.xStPower h = xStPowerPredef h) := by rfl

@[simp, grind =] lemma isLdesCapacityFixed_iff {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {s : DispatchPlan G H T} :
    IsLdesCapacityFixed grid xStPowerPredef s ↔
      ∀ h ∈ grid.longCandSt, s.xStPower h = xStPowerPredef h := by rfl

/-- Under storage duration coupling, fixing candidate LDES power capacity to `xStPowerPredef h` is
equivalent to fixing candidate LDES energy capacity to `xStPowerPredef h * grid.duration h`. -/
theorem isLdesCapacityFixed_iff_xStEnergy_eq [NeZero T] {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {s : DispatchPlan G H T} (hgw : IsWellFormedGrid grid)
    (hSt : IsStorageFeasible grid s) :
    IsLdesCapacityFixed grid xStPowerPredef s ↔
      ∀ h ∈ grid.longCandSt, s.xStEnergy h = xStPowerPredef h * grid.duration h := by
  rw [isLdesCapacityFixed_iff]
  refine forall₂_congr fun h hh ↦ ?_
  have hcand : h ∈ grid.candSt := (PowerGrid.mem_longCandSt.mp hh).2
  have hdur : grid.duration h ≠ 0 := (hgw.duration_pos hcand).ne'
  rw [hSt.xStEnergy_eq_mul_duration hcand]
  exact ⟨fun hEq ↦ by rw [hEq], fun hEq ↦ mul_right_cancel₀ hdur hEq⟩

/-- Full primal feasibility for the opportunity value maximization model, enforcing the budget
inequality against `qStar + qOver`, all baseline technical constraints, predefined LDES capacity
assignment, and nonnegativity `0 ≤ cBC` and `0 ≤ qOver`. -/
def IsOpportunityFeasible [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) (p : OpportunityPlan G H T) : Prop :=
  opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch ≤ qStar + p.qOver ∧
    IsBaselineFeasible grid p.dispatch ∧
    IsLdesCapacityFixed grid xStPowerPredef p.dispatch ∧
    0 ≤ p.cBC ∧ 0 ≤ p.qOver

lemma isOpportunityFeasible_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) (p : OpportunityPlan G H T) :
    IsOpportunityFeasible grid xStPowerPredef qStar p =
      (opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch ≤ qStar + p.qOver ∧
        IsBaselineFeasible grid p.dispatch ∧
        IsLdesCapacityFixed grid xStPowerPredef p.dispatch ∧
        0 ≤ p.cBC ∧ 0 ≤ p.qOver) := by rfl

@[simp, grind =] lemma isOpportunityFeasible_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T} :
    IsOpportunityFeasible grid xStPowerPredef qStar p ↔
      opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch ≤ qStar + p.qOver ∧
        IsBaselineFeasible grid p.dispatch ∧
        IsLdesCapacityFixed grid xStPowerPredef p.dispatch ∧
        0 ≤ p.cBC ∧ 0 ≤ p.qOver := by rfl

/-- Budget inequality `opportunityValue + baselineCost ≤ qStar + qOver`. -/
theorem IsOpportunityFeasible.budget_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T}
    (hp : IsOpportunityFeasible grid xStPowerPredef qStar p) :
    opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch ≤
      qStar + p.qOver := hp.1
/-- Baseline technical feasibility of `p.dispatch`. -/
theorem IsOpportunityFeasible.isBaselineFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T}
    (hp : IsOpportunityFeasible grid xStPowerPredef qStar p) :
    IsBaselineFeasible grid p.dispatch := hp.2.1
/-- Predefined candidate LDES power capacity assignment of `p.dispatch`. -/
theorem IsOpportunityFeasible.isLdesCapacityFixed [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T}
    (hp : IsOpportunityFeasible grid xStPowerPredef qStar p) :
    IsLdesCapacityFixed grid xStPowerPredef p.dispatch := hp.2.2.1
/-- Nonnegativity of boundary cost `p.cBC`. -/
theorem IsOpportunityFeasible.cBC_nonneg [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T}
    (hp : IsOpportunityFeasible grid xStPowerPredef qStar p) : 0 ≤ p.cBC := hp.2.2.2.1
/-- Nonnegativity of budget overrun `p.qOver`. -/
theorem IsOpportunityFeasible.qOver_nonneg [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T}
    (hp : IsOpportunityFeasible grid xStPowerPredef qStar p) : 0 ≤ p.qOver := hp.2.2.2.2

/-- Set of all opportunity-feasible plans for `(grid, xStPowerPredef, qStar)`. -/
def opportunityFeasibleSet [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) : Set (OpportunityPlan G H T) :=
  {p | IsOpportunityFeasible grid xStPowerPredef qStar p}

@[simp, grind =] lemma mem_opportunityFeasibleSet_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ} {p : OpportunityPlan G H T} :
    p ∈ opportunityFeasibleSet grid xStPowerPredef qStar ↔
      IsOpportunityFeasible grid xStPowerPredef qStar p := by rfl

/-- Convexity of `opportunityFeasibleSet grid xStPowerPredef qStar`. -/
theorem convex_opportunityFeasibleSet [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) :
    Convex ℝ (opportunityFeasibleSet grid xStPowerPredef qStar) := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_opportunityFeasibleSet_iff] at hp₁ hp₂ ⊢
  refine isOpportunityFeasible_iff.mpr ⟨?_,
    mem_baselineFeasibleSet_iff.mp (convex_baselineFeasibleSet grid
      (mem_baselineFeasibleSet_iff.mpr hp₁.isBaselineFeasible)
      (mem_baselineFeasibleSet_iff.mpr hp₂.isBaselineFeasible) ha hb hab),
    isLdesCapacityFixed_iff.mpr fun h hh ↦ ?_,
    add_nonneg (mul_nonneg ha hp₁.cBC_nonneg) (mul_nonneg hb hp₂.cBC_nonneg),
    add_nonneg (mul_nonneg ha hp₁.qOver_nonneg) (mul_nonneg hb hp₂.qOver_nonneg)⟩
  · have hEq : a • p₁.dispatch + b • p₂.dispatch = (1 - b) • p₁.dispatch + b • p₂.dispatch := by
      rw [← hab, add_sub_cancel_right]
    simp only [OpportunityPlan.add_dispatch, OpportunityPlan.smul_dispatch,
      OpportunityPlan.add_cBC, OpportunityPlan.smul_cBC, OpportunityPlan.add_qOver,
      OpportunityPlan.smul_qOver, smul_eq_mul, opportunityValue_eq_mul_ldesInstalledPower]
    rw [hEq, baselineCost_combo, show 1 - b = a by linarith]
    have h1 := hp₁.budget_le; have h2 := hp₂.budget_le
    rw [opportunityValue_eq_mul_ldesInstalledPower] at h1 h2
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
      show (a + b) * qStar = qStar by rw [hab, one_mul]]
  · simp only [OpportunityPlan.add_dispatch, OpportunityPlan.smul_dispatch,
      DispatchPlan.add_xStPower, DispatchPlan.smul_xStPower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, isLdesCapacityFixed_iff.mp hp₁.isLdesCapacityFixed h hh,
      isLdesCapacityFixed_iff.mp hp₂.isLdesCapacityFixed h hh]
    linear_combination xStPowerPredef h * hab

/-- Feasibility of the opportunity value maximization model with zero budget overrun (`qOver = 0`).
-/
def IsZeroOverrunFeasible [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) : Prop :=
  ∃ p, IsOpportunityFeasible grid xStPowerPredef qStar p ∧ p.qOver = 0

lemma isZeroOverrunFeasible_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar : ℝ) :
    IsZeroOverrunFeasible grid xStPowerPredef qStar =
      (∃ p, IsOpportunityFeasible grid xStPowerPredef qStar p ∧ p.qOver = 0) := by rfl

/-- When aggregate predefined LDES power capacity is nonnegative, zero-overrun feasibility holds if
and only if some baseline-feasible plan with predefined LDES capacity has non-LDES expenditure at
most `qStar`. -/
theorem isZeroOverrunFeasible_iff_exists_baselineCost_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar : ℝ}
    (hX : 0 ≤ ldesInstalledPower grid xStPowerPredef) :
    IsZeroOverrunFeasible grid xStPowerPredef qStar ↔
      ∃ s, IsBaselineFeasible grid s ∧ IsLdesCapacityFixed grid xStPowerPredef s ∧
        baselineCost grid s ≤ qStar := by
  rw [isZeroOverrunFeasible_def]
  constructor
  · rintro ⟨p, hp, hq0⟩
    refine ⟨p.dispatch, hp.isBaselineFeasible, hp.isLdesCapacityFixed, ?_⟩
    have hb := hp.budget_le
    rw [hq0, add_zero, opportunityValue_eq_mul_ldesInstalledPower] at hb
    linarith [mul_nonneg hp.cBC_nonneg hX]
  · rintro ⟨s, hs, hFix, hcost⟩
    refine ⟨⟨s, 0, 0⟩, isOpportunityFeasible_iff.mpr ⟨?_, hs, hFix, le_rfl, le_rfl⟩, rfl⟩
    simpa [opportunityValue_eq_mul_ldesInstalledPower] using hcost

/-- Optimality for the opportunity value maximization model. -/
def IsOpportunityOptimal [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar cOver : ℝ) (p : OpportunityPlan G H T) : Prop :=
  IsOpportunityFeasible grid xStPowerPredef qStar p ∧
    ∀ p', IsOpportunityFeasible grid xStPowerPredef qStar p' →
      opportunityObj cOver p' ≤ opportunityObj cOver p

lemma isOpportunityOptimal_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (xStPowerPredef : H → ℝ) (qStar cOver : ℝ) (p : OpportunityPlan G H T) :
    IsOpportunityOptimal grid xStPowerPredef qStar cOver p =
      (IsOpportunityFeasible grid xStPowerPredef qStar p ∧
        ∀ p', IsOpportunityFeasible grid xStPowerPredef qStar p' →
          opportunityObj cOver p' ≤ opportunityObj cOver p) := by rfl

@[grind =] lemma isOpportunityOptimal_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar cOver : ℝ}
    {p : OpportunityPlan G H T} :
    IsOpportunityOptimal grid xStPowerPredef qStar cOver p ↔
      IsOpportunityFeasible grid xStPowerPredef qStar p ∧
        ∀ p', IsOpportunityFeasible grid xStPowerPredef qStar p' →
          opportunityObj cOver p' ≤ opportunityObj cOver p := by rfl

/-- An opportunity-optimal plan is opportunity-feasible. -/
theorem IsOpportunityOptimal.isOpportunityFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar cOver : ℝ}
    {p : OpportunityPlan G H T} (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    IsOpportunityFeasible grid xStPowerPredef qStar p := hp.1

/-- An opportunity-optimal plan maximizes `opportunityObj cOver` over all feasible plans. -/
theorem IsOpportunityOptimal.opportunityObj_ge [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ} {qStar cOver : ℝ}
    {p p' : OpportunityPlan G H T} (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p)
    (hp' : IsOpportunityFeasible grid xStPowerPredef qStar p') :
    opportunityObj cOver p' ≤ opportunityObj cOver p := hp.2 p' hp'

end OpportunityDefs

/-! ### Boundary cost characterization and intermediate proof steps -/

section BoundaryCostCharacterization
variable {G H : Type*} {T : ℕ} [Fintype G] [Fintype H] [NeZero T]

/-- When zero-overrun feasibility holds and `1 < cOver * ldesInstalledPower grid xStPowerPredef`
with positive `ldesInstalledPower`, every optimal opportunity-value plan satisfies `p.qOver = 0`. -/
theorem IsOpportunityOptimal.qOver_eq_zero {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) : p.qOver = 0 := by
  set X := ldesInstalledPower grid xStPowerPredef
  have hFeas := hp.isOpportunityFeasible
  have hq0 : 0 ≤ p.qOver := hFeas.qOver_nonneg
  by_contra hne
  have hqpos : 0 < p.qOver := lt_of_le_of_ne hq0 (Ne.symm hne)
  rcases le_or_gt p.qOver (p.cBC * X) with hle | hgt
  · let p' : OpportunityPlan G H T := ⟨p.dispatch, p.cBC - p.qOver / X, 0⟩
    have hc' : 0 ≤ p.cBC - p.qOver / X := by
      rw [sub_nonneg, div_le_iff₀ hX]; exact hle
    have hFeas' : IsOpportunityFeasible grid xStPowerPredef qStar p' := by
      refine isOpportunityFeasible_iff.mpr ⟨?_, hFeas.isBaselineFeasible,
        hFeas.isLdesCapacityFixed, hc', le_rfl⟩
      dsimp only [p']
      rw [opportunityValue_eq_mul_ldesInstalledPower]
      have hmul : (p.cBC - p.qOver / X) * X = p.cBC * X - p.qOver := by
        rw [sub_mul, div_mul_cancel₀ _ hX.ne']
      have hb := hFeas.budget_le
      rw [opportunityValue_eq_mul_ldesInstalledPower] at hb
      linarith
    have hopt := hp.opportunityObj_ge hFeas'
    simp only [p', opportunityObj_def, mul_zero, sub_zero] at hopt
    have h1 : cOver * p.qOver ≤ p.qOver / X := by linarith
    rw [le_div_iff₀ hX] at h1
    have h2 : p.qOver < (cOver * X) * p.qOver := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hcOver hqpos
    linarith
  · obtain ⟨p₀, hp₀, hp₀q⟩ := hZero
    have hopt₀ := hp.opportunityObj_ge hp₀
    rw [opportunityObj_def, opportunityObj_def, hp₀q, mul_zero, sub_zero] at hopt₀
    have hc₀ : 0 ≤ p₀.cBC := hp₀.cBC_nonneg
    have hprod : (p.cBC - cOver * p.qOver) * X < 0 := by
      have h3 : p.qOver < (cOver * X) * p.qOver := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hcOver hqpos
      calc (p.cBC - cOver * p.qOver) * X
          = p.cBC * X - (cOver * X) * p.qOver := by ring
        _ < p.qOver - p.qOver := by linarith
        _ = 0 := sub_self _
    have hneg : p.cBC - cOver * p.qOver < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hge hX.le]
    linarith

/-- At any optimal solution under zero-overrun feasibility and `1 < cOver * ldesInstalledPower`, the
budget constraint holds with equality:
`opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch = qStar`. -/
theorem IsOpportunityOptimal.opportunityValue_add_baselineCost_eq {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    opportunityValue grid xStPowerPredef p.cBC + baselineCost grid p.dispatch = qStar := by
  set X := ldesInstalledPower grid xStPowerPredef
  have hFeas := hp.isOpportunityFeasible
  have hq0 := hp.qOver_eq_zero hX hcOver hZero
  have hle : p.cBC * X + baselineCost grid p.dispatch ≤ qStar := by
    have hb := hFeas.budget_le
    rwa [hq0, add_zero, opportunityValue_eq_mul_ldesInstalledPower] at hb
  let c' : ℝ := (qStar - baselineCost grid p.dispatch) / X
  have hc'_ge : p.cBC ≤ c' := by rw [le_div_iff₀ hX]; linarith
  let p' : OpportunityPlan G H T := ⟨p.dispatch, c', 0⟩
  have hFeas' : IsOpportunityFeasible grid xStPowerPredef qStar p' := by
    refine isOpportunityFeasible_iff.mpr ⟨?_, hFeas.isBaselineFeasible,
      hFeas.isLdesCapacityFixed, hFeas.cBC_nonneg.trans hc'_ge, le_rfl⟩
    dsimp only [p']
    rw [opportunityValue_eq_mul_ldesInstalledPower, add_zero]
    have hmul : c' * X = qStar - baselineCost grid p.dispatch := div_mul_cancel₀ _ hX.ne'
    linarith
  have hopt := hp.opportunityObj_ge hFeas'
  simp only [p', opportunityObj_def, hq0, mul_zero, sub_zero] at hopt
  have hEq : p.cBC = c' := le_antisymm hc'_ge hopt
  rw [opportunityValue_eq_mul_ldesInstalledPower, hEq]
  have hmul : c' * X = qStar - baselineCost grid p.dispatch := div_mul_cancel₀ _ hX.ne'
  linarith

/-- Underlying non-LDES cost minimization: any optimal opportunity-value plan minimizes
`baselineCost grid` over all baseline-feasible dispatch plans with fixed LDES capacity
`xStPowerPredef`. -/
theorem IsOpportunityOptimal.baselineCost_le {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver : ℝ} {p : OpportunityPlan G H T} {s' : DispatchPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p)
    (hs' : IsBaselineFeasible grid s') (hFix' : IsLdesCapacityFixed grid xStPowerPredef s') :
    baselineCost grid p.dispatch ≤ baselineCost grid s' := by
  set X := ldesInstalledPower grid xStPowerPredef
  have hEq := hp.opportunityValue_add_baselineCost_eq hX hcOver hZero
  rw [opportunityValue_eq_mul_ldesInstalledPower] at hEq
  have hq0 := hp.qOver_eq_zero hX hcOver hZero
  by_contra hlt
  push Not at hlt
  have hcost_le_q : baselineCost grid s' < qStar := by
    have hnonneg : 0 ≤ p.cBC * X := mul_nonneg hp.isOpportunityFeasible.cBC_nonneg hX.le
    linarith
  let c' : ℝ := (qStar - baselineCost grid s') / X
  have hc'_pos : 0 < c' := div_pos (by linarith) hX
  let p' : OpportunityPlan G H T := ⟨s', c', 0⟩
  have hFeas' : IsOpportunityFeasible grid xStPowerPredef qStar p' := by
    refine isOpportunityFeasible_iff.mpr ⟨?_, hs', hFix', hc'_pos.le, le_rfl⟩
    dsimp only [p']
    rw [opportunityValue_eq_mul_ldesInstalledPower, add_zero]
    have hmul : c' * X = qStar - baselineCost grid s' := div_mul_cancel₀ _ hX.ne'
    linarith
  have hopt := hp.opportunityObj_ge hFeas'
  simp only [p', opportunityObj_def, hq0, mul_zero, sub_zero] at hopt
  have hmul : c' * X = qStar - baselineCost grid s' := div_mul_cancel₀ _ hX.ne'
  have hle_mul : c' * X ≤ p.cBC * X := mul_le_mul_of_nonneg_right hopt hX.le
  linarith

/-- At optimality, `opportunityValue grid xStPowerPredef p.cBC` equals the exact non-LDES system
cost reduction `qStar - baselineCost grid p.dispatch`. -/
theorem IsOpportunityOptimal.opportunityValue_eq_sub {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    opportunityValue grid xStPowerPredef p.cBC = qStar - baselineCost grid p.dispatch := by
  linarith [hp.opportunityValue_add_baselineCost_eq hX hcOver hZero]

/-- Explicit formula for the optimal boundary cost:
`p.cBC = (qStar - baselineCost grid p.dispatch) / ldesInstalledPower grid xStPowerPredef`. -/
theorem IsOpportunityOptimal.cBC_eq_div {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    p.cBC = (qStar - baselineCost grid p.dispatch) / ldesInstalledPower grid xStPowerPredef := by
  have h := hp.opportunityValue_eq_sub hX hcOver hZero
  rw [opportunityValue_eq_mul_ldesInstalledPower] at h
  exact (eq_div_iff hX.ne').mpr h

/-- Maximum opportunity value property: `opportunityValue grid xStPowerPredef p.cBC` is the greatest
reduction `qStar - baselineCost grid s` achievable over all baseline-feasible dispatch plans `s`
with predefined LDES capacity `xStPowerPredef`. -/
theorem IsOpportunityOptimal.isGreatest_costReduction {grid : PowerGrid G H T}
    {xStPowerPredef : H → ℝ} {qStar cOver : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    IsGreatest ((fun s ↦ qStar - baselineCost grid s) ''
        {s | IsBaselineFeasible grid s ∧ IsLdesCapacityFixed grid xStPowerPredef s})
      (opportunityValue grid xStPowerPredef p.cBC) := by
  refine ⟨⟨p.dispatch, ⟨hp.isOpportunityFeasible.isBaselineFeasible,
      hp.isOpportunityFeasible.isLdesCapacityFixed⟩,
      (hp.opportunityValue_eq_sub hX hcOver hZero).symm⟩, ?_⟩
  rintro _ ⟨s', ⟨hs', hFix'⟩, rfl⟩
  rw [hp.opportunityValue_eq_sub hX hcOver hZero]
  linarith [hp.baselineCost_le hX hcOver hZero hs' hFix']

/-- Uniqueness of the optimal boundary cost `cBC` across optimal opportunity-value plans. -/
theorem IsOpportunityOptimal.cBC_eq {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver : ℝ} {p₁ p₂ : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp₁ : IsOpportunityOptimal grid xStPowerPredef qStar cOver p₁)
    (hp₂ : IsOpportunityOptimal grid xStPowerPredef qStar cOver p₂) :
    p₁.cBC = p₂.cBC := by
  have hcost : baselineCost grid p₁.dispatch = baselineCost grid p₂.dispatch :=
    le_antisymm
      (hp₁.baselineCost_le hX hcOver hZero hp₂.isOpportunityFeasible.isBaselineFeasible
        hp₂.isOpportunityFeasible.isLdesCapacityFixed)
      (hp₂.baselineCost_le hX hcOver hZero hp₁.isOpportunityFeasible.isBaselineFeasible
        hp₁.isOpportunityFeasible.isLdesCapacityFixed)
  rw [hp₁.cBC_eq_div hX hcOver hZero, hp₂.cBC_eq_div hX hcOver hZero, hcost]

/-- Sufficiency direction of the boundary cost characterization: for any LDES unit power investment
cost `c ≤ p.cBC`, installing the predefined LDES capacity `xStPowerPredef` under `p.dispatch` yields
total system cost (including LDES investment) at most `qStar`. -/
theorem proposition_1_viable_of_le_cBC {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver c : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) (hc : c ≤ p.cBC) :
    opportunityValue grid xStPowerPredef c + baselineCost grid p.dispatch ≤ qStar := by
  have hEq := hp.opportunityValue_add_baselineCost_eq hX hcOver hZero
  rw [opportunityValue_eq_mul_ldesInstalledPower] at hEq ⊢
  linarith [mul_le_mul_of_nonneg_right hc hX.le]

/-- Strict cost savings below the boundary cost: for any LDES unit power investment cost
`c < p.cBC`, total system cost under `p.dispatch` is strictly less than `qStar`. -/
theorem proposition_1_strict_savings_of_lt_cBC {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver c : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) (hc : c < p.cBC) :
    opportunityValue grid xStPowerPredef c + baselineCost grid p.dispatch < qStar := by
  have hEq := hp.opportunityValue_add_baselineCost_eq hX hcOver hZero
  rw [opportunityValue_eq_mul_ldesInstalledPower] at hEq ⊢
  linarith [mul_lt_mul_of_pos_right hc hX]

/-- Necessity direction of the boundary cost characterization: for any LDES unit power investment
cost `c > p.cBC`, every baseline-feasible dispatch plan `s'` with predefined LDES capacity
`xStPowerPredef` incurs total system cost strictly exceeding `qStar`. -/
theorem proposition_1_exceeds_of_gt_cBC {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver c : ℝ} {p : OpportunityPlan G H T} {s' : DispatchPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) (hc : p.cBC < c)
    (hs' : IsBaselineFeasible grid s') (hFix' : IsLdesCapacityFixed grid xStPowerPredef s') :
    qStar < opportunityValue grid xStPowerPredef c + baselineCost grid s' := by
  have hEq := hp.opportunityValue_add_baselineCost_eq hX hcOver hZero
  have hmin := hp.baselineCost_le hX hcOver hZero hs' hFix'
  rw [opportunityValue_eq_mul_ldesInstalledPower] at hEq ⊢
  linarith [mul_lt_mul_of_pos_right hc hX]

/-- Exact threshold characterization of the boundary technology cost `p.cBC`: given positive
predefined LDES installed power `ldesInstalledPower grid xStPowerPredef`, penalty coefficient
satisfying `1 < cOver * ldesInstalledPower grid xStPowerPredef`, and zero-overrun feasibility, a
candidate LDES unit power cost `c` admits a feasible dispatch plan with overall system cost at most
`qStar` if and only if `c ≤ p.cBC`. -/
theorem proposition_1_boundary_cost_iff {grid : PowerGrid G H T} {xStPowerPredef : H → ℝ}
    {qStar cOver c : ℝ} {p : OpportunityPlan G H T}
    (hX : 0 < ldesInstalledPower grid xStPowerPredef)
    (hcOver : 1 < cOver * ldesInstalledPower grid xStPowerPredef)
    (hZero : IsZeroOverrunFeasible grid xStPowerPredef qStar)
    (hp : IsOpportunityOptimal grid xStPowerPredef qStar cOver p) :
    (∃ s, IsBaselineFeasible grid s ∧ IsLdesCapacityFixed grid xStPowerPredef s ∧
      opportunityValue grid xStPowerPredef c + baselineCost grid s ≤ qStar) ↔ c ≤ p.cBC := by
  constructor
  · rintro ⟨s', hs', hFix', hle⟩
    by_contra hgt
    push Not at hgt
    linarith [proposition_1_exceeds_of_gt_cBC hX hcOver hZero hp hgt hs' hFix']
  · intro hc
    exact ⟨p.dispatch, hp.isOpportunityFeasible.isBaselineFeasible,
      hp.isOpportunityFeasible.isLdesCapacityFixed,
      proposition_1_viable_of_le_cBC hX hcOver hZero hp hc⟩

end BoundaryCostCharacterization

end Papers.arxiv_2401_13163
