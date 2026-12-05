module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaike van Twiller, Agnieszka Sivertsen,
   Rune M. Jensen, Kent H. Andersen, "An Efficient Integer Programming Model for Solving the
   Master Planning Problem of Container Vessel Stowage", arXiv:2408.08224,
   https://arxiv.org/abs/2408.08224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08224.Reduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Allocation Equation Counterexamples

Constructs `sampleMultiBayVessel` (a 4-port, 2-bay, 5-block container vessel with mixed $20'$ and
$40'$ regular and reefer cargo, non-trivial container weights, crane makespan budgets, and
hydrostatic trim and bending moment bounds) and `sampleAllocationPlan` (a concrete discrete
`Bool`/`ℕ` allocation plan), proving joint feasibility for both the Allocation MIP model
(`IsFeasibleAllocation`) and the Template IP model (`IsFeasibleTemplate` and
`IsIrredundantTemplate`), as well as concrete counterexamples to the literal displayed forms of
`\label{volume_alloc}` and `\label{bending_alloc}`.

## Main declarations

- `Papers.arxiv_2408_08224.sampleMultiBayVessel`: 4-port, 2-bay, 5-block vessel instance.
- `Papers.arxiv_2408_08224.sampleAllocationPlan`: concrete discrete (`Bool`/`ℕ`) allocation plan.
- `Papers.arxiv_2408_08224.sampleMultiBayVessel_allocation_feasible`: proves
  `IsFeasibleAllocation sampleMultiBayVessel.toMPPInstance sampleAllocationPlan`.
- `Papers.arxiv_2408_08224.sampleMultiBayVessel_template_feasible`: proves
  `IsFeasibleTemplate sampleMultiBayVessel.toMPPInstance sampleAllocationPlan.toTemplatePlan`
  and `IsIrredundantTemplate sampleMultiBayVessel.toMPPInstance
  sampleAllocationPlan.toTemplatePlan`.
- `Papers.arxiv_2408_08224.not_satisfiesVolumeAlloc_and_reefer_of_reg_lt_reefer`,
  `sampleMultiBayVessel_not_literal_volume_alloc`,
  `sampleMultiBayVessel_not_literal_bending_alloc`: refutations of literal `\label{volume_alloc}`
  and literal `\label{bending_alloc}` when reefer demand or buoyancy is nonzero.

## Source correspondence

- `sections/04_model.tex`: joint intended-domain
  feasibility of the Allocation MIP and Template IP models on multi-bay container vessels.

## Formalization Notes

- Section 4.2: `not_satisfiesVolumeAlloc_and_reefer_of_reg_lt_reefer`
  proves that no allocation plan can simultaneously satisfy literal `\label{volume_alloc}`
  (`y + z = D`) and `\label{rf_volume_alloc}` (`z = R`) whenever `D < R`, and
  `sampleMultiBayVessel_not_literal_volume_alloc` shows `sampleAllocationPlan` fails literal
  `SatisfiesVolumeAlloc` (`5 ≠ 4`) while satisfying `IsFeasibleAllocation` and `IsFeasibleTemplate`.
- Section 4.2: `sampleMultiBayVessel_not_literal_bending_alloc` shows
  that literal `\label{bending_alloc}` (with `-Z_{p,b'}` inside the triple sum over blocks,
  lengths, and onboard transports) evaluates to `-90 < -20` at bay `1`, port `1` and fails even on
  the feasible plan `sampleAllocationPlan`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08224

/-! ### Multi-Bay Container Vessel Instance and Allocation Plan -/

/-- A 4-port (`numLegs := 3`), 2-bay (`numBays := 2`), 5-block (`hatchCovers := [3, 4]`)
container vessel with mixed $20'$ and $40'$ regular and reefer cargo on transports `(0, 2)`,
`(1, 3)`, and `(2, 3)`, positive weights, crane makespan bounds, and hydrostatic trim and
bending moment bounds. -/
def sampleMultiBayVessel : DiscreteMPPInstance where
  numLegs := 3
  numBays := 2
  hatchCovers := [3, 4]
  regDemand20 :=
    [[0, 0, 4, 0],
     [0, 0, 0, 2],
     [0, 0, 0, 3],
     [0, 0, 0, 0]]
  regDemand40 :=
    [[0, 0, 2, 0],
     [0, 0, 0, 1],
     [0, 0, 0, 0],
     [0, 0, 0, 0]]
  reeferDemand20 :=
    [[0, 0, 1, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0]]
  reeferDemand40 :=
    [[0, 0, 0, 0],
     [0, 0, 0, 1],
     [0, 0, 0, 0],
     [0, 0, 0, 0]]
  avgWeight :=
    [[0, 0, 10, 0],
     [0, 0, 0, 12],
     [0, 0, 0, 8],
     [0, 0, 0, 0]]
  bayMidPos := [0, 1]
  bayForePos := [0, 1]
  longDist := [[0, 1], [0, 0]]
  buoyancy := [[10, 10], [10, 10], [10, 10], [10, 10]]
  volCap := [[6, 5], [6, 5, 5]]
  reeferCap := [[2, 1], [1, 1, 0]]
  weightCap := [[100, 100], [100, 100, 100]]
  maxLongCrane := [50, 50, 50, 50]
  lcgLowerPos := [0, 0, 0, 0]
  lcgLowerNeg := [0, 0, 0, 0]
  lcgUpperPos := [200, 200, 200, 200]
  lcgUpperNeg := [0, 0, 0, 0]
  bmLowerPos := [0, 0]
  bmLowerNeg := [20, 20]
  bmUpperPos := [200, 200]
  bmUpperNeg := [0, 0]
  bigM := 20

/-- Transport from origin port `0` to destination port `2` in the 3-leg witness. -/
def tr3_02 : Transport sampleMultiBayVessel.numLegs :=
  ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩

/-- Transport from origin port `1` to destination port `3` in the 3-leg witness. -/
def tr3_13 : Transport sampleMultiBayVessel.numLegs :=
  ⟨(⟨1, by decide⟩, ⟨3, by decide⟩), by decide⟩

/-- Transport from origin port `2` to destination port `3` in the 3-leg witness. -/
def tr3_23 : Transport sampleMultiBayVessel.numLegs :=
  ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩

/-- Concrete feasible allocation plan for `sampleMultiBayVessel` distributing `(0, 2)` across
bay `0`'s two blocks, `(1, 3)` across bay `1`'s first two blocks, and `(2, 3)` into bay `1`'s
third block. -/
def sampleAllocationPlan :
    AllocationPlan sampleMultiBayVessel.numLegs sampleMultiBayVessel.numBays
      sampleMultiBayVessel.toMPPInstance.hatchCovers where
  useBlock bk tr :=
    (bk.1.1 = 0 ∧ (bk.2.1 = 0 ∨ bk.2.1 = 1) ∧ tr = tr3_02) ∨
    (bk.1.1 = 1 ∧ (bk.2.1 = 0 ∨ bk.2.1 = 1) ∧ tr = tr3_13) ∨
    (bk.1.1 = 1 ∧ bk.2.1 = 2 ∧ tr = tr3_23)
  regContainers bk tr l :=
    if bk.1.1 = 0 ∧ bk.2.1 = 0 ∧ tr = tr3_02 ∧ l = .ft20 then 4
    else if bk.1.1 = 0 ∧ bk.2.1 = 1 ∧ tr = tr3_02 ∧ l = .ft40 then 2
    else if bk.1.1 = 1 ∧ bk.2.1 = 0 ∧ tr = tr3_13 ∧ l = .ft20 then 2
    else if bk.1.1 = 1 ∧ bk.2.1 = 1 ∧ tr = tr3_13 ∧ l = .ft40 then 1
    else if bk.1.1 = 1 ∧ bk.2.1 = 2 ∧ tr = tr3_23 ∧ l = .ft20 then 3
    else 0
  reeferContainers bk tr l :=
    if bk.1.1 = 0 ∧ bk.2.1 = 0 ∧ tr = tr3_02 ∧ l = .ft20 then 1
    else if bk.1.1 = 1 ∧ bk.2.1 = 0 ∧ tr = tr3_13 ∧ l = .ft40 then 1
    else 0

private lemma samplePlan_useBlock_eq
    (bk : Block sampleMultiBayVessel.numBays sampleMultiBayVessel.toMPPInstance.hatchCovers)
    (tr : Transport sampleMultiBayVessel.numLegs) :
    sampleAllocationPlan.useBlock bk tr =
      ((bk.1.1 = 0 ∧ (bk.2.1 = 0 ∨ bk.2.1 = 1) ∧ tr.1.1.1 = 0 ∧ tr.1.2.1 = 2) ∨
       (bk.1.1 = 1 ∧ (bk.2.1 = 0 ∨ bk.2.1 = 1) ∧ tr.1.1.1 = 1 ∧ tr.1.2.1 = 3) ∨
       (bk.1.1 = 1 ∧ bk.2.1 = 2 ∧ tr.1.1.1 = 2 ∧ tr.1.2.1 = 3)) := by
  revert bk tr; decide

private lemma samplePlan_regContainers_eq
    (bk : Block sampleMultiBayVessel.numBays sampleMultiBayVessel.toMPPInstance.hatchCovers)
    (tr : Transport sampleMultiBayVessel.numLegs) (l : CargoLength) :
    sampleAllocationPlan.regContainers bk tr l =
      if bk.1.1 = 0 ∧ bk.2.1 = 0 ∧ tr.1.1.1 = 0 ∧ tr.1.2.1 = 2 ∧ l = .ft20 then 4
      else if bk.1.1 = 0 ∧ bk.2.1 = 1 ∧ tr.1.1.1 = 0 ∧ tr.1.2.1 = 2 ∧ l = .ft40 then 2
      else if bk.1.1 = 1 ∧ bk.2.1 = 0 ∧ tr.1.1.1 = 1 ∧ tr.1.2.1 = 3 ∧ l = .ft20 then 2
      else if bk.1.1 = 1 ∧ bk.2.1 = 1 ∧ tr.1.1.1 = 1 ∧ tr.1.2.1 = 3 ∧ l = .ft40 then 1
      else if bk.1.1 = 1 ∧ bk.2.1 = 2 ∧ tr.1.1.1 = 2 ∧ tr.1.2.1 = 3 ∧ l = .ft20 then 3
      else 0 := by
  revert bk tr l; decide

private lemma samplePlan_reeferContainers_eq
    (bk : Block sampleMultiBayVessel.numBays sampleMultiBayVessel.toMPPInstance.hatchCovers)
    (tr : Transport sampleMultiBayVessel.numLegs) (l : CargoLength) :
    sampleAllocationPlan.reeferContainers bk tr l =
      if bk.1.1 = 0 ∧ bk.2.1 = 0 ∧ tr.1.1.1 = 0 ∧ tr.1.2.1 = 2 ∧ l = .ft20 then 1
      else if bk.1.1 = 1 ∧ bk.2.1 = 0 ∧ tr.1.1.1 = 1 ∧ tr.1.2.1 = 3 ∧ l = .ft40 then 1
      else 0 := by
  revert bk tr l; decide

private lemma sampleVessel_numLegs : sampleMultiBayVessel.numLegs = 3 := rfl
private lemma sampleVessel_numBays : sampleMultiBayVessel.numBays = 2 := rfl

private lemma sampleVessel_hc0 :
    sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ = 3 := rfl

private lemma sampleVessel_hc1 :
    sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ = 4 := rfl

private lemma sampleVessel_bigM : sampleMultiBayVessel.toMPPInstance.bigM = 20 := by
  simp [sampleMultiBayVessel]

private lemma sampleVessel_bayMidPos0 :
    sampleMultiBayVessel.toMPPInstance.bayMidPos
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) = 0 := by
  simp [sampleMultiBayVessel]

private lemma sampleVessel_bayMidPos1 :
    sampleMultiBayVessel.toMPPInstance.bayMidPos
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) = 1 := by
  simp [sampleMultiBayVessel]

private lemma sampleVessel_bayForePos0 :
    sampleMultiBayVessel.toMPPInstance.bayForePos
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) = 0 := by
  simp [sampleMultiBayVessel]

private lemma sampleVessel_bayForePos1 :
    sampleMultiBayVessel.toMPPInstance.bayForePos
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) = 1 := by
  simp [sampleMultiBayVessel]

private lemma sampleVessel_bayForePos (b : Fin sampleMultiBayVessel.numBays) :
    sampleMultiBayVessel.toMPPInstance.bayForePos b = b.1 := by
  fin_cases b <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_longDist (u v : Fin sampleMultiBayVessel.numBays) :
    sampleMultiBayVessel.toMPPInstance.longDist u v =
      if u.1 = 0 ∧ v.1 = 1 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_buoyancy (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    sampleMultiBayVessel.toMPPInstance.buoyancy p b = 10 := by
  fin_cases p <;> fin_cases b <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_maxLongCrane (p : Fin (sampleMultiBayVessel.numLegs + 1)) :
    sampleMultiBayVessel.toMPPInstance.maxLongCrane p = 50 := by
  fin_cases p <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_lcgLower (p : Fin (sampleMultiBayVessel.numLegs + 1)) :
    sampleMultiBayVessel.toMPPInstance.lcgLower p = 0 := by
  fin_cases p <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_lcgUpper (p : Fin (sampleMultiBayVessel.numLegs + 1)) :
    sampleMultiBayVessel.toMPPInstance.lcgUpper p = 200 := by
  fin_cases p <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_bmLower (b : Fin sampleMultiBayVessel.numBays) :
    sampleMultiBayVessel.toMPPInstance.bmLower b = -20 := by
  fin_cases b <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_bmUpper (b : Fin sampleMultiBayVessel.numBays) :
    sampleMultiBayVessel.toMPPInstance.bmUpper b = 200 := by
  fin_cases b <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_volCap0
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.volCap
      ⟨(⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ =
      if k.1 = 0 then 6 else 5 := by
  rw [DiscreteMPPInstance.toMPPInstance_volCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_volCap1
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.volCap
      ⟨(⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ =
      if k.1 = 0 then 6 else 5 := by
  rw [DiscreteMPPInstance.toMPPInstance_volCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_reeferCap0
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.reeferCap
      ⟨(⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ =
      if k.1 = 0 then 2 else 1 := by
  rw [DiscreteMPPInstance.toMPPInstance_reeferCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_reeferCap1
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.reeferCap
      ⟨(⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ =
      if k.1 = 2 then 0 else 1 := by
  rw [DiscreteMPPInstance.toMPPInstance_reeferCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_weightCap0
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.weightCap
      ⟨(⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ = 100 := by
  rw [DiscreteMPPInstance.toMPPInstance_weightCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_weightCap1
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1)) :
    sampleMultiBayVessel.toMPPInstance.weightCap
      ⟨(⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays), k⟩ = 100 := by
  rw [DiscreteMPPInstance.toMPPInstance_weightCap]
  fin_cases k <;> simp [sampleMultiBayVessel]

private lemma sampleVessel_regDemand (tr : Transport sampleMultiBayVessel.numLegs)
    (l : CargoLength) :
    sampleMultiBayVessel.toMPPInstance.regDemand tr l =
      if tr = tr3_02 then (match l with | .ft20 => 4 | .ft40 => 2)
      else if tr = tr3_13 then (match l with | .ft20 => 2 | .ft40 => 1)
      else if tr = tr3_23 then (match l with | .ft20 => 3 | .ft40 => 0)
      else 0 := by
  rcases tr with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> cases l <;>
    simp [sampleMultiBayVessel, tr3_02, tr3_13, tr3_23, Subtype.ext_iff, Prod.mk.injEq,
      Fin.ext_iff] at hij ⊢

private lemma sampleVessel_reeferDemand (tr : Transport sampleMultiBayVessel.numLegs)
    (l : CargoLength) :
    sampleMultiBayVessel.toMPPInstance.reeferDemand tr l =
      if tr = tr3_02 then (match l with | .ft20 => 1 | .ft40 => 0)
      else if tr = tr3_13 then (match l with | .ft20 => 0 | .ft40 => 1)
      else 0 := by
  rcases tr with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> cases l <;>
    simp [sampleMultiBayVessel, tr3_02, tr3_13, Subtype.ext_iff, Prod.mk.injEq,
      Fin.ext_iff] at hij ⊢

private lemma sampleVessel_avgWeight (tr : Transport sampleMultiBayVessel.numLegs) :
    sampleMultiBayVessel.toMPPInstance.avgWeight tr =
      if tr = tr3_02 then 10
      else if tr = tr3_13 then 12
      else if tr = tr3_23 then 8
      else 0 := by
  rcases tr with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;>
    simp [sampleMultiBayVessel, tr3_02, tr3_13, tr3_23, Subtype.ext_iff, Prod.mk.injEq,
      Fin.ext_iff] at hij ⊢

private lemma loadTransports_three_zero :
    loadTransports sampleMultiBayVessel.numLegs ⟨0, by decide⟩ =
      {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩, tr3_02,
       ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
  decide

private lemma loadTransports_three_one :
    loadTransports sampleMultiBayVessel.numLegs ⟨1, by decide⟩ =
      {⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩, tr3_13} := by
  decide

private lemma loadTransports_three_two :
    loadTransports sampleMultiBayVessel.numLegs ⟨2, by decide⟩ = {tr3_23} := by
  decide

private lemma onboardTransports_three_zero :
    onboardTransports sampleMultiBayVessel.numLegs ⟨0, by decide⟩ =
      {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩, tr3_02,
       ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
  decide

private lemma onboardTransports_three_one :
    onboardTransports sampleMultiBayVessel.numLegs ⟨1, by decide⟩ =
      {tr3_02, ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
       ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩, tr3_13} := by
  decide

private lemma onboardTransports_three_two :
    onboardTransports sampleMultiBayVessel.numLegs ⟨2, by decide⟩ =
      {⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩, tr3_13, tr3_23} := by
  decide

private lemma onboardTransports_sampleVessel_three :
    onboardTransports sampleMultiBayVessel.numLegs
      ⟨3, by rw [sampleVessel_numLegs]; decide⟩ = ∅ := by
  decide

private lemma moveTransports_three_one :
    moveTransports sampleMultiBayVessel.numLegs ⟨1, by decide⟩ =
      {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
       ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩, tr3_13} := by
  decide

private lemma moveTransports_three_two :
    moveTransports sampleMultiBayVessel.numLegs ⟨2, by decide⟩ =
      {tr3_02, ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩, tr3_23} := by
  decide

private lemma sum_finset_two {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b : α} (f : α → β) :
    ∑ x ∈ ({a, b} : Finset α), f x = f a + (if a = b then 0 else f b) := by
  by_cases h : a = b <;> simp [h]

private lemma sum_finset_three {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} (f : α → β) :
    ∑ x ∈ ({a, b, c} : Finset α), f x =
      f a + (if b = a then 0 else f b) + (if c = a ∨ c = b then 0 else f c) := by
  by_cases hba : b = a
  · subst hba
    have h1 : ({b, b, c} : Finset α) = {b, c} := by ext x; simp
    rw [h1, sum_finset_two]
    by_cases hcb : c = b
    · subst hcb; simp
    · simp [hcb, Ne.symm hcb]
  · by_cases hca : c = a
    · subst hca
      have h1 : ({c, b, c} : Finset α) = {c, b} := by ext x; simp [or_comm]
      rw [h1, sum_finset_two]
      simp [hba, Ne.symm hba]
    · by_cases hcb : c = b
      · subst hcb
        have h1 : ({a, c, c} : Finset α) = {a, c} := by ext x; simp
        rw [h1, sum_finset_two]
        simp [hba, Ne.symm hba]
      · have h1 : ({a, b, c} : Finset α) = insert a (insert b {c}) := rfl
        have hb : b ∉ ({c} : Finset α) := by simp [Ne.symm hcb]
        have ha : a ∉ insert b ({c} : Finset α) := by simp [Ne.symm hba, Ne.symm hca]
        rw [h1, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
        simp [hba, hca, hcb, add_assoc]

private lemma sum_finset_four {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c d : α} (f : α → β) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x =
      f a + (if b = a then 0 else f b) + (if c = a ∨ c = b then 0 else f c) +
        (if d = a ∨ d = b ∨ d = c then 0 else f d) := by
  by_cases ha : a ∈ ({b, c, d} : Finset α)
  · have h1 : ({a, b, c, d} : Finset α) = {b, c, d} := Finset.insert_eq_of_mem ha
    rw [h1, sum_finset_three]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simp [eq_comm]
    · by_cases hba : b = a
      · subst hba; simp [eq_comm]
      · by_cases hdb : d = b
        · subst hdb; simp [hba, Ne.symm hba, add_comm]
        · by_cases hda : d = a
          · subst hda; simp [hba, Ne.symm hba, add_comm]
          · simp [hba, Ne.symm hba, hdb, hda, add_left_comm, add_assoc]
    · by_cases hba : b = a
      · subst hba; simp [eq_comm]
      · by_cases hca : c = a
        · subst hca; simp [hba, Ne.symm hba, add_comm]
        · by_cases hcb : c = b
          · subst hcb; simp [hba, Ne.symm hba, add_comm]
          · simp [hba, Ne.symm hba, hca, Ne.symm hca, hcb]; ac_rfl
  · have h1 : ({a, b, c, d} : Finset α) = insert a {b, c, d} := rfl
    rw [h1, Finset.sum_insert ha, sum_finset_three]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hab, hac, had⟩ := ha
    simp [Ne.symm hab, Ne.symm hac, Ne.symm had, add_assoc]

private lemma sum_three_eq {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → β) :
    ∑ x ∈ ({a, b, c} : Finset α), f x = f a + (f b + f c) := by
  have hb : b ∉ ({c} : Finset α) := Finset.notMem_singleton.mpr hbc
  have ha : a ∉ insert b ({c} : Finset α) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hab, hac]
  change ∑ x ∈ insert a (insert b {c}), f x = f a + (f b + f c)
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]

private lemma sum_four_eq {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : α → β) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + (f b + (f c + f d)) := by
  have ha : a ∉ ({b, c, d} : Finset α) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, had]
  change ∑ x ∈ insert a {b, c, d}, f x = f a + (f b + (f c + f d))
  rw [Finset.sum_insert ha, sum_three_eq hbc hbd hcd]

private lemma huniv_cargoLength : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl

private lemma huniv_sampleBays :
    (Finset.univ : Finset (Fin sampleMultiBayVessel.numBays)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp

private lemma hne_sampleBays :
    (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) ≠ ⟨1, by decide⟩ := by decide

private lemma huniv_sampleBlocks0 :
    (Finset.univ : Finset (Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨0, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1))) =
      {⟨0, by simp [sampleMultiBayVessel]⟩, ⟨1, by simp [sampleMultiBayVessel]⟩} := by
  decide

private lemma huniv_sampleBlocks1 :
    (Finset.univ : Finset (Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers
      (⟨1, by decide⟩ : Fin sampleMultiBayVessel.numBays) - 1))) =
      {⟨0, by simp [sampleMultiBayVessel]⟩, ⟨1, by simp [sampleMultiBayVessel]⟩,
       ⟨2, by simp [sampleMultiBayVessel]⟩} := by
  decide

private lemma sampleVessel_unique_alloc :
    SatisfiesUniqueAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p hp b k
  have hnat :
      (∑ tr ∈ loadTransports sampleMultiBayVessel.numLegs p,
        if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0) ≤ 1 := by
    revert p hp b k; decide
  have hbool : ∀ tr,
      boolToReal (sampleAllocationPlan.useBlock ⟨b, k⟩ tr) =
        ((if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 : ℕ) : ℝ) := by
    intro tr; cases h : sampleAllocationPlan.useBlock ⟨b, k⟩ tr <;> simp [boolToReal_def]
  simp_rw [hbool]
  exact_mod_cast hnat

private lemma sampleVessel_link_alloc :
    SatisfiesLinkAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro tr b k
  have hnat :
      (∑ l : CargoLength, sampleAllocationPlan.totalContainers ⟨b, k⟩ tr l) ≤
        20 * if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 := by
    revert tr b k; decide
  rw [sampleVessel_bigM]
  have hbool :
      boolToReal (sampleAllocationPlan.useBlock ⟨b, k⟩ tr) =
        ((if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 : ℕ) : ℝ) := by
    cases h : sampleAllocationPlan.useBlock ⟨b, k⟩ tr <;> simp [boolToReal_def]
  rw [hbool]
  exact_mod_cast hnat

private lemma sampleVessel_combinedVolume_alloc :
    SatisfiesCombinedVolumeAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro tr l
  revert tr l
  decide

private lemma sampleVessel_reeferVolume_alloc :
    SatisfiesReeferVolumeAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro tr l
  revert tr l
  decide

private lemma samplePlan_teuVolume_eq (l : CargoLength) :
    CargoLength.teuVolume l = ((match l with | .ft20 => 1 | .ft40 => 2 : ℕ) : ℝ) := by
  rw [CargoLength.teuVolume_def]
  cases l <;> simp

private lemma samplePlan_boolToReal_useBlock (b : Fin sampleMultiBayVessel.numBays)
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1))
    (tr : Transport sampleMultiBayVessel.numLegs) :
    boolToReal (sampleAllocationPlan.useBlock ⟨b, k⟩ tr) =
      ((if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 : ℕ) : ℝ) := by
  cases sampleAllocationPlan.useBlock ⟨b, k⟩ tr <;> simp [boolToReal_def]

private lemma sampleVessel_capacity_alloc :
    SatisfiesCapacityAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p b k
  have hnat :
      (∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
        ∑ l : CargoLength,
          (match l with | .ft20 => 1 | .ft40 => 2) *
            sampleAllocationPlan.totalContainers ⟨b, k⟩ tr l) ≤
      (sampleMultiBayVessel.volCap[b.1]?.getD [])[k.1]?.getD 0 *
        ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
          if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 := by
    revert p b k; decide
  rw [DiscreteMPPInstance.toMPPInstance_volCap]
  simp_rw [samplePlan_teuVolume_eq, samplePlan_boolToReal_useBlock]
  exact_mod_cast hnat

private lemma sampleVessel_reeferCapacity_alloc :
    SatisfiesReeferCapacityAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p b k
  have hnat :
      (∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
        ∑ l : CargoLength, sampleAllocationPlan.reeferContainers ⟨b, k⟩ tr l) ≤
      (sampleMultiBayVessel.reeferCap[b.1]?.getD [])[k.1]?.getD 0 *
        ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
          if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 := by
    revert p b k; decide
  simp_rw [DiscreteMPPInstance.toMPPInstance_reeferCap, samplePlan_boolToReal_useBlock]
  exact_mod_cast hnat

private lemma sampleVessel_weightCapacity_alloc :
    SatisfiesWeightCapacityAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p b k
  have hnat :
      (∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
        ∑ l : CargoLength,
          (sampleMultiBayVessel.avgWeight.getD tr.1.1.1 []).getD tr.1.2.1 0 *
            sampleAllocationPlan.totalContainers ⟨b, k⟩ tr l) ≤
      (sampleMultiBayVessel.weightCap[b.1]?.getD [])[k.1]?.getD 0 *
        ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
          if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 := by
    revert p b k; decide
  simp_rw [DiscreteMPPInstance.toMPPInstance_avgWeight,
    DiscreteMPPInstance.toMPPInstance_weightCap, samplePlan_boolToReal_useBlock]
  exact_mod_cast hnat

private lemma sampleVessel_makespan_alloc :
    SatisfiesMakespanAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p hp1 hp2 bp hbp
  rcases bp with ⟨u, v⟩
  simp only [mem_adjacentBayPairs_iff] at hbp
  fin_cases u <;> fin_cases v <;> simp at hbp
  have hnat :
      (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p, ∑ l : CargoLength,
            sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr l) +
        ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p, ∑ l : CargoLength,
            sampleAllocationPlan.totalContainers ⟨⟨1, by decide⟩, k⟩ tr l ≤ 10 := by
    revert p; decide
  have hcast :
      ((∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p, ∑ l : CargoLength,
            (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr l : ℝ)) +
        ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p, ∑ l : CargoLength,
            (sampleAllocationPlan.totalContainers ⟨⟨1, by decide⟩, k⟩ tr l : ℝ)) ≤ 10 := by
    exact_mod_cast hnat
  have h50 : (50 : ℝ) ≤ sampleMultiBayVessel.toMPPInstance.maxCraneMakespan p := by
    have h := MPPInstance.maxLongCrane_le_maxCraneMakespan sampleMultiBayVessel.toMPPInstance p
    rw [sampleVessel_maxLongCrane] at h
    exact h
  exact (le_trans hcast (by norm_num)).trans h50

private def sampleAllocBayWeightNat
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) : ℕ :=
  ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
    ∑ l : CargoLength,
      ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
        (sampleMultiBayVessel.avgWeight.getD tr.1.1.1 []).getD tr.1.2.1 0 *
          sampleAllocationPlan.totalContainers ⟨b, k⟩ tr l

private lemma sampleAllocBayWeight_eq
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    AllocationPlan.bayOnboardWeight sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan p b = (sampleAllocBayWeightNat p b : ℝ) := by
  rw [AllocationPlan.bayOnboardWeight_def]
  simp_rw [DiscreteMPPInstance.toMPPInstance_avgWeight]
  unfold sampleAllocBayWeightNat
  push_cast
  rfl

private lemma sampleAllocBayWeightNat_val
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    sampleAllocBayWeightNat p b =
      if (p.1 = 0 ∨ p.1 = 1) ∧ b.1 = 0 then 70
      else if p.1 = 1 ∧ b.1 = 1 then 48
      else if p.1 = 2 ∧ b.1 = 1 then 72
      else 0 := by
  revert p b; decide

private lemma sampleVessel_trim_alloc :
    SatisfiesTrimAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro p hp
  erw [huniv_sampleBays, Finset.sum_pair hne_sampleBays]
  simp_rw [sampleAllocBayWeight_eq, sampleAllocBayWeightNat_val]
  rcases p with ⟨pi, hpi⟩
  have hpi4 : pi < 4 := hpi
  obtain rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
  · simp [MPPInstance.mem_loadPorts_iff] at hp
  · rw [sampleVessel_bayMidPos0, sampleVessel_bayMidPos1,
      sampleVessel_lcgLower, sampleVessel_lcgUpper]
    simp only [↓reduceIte, one_ne_zero, or_true, true_and, and_self]
    norm_num
  · rw [sampleVessel_bayMidPos0, sampleVessel_bayMidPos1,
      sampleVessel_lcgLower, sampleVessel_lcgUpper]
    simp only [↓reduceIte, one_ne_zero, and_self]
    norm_num
  · rw [MPPInstance.mem_loadPorts_iff] at hp
    have hle := hp.2.1
    dsimp only at hle
    have hnum : sampleMultiBayVessel.numLegs = 3 := rfl
    omega

private lemma sampleVessel_bending_alloc :
    SatisfiesBendingAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  intro b p hp
  simp_rw [sampleAllocBayWeight_eq, sampleAllocBayWeightNat_val]
  fin_cases b
  · have hf0 :
        foreBays sampleMultiBayVessel.numBays ⟨0, by decide⟩ = {⟨0, by decide⟩} := by
      ext u; fin_cases u <;> simp [mem_foreBays_iff, Fin.le_def, Fin.ext_iff]
    erw [hf0, Finset.sum_singleton]
    rcases p with ⟨pi, hpi⟩
    have hpi4 : pi < 4 := hpi
    obtain rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
    · simp [MPPInstance.mem_loadPorts_iff] at hp
    · rw [sampleVessel_bmLower, sampleVessel_bmUpper]
      repeat rw [sampleVessel_longDist]
      repeat rw [sampleVessel_buoyancy]
      simp only [↓reduceIte, or_true, and_self]
      norm_num
    · rw [sampleVessel_bmLower, sampleVessel_bmUpper]
      repeat rw [sampleVessel_longDist]
      repeat rw [sampleVessel_buoyancy]
      dsimp only
      norm_num
    · rw [MPPInstance.mem_loadPorts_iff] at hp
      have hle := hp.2.1
      dsimp only at hle
      have hnum : sampleMultiBayVessel.numLegs = 3 := rfl
      omega
  · have hf1 :
        foreBays sampleMultiBayVessel.numBays ⟨1, by decide⟩ =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext u; fin_cases u <;> simp [mem_foreBays_iff, Fin.le_def, Fin.ext_iff]
    erw [hf1, Finset.sum_pair hne_sampleBays]
    rcases p with ⟨pi, hpi⟩
    have hpi4 : pi < 4 := hpi
    obtain rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
    · simp [MPPInstance.mem_loadPorts_iff] at hp
    · rw [sampleVessel_bmLower, sampleVessel_bmUpper]
      repeat rw [sampleVessel_longDist]
      repeat rw [sampleVessel_buoyancy]
      simp only [↓reduceIte, one_ne_zero, or_true, true_and, and_self]
      norm_num
    · rw [sampleVessel_bmLower, sampleVessel_bmUpper]
      repeat rw [sampleVessel_longDist]
      repeat rw [sampleVessel_buoyancy]
      simp only [↓reduceIte, one_ne_zero, false_and, and_self]
      norm_num
    · rw [MPPInstance.mem_loadPorts_iff] at hp
      have hle := hp.2.1
      dsimp only at hle
      have hnum : sampleMultiBayVessel.numLegs = 3 := rfl
      omega

/-- **Intended-Domain Allocation Feasibility**: `sampleAllocationPlan` satisfies every constraint
of the combined-demand Allocation MIP model (`IsFeasibleAllocation`) on
`sampleMultiBayVessel.toMPPInstance`. -/
theorem sampleMultiBayVessel_allocation_feasible :
    IsFeasibleAllocation sampleMultiBayVessel.toMPPInstance sampleAllocationPlan :=
  ⟨sampleVessel_unique_alloc, sampleVessel_link_alloc, sampleVessel_combinedVolume_alloc,
   sampleVessel_reeferVolume_alloc, sampleVessel_capacity_alloc,
   sampleVessel_reeferCapacity_alloc, sampleVessel_weightCapacity_alloc,
   sampleVessel_makespan_alloc, sampleVessel_trim_alloc, sampleVessel_bending_alloc⟩

private lemma samplePlan_toTemplate_useBlock
    (b : Fin sampleMultiBayVessel.numBays)
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1))
    (tr : Transport sampleMultiBayVessel.numLegs) :
    sampleAllocationPlan.toTemplatePlan.useBlock ⟨b, k⟩ tr =
      sampleAllocationPlan.useBlock ⟨b, k⟩ tr := rfl

private lemma samplePlan_toTemplate_boolToReal
    (b : Fin sampleMultiBayVessel.numBays)
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1))
    (tr : Transport sampleMultiBayVessel.numLegs) :
    boolToReal (sampleAllocationPlan.toTemplatePlan.useBlock ⟨b, k⟩ tr) =
      ((if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 : ℕ) : ℝ) := by
  rw [samplePlan_toTemplate_useBlock]
  cases h : sampleAllocationPlan.useBlock ⟨b, k⟩ tr <;> simp [boolToReal_def]

private lemma sampleVessel_link_template :
    SatisfiesLinkTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  intro tr
  have hnat :
      (∑ l : CargoLength,
        (match l with | .ft20 => 1 | .ft40 => 2) *
          (sampleMultiBayVessel.toMPPInstance.regDemand tr l +
            sampleMultiBayVessel.toMPPInstance.reeferDemand tr l)) ≤
      20 * ∑ b : Fin sampleMultiBayVessel.numBays,
        ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
          if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 := by
    simp only [DiscreteMPPInstance.toMPPInstance_regDemand,
      DiscreteMPPInstance.toMPPInstance_reeferDemand]
    revert tr; decide
  rw [sampleVessel_bigM]
  simp_rw [samplePlan_teuVolume_eq, samplePlan_toTemplate_boolToReal]
  exact_mod_cast hnat

private lemma sampleTemplateBayMoves_eq
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    3 * (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
      ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
        sampleMultiBayVessel.toMPPInstance.estCraneOps ⟨b, k⟩ *
          boolToReal (sampleAllocationPlan.toTemplatePlan.useBlock ⟨b, k⟩ tr)) =
    ((∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
      ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
        2 * (sampleMultiBayVessel.volCap[b.1]?.getD [])[k.1]?.getD 0 *
          if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0 : ℕ) : ℝ) := by
  simp_rw [samplePlan_toTemplate_boolToReal, MPPInstance.estCraneOps_def,
    DiscreteMPPInstance.toMPPInstance_volCap, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun tr _ => ?_
  simp only [List.getD_eq_getElem?_getD]
  ring

private lemma sampleVessel_makespan_template :
    SatisfiesMakespanTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  intro p hp1 hp2 bp hbp
  rcases bp with ⟨u, v⟩
  simp only [mem_adjacentBayPairs_iff] at hbp
  rcases u with ⟨ui, hui⟩
  rcases v with ⟨vi, hvi⟩
  have hui2 : ui < 2 := hui
  have hvi2 : vi < 2 := hvi
  have huv : ui = 0 ∧ vi = 1 := by
    have : ui + 1 = vi := hbp
    omega
  rcases huv with ⟨rfl, rfl⟩
  have hu0 : (⟨0, hui⟩ : Fin sampleMultiBayVessel.numBays) = ⟨0, by decide⟩ := rfl
  have hv1 : (⟨1, hvi⟩ : Fin sampleMultiBayVessel.numBays) = ⟨1, by decide⟩ := rfl
  rw [hu0, hv1]
  have hnat :
      (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
            2 * (sampleMultiBayVessel.volCap[0]?.getD [])[k.1]?.getD 0 *
              (if sampleAllocationPlan.useBlock ⟨⟨0, by decide⟩, k⟩ tr then 1 else 0)) +
        ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ - 1),
          ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
            2 * (sampleMultiBayVessel.volCap[1]?.getD [])[k.1]?.getD 0 *
              (if sampleAllocationPlan.useBlock ⟨⟨1, by decide⟩, k⟩ tr then (1 : ℕ) else 0) ≤
        32 := by
    revert p; decide
  set lhs :=
    (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
        ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
          sampleMultiBayVessel.toMPPInstance.estCraneOps ⟨⟨0, by decide⟩, k⟩ *
            boolToReal (sampleAllocationPlan.toTemplatePlan.useBlock
              ⟨⟨0, by decide⟩, k⟩ tr)) +
      ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ - 1),
        ∑ tr ∈ moveTransports sampleMultiBayVessel.numLegs p,
          sampleMultiBayVessel.toMPPInstance.estCraneOps ⟨⟨1, by decide⟩, k⟩ *
            boolToReal (sampleAllocationPlan.toTemplatePlan.useBlock
              ⟨⟨1, by decide⟩, k⟩ tr)
  have hmul3 : 3 * lhs ≤ 32 := by
    dsimp only [lhs]
    rw [mul_add, sampleTemplateBayMoves_eq p ⟨0, by decide⟩,
      sampleTemplateBayMoves_eq p ⟨1, by decide⟩]
    exact_mod_cast hnat
  have hlhs : lhs ≤ 32 / 3 := by
    have h32 : (32 : ℝ) = 3 * (32 / 3) := by norm_num
    rw [h32] at hmul3
    exact le_of_mul_le_mul_left hmul3 (by norm_num)
  have h50 : (50 : ℝ) ≤ sampleMultiBayVessel.toMPPInstance.maxCraneMakespan p := by
    have h := MPPInstance.maxLongCrane_le_maxCraneMakespan sampleMultiBayVessel.toMPPInstance p
    rw [sampleVessel_maxLongCrane] at h
    exact h
  exact (le_trans hlhs (by norm_num)).trans h50

private def sampleTemplateBayWeightNat
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) : ℕ :=
  ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
    ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
      (sampleMultiBayVessel.avgWeight.getD tr.1.1.1 []).getD tr.1.2.1 0 *
        (sampleMultiBayVessel.volCap.getD b.1 []).getD k.1 0 *
        if sampleAllocationPlan.useBlock ⟨b, k⟩ tr then 1 else 0

private lemma sampleTemplateBayWeight_eq
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
      ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p,
        sampleMultiBayVessel.toMPPInstance.avgWeight tr *
          sampleMultiBayVessel.toMPPInstance.volCap ⟨b, k⟩ *
          boolToReal (sampleAllocationPlan.toTemplatePlan.useBlock ⟨b, k⟩ tr)) =
    (sampleTemplateBayWeightNat p b : ℝ) := by
  simp_rw [samplePlan_toTemplate_boolToReal, DiscreteMPPInstance.toMPPInstance_avgWeight,
    DiscreteMPPInstance.toMPPInstance_volCap]
  unfold sampleTemplateBayWeightNat
  push_cast
  rfl

private lemma sampleTemplateBayWeightNat_le
    (p : Fin (sampleMultiBayVessel.numLegs + 1))
    (b : Fin sampleMultiBayVessel.numBays) :
    sampleTemplateBayWeightNat p b ≤ 200 := by
  revert p b; decide

private lemma sampleVessel_trim_template :
    SatisfiesTrimTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  intro p _hp
  erw [huniv_sampleBays, Finset.sum_pair hne_sampleBays]
  simp_rw [sampleTemplateBayWeight_eq]
  rw [sampleVessel_bayMidPos0, sampleVessel_bayMidPos1,
    sampleVessel_lcgLower, sampleVessel_lcgUpper]
  have h0 : (0 : ℝ) ≤ (sampleTemplateBayWeightNat p ⟨1, by decide⟩ : ℝ) :=
    Nat.cast_nonneg _
  have h1 : (sampleTemplateBayWeightNat p ⟨1, by decide⟩ : ℝ) ≤ 200 :=
    Nat.cast_le.mpr (sampleTemplateBayWeightNat_le p ⟨1, by decide⟩)
  exact ⟨by linarith, by linarith⟩

private lemma sampleVessel_bending_template :
    SatisfiesBendingTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  intro p _hp b
  simp_rw [sampleTemplateBayWeight_eq]
  fin_cases b
  · have hf0 :
        foreBays sampleMultiBayVessel.numBays ⟨0, by decide⟩ = {⟨0, by decide⟩} := by
      ext u; fin_cases u <;> simp [mem_foreBays_iff, Fin.le_def, Fin.ext_iff]
    erw [hf0, Finset.sum_singleton]
    rw [sampleVessel_longDist, sampleVessel_buoyancy,
      sampleVessel_bmLower, sampleVessel_bmUpper]
    norm_num
  · have hf1 :
        foreBays sampleMultiBayVessel.numBays ⟨1, by decide⟩ =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext u; fin_cases u <;> simp [mem_foreBays_iff, Fin.le_def, Fin.ext_iff]
    erw [hf1, Finset.sum_pair hne_sampleBays]
    repeat rw [sampleVessel_longDist]
    rw [sampleVessel_bmLower, sampleVessel_bmUpper]
    repeat rw [sampleVessel_buoyancy]
    simp only [↓reduceIte, one_ne_zero, false_and, and_self]
    have h0 : (0 : ℝ) ≤ (sampleTemplateBayWeightNat p ⟨0, by decide⟩ : ℝ) :=
      Nat.cast_nonneg _
    have h1 : (sampleTemplateBayWeightNat p ⟨0, by decide⟩ : ℝ) ≤ 200 :=
      Nat.cast_le.mpr (sampleTemplateBayWeightNat_le p ⟨0, by decide⟩)
    exact ⟨by linarith, by linarith⟩

private lemma samplePlan_irredundant_aux
    (b : Fin sampleMultiBayVessel.numBays)
    (k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1))
    (tr : Transport sampleMultiBayVessel.numLegs) :
    (∀ l : CargoLength,
      sampleMultiBayVessel.toMPPInstance.regDemand tr l +
        sampleMultiBayVessel.toMPPInstance.reeferDemand tr l = 0) →
    sampleAllocationPlan.useBlock ⟨b, k⟩ tr = false := by
  revert b k tr; decide

private lemma sampleVessel_irredundant_template :
    IsIrredundantTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  intro tr hzero ⟨b, k⟩
  rw [samplePlan_toTemplate_useBlock, samplePlan_irredundant_aux b k tr hzero]

/-- **Intended-Domain Template & Irredundancy Feasibility**: the induced template plan
`sampleAllocationPlan.toTemplatePlan` is both feasible (`IsFeasibleTemplate`) and irredundant
(`IsIrredundantTemplate`) on `sampleMultiBayVessel.toMPPInstance`. -/
theorem sampleMultiBayVessel_template_feasible :
    IsFeasibleTemplate sampleMultiBayVessel.toMPPInstance sampleAllocationPlan.toTemplatePlan ∧
    IsIrredundantTemplate sampleMultiBayVessel.toMPPInstance
      sampleAllocationPlan.toTemplatePlan := by
  rcases allocation_satisfies_template_capacities sampleMultiBayVessel.toMPPInstance
    sampleAllocationPlan sampleVessel_combinedVolume_alloc sampleVessel_reeferVolume_alloc
    sampleVessel_capacity_alloc sampleVessel_reeferCapacity_alloc
    sampleVessel_weightCapacity_alloc with ⟨hvol, hrf, hwt⟩
  exact ⟨⟨sampleVessel_unique_alloc, sampleVessel_link_template, hvol, hrf, hwt,
    sampleVessel_makespan_template, sampleVessel_trim_template, sampleVessel_bending_template⟩,
    sampleVessel_irredundant_template⟩

/-! ### Counterexamples to Literal Displayed Equations in Section 4.2 -/

/-- **General Incompatibility of Literal Volume and Reefer Balance**: whenever
`regDemand tr l < reeferDemand tr l`, no `AllocationPlan` can simultaneously satisfy literal
`SatisfiesVolumeAlloc` ($\sum_{b,k} (y + z) = D$) and `SatisfiesReeferVolumeAlloc`
($\sum_{b,k} z = R$), because $z \le y + z$ forces $R \le D$. -/
theorem not_satisfiesVolumeAlloc_and_reefer_of_reg_lt_reefer {n m : ℕ} (inst : MPPInstance n m)
    (tr : Transport n) (l : CargoLength) (hlt : inst.regDemand tr l < inst.reeferDemand tr l)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hvol : SatisfiesVolumeAlloc inst sol) (hrf : SatisfiesReeferVolumeAlloc inst sol) : False := by
  have hv := hvol tr l
  have hr := hrf tr l
  have hle :
      (∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), sol.reeferContainers ⟨b, k⟩ tr l) ≤
      ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), sol.totalContainers ⟨b, k⟩ tr l :=
    Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ Nat.le_add_left _ _
  omega

/-- **Concrete Counterexample to Literal Volume Demand Balance**: on `sampleMultiBayVessel`, the
feasible allocation plan `sampleAllocationPlan` falsifies literal `SatisfiesVolumeAlloc` (and
hence `IsFeasibleAllocationLiteral`), because transport `(0, 2)` has $D^{20'}_{0,2} = 4$ regular
and $R^{20'}_{0,2} = 1$ reefer containers, so total stowed containers equal $5 \ne 4$. -/
theorem sampleMultiBayVessel_not_literal_volume_alloc :
    ¬ SatisfiesVolumeAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan ∧
    ¬ IsFeasibleAllocationLiteral sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  have hnot : ¬ SatisfiesVolumeAlloc sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
    intro hvol
    have h0 := hvol tr3_02 .ft20
    have hsum :
        (∑ b : Fin sampleMultiBayVessel.numBays,
          ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers b - 1),
            sampleAllocationPlan.totalContainers ⟨b, k⟩ tr3_02 .ft20) = 5 := by
      decide
    have hreg : sampleMultiBayVessel.toMPPInstance.regDemand tr3_02 .ft20 = 4 := rfl
    omega
  exact ⟨hnot, fun hfeas ↦ hnot hfeas.2.2.1⟩

/-- **Concrete Counterexample to Literal Bending Moment Parenthesization**: on
`sampleMultiBayVessel`, `sampleAllocationPlan` falsifies `SatisfiesBendingAllocLiteral` (and hence
`IsFeasibleAllocationLiteral`), because at bay `1` and load port `1` (`foreBays = {0, 1}`,
`longDist 0 1 = 1`), placing `-Z_{1,0} = -10` inside the triple sum over `2` blocks, `2` cargo
lengths, and `4` onboard transports subtracts `160` instead of `10`, yielding `-90 < -20`. -/
theorem sampleMultiBayVessel_not_literal_bending_alloc :
    ¬ SatisfiesBendingAllocLiteral sampleMultiBayVessel.toMPPInstance sampleAllocationPlan ∧
    ¬ IsFeasibleAllocationLiteral sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
  have hnot :
      ¬ SatisfiesBendingAllocLiteral sampleMultiBayVessel.toMPPInstance sampleAllocationPlan := by
    intro hbm
    let p1 : Fin (sampleMultiBayVessel.numLegs + 1) := ⟨1, by decide⟩
    let b1 : Fin sampleMultiBayVessel.numBays := ⟨1, by decide⟩
    have hp1 : p1 ∈ sampleMultiBayVessel.toMPPInstance.loadPorts := by
      rw [MPPInstance.mem_loadPorts_iff]
      refine ⟨by decide, by decide, ?_⟩
      have hpos :
          0 < ∑ tr ∈ loadTransports sampleMultiBayVessel.numLegs p1, ∑ l : CargoLength,
            (sampleMultiBayVessel.toMPPInstance.regDemand tr l +
              sampleMultiBayVessel.toMPPInstance.reeferDemand tr l) := by
        decide
      exact hpos
    have hlo := (hbm b1 p1 hp1).1
    have hf1 : foreBays sampleMultiBayVessel.numBays b1 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext u; fin_cases u <;> simp [mem_foreBays_iff, Fin.le_def, Fin.ext_iff, b1]
    rw [hf1, Finset.sum_pair hne_sampleBays] at hlo
    have hterm0 :
        sampleMultiBayVessel.toMPPInstance.longDist ⟨0, by decide⟩ b1 *
          ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ _l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              (sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr _l : ℝ) -
                sampleMultiBayVessel.toMPPInstance.buoyancy p1 ⟨0, by decide⟩) = -90 := by
      rw [sampleVessel_longDist, sampleVessel_buoyancy]
      have hcard :
          (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ _l : CargoLength, ∑ _tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              (10 : ℝ)) = 160 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hhc : sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1 = 2 := rfl
        have hcl : Fintype.card CargoLength = 2 := rfl
        have hob : (onboardTransports sampleMultiBayVessel.numLegs p1).card = 4 := by decide
        rw [hhc, hcl, hob]
        norm_num
      have hwt :
          (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr l : ℝ)) = 70 := by
        have hsum :
            (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
              ∑ l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
                sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                  (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr l : ℝ)) =
            AllocationPlan.bayOnboardWeight sampleMultiBayVessel.toMPPInstance
              sampleAllocationPlan p1 ⟨0, by decide⟩ := rfl
        rw [hsum, sampleAllocBayWeight_eq, sampleAllocBayWeightNat_val]
        norm_num
      have hsplit :
          (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ _l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              (sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr _l : ℝ) - 10)) =
          (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                (sampleAllocationPlan.totalContainers ⟨⟨0, by decide⟩, k⟩ tr l : ℝ)) -
          (∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨0, by decide⟩ - 1),
            ∑ _l : CargoLength, ∑ _tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              (10 : ℝ)) := by
        simp only [Finset.sum_sub_distrib]
      rw [hsplit, hwt, hcard]
      norm_num
    have hterm1 :
        sampleMultiBayVessel.toMPPInstance.longDist ⟨1, by decide⟩ b1 *
          ∑ k : Fin (sampleMultiBayVessel.toMPPInstance.hatchCovers ⟨1, by decide⟩ - 1),
            ∑ _l : CargoLength, ∑ tr ∈ onboardTransports sampleMultiBayVessel.numLegs p1,
              (sampleMultiBayVessel.toMPPInstance.avgWeight tr *
                (sampleAllocationPlan.totalContainers ⟨⟨1, by decide⟩, k⟩ tr _l : ℝ) -
                sampleMultiBayVessel.toMPPInstance.buoyancy p1 ⟨1, by decide⟩) = 0 := by
      rw [sampleVessel_longDist]
      simp [b1]
    rw [sampleVessel_bmLower, hterm0, hterm1] at hlo
    norm_num at hlo
  exact ⟨hnot, fun hfeas ↦ hnot hfeas.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2408_08224
