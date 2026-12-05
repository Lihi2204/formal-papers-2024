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

public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2408_08224.TemplateModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete MPP Decision Problem and Paper's 3-Port Reduction from Partition

Formalizes the discrete decision problem for Template Planning (`DiscreteMPPInstance`,
`templateFeasibleLanguage`, `irredundantTemplateFeasibleLanguage`), the paper's 3-port zero-weight
reduction from two-way positive integer partitioning (`partitionToTemplatePaper`, Section 4.4 of
`arXiv:2408.08224v1`), its soundness theorem
(`mem_posPartitionLanguage_imp_mem_irredundantTemplateFeasibleLanguage`), a concrete yes-instance
witness (`[5, 5, 2, 2]`), and a compiling counterexample (`[3, 1]`) showing that the 3-port
construction is not complete even under zero-demand variable fixing.

## Main declarations

- `Papers.arxiv_2408_08224.DiscreteMPPInstance`, `DiscreteMPPInstance.toMPPInstance`:
  integer/natural-number representation of MPP instances and its canonical embedding into
  `MPPInstance`.
- `Papers.arxiv_2408_08224.templateFeasibleLanguage`,
  `irredundantTemplateFeasibleLanguage`: decision languages of feasible and irredundant-feasible
  template planning instances.
- `Papers.arxiv_2408_08224.partitionToTemplatePaper`,
  `mem_posPartitionLanguage_imp_mem_irredundantTemplateFeasibleLanguage`: the paper's 3-port
  zero-weight reduction and its soundness into `irredundantTemplateFeasibleLanguage`.
- `Papers.arxiv_2408_08224.partitionToTemplatePaper_witness_5522`,
  `partitionToTemplatePaper_counterexample_31`: concrete yes-instance witness and `[3, 1]`
  completeness counterexample.

## Source correspondence

- `sections/04_model.tex`:
  reduction from set partitioning to template planning.

## Formalization Notes

- Section 4.4: in the 3-port zero-weight reduction with
  $D_{1,2} = D_{1,3} = \frac{1}{2}\sum_{s \in S} s$, constraints `\label{unique}`--`\label{bending}`
  aggregate volume capacity per port across all onboard transports rather than per transport.
  Consequently, even when zero-demand transports are fixed to zero (`IsIrredundantTemplate`), the
  non-partitionable input $S = [3, 1]$ admits the feasible assignment $x^{(0,0)}_{1,3} = 1$,
  $x^{(0,1)}_{1,2} = 1$ (`partitionToTemplatePaper_counterexample_31`), because at port $1$ both
  transports pool capacity $3 + 1 = 4 \ge 2 + 2$ while at port $2$ only $(1, 3)$ remains onboard
  ($3 \ge 2$). `StrictReduction.lean` repairs this via a 4-port reduction into
  `templateFeasibleLanguage` and `irredundantTemplateFeasibleLanguage`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08224

open Computability

/-! ### Discrete MPP Instance Carrier and Decision Languages -/

/-- Finite-list discrete/integer representation of a Master Planning Problem instance, suitable
for binary encoding and Turing-machine complexity reductions. -/
@[ext]
structure DiscreteMPPInstance : Type where
  /-- Number of voyage legs $n$ (so ports are $P = \{0, 1, \dots, n\}$). -/
  numLegs : ℕ
  /-- Number of vessel bays $m$. -/
  numBays : ℕ
  /-- Hatch cover counts $\mathrm{HC}_b$ per bay $b$. -/
  hatchCovers : List ℕ
  /-- Regular $20'$ container demand $D^{20'}_{i,j}$. -/
  regDemand20 : List (List ℕ)
  /-- Regular $40'$ container demand $D^{40'}_{i,j}$. -/
  regDemand40 : List (List ℕ)
  /-- Reefer $20'$ container demand $R^{20'}_{i,j}$. -/
  reeferDemand20 : List (List ℕ)
  /-- Reefer $40'$ container demand $R^{40'}_{i,j}$. -/
  reeferDemand40 : List (List ℕ)
  /-- Average container weight $\bar{W}_{i,j}$ (tonnes). -/
  avgWeight : List (List ℕ)
  /-- Average longitudinal position $L_b$ (meters) of bay $b$. -/
  bayMidPos : List ℕ
  /-- Fore longitudinal position $F_b$ (meters) of bay $b$. -/
  bayForePos : List ℕ
  /-- Longitudinal distance $\mathrm{LD}^{b'}_b$ (meters). -/
  longDist : List (List ℕ)
  /-- Buoyancy force $Z_{p,b}$ at port $p$ and bay $b$. -/
  buoyancy : List (List ℕ)
  /-- Block slot capacity $C^{(b,k)}_V$ (TEU). -/
  volCap : List (List ℕ)
  /-- Block reefer capacity $C^{(b,k)}_R$ (containers). -/
  reeferCap : List (List ℕ)
  /-- Block weight capacity $C^{(b,k)}_W$ (tonnes). -/
  weightCap : List (List ℕ)
  /-- Data crane makespan bound $Y_p$ (moves) at port $p$. -/
  maxLongCrane : List ℕ
  /-- Positive part of lower LCG bound $\underline{\mathrm{LCG}}_p$. -/
  lcgLowerPos : List ℕ
  /-- Negative part of lower LCG bound $\underline{\mathrm{LCG}}_p$. -/
  lcgLowerNeg : List ℕ
  /-- Positive part of upper LCG bound $\overline{\mathrm{LCG}}_p$. -/
  lcgUpperPos : List ℕ
  /-- Negative part of upper LCG bound $\overline{\mathrm{LCG}}_p$. -/
  lcgUpperNeg : List ℕ
  /-- Positive part of lower bending moment bound $\underline{\mathrm{BM}}_b$. -/
  bmLowerPos : List ℕ
  /-- Negative part of lower bending moment bound $\underline{\mathrm{BM}}_b$. -/
  bmLowerNeg : List ℕ
  /-- Positive part of upper bending moment bound $\overline{\mathrm{BM}}_b$. -/
  bmUpperPos : List ℕ
  /-- Negative part of upper bending moment bound $\overline{\mathrm{BM}}_b$. -/
  bmUpperNeg : List ℕ
  /-- Big-$M$ linking constant. -/
  bigM : ℕ
  deriving DecidableEq, Repr

/-- Canonical embedding of a `DiscreteMPPInstance` into `MPPInstance`. -/
def DiscreteMPPInstance.toMPPInstance (d : DiscreteMPPInstance) :
    MPPInstance d.numLegs d.numBays where
  hatchCovers b := d.hatchCovers.getD b.1 0
  regDemand tr l :=
    match l with
    | .ft20 => (d.regDemand20.getD tr.1.1.1 []).getD tr.1.2.1 0
    | .ft40 => (d.regDemand40.getD tr.1.1.1 []).getD tr.1.2.1 0
  reeferDemand tr l :=
    match l with
    | .ft20 => (d.reeferDemand20.getD tr.1.1.1 []).getD tr.1.2.1 0
    | .ft40 => (d.reeferDemand40.getD tr.1.1.1 []).getD tr.1.2.1 0
  avgWeight tr := ((d.avgWeight.getD tr.1.1.1 []).getD tr.1.2.1 0 : ℝ)
  bayMidPos b := (d.bayMidPos.getD b.1 0 : ℝ)
  bayForePos b := (d.bayForePos.getD b.1 0 : ℝ)
  longDist b' b := ((d.longDist.getD b'.1 []).getD b.1 0 : ℝ)
  buoyancy p b := ((d.buoyancy.getD p.1 []).getD b.1 0 : ℝ)
  volCap bk := ((d.volCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ)
  reeferCap bk := ((d.reeferCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ)
  weightCap bk := ((d.weightCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ)
  maxLongCrane p := (d.maxLongCrane.getD p.1 0 : ℝ)
  lcgLower p := (d.lcgLowerPos.getD p.1 0 : ℝ) - (d.lcgLowerNeg.getD p.1 0 : ℝ)
  lcgUpper p := (d.lcgUpperPos.getD p.1 0 : ℝ) - (d.lcgUpperNeg.getD p.1 0 : ℝ)
  bmLower b := (d.bmLowerPos.getD b.1 0 : ℝ) - (d.bmLowerNeg.getD b.1 0 : ℝ)
  bmUpper b := (d.bmUpperPos.getD b.1 0 : ℝ) - (d.bmUpperNeg.getD b.1 0 : ℝ)
  bigM := (d.bigM : ℝ)

@[simp] lemma DiscreteMPPInstance.toMPPInstance_hatchCovers (d : DiscreteMPPInstance)
    (b : Fin d.numBays) :
    d.toMPPInstance.hatchCovers b = d.hatchCovers.getD b.1 0 := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_regDemand (d : DiscreteMPPInstance)
    (tr : Transport d.numLegs) (l : CargoLength) :
    d.toMPPInstance.regDemand tr l =
      match l with
      | .ft20 => (d.regDemand20.getD tr.1.1.1 []).getD tr.1.2.1 0
      | .ft40 => (d.regDemand40.getD tr.1.1.1 []).getD tr.1.2.1 0 := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_reeferDemand (d : DiscreteMPPInstance)
    (tr : Transport d.numLegs) (l : CargoLength) :
    d.toMPPInstance.reeferDemand tr l =
      match l with
      | .ft20 => (d.reeferDemand20.getD tr.1.1.1 []).getD tr.1.2.1 0
      | .ft40 => (d.reeferDemand40.getD tr.1.1.1 []).getD tr.1.2.1 0 := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_avgWeight (d : DiscreteMPPInstance)
    (tr : Transport d.numLegs) :
    d.toMPPInstance.avgWeight tr = ((d.avgWeight.getD tr.1.1.1 []).getD tr.1.2.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_bayMidPos (d : DiscreteMPPInstance)
    (b : Fin d.numBays) :
    d.toMPPInstance.bayMidPos b = (d.bayMidPos.getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_bayForePos (d : DiscreteMPPInstance)
    (b : Fin d.numBays) :
    d.toMPPInstance.bayForePos b = (d.bayForePos.getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_longDist (d : DiscreteMPPInstance)
    (b' b : Fin d.numBays) :
    d.toMPPInstance.longDist b' b = ((d.longDist.getD b'.1 []).getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_buoyancy (d : DiscreteMPPInstance)
    (p : Fin (d.numLegs + 1)) (b : Fin d.numBays) :
    d.toMPPInstance.buoyancy p b = ((d.buoyancy.getD p.1 []).getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_volCap (d : DiscreteMPPInstance)
    (bk : Block d.numBays d.toMPPInstance.hatchCovers) :
    d.toMPPInstance.volCap bk = ((d.volCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_reeferCap (d : DiscreteMPPInstance)
    (bk : Block d.numBays d.toMPPInstance.hatchCovers) :
    d.toMPPInstance.reeferCap bk = ((d.reeferCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_weightCap (d : DiscreteMPPInstance)
    (bk : Block d.numBays d.toMPPInstance.hatchCovers) :
    d.toMPPInstance.weightCap bk = ((d.weightCap.getD bk.1.1 []).getD bk.2.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_maxLongCrane (d : DiscreteMPPInstance)
    (p : Fin (d.numLegs + 1)) :
    d.toMPPInstance.maxLongCrane p = (d.maxLongCrane.getD p.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_lcgLower (d : DiscreteMPPInstance)
    (p : Fin (d.numLegs + 1)) :
    d.toMPPInstance.lcgLower p =
      (d.lcgLowerPos.getD p.1 0 : ℝ) - (d.lcgLowerNeg.getD p.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_lcgUpper (d : DiscreteMPPInstance)
    (p : Fin (d.numLegs + 1)) :
    d.toMPPInstance.lcgUpper p =
      (d.lcgUpperPos.getD p.1 0 : ℝ) - (d.lcgUpperNeg.getD p.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_bmLower (d : DiscreteMPPInstance)
    (b : Fin d.numBays) :
    d.toMPPInstance.bmLower b =
      (d.bmLowerPos.getD b.1 0 : ℝ) - (d.bmLowerNeg.getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_bmUpper (d : DiscreteMPPInstance)
    (b : Fin d.numBays) :
    d.toMPPInstance.bmUpper b =
      (d.bmUpperPos.getD b.1 0 : ℝ) - (d.bmUpperNeg.getD b.1 0 : ℝ) := rfl

@[simp] lemma DiscreteMPPInstance.toMPPInstance_bigM (d : DiscreteMPPInstance) :
    d.toMPPInstance.bigM = (d.bigM : ℝ) := rfl

/-- Decision language of discrete MPP instances admitting a feasible template plan. -/
def templateFeasibleLanguage : Set DiscreteMPPInstance :=
  {d | ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
    IsFeasibleTemplate d.toMPPInstance sol}

/-- Definitional unfolding of `templateFeasibleLanguage`. -/
lemma templateFeasibleLanguage_def :
    templateFeasibleLanguage =
      {d | ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
        IsFeasibleTemplate d.toMPPInstance sol} := rfl

/-- Membership characterization for `templateFeasibleLanguage`. -/
@[simp, grind =]
lemma mem_templateFeasibleLanguage_iff (d : DiscreteMPPInstance) :
    d ∈ templateFeasibleLanguage ↔
      ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
        IsFeasibleTemplate d.toMPPInstance sol := Iff.rfl

/-- Decision language of discrete MPP instances admitting an irredundant feasible template plan
(zero-demand transports carry no block assignments). -/
def irredundantTemplateFeasibleLanguage : Set DiscreteMPPInstance :=
  {d | ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
    IsFeasibleTemplate d.toMPPInstance sol ∧ IsIrredundantTemplate d.toMPPInstance sol}

/-- Definitional unfolding of `irredundantTemplateFeasibleLanguage`. -/
lemma irredundantTemplateFeasibleLanguage_def :
    irredundantTemplateFeasibleLanguage =
      {d | ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
        IsFeasibleTemplate d.toMPPInstance sol ∧ IsIrredundantTemplate d.toMPPInstance sol} := rfl

/-- Membership characterization for `irredundantTemplateFeasibleLanguage`. -/
@[simp, grind =]
lemma mem_irredundantTemplateFeasibleLanguage_iff (d : DiscreteMPPInstance) :
    d ∈ irredundantTemplateFeasibleLanguage ↔
      ∃ sol : TemplatePlan d.numLegs d.numBays d.toMPPInstance.hatchCovers,
        IsFeasibleTemplate d.toMPPInstance sol ∧ IsIrredundantTemplate d.toMPPInstance sol :=
  Iff.rfl

/-- Every irredundant-feasible discrete MPP instance is template-feasible. -/
lemma irredundantTemplateFeasibleLanguage_subset :
    irredundantTemplateFeasibleLanguage ⊆ templateFeasibleLanguage :=
  fun _ ⟨sol, hfeas, _⟩ ↦ ⟨sol, hfeas⟩

/-! ### Reduction from Partition to Template Planning (Section 4.4) -/

/-- Canonical infeasible discrete MPP instance (1 leg, 1 block of capacity 0, demand 1 TEU). -/
def infeasibleDiscreteMPP : DiscreteMPPInstance where
  numLegs := 1
  numBays := 1
  hatchCovers := [2]
  regDemand20 := [[0, 1], [0, 0]]
  regDemand40 := []
  reeferDemand20 := []
  reeferDemand40 := []
  avgWeight := []
  bayMidPos := [0]
  bayForePos := [0]
  longDist := [[0]]
  buoyancy := [[0], [0]]
  volCap := [[0]]
  reeferCap := [[0]]
  weightCap := [[0]]
  maxLongCrane := [0, 0]
  lcgLowerPos := [0, 0]
  lcgLowerNeg := [0, 0]
  lcgUpperPos := [0, 0]
  lcgUpperNeg := [0, 0]
  bmLowerPos := [0]
  bmLowerNeg := [0]
  bmUpperPos := [0]
  bmUpperNeg := [0]
  bigM := 1

/-- `infeasibleDiscreteMPP` does not belong to `templateFeasibleLanguage`. -/
theorem infeasibleDiscreteMPP_notMem_templateFeasibleLanguage :
    infeasibleDiscreteMPP ∉ templateFeasibleLanguage := by
  rintro ⟨sol, _, _, hvol, _, _, _, _, _⟩
  have hp0 := hvol ⟨0, by decide⟩
  change
    (∑ tr ∈ onboardTransports 1 ⟨0, by decide⟩, ∑ l : CargoLength,
      CargoLength.teuVolume l *
        ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr l +
          infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) ≤
    (∑ b : Fin 1, ∑ k : Fin (infeasibleDiscreteMPP.toMPPInstance.hatchCovers b - 1),
      infeasibleDiscreteMPP.toMPPInstance.volCap ⟨b, k⟩ *
        ∑ tr ∈ onboardTransports 1 ⟨0, by decide⟩, boolToReal (sol.useBlock ⟨b, k⟩ tr)) at hp0
  let tr01 : Transport 1 := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
  have htr : tr01 ∈ onboardTransports 1 ⟨0, by decide⟩ := by
    simp [mem_onboardTransports_iff, tr01]
  have hle : (1 : ℝ) ≤
      ∑ tr ∈ onboardTransports 1 ⟨0, by decide⟩, ∑ l : CargoLength,
        CargoLength.teuVolume l *
          ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr l +
            infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr l : ℕ) : ℝ) := by
    have h1 :
        (∑ l : CargoLength,
          CargoLength.teuVolume l *
            ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr01 l +
              infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr01 l : ℕ) : ℝ)) ≤
        ∑ tr ∈ onboardTransports 1 ⟨0, by decide⟩, ∑ l : CargoLength,
          CargoLength.teuVolume l *
            ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr l +
              infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr l : ℕ) : ℝ) :=
      Finset.single_le_sum
        (f := fun tr ↦ ∑ l : CargoLength, CargoLength.teuVolume l *
          ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr l +
            infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr l : ℕ) : ℝ))
        (fun tr _ ↦ Finset.sum_nonneg fun l _ ↦ by
          cases l <;>
            simp only [CargoLength.teuVolume_ft20, CargoLength.teuVolume_ft40] <;>
            positivity) htr
    have hval :
        (∑ l : CargoLength,
          CargoLength.teuVolume l *
            ((infeasibleDiscreteMPP.toMPPInstance.regDemand tr01 l +
              infeasibleDiscreteMPP.toMPPInstance.reeferDemand tr01 l : ℕ) : ℝ)) = 1 := by
      have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
      rw [huniv, Finset.sum_pair (by decide)]
      simp [infeasibleDiscreteMPP, tr01, CargoLength.teuVolume_def]
    linarith
  have hrhs :
      (∑ b : Fin 1, ∑ k : Fin (infeasibleDiscreteMPP.toMPPInstance.hatchCovers b - 1),
        infeasibleDiscreteMPP.toMPPInstance.volCap ⟨b, k⟩ *
          ∑ tr ∈ onboardTransports 1 ⟨0, by decide⟩, boolToReal (sol.useBlock ⟨b, k⟩ tr)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [DiscreteMPPInstance.toMPPInstance_volCap]; simp [infeasibleDiscreteMPP]
  linarith

/-- `infeasibleDiscreteMPP` does not belong to `irredundantTemplateFeasibleLanguage`. -/
theorem infeasibleDiscreteMPP_notMem_irredundantTemplateFeasibleLanguage :
    infeasibleDiscreteMPP ∉ irredundantTemplateFeasibleLanguage := by
  rintro ⟨sol, hfeas, _⟩
  exact infeasibleDiscreteMPP_notMem_templateFeasibleLanguage ⟨sol, hfeas⟩

/-- Valid 3-port zero-weight discrete MPP image of `ds : List ℕ`. -/
def paperValidDiscreteMPP (ds : List ℕ) : DiscreteMPPInstance where
  numLegs := 3
  numBays := 1
  hatchCovers := [ds.length + 1]
  regDemand20 := [[0, 0, 0, 0], [0, 0, ds.sum / 2, ds.sum / 2], [0, 0, 0, 0], [0, 0, 0, 0]]
  regDemand40 := []
  reeferDemand20 := []
  reeferDemand40 := []
  avgWeight := []
  bayMidPos := [0]
  bayForePos := [0]
  longDist := [[0]]
  buoyancy := [[0], [0], [0], [0]]
  volCap := [ds]
  reeferCap := [List.replicate ds.length 0]
  weightCap := [List.replicate ds.length 0]
  maxLongCrane := [ds.sum, ds.sum, ds.sum, ds.sum]
  lcgLowerPos := [0, 0, 0, 0]
  lcgLowerNeg := [0, 0, 0, 0]
  lcgUpperPos := [0, 0, 0, 0]
  lcgUpperNeg := [0, 0, 0, 0]
  bmLowerPos := [0]
  bmLowerNeg := [0]
  bmUpperPos := [0]
  bmUpperNeg := [0]
  bigM := ds.sum

/-- Definitional unfolding of `paperValidDiscreteMPP`. -/
lemma paperValidDiscreteMPP_def (ds : List ℕ) :
    paperValidDiscreteMPP ds =
      { numLegs := 3, numBays := 1, hatchCovers := [ds.length + 1],
        regDemand20 := [[0, 0, 0, 0], [0, 0, ds.sum / 2, ds.sum / 2], [0, 0, 0, 0], [0, 0, 0, 0]],
        regDemand40 := [], reeferDemand20 := [], reeferDemand40 := [], avgWeight := [],
        bayMidPos := [0], bayForePos := [0], longDist := [[0]],
        buoyancy := [[0], [0], [0], [0]], volCap := [ds],
        reeferCap := [List.replicate ds.length 0], weightCap := [List.replicate ds.length 0],
        maxLongCrane := [ds.sum, ds.sum, ds.sum, ds.sum],
        lcgLowerPos := [0, 0, 0, 0], lcgLowerNeg := [0, 0, 0, 0],
        lcgUpperPos := [0, 0, 0, 0], lcgUpperNeg := [0, 0, 0, 0],
        bmLowerPos := [0], bmLowerNeg := [0], bmUpperPos := [0], bmUpperNeg := [0],
        bigM := ds.sum } := rfl

private lemma paperValidDiscreteMPP_toMPPInstance_regDemand20 (ds : List ℕ) (tr : Transport 3) :
    (paperValidDiscreteMPP ds).toMPPInstance.regDemand tr .ft20 =
      ([[0, 0, 0, 0], [0, 0, ds.sum / 2, ds.sum / 2], [0, 0, 0, 0], [0, 0, 0, 0]].getD
        tr.1.1.1 []).getD tr.1.2.1 0 := rfl

private lemma paperValidDiscreteMPP_toMPPInstance_regDemand40 (ds : List ℕ) (tr : Transport 3) :
    (paperValidDiscreteMPP ds).toMPPInstance.regDemand tr .ft40 = 0 := by
  simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_reeferDemand (ds : List ℕ) (tr : Transport 3)
    (l : CargoLength) :
    (paperValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l = 0 := by
  cases l <;> simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_avgWeight (ds : List ℕ) (tr : Transport 3) :
    (paperValidDiscreteMPP ds).toMPPInstance.avgWeight tr = 0 := by
  simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_volCap (ds : List ℕ) (b : Fin 1)
    (k : Fin ((paperValidDiscreteMPP ds).toMPPInstance.hatchCovers b - 1)) :
    (paperValidDiscreteMPP ds).toMPPInstance.volCap ⟨b, k⟩ = (ds.getD k.1 0 : ℝ) := by
  fin_cases b; dsimp only; rfl

private lemma paperValidDiscreteMPP_toMPPInstance_reeferCap (ds : List ℕ) (b : Fin 1)
    (k : Fin ((paperValidDiscreteMPP ds).toMPPInstance.hatchCovers b - 1)) :
    (paperValidDiscreteMPP ds).toMPPInstance.reeferCap ⟨b, k⟩ = 0 := by
  fin_cases b
  rw [DiscreteMPPInstance.toMPPInstance_reeferCap]
  simp [paperValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma paperValidDiscreteMPP_toMPPInstance_weightCap (ds : List ℕ) (b : Fin 1)
    (k : Fin ((paperValidDiscreteMPP ds).toMPPInstance.hatchCovers b - 1)) :
    (paperValidDiscreteMPP ds).toMPPInstance.weightCap ⟨b, k⟩ = 0 := by
  fin_cases b
  rw [DiscreteMPPInstance.toMPPInstance_weightCap]
  simp [paperValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma paperValidDiscreteMPP_toMPPInstance_bayMidPos (ds : List ℕ) (b : Fin 1) :
    (paperValidDiscreteMPP ds).toMPPInstance.bayMidPos b = 0 := by
  simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_longDist (ds : List ℕ) (b' b : Fin 1) :
    (paperValidDiscreteMPP ds).toMPPInstance.longDist b' b = 0 := by
  simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_buoyancy (ds : List ℕ) (p : Fin 4) (b : Fin 1) :
    (paperValidDiscreteMPP ds).toMPPInstance.buoyancy p b = 0 := by
  fin_cases p <;> simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_lcgLower (ds : List ℕ) (p : Fin 4) :
    (paperValidDiscreteMPP ds).toMPPInstance.lcgLower p = 0 := by
  fin_cases p <;> simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_lcgUpper (ds : List ℕ) (p : Fin 4) :
    (paperValidDiscreteMPP ds).toMPPInstance.lcgUpper p = 0 := by
  fin_cases p <;> simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_bmLower (ds : List ℕ) (b : Fin 1) :
    (paperValidDiscreteMPP ds).toMPPInstance.bmLower b = 0 := by
  simp [paperValidDiscreteMPP]

private lemma paperValidDiscreteMPP_toMPPInstance_bmUpper (ds : List ℕ) (b : Fin 1) :
    (paperValidDiscreteMPP ds).toMPPInstance.bmUpper b = 0 := by
  simp [paperValidDiscreteMPP]

/-- 3-port zero-weight reduction from positive integer lists `ds : List ℕ` to
`DiscreteMPPInstance`: maps valid even-sum lists `ds` (`2 ≤ ds.length`, `∀ d ∈ ds, 1 ≤ d`,
`ds.sum % 2 = 0`) to `paperValidDiscreteMPP ds`, and invalid instances to
`infeasibleDiscreteMPP`. -/
def partitionToTemplatePaper (ds : List ℕ) : DiscreteMPPInstance :=
  if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0) then
    paperValidDiscreteMPP ds
  else
    infeasibleDiscreteMPP

/-- Definitional unfolding of `partitionToTemplatePaper`. -/
lemma partitionToTemplatePaper_def (ds : List ℕ) :
    partitionToTemplatePaper ds =
      if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0) then
        paperValidDiscreteMPP ds
      else
        infeasibleDiscreteMPP := rfl

/-! ### Helper Lemmas for Partition Sums and Mask Equivalence -/

private lemma maskedSum_true_add_false (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    maskedSum ds mask true + maskedSum ds mask false = ds.sum := by
  induction ds generalizing mask with
  | nil => cases mask <;> simp at hlen ⊢
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [maskedSum_def, maskedSum_def, List.sum_cons]
      have htail := ih bs (by simpa using hlen)
      cases b <;> simp <;> omega

private lemma maskedSum_eq_sum_fin_side (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) (side : Bool) :
    maskedSum ds mask side =
      ∑ k : Fin ds.length, if mask.getD k.1 false = side then ds[k.1] else 0 := by
  induction ds generalizing mask with
  | nil =>
    cases mask with
    | nil => simp [maskedSum_def]
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hblen : bs.length = ds.length := by simpa using hlen
      rw [maskedSum_def]
      simp only [List.length_cons, Fin.sum_univ_succ, ih bs hblen,
        List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]

private lemma exists_mask_of_disjoint_sets (m : ℕ) (f1 : Fin m → Bool) :
    ∃ mask : List Bool, mask.length = m ∧
      (∀ k : Fin m, mask.getD k.1 false = true ↔ f1 k = true) := by
  let mask : List Bool := (List.finRange m).map f1
  refine ⟨mask, by simp [mask], fun k ↦ by simp [mask]⟩

private lemma sum_pos_of_pos_entries {ds : List ℕ} (hlen : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) : 2 ≤ ds.sum := by
  cases ds with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b rest =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      simp only [List.sum_cons]
      omega

private lemma getD_eq_getElem_of_lt (ds : List ℕ) (i : ℕ) (hi : i < ds.length) :
    ds.getD i 0 = ds[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ### Soundness of `partitionToTemplatePaper` -/

/-- **Soundness of the 3-Port Reduction**: every equal-sum positive integer list
`ds ∈ Computability.posPartitionLanguage` maps under `partitionToTemplatePaper` to an instance
admitting an irredundant feasible template plan. -/
theorem mem_posPartitionLanguage_imp_mem_irredundantTemplateFeasibleLanguage (ds : List ℕ) :
    ds ∈ posPartitionLanguage →
      partitionToTemplatePaper ds ∈ irredundantTemplateFeasibleLanguage := by
  intro hmem
  rcases (mem_posPartitionLanguage_iff ds).mp hmem with ⟨h1, h2, hpart⟩
  rcases (mem_partitionLanguage_iff ds).mp hpart with ⟨mask, hml, hmeq⟩
  set s := ds.sum
  have htot := maskedSum_true_add_false ds mask hml
  have heven : s % 2 = 0 := by omega
  have hb :
      (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (s % 2 = 0)) = true := by
    simp only [h1, heven, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
    exact h2
  have hred : partitionToTemplatePaper ds = paperValidDiscreteMPP ds := by
    simp [partitionToTemplatePaper, s, hb]
  rw [hred]
  let d := paperValidDiscreteMPP ds
  let inst := d.toMPPInstance
  change d ∈ irredundantTemplateFeasibleLanguage
  have hs2 : 2 ≤ s := sum_pos_of_pos_entries h1 h2
  have hhalf_pos : 1 ≤ s / 2 := by omega
  have hhalf_sum : s / 2 + s / 2 = s := by omega
  let b0 : Fin d.numBays := ⟨0, by dsimp only [d, paperValidDiscreteMPP]; decide⟩
  let tr12 : Transport 3 := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
  let tr13 : Transport 3 := ⟨(⟨1, by decide⟩, ⟨3, by decide⟩), by decide⟩
  have htr_eq : ∀ tr : Transport 3,
      (tr = tr12 ∨ tr = tr13) ∨
        (∀ l : CargoLength, inst.regDemand tr l + inst.reeferDemand tr l = 0) := by
    intro tr
    rcases tr with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · right; intro l; cases l
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand20,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]; simp
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand40,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]
    · right; intro l; cases l
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand20,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]; simp
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand40,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]
    · right; intro l; cases l
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand20,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]; simp
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand40,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]
    · left; left; rfl
    · left; right; rfl
    · right; intro l; cases l
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand20,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]; simp
      · rw [paperValidDiscreteMPP_toMPPInstance_regDemand40,
          paperValidDiscreteMPP_toMPPInstance_reeferDemand]
  have hdem12 : inst.regDemand tr12 .ft20 = s / 2 := by
    rw [paperValidDiscreteMPP_toMPPInstance_regDemand20]; simp [tr12, s]
  have hdem13 : inst.regDemand tr13 .ft20 = s / 2 := by
    rw [paperValidDiscreteMPP_toMPPInstance_regDemand20]; simp [tr13, s]
  have hhc : inst.hatchCovers b0 - 1 = ds.length := by
    simp [inst, d, paperValidDiscreteMPP, b0]
  have hcap : ∀ k : Fin (inst.hatchCovers b0 - 1),
      inst.volCap ⟨b0, k⟩ = (ds[k.1]'(by omega) : ℝ) := by
    intro k
    have hk : k.1 < ds.length := by omega
    dsimp only [inst, d]
    erw [paperValidDiscreteMPP_toMPPInstance_volCap, getD_eq_getElem_of_lt ds k.1 hk]
  rw [mem_irredundantTemplateFeasibleLanguage_iff]
  have hms1 : maskedSum ds mask true = s / 2 := by omega
  have hms2 : maskedSum ds mask false = s / 2 := by omega
  ·   let sol : TemplatePlan 3 1 inst.hatchCovers :=
        { useBlock := fun bk tr ↦
            if tr = tr12 then mask.getD bk.2.1 false
            else if tr = tr13 then !(mask.getD bk.2.1 false)
            else false }
      have hsol_def : ∀ (k : Fin (inst.hatchCovers b0 - 1)) (tr : Transport 3),
          sol.useBlock ⟨b0, k⟩ tr =
            if tr = tr12 then mask.getD k.1 false
            else if tr = tr13 then !(mask.getD k.1 false)
            else false := fun _ _ ↦ rfl
      have hsum_tr12 :
          (∑ k : Fin (inst.hatchCovers b0 - 1),
            inst.volCap ⟨b0, k⟩ *
              boolToReal (sol.useBlock ⟨b0, k⟩ tr12)) = (s / 2 : ℝ) := by
        have h1 :
            (∑ k : Fin (inst.hatchCovers b0 - 1),
              inst.volCap ⟨b0, k⟩ *
                boolToReal (sol.useBlock ⟨b0, k⟩ tr12)) =
            ∑ k : Fin ds.length,
              ((if mask.getD k.1 false = true then ds[k.1] else 0 : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
          rw [hcap k, hsol_def]
          simp only [↓reduceIte, boolToReal_def]
          cases mask.getD k.1 false <;> simp
        rw [h1, ← Nat.cast_sum, ← maskedSum_eq_sum_fin_side ds mask hml true, hms1]
        have h2 : (2 : ℝ) * ((s / 2 : ℕ) : ℝ) = (s : ℝ) := by
          exact_mod_cast (by omega : 2 * (s / 2) = s)
        linarith
      have hsum_tr13 :
          (∑ k : Fin (inst.hatchCovers b0 - 1),
            inst.volCap ⟨b0, k⟩ *
              boolToReal (sol.useBlock ⟨b0, k⟩ tr13)) = (s / 2 : ℝ) := by
        have h1 :
            (∑ k : Fin (inst.hatchCovers b0 - 1),
              inst.volCap ⟨b0, k⟩ *
                boolToReal (sol.useBlock ⟨b0, k⟩ tr13)) =
            ∑ k : Fin ds.length,
              ((if mask.getD k.1 false = false then ds[k.1] else 0 : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
          rw [hcap k, hsol_def]
          have hne : tr13 ≠ tr12 := by decide
          simp only [hne, ↓reduceIte, boolToReal_def]
          cases mask.getD k.1 false <;> simp
        rw [h1, ← Nat.cast_sum, ← maskedSum_eq_sum_fin_side ds mask hml false, hms2]
        have h2 : (2 : ℝ) * ((s / 2 : ℕ) : ℝ) = (s : ℝ) := by
          exact_mod_cast (by omega : 2 * (s / 2) = s)
        linarith
      refine ⟨sol, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · -- unique
        intro p hp b k
        dsimp only [d, paperValidDiscreteMPP] at p b hp
        fin_cases b
        fin_cases p <;> simp at hp
        · have h0 : loadTransports 3 ⟨0, by decide⟩ =
              {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
               ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
               ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
          erw [h0]
          have hne01 : (⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩ : Transport 3) ∉
              ({⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
                ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} : Finset (Transport 3)) := by decide
          have hne02 : (⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩ : Transport 3) ≠
              ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩ := by decide
          erw [Finset.sum_insert hne01, Finset.sum_pair hne02]
          simp [sol, tr12, tr13, boolToReal_def]
        · have h1 : loadTransports 3 ⟨1, by decide⟩ = {tr12, tr13} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
            fin_cases i <;> fin_cases j <;> simp [tr12, tr13] at hij ⊢
          have hne12 : tr12 ≠ tr13 := by decide
          erw [h1, Finset.sum_pair hne12]
          simp [sol, tr12, tr13, boolToReal_def]
          cases mask[↑k]?.getD false <;> norm_num
        · let tr23 : Transport 3 := ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩
          have h2 : loadTransports 3 ⟨2, by decide⟩ = {tr23} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
            fin_cases i <;> fin_cases j <;> simp [tr23] at hij ⊢
          erw [h2, Finset.sum_singleton]
          simp [sol, tr12, tr13, tr23, boolToReal_def]
      · -- link
        intro tr
        have hbig : inst.bigM = (s : ℝ) := rfl
        rw [hbig]
        rcases htr_eq tr with (rfl | rfl) | hz
        · have hlhs :
              (∑ l : CargoLength, CargoLength.teuVolume l *
                ((inst.regDemand tr12 l + inst.reeferDemand tr12 l : ℕ) : ℝ)) = (s / 2 : ℝ) := by
            have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
            rw [huniv, Finset.sum_pair (by decide)]
            rw [hdem12, paperValidDiscreteMPP_toMPPInstance_regDemand40,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand]
            simp only [CargoLength.teuVolume_ft20, add_zero, one_mul,
              CargoLength.teuVolume_ft40, Nat.cast_zero, mul_zero]
            have h2 : (2 : ℝ) * ((s / 2 : ℕ) : ℝ) = (s : ℝ) := by
              exact_mod_cast (by omega : 2 * (s / 2) = s)
            linarith
          have hb_sum : ∀ f : Fin d.numBays → ℝ, (∑ b : Fin d.numBays, f b) = f b0 := by
            intro f
            have h1 : (Finset.univ : Finset (Fin d.numBays)) = {b0} := by
              ext b; dsimp only [d, paperValidDiscreteMPP] at b; fin_cases b
              exact ⟨fun _ ↦ Finset.mem_singleton.mpr rfl, fun _ ↦ Finset.mem_univ _⟩
            rw [h1, Finset.sum_singleton]
          have hnonempty : 1 ≤ ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
              boolToReal (sol.useBlock ⟨b, k⟩ tr12) := by
            have hle :
                (∑ k : Fin (inst.hatchCovers b0 - 1),
                  inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr12)) ≤
                (s : ℝ) * ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
                  boolToReal (sol.useBlock ⟨b, k⟩ tr12) := by
              rw [hb_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle_s : inst.volCap ⟨b0, k⟩ ≤ (s : ℝ) := by
                rw [hcap k]
                exact Nat.cast_le.mpr (List.le_sum_of_mem (List.getElem_mem _))
              exact mul_le_mul_of_nonneg_right hle_s (boolToReal_nonneg _)
            have hsum_b :
                (∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
                  boolToReal (sol.useBlock ⟨b, k⟩ tr12)) =
                ∑ k : Fin (inst.hatchCovers b0 - 1),
                  boolToReal (sol.useBlock ⟨b0, k⟩ tr12) := hb_sum _
            erw [hsum_b] at hle ⊢
            rw [hsum_tr12] at hle
            have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
            by_contra hlt
            push Not at hlt
            have hnat : ∃ N : ℕ, (N : ℝ) = ∑ k : Fin (inst.hatchCovers b0 - 1),
                boolToReal (sol.useBlock ⟨b0, k⟩ tr12) :=
              ⟨∑ k : Fin (inst.hatchCovers b0 - 1),
                if sol.useBlock ⟨b0, k⟩ tr12 then 1 else 0, by simp [boolToReal_def]⟩
            rcases hnat with ⟨N, hN⟩
            rw [← hN] at hlt
            have : N < 1 := by exact_mod_cast hlt
            have : N = 0 := by omega
            have h0 : ∑ k : Fin (inst.hatchCovers b0 - 1),
                boolToReal (sol.useBlock ⟨b0, k⟩ tr12) = 0 := by
              rw [← hN, this, Nat.cast_zero]
            rw [h0, mul_zero] at hle
            linarith
          rw [hlhs]
          have hle1 : ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
        · have hlhs :
              (∑ l : CargoLength, CargoLength.teuVolume l *
                ((inst.regDemand tr13 l + inst.reeferDemand tr13 l : ℕ) : ℝ)) = (s / 2 : ℝ) := by
            have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
            rw [huniv, Finset.sum_pair (by decide)]
            rw [hdem13, paperValidDiscreteMPP_toMPPInstance_regDemand40,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand]
            simp only [CargoLength.teuVolume_ft20, add_zero, one_mul,
              CargoLength.teuVolume_ft40, Nat.cast_zero, mul_zero]
            have h2 : (2 : ℝ) * ((s / 2 : ℕ) : ℝ) = (s : ℝ) := by
              exact_mod_cast (by omega : 2 * (s / 2) = s)
            linarith
          have hb_sum : ∀ f : Fin d.numBays → ℝ, (∑ b : Fin d.numBays, f b) = f b0 := by
            intro f
            have h1 : (Finset.univ : Finset (Fin d.numBays)) = {b0} := by
              ext b; dsimp only [d, paperValidDiscreteMPP] at b; fin_cases b
              exact ⟨fun _ ↦ Finset.mem_singleton.mpr rfl, fun _ ↦ Finset.mem_univ _⟩
            rw [h1, Finset.sum_singleton]
          have hnonempty : 1 ≤ ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
              boolToReal (sol.useBlock ⟨b, k⟩ tr13) := by
            have hle :
                (∑ k : Fin (inst.hatchCovers b0 - 1),
                  inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr13)) ≤
                (s : ℝ) * ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
                  boolToReal (sol.useBlock ⟨b, k⟩ tr13) := by
              rw [hb_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle_s : inst.volCap ⟨b0, k⟩ ≤ (s : ℝ) := by
                rw [hcap k]
                exact Nat.cast_le.mpr (List.le_sum_of_mem (List.getElem_mem _))
              exact mul_le_mul_of_nonneg_right hle_s (boolToReal_nonneg _)
            have hsum_b :
                (∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
                  boolToReal (sol.useBlock ⟨b, k⟩ tr13)) =
                ∑ k : Fin (inst.hatchCovers b0 - 1),
                  boolToReal (sol.useBlock ⟨b0, k⟩ tr13) := hb_sum _
            erw [hsum_b] at hle ⊢
            rw [hsum_tr13] at hle
            have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
            by_contra hlt
            push Not at hlt
            have hnat : ∃ N : ℕ, (N : ℝ) = ∑ k : Fin (inst.hatchCovers b0 - 1),
                boolToReal (sol.useBlock ⟨b0, k⟩ tr13) :=
              ⟨∑ k : Fin (inst.hatchCovers b0 - 1),
                if sol.useBlock ⟨b0, k⟩ tr13 then 1 else 0, by simp [boolToReal_def]⟩
            rcases hnat with ⟨N, hN⟩
            rw [← hN] at hlt
            have : N < 1 := by exact_mod_cast hlt
            have : N = 0 := by omega
            have h0 : ∑ k : Fin (inst.hatchCovers b0 - 1),
                boolToReal (sol.useBlock ⟨b0, k⟩ tr13) = 0 := by
              rw [← hN, this, Nat.cast_zero]
            rw [h0, mul_zero] at hle
            linarith
          rw [hlhs]
          have hle1 : ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
        · have hlhs :
              (∑ l : CargoLength, CargoLength.teuVolume l *
                ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by rw [hz l]; simp
          rw [hlhs]
          exact mul_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
      · -- volume
        intro p
        have hb_sum : ∀ f : Fin d.numBays → ℝ, (∑ b : Fin d.numBays, f b) = f b0 := by
          intro f
          have h1 : (Finset.univ : Finset (Fin d.numBays)) = {b0} := by
            ext b; dsimp only [d, paperValidDiscreteMPP] at b; fin_cases b
            exact ⟨fun _ ↦ Finset.mem_singleton.mpr rfl, fun _ ↦ Finset.mem_univ _⟩
          rw [h1, Finset.sum_singleton]
        dsimp only [d, paperValidDiscreteMPP] at p
        fin_cases p
        · have hob0 : onboardTransports 3 ⟨0, by decide⟩ =
              {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
               ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
               ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
          change (∑ tr ∈ onboardTransports 3 ⟨0, by decide⟩, ∑ l : CargoLength,
              CargoLength.teuVolume l *
                ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
            ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
              inst.volCap ⟨b, k⟩ *
                ∑ tr ∈ onboardTransports 3 ⟨0, by decide⟩,
                  boolToReal (sol.useBlock ⟨b, k⟩ tr)
          rw [hob0]
          have hlhs :
              (∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
                ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
                ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} : Finset (Transport 3)),
                ∑ l : CargoLength, CargoLength.teuVolume l *
                  ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun tr htr ↦ Finset.sum_eq_zero fun l _ ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at htr
            rcases htr with rfl | rfl | rfl <;> cases l <;>
              simp [inst, d, paperValidDiscreteMPP]
          rw [hlhs, hb_sum]
          exact Finset.sum_nonneg fun k _ ↦
            mul_nonneg (by rw [hcap k]; exact Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
        · have hob1 : onboardTransports 3 ⟨1, by decide⟩ =
              {⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
               ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
               tr12, tr13} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
            fin_cases i <;> fin_cases j <;> simp [tr12, tr13] at hij ⊢
          rw [hb_sum]
          change (∑ tr ∈ onboardTransports 3 ⟨1, by decide⟩, ∑ l : CargoLength,
              CargoLength.teuVolume l *
                ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
            ∑ k : Fin (inst.hatchCovers b0 - 1),
              inst.volCap ⟨b0, k⟩ *
                ∑ tr ∈ onboardTransports 3 ⟨1, by decide⟩,
                  boolToReal (sol.useBlock ⟨b0, k⟩ tr)
          rw [hob1]
          have hlhs :
              (∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
                ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩, tr12, tr13} :
                Finset (Transport 3)),
                ∑ l : CargoLength, CargoLength.teuVolume l *
                  ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) = (s : ℝ) := by
            have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_pair (by decide)]
            simp_rw [huniv]
            simp only [Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
            dsimp only [inst, d]
            simp only [paperValidDiscreteMPP_toMPPInstance_regDemand20,
              paperValidDiscreteMPP_toMPPInstance_regDemand40,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand, CargoLength.teuVolume_def,
              List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add,
              Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos, List.getElem_cons_zero,
              Option.getD_some, Nat.reduceLT, List.getElem_cons_succ, add_zero, Nat.cast_zero,
              mul_zero, Nat.lt_add_one, Fin.is_lt, one_mul]
            exact_mod_cast hhalf_sum
          have hrhs :
              (∑ k : Fin (inst.hatchCovers b0 - 1),
                inst.volCap ⟨b0, k⟩ *
                  ∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
                    ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩, tr12, tr13} :
                    Finset (Transport 3)), boolToReal (sol.useBlock ⟨b0, k⟩ tr)) =
              (s : ℝ) := by
            have htr_sum : ∀ k,
                (∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
                  ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩, tr12, tr13} :
                  Finset (Transport 3)), boolToReal (sol.useBlock ⟨b0, k⟩ tr)) =
                boolToReal (sol.useBlock ⟨b0, k⟩ tr12) +
                  boolToReal (sol.useBlock ⟨b0, k⟩ tr13) := by
              intro k
              rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_pair (by decide)]
              simp [sol, tr12, tr13]
            simp_rw [htr_sum, mul_add, Finset.sum_add_distrib]
            rw [hsum_tr12, hsum_tr13]
            ring
          rw [hlhs, hrhs]
        · have hob2 : onboardTransports 3 ⟨2, by decide⟩ =
              {⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
               tr13,
               ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
            fin_cases i <;> fin_cases j <;> simp [tr13] at hij ⊢
          rw [hb_sum]
          change (∑ tr ∈ onboardTransports 3 ⟨2, by decide⟩, ∑ l : CargoLength,
              CargoLength.teuVolume l *
                ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
            ∑ k : Fin (inst.hatchCovers b0 - 1),
              inst.volCap ⟨b0, k⟩ *
                ∑ tr ∈ onboardTransports 3 ⟨2, by decide⟩,
                  boolToReal (sol.useBlock ⟨b0, k⟩ tr)
          rw [hob2]
          have hlhs :
              (∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
                tr13, ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} : Finset (Transport 3)),
                ∑ l : CargoLength, CargoLength.teuVolume l *
                  ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) = (s / 2 : ℝ) := by
            have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
            rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            simp_rw [huniv]
            simp only [Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
            dsimp only [inst, d]
            simp only [tr13, paperValidDiscreteMPP_toMPPInstance_regDemand20,
              paperValidDiscreteMPP_toMPPInstance_regDemand40,
              paperValidDiscreteMPP_toMPPInstance_reeferDemand, CargoLength.teuVolume_def,
              List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add,
              Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos, List.getElem_cons_zero,
              Option.getD_some, Nat.lt_add_one, List.getElem_cons_succ, add_zero, Nat.cast_zero,
              mul_zero, one_mul, Nat.reduceLT]
            have h2 : (2 : ℝ) * ((s / 2 : ℕ) : ℝ) = (s : ℝ) := by
              exact_mod_cast (by omega : 2 * (s / 2) = s)
            linarith
          have hrhs :
              (∑ k : Fin (inst.hatchCovers b0 - 1),
                inst.volCap ⟨b0, k⟩ *
                  ∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
                    tr13, ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} :
                    Finset (Transport 3)), boolToReal (sol.useBlock ⟨b0, k⟩ tr)) =
              (s / 2 : ℝ) := by
            have htr_sum : ∀ k,
                (∑ tr ∈ ({⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
                  tr13, ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} :
                  Finset (Transport 3)), boolToReal (sol.useBlock ⟨b0, k⟩ tr)) =
                boolToReal (sol.useBlock ⟨b0, k⟩ tr13) := by
              intro k
              rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
              simp [sol, tr12, tr13]
            simp_rw [htr_sum]
            exact hsum_tr13
          rw [hlhs, hrhs]
        · have hob3 : onboardTransports 3 ⟨3, by decide⟩ = ∅ := by
            ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
          change (∑ tr ∈ onboardTransports 3 ⟨3, by decide⟩, ∑ l : CargoLength,
              CargoLength.teuVolume l *
                ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
            ∑ b : Fin d.numBays, ∑ k : Fin (inst.hatchCovers b - 1),
              inst.volCap ⟨b, k⟩ *
                ∑ tr ∈ onboardTransports 3 ⟨3, by decide⟩,
                  boolToReal (sol.useBlock ⟨b, k⟩ tr)
          rw [hob3, hb_sum]
          simp only [Finset.sum_empty]
          exact Finset.sum_nonneg fun k _ ↦
            mul_nonneg (by rw [hcap k]; exact Nat.cast_nonneg _) (by simp)
      · -- reefer
        intro p
        dsimp only [d]
        have hlhs : (∑ tr ∈ onboardTransports (paperValidDiscreteMPP ds).numLegs p,
            ∑ l : CargoLength,
              ((paperValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l : ℝ)) = 0 :=
          Finset.sum_eq_zero fun tr _ ↦ Finset.sum_eq_zero fun l _ ↦ by
            erw [paperValidDiscreteMPP_toMPPInstance_reeferDemand]; norm_num
        rw [hlhs]
        exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by erw [paperValidDiscreteMPP_toMPPInstance_reeferCap])
            (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
      · -- weight
        intro p
        dsimp only [d]
        have hlhs : (∑ tr ∈ onboardTransports (paperValidDiscreteMPP ds).numLegs p,
            (paperValidDiscreteMPP ds).toMPPInstance.avgWeight tr *
              ∑ l : CargoLength,
                (((paperValidDiscreteMPP ds).toMPPInstance.regDemand tr l +
                  (paperValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) =
            0 :=
          Finset.sum_eq_zero fun tr _ ↦ by
            erw [paperValidDiscreteMPP_toMPPInstance_avgWeight, zero_mul]
        rw [hlhs]
        exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by erw [paperValidDiscreteMPP_toMPPInstance_weightCap])
            (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
      · -- makespan
        intro p _ _ bp hbp
        have hempty : adjacentBayPairs d.numBays = ∅ := by
          ext ⟨b1, b2⟩
          dsimp only [d, paperValidDiscreteMPP] at b1 b2
          fin_cases b1; fin_cases b2; simp [mem_adjacentBayPairs_iff]
        rw [hempty] at hbp
        simp at hbp
      · -- trim
        intro p _
        dsimp only [d]
        have hmid : (∑ b : Fin (paperValidDiscreteMPP ds).numBays,
            (paperValidDiscreteMPP ds).toMPPInstance.bayMidPos b *
              ∑ k : Fin ((paperValidDiscreteMPP ds).toMPPInstance.hatchCovers b - 1),
                ∑ tr ∈ onboardTransports (paperValidDiscreteMPP ds).numLegs p,
                (paperValidDiscreteMPP ds).toMPPInstance.avgWeight tr *
                  (paperValidDiscreteMPP ds).toMPPInstance.volCap ⟨b, k⟩ *
                  boolToReal (sol.useBlock ⟨b, k⟩ tr)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            erw [paperValidDiscreteMPP_toMPPInstance_bayMidPos, zero_mul]
        rw [hmid]
        erw [paperValidDiscreteMPP_toMPPInstance_lcgLower,
          paperValidDiscreteMPP_toMPPInstance_lcgUpper]
        exact ⟨le_rfl, le_rfl⟩
      · -- bending
        intro p _ b
        dsimp only [d]
        have hmid : (∑ b' ∈ foreBays (paperValidDiscreteMPP ds).numBays b,
            (paperValidDiscreteMPP ds).toMPPInstance.longDist b' b *
              ((∑ k : Fin ((paperValidDiscreteMPP ds).toMPPInstance.hatchCovers b' - 1),
                ∑ tr ∈ onboardTransports (paperValidDiscreteMPP ds).numLegs p,
                (paperValidDiscreteMPP ds).toMPPInstance.avgWeight tr *
                  (paperValidDiscreteMPP ds).toMPPInstance.volCap ⟨b', k⟩ *
                  boolToReal (sol.useBlock ⟨b', k⟩ tr)) -
                (paperValidDiscreteMPP ds).toMPPInstance.buoyancy p b')) = 0 :=
          Finset.sum_eq_zero fun b' _ ↦ by
            erw [paperValidDiscreteMPP_toMPPInstance_longDist, zero_mul]
        rw [hmid]
        erw [paperValidDiscreteMPP_toMPPInstance_bmLower,
          paperValidDiscreteMPP_toMPPInstance_bmUpper]
        exact ⟨le_rfl, le_rfl⟩
      · -- irredundant
        intro tr hz bk
        rcases htr_eq tr with (rfl | rfl) | _
        · have h0 := hz .ft20
          rw [paperValidDiscreteMPP_toMPPInstance_regDemand20] at h0
          simp [tr12] at h0; omega
        · have h0 := hz .ft20
          rw [paperValidDiscreteMPP_toMPPInstance_regDemand20] at h0
          simp [tr13] at h0; omega
        · have hne1 : tr ≠ tr12 := fun h ↦ by
            subst h; have h0 := hz .ft20
            rw [paperValidDiscreteMPP_toMPPInstance_regDemand20] at h0
            simp [tr12] at h0; omega
          have hne2 : tr ≠ tr13 := fun h ↦ by
            subst h; have h0 := hz .ft20
            rw [paperValidDiscreteMPP_toMPPInstance_regDemand20] at h0
            simp [tr13] at h0; omega
          simp only [sol]
          split_ifs with h1 h2
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · trivial

/-- Soundness corollary into `templateFeasibleLanguage` for the paper's 3-port reduction. -/
theorem mem_posPartitionLanguage_imp_mem_templateFeasibleLanguage (ds : List ℕ) :
    ds ∈ posPartitionLanguage →
      partitionToTemplatePaper ds ∈ templateFeasibleLanguage := fun h ↦
  irredundantTemplateFeasibleLanguage_subset
    (mem_posPartitionLanguage_imp_mem_irredundantTemplateFeasibleLanguage ds h)

/-! ### Concrete Yes-Instance Witness and Section 4.4 Completeness Counterexample -/

/-- Yes-instance witness: `[5, 5, 2, 2]` maps into `irredundantTemplateFeasibleLanguage`. -/
theorem partitionToTemplatePaper_witness_5522 :
    partitionToTemplatePaper [5, 5, 2, 2] ∈ irredundantTemplateFeasibleLanguage :=
  mem_posPartitionLanguage_imp_mem_irredundantTemplateFeasibleLanguage [5, 5, 2, 2]
    ((mem_posPartitionLanguage_iff [5, 5, 2, 2]).mpr
      ⟨by decide, fun d hd ↦ by simp at hd; omega,
       (mem_partitionLanguage_iff [5, 5, 2, 2]).mpr
         ⟨[true, false, true, false], rfl, by simp [maskedSum_def]⟩⟩)

/-- **Compiling Completeness Counterexample for the 3-Port Reduction (`[3, 1]`)**: the list
`[3, 1]` has no equal-sum partition (`∉ posPartitionLanguage`), yet even under zero-demand
variable fixing (`IsIrredundantTemplate`), `partitionToTemplatePaper [3, 1]` belongs to
`irredundantTemplateFeasibleLanguage` (and hence to `templateFeasibleLanguage`) via the
assignment $x^{(0,0)}_{1,3} = 1$, $x^{(0,1)}_{1,2} = 1$: at port $1$, both $(1, 2)$ and $(1, 3)$
pool capacity $3 + 1 = 4 \ge 2 + 2$, while at port $2$ only $(1, 3)$ remains onboard
($3 \ge 2$). -/
theorem partitionToTemplatePaper_counterexample_31 :
    ([3, 1] : List ℕ) ∉ posPartitionLanguage ∧
    partitionToTemplatePaper [3, 1] ∈ irredundantTemplateFeasibleLanguage := by
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases (mem_posPartitionLanguage_iff [3, 1]).mp hmem with ⟨_, _, hpart⟩
    rcases (mem_partitionLanguage_iff [3, 1]).mp hpart with ⟨mask, hml, hmeq⟩
    rcases mask with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hml
    cases b0 <;> cases b1 <;> simp [maskedSum_def] at hmeq
  · have hred : partitionToTemplatePaper [3, 1] = paperValidDiscreteMPP [3, 1] := by decide
    rw [hred, mem_irredundantTemplateFeasibleLanguage_iff]
    let d31 := paperValidDiscreteMPP [3, 1]
    let b0 : Fin d31.numBays := ⟨0, by dsimp only [d31, paperValidDiscreteMPP]; decide⟩
    let k0 : Fin (d31.toMPPInstance.hatchCovers b0 - 1) :=
      ⟨0, by simp [d31, paperValidDiscreteMPP, b0]⟩
    let k1 : Fin (d31.toMPPInstance.hatchCovers b0 - 1) :=
      ⟨1, by simp [d31, paperValidDiscreteMPP, b0]⟩
    let tr12 : Transport 3 := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let tr13 : Transport 3 := ⟨(⟨1, by decide⟩, ⟨3, by decide⟩), by decide⟩
    let sol : TemplatePlan d31.numLegs d31.numBays d31.toMPPInstance.hatchCovers :=
      { useBlock := fun bk tr ↦
          if bk.2.1 = 0 then
            tr.1.1.1 == 1 && tr.1.2.1 == 3
          else
            tr.1.1.1 == 1 && tr.1.2.1 == 2 }
    have hb_sum : ∀ f : Fin d31.numBays → ℝ, (∑ b : Fin d31.numBays, f b) = f b0 := by
      intro f
      have h1 : (Finset.univ : Finset (Fin d31.numBays)) = {b0} := by
        ext b; dsimp only [d31, paperValidDiscreteMPP] at b; fin_cases b
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr rfl, fun _ ↦ Finset.mem_univ _⟩
      rw [h1, Finset.sum_singleton]
    have hk_sum :
        ∀ f : Fin (d31.toMPPInstance.hatchCovers b0 - 1) → ℝ,
          (∑ k : Fin (d31.toMPPInstance.hatchCovers b0 - 1), f k) = f k0 + f k1 := by
      intro f
      have h1 :
          (Finset.univ : Finset (Fin (d31.toMPPInstance.hatchCovers b0 - 1))) = {k0, k1} := by
        ext k
        have hk : k.1 < 2 := by
          have := k.2
          change k.1 < [3, 1].length + 1 - 1 at this
          simp only [List.length_cons, List.length_nil] at this
          omega
        refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
        by_cases h0 : k.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
        · have h1'' : k.1 = 1 := by omega
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1'')))
      rw [h1, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [k0, k1] at this)]
    have hload0 : loadTransports 3 ⟨0, by decide⟩ =
        {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
         ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
         ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hload1 : loadTransports 3 ⟨1, by decide⟩ = {tr12, tr13} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [tr12, tr13] at hij ⊢
    have hload2 : loadTransports 3 ⟨2, by decide⟩ =
        {⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hob0 : onboardTransports 3 ⟨0, by decide⟩ =
        {⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
         ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
         ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hob1 : onboardTransports 3 ⟨1, by decide⟩ =
        {⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
         ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩, tr12, tr13} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [tr12, tr13] at hij ⊢
    have hob2 : onboardTransports 3 ⟨2, by decide⟩ =
        {⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩,
         tr13, ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩} := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [tr13] at hij ⊢
    have hob3 : onboardTransports 3 ⟨3, by decide⟩ = ∅ := by
      ext tr; rcases tr with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    refine ⟨sol, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- unique
      dsimp only [d31, paperValidDiscreteMPP]
      intro p hp b k
      fin_cases b; fin_cases p <;> simp at hp <;> fin_cases k <;> dsimp only
      · rw [hload0]; simp [sol, boolToReal_def, Finset.filter_insert, Finset.filter_singleton]
      · rw [hload0]; simp [sol, boolToReal_def, Finset.filter_insert, Finset.filter_singleton]
      · rw [hload1, Finset.sum_pair (by decide)]; simp [sol, tr12, tr13, boolToReal_def]
      · rw [hload1, Finset.sum_pair (by decide)]; simp [sol, tr12, tr13, boolToReal_def]
      · rw [hload2, Finset.sum_singleton]; simp [sol, boolToReal_def]
      · rw [hload2, Finset.sum_singleton]; simp [sol, boolToReal_def]
    · -- link
      intro tr
      have hbig : d31.toMPPInstance.bigM = 4 := rfl
      rw [hbig, hb_sum, hk_sum]
      have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
      rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
        norm_num
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
        norm_num
      · rw [huniv, Finset.sum_pair (by decide)]
        simp [paperValidDiscreteMPP, sol, k0, k1, boolToReal_def, CargoLength.teuVolume_def]
    · -- volume
      intro p
      have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
      fin_cases p
      · change (∑ tr ∈ onboardTransports 3 ⟨0, by decide⟩, ∑ l : CargoLength,
            CargoLength.teuVolume l *
              ((d31.toMPPInstance.regDemand tr l +
                d31.toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) ≤
          ∑ b : Fin d31.numBays, ∑ k : Fin (d31.toMPPInstance.hatchCovers b - 1),
            d31.toMPPInstance.volCap ⟨b, k⟩ *
              ∑ tr ∈ onboardTransports 3 ⟨0, by decide⟩,
                boolToReal (sol.useBlock ⟨b, k⟩ tr)
        rw [hob0, hb_sum, hk_sum]
        simp_rw [huniv]
        simp [DiscreteMPPInstance.toMPPInstance, d31, paperValidDiscreteMPP, sol, b0, k0, k1,
          boolToReal_def, CargoLength.teuVolume_def, Finset.filter_insert, Finset.filter_singleton,
          Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
      · change (∑ tr ∈ onboardTransports 3 ⟨1, by decide⟩, ∑ l : CargoLength,
            CargoLength.teuVolume l *
              ((d31.toMPPInstance.regDemand tr l +
                d31.toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) ≤
          ∑ b : Fin d31.numBays, ∑ k : Fin (d31.toMPPInstance.hatchCovers b - 1),
            d31.toMPPInstance.volCap ⟨b, k⟩ *
              ∑ tr ∈ onboardTransports 3 ⟨1, by decide⟩,
                boolToReal (sol.useBlock ⟨b, k⟩ tr)
        rw [hob1, hb_sum, hk_sum]
        simp_rw [huniv]
        simp [DiscreteMPPInstance.toMPPInstance, d31, paperValidDiscreteMPP, sol, b0, k0, k1,
          tr12, tr13, boolToReal_def, CargoLength.teuVolume_def, Finset.filter_insert,
          Finset.filter_singleton, Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
        norm_num
      · change (∑ tr ∈ onboardTransports 3 ⟨2, by decide⟩, ∑ l : CargoLength,
            CargoLength.teuVolume l *
              ((d31.toMPPInstance.regDemand tr l +
                d31.toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) ≤
          ∑ b : Fin d31.numBays, ∑ k : Fin (d31.toMPPInstance.hatchCovers b - 1),
            d31.toMPPInstance.volCap ⟨b, k⟩ *
              ∑ tr ∈ onboardTransports 3 ⟨2, by decide⟩,
                boolToReal (sol.useBlock ⟨b, k⟩ tr)
        rw [hob2, hb_sum, hk_sum]
        simp_rw [huniv]
        simp [DiscreteMPPInstance.toMPPInstance, d31, paperValidDiscreteMPP, sol, b0, k0, k1,
          tr13, boolToReal_def, CargoLength.teuVolume_def, Finset.filter_insert,
          Finset.filter_singleton, Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
        norm_num
      · change (∑ tr ∈ onboardTransports 3 ⟨3, by decide⟩, ∑ l : CargoLength,
            CargoLength.teuVolume l *
              ((d31.toMPPInstance.regDemand tr l +
                d31.toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) ≤
          ∑ b : Fin d31.numBays, ∑ k : Fin (d31.toMPPInstance.hatchCovers b - 1),
            d31.toMPPInstance.volCap ⟨b, k⟩ *
              ∑ tr ∈ onboardTransports 3 ⟨3, by decide⟩,
                boolToReal (sol.useBlock ⟨b, k⟩ tr)
        rw [hob3]; simp
    · -- reefer
      intro p
      have hlhs : (∑ tr ∈ onboardTransports (paperValidDiscreteMPP [3, 1]).numLegs p,
          ∑ l : CargoLength,
            ((paperValidDiscreteMPP [3, 1]).toMPPInstance.reeferDemand tr l : ℝ)) = 0 :=
        Finset.sum_eq_zero fun tr _ ↦ Finset.sum_eq_zero fun l _ ↦ by
          erw [paperValidDiscreteMPP_toMPPInstance_reeferDemand]; norm_num
      rw [hlhs]
      exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by erw [paperValidDiscreteMPP_toMPPInstance_reeferCap])
          (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    · -- weight
      intro p
      have hlhs : (∑ tr ∈ onboardTransports (paperValidDiscreteMPP [3, 1]).numLegs p,
          (paperValidDiscreteMPP [3, 1]).toMPPInstance.avgWeight tr *
            ∑ l : CargoLength,
              (((paperValidDiscreteMPP [3, 1]).toMPPInstance.regDemand tr l +
                (paperValidDiscreteMPP [3, 1]).toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) =
            0 :=
        Finset.sum_eq_zero fun tr _ ↦ by
          erw [paperValidDiscreteMPP_toMPPInstance_avgWeight, zero_mul]
      rw [hlhs]
      exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by erw [paperValidDiscreteMPP_toMPPInstance_weightCap])
          (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    · -- makespan
      intro p _ _ bp hbp
      rcases bp with ⟨b1, b2⟩
      dsimp only [d31, paperValidDiscreteMPP] at b1 b2
      fin_cases b1; fin_cases b2; simp [mem_adjacentBayPairs_iff] at hbp
    · -- trim
      intro p _
      erw [paperValidDiscreteMPP_toMPPInstance_lcgLower,
        paperValidDiscreteMPP_toMPPInstance_lcgUpper]
      have hmid : (∑ b : Fin (paperValidDiscreteMPP [3, 1]).numBays,
          (paperValidDiscreteMPP [3, 1]).toMPPInstance.bayMidPos b *
            ∑ k : Fin ((paperValidDiscreteMPP [3, 1]).toMPPInstance.hatchCovers b - 1),
              ∑ tr ∈ onboardTransports (paperValidDiscreteMPP [3, 1]).numLegs p,
              (paperValidDiscreteMPP [3, 1]).toMPPInstance.avgWeight tr *
                (paperValidDiscreteMPP [3, 1]).toMPPInstance.volCap ⟨b, k⟩ *
                boolToReal (sol.useBlock ⟨b, k⟩ tr)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          erw [paperValidDiscreteMPP_toMPPInstance_bayMidPos, zero_mul]
      rw [hmid]
      exact ⟨le_rfl, le_rfl⟩
    · -- bending
      intro p _ b
      erw [paperValidDiscreteMPP_toMPPInstance_bmLower,
        paperValidDiscreteMPP_toMPPInstance_bmUpper]
      have hmid : (∑ b' ∈ foreBays (paperValidDiscreteMPP [3, 1]).numBays b,
          (paperValidDiscreteMPP [3, 1]).toMPPInstance.longDist b' b *
            ((∑ k : Fin ((paperValidDiscreteMPP [3, 1]).toMPPInstance.hatchCovers b' - 1),
              ∑ tr ∈ onboardTransports (paperValidDiscreteMPP [3, 1]).numLegs p,
              (paperValidDiscreteMPP [3, 1]).toMPPInstance.avgWeight tr *
                (paperValidDiscreteMPP [3, 1]).toMPPInstance.volCap ⟨b', k⟩ *
                boolToReal (sol.useBlock ⟨b', k⟩ tr)) -
              (paperValidDiscreteMPP [3, 1]).toMPPInstance.buoyancy p b')) = 0 :=
        Finset.sum_eq_zero fun b' _ ↦ by
          erw [paperValidDiscreteMPP_toMPPInstance_longDist, zero_mul]
      rw [hmid]
      exact ⟨le_rfl, le_rfl⟩
    · -- irredundant
      intro tr hz bk
      have h0 := hz .ft20
      rcases tr with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;>
        simp [d31, paperValidDiscreteMPP, sol] at hij h0 ⊢

/-- Corollary: `partitionToTemplatePaper [3, 1]` also belongs to `templateFeasibleLanguage`. -/
theorem partitionToTemplatePaper_counterexample_31_template :
    partitionToTemplatePaper [3, 1] ∈ templateFeasibleLanguage :=
  irredundantTemplateFeasibleLanguage_subset partitionToTemplatePaper_counterexample_31.2

end Papers.arxiv_2408_08224
