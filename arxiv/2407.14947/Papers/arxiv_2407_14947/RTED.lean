module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu,
   and Chaoyue Zhao, "A Distributionally Robust Optimization Framework for Stochastic Assessment
   of Power System Flexibility in Economic Dispatch", arXiv:2407.14947 (v1),
   https://arxiv.org/abs/2407.14947v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14947.StochasticDuality

/-!
# Real-Time Economic Dispatch (RTED) Formulation, Matrix Embedding, and Flexibility Witness

Formalization of Section III (`\label{sec:ED}`, equations `(15a)–(15i)`) of Zhao, Fan, Ding, Liu,
and Zhao (`arXiv:2407.14947v1`) under standard Lean axioms:

1. **RTED network and feasibility predicates (`(15a)–(15i)`)**: `RTEDNetwork`,
   `IsWellFormedRTEDNetwork`, `RTEDPrevState`, `RTEDDispatch`, `RTEDHorizonDispatch`,
   `IsRTEDStepOperational`, `IsRTEDSnapshotFeasible`, `IsRTEDHorizonFeasible`,
   `isRTEDHorizonFeasible_one_iff`, and `isRTEDHorizonFeasible_iff_stepwise_and_budget`.
2. **Exact LP matrix embedding (`(15a)–(15i)` into `(3a)–(3c)`)**: `RTEDVarIdx`, `RTEDIneqIdx`,
   `RTEDEqIdx`, `rtedConstraintMatrices`, exact zero-violation equivalence
   `phi_rtedConstraintMatrices_eq_zero_iff`, deterministic flexibility characterization
   `isDetFlexFeasible_rtedConstraintMatrices_iff`, and deterministic-vs-stochastic dominance
   `detFlexOpt_rted_le_stoFlexOpt_rted`.
3. **Non-degenerate two-bus RTED witness**: concrete well-formed 2-bus, 2-generator, 1-ESS,
   1-line system (`twoBusWitnessNetwork`) demonstrating exact deterministic flexibility
   `detFlexOpt = 1 / 2` and strict stochastic flexibility improvement `1 / 2 < stoFlexOpt` under
   violation tolerance `beta = 1 / 10`.

## Main declarations

- `Papers.arxiv_2407_14947.RTEDNetwork`, `Papers.arxiv_2407_14947.IsWellFormedRTEDNetwork`,
  `Papers.arxiv_2407_14947.RTEDPrevState`, `Papers.arxiv_2407_14947.RTEDDispatch`,
  `Papers.arxiv_2407_14947.RTEDHorizonDispatch`,
  `Papers.arxiv_2407_14947.IsRTEDStepOperational`,
  `Papers.arxiv_2407_14947.IsRTEDSnapshotFeasible`,
  `Papers.arxiv_2407_14947.IsRTEDHorizonFeasible`,
  `Papers.arxiv_2407_14947.isRTEDHorizonFeasible_one_iff`,
  `Papers.arxiv_2407_14947.isRTEDHorizonFeasible_iff_stepwise_and_budget`.
- `Papers.arxiv_2407_14947.RTEDVarIdx`, `Papers.arxiv_2407_14947.RTEDIneqIdx`,
  `Papers.arxiv_2407_14947.RTEDEqIdx`, `Papers.arxiv_2407_14947.rtedConstraintMatrices`,
  `Papers.arxiv_2407_14947.phi_rtedConstraintMatrices_eq_zero_iff`,
  `Papers.arxiv_2407_14947.isDetFlexFeasible_rtedConstraintMatrices_iff`,
  `Papers.arxiv_2407_14947.detFlexOpt_rted_le_stoFlexOpt_rted`.
- `Papers.arxiv_2407_14947.twoBusWitnessNetwork`,
  `Papers.arxiv_2407_14947.isWellFormedRTEDNetwork_twoBusWitness`,
  `Papers.arxiv_2407_14947.detFlexOpt_twoBusWitness_eq`,
  `Papers.arxiv_2407_14947.detFlexOpt_lt_stoFlexOpt_twoBusWitness`.

## Source correspondence

- `arXiv:2407.14947v1`:
  - Section III (`\label{sec:ED}`, `\label{eqn-ED:PGLBD}`–`\label{range}`,
    lines 256–257): `RTEDNetwork`, `IsWellFormedRTEDNetwork`, `RTEDPrevState`, `RTEDDispatch`,
    `RTEDHorizonDispatch`, `IsRTEDStepOperational`, `IsRTEDSnapshotFeasible`,
    `IsRTEDHorizonFeasible`, `isRTEDHorizonFeasible_one_iff`,
    `isRTEDHorizonFeasible_iff_stepwise_and_budget`, `rtedConstraintMatrices`,
    `phi_rtedConstraintMatrices_eq_zero_iff`.
  - Section I / Abstract / Section IV-A (`detFlexOpt < stoFlexOpt`):
    `twoBusWitnessNetwork`, `detFlexOpt_twoBusWitness_eq`,
    `detFlexOpt_lt_stoFlexOpt_twoBusWitness`.

## Formalization Notes

- In `(15h)`, the source writes `∀ d_{b,t} ∈ U_{b,t}` inside the definition
  of the scenario-indexed feasible region `X(d)`; in the two-stage recourse formulation `φ(ξ)`,
  the power balance constraint is evaluated at the given net-load realization `d`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2407_14947

/-! ### 1. RTED Network, Dispatch Trajectories, and Feasibility Predicates -/

section RTEDDefs

/-- Network and economic dispatch parameters `(15a)–(15i)` for power generators `G`,
energy storage systems (ESS) `E`, buses `B`, and transmission lines `L`. -/
@[ext]
structure RTEDNetwork (B G E L : Type*) where
  /-- Minimum active power output `P_n^{\min}` for each generator `n ∈ G`. -/
  pGenMin : G → ℝ
  /-- Maximum active power output `P_n^{\max}` for each generator `n ∈ G`. -/
  pGenMax : G → ℝ
  /-- Ramp-down limit `RD_n` for each generator `n ∈ G`. -/
  rampDown : G → ℝ
  /-- Ramp-up limit `RU_n` for each generator `n ∈ G`. -/
  rampUp : G → ℝ
  /-- Generation cost coefficient `C_n^G` for each generator `n ∈ G`. -/
  costGen : G → ℝ
  /-- Minimum state of charge `E_i^{\min}` for each ESS `i ∈ E`. -/
  eMin : E → ℝ
  /-- Maximum state of charge `E_i^{\max}` for each ESS `i ∈ E`. -/
  eMax : E → ℝ
  /-- Maximum charging rate `P_{c,i}^{\max}` for each ESS `i ∈ E`. -/
  pChargeMax : E → ℝ
  /-- Maximum discharging rate `P_{dc,i}^{\max}` for each ESS `i ∈ E`. -/
  pDischargeMax : E → ℝ
  /-- Discharging cost coefficient `C_i^{ESS}` for each ESS `i ∈ E`. -/
  costESS : E → ℝ
  /-- Power transfer shift factor `SF_{b,l}` between bus `b ∈ B` and line `l ∈ L`. -/
  shiftFactor : B → L → ℝ
  /-- Thermal transmission capacity `F_l` on line `l ∈ L`. -/
  lineCap : L → ℝ
  /-- Subset `G^b` of generators located at bus `b ∈ B`. -/
  genAtBus : B → Finset G
  /-- Subset `E^b` of energy storage systems located at bus `b ∈ B`. -/
  essAtBus : B → Finset E
  /-- Total generation and ESS operating cost budget `τ`. -/
  budget : ℝ

/-- Structural well-formedness of an `RTEDNetwork`: ordered non-negative generator/ESS/line
limits and unique bus assignment partitioning `G` across `genAtBus` and `E` across `essAtBus`. -/
def IsWellFormedRTEDNetwork {B G E L : Type*} (net : RTEDNetwork B G E L) : Prop :=
  (∀ g, 0 ≤ net.pGenMin g ∧ net.pGenMin g ≤ net.pGenMax g) ∧
    (∀ g, 0 ≤ net.rampDown g ∧ 0 ≤ net.rampUp g) ∧
    (∀ i, 0 ≤ net.eMin i ∧ net.eMin i ≤ net.eMax i) ∧
    (∀ i, 0 ≤ net.pChargeMax i ∧ 0 ≤ net.pDischargeMax i) ∧ (∀ l, 0 ≤ net.lineCap l) ∧
    (∀ g, ∃! b, g ∈ net.genAtBus b) ∧ (∀ i, ∃! b, i ∈ net.essAtBus b)

lemma isWellFormedRTEDNetwork_def {B G E L : Type*} (net : RTEDNetwork B G E L) :
    IsWellFormedRTEDNetwork net =
      ((∀ g, 0 ≤ net.pGenMin g ∧ net.pGenMin g ≤ net.pGenMax g) ∧
        (∀ g, 0 ≤ net.rampDown g ∧ 0 ≤ net.rampUp g) ∧
        (∀ i, 0 ≤ net.eMin i ∧ net.eMin i ≤ net.eMax i) ∧
        (∀ i, 0 ≤ net.pChargeMax i ∧ 0 ≤ net.pDischargeMax i) ∧ (∀ l, 0 ≤ net.lineCap l) ∧
        (∀ g, ∃! b, g ∈ net.genAtBus b) ∧ (∀ i, ∃! b, i ∈ net.essAtBus b)) := rfl

@[simp, grind =] lemma isWellFormedRTEDNetwork_iff {B G E L : Type*}
    {net : RTEDNetwork B G E L} :
    IsWellFormedRTEDNetwork net ↔
      (∀ g, 0 ≤ net.pGenMin g ∧ net.pGenMin g ≤ net.pGenMax g) ∧
        (∀ g, 0 ≤ net.rampDown g ∧ 0 ≤ net.rampUp g) ∧
        (∀ i, 0 ≤ net.eMin i ∧ net.eMin i ≤ net.eMax i) ∧
        (∀ i, 0 ≤ net.pChargeMax i ∧ 0 ≤ net.pDischargeMax i) ∧ (∀ l, 0 ≤ net.lineCap l) ∧
        (∀ g, ∃! b, g ∈ net.genAtBus b) ∧ (∀ i, ∃! b, i ∈ net.essAtBus b) := Iff.rfl

/-- Fixed prior-interval state `(p^G_{n,t-1}, E^{ESS}_{i,t-1})` entering an RTED interval. -/
@[ext]
structure RTEDPrevState (G E : Type*) where
  /-- Prior-interval generator active power output `p^G_{n,t-1}`. -/
  pGenPrev : G → ℝ
  /-- Prior-interval ESS state of charge `E^{ESS}_{i,t-1}`. -/
  eESSPrev : E → ℝ

/-- Single-interval RTED decision vector `(p^G, p^{ESS}, E^{ESS})`. -/
@[ext]
structure RTEDDispatch (G E : Type*) where
  /-- Generator active power output `p^G_n`. -/
  pGen : G → ℝ
  /-- ESS net active power output `p^{ESS}_i` (negative charging, positive discharging). -/
  pESS : E → ℝ
  /-- ESS state of charge `E^{ESS}_i`. -/
  eESS : E → ℝ

/-- Multi-period RTED decision trajectory `(p^G_t, p^{ESS}_t, E^{ESS}_t)` indexed by `t : T`. -/
@[ext]
structure RTEDHorizonDispatch (T G E : Type*) where
  /-- Generator active power outputs `p^G_{n,t}`. -/
  pGen : T → G → ℝ
  /-- ESS net active power outputs `p^{ESS}_{i,t}`. -/
  pESS : T → E → ℝ
  /-- ESS states of charge `E^{ESS}_{i,t}`. -/
  eESS : T → E → ℝ

/-- Restriction of a multi-period dispatch trajectory at period `t` to a snapshot dispatch. -/
def RTEDHorizonDispatch.atTime {T G E : Type*} (disp : RTEDHorizonDispatch T G E) (t : T) :
    RTEDDispatch G E where
  pGen := disp.pGen t
  pESS := disp.pESS t
  eESS := disp.eESS t

@[simp] lemma RTEDHorizonDispatch.atTime_pGen {T G E : Type*}
    (disp : RTEDHorizonDispatch T G E) (t : T) : (disp.atTime t).pGen = disp.pGen t := rfl

@[simp] lemma RTEDHorizonDispatch.atTime_pESS {T G E : Type*}
    (disp : RTEDHorizonDispatch T G E) (t : T) : (disp.atTime t).pESS = disp.pESS t := rfl

@[simp] lemma RTEDHorizonDispatch.atTime_eESS {T G E : Type*}
    (disp : RTEDHorizonDispatch T G E) (t : T) : (disp.atTime t).eESS = disp.eESS t := rfl

/-- Prior state induced by period `t` of a multi-period dispatch trajectory. -/
def RTEDHorizonDispatch.prevAtTime {T G E : Type*} (disp : RTEDHorizonDispatch T G E) (t : T) :
    RTEDPrevState G E where
  pGenPrev := disp.pGen t
  eESSPrev := disp.eESS t

@[simp] lemma RTEDHorizonDispatch.prevAtTime_pGenPrev {T G E : Type*}
    (disp : RTEDHorizonDispatch T G E) (t : T) :
    (disp.prevAtTime t).pGenPrev = disp.pGen t := rfl

@[simp] lemma RTEDHorizonDispatch.prevAtTime_eESSPrev {T G E : Type*}
    (disp : RTEDHorizonDispatch T G E) (t : T) :
    (disp.prevAtTime t).eESSPrev = disp.eESS t := rfl

section RTEDFeasible

variable {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]

/-- Physical operational constraints `(15a)–(15f), (15h)–(15i)` for a single RTED interval
(excluding the horizon-cumulative cost budget `(15g)`). -/
def IsRTEDStepOperational (net : RTEDNetwork B G E L) (prev : RTEDPrevState G E)
    (d : B → ℝ) (disp : RTEDDispatch G E) : Prop :=
  (∀ g, net.pGenMin g ≤ disp.pGen g ∧ disp.pGen g ≤ net.pGenMax g) ∧
    (∀ g, -net.rampDown g ≤ disp.pGen g - prev.pGenPrev g ∧
      disp.pGen g - prev.pGenPrev g ≤ net.rampUp g) ∧
    (∀ i, disp.eESS i = prev.eESSPrev i - disp.pESS i) ∧
    (∀ i, net.eMin i ≤ disp.eESS i ∧ disp.eESS i ≤ net.eMax i) ∧
    (∀ i, -net.pChargeMax i ≤ disp.pESS i ∧ disp.pESS i ≤ net.pDischargeMax i) ∧
    (∀ l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen g) +
      (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)| ≤ net.lineCap l) ∧
    ((∑ g, disp.pGen g) + (∑ i, disp.pESS i) - ∑ b, d b = 0) ∧ (∀ g, 0 ≤ disp.pGen g)

@[simp, grind =] lemma isRTEDStepOperational_iff {net : RTEDNetwork B G E L}
    {prev : RTEDPrevState G E} {d : B → ℝ} {disp : RTEDDispatch G E} :
    IsRTEDStepOperational net prev d disp ↔
      (∀ g, net.pGenMin g ≤ disp.pGen g ∧ disp.pGen g ≤ net.pGenMax g) ∧
        (∀ g, -net.rampDown g ≤ disp.pGen g - prev.pGenPrev g ∧
          disp.pGen g - prev.pGenPrev g ≤ net.rampUp g) ∧
        (∀ i, disp.eESS i = prev.eESSPrev i - disp.pESS i) ∧
        (∀ i, net.eMin i ≤ disp.eESS i ∧ disp.eESS i ≤ net.eMax i) ∧
        (∀ i, -net.pChargeMax i ≤ disp.pESS i ∧ disp.pESS i ≤ net.pDischargeMax i) ∧
        (∀ l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen g) +
          (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)| ≤ net.lineCap l) ∧
        ((∑ g, disp.pGen g) + (∑ i, disp.pESS i) - ∑ b, d b = 0) ∧ (∀ g, 0 ≤ disp.pGen g) :=
  Iff.rfl

/-- Single-interval RTED feasibility `(15a)–(15i)` at realization `d : B → ℝ` and prior state
`prev : RTEDPrevState G E` (`|T| = 1`, lines 256–257). -/
def IsRTEDSnapshotFeasible (net : RTEDNetwork B G E L) (prev : RTEDPrevState G E)
    (d : B → ℝ) (disp : RTEDDispatch G E) : Prop :=
  (∀ g, net.pGenMin g ≤ disp.pGen g ∧ disp.pGen g ≤ net.pGenMax g) ∧
    (∀ g, -net.rampDown g ≤ disp.pGen g - prev.pGenPrev g ∧
      disp.pGen g - prev.pGenPrev g ≤ net.rampUp g) ∧
    (∀ i, disp.eESS i = prev.eESSPrev i - disp.pESS i) ∧
    (∀ i, net.eMin i ≤ disp.eESS i ∧ disp.eESS i ≤ net.eMax i) ∧
    (∀ i, -net.pChargeMax i ≤ disp.pESS i ∧ disp.pESS i ≤ net.pDischargeMax i) ∧
    (∀ l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen g) +
      (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)| ≤ net.lineCap l) ∧
    ((∑ g, net.costGen g * disp.pGen g) + ∑ i, net.costESS i * disp.pESS i ≤ net.budget) ∧
    ((∑ g, disp.pGen g) + (∑ i, disp.pESS i) - ∑ b, d b = 0) ∧ (∀ g, 0 ≤ disp.pGen g)

@[simp, grind =] lemma isRTEDSnapshotFeasible_iff {net : RTEDNetwork B G E L}
    {prev : RTEDPrevState G E} {d : B → ℝ} {disp : RTEDDispatch G E} :
    IsRTEDSnapshotFeasible net prev d disp ↔
      (∀ g, net.pGenMin g ≤ disp.pGen g ∧ disp.pGen g ≤ net.pGenMax g) ∧
        (∀ g, -net.rampDown g ≤ disp.pGen g - prev.pGenPrev g ∧
          disp.pGen g - prev.pGenPrev g ≤ net.rampUp g) ∧
        (∀ i, disp.eESS i = prev.eESSPrev i - disp.pESS i) ∧
        (∀ i, net.eMin i ≤ disp.eESS i ∧ disp.eESS i ≤ net.eMax i) ∧
        (∀ i, -net.pChargeMax i ≤ disp.pESS i ∧ disp.pESS i ≤ net.pDischargeMax i) ∧
        (∀ l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen g) +
          (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)| ≤ net.lineCap l) ∧
        ((∑ g, net.costGen g * disp.pGen g) + ∑ i, net.costESS i * disp.pESS i ≤ net.budget) ∧
        ((∑ g, disp.pGen g) + (∑ i, disp.pESS i) - ∑ b, d b = 0) ∧ (∀ g, 0 ≤ disp.pGen g) :=
  Iff.rfl

/-- Decomposition of single-interval RTED feasibility into operational constraints and budget. -/
theorem isRTEDSnapshotFeasible_iff_stepOperational_and_budget {net : RTEDNetwork B G E L}
    {prev : RTEDPrevState G E} {d : B → ℝ} {disp : RTEDDispatch G E} :
    IsRTEDSnapshotFeasible net prev d disp ↔
      IsRTEDStepOperational net prev d disp ∧
        ((∑ g, net.costGen g * disp.pGen g) + ∑ i, net.costESS i * disp.pESS i ≤ net.budget) := by
  simp only [isRTEDSnapshotFeasible_iff, isRTEDStepOperational_iff]
  tauto

/-- Multi-period RTED feasibility `(15a)–(15i)` over horizon `Fin T` with initial state `init`
and net load trajectory `d : Fin T → B → ℝ`. -/
def IsRTEDHorizonFeasible {T : ℕ} (net : RTEDNetwork B G E L) (init : RTEDPrevState G E)
    (d : Fin T → B → ℝ) (disp : RTEDHorizonDispatch (Fin T) G E) : Prop :=
  (∀ t g, net.pGenMin g ≤ disp.pGen t g ∧ disp.pGen t g ≤ net.pGenMax g) ∧
    (∀ (hT : 0 < T) g, -net.rampDown g ≤ disp.pGen ⟨0, hT⟩ g - init.pGenPrev g ∧
      disp.pGen ⟨0, hT⟩ g - init.pGenPrev g ≤ net.rampUp g) ∧
    (∀ {T'} (hEq : T = T' + 1) (t : Fin T') g,
      -net.rampDown g ≤ disp.pGen (Fin.cast hEq.symm t.succ) g -
        disp.pGen (Fin.cast hEq.symm t.castSucc) g ∧
      disp.pGen (Fin.cast hEq.symm t.succ) g -
        disp.pGen (Fin.cast hEq.symm t.castSucc) g ≤ net.rampUp g) ∧
    (∀ (hT : 0 < T) i, disp.eESS ⟨0, hT⟩ i = init.eESSPrev i - disp.pESS ⟨0, hT⟩ i) ∧
    (∀ {T'} (hEq : T = T' + 1) (t : Fin T') i, disp.eESS (Fin.cast hEq.symm t.succ) i =
      disp.eESS (Fin.cast hEq.symm t.castSucc) i - disp.pESS (Fin.cast hEq.symm t.succ) i) ∧
    (∀ t i, net.eMin i ≤ disp.eESS t i ∧ disp.eESS t i ≤ net.eMax i) ∧
    (∀ t i, -net.pChargeMax i ≤ disp.pESS t i ∧ disp.pESS t i ≤ net.pDischargeMax i) ∧
    (∀ t l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen t g) +
      (∑ i ∈ net.essAtBus b, disp.pESS t i) - d t b)| ≤ net.lineCap l) ∧
    ((∑ t : Fin T, ((∑ g, net.costGen g * disp.pGen t g) +
      ∑ i, net.costESS i * disp.pESS t i)) ≤ net.budget) ∧
    (∀ t, (∑ g, disp.pGen t g) + (∑ i, disp.pESS t i) - ∑ b, d t b = 0) ∧
    (∀ t g, 0 ≤ disp.pGen t g)

@[simp, grind =] lemma isRTEDHorizonFeasible_iff {T : ℕ} {net : RTEDNetwork B G E L}
    {init : RTEDPrevState G E} {d : Fin T → B → ℝ} {disp : RTEDHorizonDispatch (Fin T) G E} :
    IsRTEDHorizonFeasible net init d disp ↔
      (∀ t g, net.pGenMin g ≤ disp.pGen t g ∧ disp.pGen t g ≤ net.pGenMax g) ∧
        (∀ (hT : 0 < T) g, -net.rampDown g ≤ disp.pGen ⟨0, hT⟩ g - init.pGenPrev g ∧
          disp.pGen ⟨0, hT⟩ g - init.pGenPrev g ≤ net.rampUp g) ∧
        (∀ {T'} (hEq : T = T' + 1) (t : Fin T') g,
          -net.rampDown g ≤ disp.pGen (Fin.cast hEq.symm t.succ) g -
            disp.pGen (Fin.cast hEq.symm t.castSucc) g ∧
          disp.pGen (Fin.cast hEq.symm t.succ) g -
            disp.pGen (Fin.cast hEq.symm t.castSucc) g ≤ net.rampUp g) ∧
        (∀ (hT : 0 < T) i, disp.eESS ⟨0, hT⟩ i = init.eESSPrev i - disp.pESS ⟨0, hT⟩ i) ∧
        (∀ {T'} (hEq : T = T' + 1) (t : Fin T') i, disp.eESS (Fin.cast hEq.symm t.succ) i =
          disp.eESS (Fin.cast hEq.symm t.castSucc) i - disp.pESS (Fin.cast hEq.symm t.succ) i) ∧
        (∀ t i, net.eMin i ≤ disp.eESS t i ∧ disp.eESS t i ≤ net.eMax i) ∧
        (∀ t i, -net.pChargeMax i ≤ disp.pESS t i ∧ disp.pESS t i ≤ net.pDischargeMax i) ∧
        (∀ t l, |∑ b, net.shiftFactor b l * ((∑ g ∈ net.genAtBus b, disp.pGen t g) +
          (∑ i ∈ net.essAtBus b, disp.pESS t i) - d t b)| ≤ net.lineCap l) ∧
        ((∑ t : Fin T, ((∑ g, net.costGen g * disp.pGen t g) +
          ∑ i, net.costESS i * disp.pESS t i)) ≤ net.budget) ∧
        (∀ t, (∑ g, disp.pGen t g) + (∑ i, disp.pESS t i) - ∑ b, d t b = 0) ∧
        (∀ t g, 0 ≤ disp.pGen t g) := Iff.rfl

/-- Exact equivalence between single-interval horizon feasibility (`T = 1`) and snapshot
feasibility `IsRTEDSnapshotFeasible`. -/
theorem isRTEDHorizonFeasible_one_iff (net : RTEDNetwork B G E L) (init : RTEDPrevState G E)
    (d : Fin 1 → B → ℝ) (disp : RTEDHorizonDispatch (Fin 1) G E) :
    IsRTEDHorizonFeasible net init d disp ↔
      IsRTEDSnapshotFeasible net init (d 0) (disp.atTime 0) := by
  simp only [isRTEDHorizonFeasible_iff, isRTEDSnapshotFeasible_iff,
    RTEDHorizonDispatch.atTime_pGen, RTEDHorizonDispatch.atTime_pESS,
    RTEDHorizonDispatch.atTime_eESS, Fin.forall_fin_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  refine ⟨fun ⟨h1, h2, _, h4, _, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2 Nat.zero_lt_one, h4 Nat.zero_lt_one, h6, h7, h8, h9, h10, h11⟩,
    fun ⟨h1, h2, h4, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, fun _ ↦ h2, fun {T'} hEq t ↦ by
        have ht : T' = 0 := by omega
        exact (Fin.elim0 (ht ▸ t) : False).elim,
      fun _ ↦ h4, fun {T'} hEq t ↦ by
        have ht : T' = 0 := by omega
        exact (Fin.elim0 (ht ▸ t) : False).elim,
      h6, h7, h8, h9, h10, h11⟩⟩

/-- **Sequential interval decomposition of multi-period RTED** (Section III, lines 256–257):
a multi-period dispatch trajectory is feasible on `Fin T` if and only if period `0` satisfies the
single-interval operational constraints relative to `init`, each subsequent period `t + 1`
satisfies the single-interval operational constraints relative to period `t`, and total horizon
cost is at most `net.budget`. -/
theorem isRTEDHorizonFeasible_iff_stepwise_and_budget {T : ℕ} (net : RTEDNetwork B G E L)
    (init : RTEDPrevState G E) (d : Fin T → B → ℝ) (disp : RTEDHorizonDispatch (Fin T) G E) :
    IsRTEDHorizonFeasible net init d disp ↔
      (∀ hT : 0 < T,
        IsRTEDStepOperational net init (d ⟨0, hT⟩) (disp.atTime ⟨0, hT⟩)) ∧
      (∀ {T'} (hEq : T = T' + 1) (t : Fin T'),
        IsRTEDStepOperational net (disp.prevAtTime (Fin.cast hEq.symm t.castSucc))
          (d (Fin.cast hEq.symm t.succ)) (disp.atTime (Fin.cast hEq.symm t.succ))) ∧
      ((∑ t : Fin T, ((∑ g, net.costGen g * disp.pGen t g) +
        ∑ i, net.costESS i * disp.pESS t i)) ≤ net.budget) := by
  simp only [isRTEDHorizonFeasible_iff, isRTEDStepOperational_iff,
    RTEDHorizonDispatch.atTime_pGen, RTEDHorizonDispatch.atTime_pESS,
    RTEDHorizonDispatch.atTime_eESS, RTEDHorizonDispatch.prevAtTime_pGenPrev,
    RTEDHorizonDispatch.prevAtTime_eESSPrev]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨fun hT ↦ ⟨h1 ⟨0, hT⟩, h2 hT, h4 hT, h6 ⟨0, hT⟩, h7 ⟨0, hT⟩, h8 ⟨0, hT⟩, h10 ⟨0, hT⟩,
        h11 ⟨0, hT⟩⟩,
      fun hEq t ↦ ⟨h1 _, h3 hEq t, h5 hEq t, h6 _, h7 _, h8 _, h10 _, h11 _⟩, h9⟩,
    fun ⟨h0, hsucc, hbud⟩ ↦ by
      have hStep : ∀ {P : Fin T → Prop}, (∀ hT : 0 < T, P ⟨0, hT⟩) →
          (∀ {T'} (hEq : T = T' + 1) (t : Fin T'), P (Fin.cast hEq.symm t.succ)) →
          ∀ t, P t := by
        intro P hp0 hps ⟨k, hk⟩
        cases k with
        | zero => exact hp0 hk
        | succ k' =>
          obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
          exact hps rfl ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      exact ⟨hStep (fun hT ↦ (h0 hT).1) (fun hEq t ↦ (hsucc hEq t).1),
        fun hT ↦ (h0 hT).2.1, fun hEq t ↦ (hsucc hEq t).2.1,
        fun hT ↦ (h0 hT).2.2.1, fun hEq t ↦ (hsucc hEq t).2.2.1,
        hStep (fun hT ↦ (h0 hT).2.2.2.1) (fun hEq t ↦ (hsucc hEq t).2.2.2.1),
        hStep (fun hT ↦ (h0 hT).2.2.2.2.1) (fun hEq t ↦ (hsucc hEq t).2.2.2.2.1),
        hStep (fun hT ↦ (h0 hT).2.2.2.2.2.1) (fun hEq t ↦ (hsucc hEq t).2.2.2.2.2.1),
        hbud,
        hStep (fun hT ↦ (h0 hT).2.2.2.2.2.2.1) (fun hEq t ↦ (hsucc hEq t).2.2.2.2.2.2.1),
        hStep (fun hT ↦ (h0 hT).2.2.2.2.2.2.2) (fun hEq t ↦ (hsucc hEq t).2.2.2.2.2.2.2)⟩⟩

end RTEDFeasible

end RTEDDefs

/-! ### 2. Exact LP Matrix Embedding of Single-Interval RTED (`(15a)–(15i)` into `(3a)–(3c)`) -/

section RTEDMatrixEmbedding

open Matrix

/-- Decision variable index `G ⊕ E ⊕ E` encoding `(p^G, p^{ESS}, E^{ESS})` in `(3)`. -/
abbrev RTEDVarIdx (G E : Type*) : Type _ := G ⊕ E ⊕ E

/-- Inequality constraint index for single-interval RTED `(15a)–(15b), (15d)–(15g), (15i)`. -/
inductive RTEDIneqIdx (G E L : Type*) : Type _
  | genMin (g : G)
  | genMax (g : G)
  | rampDown (g : G)
  | rampUp (g : G)
  | socMin (i : E)
  | socMax (i : E)
  | chargeMax (i : E)
  | dischargeMax (i : E)
  | lineUpper (l : L)
  | lineLower (l : L)
  | costBudget
  | genNonneg (g : G)
  deriving DecidableEq, Fintype

/-- Equality constraint index `E ⊕ Unit` for single-interval RTED `(15c), (15h)`. -/
abbrev RTEDEqIdx (E : Type*) : Type _ := E ⊕ Unit

/-- Convert an `RTEDDispatch G E` into a flat decision vector `RTEDVarIdx G E → ℝ`. -/
def RTEDDispatch.toVec {G E : Type*} (disp : RTEDDispatch G E) : RTEDVarIdx G E → ℝ
  | Sum.inl g => disp.pGen g
  | Sum.inr (Sum.inl i) => disp.pESS i
  | Sum.inr (Sum.inr i) => disp.eESS i

@[simp] lemma RTEDDispatch.toVec_gen {G E : Type*} (disp : RTEDDispatch G E) (g : G) :
    disp.toVec (Sum.inl g) = disp.pGen g := rfl

@[simp] lemma RTEDDispatch.toVec_pESS {G E : Type*} (disp : RTEDDispatch G E) (i : E) :
    disp.toVec (Sum.inr (Sum.inl i)) = disp.pESS i := rfl

@[simp] lemma RTEDDispatch.toVec_eESS {G E : Type*} (disp : RTEDDispatch G E) (i : E) :
    disp.toVec (Sum.inr (Sum.inr i)) = disp.eESS i := rfl

/-- Recover an `RTEDDispatch G E` from a flat decision vector `x : RTEDVarIdx G E → ℝ`. -/
def RTEDDispatch.ofVec {G E : Type*} (x : RTEDVarIdx G E → ℝ) : RTEDDispatch G E where
  pGen g := x (Sum.inl g)
  pESS i := x (Sum.inr (Sum.inl i))
  eESS i := x (Sum.inr (Sum.inr i))

@[simp] lemma RTEDDispatch.ofVec_toVec {G E : Type*} (disp : RTEDDispatch G E) :
    RTEDDispatch.ofVec disp.toVec = disp := by
  ext <;> rfl

@[simp] lemma RTEDDispatch.toVec_ofVec {G E : Type*} (x : RTEDVarIdx G E → ℝ) :
    (RTEDDispatch.ofVec x).toVec = x := by
  funext v; rcases v with g | (i | i) <;> rfl

/-- Exact `ConstraintMatrices` representation of single-interval RTED `(15a)–(15i)` at prior
state `prev : RTEDPrevState G E`. -/
noncomputable def rtedConstraintMatrices {B G E L : Type*} [Fintype B] [DecidableEq G]
    [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) :
    ConstraintMatrices B (RTEDVarIdx G E) (RTEDIneqIdx G E L) (RTEDEqIdx E) where
  A₁ r v := match r, v with
    | .genMin g, Sum.inl g' => if g = g' then -1 else 0
    | .genMax g, Sum.inl g' => if g = g' then 1 else 0
    | .rampDown g, Sum.inl g' => if g = g' then -1 else 0
    | .rampUp g, Sum.inl g' => if g = g' then 1 else 0
    | .socMin i, Sum.inr (Sum.inr i') => if i = i' then -1 else 0
    | .socMax i, Sum.inr (Sum.inr i') => if i = i' then 1 else 0
    | .chargeMax i, Sum.inr (Sum.inl i') => if i = i' then -1 else 0
    | .dischargeMax i, Sum.inr (Sum.inl i') => if i = i' then 1 else 0
    | .lineUpper l, Sum.inl g => ∑ b, if g ∈ net.genAtBus b then net.shiftFactor b l else 0
    | .lineUpper l, Sum.inr (Sum.inl i) =>
        ∑ b, if i ∈ net.essAtBus b then net.shiftFactor b l else 0
    | .lineLower l, Sum.inl g => -(∑ b, if g ∈ net.genAtBus b then net.shiftFactor b l else 0)
    | .lineLower l, Sum.inr (Sum.inl i) =>
        -(∑ b, if i ∈ net.essAtBus b then net.shiftFactor b l else 0)
    | .costBudget, Sum.inl g => net.costGen g
    | .costBudget, Sum.inr (Sum.inl i) => net.costESS i
    | .genNonneg g, Sum.inl g' => if g = g' then -1 else 0
    | _, _ => 0
  h₁ r := match r with
    | .genMin g => -net.pGenMin g
    | .genMax g => net.pGenMax g
    | .rampDown g => net.rampDown g - prev.pGenPrev g
    | .rampUp g => net.rampUp g + prev.pGenPrev g
    | .socMin i => -net.eMin i
    | .socMax i => net.eMax i
    | .chargeMax i => net.pChargeMax i
    | .dischargeMax i => net.pDischargeMax i
    | .lineUpper l => net.lineCap l
    | .lineLower l => net.lineCap l
    | .costBudget => net.budget
    | .genNonneg _ => 0
  H₁ r b := match r with
    | .lineUpper l => net.shiftFactor b l
    | .lineLower l => -net.shiftFactor b l
    | _ => 0
  A₂ r v := match r, v with
    | Sum.inl i, Sum.inr (Sum.inr i') => if i = i' then 1 else 0
    | Sum.inl i, Sum.inr (Sum.inl i') => if i = i' then 1 else 0
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inr (), Sum.inr (Sum.inl _) => 1
    | _, _ => 0
  h₂ r := match r with
    | Sum.inl i => prev.eESSPrev i
    | Sum.inr () => 0
  H₂ r _ := match r with
    | Sum.inl _ => 0
    | Sum.inr () => 1

private lemma mulVec_rted_A₁_genMin {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (g : G) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.genMin g) = -disp.pGen g := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_genMax {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (g : G) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.genMax g) = disp.pGen g := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_rampDown {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (g : G) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.rampDown g) = -disp.pGen g := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_rampUp {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (g : G) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.rampUp g) = disp.pGen g := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_socMin {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (i : E) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.socMin i) = -disp.eESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_socMax {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (i : E) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.socMax i) = disp.eESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_chargeMax {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (i : E) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.chargeMax i) = -disp.pESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_dischargeMax {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (i : E) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.dischargeMax i) = disp.pESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_costBudget {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) .costBudget =
      (∑ g, net.costGen g * disp.pGen g) + ∑ i, net.costESS i * disp.pESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_genNonneg {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (g : G) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.genNonneg g) = -disp.pGen g := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rted_A₁_lineUpper {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (l : L) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.lineUpper l) =
      ∑ b, net.shiftFactor b l *
        ((∑ g ∈ net.genAtBus b, disp.pGen g) + ∑ i ∈ net.essAtBus b, disp.pESS i) := by
  simp only [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type,
    RTEDDispatch.toVec_gen, RTEDDispatch.toVec_pESS, RTEDDispatch.toVec_eESS, zero_mul,
    Finset.sum_const_zero, add_zero]
  have hG : (∑ g : G, (∑ b : B, if g ∈ net.genAtBus b then net.shiftFactor b l else 0) *
      disp.pGen g) =
      ∑ b : B, net.shiftFactor b l * ∑ g ∈ net.genAtBus b, disp.pGen g := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun g hg ↦ g) (fun g hg ↦ (Finset.mem_filter.mp hg).2)
      (fun _ _ _ _ h ↦ h) (fun g hg ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hE : (∑ i : E, (∑ b : B, if i ∈ net.essAtBus b then net.shiftFactor b l else 0) *
      disp.pESS i) =
      ∑ b : B, net.shiftFactor b l * ∑ i ∈ net.essAtBus b, disp.pESS i := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun i hi ↦ i) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ h) (fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hG, hE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma mulVec_rted_A₁_lineLower {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (l : L) :
    ((rtedConstraintMatrices net prev).A₁ *ᵥ disp.toVec) (.lineLower l) =
      -(∑ b, net.shiftFactor b l *
        ((∑ g ∈ net.genAtBus b, disp.pGen g) + ∑ i ∈ net.essAtBus b, disp.pESS i)) := by
  have h := mulVec_rted_A₁_lineUpper net prev disp l
  simp only [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type,
    RTEDDispatch.toVec_gen, RTEDDispatch.toVec_pESS, RTEDDispatch.toVec_eESS, zero_mul,
    Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib] at h ⊢
  linarith

private lemma mulVec_rted_A₂_inl {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) (i : E) :
    ((rtedConstraintMatrices net prev).A₂ *ᵥ disp.toVec) (Sum.inl i) =
      disp.eESS i + disp.pESS i := by
  simp only [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type,
    RTEDDispatch.toVec_gen, RTEDDispatch.toVec_pESS, RTEDDispatch.toVec_eESS, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma mulVec_rted_A₂_inr {B G E L : Type*} [Fintype B] [Fintype G] [Fintype E]
    [DecidableEq G] [DecidableEq E] (net : RTEDNetwork B G E L)
    (prev : RTEDPrevState G E) (disp : RTEDDispatch G E) :
    ((rtedConstraintMatrices net prev).A₂ *ᵥ disp.toVec) (Sum.inr ()) =
      (∑ g, disp.pGen g) + ∑ i, disp.pESS i := by
  simp [rtedConstraintMatrices, mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Exact LP matrix representation of single-interval RTED `(15a)–(15i)`**:
the minimum violation objective `phi (rtedConstraintMatrices net prev) d` vanishes if and only if
there exists a dispatch `disp : RTEDDispatch G E` satisfying `IsRTEDSnapshotFeasible net prev d
disp`. -/
theorem phi_rtedConstraintMatrices_eq_zero_iff {B G E L : Type*} [Fintype B] [Fintype G]
    [Fintype E] [Fintype L] [DecidableEq G] [DecidableEq E]
    (net : RTEDNetwork B G E L) (prev : RTEDPrevState G E) (d : B → ℝ) :
    phi (rtedConstraintMatrices net prev) d = 0 ↔
      ∃ disp : RTEDDispatch G E, IsRTEDSnapshotFeasible net prev d disp := by
  rw [phi_eq_zero_iff]
  constructor
  · rintro ⟨x, hA₁, hA₂⟩
    refine ⟨RTEDDispatch.ofVec x, ?_⟩
    have hx : (RTEDDispatch.ofVec x).toVec = x := RTEDDispatch.toVec_ofVec x
    rw [← hx] at hA₁ hA₂
    refine ⟨fun g ↦ ⟨?_, ?_⟩, fun g ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩,
      fun i ↦ ⟨?_, ?_⟩, fun l ↦ ?_, ?_, ?_, fun g ↦ ?_⟩
    · have h := hA₁ (.genMin g)
      rw [mulVec_rted_A₁_genMin] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.genMax g)
      rw [mulVec_rted_A₁_genMax] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.rampDown g)
      rw [mulVec_rted_A₁_rampDown] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.rampUp g)
      rw [mulVec_rted_A₁_rampUp] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₂ (Sum.inl i)
      rw [mulVec_rted_A₂_inl] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.socMin i)
      rw [mulVec_rted_A₁_socMin] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.socMax i)
      rw [mulVec_rted_A₁_socMax] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.chargeMax i)
      rw [mulVec_rted_A₁_chargeMax] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₁ (.dischargeMax i)
      rw [mulVec_rted_A₁_dischargeMax] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have hU := hA₁ (.lineUpper l)
      have hL := hA₁ (.lineLower l)
      rw [mulVec_rted_A₁_lineUpper] at hU
      rw [mulVec_rted_A₁_lineLower] at hL
      simp only [rtedConstraintMatrices, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        at hU hL
      rw [abs_le]
      have hsum : (∑ b, net.shiftFactor b l *
          ((∑ g ∈ net.genAtBus b, (RTEDDispatch.ofVec x).pGen g) +
            (∑ i ∈ net.essAtBus b, (RTEDDispatch.ofVec x).pESS i) - d b)) =
          (∑ b, net.shiftFactor b l *
            ((∑ g ∈ net.genAtBus b, (RTEDDispatch.ofVec x).pGen g) +
              ∑ i ∈ net.essAtBus b, (RTEDDispatch.ofVec x).pESS i)) -
          ∑ b, net.shiftFactor b l * d b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsum]
      exact ⟨by linarith, by linarith⟩
    · have h := hA₁ .costBudget
      rw [mulVec_rted_A₁_costBudget] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
    · have h := hA₂ (Sum.inr ())
      rw [mulVec_rted_A₂_inr] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, one_mul, zero_add] at h
      linarith
    · have h := hA₁ (.genNonneg g)
      rw [mulVec_rted_A₁_genNonneg] at h
      simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      linarith
  · rintro ⟨disp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨disp.toVec, fun r ↦ ?_, fun r ↦ ?_⟩
    · cases r with
      | genMin g =>
        rw [mulVec_rted_A₁_genMin]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [(h1 g).1]
      | genMax g =>
        rw [mulVec_rted_A₁_genMax]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact (h1 g).2
      | rampDown g =>
        rw [mulVec_rted_A₁_rampDown]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [(h2 g).1]
      | rampUp g =>
        rw [mulVec_rted_A₁_rampUp]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [(h2 g).2]
      | socMin i =>
        rw [mulVec_rted_A₁_socMin]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [(h4 i).1]
      | socMax i =>
        rw [mulVec_rted_A₁_socMax]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact (h4 i).2
      | chargeMax i =>
        rw [mulVec_rted_A₁_chargeMax]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [(h5 i).1]
      | dischargeMax i =>
        rw [mulVec_rted_A₁_dischargeMax]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact (h5 i).2
      | lineUpper l =>
        rw [mulVec_rted_A₁_lineUpper]
        simp only [rtedConstraintMatrices, mulVec, dotProduct]
        have hl := (abs_le.mp (h6 l)).2
        have hsum : (∑ b, net.shiftFactor b l *
            ((∑ g ∈ net.genAtBus b, disp.pGen g) + (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)) =
            (∑ b, net.shiftFactor b l *
              ((∑ g ∈ net.genAtBus b, disp.pGen g) + ∑ i ∈ net.essAtBus b, disp.pESS i)) -
            ∑ b, net.shiftFactor b l * d b := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        linarith
      | lineLower l =>
        rw [mulVec_rted_A₁_lineLower]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        have hl := (abs_le.mp (h6 l)).1
        have hsum : (∑ b, net.shiftFactor b l *
            ((∑ g ∈ net.genAtBus b, disp.pGen g) + (∑ i ∈ net.essAtBus b, disp.pESS i) - d b)) =
            (∑ b, net.shiftFactor b l *
              ((∑ g ∈ net.genAtBus b, disp.pGen g) + ∑ i ∈ net.essAtBus b, disp.pESS i)) -
            ∑ b, net.shiftFactor b l * d b := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        linarith
      | costBudget =>
        rw [mulVec_rted_A₁_costBudget]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact h7
      | genNonneg g =>
        rw [mulVec_rted_A₁_genNonneg]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [h9 g]
    · rcases r with i | ⟨⟩
      · rw [mulVec_rted_A₂_inl]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, zero_mul, Finset.sum_const_zero,
          add_zero]
        linarith [h3 i]
      · rw [mulVec_rted_A₂_inr]
        simp only [rtedConstraintMatrices, mulVec, dotProduct, one_mul, zero_add]
        linarith

/-- **Deterministic RTED flexibility characterization**: `lam` is deterministically feasible for
`rtedConstraintMatrices net prev` if and only if `lam ∈ [0, 1]` and every net-load realization
`d ∈ netLoadHyperbox dBar deltaD lam` admits a feasible RTED dispatch. -/
theorem isDetFlexFeasible_rtedConstraintMatrices_iff {B G E L : Type*} [Fintype B] [Fintype G]
    [Fintype E] [Fintype L] [DecidableEq G] [DecidableEq E]
    (net : RTEDNetwork B G E L) (prev : RTEDPrevState G E) {dBar deltaD : B → ℝ} {lam : ℝ}
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsDetFlexFeasible (rtedConstraintMatrices net prev) dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ d ∈ netLoadHyperbox dBar deltaD lam,
          ∃ disp : RTEDDispatch G E, IsRTEDSnapshotFeasible net prev d disp := by
  rw [isDetFlexFeasible_iff_forall_eq_zero hdelta]
  refine and_congr_right fun _ ↦ forall₂_congr fun d _ ↦ ?_
  exact phi_rtedConstraintMatrices_eq_zero_iff net prev d

/-- **Deterministic vs. stochastic flexibility dominance on RTED**: for every tolerance `0 ≤ beta`,
nominal feasibility `phi (rtedConstraintMatrices net prev) dBar = 0`, and deviation vector
`0 ≤ deltaD`, the stochastic DRO flexibility index is at least the deterministic flexibility index
on `rtedConstraintMatrices net prev`. -/
theorem detFlexOpt_rted_le_stoFlexOpt_rted {B G E L : Type*} [Fintype B] [Fintype G]
    [Fintype E] [Fintype L] [DecidableEq G] [DecidableEq E]
    (net : RTEDNetwork B G E L) (prev : RTEDPrevState G E) {dBar deltaD : B → ℝ} {beta : ℝ}
    (hbeta : 0 ≤ beta) (hdBar : phi (rtedConstraintMatrices net prev) dBar = 0)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    detFlexOpt (rtedConstraintMatrices net prev) dBar deltaD ≤
      stoFlexOpt (rtedConstraintMatrices net prev) dBar deltaD beta :=
  detFlexOpt_le_stoFlexOpt hbeta hdBar hdelta

end RTEDMatrixEmbedding

/-! ### 3. Concrete Two-Bus RTED Intended-Domain Witness -/

section TwoBusWitness

open Matrix

/-- Concrete 2-bus, 2-generator, 1-ESS, 1-transmission-line RTED network:
- Bus 0 hosts Generator 0 (`P ∈ [0, 10]`, `RU = RD = 10`) and ESS 0 (`E ∈ [0, 10]`,
  `P_c = P_dc = 2`).
- Bus 1 hosts Generator 1 (`P ∈ [0, 10]`, `RD = 10`, `RU = 1`) and fluctuating demand.
- Transmission line 0 has shift factor `SF_{0,0} = 1`, `SF_{1,0} = 0`, and thermal limit
  `F_0 = 3`. -/
def twoBusWitnessNetwork : RTEDNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) where
  pGenMin _ := 0
  pGenMax _ := 10
  rampDown _ := 10
  rampUp g := if g = 0 then 10 else 1
  costGen _ := 1
  eMin _ := 0
  eMax _ := 10
  pChargeMax _ := 2
  pDischargeMax _ := 2
  costESS _ := 1
  shiftFactor b _ := if b = 0 then 1 else 0
  lineCap _ := 3
  genAtBus b := if b = 0 then {0} else {1}
  essAtBus b := if b = 0 then {0} else ∅
  budget := 100

/-- Prior-interval state for `twoBusWitnessNetwork`: `p^G_0 = 3`, `p^G_1 = 7`, `E^{ESS}_0 = 5`. -/
def twoBusPrevState : RTEDPrevState (Fin 2) (Fin 1) where
  pGenPrev g := if g = 0 then 3 else 7
  eESSPrev _ := 5

/-- Nominal net load vector `dBar = (0, 10)` for `twoBusWitnessNetwork`. -/
def twoBusDBar : Fin 2 → ℝ := ![0, 10]

/-- Peak net load deviation vector `deltaD = (0, 2)` for `twoBusWitnessNetwork`. -/
def twoBusDeltaD : Fin 2 → ℝ := ![0, 2]

/-- `twoBusWitnessNetwork` satisfies all structural well-formedness conditions. -/
theorem isWellFormedRTEDNetwork_twoBusWitness :
    IsWellFormedRTEDNetwork twoBusWitnessNetwork := by
  rw [isWellFormedRTEDNetwork_iff]
  refine ⟨fun g ↦ by fin_cases g <;> simp [twoBusWitnessNetwork],
    fun g ↦ by fin_cases g <;> simp [twoBusWitnessNetwork],
    fun i ↦ by fin_cases i; simp [twoBusWitnessNetwork],
    fun i ↦ by fin_cases i; simp [twoBusWitnessNetwork],
    fun l ↦ by fin_cases l; simp [twoBusWitnessNetwork],
    fun g ↦ ?_, fun i ↦ ?_⟩
  · fin_cases g
    · refine ⟨0, by simp [twoBusWitnessNetwork], fun b hb ↦ ?_⟩
      fin_cases b <;> simp [twoBusWitnessNetwork] at hb ⊢
    · refine ⟨1, by simp [twoBusWitnessNetwork], fun b hb ↦ ?_⟩
      fin_cases b <;> simp [twoBusWitnessNetwork] at hb ⊢
  · fin_cases i
    refine ⟨0, by simp [twoBusWitnessNetwork], fun b hb ↦ ?_⟩
    fin_cases b <;> simp [twoBusWitnessNetwork] at hb ⊢

private lemma twoBusDeltaD_nonneg : ∀ b : Fin 2, 0 ≤ twoBusDeltaD b := by
  intro b; fin_cases b <;> norm_num [twoBusDeltaD]

private lemma phi_twoBus_ge_sub_eleven {d : Fin 2 → ℝ} (hd0 : d 0 = 0) :
    d 1 - 11 ≤ phi (rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState) d := by
  let M := rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState
  have hAtt := exists_isViolationPrimalFeasible_and_dualMasEq_eq M d
  obtain ⟨x, u, _, _, hFeas, _, hEq, _⟩ := hAtt
  have hA₁ := hFeas.1
  have hA₂ := hFeas.2.1
  have huNonneg := hFeas.2.2
  rw [← hEq]
  have huSum : u.u₁ (.lineUpper 0) + u.u₁ (.rampUp 1) +
      u.u₂Pos ((Sum.inr () : RTEDEqIdx (Fin 1))) ≤ u.total := by
    have h1 : u.u₁ (.lineUpper 0) + u.u₁ (.rampUp 1) ≤ ∑ r, u.u₁ r :=
      Finset.add_le_sum (fun r _ ↦ huNonneg.1 r) (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
    have h2 : u.u₂Pos ((Sum.inr () : RTEDEqIdx (Fin 1))) ≤ ∑ r, u.u₂Pos r :=
      Finset.single_le_sum (fun r _ ↦ huNonneg.2.1 r) (Finset.mem_univ _)
    have h3 : 0 ≤ ∑ r, u.u₂Neg r := Finset.sum_nonneg fun r _ ↦ huNonneg.2.2 r
    rw [ViolationSlack.total_apply]
    linarith
  have hLine := hA₁ (.lineUpper 0)
  have hRamp := hA₁ (.rampUp 1)
  have hBal := hA₂ (Sum.inr ())
  have huBalNeg : 0 ≤ u.u₂Neg (Sum.inr ()) := huNonneg.2.2 (Sum.inr ())
  simp only [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.sum_const_zero, Finset.mem_singleton, Finset.notMem_empty,
    ↓reduceIte, one_ne_zero, zero_ne_one, one_mul, zero_mul, add_zero, zero_add, hd0]
    at hLine hRamp hBal
  have hL : x (Sum.inl 0) + x (Sum.inr (Sum.inl 0)) ≤ 3 + u.u₁ (.lineUpper 0) :=
    sub_le_iff_le_add.mp hLine
  have hR : x (Sum.inl 1) ≤ (1 + 7) + u.u₁ (.rampUp 1) := sub_le_iff_le_add.mp hRamp
  have hSum : x (Sum.inl 0) + x (Sum.inl 1) + x (Sum.inr (Sum.inl 0)) ≤
      11 + u.u₁ (.lineUpper 0) + u.u₁ (.rampUp 1) := by
    calc x (Sum.inl 0) + x (Sum.inl 1) + x (Sum.inr (Sum.inl 0))
        = (x (Sum.inl 0) + x (Sum.inr (Sum.inl 0))) + x (Sum.inl 1) := by ring
      _ ≤ (3 + u.u₁ (.lineUpper 0)) + ((1 + 7) + u.u₁ (.rampUp 1)) := add_le_add hL hR
      _ = 11 + u.u₁ (.lineUpper 0) + u.u₁ (.rampUp 1) := by ring
  have hB : d 1 - 11 ≤ u.u₁ (.lineUpper 0) + u.u₁ (.rampUp 1) + u.u₂Pos (Sum.inr ()) := by
    linarith [hBal, hSum, huBalNeg]
  exact hB.trans huSum

private lemma phi_twoBus_le_max_sub_eleven {d : Fin 2 → ℝ} (hd0 : d 0 = 0)
    (hd1Lo : 8 ≤ d 1) (hd1Hi : d 1 ≤ 12) :
    phi (rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState) d ≤ max 0 (d 1 - 11) := by
  let M := rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState
  let disp : RTEDDispatch (Fin 2) (Fin 1) := {
    pGen := fun g ↦ if g = 0 then max 0 (d 1 - 8) else min 8 (d 1)
    pESS := fun _ ↦ 0
    eESS := fun _ ↦ 5
  }
  let u : ViolationSlack (RTEDIneqIdx (Fin 2) (Fin 1) (Fin 1)) (RTEDEqIdx (Fin 1)) := {
    u₁ := fun r ↦ match r with
      | .lineUpper _ => max 0 (d 1 - 11)
      | _ => 0
    u₂Pos := fun _ ↦ 0
    u₂Neg := fun _ ↦ 0
  }
  have huNonneg : u.IsNonneg := by
    refine ⟨fun r ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    cases r <;> simp [u]
  have hFeas : IsViolationPrimalFeasible M d disp.toVec u := by
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, huNonneg⟩
    · cases r with
      | genMin g =>
        fin_cases g
        · rw [mulVec_rted_A₁_genMin]
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
        · rw [mulVec_rted_A₁_genMin]
          have h0 : 0 ≤ min 8 (d 1) := le_min (by norm_num) (by linarith)
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct, h0]
      | genMax g =>
        fin_cases g
        · rw [mulVec_rted_A₁_genMax]
          have h4 : max 0 (d 1 - 8) ≤ 10 := max_le (by norm_num) (by linarith)
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct, h4]
        · rw [mulVec_rted_A₁_genMax]
          have h10 : min 8 (d 1) ≤ 10 := le_trans (min_le_left _ _) (by norm_num)
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct, h10]
      | rampDown g =>
        fin_cases g
        · rw [mulVec_rted_A₁_rampDown]
          have h0 : 0 ≤ max 0 (d 1 - 8) := le_max_left _ _
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, disp, u,
            mulVec, dotProduct]
          linarith
        · rw [mulVec_rted_A₁_rampDown]
          have h7 : 7 ≤ min 8 (d 1) := le_min (by norm_num) (by linarith)
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, disp, u,
            mulVec, dotProduct]
          linarith
      | rampUp g =>
        fin_cases g
        · rw [mulVec_rted_A₁_rampUp]
          simp only [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, disp, u,
            mulVec, dotProduct, Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, add_zero, max_le_iff, tsub_le_iff_right]
          exact ⟨by norm_num, by linarith⟩
        · rw [mulVec_rted_A₁_rampUp]
          simp only [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, disp, u,
            mulVec, dotProduct, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, min_le_iff,
            tsub_le_iff_right]
          exact Or.inl (by norm_num)
      | socMin i =>
        fin_cases i; rw [mulVec_rted_A₁_socMin]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
      | socMax i =>
        fin_cases i; rw [mulVec_rted_A₁_socMax]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
        norm_num
      | chargeMax i =>
        fin_cases i; rw [mulVec_rted_A₁_chargeMax]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
      | dischargeMax i =>
        fin_cases i; rw [mulVec_rted_A₁_dischargeMax]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
      | lineUpper l =>
        fin_cases l; rw [mulVec_rted_A₁_lineUpper]
        simp only [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct,
          Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, Finset.sum_singleton, ↓reduceIte,
          one_ne_zero, Finset.sum_empty, one_mul, zero_mul, add_zero, hd0,
          tsub_le_iff_right]
        have h0 : (0 : ℝ) ≤ max 0 (d 1 - 11) := le_max_left _ _
        have h1 : d 1 - 11 ≤ max 0 (d 1 - 11) := le_max_right _ _
        exact max_le (by linarith) (by linarith)
      | lineLower l =>
        fin_cases l; rw [mulVec_rted_A₁_lineLower]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct,
          Fin.sum_univ_two, hd0]
        have h0 : 0 ≤ max 0 (d 1 - 8) := le_max_left _ _
        linarith
      | costBudget =>
        rw [mulVec_rted_A₁_costBudget]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct,
          Fin.sum_univ_two]
        have h1 : max 0 (d 1 - 8) ≤ 4 := max_le (by norm_num) (by linarith)
        have h2 : min 8 (d 1) ≤ 8 := min_le_left _ _
        linarith
      | genNonneg g =>
        fin_cases g
        · rw [mulVec_rted_A₁_genNonneg]
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct]
        · rw [mulVec_rted_A₁_genNonneg]
          have h0 : 0 ≤ min 8 (d 1) := le_min (by norm_num) (by linarith)
          simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct, h0]
    · rcases r with i | ⟨⟩
      · fin_cases i; rw [mulVec_rted_A₂_inl]
        simp [M, rtedConstraintMatrices, twoBusWitnessNetwork, twoBusPrevState, disp, u, mulVec,
          dotProduct]
      · rw [mulVec_rted_A₂_inr]
        simp only [M, rtedConstraintMatrices, twoBusWitnessNetwork, disp, u, mulVec, dotProduct,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, add_zero, sub_zero, one_mul, hd0, zero_add]
        rcases le_or_gt (d 1) 8 with h8 | h8
        · rw [max_eq_left (by linarith), min_eq_right h8]; ring
        · rw [max_eq_right (by linarith), min_eq_left h8.le]; ring
  have huTot : u.total = max 0 (d 1 - 11) := by
    rw [ViolationSlack.total_apply, Fintype.sum_eq_single (RTEDIneqIdx.lineUpper (0 : Fin 1))]
    · simp [u]
    · intro r hr
      cases r with
      | lineUpper l => exact absurd (congrArg RTEDIneqIdx.lineUpper (Subsingleton.elim l 0)) hr
      | _ => rfl
  exact (phi_le_pointwiseViolation M d disp.toVec).trans
    ((pointwiseViolation_le_total hFeas).trans_eq huTot)

/-- **Exact deterministic flexibility of `twoBusWitnessNetwork`**: `detFlexOpt = 1 / 2`. -/
theorem detFlexOpt_twoBusWitness_eq :
    detFlexOpt (rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState)
      twoBusDBar twoBusDeltaD = 1 / 2 := by
  let M := rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState
  have hFeasHalf : IsDetFlexFeasible M twoBusDBar twoBusDeltaD (1 / 2) := by
    rw [isDetFlexFeasible_iff_forall_eq_zero twoBusDeltaD_nonneg]
    refine ⟨⟨by norm_num, by norm_num⟩, fun d hd ↦ ?_⟩
    have hd0 : d 0 = 0 := by
      have h0L : 0 - (1 / 2 : ℝ) * 0 ≤ d 0 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 0).1
      have h0U : d 0 ≤ 0 + (1 / 2 : ℝ) * 0 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 0).2
      linarith
    have hd1L : 10 - (1 / 2 : ℝ) * 2 ≤ d 1 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 1).1
    have hd1U : d 1 ≤ 10 + (1 / 2 : ℝ) * 2 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 1).2
    refine le_antisymm ?_ (phi_nonneg M d)
    have hle := phi_twoBus_le_max_sub_eleven hd0 (by linarith) (by linarith)
    have hmax : max 0 (d 1 - 11) = 0 := max_eq_left (by linarith)
    linarith
  have hdBarZero : phi M twoBusDBar = 0 := by
    have h0 := (isDetFlexFeasible_iff_forall_eq_zero twoBusDeltaD_nonneg).mp hFeasHalf
    exact h0.2 twoBusDBar (center_mem_netLoadHyperbox (by norm_num) twoBusDeltaD_nonneg)
  have hGreat := isGreatest_detFlexOpt hdBarZero twoBusDeltaD_nonneg
  refine le_antisymm ?_ (hGreat.2 hFeasHalf)
  by_contra hgt
  push Not at hgt
  have hFeasOpt : IsDetFlexFeasible M twoBusDBar twoBusDeltaD
      (detFlexOpt M twoBusDBar twoBusDeltaD) := hGreat.1
  rw [isDetFlexFeasible_iff_forall_eq_zero twoBusDeltaD_nonneg] at hFeasOpt
  let dTop : Fin 2 → ℝ := fun b ↦ twoBusDBar b +
    detFlexOpt M twoBusDBar twoBusDeltaD * twoBusDeltaD b
  have hdTopMem : dTop ∈ netLoadHyperbox twoBusDBar twoBusDeltaD
      (detFlexOpt M twoBusDBar twoBusDeltaD) := by
    intro b
    have hprod : 0 ≤ detFlexOpt M twoBusDBar twoBusDeltaD * twoBusDeltaD b :=
      mul_nonneg (by linarith) (twoBusDeltaD_nonneg b)
    dsimp [dTop]
    exact ⟨by linarith, le_rfl⟩
  have hdTopZero : phi M dTop = 0 := hFeasOpt.2 dTop hdTopMem
  have hdTopGe : dTop 1 - 11 ≤ phi M dTop := phi_twoBus_ge_sub_eleven (by
    simp [dTop, twoBusDBar, twoBusDeltaD])
  have hdTopVal : dTop 1 = 10 + detFlexOpt M twoBusDBar twoBusDeltaD * 2 := by
    simp [dTop, twoBusDBar, twoBusDeltaD]
  linarith

/-- **Strict stochastic flexibility gain on `twoBusWitnessNetwork`**: under violation tolerance
`beta = 1 / 10`, the stochastic DRO flexibility index strictly exceeds the deterministic
flexibility index (`detFlexOpt = 1 / 2 < 3 / 5 ≤ stoFlexOpt`). -/
theorem detFlexOpt_lt_stoFlexOpt_twoBusWitness :
    detFlexOpt (rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState)
      twoBusDBar twoBusDeltaD <
    stoFlexOpt (rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState)
      twoBusDBar twoBusDeltaD (1 / 10) := by
  let M := rtedConstraintMatrices twoBusWitnessNetwork twoBusPrevState
  have hStoFeas : IsStoFlexFeasible M twoBusDBar twoBusDeltaD (1 / 10) (3 / 5) := by
    rw [isStoFlexFeasible_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [worstCaseExpectedViolation_def]
    refine csSup_le ⟨_, Measure.dirac twoBusDBar,
      dirac_mem_droAmbiguitySet (by norm_num) twoBusDeltaD_nonneg, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hPMean : P ∈ Optimization.meanAmbiguitySet
        (netLoadHyperbox twoBusDBar twoBusDeltaD (3 / 5)) twoBusDBar := hP
    have hInt := integrable_phi_of_mem_meanAmbiguitySet M hPMean
    let a : Fin 2 → ℝ := ![0, 1 / 12]
    let a0 : ℝ := -88 / 120
    have hAff : ∀ d ∈ netLoadHyperbox twoBusDBar twoBusDeltaD (3 / 5),
        phi M d ≤ a0 + a ⬝ᵥ d := by
      intro d hd
      have hd0 : d 0 = 0 := by
        have h0L : 0 - (3 / 5 : ℝ) * 0 ≤ d 0 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 0).1
        have h0U : d 0 ≤ 0 + (3 / 5 : ℝ) * 0 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 0).2
        linarith
      have hd1L : 10 - (3 / 5 : ℝ) * 2 ≤ d 1 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 1).1
      have hd1U : d 1 ≤ 10 + (3 / 5 : ℝ) * 2 := by simpa [twoBusDBar, twoBusDeltaD] using (hd 1).2
      have hle := phi_twoBus_le_max_sub_eleven hd0 (by linarith) (by linarith)
      have hdot : a0 + a ⬝ᵥ d = (1 / 12) * (d 1 - 88 / 10) := by
        simp [a0, a, dotProduct, Fin.sum_univ_two, hd0]
        ring
      rw [hdot]
      exact hle.trans (max_le (by linarith) (by linarith))
    have hNegAff : ∀ d ∈ netLoadHyperbox twoBusDBar twoBusDeltaD (3 / 5),
        (-a0) + (-a) ⬝ᵥ d ≤ -phi M d := by
      intro d hd
      have h := hAff d hd
      have hneg : (-a0) + (-a) ⬝ᵥ d = -(a0 + a ⬝ᵥ d) := by
        simp [dotProduct, Fin.sum_univ_two]; ring
      linarith
    have hIntNeg := Optimization.affine_le_integral_of_mem_meanAmbiguitySet hPMean hInt.neg hNegAff
    simp only [Pi.neg_apply, integral_neg] at hIntNeg
    have hEval : (-a0) + (-a) ⬝ᵥ twoBusDBar = -(1 / 10) := by
      simp [a0, a, twoBusDBar, dotProduct, Fin.sum_univ_two]
      norm_num
    have hNegLe : -(1 / 10 : ℝ) ≤ -∫ ξ, phi M ξ ∂P := hEval.symm.trans_le hIntNeg
    exact neg_le_neg_iff.mp hNegLe
  have hdBarZero : phi M twoBusDBar = 0 := by
    refine le_antisymm ((phi_twoBus_le_max_sub_eleven (by simp [twoBusDBar])
      (by norm_num [twoBusDBar]) (by norm_num [twoBusDBar])).trans_eq
      (max_eq_left (by norm_num [twoBusDBar]))) (phi_nonneg M twoBusDBar)
  have hGreatSto := isGreatest_stoFlexOpt
    (hdBarZero.trans_le (by norm_num : (0 : ℝ) ≤ 1 / 10)) twoBusDeltaD_nonneg
  have hLe : (3 / 5 : ℝ) ≤ stoFlexOpt M twoBusDBar twoBusDeltaD (1 / 10) :=
    hGreatSto.2 hStoFeas
  rw [detFlexOpt_twoBusWitness_eq]
  linarith

end TwoBusWitness

end Papers.arxiv_2407_14947
