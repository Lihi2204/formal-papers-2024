module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.Models

import Mathlib.Tactic.FinCases

/-!
# Multi-Area Decomposable Unit Commitment and Area-Decomposed Constraint Screening

This module formalizes the multi-area decomposable DC unit commitment model, whole-system vs.
area-level constraint screening sets, screening inclusion chain, and multi-area feasibility and
cost invariance theorems from Section 4.2 and Figure 5 of `arXiv:2408.05185v1` ("Efficient Unit
Commitment Constraint Screening under Uncertainty" by Xuan He, Honglin Wen, Yufan Zhang, Yize Chen,
and Danny H. K. Tsang):

1. **Multi-area DC power grid carrier (`MultiAreaPowerGrid`, `IsMultiAreaPowerGrid`)**:
   - Bus/line geometry, generation limits, intra-area lines, inter-area tie lines, voltage-angle
     reference bus, `intraLineFlow`, `tieLineFlow`, `intraNodalOutflow`, `tieNodalOutflow`, and
     `tieNodalOutflow_zero_of_numTieLines_zero`.
2. **Decomposable whole-system UC and screening models**:
   - `wholeCost`, `wholeBaseFeasible`, `wholeReducedFeasible`, `wholeFeasible`, `wholeOptVal`,
     `wholeScreeningDomain`, `convex_wholeScreeningDomain`, `wholeScreenedIntraActiveSet`,
     `wholeRealIntraActiveSet`, `areaScreeningDomain`, and `areaScreenedActiveSet`.
3. **Multi-area screening inclusion chain and invariance**:
   - `wholeRealIntraActiveSet_subset_wholeScreened`,
     `wholeScreenedIntraActiveSet_subset_areaScreened`,
     `multiArea_screening_invariance`,
     `wholeScreenedIntraActiveSet_subset_areaScreened_of_numTieLines_zero`, and
     `multiArea_screening_invariance_of_numTieLines_zero`.

## Source correspondence

- `arxiv_ver.tex`: Section 4.2 decomposable multi-area UC
  (Eq. `(18)`), whole-system screening (Eq. `(19)`),
  area-decomposed screening (Eq. `(20)`), and Lemma 4,
  together with Figure 5 (`uc_de.jpg`).

## Formalization Notes

- In `arxiv_ver.tex` Eqs. `(18b)` and `(20b)`, the commitment variable on the lower generation bound
  is printed without superscript `g` (`u_i \underline{x}^g_i`); `wholeBaseFeasible` and
  `areaScreeningDomain` use the area-indexed commitment `u g i`.
- In `arxiv_ver.tex` Eqs. `(18)`–`(20)`, inter-area tie lines shown in Figure 5 (`uc_de.jpg`) are
  omitted from the displayed equations; `MultiAreaPowerGrid` models both intra-area lines and
  inter-area tie lines explicitly, specializing directly to the decoupled multi-area equations when
  `numTieLines = 0` (`wholeScreenedIntraActiveSet_subset_areaScreened_of_numTieLines_zero`,
  `multiArea_screening_invariance_of_numTieLines_zero`).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2408_05185

/-! ### Section 4.2: Multi-Area Decomposable Power System and Area Screening -/

/-- Multi-area DC power network with `numAreas` areas, per-area bus and intra-area transmission
line counts, and `numTieLines` inter-area tie lines. -/
@[ext]
structure MultiAreaPowerGrid (numAreas : ℕ) (numBuses numIntraLines : Fin numAreas → ℕ)
    (numTieLines : ℕ) where
  /-- Linear generation cost coefficients at each bus in each area. -/
  cost : ∀ g, Fin (numBuses g) → ℝ
  /-- Minimum generation output when committed at each bus in each area. -/
  genMin : ∀ g, Fin (numBuses g) → ℝ
  /-- Maximum generation output when committed at each bus in each area. -/
  genMax : ∀ g, Fin (numBuses g) → ℝ
  /-- Sending bus index of each intra-area transmission line. -/
  fromBus : ∀ g, Fin (numIntraLines g) → Fin (numBuses g)
  /-- Receiving bus index of each intra-area transmission line. -/
  toBus : ∀ g, Fin (numIntraLines g) → Fin (numBuses g)
  /-- Reactance of each intra-area transmission line. -/
  reactance : ∀ g, Fin (numIntraLines g) → ℝ
  /-- Symmetric thermal flow limit of each intra-area transmission line. -/
  intraFlowLimit : ∀ g, Fin (numIntraLines g) → ℝ
  /-- Sending area index of each inter-area tie line. -/
  tieFromArea : Fin numTieLines → Fin numAreas
  /-- Sending bus index within `tieFromArea e` of each inter-area tie line. -/
  tieFromBus : ∀ e, Fin (numBuses (tieFromArea e))
  /-- Receiving area index of each inter-area tie line. -/
  tieToArea : Fin numTieLines → Fin numAreas
  /-- Receiving bus index within `tieToArea e` of each inter-area tie line. -/
  tieToBus : ∀ e, Fin (numBuses (tieToArea e))
  /-- Reactance of each inter-area tie line. -/
  tieReactance : Fin numTieLines → ℝ
  /-- Symmetric thermal flow limit of each inter-area tie line. -/
  tieFlowLimit : Fin numTieLines → ℝ
  /-- Area containing the system voltage-angle reference bus. -/
  refArea : Fin numAreas
  /-- Reference bus index within `refArea`. -/
  refBus : Fin (numBuses refArea)

/-- Physical invariants of a multi-area DC power grid. -/
class IsMultiAreaPowerGrid {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    {numTieLines : ℕ}
    (G : MultiAreaPowerGrid numAreas numBuses numIntraLines numTieLines) : Prop where
  /-- Lower generation limit does not exceed upper generation limit at every bus. -/
  genMin_le_genMax : ∀ g i, G.genMin g i ≤ G.genMax g i
  /-- Every intra-area transmission line has strictly positive reactance. -/
  reactance_pos : ∀ g e, 0 < G.reactance g e
  /-- Every intra-area transmission line has nonnegative thermal flow limit. -/
  intraFlowLimit_nonneg : ∀ g e, 0 ≤ G.intraFlowLimit g e
  /-- Every inter-area tie line has strictly positive reactance. -/
  tieReactance_pos : ∀ e, 0 < G.tieReactance e
  /-- Every inter-area tie line has nonnegative thermal flow limit. -/
  tieFlowLimit_nonneg : ∀ e, 0 ≤ G.tieFlowLimit e

namespace MultiAreaPowerGrid

section Operations

variable {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ} {numTieLines : ℕ}
variable (G : MultiAreaPowerGrid numAreas numBuses numIntraLines numTieLines)

/-- DC power flow on intra-area line `e` in area `g`. -/
noncomputable def intraLineFlow (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (e : Fin (numIntraLines g)) : ℝ :=
  (δg (G.fromBus g e) - δg (G.toBus g e)) / G.reactance g e

/-- Definitional expansion of `MultiAreaPowerGrid.intraLineFlow`. -/
theorem intraLineFlow_def (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (e : Fin (numIntraLines g)) :
    G.intraLineFlow g δg e = (δg (G.fromBus g e) - δg (G.toBus g e)) / G.reactance g e := by rfl

/-- Evaluation formula for `MultiAreaPowerGrid.intraLineFlow`. -/
@[simp, grind =]
theorem intraLineFlow_apply (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (e : Fin (numIntraLines g)) :
    G.intraLineFlow g δg e = (δg (G.fromBus g e) - δg (G.toBus g e)) / G.reactance g e := by rfl

/-- DC power flow across inter-area tie line `e`. -/
noncomputable def tieLineFlow (δ : ∀ g, Fin (numBuses g) → ℝ) (e : Fin numTieLines) : ℝ :=
  (δ (G.tieFromArea e) (G.tieFromBus e) - δ (G.tieToArea e) (G.tieToBus e)) / G.tieReactance e

/-- Definitional expansion of `MultiAreaPowerGrid.tieLineFlow`. -/
theorem tieLineFlow_def (δ : ∀ g, Fin (numBuses g) → ℝ) (e : Fin numTieLines) :
    G.tieLineFlow δ e = (δ (G.tieFromArea e) (G.tieFromBus e) -
      δ (G.tieToArea e) (G.tieToBus e)) / G.tieReactance e := by rfl

/-- Evaluation formula for `MultiAreaPowerGrid.tieLineFlow`. -/
@[simp, grind =]
theorem tieLineFlow_apply (δ : ∀ g, Fin (numBuses g) → ℝ) (e : Fin numTieLines) :
    G.tieLineFlow δ e = (δ (G.tieFromArea e) (G.tieFromBus e) -
      δ (G.tieToArea e) (G.tieToBus e)) / G.tieReactance e := by rfl

/-- Net intra-area DC power outflow from bus `i` in area `g`. -/
noncomputable def intraNodalOutflow (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (i : Fin (numBuses g)) : ℝ :=
  ∑ e : Fin (numIntraLines g), ((if G.fromBus g e = i then G.intraLineFlow g δg e else 0) -
    (if G.toBus g e = i then G.intraLineFlow g δg e else 0))

/-- Definitional expansion of `MultiAreaPowerGrid.intraNodalOutflow`. -/
theorem intraNodalOutflow_def (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (i : Fin (numBuses g)) :
    G.intraNodalOutflow g δg i = ∑ e : Fin (numIntraLines g),
      ((if G.fromBus g e = i then G.intraLineFlow g δg e else 0) -
       (if G.toBus g e = i then G.intraLineFlow g δg e else 0)) := by rfl

/-- Evaluation formula for `MultiAreaPowerGrid.intraNodalOutflow`. -/
@[simp, grind =]
theorem intraNodalOutflow_apply (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ)
    (i : Fin (numBuses g)) :
    G.intraNodalOutflow g δg i = ∑ e : Fin (numIntraLines g),
      ((if G.fromBus g e = i then G.intraLineFlow g δg e else 0) -
       (if G.toBus g e = i then G.intraLineFlow g δg e else 0)) := by rfl

/-- Net inter-area tie-line DC power outflow from bus `(g, i)`. -/
noncomputable def tieNodalOutflow (δ : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas)
    (i : Fin (numBuses g)) : ℝ :=
  ∑ e : Fin numTieLines,
    ((if (⟨G.tieFromArea e, G.tieFromBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
        G.tieLineFlow δ e else 0) -
     (if (⟨G.tieToArea e, G.tieToBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
        G.tieLineFlow δ e else 0))

/-- Definitional expansion of `MultiAreaPowerGrid.tieNodalOutflow`. -/
theorem tieNodalOutflow_def (δ : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas)
    (i : Fin (numBuses g)) :
    G.tieNodalOutflow δ g i = ∑ e : Fin numTieLines,
      ((if (⟨G.tieFromArea e, G.tieFromBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
          G.tieLineFlow δ e else 0) -
       (if (⟨G.tieToArea e, G.tieToBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
          G.tieLineFlow δ e else 0)) := by rfl

/-- Evaluation formula for `MultiAreaPowerGrid.tieNodalOutflow`. -/
@[simp, grind =]
theorem tieNodalOutflow_apply (δ : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas)
    (i : Fin (numBuses g)) :
    G.tieNodalOutflow δ g i = ∑ e : Fin numTieLines,
      ((if (⟨G.tieFromArea e, G.tieFromBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
          G.tieLineFlow δ e else 0) -
       (if (⟨G.tieToArea e, G.tieToBus e⟩ : Sigma fun a ↦ Fin (numBuses a)) = ⟨g, i⟩ then
          G.tieLineFlow δ e else 0)) := by rfl

/-- When `numTieLines = 0`, `tieNodalOutflow` vanishes identically. -/
theorem tieNodalOutflow_zero_of_numTieLines_zero
    {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    (G : MultiAreaPowerGrid numAreas numBuses numIntraLines 0)
    (δ : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas) (i : Fin (numBuses g)) :
    G.tieNodalOutflow δ g i = 0 := by rw [G.tieNodalOutflow_apply]; simp

/-- When `numTieLines = 0`, the whole-function `G.tieNodalOutflow δ g` is `0`. -/
theorem tieNodalOutflow_fun_zero_of_numTieLines_zero
    {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    (G : MultiAreaPowerGrid numAreas numBuses numIntraLines 0)
    (δ : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas) :
    G.tieNodalOutflow δ g = 0 :=
  funext fun i ↦ G.tieNodalOutflow_zero_of_numTieLines_zero δ g i

end Operations

section WholeAndAreaUC

variable {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ} {numTieLines : ℕ}
variable (G : MultiAreaPowerGrid numAreas numBuses numIntraLines numTieLines)

/-- Total linear generation cost across all areas and buses in the decomposable multi-area UC. -/
def wholeCost (x : ∀ g, Fin (numBuses g) → ℝ) : ℝ := ∑ g, ∑ i, G.cost g i * x g i

/-- Definitional expansion of `MultiAreaPowerGrid.wholeCost`. -/
theorem wholeCost_def (x : ∀ g, Fin (numBuses g) → ℝ) :
    G.wholeCost x = ∑ g, ∑ i, G.cost g i * x g i := by rfl

/-- Evaluation formula for `MultiAreaPowerGrid.wholeCost`. -/
@[simp, grind =]
theorem wholeCost_apply (x : ∀ g, Fin (numBuses g) → ℝ) :
    G.wholeCost x = ∑ g, ∑ i, G.cost g i * x g i := by rfl

/-- Base feasible set for the angle-based decomposable multi-area UC model. -/
def wholeBaseFeasible (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    Set ((∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)) :=
  {uxδ | (∀ g i, uxδ.1 g i = 0 ∨ uxδ.1 g i = 1) ∧
    (∀ g i, uxδ.1 g i * G.genMin g i ≤ uxδ.2.1 g i ∧ uxδ.2.1 g i ≤ uxδ.1 g i * G.genMax g i) ∧
    (∀ g i, G.intraNodalOutflow g (uxδ.2.2 g) i + G.tieNodalOutflow uxδ.2.2 g i +
      uxδ.2.1 g i = lHat g i) ∧ uxδ.2.2 G.refArea G.refBus = 0 ∧
    (∀ e, -G.tieFlowLimit e ≤ G.tieLineFlow uxδ.2.2 e ∧
      G.tieLineFlow uxδ.2.2 e ≤ G.tieFlowLimit e)}

/-- Membership characterization for `MultiAreaPowerGrid.wholeBaseFeasible`. -/
@[grind =]
theorem mem_wholeBaseFeasible_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {uxδ : (∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)} :
    uxδ ∈ G.wholeBaseFeasible lHat ↔
      (∀ g i, uxδ.1 g i = 0 ∨ uxδ.1 g i = 1) ∧
      (∀ g i, uxδ.1 g i * G.genMin g i ≤ uxδ.2.1 g i ∧
        uxδ.2.1 g i ≤ uxδ.1 g i * G.genMax g i) ∧
      (∀ g i, G.intraNodalOutflow g (uxδ.2.2 g) i + G.tieNodalOutflow uxδ.2.2 g i +
        uxδ.2.1 g i = lHat g i) ∧ uxδ.2.2 G.refArea G.refBus = 0 ∧
      (∀ e, -G.tieFlowLimit e ≤ G.tieLineFlow uxδ.2.2 e ∧
        G.tieLineFlow uxδ.2.2 e ≤ G.tieFlowLimit e) := Iff.rfl

/-- Reduced feasible set for the decomposable multi-area UC model on intra-area subsets `S g`. -/
def wholeReducedFeasible (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (S : ∀ g, Finset (Fin (numIntraLines g))) :
    Set ((∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)) :=
  {uxδ ∈ G.wholeBaseFeasible lHat | ∀ g, ∀ e ∈ S g,
    -G.intraFlowLimit g e ≤ G.intraLineFlow g (uxδ.2.2 g) e ∧
      G.intraLineFlow g (uxδ.2.2 g) e ≤ G.intraFlowLimit g e}

/-- Membership characterization for `MultiAreaPowerGrid.wholeReducedFeasible`. -/
@[grind =]
theorem mem_wholeReducedFeasible_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {S : ∀ g, Finset (Fin (numIntraLines g))}
    {uxδ : (∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)} :
    uxδ ∈ G.wholeReducedFeasible lHat S ↔ uxδ ∈ G.wholeBaseFeasible lHat ∧
      ∀ g, ∀ e ∈ S g, -G.intraFlowLimit g e ≤ G.intraLineFlow g (uxδ.2.2 g) e ∧
        G.intraLineFlow g (uxδ.2.2 g) e ≤ G.intraFlowLimit g e := Iff.rfl

/-- Full feasible set for the decomposable multi-area UC model retaining all intra-area lines. -/
def wholeFeasible (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    Set ((∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)) :=
  G.wholeReducedFeasible lHat (fun _ ↦ Finset.univ)

/-- Definitional expansion of `MultiAreaPowerGrid.wholeFeasible`. -/
theorem wholeFeasible_def (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    G.wholeFeasible lHat = G.wholeReducedFeasible lHat (fun _ ↦ Finset.univ) := by rfl

/-- Membership characterization for `MultiAreaPowerGrid.wholeFeasible`. -/
@[grind =]
theorem mem_wholeFeasible_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {uxδ : (∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)} :
    uxδ ∈ G.wholeFeasible lHat ↔ uxδ ∈ G.wholeBaseFeasible lHat ∧
      ∀ g e, -G.intraFlowLimit g e ≤ G.intraLineFlow g (uxδ.2.2 g) e ∧
        G.intraLineFlow g (uxδ.2.2 g) e ≤ G.intraFlowLimit g e := by
  simp [wholeFeasible_def, mem_wholeReducedFeasible_iff]

/-- Optimal objective value of the decomposable multi-area UC problem. -/
noncomputable def wholeOptVal (lHat : ∀ g, Fin (numBuses g) → ℝ) : ℝ :=
  sInf ((fun uxδ ↦ G.wholeCost uxδ.2.1) '' G.wholeFeasible lHat)

/-- Definitional expansion of `MultiAreaPowerGrid.wholeOptVal`. -/
theorem wholeOptVal_def (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    G.wholeOptVal lHat = sInf ((fun uxδ ↦ G.wholeCost uxδ.2.1) '' G.wholeFeasible lHat) := by rfl

/-- Convex LP-relaxed domain for whole-system multi-area constraint screening. -/
def wholeScreeningDomain (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    Set ((∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)) :=
  {uxδ | (∀ g i, 0 ≤ uxδ.1 g i ∧ uxδ.1 g i ≤ 1) ∧
    (∀ g i, uxδ.1 g i * G.genMin g i ≤ uxδ.2.1 g i ∧ uxδ.2.1 g i ≤ uxδ.1 g i * G.genMax g i) ∧
    (∀ g i, G.intraNodalOutflow g (uxδ.2.2 g) i + G.tieNodalOutflow uxδ.2.2 g i +
      uxδ.2.1 g i = lHat g i) ∧ uxδ.2.2 G.refArea G.refBus = 0 ∧
    (∀ e, -G.tieFlowLimit e ≤ G.tieLineFlow uxδ.2.2 e ∧
      G.tieLineFlow uxδ.2.2 e ≤ G.tieFlowLimit e)}

/-- Membership characterization for `MultiAreaPowerGrid.wholeScreeningDomain`. -/
@[grind =]
theorem mem_wholeScreeningDomain_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {uxδ : (∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)} :
    uxδ ∈ G.wholeScreeningDomain lHat ↔
      (∀ g i, 0 ≤ uxδ.1 g i ∧ uxδ.1 g i ≤ 1) ∧
      (∀ g i, uxδ.1 g i * G.genMin g i ≤ uxδ.2.1 g i ∧
        uxδ.2.1 g i ≤ uxδ.1 g i * G.genMax g i) ∧
      (∀ g i, G.intraNodalOutflow g (uxδ.2.2 g) i + G.tieNodalOutflow uxδ.2.2 g i +
        uxδ.2.1 g i = lHat g i) ∧ uxδ.2.2 G.refArea G.refBus = 0 ∧
      (∀ e, -G.tieFlowLimit e ≤ G.tieLineFlow uxδ.2.2 e ∧
        G.tieLineFlow uxδ.2.2 e ≤ G.tieFlowLimit e) := Iff.rfl

/-- Affine map evaluating intra-area line flow on area `g` line `e` for area screening. -/
noncomputable def areaIntraLineFlowAffine (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    ((Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
      (Fin (numBuses g) → ℝ)) →ᵃ[ℝ] ℝ where
  toFun uxδs := G.intraLineFlow g uxδs.2.2.1 e
  linear :=
    { toFun := fun v ↦ G.intraLineFlow g v.2.2.1 e
      map_add' := fun v₁ v₂ ↦ by
        simp only [intraLineFlow_apply, Prod.snd_add, Prod.fst_add, Pi.add_apply]; ring
      map_smul' := fun r v ↦ by
        simp only [intraLineFlow_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, intraLineFlow_apply, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Function-level definitional expansion of `MultiAreaPowerGrid.areaIntraLineFlowAffine`. -/
theorem areaIntraLineFlowAffine_def (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    (G.areaIntraLineFlowAffine g e :
      ((Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
        (Fin (numBuses g) → ℝ)) → ℝ) =
      fun uxδs ↦ G.intraLineFlow g uxδs.2.2.1 e := by rfl

/-- Pointwise evaluation formula for `MultiAreaPowerGrid.areaIntraLineFlowAffine`. -/
@[simp, grind =]
theorem areaIntraLineFlowAffine_apply (g : Fin numAreas) (e : Fin (numIntraLines g))
    (uxδs : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
      (Fin (numBuses g) → ℝ)) :
    G.areaIntraLineFlowAffine g e uxδs = G.intraLineFlow g uxδs.2.2.1 e := by rfl

/-- Affine map evaluating intra-area line flow on `(g, e)` for whole-system screening. -/
noncomputable def wholeIntraLineFlowAffine
    (p : Sigma fun a : Fin numAreas ↦ Fin (numIntraLines a)) :
    ((∀ a, Fin (numBuses a) → ℝ) × (∀ a, Fin (numBuses a) → ℝ) ×
      (∀ a, Fin (numBuses a) → ℝ)) →ᵃ[ℝ] ℝ where
  toFun uxδ := G.intraLineFlow p.1 (uxδ.2.2 p.1) p.2
  linear :=
    { toFun := fun v ↦ G.intraLineFlow p.1 (v.2.2 p.1) p.2
      map_add' := fun v₁ v₂ ↦ by simp only [intraLineFlow_apply, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun r v ↦ by
        simp only [intraLineFlow_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_vadd' p₀ v := by
    simp only [vadd_eq_add, intraLineFlow_apply, Prod.snd_add, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Function-level definitional expansion of `MultiAreaPowerGrid.wholeIntraLineFlowAffine`. -/
theorem wholeIntraLineFlowAffine_def
    (p : Sigma fun a : Fin numAreas ↦ Fin (numIntraLines a)) :
    (G.wholeIntraLineFlowAffine p :
      ((∀ a, Fin (numBuses a) → ℝ) × (∀ a, Fin (numBuses a) → ℝ) ×
        (∀ a, Fin (numBuses a) → ℝ)) → ℝ) =
      fun uxδ ↦ G.intraLineFlow p.1 (uxδ.2.2 p.1) p.2 := by rfl

/-- Pointwise evaluation formula for `MultiAreaPowerGrid.wholeIntraLineFlowAffine`. -/
@[simp, grind =]
theorem wholeIntraLineFlowAffine_apply
    (p : Sigma fun a : Fin numAreas ↦ Fin (numIntraLines a))
    (uxδ : (∀ a, Fin (numBuses a) → ℝ) × (∀ a, Fin (numBuses a) → ℝ) ×
      (∀ a, Fin (numBuses a) → ℝ)) :
    G.wholeIntraLineFlowAffine p uxδ = G.intraLineFlow p.1 (uxδ.2.2 p.1) p.2 := by rfl

/-- Intra-area lines in area `g` identified as non-redundant by whole-system screening. -/
noncomputable def wholeScreenedIntraActiveSet (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (g : Fin numAreas) : Finset (Fin (numIntraLines g)) := by
  classical
  exact Finset.univ.filter fun e ↦ (⟨g, e⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ∈
    Optimization.screenedActiveSet (G.wholeScreeningDomain lHat)
      G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2)

/-- Membership characterization for `MultiAreaPowerGrid.wholeScreenedIntraActiveSet`. -/
theorem mem_wholeScreenedIntraActiveSet_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {g : Fin numAreas} {e : Fin (numIntraLines g)} :
    e ∈ G.wholeScreenedIntraActiveSet lHat g ↔
      (⟨g, e⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ∈
        Optimization.screenedActiveSet (G.wholeScreeningDomain lHat)
          G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) := by
  classical
  rw [wholeScreenedIntraActiveSet, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- Existential witness characterization for `MultiAreaPowerGrid.wholeScreenedIntraActiveSet`. -/
theorem mem_wholeScreenedIntraActiveSet_iff_exists {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {g : Fin numAreas} {e : Fin (numIntraLines g)} :
    e ∈ G.wholeScreenedIntraActiveSet lHat g ↔
      ∃ uxδ ∈ G.wholeScreeningDomain lHat,
        (∀ g' e', (⟨g', e'⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ≠ ⟨g, e⟩ →
          -G.intraFlowLimit g' e' ≤ G.intraLineFlow g' (uxδ.2.2 g') e' ∧
            G.intraLineFlow g' (uxδ.2.2 g') e' ≤ G.intraFlowLimit g' e') ∧
        (G.intraLineFlow g (uxδ.2.2 g) e ≤ -G.intraFlowLimit g e ∨
          G.intraFlowLimit g e ≤ G.intraLineFlow g (uxδ.2.2 g) e) := by
  rw [G.mem_wholeScreenedIntraActiveSet_iff, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [Sigma.forall, wholeIntraLineFlowAffine, AffineMap.coe_mk]

/-- Intra-area lines in area `g` non-redundant in the original MILP multi-area UC model. -/
noncomputable def wholeRealIntraActiveSet (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (g : Fin numAreas) : Finset (Fin (numIntraLines g)) := by
  classical
  exact Finset.univ.filter fun e ↦ (⟨g, e⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ∈
    Optimization.screenedActiveSet (G.wholeBaseFeasible lHat)
      G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2)

/-- Membership characterization for `MultiAreaPowerGrid.wholeRealIntraActiveSet`. -/
theorem mem_wholeRealIntraActiveSet_iff {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {g : Fin numAreas} {e : Fin (numIntraLines g)} :
    e ∈ G.wholeRealIntraActiveSet lHat g ↔
      (⟨g, e⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ∈
        Optimization.screenedActiveSet (G.wholeBaseFeasible lHat)
          G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) := by
  classical
  rw [wholeRealIntraActiveSet, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- Existential witness characterization for `MultiAreaPowerGrid.wholeRealIntraActiveSet`. -/
theorem mem_wholeRealIntraActiveSet_iff_exists {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {g : Fin numAreas} {e : Fin (numIntraLines g)} :
    e ∈ G.wholeRealIntraActiveSet lHat g ↔
      ∃ uxδ ∈ G.wholeBaseFeasible lHat,
        (∀ g' e', (⟨g', e'⟩ : Sigma fun a ↦ Fin (numIntraLines a)) ≠ ⟨g, e⟩ →
          -G.intraFlowLimit g' e' ≤ G.intraLineFlow g' (uxδ.2.2 g') e' ∧
            G.intraLineFlow g' (uxδ.2.2 g') e' ≤ G.intraFlowLimit g' e') ∧
        (G.intraLineFlow g (uxδ.2.2 g) e ≤ -G.intraFlowLimit g e ∨
          G.intraFlowLimit g e ≤ G.intraLineFlow g (uxδ.2.2 g) e) := by
  rw [G.mem_wholeRealIntraActiveSet_iff, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [Sigma.forall, wholeIntraLineFlowAffine, AffineMap.coe_mk]

/-- Local convex screening domain for area `g` with tie-line nodal outflow set `ΘTie_g`. -/
def areaScreeningDomain (g : Fin numAreas) (lHatg : Fin (numBuses g) → ℝ)
    (ΘTie_g : Set (Fin (numBuses g) → ℝ)) :
    Set ((Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
      (Fin (numBuses g) → ℝ)) :=
  {uxδs | (∀ i, 0 ≤ uxδs.1 i ∧ uxδs.1 i ≤ 1) ∧
    (∀ i, uxδs.1 i * G.genMin g i ≤ uxδs.2.1 i ∧ uxδs.2.1 i ≤ uxδs.1 i * G.genMax g i) ∧
    (∀ i, G.intraNodalOutflow g uxδs.2.2.1 i + uxδs.2.2.2 i + uxδs.2.1 i = lHatg i) ∧
    uxδs.2.2.2 ∈ ΘTie_g ∧
    (∀ h : g = G.refArea, uxδs.2.2.1 (Fin.cast (congrArg numBuses h.symm) G.refBus) = 0)}

/-- Membership characterization for `MultiAreaPowerGrid.areaScreeningDomain`. -/
@[grind =]
theorem mem_areaScreeningDomain_iff {g : Fin numAreas} {lHatg : Fin (numBuses g) → ℝ}
    {ΘTie_g : Set (Fin (numBuses g) → ℝ)}
    {uxδs : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
      (Fin (numBuses g) → ℝ)} :
    uxδs ∈ G.areaScreeningDomain g lHatg ΘTie_g ↔
      (∀ i, 0 ≤ uxδs.1 i ∧ uxδs.1 i ≤ 1) ∧
      (∀ i, uxδs.1 i * G.genMin g i ≤ uxδs.2.1 i ∧
        uxδs.2.1 i ≤ uxδs.1 i * G.genMax g i) ∧
      (∀ i, G.intraNodalOutflow g uxδs.2.2.1 i + uxδs.2.2.2 i + uxδs.2.1 i = lHatg i) ∧
      uxδs.2.2.2 ∈ ΘTie_g ∧
      (∀ h : g = G.refArea,
        uxδs.2.2.1 (Fin.cast (congrArg numBuses h.symm) G.refBus) = 0) := Iff.rfl

/-- Intra-area lines in area `g` identified as non-redundant by area `g`'s local screening model. -/
noncomputable def areaScreenedActiveSet (g : Fin numAreas) (lHatg : Fin (numBuses g) → ℝ)
    (ΘTie_g : Set (Fin (numBuses g) → ℝ)) : Finset (Fin (numIntraLines g)) :=
  Optimization.screenedActiveSet (G.areaScreeningDomain g lHatg ΘTie_g)
    (G.areaIntraLineFlowAffine g) (G.intraFlowLimit g)

/-- Definitional expansion of `MultiAreaPowerGrid.areaScreenedActiveSet`. -/
theorem areaScreenedActiveSet_def (g : Fin numAreas) (lHatg : Fin (numBuses g) → ℝ)
    (ΘTie_g : Set (Fin (numBuses g) → ℝ)) :
    G.areaScreenedActiveSet g lHatg ΘTie_g =
      Optimization.screenedActiveSet (G.areaScreeningDomain g lHatg ΘTie_g)
        (G.areaIntraLineFlowAffine g) (G.intraFlowLimit g) := by rfl

/-- Existential witness characterization for `MultiAreaPowerGrid.areaScreenedActiveSet`. -/
theorem mem_areaScreenedActiveSet_iff_exists {g : Fin numAreas} {lHatg : Fin (numBuses g) → ℝ}
    {ΘTie_g : Set (Fin (numBuses g) → ℝ)} {e : Fin (numIntraLines g)} :
    e ∈ G.areaScreenedActiveSet g lHatg ΘTie_g ↔
      ∃ uxδs ∈ G.areaScreeningDomain g lHatg ΘTie_g,
        (∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g uxδs.2.2.1 e' ∧
          G.intraLineFlow g uxδs.2.2.1 e' ≤ G.intraFlowLimit g e') ∧
        (G.intraLineFlow g uxδs.2.2.1 e ≤ -G.intraFlowLimit g e ∨
          G.intraFlowLimit g e ≤ G.intraLineFlow g uxδs.2.2.1 e) := by
  rw [areaScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [areaIntraLineFlowAffine, AffineMap.coe_mk]

private lemma intraLineFlow_add_smul {g : Fin numAreas}
    (δ₁ δ₂ : Fin (numBuses g) → ℝ) (c₁ c₂ : ℝ) (e : Fin (numIntraLines g)) :
    G.intraLineFlow g (c₁ • δ₁ + c₂ • δ₂) e =
      c₁ * G.intraLineFlow g δ₁ e + c₂ * G.intraLineFlow g δ₂ e := by
  simp only [intraLineFlow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma tieLineFlow_add_smul
    (δ₁ δ₂ : ∀ g, Fin (numBuses g) → ℝ) (c₁ c₂ : ℝ) (e : Fin numTieLines) :
    G.tieLineFlow (c₁ • δ₁ + c₂ • δ₂) e =
      c₁ * G.tieLineFlow δ₁ e + c₂ * G.tieLineFlow δ₂ e := by
  simp only [tieLineFlow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma intraNodalOutflow_add_smul {g : Fin numAreas}
    (δ₁ δ₂ : Fin (numBuses g) → ℝ) (c₁ c₂ : ℝ) (i : Fin (numBuses g)) :
    G.intraNodalOutflow g (c₁ • δ₁ + c₂ • δ₂) i =
      c₁ * G.intraNodalOutflow g δ₁ i + c₂ * G.intraNodalOutflow g δ₂ i := by
  simp only [intraNodalOutflow_apply, G.intraLineFlow_add_smul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

private lemma tieNodalOutflow_add_smul
    (δ₁ δ₂ : ∀ g, Fin (numBuses g) → ℝ) (c₁ c₂ : ℝ) (g : Fin numAreas) (i : Fin (numBuses g)) :
    G.tieNodalOutflow (c₁ • δ₁ + c₂ • δ₂) g i =
      c₁ * G.tieNodalOutflow δ₁ g i + c₂ * G.tieNodalOutflow δ₂ g i := by
  simp only [tieNodalOutflow_apply, G.tieLineFlow_add_smul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

private lemma interval_comb {a b y₁ y₂ c₁ c₂ : ℝ}
    (hy₁ : a ≤ y₁ ∧ y₁ ≤ b) (hy₂ : a ≤ y₂ ∧ y₂ ≤ b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) :
    a ≤ c₁ * y₁ + c₂ * y₂ ∧ c₁ * y₁ + c₂ * y₂ ≤ b := by
  refine ⟨?_, ?_⟩
  · calc a = c₁ * a + c₂ * a := by rw [← add_mul, hc, one_mul]
      _ ≤ c₁ * y₁ + c₂ * y₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁.1 hc₁) (mul_le_mul_of_nonneg_left hy₂.1 hc₂)
  · calc c₁ * y₁ + c₂ * y₂ ≤ c₁ * b + c₂ * b :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁.2 hc₁) (mul_le_mul_of_nonneg_left hy₂.2 hc₂)
      _ = b := by rw [← add_mul, hc, one_mul]

/-- The whole-system LP screening domain `MultiAreaPowerGrid.wholeScreeningDomain` is convex. -/
theorem convex_wholeScreeningDomain (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    Convex ℝ (G.wholeScreeningDomain lHat) := by
  rw [convex_iff_add_mem]
  intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hc
  rw [mem_wholeScreeningDomain_iff] at hz₁ hz₂ ⊢
  refine ⟨fun g i ↦ interval_comb (hz₁.1 g i) (hz₂.1 g i) hc₁ hc₂ hc, fun g i ↦ ?_,
    fun g i ↦ ?_, ?_, fun e ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := hz₁.2.1 g i
    have h2 := hz₂.2.1 g i
    have hmul : ∀ z : ℝ, c₁ * (z₁.1 g i * z) + c₂ * (z₂.1 g i * z) =
        (c₁ * z₁.1 g i + c₂ * z₂.1 g i) * z := fun z ↦ by ring
    refine ⟨?_, ?_⟩
    · rw [← hmul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h1.1 hc₁) (mul_le_mul_of_nonneg_left h2.1 hc₂)
    · rw [← hmul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h1.2 hc₁) (mul_le_mul_of_nonneg_left h2.2 hc₂)
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, G.intraNodalOutflow_add_smul, G.tieNodalOutflow_add_smul]
    have h1 := hz₁.2.2.1 g i
    have h2 := hz₂.2.2.1 g i
    calc (c₁ * G.intraNodalOutflow g (z₁.2.2 g) i + c₂ * G.intraNodalOutflow g (z₂.2.2 g) i) +
          (c₁ * G.tieNodalOutflow z₁.2.2 g i + c₂ * G.tieNodalOutflow z₂.2.2 g i) +
          (c₁ * z₁.2.1 g i + c₂ * z₂.2.1 g i)
        = c₁ * (G.intraNodalOutflow g (z₁.2.2 g) i + G.tieNodalOutflow z₁.2.2 g i +
            z₁.2.1 g i) +
          c₂ * (G.intraNodalOutflow g (z₂.2.2 g) i + G.tieNodalOutflow z₂.2.2 g i +
            z₂.2.1 g i) := by ring
      _ = c₁ * lHat g i + c₂ * lHat g i := by rw [h1, h2]
      _ = lHat g i := by rw [← add_mul, hc, one_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hz₁.2.2.2.1, hz₂.2.2.2.1, mul_zero, add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, G.tieLineFlow_add_smul]
    exact interval_comb (hz₁.2.2.2.2 e) (hz₂.2.2.2.2 e) hc₁ hc₂ hc

private lemma wholeBaseFeasible_subset_wholeScreeningDomain (lHat : ∀ g, Fin (numBuses g) → ℝ) :
    G.wholeBaseFeasible lHat ⊆ G.wholeScreeningDomain lHat := by
  intro uxδ huxδ
  rw [mem_wholeBaseFeasible_iff] at huxδ
  rw [mem_wholeScreeningDomain_iff]
  refine ⟨fun g i ↦ ?_, huxδ.2.1, huxδ.2.2.1, huxδ.2.2.2.1, huxδ.2.2.2.2⟩
  rcases huxδ.1 g i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- First inclusion of multi-area screening: every intra-area line non-redundant in the original
decomposable multi-area UC model belongs to the whole-system screened active set. -/
theorem wholeRealIntraActiveSet_subset_wholeScreened (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (g : Fin numAreas) :
    G.wholeRealIntraActiveSet lHat g ⊆ G.wholeScreenedIntraActiveSet lHat g := by
  intro e he
  rw [G.mem_wholeRealIntraActiveSet_iff] at he
  rw [G.mem_wholeScreenedIntraActiveSet_iff]
  exact Optimization.screenedActiveSet_mono_domain
    (G.wholeBaseFeasible_subset_wholeScreeningDomain lHat) he

/-- Second inclusion of multi-area screening: whenever every whole-screening feasible voltage angle
vector induces tie-line nodal outflows in `ΘTie_g`, every intra-area line identified by
whole-system screening is also identified by area `g`'s local screening model. -/
theorem wholeScreenedIntraActiveSet_subset_areaScreened (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (g : Fin numAreas) (ΘTie_g : Set (Fin (numBuses g) → ℝ))
    (hTie : ∀ uxδ ∈ G.wholeScreeningDomain lHat, G.tieNodalOutflow uxδ.2.2 g ∈ ΘTie_g) :
    G.wholeScreenedIntraActiveSet lHat g ⊆ G.areaScreenedActiveSet g (lHat g) ΘTie_g := by
  intro e he
  rw [mem_wholeScreenedIntraActiveSet_iff_exists] at he
  rw [mem_areaScreenedActiveSet_iff_exists]
  obtain ⟨uxδ, hdom, hother, hviol⟩ := he
  refine ⟨(uxδ.1 g, uxδ.2.1 g, uxδ.2.2 g, G.tieNodalOutflow uxδ.2.2 g), ?_, ?_, hviol⟩
  · rw [mem_areaScreeningDomain_iff]
    refine ⟨hdom.1 g, hdom.2.1 g, hdom.2.2.1 g, hTie uxδ hdom, fun h ↦ ?_⟩
    subst h
    exact hdom.2.2.2.1
  · intro e' he'
    refine hother g e' fun hpair ↦ he' (eq_of_heq (Sigma.ext_iff.mp hpair).2)

/-- Every whole-system feasible schedule belongs to the relaxed whole-system screening
symmetric-box feasible region. -/
theorem mem_wholeScreeningBoxFeasible_of_mem_wholeFeasible {lHat : ∀ g, Fin (numBuses g) → ℝ}
    {uxδ : (∀ g, Fin (numBuses g) → ℝ) × (∀ g, Fin (numBuses g) → ℝ) ×
      (∀ g, Fin (numBuses g) → ℝ)}
    (huxδ : uxδ ∈ G.wholeFeasible lHat) :
    uxδ ∈ Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
      G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Finset.univ := by
  rw [mem_wholeFeasible_iff] at huxδ
  exact Optimization.mem_symmBoxFeasible_iff.mpr
    ⟨G.wholeBaseFeasible_subset_wholeScreeningDomain lHat huxδ.1, fun ⟨g, e⟩ _ ↦ huxδ.2 g e⟩

/-- **Multi-area screening invariance**: retaining per-area intra-area line subsets `S g` containing
`G.areaScreenedActiveSet g (lHat g) (ΘTie g)` preserves the exact feasible set and optimal cost
whenever the relaxed whole-system screening region is nonempty. -/
theorem multiArea_screening_invariance (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (ΘTie : ∀ g : Fin numAreas, Set (Fin (numBuses g) → ℝ))
    (S : ∀ g : Fin numAreas, Finset (Fin (numIntraLines g)))
    (hne : (Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
      G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Finset.univ).Nonempty)
    (hTie : ∀ g, ∀ uxδ ∈ G.wholeScreeningDomain lHat, G.tieNodalOutflow uxδ.2.2 g ∈ ΘTie g)
    (hsub : ∀ g, G.areaScreenedActiveSet g (lHat g) (ΘTie g) ⊆ S g) :
    G.wholeReducedFeasible lHat S = G.wholeFeasible lHat ∧
    sInf ((fun uxδ ↦ G.wholeCost uxδ.2.1) '' G.wholeReducedFeasible lHat S) =
      G.wholeOptVal lHat := by
  classical
  let Sσ : Finset (Sigma fun a : Fin numAreas ↦ Fin (numIntraLines a)) :=
    Finset.univ.filter fun p ↦ p.2 ∈ S p.1
  have hsubσ :
      Optimization.screenedActiveSet (G.wholeScreeningDomain lHat)
        G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) ⊆ Sσ := by
    rintro ⟨g, e⟩ hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub g ?_⟩
    exact G.wholeScreenedIntraActiveSet_subset_areaScreened lHat g (ΘTie g) (hTie g)
      (G.mem_wholeScreenedIntraActiveSet_iff.mpr hp)
  have heqσ :
      Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
        G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Sσ =
      Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
        G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Finset.univ :=
    Optimization.symmBoxFeasible_eq_univ_of_subset
      (G.convex_wholeScreeningDomain lHat) hne hsubσ
  have hfeas_eq : G.wholeReducedFeasible lHat S = G.wholeFeasible lHat := by
    ext uxδ
    rw [mem_wholeReducedFeasible_iff, mem_wholeFeasible_iff]
    refine ⟨fun ⟨hbase, hS⟩ ↦ ⟨hbase, fun g e ↦ ?_⟩,
      fun ⟨hbase, hall⟩ ↦ ⟨hbase, fun g e _ ↦ hall g e⟩⟩
    have hmemS : uxδ ∈ Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
        G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Sσ := by
      refine Optimization.mem_symmBoxFeasible_iff.mpr
        ⟨G.wholeBaseFeasible_subset_wholeScreeningDomain lHat hbase, fun ⟨g', e'⟩ hp ↦ ?_⟩
      exact hS g' e' (Finset.mem_filter.mp hp).2
    have hmemUniv : uxδ ∈ Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
        G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Finset.univ :=
      heqσ ▸ hmemS
    exact (Optimization.mem_symmBoxFeasible_iff.mp hmemUniv).2 ⟨g, e⟩ (Finset.mem_univ _)
  refine ⟨hfeas_eq, ?_⟩
  rw [hfeas_eq, wholeOptVal_def]

/-- When `numTieLines = 0`, `wholeScreenedIntraActiveSet lHat g` is contained in the zero-tie-flow
local area screened set `areaScreenedActiveSet g (lHat g) {0}` with no tie-flow assumption. -/
theorem wholeScreenedIntraActiveSet_subset_areaScreened_of_numTieLines_zero
    {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    (G : MultiAreaPowerGrid numAreas numBuses numIntraLines 0)
    (lHat : ∀ g, Fin (numBuses g) → ℝ) (g : Fin numAreas) :
    G.wholeScreenedIntraActiveSet lHat g ⊆
      G.areaScreenedActiveSet g (lHat g) {(0 : Fin (numBuses g) → ℝ)} :=
  G.wholeScreenedIntraActiveSet_subset_areaScreened lHat g {0} fun uxδ _ ↦
    G.tieNodalOutflow_fun_zero_of_numTieLines_zero uxδ.2.2 g

/-- **Multi-area screening invariance (`numTieLines = 0` specialization)**: when there are no
inter-area tie lines, retaining `areaScreenedActiveSet g (lHat g) {0}` preserves exact feasibility
and optimal cost of `G.wholeFeasible lHat` whenever the relaxed screening region is nonempty. -/
theorem multiArea_screening_invariance_of_numTieLines_zero
    {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    (G : MultiAreaPowerGrid numAreas numBuses numIntraLines 0)
    (lHat : ∀ g, Fin (numBuses g) → ℝ)
    (S : ∀ g : Fin numAreas, Finset (Fin (numIntraLines g)))
    (hne : (Optimization.symmBoxFeasible (G.wholeScreeningDomain lHat)
      G.wholeIntraLineFlowAffine (fun p ↦ G.intraFlowLimit p.1 p.2) Finset.univ).Nonempty)
    (hsub : ∀ g, G.areaScreenedActiveSet g (lHat g) {(0 : Fin (numBuses g) → ℝ)} ⊆ S g) :
    G.wholeReducedFeasible lHat S = G.wholeFeasible lHat ∧
    sInf ((fun uxδ ↦ G.wholeCost uxδ.2.1) '' G.wholeReducedFeasible lHat S) =
      G.wholeOptVal lHat :=
  G.multiArea_screening_invariance lHat (fun _ ↦ {0}) S hne
    (fun g uxδ _ ↦ G.tieNodalOutflow_fun_zero_of_numTieLines_zero uxδ.2.2 g) hsub

end WholeAndAreaUC

end MultiAreaPowerGrid

end Papers.arxiv_2408_05185
