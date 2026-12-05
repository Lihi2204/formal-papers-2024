module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Joshua L. Pulsipher, Yixin
   Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann, "Optimal Reactive
   Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions",
   arXiv:2412.08046, https://arxiv.org/abs/2412.08046. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08046.Extensions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivating Silicone Rubber Case Study and 48-Model Witnesses

Formalizes the 15-node, 12-material, 10-product Dow-inspired silicone rubber supply chain and
manufacturing network from `arXiv:2412.08046v1` Section 5, multi-mode
`TauCeti.Network` instantiation, and joint feasibility and global optimality witnesses across all
48 configurations of the extension family from Section 6.2.

## Main declarations

- `Papers.arxiv_2412_08046.DowNode`, `Papers.arxiv_2412_08046.DowMat`,
  `Papers.arxiv_2412_08046.DowRecipe`, `Papers.arxiv_2412_08046.DowArc`,
  `Papers.arxiv_2412_08046.dowNet`:
  15-node (`2` suppliers, `2` plants, `2` warehouses, `9` customers), 12-material, 10-product
  silicone rubber network with parallel marine/air arcs and multi-role intermediates (`Blend C`
  and `Fluid F`).
- `Papers.arxiv_2412_08046.dowNet_counts`, `Papers.arxiv_2412_08046.dowNet_structural`,
  `Papers.arxiv_2412_08046.dowNet_multiRole_materials`,
  `Papers.arxiv_2412_08046.dowTauCetiFluidF_parallel`:
  structural verification and `TauCeti.Network` projection of `dowNet`.
- `Papers.arxiv_2412_08046.dowNet_all48_feasible`,
  `Papers.arxiv_2412_08046.dowNet_all48_optimal`:
  joint feasibility and global optimality of an illustrative representative parameterization on
  `dowNet` across all 48 configurations of `ExtensionFlags`.

## Source correspondence

- `sections/results.tex`: Section 5,
  silicone rubber network topology and Section 6.2 (`\label{sec:scalability}`, 48-model family).

## Formalization Notes

None (time-varying delay and SLA-window counterexamples are in `ScenarioAndErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2412_08046

/-! ### Dow-inspired silicone rubber network -/

section DowCaseStudyNetwork

/-- Nodes of the 15-node silicone rubber supply chain (`2` suppliers, `2` plants, `2` warehouses,
`9` customers). -/
inductive DowNode where
  | s1 | s2 | p1 | p2 | w1 | w2 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  deriving DecidableEq, Repr

/-- Explicit equivalence `DowNode ≃ Fin 15`. -/
def dowNodeEquivFin15 : DowNode ≃ Fin 15 where
  toFun
    | .s1 => 0 | .s2 => 1 | .p1 => 2 | .p2 => 3 | .w1 => 4 | .w2 => 5
    | .c1 => 6 | .c2 => 7 | .c3 => 8 | .c4 => 9 | .c5 => 10 | .c6 => 11
    | .c7 => 12 | .c8 => 13 | .c9 => 14
  invFun
    | ⟨0, _⟩ => .s1 | ⟨1, _⟩ => .s2 | ⟨2, _⟩ => .p1 | ⟨3, _⟩ => .p2 | ⟨4, _⟩ => .w1
    | ⟨5, _⟩ => .w2 | ⟨6, _⟩ => .c1 | ⟨7, _⟩ => .c2 | ⟨8, _⟩ => .c3 | ⟨9, _⟩ => .c4
    | ⟨10, _⟩ => .c5 | ⟨11, _⟩ => .c6 | ⟨12, _⟩ => .c7 | ⟨13, _⟩ => .c8 | ⟨14, _⟩ => .c9
  left_inv n := by cases n <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype DowNode := Fintype.ofEquiv (Fin 15) dowNodeEquivFin15.symm

/-- Twelve materials: `2` raw materials (`Raw A`, `Raw B`) and `10` products (`DP`, `Fluid F`,
`Blend A`, `Blend B`, `Blend C`, `Blend C1`, `SR 1`–`SR 4`). -/
inductive DowMat where
  | rawA | rawB | dp | fluidF | blendA | blendB | blendC | blendC1 | sr1 | sr2 | sr3 | sr4
  deriving DecidableEq, Repr

/-- Explicit equivalence `DowMat ≃ Fin 12`. -/
def dowMatEquivFin12 : DowMat ≃ Fin 12 where
  toFun
    | .rawA => 0 | .rawB => 1 | .dp => 2 | .fluidF => 3 | .blendA => 4 | .blendB => 5
    | .blendC => 6 | .blendC1 => 7 | .sr1 => 8 | .sr2 => 9 | .sr3 => 10 | .sr4 => 11
  invFun
    | ⟨0, _⟩ => .rawA | ⟨1, _⟩ => .rawB | ⟨2, _⟩ => .dp | ⟨3, _⟩ => .fluidF
    | ⟨4, _⟩ => .blendA | ⟨5, _⟩ => .blendB | ⟨6, _⟩ => .blendC | ⟨7, _⟩ => .blendC1
    | ⟨8, _⟩ => .sr1 | ⟨9, _⟩ => .sr2 | ⟨10, _⟩ => .sr3 | ⟨11, _⟩ => .sr4
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype DowMat := Fintype.ofEquiv (Fin 12) dowMatEquivFin12.symm

/-- Ten plant recipes (`6` at Plant 1, `4` at Plant 2). -/
inductive DowRecipe where
  | rDP | rFluidF | rBlendA | rBlendB | rBlendC | rBlendC1 | rSR1 | rSR2 | rSR3 | rSR4
  deriving DecidableEq, Repr

/-- Explicit equivalence `DowRecipe ≃ Fin 10`. -/
def dowRecipeEquivFin10 : DowRecipe ≃ Fin 10 where
  toFun
    | .rDP => 0 | .rFluidF => 1 | .rBlendA => 2 | .rBlendB => 3 | .rBlendC => 4
    | .rBlendC1 => 5 | .rSR1 => 6 | .rSR2 => 7 | .rSR3 => 8 | .rSR4 => 9
  invFun
    | ⟨0, _⟩ => .rDP | ⟨1, _⟩ => .rFluidF | ⟨2, _⟩ => .rBlendA | ⟨3, _⟩ => .rBlendB
    | ⟨4, _⟩ => .rBlendC | ⟨5, _⟩ => .rBlendC1 | ⟨6, _⟩ => .rSR1 | ⟨7, _⟩ => .rSR2
    | ⟨8, _⟩ => .rSR3 | ⟨9, _⟩ => .rSR4
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype DowRecipe := Fintype.ofEquiv (Fin 10) dowRecipeEquivFin10.symm

/-- Fifteen directed transportation arcs (including parallel marine and air arcs `W1 → W2`). -/
inductive DowArc where
  | aS1P1 | aS2P1 | aP1W1Road | aP1C1 | aP1C2 | aW1C3 | aW1C4
  | aW1W2Marine | aW1W2Air | aW2C5 | aW2C6 | aW2P2 | aP2C7 | aP2C8 | aP2C9
  deriving DecidableEq, Repr

/-- Explicit equivalence `DowArc ≃ Fin 15`. -/
def dowArcEquivFin15 : DowArc ≃ Fin 15 where
  toFun
    | .aS1P1 => 0 | .aS2P1 => 1 | .aP1W1Road => 2 | .aP1C1 => 3 | .aP1C2 => 4
    | .aW1C3 => 5 | .aW1C4 => 6 | .aW1W2Marine => 7 | .aW1W2Air => 8 | .aW2C5 => 9
    | .aW2C6 => 10 | .aW2P2 => 11 | .aP2C7 => 12 | .aP2C8 => 13 | .aP2C9 => 14
  invFun
    | ⟨0, _⟩ => .aS1P1 | ⟨1, _⟩ => .aS2P1 | ⟨2, _⟩ => .aP1W1Road | ⟨3, _⟩ => .aP1C1
    | ⟨4, _⟩ => .aP1C2 | ⟨5, _⟩ => .aW1C3 | ⟨6, _⟩ => .aW1C4 | ⟨7, _⟩ => .aW1W2Marine
    | ⟨8, _⟩ => .aW1W2Air | ⟨9, _⟩ => .aW2C5 | ⟨10, _⟩ => .aW2C6 | ⟨11, _⟩ => .aW2P2
    | ⟨12, _⟩ => .aP2C7 | ⟨13, _⟩ => .aP2C8 | ⟨14, _⟩ => .aP2C9
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype DowArc := Fintype.ofEquiv (Fin 15) dowArcEquivFin15.symm

/-- Node role assignment for `dowNet`. -/
def dowNodeRole : DowNode → NodeRole
  | .s1 | .s2 => .supplier
  | .p1 | .p2 => .plant
  | .w1 | .w2 => .warehouse
  | _ => .customer

/-- Source node assignment for arcs in `dowNet`. -/
def dowArcSrc : DowArc → DowNode
  | .aS1P1 => .s1 | .aS2P1 => .s2 | .aP1W1Road => .p1 | .aP1C1 => .p1 | .aP1C2 => .p1
  | .aW1C3 => .w1 | .aW1C4 => .w1 | .aW1W2Marine => .w1 | .aW1W2Air => .w1 | .aW2C5 => .w2
  | .aW2C6 => .w2 | .aW2P2 => .w2 | .aP2C7 => .p2 | .aP2C8 => .p2 | .aP2C9 => .p2

/-- Destination node assignment for arcs in `dowNet`. -/
def dowArcDst : DowArc → DowNode
  | .aS1P1 => .p1 | .aS2P1 => .p1 | .aP1W1Road => .w1 | .aP1C1 => .c1 | .aP1C2 => .c2
  | .aW1C3 => .c3 | .aW1C4 => .c4 | .aW1W2Marine => .w2 | .aW1W2Air => .w2 | .aW2C5 => .c5
  | .aW2C6 => .c6 | .aW2P2 => .p2 | .aP2C7 => .c7 | .aP2C8 => .c8 | .aP2C9 => .c9

/-- Material subset `M_n` present at each node `n` in `dowNet`. -/
def dowNodeMat : DowNode → Finset DowMat
  | .s1 => {.rawA}
  | .s2 => {.rawB}
  | .p1 => {.rawA, .rawB, .dp, .fluidF, .blendA, .blendB, .blendC, .blendC1}
  | .w1 => {.fluidF, .blendA, .blendB, .blendC}
  | .w2 => {.fluidF, .blendA, .blendB, .blendC}
  | .p2 => {.fluidF, .sr1, .sr2, .sr3, .sr4}
  | .c1 => {.dp}
  | .c2 => {.blendC1}
  | .c3 => {.blendA, .blendB}
  | .c4 => {.blendC, .fluidF}
  | .c5 => {.blendA, .blendB}
  | .c6 => {.blendC}
  | .c7 => {.sr1, .sr2}
  | .c8 => {.sr3}
  | .c9 => {.sr4}

/-- Material subset `M_a` permitted on each arc `a` in `dowNet`. -/
def dowArcMat : DowArc → Finset DowMat
  | .aS1P1 => {.rawA}
  | .aS2P1 => {.rawB}
  | .aP1W1Road | .aW1W2Marine | .aW1W2Air => {.fluidF, .blendA, .blendB, .blendC}
  | .aP1C1 => {.dp}
  | .aP1C2 => {.blendC1}
  | .aW1C3 | .aW2C5 => {.blendA, .blendB}
  | .aW1C4 => {.blendC, .fluidF}
  | .aW2C6 => {.blendC}
  | .aW2P2 => {.fluidF}
  | .aP2C7 => {.sr1, .sr2}
  | .aP2C8 => {.sr3}
  | .aP2C9 => {.sr4}

/-- Plant recipe sets `R_p` in `dowNet`. -/
def dowPlantRecipes : DowNode → Finset DowRecipe
  | .p1 => {.rDP, .rFluidF, .rBlendA, .rBlendB, .rBlendC, .rBlendC1}
  | .p2 => {.rSR1, .rSR2, .rSR3, .rSR4}
  | _ => ∅

/-- Exact rational bill of materials `φ_{rm}` for `dowNet` recipes. -/
def dowBomQ (r : DowRecipe) (m : DowMat) : ℚ :=
  match r, m with
  | .rDP, .rawA => -(1 / 2) | .rDP, .rawB => -(1 / 2) | .rDP, .dp => 1
  | .rFluidF, .rawA => -1 | .rFluidF, .fluidF => 1
  | .rBlendA, .rawA => -1 | .rBlendA, .blendA => 1
  | .rBlendB, .rawB => -1 | .rBlendB, .blendB => 1
  | .rBlendC, .rawB => -1 | .rBlendC, .blendC => 1
  | .rBlendC1, .blendC => -1 | .rBlendC1, .blendC1 => 1
  | .rSR1, .fluidF => -1 | .rSR1, .sr1 => 1
  | .rSR2, .fluidF => -1 | .rSR2, .sr2 => 1
  | .rSR3, .fluidF => -1 | .rSR3, .sr3 => 1
  | .rSR4, .fluidF => -1 | .rSR4, .sr4 => 1
  | _, _ => 0

/-- Dow-inspired silicone rubber supply chain and manufacturing network topology. -/
noncomputable def dowNet : SupplyChainNetwork DowNode DowArc DowMat DowRecipe where
  role := dowNodeRole
  src := dowArcSrc
  dst := dowArcDst
  slaSupplier n := n = .s1
  nodeMat := dowNodeMat
  arcMat := dowArcMat
  recipes := dowPlantRecipes
  bom r m := (dowBomQ r m : ℝ)

/-- Explicit supplier finset of `dowNet`. -/
lemma dowNet_suppliers : dowNet.suppliers = {.s1, .s2} := by
  change Finset.univ.filter (fun n ↦ dowNodeRole n = .supplier) = {.s1, .s2}; decide

/-- Explicit plant finset of `dowNet`. -/
lemma dowNet_plants : dowNet.plants = {.p1, .p2} := by
  change Finset.univ.filter (fun n ↦ dowNodeRole n = .plant) = {.p1, .p2}; decide

/-- Explicit warehouse finset of `dowNet`. -/
lemma dowNet_warehouses : dowNet.warehouses = {.w1, .w2} := by
  change Finset.univ.filter (fun n ↦ dowNodeRole n = .warehouse) = {.w1, .w2}; decide

/-- Explicit customer finset of `dowNet`. -/
lemma dowNet_customers :
    dowNet.customers = {.c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9} := by
  change Finset.univ.filter (fun n ↦ dowNodeRole n = .customer) =
    {.c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9}; decide

/-- Incoming arc finset for each node `n` in `dowNet`. -/
lemma dowNet_inArcs (n : DowNode) :
    dowNet.inArcs n = match n with
      | .s1 | .s2 => ∅
      | .p1 => {.aS1P1, .aS2P1}
      | .w1 => {.aP1W1Road}
      | .w2 => {.aW1W2Marine, .aW1W2Air}
      | .p2 => {.aW2P2}
      | .c1 => {.aP1C1} | .c2 => {.aP1C2} | .c3 => {.aW1C3} | .c4 => {.aW1C4}
      | .c5 => {.aW2C5} | .c6 => {.aW2C6} | .c7 => {.aP2C7} | .c8 => {.aP2C8}
      | .c9 => {.aP2C9} := by
  change Finset.univ.filter (fun a ↦ dowArcDst a = n) = _
  cases n <;> decide

/-- Outgoing arc finset for each node `n` in `dowNet`. -/
lemma dowNet_outArcs (n : DowNode) :
    dowNet.outArcs n = match n with
      | .s1 => {.aS1P1}
      | .s2 => {.aS2P1}
      | .p1 => {.aP1W1Road, .aP1C1, .aP1C2}
      | .w1 => {.aW1C3, .aW1C4, .aW1W2Marine, .aW1W2Air}
      | .w2 => {.aW2C5, .aW2C6, .aW2P2}
      | .p2 => {.aP2C7, .aP2C8, .aP2C9}
      | _ => ∅ := by
  change Finset.univ.filter (fun a ↦ dowArcSrc a = n) = _
  cases n <;> decide

/-- Supplier characterization in `dowNet`. -/
lemma dowNet_isSupplier_iff (n : DowNode) :
    dowNet.isSupplier n ↔ n = .s1 ∨ n = .s2 := by
  cases n <;> simp [dowNet, dowNodeRole]

/-- Plant characterization in `dowNet`. -/
lemma dowNet_isPlant_iff (n : DowNode) :
    dowNet.isPlant n ↔ n = .p1 ∨ n = .p2 := by
  cases n <;> simp [dowNet, dowNodeRole]

/-- Warehouse characterization in `dowNet`. -/
lemma dowNet_isWarehouse_iff (n : DowNode) :
    dowNet.isWarehouse n ↔ n = .w1 ∨ n = .w2 := by
  cases n <;> simp [dowNet, dowNodeRole]

/-- Customer characterization in `dowNet`. -/
lemma dowNet_isCustomer_iff (n : DowNode) :
    dowNet.isCustomer n ↔ n = .c1 ∨ n = .c2 ∨ n = .c3 ∨ n = .c4 ∨ n = .c5 ∨ n = .c6 ∨
      n = .c7 ∨ n = .c8 ∨ n = .c9 := by
  cases n <;> simp [dowNet, dowNodeRole]

/-- Exact entity counts of `dowNet`: `2` suppliers, `2` plants, `2` warehouses, `9` customers,
`15` total nodes, `12` materials, and `10` recipes. -/
theorem dowNet_counts :
    dowNet.suppliers.card = 2 ∧ dowNet.plants.card = 2 ∧ dowNet.warehouses.card = 2 ∧
      dowNet.customers.card = 9 ∧ Fintype.card DowNode = 15 ∧
      Fintype.card DowMat = 12 ∧ Fintype.card DowRecipe = 10 := by
  rw [dowNet_suppliers, dowNet_plants, dowNet_warehouses, dowNet_customers,
    Fintype.card_congr dowNodeEquivFin15, Fintype.card_congr dowMatEquivFin12,
    Fintype.card_congr dowRecipeEquivFin10, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  decide

/-- Structural consistency of `dowNet`: arc-material compatibility, mass-balanced recipes,
terminal flow directions, and parallel marine/air arcs `W1 → W2`. -/
theorem dowNet_structural :
    IsArcMatConsistent dowNet ∧ IsMassBalancedRecipe dowNet ∧ IsTerminalFlowDirection dowNet ∧
      (∃ a₁ a₂ : DowArc, a₁ ≠ a₂ ∧ dowNet.src a₁ = .w1 ∧ dowNet.dst a₁ = .w2 ∧
        dowNet.src a₂ = .w1 ∧ dowNet.dst a₂ = .w2) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, .aW1W2Marine, .aW1W2Air, by decide, rfl, rfl, rfl, rfl⟩
  · exact (by decide : ∀ a : DowArc, ∀ m ∈ dowArcMat a,
      m ∈ dowNodeMat (dowArcSrc a) ∧ m ∈ dowNodeMat (dowArcDst a))
  · intro p hp r hr
    rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl <;>
      cases r <;> simp [dowNet, dowPlantRecipes, dowNodeMat, dowBomQ] at hr ⊢; norm_num
  · intro sup hsup
    rw [dowNet_inArcs]
    rcases (dowNet_isSupplier_iff sup).mp hsup with rfl | rfl <;> rfl
  · intro c hc
    rw [dowNet_outArcs]
    rcases (dowNet_isCustomer_iff c).mp hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Multi-role intermediate verification: `Blend C` is produced at Plant 1, consumed internally at
Plant 1 to make `Blend C1`, and shipped to Warehouse 1 and customers; `Fluid F` is produced at
Plant 1, routed via `W1 → W2` across two transport modes, and consumed at Plant 2. -/
theorem dowNet_multiRole_materials :
    (0 < dowNet.bom .rBlendC .blendC ∧ dowNet.bom .rBlendC1 .blendC < 0 ∧
      .blendC ∈ dowNet.arcMat .aP1W1Road ∧ .blendC ∈ dowNet.nodeMat .c6) ∧
    (0 < dowNet.bom .rFluidF .fluidF ∧ dowNet.bom .rSR3 .fluidF < 0 ∧
      .fluidF ∈ dowNet.arcMat .aW1W2Marine ∧ .fluidF ∈ dowNet.arcMat .aW1W2Air ∧
      .fluidF ∈ dowNet.nodeMat .p2) := by
  simp only [dowNet, dowBomQ, dowArcMat, dowNodeMat]
  norm_num

/-- Canonical `TauCeti.Network ℝ DowNode` projection of `dowNet` for `Fluid F` with capacity `10`.
-/
noncomputable def dowTauCetiFluidF : TauCeti.Network ℝ DowNode :=
  dowNet.toTauCetiNetwork .fluidF (fun _ ↦ 10) (fun _ _ ↦ by norm_num)

/-- Parallel marine and air arrows from `Warehouse 1` to `Warehouse 2` inside `dowTauCetiFluidF`.
-/
theorem dowTauCetiFluidF_parallel :
    ∃ e₁ e₂ : dowTauCetiFluidF.Hom .w1 .w2,
      e₁ ≠ e₂ ∧ dowTauCetiFluidF.upper e₁ = 10 ∧ dowTauCetiFluidF.upper e₂ = 10 := by
  refine ⟨⟨.aW1W2Marine, rfl, rfl, by decide⟩, ⟨.aW1W2Air, rfl, rfl, by decide⟩,
    ?_, rfl, rfl⟩
  intro h
  have heq := congrArg Subtype.val h
  cases heq

end DowCaseStudyNetwork

/-! ### Representative 48-model joint feasibility and optimality on `dowNet` -/

section DowAll48Witness

/-- Representative parameter instance on `dowNet` over `T = 2` (`Fin 3`), with `shipDelay = 1`
on marine arc `W1 → W2` and `0` elsewhere, buffer stock threshold `2`, and order `2` of `SR 3` at
`c8` at `t = 1`. -/
noncomputable def dowParNom : BaseParams DowNode DowArc DowMat DowRecipe 2 where
  order c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0
  bufferStock _ _ _ := 4
  bufferFrac _ _ _ := 1 / 2
  shipDelay a _ _ := match a with | .aW1W2Marine => 1 | _ => 0
  flowUpper _ _ _ := 5
  prodUpper _ _ _ := 5
  invUpper _ _ _ := 10
  buyUpper _ _ _ := 5
  demUpper c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0
  unmetUpper _ _ _ := 10
  fInInit _ _ := 0
  fOutInit _ _ := 0
  prodInit _ _ := 0
  invInit _ _ := 5
  buyInit _ _ := 0
  demInit _ _ := 0
  unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20
  costUnmet _ _ _ := 5
  costCancel _ _ _ := 15
  costFlow a _ _ := match a with | .aW1W2Air => 2 | _ => 1
  costBuy _ _ _ := 3
  costProd _ _ _ := 2
  costInv _ _ _ := 1

/-- Extension parameters on `dowNet` with `B^{SLA} = 2`, `τ^{SLA} = 1`, `F^L = 1`, and positive
fixed shipping, FID, and NID penalties. -/
noncomputable def dowEp : ExtParams DowNode DowArc DowMat DowRecipe 2 where
  prodDelay _ _ _ := 0
  flowLower _ _ _ := 1
  costFlowFix _ _ _ := 1
  buySla _ _ _ := 2
  slaWindow _ _ _ := 1
  costDev _ _ := 4
  costNegDev _ _ _ := 6

/-- Steady-state multi-echelon schedule on `dowNet`: buys `2` of `Raw A` at `s1`, converts
`Raw A → Fluid F` at `p1`, routes `Fluid F` via `W1 → W2` (air) to `p2`, produces `2` of `SR 3`,
and delivers `2` to `c8` at `t = 1` with `inv = 5 = invInit`. -/
noncomputable def dowSchedNom : BaseSchedule DowNode DowArc DowMat DowRecipe 2 where
  fIn a m t :=
    if t = 1 ∧ ((a = .aS1P1 ∧ m = .rawA) ∨ (a = .aP1W1Road ∧ m = .fluidF) ∨
      (a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 2 else 0
  fOut a m t :=
    if t = 1 ∧ ((a = .aS1P1 ∧ m = .rawA) ∨ (a = .aP1W1Road ∧ m = .fluidF) ∨
      (a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 2 else 0
  prod p r t :=
    if t = 1 ∧ ((p = .p1 ∧ r = .rFluidF) ∨ (p = .p2 ∧ r = .rSR3)) then 2 else 0
  inv _ _ _ := 5
  buy sup m t := if sup = .s1 ∧ m = .rawA ∧ t = 1 then 2 else 0
  dem c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0
  unmet _ _ _ := 0
  cancel _ _ _ := 0

/-- Matching extension variables for `dowSchedNom`. -/
noncomputable def dowExtSchedNom : ExtSchedule DowNode DowArc DowMat DowRecipe 2 where
  pIn := dowSchedNom.prod
  pOut := dowSchedNom.prod
  flowActive a m t :=
    if t = 1 ∧ ((a = .aS1P1 ∧ m = .rawA) ∨ (a = .aP1W1Road ∧ m = .fluidF) ∨
      (a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 1 else 0
  slaActive sup m t := if sup = .s1 ∧ m = .rawA ∧ t = 1 then 1 else 0
  dev _ _ := 0
  negDev _ _ _ := 0
  negDevActive _ _ _ := 0

private lemma dowSchedNom_sharedCore :
    IsExtSharedCore dowNet dowParNom dowSchedNom ∧ IsBinaryCancel dowNet dowSchedNom ∧
      IsPlantBal dowNet dowSchedNom ∧ IsProdBounds dowNet dowParNom dowSchedNom ∧
      IsProdInitialState dowNet dowParNom dowSchedNom ∧
      IsTerminalRecovery dowNet dowParNom dowSchedNom ∧
      IsInvLowerHard dowNet dowParNom dowSchedNom := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a m _ t ht ↦ ?_, fun a m _ t ht ↦ ?_, fun a m _ t ht ↦ ?_⟩
    · by_cases ha : a = .aW1W2Marine
      · subst ha; simp [dowSchedNom]
      · have hd : dowParNom.shipDelay a m t = 0 := by cases a <;> simp_all [dowParNom]
        have hfin : (⟨t.val + dowParNom.shipDelay a m t, Nat.lt_succ_of_le ht⟩ : Fin 3) = t :=
          Fin.ext (by simp [hd])
        rw [hfin]; rfl
    · cases a <;> fin_cases t <;> simp [dowParNom] at ht; simp [dowSchedNom]
    · cases a <;> fin_cases t <;> simp [dowParNom] at ht; simp [dowSchedNom]
  · intro w hw m _ t _
    rcases (dowNet_isWarehouse_iff w).mp hw with rfl | rfl <;>
      rw [dowNet_inArcs, dowNet_outArcs] <;>
      by_cases hm : m = .fluidF <;> by_cases ht1 : t = 1 <;>
      simp [dowSchedNom, dowNet, dowArcMat, hm, ht1]
  · intro c hc m _ t
    rw [dowNet_inArcs]
    rcases (dowNet_isCustomer_iff c).mp hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hm : m = .sr3 <;> by_cases ht1 : t = 1 <;>
      simp [dowSchedNom, dowNet, dowArcMat, hm, ht1]
  · intro sup hs m _ t
    rw [dowNet_outArcs]
    rcases (dowNet_isSupplier_iff sup).mp hs with rfl | rfl <;>
      by_cases hm : m = .rawA <;> by_cases ht1 : t = 1 <;>
      simp [dowSchedNom, dowNet, dowArcMat, hm, ht1]
  · refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun c _ m _ ↦ by simp [dowParNom, dowSchedNom],
      fun sup _ m _ ↦ by simp [dowParNom, dowSchedNom]⟩
  · intro c _ m _ t
    fin_cases t <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, prevUnmet_zero]
      by_cases hc8 : c = .c8 <;> by_cases hm : m = .sr3 <;>
        simp [dowParNom, dowSchedNom, hc8, hm]
    · rw [show (⟨1, by decide⟩ : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, prevUnmet_succ]
      by_cases hc8 : c = .c8 <;> by_cases hm : m = .sr3 <;>
        simp [dowParNom, dowSchedNom, hc8, hm]
    · rw [show (⟨2, by decide⟩ : Fin 3) = ⟨1 + 1, by decide⟩ from rfl, prevUnmet_succ]
      by_cases hc8 : c = .c8 <;> by_cases hm : m = .sr3 <;>
        simp [dowParNom, dowSchedNom, hc8, hm]
  · refine ⟨fun _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; split_ifs <;> norm_num,
      fun _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedNom, dowParNom]; norm_num⟩
  · intro _ _ _ _ _
    exact Optimization.isBinary_zero
  · intro p hp m _ t _
    rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl
    · rw [dowNet_inArcs, dowNet_outArcs]
      simp only [dowNet, dowPlantRecipes, dowArcMat]
      by_cases ht1 : t = 1 <;> by_cases hA : m = .rawA <;> by_cases hF : m = .fluidF <;>
        simp [dowSchedNom, dowBomQ, ht1, hA, hF]
    · rw [dowNet_inArcs, dowNet_outArcs]
      simp only [dowNet, dowPlantRecipes, dowArcMat]
      by_cases ht1 : t = 1 <;> by_cases hF : m = .fluidF <;> by_cases hS : m = .sr3 <;>
        simp [dowSchedNom, dowBomQ, ht1, hF, hS]
  · intro _ _ _ _ _
    dsimp [dowSchedNom, dowParNom]; split_ifs <;> norm_num
  · intro _ _ _ _; simp [dowSchedNom, dowParNom]
  · intro _ _ _ _; rfl
  · intro _ _ _ _ _; simp [BaseParams.invLower_def, dowParNom, dowSchedNom]; norm_num

private lemma dowSchedNom_patp :
    IsPlantBalDelay dowNet dowSchedNom dowExtSchedNom ∧
      IsProdDelay dowNet dowEp dowExtSchedNom ∧
      IsProdDelayBounds dowNet dowParNom dowExtSchedNom ∧
      IsProdDelayInitialState dowNet dowParNom dowExtSchedNom := by
  have hdelay : IsProdDelay dowNet dowEp dowExtSchedNom :=
    ⟨fun _ _ _ _ t ht ↦ by
        have hfin : (⟨t.val + dowEp.prodDelay _ _ t, Nat.lt_succ_of_le ht⟩ : Fin 3) = t :=
          Fin.ext (by simp [dowEp])
        rw [hfin]; rfl,
      fun _ _ _ _ t ht ↦ by fin_cases t <;> simp [dowEp] at ht,
      fun _ _ _ _ t ht ↦ by fin_cases t <;> simp [dowEp] at ht⟩
  refine ⟨?_, hdelay, ?_, ?_⟩
  · exact (isPlantBalDelay_iff_isPlantBal_of_zero_delay dowNet dowEp dowSchedNom dowExtSchedNom
      (fun _ _ _ _ _ ↦ rfl) hdelay (fun _ _ _ _ _ ↦ rfl)).mpr dowSchedNom_sharedCore.2.2.1
  · intro _ _ _ _ _
    exact ⟨by dsimp [dowExtSchedNom, dowSchedNom, dowParNom]; split_ifs <;> norm_num,
      by dsimp [dowExtSchedNom, dowSchedNom, dowParNom]; split_ifs <;> norm_num⟩
  · exact dowSchedNom_sharedCore.2.2.2.2.1

private lemma dowSchedNom_ftc_sla_fid_nid :
    (IsFixedFlowMilp dowNet dowParNom dowEp dowSchedNom dowExtSchedNom ∧
        IsBinaryFlowActive dowNet dowExtSchedNom) ∧
      (IsSlaSingleMilp dowNet dowParNom dowEp dowSchedNom dowExtSchedNom ∧
        IsBinarySla dowNet dowExtSchedNom) ∧
      (IsSlaWindowMilpRepaired dowNet dowParNom dowEp (slaWindowBigM dowParNom dowEp)
          dowSchedNom dowExtSchedNom ∧
        IsBinarySla dowNet dowExtSchedNom) ∧
      IsFidDeviation dowNet dowParNom dowSchedNom dowExtSchedNom ∧
      (IsNegInvMilp dowNet dowParNom dowSchedNom dowExtSchedNom ∧
        IsBinaryNegDev dowNet dowExtSchedNom) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro a m _ t
    simp only [dowSchedNom, dowExtSchedNom, dowParNom, dowEp]
    split_ifs <;> norm_num
  · intro a m _ t
    simp only [dowExtSchedNom, Optimization.isBinary_iff]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · intro sup hsup m hm t
    have hsup1 : sup = .s1 := hsup.2
    subst hsup1
    have hm1 : m = .rawA := by simpa [dowNet, dowNodeMat] using hm
    subst hm1
    fin_cases t <;> simp [dowSchedNom, dowExtSchedNom, dowParNom, dowEp]; norm_num
  · intro sup _ m _ t
    simp only [dowExtSchedNom, Optimization.isBinary_iff]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · intro sup hsup m hm t ht
    have hsup1 : sup = .s1 := hsup.2
    subst hsup1
    have hm1 : m = .rawA := by simpa [dowNet, dowNodeMat] using hm
    subst hm1
    have hwin0 : slaWindowFinset dowEp .s1 .rawA 0 = {0, 1} := by
      rw [slaWindowFinset_def]
      change Finset.univ.filter (fun t' : Fin 3 ↦ 0 ≤ t'.val ∧ t'.val ≤ 0 + 1) = {0, 1}
      decide
    have hwin1 : slaWindowFinset dowEp .s1 .rawA 1 = {1, 2} := by
      rw [slaWindowFinset_def]
      change Finset.univ.filter (fun t' : Fin 3 ↦ 1 ≤ t'.val ∧ t'.val ≤ 1 + 1) = {1, 2}
      decide
    fin_cases t <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, slaWindowSum_def, slaWindowBigM_def, hwin0]
      simp [dowSchedNom, dowExtSchedNom, dowParNom]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, slaWindowSum_def, slaWindowBigM_def, hwin1]
      simp [dowSchedNom, dowExtSchedNom, dowParNom, dowEp]
      norm_num
    · simp [dowEp] at ht
  · intro sup _ m _ t
    simp only [dowExtSchedNom, Optimization.isBinary_iff]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [isFidDeviation_iff_abs_le]
    intro n _ m _
    simp [dowParNom, dowSchedNom, dowExtSchedNom]
  · intro n _ m _ t
    simp [BaseParams.invLower_def, dowParNom, dowSchedNom, dowExtSchedNom]
    norm_num
  · intro _ _ _ _ _
    exact Optimization.isBinary_zero

/-- Joint feasibility across all 48 extension configurations (`flags : ExtensionFlags`) for the
representative parameterization of `dowNet`. -/
theorem dowNet_all48_feasible (flags : ExtensionFlags) :
    IsExtFeasible dowNet dowParNom dowEp flags dowSchedNom dowExtSchedNom := by
  refine ⟨dowSchedNom_sharedCore.1, dowSchedNom_sharedCore.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · cases flags.patp
    · exact ⟨dowSchedNom_sharedCore.2.2.1, dowSchedNom_sharedCore.2.2.2.1,
        dowSchedNom_sharedCore.2.2.2.2.1⟩
    · exact dowSchedNom_patp
  · cases flags.ftc
    · trivial
    · exact dowSchedNom_ftc_sla_fid_nid.1
  · cases flags.sla
    · trivial
    · exact dowSchedNom_ftc_sla_fid_nid.2.1
    · exact dowSchedNom_ftc_sla_fid_nid.2.2.1
  · cases flags.fid
    · exact dowSchedNom_sharedCore.2.2.2.2.2.1
    · exact dowSchedNom_ftc_sla_fid_nid.2.2.2.1
  · cases flags.nid
    · exact dowSchedNom_sharedCore.2.2.2.2.2.2
    · exact dowSchedNom_ftc_sla_fid_nid.2.2.2.2

/-- Existence of a globally optimal schedule on `dowNet` for every configuration in the 48-model
family. -/
theorem dowNet_all48_optimal (flags : ExtensionFlags) :
    ∃ sStar : BaseSchedule DowNode DowArc DowMat DowRecipe 2,
      ∃ esStar : ExtSchedule DowNode DowArc DowMat DowRecipe 2,
        IsExtOptimal dowNet dowParNom dowEp flags sStar esStar :=
  exists_isExtOptimal_of_feasible dowNet dowParNom dowEp flags
    (fun _ _ _ _ _ ↦ by simp [dowEp]) ⟨dowSchedNom, dowExtSchedNom, dowNet_all48_feasible flags⟩

end DowAll48Witness

end Papers.arxiv_2412_08046
