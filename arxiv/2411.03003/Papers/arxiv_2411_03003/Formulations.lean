module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Brand, Stephan Held, "Fractional
   Chromatic Numbers from Exact Decision Diagrams", arXiv:2411.03003,
   https://arxiv.org/abs/2411.03003v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.Basic
public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.ChromaticGap
public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.Flow
public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.StableSet

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vertex-Cover Formulations, Decision Diagrams, and Constrained Coloring Flows

Formalization of Sections 1 and 2 of Timo Brand and Stephan Held, *"Fractional Chromatic Numbers
from Exact Decision Diagrams"* (`arXiv:2411.03003`), establishing the vertex-cover integer and
linear programming formulations of graph coloring and fractional coloring, Lovász's logarithmic
integrality gap, canonical top-down compilation of stable set decision diagrams, Van Hoeve's
constrained integral network flow formulation, and the concrete 4-vertex, 9-node, 12-arc example.

## Main declarations

- **Vertex-cover formulations and Lovász ratio**:
  - `Papers.arxiv_2411_03003.vcip_opt_eq_chromaticNumber`
  - `Papers.arxiv_2411_03003.exists_vcip_optimal`
  - `Papers.arxiv_2411_03003.vclp_opt_eq_fractionalChromaticNumber`
  - `Papers.arxiv_2411_03003.exists_vclp_optimal`
  - `Papers.arxiv_2411_03003.lovasz_chromatic_ratio`
  - `Papers.arxiv_2411_03003.lovasz_chromatic_ratio_bigO`
- **Stable set decision diagrams and constrained integral flow**:
  - `Papers.arxiv_2411_03003.canonicalStableSetDiagram`
  - `Papers.arxiv_2411_03003.canonicalStableSetDiagram_isExact`
  - `Papers.arxiv_2411_03003.canonicalStableSetDiagram_isReduced`
  - `Papers.arxiv_2411_03003.integral_flow_eq_chromaticNumber`
  - `Papers.arxiv_2411_03003.exists_integral_flow_optimal`
- **Concrete 4-vertex graph and 5-layer, 9-node, 12-arc exact reduced diagram**:
  - `Papers.arxiv_2411_03003.figureOneAdj`
  - `Papers.arxiv_2411_03003.figureOneGraph`
  - `Papers.arxiv_2411_03003.figureOneDiagram`
  - `Papers.arxiv_2411_03003.figureOneDiagramIso`
  - `Papers.arxiv_2411_03003.figureOneDiagram_isExact`
  - `Papers.arxiv_2411_03003.figureOneDiagram_isReduced`
  - `Papers.arxiv_2411_03003.figureOneGraph_chromaticNumber`
  - `Papers.arxiv_2411_03003.figureOneDiagram_integralFlowVal`
  - `Papers.arxiv_2411_03003.figureOneDiagram_fractionalFlowVal`

## Source correspondence

- `paper.tex`:
  - `\label{sec:introduction}`, `\label{VCIP}`: `vcip_opt_eq_chromaticNumber`, `exists_vcip_optimal`
  - `\label{VCLP}`: `vclp_opt_eq_fractionalChromaticNumber`, `exists_vclp_optimal`,
    `lovasz_chromatic_ratio`, `lovasz_chromatic_ratio_bigO`
  - `\label{sec:decision_diagrams}`: `canonicalStableSetDiagram`,
    `canonicalStableSetDiagram_isExact`, `canonicalStableSetDiagram_isReduced`
  - `\label{ddexample}`, `\label{ddexampleB}`: `figureOneAdj`,
    `figureOneGraph`, `figureOneDiagram`, `figureOneDiagramIso`, `figureOneDiagram_isExact`,
    `figureOneDiagram_isReduced`, `figureOneGraph_chromaticNumber`,
    `figureOneDiagram_integralFlowVal`, `figureOneDiagram_fractionalFlowVal`
  - `\label{sec:coloring-flow-ip}`, `\label{flow:1}`–`\label{flow:4}`:
    `integral_flow_eq_chromaticNumber`, `exists_integral_flow_optimal`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03003

open PaperLib.SimpleGraph

/-! ### 1. Vertex-Cover Formulations and Lovász Ratio -/

section VertexCoverFormulations

/-- The optimal value of the vertex-cover integer program equals the chromatic number of `G`,
both in `ℕ∞` and in `ℕ`. -/
theorem vcip_opt_eq_chromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (vcipOptVal G : ℕ∞) = G.chromaticNumber ∧ vcipOptVal G = G.chromaticNumber.toNat :=
  ⟨natCast_vcipOptVal_eq_chromaticNumber G, vcipOptVal_eq_chromaticNumber_toNat G⟩

/-- Every finite simple graph admits an optimal feasible vector for the vertex-cover integer
program attaining `vcipOptVal G`. -/
theorem exists_vcip_optimal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ z : Finset V → ℤ,
      IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (vcipOptVal G : ℤ) :=
  exists_optimal_vcip G

/-- The optimal value of the vertex-cover linear program equals the fractional chromatic number
`G.fractionalChromaticNumber`. -/
theorem vclp_opt_eq_fractionalChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    vclpOptVal G = G.fractionalChromaticNumber :=
  vclpOptVal_eq_fractionalChromaticNumber G

/-- Every finite simple graph admits an optimal feasible vector for the vertex-cover linear
program attaining `vclpOptVal G`. -/
theorem exists_vclp_optimal {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = vclpOptVal G :=
  exists_optimal_vclp G

/-- Lovász's logarithmic ratio bound relating the chromatic number and fractional chromatic number
of any nonempty finite simple graph. -/
theorem lovasz_chromatic_ratio {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℝ) ≤
      (1 + Real.log (Fintype.card V)) * G.fractionalChromaticNumber :=
  chromaticNumber_toNat_le_one_add_log_mul_fractionalChromaticNumber G

/-- Asymptotic logarithmic bound between the chromatic number and fractional chromatic number for
finite simple graphs on at least two vertices. -/
theorem lovasz_chromatic_ratio_bigO :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), 2 ≤ Fintype.card V →
        (G.chromaticNumber.toNat : ℝ) ≤
          C * Real.log (Fintype.card V) * G.fractionalChromaticNumber :=
  exists_chromaticNumber_le_log_mul_fractionalChromaticNumber

end VertexCoverFormulations

/-! ### 2. Stable Set Decision Diagrams and Constrained Integral Flow -/

section DecisionDiagramsAndFlow

/-- Canonical top-down compiled binary decision diagram representing all independent sets of `G`
under vertex ordering `order`. -/
def canonicalStableSetDiagram {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : Fin n ≃ V) : PaperLib.Combinatorics.DecisionDiagram n :=
  exactDecisionDiagram G order

/-- The canonical top-down decision diagram `canonicalStableSetDiagram G order` is an exact stable
set decision diagram for `(G, order)`. -/
theorem canonicalStableSetDiagram_isExact {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : Fin n ≃ V) :
    IsExactStableSetDiagram G order (canonicalStableSetDiagram G order) :=
  isExactStableSetDiagram_exactDecisionDiagram G order

/-- The canonical top-down decision diagram `canonicalStableSetDiagram G order` is reduced. -/
theorem canonicalStableSetDiagram_isReduced {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : Fin n ≃ V) :
    (canonicalStableSetDiagram G order).IsReduced :=
  isReduced_exactDecisionDiagram G order

/-- On any exact stable set decision diagram `D` for `G`, the optimal constrained integral flow
value `D.integralFlowVal` equals the chromatic number of `G`. -/
theorem integral_flow_eq_chromaticNumber {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    (D.integralFlowVal : ℕ∞) = G.chromaticNumber ∧ D.integralFlowVal = G.chromaticNumber.toNat :=
  ⟨hD.natCast_integralFlowVal_eq_chromaticNumber, hD.integralFlowVal_eq_chromaticNumber_toNat⟩

/-- Every exact stable set decision diagram `D` for `G` admits an optimal feasible integral
coloring flow attaining `D.integralFlowVal`. -/
theorem exists_integral_flow_optimal {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧ D.intFlowValue y = (D.integralFlowVal : ℤ) :=
  PaperLib.Combinatorics.DecisionDiagram.IsIntegralColoringFlow.exists_optimal
    hD.exists_isIntegralColoringFlow

end DecisionDiagramsAndFlow

/-! ### 3. Concrete 4-Vertex Graph and 5-Layer, 9-Node, 12-Arc Exact Reduced Diagram -/

section ConcreteExample

/-- Adjacency predicate for the 4-vertex example graph: all pairs of distinct vertices in `Fin 4`
are adjacent except `{0, 3}`. -/
def figureOneAdj (u v : Fin 4) : Bool :=
  u != v && !((u == 0 && v == 3) || (u == 3 && v == 0))

/-- The 4-vertex example graph on `Fin 4` having all distinct pairs adjacent except `{0, 3}`. -/
def figureOneGraph : SimpleGraph (Fin 4) where
  Adj u v := figureOneAdj u v = true
  symm := ⟨fun {u v} ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency instance for `figureOneGraph`. -/
instance instDecidableRelFigureOneGraphAdj : DecidableRel figureOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (figureOneAdj u v = true))

private lemma pathNode_four_eval {Node Arc : Type} (root : Node) (head : Arc → Node)
    (arcs : Fin 4 → Arc) :
    PaperLib.Combinatorics.pathNode root head arcs 0 = root ∧
      PaperLib.Combinatorics.pathNode root head arcs 1 = head (arcs 0) ∧
      PaperLib.Combinatorics.pathNode root head arcs 2 = head (arcs 1) ∧
      PaperLib.Combinatorics.pathNode root head arcs 3 = head (arcs 2) ∧
      PaperLib.Combinatorics.pathNode root head arcs 4 = head (arcs 3) :=
  ⟨PaperLib.Combinatorics.pathNode_zero root head arcs,
    PaperLib.Combinatorics.pathNode_succ root head arcs 0,
    PaperLib.Combinatorics.pathNode_succ root head arcs 1,
    PaperLib.Combinatorics.pathNode_succ root head arcs 2,
    PaperLib.Combinatorics.pathNode_succ root head arcs 3⟩

private lemma isRawRTPath_four_iff {Node Arc : Type} (root terminal : Node)
    (tail head : Arc → Node) (arcs : Fin 4 → Arc) :
    PaperLib.Combinatorics.IsRawRTPath 4 root terminal tail head arcs ↔
      tail (arcs 0) = root ∧ tail (arcs 1) = head (arcs 0) ∧
        tail (arcs 2) = head (arcs 1) ∧ tail (arcs 3) = head (arcs 2) ∧
        head (arcs 3) = terminal := by
  rw [PaperLib.Combinatorics.isRawRTPath_def, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_two]
  have hp := pathNode_four_eval root head arcs
  have h1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
  have h2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
  have h3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
  have h4 : (Fin.last 4 : Fin 5) = 4 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h1, h2, h3, h4, hs2,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, and_assoc]

/-- Explicit 5-layer, 9-node, 12-arc exact reduced binary decision diagram for `figureOneGraph`. -/
def figureOneDiagram : PaperLib.Combinatorics.DecisionDiagram 4 where
  Node := Fin 9
  Arc := Fin 12
  layer := fun
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 2
    | 4 => 2
    | 5 => 2
    | 6 => 3
    | 7 => 3
    | 8 => 4
  root := 0
  terminal := 8
  tail := fun
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 2
    | 5 => 3
    | 6 => 4
    | 7 => 5
    | 8 => 5
    | 9 => 6
    | 10 => 7
    | 11 => 7
  head := fun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 7
    | 6 => 6
    | 7 => 6
    | 8 => 7
    | 9 => 8
    | 10 => 8
    | 11 => 8
  label := fun
    | 0 => true
    | 1 => false
    | 2 => false
    | 3 => true
    | 4 => false
    | 5 => false
    | 6 => false
    | 7 => true
    | 8 => false
    | 9 => false
    | 10 => true
    | 11 => false
  layer_root := rfl
  eq_root_of_layer_zero := by decide
  layer_terminal := rfl
  eq_terminal_of_layer_last := by decide
  layer_head := by decide
  existsUnique_zero_arc := by dsimp only [ExistsUnique]; decide
  unique_one_arc := by decide
  node_on_path u := by
    fin_cases u
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 0,
        (pathNode_four_eval ..).1⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 1,
        (pathNode_four_eval ..).2.1⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 1,
        (pathNode_four_eval ..).2.1⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2,
        (pathNode_four_eval ..).2.2.1⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2,
        (pathNode_four_eval ..).2.2.1⟩
    · exact ⟨![1, 4, 8, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2,
        (pathNode_four_eval ..).2.2.1⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 3,
        (pathNode_four_eval ..).2.2.2.1⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 3,
        (pathNode_four_eval ..).2.2.2.1⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 4,
        (pathNode_four_eval ..).2.2.2.2⟩
  arc_on_path a := by
    fin_cases a
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨![1, 4, 8, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2, rfl⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2, rfl⟩
    · exact ⟨![1, 4, 7, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2, rfl⟩
    · exact ⟨![1, 4, 8, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 2, rfl⟩
    · exact ⟨![1, 3, 6, 9], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 3, rfl⟩
    · exact ⟨![0, 2, 5, 10], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 3, rfl⟩
    · exact ⟨![0, 2, 5, 11], (isRawRTPath_four_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, 3, rfl⟩

end ConcreteExample

end Papers.arxiv_2411_03003

end

public section

namespace Papers.arxiv_2411_03003

open PaperLib.SimpleGraph

section ConcreteExampleProofs

private def fig1NodeState : Fin 9 → Fin 5 × Finset (Fin 4)
  | 0 => (0, {0, 1, 2, 3})
  | 1 => (1, {3})
  | 2 => (1, {1, 2, 3})
  | 3 => (2, {3})
  | 4 => (2, ∅)
  | 5 => (2, {2, 3})
  | 6 => (3, ∅)
  | 7 => (3, {3})
  | 8 => (4, ∅)

private def fig1NodeInv (s : Fin 5 × Finset (Fin 4)) : Fin 9 :=
  if s.1 = 0 then 0
  else if s.1 = 1 then if s.2 = {3} then 1 else 2
  else if s.1 = 2 then if s.2 = {3} then 3 else if s.2 = ∅ then 4 else 5
  else if s.1 = 3 then if s.2 = ∅ then 6 else 7
  else 8

private lemma fig1NodeState_reach (u : Fin 9) :
    ReachableState figureOneGraph (Equiv.refl (Fin 4))
      (fig1NodeState u).1 (fig1NodeState u).2 := by
  have h0 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 0 {0, 1, 2, 3} := by
    have : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    exact this ▸ ReachableState.root
  have h1 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 1 {3} := by
    have : (({0, 1, 2, 3} : Finset (Fin 4)).erase 0).filter
        (fun k ↦ ¬ figureOneGraph.Adj 0 k) = {3} := by decide
    exact this ▸ ReachableState.one (j := 0) h0 (by decide)
  have h2 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 1 {1, 2, 3} := by
    have : ({0, 1, 2, 3} : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    exact this ▸ ReachableState.zero (j := 0) h0
  have h3 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 2 {3} := by
    have : ({3} : Finset (Fin 4)).erase 1 = {3} := by decide
    exact this ▸ ReachableState.zero (j := 1) h1
  have h4 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 2 ∅ := by
    have : (({1, 2, 3} : Finset (Fin 4)).erase 1).filter
        (fun k ↦ ¬ figureOneGraph.Adj 1 k) = ∅ := by decide
    exact this ▸ ReachableState.one (j := 1) h2 (by decide)
  have h5 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 2 {2, 3} := by
    have : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
    exact this ▸ ReachableState.zero (j := 1) h2
  have h6 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 3 ∅ := by
    have : (∅ : Finset (Fin 4)).erase 2 = ∅ := by decide
    exact this ▸ ReachableState.zero (j := 2) h4
  have h7 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 3 {3} := by
    have : ({3} : Finset (Fin 4)).erase 2 = {3} := by decide
    exact this ▸ ReachableState.zero (j := 2) h3
  have h8 : ReachableState figureOneGraph (Equiv.refl (Fin 4)) 4 ∅ :=
    reachableState_last_empty figureOneGraph (Equiv.refl (Fin 4))
  fin_cases u <;> assumption

private lemma fig1_reachable_mem {i : Fin 5} {U : Finset (Fin 4)}
    (h : ReachableState figureOneGraph (Equiv.refl (Fin 4)) i U) :
    fig1NodeState (fig1NodeInv (i, U)) = (i, U) := by
  induction h with
  | root => decide
  | @zero j U₀ _ ih =>
    set u := fig1NodeInv (j.castSucc, U₀)
    have hstep : ∀ (u : Fin 9) (j : Fin 4), (fig1NodeState u).1 = j.castSucc →
        fig1NodeState (fig1NodeInv (j.succ, (fig1NodeState u).2.erase j)) =
          (j.succ, (fig1NodeState u).2.erase j) := by decide
    have hj : (fig1NodeState u).1 = j.castSucc := congrArg Prod.fst ih
    have hU : (fig1NodeState u).2 = U₀ := congrArg Prod.snd ih
    simpa [hU] using hstep u j hj
  | @one j U₀ _ hjU ih =>
    set u := fig1NodeInv (j.castSucc, U₀)
    have hstep : ∀ (u : Fin 9) (j : Fin 4), (fig1NodeState u).1 = j.castSucc →
        j ∈ (fig1NodeState u).2 →
        let U' := ((fig1NodeState u).2.erase j).filter fun k ↦
          ¬ figureOneGraph.Adj ((Equiv.refl (Fin 4)) j) ((Equiv.refl (Fin 4)) k)
        fig1NodeState (fig1NodeInv (j.succ, U')) = (j.succ, U') := by decide
    have hj : (fig1NodeState u).1 = j.castSucc := congrArg Prod.fst ih
    have hU : (fig1NodeState u).2 = U₀ := congrArg Prod.snd ih
    have hres := hstep u j hj (hU.symm ▸ hjU)
    dsimp only at hres
    rw [hU] at hres
    exact hres

private def fig1NodeEquiv :
    Fin 9 ≃ ExactNode figureOneGraph (Equiv.refl (Fin 4)) where
  toFun u := ⟨(fig1NodeState u).1, (fig1NodeState u).2, fig1NodeState_reach u⟩
  invFun s := fig1NodeInv (s.layer, s.eligible)
  left_inv u := by fin_cases u <;> decide
  right_inv s := by
    rcases s with ⟨i, U, h⟩
    have heq := fig1_reachable_mem h
    exact ExactNode.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

private def fig1ArcTriple : Fin 12 → Fin 4 × Finset (Fin 4) × Bool
  | 0 => (0, {0, 1, 2, 3}, true)
  | 1 => (0, {0, 1, 2, 3}, false)
  | 2 => (1, {3}, false)
  | 3 => (1, {1, 2, 3}, true)
  | 4 => (1, {1, 2, 3}, false)
  | 5 => (2, {3}, false)
  | 6 => (2, ∅, false)
  | 7 => (2, {2, 3}, true)
  | 8 => (2, {2, 3}, false)
  | 9 => (3, ∅, false)
  | 10 => (3, {3}, true)
  | 11 => (3, {3}, false)

private def fig1ArcInv (t : Fin 4 × Finset (Fin 4) × Bool) : Fin 12 :=
  if t.1 = 0 then if t.2.2 then 0 else 1
  else if t.1 = 1 then if t.2.1 = {3} then 2 else if t.2.2 then 3 else 4
  else if t.1 = 2 then
    if t.2.1 = {3} then 5 else if t.2.1 = ∅ then 6 else if t.2.2 then 7 else 8
  else if t.2.1 = ∅ then 9 else if t.2.2 then 10 else 11

private lemma fig1ArcTriple_valid (a : Fin 12) :
    ReachableState figureOneGraph (Equiv.refl (Fin 4))
        (fig1ArcTriple a).1.castSucc (fig1ArcTriple a).2.1 ∧
      ((fig1ArcTriple a).2.2 = true → (fig1ArcTriple a).1 ∈ (fig1ArcTriple a).2.1) := by
  refine ⟨?_, ?_⟩
  · have htail : ((fig1ArcTriple a).1.castSucc, (fig1ArcTriple a).2.1) =
        fig1NodeState (figureOneDiagram.tail a) := by fin_cases a <;> rfl
    have h1 : (fig1ArcTriple a).1.castSucc = (fig1NodeState (figureOneDiagram.tail a)).1 :=
      congrArg Prod.fst htail
    have h2 : (fig1ArcTriple a).2.1 = (fig1NodeState (figureOneDiagram.tail a)).2 :=
      congrArg Prod.snd htail
    rw [h1, h2]
    exact fig1NodeState_reach (figureOneDiagram.tail a)
  · fin_cases a <;> decide

private lemma fig1ArcTriple_inv_reach {j : Fin 4} {U : Finset (Fin 4)} {b : Bool}
    (hr : ReachableState figureOneGraph (Equiv.refl (Fin 4)) j.castSucc U)
    (hb : b = true → j ∈ U) :
    fig1ArcTriple (fig1ArcInv (j, U, b)) = (j, U, b) := by
  have heq := fig1_reachable_mem hr
  set u := fig1NodeInv (j.castSucc, U)
  have hj : (fig1NodeState u).1 = j.castSucc := congrArg Prod.fst heq
  have hU : (fig1NodeState u).2 = U := congrArg Prod.snd heq
  have hstep : ∀ (u : Fin 9) (j : Fin 4) (b : Bool), (fig1NodeState u).1 = j.castSucc →
      (b = true → j ∈ (fig1NodeState u).2) →
      fig1ArcTriple (fig1ArcInv (j, (fig1NodeState u).2, b)) = (j, (fig1NodeState u).2, b) := by
    decide
  simpa [hU] using hstep u j b hj (hU.symm ▸ hb)

private def fig1ArcEquiv :
    Fin 12 ≃ ExactArc figureOneGraph (Equiv.refl (Fin 4)) where
  toFun a := ⟨(fig1ArcTriple a).1, (fig1ArcTriple a).2.1, (fig1ArcTriple a).2.2,
    (fig1ArcTriple_valid a).1, (fig1ArcTriple_valid a).2⟩
  invFun a := fig1ArcInv (a.layer, a.eligible, a.bit)
  left_inv a := by fin_cases a <;> decide
  right_inv a := by
    rcases a with ⟨j, U, b, hr, hb⟩
    have heq := fig1ArcTriple_inv_reach hr hb
    exact ExactArc.ext (congrArg Prod.fst heq) (congrArg (fun t ↦ t.2.1) heq)
      (congrArg (fun t ↦ t.2.2) heq)

private lemma exactHead_layer_eligible {V : Type*} {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : Fin n ≃ V) (a : ExactArc G order) :
    (exactHead G order a).layer = a.layer.succ ∧
      ∀ k : Fin n, k ∈ (exactHead G order a).eligible ↔
        k ∈ a.eligible ∧ a.layer.val + 1 ≤ k.val ∧
          (a.bit = true → ¬ G.Adj (order a.layer) (order k)) := by
  let i₀ : ℕ := a.layer.val
  have hi₀ : i₀ ≤ n := Nat.le_of_lt a.layer.isLt
  let y : ℕ → Bool := fun r ↦ if r = 0 then a.bit else false
  have h0 : ReachableState G order ⟨i₀, Nat.lt_succ_of_le hi₀⟩ a.eligible := by
    have hcast : a.layer.castSucc = (⟨i₀, Nat.lt_succ_of_le hi₀⟩ : Fin (n + 1)) :=
      Fin.ext rfl
    exact hcast ▸ a.reachable
  have hsub := reachableState_subset h0
  have hseq0 : stateSeq G order i₀ a.eligible y 0 = a.eligible := by
    ext k
    rw [mem_stateSeq_iff G order i₀ a.eligible hsub y 0 (by omega) k]
    simp only [add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, hsub k hk⟩⟩
  have hmem : ∀ r : ℕ, (hr : i₀ + r < n) → y r = true →
      ⟨i₀ + r, hr⟩ ∈ stateSeq G order i₀ a.eligible y r := by
    intro r hr hyr
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hseq0]
      exact a.mem_of_bit (by simpa [y] using hyr)
    · simp [y, hr0] at hyr
  obtain ⟨_, hnode⟩ := stateSeq_rawRTPath G order i₀ hi₀ a.eligible y h0 hmem
  have hm1 : 1 ≤ n - i₀ := by omega
  obtain ⟨hlay, helig⟩ := hnode 1 hm1
  let arcs : Fin (n - i₀) → ExactArc G order := fun r ↦
    ⟨⟨i₀ + r.val, by omega⟩, stateSeq G order i₀ a.eligible y r.val, y r.val,
      stateSeq_reach G order i₀ hi₀ a.eligible y h0 hmem r.val (by omega),
      fun hy ↦ hmem r.val (by omega) hy⟩
  have harc0 : arcs ⟨0, by omega⟩ = a :=
    ExactArc.ext (Fin.ext (add_zero i₀)) hseq0 rfl
  have hp1 :
      PaperLib.Combinatorics.pathNode ⟨⟨i₀, Nat.lt_succ_of_le hi₀⟩, a.eligible, h0⟩
        (exactHead G order) arcs ⟨1, Nat.lt_succ_of_le hm1⟩ = exactHead G order a := by
    have h1 : (⟨1, Nat.lt_succ_of_le hm1⟩ : Fin (n - i₀ + 1)) =
        (⟨0, by omega⟩ : Fin (n - i₀)).succ := rfl
    rw [h1, PaperLib.Combinatorics.pathNode_succ, harc0]
  rw [hp1] at hlay helig
  refine ⟨hlay.trans (Fin.ext rfl), fun k ↦ ?_⟩
  rw [helig, mem_stateSeq_iff G order i₀ a.eligible hsub y 1 (by omega) k]
  refine ⟨fun ⟨hkU, hle, hadj⟩ ↦
      ⟨hkU, hle, fun hb ↦ hadj 0 Nat.zero_lt_one hb a.layer.isLt⟩,
    fun ⟨hkU, hle, hadj⟩ ↦ ⟨hkU, hle, fun s hs hys _ ↦ ?_⟩⟩
  have hs0 : s = 0 := by omega
  subst hs0
  exact hadj (by simpa [y] using hys)

/-- Explicit diagram isomorphism between `figureOneDiagram` and the canonical top-down stable set
decision diagram of `figureOneGraph`. -/
def figureOneDiagramIso :
    figureOneDiagram.Iso (exactDecisionDiagram figureOneGraph (Equiv.refl (Fin 4))) where
  nodeEquiv := fig1NodeEquiv
  arcEquiv := fig1ArcEquiv
  layer_nodeEquiv u := by fin_cases u <;> rfl
  nodeEquiv_root := ExactNode.ext rfl (by decide)
  nodeEquiv_terminal := ExactNode.ext rfl rfl
  tail_arcEquiv a := by fin_cases a <;> exact ExactNode.ext rfl rfl
  head_arcEquiv a := by
    obtain ⟨hlay, helig⟩ :=
      exactHead_layer_eligible figureOneGraph (Equiv.refl (Fin 4)) (fig1ArcEquiv a)
    refine ExactNode.ext ?_ (Finset.ext fun k ↦ ?_)
    · exact hlay.trans (by fin_cases a <;> rfl)
    · exact (helig k).trans (by revert k; fin_cases a <;> decide)
  label_arcEquiv a := by fin_cases a <;> rfl

/-- `figureOneDiagram` is an exact stable set decision diagram for `figureOneGraph` under the
identity vertex ordering `Equiv.refl (Fin 4)`. -/
theorem figureOneDiagram_isExact :
    IsExactStableSetDiagram figureOneGraph (Equiv.refl (Fin 4)) figureOneDiagram := by
  have hex := isExactStableSetDiagram_exactDecisionDiagram figureOneGraph (Equiv.refl (Fin 4))
  rw [isExactStableSetDiagram_def, PaperLib.Combinatorics.DecisionDiagram.isExactFor_def]
    at hex ⊢
  exact figureOneDiagramIso.solSet_eq.trans hex

/-- `figureOneDiagram` is reduced. -/
theorem figureOneDiagram_isReduced : figureOneDiagram.IsReduced :=
  figureOneDiagramIso.isReduced_iff.mpr
    (isReduced_exactDecisionDiagram figureOneGraph (Equiv.refl (Fin 4)))

private def figureOneColoringFun : Fin 4 → Fin 3 :=
  ![0, 1, 2, 0]

private lemma figureOneColoringFun_valid {u v : Fin 4} (h : figureOneGraph.Adj u v) :
    figureOneColoringFun u ≠ figureOneColoringFun v := by
  revert u v h
  decide

private lemma figureOneGraph_chromaticNumber_le : figureOneGraph.chromaticNumber ≤ 3 :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    (SimpleGraph.Coloring.mk figureOneColoringFun figureOneColoringFun_valid).colorable

private def figureOneCliqueWeight : Fin 4 → ℝ :=
  ![1, 1, 1, 0]

private lemma figureOneCliqueWeight_isFractionalClique :
    figureOneGraph.IsFractionalClique figureOneCliqueWeight := by
  rw [figureOneGraph.isFractionalClique_def]
  refine ⟨fun v ↦ ?_, fun S hS ↦ ?_⟩
  · fin_cases v <;> norm_num [figureOneCliqueWeight]
  · rw [figureOneGraph.mem_indepSets_iff] at hS
    have hsum : ∑ v ∈ S, figureOneCliqueWeight v =
        ∑ v : Fin 4, if v ∈ S then figureOneCliqueWeight v else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp
    rw [hsum, Fin.sum_univ_four]
    have h01 : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := fun ⟨h0, h1⟩ ↦
      hS h0 h1 (by decide) (by decide : figureOneGraph.Adj 0 1)
    have h02 : ¬ ((0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) := fun ⟨h0, h2⟩ ↦
      hS h0 h2 (by decide) (by decide : figureOneGraph.Adj 0 2)
    have h12 : ¬ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) := fun ⟨h1, h2⟩ ↦
      hS h1 h2 (by decide) (by decide : figureOneGraph.Adj 1 2)
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> simp_all [figureOneCliqueWeight]

private lemma le_fractionalChromaticNumber_figureOneGraph :
    (3 : ℝ) ≤ figureOneGraph.fractionalChromaticNumber := by
  have hsum : ∑ v : Fin 4, figureOneCliqueWeight v = 3 := by
    norm_num [Fin.sum_univ_four, figureOneCliqueWeight]
  rw [← hsum, ← figureOneGraph.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  exact figureOneGraph.le_fractionalCliqueNumber_of_isFractionalClique
    figureOneCliqueWeight_isFractionalClique

/-- The chromatic number of `figureOneGraph` equals `3`. -/
theorem figureOneGraph_chromaticNumber : figureOneGraph.chromaticNumber = 3 := by
  have h_le : figureOneGraph.chromaticNumber.toNat ≤ 3 :=
    ENat.toNat_le_of_le_natCast figureOneGraph_chromaticNumber_le
  have h_int : figureOneDiagram.integralFlowVal ≤ 3 := by
    rw [figureOneDiagram_isExact.integralFlowVal_eq_chromaticNumber_toNat]
    exact h_le
  have h_frac_le : figureOneDiagram.fractionalFlowVal ≤ (figureOneDiagram.integralFlowVal : ℝ) :=
    figureOneDiagram.fractionalFlowVal_le_integralFlowVal
      figureOneDiagram_isExact.exists_isIntegralColoringFlow
  have h_frac_ge : (3 : ℝ) ≤ figureOneDiagram.fractionalFlowVal := by
    rw [figureOneDiagram_isExact.fractionalFlowVal_eq_fractionalChromaticNumber]
    exact le_fractionalChromaticNumber_figureOneGraph
  have h_int_eq : figureOneDiagram.integralFlowVal = 3 := by
    have h1 : (3 : ℝ) ≤ (figureOneDiagram.integralFlowVal : ℝ) := h_frac_ge.trans h_frac_le
    have h2 : (figureOneDiagram.integralFlowVal : ℝ) ≤ 3 := by exact_mod_cast h_int
    exact_mod_cast (le_antisymm h2 h1)
  rw [← figureOneDiagram_isExact.natCast_integralFlowVal_eq_chromaticNumber, h_int_eq]
  rfl

/-- The optimal integral coloring flow value of `figureOneDiagram` equals `3`. -/
theorem figureOneDiagram_integralFlowVal : figureOneDiagram.integralFlowVal = 3 := by
  rw [figureOneDiagram_isExact.integralFlowVal_eq_chromaticNumber_toNat,
    figureOneGraph_chromaticNumber]
  rfl

/-- The optimal fractional coloring flow value of `figureOneDiagram` equals `3`. -/
theorem figureOneDiagram_fractionalFlowVal : figureOneDiagram.fractionalFlowVal = 3 := by
  rw [figureOneDiagram_isExact.fractionalFlowVal_eq_fractionalChromaticNumber]
  have h_le : figureOneGraph.fractionalChromaticNumber ≤ 3 := by
    rw [← figureOneDiagram_isExact.fractionalFlowVal_eq_fractionalChromaticNumber]
    have h1 := figureOneDiagram.fractionalFlowVal_le_integralFlowVal
      figureOneDiagram_isExact.exists_isIntegralColoringFlow
    rw [figureOneDiagram_integralFlowVal] at h1
    simpa using h1
  exact le_antisymm h_le le_fractionalChromaticNumber_figureOneGraph

end ConcreteExampleProofs

end Papers.arxiv_2411_03003
