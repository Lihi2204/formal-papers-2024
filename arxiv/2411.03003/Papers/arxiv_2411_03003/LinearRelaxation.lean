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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear Relaxation of Coloring Flows on Stable Set Decision Diagrams

Formalization of the linear programming relaxation of constrained coloring flows on layered binary
decision diagrams for stable sets of finite simple graphs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03003.relaxation_characterization`: equality of `D.fractionalFlowVal` with
  both `G.vclpOptVal` and `G.fractionalChromaticNumber` on any exact stable set decision diagram.
- `Papers.arxiv_2411_03003.relaxation_characterization_sol_equiv`: bidirectional transformation
  between optimal vertex-cover linear program solutions and optimal fractional coloring flows.
- `Papers.arxiv_2411_03003.exists_flowLP_optimal`: attainment of the optimal fractional coloring
  flow value on every relaxed stable set decision diagram.
- `Papers.arxiv_2411_03003.exists_optimal_flowLP_support_le_sq`: existence of an optimal
  fractional coloring flow supported on at most `(Fintype.card V) ^ 2` arcs.
- `Papers.arxiv_2411_03003.relaxed_diagram_flowLP_le`: lower bound
  `D.fractionalFlowVal ≤ G.fractionalChromaticNumber` for every relaxed stable set decision
  diagram.
- `Papers.arxiv_2411_03003.integrality_gap_exact` and
  `Papers.arxiv_2411_03003.integrality_gap_bigO`: logarithmic integrality gap bounds relating
  `D.integralFlowVal` and `D.fractionalFlowVal` on exact stable set decision diagrams.
- `Papers.arxiv_2411_03003.cycleGraph_five_joint_witness`: concrete non-vacuity witness on the
  5-cycle constructing the reduced exact decision diagram, establishing integral value `3`,
  fractional value `5 / 2`, strict gap `5 / 2 < 3`, and an explicit optimal fractional flow with
  quadratic arc support bound.

## Source correspondence

- `paper.tex`:
  - `\label{flowLP:1}`–`\label{flowLP:4}`: linear relaxation of the constrained coloring flow
    program (`DecisionDiagram.IsFractionalColoringFlow`, `DecisionDiagram.fractionalFlowVal`).
  - `\label{thm:relaxation_characterization}`: `relaxation_characterization`,
    `relaxation_characterization_sol_equiv`, `exists_flowLP_optimal`.
  - Section 3 support corollary: `exists_optimal_flowLP_support_le_sq`.
  - Section 3 relaxed diagram lower bound: `relaxed_diagram_flowLP_le`.
  - `\label{corollary}`: `integrality_gap_exact`, `integrality_gap_bigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03003

open PaperLib.SimpleGraph

/-- On any exact stable set decision diagram `D` for `(G, order)`, the optimal fractional coloring
flow value `D.fractionalFlowVal` equals both `vclpOptVal G` and `G.fractionalChromaticNumber`. -/
theorem relaxation_characterization {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    D.fractionalFlowVal = vclpOptVal G ∧
      D.fractionalFlowVal = G.fractionalChromaticNumber :=
  ⟨hD.fractionalFlowVal_eq_vclpOptVal, hD.fractionalFlowVal_eq_fractionalChromaticNumber⟩

/-- On any exact stable set decision diagram `D` for `(G, order)`, optimal vertex-cover linear
program solutions and optimal fractional coloring flows map to one another with equal objective
value. -/
theorem relaxation_characterization_sol_equiv {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    (∀ z : Finset V → ℝ, IsVCLPFeasible G z → G.totalWeight z = vclpOptVal G →
      ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧
        D.flowValue y = D.fractionalFlowVal ∧ D.flowValue y = G.totalWeight z) ∧
    (∀ y : D.Arc → ℝ, D.IsFractionalColoringFlow y → D.flowValue y = D.fractionalFlowVal →
      ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧
        G.totalWeight z = vclpOptVal G ∧ G.totalWeight z = D.flowValue y) := by
  refine ⟨fun z hz hz_opt ↦ ?_, fun y hy hy_opt ↦ ?_⟩
  · have hcard : (Fintype.card V : ℝ) = n := by
      exact_mod_cast (Fintype.card_congr order.symm).trans (Fintype.card_fin n)
    have hle_n : G.totalWeight z ≤ n := by
      rw [hz_opt, vclpOptVal_eq_fractionalChromaticNumber, ← hcard]
      exact G.fractionalChromaticNumber_le_card
    obtain ⟨hy, hval⟩ := hD.isFractionalColoringFlow_vclpToFlow hz hle_n
    exact ⟨hD.vclpToFlow z, hy,
      hval.trans (hz_opt.trans hD.fractionalFlowVal_eq_vclpOptVal.symm), hval⟩
  · obtain ⟨z, hz, htot, hval, _⟩ :=
      hD.exists_vclp_of_optimal_fractionalColoringFlow hy hy_opt
    exact ⟨z, hz, htot, hval⟩

/-- Every relaxed stable set decision diagram `D` for `(G, order)` admits a feasible fractional
coloring flow attaining `D.fractionalFlowVal`. -/
theorem exists_flowLP_optimal {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsRelaxedStableSetDiagram G order D) :
    ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧ D.flowValue y = D.fractionalFlowVal :=
  PaperLib.Combinatorics.DecisionDiagram.IsFractionalColoringFlow.exists_optimal
    hD.exists_isFractionalColoringFlow

/-- Every exact stable set decision diagram `D` for `(G, order)` admits an optimal fractional
coloring flow supported on at most `(Fintype.card V) ^ 2` arcs. -/
theorem exists_optimal_flowLP_support_le_sq {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    ∃ y : D.Arc → ℝ,
      D.IsFractionalColoringFlow y ∧ D.flowValue y = D.fractionalFlowVal ∧
        (Finset.univ.filter fun a : D.Arc ↦ 0 < y a).card ≤ (Fintype.card V) ^ 2 := by
  obtain ⟨y, hy, hval, hsupp⟩ := hD.exists_optimal_fractionalColoringFlow_card_support_le
  have hcard : n = Fintype.card V := (Fintype.card_fin n).symm.trans (Fintype.card_congr order)
  exact ⟨y, hy, hval, hcard ▸ hsupp⟩

/-- For every relaxed stable set decision diagram `D` for `(G, order)`, the optimal fractional
coloring flow value `D.fractionalFlowVal` is a lower bound on `G.fractionalChromaticNumber`. -/
theorem relaxed_diagram_flowLP_le {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsRelaxedStableSetDiagram G order D) :
    D.fractionalFlowVal ≤ G.fractionalChromaticNumber :=
  hD.fractionalFlowVal_le_fractionalChromaticNumber

/-- On any exact stable set decision diagram `D` for `(G, order)` with nonempty vertex set,
`D.integralFlowVal ≤ (1 + Real.log (Fintype.card V)) * D.fractionalFlowVal`. -/
theorem integrality_gap_exact {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin n ≃ V) (D : PaperLib.Combinatorics.DecisionDiagram n)
    (hD : IsExactStableSetDiagram G order D) :
    (D.integralFlowVal : ℝ) ≤ (1 + Real.log (Fintype.card V)) * D.fractionalFlowVal :=
  hD.integralFlowVal_le_one_add_log_mul_fractionalFlowVal

/-- There exists a universal constant `C > 0` such that
`D.integralFlowVal ≤ C * Real.log (Fintype.card V) * D.fractionalFlowVal` for every exact stable
set decision diagram `D` on a graph with at least `2` vertices. -/
theorem integrality_gap_bigO :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (order : Fin n ≃ V)
        (D : PaperLib.Combinatorics.DecisionDiagram n), IsExactStableSetDiagram G order D →
        2 ≤ Fintype.card V →
        (D.integralFlowVal : ℝ) ≤ C * Real.log (Fintype.card V) * D.fractionalFlowVal :=
  IsExactStableSetDiagram.exists_integralFlowVal_le_log_mul_fractionalFlowVal

private def cycleGraphFiveIndepFamily : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3}, {2, 4}, {0, 3}, {1, 4}}

private lemma cycleGraphFiveIndepFamily_subset :
    cycleGraphFiveIndepFamily ⊆ (SimpleGraph.cycleGraph 5).indepSets := by
  intro S hS
  rw [SimpleGraph.mem_indepSets_iff]
  change ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (SimpleGraph.cycleGraph 5).Adj x y
  revert S hS
  decide

private noncomputable def cycleGraphFiveWeight (S : Finset (Fin 5)) : ℝ :=
  if S ∈ cycleGraphFiveIndepFamily then 1 / 2 else 0

private lemma isVCLPFeasible_cycleGraphFiveWeight :
    IsVCLPFeasible (SimpleGraph.cycleGraph 5) cycleGraphFiveWeight := by
  let G := SimpleGraph.cycleGraph 5
  rw [isVCLPFeasible_def]
  refine ⟨fun v ↦ ?_, fun S _ ↦ ?_⟩
  · rw [vertexWeight_eq_sum_indepSets_filter, Finset.sum_filter]
    have hsum :
        (∑ S ∈ G.indepSets, if v ∈ S then cycleGraphFiveWeight S else 0) =
          ∑ S ∈ cycleGraphFiveIndepFamily, if v ∈ S then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_subset cycleGraphFiveIndepFamily_subset]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [cycleGraphFiveWeight, ite_eq_left hS]
      · intro S _ hS
        simp only [cycleGraphFiveWeight, ite_eq_right hS, ite_self]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard2 : (cycleGraphFiveIndepFamily.filter (fun S ↦ v ∈ S)).card = 2 := by
      fin_cases v <;> decide
    rw [hcard2]
    norm_num
  · dsimp only [cycleGraphFiveWeight]
    split_ifs <;> norm_num

private lemma totalWeight_cycleGraphFiveWeight :
    (SimpleGraph.cycleGraph 5).totalWeight cycleGraphFiveWeight = 5 / 2 := by
  rw [(SimpleGraph.cycleGraph 5).totalWeight_def]
  have hsum :
      (∑ S ∈ (SimpleGraph.cycleGraph 5).indepSets, cycleGraphFiveWeight S) =
        ∑ _S ∈ cycleGraphFiveIndepFamily, (1 / 2 : ℝ) := by
    rw [← Finset.sum_subset cycleGraphFiveIndepFamily_subset]
    · exact Finset.sum_congr rfl fun S hS ↦ ite_eq_left hS
    · intro S _ hS
      exact ite_eq_right hS
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard5 : cycleGraphFiveIndepFamily.card = 5 := by decide
  rw [hcard5]
  norm_num

private lemma card_support_vclpToFlow_le_of_subset {V : Type*} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} {order : Fin n ≃ V} {D : PaperLib.Combinatorics.DecisionDiagram n}
    (hD : IsExactStableSetDiagram G order D) (z : Finset V → ℝ)
    (hz_nonneg : ∀ S ∈ G.indepSets, 0 ≤ z S)
    (F : Finset (Finset V)) (hsupp : ∀ S ∈ G.indepSets, 0 < z S → S ∈ F) :
    (Finset.univ.filter fun a : D.Arc ↦ 0 < hD.vclpToFlow z a).card ≤ F.card * n := by
  have h1 :
      (Finset.univ.filter fun a : D.Arc ↦ 0 < hD.vclpToFlow z a).card ≤
        (Finset.univ.filter fun p : D.RTPath ↦ 0 < z (hD.rtPathEquivIndepSet p).1).card * n := by
    rw [hD.vclpToFlow_eq_pathFlow z]
    exact D.card_support_pathFlow_le fun p ↦ hz_nonneg _ (hD.rtPathEquivIndepSet p).2
  have h2 :
      (Finset.univ.filter fun p : D.RTPath ↦ 0 < z (hD.rtPathEquivIndepSet p).1).card ≤
        F.card := by
    classical
    have hsub :
        (Finset.univ.filter fun p : D.RTPath ↦ 0 < z (hD.rtPathEquivIndepSet p).1).image
          (fun p ↦ (hD.rtPathEquivIndepSet p).1) ⊆ F := by
      intro S hS
      rw [Finset.mem_image] at hS
      obtain ⟨p, hp, rfl⟩ := hS
      rw [Finset.mem_filter] at hp
      exact hsupp _ (hD.rtPathEquivIndepSet p).2 hp.2
    have hinj :
        Set.InjOn (fun p : D.RTPath ↦ (hD.rtPathEquivIndepSet p).1)
          (Finset.univ.filter fun p : D.RTPath ↦
            0 < z (hD.rtPathEquivIndepSet p).1 : Set D.RTPath) :=
      fun p₁ _ p₂ _ h ↦ hD.rtPathEquivIndepSet.injective (Subtype.ext h)
    have hcard_img :
        (Finset.univ.filter fun p : D.RTPath ↦ 0 < z (hD.rtPathEquivIndepSet p).1).card =
          ((Finset.univ.filter fun p : D.RTPath ↦ 0 < z (hD.rtPathEquivIndepSet p).1).image
            (fun p ↦ (hD.rtPathEquivIndepSet p).1)).card := by
      convert (Finset.card_image_of_injOn hinj).symm
    exact hcard_img ▸ Finset.card_le_card hsub
  exact h1.trans (Nat.mul_le_mul_right n h2)

/-- Joint non-vacuity witness on the 5-cycle: the canonical top-down stable set decision diagram
`D` is exact and reduced, satisfies `D.integralFlowVal = 3` and `D.fractionalFlowVal = 5 / 2` with
strict gap `5 / 2 < 3`, and admits an explicit optimal fractional coloring flow supported on at most
`25` arcs. -/
theorem cycleGraph_five_joint_witness :
    let D := exactDecisionDiagram (SimpleGraph.cycleGraph 5) (Equiv.refl (Fin 5))
    IsExactStableSetDiagram (SimpleGraph.cycleGraph 5) (Equiv.refl (Fin 5)) D ∧
      D.IsReduced ∧
      D.integralFlowVal = 3 ∧
      D.fractionalFlowVal = 5 / 2 ∧
      D.fractionalFlowVal < (D.integralFlowVal : ℝ) ∧
      ∃ y : D.Arc → ℝ,
        D.IsFractionalColoringFlow y ∧
          D.flowValue y = D.fractionalFlowVal ∧
          (Finset.univ.filter fun a : D.Arc ↦ 0 < y a).card ≤ 25 := by
  intro D
  have hD : IsExactStableSetDiagram (SimpleGraph.cycleGraph 5) (Equiv.refl (Fin 5)) D :=
    isExactStableSetDiagram_exactDecisionDiagram
      (SimpleGraph.cycleGraph 5) (Equiv.refl (Fin 5))
  have hred : D.IsReduced :=
    isReduced_exactDecisionDiagram (SimpleGraph.cycleGraph 5) (Equiv.refl (Fin 5))
  have hint : D.integralFlowVal = 3 :=
    (hD.integralFlowVal_eq_vcipOptVal).trans vcipOptVal_cycleGraph_five
  have hfrac : D.fractionalFlowVal = 5 / 2 :=
    (hD.fractionalFlowVal_eq_vclpOptVal).trans vclpOptVal_cycleGraph_five
  have hgap : D.fractionalFlowVal < (D.integralFlowVal : ℝ) := by
    rw [hfrac, hint]
    norm_num
  have hle5 : (SimpleGraph.cycleGraph 5).totalWeight cycleGraphFiveWeight ≤ 5 := by
    rw [totalWeight_cycleGraphFiveWeight]
    norm_num
  obtain ⟨hy, hval⟩ :=
    hD.isFractionalColoringFlow_vclpToFlow isVCLPFeasible_cycleGraphFiveWeight hle5
  have hy_opt : D.flowValue (hD.vclpToFlow cycleGraphFiveWeight) = D.fractionalFlowVal :=
    hval.trans (totalWeight_cycleGraphFiveWeight.trans hfrac.symm)
  have hsupp_fam :
      ∀ S ∈ (SimpleGraph.cycleGraph 5).indepSets,
        0 < cycleGraphFiveWeight S → S ∈ cycleGraphFiveIndepFamily := by
    intro S _ hpos
    by_contra hnot
    have h0 : cycleGraphFiveWeight S = 0 := ite_eq_right hnot
    linarith
  have hcard5 : cycleGraphFiveIndepFamily.card * 5 = 25 := by decide
  have hsupp :
      (Finset.univ.filter fun a : D.Arc ↦
        0 < hD.vclpToFlow cycleGraphFiveWeight a).card ≤ 25 :=
    (card_support_vclpToFlow_le_of_subset hD cycleGraphFiveWeight
      (fun _ ↦ isVCLPFeasible_cycleGraphFiveWeight.nonneg)
      cycleGraphFiveIndepFamily hsupp_fam).trans_eq hcard5
  exact ⟨hD, hred, hint, hfrac, hgap, hD.vclpToFlow cycleGraphFiveWeight, hy, hy_opt, hsupp⟩

end Papers.arxiv_2411_03003
