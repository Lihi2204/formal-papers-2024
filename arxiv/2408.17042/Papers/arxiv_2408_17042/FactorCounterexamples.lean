module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17042.Circuit
public import Papers.arxiv_2408_17042.SimplificationFactor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sharpness Counterexamples for Circuit Factoring (Proposition 4.1, Rule 5)

This module provides three concrete, strictly positive-cost counterexamples under standard Lean
axioms to the unguarded statement of Rule 5 (Factoring) in Proposition 4.1 (`main.tex:331` and
Fig. 4 caption `main.tex:350`) of "E-Graphs as Circuits, and Optimal Extraction via Treewidth"
(`arXiv:2408.17042`):

* `rule5_counterexample_extra_output`: a 7-vertex DAG where `v₁ ∈ S` has an additional
  out-neighbor `r`, refuting the Fig. 4 caption ("All gates may have additional inputs/outputs")
  and increasing optimal cost from `1` to `11`.
* `rule5_counterexample_no_other_input`: a 5-vertex DAG where `v₁ ∈ S` has no in-neighbor other
  than `w`, turning `v₁` into a free input and dropping optimal cost from `10` to `1`.
* `rule5_counterexample_cyclic_feedback`: a 6-vertex cyclic circuit satisfying **every** local
  hypothesis of `rule5_primary_factor_equiv` (`S.Nonempty`, `w, u ∉ S`, `v ∈ S → v ∉ V_out`,
  sole out-neighbor `u`, additional in-neighbor distinct from `w`), yet `G` has no acyclic
  satisfying evaluation while `G.factorCircuit 0 5 {3, 4} .and` admits one because `a = false`
  breaks the feedback cycle `u → x₁ → v₁ → a → b → u`.

## Main results

* `Papers.arxiv_2408_17042.rule5_counterexample_extra_output`
* `Papers.arxiv_2408_17042.rule5_counterexample_no_other_input`
* `Papers.arxiv_2408_17042.rule5_counterexample_cyclic_feedback`
-/

public section

namespace Papers.arxiv_2408_17042

open WeightedCircuit

/-- **Proposition 4.1, Rule 5 counterexample (extra out-neighbor on `v₁`, `main.tex:331, 350`)**:
on a 7-vertex strictly positive-cost DAG where `v₁ ∈ S` has an additional out-neighbor `r`
(contrary to the Fig. 4 caption at `main.tex:350`), factoring `(w, S, u)` increases the optimal
acyclic cost from `1` to `11`. -/
theorem rule5_counterexample_extra_output :
    ∃ (G : WeightedCircuit (Fin 7)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      (∀ v ∈ ({3, 4} : Set (Fin 7)),
        G.graph.Adj 0 v ∧ G.graph.Adj v 5 ∧ G.gate v = .or ∧ v ∉ G.outputs ∧
        ∃ x, x ≠ 0 ∧ G.graph.Adj x v) ∧
      G.gate 5 = .and ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = 1) ∧
      (∃ α', (G.factorCircuit 0 5 {3, 4} .and).IsOptimalAcyclicEval α' ∧
        (G.factorCircuit 0 5 {3, 4} .and).evalCost α' = 11) := by
  let G : WeightedCircuit (Fin 7) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨
        (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) ∨ (a = 3 ∧ b = 6)⟩
      outputs := {5, 6}
      gate := ![.or, .or, .or, .or, .or, .and, .or]
      cost := ![1, 10, 10, 0, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin2 : G.IsInput 2 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin4 : ¬ G.IsInput 4 := fun h ↦ (isInput_iff G).mp h 0 (by simp [G])
  have hnin5 : ¬ G.IsInput 5 := fun h ↦ (isInput_iff G).mp h 3 (by simp [G])
  have hnin6 : ¬ G.IsInput 6 := fun h ↦ (isInput_iff G).mp h 3 (by simp [G])
  have hG_acyc : ∀ α : Fin 7 → Bool, G.IsAcyclicEval α := by
    intro α; rw [isAcyclicEval_iff]
    have hstep : ∀ {a b : Fin 7}, G.inducedEdge α a b → a.val < b.val := by
      intro a b h1
      have hadj := ((inducedEdge_iff G α).mp h1).2.2
      fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
    have htr : ∀ {a b : Fin 7}, Relation.TransGen (G.inducedEdge α) a b → a.val < b.val := by
      intro a b h
      induction h with
      | single h1 => exact hstep h1
      | tail _ h1 ih => exact ih.trans (hstep h1)
    intro u hu; exact lt_irrefl _ (htr hu)
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin3
      · exact absurd hu hnin4
      · exact absurd hu hnin5
      · exact absurd hu hnin6,
    fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G], ⟨1, by decide, by simp [G]⟩⟩
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G], ⟨2, by decide, by simp [G]⟩⟩,
    rfl, ?_, ?_⟩
  · let α : Fin 7 → Bool := ![true, false, false, true, true, true, true]
    have hcost_eq : ∀ β : Fin 7 → Bool, G.evalCost β =
        (if β 0 = true then (1 : ℝ) else 0) +
        (if β 1 = true then 10 else 0) +
        (if β 2 = true then 10 else 0) := by
      intro β; classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_seven]
      simp [hin0, hin1, hin2, hnin3, hnin4, hnin5, hnin6, G, add_assoc]
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun hu ↦ by
          fin_cases u
          · exact absurd hin0 hu
          · exact absurd hin1 hu
          · exact absurd hin2 hu
          · exact ⟨fun _ ↦ ⟨0, by simp [G], rfl⟩, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨0, by simp [G], rfl⟩, fun _ ↦ rfl⟩
          · exact ⟨fun _ w hw ↦ by fin_cases w <;> simp [G] at hw <;> rfl, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨3, by simp [G], rfl⟩, fun _ ↦ rfl⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rcases hu with rfl | rfl <;> rfl⟩,
       hG_acyc α, fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq]; simp [α]⟩
    have hβ6 : β 6 = true := (satisfies_iff G β).mp hβsat.satisfies 6 (Or.inr rfl)
    have hβ3 : β 3 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin6 rfl).mp hβ6
      fin_cases w <;> simp [G] at hw; exact hβw
    have hor : β 0 = true ∨ β 1 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin3 rfl).mp hβ3
      fin_cases w <;> simp [G] at hw
      · exact Or.inl hβw
      · exact Or.inr hβw
    rw [hcost_eq, hcost_eq]
    simp only [α, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true, add_zero]
    rcases hor with h0 | h1
    · rw [h0]; cases β 1 <;> cases β 2 <;> norm_num
    · rw [h1]; cases β 0 <;> cases β 2 <;> norm_num
  · let G' := G.factorCircuit 0 5 {3, 4} .and
    have hin_inl0 : G'.IsInput (.inl 0) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hin_inl1 : G'.IsInput (.inl 1) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hin_inl2 : G'.IsInput (.inl 2) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hnin_inl3 : ¬ G'.IsInput (.inl 3) := fun h ↦
      (isInput_iff G').mp h (.inl 1) ((factorCircuit_adj_inl_inl ..).mpr (by simp [G]))
    have hnin_inl4 : ¬ G'.IsInput (.inl 4) := fun h ↦
      (isInput_iff G').mp h (.inl 2) ((factorCircuit_adj_inl_inl ..).mpr (by simp [G]))
    have hnin_inl5 : ¬ G'.IsInput (.inl 5) := fun h ↦
      (isInput_iff G').mp h (.inr true) ((factorCircuit_adj_inr_inl ..).mpr rfl)
    have hnin_inl6 : ¬ G'.IsInput (.inl 6) := fun h ↦
      (isInput_iff G').mp h (.inl 3) ((factorCircuit_adj_inl_inl ..).mpr (by simp [G]))
    have hnin_a : ¬ G'.IsInput (.inr false) := fun h ↦
      (isInput_iff G').mp h (.inl 3) ((factorCircuit_adj_inl_inr ..).mpr (Or.inl rfl))
    have hnin_b : ¬ G'.IsInput (.inr true) := fun h ↦
      (isInput_iff G').mp h (.inl 0) ((factorCircuit_adj_inl_inr ..).mpr rfl)
    have hG'_acyc : ∀ β' : Fin 7 ⊕ Bool → Bool, G'.IsAcyclicEval β' := by
      intro β'; rw [isAcyclicEval_iff]
      let rank : Fin 7 ⊕ Bool → ℕ := fun z ↦
        match z with
        | .inl x => if x.val < 5 then x.val else x.val + 2
        | .inr false => 5
        | .inr true => 6
      have hstep : ∀ {a b : Fin 7 ⊕ Bool}, G'.inducedEdge β' a b → rank a < rank b := by
        intro a b h1
        have hadj := ((inducedEdge_iff G' β').mp h1).2.2
        rcases a with a | ba <;> rcases b with b | bb
        · rw [factorCircuit_adj_inl_inl] at hadj
          fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
        · rw [factorCircuit_adj_inl_inr] at hadj
          fin_cases a <;> cases bb <;> simp at hadj <;> decide
        · rw [factorCircuit_adj_inr_inl] at hadj
          cases ba <;> fin_cases b <;> simp at hadj; decide
        · rw [factorCircuit_adj_inr_inr] at hadj
          cases ba <;> cases bb <;> simp at hadj; decide
      have htr : ∀ {a b : Fin 7 ⊕ Bool},
          Relation.TransGen (G'.inducedEdge β') a b → rank a < rank b := by
        intro a b h
        induction h with
        | single h1 => exact hstep h1
        | tail _ h1 ih => exact ih.trans (hstep h1)
      intro u hu; exact lt_irrefl _ (htr hu)
    let α' : Fin 7 ⊕ Bool → Bool :=
      Sum.elim ![true, true, false, true, false, true, true] (fun b ↦ b)
    have hcost_eq' : ∀ β' : Fin 7 ⊕ Bool → Bool, G'.evalCost β' =
        (if β' (.inl 0) = true then (1 : ℝ) else 0) +
        (if β' (.inl 1) = true then 10 else 0) +
        (if β' (.inl 2) = true then 10 else 0) := by
      intro β'; classical
      rw [evalCost_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_seven, Fintype.sum_bool]
      simp [hin_inl0, hin_inl1, hin_inl2, hnin_inl3, hnin_inl4, hnin_inl5, hnin_inl6,
        hnin_a, hnin_b, G', factorCircuit_cost_inl, G, add_assoc]
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun hu ↦ by
          rcases u with u | b
          · rw [factorCircuit_gate_inl]
            fin_cases u
            · exact absurd hin_inl0 hu
            · exact absurd hin_inl1 hu
            · exact absurd hin_inl2 hu
            · exact ⟨fun _ ↦ ⟨.inl 1, (factorCircuit_adj_inl_inl ..).mpr (by simp [G]), rfl⟩,
                fun _ ↦ rfl⟩
            · change false = true ↔ ∃ v, G'.graph.Adj v (.inl 4) ∧ α' v = true
              simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
              rintro (w | b) hw
              · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw; decide
              · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw
            · exact ⟨fun _ w hw ↦ by
                rcases w with w | b
                · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw
                · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw; rfl, fun _ ↦ rfl⟩
            · exact ⟨fun _ ↦ ⟨.inl 3, (factorCircuit_adj_inl_inl ..).mpr (by simp [G]), rfl⟩,
                fun _ ↦ rfl⟩
          · rw [factorCircuit_gate_inr]
            cases b with
            | false =>
              simp only [α', Sum.elim_inr, Bool.false_eq_true, false_iff, not_forall]
              exact ⟨.inl 4, (factorCircuit_adj_inl_inr ..).mpr (Or.inr rfl), by decide⟩
            | true =>
              exact ⟨fun _ ↦ ⟨.inl 0, (factorCircuit_adj_inl_inr ..).mpr rfl, rfl⟩, fun _ ↦ rfl⟩,
         (satisfies_iff G' α').mpr fun z hz ↦ by
           rw [factorCircuit_outputs] at hz
           rcases hz with ⟨x, rfl | rfl, rfl⟩ <;> rfl⟩,
       hG'_acyc α', fun β' hβ'sat _ ↦ ?_⟩, by rw [hcost_eq']; norm_num [α']⟩
    have hβ'6 : β' (.inl 6) = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies (.inl 6)
        ((factorCircuit_outputs ..).mpr ⟨6, Or.inr rfl, rfl⟩)
    have hβ'3 : β' (.inl 3) = true := by
      obtain ⟨w, hw, hβ'w⟩ :=
        (hβ'sat.valid.or_iff hnin_inl6 (factorCircuit_gate_inl ..)).mp hβ'6
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw; exact hβ'w
      · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw
    have hβ'1 : β' (.inl 1) = true := by
      obtain ⟨w, hw, hβ'w⟩ :=
        (hβ'sat.valid.or_iff hnin_inl3 (factorCircuit_gate_inl ..)).mp hβ'3
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw; exact hβ'w
      · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw
    have hβ'5 : β' (.inl 5) = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies (.inl 5)
        ((factorCircuit_outputs ..).mpr ⟨5, Or.inl rfl, rfl⟩)
    have hβ'b : β' (.inr true) = true :=
      (hβ'sat.valid.and_iff hnin_inl5 (factorCircuit_gate_inl ..)).mp hβ'5
        (.inr true) ((factorCircuit_adj_inr_inl ..).mpr rfl)
    have hor02 : β' (.inl 0) = true ∨ β' (.inl 2) = true := by
      obtain ⟨w, hw, hβ'w⟩ :=
        (hβ'sat.valid.or_iff hnin_b (factorCircuit_gate_inr ..)).mp hβ'b
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inr] at hw
        have hw0 : w = 0 := hw; exact Or.inl (hw0 ▸ hβ'w)
      · rw [factorCircuit_adj_inr_inr] at hw
        cases b with
        | true => cases hw.1
        | false =>
          have hβ'4 : β' (.inl 4) = true :=
            (hβ'sat.valid.and_iff hnin_a (factorCircuit_gate_inr ..)).mp hβ'w
              (.inl 4) ((factorCircuit_adj_inl_inr ..).mpr (Or.inr rfl))
          obtain ⟨z, hz, hβ'z⟩ :=
            (hβ'sat.valid.or_iff hnin_inl4 (factorCircuit_gate_inl ..)).mp hβ'4
          rcases z with z | bz
          · rw [factorCircuit_adj_inl_inl] at hz; fin_cases z <;> simp [G] at hz; exact Or.inr hβ'z
          · rw [factorCircuit_adj_inr_inl] at hz; cases bz <;> simp at hz
    rw [hcost_eq', hcost_eq']
    simp only [α', Sum.elim_inl, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true, add_zero, hβ'1]
    rcases hor02 with h0 | h2
    · rw [h0]; cases β' (.inl 2) <;> norm_num
    · rw [h2]; cases β' (.inl 0) <;> norm_num

/-- **Proposition 4.1, Rule 5 counterexample (missing other input on `v₁`, `main.tex:331`)**:
if `v₁` has no in-neighbor other than `w`, deleting `(w, v₁)` turns `v₁` into a free input of
cost `0` and drops the optimal acyclic cost from `10` to `1`. -/
theorem rule5_counterexample_no_other_input :
    ∃ (G : WeightedCircuit (Fin 5)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      (∀ v ∈ ({2, 3} : Set (Fin 5)),
        G.graph.Adj 0 v ∧ G.graph.Adj v 4 ∧ G.gate v = .or ∧ v ∉ G.outputs ∧
        ∀ z, G.graph.Adj v z → z = 4) ∧
      G.gate 4 = .and ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = 10) ∧
      (∃ α', (G.factorCircuit 0 4 {2, 3} .and).IsOptimalAcyclicEval α' ∧
        (G.factorCircuit 0 4 {2, 3} .and).evalCost α' = 1) := by
  let G : WeightedCircuit (Fin 5) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨
        (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4)⟩
      outputs := {4}
      gate := ![.or, .or, .or, .or, .and]
      cost := ![10, 1, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hnin4 : ¬ G.IsInput 4 := fun h ↦ (isInput_iff G).mp h 2 (by simp [G])
  have hG_acyc : ∀ α : Fin 5 → Bool, G.IsAcyclicEval α := by
    intro α; rw [isAcyclicEval_iff]
    have hstep : ∀ {a b : Fin 5}, G.inducedEdge α a b → a.val < b.val := by
      intro a b h1
      have hadj := ((inducedEdge_iff G α).mp h1).2.2
      fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
    have htr : ∀ {a b : Fin 5}, Relation.TransGen (G.inducedEdge α) a b → a.val < b.val := by
      intro a b h
      induction h with
      | single h1 => exact hstep h1
      | tail _ h1 ih => exact ih.trans (hstep h1)
    intro u hu; exact lt_irrefl _ (htr hu)
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3
      · exact absurd hu hnin4,
    fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G],
          fun z hz ↦ by fin_cases z <;> simp [G] at hz; rfl⟩
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G],
          fun z hz ↦ by fin_cases z <;> simp [G] at hz; rfl⟩,
    rfl, ?_, ?_⟩
  · let α : Fin 5 → Bool := ![true, false, true, true, true]
    have hcost_eq : ∀ β : Fin 5 → Bool, G.evalCost β =
        (if β 0 = true then (10 : ℝ) else 0) + (if β 1 = true then 1 else 0) := by
      intro β; classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_five]
      simp [hin0, hin1, hnin2, hnin3, hnin4, G]
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun hu ↦ by
          fin_cases u
          · exact absurd hin0 hu
          · exact absurd hin1 hu
          · exact ⟨fun _ ↦ ⟨0, Or.inl ⟨rfl, rfl⟩, rfl⟩, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩, fun _ ↦ rfl⟩
          · exact ⟨fun _ w hw ↦ by fin_cases w <;> simp [G] at hw <;> rfl, fun _ ↦ rfl⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 4 from hu]; rfl⟩,
       hG_acyc α, fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq]; simp [α]⟩
    have hβ4 : β 4 = true := (satisfies_iff G β).mp hβsat.satisfies 4 rfl
    have hβ2 : β 2 = true := (hβsat.valid.and_iff hnin4 rfl).mp hβ4 2 (by simp [G])
    have hβ0 : β 0 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin2 rfl).mp hβ2
      fin_cases w <;> simp [G] at hw; exact hβw
    rw [hcost_eq, hcost_eq]; simp [α, hβ0]; cases β 1 <;> norm_num
  · let G' := G.factorCircuit 0 4 {2, 3} .and
    have hin_inl0 : G'.IsInput (.inl 0) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hin_inl1 : G'.IsInput (.inl 1) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hin_inl2 : G'.IsInput (.inl 2) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hnin_inl3 : ¬ G'.IsInput (.inl 3) := fun h ↦
      (isInput_iff G').mp h (.inl 1) ((factorCircuit_adj_inl_inl ..).mpr (by simp [G]))
    have hnin_inl4 : ¬ G'.IsInput (.inl 4) := fun h ↦
      (isInput_iff G').mp h (.inr true) ((factorCircuit_adj_inr_inl ..).mpr rfl)
    have hnin_a : ¬ G'.IsInput (.inr false) := fun h ↦
      (isInput_iff G').mp h (.inl 2) ((factorCircuit_adj_inl_inr ..).mpr (Or.inl rfl))
    have hnin_b : ¬ G'.IsInput (.inr true) := fun h ↦
      (isInput_iff G').mp h (.inl 0) ((factorCircuit_adj_inl_inr ..).mpr rfl)
    have hG'_acyc : ∀ β' : Fin 5 ⊕ Bool → Bool, G'.IsAcyclicEval β' := by
      intro β'; rw [isAcyclicEval_iff]
      let rank : Fin 5 ⊕ Bool → ℕ := fun z ↦
        match z with
        | .inl x => if x.val < 4 then x.val else 6
        | .inr false => 4
        | .inr true => 5
      have hstep : ∀ {a b : Fin 5 ⊕ Bool}, G'.inducedEdge β' a b → rank a < rank b := by
        intro a b h1
        have hadj := ((inducedEdge_iff G' β').mp h1).2.2
        rcases a with a | ba <;> rcases b with b | bb
        · rw [factorCircuit_adj_inl_inl] at hadj
          fin_cases a <;> fin_cases b <;> simp [G] at hadj; decide
        · rw [factorCircuit_adj_inl_inr] at hadj
          fin_cases a <;> cases bb <;> simp at hadj <;> decide
        · rw [factorCircuit_adj_inr_inl] at hadj
          cases ba <;> fin_cases b <;> simp at hadj; decide
        · rw [factorCircuit_adj_inr_inr] at hadj
          cases ba <;> cases bb <;> simp at hadj; decide
      have htr : ∀ {a b : Fin 5 ⊕ Bool},
          Relation.TransGen (G'.inducedEdge β') a b → rank a < rank b := by
        intro a b h
        induction h with
        | single h1 => exact hstep h1
        | tail _ h1 ih => exact ih.trans (hstep h1)
      intro u hu; exact lt_irrefl _ (htr hu)
    let α' : Fin 5 ⊕ Bool → Bool := Sum.elim ![false, true, true, true, true] (fun _ ↦ true)
    have hcost_eq' : ∀ β' : Fin 5 ⊕ Bool → Bool, G'.evalCost β' =
        (if β' (.inl 0) = true then (10 : ℝ) else 0) +
        (if β' (.inl 1) = true then 1 else 0) := by
      intro β'; classical
      rw [evalCost_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_five, Fintype.sum_bool]
      simp [hin_inl0, hin_inl1, hin_inl2, hnin_inl3, hnin_inl4, hnin_a, hnin_b,
        G', factorCircuit_cost_inl, G]
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun hu ↦ by
          rcases u with u | b
          · rw [factorCircuit_gate_inl]
            fin_cases u
            · exact absurd hin_inl0 hu
            · exact absurd hin_inl1 hu
            · exact absurd hin_inl2 hu
            · exact ⟨fun _ ↦ ⟨.inl 1, (factorCircuit_adj_inl_inl ..).mpr (by simp [G]), rfl⟩,
                fun _ ↦ rfl⟩
            · exact ⟨fun _ w hw ↦ by
                rcases w with w | b
                · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw
                · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw; rfl, fun _ ↦ rfl⟩
          · rw [factorCircuit_gate_inr]
            cases b with
            | false =>
              exact ⟨fun _ w hw ↦ (by
                rcases w with w | b
                · rw [factorCircuit_adj_inl_inr] at hw; fin_cases w <;> simp at hw <;> rfl
                · rw [factorCircuit_adj_inr_inr] at hw; cases hw.2), fun _ ↦ rfl⟩
            | true =>
              exact ⟨fun _ ↦ ⟨.inr false, (factorCircuit_adj_inr_inr ..).mpr ⟨rfl, rfl⟩, rfl⟩,
                fun _ ↦ rfl⟩,
         (satisfies_iff G' α').mpr fun z hz ↦ by
           rw [factorCircuit_outputs] at hz
           rcases hz with ⟨x, hx, rfl⟩; rw [show x = 4 from hx]; rfl⟩,
       hG'_acyc α', fun β' hβ'sat _ ↦ ?_⟩, by rw [hcost_eq']; simp [α']⟩
    have hβ'4 : β' (.inl 4) = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies (.inl 4)
        ((factorCircuit_outputs ..).mpr ⟨4, rfl, rfl⟩)
    have hβ'b : β' (.inr true) = true :=
      (hβ'sat.valid.and_iff hnin_inl4 (factorCircuit_gate_inl ..)).mp hβ'4
        (.inr true) ((factorCircuit_adj_inr_inl ..).mpr rfl)
    have hor : β' (.inl 0) = true ∨ β' (.inl 1) = true := by
      obtain ⟨w, hw, hβ'w⟩ :=
        (hβ'sat.valid.or_iff hnin_b (factorCircuit_gate_inr ..)).mp hβ'b
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inr] at hw
        have hw0 : w = 0 := hw; exact Or.inl (hw0 ▸ hβ'w)
      · rw [factorCircuit_adj_inr_inr] at hw
        cases b with
        | true => cases hw.1
        | false =>
          have hβ'3 : β' (.inl 3) = true :=
            (hβ'sat.valid.and_iff hnin_a (factorCircuit_gate_inr ..)).mp hβ'w
              (.inl 3) ((factorCircuit_adj_inl_inr ..).mpr (Or.inr rfl))
          obtain ⟨z, hz, hβ'z⟩ :=
            (hβ'sat.valid.or_iff hnin_inl3 (factorCircuit_gate_inl ..)).mp hβ'3
          rcases z with z | bz
          · rw [factorCircuit_adj_inl_inl] at hz; fin_cases z <;> simp [G] at hz; exact Or.inr hβ'z
          · rw [factorCircuit_adj_inr_inl] at hz; cases bz <;> simp at hz
    rw [hcost_eq', hcost_eq']; simp only [α', Sum.elim_inl, Matrix.cons_val, Bool.false_eq_true,
      ↓reduceIte, zero_add]
    rcases hor with h0 | h1
    · rw [h0]; cases β' (.inl 1) <;> norm_num
    · rw [h1]; cases β' (.inl 0) <;> norm_num

/-- **Proposition 4.1, Rule 5 counterexample (cyclic feedback in primary AND-over-OR factoring,
`main.tex:331`)**: on a 6-vertex strictly positive-cost cyclic circuit satisfying **every** local
hypothesis of `rule5_primary_factor_equiv` (`S = {3, 4}`, `w = 0`, `u = 5`, `S.Nonempty`,
`w, u ∉ S`, `v ∈ S → v ∉ G.outputs`, sole out-neighbor `u`, and an additional in-neighbor distinct
from `w`), `G` has **no** acyclic satisfying evaluation, whereas `G.factorCircuit 0 5 {3, 4} .and`
admits a valid acyclic satisfying evaluation because setting `a = false` breaks the cycle
`u → x₁ → v₁ → a → b → u`. -/
theorem rule5_counterexample_cyclic_feedback :
    ∃ (G : WeightedCircuit (Fin 6)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      ({3, 4} : Set (Fin 6)).Nonempty ∧
      (0 : Fin 6) ∉ ({3, 4} : Set (Fin 6)) ∧ (5 : Fin 6) ∉ ({3, 4} : Set (Fin 6)) ∧
      (∀ v ∈ ({3, 4} : Set (Fin 6)),
        G.graph.Adj 0 v ∧ G.graph.Adj v 5 ∧ G.gate v = .or ∧ v ∉ G.outputs ∧
        (∀ z, G.graph.Adj v z → z = 5) ∧ (∃ x, x ≠ 0 ∧ G.graph.Adj x v)) ∧
      G.gate 5 = .and ∧
      (∀ α, ¬ (G.IsSatisfyingEval α ∧ G.IsAcyclicEval α)) ∧
      (∃ α', (G.factorCircuit 0 5 {3, 4} .and).IsSatisfyingEval α' ∧
        (G.factorCircuit 0 5 {3, 4} .and).IsAcyclicEval α') := by
  let G : WeightedCircuit (Fin 6) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) ∨
        (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 2)⟩
      outputs := {5}
      gate := ![.or, .or, .and, .or, .or, .and]
      cost := ![1, 1, 0, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 5 (by simp [G])
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin4 : ¬ G.IsInput 4 := fun h ↦ (isInput_iff G).mp h 0 (by simp [G])
  have hnin5 : ¬ G.IsInput 5 := fun h ↦ (isInput_iff G).mp h 3 (by simp [G])
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3
      · exact absurd hu hnin4
      · exact absurd hu hnin5,
    ⟨3, Or.inl rfl⟩, by decide, by decide, fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G],
          fun z hz ↦ by fin_cases z <;> simp [G] at hz; rfl, ⟨2, by decide, by simp [G]⟩⟩
      · exact ⟨by simp [G], by simp [G], rfl, by simp [G],
          fun z hz ↦ by fin_cases z <;> simp [G] at hz; rfl, ⟨1, by decide, by simp [G]⟩⟩,
    rfl, ?_, ?_⟩
  · rintro α ⟨hsat, hacyc⟩
    have hα5 : α 5 = true := (satisfies_iff G α).mp hsat.satisfies 5 rfl
    have hα2 : α 2 = true := (hsat.valid.and_iff hnin2 rfl).mpr fun w hw ↦ by
      fin_cases w <;> simp [G] at hw; exact hα5
    have hα3 : α 3 = true := (hsat.valid.or_iff hnin3 rfl).mpr ⟨2, by simp [G], hα2⟩
    have hcyc : Relation.TransGen (G.inducedEdge α) 5 5 :=
      Relation.TransGen.head ((inducedEdge_iff G α).mpr ⟨hα5, hα2, by simp [G]⟩)
        (Relation.TransGen.head ((inducedEdge_iff G α).mpr ⟨hα2, hα3, by simp [G]⟩)
          (Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hα3, hα5, by simp [G]⟩)))
    exact (isAcyclicEval_iff G α).mp hacyc 5 hcyc
  · let G' := G.factorCircuit 0 5 {3, 4} .and
    let α' : Fin 6 ⊕ Bool → Bool :=
      Sum.elim ![true, false, true, true, false, true] (fun b ↦ b)
    have hin_inl0 : G'.IsInput (.inl 0) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    have hin_inl1 : G'.IsInput (.inl 1) := (isInput_iff G').mpr fun w h ↦ by
      rcases w with w | b
      · rw [factorCircuit_adj_inl_inl] at h; fin_cases w <;> simp [G] at h
      · rw [factorCircuit_adj_inr_inl] at h; cases b <;> simp at h
    refine ⟨α', (isSatisfyingEval_iff G' α').mpr
      ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun hu ↦ by
        rcases u with u | b
        · rw [factorCircuit_gate_inl]
          fin_cases u
          · exact absurd hin_inl0 hu
          · exact absurd hin_inl1 hu
          · exact ⟨fun _ w hw ↦ by
              rcases w with w | b
              · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw; rfl
              · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨.inl 2, (factorCircuit_adj_inl_inl ..).mpr (by simp [G]), rfl⟩,
              fun _ ↦ rfl⟩
          · change false = true ↔ ∃ v, G'.graph.Adj v (.inl 4) ∧ α' v = true
            simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            rintro (w | b) hw
            · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw; decide
            · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw
          · exact ⟨fun _ w hw ↦ by
              rcases w with w | b
              · rw [factorCircuit_adj_inl_inl] at hw; fin_cases w <;> simp [G] at hw
              · rw [factorCircuit_adj_inr_inl] at hw; cases b <;> simp at hw; rfl, fun _ ↦ rfl⟩
        · rw [factorCircuit_gate_inr]
          cases b with
          | false =>
            simp only [α', Sum.elim_inr, Bool.false_eq_true, false_iff, not_forall]
            exact ⟨.inl 4, (factorCircuit_adj_inl_inr ..).mpr (Or.inr rfl), by decide⟩
          | true =>
            exact ⟨fun _ ↦ ⟨.inl 0, (factorCircuit_adj_inl_inr ..).mpr rfl, rfl⟩, fun _ ↦ rfl⟩,
       (satisfies_iff G' α').mpr fun z hz ↦ by
         rw [factorCircuit_outputs] at hz
         rcases hz with ⟨x, hx, rfl⟩; rw [show x = 5 from hx]; rfl⟩, ?_⟩
    rw [isAcyclicEval_iff]
    let rank : Fin 6 ⊕ Bool → ℕ := fun z ↦
      match z with
      | .inl 0 => 0
      | .inr true => 1
      | .inl 5 => 2
      | .inl 2 => 3
      | .inl 3 => 4
      | _ => 5
    have hstep : ∀ {a b : Fin 6 ⊕ Bool}, G'.inducedEdge α' a b → rank a < rank b := by
      intro a b h1
      have h1' := (inducedEdge_iff G' α').mp h1
      rcases a with a | ba <;> rcases b with b | bb
      · rw [factorCircuit_adj_inl_inl] at h1'
        fin_cases a <;> fin_cases b <;> simp [G, α'] at h1' <;> decide
      · rw [factorCircuit_adj_inl_inr] at h1'
        fin_cases a <;> cases bb <;> simp [α'] at h1'; decide
      · rw [factorCircuit_adj_inr_inl] at h1'
        cases ba <;> fin_cases b <;> simp [α'] at h1'; decide
      · rw [factorCircuit_adj_inr_inr] at h1'
        cases ba <;> cases bb <;> simp [α'] at h1'
    have htr : ∀ {a b : Fin 6 ⊕ Bool},
        Relation.TransGen (G'.inducedEdge α') a b → rank a < rank b := by
      intro a b h
      induction h with
      | single h1 => exact hstep h1
      | tail _ h1 ih => exact ih.trans (hstep h1)
    intro u hu; exact lt_irrefl _ (htr hu)

end Papers.arxiv_2408_17042
