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

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Extraction-Specific Circuit Simplification Rules (Proposition 4.1, Rules 1, 6, 7)

This module formalizes the extraction-specific circuit simplification rules of Proposition 4.1
(`main.tex:323, 333-335, 341, 355-356, 362`) of "E-Graphs as Circuits, and Optimal Extraction via
Treewidth" (`arXiv:2408.17042`):

* Rule 1: Remove unreachable vertices (`inducedSubcircuit`, `deleteVertex`, `reachOutputs`,
  `rule1_removeSink_sound`, `rule1_removeUnreachable_sound`).
* Rule 6: Remove lone OR loops (`rule6_eval_false_of_acyclic`,
  `rule6_deleteWithDedicatedInput_sound`).
* Rule 7: Collect variables feeding the same AND gates (`collectVariables`,
  `rule7_collectVariables_minimal_equiv`, `rule7_collectVariables_optimal_sound`).

Counterexamples to the unguarded literal statements in `main.tex:323, 333, 335` are formalized in
`Papers.arxiv_2408_17042.Counterexamples`.

## Main definitions

* `Papers.arxiv_2408_17042.WeightedCircuit.inducedSubcircuit`, `deleteVertex`, `reachOutputs`
* `Papers.arxiv_2408_17042.WeightedCircuit.liftSinkEval`, `liftRule6Eval`
* `Papers.arxiv_2408_17042.WeightedCircuit.collectVariables`, `liftCollectVariables`

## Main results

* `Papers.arxiv_2408_17042.WeightedCircuit.rule1_removeSink_sound`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule1_removeUnreachable_sound`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule6_eval_false_of_acyclic`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule6_deleteWithDedicatedInput_sound`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule7_collectVariables_minimal_equiv`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule7_collectVariables_optimal_sound`
-/

public section

namespace Papers.arxiv_2408_17042

namespace WeightedCircuit

variable {V : Type*}

/-- The induced subcircuit of `G` on a subset `R ⊆ V`. -/
def inducedSubcircuit (G : WeightedCircuit V) (R : Set V) : WeightedCircuit {x : V // x ∈ R} where
  graph := ⟨fun x y ↦ G.graph.Adj x.1 y.1⟩
  outputs := {x | x.1 ∈ G.outputs}
  gate := fun x ↦ G.gate x.1
  cost := fun x ↦ G.cost x.1

theorem inducedSubcircuit_adj (G : WeightedCircuit V) (R : Set V) (x y : {z : V // z ∈ R}) :
    (G.inducedSubcircuit R).graph.Adj x y ↔ G.graph.Adj x.1 y.1 := by rfl

theorem inducedSubcircuit_outputs (G : WeightedCircuit V) (R : Set V) (x : {z : V // z ∈ R}) :
    x ∈ (G.inducedSubcircuit R).outputs ↔ x.1 ∈ G.outputs := by rfl

theorem inducedSubcircuit_gate (G : WeightedCircuit V) (R : Set V) (x : {z : V // z ∈ R}) :
    (G.inducedSubcircuit R).gate x = G.gate x.1 := by cases G; rfl

theorem inducedSubcircuit_cost (G : WeightedCircuit V) (R : Set V) (x : {z : V // z ∈ R}) :
    (G.inducedSubcircuit R).cost x = G.cost x.1 := by cases G; rfl

/-- The circuit obtained from `G` by deleting a single vertex `u`. -/
def deleteVertex (G : WeightedCircuit V) (u : V) : WeightedCircuit {x : V // x ≠ u} :=
  G.inducedSubcircuit {x : V | x ≠ u}

theorem deleteVertex_adj (G : WeightedCircuit V) (u : V) (x y : {z : V // z ≠ u}) :
    (G.deleteVertex u).graph.Adj x y ↔ G.graph.Adj x.1 y.1 := by rfl

theorem deleteVertex_outputs (G : WeightedCircuit V) (u : V) (x : {z : V // z ≠ u}) :
    x ∈ (G.deleteVertex u).outputs ↔ x.1 ∈ G.outputs := by rfl

theorem deleteVertex_gate (G : WeightedCircuit V) (u : V) (x : {z : V // z ≠ u}) :
    (G.deleteVertex u).gate x = G.gate x.1 := by cases G; rfl

theorem deleteVertex_cost (G : WeightedCircuit V) (u : V) (x : {z : V // z ≠ u}) :
    (G.deleteVertex u).cost x = G.cost x.1 := by cases G; rfl

/-- The set of vertices that can reach at least one output vertex in `G`. -/
def reachOutputs (G : WeightedCircuit V) : Set V :=
  {x : V | ∃ y ∈ G.outputs, Relation.ReflTransGen G.graph.Adj x y}

theorem mem_reachOutputs_iff (G : WeightedCircuit V) {x : V} :
    x ∈ G.reachOutputs ↔ ∃ y ∈ G.outputs, Relation.ReflTransGen G.graph.Adj x y := by rfl

private theorem sum_subtype_eq_sum_filter [Fintype V] (P : V → Prop) [DecidablePred P]
    [Fintype {v : V // P v}] (f : V → ℝ) :
    (∑ x : {v : V // P v}, f x.1) = ∑ v : V, if P v then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem transGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h using Relation.TransGen.head_induction_on with
  | single h1 => exact Or.inl h1
  | head h1 hrest _ => exact Or.inr ⟨_, h1, hrest⟩

private theorem transGen_inducedEdge_map {V₁ V₂ : Type*} {G₁ : WeightedCircuit V₁}
    {G₂ : WeightedCircuit V₂} {α₁ : V₁ → Bool} {α₂ : V₂ → Bool}
    (f : V₁ → V₂)
    (hf : ∀ x y, G₁.inducedEdge α₁ x y → Relation.TransGen (G₂.inducedEdge α₂) (f x) (f y))
    {x y : V₁} (h : Relation.TransGen (G₁.inducedEdge α₁) x y) :
    Relation.TransGen (G₂.inducedEdge α₂) (f x) (f y) := by
  induction h with
  | single h1 => exact hf _ _ h1
  | tail _ h1 ih => exact ih.trans (hf _ _ h1)

/-! ### Rule 1: Remove unreachable vertices (`main.tex:323`) -/

/-- Lift an evaluation `α'` of `G.deleteVertex u` back to `G` at a sink `u` by setting `u` to
`false` if `u` is an input, and evaluating its gate otherwise. -/
noncomputable def liftSinkEval (G : WeightedCircuit V) (u : V)
    (α' : {x : V // x ≠ u} → Bool) : V → Bool := by
  classical
  exact fun x ↦
    if hx : x = u then
      if G.IsInput u then false
      else match G.gate u with
        | .and => decide (∀ w : {y : V // y ≠ u}, G.graph.Adj w.1 u → α' w = true)
        | .or => decide (∃ w : {y : V // y ≠ u}, G.graph.Adj w.1 u ∧ α' w = true)
    else α' ⟨x, hx⟩

/-- **Proposition 4.1, Rule 1 (single-sink form, `main.tex:323`)**: deleting a non-output vertex `u`
with out-degree `0` (and nonnegative cost if `u` is an input) preserves the optimal acyclic
evaluation cost, and every optimal acyclic evaluation of `G.deleteVertex u` lifts to one of `G`
via `liftSinkEval`. -/
theorem rule1_removeSink_sound [Fintype V] [DecidableEq V] (G : WeightedCircuit V) {u : V}
    (hu_out : u ∉ G.outputs) (hu_sink : ∀ w, ¬ G.graph.Adj u w)
    (hu_cost : G.IsInput u → 0 ≤ G.cost u) :
    let G' := G.deleteVertex u
    (∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {x : V // x ≠ u} → Bool := fun x ↦ α x.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' ≤ G.evalCost α) ∧
    (∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      let α := G.liftSinkEval u α'
      G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α = G'.evalCost α') ∧
    (∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (G.liftSinkEval u α') ∧
      G.evalCost (G.liftSinkEval u α') = G'.evalCost α') ∧
    (∀ c : ℝ, (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) ↔
      (∃ α', G'.IsOptimalAcyclicEval α' ∧ G'.evalCost α' = c)) := by
  classical
  intro G'
  have hin_iff : ∀ x : {y : V // y ≠ u}, G'.IsInput x ↔ G.IsInput x.1 := by
    intro x
    simp only [isInput_iff, G', deleteVertex, inducedSubcircuit]
    constructor
    · intro h w hwx
      have hwu : w ≠ u := fun heq ↦ hu_sink x.1 (heq ▸ hwx)
      exact h ⟨w, hwu⟩ hwx
    · intro h w hwx
      exact h w.1 hwx
  have hfwd : ∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {x : V // x ≠ u} → Bool := fun x ↦ α x.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' ≤ G.evalCost α := by
    intro α hsat hacyc α'
    have hval' : G'.IsValidEval α' := by
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx
      have hxG : ¬ G.IsInput x.1 := fun hi ↦ hx ((hin_iff x).mpr hi)
      have hvx := (isValidAt_iff G α x.1).mp ((isValidEval_iff G α).mp hsat.valid x.1) hxG
      simp only [G', deleteVertex, inducedSubcircuit, α'] at hvx ⊢
      cases hg : G.gate x.1 with
      | and =>
        rw [hg] at hvx
        rw [hvx]
        constructor
        · intro hall w hwx; exact hall w.1 hwx
        · intro hall w hwx
          have hwu : w ≠ u := fun heq ↦ hu_sink x.1 (heq ▸ hwx)
          exact hall ⟨w, hwu⟩ hwx
      | or =>
        rw [hg] at hvx
        rw [hvx]
        constructor
        · rintro ⟨w, hwx, hαw⟩
          have hwu : w ≠ u := fun heq ↦ hu_sink x.1 (heq ▸ hwx)
          exact ⟨⟨w, hwu⟩, hwx, hαw⟩
        · rintro ⟨w, hwx, hαw⟩; exact ⟨w.1, hwx, hαw⟩
    have hsat' : G'.Satisfies α' := by
      rw [satisfies_iff]
      intro x hx
      exact (satisfies_iff G α).mp hsat.satisfies x.1 hx
    have hacyc' : G'.IsAcyclicEval α' := by
      rw [isAcyclicEval_iff] at hacyc ⊢
      intro x hx
      exact hacyc x.1 (transGen_inducedEdge_map Subtype.val
        (fun _ _ h ↦ Relation.TransGen.single ((inducedEdge_iff G α).mpr
          ((inducedEdge_iff G' α').mp h))) hx)
    have hcost' : G'.evalCost α' ≤ G.evalCost α := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      have h1 : (∑ x : {y : V // y ≠ u}, if G'.IsInput x ∧ α' x = true then G'.cost x else 0) =
          ∑ x : V, if x ≠ u then if G.IsInput x ∧ α x = true then G.cost x else 0 else 0 :=
        (Finset.sum_congr rfl fun x _ ↦ by rw [hin_iff x]; rfl).trans
          (sum_subtype_eq_sum_filter (fun y : V ↦ y ≠ u)
            (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0))
      rw [h1]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x = u
      · subst hx
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs with h
        · exact hu_cost h.1
        · exact le_rfl
      · simp [hx]
    exact ⟨(isSatisfyingEval_iff G' α').mpr ⟨hval', hsat'⟩, hacyc', hcost'⟩
  have hbwd : ∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      let α := G.liftSinkEval u α'
      G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α = G'.evalCost α' := by
    intro α' hsat' hacyc' α
    have hα_ne : ∀ (x : V) (hx : x ≠ u), α x = α' ⟨x, hx⟩ := by
      intro x hx; simp [α, liftSinkEval, hx]
    have hval : G.IsValidEval α := by
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx
      by_cases hxu : x = u
      · subst hxu
        have hαu : α x = match G.gate x with
            | .and => decide (∀ w : {y : V // y ≠ x}, G.graph.Adj w.1 x → α' w = true)
            | .or => decide (∃ w : {y : V // y ≠ x}, G.graph.Adj w.1 x ∧ α' w = true) := by
          simp [α, liftSinkEval, hx]
        rw [hαu]
        cases hg : G.gate x with
        | and =>
          simp only [decide_eq_true_eq]
          constructor
          · intro hall w hwx
            have hwu : w ≠ x := fun heq ↦ hu_sink x (heq ▸ hwx)
            rw [hα_ne w hwu]; exact hall ⟨w, hwu⟩ hwx
          · intro hall w hwx
            rw [← hα_ne w.1 w.2]; exact hall w.1 hwx
        | or =>
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨w, hwx, hw⟩
            exact ⟨w.1, hwx, by rw [hα_ne w.1 w.2]; exact hw⟩
          · rintro ⟨w, hwx, hw⟩
            have hwu : w ≠ x := fun heq ↦ hu_sink x (heq ▸ hwx)
            exact ⟨⟨w, hwu⟩, hwx, by rwa [← hα_ne w hwu]⟩
      · have hx' : ¬ G'.IsInput ⟨x, hxu⟩ := fun hi ↦ hx ((hin_iff ⟨x, hxu⟩).mp hi)
        have hvx := (isValidAt_iff G' α' ⟨x, hxu⟩).mp
          ((isValidEval_iff G' α').mp hsat'.valid ⟨x, hxu⟩) hx'
        rw [hα_ne x hxu]
        simp only [G', deleteVertex, inducedSubcircuit] at hvx
        cases hg : G.gate x with
        | and =>
          rw [hg] at hvx
          rw [hvx]
          constructor
          · intro hall w hwx
            have hwu : w ≠ u := fun heq ↦ hu_sink x (heq ▸ hwx)
            rw [hα_ne w hwu]; exact hall ⟨w, hwu⟩ hwx
          · intro hall w hwx
            rw [← hα_ne w.1 w.2]; exact hall w.1 hwx
        | or =>
          rw [hg] at hvx
          rw [hvx]
          constructor
          · rintro ⟨w, hwx, hw⟩
            exact ⟨w.1, hwx, by rw [hα_ne w.1 w.2]; exact hw⟩
          · rintro ⟨w, hwx, hw⟩
            have hwu : w ≠ u := fun heq ↦ hu_sink x (heq ▸ hwx)
            exact ⟨⟨w, hwu⟩, hwx, by rwa [← hα_ne w hwu]⟩
    have hsat : G.Satisfies α := by
      rw [satisfies_iff]
      intro x hx
      have hxu : x ≠ u := fun heq ↦ hu_out (heq ▸ hx)
      rw [hα_ne x hxu]
      exact (satisfies_iff G' α').mp hsat'.satisfies ⟨x, hxu⟩ hx
    have hacyc : G.IsAcyclicEval α := by
      rw [isAcyclicEval_iff] at hacyc' ⊢
      have hne_of_tg : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b → a ≠ u := by
        intro a b h
        rcases transGen_cases_head h with h1 | ⟨c, h1, _⟩
        · exact fun heq ↦ hu_sink b (heq ▸ ((inducedEdge_iff G α).mp h1).2.2)
        · exact fun heq ↦ hu_sink c (heq ▸ ((inducedEdge_iff G α).mp h1).2.2)
      intro x hx
      have hxu : x ≠ u := hne_of_tg hx
      have hlift : ∀ {a b}, (ha : a ≠ u) → (hb : b ≠ u) →
          Relation.TransGen (G.inducedEdge α) a b →
          Relation.TransGen (G'.inducedEdge α') ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb h
        induction h with
        | @single b' h1 =>
          have h1' := (inducedEdge_iff G α).mp h1
          exact Relation.TransGen.single ((inducedEdge_iff G' α').mpr
            ⟨by rw [← hα_ne a ha]; exact h1'.1, by rw [← hα_ne b' hb]; exact h1'.2.1, h1'.2.2⟩)
        | @tail c d hprev h1 ih =>
          have h1' := (inducedEdge_iff G α).mp h1
          have hc : c ≠ u := fun heq ↦ hu_sink d (heq ▸ h1'.2.2)
          exact (ih hc).tail ((inducedEdge_iff G' α').mpr
            ⟨by rw [← hα_ne c hc]; exact h1'.1, by rw [← hα_ne d hb]; exact h1'.2.1, h1'.2.2⟩)
      exact hacyc' ⟨x, hxu⟩ (hlift hxu hxu hx)
    have hcost : G.evalCost α = G'.evalCost α' := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        ((sum_subtype_eq_sum_filter (fun y : V ↦ y ≠ u)
          (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0)).symm.trans
          (Finset.sum_congr rfl fun x _ ↦ ?_))
      · by_cases hx : x = u
        · subst hx
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hin : G.IsInput x
          · simp [α, liftSinkEval, hin]
          · simp [hin]
        · simp [hx]
      · rw [hin_iff x, hα_ne x.1 x.2]; rfl
    exact ⟨(isSatisfyingEval_iff G α).mpr ⟨hval, hsat⟩, hacyc, hcost⟩
  have hopt_lift : ∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (G.liftSinkEval u α') ∧
      G.evalCost (G.liftSinkEval u α') = G'.evalCost α' := by
    intro α' hopt'
    obtain ⟨hsat', hacyc', hmin'⟩ := (isOptimalAcyclicEval_iff G' α').mp hopt'
    obtain ⟨hsat, hacyc, hcost⟩ := hbwd α' hsat' hacyc'
    refine ⟨(isOptimalAcyclicEval_iff G _).mpr ⟨hsat, hacyc, fun β hβsat hβacyc ↦ ?_⟩, hcost⟩
    obtain ⟨hβsat', hβacyc', hβcost⟩ := hfwd β hβsat hβacyc
    rw [hcost]
    exact (hmin' _ hβsat' hβacyc').trans hβcost
  refine ⟨hfwd, hbwd, hopt_lift, fun c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨α, hopt, rfl⟩
    obtain ⟨hsat, hacyc, hmin⟩ := (isOptimalAcyclicEval_iff G α).mp hopt
    obtain ⟨hsat', hacyc', hle'⟩ := hfwd α hsat hacyc
    have hge' : G.evalCost α ≤ G'.evalCost (fun x ↦ α x.1) := by
      obtain ⟨hβsat, hβacyc, hβcost⟩ := hbwd (fun x ↦ α x.1) hsat' hacyc'
      rw [← hβcost]
      exact hmin _ hβsat hβacyc
    have heq : G'.evalCost (fun x ↦ α x.1) = G.evalCost α := le_antisymm hle' hge'
    refine ⟨fun x ↦ α x.1,
      (isOptimalAcyclicEval_iff G' _).mpr ⟨hsat', hacyc', fun β' hβ'sat hβ'acyc ↦ ?_⟩, heq⟩
    obtain ⟨hβsat, hβacyc, hβcost⟩ := hbwd β' hβ'sat hβ'acyc
    rw [heq, ← hβcost]
    exact hmin _ hβsat hβacyc
  · rintro ⟨α', hopt', rfl⟩
    obtain ⟨hopt, hcost⟩ := hopt_lift α' hopt'
    exact ⟨G.liftSinkEval u α', hopt, hcost⟩

/-- **Proposition 4.1, Rule 1 (global unreachable-set form, `main.tex:323`)**: deleting all
vertices outside `G.reachOutputs` preserves optimal acyclic evaluations whenever the induced
subgraph on `V \ G.reachOutputs` is acyclic and unreachable inputs have nonnegative cost. -/
theorem rule1_removeUnreachable_sound [Fintype V] (G : WeightedCircuit V)
    [Fintype {x : V // x ∈ G.reachOutputs}]
    (hacyc_unreach : Relation.Acyclic fun x y ↦
      x ∉ G.reachOutputs ∧ y ∉ G.reachOutputs ∧ G.graph.Adj x y)
    (hcost_unreach : ∀ u, u ∉ G.reachOutputs → G.IsInput u → 0 ≤ G.cost u) :
    let G' := G.inducedSubcircuit G.reachOutputs
    (∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {x : V // x ∈ G.reachOutputs} → Bool := fun x ↦ α x.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' ≤ G.evalCost α) ∧
    (∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      ∃ α : V → Bool, (∀ x : {y : V // y ∈ G.reachOutputs}, α x.1 = α' x) ∧
        G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α = G'.evalCost α') ∧
    (∀ c : ℝ, (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) ↔
      (∃ α', G'.IsOptimalAcyclicEval α' ∧ G'.evalCost α' = c)) := by
  classical
  intro G'
  have hclosed : ∀ x y, G.graph.Adj x y → y ∈ G.reachOutputs → x ∈ G.reachOutputs := by
    rintro x y hxy ⟨z, hz, hpath⟩
    exact ⟨z, hz, Relation.ReflTransGen.head hxy hpath⟩
  have hin_iff : ∀ x : {y : V // y ∈ G.reachOutputs}, G'.IsInput x ↔ G.IsInput x.1 := by
    intro x
    simp only [isInput_iff, G', inducedSubcircuit]
    exact ⟨fun h w hwx ↦ h ⟨w, hclosed w x.1 hwx x.2⟩ hwx, fun h w hwx ↦ h w.1 hwx⟩
  have hfwd : ∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {x : V // x ∈ G.reachOutputs} → Bool := fun x ↦ α x.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' ≤ G.evalCost α := by
    intro α hsat hacyc α'
    have hval' : G'.IsValidEval α' := by
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx
      have hxG : ¬ G.IsInput x.1 := fun hi ↦ hx ((hin_iff x).mpr hi)
      have hvx := (isValidAt_iff G α x.1).mp ((isValidEval_iff G α).mp hsat.valid x.1) hxG
      simp only [G', inducedSubcircuit, α'] at hvx ⊢
      cases hg : G.gate x.1 with
      | and =>
        rw [hg] at hvx
        rw [hvx]
        exact ⟨fun hall w hwx ↦ hall w.1 hwx,
          fun hall w hwx ↦ hall ⟨w, hclosed w x.1 hwx x.2⟩ hwx⟩
      | or =>
        rw [hg] at hvx
        rw [hvx]
        exact ⟨fun ⟨w, hwx, hw⟩ ↦ ⟨⟨w, hclosed w x.1 hwx x.2⟩, hwx, hw⟩,
          fun ⟨w, hwx, hw⟩ ↦ ⟨w.1, hwx, hw⟩⟩
    have hsat' : G'.Satisfies α' := by
      rw [satisfies_iff]; intro x hx; exact (satisfies_iff G α).mp hsat.satisfies x.1 hx
    have hacyc' : G'.IsAcyclicEval α' := by
      rw [isAcyclicEval_iff] at hacyc ⊢
      intro x hx
      exact hacyc x.1 (transGen_inducedEdge_map Subtype.val
        (fun _ _ h ↦ Relation.TransGen.single ((inducedEdge_iff G α).mpr
          ((inducedEdge_iff G' α').mp h))) hx)
    have hcost' : G'.evalCost α' ≤ G.evalCost α := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      have h1 : (∑ x : {y : V // y ∈ G.reachOutputs},
            if G'.IsInput x ∧ α' x = true then G'.cost x else 0) =
          ∑ x : V, if x ∈ G.reachOutputs then
            if G.IsInput x ∧ α x = true then G.cost x else 0 else 0 :=
        (Finset.sum_congr rfl fun x _ ↦ by rw [hin_iff x]; rfl).trans
          (sum_subtype_eq_sum_filter (fun y : V ↦ y ∈ G.reachOutputs)
            (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0))
      rw [h1]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ G.reachOutputs
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        split_ifs with h
        · exact hcost_unreach x hx h.1
        · exact le_rfl
    exact ⟨(isSatisfyingEval_iff G' α').mpr ⟨hval', hsat'⟩, hacyc', hcost'⟩
  have hbwd : ∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      ∃ α : V → Bool, (∀ x : {y : V // y ∈ G.reachOutputs}, α x.1 = α' x) ∧
        G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α = G'.evalCost α' := by
    intro α' hsat' hacyc'
    let rU : V → V → Prop := fun x y ↦ x ∉ G.reachOutputs ∧ y ∉ G.reachOutputs ∧ G.graph.Adj x y
    have _ : Std.Irrefl (Relation.TransGen rU) := hacyc_unreach
    have hwf : WellFounded rU :=
      Subrelation.wf (fun h ↦ Relation.TransGen.single h)
        (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen rU))
    let α : V → Bool := hwf.fix fun u rec ↦
      if hu : u ∈ G.reachOutputs then α' ⟨u, hu⟩
      else if G.IsInput u then false
      else match G.gate u with
        | .and => decide (∀ w, (hwu : G.graph.Adj w u) →
            (if hw : w ∈ G.reachOutputs then α' ⟨w, hw⟩ else rec w ⟨hw, hu, hwu⟩) = true)
        | .or => decide (∃ w, ∃ hwu : G.graph.Adj w u,
            (if hw : w ∈ G.reachOutputs then α' ⟨w, hw⟩ else rec w ⟨hw, hu, hwu⟩) = true)
    have hα_reach : ∀ x : {y : V // y ∈ G.reachOutputs}, α x.1 = α' x := by
      intro x
      dsimp only [α]
      rw [WellFounded.fix_eq]
      simp [x.2]
    have hα_unreach_in : ∀ u, u ∉ G.reachOutputs → G.IsInput u → α u = false := by
      intro u hu hin
      dsimp only [α]
      rw [WellFounded.fix_eq]
      simp [hu, hin]
    have hval : G.IsValidEval α := by
      rw [isValidEval_iff]
      intro u
      rw [isValidAt_iff]
      intro hu_in
      by_cases hu : u ∈ G.reachOutputs
      · rw [hα_reach ⟨u, hu⟩]
        have hu' : ¬ G'.IsInput ⟨u, hu⟩ := fun hi ↦ hu_in ((hin_iff ⟨u, hu⟩).mp hi)
        have hv := (isValidAt_iff G' α' ⟨u, hu⟩).mp
          ((isValidEval_iff G' α').mp hsat'.valid ⟨u, hu⟩) hu'
        simp only [G', inducedSubcircuit] at hv
        cases hg : G.gate u with
        | and =>
          rw [hg] at hv
          rw [hv]
          exact ⟨fun hall w hwu ↦ by
              rw [hα_reach ⟨w, hclosed w u hwu hu⟩]; exact hall ⟨w, hclosed w u hwu hu⟩ hwu,
            fun hall w hwu ↦ by rw [← hα_reach w]; exact hall w.1 hwu⟩
        | or =>
          rw [hg] at hv
          rw [hv]
          exact ⟨fun ⟨w, hwu, hw⟩ ↦ ⟨w.1, hwu, by rw [hα_reach w]; exact hw⟩,
            fun ⟨w, hwu, hw⟩ ↦
              ⟨⟨w, hclosed w u hwu hu⟩, hwu, by rwa [← hα_reach ⟨w, hclosed w u hwu hu⟩]⟩⟩
      · have hfix : α u = match G.gate u with
          | .and => decide (∀ w, (hwu : G.graph.Adj w u) →
              (if hw : w ∈ G.reachOutputs then α' ⟨w, hw⟩ else α w) = true)
          | .or => decide (∃ w, ∃ hwu : G.graph.Adj w u,
              (if hw : w ∈ G.reachOutputs then α' ⟨w, hw⟩ else α w) = true) := by
          change hwf.fix _ u = _
          rw [WellFounded.fix_eq]
          simp [hu, hu_in, α]
        have hstep : ∀ w, (if hw : w ∈ G.reachOutputs then α' ⟨w, hw⟩ else α w) = α w := by
          intro w
          split_ifs with hw
          · exact (hα_reach ⟨w, hw⟩).symm
          · rfl
        rw [hfix]
        cases G.gate u with
        | and => simp only [decide_eq_true_eq, hstep]
        | or => simp only [decide_eq_true_eq, hstep, exists_prop]
    have hsat : G.Satisfies α := by
      rw [satisfies_iff]
      intro u hu
      have hur : u ∈ G.reachOutputs := ⟨u, hu, Relation.ReflTransGen.refl⟩
      rw [hα_reach ⟨u, hur⟩]
      exact (satisfies_iff G' α').mp hsat'.satisfies ⟨u, hur⟩ hu
    have hacyc : G.IsAcyclicEval α := by
      rw [isAcyclicEval_iff] at hacyc' ⊢
      have hreach_back : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b →
          b ∈ G.reachOutputs → a ∈ G.reachOutputs := by
        intro a b h hb
        induction h with
        | single h1 => exact hclosed _ _ ((inducedEdge_iff G α).mp h1).2.2 hb
        | tail _ h1 ih => exact ih (hclosed _ _ ((inducedEdge_iff G α).mp h1).2.2 hb)
      intro x hx
      by_cases hxr : x ∈ G.reachOutputs
      · have hlift : ∀ {a b}, (h : Relation.TransGen (G.inducedEdge α) a b) →
            (hb : b ∈ G.reachOutputs) →
            Relation.TransGen (G'.inducedEdge α') ⟨a, hreach_back h hb⟩ ⟨b, hb⟩ := by
          intro a b h hb
          induction h with
          | @single b' h1 =>
            have h1' := (inducedEdge_iff G α).mp h1
            have ha := hclosed _ _ h1'.2.2 hb
            exact Relation.TransGen.single ((inducedEdge_iff G' α').mpr
              ⟨by rw [← hα_reach ⟨a, ha⟩]; exact h1'.1,
               by rw [← hα_reach ⟨b', hb⟩]; exact h1'.2.1, h1'.2.2⟩)
          | @tail c d hprev h1 ih =>
            have h1' := (inducedEdge_iff G α).mp h1
            have hc := hclosed _ _ h1'.2.2 hb
            exact (ih hc).tail ((inducedEdge_iff G' α').mpr
              ⟨by rw [← hα_reach ⟨c, hc⟩]; exact h1'.1,
               by rw [← hα_reach ⟨d, hb⟩]; exact h1'.2.1, h1'.2.2⟩)
        exact hacyc' ⟨x, hxr⟩ (hlift hx hxr)
      · have hnotR : ∀ z, Relation.ReflTransGen (G.inducedEdge α) x z →
            z ∉ G.reachOutputs := by
          intro z hxz hzr
          induction hxz with
          | refl => exact hxr hzr
          | tail _ h1 ih => exact ih (hclosed _ _ ((inducedEdge_iff G α).mp h1).2.2 hzr)
        have hliftU : ∀ {a b}, Relation.ReflTransGen (G.inducedEdge α) x a →
            Relation.TransGen (G.inducedEdge α) a b →
            Relation.ReflTransGen (G.inducedEdge α) b x →
            Relation.TransGen rU a b := by
          intro a b hxa hab hbx
          induction hab with
          | single h1 =>
            exact Relation.TransGen.single
              ⟨hnotR _ hxa, hnotR _ (hxa.tail h1), ((inducedEdge_iff G α).mp h1).2.2⟩
          | @tail c d hprev h1 ih =>
            have hxc := hxa.trans hprev.to_reflTransGen
            exact (ih (Relation.ReflTransGen.head h1 hbx)).tail
              ⟨hnotR _ hxc, hnotR _ (hxc.tail h1), ((inducedEdge_iff G α).mp h1).2.2⟩
        exact hacyc_unreach.irrefl x
          (hliftU Relation.ReflTransGen.refl hx Relation.ReflTransGen.refl)
    have hcost : G.evalCost α = G'.evalCost α' := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        ((sum_subtype_eq_sum_filter (fun y : V ↦ y ∈ G.reachOutputs)
          (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0)).symm.trans
          (Finset.sum_congr rfl fun x _ ↦ ?_))
      · by_cases hx : x ∈ G.reachOutputs
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          by_cases hin : G.IsInput x
          · simp [hin, hα_unreach_in x hx hin]
          · simp [hin]
      · rw [hin_iff x, hα_reach x]; rfl
    exact ⟨α, hα_reach, (isSatisfyingEval_iff G α).mpr ⟨hval, hsat⟩, hacyc, hcost⟩
  refine ⟨hfwd, hbwd, fun c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨α, hopt, rfl⟩
    obtain ⟨hsat, hacyc, hmin⟩ := (isOptimalAcyclicEval_iff G α).mp hopt
    obtain ⟨hsat', hacyc', hle'⟩ := hfwd α hsat hacyc
    obtain ⟨β, _, hβsat, hβacyc, hβcost⟩ := hbwd (fun x ↦ α x.1) hsat' hacyc'
    have heq : G'.evalCost (fun x ↦ α x.1) = G.evalCost α :=
      le_antisymm hle' (hβcost ▸ hmin β hβsat hβacyc)
    refine ⟨fun x ↦ α x.1,
      (isOptimalAcyclicEval_iff G' _).mpr ⟨hsat', hacyc', fun γ' hγ'sat hγ'acyc ↦ ?_⟩, heq⟩
    obtain ⟨γ, _, hγsat, hγacyc, hγcost⟩ := hbwd γ' hγ'sat hγ'acyc
    rw [heq, ← hγcost]
    exact hmin γ hγsat hγacyc
  · rintro ⟨α', hopt', rfl⟩
    obtain ⟨hsat', hacyc', hmin'⟩ := (isOptimalAcyclicEval_iff G' α').mp hopt'
    obtain ⟨α, _, hsat, hacyc, hcost⟩ := hbwd α' hsat' hacyc'
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr ⟨hsat, hacyc, fun β hβsat hβacyc ↦ ?_⟩, hcost⟩
    obtain ⟨hβsat', hβacyc', hβle⟩ := hfwd β hβsat hβacyc
    rw [hcost]
    exact (hmin' _ hβsat' hβacyc').trans hβle

/-! ### Rule 6: Remove lone OR loops (`main.tex:333`) -/

/-- **Proposition 4.1, Rule 6 (unconditional evaluation lemma, `main.tex:333, 355`)**: if `u` is an
OR gate, `vs 0, …, vs n` are AND gates, and `u → vs 0 → vs 1 → … → vs n → u` is a directed cycle
in `G`, then every valid acyclic evaluation `α` of `G` satisfies `α (vs (Fin.last n)) = false`. -/
theorem rule6_eval_false_of_acyclic (G : WeightedCircuit V) {n : ℕ} {u : V}
    {vs : Fin (n + 1) → V}
    (hgate_u : G.gate u = .or)
    (hgate_v : ∀ i : Fin (n + 1), G.gate (vs i) = .and)
    (hhead : G.graph.Adj u (vs 0))
    (hchain : ∀ i : Fin n, G.graph.Adj (vs i.castSucc) (vs i.succ))
    (hlast : G.graph.Adj (vs (Fin.last n)) u)
    {α : V → Bool} (hval : G.IsValidEval α) (hacyc : G.IsAcyclicEval α) :
    α (vs (Fin.last n)) = false := by
  by_contra hne
  have hlast_true : α (vs (Fin.last n)) = true := by
    cases h : α (vs (Fin.last n)) with
    | false => exact absurd h hne
    | true => rfl
  have hdown : ∀ k : ℕ, (hk : k ≤ n) →
      α (vs ⟨n - k, by omega⟩) = true ∧
      Relation.ReflTransGen (G.inducedEdge α) (vs ⟨n - k, by omega⟩) (vs (Fin.last n)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simpa [Fin.last] using hlast_true,
        by simpa [Fin.last] using Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hprev_true, hprev_path⟩ := ih (by omega)
      have hidx : (⟨n - (k + 1), by omega⟩ : Fin n).castSucc = ⟨n - (k + 1), by omega⟩ := rfl
      have hidx' : (⟨n - (k + 1), by omega⟩ : Fin n).succ = ⟨n - k, by omega⟩ := by
        ext; dsimp; omega
      have hadj : G.graph.Adj (vs ⟨n - (k + 1), by omega⟩) (vs ⟨n - k, by omega⟩) := by
        have h := hchain ⟨n - (k + 1), by omega⟩
        rwa [hidx, hidx'] at h
      have hnot_in : ¬ G.IsInput (vs ⟨n - k, by omega⟩) := fun hi ↦
        (isInput_iff G).mp hi _ hadj
      have hcur_true : α (vs ⟨n - (k + 1), by omega⟩) = true :=
        (hval.and_iff hnot_in (hgate_v _)).mp hprev_true _ hadj
      exact ⟨hcur_true, Relation.ReflTransGen.head
        ((inducedEdge_iff G α).mpr ⟨hcur_true, hprev_true, hadj⟩) hprev_path⟩
  obtain ⟨h0_true, h0_path⟩ := hdown n le_rfl
  have h0_eq : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
  rw [h0_eq] at h0_true h0_path
  have hu_true : α u = true :=
    (hval.or_iff (fun hi ↦ (isInput_iff G).mp hi _ hlast) hgate_u).mpr
      ⟨vs (Fin.last n), hlast, hlast_true⟩
  have hcyc : Relation.TransGen (G.inducedEdge α) u u :=
    Relation.TransGen.head' ((inducedEdge_iff G α).mpr ⟨hu_true, h0_true, hhead⟩)
      (h0_path.tail ((inducedEdge_iff G α).mpr ⟨hlast_true, hu_true, hlast⟩))
  exact (isAcyclicEval_iff G α).mp hacyc u hcyc

/-- Recover an evaluation of `G` from one of `G.deleteVertex vₙ` in Rule 6 by setting both `vₙ`
and its dedicated input `x` to `false`. -/
noncomputable def liftRule6Eval (vₙ x : V) (α' : {y : V // y ≠ vₙ} → Bool) : V → Bool := by
  classical
  exact fun y ↦ if hy : y = vₙ then false else if y = x then false else α' ⟨y, hy⟩

/-- **Proposition 4.1, Rule 6 (repaired deletion theorem, `main.tex:333`)**: deleting
`vₙ = vs (Fin.last n)` from a lone OR loop preserves optimal acyclic evaluations whenever
`vₙ ∉ G.outputs`, every out-neighbor of `vₙ` is an OR gate with another in-neighbor distinct from
`vₙ`, and `vₙ` has a dedicated nonnegative-cost input `x ∈ V_in \ V_out` whose sole out-neighbor is
`vₙ` (as holds automatically for every AND gate in an e-graph circuit). -/
theorem rule6_deleteWithDedicatedInput_sound [Fintype V] [DecidableEq V] (G : WeightedCircuit V)
    {n : ℕ} {u x : V} {vs : Fin (n + 1) → V}
    (hgate_u : G.gate u = .or)
    (hgate_v : ∀ i : Fin (n + 1), G.gate (vs i) = .and)
    (hhead : G.graph.Adj u (vs 0))
    (hchain : ∀ i : Fin n, G.graph.Adj (vs i.castSucc) (vs i.succ))
    (hlast : G.graph.Adj (vs (Fin.last n)) u)
    (hv_out : vs (Fin.last n) ∉ G.outputs)
    (hout_or : ∀ w, G.graph.Adj (vs (Fin.last n)) w →
      G.gate w = .or ∧ ∃ z, z ≠ vs (Fin.last n) ∧ G.graph.Adj z w)
    (hx_in : G.IsInput x) (hx_out : x ∉ G.outputs)
    (hx_adj : G.graph.Adj x (vs (Fin.last n)))
    (hx_sole : ∀ w, G.graph.Adj x w → w = vs (Fin.last n))
    (hx_cost : 0 ≤ G.cost x) :
    let vₙ := vs (Fin.last n)
    let G' := G.deleteVertex vₙ
    (∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {y : V // y ≠ vₙ} → Bool := fun y ↦ α y.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' = G.evalCost α) ∧
    (∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      let α := liftRule6Eval vₙ x α'
      G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α ≤ G'.evalCost α') ∧
    (∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (liftRule6Eval vₙ x α') ∧
      G.evalCost (liftRule6Eval vₙ x α') = G'.evalCost α') ∧
    (∀ c : ℝ, (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) ↔
      (∃ α', G'.IsOptimalAcyclicEval α' ∧ G'.evalCost α' = c)) := by
  classical
  intro vₙ G'
  have hv_not_in : ¬ G.IsInput vₙ := fun hi ↦ (isInput_iff G).mp hi x hx_adj
  have hxv_ne : x ≠ vₙ := fun heq ↦ hv_not_in (heq ▸ hx_in)
  have hin_iff : ∀ y : {z : V // z ≠ vₙ}, G'.IsInput y ↔ G.IsInput y.1 := by
    intro y
    simp only [isInput_iff, G', deleteVertex, inducedSubcircuit]
    constructor
    · intro h w hwy
      by_cases hwv : w = vₙ
      · rw [hwv] at hwy
        obtain ⟨_, z, hzv, hzy⟩ := hout_or y.1 hwy
        exact h ⟨z, hzv⟩ hzy
      · exact h ⟨w, hwv⟩ hwy
    · intro h w hwy
      exact h w.1 hwy
  have hfwd : ∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      let α' : {y : V // y ≠ vₙ} → Bool := fun y ↦ α y.1
      G'.IsSatisfyingEval α' ∧ G'.IsAcyclicEval α' ∧ G'.evalCost α' = G.evalCost α := by
    intro α hsat hacyc α'
    have hvn_false : α vₙ = false :=
      rule6_eval_false_of_acyclic G hgate_u hgate_v hhead hchain hlast hsat.valid hacyc
    have hval' : G'.IsValidEval α' := by
      rw [isValidEval_iff]
      intro y
      rw [isValidAt_iff]
      intro hy'
      have hyG : ¬ G.IsInput y.1 := fun hi ↦ hy' ((hin_iff y).mpr hi)
      have hvy := (isValidAt_iff G α y.1).mp ((isValidEval_iff G α).mp hsat.valid y.1) hyG
      simp only [G', deleteVertex, inducedSubcircuit, α'] at hvy ⊢
      cases hg : G.gate y.1 with
      | and =>
        rw [hg] at hvy
        rw [hvy]
        constructor
        · intro hall w hwy; exact hall w.1 hwy
        · intro hall w hwy
          by_cases hwv : w = vₙ
          · rw [hwv] at hwy
            have hor := (hout_or y.1 hwy).1
            rw [hg] at hor
            cases hor
          · exact hall ⟨w, hwv⟩ hwy
      | or =>
        rw [hg] at hvy
        rw [hvy]
        constructor
        · rintro ⟨w, hwy, hαw⟩
          have hwv : w ≠ vₙ := fun heq ↦ by rw [heq, hvn_false] at hαw; cases hαw
          exact ⟨⟨w, hwv⟩, hwy, hαw⟩
        · rintro ⟨w, hwy, hαw⟩; exact ⟨w.1, hwy, hαw⟩
    have hsat' : G'.Satisfies α' := by
      rw [satisfies_iff]; intro y hy; exact (satisfies_iff G α).mp hsat.satisfies y.1 hy
    have hacyc' : G'.IsAcyclicEval α' := by
      rw [isAcyclicEval_iff] at hacyc ⊢
      intro y hy
      exact hacyc y.1 (transGen_inducedEdge_map Subtype.val
        (fun _ _ h ↦ Relation.TransGen.single ((inducedEdge_iff G α).mpr
          ((inducedEdge_iff G' α').mp h))) hy)
    have hcost : G'.evalCost α' = G.evalCost α := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      refine (Finset.sum_congr rfl fun z _ ↦ by rw [hin_iff z]; rfl).trans
        ((sum_subtype_eq_sum_filter (fun z : V ↦ z ≠ vₙ)
          (fun z ↦ if G.IsInput z ∧ α z = true then G.cost z else 0)).trans
          (Finset.sum_congr rfl fun z _ ↦ ?_))
      by_cases hz : z = vₙ
      · subst hz; simp [hv_not_in]
      · simp [hz]
    exact ⟨(isSatisfyingEval_iff G' α').mpr ⟨hval', hsat'⟩, hacyc', hcost⟩
  have hbwd : ∀ α', G'.IsSatisfyingEval α' → G'.IsAcyclicEval α' →
      let α := liftRule6Eval vₙ x α'
      G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧ G.evalCost α ≤ G'.evalCost α' := by
    intro α' hsat' hacyc' α
    have hα_vn : α vₙ = false := by simp [α, liftRule6Eval]
    have hα_x : α x = false := by simp [α, liftRule6Eval, hxv_ne]
    have hα_other : ∀ {y : V} (hyv : y ≠ vₙ), y ≠ x → α y = α' ⟨y, hyv⟩ := fun hyv hyx ↦ by
      simp [α, liftRule6Eval, hyv, hyx]
    have hval : G.IsValidEval α := by
      rw [isValidEval_iff]
      intro y
      rw [isValidAt_iff]
      intro hy
      by_cases hyv : y = vₙ
      · rw [hyv, hgate_v (Fin.last n), hα_vn]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨x, hx_adj, by simp [hα_x]⟩
      · by_cases hyx : y = x
        · subst hyx; exact absurd hx_in hy
        · have hy' : ¬ G'.IsInput ⟨y, hyv⟩ := fun hi ↦ hy ((hin_iff ⟨y, hyv⟩).mp hi)
          have hvy := (isValidAt_iff G' α' ⟨y, hyv⟩).mp
            ((isValidEval_iff G' α').mp hsat'.valid ⟨y, hyv⟩) hy'
          rw [hα_other hyv hyx]
          simp only [G', deleteVertex, inducedSubcircuit] at hvy
          cases hg : G.gate y with
          | and =>
            rw [hg] at hvy
            rw [hvy]
            constructor
            · intro hall w hwy
              have hwv : w ≠ vₙ := fun heq ↦ by
                rw [heq] at hwy
                have hor := (hout_or y hwy).1
                rw [hg] at hor; cases hor
              have hwx : w ≠ x := fun heq ↦ hyv (hx_sole y (heq ▸ hwy))
              rw [hα_other hwv hwx]
              exact hall ⟨w, hwv⟩ hwy
            · intro hall w hwy
              have hwx : w.1 ≠ x := fun heq ↦ hyv (hx_sole y (heq ▸ hwy))
              rw [← hα_other w.2 hwx]
              exact hall w.1 hwy
          | or =>
            rw [hg] at hvy
            rw [hvy]
            constructor
            · rintro ⟨w, hwy, hw⟩
              have hwx : w.1 ≠ x := fun heq ↦ hyv (hx_sole y (heq ▸ hwy))
              exact ⟨w.1, hwy, by rw [hα_other w.2 hwx]; exact hw⟩
            · rintro ⟨w, hwy, hw⟩
              have hwv : w ≠ vₙ := fun heq ↦ by rw [heq, hα_vn] at hw; cases hw
              have hwx : w ≠ x := fun heq ↦ hyv (hx_sole y (heq ▸ hwy))
              exact ⟨⟨w, hwv⟩, hwy, by rwa [← hα_other hwv hwx]⟩
    have hsat : G.Satisfies α := by
      rw [satisfies_iff]
      intro y hy
      have hyv : y ≠ vₙ := fun heq ↦ hv_out (by rw [heq] at hy; exact hy)
      have hyx : y ≠ x := fun heq ↦ hx_out (heq ▸ hy)
      rw [hα_other hyv hyx]
      exact (satisfies_iff G' α').mp hsat'.satisfies ⟨y, hyv⟩ hy
    have hacyc : G.IsAcyclicEval α := by
      rw [isAcyclicEval_iff] at hacyc' ⊢
      have hne_of_true : ∀ {z}, α z = true → z ≠ vₙ ∧ z ≠ x := fun h ↦
        ⟨fun heq ↦ (by rw [heq, hα_vn] at h; cases h),
         fun heq ↦ (by rw [heq, hα_x] at h; cases h)⟩
      intro y hy
      have hy_true : α y = true := by
        rcases transGen_cases_head hy with h1 | ⟨_, h1, _⟩
        · exact ((inducedEdge_iff G α).mp h1).1
        · exact ((inducedEdge_iff G α).mp h1).1
      have hyv := (hne_of_true hy_true).1
      have hlift : ∀ {a b}, (ha : a ≠ vₙ) → (hb : b ≠ vₙ) →
          Relation.TransGen (G.inducedEdge α) a b →
          Relation.TransGen (G'.inducedEdge α') ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb h
        induction h with
        | @single b' h1 =>
          have h1' := (inducedEdge_iff G α).mp h1
          have hax := (hne_of_true h1'.1).2
          have hbx := (hne_of_true h1'.2.1).2
          exact Relation.TransGen.single ((inducedEdge_iff G' α').mpr
            ⟨by rw [← hα_other ha hax]; exact h1'.1,
             by rw [← hα_other hb hbx]; exact h1'.2.1, h1'.2.2⟩)
        | @tail c d hprev h1 ih =>
          have h1' := (inducedEdge_iff G α).mp h1
          have hcv := (hne_of_true h1'.1).1
          have hcx := (hne_of_true h1'.1).2
          have hdx := (hne_of_true h1'.2.1).2
          exact (ih hcv).tail ((inducedEdge_iff G' α').mpr
            ⟨by rw [← hα_other hcv hcx]; exact h1'.1,
             by rw [← hα_other hb hdx]; exact h1'.2.1, h1'.2.2⟩)
      exact hacyc' ⟨y, hyv⟩ (hlift hyv hyv hy)
    have hcost : G.evalCost α ≤ G'.evalCost α' := by
      rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
      have h1 : (∑ z : V, if G.IsInput z ∧ α z = true then G.cost z else 0) =
          ∑ z : {y : V // y ≠ vₙ}, if G.IsInput z.1 ∧ α z.1 = true then G.cost z.1 else 0 :=
        (Finset.sum_congr rfl fun z _ ↦ by
          by_cases hzv : z = vₙ
          · subst hzv; simp [hv_not_in]
          · simp [hzv]).trans
          (sum_subtype_eq_sum_filter (fun z : V ↦ z ≠ vₙ)
            (fun z ↦ if G.IsInput z ∧ α z = true then G.cost z else 0)).symm
      rw [h1]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [hin_iff z]
      change (if G.IsInput z.1 ∧ α z.1 = true then G.cost z.1 else 0) ≤
        if G.IsInput z.1 ∧ α' z = true then G.cost z.1 else 0
      by_cases hzx : z.1 = x
      · rw [hzx, hα_x]
        simp only [Bool.false_eq_true, and_false, ↓reduceIte]
        split_ifs
        · exact hx_cost
        · exact le_rfl
      · rw [hα_other z.2 hzx]
    exact ⟨(isSatisfyingEval_iff G α).mpr ⟨hval, hsat⟩, hacyc, hcost⟩
  have hopt_lift : ∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (liftRule6Eval vₙ x α') ∧
      G.evalCost (liftRule6Eval vₙ x α') = G'.evalCost α' := by
    intro α' hopt'
    obtain ⟨hsat', hacyc', hmin'⟩ := (isOptimalAcyclicEval_iff G' α').mp hopt'
    obtain ⟨hsat, hacyc, hle⟩ := hbwd α' hsat' hacyc'
    obtain ⟨hsat'', hacyc'', heq''⟩ := hfwd _ hsat hacyc
    have hge : G'.evalCost α' ≤ G.evalCost (liftRule6Eval vₙ x α') := by
      rw [← heq'']; exact hmin' _ hsat'' hacyc''
    have hcost : G.evalCost (liftRule6Eval vₙ x α') = G'.evalCost α' := le_antisymm hle hge
    refine ⟨(isOptimalAcyclicEval_iff G _).mpr ⟨hsat, hacyc, fun β hβsat hβacyc ↦ ?_⟩, hcost⟩
    obtain ⟨hβsat', hβacyc', hβcost⟩ := hfwd β hβsat hβacyc
    rw [hcost, ← hβcost]
    exact hmin' _ hβsat' hβacyc'
  refine ⟨hfwd, hbwd, hopt_lift, fun c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨α, hopt, rfl⟩
    obtain ⟨hsat, hacyc, hmin⟩ := (isOptimalAcyclicEval_iff G α).mp hopt
    obtain ⟨hsat', hacyc', heq'⟩ := hfwd α hsat hacyc
    refine ⟨fun y ↦ α y.1,
      (isOptimalAcyclicEval_iff G' _).mpr ⟨hsat', hacyc', fun β' hβ'sat hβ'acyc ↦ ?_⟩, heq'⟩
    obtain ⟨hβsat, hβacyc, hβle⟩ := hbwd β' hβ'sat hβ'acyc
    rw [heq']
    exact (hmin _ hβsat hβacyc).trans hβle
  · rintro ⟨α', hopt', rfl⟩
    obtain ⟨hopt, hcost⟩ := hopt_lift α' hopt'
    exact ⟨liftRule6Eval vₙ x α', hopt, hcost⟩

/-! ### Rule 7: Collect variables (`main.tex:335`) -/

/-- The circuit obtained from `G` by merging two input variables `u₁, u₂` (`u₁ ≠ u₂`) with the
same AND-gate out-neighborhood into `u₁` with combined cost `G.cost u₁ + G.cost u₂`. -/
noncomputable def collectVariables (G : WeightedCircuit V) (u₁ u₂ : V) :
    WeightedCircuit {x : V // x ≠ u₂} where
  graph := ⟨fun x y ↦ G.graph.Adj x.1 y.1⟩
  outputs := {x | x.1 ∈ G.outputs}
  gate := fun x ↦ G.gate x.1
  cost := by
    classical
    exact fun x ↦ if x.1 = u₁ then G.cost u₁ + G.cost u₂ else G.cost x.1

theorem collectVariables_adj (G : WeightedCircuit V) (u₁ u₂ : V) (x y : {z : V // z ≠ u₂}) :
    (G.collectVariables u₁ u₂).graph.Adj x y ↔ G.graph.Adj x.1 y.1 := by rfl

theorem collectVariables_outputs (G : WeightedCircuit V) (u₁ u₂ : V) (x : {z : V // z ≠ u₂}) :
    x ∈ (G.collectVariables u₁ u₂).outputs ↔ x.1 ∈ G.outputs := by rfl

theorem collectVariables_gate (G : WeightedCircuit V) (u₁ u₂ : V) (x : {z : V // z ≠ u₂}) :
    (G.collectVariables u₁ u₂).gate x = G.gate x.1 := by cases G; rfl

theorem collectVariables_cost (G : WeightedCircuit V) (u₁ u₂ : V) (x : {z : V // z ≠ u₂})
    [Decidable (x.1 = u₁)] :
    (G.collectVariables u₁ u₂).cost x =
      if x.1 = u₁ then G.cost u₁ + G.cost u₂ else G.cost x.1 := by
  classical
  cases G
  dsimp only [collectVariables]
  split_ifs <;> rfl

/-- Recover an evaluation of `G` from one of `G.collectVariables u₁ u₂` by duplicating the value
of `u₁` onto `u₂`. -/
noncomputable def liftCollectVariables {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (α' : {x : V // x ≠ u₂} → Bool) : V → Bool := by
  classical
  exact fun x ↦ if hx : x = u₂ then α' ⟨u₁, hne⟩ else α' ⟨x, hx⟩

private theorem turn_off_and_input (G : WeightedCircuit V) {α : V → Bool} {a b : V}
    (hsat : G.IsSatisfyingEval α) (ha_in : G.IsInput a) (ha_out : a ∉ G.outputs)
    (hab : ∀ w, G.graph.Adj a w ↔ G.graph.Adj b w)
    (ha_and : ∀ w, G.graph.Adj a w → G.gate w = .and) (hαb : α b = false) :
    G.IsSatisfyingEval (evalRestrict α (trueSet α \ {a})) := by
  let β := evalRestrict α (trueSet α \ {a})
  have hβa : β a = false := evalRestrict_of_notMem (fun h ↦ h.2 rfl)
  have hβne : ∀ {z}, z ≠ a → β z = α z := by
    intro z hza
    apply Bool.eq_iff_iff.mpr
    simp only [β, evalRestrict_eq_true_iff, Set.mem_sdiff, mem_trueSet_iff, Set.mem_singleton_iff,
      hza, not_false_eq_true, and_true, and_self]
  refine (isSatisfyingEval_iff G β).mpr ⟨(isValidEval_iff G β).mpr fun w ↦
      (isValidAt_iff G β w).mpr fun hw ↦ ?_,
    (satisfies_iff G β).mpr fun w hw ↦ ?_⟩
  · have hwa : w ≠ a := fun heq ↦ hw (heq ▸ ha_in)
    rw [hβne hwa]
    by_cases haw : G.graph.Adj a w
    · have hgw := ha_and w haw
      have hbw := (hab w).mp haw
      have hαw : α w = false := by
        cases h : α w with
        | false => rfl
        | true =>
          have := (hsat.valid.and_iff hw hgw).mp h b hbw
          rw [hαb] at this; cases this
      rw [hgw, hαw]
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨a, haw, by simp [hβa]⟩
    · have hv := (isValidAt_iff G α w).mp ((isValidEval_iff G α).mp hsat.valid w) hw
      cases hg : G.gate w with
      | and =>
        rw [hg] at hv
        rw [hv]
        exact ⟨fun hall z hzw ↦ by
            rw [hβne (fun heq ↦ haw (heq ▸ hzw))]; exact hall z hzw,
          fun hall z hzw ↦ by
            have h := hall z hzw
            rwa [hβne (fun heq ↦ haw (heq ▸ hzw))] at h⟩
      | or =>
        rw [hg] at hv
        rw [hv]
        exact ⟨fun ⟨z, hzw, hz⟩ ↦ ⟨z, hzw, by rw [hβne (fun heq ↦ haw (heq ▸ hzw))]; exact hz⟩,
          fun ⟨z, hzw, hz⟩ ↦ ⟨z, hzw, by rwa [hβne (fun heq ↦ haw (heq ▸ hzw))] at hz⟩⟩
  · rw [hβne (fun heq ↦ ha_out (heq ▸ hw))]
    exact (satisfies_iff G α).mp hsat.satisfies w hw

private theorem collectVariables_isValidEval_iff (G : WeightedCircuit V) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hin₂ : G.IsInput u₂)
    (hnbhd : ∀ w, G.graph.Adj u₁ w ↔ G.graph.Adj u₂ w)
    (hand : ∀ w, G.graph.Adj u₁ w → G.gate w = .and)
    {α : V → Bool} (heq : α u₁ = α u₂) :
    G.IsValidEval α ↔ (G.collectVariables u₁ u₂).IsValidEval (fun x ↦ α x.1) := by
  classical
  let G' := G.collectVariables u₁ u₂
  have hin_iff : ∀ x : {y : V // y ≠ u₂}, G'.IsInput x ↔ G.IsInput x.1 := fun x ↦ by
    simp only [isInput_iff, G', collectVariables]
    exact ⟨fun h w hwx ↦ if hw : w = u₂ then h ⟨u₁, hne⟩ ((hnbhd x.1).mpr (hw ▸ hwx))
      else h ⟨w, hw⟩ hwx, fun h w hwx ↦ h w.1 hwx⟩
  constructor
  · intro hval
    refine (isValidEval_iff G' _).mpr fun x ↦ (isValidAt_iff G' _ x).mpr fun hx' ↦ ?_
    have hx : ¬ G.IsInput x.1 := fun hi ↦ hx' ((hin_iff x).mpr hi)
    have hv := (isValidAt_iff G α x.1).mp ((isValidEval_iff G α).mp hval x.1) hx
    simp only [G', collectVariables] at hv ⊢
    cases hg : G.gate x.1 with
    | and =>
      rw [hg] at hv; rw [hv]
      exact ⟨fun hall w hwx ↦ hall w.1 hwx, fun hall w hwx ↦
        if hw : w = u₂ then by
          rw [hw, ← heq]; exact hall ⟨u₁, hne⟩ ((hnbhd x.1).mpr (hw ▸ hwx))
        else hall ⟨w, hw⟩ hwx⟩
    | or =>
      rw [hg] at hv; rw [hv]
      exact ⟨fun ⟨w, hwx, hw⟩ ↦ by
          by_cases hwu : w = u₂
          · have hor := hand x.1 ((hnbhd x.1).mpr (hwu ▸ hwx)); rw [hg] at hor; cases hor
          · exact ⟨⟨w, hwu⟩, hwx, hw⟩,
        fun ⟨w, hwx, hw⟩ ↦ ⟨w.1, hwx, hw⟩⟩
  · intro hval'
    refine (isValidEval_iff G α).mpr fun x ↦ (isValidAt_iff G α x).mpr fun hx ↦ ?_
    by_cases hx₂ : x = u₂
    · exact absurd (hx₂ ▸ hin₂) hx
    · have hx' : ¬ G'.IsInput ⟨x, hx₂⟩ := fun hi ↦ hx ((hin_iff ⟨x, hx₂⟩).mp hi)
      have hv := (isValidAt_iff G' _ ⟨x, hx₂⟩).mp
        ((isValidEval_iff G' _).mp hval' ⟨x, hx₂⟩) hx'
      simp only [G', collectVariables] at hv
      cases hg : G.gate x with
      | and =>
        rw [hg] at hv; rw [hv]
        exact ⟨fun hall w hwx ↦
            if hw : w = u₂ then by
              rw [hw, ← heq]; exact hall ⟨u₁, hne⟩ ((hnbhd x).mpr (hw ▸ hwx))
            else hall ⟨w, hw⟩ hwx,
          fun hall w hwx ↦ hall w.1 hwx⟩
      | or =>
        rw [hg] at hv; rw [hv]
        exact ⟨fun ⟨w, hwx, hw⟩ ↦ ⟨w.1, hwx, hw⟩, fun ⟨w, hwx, hw⟩ ↦ by
          by_cases hwu : w = u₂
          · have hor := hand x ((hnbhd x).mpr (hwu ▸ hwx)); rw [hg] at hor; cases hor
          · exact ⟨⟨w, hwu⟩, hwx, hw⟩⟩

/-- **Proposition 4.1, Rule 7 (minimal-evaluation bijection, `main.tex:335, 356`)**: if `u₁ ≠ u₂`
are non-output input vertices with identical out-neighborhoods consisting solely of AND gates,
then every minimal satisfying evaluation of `G` satisfies `α u₁ = α u₂`, and merging `u₁, u₂`
gives an exact cost- and acyclicity-preserving bijection on minimal satisfying evaluations (for
arbitrary real costs). -/
theorem rule7_collectVariables_minimal_equiv (G : WeightedCircuit V) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hin₁ : G.IsInput u₁) (hin₂ : G.IsInput u₂)
    (hout₁ : u₁ ∉ G.outputs) (hout₂ : u₂ ∉ G.outputs)
    (hnbhd : ∀ w, G.graph.Adj u₁ w ↔ G.graph.Adj u₂ w)
    (hand : ∀ w, G.graph.Adj u₁ w → G.gate w = .and) :
    let G' := G.collectVariables u₁ u₂
    let fwd : (V → Bool) → ({x : V // x ≠ u₂} → Bool) := fun α x ↦ α x.1
    let bwd : ({x : V // x ≠ u₂} → Bool) → (V → Bool) := liftCollectVariables hne
    (∀ α, G.IsMinimalSatisfyingEval α → α u₁ = α u₂) ∧
    (∀ α, G.IsMinimalSatisfyingEval α → bwd (fwd α) = α) ∧
    (∀ α', fwd (bwd α') = α') ∧
    (∀ α, G.IsMinimalSatisfyingEval α → G'.IsMinimalSatisfyingEval (fwd α)) ∧
    (∀ α', G'.IsMinimalSatisfyingEval α' → G.IsMinimalSatisfyingEval (bwd α')) ∧
    (∀ α, α u₁ = α u₂ → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α))) ∧
    (∀ [Fintype V] [DecidableEq V] (α : V → Bool),
      α u₁ = α u₂ → G.evalCost α = G'.evalCost (fwd α)) := by
  classical
  intro G' fwd bwd
  have hin_iff : ∀ x : {y : V // y ≠ u₂}, G'.IsInput x ↔ G.IsInput x.1 := fun x ↦ by
    simp only [isInput_iff, G', collectVariables]
    exact ⟨fun h w hwx ↦ if hw : w = u₂ then h ⟨u₁, hne⟩ ((hnbhd x.1).mpr (hw ▸ hwx))
      else h ⟨w, hw⟩ hwx, fun h w hwx ↦ h w.1 hwx⟩
  have heq_min : ∀ α, G.IsMinimalSatisfyingEval α → α u₁ = α u₂ := by
    intro α hmin
    cases h1 : α u₁ <;> cases h2 : α u₂
    · rfl
    · exfalso
      have hss : trueSet α \ {u₂} ⊂ trueSet α :=
        ⟨Set.sdiff_subset, fun hsub ↦ (hsub (mem_trueSet_iff.mpr h2)).2 rfl⟩
      exact hmin.minimal hss (turn_off_and_input G hmin.satisfying hin₂ hout₂
        (fun w ↦ (hnbhd w).symm) (fun w hw ↦ hand w ((hnbhd w).mpr hw)) h1)
    · exfalso
      have hss : trueSet α \ {u₁} ⊂ trueSet α :=
        ⟨Set.sdiff_subset, fun hsub ↦ (hsub (mem_trueSet_iff.mpr h1)).2 rfl⟩
      exact hmin.minimal hss (turn_off_and_input G hmin.satisfying hin₁ hout₁ hnbhd hand h2)
    · rfl
  have hbwd_ne : ∀ (α' : {x : V // x ≠ u₂} → Bool) (x : V) (hx : x ≠ u₂),
      bwd α' x = α' ⟨x, hx⟩ := fun α' x hx ↦ by simp [bwd, liftCollectVariables, hx]
  have hbwd_u₂ : ∀ α', bwd α' u₂ = α' ⟨u₁, hne⟩ := fun α' ↦ by
    simp [bwd, liftCollectVariables]
  have hgf : ∀ α', fwd (bwd α') = α' := fun α' ↦ by funext x; exact hbwd_ne α' x.1 x.2
  have hfg : ∀ α, G.IsMinimalSatisfyingEval α → bwd (fwd α) = α := by
    intro α hmin
    funext x
    by_cases hx : x = u₂
    · subst hx; rw [hbwd_u₂]; exact heq_min α hmin
    · rw [hbwd_ne _ x hx]
  have hval_iff : ∀ {α : V → Bool}, α u₁ = α u₂ → (G.IsValidEval α ↔ G'.IsValidEval (fwd α)) :=
    fun heq ↦ collectVariables_isValidEval_iff G hne hin₂ hnbhd hand heq
  have hsat_iff : ∀ α : V → Bool, G.Satisfies α ↔ G'.Satisfies (fwd α) := by
    intro α
    simp only [satisfies_iff, G', collectVariables, fwd]
    exact ⟨fun h x hx ↦ h x.1 hx, fun h x hx ↦ h ⟨x, fun heq ↦ hout₂ (heq ▸ hx)⟩ hx⟩
  have hacyc_iff : ∀ α, α u₁ = α u₂ → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α)) := by
    intro α _
    rw [isAcyclicEval_iff, isAcyclicEval_iff]
    constructor
    · intro hacyc x hx
      exact hacyc x.1 (transGen_inducedEdge_map Subtype.val
        (fun _ _ h ↦ Relation.TransGen.single ((inducedEdge_iff G α).mpr
          ((inducedEdge_iff G' (fwd α)).mp h))) hx)
    · intro hacyc' x hx
      have hne_u₂ : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b → b ≠ u₂ := by
        intro a b h heq
        subst heq
        cases h with
        | single h1 => exact (isInput_iff G).mp hin₂ a ((inducedEdge_iff G α).mp h1).2.2
        | tail _ h1 => exact (isInput_iff G).mp hin₂ _ ((inducedEdge_iff G α).mp h1).2.2
      have hxu₂ : x ≠ u₂ := hne_u₂ hx
      have hlift : ∀ {a b}, (ha : a ≠ u₂) → (hb : b ≠ u₂) →
          Relation.TransGen (G.inducedEdge α) a b →
          Relation.TransGen (G'.inducedEdge (fwd α)) ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb h
        induction h with
        | single h1 =>
          exact Relation.TransGen.single ((inducedEdge_iff G' (fwd α)).mpr
            ((inducedEdge_iff G α).mp h1))
        | @tail c d hprev h1 ih =>
          have hcu₂ : c ≠ u₂ := hne_u₂ hprev
          exact (ih hcu₂).tail ((inducedEdge_iff G' (fwd α)).mpr ((inducedEdge_iff G α).mp h1))
      exact hacyc' ⟨x, hxu₂⟩ (hlift hxu₂ hxu₂ hx)
  refine ⟨heq_min, hfg, hgf, ?_, ?_, hacyc_iff, ?_⟩
  · intro α hmin
    have heq := heq_min α hmin
    refine (isMinimalSatisfyingEval_iff G' (fwd α)).mpr
      ⟨(isSatisfyingEval_iff G' (fwd α)).mpr
        ⟨(hval_iff heq).mp hmin.satisfying.valid, (hsat_iff α).mp hmin.satisfying.satisfies⟩,
      fun A' hA' hAsat' ↦ ?_⟩
    let A : Set V := {x | (hx : x ≠ u₂) → ⟨x, hx⟩ ∈ A'} ∩ {x | x = u₂ → ⟨u₁, hne⟩ ∈ A'}
    have hres : bwd (evalRestrict (fwd α) A') = evalRestrict α A := by
      funext x
      by_cases hx : x = u₂
      · subst hx
        rw [hbwd_u₂]
        apply Bool.eq_iff_iff.mpr
        simp only [evalRestrict_eq_true_iff, fwd, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ h1⟩, heq ▸ h2⟩,
          fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1 trivial, heq.symm ▸ h2⟩⟩
      · rw [hbwd_ne _ x hx]
        apply Bool.eq_iff_iff.mpr
        simp only [evalRestrict_eq_true_iff, fwd, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun _ ↦ h1, fun h ↦ absurd h hx⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1 hx, h2⟩⟩
    have hAsub : A ⊂ trueSet α := by
      refine ⟨fun x hx ↦ ?_, fun hsub ↦ hA'.2 fun y hy ↦ ?_⟩
      · by_cases hxu : x = u₂
        · subst hxu
          have hu1T : fwd α ⟨u₁, hne⟩ = true := mem_trueSet_iff.mp (hA'.subset (hx.2 rfl))
          exact mem_trueSet_iff.mpr (heq ▸ hu1T)
        · have hxT : fwd α ⟨x, hxu⟩ = true := mem_trueSet_iff.mp (hA'.subset (hx.1 hxu))
          exact mem_trueSet_iff.mpr hxT
      · have hyT : fwd α y = true := mem_trueSet_iff.mp hy
        exact (hsub (mem_trueSet_iff.mpr hyT)).1 y.2
    have hβsat : G.IsSatisfyingEval (evalRestrict α A) := by
      rw [← hres]
      refine (isSatisfyingEval_iff G _).mpr
        ⟨(hval_iff ((hbwd_ne _ u₁ hne).trans (hbwd_u₂ _).symm)).mpr
            (by rw [hgf]; exact hAsat'.valid),
         (hsat_iff _).mpr (by rw [hgf]; exact hAsat'.satisfies)⟩
    exact hmin.minimal hAsub hβsat
  · intro α' hmin'
    have heq : bwd α' u₁ = bwd α' u₂ := by rw [hbwd_ne α' u₁ hne, hbwd_u₂]
    refine (isMinimalSatisfyingEval_iff G (bwd α')).mpr
      ⟨(isSatisfyingEval_iff G (bwd α')).mpr
        ⟨(hval_iff heq).mpr (by rw [hgf]; exact hmin'.satisfying.valid),
         (hsat_iff _).mpr (by rw [hgf]; exact hmin'.satisfying.satisfies)⟩,
      fun A hA hAsat ↦ ?_⟩
    let β := evalRestrict (bwd α') A
    cases h1 : β u₁ <;> cases h2 : β u₂
    · let A' : Set {x : V // x ≠ u₂} := {x | x.1 ∈ A}
      have hfwd_eq : fwd β = evalRestrict α' A' := by
        funext x; apply Bool.eq_iff_iff.mpr
        simp [fwd, β, evalRestrict_eq_true_iff, hbwd_ne α' x.1 x.2, A']
      have hA'sub : A' ⊂ trueSet α' := by
        refine ⟨fun x hx ↦ ?_, fun hsub ↦ hA.2 fun x hx ↦ ?_⟩
        · have h : bwd α' x.1 = true := mem_trueSet_iff.mp (hA.subset hx)
          rw [hbwd_ne α' x.1 x.2] at h
          exact mem_trueSet_iff.mpr h
        · by_cases hxu : x = u₂
          · subst hxu
            have hu1True : α' ⟨u₁, hne⟩ = true := by
              have h : bwd α' x = true := mem_trueSet_iff.mp hx
              rwa [hbwd_u₂] at h
            have hu1A : u₁ ∈ A := hsub (mem_trueSet_iff.mpr hu1True)
            have : β u₁ = true :=
              evalRestrict_eq_true_iff.mpr ⟨hu1A, by rw [hbwd_ne α' u₁ hne]; exact hu1True⟩
            rw [h1] at this; cases this
          · have hxTrue : α' ⟨x, hxu⟩ = true := by
              have h : bwd α' x = true := mem_trueSet_iff.mp hx
              rwa [hbwd_ne α' x hxu] at h
            exact hsub (show ⟨x, hxu⟩ ∈ trueSet α' from mem_trueSet_iff.mpr hxTrue)
      exact hmin'.minimal hA'sub ((isSatisfyingEval_iff G' _).mpr
        ⟨hfwd_eq ▸ (hval_iff (h1.trans h2.symm)).mp hAsat.valid,
         hfwd_eq ▸ (hsat_iff β).mp hAsat.satisfies⟩)
    · have hγsat := turn_off_and_input G hAsat hin₂ hout₂ (fun w ↦ (hnbhd w).symm)
        (fun w hw ↦ hand w ((hnbhd w).mpr hw)) h1
      let A' : Set {x : V // x ≠ u₂} := {x | x.1 ∈ A}
      have hγ_u2 : evalRestrict β (trueSet β \ {u₂}) u₂ = false :=
        evalRestrict_of_notMem (fun h ↦ h.2 rfl)
      have hγ_u1 : evalRestrict β (trueSet β \ {u₂}) u₁ = false := by
        rw [evalRestrict_of_notMem (fun h ↦ by
          have : β u₁ = true := mem_trueSet_iff.mp h.1
          rw [h1] at this; cases this)]
      have hfwd_eq : fwd (evalRestrict β (trueSet β \ {u₂})) = evalRestrict α' A' := by
        funext x; apply Bool.eq_iff_iff.mpr
        simp only [fwd, evalRestrict_eq_true_iff, Set.mem_sdiff, mem_trueSet_iff,
          Set.mem_singleton_iff, x.2, not_false_eq_true, and_true, β, hbwd_ne α' x.1 x.2, A',
          Set.mem_ofPred_eq]
        tauto
      have hA'sub : A' ⊂ trueSet α' := by
        refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · have h : bwd α' x.1 = true := mem_trueSet_iff.mp (hA.subset hx)
          rw [hbwd_ne α' x.1 x.2] at h
          exact mem_trueSet_iff.mpr h
        · have hu2T : bwd α' u₂ = true := (evalRestrict_eq_true_iff.mp h2).2
          rw [hbwd_u₂] at hu2T
          have hu1A : u₁ ∈ A := hsub (mem_trueSet_iff.mpr hu2T)
          have : β u₁ = true :=
            evalRestrict_eq_true_iff.mpr ⟨hu1A, by rw [hbwd_ne α' u₁ hne]; exact hu2T⟩
          rw [h1] at this; cases this
      exact hmin'.minimal hA'sub ((isSatisfyingEval_iff G' _).mpr
        ⟨hfwd_eq ▸ (hval_iff (hγ_u1.trans hγ_u2.symm)).mp hγsat.valid,
         hfwd_eq ▸ (hsat_iff _).mp hγsat.satisfies⟩)
    · have hγsat := turn_off_and_input G hAsat hin₁ hout₁ hnbhd hand h2
      let A' : Set {x : V // x ≠ u₂} := {x | x.1 ∈ A ∧ x.1 ≠ u₁}
      have hγ_u1 : evalRestrict β (trueSet β \ {u₁}) u₁ = false :=
        evalRestrict_of_notMem (fun h ↦ h.2 rfl)
      have hγ_u2 : evalRestrict β (trueSet β \ {u₁}) u₂ = false := by
        rw [evalRestrict_of_notMem (fun h ↦ by
          have : β u₂ = true := mem_trueSet_iff.mp h.1
          rw [h2] at this; cases this)]
      have hfwd_eq : fwd (evalRestrict β (trueSet β \ {u₁})) = evalRestrict α' A' := by
        funext x; apply Bool.eq_iff_iff.mpr
        simp only [fwd, evalRestrict_eq_true_iff, Set.mem_sdiff, mem_trueSet_iff,
          Set.mem_singleton_iff, β, hbwd_ne α' x.1 x.2, A', Set.mem_ofPred_eq]
        tauto
      have hA'sub : A' ⊂ trueSet α' := by
        refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · have h : bwd α' x.1 = true := mem_trueSet_iff.mp (hA.subset hx.1)
          rw [hbwd_ne α' x.1 x.2] at h
          exact mem_trueSet_iff.mpr h
        · have hu1T : bwd α' u₁ = true := (evalRestrict_eq_true_iff.mp h1).2
          rw [hbwd_ne α' u₁ hne] at hu1T
          exact (hsub (mem_trueSet_iff.mpr hu1T)).2 rfl
      exact hmin'.minimal hA'sub ((isSatisfyingEval_iff G' _).mpr
        ⟨hfwd_eq ▸ (hval_iff (hγ_u1.trans hγ_u2.symm)).mp hγsat.valid,
         hfwd_eq ▸ (hsat_iff _).mp hγsat.satisfies⟩)
    · let A' : Set {x : V // x ≠ u₂} := {x | x.1 ∈ A}
      have hfwd_eq : fwd β = evalRestrict α' A' := by
        funext x; apply Bool.eq_iff_iff.mpr
        simp [fwd, β, evalRestrict_eq_true_iff, hbwd_ne α' x.1 x.2, A']
      have hA'sub : A' ⊂ trueSet α' := by
        refine ⟨fun x hx ↦ ?_, fun hsub ↦ hA.2 fun x hx ↦ ?_⟩
        · have h : bwd α' x.1 = true := mem_trueSet_iff.mp (hA.subset hx)
          rw [hbwd_ne α' x.1 x.2] at h
          exact mem_trueSet_iff.mpr h
        · by_cases hxu : x = u₂
          · subst hxu; exact (evalRestrict_eq_true_iff.mp h2).1
          · have hxTrue : α' ⟨x, hxu⟩ = true := by
              have h : bwd α' x = true := mem_trueSet_iff.mp hx
              rwa [hbwd_ne α' x hxu] at h
            exact hsub (show ⟨x, hxu⟩ ∈ trueSet α' from mem_trueSet_iff.mpr hxTrue)
      exact hmin'.minimal hA'sub ((isSatisfyingEval_iff G' _).mpr
        ⟨hfwd_eq ▸ (hval_iff (h1.trans h2.symm)).mp hAsat.valid,
         hfwd_eq ▸ (hsat_iff β).mp hAsat.satisfies⟩)
  · intro _ _ α heq
    rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
    have hsub : (∑ x : {y : V // y ≠ u₂},
          if G'.IsInput x ∧ fwd α x = true then G'.cost x else 0) =
        ∑ x : V, if x ≠ u₂ then
          if G.IsInput x ∧ α x = true then
            if x = u₁ then G.cost u₁ + G.cost u₂ else G.cost x
          else 0
        else 0 :=
      (Finset.sum_congr rfl fun x _ ↦ by
          rw [hin_iff x]
          dsimp only [G', collectVariables, fwd]
          split_ifs <;> rfl).trans
        (sum_subtype_eq_sum_filter (fun y : V ↦ y ≠ u₂)
          (fun y ↦ if G.IsInput y ∧ α y = true then
            (if y = u₁ then G.cost u₁ + G.cost u₂ else G.cost y) else 0))
    rw [hsub]
    have hsplit : ∀ f : V → ℝ,
        (∑ x : V, f x) = f u₁ + f u₂ + ∑ x ∈ (Finset.univ.erase u₁).erase u₂, f x := by
      intro f
      have hmem1 : u₁ ∈ (Finset.univ : Finset V) := Finset.mem_univ _
      have hmem2 : u₂ ∈ (Finset.univ : Finset V).erase u₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ f hmem1, ← Finset.add_sum_erase _ f hmem2]
      ring
    rw [hsplit, hsplit]
    have hrest :
        (∑ x ∈ (Finset.univ.erase u₁).erase u₂,
          if G.IsInput x ∧ α x = true then G.cost x else 0) =
        ∑ x ∈ (Finset.univ.erase u₁).erase u₂,
          if x ≠ u₂ then
            if G.IsInput x ∧ α x = true then
              if x = u₁ then G.cost u₁ + G.cost u₂ else G.cost x
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : x ≠ u₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx1, hx2]
    rw [hrest]
    simp only [hne, not_false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, add_zero, hin₁, hin₂,
      true_and, heq]
    cases α u₂ <;> simp [add_assoc]

/-- **Proposition 4.1, Rule 7 (optimal acyclic evaluation form, `main.tex:335`)**: under the same
hypotheses plus nonnegative costs `0 ≤ G.cost u₁` and `0 ≤ G.cost u₂`, optimal acyclic evaluations
of `G` and `G.collectVariables u₁ u₂` have identical optimal cost and lift via
`liftCollectVariables`. -/
theorem rule7_collectVariables_optimal_sound [Fintype V] [DecidableEq V] (G : WeightedCircuit V)
    {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hin₁ : G.IsInput u₁) (hin₂ : G.IsInput u₂)
    (hout₁ : u₁ ∉ G.outputs) (hout₂ : u₂ ∉ G.outputs)
    (hnbhd : ∀ w, G.graph.Adj u₁ w ↔ G.graph.Adj u₂ w)
    (hand : ∀ w, G.graph.Adj u₁ w → G.gate w = .and)
    (hcost₁ : 0 ≤ G.cost u₁) (hcost₂ : 0 ≤ G.cost u₂) :
    let G' := G.collectVariables u₁ u₂
    (∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (liftCollectVariables hne α') ∧
      G.evalCost (liftCollectVariables hne α') = G'.evalCost α') ∧
    (∀ c : ℝ, (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) ↔
      (∃ α', G'.IsOptimalAcyclicEval α' ∧ G'.evalCost α' = c)) := by
  classical
  intro G'
  obtain ⟨_, _, hgf, _, _, hacyc_iff, hcost_eq⟩ :=
    rule7_collectVariables_minimal_equiv G hne hin₁ hin₂ hout₁ hout₂ hnbhd hand
  dsimp only at hgf hacyc_iff hcost_eq
  have halign : ∀ α, G.IsSatisfyingEval α → G.IsAcyclicEval α →
      ∃ β : V → Bool, β u₁ = β u₂ ∧ G.IsSatisfyingEval β ∧ G.IsAcyclicEval β ∧
        G.evalCost β ≤ G.evalCost α := by
    intro α hsat hacyc
    have hturn : ∀ {a b : V}, G.IsInput a → a ∉ G.outputs →
        (∀ w, G.graph.Adj a w ↔ G.graph.Adj b w) →
        (∀ w, G.graph.Adj a w → G.gate w = .and) →
        0 ≤ G.cost a → α b = false →
        let β := evalRestrict α (trueSet α \ {a})
        β a = false ∧ β b = false ∧ G.IsSatisfyingEval β ∧ G.IsAcyclicEval β ∧
          G.evalCost β ≤ G.evalCost α := by
      intro a b ha_in ha_out hab ha_and ha_cost hαb β
      have hβa : β a = false := evalRestrict_of_notMem (fun h ↦ h.2 rfl)
      have hβb : β b = false :=
        evalRestrict_of_notMem (fun h ↦ by
          have : α b = true := mem_trueSet_iff.mp h.1
          rw [hαb] at this; cases this)
      have hβne : ∀ {z}, z ≠ a → β z = α z := by
        intro z hza
        apply Bool.eq_iff_iff.mpr
        simp only [β, evalRestrict_eq_true_iff, Set.mem_sdiff, mem_trueSet_iff,
          Set.mem_singleton_iff, hza, not_false_eq_true, and_true, and_self]
      have hβsat := turn_off_and_input G hsat ha_in ha_out hab ha_and hαb
      have hβcost : G.evalCost β ≤ G.evalCost α := by
        rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hza : z = a
        · subst hza
          simp only [hβa, Bool.false_eq_true, and_false, ↓reduceIte]
          split_ifs
          · exact ha_cost
          · exact le_rfl
        · simp [hβne hza]
      exact ⟨hβa, hβb, hβsat, hacyc.evalRestrict _, hβcost⟩
    cases h1 : α u₁ <;> cases h2 : α u₂
    · exact ⟨α, h1.trans h2.symm, hsat, hacyc, le_rfl⟩
    · obtain ⟨hβ2, hβ1, hβsat, hβacyc, hβcost⟩ :=
        hturn hin₂ hout₂ (fun w ↦ (hnbhd w).symm) (fun w hw ↦ hand w ((hnbhd w).mpr hw)) hcost₂ h1
      exact ⟨_, hβ1.trans hβ2.symm, hβsat, hβacyc, hβcost⟩
    · obtain ⟨hβ1, hβ2, hβsat, hβacyc, hβcost⟩ := hturn hin₁ hout₁ hnbhd hand hcost₁ h2
      exact ⟨_, hβ1.trans hβ2.symm, hβsat, hβacyc, hβcost⟩
    · exact ⟨α, h1.trans h2.symm, hsat, hacyc, le_rfl⟩
  have hsat_aligned : ∀ {α : V → Bool}, α u₁ = α u₂ →
      (G.IsSatisfyingEval α ↔ G'.IsSatisfyingEval (fun x ↦ α x.1)) := fun {α} heq ↦ by
    rw [isSatisfyingEval_iff, isSatisfyingEval_iff,
      collectVariables_isValidEval_iff G hne hin₂ hnbhd hand heq]
    simp only [satisfies_iff, G', collectVariables]
    exact ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, fun x hx ↦ hs x.1 hx⟩,
      fun ⟨hv, hs⟩ ↦ ⟨hv, fun x hx ↦ hs ⟨x, fun h ↦ hout₂ (h ▸ hx)⟩ hx⟩⟩
  have hlift_eq : ∀ α', liftCollectVariables hne α' u₁ = liftCollectVariables hne α' u₂ := by
    intro α'; simp [liftCollectVariables, hne]
  have hopt_lift : ∀ α', G'.IsOptimalAcyclicEval α' →
      G.IsOptimalAcyclicEval (liftCollectVariables hne α') ∧
      G.evalCost (liftCollectVariables hne α') = G'.evalCost α' := by
    intro α' hopt'
    obtain ⟨hsat', hacyc', hmin'⟩ := (isOptimalAcyclicEval_iff G' α').mp hopt'
    have heq := hlift_eq α'
    have hsat : G.IsSatisfyingEval (liftCollectVariables hne α') :=
      (hsat_aligned heq).mpr (by rw [hgf]; exact hsat')
    have hacyc : G.IsAcyclicEval (liftCollectVariables hne α') :=
      (hacyc_iff _ heq).mpr (by rw [hgf]; exact hacyc')
    have hcost : G.evalCost (liftCollectVariables hne α') = G'.evalCost α' := by
      have h := hcost_eq (liftCollectVariables hne α') heq
      rwa [hgf] at h
    refine ⟨(isOptimalAcyclicEval_iff G _).mpr ⟨hsat, hacyc, fun β hβsat hβacyc ↦ ?_⟩, hcost⟩
    obtain ⟨γ, hγeq, hγsat, hγacyc, hγle⟩ := halign β hβsat hβacyc
    have hγsat' := (hsat_aligned hγeq).mp hγsat
    have hγacyc' := (hacyc_iff γ hγeq).mp hγacyc
    have hγcost := hcost_eq γ hγeq
    rw [hcost]
    exact (hmin' _ hγsat' hγacyc').trans (hγcost ▸ hγle)
  refine ⟨hopt_lift, fun c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨α, hopt, rfl⟩
    obtain ⟨hsat, hacyc, hmin⟩ := (isOptimalAcyclicEval_iff G α).mp hopt
    obtain ⟨β, hβeq, hβsat, hβacyc, hβle⟩ := halign α hsat hacyc
    have hβeq_cost : G.evalCost β = G.evalCost α :=
      le_antisymm hβle (hmin β hβsat hβacyc)
    have hβsat' := (hsat_aligned hβeq).mp hβsat
    have hβacyc' := (hacyc_iff β hβeq).mp hβacyc
    have hβcost' : G'.evalCost (fun x ↦ β x.1) = G.evalCost α :=
      (hcost_eq β hβeq).symm.trans hβeq_cost
    refine ⟨fun x ↦ β x.1,
      (isOptimalAcyclicEval_iff G' _).mpr ⟨hβsat', hβacyc', fun γ' hγ'sat hγ'acyc ↦ ?_⟩, hβcost'⟩
    have hγeq := hlift_eq γ'
    have hγsat : G.IsSatisfyingEval (liftCollectVariables hne γ') :=
      (hsat_aligned hγeq).mpr (by rw [hgf]; exact hγ'sat)
    have hγacyc : G.IsAcyclicEval (liftCollectVariables hne γ') :=
      (hacyc_iff _ hγeq).mpr (by rw [hgf]; exact hγ'acyc)
    have hγcost : G.evalCost (liftCollectVariables hne γ') = G'.evalCost γ' := by
      have h := hcost_eq (liftCollectVariables hne γ') hγeq
      rwa [hgf] at h
    rw [hβcost', ← hγcost]
    exact hmin _ hγsat hγacyc
  · rintro ⟨α', hopt', rfl⟩
    obtain ⟨hopt, hcost⟩ := hopt_lift α' hopt'
    exact ⟨liftCollectVariables hne α', hopt, hcost⟩

end WeightedCircuit

end Papers.arxiv_2408_17042
