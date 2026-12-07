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
public import Papers.arxiv_2408_17042.SimplificationExtraction
public import Papers.arxiv_2408_17042.SimplificationStructural
public import Papers.arxiv_2408_17042.Treewidth
public import Papers.arxiv_2408_17042.TreewidthDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness Counterexamples for Section 3.2 and Proposition 4.1 (Rules 1, 3, 4, 6, 7)

This module provides concrete, zero-`sorry` counterexamples under standard Lean axioms showing why
the sharpened hypotheses in `TreewidthDP`, `SimplificationExtraction`, and
`SimplificationStructural` are mathematically necessary relative to the brief informal statements in
"E-Graphs as Circuits, and Optimal Extraction via Treewidth" (`arXiv:2408.17042`). Counterexamples
for Rule 5 (Factoring) live in `Papers.arxiv_2408_17042.FactorCounterexamples`.

* Section 3.2 (`main.tex:277, 303`): tracking `known_α` only on `true` vertices causes summary
  collisions between extendable and unextendable locally valid partial evaluations on a 5-vertex
  strictly positive-cost circuit (`counterexample_trueOnly_known`).
* Proposition 4.1, Rule 1 (`main.tex:323`): deleting unreachable vertices fails in the presence of
  unreachable cycles (`rule1_counterexample_unreachable_cycle`) or negative input costs
  (`rule1_counterexample_negative_cost`).
* Proposition 4.1, Rule 3 (`main.tex:327`): contracting `(v, u)` with `v ∈ V_out` drops optimal
  cost (`rule3_counterexample_output`).
* Proposition 4.1, Rule 4 (`main.tex:329`): deleting `(v, u)` without constraining `g(wₙ) = g(u)`
  (`rule4_counterexample_missing_last_gate`) or without forbidding the path from reusing `(v, u)`
  (`rule4_counterexample_reused_edge`) fails on strictly positive-cost circuits.
* Proposition 4.1, Rule 6 (`main.tex:333`): deleting `vₙ` fails without a dedicated input to turn
  `vₙ` off (`rule6_counterexample_forced_cycle`) or when `vₙ` feeds an AND gate
  (`rule6_counterexample_and_outneighbor`).
* Proposition 4.1, Rule 7 (`main.tex:335`): merging `u₁, u₂` fails if `u₁ ∈ V_out`
  (`rule7_counterexample_output`) or with negative costs on non-minimal evaluations
  (`rule7_counterexample_negative_cost`).

## Main definitions

* `Papers.arxiv_2408_17042.trueOnlyKnown`: the true-only `known_α` set from `main.tex:277`.

## Main results

* `counterexample_trueOnly_known`
* `rule1_counterexample_unreachable_cycle`, `rule1_counterexample_negative_cost`
* `rule3_counterexample_output`
* `rule4_counterexample_missing_last_gate`, `rule4_counterexample_reused_edge`
* `rule6_counterexample_forced_cycle`, `rule6_counterexample_and_outneighbor`
* `rule7_counterexample_output`, `rule7_counterexample_negative_cost`
-/

public section

namespace Papers.arxiv_2408_17042

open WeightedCircuit

private theorem acyclic_of_rank {V : Type*} {G : WeightedCircuit V} (rank : V → ℕ)
    (hstep : ∀ a b, G.graph.Adj a b → rank a < rank b) (α : V → Bool) :
    G.IsAcyclicEval α := by
  rw [isAcyclicEval_iff]
  have htr : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b → rank a < rank b := by
    intro a b h
    induction h with
    | single h1 => exact hstep _ _ ((inducedEdge_iff G α).mp h1).2.2
    | tail _ h1 ih => exact ih.trans (hstep _ _ ((inducedEdge_iff G α).mp h1).2.2)
  intro u hu; exact lt_irrefl _ (htr hu)

/-! ### Section 3.2 (`main.tex:277, 303`): True-only `known_α` summary collision -/

/-- The true-only `known_α` set described in Section 3.2 (`main.tex:277`), recording only bag
vertices evaluated to `true` that are already deduced from `α` on their inputs inside `U`. -/
def trueOnlyKnown {V : Type*} (G : WeightedCircuit V) (U X : Finset V) (α : V → Bool) : Set V :=
  {u : V | u ∈ X ∧ α u = true ∧
    (G.IsInput u ∨
      (G.gate u = .and ∧ ∀ v : V, G.graph.Adj v u → v ∈ U ∧ α v = true) ∨
      (G.gate u = .or ∧ ∃ v ∈ U, G.graph.Adj v u ∧ α v = true))}

/-- Membership characterization for `trueOnlyKnown`. -/
theorem mem_trueOnlyKnown_iff {V : Type*} (G : WeightedCircuit V) (U X : Finset V)
    (α : V → Bool) {u : V} :
    u ∈ trueOnlyKnown G U X α ↔
      u ∈ X ∧ α u = true ∧
      (G.IsInput u ∨
        (G.gate u = .and ∧ ∀ v : V, G.graph.Adj v u → v ∈ U ∧ α v = true) ∨
        (G.gate u = .or ∧ ∃ v ∈ U, G.graph.Adj v u ∧ α v = true)) :=
  by rfl

/-- **Section 3.2 counterexample (`main.tex:277, 303`)**: on a 5-vertex cyclic monotone circuit
with strictly positive input costs (`c(0) = 1, c(1) = 10, c(4) = 1`), on proper subtree
`U = {0, 1, 2, 3}` with separator bag `X = {2, 3}` (realized by a `SubtreeEdgeSep` nice-tree
subtree `T` with `3 ∈ X` and no edges from `U \ X` outside `U`), two locally valid
(Definition 3.2), output-consistent, forgotten-witness-justified, acyclic partial evaluations
`α₁, α₂` have identical bag values, identical true-only `known` sets, and identical induced
reachability on `X`. Yet `α₂` is strictly cheaper on `U` (`1 < 10`) and cannot be extended to any
valid satisfying evaluation of `G` (since `4 ∈ V_out` forces `β 4 = true` and falsifies the AND
gate `3 = AND(0, 2, 4)`), whereas `α₁` extends to the unique optimal acyclic evaluation of `G`.
The repaired `HasWitnessIn` separates them at vertex `3`. -/
theorem counterexample_trueOnly_known :
    ∃ (G : WeightedCircuit (Fin 5)) (U X : Finset (Fin 5)) (α₁ α₂ : Fin 5 → Bool),
      (∀ u, G.IsInput u → 0 < G.cost u) ∧
      X ⊆ U ∧
      (3 : Fin 5) ∈ X ∧
      (∀ u ∈ U \ X, ∀ v : Fin 5, v ∉ U → ¬ G.underlyingGraph.Adj u v) ∧
      (∀ u ∈ U \ X, NeedsWitness G u (α₁ u) → HasWitnessIn G U α₁ u) ∧
      (∀ u ∈ U \ X, NeedsWitness G u (α₂ u) → HasWitnessIn G U α₂ u) ∧
      (∀ u ∈ U, u ∈ G.outputs → α₁ u = true) ∧
      (∀ u ∈ U, u ∈ G.outputs → α₂ u = true) ∧
      (∃ T : SimpleGraph.NiceTree (Fin 5),
        SubtreeEdgeSep G.underlyingGraph T ∧ T.subtreeVerts = U ∧ T.bag = X) ∧
      G.IsLocallyValidPartialEval (U : Set (Fin 5)) α₁ ∧
      G.IsLocallyValidPartialEval (U : Set (Fin 5)) α₂ ∧
      Relation.Acyclic (inducedSubtreeEdge G U α₁) ∧
      Relation.Acyclic (inducedSubtreeEdge G U α₂) ∧
      (∀ x ∈ X, α₁ x = α₂ x) ∧
      trueOnlyKnown G U X α₁ = trueOnlyKnown G U X α₂ ∧
      (∀ x ∈ X, ∀ y ∈ X,
        Relation.TransGen (inducedSubtreeEdge G U α₁) x y ↔
        Relation.TransGen (inducedSubtreeEdge G U α₂) x y) ∧
      partialCost G U α₂ < partialCost G U α₁ ∧
      G.IsOptimalAcyclicEval α₁ ∧
      (∀ β, (∀ u ∈ U, β u = α₂ u) → ¬ G.IsSatisfyingEval β) ∧
      HasWitnessIn G U α₁ 3 ∧ ¬ HasWitnessIn G U α₂ 3 := by
  let G : WeightedCircuit (Fin 5) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 3)⟩
      outputs := {2, 4}
      gate := ![.or, .or, .or, .and, .or]
      cost := ![1, 10, 0, 0, 1] }
  let U : Finset (Fin 5) := {0, 1, 2, 3}
  let X : Finset (Fin 5) := {2, 3}
  let α₁ : Fin 5 → Bool := ![false, true, true, false, true]
  let α₂ : Fin 5 → Bool := ![true, false, true, false, false]
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin4 : G.IsInput 4 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 0 (by simp [G])
  have hval1 : G.IsValidEval α₁ := by
    rw [isValidEval_iff]
    intro u
    rw [isValidAt_iff]
    fin_cases u
    · exact fun h ↦ absurd hin0 h
    · exact fun h ↦ absurd hin1 h
    · exact fun _ ↦ ⟨fun _ ↦ ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩, fun _ ↦ rfl⟩
    · intro _
      change false = true ↔ ∀ v, G.graph.Adj v 3 → α₁ v = true
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, by simp [G], by decide⟩
    · exact fun h ↦ absurd hin4 h
  have hlv1 : G.IsLocallyValidPartialEval (U : Set (Fin 5)) α₁ := by
    rw [isLocallyValidPartialEval_iff]
    intro u _
    exact ⟨α₁, fun _ _ ↦ rfl, (isValidEval_iff G α₁).mp hval1 u⟩
  have hlv2 : G.IsLocallyValidPartialEval (U : Set (Fin 5)) α₂ := by
    rw [isLocallyValidPartialEval_iff]
    intro u hu
    refine ⟨α₂, fun _ _ ↦ rfl, (isValidAt_iff G α₂ u).mpr fun hni ↦ ?_⟩
    fin_cases u
    · exact absurd hin0 hni
    · exact absurd hin1 hni
    · exact ⟨fun _ ↦ ⟨0, Or.inl ⟨rfl, rfl⟩, rfl⟩, fun _ ↦ rfl⟩
    · change false = true ↔ ∀ v, G.graph.Adj v 3 → α₂ v = true
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨4, by simp [G], by decide⟩
    · simp [U] at hu
  have hedge1 : ∀ a b : Fin 5, inducedSubtreeEdge G U α₁ a b ↔ a = 1 ∧ b = 2 := by
    intro a b
    rw [inducedSubtreeEdge_iff, inducedEdge_iff]
    fin_cases a <;> fin_cases b <;> simp [U, G, α₁]
  have hedge2 : ∀ a b : Fin 5, inducedSubtreeEdge G U α₂ a b ↔ a = 0 ∧ b = 2 := by
    intro a b
    rw [inducedSubtreeEdge_iff, inducedEdge_iff]
    fin_cases a <;> fin_cases b <;> simp [U, G, α₂]
  have hacyc1 : Relation.Acyclic (inducedSubtreeEdge G U α₁) := by
    refine ⟨fun u hu ↦ ?_⟩
    cases hu with
    | single h => have := (hedge1 u u).mp h; omega
    | @tail b _ hprev h1 =>
      have := (hedge1 b u).mp h1
      cases hprev with
      | single h0 => have := (hedge1 u b).mp h0; omega
      | tail _ h0 => have := (hedge1 _ b).mp h0; omega
  have hacyc2 : Relation.Acyclic (inducedSubtreeEdge G U α₂) := by
    refine ⟨fun u hu ↦ ?_⟩
    cases hu with
    | single h => have := (hedge2 u u).mp h; omega
    | @tail b _ hprev h1 =>
      have := (hedge2 b u).mp h1
      cases hprev with
      | single h0 => have := (hedge2 u b).mp h0; omega
      | tail _ h0 => have := (hedge2 _ b).mp h0; omega
  have hreach_empty1 : ∀ x ∈ X, ∀ y ∈ X, ¬ Relation.TransGen (inducedSubtreeEdge G U α₁) x y := by
    intro x hx y hy h
    have hx1 : ∀ z, Relation.TransGen (inducedSubtreeEdge G U α₁) x z → x = 1 := by
      intro z hz
      induction hz with
      | single hs => exact ((hedge1 x _).mp hs).1
      | tail _ _ ih => exact ih
    have := hx1 y h
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hreach_empty2 : ∀ x ∈ X, ∀ y ∈ X, ¬ Relation.TransGen (inducedSubtreeEdge G U α₂) x y := by
    intro x hx y hy h
    have hx0 : ∀ z, Relation.TransGen (inducedSubtreeEdge G U α₂) x z → x = 0 := by
      intro z hz
      induction hz with
      | single hs => exact ((hedge2 x _).mp hs).1
      | tail _ _ ih => exact ih
    have := hx0 y h
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hpc1 : partialCost G U α₁ = 10 := by
    classical
    rw [partialCost_eq_sum_ite]
    simp [U, hin0, hin1, hnin2, hnin3, G, α₁]
  have hpc2 : partialCost G U α₂ = 1 := by
    classical
    rw [partialCost_eq_sum_ite]
    simp [U, hin0, hin1, hnin2, hnin3, G, α₂]
  have hcost_eq : ∀ β : Fin 5 → Bool, G.evalCost β =
      (if β 0 = true then (1 : ℝ) else 0) +
      (if β 1 = true then 10 else 0) +
      (if β 4 = true then 1 else 0) := by
    intro β; classical
    rw [evalCost_eq_sum_ite, Fin.sum_univ_five]
    simp [hin0, hin1, hin4, hnin2, hnin3, G, add_assoc]
  have hopt1 : G.IsOptimalAcyclicEval α₁ := by
    rw [isOptimalAcyclicEval_iff]
    refine ⟨(isSatisfyingEval_iff G α₁).mpr ⟨hval1, (satisfies_iff G α₁).mpr fun u hu ↦ by
        rcases hu with rfl | rfl <;> rfl⟩, ?_, fun β hβsat hβacyc ↦ ?_⟩
    · rw [isAcyclicEval_iff]
      have hstep : ∀ {a b : Fin 5}, G.inducedEdge α₁ a b → a = 1 ∧ b = 2 := by
        intro a b h
        have h' := (inducedEdge_iff G α₁).mp h
        fin_cases a <;> fin_cases b <;> simp [G, α₁] at h'
        exact ⟨rfl, rfl⟩
      intro u hu
      cases hu with
      | single h => have := hstep h; omega
      | tail hprev h =>
        have := hstep h
        cases hprev with
        | single h0 => have := hstep h0; omega
        | tail _ h0 => have := hstep h0; omega
    · have hβ2 : β 2 = true := (satisfies_iff G β).mp hβsat.satisfies 2 (Or.inl rfl)
      have hβ4 : β 4 = true := (satisfies_iff G β).mp hβsat.satisfies 4 (Or.inr rfl)
      have hβ0 : β 0 = false := by
        cases h0 : β 0 with
        | false => rfl
        | true =>
          have hβ3 : β 3 = true :=
            (hβsat.valid.and_iff hnin3 rfl).mpr fun v hv ↦ by
              fin_cases v <;> simp [G] at hv
              · exact h0
              · exact hβ2
              · exact hβ4
          have hcyc : Relation.TransGen (G.inducedEdge β) 2 2 :=
            Relation.TransGen.head ((inducedEdge_iff G β).mpr ⟨hβ2, hβ3, by simp [G]⟩)
              (Relation.TransGen.single ((inducedEdge_iff G β).mpr ⟨hβ3, hβ2, by simp [G]⟩))
          exact absurd hcyc ((isAcyclicEval_iff G β).mp hβacyc 2)
      have hβ3 : β 3 = false := by
        cases h3 : β 3 with
        | false => rfl
        | true =>
          have := (hβsat.valid.and_iff hnin3 rfl).mp h3 0 (by simp [G])
          rw [hβ0] at this; cases this
      have hβ1 : β 1 = true := by
        obtain ⟨v, hv, hβv⟩ := (hβsat.valid.or_iff hnin2 rfl).mp hβ2
        fin_cases v <;> simp [G] at hv
        · change β 0 = true at hβv; rw [hβ0] at hβv; cases hβv
        · exact hβv
        · change β 3 = true at hβv; rw [hβ3] at hβv; cases hβv
      rw [hcost_eq, hcost_eq]; simp [α₁, hβ0, hβ1, hβ4]
  have hsep : ∀ u ∈ U \ X, ∀ v : Fin 5, v ∉ U → ¬ G.underlyingGraph.Adj u v := by
    intro u hu v hv hadj
    rw [underlyingGraph_adj_iff] at hadj
    rcases hadj.2 with h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [U, X] at hu hv
  have hwit1 : ∀ u ∈ U \ X, NeedsWitness G u (α₁ u) → HasWitnessIn G U α₁ u := by
    intro u hu hnw
    rw [needsWitness_iff] at hnw
    fin_cases u <;> simp [U, X] at hu
    · exact absurd hin0 hnw.1
    · exact absurd hin1 hnw.1
  have hwit2 : ∀ u ∈ U \ X, NeedsWitness G u (α₂ u) → HasWitnessIn G U α₂ u := by
    intro u hu hnw
    rw [needsWitness_iff] at hnw
    fin_cases u <;> simp [U, X] at hu
    · exact absurd hin0 hnw.1
    · exact absurd hin1 hnw.1
  let T : SimpleGraph.NiceTree (Fin 5) :=
    .forget 1 (.introduce 1 (.forget 0 (.introduce 0 (.introduce 3 (.introduce 2 .leaf)))))
  have hT_sub : T.subtreeVerts = U := by decide
  have hT_bag : T.bag = X := by decide
  have hT_sep : SubtreeEdgeSep G.underlyingGraph T := by
    rw [subtreeEdgeSep_iff]
    refine ⟨by decide, fun u hu v huv ↦ ?_, fun u v huv hu hv ↦ ?_⟩
    · rw [hT_sub, hT_bag] at hu
      rw [hT_sub]
      by_contra hvU
      exact hsep u hu v hvU huv
    · rw [hT_sub] at hu hv
      rw [underlyingGraph_adj_iff] at huv
      have h123 : insert 1 (SimpleGraph.NiceTree.forget 0
          (.introduce 0 (.introduce 3 (.introduce 2 .leaf)))).bag =
          ({1, 2, 3} : Finset (Fin 5)) := by
        decide
      have h023 : insert 0 (SimpleGraph.NiceTree.introduce 3 (.introduce 2 .leaf)).bag =
          ({0, 2, 3} : Finset (Fin 5)) := by
        decide
      have hcov : ({u, v} : Finset (Fin 5)) ⊆ {1, 2, 3} ∨
          ({u, v} : Finset (Fin 5)) ⊆ {0, 2, 3} := by
        rcases huv.2 with h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | (simp [U] at hu hv; done) | decide
      rcases hcov with h | h
      · exact Or.inr (Or.inl (by rw [h123]; exact h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h023]; exact h))))
  refine ⟨G, U, X, α₁, α₂, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3
      · norm_num [G],
    by decide, by decide, hsep, hwit1, hwit2,
    fun u hu huo ↦ by fin_cases u <;> simp [U, G, α₁] at hu huo ⊢,
    fun u hu huo ↦ by fin_cases u <;> simp [U, G, α₂] at hu huo ⊢,
    ⟨T, hT_sep, hT_sub, hT_bag⟩,
    hlv1, hlv2, hacyc1, hacyc2,
    fun x hx ↦ by
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl, ?_,
    fun x hx y hy ↦ ⟨fun h ↦ absurd h (hreach_empty1 x hx y hy),
      fun h ↦ absurd h (hreach_empty2 x hx y hy)⟩,
    by rw [hpc1, hpc2]; norm_num, hopt1, ?_, ?_, ?_⟩
  · ext x
    simp only [trueOnlyKnown, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hx1, _⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by simp [X], rfl, Or.inr (Or.inr ⟨rfl, 0, by simp [U], Or.inl ⟨rfl, rfl⟩, rfl⟩)⟩
      · simp [α₁] at hx1
    · rintro ⟨hx, hx2, _⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by simp [X], rfl,
          Or.inr (Or.inr ⟨rfl, 1, by simp [U], Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩)⟩
      · simp [α₂] at hx2
  · intro β hβU hβsat
    have hβ0 : β 0 = true := hβU 0 (by simp [U])
    have hβ2 : β 2 = true := hβU 2 (by simp [U])
    have hβ3 : β 3 = false := hβU 3 (by simp [U])
    have hβ4 : β 4 = true := (satisfies_iff G β).mp hβsat.satisfies 4 (Or.inr rfl)
    have h3t : β 3 = true := (hβsat.valid.and_iff hnin3 rfl).mpr fun v hv ↦ by
      fin_cases v <;> simp [G] at hv
      · exact hβ0
      · exact hβ2
      · exact hβ4
    rw [hβ3] at h3t; cases h3t
  · rw [hasWitnessIn_iff]
    exact ⟨0, by simp [U], by simp [G], rfl⟩
  · rw [hasWitnessIn_iff]
    rintro ⟨v, hvU, hv, hαv⟩
    fin_cases v <;> simp [U, G, α₂] at hvU hv hαv

/-! ### Proposition 4.1, Rule 1 counterexamples (`main.tex:323`) -/

/-- **Proposition 4.1, Rule 1 counterexample (unreachable cycle, `main.tex:323`)**: on a 4-vertex
strictly positive-cost circuit where unreachable vertices `{2, 3}` form a cycle fed by the sole
input `0`, `G` has no acyclic satisfying evaluation while deleting `V \ G.reachOutputs` produces
a circuit with an acyclic satisfying evaluation. -/
theorem rule1_counterexample_unreachable_cycle :
    ∃ (G : WeightedCircuit (Fin 4)),
      (∀ u, G.IsInput u → 0 < G.cost u) ∧
      (2 ∉ G.reachOutputs ∧ 3 ∉ G.reachOutputs) ∧
      (∀ α, ¬ (G.IsSatisfyingEval α ∧ G.IsAcyclicEval α)) ∧
      (∃ α', (G.inducedSubcircuit G.reachOutputs).IsSatisfyingEval α' ∧
        (G.inducedSubcircuit G.reachOutputs).IsAcyclicEval α') := by
  let G : WeightedCircuit (Fin 4) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)⟩
      outputs := {1}
      gate := ![.or, .or, .or, .or]
      cost := ![1, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin1 : ¬ G.IsInput 1 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 2 (by simp [G])
  have htrap : ∀ x : Fin 4, Relation.ReflTransGen G.graph.Adj 2 x → x = 2 ∨ x = 3 := by
    intro x h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ h1 ih =>
      rcases ih with rfl | rfl <;> (fin_cases c <;> simp [G] at h1 ⊢)
  have htrap3 : ∀ x : Fin 4, Relation.ReflTransGen G.graph.Adj 3 x → x = 2 ∨ x = 3 := by
    intro x h
    induction h with
    | refl => exact Or.inr rfl
    | @tail b c _ h1 ih =>
      rcases ih with rfl | rfl <;> (fin_cases c <;> simp [G] at h1 ⊢)
  have h2_not : (2 : Fin 4) ∉ G.reachOutputs := by
    rw [mem_reachOutputs_iff]
    rintro ⟨y, hy, hp⟩
    have hy1 : y = 1 := hy; subst hy1
    rcases htrap 1 hp with h | h <;> cases h
  have h3_not : (3 : Fin 4) ∉ G.reachOutputs := by
    rw [mem_reachOutputs_iff]
    rintro ⟨y, hy, hp⟩
    have hy1 : y = 1 := hy; subst hy1
    rcases htrap3 1 hp with h | h <;> cases h
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · exact absurd hu hnin1
      · exact absurd hu hnin2
      · exact absurd hu hnin3,
    ⟨h2_not, h3_not⟩, ?_, ?_⟩
  · rintro α ⟨hsat, hacyc⟩
    have hα1 : α 1 = true := (satisfies_iff G α).mp hsat.satisfies 1 rfl
    have hα0 : α 0 = true := by
      obtain ⟨v, hv, hαv⟩ := (hsat.valid.or_iff hnin1 rfl).mp hα1
      fin_cases v <;> simp [G] at hv; exact hαv
    have hα2 : α 2 = true :=
      (hsat.valid.or_iff hnin2 rfl).mpr ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), hα0⟩
    have hα3 : α 3 = true :=
      (hsat.valid.or_iff hnin3 rfl).mpr ⟨2, by simp [G], hα2⟩
    have hcyc : Relation.TransGen (G.inducedEdge α) 2 2 :=
      Relation.TransGen.head ((inducedEdge_iff G α).mpr ⟨hα2, hα3, by simp [G]⟩)
        (Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hα3, hα2, by simp [G]⟩))
    exact (isAcyclicEval_iff G α).mp hacyc 2 hcyc
  · let G' := G.inducedSubcircuit G.reachOutputs
    let α' : {x : Fin 4 // x ∈ G.reachOutputs} → Bool := fun _ ↦ true
    refine ⟨α', (isSatisfyingEval_iff G' α').mpr
      ⟨(isValidEval_iff G' α').mpr fun x ↦ (isValidAt_iff G' α' x).mpr fun hx ↦ ?_,
       (satisfies_iff G' α').mpr fun _ _ ↦ rfl⟩, ?_⟩
    · have h0r : (0 : Fin 4) ∈ G.reachOutputs :=
        (mem_reachOutputs_iff G).mpr ⟨1, rfl, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)⟩
      rcases x with ⟨v, hv⟩
      rw [inducedSubcircuit_gate]
      fin_cases v
      · exact absurd ((isInput_iff G').mpr fun w hw ↦
          (isInput_iff G).mp hin0 w.1 ((inducedSubcircuit_adj ..).mp hw)) hx
      · exact ⟨fun _ ↦ ⟨⟨0, h0r⟩, (inducedSubcircuit_adj ..).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩,
          fun _ ↦ rfl⟩
      · exact absurd hv h2_not
      · exact absurd hv h3_not
    · rw [isAcyclicEval_iff]
      have h1 : ∀ {a b : {y : Fin 4 // y ∈ G.reachOutputs}},
          G'.inducedEdge α' a b → a.1 = 0 ∧ b.1 = 1 := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have hadj := (inducedSubcircuit_adj ..).mp ((inducedEdge_iff G' α').mp h).2.2
        fin_cases a <;> fin_cases b <;> simp [G] at hadj
        · exact ⟨rfl, rfl⟩
        · exact absurd hb h2_not
        · exact absurd ha h2_not
        · exact absurd ha h3_not
      intro x hx
      cases hx with
      | single h => have := h1 h; omega
      | tail hprev h =>
        have := h1 h
        cases hprev with
        | single h0 => have := h1 h0; omega
        | tail _ h0 => have := h1 h0; omega

/-- **Proposition 4.1, Rule 1 counterexample (negative input cost, `main.tex:323`)**: deleting an
unreachable input vertex `0` of cost `-5` changes the optimal acyclic cost from `-4` to `1`. -/
theorem rule1_counterexample_negative_cost :
    ∃ (G : WeightedCircuit (Fin 2)),
      (0 : Fin 2) ∉ G.reachOutputs ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = -4) ∧
      (∃ α', (G.deleteVertex 0).IsOptimalAcyclicEval α' ∧
        (G.deleteVertex 0).evalCost α' = 1) := by
  let G : WeightedCircuit (Fin 2) :=
    { graph := ⟨fun _ _ ↦ False⟩
      outputs := {1}
      gate := ![.or, .or]
      cost := ![-5, 1] }
  have hin : ∀ u : Fin 2, G.IsInput u := fun _ ↦ (isInput_iff G).mpr fun _ h ↦ h
  have h0_not : (0 : Fin 2) ∉ G.reachOutputs := by
    rw [mem_reachOutputs_iff]
    rintro ⟨y, hy, hp⟩
    have hy1 : y = 1 := hy; subst hy1
    cases hp with
    | tail _ h => cases h
  refine ⟨G, h0_not, ?_, ?_⟩
  · let α : Fin 2 → Bool := ![true, true]
    have hcostα : G.evalCost α = -4 := by
      classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_two]
      simp [hin, G, α]; norm_num
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun h ↦ absurd (hin u) h,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 1 from hu]; rfl⟩,
       (isAcyclicEval_iff G α).mpr fun u hu ↦ by
        cases hu with
        | single h => exact ((inducedEdge_iff G α).mp h).2.2
        | tail _ h => exact ((inducedEdge_iff G α).mp h).2.2,
       fun β hβsat _ ↦ ?_⟩, hcostα⟩
    have hβ1 : β 1 = true := (satisfies_iff G β).mp hβsat.satisfies 1 rfl
    have hcostβ : G.evalCost β = (if β 0 = true then (-5 : ℝ) else 0) + 1 := by
      classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_two]
      simp [hin, G, hβ1]
    rw [hcostα, hcostβ]
    cases β 0 <;> norm_num
  · let G' := G.deleteVertex 0
    let α' : {x : Fin 2 // x ≠ 0} → Bool := fun _ ↦ true
    have hin' : ∀ x : {y : Fin 2 // y ≠ 0}, G'.IsInput x := fun _ ↦
      (isInput_iff G').mpr fun _ h ↦ (deleteVertex_adj ..).mp h
    have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x
      · exact absurd rfl hx
      · simp
    have hcostα' : G'.evalCost α' = 1 := by
      classical
      rw [evalCost_eq_sum_ite, huniv, Finset.sum_singleton]
      simp only [hin', true_and, α', ↓reduceIte]
      rw [show G'.cost ⟨1, by decide⟩ = G.cost 1 from deleteVertex_cost G 0 ⟨1, by decide⟩]; rfl
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun h ↦ absurd (hin' u) h,
         (satisfies_iff G' α').mpr fun _ _ ↦ rfl⟩,
       (isAcyclicEval_iff G' α').mpr fun u hu ↦ by
        cases hu with
        | single h => exact (deleteVertex_adj ..).mp ((inducedEdge_iff G' α').mp h).2.2
        | tail _ h => exact (deleteVertex_adj ..).mp ((inducedEdge_iff G' α').mp h).2.2,
       fun β' hβ'sat _ ↦ ?_⟩, hcostα'⟩
    have hβ'1 : β' ⟨1, by decide⟩ = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies ⟨1, by decide⟩ ((deleteVertex_outputs ..).mpr rfl)
    have hcostβ' : G'.evalCost β' = 1 := by
      classical
      rw [evalCost_eq_sum_ite, huniv, Finset.sum_singleton]
      simp only [hin', hβ'1, and_self, ↓reduceIte]
      rw [show G'.cost ⟨1, by decide⟩ = G.cost 1 from deleteVertex_cost G 0 ⟨1, by decide⟩]; rfl
    rw [hcostα', hcostβ']

/-! ### Proposition 4.1, Rule 3 counterexample (`main.tex:327`) -/

/-- **Proposition 4.1, Rule 3 counterexample (`main.tex:327`)**: contracting `(v, u) = (2, 3)` where
`v` has out-degree `1`, `g(v) = g(u) = OR`, and `v ∈ V_out` drops the optimal acyclic cost from
`10` to `1` even when the merged vertex `u` inherits the output status of `v`. -/
theorem rule3_counterexample_output :
    ∃ (G : WeightedCircuit (Fin 4)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      ¬ G.IsInput 2 ∧ G.graph.Adj 2 3 ∧ (∀ w, G.graph.Adj 2 w → w = 3) ∧
      G.gate 2 = G.gate 3 ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = 10) ∧
      (let G' := G.contractSameGate 2 3
       let G'_inh : WeightedCircuit {x : Fin 4 // x ≠ 2} :=
         { G' with outputs := G'.outputs ∪ {⟨3, by decide⟩} }
       (∃ α', G'_inh.IsOptimalAcyclicEval α' ∧ G'_inh.evalCost α' = 1)) := by
  let G : WeightedCircuit (Fin 4) :=
    { graph := ⟨fun a b ↦ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3)⟩
      outputs := {2}
      gate := ![.or, .or, .or, .or]
      cost := ![10, 1, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hG_acyc : ∀ α : Fin 4 → Bool, G.IsAcyclicEval α :=
    acyclic_of_rank (fun x : Fin 4 ↦ x.val) fun a b hadj ↦ by
      fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3,
    hnin2, Or.inr (Or.inl ⟨rfl, rfl⟩), fun w hw ↦ by fin_cases w <;> simp [G] at hw; rfl, rfl,
    ?_, ?_⟩
  · let α : Fin 4 → Bool := ![true, false, true, true]
    have hcostα : G.evalCost α = 10 := by
      classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_four]
      simp [hin0, hin1, hnin2, hnin3, G, α]
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun hu ↦ by
          fin_cases u
          · exact absurd hin0 hu
          · exact absurd hin1 hu
          · exact ⟨fun _ ↦ ⟨0, Or.inl ⟨rfl, rfl⟩, rfl⟩, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩, fun _ ↦ rfl⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 2 from hu]; rfl⟩,
       hG_acyc α, fun β hβsat _ ↦ ?_⟩, hcostα⟩
    have hβ2 : β 2 = true := (satisfies_iff G β).mp hβsat.satisfies 2 rfl
    have hβ0 : β 0 = true := by
      obtain ⟨v, hv, hβv⟩ := (hβsat.valid.or_iff hnin2 rfl).mp hβ2
      fin_cases v <;> simp [G] at hv; exact hβv
    have hcostβ : G.evalCost β = 10 + if β 1 = true then 1 else 0 := by
      classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_four]
      simp [hin0, hin1, hnin2, hnin3, G, hβ0]
    rw [hcostα, hcostβ]; cases β 1 <;> norm_num
  · intro G' G'_inh
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    have hin0' : G'_inh.IsInput ⟨0, h02⟩ := by
      rw [isInput_iff]
      rintro ⟨w, hw⟩ h
      have h' := (contractSameGate_adj G 2 3 ⟨w, hw⟩ ⟨0, h02⟩).mp h
      fin_cases w <;> simp [G] at h'
    have hin1' : G'_inh.IsInput ⟨1, h12⟩ := by
      rw [isInput_iff]
      rintro ⟨w, hw⟩ h
      have h' := (contractSameGate_adj G 2 3 ⟨w, hw⟩ ⟨1, h12⟩).mp h
      fin_cases w <;> simp [G] at h'
    have hnin3' : ¬ G'_inh.IsInput ⟨3, h32⟩ := fun h ↦
      (isInput_iff G'_inh).mp h ⟨1, h12⟩
        ((contractSameGate_adj G 2 3 ⟨1, h12⟩ ⟨3, h32⟩).mpr (by simp [G]))
    have hacyc' : ∀ β' : {x : Fin 4 // x ≠ 2} → Bool, G'_inh.IsAcyclicEval β' :=
      acyclic_of_rank (fun x : {y : Fin 4 // y ≠ 2} ↦ x.1.val) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have hadj := (contractSameGate_adj G 2 3 ⟨a, ha⟩ ⟨b, hb⟩).mp h
        fin_cases a <;> fin_cases b <;> simp [G] at hadj ha hb <;> (dsimp only; decide))
    let α' : {x : Fin 4 // x ≠ 2} → Bool := fun x ↦ decide (x.1 = 1 ∨ x.1 = 3)
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 2}) =
        {⟨0, h02⟩, ⟨1, h12⟩, ⟨3, h32⟩} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
    have hcost0' : G'_inh.cost ⟨0, h02⟩ = 10 := contractSameGate_cost G 2 3 ⟨0, h02⟩
    have hcost1' : G'_inh.cost ⟨1, h12⟩ = 1 := contractSameGate_cost G 2 3 ⟨1, h12⟩
    have hcost_eq : ∀ β' : {x : Fin 4 // x ≠ 2} → Bool,
        G'_inh.evalCost β' =
          (if β' ⟨0, h02⟩ = true then (10 : ℝ) else 0) +
          (if β' ⟨1, h12⟩ = true then 1 else 0) := by
      intro β'; classical
      rw [evalCost_eq_sum_ite, huniv]
      rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
      simp only [hin0', hin1', hnin3', true_and, false_and, ↓reduceIte, add_zero, hcost0', hcost1']
    have hcostα' : G'_inh.evalCost α' = 1 := by rw [hcost_eq]; simp [α']
    refine ⟨α', (isOptimalAcyclicEval_iff G'_inh α').mpr
      ⟨(isSatisfyingEval_iff G'_inh α').mpr
        ⟨(isValidEval_iff G'_inh α').mpr fun ⟨x, hx⟩ ↦ (isValidAt_iff G'_inh α' ⟨x, hx⟩).mpr
          fun hni ↦ by
            have hgx : G'_inh.gate ⟨x, hx⟩ = G.gate x := contractSameGate_gate G 2 3 ⟨x, hx⟩
            rw [hgx]
            fin_cases x
            · exact absurd hin0' hni
            · exact absurd hin1' hni
            · exact absurd rfl hx
            · exact ⟨fun _ ↦ ⟨⟨1, h12⟩,
                (contractSameGate_adj G 2 3 ⟨1, h12⟩ ⟨3, h32⟩).mpr (by simp [G]),
                rfl⟩, fun _ ↦ rfl⟩,
         (satisfies_iff G'_inh α').mpr fun ⟨x, hx⟩ hxo ↦ by
           rcases hxo with h1 | h2
           · have := (contractSameGate_outputs G 2 3 ⟨x, hx⟩).mp h1
             have hx2 : x = 2 := this
             exact absurd hx2 hx
           · have hx3 : x = 3 := congrArg Subtype.val h2
             simp [α', hx3]⟩,
       hacyc' α', fun β' hβ'sat _ ↦ ?_⟩, hcostα'⟩
    have hβ'3 : β' ⟨3, h32⟩ = true :=
      (satisfies_iff G'_inh β').mp hβ'sat.satisfies ⟨3, h32⟩ (Or.inr rfl)
    have hor : β' ⟨0, h02⟩ = true ∨ β' ⟨1, h12⟩ = true := by
      obtain ⟨⟨w, hw⟩, hwadj, hβ'w⟩ :=
        (hβ'sat.valid.or_iff hnin3' (contractSameGate_gate G 2 3 ⟨3, h32⟩)).mp hβ'3
      have hwadj' := (contractSameGate_adj G 2 3 ⟨w, hw⟩ ⟨3, h32⟩).mp hwadj
      fin_cases w <;> simp [G] at hwadj' hw
      · exact Or.inl hβ'w
      · exact Or.inr hβ'w
    rw [hcostα', hcost_eq]
    rcases hor with h0 | h1
    · rw [h0]; cases β' ⟨1, h12⟩ <;> norm_num
    · rw [h1]; cases β' ⟨0, h02⟩ <;> norm_num

/-! ### Proposition 4.1, Rule 4 counterexamples (`main.tex:329`) -/

/-- **Proposition 4.1, Rule 4 counterexample (unconstrained `g(wₙ)`, `main.tex:329`)**: the literal
statement requires `g(v) = g(w₁) = … = g(w_{n-1}) = g(u)`, leaving `g(wₙ)` unconstrained. For
`n = 1` with `g(v) = g(u) = OR` and `g(w₁) = AND` on a 5-vertex strictly positive-cost DAG,
deleting `(v, u)` increases the optimal acyclic cost from `1` to `11`. -/
theorem rule4_counterexample_missing_last_gate :
    ∃ (G : WeightedCircuit (Fin 5)),
      (∀ u, G.IsInput u → 0 < G.cost u) ∧
      G.graph.Adj 2 4 ∧ G.graph.Adj 2 3 ∧ G.graph.Adj 3 4 ∧
      ¬ G.IsInput 2 ∧ G.gate 2 = G.gate 4 ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = 1) ∧
      (∃ α', (G.deleteEdge 2 4).IsOptimalAcyclicEval α' ∧
        (G.deleteEdge 2 4).evalCost α' = 11) := by
  let G : WeightedCircuit (Fin 5) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨
        (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4)⟩
      outputs := {4}
      gate := ![.or, .or, .or, .and, .or]
      cost := ![1, 10, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hnin4 : ¬ G.IsInput 4 := fun h ↦ (isInput_iff G).mp h 3 (by simp [G])
  have hG_acyc : ∀ (H : WeightedCircuit (Fin 5)),
      (∀ a b, H.graph.Adj a b → a.val < b.val) → ∀ α, H.IsAcyclicEval α := by
    intro H hlt α; rw [isAcyclicEval_iff]
    have htr : ∀ {a b : Fin 5}, Relation.TransGen (H.inducedEdge α) a b → a.val < b.val := by
      intro a b h
      induction h with
      | single h1 => exact hlt _ _ ((inducedEdge_iff H α).mp h1).2.2
      | tail _ h1 ih => exact ih.trans (hlt _ _ ((inducedEdge_iff H α).mp h1).2.2)
    intro u hu; exact lt_irrefl _ (htr hu)
  have hG_lt : ∀ a b : Fin 5, G.graph.Adj a b → a.val < b.val := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [G] at h <;> decide
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3
      · exact absurd hu hnin4,
    by simp [G], by simp [G], by simp [G], hnin2, rfl, ?_, ?_⟩
  · let α : Fin 5 → Bool := ![true, false, true, false, true]
    have hcost_eq : ∀ β : Fin 5 → Bool, G.evalCost β =
        (if β 0 = true then (1 : ℝ) else 0) + (if β 1 = true then 10 else 0) := by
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
          · change false = true ↔ ∀ v, G.graph.Adj v 3 → α v = true
            simp only [Bool.false_eq_true, false_iff, not_forall]
            exact ⟨1, by simp [G], by decide⟩
          · exact ⟨fun _ ↦ ⟨2, by simp [G], rfl⟩, fun _ ↦ rfl⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 4 from hu]; rfl⟩,
       hG_acyc G hG_lt α, fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq]; simp [α]⟩
    have hβ4 : β 4 = true := (satisfies_iff G β).mp hβsat.satisfies 4 rfl
    have hβ2 : β 2 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin4 rfl).mp hβ4
      fin_cases w <;> simp [G] at hw
      · exact hβw
      · exact (hβsat.valid.and_iff hnin3 rfl).mp hβw 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hβ0 : β 0 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin2 rfl).mp hβ2
      fin_cases w <;> simp [G] at hw; exact hβw
    rw [hcost_eq, hcost_eq]; simp [α, hβ0]; cases β 1 <;> norm_num
  · let G' := G.deleteEdge 2 4
    have hin0' : G'.IsInput 0 := (isInput_iff G').mpr fun w h ↦
      (isInput_iff G).mp hin0 w ((deleteEdge_adj ..).mp h).1
    have hin1' : G'.IsInput 1 := (isInput_iff G').mpr fun w h ↦
      (isInput_iff G).mp hin1 w ((deleteEdge_adj ..).mp h).1
    have hnin2' : ¬ G'.IsInput 2 := fun h ↦
      (isInput_iff G').mp h 0 ((deleteEdge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    have hnin3' : ¬ G'.IsInput 3 := fun h ↦
      (isInput_iff G').mp h 2 ((deleteEdge_adj ..).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩)
    have hnin4' : ¬ G'.IsInput 4 := fun h ↦
      (isInput_iff G').mp h 3 ((deleteEdge_adj ..).mpr ⟨by simp [G], by decide⟩)
    let α' : Fin 5 → Bool := ![true, true, true, true, true]
    have hcost_eq' : ∀ β : Fin 5 → Bool, G'.evalCost β =
        (if β 0 = true then (1 : ℝ) else 0) + (if β 1 = true then 10 else 0) := by
      intro β; classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_five]
      have hc0 : G'.cost 0 = 1 := deleteEdge_cost G 2 4 0
      have hc1 : G'.cost 1 = 10 := deleteEdge_cost G 2 4 1
      simp only [hin0', hin1', hnin2', hnin3', hnin4', true_and, false_and, ↓reduceIte, add_zero,
        hc0, hc1]
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun hu ↦ by
          rw [deleteEdge_gate]
          fin_cases u
          · exact absurd hin0' hu
          · exact absurd hin1' hu
          · exact ⟨fun _ ↦ ⟨0, (deleteEdge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩, rfl⟩,
              fun _ ↦ rfl⟩
          · exact ⟨fun _ w _ ↦ by fin_cases w <;> rfl, fun _ ↦ rfl⟩
          · exact ⟨fun _ ↦ ⟨3, (deleteEdge_adj ..).mpr ⟨by simp [G], by decide⟩, rfl⟩,
              fun _ ↦ rfl⟩,
         (satisfies_iff G' α').mpr fun u hu ↦ by
           rw [deleteEdge_outputs] at hu; rw [show u = 4 from hu]; rfl⟩,
       hG_acyc G' (fun a b h ↦ hG_lt a b ((deleteEdge_adj ..).mp h).1) α',
       fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq']; norm_num [α']⟩
    have hβ4 : β 4 = true :=
      (satisfies_iff G' β).mp hβsat.satisfies 4 (by rw [deleteEdge_outputs]; rfl)
    have hβ3 : β 3 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin4' (deleteEdge_gate ..)).mp hβ4
      rw [deleteEdge_adj] at hw; fin_cases w <;> simp [G] at hw; exact hβw
    have hβ1 : β 1 = true :=
      (hβsat.valid.and_iff hnin3' (deleteEdge_gate ..)).mp hβ3 1
        ((deleteEdge_adj ..).mpr ⟨by simp [G], by decide⟩)
    have hβ2 : β 2 = true :=
      (hβsat.valid.and_iff hnin3' (deleteEdge_gate ..)).mp hβ3 2
        ((deleteEdge_adj ..).mpr ⟨by simp [G], by decide⟩)
    have hβ0 : β 0 = true := by
      obtain ⟨w, hw, hβw⟩ := (hβsat.valid.or_iff hnin2' (deleteEdge_gate ..)).mp hβ2
      rw [deleteEdge_adj] at hw; fin_cases w <;> simp [G] at hw; exact hβw
    rw [hcost_eq', hcost_eq']; simp [α', hβ0, hβ1]

/-- **Proposition 4.1, Rule 4 counterexample (path reusing `(v, u)`, `main.tex:329`)**: if the
bypassing same-gate path in `G` is allowed to reuse `(v, u)` itself (`1 → 2 → 1 → 2`), deleting
`(1, 2)` turns an unsatisfiable cyclic circuit into a satisfiable one. -/
theorem rule4_counterexample_reused_edge :
    ∃ (G : WeightedCircuit (Fin 3)),
      (∀ u, G.IsInput u → 0 < G.cost u) ∧
      G.graph.Adj 1 2 ∧ G.graph.Adj 2 1 ∧ G.gate 1 = G.gate 2 ∧
      (∀ α, ¬ (G.IsSatisfyingEval α ∧ G.IsAcyclicEval α)) ∧
      (∃ α', (G.deleteEdge 1 2).IsSatisfyingEval α' ∧ (G.deleteEdge 1 2).IsAcyclicEval α') := by
  let G : WeightedCircuit (Fin 3) :=
    { graph := ⟨fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)⟩
      outputs := {2}
      gate := ![.or, .or, .or]
      cost := ![1, 1, 1] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨G, fun u _ ↦ by fin_cases u <;> norm_num [G],
    Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, ?_, ?_⟩
  · rintro α ⟨hsat, hacyc⟩
    have hα2 : α 2 = true := (satisfies_iff G α).mp hsat.satisfies 2 rfl
    have hα1 : α 1 = true := by
      obtain ⟨w, hw, hαw⟩ := (hsat.valid.or_iff hnin2 rfl).mp hα2
      fin_cases w <;> simp [G] at hw; exact hαw
    have hcyc : Relation.TransGen (G.inducedEdge α) 1 1 :=
      Relation.TransGen.head ((inducedEdge_iff G α).mpr ⟨hα1, hα2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        (Relation.TransGen.single
          ((inducedEdge_iff G α).mpr ⟨hα2, hα1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
    exact (isAcyclicEval_iff G α).mp hacyc 1 hcyc
  · let G' := G.deleteEdge 1 2
    let α' : Fin 3 → Bool := ![false, true, true]
    have hin0' : G'.IsInput 0 := (isInput_iff G').mpr fun w h ↦
      (isInput_iff G).mp hin0 w ((deleteEdge_adj ..).mp h).1
    have hin2' : G'.IsInput 2 := (isInput_iff G').mpr fun w h ↦ by
      rw [deleteEdge_adj] at h; fin_cases w <;> simp [G] at h
    refine ⟨α', (isSatisfyingEval_iff G' α').mpr
      ⟨(isValidEval_iff G' α').mpr fun u ↦ (isValidAt_iff G' α' u).mpr fun hu ↦ by
        rw [deleteEdge_gate]
        fin_cases u
        · exact absurd hin0' hu
        · exact ⟨fun _ ↦ ⟨2, (deleteEdge_adj ..).mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩, rfl⟩,
            fun _ ↦ rfl⟩
        · exact absurd hin2' hu,
       (satisfies_iff G' α').mpr fun u hu ↦ by
         rw [deleteEdge_outputs] at hu; rw [show u = 2 from hu]; rfl⟩, ?_⟩
    rw [isAcyclicEval_iff]
    have hstep : ∀ {a b : Fin 3}, G'.inducedEdge α' a b → a = 2 ∧ b = 1 := by
      intro a b h
      have h' := (inducedEdge_iff G' α').mp h
      rw [deleteEdge_adj] at h'
      fin_cases a <;> fin_cases b <;> simp [G, α'] at h'
      exact ⟨rfl, rfl⟩
    intro u hu
    cases hu with
    | single h => have := hstep h; omega
    | tail hprev h =>
      have := hstep h
      cases hprev with
      | single h0 => have := hstep h0; omega
      | tail _ h0 => have := hstep h0; omega

/-! ### Proposition 4.1, Rule 6 counterexamples (`main.tex:333`) -/

/-- **Proposition 4.1, Rule 6 counterexample (forced cycle without dedicated input,
`main.tex:333`)**: even when `v₁ ∉ G.outputs` and its sole out-neighbor `u` is an OR gate with
another input `0`, deleting `v₁` destroys a forced cycle (`G` has no acyclic satisfying evaluation,
while `G.deleteVertex 2` has one). -/
theorem rule6_counterexample_forced_cycle :
    ∃ (G : WeightedCircuit (Fin 3)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      G.gate 1 = .or ∧ G.gate 2 = .and ∧ G.graph.Adj 1 2 ∧ G.graph.Adj 2 1 ∧
      (2 : Fin 3) ∉ G.outputs ∧
      (∀ w, G.graph.Adj 2 w → G.gate w = .or ∧ ∃ z, z ≠ 2 ∧ G.graph.Adj z w) ∧
      (∀ α, ¬ (G.IsSatisfyingEval α ∧ G.IsAcyclicEval α)) ∧
      (∃ α', (G.deleteVertex 2).IsSatisfyingEval α' ∧ (G.deleteVertex 2).IsAcyclicEval α') := by
  let G : WeightedCircuit (Fin 3) :=
    { graph := ⟨fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)⟩
      outputs := {1}
      gate := ![.or, .or, .and]
      cost := ![1, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin1 : ¬ G.IsInput 1 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · exact absurd hu hnin1
      · exact absurd hu hnin2,
    rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), by simp [G],
    fun w hw ↦ by fin_cases w <;> simp [G] at hw; exact ⟨rfl, 0, by decide, Or.inl ⟨rfl, rfl⟩⟩,
    ?_, ?_⟩
  · rintro α ⟨hsat, hacyc⟩
    have hα1 : α 1 = true := (satisfies_iff G α).mp hsat.satisfies 1 rfl
    have hα2 : α 2 = true := (hsat.valid.and_iff hnin2 rfl).mpr fun w hw ↦ by
      fin_cases w <;> simp [G] at hw; exact hα1
    have hcyc : Relation.TransGen (G.inducedEdge α) 1 1 :=
      Relation.TransGen.head ((inducedEdge_iff G α).mpr ⟨hα1, hα2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        (Relation.TransGen.single
          ((inducedEdge_iff G α).mpr ⟨hα2, hα1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
    exact (isAcyclicEval_iff G α).mp hacyc 1 hcyc
  · let G' := G.deleteVertex 2
    let α' : {x : Fin 3 // x ≠ 2} → Bool := fun _ ↦ true
    have hin0' : G'.IsInput ⟨0, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin0 w ((deleteVertex_adj ..).mp h)
    refine ⟨α', (isSatisfyingEval_iff G' α').mpr
      ⟨(isValidEval_iff G' α').mpr fun ⟨x, hx⟩ ↦ (isValidAt_iff G' α' ⟨x, hx⟩).mpr fun hni ↦ by
        rw [deleteVertex_gate]
        fin_cases x
        · exact absurd hin0' hni
        · exact ⟨fun _ ↦ ⟨⟨0, by decide⟩, (deleteVertex_adj ..).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩,
            fun _ ↦ rfl⟩
        · exact absurd rfl hx,
       (satisfies_iff G' α').mpr fun _ _ ↦ rfl⟩, ?_⟩
    rw [isAcyclicEval_iff]
    have hstep : ∀ {a b : {x : Fin 3 // x ≠ 2}}, G'.inducedEdge α' a b → a.1 = 0 ∧ b.1 = 1 := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hadj := (deleteVertex_adj ..).mp ((inducedEdge_iff G' α').mp h).2.2
      fin_cases a <;> fin_cases b <;> simp [G] at hadj ha hb
      exact ⟨rfl, rfl⟩
    intro u hu
    cases hu with
    | single h => have := hstep h; omega
    | tail hprev h =>
      have := hstep h
      cases hprev with
      | single h0 => have := hstep h0; omega
      | tail _ h0 => have := hstep h0; omega

/-- **Proposition 4.1, Rule 6 counterexample (AND out-neighbor of `vₙ`, `main.tex:333`)**: even
when `vₙ = 3` is a non-output vertex with a dedicated non-output positive-cost input `1`, if `vₙ`
feeds an AND output gate `4`, then `G` has no acyclic satisfying evaluation (since `vₙ` must be
`false` by `rule6_eval_false_of_acyclic`), while `G.deleteVertex 3` becomes satisfiable. -/
theorem rule6_counterexample_and_outneighbor :
    ∃ (G : WeightedCircuit (Fin 5)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      G.gate 2 = .or ∧ G.gate 3 = .and ∧ G.graph.Adj 2 3 ∧ G.graph.Adj 3 2 ∧
      (3 : Fin 5) ∉ G.outputs ∧
      G.IsInput 1 ∧ (1 : Fin 5) ∉ G.outputs ∧
      G.graph.Adj 1 3 ∧ (∀ w, G.graph.Adj 1 w → w = 3) ∧
      (∃ w, G.graph.Adj 3 w ∧ G.gate w = .and) ∧
      (∀ α, ¬ (G.IsSatisfyingEval α ∧ G.IsAcyclicEval α)) ∧
      (∃ α', (G.deleteVertex 3).IsSatisfyingEval α' ∧ (G.deleteVertex 3).IsAcyclicEval α') := by
  let G : WeightedCircuit (Fin 5) :=
    { graph := ⟨fun a b ↦
        (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) ∨
        (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 3 ∧ b = 4)⟩
      outputs := {4}
      gate := ![.or, .or, .or, .and, .and]
      cost := ![1, 1, 0, 0, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hnin4 : ¬ G.IsInput 4 := fun h ↦ (isInput_iff G).mp h 0 (by simp [G])
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2
      · exact absurd hu hnin3
      · exact absurd hu hnin4,
    rfl, rfl, by simp [G], by simp [G], by simp [G], hin1, by simp [G], by simp [G],
    fun w hw ↦ by fin_cases w <;> simp [G] at hw; rfl, ⟨4, by simp [G], rfl⟩, ?_, ?_⟩
  · rintro α ⟨hsat, hacyc⟩
    have hα4 : α 4 = true := (satisfies_iff G α).mp hsat.satisfies 4 rfl
    have hα3 : α 3 = true := (hsat.valid.and_iff hnin4 rfl).mp hα4 3 (by simp [G])
    have hfalse : α 3 = false :=
      rule6_eval_false_of_acyclic G (n := 0) (u := 2) (vs := ![3]) rfl (fun i ↦ by fin_cases i; rfl)
        (by simp [G]) (fun i ↦ i.elim0) (by simp [G]) hsat.valid hacyc
    rw [hfalse] at hα3; cases hα3
  · let G' := G.deleteVertex 3
    let α' : {x : Fin 5 // x ≠ 3} → Bool := fun x ↦ decide (x.1 ≠ 1)
    have hin0' : G'.IsInput ⟨0, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin0 w ((deleteVertex_adj ..).mp h)
    have hin1' : G'.IsInput ⟨1, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin1 w ((deleteVertex_adj ..).mp h)
    refine ⟨α', (isSatisfyingEval_iff G' α').mpr
      ⟨(isValidEval_iff G' α').mpr fun ⟨x, hx⟩ ↦ (isValidAt_iff G' α' ⟨x, hx⟩).mpr fun hni ↦ by
        rw [deleteVertex_gate]
        fin_cases x
        · exact absurd hin0' hni
        · exact absurd hin1' hni
        · exact ⟨fun _ ↦ ⟨⟨0, by decide⟩, (deleteVertex_adj ..).mpr (Or.inl ⟨rfl, rfl⟩),
            rfl⟩, fun _ ↦ rfl⟩
        · exact absurd rfl hx
        · exact ⟨fun _ ⟨w, hw⟩ hadj ↦ by
              have h' := (deleteVertex_adj ..).mp hadj
              fin_cases w <;> simp [G] at h' hw; rfl,
            fun _ ↦ rfl⟩,
       (satisfies_iff G' α').mpr fun ⟨x, hx⟩ hxo ↦ by
         have h' := (deleteVertex_outputs ..).mp hxo
         fin_cases x <;> simp [G] at h' hx; rfl⟩, ?_⟩
    exact acyclic_of_rank (fun x : {y : Fin 5 // y ≠ 3} ↦ x.1.val) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hadj := (deleteVertex_adj ..).mp h
      fin_cases a <;> fin_cases b <;> simp [G] at hadj ha hb <;> (dsimp only; decide)) α'

/-! ### Proposition 4.1, Rule 7 counterexamples (`main.tex:335`) -/

/-- **Proposition 4.1, Rule 7 counterexample (`u₁ ∈ V_out`, `main.tex:335`)**: merging two input
variables `0, 1` with identical AND-gate out-neighborhood `{2}` when `0 ∈ V_out` increases the
optimal acyclic cost from `1` to `11`. -/
theorem rule7_counterexample_output :
    ∃ (G : WeightedCircuit (Fin 3)),
      (∀ x, G.IsInput x → 0 < G.cost x) ∧
      G.IsInput 0 ∧ G.IsInput 1 ∧ (∀ w, G.graph.Adj 0 w ↔ G.graph.Adj 1 w) ∧
      (∀ w, G.graph.Adj 0 w → G.gate w = .and) ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = 1) ∧
      (∃ α', (G.collectVariables 0 1).IsOptimalAcyclicEval α' ∧
        (G.collectVariables 0 1).evalCost α' = 11) := by
  let G : WeightedCircuit (Fin 3) :=
    { graph := ⟨fun a b ↦ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)⟩
      outputs := {0}
      gate := ![.or, .or, .and]
      cost := ![1, 10, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin2 : ¬ G.IsInput 2 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hG_acyc : ∀ α : Fin 3 → Bool, G.IsAcyclicEval α :=
    acyclic_of_rank (fun x : Fin 3 ↦ x.val) fun a b hadj ↦ by
      fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
  refine ⟨G, fun u hu ↦ by
      fin_cases u
      · norm_num [G]
      · norm_num [G]
      · exact absurd hu hnin2,
    hin0, hin1, fun w ↦ by fin_cases w <;> simp [G],
    fun w hw ↦ by fin_cases w <;> simp [G] at hw; rfl, ?_, ?_⟩
  · let α : Fin 3 → Bool := ![true, false, false]
    have hcost_eq : ∀ β : Fin 3 → Bool, G.evalCost β =
        (if β 0 = true then (1 : ℝ) else 0) + (if β 1 = true then 10 else 0) := by
      intro β; classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_three]
      simp [hin0, hin1, hnin2, G]
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun hu ↦ by
          fin_cases u
          · exact absurd hin0 hu
          · exact absurd hin1 hu
          · change false = true ↔ ∀ v, G.graph.Adj v 2 → α v = true
            simp only [Bool.false_eq_true, false_iff, not_forall]
            exact ⟨1, Or.inr ⟨rfl, rfl⟩, by decide⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 0 from hu]; rfl⟩,
       hG_acyc α, fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq]; simp [α]⟩
    have hβ0 : β 0 = true := (satisfies_iff G β).mp hβsat.satisfies 0 rfl
    rw [hcost_eq, hcost_eq]; simp [α, hβ0]; cases β 1 <;> norm_num
  · let G' := G.collectVariables 0 1
    have hin0' : G'.IsInput ⟨0, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin0 w ((collectVariables_adj ..).mp h)
    have hnin2' : ¬ G'.IsInput ⟨2, by decide⟩ := fun h ↦
      (isInput_iff G').mp h ⟨0, by decide⟩ ((collectVariables_adj ..).mpr (Or.inl ⟨rfl, rfl⟩))
    have hG'_acyc : ∀ β' : {x : Fin 3 // x ≠ 1} → Bool, G'.IsAcyclicEval β' :=
      acyclic_of_rank (fun x : {y : Fin 3 // y ≠ 1} ↦ x.1.val) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have hadj := (collectVariables_adj ..).mp h
        fin_cases a <;> fin_cases b <;> simp [G] at hadj ha hb; dsimp only; decide)
    let α' : {x : Fin 3 // x ≠ 1} → Bool := fun _ ↦ true
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
    have hcost0' : G'.cost ⟨0, by decide⟩ = 11 := by
      rw [show G'.cost ⟨0, by decide⟩ = G.cost 0 + G.cost 1 from by
        have := collectVariables_cost G 0 1 ⟨0, by decide⟩
        simp only [↓reduceIte] at this; exact this]
      norm_num [G]
    have hcost_eq' : ∀ β' : {x : Fin 3 // x ≠ 1} → Bool,
        G'.evalCost β' = if β' ⟨0, by decide⟩ = true then 11 else 0 := by
      intro β'; classical
      rw [evalCost_eq_sum_ite, huniv, Finset.sum_pair (by simp)]
      simp only [hin0', hnin2', true_and, false_and, ↓reduceIte, add_zero, hcost0']
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun ⟨x, hx⟩ ↦ (isValidAt_iff G' α' ⟨x, hx⟩).mpr fun hni ↦ by
          rw [collectVariables_gate]
          fin_cases x
          · exact absurd hin0' hni
          · exact absurd rfl hx
          · exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩,
         (satisfies_iff G' α').mpr fun _ _ ↦ rfl⟩,
       hG'_acyc α', fun β' hβ'sat _ ↦ ?_⟩, by rw [hcost_eq']; simp [α']⟩
    have hβ'0 : β' ⟨0, by decide⟩ = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies ⟨0, by decide⟩
        ((collectVariables_outputs ..).mpr rfl)
    rw [hcost_eq', hcost_eq']; simp [α', hβ'0]

/-- **Proposition 4.1, Rule 7 counterexample (negative input cost, `main.tex:335`)**: when input
`0` has cost `-5` and input `1` has cost `10` (both non-outputs feeding the same AND gate `3`),
`G` admits a non-minimal acyclic satisfying evaluation of cost `-4`, whereas
`G.collectVariables 0 1` has minimum acyclic cost `1`. -/
theorem rule7_counterexample_negative_cost :
    ∃ (G : WeightedCircuit (Fin 4)),
      G.IsInput 0 ∧ G.IsInput 1 ∧ (0 : Fin 4) ∉ G.outputs ∧ (1 : Fin 4) ∉ G.outputs ∧
      (∀ w, G.graph.Adj 0 w ↔ G.graph.Adj 1 w) ∧
      (∀ w, G.graph.Adj 0 w → G.gate w = .and) ∧
      (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = -4) ∧
      (∃ α', (G.collectVariables 0 1).IsOptimalAcyclicEval α' ∧
        (G.collectVariables 0 1).evalCost α' = 1) := by
  let G : WeightedCircuit (Fin 4) :=
    { graph := ⟨fun a b ↦ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)⟩
      outputs := {2}
      gate := ![.or, .or, .or, .and]
      cost := ![-5, 10, 1, 0] }
  have hin0 : G.IsInput 0 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin1 : G.IsInput 1 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hin2 : G.IsInput 2 := (isInput_iff G).mpr fun w h ↦ by fin_cases w <;> simp [G] at h
  have hnin3 : ¬ G.IsInput 3 := fun h ↦ (isInput_iff G).mp h 0 (Or.inl ⟨rfl, rfl⟩)
  have hG_acyc : ∀ α : Fin 4 → Bool, G.IsAcyclicEval α :=
    acyclic_of_rank (fun x : Fin 4 ↦ x.val) fun a b hadj ↦ by
      fin_cases a <;> fin_cases b <;> simp [G] at hadj <;> decide
  refine ⟨G, hin0, hin1, by simp [G], by simp [G],
    fun w ↦ by fin_cases w <;> simp [G],
    fun w hw ↦ by fin_cases w <;> simp [G] at hw; rfl, ?_, ?_⟩
  · let α : Fin 4 → Bool := ![true, false, true, false]
    have hcost_eq : ∀ β : Fin 4 → Bool, G.evalCost β =
        (if β 0 = true then (-5 : ℝ) else 0) +
        (if β 1 = true then 10 else 0) +
        (if β 2 = true then 1 else 0) := by
      intro β; classical
      rw [evalCost_eq_sum_ite, Fin.sum_univ_four]
      simp [hin0, hin1, hin2, hnin3, G, add_assoc]
    refine ⟨α, (isOptimalAcyclicEval_iff G α).mpr
      ⟨(isSatisfyingEval_iff G α).mpr
        ⟨(isValidEval_iff G α).mpr fun u ↦ (isValidAt_iff G α u).mpr fun hu ↦ by
          fin_cases u
          · exact absurd hin0 hu
          · exact absurd hin1 hu
          · exact absurd hin2 hu
          · change false = true ↔ ∀ v, G.graph.Adj v 3 → α v = true
            simp only [Bool.false_eq_true, false_iff, not_forall]
            exact ⟨1, Or.inr ⟨rfl, rfl⟩, by decide⟩,
         (satisfies_iff G α).mpr fun u hu ↦ by rw [show u = 2 from hu]; rfl⟩,
       hG_acyc α, fun β hβsat _ ↦ ?_⟩, by rw [hcost_eq]; simp [α]; norm_num⟩
    have hβ2 : β 2 = true := (satisfies_iff G β).mp hβsat.satisfies 2 rfl
    rw [hcost_eq, hcost_eq]; simp [α, hβ2]
    cases β 0 <;> cases β 1 <;> norm_num
  · let G' := G.collectVariables 0 1
    have hin0' : G'.IsInput ⟨0, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin0 w ((collectVariables_adj ..).mp h)
    have hin2' : G'.IsInput ⟨2, by decide⟩ :=
      (isInput_iff G').mpr fun ⟨w, _⟩ h ↦ (isInput_iff G).mp hin2 w ((collectVariables_adj ..).mp h)
    have hnin3' : ¬ G'.IsInput ⟨3, by decide⟩ := fun h ↦
      (isInput_iff G').mp h ⟨0, by decide⟩ ((collectVariables_adj ..).mpr (Or.inl ⟨rfl, rfl⟩))
    have hG'_acyc : ∀ β' : {x : Fin 4 // x ≠ 1} → Bool, G'.IsAcyclicEval β' :=
      acyclic_of_rank (fun x : {y : Fin 4 // y ≠ 1} ↦ x.1.val) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have hadj := (collectVariables_adj ..).mp h
        fin_cases a <;> fin_cases b <;> simp [G] at hadj ha hb; dsimp only; decide)
    let α' : {x : Fin 4 // x ≠ 1} → Bool := fun x ↦ decide (x.1 = 2)
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
    have hcost0' : G'.cost ⟨0, by decide⟩ = 5 := by
      rw [show G'.cost ⟨0, by decide⟩ = G.cost 0 + G.cost 1 from by
        have := collectVariables_cost G 0 1 ⟨0, by decide⟩
        simp only [↓reduceIte] at this; exact this]
      norm_num [G]
    have hcost2' : G'.cost ⟨2, by decide⟩ = 1 := by
      rw [show G'.cost ⟨2, by decide⟩ = G.cost 2 from by
        have := collectVariables_cost G 0 1 ⟨2, by decide⟩
        simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte] at this; exact this]
      rfl
    have hcost_eq' : ∀ β' : {x : Fin 4 // x ≠ 1} → Bool,
        G'.evalCost β' =
          (if β' ⟨0, by decide⟩ = true then (5 : ℝ) else 0) +
          (if β' ⟨2, by decide⟩ = true then 1 else 0) := by
      intro β'; classical
      rw [evalCost_eq_sum_ite, huniv]
      rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
      simp only [hin0', hin2', hnin3', true_and, false_and, ↓reduceIte, add_zero, hcost0', hcost2']
    refine ⟨α', (isOptimalAcyclicEval_iff G' α').mpr
      ⟨(isSatisfyingEval_iff G' α').mpr
        ⟨(isValidEval_iff G' α').mpr fun ⟨x, hx⟩ ↦ (isValidAt_iff G' α' ⟨x, hx⟩).mpr fun hni ↦ by
          rw [collectVariables_gate]
          fin_cases x
          · exact absurd hin0' hni
          · exact absurd rfl hx
          · exact absurd hin2' hni
          · change false = true ↔ ∀ v, G'.graph.Adj v ⟨3, hx⟩ → α' v = true
            simp only [Bool.false_eq_true, false_iff, not_forall]
            exact ⟨⟨0, by decide⟩, (collectVariables_adj ..).mpr (Or.inl ⟨rfl, rfl⟩), by simp [α']⟩,
         (satisfies_iff G' α').mpr fun ⟨x, hx⟩ hxo ↦ by
           have h' := (collectVariables_outputs ..).mp hxo
           fin_cases x <;> simp [G] at h' hx; rfl⟩,
       hG'_acyc α', fun β' hβ'sat _ ↦ ?_⟩, by rw [hcost_eq']; simp [α']⟩
    have hβ'2 : β' ⟨2, by decide⟩ = true :=
      (satisfies_iff G' β').mp hβ'sat.satisfies ⟨2, by decide⟩
        ((collectVariables_outputs ..).mpr rfl)
    rw [hcost_eq', hcost_eq']; simp [α', hβ'2]; cases β' ⟨0, by decide⟩ <;> norm_num

end Papers.arxiv_2408_17042
