module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, Lukas Lee George, Fanny
   Hauser, Jesse Palarus, "Arcee: An OCM-Solver", arXiv:2411.17596,
   https://arxiv.org/abs/2411.17596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17596.PenaltyGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Exact Solver: ILP Formulations, Lazy Cycle Generation (Algorithm 1), and Branch & Bound

This module formalizes Section 5 (`main.tex:500-575`) of Boehmer, George, Hauser, and Palarus,
*"Arcee: An OCM-Solver"* (`arXiv:2411.17596`).

## Main definitions

* `Papers.arxiv_2411_17596.LinearOrderingILPFeasible`,
  `Papers.arxiv_2411_17596.linearOrderingObj`, `Papers.arxiv_2411_17596.orderToLinearILP`:
  the Linear Ordering ILP formulation of Weighted FAS (`main.tex:508-519`).
* `Papers.arxiv_2411_17596.CycleILPFeasible`, `Papers.arxiv_2411_17596.cycleILPObj`,
  `Papers.arxiv_2411_17596.fasToCycleILP`: the Cycle ILP formulation of Weighted FAS
  (`main.tex:521-527`).
* `Papers.arxiv_2411_17596.PartialCycleILPOptimal`,
  `Papers.arxiv_2411_17596.lazyCycleGenLoop`,
  `Papers.arxiv_2411_17596.exactSolverLazyCycleGen`: Algorithm 1 (exact OCM solver via lazy
  cycle generation, `main.tex:538-557`).
* `Papers.arxiv_2411_17596.minArcWeight`, `Papers.arxiv_2411_17596.disjointCyclePackingLB`,
  `Papers.arxiv_2411_17596.residualCycleLoop`, `Papers.arxiv_2411_17596.residualCycleLB`:
  branch-and-bound edge-disjoint packing and residual-weight (dual) lower bounds
  (`main.tex:568-573`).

## Main results

* `Papers.arxiv_2411_17596.linearOrderingILP_opt_eq_optFASWeight`,
  `Papers.arxiv_2411_17596.linearOrderingILP_rowGen_optimal`: exact equivalence of the Linear
  Ordering ILP (and lazy transitivity row generation) with Weighted FAS (`main.tex:508-519, 535`).
* `Papers.arxiv_2411_17596.acyclic_iff_no_simpleCycle`,
  `Papers.arxiv_2411_17596.isFeedbackArcSet_iff_hits_all_simpleCycles`,
  `Papers.arxiv_2411_17596.cycleILP_opt_eq_optFASWeight`: simple-cycle characterization of
  acyclicity and exact equivalence of the Cycle ILP with Weighted FAS (`main.tex:521-527`).
* `Papers.arxiv_2411_17596.alg1_stop_matches_heuristic`,
  `Papers.arxiv_2411_17596.alg1_stop_topological`,
  `Papers.arxiv_2411_17596.alg1_contradicting_edge_on_cycle`,
  `Papers.arxiv_2411_17596.exactSolverLazyCycleGen_isOptimalOrder`: stopping rules, strict
  progress via heuristic-contradicting edges, guaranteed termination, and optimality of Algorithm 1
  (`main.tex:538-557`).
* `Papers.arxiv_2411_17596.branching_rule_sound`,
  `Papers.arxiv_2411_17596.disjointCyclePackingLB_le_fasWeight`,
  `Papers.arxiv_2411_17596.residualCycleLB_le_fasWeight`,
  `Papers.arxiv_2411_17596.residualCycleLB_eq_disjointCyclePackingLB`: correctness of the
  branching rule and both cycle lower bounds (`main.tex:560-573`).
-/

public section

namespace Papers.arxiv_2411_17596

/-! ### Part 1: Linear Ordering ILP Formulation (`main.tex:508-519, 535`) -/

section LinearOrderingILP

variable {V : Type*}

/-- Feasibility of binary variables $m_{u,v} \in \{0, 1\}$ for the Linear Ordering ILP
(`main.tex:513-516`): antisymmetry $m_{u,v} + m_{v,u} = 1$ and transitivity
$m_{u,v} + m_{v,w} \le 1 + m_{u,w}$ on distinct vertices. -/
structure LinearOrderingILPFeasible (m : V → V → ℕ) : Prop where
  /-- Binary constraint $m_{u,v} \in \{0, 1\}$ for $u \neq v$ (`main.tex:513`). -/
  binary : ∀ u v : V, u ≠ v → m u v = 0 ∨ m u v = 1
  /-- Symmetry / totality constraint $m_{u,v} = 1 - m_{v,u}$ (`main.tex:514`). -/
  antisymm : ∀ u v : V, u ≠ v → m u v + m v u = 1
  /-- Transitivity constraint $m_{u,v} + m_{v,w} - m_{u,w} \le 1$ (`main.tex:515`). -/
  trans : ∀ u v w : V, u ≠ v → v ≠ w → u ≠ w → m u v + m v w ≤ 1 + m u w

/-- Partial-transitivity feasibility used in lazy row generation (`main.tex:535`), enforcing
transitivity only on a subset `T` of distinct vertex triples. -/
structure LinearOrderingILPRelaxedFeasible (T : Set (V × V × V)) (m : V → V → ℕ) : Prop where
  /-- Binary constraint $m_{u,v} \in \{0, 1\}$. -/
  binary : ∀ u v : V, u ≠ v → m u v = 0 ∨ m u v = 1
  /-- Antisymmetry constraint $m_{u,v} + m_{v,u} = 1$. -/
  antisymm : ∀ u v : V, u ≠ v → m u v + m v u = 1
  /-- Transitivity restricted to triples in `T`. -/
  transOn : ∀ u v w : V, (u, v, w) ∈ T → u ≠ v → v ≠ w → u ≠ w → m u v + m v w ≤ 1 + m u w

/-- Linear Ordering ILP objective $\sum_{(v, u) \in E} m_{u, v} \cdot w(v, u)$
(`main.tex:512`). -/
def linearOrderingObj [Fintype V] (D : WeightedDigraph V) [DecidableRel D.graph.Adj]
    (m : V → V → ℕ) : ℕ :=
  ∑ e ∈ arcFinset D.graph, m e.2 e.1 * D.weight e.1 e.2

theorem linearOrderingObj_eq_sum [Fintype V] (D : WeightedDigraph V) [DecidableRel D.graph.Adj]
    (m : V → V → ℕ) :
    linearOrderingObj D m = ∑ e ∈ arcFinset D.graph, m e.2 e.1 * D.weight e.1 e.2 := by
  rfl

/-- Indicator matrix $m_{u,v} = \mathbf{1}_{\pi(u) < \pi(v)}$ associated with a linear ordering
`π : Order V` (`main.tex:509`). -/
def orderToLinearILP [Fintype V] (π : Order V) (u v : V) : ℕ :=
  if π u < π v then 1 else 0

theorem orderToLinearILP_feasible [Fintype V] (π : Order V) :
    LinearOrderingILPFeasible (orderToLinearILP π) where
  binary u v _ := by
    unfold orderToLinearILP
    split_ifs <;> simp
  antisymm u v hne := by
    unfold orderToLinearILP
    rcases lt_or_gt_of_ne (fun h => hne (π.injective h)) with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, not_lt_of_gt h]
  trans u v w _ _ _ := by
    unfold orderToLinearILP
    by_cases huv : π u < π v <;> by_cases hvw : π v < π w
    · have huw : π u < π w := lt_trans huv hvw
      simp [huv, hvw, huw]
    · simp [huv, hvw]
    · simp [huv, hvw]
    · simp [huv, hvw]

/-- For any ordering `π`, the Linear Ordering ILP objective of `orderToLinearILP π` equals the
weight of the arcs reversed by `π` (`main.tex:512`). -/
theorem linearOrderingObj_orderToLinearILP [Fintype V] (D : WeightedDigraph V)
    [DecidableRel D.graph.Adj] (π : Order V) :
    linearOrderingObj D (orderToLinearILP π) = fasWeight D (reversedArcs D.graph π) := by
  rw [linearOrderingObj_eq_sum, fasWeight_eq_sum]
  have hsub : reversedArcs D.graph π =
      (arcFinset D.graph).filter fun e => π e.2 < π e.1 := by
    ext e
    simp only [mem_reversedArcs, Finset.mem_filter, mem_arcFinset]
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold orderToLinearILP
  split_ifs <;> simp

private theorem strictTotalOrderOfLinearILP {m : V → V → ℕ}
    (hm : LinearOrderingILPFeasible m) :
    IsStrictTotalOrder V (fun u v => u ≠ v ∧ m u v = 1) where
  irrefl _ h := h.1 rfl
  trans a b c hab hbc := by
    have hac : a ≠ c := by
      rintro rfl
      have hsym := hm.antisymm a b hab.1
      omega
    have htr := hm.trans a b c hab.1 hbc.1 hac
    have hbin := hm.binary a c hac
    refine ⟨hac, ?_⟩
    omega
  trichotomous a b h1 h2 := by
    by_contra hne
    have hsym := hm.antisymm a b hne
    have hb1 := hm.binary a b hne
    rcases hb1 with h0 | h1'
    · have : m b a = 1 := by omega
      exact h2 ⟨Ne.symm hne, this⟩
    · exact h1 ⟨hne, h1'⟩

/-- Every feasible solution `m` of the Linear Ordering ILP defines a unique linear ordering
`π : Order V` satisfying `π u < π v ↔ m u v = 1` for all `u ≠ v`, and achieves the exact same
objective as `fasWeight D (reversedArcs D.graph π)` (`main.tex:509-519`). -/
theorem exists_order_of_linearOrderingILPFeasible [Fintype V] (D : WeightedDigraph V)
    [DecidableRel D.graph.Adj] (hirr : ∀ v : V, ¬ D.graph.Adj v v)
    {m : V → V → ℕ} (hm : LinearOrderingILPFeasible m) :
    ∃ π : Order V, (∀ u v : V, u ≠ v → (π u < π v ↔ m u v = 1)) ∧
      linearOrderingObj D m = fasWeight D (reversedArcs D.graph π) := by
  let π : Order V := @orderOfStrictTotalOrder V _ (fun u v => u ≠ v ∧ m u v = 1)
    (strictTotalOrderOfLinearILP hm)
  have hiff : ∀ u v : V, u ≠ v → (π u < π v ↔ m u v = 1) := by
    intro u v hne
    have hlt := @orderOfStrictTotalOrder_lt_iff V _ (fun u v => u ≠ v ∧ m u v = 1)
      (strictTotalOrderOfLinearILP hm) u v
    simpa [π, hne] using hlt
  refine ⟨π, hiff, ?_⟩
  rw [← linearOrderingObj_orderToLinearILP D π, linearOrderingObj_eq_sum, linearOrderingObj_eq_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hne : e.2 ≠ e.1 := fun h => hirr e.1 (h ▸ (mem_arcFinset D.graph).mp he)
  unfold orderToLinearILP
  rcases hm.binary e.2 e.1 hne with h0 | h1
  · have hnot : ¬ π e.2 < π e.1 := fun hlt => by
      have := (hiff e.2 e.1 hne).mp hlt
      omega
    simp [h0, hnot]
  · have hlt : π e.2 < π e.1 := (hiff e.2 e.1 hne).mpr h1
    simp [h1, hlt]

/-- **Linear Ordering ILP Equivalence (`main.tex:508-519`)**: for any finite irreflexive weighted
digraph `D`, every feasible Linear Ordering ILP solution has objective at least `optFASWeight D`,
and the minimum is attained. -/
theorem linearOrderingILP_opt_eq_optFASWeight [Fintype V] (D : WeightedDigraph V)
    [DecidableRel D.graph.Adj] (hirr : ∀ v : V, ¬ D.graph.Adj v v) :
    (∀ m, LinearOrderingILPFeasible m → optFASWeight D ≤ linearOrderingObj D m) ∧
      (∃ m, LinearOrderingILPFeasible m ∧ linearOrderingObj D m = optFASWeight D) := by
  constructor
  · intro m hm
    obtain ⟨π, _, heq⟩ := exists_order_of_linearOrderingILPFeasible D hirr hm
    rw [heq]
    exact optFASWeight_le D (isFeedbackArcSet_reversedArcs D.graph hirr π)
  · obtain ⟨X, hXopt⟩ := exists_isOptimalFAS D
    have hXfas := ((isOptimalFAS_iff D X).mp hXopt).1
    obtain ⟨π, hπ⟩ :=
      (acyclic_iff_exists_isTopologicalOrdering _).mp ((isFeedbackArcSet_iff _ _).mp hXfas).2
    refine ⟨orderToLinearILP π, orderToLinearILP_feasible π, ?_⟩
    rw [linearOrderingObj_orderToLinearILP D π]
    have hle1 : fasWeight D (reversedArcs D.graph π) ≤ fasWeight D X :=
      fasWeight_mono D (OCMInstance.reversedArcs_subset_of_isTopologicalOrdering hπ)
    have hXeq : fasWeight D X = optFASWeight D :=
      ((isOptimalFAS_iff_eq_optFASWeight D X).mp hXopt).2
    have hge1 : optFASWeight D ≤ fasWeight D (reversedArcs D.graph π) :=
      optFASWeight_le D (isFeedbackArcSet_reversedArcs D.graph hirr π)
    omega

/-- **Lazy Transitivity Row Generation Correctness (`main.tex:535`)**: if a solution `m` minimizes
the Linear Ordering ILP objective over a partial subset `T` of transitivity constraints and happens
to satisfy all transitivity constraints (`LinearOrderingILPFeasible m`), then `m` is globally
optimal for the full Linear Ordering ILP (achieving `optFASWeight D`). -/
theorem linearOrderingILP_rowGen_optimal [Fintype V] (D : WeightedDigraph V)
    [DecidableRel D.graph.Adj] (hirr : ∀ v : V, ¬ D.graph.Adj v v)
    {T : Set (V × V × V)} {m : V → V → ℕ}
    (hmin : ∀ m', LinearOrderingILPRelaxedFeasible T m' →
      linearOrderingObj D m ≤ linearOrderingObj D m')
    (hfull : LinearOrderingILPFeasible m) :
    linearOrderingObj D m = optFASWeight D := by
  obtain ⟨hge, ⟨mOpt, hmOpt_feas, hmOpt_eq⟩⟩ := linearOrderingILP_opt_eq_optFASWeight D hirr
  have hrel : LinearOrderingILPRelaxedFeasible T mOpt :=
    ⟨hmOpt_feas.binary, hmOpt_feas.antisymm, fun u v w _ => hmOpt_feas.trans u v w⟩
  exact le_antisymm (le_trans (hmin mOpt hrel) (le_of_eq hmOpt_eq)) (hge m hfull)

end LinearOrderingILP

/-! ### Part 2: Simple-Cycle Acyclicity Characterization & Cycle ILP (`main.tex:521-527`) -/

section CycleILP

variable {V : Type*}

private structure IsClosedWalk (G : Digraph V) (ws : List V) : Prop where
  ne_nil : ws ≠ []
  adj_cyclic : ∀ i : Fin ws.length,
    G.Adj ws[i.val]
      (ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr ne_nil)))

private theorem transGen_to_walk {G : Digraph V} {u v : V} (h : Relation.TransGen G.Adj u v) :
    ∃ (ws : List V) (hne : ws ≠ []),
      ws[0]'(List.length_pos_iff.mpr hne) = u ∧
      G.Adj (ws[ws.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)) v ∧
      ∀ (i : ℕ) (hi : i + 1 < ws.length), G.Adj ws[i] ws[i + 1] := by
  induction h with
  | single huv =>
    refine ⟨[u], List.cons_ne_nil _ _, rfl, huv, fun i hi => by simp at hi⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨ws, hne, h0, hlast, hstep⟩
    have hpos : 0 < ws.length := List.length_pos_iff.mpr hne
    have hne' : ws ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil ws (List.cons_ne_nil _ _)
    refine ⟨ws ++ [b], hne', ?_, ?_, ?_⟩
    · rw [List.getElem_append_left hpos]; exact h0
    · have hget : (ws ++ [b])[(ws ++ [b]).length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne')
          Nat.one_pos) = b := by
        simp
      rw [hget]
      exact hbc
    · intro i hi
      have hlen : (ws ++ [b]).length = ws.length + 1 := by simp
      by_cases hlt : i + 1 < ws.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact hstep i hlt
      · have hi_eq : i = ws.length - 1 := by omega
        have hi_lt : i < ws.length := by omega
        rw [List.getElem_append_left hi_lt]
        have hright : (ws ++ [b])[i + 1]'hi = b := by
          rw [List.getElem_append_right (by omega : ws.length ≤ i + 1)]
          have hsub : i + 1 - ws.length = 0 := by omega
          simp [hsub]
        rw [hright]
        simpa [hi_eq] using hlast

private theorem exists_simpleCycle_of_closedWalk {G : Digraph V} {ws₀ : List V}
    (hw₀ : IsClosedWalk G ws₀) : ∃ vs : List V, IsSimpleCycle G vs := by
  let S : Set ℕ := {n | ∃ ws : List V, IsClosedWalk G ws ∧ ws.length = n}
  have hneS : S.Nonempty := ⟨ws₀.length, ws₀, hw₀, rfl⟩
  rcases WellFounded.min_mem Nat.lt_wfRel.wf S hneS with ⟨ws, hws, hmin_len⟩
  refine ⟨ws, hws.ne_nil, ?_, hws.adj_cyclic⟩
  by_contra hnot_nd
  rw [List.nodup_iff_injective_getElem] at hnot_nd
  unfold Function.Injective at hnot_nd
  push Not at hnot_nd
  rcases hnot_nd with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hij⟩
  have hij' : i ≠ j := fun h => hij (Fin.ext h)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi heq.symm (fun h => hij h.symm) (Ne.symm hij')
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij'))
  let ws' : List V := (ws.drop i).take (j - i)
  have hlen' : ws'.length = j - i := by
    simp only [ws', List.length_take, List.length_drop]
    omega
  have hne' : ws' ≠ [] := by
    rw [← List.length_pos_iff, hlen']; omega
  have hget' : ∀ (t : ℕ) (ht : t < ws'.length),
      ws'[t]'ht = ws[i + t]'(by omega) := by
    intro t ht
    simp only [ws', List.getElem_take, List.getElem_drop]
  have hw' : IsClosedWalk G ws' := by
    refine ⟨hne', fun t => ?_⟩
    have ht_lt : t.val < j - i := by omega
    rw [hget' t.val t.isLt]
    by_cases hlast : t.val + 1 < j - i
    · have hmod : (t.val + 1) % ws'.length = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hidx_lt : (t.val + 1) % ws'.length < ws'.length :=
        Nat.mod_lt _ (List.length_pos_iff.mpr hne')
      rw [hget' ((t.val + 1) % ws'.length) hidx_lt]
      have hstep := hws.adj_cyclic ⟨i + t.val, by omega⟩
      have hmod2 : (i + t.val + 1) % ws.length = i + (t.val + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hidx_eq : i + (t.val + 1) % ws'.length = (i + t.val + 1) % ws.length := by
        omega
      simpa [hidx_eq] using hstep
    · have ht_eq : t.val + 1 = j - i := by omega
      have hmod : (t.val + 1) % ws'.length = 0 := by rw [ht_eq, hlen', Nat.mod_self]
      have hidx_lt : (t.val + 1) % ws'.length < ws'.length :=
        Nat.mod_lt _ (List.length_pos_iff.mpr hne')
      rw [hget' ((t.val + 1) % ws'.length) hidx_lt]
      have hstep := hws.adj_cyclic ⟨i + t.val, by omega⟩
      have hmod2 : (i + t.val + 1) % ws.length = j := by
        have : i + t.val + 1 = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
      have htarget : ws[i + (t.val + 1) % ws'.length]'(by omega) =
          ws[(i + t.val + 1) % ws.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hws.ne_nil)) := by
        simp only [hmod, add_zero, hmod2]
        exact heq
      rw [htarget]
      exact hstep
  have hmem' : ws'.length ∈ S := ⟨ws', hw', rfl⟩
  have hnot_lt : ¬ ws'.length < WellFounded.min Nat.lt_wfRel.wf S hneS :=
    WellFounded.not_lt_min Nat.lt_wfRel.wf S hmem'
  have hlt_len : ws'.length < ws.length := by
    rw [hlen']
    omega
  exact hnot_lt (hmin_len ▸ hlt_len)

/-- **Simple-Cycle Characterization of Acyclicity (`main.tex:521`)**: a directed graph `G` is
acyclic if and only if it contains no simple directed cycle. -/
theorem acyclic_iff_no_simpleCycle (G : Digraph V) :
    Relation.Acyclic G.Adj ↔ ∀ vs : List V, ¬ IsSimpleCycle G vs := by
  constructor
  · intro hacyc vs hc
    have hpos : 0 < vs.length := List.length_pos_iff.mpr hc.ne_nil
    have hreach : ∀ k : ℕ, 0 < k → k ≤ vs.length →
        Relation.TransGen G.Adj (vs[0]'hpos) (vs[k % vs.length]'(Nat.mod_lt _ hpos)) := by
      intro k hk hle
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm
          exact Relation.TransGen.single (hc.adj_cyclic ⟨0, hpos⟩)
        · have hprev := ih (by omega) (by omega)
          have hm_lt : m < vs.length := by omega
          have hmod_m : m % vs.length = m := Nat.mod_eq_of_lt hm_lt
          have hstep := hc.adj_cyclic ⟨m, hm_lt⟩
          have hprev' : Relation.TransGen G.Adj (vs[0]'hpos) (vs[m]'hm_lt) := by
            simpa [hmod_m] using hprev
          exact Relation.TransGen.tail hprev' hstep
    have hloop := hreach vs.length hpos le_rfl
    simp only [Nat.mod_self] at hloop
    exact hacyc.irrefl (vs[0]'hpos) hloop
  · intro hno
    refine ⟨fun v hv => ?_⟩
    obtain ⟨ws, hne, h0, hlast, hstep⟩ := transGen_to_walk hv
    have hpos : 0 < ws.length := List.length_pos_iff.mpr hne
    have hcw : IsClosedWalk G ws := by
      refine ⟨hne, fun i => ?_⟩
      by_cases hlt : i.val + 1 < ws.length
      · have hmod : (i.val + 1) % ws.length = i.val + 1 := Nat.mod_eq_of_lt hlt
        simpa [hmod] using hstep i.val hlt
      · have hi_eq : i.val = ws.length - 1 := by omega
        have hmod : (i.val + 1) % ws.length = 0 := by
          have : i.val + 1 = ws.length := by omega
          rw [this, Nat.mod_self]
        have htarget : ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ hpos) = v := by
          simpa [hmod] using h0
        rw [htarget]
        simpa [hi_eq] using hlast
    obtain ⟨vs, hc⟩ := exists_simpleCycle_of_closedWalk hcw
    exact hno vs hc

/-- **Feedback Arc Set = Cycle Hitting Set (`main.tex:521-526`)**: an arc subset `X` of `G` is a
Feedback Arc Set if and only if `X` contains at least one arc from every simple directed cycle of
`G`. -/
theorem isFeedbackArcSet_iff_hits_all_simpleCycles [DecidableEq V] (G : Digraph V)
    (X : Finset (V × V)) :
    IsFeedbackArcSet G X ↔
      (∀ e ∈ X, G.Adj e.1 e.2) ∧
        ∀ C : Finset (V × V), IsSimpleCycleEdgeSet G C → (C ∩ X).Nonempty := by
  rw [isFeedbackArcSet_iff, acyclic_iff_no_simpleCycle]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hno C hC
    rcases (isSimpleCycleEdgeSet_iff G C).mp hC with ⟨vs, hc, hC⟩
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hcyc' : IsSimpleCycle (deleteArcs G X) vs := by
      refine ⟨hc.ne_nil, hc.nodup, fun i => ?_⟩
      rw [deleteArcs_adj]
      refine ⟨hc.adj_cyclic i, fun hmem => ?_⟩
      have heC : (vs[i.val],
          vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hc.ne_nil))) ∈ C := by
        rw [hC, mem_cycleEdges_iff]
        exact ⟨i, rfl⟩
      have hin : (vs[i.val],
          vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hc.ne_nil))) ∈
          C ∩ X := Finset.mem_inter.mpr ⟨heC, hmem⟩
      rw [hnot] at hin
      exact Finset.notMem_empty _ hin
    exact hno vs hcyc'
  · intro hhit vs hc'
    have hc : IsSimpleCycle G vs :=
      ⟨hc'.ne_nil, hc'.nodup, fun i => ((deleteArcs_adj G X _ _).mp (hc'.adj_cyclic i)).1⟩
    obtain ⟨e, he⟩ := hhit (cycleEdges vs hc.ne_nil)
      ((isSimpleCycleEdgeSet_iff G _).mpr ⟨vs, hc, rfl⟩)
    rcases Finset.mem_inter.mp he with ⟨heC, heX⟩
    rcases (mem_cycleEdges_iff hc.ne_nil).mp heC with ⟨i, rfl⟩
    exact ((deleteArcs_adj G X _ _).mp (hc'.adj_cyclic i)).2 heX

/-- Feasibility of binary arc-removal variables $y_e \in \{0, 1\}$ for the Cycle ILP
(`main.tex:524-525`): $\sum_{e \in C} y_e \ge 1$ for every simple directed cycle $C$. -/
structure CycleILPFeasible [DecidableEq V] (G : Digraph V) (y : V × V → ℕ) : Prop where
  /-- Binary constraint $y_e \in \{0, 1\}$ for every arc $e$ of $G$ (`main.tex:524`). -/
  binary : ∀ e : V × V, G.Adj e.1 e.2 → y e = 0 ∨ y e = 1
  /-- Cycle covering constraint $\sum_{e \in C} y_e \ge 1$ for every simple cycle $C$
  (`main.tex:525`). -/
  cover : ∀ C : Finset (V × V), IsSimpleCycleEdgeSet G C → 1 ≤ ∑ e ∈ C, y e

/-- Cycle ILP objective $\sum_{e \in E} w(e) \cdot y_e$ (`main.tex:523`). -/
def cycleILPObj [Fintype V] (D : WeightedDigraph V) [DecidableRel D.graph.Adj]
    (y : V × V → ℕ) : ℕ :=
  ∑ e ∈ arcFinset D.graph, D.weight e.1 e.2 * y e

/-- Indicator function $y_e = \mathbf{1}_{e \in X}$ of an arc set `X` (`main.tex:527`). -/
def fasToCycleILP [DecidableEq V] (X : Finset (V × V)) (e : V × V) : ℕ :=
  if e ∈ X then 1 else 0

/-- **Cycle ILP Equivalence (`main.tex:521-527`)**: for any finite weighted digraph `D`, every
feasible Cycle ILP solution has objective at least `optFASWeight D`, and the minimum is attained
by the indicator vector of any optimal Feedback Arc Set. -/
theorem cycleILP_opt_eq_optFASWeight [Fintype V] [DecidableEq V] (D : WeightedDigraph V)
    [DecidableRel D.graph.Adj] :
    (∀ y, CycleILPFeasible D.graph y → optFASWeight D ≤ cycleILPObj D y) ∧
      (∃ y, CycleILPFeasible D.graph y ∧ cycleILPObj D y = optFASWeight D) := by
  constructor
  · intro y hy
    let X : Finset (V × V) := (arcFinset D.graph).filter fun e => y e = 1
    have hXfas : IsFeedbackArcSet D.graph X := by
      rw [isFeedbackArcSet_iff_hits_all_simpleCycles]
      refine ⟨fun e he => (mem_arcFinset D.graph).mp (Finset.mem_filter.mp he).1,
        fun C hC => ?_⟩
      have hge := hy.cover C hC
      have hpos : ∃ e ∈ C, 0 < y e := by
        by_contra hnot
        push Not at hnot
        have hzero : ∑ e ∈ C, y e = 0 :=
          Finset.sum_eq_zero fun e he => Nat.eq_zero_of_le_zero (hnot e he)
        omega
      obtain ⟨e, heC, hypos⟩ := hpos
      have hadj : D.graph.Adj e.1 e.2 := hC.subset_arcs heC
      have hy1 : y e = 1 := by
        rcases hy.binary e hadj with h0 | h1
        · omega
        · exact h1
      exact ⟨e, Finset.mem_inter.mpr
        ⟨heC, Finset.mem_filter.mpr ⟨(mem_arcFinset D.graph).mpr hadj, hy1⟩⟩⟩
    have hobj : fasWeight D X = cycleILPObj D y := by
      rw [fasWeight_eq_sum, cycleILPObj, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      have hadj : D.graph.Adj e.1 e.2 := (mem_arcFinset D.graph).mp he
      rcases hy.binary e hadj with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [← hobj]
    exact optFASWeight_le D hXfas
  · obtain ⟨X, hXopt⟩ := exists_isOptimalFAS D
    have hXfas := ((isOptimalFAS_iff D X).mp hXopt).1
    obtain ⟨hXsub, hXhit⟩ := (isFeedbackArcSet_iff_hits_all_simpleCycles D.graph X).mp hXfas
    refine ⟨fasToCycleILP X, ⟨?_, ?_⟩, ?_⟩
    · intro e _
      unfold fasToCycleILP
      split_ifs <;> simp
    · intro C hC
      obtain ⟨e, he⟩ := hXhit C hC
      rcases Finset.mem_inter.mp he with ⟨heC, heX⟩
      calc 1 = fasToCycleILP X e := by simp [fasToCycleILP, heX]
        _ ≤ ∑ f ∈ C, fasToCycleILP X f :=
            Finset.single_le_sum (f := fasToCycleILP X) (fun _ _ => Nat.zero_le _) heC
    · rw [cycleILPObj, ← ((isOptimalFAS_iff_eq_optFASWeight D X).mp hXopt).2, fasWeight_eq_sum]
      have hX_eq : X = (arcFinset D.graph).filter fun e => e ∈ X := by
        ext e
        simp only [Finset.mem_filter, mem_arcFinset]
        exact ⟨fun h => ⟨hXsub e h, h⟩, fun h => h.2⟩
      conv_rhs => rw [hX_eq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold fasToCycleILP
      split_ifs <;> simp

end CycleILP

/-! ### Part 3: Algorithm 1 — Exact Solver Using Lazy Cycle Generation (`main.tex:538-557`) -/

section Algorithm1

variable {V : Type*}

/-- `X` is an optimal solution to the partial Cycle ILP restricted to a finite family `𝒞` of
cycles of `D` (`main.tex:547`). -/
def PartialCycleILPOptimal [DecidableEq V] (D : WeightedDigraph V)
    (𝒞 : Finset (Finset (V × V))) (X : Finset (V × V)) : Prop :=
  (∀ e ∈ X, D.graph.Adj e.1 e.2) ∧
    (∀ C ∈ 𝒞, (C ∩ X).Nonempty) ∧
    ∀ Y : Finset (V × V),
      (∀ e ∈ Y, D.graph.Adj e.1 e.2) → (∀ C ∈ 𝒞, (C ∩ Y).Nonempty) →
        fasWeight D X ≤ fasWeight D Y

/-- Every partial Cycle ILP optimal solution has weight at most `optFASWeight D`. -/
theorem partialCycleILP_le_optFASWeight [Finite V] [DecidableEq V] (D : WeightedDigraph V)
    {𝒞 : Finset (Finset (V × V))}
    (h𝒞 : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet D.graph C)
    {X : Finset (V × V)} (hX : PartialCycleILPOptimal D 𝒞 X) :
    fasWeight D X ≤ optFASWeight D := by
  obtain ⟨Y, hYopt⟩ := exists_isOptimalFAS D
  have hYfas := ((isOptimalFAS_iff D Y).mp hYopt).1
  obtain ⟨hYsub, hYhit⟩ := (isFeedbackArcSet_iff_hits_all_simpleCycles D.graph Y).mp hYfas
  have hYeq : fasWeight D Y = optFASWeight D :=
    ((isOptimalFAS_iff_eq_optFASWeight D Y).mp hYopt).2
  rw [← hYeq]
  exact hX.2.2 Y hYsub fun C hC => hYhit C (h𝒞 C hC)

/-- **Algorithm 1 Stopping Condition 1 (`main.tex:551`)**: if the partial Cycle ILP solution `X`
has weight matching the heuristic FAS cost `w(X(π_h))`, then the heuristic ordering `π_h` is
globally optimal for OCM. -/
theorem alg1_stop_matches_heuristic {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {𝒞 : Finset (Finset (B × B))} (h𝒞 : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyGraph C)
    {X : Finset (B × B)} (hX : PartialCycleILPOptimal G.penaltyWeightedDigraph 𝒞 X)
    {πh : Order B}
    (hmatch : fasWeight G.penaltyWeightedDigraph X =
      fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph πh)) :
    G.IsOptimalOrder πh := by
  have h𝒞' : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyWeightedDigraph.graph C := by
    simpa only [OCMInstance.penaltyWeightedDigraph_graph] using h𝒞
  have hle : fasWeight G.penaltyWeightedDigraph X ≤ optFASWeight G.penaltyWeightedDigraph :=
    partialCycleILP_le_optFASWeight G.penaltyWeightedDigraph h𝒞' hX
  have hge : optFASWeight G.penaltyWeightedDigraph ≤
      fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph πh) := by
    apply optFASWeight_le
    rw [OCMInstance.penaltyWeightedDigraph_graph]
    exact isFeedbackArcSet_reversedArcs G.penaltyGraph G.penaltyGraph_irrefl πh
  rw [G.isOptimalOrder_iff_eq_optCrossings, G.crossingCount_eq_trivialLowerBound_add_fasWeight,
    G.optCrossings_eq_trivialLowerBound_add_optFASWeight]
  omega

/-- **Algorithm 1 Stopping Condition 2 (`main.tex:552`)**: if `G_p \ X` can be topologically
sorted by `π`, then `X` is an optimal FAS of $G_p$ and `π` is globally optimal for OCM. -/
theorem alg1_stop_topological {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {𝒞 : Finset (Finset (B × B))} (h𝒞 : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyGraph C)
    {X : Finset (B × B)} (hX : PartialCycleILPOptimal G.penaltyWeightedDigraph 𝒞 X)
    {π : Order B} (hπ : IsTopologicalOrdering (deleteArcs G.penaltyGraph X) π) :
    IsOptimalFAS G.penaltyWeightedDigraph X ∧ G.IsOptimalOrder π := by
  have h𝒞' : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyWeightedDigraph.graph C := by
    simpa only [OCMInstance.penaltyWeightedDigraph_graph] using h𝒞
  have hXfas : IsFeedbackArcSet G.penaltyWeightedDigraph.graph X := by
    rw [OCMInstance.penaltyWeightedDigraph_graph, isFeedbackArcSet_iff]
    exact ⟨by simpa only [OCMInstance.penaltyWeightedDigraph_graph] using hX.1, hπ.acyclic⟩
  have hle := partialCycleILP_le_optFASWeight G.penaltyWeightedDigraph h𝒞' hX
  have hge := optFASWeight_le G.penaltyWeightedDigraph hXfas
  have hXopt : IsOptimalFAS G.penaltyWeightedDigraph X :=
    (isOptimalFAS_iff_eq_optFASWeight _ _).mpr ⟨hXfas, le_antisymm hle hge⟩
  exact ⟨hXopt, G.isOptimalOrder_of_isOptimalFAS_topological hXopt hπ⟩

/-- **Algorithm 1 Step 4–5 Progress Lemma (`main.tex:544-546, 557`)**: for any fixed heuristic
ordering `πh`, every simple directed cycle `C` in `G' = G \ X` contains at least one arc
contradicting `πh` (`πh e.2 < πh e.1`). Consequently, whenever `G \ X` cannot be topologically
sorted, there exists an arc `e ∈ E(G \ X)` contradicting `πh` that lies on a simple cycle `C` of
`G \ X` (hence `C` is a simple cycle of `G` with `C ∉ 𝒞`, strictly enlarging `𝒞`). -/
theorem alg1_contradicting_edge_on_cycle [Fintype V] [DecidableEq V]
    (D : WeightedDigraph V)
    (hirr : ∀ v : V, ¬ D.graph.Adj v v)
    {𝒞 : Finset (Finset (V × V))} {X : Finset (V × V)}
    (hX : PartialCycleILPOptimal D 𝒞 X)
    (πh : Order V) (hnot : ¬ Relation.Acyclic (deleteArcs D.graph X).Adj) :
    ∃ (e : V × V) (C : Finset (V × V)),
      (deleteArcs D.graph X).Adj e.1 e.2 ∧ πh e.2 < πh e.1 ∧
      e ∈ C ∧ IsSimpleCycleEdgeSet (deleteArcs D.graph X) C ∧
      IsSimpleCycleEdgeSet D.graph C ∧ C ∉ 𝒞 := by
  rw [acyclic_iff_no_simpleCycle] at hnot
  push Not at hnot
  obtain ⟨vs, hcyc'⟩ := hnot
  let C := cycleEdges vs hcyc'.ne_nil
  have hcyc : IsSimpleCycle D.graph vs :=
    ⟨hcyc'.ne_nil, hcyc'.nodup, fun i => ((deleteArcs_adj D.graph X _ _).mp (hcyc'.adj_cyclic i)).1⟩
  have hcontra : ∃ e ∈ C, πh e.2 < πh e.1 := by
    by_contra hnone
    push Not at hnone
    have hpos : 0 < vs.length := List.length_pos_iff.mpr hcyc'.ne_nil
    have hstep_lt : ∀ i : Fin vs.length,
        πh vs[i.val] <
          πh (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
      intro i
      let e : V × V := (vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos))
      have heC : e ∈ C := (mem_cycleEdges_iff hcyc'.ne_nil).mpr ⟨i, rfl⟩
      have hle : πh e.1 ≤ πh e.2 := hnone e heC
      have hne : e.1 ≠ e.2 := by
        intro h
        have hadj : D.graph.Adj e.1 e.2 :=
          ((deleteArcs_adj D.graph X _ _).mp (hcyc'.adj_cyclic i)).1
        exact hirr e.2 (h ▸ hadj)
      exact lt_of_le_of_ne hle (fun h => hne (πh.injective h))
    have hwalk : ∀ k : ℕ, 0 < k → k ≤ vs.length →
        πh (vs[0]'hpos) < πh (vs[k % vs.length]'(Nat.mod_lt _ hpos)) := by
      intro k hk hle
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; exact hstep_lt ⟨0, hpos⟩
        · have hm_lt : m < vs.length := by omega
          have hprev : πh (vs[0]'hpos) < πh (vs[m]'hm_lt) := by
            simpa [Nat.mod_eq_of_lt hm_lt] using ih (by omega) (by omega)
          exact lt_trans hprev (hstep_lt ⟨m, hm_lt⟩)
    have hloop := hwalk vs.length hpos le_rfl
    simp only [Nat.mod_self] at hloop
    exact lt_irrefl _ hloop
  obtain ⟨e, heC, he_rev⟩ := hcontra
  have hnot_in : C ∉ 𝒞 := by
    intro hC_in
    obtain ⟨f, hf⟩ := hX.2.1 C hC_in
    rcases Finset.mem_inter.mp hf with ⟨hfC, hfX⟩
    exact ((deleteArcs_adj D.graph X _ _).mp (hcyc'.edge_adj hfC)).2 hfX
  exact ⟨e, C, hcyc'.edge_adj heC, he_rev, heC,
    (isSimpleCycleEdgeSet_iff _ _).mpr ⟨vs, hcyc', rfl⟩,
    (isSimpleCycleEdgeSet_iff _ _).mpr ⟨vs, hcyc, rfl⟩, hnot_in⟩

/-- Existence of a partial Cycle ILP optimal solution for any finite cycle family `𝒞` of simple
cycles of `D`. -/
theorem exists_partialCycleILPOptimal [Finite V] [DecidableEq V] (D : WeightedDigraph V)
    {𝒞 : Finset (Finset (V × V))}
    (h𝒞 : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet D.graph C) :
    ∃ X : Finset (V × V), PartialCycleILPOptimal D 𝒞 X := by
  obtain ⟨X₀, hX₀opt⟩ := exists_isOptimalFAS D
  obtain ⟨hX₀sub, hX₀hit⟩ :=
    (isFeedbackArcSet_iff_hits_all_simpleCycles D.graph X₀).mp ((isOptimalFAS_iff D X₀).mp hX₀opt).1
  let S : Set ℕ := {k | ∃ X : Finset (V × V),
    (∀ e ∈ X, D.graph.Adj e.1 e.2) ∧ (∀ C ∈ 𝒞, (C ∩ X).Nonempty) ∧ fasWeight D X = k}
  have hneS : S.Nonempty :=
    ⟨fasWeight D X₀, X₀, hX₀sub, fun C hC => hX₀hit C (h𝒞 C hC), rfl⟩
  rcases WellFounded.min_mem Nat.lt_wfRel.wf S hneS with ⟨X, hXsub, hXhit, hXw⟩
  refine ⟨X, hXsub, hXhit, fun Y hYsub hYhit => ?_⟩
  rw [hXw]
  exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨Y, hYsub, hYhit, rfl⟩)

/-- **Algorithm 1 Iterative Loop (`alg:exact_solver`, `main.tex:538-557`)**: starting from a finite
set `𝒞` of simple cycles of $G_p$ and a heuristic ordering `πh`, repeatedly solves the partial
Cycle ILP on `𝒞`, stops if $w(X) = w(X(\pi_h))$ (returning `πh`) or $G_p \setminus X$ is acyclic
(returning a topological sort of $G_p \setminus X$), and otherwise inserts a simple cycle of
$G_p \setminus X$ containing an arc contradicting `πh`. Terminates by strict cardinality increase
within `(arcFinset G.penaltyGraph).powerset` and returns an optimal OCM ordering. -/
noncomputable def lazyCycleGenLoop {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (πh : Order B) (𝒞 : Finset (Finset (B × B)))
    (h𝒞 : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyGraph C) :
    {π : Order B // G.IsOptimalOrder π} := by
  classical
  have h𝒞w : ∀ C ∈ 𝒞, IsSimpleCycleEdgeSet G.penaltyWeightedDigraph.graph C := by
    simpa only [OCMInstance.penaltyWeightedDigraph_graph] using h𝒞
  let X := (exists_partialCycleILPOptimal G.penaltyWeightedDigraph h𝒞w).choose
  have hX : PartialCycleILPOptimal G.penaltyWeightedDigraph 𝒞 X :=
    (exists_partialCycleILPOptimal G.penaltyWeightedDigraph h𝒞w).choose_spec
  by_cases hmatch : fasWeight G.penaltyWeightedDigraph X =
      fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph πh)
  · exact ⟨πh, alg1_stop_matches_heuristic G h𝒞 hX hmatch⟩
  · by_cases hacyc : Relation.Acyclic (deleteArcs G.penaltyGraph X).Adj
    · exact ⟨((acyclic_iff_exists_isTopologicalOrdering _).mp hacyc).choose,
        (alg1_stop_topological G h𝒞 hX
          ((acyclic_iff_exists_isTopologicalOrdering _).mp hacyc).choose_spec).2⟩
    · have hirrW : ∀ v : B, ¬ G.penaltyWeightedDigraph.graph.Adj v v := by
        simpa only [OCMInstance.penaltyWeightedDigraph_graph] using G.penaltyGraph_irrefl
      have hacycW : ¬ Relation.Acyclic (deleteArcs G.penaltyWeightedDigraph.graph X).Adj := by
        simpa only [OCMInstance.penaltyWeightedDigraph_graph] using hacyc
      have hex := alg1_contradicting_edge_on_cycle G.penaltyWeightedDigraph hirrW hX πh hacycW
      have hC_prop := hex.choose_spec.choose_spec
      have hC_cyc : IsSimpleCycleEdgeSet G.penaltyGraph hex.choose_spec.choose := by
        simpa only [OCMInstance.penaltyWeightedDigraph_graph] using hC_prop.2.2.2.2.1
      have h𝒞' : ∀ C' ∈ insert hex.choose_spec.choose 𝒞,
          IsSimpleCycleEdgeSet G.penaltyGraph C' := by
        intro C' hC'
        rcases Finset.mem_insert.mp hC' with rfl | hmem
        · exact hC_cyc
        · exact h𝒞 C' hmem
      exact lazyCycleGenLoop G πh (insert hex.choose_spec.choose 𝒞) h𝒞'
termination_by (arcFinset G.penaltyGraph).powerset.card - 𝒞.card
decreasing_by
  have hsub_pow : insert hex.choose_spec.choose 𝒞 ⊆ (arcFinset G.penaltyGraph).powerset := by
    intro C' hC'
    rw [Finset.mem_powerset]
    intro e he
    exact (mem_arcFinset G.penaltyGraph).mpr ((h𝒞' C' hC').subset_arcs he)
  have hnot : hex.choose_spec.choose ∉ 𝒞 := hC_prop.2.2.2.2.2
  have hins : (insert hex.choose_spec.choose 𝒞).card = 𝒞.card + 1 :=
    Finset.card_insert_of_notMem hnot
  have hle : (insert hex.choose_spec.choose 𝒞).card ≤ (arcFinset G.penaltyGraph).powerset.card :=
    Finset.card_le_card hsub_pow
  simpa only [Finset.card_powerset] using (by omega :
    (arcFinset G.penaltyGraph).powerset.card - (insert hex.choose_spec.choose 𝒞).card <
      (arcFinset G.penaltyGraph).powerset.card - 𝒞.card)

/-- **Algorithm 1 (`alg:exact_solver`, `main.tex:538-557`)**: exact OCM solver initialized with
$\mathcal{C} = \emptyset$ and heuristic ordering `πh`. -/
noncomputable def exactSolverLazyCycleGen {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (πh : Order B) : Order B :=
  (lazyCycleGenLoop G πh ∅ (fun _ h => absurd h (Finset.notMem_empty _))).1

/-- **Correctness and Optimality of Algorithm 1 (`alg:exact_solver`, `main.tex:538-557`)**:
lazy cycle generation starting from $\mathcal{C} = \emptyset$ and any heuristic ordering `πh`
always terminates and returns an optimal OCM ordering of `B`. -/
theorem exactSolverLazyCycleGen_isOptimalOrder {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (πh : Order B) :
    G.IsOptimalOrder (exactSolverLazyCycleGen G πh) :=
  (lazyCycleGenLoop G πh ∅ (fun _ h => absurd h (Finset.notMem_empty _))).2

end Algorithm1

/-! ### Part 4: Branch & Bound and Cycle Lower Bounds (`sec:branching`, `main.tex:558-575`) -/

section BranchAndBound

variable {V : Type*}

/-- **Branching Rule Soundness (`main.tex:560-565`)**: given a partial selection `S` and an
uncovered cycle `C ∈ 𝒞`, an arc set `X ⊇ S` hits every cycle in `𝒞` if and only if for some
branch arc `e ∈ C`, `X ⊇ insert e S` and `X` hits every cycle in `𝒞`. -/
theorem branching_rule_sound [DecidableEq V] {𝒞 : Finset (Finset (V × V))}
    {S X : Finset (V × V)} {C : Finset (V × V)} (hC : C ∈ 𝒞) :
    (S ⊆ X ∧ ∀ C' ∈ 𝒞, (C' ∩ X).Nonempty) ↔
      ∃ e ∈ C, insert e S ⊆ X ∧ ∀ C' ∈ 𝒞, (C' ∩ X).Nonempty := by
  constructor
  · rintro ⟨hSX, hhit⟩
    obtain ⟨e, he⟩ := hhit C hC
    rcases Finset.mem_inter.mp he with ⟨heC, heX⟩
    exact ⟨e, heC, Finset.insert_subset_iff.mpr ⟨heX, hSX⟩, hhit⟩
  · rintro ⟨_, _, hins, hhit⟩
    exact ⟨Finset.Subset.trans (Finset.subset_insert _ _) hins, hhit⟩

/-- Minimum weight $\min_{e \in C} w(e)$ of an arc in a finite arc set `C` (and `0` if `C = ∅`). -/
def minArcWeight (w : V × V → ℕ) (C : Finset (V × V)) : ℕ :=
  if h : C.Nonempty then (C.image w).min' (h.image w) else 0

theorem minArcWeight_eq_min' (w : V × V → ℕ) {C : Finset (V × V)} (h : C.Nonempty) :
    minArcWeight w C = (C.image w).min' (h.image w) := by
  unfold minArcWeight
  simp only [h, ↓reduceDIte]

theorem minArcWeight_le (w : V × V → ℕ) {C : Finset (V × V)} {e : V × V} (he : e ∈ C) :
    minArcWeight w C ≤ w e := by
  have hne : C.Nonempty := ⟨e, he⟩
  unfold minArcWeight
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem w he)

theorem minArcWeight_congr {w₁ w₂ : V × V → ℕ} {C : Finset (V × V)}
    (h : ∀ e ∈ C, w₁ e = w₂ e) : minArcWeight w₁ C = minArcWeight w₂ C := by
  unfold minArcWeight
  by_cases hne : C.Nonempty
  · simp only [hne, ↓reduceDIte]
    have himg : C.image w₁ = C.image w₂ := Finset.image_congr h
    congr 1
  · simp only [hne, ↓reduceDIte]

/-- **Edge-Disjoint Cycle Packing Lower Bound (`main.tex:568-571`)**:
$\sum_{C \in \mathcal{P}} \min_{e \in C} w(e)$ for a list `P` of cycles. -/
def disjointCyclePackingLB (D : WeightedDigraph V) (P : List (Finset (V × V))) : ℕ :=
  (P.map fun C => minArcWeight (fun e => D.weight e.1 e.2) C).sum

theorem disjointCyclePackingLB_eq_sum (D : WeightedDigraph V) (P : List (Finset (V × V))) :
    disjointCyclePackingLB D P =
      (P.map fun C => minArcWeight (fun e => D.weight e.1 e.2) C).sum := by
  rfl

/-- **Soundness of Edge-Disjoint Cycle Packing Lower Bound (`main.tex:568-571`)**: if `P` is a
list of pairwise edge-disjoint cycles and `X` hits every cycle in `P` (in particular, if `X` is
any Feedback Arc Set of `D`), then $\sum_{C \in \mathcal{P}} \min_{e \in C} w(e) \le w(X)$. -/
theorem disjointCyclePackingLB_le_hitting [DecidableEq V] (D : WeightedDigraph V)
    {P : List (Finset (V × V))} (hdisj : P.Pairwise Disjoint)
    {X : Finset (V × V)} (hhit : ∀ C ∈ P, (C ∩ X).Nonempty) :
    disjointCyclePackingLB D P ≤ fasWeight D X := by
  induction P generalizing X with
  | nil =>
    simp [disjointCyclePackingLB]
  | cons C rest ih =>
    rw [List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hC_disj, hrest_disj⟩
    obtain ⟨e, he⟩ := hhit C List.mem_cons_self
    rcases Finset.mem_inter.mp he with ⟨heC, heX⟩
    have hhit_rest : ∀ C' ∈ rest, (C' ∩ (X.erase e)).Nonempty := by
      intro C' hC'
      obtain ⟨f, hf⟩ := hhit C' (List.mem_cons_of_mem C hC')
      rcases Finset.mem_inter.mp hf with ⟨hfC', hfX⟩
      have hne : f ≠ e := fun h => by
        subst h
        exact Finset.disjoint_left.mp (hC_disj C' hC') heC hfC'
      exact ⟨f, Finset.mem_inter.mpr ⟨hfC', Finset.mem_erase.mpr ⟨hne, hfX⟩⟩⟩
    have hih := ih hrest_disj hhit_rest
    have hmin : minArcWeight (fun a => D.weight a.1 a.2) C ≤ D.weight e.1 e.2 :=
      minArcWeight_le (fun a => D.weight a.1 a.2) heC
    have hsplit : fasWeight D X = D.weight e.1 e.2 + fasWeight D (X.erase e) := by
      rw [fasWeight_eq_sum, fasWeight_eq_sum, ← Finset.add_sum_erase _ _ heX]
    simp only [disjointCyclePackingLB, List.map_cons, List.sum_cons] at hih ⊢
    omega

/-- Corollary (`main.tex:568-571`): for any list `P` of pairwise edge-disjoint simple cycles of
`D`, `disjointCyclePackingLB D P ≤ fasWeight D X` for every Feedback Arc Set `X` of `D`. -/
theorem disjointCyclePackingLB_le_fasWeight [DecidableEq V] (D : WeightedDigraph V)
    {P : List (Finset (V × V))} (hcyc : ∀ C ∈ P, IsSimpleCycleEdgeSet D.graph C)
    (hdisj : P.Pairwise Disjoint) {X : Finset (V × V)} (hX : IsFeedbackArcSet D.graph X) :
    disjointCyclePackingLB D P ≤ fasWeight D X := by
  obtain ⟨_, hhit⟩ := (isFeedbackArcSet_iff_hits_all_simpleCycles D.graph X).mp hX
  exact disjointCyclePackingLB_le_hitting D hdisj fun C hC => hhit C (hcyc C hC)

/-- Single step of the improved residual-weight cycle lower bound (`main.tex:573`): computes
$\delta = \min_{e \in C} w(e)$ and subtracts $\delta$ from the residual weight of each
$e \in C$. -/
def residualCycleStep [DecidableEq V] (w : V × V → ℕ) (C : Finset (V × V)) :
    ℕ × (V × V → ℕ) :=
  let δ := minArcWeight w C
  (δ, fun e => if e ∈ C then w e - δ else w e)

/-- Iterative loop of the improved residual-weight cycle lower bound (`main.tex:573`), returning
the accumulated lower bound and final residual weights. -/
def residualCycleLoop [DecidableEq V] (w : V × V → ℕ) :
    List (Finset (V × V)) → ℕ × (V × V → ℕ)
  | [] => (0, w)
  | C :: rest =>
    let step := residualCycleStep w C
    let tail := residualCycleLoop step.2 rest
    (step.1 + tail.1, tail.2)

/-- **Improved Residual-Weight (Dual) Cycle Lower Bound (`main.tex:573`)** allowing cycles to share
edges. -/
def residualCycleLB [DecidableEq V] (D : WeightedDigraph V) (cs : List (Finset (V × V))) : ℕ :=
  (residualCycleLoop (fun e => D.weight e.1 e.2) cs).1

@[simp]
theorem residualCycleLoop_nil [DecidableEq V] (w : V × V → ℕ) :
    residualCycleLoop w [] = (0, w) := by
  rfl

theorem residualCycleLoop_cons [DecidableEq V] (w : V × V → ℕ) (C : Finset (V × V))
    (rest : List (Finset (V × V))) :
    residualCycleLoop w (C :: rest) =
      let δ := minArcWeight w C
      let tail := residualCycleLoop (fun e => if e ∈ C then w e - δ else w e) rest
      (δ + tail.1, tail.2) := by
  rfl

theorem residualCycleLB_eq [DecidableEq V] (D : WeightedDigraph V) (cs : List (Finset (V × V))) :
    residualCycleLB D cs = (residualCycleLoop (fun e => D.weight e.1 e.2) cs).1 := by
  rfl

/-- Core dual-feasibility invariant for `residualCycleLoop` (`main.tex:573`): for every arc set
`X` hitting all cycles in `cs`, `lb + ∑_{e ∈ X} w_res(e) ≤ ∑_{e ∈ X} w(e)`. -/
theorem residualCycleLoop_invariant [DecidableEq V] (w : V × V → ℕ)
    (cs : List (Finset (V × V))) {X : Finset (V × V)}
    (hhit : ∀ C ∈ cs, (C ∩ X).Nonempty) :
    (residualCycleLoop w cs).1 + ∑ e ∈ X, (residualCycleLoop w cs).2 e ≤ ∑ e ∈ X, w e := by
  induction cs generalizing w with
  | nil =>
    simp [residualCycleLoop]
  | cons C rest ih =>
    simp only [residualCycleLoop]
    set δ := minArcWeight w C
    set w' : V × V → ℕ := fun e => if e ∈ C then w e - δ else w e
    have hstep_eq : residualCycleStep w C = (δ, w') := rfl
    simp only [hstep_eq]
    have hih := ih w' (fun C' hC' => hhit C' (List.mem_cons_of_mem C hC'))
    obtain ⟨e₀, he₀⟩ := hhit C List.mem_cons_self
    rcases Finset.mem_inter.mp he₀ with ⟨he₀C, he₀X⟩
    have hle_e₀ : δ ≤ w e₀ := minArcWeight_le w he₀C
    have hdrop : δ + ∑ e ∈ X, w' e ≤ ∑ e ∈ X, w e := by
      rw [← Finset.add_sum_erase _ _ he₀X, ← Finset.add_sum_erase _ _ he₀X]
      have hrest_le : ∑ e ∈ X.erase e₀, w' e ≤ ∑ e ∈ X.erase e₀, w e := by
        refine Finset.sum_le_sum fun e _ => ?_
        dsimp only [w']
        split_ifs
        · exact Nat.sub_le _ _
        · exact le_rfl
      have he₀_eq : w' e₀ = w e₀ - δ := by simp [w', he₀C]
      rw [he₀_eq]
      omega
    omega

/-- **Soundness of Improved Residual-Weight Lower Bound (`main.tex:573`)**: for any list `cs` of
(possibly overlapping!) simple cycles of `D`, `residualCycleLB D cs` is a valid lower bound on the
weight of every Feedback Arc Set `X` of `D`. -/
theorem residualCycleLB_le_fasWeight [DecidableEq V] (D : WeightedDigraph V)
    {cs : List (Finset (V × V))} (hcyc : ∀ C ∈ cs, IsSimpleCycleEdgeSet D.graph C)
    {X : Finset (V × V)} (hX : IsFeedbackArcSet D.graph X) :
    residualCycleLB D cs ≤ fasWeight D X := by
  obtain ⟨_, hhit⟩ := (isFeedbackArcSet_iff_hits_all_simpleCycles D.graph X).mp hX
  have hinv := residualCycleLoop_invariant (fun e => D.weight e.1 e.2) cs
    (fun C hC => hhit C (hcyc C hC))
  rw [residualCycleLB, fasWeight_eq_sum]
  omega

/-- Corollary: `residualCycleLB D cs ≤ optFASWeight D` for any list `cs` of simple cycles of `D`. -/
theorem residualCycleLB_le_optFASWeight [Finite V] [DecidableEq V] (D : WeightedDigraph V)
    {cs : List (Finset (V × V))} (hcyc : ∀ C ∈ cs, IsSimpleCycleEdgeSet D.graph C) :
    residualCycleLB D cs ≤ optFASWeight D := by
  obtain ⟨X, hXopt⟩ := exists_isOptimalFAS D
  rw [← ((isOptimalFAS_iff_eq_optFASWeight D X).mp hXopt).2]
  exact residualCycleLB_le_fasWeight D hcyc ((isOptimalFAS_iff D X).mp hXopt).1

private theorem residualCycleLoop_congr [DecidableEq V] {w₁ w₂ : V × V → ℕ}
    {cs : List (Finset (V × V))} (h : ∀ C ∈ cs, ∀ e ∈ C, w₁ e = w₂ e) :
    (residualCycleLoop w₁ cs).1 = (residualCycleLoop w₂ cs).1 := by
  induction cs generalizing w₁ w₂ with
  | nil => rfl
  | cons C rest ih =>
    simp only [residualCycleLoop, residualCycleStep]
    have hδ : minArcWeight w₁ C = minArcWeight w₂ C :=
      minArcWeight_congr (h C List.mem_cons_self)
    have htail :
        (residualCycleLoop
            (fun e => if e ∈ C then w₁ e - minArcWeight w₁ C else w₁ e) rest).1 =
          (residualCycleLoop
            (fun e => if e ∈ C then w₂ e - minArcWeight w₂ C else w₂ e) rest).1 := by
      apply ih
      intro C' hC' e he
      have heq := h C' (List.mem_cons_of_mem C hC') e he
      split_ifs
      · rw [heq, hδ]
      · exact heq
    rw [htail, hδ]

/-- **Generalization of Packing Lower Bound (`main.tex:573`)**: on any list of pairwise
edge-disjoint cycles, the improved residual-weight lower bound coincides identically with the
edge-disjoint cycle packing lower bound. -/
theorem residualCycleLB_eq_disjointCyclePackingLB [DecidableEq V] (D : WeightedDigraph V)
    {P : List (Finset (V × V))} (hdisj : P.Pairwise Disjoint) :
    residualCycleLB D P = disjointCyclePackingLB D P := by
  have hgen : ∀ (w : V × V → ℕ) (cs : List (Finset (V × V))), cs.Pairwise Disjoint →
      (residualCycleLoop w cs).1 = (cs.map fun C => minArcWeight w C).sum := by
    intro w cs
    induction cs generalizing w with
    | nil =>
      intro _
      simp [residualCycleLoop]
    | cons C rest ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      simp only [residualCycleLoop, residualCycleStep, List.map_cons, List.sum_cons]
      have hcongr :
          (residualCycleLoop (fun e => if e ∈ C then w e - minArcWeight w C else w e) rest).1 =
            (residualCycleLoop w rest).1 := by
        apply residualCycleLoop_congr
        intro C' hC' e he
        have hnot : e ∉ C := Finset.disjoint_right.mp (hpw.1 C' hC') he
        simp [hnot]
      rw [hcongr, ih w hpw.2]
  exact hgen (fun e => D.weight e.1 e.2) P hdisj

end BranchAndBound

end Papers.arxiv_2411_17596

end
