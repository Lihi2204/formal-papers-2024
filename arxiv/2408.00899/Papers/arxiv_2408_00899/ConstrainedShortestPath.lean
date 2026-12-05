module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Adrien Fradin, "On
   Constrained and k Shortest Paths", arXiv:2408.00899, https://arxiv.org/abs/2408.00899.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00899.SSSPLinearPrograms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Constrained Shortest Path (CSP) Problem: Theory, Recurrence, and ILPs

This module formalizes the structural theory, counterexample, dynamic programming recurrence, and
integer linear programming formulations of Section II (`main.tex:665-700, 790-800`) of Abderrahim
Bendahi and Adrien Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`):

* **Delayed digraphs & CSP distances** (`main.tex:666-668`): `DelayedDigraph` ($\omega, d : E \to
  \mathbb{R}_+$) and `NatDelayedDigraph` (integer delays for DP/Dijkstra tables), simple-path and
  simple-cycle realization (`exists_isPath_walkWeight_walkDelay_le`, `exists_isPath_cspDist_eq`),
  and the source-splitting reduction for $s = t$ (`splitSource_cspDist_eq_cspCycleDist`).
* **Failure of naive optimal substructure** (`main.tex:670-691`, Figure 2): exact 4-vertex
  counterexample `fig2Graph` showing an optimal constrained path $s \to u \to v \to s'$ whose
  prefix $s \to u \to v$ is strictly suboptimal for delay bound $b = 5$.
* **Parameterized optimal substructure & DP recurrence** (`main.tex:693-700`): `csp_prefix_optimal`,
  `natCspDist_self`, and `natCspDist_recurrence`.
* **CSP Integer Linear Programs** (`main.tex:790-800`): exactness of the $s = t$ cycle CSP ILP
  (`cspCycleILP_opt_eq_cspCycleDist`) and $s \ne t$ path CSP ILP (`cspPathILP_opt_eq_cspDist`).

Algorithms 6 and 7 (`main.tex:704-788`) are formalized in `Papers.arxiv_2408_00899.CSPAlgorithms`.
-/

namespace Papers.arxiv_2408_00899

open TauCeti

public section

/-! ### Delayed digraphs, simple-path realization, and source splitting (`main.tex:666-668`) -/

/-- A loopless directed graph equipped with non-negative edge weights `ω : V → V → ℝ≥0` and
non-negative edge delays `d : V → V → ℝ≥0` (`main.tex:666-668`). -/
@[ext]
structure DelayedDigraph (V : Type*) extends WeightedDigraph V where
  /-- Non-negative delay function `d : V → V → ℝ≥0` on directed edges. -/
  delay : V → V → NNReal

namespace DelayedDigraph

variable {V : Type*} (G : DelayedDigraph V)

/-- The underlying weighted digraph obtained by taking edge delays as weights. -/
abbrev delayGraph : WeightedDigraph V where
  digraph := G.digraph
  loopless := G.loopless
  weight := G.delay

/-- Total delay `d(p)` of a directed walk `p` in `G` (`main.tex:668`). -/
def walkDelay {u v : V} (p : G.toWeightedDigraph.Walk u v) : NNReal :=
  G.delayGraph.walkWeight p

/-- The empty walk has zero delay. -/
@[simp]
theorem walkDelay_nil (u : V) :
    G.walkDelay (ArrowWalk.nil u : G.toWeightedDigraph.Walk u u) = 0 :=
  G.delayGraph.walkWeight_nil u

/-- Extending a walk by one edge adds that edge's delay. -/
@[simp]
theorem walkDelay_cons {u v w : V} (p : G.toWeightedDigraph.Walk u v) (e : G.digraph.AdjHom v w) :
    G.walkDelay (p.cons e) = G.walkDelay p + G.delay v w :=
  G.delayGraph.walkWeight_cons p e

/-- Concatenating two walks sums their delays. -/
@[simp]
theorem walkDelay_comp {u v w : V} (p : G.toWeightedDigraph.Walk u v)
    (q : G.toWeightedDigraph.Walk v w) :
    G.walkDelay (p.comp q) = G.walkDelay p + G.walkDelay q :=
  G.delayGraph.walkWeight_comp p q

/-- The total delay of a walk equals the sum of delays along `p.arrows`. -/
theorem walkDelay_eq_sum_arrows {u v : V} (p : G.toWeightedDigraph.Walk u v) :
    G.walkDelay p = (p.arrows.map fun a ↦ G.delay a.1 a.2.1).sum :=
  G.delayGraph.walkWeight_eq_sum_arrows p

/-- Constrained shortest-path distance from `s` to `t` under delay bound `b` (`main.tex:668`). -/
noncomputable def cspDist (s t : V) (b : NNReal) : ENNReal :=
  ⨅ (p : G.toWeightedDigraph.Walk s t) (_ : G.walkDelay p ≤ b),
    (G.toWeightedDigraph.walkWeight p : ENNReal)

/-- Constrained shortest non-empty cycle distance at `s` under delay bound `b` (`main.tex:668`). -/
noncomputable def cspCycleDist (s : V) (b : NNReal) : ENNReal :=
  ⨅ (p : G.toWeightedDigraph.Walk s s) (_ : 0 < p.length) (_ : G.walkDelay p ≤ b),
    (G.toWeightedDigraph.walkWeight p : ENNReal)

/-- Every `b`-feasible walk bounds `G.cspDist s t b` from above. -/
theorem cspDist_le_walkWeight {s t : V} {b : NNReal} (p : G.toWeightedDigraph.Walk s t)
    (hd : G.walkDelay p ≤ b) :
    G.cspDist s t b ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) :=
  iInf₂_le p hd

/-- Universal lower bound on `G.cspDist s t b`. -/
theorem le_cspDist_of_forall {s t : V} {b : NNReal} {c : ENNReal}
    (h : ∀ p : G.toWeightedDigraph.Walk s t, G.walkDelay p ≤ b →
      c ≤ (G.toWeightedDigraph.walkWeight p : ENNReal)) :
    c ≤ G.cspDist s t b :=
  le_iInf₂ h

/-- The constrained distance from `s` to itself is `0` for every delay bound `b`. -/
@[simp]
theorem cspDist_self (s : V) (b : NNReal) : G.cspDist s s b = 0 :=
  le_antisymm
    (by
      have h := G.cspDist_le_walkWeight (b := b) (ArrowWalk.nil s) (by simp)
      simpa using h)
    zero_le

/-- Relaxing the delay bound can only decrease `cspDist`. -/
theorem cspDist_anti {s t : V} {b₁ b₂ : NNReal} (hb : b₁ ≤ b₂) :
    G.cspDist s t b₂ ≤ G.cspDist s t b₁ :=
  G.le_cspDist_of_forall fun p hp ↦ G.cspDist_le_walkWeight p (hp.trans hb)

/-- Every `b`-feasible non-empty closed walk at `s` bounds `G.cspCycleDist s b` from above. -/
theorem cspCycleDist_le_walkWeight {s : V} {b : NNReal} (p : G.toWeightedDigraph.Walk s s)
    (hlen : 0 < p.length) (hd : G.walkDelay p ≤ b) :
    G.cspCycleDist s b ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) :=
  (iInf_le _ p).trans ((iInf_le _ hlen).trans (iInf_le _ hd))

/-- Universal lower bound on `G.cspCycleDist s b`. -/
theorem le_cspCycleDist_of_forall {s : V} {b : NNReal} {c : ENNReal}
    (h : ∀ p : G.toWeightedDigraph.Walk s s, 0 < p.length → G.walkDelay p ≤ b →
      c ≤ (G.toWeightedDigraph.walkWeight p : ENNReal)) :
    c ≤ G.cspCycleDist s b :=
  le_iInf fun p ↦ le_iInf fun hlen ↦ le_iInf fun hd ↦ h p hlen hd

private theorem list_sum_map_le_of_nodup_subset {α : Type*} {l₁ l₂ : List α}
    (hn : l₁.Nodup) (hsub : l₁ ⊆ l₂) (f : α → NNReal) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  classical
  have hle : (l₁ : Multiset α) ≤ (l₂ : Multiset α) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ l₁
    · have h1 : Multiset.count a (l₁ : Multiset α) = 1 :=
        Multiset.count_eq_one_of_mem (Multiset.coe_nodup.2 hn) (Multiset.mem_coe.2 ha)
      have h2 : 1 ≤ Multiset.count a (l₂ : Multiset α) :=
        Multiset.one_le_count_iff_mem.2 (Multiset.mem_coe.2 (hsub ha))
      omega
    · have h0 : Multiset.count a (l₁ : Multiset α) = 0 :=
        Multiset.count_eq_zero.2 (by simpa using ha)
      omega
  have hmap : ((l₁.map f : List NNReal) : Multiset NNReal) ≤
      ((l₂.map f : List NNReal) : Multiset NNReal) := by
    simpa [Multiset.map_coe] using Multiset.map_le_map (f := f) hle
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.1 hmap
  have hsum : (l₂.map f).sum = (l₁.map f).sum + r.sum := by
    have := congrArg Multiset.sum hr
    simpa using this
  rw [hsum]
  exact le_self_add

/-- Because both weights and delays are non-negative, every walk `p` contains a simple path `q`
with `ω(q) ≤ ω(p)` and `d(q) ≤ d(p)` simultaneously (`main.tex:668, 695`). -/
theorem exists_isPath_walkWeight_walkDelay_le {s t : V} (p : G.toWeightedDigraph.Walk s t) :
    ∃ q : G.toWeightedDigraph.Walk s t, q.IsPath ∧
      G.toWeightedDigraph.walkWeight q ≤ G.toWeightedDigraph.walkWeight p ∧
      G.walkDelay q ≤ G.walkDelay p := by
  obtain ⟨q, hq, hsub⟩ := ArrowWalk.exists_isPath_arrows_subset p
  refine ⟨q, hq, ?_, ?_⟩
  · rw [G.toWeightedDigraph.walkWeight_eq_sum_arrows, G.toWeightedDigraph.walkWeight_eq_sum_arrows]
    exact list_sum_map_le_of_nodup_subset hq.nodup_arrows hsub (fun a ↦ G.weight a.1 a.2.1)
  · rw [G.walkDelay_eq_sum_arrows, G.walkDelay_eq_sum_arrows]
    exact list_sum_map_le_of_nodup_subset hq.nodup_arrows hsub (fun a ↦ G.delay a.1 a.2.1)

/-- Every non-empty closed walk `p` at `s` contains a simple cycle `c` with `ω(c) ≤ ω(p)` and
`d(c) ≤ d(p)` simultaneously (`main.tex:668`). -/
theorem exists_isCycle_walkWeight_walkDelay_le {s : V} (p : G.toWeightedDigraph.Walk s s)
    (hlen : 0 < p.length) :
    ∃ c : G.toWeightedDigraph.Walk s s, c.IsCycle ∧
      G.toWeightedDigraph.walkWeight c ≤ G.toWeightedDigraph.walkWeight p ∧
      G.walkDelay c ≤ G.walkDelay p := by
  obtain ⟨c, hc, hsub⟩ := ArrowWalk.exists_isCycle_arrows_subset p hlen
  have hnodup : c.arrows.Nodup :=
    ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c).1 hc).2
  refine ⟨c, hc, ?_, ?_⟩
  · rw [G.toWeightedDigraph.walkWeight_eq_sum_arrows, G.toWeightedDigraph.walkWeight_eq_sum_arrows]
    exact list_sum_map_le_of_nodup_subset hnodup hsub (fun a ↦ G.weight a.1 a.2.1)
  · rw [G.walkDelay_eq_sum_arrows, G.walkDelay_eq_sum_arrows]
    exact list_sum_map_le_of_nodup_subset hnodup hsub (fun a ↦ G.delay a.1 a.2.1)

/-- On a finite delayed digraph, whenever `G.cspDist s t b ≠ ⊤`, the infimum is attained by a
simple path `p` from `s` to `t` with `d(p) ≤ b` (`main.tex:668, 695`). -/
theorem exists_isPath_cspDist_eq [Finite V] {s t : V} {b : NNReal} (hreach : G.cspDist s t b ≠ ⊤) :
    ∃ p : G.toWeightedDigraph.Walk s t, p.IsPath ∧ G.walkDelay p ≤ b ∧
      (G.toWeightedDigraph.walkWeight p : ENNReal) = G.cspDist s t b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite {p : G.toWeightedDigraph.Walk s t // p.length ≤ Fintype.card V} :=
    G.toWeightedDigraph.finite_walk_length_le s t (Fintype.card V)
  let _ : Fintype {p : G.toWeightedDigraph.Walk s t // p.length ≤ Fintype.card V} :=
    Fintype.ofFinite _
  let S : Finset {p : G.toWeightedDigraph.Walk s t // p.length ≤ Fintype.card V} :=
    Finset.univ.filter fun p ↦ p.1.IsPath ∧ G.walkDelay p.1 ≤ b
  have hS_ne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hreach
    refine eq_top_iff.2 (G.le_cspDist_of_forall fun p hp ↦ ?_)
    obtain ⟨q, hq, _, hqd⟩ := G.exists_isPath_walkWeight_walkDelay_le p
    have hqlen : q.length ≤ Fintype.card V := (G.toWeightedDigraph.isPath_length_lt_card hq).le
    have hmem : (⟨q, hqlen⟩ : {p : G.toWeightedDigraph.Walk s t // p.length ≤ Fintype.card V}) ∈
        S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hqd.trans hp⟩
    rw [hem] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨⟨p, _⟩, hpS, hpmin⟩ :=
    Finset.exists_min_image S (fun q ↦ G.toWeightedDigraph.walkWeight q.1) hS_ne
  obtain ⟨hp_path, hp_del⟩ := (Finset.mem_filter.1 hpS).2
  refine ⟨p, hp_path, hp_del, le_antisymm ?_ (G.cspDist_le_walkWeight p hp_del)⟩
  refine G.le_cspDist_of_forall fun q hqd ↦ ?_
  obtain ⟨q', hq', hqw, hq'd⟩ := G.exists_isPath_walkWeight_walkDelay_le q
  have hq'len : q'.length ≤ Fintype.card V := (G.toWeightedDigraph.isPath_length_lt_card hq').le
  have hmem : (⟨q', hq'len⟩ : {r : G.toWeightedDigraph.Walk s t // r.length ≤ Fintype.card V}) ∈
      S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq', hq'd.trans hqd⟩
  have h1 : G.toWeightedDigraph.walkWeight p ≤ G.toWeightedDigraph.walkWeight q' :=
    hpmin ⟨q', hq'len⟩ hmem
  exact_mod_cast h1.trans hqw

/-- On a finite delayed digraph, whenever `G.cspCycleDist s b ≠ ⊤`, the infimum is attained by a
simple cycle `c` based at `s` with `d(c) ≤ b` (`main.tex:668`). -/
theorem exists_isCycle_cspCycleDist_eq [Finite V] {s : V} {b : NNReal}
    (hreach : G.cspCycleDist s b ≠ ⊤) :
    ∃ c : G.toWeightedDigraph.Walk s s, c.IsCycle ∧ G.walkDelay c ≤ b ∧
      (G.toWeightedDigraph.walkWeight c : ENNReal) = G.cspCycleDist s b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite {p : G.toWeightedDigraph.Walk s s // p.length ≤ Fintype.card V} :=
    G.toWeightedDigraph.finite_walk_length_le s s (Fintype.card V)
  let _ : Fintype {p : G.toWeightedDigraph.Walk s s // p.length ≤ Fintype.card V} :=
    Fintype.ofFinite _
  let S : Finset {p : G.toWeightedDigraph.Walk s s // p.length ≤ Fintype.card V} :=
    Finset.univ.filter fun p ↦ p.1.IsCycle ∧ G.walkDelay p.1 ≤ b
  have hS_ne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hreach
    refine eq_top_iff.2 (G.le_cspCycleDist_of_forall fun p hlen hp ↦ ?_)
    obtain ⟨c, hc, _, hcd⟩ := G.exists_isCycle_walkWeight_walkDelay_le p hlen
    have hclen : c.length ≤ Fintype.card V := G.toWeightedDigraph.isCycle_length_le_card hc
    have hmem : (⟨c, hclen⟩ : {p : G.toWeightedDigraph.Walk s s // p.length ≤ Fintype.card V}) ∈
        S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hcd.trans hp⟩
    rw [hem] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨⟨c, _⟩, hcS, hcmin⟩ :=
    Finset.exists_min_image S (fun q ↦ G.toWeightedDigraph.walkWeight q.1) hS_ne
  obtain ⟨hc_cyc, hc_del⟩ := (Finset.mem_filter.1 hcS).2
  refine ⟨c, hc_cyc, hc_del,
    le_antisymm ?_ (G.cspCycleDist_le_walkWeight c ((ArrowWalk.isCycle_def c).1 hc_cyc).1 hc_del)⟩
  refine G.le_cspCycleDist_of_forall fun q hlen hqd ↦ ?_
  obtain ⟨q', hq', hqw, hq'd⟩ := G.exists_isCycle_walkWeight_walkDelay_le q hlen
  have hq'len : q'.length ≤ Fintype.card V := G.toWeightedDigraph.isCycle_length_le_card hq'
  have hmem : (⟨q', hq'len⟩ : {r : G.toWeightedDigraph.Walk s s // r.length ≤ Fintype.card V}) ∈
      S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq', hq'd.trans hqd⟩
  have h1 : G.toWeightedDigraph.walkWeight c ≤ G.toWeightedDigraph.walkWeight q' :=
    hcmin ⟨q', hq'len⟩ hmem
  exact_mod_cast h1.trans hqw

/-- Source-splitting transformation `G ↦ G'` on delayed digraphs (`main.tex:668`): adds a fresh
sink vertex `none` (`s'`) receiving all incoming edges of `s` with their original weights and
delays. -/
abbrev splitSource (s : V) : DelayedDigraph (Option V) where
  toWeightedDigraph := G.toWeightedDigraph.splitSource s
  delay := fun a b ↦ G.delay (a.getD s) (b.getD s)

/-- **Source-splitting reduction for CSP (`main.tex:668`)**: finding a `b`-constrained shortest
non-empty walk from `s` to `s` in `G` is equivalent to finding a `b`-constrained shortest path
from `some s` to `none` (`s'`) in `G.splitSource s`. -/
theorem splitSource_cspDist_eq_cspCycleDist (s : V) (b : NNReal) :
    (G.splitSource s).cspDist (some s) none b = G.cspCycleDist s b := by
  have hunsplit_delay : ∀ p : (G.toWeightedDigraph.splitSource s).Walk (some s) none,
      G.walkDelay (G.toWeightedDigraph.unsplitWalk s p) = (G.splitSource s).walkDelay p := by
    intro p
    rw [G.walkDelay_eq_sum_arrows, (G.splitSource s).walkDelay_eq_sum_arrows]
    have hmap := G.toWeightedDigraph.map_endpoints_unsplitWalk s p
    have := congrArg (fun l ↦ (l.map fun e : V × V ↦ G.delay e.1 e.2).sum) hmap
    simpa [List.map_map, Function.comp_def] using this
  have hlift_delay : ∀ {c : G.toWeightedDigraph.Walk s s} (hc : c.IsCycle),
      (G.splitSource s).walkDelay (G.toWeightedDigraph.liftCycle s hc) = G.walkDelay c := by
    intro c hc
    rw [(G.splitSource s).walkDelay_eq_sum_arrows, G.walkDelay_eq_sum_arrows]
    have hmap := G.toWeightedDigraph.map_endpoints_liftCycle s hc
    have := congrArg (fun l ↦ (l.map fun e : V × V ↦ G.delay e.1 e.2).sum) hmap
    simpa [List.map_map, Function.comp_def] using this
  apply le_antisymm
  · refine G.le_cspCycleDist_of_forall fun p hlen hpd ↦ ?_
    obtain ⟨c, hc, hcw, hcd⟩ := G.exists_isCycle_walkWeight_walkDelay_le p hlen
    have hcd' : (G.splitSource s).walkDelay (G.toWeightedDigraph.liftCycle s hc) ≤ b := by
      rw [hlift_delay hc]; exact hcd.trans hpd
    calc (G.splitSource s).cspDist (some s) none b
        ≤ ((G.splitSource s).toWeightedDigraph.walkWeight
            (G.toWeightedDigraph.liftCycle s hc) : ENNReal) :=
          (G.splitSource s).cspDist_le_walkWeight _ hcd'
      _ = (G.toWeightedDigraph.walkWeight c : ENNReal) := by
          rw [G.toWeightedDigraph.walkWeight_liftCycle s hc]
      _ ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) := by exact_mod_cast hcw
  · refine (G.splitSource s).le_cspDist_of_forall fun p hpd ↦ ?_
    have hlen : 0 < (G.toWeightedDigraph.unsplitWalk s p).length :=
      G.toWeightedDigraph.unsplitWalk_pos_length s p
    have hpd' : G.walkDelay (G.toWeightedDigraph.unsplitWalk s p) ≤ b := by
      rw [hunsplit_delay p]; exact hpd
    calc G.cspCycleDist s b
        ≤ (G.toWeightedDigraph.walkWeight (G.toWeightedDigraph.unsplitWalk s p) : ENNReal) :=
          G.cspCycleDist_le_walkWeight _ hlen hpd'
      _ = ((G.splitSource s).toWeightedDigraph.walkWeight p : ENNReal) := by
          rw [G.toWeightedDigraph.walkWeight_unsplitWalk s p]

/-! ### Parameterized optimal substructure (`main.tex:693-695`) -/

/-- **Parameterized optimal substructure for CSP (`main.tex:693-695`)**: if `p₁.comp p₂` is an
optimal `b`-constrained walk from `s` to `t`, then its prefix `p₁` from `s` to `u` is optimal
among all walks (and hence all simple paths) from `s` to `u` with delay at most `d(p₁)`. -/
theorem csp_prefix_optimal {s u t : V} {b : NNReal} (p₁ : G.toWeightedDigraph.Walk s u)
    (p₂ : G.toWeightedDigraph.Walk u t)
    (hd : G.walkDelay (p₁.comp p₂) ≤ b)
    (hopt : (G.toWeightedDigraph.walkWeight (p₁.comp p₂) : ENNReal) = G.cspDist s t b) :
    (G.toWeightedDigraph.walkWeight p₁ : ENNReal) = G.cspDist s u (G.walkDelay p₁) := by
  apply le_antisymm _ (G.cspDist_le_walkWeight p₁ le_rfl)
  refine G.le_cspDist_of_forall fun q hqd ↦ ?_
  have hcomp_d : G.walkDelay (q.comp p₂) ≤ b := by
    rw [G.walkDelay_comp] at hd ⊢
    exact (add_le_add hqd le_rfl).trans hd
  have hcomp_w : (G.toWeightedDigraph.walkWeight (p₁.comp p₂) : ENNReal) ≤
      (G.toWeightedDigraph.walkWeight (q.comp p₂) : ENNReal) := by
    rw [hopt]
    exact G.cspDist_le_walkWeight (q.comp p₂) hcomp_d
  have hreal : G.toWeightedDigraph.walkWeight p₁ + G.toWeightedDigraph.walkWeight p₂ ≤
      G.toWeightedDigraph.walkWeight q + G.toWeightedDigraph.walkWeight p₂ := by
    rw [← G.toWeightedDigraph.walkWeight_comp, ← G.toWeightedDigraph.walkWeight_comp]
    exact_mod_cast hcomp_w
  exact_mod_cast le_of_add_le_add_right hreal

end DelayedDigraph

/-! ### Figure 2 counterexample to naive optimal substructure (`main.tex:670-691`) -/

/-- Exact 4-vertex graph from Figure 2 (`main.tex:671-691`): vertices `0 = s`, `1 = u`, `2 = v`,
`3 = s'`, with `(weight, delay)` labels `(0, 1) : (2, 1)`, `(0, 2) : (1, 5)`, `(1, 2) : (1, 1)`,
`(2, 3) : (1, 1)`. -/
def fig2Graph : DelayedDigraph (Fin 4) where
  digraph :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) }
  loopless := by intro a h; fin_cases a <;> simp at h
  weight := fun a b ↦
    if a = 0 ∧ b = 1 then 2
    else if a = 0 ∧ b = 2 then 1
    else if a = 1 ∧ b = 2 then 1
    else if a = 2 ∧ b = 3 then 1
    else 0
  delay := fun a b ↦
    if a = 0 ∧ b = 1 then 1
    else if a = 0 ∧ b = 2 then 5
    else if a = 1 ∧ b = 2 then 1
    else if a = 2 ∧ b = 3 then 1
    else 0

/-- **Figure 2 counterexample (`main.tex:670-691`)**: under delay bound `b = 5`, the unique
constrained shortest path from `0` (`s`) to `3` (`s'`) is `0 → 1 → 2 → 3` (weight `4`, delay `3`),
yet its prefix `0 → 1 → 2` has weight `3`, strictly exceeding `fig2Graph.cspDist 0 2 5 = 1`
(attained by `0 → 2` of weight `1` and delay `5`). -/
theorem fig2_naive_substructure_counterexample :
    ∃ (p₁ : fig2Graph.toWeightedDigraph.Walk 0 2) (p₂ : fig2Graph.toWeightedDigraph.Walk 2 3),
      (p₁.comp p₂).IsPath ∧
      fig2Graph.walkDelay (p₁.comp p₂) = 3 ∧
      fig2Graph.toWeightedDigraph.walkWeight (p₁.comp p₂) = 4 ∧
      (fig2Graph.toWeightedDigraph.walkWeight (p₁.comp p₂) : ENNReal) =
        fig2Graph.cspDist 0 3 5 ∧
      fig2Graph.cspDist 0 2 5 = (1 : NNReal) ∧
      fig2Graph.cspDist 0 2 5 < (fig2Graph.toWeightedDigraph.walkWeight p₁ : ENNReal) := by
  have h01 : fig2Graph.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : fig2Graph.digraph.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : fig2Graph.digraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : fig2Graph.digraph.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let p₁ : fig2Graph.toWeightedDigraph.Walk 0 2 := ((ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩
  let p₂ : fig2Graph.toWeightedDigraph.Walk 2 3 := (ArrowWalk.nil 2).cons ⟨h23⟩
  let p02 : fig2Graph.toWeightedDigraph.Walk 0 2 := (ArrowWalk.nil 0).cons ⟨h02⟩
  have hwp₁ : fig2Graph.toWeightedDigraph.walkWeight p₁ = 3 := by
    simp only [p₁, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil, fig2Graph]
    norm_num
  have hdp₁ : fig2Graph.walkDelay p₁ = 2 := by
    simp only [p₁, DelayedDigraph.walkDelay_cons, DelayedDigraph.walkDelay_nil, fig2Graph]
    norm_num
  have hwp₂ : fig2Graph.toWeightedDigraph.walkWeight p₂ = 1 := by
    simp [p₂, fig2Graph]
  have hdp₂ : fig2Graph.walkDelay p₂ = 1 := by
    simp [p₂, fig2Graph]
  have hwcomp : fig2Graph.toWeightedDigraph.walkWeight (p₁.comp p₂) = 4 := by
    rw [fig2Graph.toWeightedDigraph.walkWeight_comp, hwp₁, hwp₂]; norm_num
  have hdcomp : fig2Graph.walkDelay (p₁.comp p₂) = 3 := by
    rw [fig2Graph.walkDelay_comp, hdp₁, hdp₂]; norm_num
  have hpath : (p₁.comp p₂).IsPath := by
    rw [ArrowWalk.isPath_def]
    simp [p₁, p₂]
  have hwalk02_cases : ∀ q : fig2Graph.toWeightedDigraph.Walk 0 2,
      (fig2Graph.toWeightedDigraph.walkWeight q = 1 ∧ fig2Graph.walkDelay q = 5) ∨
      (fig2Graph.toWeightedDigraph.walkWeight q = 3 ∧ fig2Graph.walkDelay q = 2) := by
    intro q
    let _ : Quiver (Fin 4) := ⟨fig2Graph.digraph.AdjHom⟩
    cases q with
    | @cons v _ q' e =>
      have hv : v = 0 ∨ v = 1 := by
        have he := e.down
        fin_cases v <;> simp [fig2Graph] at he ⊢
      rcases hv with rfl | rfl
      · cases q' with
        | nil =>
          left
          constructor
          · change fig2Graph.toWeightedDigraph.walkWeight (ArrowWalk.cons (ArrowWalk.nil 0) e) = 1
            rw [WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil]
            simp [fig2Graph]
          · change fig2Graph.walkDelay (ArrowWalk.cons (ArrowWalk.nil 0) e) = 5
            rw [DelayedDigraph.walkDelay_cons, DelayedDigraph.walkDelay_nil]
            simp [fig2Graph]
        | @cons a _ _ f =>
          have hf := f.down
          fin_cases a <;> simp [fig2Graph] at hf
      · cases q' with
        | @cons a _ q'' f =>
          have ha : a = 0 := by
            have hf := f.down
            fin_cases a <;> simp [fig2Graph] at hf ⊢
          subst ha
          cases q'' with
          | nil =>
            right
            constructor
            · change fig2Graph.toWeightedDigraph.walkWeight
                (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil 0) f) e) = 3
              rw [WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_cons,
                WeightedDigraph.walkWeight_nil]
              simp only [fig2Graph]
              norm_num
            · change fig2Graph.walkDelay
                (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil 0) f) e) = 2
              rw [DelayedDigraph.walkDelay_cons, DelayedDigraph.walkDelay_cons,
                DelayedDigraph.walkDelay_nil]
              simp only [fig2Graph]
              norm_num
          | @cons b _ _ g =>
            have hg := g.down
            fin_cases b <;> simp [fig2Graph] at hg
  have hdist03 : fig2Graph.cspDist 0 3 5 = (4 : NNReal) := by
    apply le_antisymm
    · rw [← hwcomp]
      exact fig2Graph.cspDist_le_walkWeight (p₁.comp p₂) (by rw [hdcomp]; norm_num)
    · refine fig2Graph.le_cspDist_of_forall fun q hqd ↦ ?_
      let _ : Quiver (Fin 4) := ⟨fig2Graph.digraph.AdjHom⟩
      cases q with
      | @cons v _ q' e =>
        have hv : v = 2 := by
          have he := e.down
          fin_cases v <;> simp [fig2Graph] at he ⊢
        subst hv
        rcases hwalk02_cases q' with ⟨hw1, hd5⟩ | ⟨hw3, _⟩
        · change fig2Graph.walkDelay (ArrowWalk.cons q' e) ≤ 5 at hqd
          rw [fig2Graph.walkDelay_cons, hd5] at hqd
          have h23d : fig2Graph.delay 2 3 = 1 := by simp [fig2Graph]
          rw [h23d] at hqd
          norm_num at hqd
        · change ((4 : NNReal) : ENNReal) ≤
            (fig2Graph.toWeightedDigraph.walkWeight (ArrowWalk.cons q' e) : ENNReal)
          rw [fig2Graph.toWeightedDigraph.walkWeight_cons, hw3]
          have h23w : fig2Graph.weight 2 3 = 1 := by simp [fig2Graph]
          rw [h23w]
          norm_num
  have hdist02 : fig2Graph.cspDist 0 2 5 = (1 : NNReal) := by
    apply le_antisymm
    · have hw02 : fig2Graph.toWeightedDigraph.walkWeight p02 = 1 := by simp [p02, fig2Graph]
      have hd02 : fig2Graph.walkDelay p02 = 5 := by simp [p02, fig2Graph]
      rw [← hw02]
      exact fig2Graph.cspDist_le_walkWeight p02 (by rw [hd02])
    · refine fig2Graph.le_cspDist_of_forall fun q _ ↦ ?_
      rcases hwalk02_cases q with ⟨hw1, _⟩ | ⟨hw3, _⟩
      · rw [hw1]
      · rw [hw3]; norm_num
  refine ⟨p₁, p₂, hpath, hdcomp, hwcomp, by rw [hwcomp, hdist03], hdist02, ?_⟩
  rw [hdist02, hwp₁]
  norm_num

/-! ### Integer-delay digraphs & dynamic programming recurrence (`main.tex:697-700`) -/

/-- A loopless weighted digraph with integer delays `d : V → V → ℕ`, matching the `n × (b + 1)`
dynamic programming table of Algorithms 6 and 7 (`main.tex:697-788`). -/
@[ext]
structure NatDelayedDigraph (V : Type*) extends WeightedDigraph V where
  /-- Non-negative integer delay function `d : V → V → ℕ`. -/
  delay : V → V → ℕ

namespace NatDelayedDigraph

variable {V : Type*} (G : NatDelayedDigraph V)

/-- Embed a `NatDelayedDigraph` into a `DelayedDigraph` by casting integer delays to `ℝ≥0`. -/
abbrev toDelayedDigraph : DelayedDigraph V where
  toWeightedDigraph := G.toWeightedDigraph
  delay := fun u v ↦ (G.delay u v : NNReal)

/-- Integer total delay of a directed walk `p` in `G`. -/
def natWalkDelay {u v : V} (p : G.toWeightedDigraph.Walk u v) : ℕ :=
  (p.arrows.map fun a ↦ G.delay a.1 a.2.1).sum

@[simp]
theorem natWalkDelay_nil (u : V) :
    G.natWalkDelay (ArrowWalk.nil u : G.toWeightedDigraph.Walk u u) = 0 := by
  simp [natWalkDelay, ArrowWalk.arrows_nil]

@[simp]
theorem natWalkDelay_cons {u v w : V} (p : G.toWeightedDigraph.Walk u v)
    (e : G.digraph.AdjHom v w) :
    G.natWalkDelay (p.cons e) = G.natWalkDelay p + G.delay v w := by
  simp [natWalkDelay, ArrowWalk.arrows_cons]

@[simp]
theorem natWalkDelay_comp {u v w : V} (p : G.toWeightedDigraph.Walk u v)
    (q : G.toWeightedDigraph.Walk v w) :
    G.natWalkDelay (p.comp q) = G.natWalkDelay p + G.natWalkDelay q := by
  simp [natWalkDelay, ArrowWalk.arrows_comp]

/-- Casting `G.natWalkDelay p` to `ℝ≥0` equals `G.toDelayedDigraph.walkDelay p`. -/
theorem coe_natWalkDelay {u v : V} (p : G.toWeightedDigraph.Walk u v) :
    (G.natWalkDelay p : NNReal) = G.toDelayedDigraph.walkDelay p := by
  rw [G.toDelayedDigraph.walkDelay_eq_sum_arrows, natWalkDelay]
  simp [Function.comp_def]

/-- Constrained shortest-path distance `d[t][b]` for integer delay bound `b : ℕ` (`main.tex:697`).
-/
noncomputable def natCspDist (s t : V) (b : ℕ) : ENNReal :=
  G.toDelayedDigraph.cspDist s t (b : NNReal)

/-- Every walk with `G.natWalkDelay p ≤ b` bounds `G.natCspDist s t b` from above. -/
theorem natCspDist_le_walkWeight {s t : V} {b : ℕ} (p : G.toWeightedDigraph.Walk s t)
    (hd : G.natWalkDelay p ≤ b) :
    G.natCspDist s t b ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) := by
  refine G.toDelayedDigraph.cspDist_le_walkWeight p ?_
  rw [← G.coe_natWalkDelay]
  exact_mod_cast hd

/-- Universal lower bound on `G.natCspDist s t b`. -/
theorem le_natCspDist_of_forall {s t : V} {b : ℕ} {c : ENNReal}
    (h : ∀ p : G.toWeightedDigraph.Walk s t, G.natWalkDelay p ≤ b →
      c ≤ (G.toWeightedDigraph.walkWeight p : ENNReal)) :
    c ≤ G.natCspDist s t b := by
  refine G.toDelayedDigraph.le_cspDist_of_forall fun p hd ↦ h p ?_
  rw [← G.coe_natWalkDelay] at hd
  exact_mod_cast hd

/-- Base case of the DP recurrence (`main.tex:698`): `d[s][ℓ] = 0`. -/
@[simp]
theorem natCspDist_self (s : V) (ℓ : ℕ) : G.natCspDist s s ℓ = 0 :=
  G.toDelayedDigraph.cspDist_self s (ℓ : NNReal)

/-- Monotonicity of `natCspDist` in the delay budget. -/
theorem natCspDist_anti {s t : V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    G.natCspDist s t ℓ₂ ≤ G.natCspDist s t ℓ₁ :=
  G.toDelayedDigraph.cspDist_anti (by exact_mod_cast h)

/-- Triangle inequality for `natCspDist` across a single edge `(u, v)`. -/
theorem natCspDist_le_add_edge {s u v : V} {ℓ : ℕ} (huv : G.digraph.Adj u v)
    (hdel : G.delay u v ≤ ℓ) :
    G.natCspDist s v ℓ ≤ G.natCspDist s u (ℓ - G.delay u v) + (G.weight u v : ENNReal) := by
  unfold natCspDist DelayedDigraph.cspDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hp ↦ ?_
  have hp' : G.natWalkDelay p ≤ ℓ - G.delay u v := by
    rw [← G.coe_natWalkDelay] at hp
    exact_mod_cast hp
  have hcons_d : G.natWalkDelay (ArrowWalk.cons p ⟨huv⟩) ≤ ℓ := by
    rw [G.natWalkDelay_cons]; omega
  calc G.natCspDist s v ℓ
      ≤ (G.toWeightedDigraph.walkWeight (ArrowWalk.cons p ⟨huv⟩) : ENNReal) :=
        G.natCspDist_le_walkWeight (ArrowWalk.cons p ⟨huv⟩) hcons_d
    _ = (G.toWeightedDigraph.walkWeight p : ENNReal) + (G.weight u v : ENNReal) := by
        rw [G.toWeightedDigraph.walkWeight_cons, ENNReal.coe_add]

/-- **Dynamic programming recurrence (`main.tex:698-700`)**: for every `v ≠ s` and `ℓ : ℕ`,
`d[v][ℓ] = min_{u ∈ N^-(v), d(u, v) ≤ ℓ} (d[u][ℓ - d(u, v)] + ω(u, v))`. -/
theorem natCspDist_recurrence {s v : V} (hvs : v ≠ s) (ℓ : ℕ) :
    G.natCspDist s v ℓ =
      ⨅ (u : V) (_ : G.digraph.Adj u v) (_ : G.delay u v ≤ ℓ),
        (G.natCspDist s u (ℓ - G.delay u v) + (G.weight u v : ENNReal)) := by
  apply le_antisymm
  · exact le_iInf fun u ↦ le_iInf fun huv ↦ le_iInf fun hdel ↦ G.natCspDist_le_add_edge huv hdel
  · refine G.le_natCspDist_of_forall fun p hp ↦ ?_
    let _ : Quiver V := ⟨G.digraph.AdjHom⟩
    cases p with
    | nil => exact (hvs rfl).elim
    | @cons u _ q e =>
      have hqd : G.natWalkDelay q + G.delay u v ≤ ℓ := by
        simpa [natWalkDelay_cons] using hp
      have hdel : G.delay u v ≤ ℓ := by omega
      have hqsub : G.natWalkDelay q ≤ ℓ - G.delay u v := by omega
      calc (⨅ (u : V) (_ : G.digraph.Adj u v) (_ : G.delay u v ≤ ℓ),
              (G.natCspDist s u (ℓ - G.delay u v) + (G.weight u v : ENNReal)))
          ≤ G.natCspDist s u (ℓ - G.delay u v) + (G.weight u v : ENNReal) :=
            (iInf_le _ u).trans ((iInf_le _ e.down).trans (iInf_le _ hdel))
        _ ≤ (G.toWeightedDigraph.walkWeight q : ENNReal) + (G.weight u v : ENNReal) :=
            add_le_add (G.natCspDist_le_walkWeight q hqsub) le_rfl
        _ = (G.toWeightedDigraph.walkWeight (ArrowWalk.cons q e) : ENNReal) := by
            rw [G.toWeightedDigraph.walkWeight_cons, ENNReal.coe_add]

end NatDelayedDigraph

/-! ### Integer Linear Program formulations for CSP (`main.tex:790-800`) -/

namespace DelayedDigraph

variable {V : Type*} (G : DelayedDigraph V)

/-- Total delay `∑_{(u, v) ∈ E} x_{(u, v)} d(u, v)` of an edge-flow vector `x` (`main.tex:796`). -/
def ilpDelay [Fintype V] [DecidableRel G.digraph.Adj] (x : V → V → ℕ) : NNReal :=
  ∑ e ∈ G.toWeightedDigraph.edges, (x e.1 e.2 : NNReal) * G.delay e.1 e.2

/-- Explicit sum characterization of `G.ilpDelay x`. -/
theorem ilpDelay_eq [Fintype V] [DecidableRel G.digraph.Adj] (x : V → V → ℕ) :
    G.ilpDelay x = ∑ e ∈ G.toWeightedDigraph.edges, (x e.1 e.2 : NNReal) * G.delay e.1 e.2 := by
  rfl

/-- Feasibility for the literal `s = t` CSP cycle ILP (`main.tex:791-800`): at least one edge
leaving `s`, flow conservation at all `u ∈ V`, total delay `≤ b`, and `x_{(u, v)} ∈ {0, 1}`. -/
def IsCSPCycleILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    (s : V) (b : NNReal) (x : V → V → ℕ) : Prop :=
  (1 ≤ ∑ u ∈ G.toWeightedDigraph.outNeighbors s, x s u) ∧
  (∀ u : V,
    (∑ v ∈ G.toWeightedDigraph.outNeighbors u, (x u v : ℤ)) -
      (∑ p ∈ G.toWeightedDigraph.inNeighbors u, (x p u : ℤ)) = 0) ∧
  (G.ilpDelay x ≤ b) ∧
  (∀ u v : V, G.digraph.Adj u v → x u v = 0 ∨ x u v = 1)

/-- **Exactness of the literal `s = t` CSP ILP (`main.tex:791-800`)**: whenever a `b`-constrained
non-empty cycle at `s` exists, the minimum objective value of the CSP cycle ILP equals
`G.cspCycleDist s b`. -/
theorem cspCycleILP_opt_eq_cspCycleDist [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {b : NNReal} (hreach : G.cspCycleDist s b ≠ ⊤) :
    IsLeast
      {w : ENNReal | ∃ x : V → V → ℕ, G.IsCSPCycleILPFeasible s b x ∧
        (G.toWeightedDigraph.ilpObj x : ENNReal) = w}
      (G.cspCycleDist s b) := by
  classical
  obtain ⟨c, hc, hcd, hcw⟩ := G.exists_isCycle_cspCycleDist_eq (s := s) (b := b) hreach
  obtain ⟨hcyc_feas, hobj⟩ := G.toWeightedDigraph.walkIndicator_isCycleILPFeasible hc
  have hnodup : c.arrows.Nodup :=
    ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c).1 hc).2
  have hind_delay : G.ilpDelay (G.toWeightedDigraph.walkIndicator c) = G.walkDelay c := by
    rw [G.ilpDelay_eq, G.toWeightedDigraph.sum_cost_walkIndicator hnodup G.delay,
      G.walkDelay_eq_sum_arrows]
  refine ⟨⟨G.toWeightedDigraph.walkIndicator c,
    ⟨by rw [hcyc_feas.out_eq_one], hcyc_feas.conserve, hind_delay ▸ hcd,
      fun _ _ huv ↦ hcyc_feas.binary G.toWeightedDigraph huv⟩,
    by rw [hobj, hcw]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c', hc', harrows⟩ := G.toWeightedDigraph.exists_isCycle_of_circulation_out_pos hx.1 hx.2.1
  have hnodup' : c'.arrows.Nodup :=
    ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c').1 hc').2
  have hc'_del : G.walkDelay c' ≤ b := by
    rw [G.walkDelay_eq_sum_arrows]
    exact (G.toWeightedDigraph.sum_cost_walk_le_of_arrows hnodup' harrows G.delay).trans hx.2.2.1
  have hc'_wt : G.toWeightedDigraph.walkWeight c' ≤ G.toWeightedDigraph.ilpObj x := by
    rw [G.toWeightedDigraph.walkWeight_eq_sum_arrows, G.toWeightedDigraph.ilpObj_eq]
    exact G.toWeightedDigraph.sum_cost_walk_le_of_arrows hnodup' harrows G.weight
  exact (G.cspCycleDist_le_walkWeight c' ((ArrowWalk.isCycle_def c').1 hc').1 hc'_del).trans
    (by exact_mod_cast hc'_wt)

/-- Feasibility characterization for the `s = t` CSP cycle ILP (`main.tex:791-800`). -/
theorem cspCycleILP_feasible_iff [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {b : NNReal} :
    (∃ x : V → V → ℕ, G.IsCSPCycleILPFeasible s b x) ↔ G.cspCycleDist s b ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c', hc', harrows⟩ :=
      G.toWeightedDigraph.exists_isCycle_of_circulation_out_pos hx.1 hx.2.1
    have hnodup' : c'.arrows.Nodup :=
      ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c').1 hc').2
    have hc'_del : G.walkDelay c' ≤ b := by
      rw [G.walkDelay_eq_sum_arrows]
      exact (G.toWeightedDigraph.sum_cost_walk_le_of_arrows hnodup' harrows G.delay).trans hx.2.2.1
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      (G.cspCycleDist_le_walkWeight c' ((ArrowWalk.isCycle_def c').1 hc').1 hc'_del)
  · intro hreach
    obtain ⟨c, hc, hcd, _⟩ := G.exists_isCycle_cspCycleDist_eq (s := s) (b := b) hreach
    obtain ⟨hcyc_feas, _⟩ := G.toWeightedDigraph.walkIndicator_isCycleILPFeasible hc
    have hnodup : c.arrows.Nodup :=
      ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c).1 hc).2
    have hind_delay : G.ilpDelay (G.toWeightedDigraph.walkIndicator c) = G.walkDelay c := by
      rw [G.ilpDelay_eq, G.toWeightedDigraph.sum_cost_walkIndicator hnodup G.delay,
        G.walkDelay_eq_sum_arrows]
    exact ⟨G.toWeightedDigraph.walkIndicator c,
      by rw [hcyc_feas.out_eq_one], hcyc_feas.conserve, hind_delay ▸ hcd,
      fun _ _ huv ↦ hcyc_feas.binary G.toWeightedDigraph huv⟩

/-- Feasibility for the `s ≠ t` CSP path ILP (`main.tex:668, 790-800`): unit-flow SSSP ILP
constraints augmented with the delay constraint `∑_{(u, v) ∈ E} x_{(u, v)} d(u, v) ≤ b`. -/
def IsCSPPathILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    (s t : V) (b : NNReal) (x : V → V → ℕ) : Prop :=
  G.toWeightedDigraph.IsSSSPILPFeasible s t x ∧ G.ilpDelay x ≤ b

/-- Constructor helper for `IsCSPPathILPFeasible`. -/
theorem IsCSPPathILPFeasible.mk [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} {b : NNReal} {x : V → V → ℕ}
    (hflow : G.toWeightedDigraph.IsSSSPILPFeasible s t x) (hdel : G.ilpDelay x ≤ b) :
    G.IsCSPPathILPFeasible s t b x :=
  ⟨hflow, hdel⟩

/-- Constructor helper for `IsCSPCycleILPFeasible`. -/
theorem IsCSPCycleILPFeasible.of_cycle [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {b : NNReal} {x : V → V → ℕ}
    (hcyc : G.toWeightedDigraph.IsCycleILPFeasible s x) (hdel : G.ilpDelay x ≤ b) :
    G.IsCSPCycleILPFeasible s b x :=
  ⟨by rw [hcyc.out_eq_one], hcyc.conserve, hdel,
    fun _ _ huv ↦ hcyc.binary G.toWeightedDigraph huv⟩

/-- **Exactness of the `s ≠ t` CSP path ILP (`main.tex:668, 790-800`)**: whenever a `b`-constrained
walk from `s` to `t` exists, the minimum objective value equals `G.cspDist s t b`. -/
theorem cspPathILP_opt_eq_cspDist [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} (hst : s ≠ t) {b : NNReal} (hreach : G.cspDist s t b ≠ ⊤) :
    IsLeast
      {w : ENNReal | ∃ x : V → V → ℕ, G.IsCSPPathILPFeasible s t b x ∧
        (G.toWeightedDigraph.ilpObj x : ENNReal) = w}
      (G.cspDist s t b) := by
  classical
  obtain ⟨p, hp, hpd, hpw⟩ := G.exists_isPath_cspDist_eq (s := s) (t := t) (b := b) hreach
  obtain ⟨hfeas, hobj⟩ := G.toWeightedDigraph.walkIndicator_isSSSPILPFeasible hst hp
  have hind_delay : G.ilpDelay (G.toWeightedDigraph.walkIndicator p) = G.walkDelay p := by
    rw [G.ilpDelay_eq, G.toWeightedDigraph.sum_cost_walkIndicator hp.nodup_arrows G.delay,
      G.walkDelay_eq_sum_arrows]
  refine ⟨⟨G.toWeightedDigraph.walkIndicator p, ⟨hfeas, hind_delay ▸ hpd⟩, by rw [hobj, hpw]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨q, hq, harrows⟩ := G.toWeightedDigraph.exists_isPath_of_ssspILPFeasible hx.1
  have hq_del : G.walkDelay q ≤ b := by
    rw [G.walkDelay_eq_sum_arrows]
    exact (G.toWeightedDigraph.sum_cost_walk_le_of_arrows hq.nodup_arrows
      (fun a ha ↦ by rw [harrows a ha]) G.delay).trans hx.2
  have hq_wt : G.toWeightedDigraph.walkWeight q ≤ G.toWeightedDigraph.ilpObj x := by
    rw [G.toWeightedDigraph.walkWeight_eq_sum_arrows, G.toWeightedDigraph.ilpObj_eq]
    exact G.toWeightedDigraph.sum_cost_walk_le_of_arrows hq.nodup_arrows
      (fun a ha ↦ by rw [harrows a ha]) G.weight
  exact (G.cspDist_le_walkWeight q hq_del).trans (by exact_mod_cast hq_wt)

/-- Feasibility characterization for the `s ≠ t` CSP path ILP. -/
theorem cspPathILP_feasible_iff [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} (hst : s ≠ t) {b : NNReal} :
    (∃ x : V → V → ℕ, G.IsCSPPathILPFeasible s t b x) ↔ G.cspDist s t b ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq, harrows⟩ := G.toWeightedDigraph.exists_isPath_of_ssspILPFeasible hx.1
    have hq_del : G.walkDelay q ≤ b := by
      rw [G.walkDelay_eq_sum_arrows]
      exact (G.toWeightedDigraph.sum_cost_walk_le_of_arrows hq.nodup_arrows
        (fun a ha ↦ by rw [harrows a ha]) G.delay).trans hx.2
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (G.cspDist_le_walkWeight q hq_del)
  · intro hreach
    obtain ⟨p, hp, hpd, _⟩ := G.exists_isPath_cspDist_eq (s := s) (t := t) (b := b) hreach
    obtain ⟨hfeas, _⟩ := G.toWeightedDigraph.walkIndicator_isSSSPILPFeasible hst hp
    have hind_delay : G.ilpDelay (G.toWeightedDigraph.walkIndicator p) = G.walkDelay p := by
      rw [G.ilpDelay_eq, G.toWeightedDigraph.sum_cost_walkIndicator hp.nodup_arrows G.delay,
        G.walkDelay_eq_sum_arrows]
    exact ⟨G.toWeightedDigraph.walkIndicator p, hfeas, hind_delay ▸ hpd⟩

end DelayedDigraph

end

end Papers.arxiv_2408_00899
