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

public import Papers.arxiv_2408_00899.KShortestPaths

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer Programming Formulations for $k$ Shortest Paths

This module formalizes the integer programming formulations and counterexamples of Section III
(`main.tex:851-905`) of Abderrahim Bendahi and Adrien Fradin, *On Constrained and $k$ Shortest
Paths* (`arXiv:2408.00899`):

* **First ILP formulation & Figure 3 counterexample** (`main.tex:851-891`): exact 5-vertex graph
  `fig3Graph` with two distinct walks `C₁ ≠ C₂` sharing the exact same edge-multiplicity vector
  (`fig3_two_distinct_walks_same_edges`), refuting edge-multiplicity distinctness (`main.tex:857`).
* **Second step-indexed integer program** (`main.tex:893-905`):
  - **Formalization note counterexample (`main.tex:899`)**: the literal inequality
    $\sum_e (x^{(i+1,j)}_e - x^{(i,j)}_e) \ge 0$ forces every walk to have length *exactly* `k`,
    making the program infeasible on a 3-vertex fork `0 → 1, 0 → 2` for `k = 2`
    (`kspSecondIP_literal_counterexample`).
  - Repaired formulation (`IsKSPSecondIP`, reversing `main.tex:899` to `≤ 0`): exact
    correspondence with `k`-tuples of distinct non-empty walks of length `≤ k`, and exact
    optimality matching Algorithm 8 (`kspSecondIP_opt_eq_kspSum`).
* **Joint non-degenerate intended-domain witness** (`ksp_nondegenerate_witness`) covering both
  Algorithm 8 and the repaired step-indexed IP on a 3-vertex cyclic graph for `k = 3`.
-/

namespace Papers.arxiv_2408_00899

open TauCeti

public section

/-! ### First ILP formulation and Figure 3 counterexample (`main.tex:851-891`) -/

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- Edge multiplicity vector of a walk `p`: number of times `(u, v)` appears in `p.arrows`
(`main.tex:863`). -/
def walkEdgeMult [DecidableEq V] [DecidableRel G.digraph.Adj] {s t : V} (p : G.Walk s t)
    (u v : V) : ℕ :=
  if h : G.digraph.Adj u v then p.arrows.count ⟨u, v, ⟨h⟩⟩ else 0

/-- Feasibility of the authors' first attempted ILP (`main.tex:852-862`, reading the typo
`s^{(j)}` at lines 857 and 864 as `x^{(j)}`). -/
def IsKSPFirstILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    (s : V) (k : ℕ) (x : Fin k → V → V → ℕ) (y : Fin k → V → ℕ) : Prop :=
  (∀ i : Fin k,
    (∑ u ∈ G.outNeighbors s, (x i s u : ℤ)) - (∑ v ∈ G.inNeighbors s, (x i v s : ℤ)) =
      1 - (y i s : ℤ)) ∧
  (∀ i : Fin k, ∀ u : V, u ≠ s →
    (∑ v ∈ G.outNeighbors u, (x i u v : ℤ)) - (∑ p ∈ G.inNeighbors u, (x i p u : ℤ)) =
      -(y i u : ℤ)) ∧
  (∀ i j : Fin k, i ≠ j →
    1 ≤ ∑ e ∈ G.edges, |(x i e.1 e.2 : ℤ) - (x j e.1 e.2 : ℤ)|) ∧
  (∀ i : Fin k, ∑ u : V, y i u = 1) ∧
  (∀ i : Fin k, 1 ≤ ∑ u ∈ G.outNeighbors s, x i s u)

end WeightedDigraph

/-- Exact 5-vertex graph from Figure 3 (`main.tex:866-888`): `0 = u₀`, `1 = u₁`, `2 = u₂`,
`3 = u₃`, `4 = u₄`, with directed edges `(0, 1)`, `(1, 4)`, `(1, 2)`, `(2, 1)`, `(1, 3)`, `(3, 1)`.
-/
def fig3Graph : WeightedDigraph (Fin 5) where
  digraph :=
    { Adj := fun a b ↦
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 2) ∨
        (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) }
  loopless := by intro a h; fin_cases a <;> simp at h
  weight := fun _ _ ↦ 1

private instance instDecRelFig3 : DecidableRel fig3Graph.digraph.Adj := by
  intro a b; unfold fig3Graph; dsimp only; infer_instance

/-- **Figure 3 counterexample (`main.tex:865-891`)**: the two walks
`C₁ : u₀ → u₁ → u₂ → u₁ → u₃ → u₁ → u₄` and `C₂ : u₀ → u₁ → u₃ → u₁ → u₂ → u₁ → u₄` are distinct
(`C₁ ≠ C₂`) yet have identical edge-multiplicity vectors on every edge, so their $\ell^1$
difference in the first ILP (`main.tex:857, 864`) equals `0 < 1`. -/
theorem fig3_two_distinct_walks_same_edges :
    ∃ (_ : DecidableRel fig3Graph.digraph.Adj) (C₁ C₂ : fig3Graph.Walk 0 4),
      C₁ ≠ C₂ ∧
      (∀ u v : Fin 5, fig3Graph.walkEdgeMult C₁ u v = fig3Graph.walkEdgeMult C₂ u v) ∧
      (∑ e ∈ fig3Graph.edges,
        |(fig3Graph.walkEdgeMult C₁ e.1 e.2 : ℤ) - (fig3Graph.walkEdgeMult C₂ e.1 e.2 : ℤ)|) = 0 :=
  by
  have h01 : fig3Graph.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h14 : fig3Graph.digraph.Adj 1 4 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : fig3Graph.digraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h21 : fig3Graph.digraph.Adj 2 1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h13 : fig3Graph.digraph.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h31 : fig3Graph.digraph.Adj 3 1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  let C₁ : fig3Graph.Walk 0 4 :=
    ((((((ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h21⟩).cons ⟨h13⟩).cons ⟨h31⟩).cons ⟨h14⟩
  let C₂ : fig3Graph.Walk 0 4 :=
    ((((((ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h13⟩).cons ⟨h31⟩).cons ⟨h12⟩).cons ⟨h21⟩).cons ⟨h14⟩
  have hne : C₁ ≠ C₂ := by
    intro heq
    have hv := congrArg ArrowWalk.vertices heq
    have hv1 : C₁.vertices = [0, 1, 2, 1, 3, 1, 4] := by simp [C₁]
    have hv2 : C₂.vertices = [0, 1, 3, 1, 2, 1, 4] := by simp [C₂]
    rw [hv1, hv2] at hv
    simp at hv
  have hperm : C₁.arrows.Perm C₂.arrows := by
    have ha1 : C₁.arrows =
        [⟨0, 1, ⟨h01⟩⟩, ⟨1, 2, ⟨h12⟩⟩, ⟨2, 1, ⟨h21⟩⟩,
         ⟨1, 3, ⟨h13⟩⟩, ⟨3, 1, ⟨h31⟩⟩, ⟨1, 4, ⟨h14⟩⟩] := by
      simp [C₁, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
    have ha2 : C₂.arrows =
        [⟨0, 1, ⟨h01⟩⟩, ⟨1, 3, ⟨h13⟩⟩, ⟨3, 1, ⟨h31⟩⟩,
         ⟨1, 2, ⟨h12⟩⟩, ⟨2, 1, ⟨h21⟩⟩, ⟨1, 4, ⟨h14⟩⟩] := by
      simp [C₂, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
    rw [ha1, ha2]
    refine List.Perm.cons _ ?_
    have hsw : ([⟨1, 2, ⟨h12⟩⟩, ⟨2, 1, ⟨h21⟩⟩] ++ [⟨1, 3, ⟨h13⟩⟩, ⟨3, 1, ⟨h31⟩⟩] :
        List (Σ a b, fig3Graph.digraph.AdjHom a b)).Perm
        ([⟨1, 3, ⟨h13⟩⟩, ⟨3, 1, ⟨h31⟩⟩] ++ [⟨1, 2, ⟨h12⟩⟩, ⟨2, 1, ⟨h21⟩⟩]) :=
      List.perm_append_comm
    exact hsw.append_right [⟨1, 4, ⟨h14⟩⟩]
  have hmult : ∀ u v : Fin 5, fig3Graph.walkEdgeMult C₁ u v = fig3Graph.walkEdgeMult C₂ u v := by
    intro u v
    unfold WeightedDigraph.walkEdgeMult
    split_ifs with huv
    · exact hperm.count_eq ⟨u, v, ⟨huv⟩⟩
    · rfl
  refine ⟨instDecRelFig3, C₁, C₂, hne, hmult, ?_⟩
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [hmult]
  simp

/-! ### Second step-indexed integer program (`main.tex:893-905`) -/

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- Objective function of the step-indexed $k$-shortest-paths IP (`main.tex:896`). -/
def kspSecondIPObj [Fintype V] [DecidableRel G.digraph.Adj] (k : ℕ)
    (x : Fin k → Fin k → V → V → ℕ) : NNReal :=
  ∑ j : Fin k, ∑ i : Fin k, ∑ e ∈ G.edges, (x i j e.1 e.2 : NNReal) * G.weight e.1 e.2

/-- Literal feasibility predicate for the second step-indexed IP (`main.tex:898-903`), retaining
the literal `≥ 0` sign at line 899 (`∑_e (x^{(i+1,j)}_e - x^{(i,j)}_e) ≥ 0`). -/
def IsKSPSecondIPLiteral [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (k : ℕ) (x : Fin k → Fin k → V → V → ℕ) : Prop :=
  (∀ i j : Fin k, ∑ e ∈ G.edges, x i j e.1 e.2 ≤ 1) ∧
  (∀ (j : Fin k) (i : Fin k) (hi : i.val + 1 < k),
    ∑ e ∈ G.edges, x i j e.1 e.2 ≤ ∑ e ∈ G.edges, x ⟨i.val + 1, hi⟩ j e.1 e.2) ∧
  (∀ (j : Fin k) (hk : 0 < k), 1 ≤ ∑ v ∈ G.outNeighbors s, x ⟨0, hk⟩ j s v) ∧
  (∀ j ℓ : Fin k, j ≠ ℓ →
    1 ≤ ∑ i : Fin k, ∑ e ∈ G.edges, |(x i j e.1 e.2 : ℤ) - (x i ℓ e.1 e.2 : ℤ)|) ∧
  (∀ (j : Fin k) (i : Fin k) (hi : i.val + 1 < k) (u v : V), G.digraph.Adj u v →
    x i j u v * (∑ e ∈ G.edges.filter (fun p ↦ p.1 ≠ v), x ⟨i.val + 1, hi⟩ j e.1 e.2) = 0) ∧
  (∀ i j : Fin k, ∀ u v : V, G.digraph.Adj u v → x i j u v = 0 ∨ x i j u v = 1)

/-- Repaired feasibility predicate for the second step-indexed IP (`main.tex:898-903`), reversing
line 899 to `≤ 0` (`∑_e x^{(i+1,j)}_e ≤ ∑_e x^{(i,j)}_e`) so walks of any length `1 ≤ m ≤ k` are
admitted. -/
def IsKSPSecondIP [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (k : ℕ) (x : Fin k → Fin k → V → V → ℕ) : Prop :=
  (∀ i j : Fin k, ∑ e ∈ G.edges, x i j e.1 e.2 ≤ 1) ∧
  (∀ (j : Fin k) (i : Fin k) (hi : i.val + 1 < k),
    ∑ e ∈ G.edges, x ⟨i.val + 1, hi⟩ j e.1 e.2 ≤ ∑ e ∈ G.edges, x i j e.1 e.2) ∧
  (∀ (j : Fin k) (hk : 0 < k), 1 ≤ ∑ v ∈ G.outNeighbors s, x ⟨0, hk⟩ j s v) ∧
  (∀ j ℓ : Fin k, j ≠ ℓ →
    1 ≤ ∑ i : Fin k, ∑ e ∈ G.edges, |(x i j e.1 e.2 : ℤ) - (x i ℓ e.1 e.2 : ℤ)|) ∧
  (∀ (j : Fin k) (i : Fin k) (hi : i.val + 1 < k) (u v : V), G.digraph.Adj u v →
    x i j u v * (∑ e ∈ G.edges.filter (fun p ↦ p.1 ≠ v), x ⟨i.val + 1, hi⟩ j e.1 e.2) = 0) ∧
  (∀ i j : Fin k, ∀ u v : V, G.digraph.Adj u v → x i j u v = 0 ∨ x i j u v = 1)

/-- Encode a `k`-tuple of walks `W : Fin k → G.RootedWalk s` into step-indexed edge variables
`x i j u v ∈ {0, 1}` (`main.tex:893-905`). -/
def encodeKSPWalks [DecidableEq V] {s : V} {k : ℕ} (W : Fin k → G.RootedWalk s) :
    Fin k → Fin k → V → V → ℕ :=
  fun i j u v ↦
    match (W j).walk.arrows[i.val]? with
    | some a => if a.1 = u ∧ a.2.1 = v then 1 else 0
    | none => 0

private theorem encodeKSPWalks_sum_step [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {k : ℕ} (W : Fin k → G.RootedWalk s) (i j : Fin k) :
    ∑ e ∈ G.edges, G.encodeKSPWalks W i j e.1 e.2 =
      if i.val < (W j).length then 1 else 0 := by
  unfold encodeKSPWalks
  have hlen : (W j).walk.arrows.length = (W j).length := ArrowWalk.length_arrows (W j).walk
  split_ifs with hlt
  · have hlt' : i.val < (W j).walk.arrows.length := hlen.symm ▸ hlt
    rw [List.getElem?_eq_getElem hlt']
    let a := (W j).walk.arrows[i.val]
    have ha_mem : (a.1, a.2.1) ∈ G.edges := G.mem_edges.2 a.2.2.down
    rw [Finset.sum_eq_single (a.1, a.2.1)]
    · simp [a]
    · intro e _ hne
      have hnot : ¬ (a.1 = e.1 ∧ a.2.1 = e.2) := by
        rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
      simp [a, hnot]
    · intro hnot; exact (hnot ha_mem).elim
  · have hge : (W j).walk.arrows.length ≤ i.val := by omega
    rw [List.getElem?_eq_none hge]
    simp

private theorem encodeKSPWalks_step_weight [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {k : ℕ} (W : Fin k → G.RootedWalk s) (j : Fin k) (hlen : (W j).length ≤ k) :
    ∑ i : Fin k, ∑ e ∈ G.edges, (G.encodeKSPWalks W i j e.1 e.2 : NNReal) * G.weight e.1 e.2 =
      (W j).weight := by
  have hlen' : (W j).walk.arrows.length = (W j).length := ArrowWalk.length_arrows (W j).walk
  have hstep : ∀ i : Fin k,
      ∑ e ∈ G.edges, (G.encodeKSPWalks W i j e.1 e.2 : NNReal) * G.weight e.1 e.2 =
        match (W j).walk.arrows[i.val]? with
        | some a => G.weight a.1 a.2.1
        | none => 0 := by
    intro i
    unfold encodeKSPWalks
    cases hget : (W j).walk.arrows[i.val]? with
    | none => simp
    | some a =>
      have ha_mem : (a.1, a.2.1) ∈ G.edges := G.mem_edges.2 a.2.2.down
      rw [Finset.sum_eq_single (a.1, a.2.1)]
      · simp
      · intro e _ hne
        have hnot : ¬ (a.1 = e.1 ∧ a.2.1 = e.2) := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [hnot]
      · intro hnot; exact (hnot ha_mem).elim
  simp_rw [hstep]
  rw [RootedWalk.weight_eq, G.walkWeight_eq_sum_arrows]
  have hlist_sum : ∀ (l : List (Σ x y, G.digraph.AdjHom x y)), l.length ≤ k →
      (∑ i : Fin k, match l[i.val]? with | some a => G.weight a.1 a.2.1 | none => 0) =
        (l.map fun a ↦ G.weight a.1 a.2.1).sum := by
    intro l hl
    let g : ℕ → NNReal := fun n ↦ match l[n]? with | some a => G.weight a.1 a.2.1 | none => 0
    change ∑ i : Fin k, g i.val = _
    rw [Fin.sum_univ_eq_sum_range g k]
    have hsplit :
        Finset.range k = Finset.range l.length ∪ (Finset.range k \ Finset.range l.length) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hl)).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have hzero : ∑ x ∈ Finset.range k \ Finset.range l.length, g x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxge : l.length ≤ x := by
        have := (Finset.mem_sdiff.1 hx).2
        simp only [Finset.mem_range, not_lt] at this
        exact this
      simp [g, List.getElem?_eq_none hxge]
    rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range g l.length]
    have hofFn : List.ofFn (fun i : Fin l.length ↦ G.weight l[i.val].1 l[i.val].2.1) =
        l.map (fun a ↦ G.weight a.1 a.2.1) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← hofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g]
  exact hlist_sum (W j).walk.arrows (hlen'.symm ▸ hlen)

/-- Consecutive arrows in any walk share their intermediate endpoint (`aᵢ.2.1 = aᵢ₊₁.1`). -/
private theorem arrows_consecutive_eq {s t : V} (p : G.Walk s t) (i : ℕ)
    (hi : i + 1 < p.arrows.length) :
    p.arrows[i].2.1 = p.arrows[i + 1].1 := by
  induction p using Walk.induction with
  | nil => simp [ArrowWalk.arrows_nil] at hi
  | @cons u v q e ih =>
    have heq : (ArrowWalk.cons q e).arrows = q.arrows ++ [⟨u, v, e⟩] := ArrowWalk.arrows_cons q e
    have hlen_cons : (ArrowWalk.cons q e).arrows.length = q.arrows.length + 1 := by simp [heq]
    have hi' : i + 1 < q.arrows.length + 1 := hlen_cons ▸ hi
    by_cases hlt : i + 1 < q.arrows.length
    · have hl1 : (ArrowWalk.cons q e).arrows[i]'(by omega) = q.arrows[i]'(by omega) := by
        simp [heq, List.getElem_append_left (by omega : i < q.arrows.length)]
      have hl2 : (ArrowWalk.cons q e).arrows[i + 1]'hi = q.arrows[i + 1]'hlt := by
        simp [heq, List.getElem_append_left hlt]
      rw [hl1, hl2]
      exact ih hlt
    · have hi_eq : i + 1 = q.arrows.length := by omega
      have hi_lt : i < q.arrows.length := by omega
      have hl1 : (ArrowWalk.cons q e).arrows[i]'(by omega) = q.arrows[i]'hi_lt := by
        simp [heq, List.getElem_append_left hi_lt]
      have hl2 : (ArrowWalk.cons q e).arrows[i + 1]'hi = ⟨u, v, e⟩ := by
        simp [heq, hi_eq]
      rw [hl1, hl2]
      have hlast_map : (q.arrows.map fun a ↦ a.2.1).getLast? = some u := by
        have hv := ArrowWalk.vertices_eq_cons_map_target_arrows q
        have hgl := ArrowWalk.vertices_getLast? q
        rw [hv] at hgl
        have hne : q.arrows.map (fun a ↦ a.2.1) ≠ [] := by
          intro hnil
          have h0 := congrArg List.length hnil
          rw [List.length_map, List.length_nil] at h0
          omega
        rwa [List.getLast?_cons_of_ne_nil hne] at hgl
      have hget_last : (q.arrows.map fun a ↦ a.2.1).getLast? = some q.arrows[i].2.1 := by
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_map]
        have hsub : q.arrows.length - 1 = i := by omega
        rw [hsub, List.getElem?_eq_getElem (by rw [List.length_map]; exact hi_lt)]
        simp
      exact Option.some.inj (hget_last.symm.trans hlast_map)

/-- The first arrow of any non-empty walk from `s` starts at `s`. -/
private theorem arrows_zero_fst {s t : V} (p : G.Walk s t) (h0 : 0 < p.arrows.length) :
    p.arrows[0].1 = s := by
  induction p using Walk.induction with
  | nil => simp [ArrowWalk.arrows_nil] at h0
  | @cons u v q e ih =>
    have heq : (ArrowWalk.cons q e).arrows = q.arrows ++ [⟨u, v, e⟩] := ArrowWalk.arrows_cons q e
    by_cases hq : 0 < q.arrows.length
    · have hl : (ArrowWalk.cons q e).arrows[0]'h0 = q.arrows[0]'hq := by
        simp [heq, List.getElem_append_left hq]
      rw [hl]
      exact ih hq
    · have hqnil : q.arrows = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hqlen : q.length = 0 := by
        rw [← ArrowWalk.length_arrows q, hqnil]; rfl
      have hqs : u = s := by
        have heq0 := RootedWalk.eq_nil_of_length_eq_zero (w := (⟨u, q⟩ : G.RootedWalk s)) hqlen
        exact congrArg RootedWalk.target heq0
      have hl : (ArrowWalk.cons q e).arrows[0]'h0 = ⟨u, v, e⟩ := by
        simp [heq, hqnil]
      rw [hl]
      exact hqs

/-- Encoding any `k` pairwise distinct non-empty walks of length `≤ k` yields a feasible solution
of `IsKSPSecondIP G s k` with objective equal to the sum of their weights. -/
theorem encodeKSPWalks_isKSPSecondIP [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {k : ℕ} {W : Fin k → G.RootedWalk s}
    (hWinj : Function.Injective W)
    (hWlen : ∀ j, 0 < (W j).length ∧ (W j).length ≤ k) :
    G.IsKSPSecondIP s k (G.encodeKSPWalks W) ∧
      G.kspSecondIPObj k (G.encodeKSPWalks W) = ∑ j : Fin k, (W j).weight := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [G.encodeKSPWalks_sum_step]
    split_ifs <;> omega
  · intro j i hi
    rw [G.encodeKSPWalks_sum_step, G.encodeKSPWalks_sum_step]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (by exact lt_of_lt_of_le (Nat.lt_succ_self i.val) h1.le)).elim
    · exact Nat.zero_le 1
    · exact le_rfl
  · intro j hk
    have h0 : 0 < (W j).walk.arrows.length := by
      rw [ArrowWalk.length_arrows]; exact (hWlen j).1
    let a0 := (W j).walk.arrows[0]
    have ha0_fst : a0.1 = s := G.arrows_zero_fst (W j).walk h0
    have ha0_adj : G.digraph.Adj s a0.2.1 := ha0_fst ▸ a0.2.2.down
    have hmem : a0.2.1 ∈ G.outNeighbors s := G.mem_outNeighbors.2 ha0_adj
    have hval : G.encodeKSPWalks W ⟨0, hk⟩ j s a0.2.1 = 1 := by
      unfold encodeKSPWalks
      rw [List.getElem?_eq_getElem h0]
      simp [a0, ha0_fst]
    calc 1 = G.encodeKSPWalks W ⟨0, hk⟩ j s a0.2.1 := hval.symm
      _ ≤ ∑ v ∈ G.outNeighbors s, G.encodeKSPWalks W ⟨0, hk⟩ j s v :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  · intro j ℓ hne
    by_contra hlt
    push Not at hlt
    have hzero : ∑ i : Fin k, ∑ e ∈ G.edges,
        |(G.encodeKSPWalks W i j e.1 e.2 : ℤ) - (G.encodeKSPWalks W i ℓ e.1 e.2 : ℤ)| = 0 := by
      have hnn : 0 ≤ ∑ i : Fin k, ∑ e ∈ G.edges,
          |(G.encodeKSPWalks W i j e.1 e.2 : ℤ) - (G.encodeKSPWalks W i ℓ e.1 e.2 : ℤ)| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      omega
    have heq_step : ∀ i : Fin k, ∀ e ∈ G.edges,
        G.encodeKSPWalks W i j e.1 e.2 = G.encodeKSPWalks W i ℓ e.1 e.2 := by
      intro i e he
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hzero i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1 h1 e he
      have h3 : (G.encodeKSPWalks W i j e.1 e.2 : ℤ) = G.encodeKSPWalks W i ℓ e.1 e.2 :=
        sub_eq_zero.1 (abs_eq_zero.1 h2)
      exact_mod_cast h3
    have hverts : (W j).vertices = (W ℓ).vertices := by
      have hlen_le : ∀ a b : Fin k,
          (∀ i : Fin k, ∀ e ∈ G.edges,
            G.encodeKSPWalks W i a e.1 e.2 = G.encodeKSPWalks W i b e.1 e.2) →
          (W a).length ≤ (W b).length := by
        intro a b hab
        by_contra hgt
        push Not at hgt
        let idx : Fin k := ⟨(W b).length, lt_of_lt_of_le hgt (hWlen a).2⟩
        have hs1 := G.encodeKSPWalks_sum_step W idx a
        have hs2 := G.encodeKSPWalks_sum_step W idx b
        have hseq : ∑ e ∈ G.edges, G.encodeKSPWalks W idx a e.1 e.2 =
            ∑ e ∈ G.edges, G.encodeKSPWalks W idx b e.1 e.2 :=
          Finset.sum_congr rfl fun e he ↦ hab idx e he
        rw [hs1, hs2] at hseq
        simp [idx, hgt] at hseq
      have hlen_eq : (W j).length = (W ℓ).length :=
        le_antisymm (hlen_le j ℓ heq_step) (hlen_le ℓ j fun i e he ↦ (heq_step i e he).symm)
      have hmap_eq : (W j).walk.arrows.map (fun a ↦ (a.1, a.2.1)) =
          (W ℓ).walk.arrows.map (fun a ↦ (a.1, a.2.1)) := by
        refine List.ext_getElem
          (by rw [List.length_map, List.length_map, ArrowWalk.length_arrows,
            ArrowWalk.length_arrows]; exact hlen_eq)
          fun i hi1 hi2 ↦ ?_
        simp only [List.length_map, ArrowWalk.length_arrows] at hi1 hi2
        let idx : Fin k := ⟨i, lt_of_lt_of_le hi1 (hWlen j).2⟩
        let a := (W j).walk.arrows[i]'(by rw [ArrowWalk.length_arrows]; exact hi1)
        let b := (W ℓ).walk.arrows[i]'(by rw [ArrowWalk.length_arrows]; exact hi2)
        have ha_mem : (a.1, a.2.1) ∈ G.edges := G.mem_edges.2 a.2.2.down
        have h1 := heq_step idx (a.1, a.2.1) ha_mem
        unfold encodeKSPWalks at h1
        rw [List.getElem?_eq_getElem (by rw [ArrowWalk.length_arrows]; exact hi1),
          List.getElem?_eq_getElem (by rw [ArrowWalk.length_arrows]; exact hi2)] at h1
        simp only [idx, a, and_self, ↓reduceIte] at h1
        split_ifs at h1 with hab
        simp [hab.1, hab.2]
      change (W j).walk.vertices = (W ℓ).walk.vertices
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows,
        ArrowWalk.vertices_eq_cons_map_target_arrows]
      congr 1
      have := congrArg (List.map Prod.snd) hmap_eq
      simpa [List.map_map, Function.comp_def] using this
    exact hne (hWinj (RootedWalk.vertices_injective hverts))
  · intro j i hi u v _
    unfold encodeKSPWalks
    cases hget1 : (W j).walk.arrows[i.val]? with
    | none => simp
    | some a =>
      dsimp only
      split_ifs with ha
      · cases hget2 : (W j).walk.arrows[i.val + 1]? with
        | none => simp
        | some b =>
          have hi_lt : i.val + 1 < (W j).walk.arrows.length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.1 hge)] at hget2
            cases hget2
          have ha_eq : a = (W j).walk.arrows[i.val]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega)] at hget1
            exact (Option.some.inj hget1).symm
          have hb_eq : b = (W j).walk.arrows[i.val + 1]'hi_lt := by
            rw [List.getElem?_eq_getElem hi_lt] at hget2
            exact (Option.some.inj hget2).symm
          have hconsec : a.2.1 = b.1 := by
            rw [ha_eq, hb_eq]
            exact G.arrows_consecutive_eq (W j).walk i.val hi_lt
          have hb1v : b.1 = v := hconsec.symm.trans ha.2
          simp only [one_mul]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hnev : e.1 ≠ v := (Finset.mem_filter.1 he).2
          have hnot : ¬ (b.1 = e.1 ∧ b.2.1 = e.2) := by
            rintro ⟨h1, _⟩; exact hnev (h1.symm.trans hb1v)
          simp [hnot]
      · simp
  · intro i j u v _
    unfold encodeKSPWalks
    cases (W j).walk.arrows[i.val]? with
    | none => left; rfl
    | some a =>
      dsimp only
      split_ifs <;> simp
  · unfold kspSecondIPObj
    refine Finset.sum_congr rfl fun j _ ↦ G.encodeKSPWalks_step_weight W j (hWlen j).2

/-- Decode a single column `j` of a feasible `IsKSPSecondIP` solution into a non-empty rooted walk
of length `≤ k` whose arrows match the active `1`-entries at each step `i`. -/
private theorem decode_kspSecondIP_column [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {k : ℕ} {x : Fin k → Fin k → V → V → ℕ}
    (hx : G.IsKSPSecondIP s k x) (j : Fin k) :
    ∃ w : G.RootedWalk s, 0 < w.length ∧ w.length ≤ k ∧
      (∀ i : Fin k, ∀ e ∈ G.edges, x i j e.1 e.2 = G.encodeKSPWalks (fun _ : Fin k ↦ w)
        i j e.1 e.2) ∧
      w.weight = ∑ i : Fin k, ∑ e ∈ G.edges, (x i j e.1 e.2 : NNReal) * G.weight e.1 e.2 := by
  have hk : 0 < k := Fin.pos j
  have hex_edge : ∀ i : Fin k, ∑ e ∈ G.edges, x i j e.1 e.2 = 1 →
      ∃ e ∈ G.edges, x i j e.1 e.2 = 1 ∧ ∀ e' ∈ G.edges, e' ≠ e → x i j e'.1 e'.2 = 0 := by
    intro i hsum
    have hex : ∃ e ∈ G.edges, x i j e.1 e.2 ≠ 0 := by
      by_contra hnone; push Not at hnone
      rw [Finset.sum_eq_zero hnone] at hsum; omega
    obtain ⟨e, he, hne0⟩ := hex
    have he1 : x i j e.1 e.2 = 1 := by
      rcases hx.2.2.2.2.2 i j e.1 e.2 (G.mem_edges.1 he) with h0 | h1
      · exact (hne0 h0).elim
      · exact h1
    refine ⟨e, he, he1, fun e' he' hnee ↦ ?_⟩
    by_contra hne0'
    have he1' : x i j e'.1 e'.2 = 1 := by
      rcases hx.2.2.2.2.2 i j e'.1 e'.2 (G.mem_edges.1 he') with h0 | h1
      · exact (hne0' h0).elim
      · exact h1
    have h2 : 2 ≤ ∑ p ∈ G.edges, x i j p.1 p.2 := by
      have hpair : ({e, e'} : Finset (V × V)) ⊆ G.edges := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      calc 2 = x i j e.1 e.2 + x i j e'.1 e'.2 := by omega
        _ = ∑ p ∈ ({e, e'} : Finset (V × V)), x i j p.1 p.2 := by
            rw [Finset.sum_pair hnee.symm]
        _ ≤ ∑ p ∈ G.edges, x i j p.1 p.2 :=
            Finset.sum_le_sum_of_subset hpair
    omega
  have hbuild : ∀ (m : ℕ) (hm : m ≤ k),
      (∀ t (ht : t < m), ∑ e ∈ G.edges, x ⟨t, lt_of_lt_of_le ht hm⟩ j e.1 e.2 = 1) →
      ∃ w : G.RootedWalk s, w.length = m ∧
        (∀ t (ht : t < m) (ht' : t < w.walk.arrows.length),
          let a := w.walk.arrows[t]'ht'
          x ⟨t, lt_of_lt_of_le ht hm⟩ j a.1 a.2.1 = 1 ∧
          ∀ e ∈ G.edges, e ≠ (a.1, a.2.1) → x ⟨t, lt_of_lt_of_le ht hm⟩ j e.1 e.2 = 0) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      exact ⟨RootedWalk.nil s, rfl, fun _ ht _ ↦ (Nat.not_lt_zero _ ht).elim⟩
    | succ m ih =>
      intro hm hact
      cases m with
      | zero =>
        obtain ⟨e, he, he1, he0⟩ := hex_edge ⟨0, hm⟩ (hact 0 (Nat.zero_lt_succ 0))
        have hes : e.1 = s := by
          have hout := hx.2.2.1 j hk
          have hex_out : ∃ v ∈ G.outNeighbors s, x ⟨0, hk⟩ j s v ≠ 0 := by
            by_contra hnone; push Not at hnone
            rw [Finset.sum_eq_zero hnone] at hout; omega
          obtain ⟨v, hv, hvne⟩ := hex_out
          have hmem_sv : (s, v) ∈ G.edges := G.mem_edges.2 (G.mem_outNeighbors.1 hv)
          by_contra hnes
          have hne_pair : (s, v) ≠ e := fun h ↦ hnes (congrArg Prod.fst h).symm
          exact hvne (he0 (s, v) hmem_sv hne_pair)
        have hadj : G.digraph.Adj s e.2 := hes ▸ G.mem_edges.1 he
        let w : G.RootedWalk s := (RootedWalk.nil s).snoc hadj
        have hwlen : w.length = 1 := by simp [w]
        refine ⟨w, hwlen, fun t ht ht' ↦ ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0
        have ha : w.walk.arrows[0]'ht' = ⟨s, e.2, ⟨hadj⟩⟩ := by
          simp [w, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
        have he_eq : (s, e.2) = e := Prod.ext hes.symm rfl
        refine ⟨?_, ?_⟩
        · rw [ha]; dsimp only; rw [← hes]; exact he1
        · intro e' he' hne'
          rw [ha] at hne'
          exact he0 e' he' (by simpa [he_eq] using hne')
      | succ m =>
        obtain ⟨w0, hw0len, hw0act⟩ := ih (by omega) fun t ht ↦ hact t (by omega)
        obtain ⟨e, he, he1, he0⟩ := hex_edge ⟨m + 1, hm⟩ (hact (m + 1) (Nat.lt_succ_self _))
        have hlen_w0 : w0.walk.arrows.length = m + 1 := by
          rw [ArrowWalk.length_arrows]; exact hw0len
        have hm_lt0 : m < w0.walk.arrows.length := by omega
        have hprev := hw0act m (Nat.lt_succ_self m) hm_lt0
        let aprev := w0.walk.arrows[m]'hm_lt0
        have haprev_t : aprev.2.1 = w0.target := by
          have hlast := ArrowWalk.vertices_getLast? w0.walk
          have hverts := ArrowWalk.vertices_eq_cons_map_target_arrows w0.walk
          have hne : w0.walk.arrows.map (fun a ↦ a.2.1) ≠ [] := by
            intro hnil
            have h0 := congrArg List.length hnil
            rw [List.length_map, List.length_nil] at h0
            omega
          rw [hverts, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_getElem?] at hlast
          have hidx : (w0.walk.arrows.map fun a ↦ a.2.1).length - 1 = m := by
            rw [List.length_map]; omega
          rw [hidx, List.getElem?_eq_getElem (by rw [List.length_map]; exact hm_lt0)] at hlast
          simpa [aprev] using Option.some.inj hlast
        have he1_eq : e.1 = w0.target := by
          by_contra hne_t
          have hcont := hx.2.2.2.2.1 j ⟨m, by omega⟩ hm aprev.1 aprev.2.1 aprev.2.2.down
          have hprev1 : x ⟨m, by omega⟩ j aprev.1 aprev.2.1 = 1 := hprev.1
          rw [hprev1, one_mul] at hcont
          have hfilt : e ∈ G.edges.filter (fun p ↦ p.1 ≠ aprev.2.1) :=
            Finset.mem_filter.2 ⟨he, haprev_t.symm ▸ hne_t⟩
          have hle := Finset.single_le_sum (f := fun p : V × V ↦ x ⟨m + 1, hm⟩ j p.1 p.2)
            (fun _ _ ↦ Nat.zero_le _) hfilt
          rw [hcont] at hle
          omega
        have hadj : G.digraph.Adj w0.target e.2 := he1_eq ▸ G.mem_edges.1 he
        let w : G.RootedWalk s := w0.snoc hadj
        have hwlen : w.length = m + 1 + 1 := by simp [w, hw0len]
        refine ⟨w, hwlen, fun t ht ht' ↦ ?_⟩
        by_cases htm : t < m + 1
        · have htm' : t < w0.walk.arrows.length := by omega
          have ha_eq : w.walk.arrows[t]'ht' = w0.walk.arrows[t]'htm' := by
            have har : w.walk.arrows = w0.walk.arrows ++ [⟨w0.target, e.2, ⟨hadj⟩⟩] :=
              ArrowWalk.arrows_cons w0.walk ⟨hadj⟩
            simp [har, List.getElem_append_left htm']
          obtain ⟨hact1, hact0⟩ := hw0act t htm htm'
          refine ⟨by rw [ha_eq]; exact hact1, fun e' he' hne' ↦ ?_⟩
          rw [ha_eq] at hne'
          exact hact0 e' he' hne'
        · have ht_eq : t = m + 1 := by omega
          subst ht_eq
          have ha_eq : w.walk.arrows[m + 1]'ht' = ⟨w0.target, e.2, ⟨hadj⟩⟩ := by
            have har : w.walk.arrows = w0.walk.arrows ++ [⟨w0.target, e.2, ⟨hadj⟩⟩] :=
              ArrowWalk.arrows_cons w0.walk ⟨hadj⟩
            simp [har, hlen_w0]
          have he_eq : (w0.target, e.2) = e := Prod.ext he1_eq.symm rfl
          refine ⟨?_, ?_⟩
          · rw [ha_eq]; dsimp only; rw [← he1_eq]; exact he1
          · intro e' he' hne'
            rw [ha_eq] at hne'
            exact he0 e' he' (by simpa [he_eq] using hne')
  have hsum_anti : ∀ a b : Fin k, a.val ≤ b.val →
      ∑ e ∈ G.edges, x b j e.1 e.2 ≤ ∑ e ∈ G.edges, x a j e.1 e.2 := by
    intro a b hab
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hab
    have hstep : ∀ d (hd : a.val + d < k),
        ∑ e ∈ G.edges, x ⟨a.val + d, hd⟩ j e.1 e.2 ≤ ∑ e ∈ G.edges, x a j e.1 e.2 := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hd
        exact (hx.2.1 j ⟨a.val + d, by omega⟩ hd).trans (ihd (by omega))
    have hfin : b = ⟨a.val + r, by omega⟩ := Fin.ext hr
    rw [hfin]
    exact hstep r (by omega)
  have h0_act : ∑ e ∈ G.edges, x ⟨0, hk⟩ j e.1 e.2 = 1 := by
    have hle1 := hx.1 ⟨0, hk⟩ j
    have hge1 : 1 ≤ ∑ e ∈ G.edges, x ⟨0, hk⟩ j e.1 e.2 := by
      have hout := hx.2.2.1 j hk
      have hsub : (G.outNeighbors s).image (fun v ↦ (s, v)) ⊆ G.edges := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        exact G.mem_edges.2 (G.mem_outNeighbors.1 hv)
      calc 1 ≤ ∑ v ∈ G.outNeighbors s, x ⟨0, hk⟩ j s v := hout
        _ = ∑ e ∈ (G.outNeighbors s).image (fun v ↦ (s, v)), x ⟨0, hk⟩ j e.1 e.2 := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        _ ≤ ∑ e ∈ G.edges, x ⟨0, hk⟩ j e.1 e.2 := Finset.sum_le_sum_of_subset hsub
    omega
  let active : Finset (Fin k) := Finset.univ.filter fun i ↦ ∑ e ∈ G.edges, x i j e.1 e.2 = 1
  let m := active.card
  have hm_le : m ≤ k := (Finset.card_le_univ _).trans (by simp)
  have hm_pos : 0 < m :=
    Finset.card_pos.2 ⟨⟨0, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0_act⟩⟩
  have hprefix : ∀ i : Fin k, i ∈ active ↔ i.val < m := by
    have hmono : ∀ a b : Fin k, b ∈ active → a.val ≤ b.val → a ∈ active := by
      intro a b hb hab
      rw [Finset.mem_filter] at hb ⊢
      have h1 := hsum_anti a b hab
      have hle1 := hx.1 a j
      exact ⟨Finset.mem_univ a, by omega⟩
    have hsub_iff : active = Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ b, ?_⟩
        have hlt_sub : Finset.univ.filter (fun a : Fin k ↦ a.val ≤ b.val) ⊆ active :=
          fun a ha ↦ hmono a b hb (Finset.mem_filter.1 ha).2
        have hcard_le : b.val + 1 ≤ m := by
          have hc : (Finset.univ.filter (fun a : Fin k ↦ a.val ≤ b.val)).card = b.val + 1 := by
            have hbij : (Finset.univ.filter (fun a : Fin k ↦ a.val ≤ b.val)).card =
                (Finset.range (b.val + 1)).card := by
              refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range]; have := (Finset.mem_filter.1 ha).2; omega
              · intro a₁ _ a₂ _ h; exact Fin.ext h
              · intro n hn
                rw [Finset.mem_range] at hn
                exact ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩
            rw [hbij, Finset.card_range]
          exact hc ▸ Finset.card_le_card hlt_sub
        omega
      · have hc : (Finset.univ.filter (fun i : Fin k ↦ i.val < m)).card = m := by
          have hbij : (Finset.univ.filter (fun i : Fin k ↦ i.val < m)).card =
              (Finset.range m).card := by
            refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range]; exact (Finset.mem_filter.1 ha).2
            · intro a₁ _ a₂ _ h; exact Fin.ext h
            · intro n hn
              rw [Finset.mem_range] at hn
              exact ⟨⟨n, lt_of_lt_of_le hn hm_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩, rfl⟩
          rw [hbij, Finset.card_range]
        omega
    intro i
    rw [hsub_iff, Finset.mem_filter]
    simp
  obtain ⟨w, hwlen, hwact⟩ := hbuild m hm_le fun t ht ↦
    (Finset.mem_filter.1 ((hprefix ⟨t, lt_of_lt_of_le ht hm_le⟩).2 ht)).2
  have hlen_w : w.walk.arrows.length = m := by rw [ArrowWalk.length_arrows]; exact hwlen
  have henc_eq : ∀ i : Fin k, ∀ e ∈ G.edges,
      x i j e.1 e.2 = G.encodeKSPWalks (fun _ : Fin k ↦ w) i j e.1 e.2 := by
    intro i e he
    by_cases hi : i.val < m
    · have hi_arr : i.val < w.walk.arrows.length := by omega
      have ha := hwact i.val hi hi_arr
      unfold encodeKSPWalks
      rw [List.getElem?_eq_getElem hi_arr]
      let a := w.walk.arrows[i.val]'hi_arr
      by_cases hea : a.1 = e.1 ∧ a.2.1 = e.2
      · have he_eq : e = (a.1, a.2.1) := Prod.ext hea.1.symm hea.2.symm
        rw [he_eq]
        simpa [a] using ha.1
      · have hne : e ≠ (a.1, a.2.1) := fun h ↦ hea ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        simpa [a, hea] using ha.2 e he hne
    · have hnot : i ∉ active := fun hm ↦ hi ((hprefix i).1 hm)
      have hne1 : ∑ p ∈ G.edges, x i j p.1 p.2 ≠ 1 :=
        fun h1 ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
      have hsum0 : ∑ p ∈ G.edges, x i j p.1 p.2 = 0 := by
        have := hx.1 i j; omega
      have hx0 : x i j e.1 e.2 = 0 := (Finset.sum_eq_zero_iff.1 hsum0) e he
      unfold encodeKSPWalks
      have hge : w.walk.arrows.length ≤ i.val := by omega
      rw [List.getElem?_eq_none hge]
      exact hx0
  refine ⟨w, hwlen.symm ▸ hm_pos, hwlen.symm ▸ hm_le, henc_eq, ?_⟩
  have hwt := G.encodeKSPWalks_step_weight (k := k) (fun _ : Fin k ↦ w) j (hwlen.symm ▸ hm_le)
  rw [← hwt]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
  rw [henc_eq i e he]

/-- **Exactness of the repaired second step-indexed IP (`main.tex:893-905`)**: whenever at least
`k` distinct non-empty walks from `s` exist, the minimum objective value of `IsKSPSecondIP G s k`
equals the total weight of the `k` shortest non-empty walks returned by Algorithm 8 (`kspRun s k`).
-/
theorem kspSecondIP_opt_eq_kspSum [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (k : ℕ)
    (hcard : ∃ W : Fin k → G.RootedWalk s, Function.Injective W ∧ ∀ j, 0 < (W j).length) :
    IsLeast
      {val : NNReal | ∃ x, G.IsKSPSecondIP s k x ∧ G.kspSecondIPObj k x = val}
      (((G.kspRun s k).found.map RootedWalk.weight).sum) := by
  obtain ⟨hlen, hnd, hlen_bd, _, _⟩ := G.kspRun_correct s k hcard
  let W0 : Fin k → G.RootedWalk s := fun j ↦ (G.kspRun s k).found[j.val]'(hlen.symm ▸ j.isLt)
  have hW0_inj : Function.Injective W0 := by
    intro j₁ j₂ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  have hW0_len : ∀ j, 0 < (W0 j).length ∧ (W0 j).length ≤ k :=
    fun j ↦ hlen_bd (W0 j) (List.getElem_mem _)
  obtain ⟨hfeas0, hobj0⟩ := G.encodeKSPWalks_isKSPSecondIP hW0_inj hW0_len
  have hsum0 : ∑ j : Fin k, (W0 j).weight = ((G.kspRun s k).found.map RootedWalk.weight).sum := by
    have hofFn : ((G.kspRun s k).found.map RootedWalk.weight) =
        List.ofFn (fun j : Fin k ↦ (W0 j).weight) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [W0]
    rw [hofFn, List.sum_ofFn]
  refine ⟨⟨G.encodeKSPWalks W0, hfeas0, hobj0.trans hsum0⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  choose W hWpos hWle hWenc hWwt using fun j : Fin k ↦ G.decode_kspSecondIP_column hx j
  have hWinj : Function.Injective W := by
    intro j ℓ heq
    by_contra hne
    have hdist := hx.2.2.2.1 j ℓ hne
    have hzero : ∑ i : Fin k, ∑ e ∈ G.edges, |(x i j e.1 e.2 : ℤ) - (x i ℓ e.1 e.2 : ℤ)| = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e he ↦ ?_
      rw [hWenc j i e he, hWenc ℓ i e he, heq]
      simp [encodeKSPWalks]
    omega
  have hobj_eq : G.kspSecondIPObj k x = ∑ j : Fin k, (W j).weight := by
    unfold kspSecondIPObj
    exact Finset.sum_congr rfl fun j _ ↦ (hWwt j).symm
  rw [hobj_eq]
  exact G.kspRun_sum_le_of_injective s k hWinj hWpos

end WeightedDigraph

/-! ### Formalization note counterexample for literal Line 899 (`main.tex:899`) -/

/-- 3-vertex fork `0 → 1` (weight `1`) and `0 → 2` (weight `2`): has 2 distinct non-empty walks
from `0`, both of length `1`. -/
private def kspForkGraph : WeightedDigraph (Fin 3) where
  digraph := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦
    if u = 0 ∧ v = 1 then 1
    else if u = 0 ∧ v = 2 then 2
    else 0

private instance instDecRelKspFork : DecidableRel kspForkGraph.digraph.Adj := by
  intro u v; unfold kspForkGraph; dsimp only; infer_instance

/-- **Formalization note counterexample for literal Line 899 (`main.tex:899`)**: on `kspForkGraph`
(`0 → 1` of weight `1`, `0 → 2` of weight `2`) with `s = 0` and `k = 2`, two distinct non-empty
walks exist and the repaired IP (`IsKSPSecondIP`) has optimal value `3`, whereas the literal
inequality `∑_e (x^{(i+1,j)}_e - x^{(i,j)}_e) ≥ 0` (`IsKSPSecondIPLiteral`) has no feasible
solution at all because it forces every walk to take an edge at step 2 out of `{1, 2}`. -/
theorem kspSecondIP_literal_counterexample :
    ∃ (G : WeightedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj),
      (¬ ∃ x, G.IsKSPSecondIPLiteral 0 2 x) ∧
      (∃ x, G.IsKSPSecondIP 0 2 x ∧ G.kspSecondIPObj 2 x = 3) := by
  let G := kspForkGraph
  have h01 : G.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : G.digraph.Adj 0 2 := Or.inr ⟨rfl, rfl⟩
  have hlit_infeas : ¬ ∃ x, G.IsKSPSecondIPLiteral 0 2 x := by
    rintro ⟨x, hx⟩
    have hout0 := hx.2.2.1 ⟨0, by decide⟩ (by decide : 0 < 2)
    have hstep0 : 1 ≤ ∑ e ∈ G.edges, x ⟨0, by decide⟩ ⟨0, by decide⟩ e.1 e.2 := by
      have hsub : (G.outNeighbors 0).image (fun v ↦ (0, v)) ⊆ G.edges := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        exact G.mem_edges.2 (G.mem_outNeighbors.1 hv)
      calc 1 ≤ ∑ v ∈ G.outNeighbors 0, x ⟨0, by decide⟩ ⟨0, by decide⟩ 0 v := hout0
        _ = ∑ e ∈ (G.outNeighbors 0).image (fun v ↦ (0, v)),
              x ⟨0, by decide⟩ ⟨0, by decide⟩ e.1 e.2 := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        _ ≤ ∑ e ∈ G.edges, x ⟨0, by decide⟩ ⟨0, by decide⟩ e.1 e.2 :=
            Finset.sum_le_sum_of_subset hsub
    have hstep1 : 1 ≤ ∑ e ∈ G.edges, x ⟨1, by decide⟩ ⟨0, by decide⟩ e.1 e.2 :=
      hstep0.trans (hx.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide))
    have hex0 : ∃ v ∈ G.outNeighbors 0, x ⟨0, by decide⟩ ⟨0, by decide⟩ 0 v ≠ 0 := by
      by_contra hnone; push Not at hnone
      rw [Finset.sum_eq_zero hnone] at hout0; omega
    obtain ⟨v, hv, hvne⟩ := hex0
    have hv_adj : G.digraph.Adj 0 v := G.mem_outNeighbors.1 hv
    have hv_ne0 : v ≠ 0 := fun h ↦ G.loopless 0 (h ▸ hv_adj)
    have hfilt_eq : G.edges.filter (fun p ↦ p.1 ≠ v) = G.edges := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, WeightedDigraph.mem_edges, and_iff_left_iff_imp]
      intro hab
      have ha0 : a = 0 := by
        rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      rw [ha0]
      exact hv_ne0.symm
    have hcont := hx.2.2.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) 0 v hv_adj
    rw [hfilt_eq] at hcont
    have hmul_pos : 0 < x ⟨0, by decide⟩ ⟨0, by decide⟩ 0 v *
        ∑ e ∈ G.edges, x ⟨1, by decide⟩ ⟨0, by decide⟩ e.1 e.2 :=
      Nat.mul_pos (Nat.pos_of_ne_zero hvne) (by omega)
    rw [hcont] at hmul_pos
    exact (Nat.lt_irrefl 0 hmul_pos).elim
  let W : Fin 2 → G.RootedWalk 0 := fun j ↦
    if j = 0 then (WeightedDigraph.RootedWalk.nil 0).snoc h01
    else (WeightedDigraph.RootedWalk.nil 0).snoc h02
  have hWinj : Function.Injective W := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · simp [W] at h
    · simp [W] at h
    · rfl
  have hWlen : ∀ j, 0 < (W j).length ∧ (W j).length ≤ 2 := by
    intro j; fin_cases j <;> simp [W]
  obtain ⟨hfeas, hobj⟩ := G.encodeKSPWalks_isKSPSecondIP hWinj hWlen
  have hsum3 : ∑ j : Fin 2, (W j).weight = 3 := by
    rw [Fin.sum_univ_two]
    simp only [W, ↓reduceIte, Fin.reduceEq, WeightedDigraph.RootedWalk.weight_snoc,
      WeightedDigraph.RootedWalk.weight_nil, zero_add]
    have hw1 : G.weight 0 1 = 1 := by simp [G, kspForkGraph]
    have hw2 : G.weight 0 2 = 2 := by simp [G, kspForkGraph]
    rw [hw1, hw2]; norm_num
  exact ⟨G, instDecRelKspFork, hlit_infeas, G.encodeKSPWalks W, hfeas, hobj.trans hsum3⟩

/-! ### Non-degenerate intended-domain witness for Section III -/

/-- 3-vertex cyclic graph (`0 → 1` wt `2`, `1 → 2` wt `3`, `0 → 2` wt `7`, `2 → 0` wt `4`)
witnessing non-vacuity of Algorithm 8 and the repaired step-indexed IP for `k = 3`. -/
private def kspWitnessGraph : WeightedDigraph (Fin 3) where
  digraph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 3
    else if u = 0 ∧ v = 2 then 7
    else if u = 2 ∧ v = 0 then 4
    else 0

private instance instDecRelKspWitness : DecidableRel kspWitnessGraph.digraph.Adj := by
  intro u v; unfold kspWitnessGraph; dsimp only; infer_instance

/-- Joint non-vacuity witness for Section III: on a 3-vertex cyclic graph with positive distinct
weights and `k = 3`, Algorithm 8 extracts 3 distinct non-empty walks of length `≤ 3` sorted in
non-decreasing weight order, and the repaired step-indexed IP attains their exact optimal sum. -/
theorem ksp_nondegenerate_witness :
    ∃ (G : WeightedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj),
      (G.kspRun 0 3).found.length = 3 ∧
      (G.kspRun 0 3).found.Nodup ∧
      (∀ w ∈ (G.kspRun 0 3).found, 0 < w.length ∧ w.length ≤ 3) ∧
      IsLeast
        {val : NNReal | ∃ x, G.IsKSPSecondIP 0 3 x ∧ G.kspSecondIPObj 3 x = val}
        (((G.kspRun 0 3).found.map WeightedDigraph.RootedWalk.weight).sum) := by
  let G := kspWitnessGraph
  have h01 : G.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.digraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : G.digraph.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let w0 : G.RootedWalk 0 := (WeightedDigraph.RootedWalk.nil 0).snoc h01
  let w1 : G.RootedWalk 0 := w0.snoc h12
  let w2 : G.RootedWalk 0 := (WeightedDigraph.RootedWalk.nil 0).snoc h02
  let W : Fin 3 → G.RootedWalk 0 := fun j ↦
    if j = 0 then w0 else if j = 1 then w1 else w2
  have hWinj : Function.Injective W := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · have := congrArg WeightedDigraph.RootedWalk.length h; simp [W, w0, w1] at this
    · simp [W, w0, w2] at h
    · have := congrArg WeightedDigraph.RootedWalk.length h; simp [W, w0, w1] at this
    · rfl
    · have := congrArg WeightedDigraph.RootedWalk.length h; simp [W, w1, w2, w0] at this
    · simp [W, w0, w2] at h
    · have := congrArg WeightedDigraph.RootedWalk.length h; simp [W, w1, w2, w0] at this
    · rfl
  have hWpos : ∀ j, 0 < (W j).length := by
    intro j; fin_cases j <;> simp [W, w0, w1, w2]
  obtain ⟨hlen, hnd, hlen_bd, _, _⟩ := G.kspRun_correct 0 3 ⟨W, hWinj, hWpos⟩
  exact ⟨G, instDecRelKspWitness, hlen, hnd, hlen_bd,
    G.kspSecondIP_opt_eq_kspSum 0 3 ⟨W, hWinj, hWpos⟩⟩

end

end Papers.arxiv_2408_00899
