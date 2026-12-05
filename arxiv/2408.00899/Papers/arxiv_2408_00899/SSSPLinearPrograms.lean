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

public import Papers.arxiv_2408_00899.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Linear and Integer Linear Programming Formulations of SSSP

This module formalizes Section I.4 (`main.tex:574-661`) of Abderrahim Bendahi and Adrien Fradin,
*On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`), covering:

* **Dual SSSP Linear Program** (`main.tex:576-583`): maximizing $\sum_{u \in V} d_u$ subject to
  $d_v - d_u \le \omega(u, v)$ for all $(u, v) \in E$ and $d_s = 0$. When every vertex is
  reachable from $s$, the shortest-path distance vector $d^\star_u = \mathrm{dist}(s, u)$ is the
  unique optimal solution, and shortest paths coincide with walks composed of tight edges
  $d^\star_v - d^\star_u = \omega(u, v)$.
* **Primal SSSP Integer Linear Program for $s \ne t$** (`main.tex:586-595`): minimizing
  $\sum_{(u, v) \in E} x_{(u, v)} \omega(u, v)$ subject to unit-flow balance at $s$ and $t$,
  conservation on $V \setminus \{s, t\}$, and $x_{(u, v)} \in \{0, 1\}$. Using
  `TauCeti.Flow.exists_paths_card_eq_val`, the optimal value equals `G.dist s t`.
* **Primal Cycle ILP for $s = t$** (`main.tex:598-606`): minimizing
  $\sum_{(u, v) \in E} x_{(u, v)} \omega(u, v)$ subject to $\sum_{u \in N^+(s)} x_{(s, u)} = 1$,
  circulation balance on $V$, and $x_{(u, v)} \in \{0, 1\}$. Using
  `TauCeti.nonempty_pathCycleDecomposition`, the optimal value equals `G.cycleDist s`.
* **Equivalence with the source-splitting graph $G'$** (`main.tex:608-660`, Figure 1): linking
  the cycle ILP on $G$ to the $s \to s'$ ILP on `G.splitSource s`.
-/

namespace Papers.arxiv_2408_00899

open TauCeti

public section

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

private theorem nonempty_walk_of_dist_ne_top {s t : V} (h : G.dist s t ≠ ⊤) :
    Nonempty (G.Walk s t) := by
  by_contra hne
  exact h (eq_top_iff.2 (G.le_dist_of_forall fun p ↦ (hne ⟨p⟩).elim))

private theorem exists_pos_cycle_of_cycleDist_ne_top {s : V} (h : G.cycleDist s ≠ ⊤) :
    ∃ p : G.Walk s s, 0 < p.length := by
  by_contra hne
  exact h (eq_top_iff.2 (G.le_cycleDist_of_forall fun p hp ↦ (hne ⟨p, hp⟩).elim))

/-! ### Dual Linear Program for SSSP (`main.tex:576-583`) -/

/-- Feasibility for the SSSP dual linear program (`main.tex:576-582`): `d s = 0` and
`d v - d u ≤ ω(u, v)` along every directed edge `(u, v) ∈ E`. -/
def IsSSSPLPFeasible (s : V) (d : V → ℝ) : Prop :=
  d s = 0 ∧ ∀ u v, G.digraph.Adj u v → d v - d u ≤ (G.weight u v : ℝ)

/-- Every feasible dual vector satisfies `d v ≤ ω(p)` for every walk `p` from `s` to `v`. -/
theorem ssspLP_le_walkWeight {s v : V} {d : V → ℝ} (hd : G.IsSSSPLPFeasible s d)
    (p : G.Walk s v) : d v ≤ (G.walkWeight p : ℝ) := by
  induction p using Walk.induction with
  | nil =>
    rw [G.walkWeight_nil, hd.1]
    simp
  | cons q e ih =>
    have hedge : d _ - d _ ≤ (G.weight _ _ : ℝ) := hd.2 _ _ e.down
    rw [G.walkWeight_cons, NNReal.coe_add]
    linarith

/-- Every feasible dual vector is pointwise bounded above by the shortest-path distance
`(G.dist s v).toReal` at every reachable vertex `v`. -/
theorem ssspLP_le_dist {s v : V} {d : V → ℝ} (hd : G.IsSSSPLPFeasible s d)
    (hreach : G.dist s v ≠ ⊤) : d v ≤ (G.dist s v).toReal := by
  by_cases hdv : d v ≤ 0
  · exact hdv.trans ENNReal.toReal_nonneg
  · push Not at hdv
    let r : NNReal := ⟨d v, hdv.le⟩
    have hle : (r : ENNReal) ≤ G.dist s v := by
      refine G.le_dist_of_forall fun p ↦ ?_
      have hp : d v ≤ (G.walkWeight p : ℝ) := G.ssspLP_le_walkWeight hd p
      have hrp : r ≤ G.walkWeight p := by exact_mod_cast hp
      exact_mod_cast hrp
    have htr := ENNReal.toReal_mono hreach hle
    rw [ENNReal.coe_toReal] at htr
    exact htr

/-- When every vertex is reachable from `s`, the shortest-path distance vector
`v ↦ (G.dist s v).toReal` is feasible for the SSSP dual LP (`main.tex:576-582`). -/
theorem dist_isSSSPLPFeasible {s : V} (hreach : ∀ v, G.dist s v ≠ ⊤) :
    G.IsSSSPLPFeasible s (fun v ↦ (G.dist s v).toReal) := by
  refine ⟨by dsimp only; rw [G.dist_self]; simp, fun u v huv ↦ ?_⟩
  have htri : G.dist s v ≤ G.dist s u + (G.weight u v : ENNReal) := by
    have h1 : G.dist u v ≤ (G.weight u v : ENNReal) := by
      have hp := G.dist_le_walkWeight ((ArrowWalk.nil u).cons ⟨huv⟩)
      simpa [walkWeight_cons, walkWeight_nil] using hp
    exact (G.dist_triangle s u v).trans (add_le_add le_rfl h1)
  have hne : G.dist s u + (G.weight u v : ENNReal) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hreach u, ENNReal.coe_ne_top⟩
  have hreal : (G.dist s v).toReal ≤ (G.dist s u).toReal + (G.weight u v : ℝ) := by
    have h := ENNReal.toReal_mono hne htri
    rwa [ENNReal.toReal_add (hreach u) ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
  linarith

/-- **Optimality of the SSSP dual LP** (`main.tex:576-583`): when every vertex is reachable from
`s`, the maximum of `∑ u ∈ V, d u` over feasible dual vectors equals `∑ u ∈ V, (G.dist s u).toReal`,
attained at `d⋆(u) = (G.dist s u).toReal`. -/
theorem ssspLP_opt_eq_dist [Fintype V] {s : V} (hreach : ∀ v, G.dist s v ≠ ⊤) :
    IsGreatest
      {val : ℝ | ∃ d : V → ℝ, G.IsSSSPLPFeasible s d ∧ ∑ v : V, d v = val}
      (∑ v : V, (G.dist s v).toReal) := by
  refine ⟨⟨fun v ↦ (G.dist s v).toReal, G.dist_isSSSPLPFeasible hreach, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact Finset.sum_le_sum fun v _ ↦ G.ssspLP_le_dist hd (hreach v)

/-- **Uniqueness of the SSSP dual LP optimum** (`main.tex:583`): when every vertex is reachable
from `s`, any feasible dual vector achieving the maximum objective value must agree with
`G.dist s` at every vertex. -/
theorem ssspLP_unique_optimum [Fintype V] {s : V} (hreach : ∀ v, G.dist s v ≠ ⊤)
    {d : V → ℝ} (hd : G.IsSSSPLPFeasible s d)
    (hopt : ∑ v : V, d v = ∑ v : V, (G.dist s v).toReal) :
    ∀ v : V, d v = (G.dist s v).toReal := by
  have hle : ∀ v ∈ (Finset.univ : Finset V), d v ≤ (G.dist s v).toReal := fun v _ ↦
    G.ssspLP_le_dist hd (hreach v)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hopt
  exact fun v ↦ heq v (Finset.mem_univ v)

/-- **Tight-edge shortest-path characterization** (`main.tex:583`): given any feasible dual vector
`d`, every walk `p` from `s` to `v` whose arrows are all tight (`d y - d x = ω(x, y)`) satisfies
`d v = ω(p)`; in particular, if `d v = (G.dist s v).toReal`, then `p` is a shortest walk. -/
theorem ssspLP_tight_walk_is_shortest {s v : V} {d : V → ℝ} (hd : G.IsSSSPLPFeasible s d)
    (p : G.Walk s v)
    (htight : ∀ a ∈ p.arrows, d a.2.1 - d a.1 = (G.weight a.1 a.2.1 : ℝ)) :
    d v = (G.walkWeight p : ℝ) := by
  induction p using Walk.induction with
  | nil =>
    rw [G.walkWeight_nil, hd.1]
    simp
  | cons q e ih =>
    have hq : ∀ a ∈ q.arrows, d a.2.1 - d a.1 = (G.weight a.1 a.2.1 : ℝ) := fun a ha ↦
      htight a (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
    have he : d _ - d _ = (G.weight _ _ : ℝ) :=
      htight ⟨_, _, e⟩ (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp))
    have ihq := ih hq
    rw [G.walkWeight_cons, NNReal.coe_add]
    linarith

/-- **Shortest-path recovery from the dual LP optimum** (`main.tex:583`): when `V` is finite and
every vertex is reachable from `s`, for every vertex `v` there exists a simple path `p` from `s`
to `v` consisting solely of tight edges for `d⋆(u) = (G.dist s u).toReal`, and every such tight
walk has weight equal to `G.dist s v`. -/
theorem ssspLP_tight_path_exists [Finite V] {s : V} (hreach : ∀ v, G.dist s v ≠ ⊤) (v : V) :
    ∃ p : G.Walk s v, p.IsPath ∧ (G.walkWeight p : ENNReal) = G.dist s v ∧
      ∀ a ∈ p.arrows,
        (G.dist s a.2.1).toReal - (G.dist s a.1).toReal = (G.weight a.1 a.2.1 : ℝ) := by
  obtain ⟨p, hpath, hpdist⟩ := G.exists_isPath_dist_eq (G.nonempty_walk_of_dist_ne_top (hreach v))
  refine ⟨p, hpath, hpdist, fun ⟨x, y, e⟩ ha ↦ ?_⟩
  obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hcomp : p = (p₁.cons e).comp p₂ := by
    rw [hp_eq]
    clear p hpath hpdist ha hp_eq
    induction p₂ using Walk.induction with
    | nil => rfl
    | cons q f ih => exact congrArg (fun r ↦ ArrowWalk.cons r f) ih
  have hpre1 : (G.walkWeight (p₁.cons e) : ENNReal) = G.dist s y :=
    G.prefix_is_shortest (p₁.cons e) p₂ (hcomp ▸ hpdist)
  have hpre0 : (G.walkWeight p₁ : ENNReal) = G.dist s x :=
    G.prefix_is_shortest p₁ (((ArrowWalk.nil x).cons e).comp p₂) (hp_eq ▸ hpdist)
  rw [← hpre1, ← hpre0, G.walkWeight_cons, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_add]
  ring

/-! ### Edge-flow indicator bridge to `TauCeti.Combinatorics.Network` -/

/-- Local finiteness of `G.digraph.AdjHom u v` when adjacency is decidable. -/
@[instance_reducible]
private def fintypeAdjHom [DecidableRel G.digraph.Adj] (u v : V) :
    Fintype (G.digraph.AdjHom u v) :=
  if h : G.digraph.Adj u v then
    ⟨{⟨h⟩}, fun e ↦ by cases e; simp⟩
  else
    ⟨∅, fun e ↦ (h e.down).elim⟩

/-- View an integer matrix `x : V → V → ℕ` as a `TauCeti.Assignment` on `G.digraph.AdjHom`. -/
private def toIntAssignment (x : V → V → ℕ) : Assignment G.digraph.AdjHom ℤ :=
  fun u v _ ↦ (x u v : ℤ)

private theorem sum_adjHom_out [Fintype V] [DecidableRel G.digraph.Adj]
    [∀ u v, Fintype (G.digraph.AdjHom u v)] (x : V → V → ℕ) (u : V) :
    (∑ w : V, ∑ e : G.digraph.AdjHom u w, G.toIntAssignment x e) =
      ∑ w ∈ G.outNeighbors u, (x u w : ℤ) := by
  have hinner : ∀ w : V,
      (∑ e : G.digraph.AdjHom u w, G.toIntAssignment x e) =
        if G.digraph.Adj u w then (x u w : ℤ) else 0 := by
    intro w
    split_ifs with h
    · have : Unique (G.digraph.AdjHom u w) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
      rw [Fintype.sum_unique]
      rfl
    · have : IsEmpty (G.digraph.AdjHom u w) := ⟨fun e ↦ h e.down⟩
      rw [Fintype.sum_empty]
  simp_rw [hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp [G.mem_outNeighbors]

private theorem sum_adjHom_in [Fintype V] [DecidableRel G.digraph.Adj]
    [∀ u v, Fintype (G.digraph.AdjHom u v)] (x : V → V → ℕ) (u : V) :
    (∑ w : V, ∑ e : G.digraph.AdjHom w u, G.toIntAssignment x e) =
      ∑ w ∈ G.inNeighbors u, (x w u : ℤ) := by
  have hinner : ∀ w : V,
      (∑ e : G.digraph.AdjHom w u, G.toIntAssignment x e) =
        if G.digraph.Adj w u then (x w u : ℤ) else 0 := by
    intro w
    split_ifs with h
    · have : Unique (G.digraph.AdjHom w u) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
      rw [Fintype.sum_unique]
      rfl
    · have : IsEmpty (G.digraph.AdjHom w u) := ⟨fun e ↦ h e.down⟩
      rw [Fintype.sum_empty]
  simp_rw [hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp [G.mem_inNeighbors]

private theorem excessAt_toIntAssignment [Fintype V] [DecidableRel G.digraph.Adj]
    [∀ u v, Fintype (G.digraph.AdjHom u v)] (x : V → V → ℕ) (u : V) :
    excessAt (G.toIntAssignment x) u =
      (∑ w ∈ G.inNeighbors u, (x w u : ℤ)) - (∑ w ∈ G.outNeighbors u, (x u w : ℤ)) := by
  rw [excessAt_def, G.sum_adjHom_in, G.sum_adjHom_out]

/-- The `{0, 1}` edge-indicator matrix of a walk `p` in `G`. -/
def walkIndicator [DecidableEq V] [DecidableRel G.digraph.Adj] {s t : V} (p : G.Walk s t) :
    V → V → ℕ :=
  fun u v ↦ if h : G.digraph.Adj u v then if ⟨u, v, ⟨h⟩⟩ ∈ p.arrows then 1 else 0 else 0

/-- For any edge `(u, v) ∈ E`, `G.walkIndicator p u v` is `0` or `1`. -/
theorem walkIndicator_zero_or_one [DecidableEq V] [DecidableRel G.digraph.Adj] {s t : V}
    (p : G.Walk s t) (u v : V) :
    G.walkIndicator p u v = 0 ∨ G.walkIndicator p u v = 1 := by
  unfold walkIndicator
  split_ifs <;> simp

/-- For an edge-simple walk `p`, `toIntAssignment (walkIndicator p)` coincides with
`TauCeti.walkAssignment p (1 : ℤ)`. -/
private theorem toIntAssignment_walkIndicator [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s t : V} {p : G.Walk s t} (hp : p.arrows.Nodup) :
    G.toIntAssignment (G.walkIndicator p) = walkAssignment p (1 : ℤ) := by
  classical
  ext u v e
  rw [walkAssignment_apply]
  rcases e with ⟨huv⟩
  change (G.walkIndicator p u v : ℤ) = _
  unfold walkIndicator
  rw [dite_eq_left_of_eq_true (eq_true huv)]
  by_cases hmem : (⟨u, v, ⟨huv⟩⟩ : Σ a b, G.digraph.AdjHom a b) ∈ p.arrows
  · simp only [hmem, ↓reduceIte, Nat.cast_one]
    have h1 : ∀ (inst : DecidableEq (Σ a b, G.digraph.AdjHom a b)),
        (1 : ℤ) =
          @List.count _ (@instBEqOfDecidableEq _ inst) ⟨u, v, ⟨huv⟩⟩ p.arrows • (1 : ℤ) :=
      fun inst ↦ by
        rw [@List.Nodup.count _ (@instBEqOfDecidableEq _ inst) _ _ _ hp]
        simp [hmem]
    exact h1 _
  · simp only [hmem, ↓reduceIte, Nat.cast_zero]
    have h0 : ∀ (inst : DecidableEq (Σ a b, G.digraph.AdjHom a b)),
        (0 : ℤ) =
          @List.count _ (@instBEqOfDecidableEq _ inst) ⟨u, v, ⟨huv⟩⟩ p.arrows • (1 : ℤ) :=
      fun inst ↦ by
        rw [@List.count_eq_zero _ (@instBEqOfDecidableEq _ inst) _ _ _ |>.2 hmem, zero_smul]
    exact h0 _

/-- For any edge-simple walk `p` and any non-negative edge-cost function `c : V → V → NNReal`,
if `x` assigns at least `1` to every arrow of `p`, then the `c`-cost of `p` is bounded above by
the linear objective `∑ e ∈ G.edges, x_e * c(e)`. -/
theorem sum_cost_walk_le_of_arrows [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} {p : G.Walk s t} (hp : p.arrows.Nodup) {x : V → V → ℕ}
    (hx : ∀ a ∈ p.arrows, 1 ≤ x a.1 a.2.1) (c : V → V → NNReal) :
    (p.arrows.map fun a ↦ c a.1 a.2.1).sum ≤
      ∑ e ∈ G.edges, (x e.1 e.2 : NNReal) * c e.1 e.2 := by
  classical
  let S : Finset (V × V) := (p.arrows.map fun a ↦ (a.1, a.2.1)).toFinset
  have hinj : (p.arrows.map fun a ↦ (a.1, a.2.1)).Nodup := by
    refine hp.map_on ?_
    rintro ⟨u₁, v₁, ⟨h₁⟩⟩ _ ⟨u₂, v₂, ⟨h₂⟩⟩ _ heq
    have hu : u₁ = u₂ := congrArg Prod.fst heq
    have hv : v₁ = v₂ := congrArg Prod.snd heq
    subst hu; subst hv; rfl
  have hS_sub : S ⊆ G.edges := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    exact G.mem_edges.2 a.2.2.down
  have hsum_eq : (p.arrows.map fun a ↦ c a.1 a.2.1).sum = ∑ e ∈ S, c e.1 e.2 := by
    rw [List.sum_toFinset _ hinj, List.map_map]
    rfl
  rw [hsum_eq]
  calc ∑ e ∈ S, c e.1 e.2
      ≤ ∑ e ∈ S, (x e.1 e.2 : NNReal) * c e.1 e.2 := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
        have h1 : (1 : NNReal) ≤ (x a.1 a.2.1 : NNReal) := by exact_mod_cast hx a ha
        simpa using mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ ∑ e ∈ G.edges, (x e.1 e.2 : NNReal) * c e.1 e.2 :=
        Finset.sum_le_sum_of_subset hS_sub

/-- For any edge-simple walk `p` and any non-negative edge-cost function `c : V → V → NNReal`,
the linear objective of `G.walkIndicator p` equals the `c`-cost of `p`. -/
theorem sum_cost_walkIndicator [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s t : V} {p : G.Walk s t} (hp : p.arrows.Nodup) (c : V → V → NNReal) :
    ∑ e ∈ G.edges, (G.walkIndicator p e.1 e.2 : NNReal) * c e.1 e.2 =
      (p.arrows.map fun a ↦ c a.1 a.2.1).sum := by
  let S : Finset (V × V) := (p.arrows.map fun a ↦ (a.1, a.2.1)).toFinset
  have hinj : (p.arrows.map fun a ↦ (a.1, a.2.1)).Nodup := by
    refine hp.map_on ?_
    rintro ⟨u₁, v₁, ⟨h₁⟩⟩ _ ⟨u₂, v₂, ⟨h₂⟩⟩ _ heq
    have hu : u₁ = u₂ := congrArg Prod.fst heq
    have hv : v₁ = v₂ := congrArg Prod.snd heq
    subst hu; subst hv; rfl
  have hS_sub : S ⊆ G.edges := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    exact G.mem_edges.2 a.2.2.down
  have hsum_eq : (p.arrows.map fun a ↦ c a.1 a.2.1).sum = ∑ e ∈ S, c e.1 e.2 := by
    rw [List.sum_toFinset _ hinj, List.map_map]
    rfl
  rw [hsum_eq, ← Finset.sum_subset hS_sub]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨⟨u, v, ⟨huv⟩⟩, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    simp [walkIndicator, huv, ha]
  · intro e he hnot
    have hadj : G.digraph.Adj e.1 e.2 := G.mem_edges.1 he
    have hnotmem : (⟨e.1, e.2, ⟨hadj⟩⟩ : Σ a b, G.digraph.AdjHom a b) ∉ p.arrows := by
      intro hm
      exact hnot (List.mem_toFinset.2 (List.mem_map.2 ⟨⟨e.1, e.2, ⟨hadj⟩⟩, hm, rfl⟩))
    simp [walkIndicator, hadj, hnotmem]

/-! ### Primal SSSP Integer Linear Program for `s ≠ t` (`main.tex:586-595`) -/

/-- Objective function `∑_{(u, v) ∈ E} x_{(u, v)} ω(u, v)` of the SSSP ILP (`main.tex:588, 600`). -/
def ilpObj [Fintype V] [DecidableRel G.digraph.Adj] (x : V → V → ℕ) : NNReal :=
  ∑ e ∈ G.edges, (x e.1 e.2 : NNReal) * G.weight e.1 e.2

/-- Explicit sum characterization of `G.ilpObj x`. -/
theorem ilpObj_eq [Fintype V] [DecidableRel G.digraph.Adj] (x : V → V → ℕ) :
    G.ilpObj x = ∑ e ∈ G.edges, (x e.1 e.2 : NNReal) * G.weight e.1 e.2 := by
  rfl

/-- Feasibility for the primal SSSP ILP (`s ≠ t`, `main.tex:586-594`): unit net outflow at `s`,
unit net inflow at `t`, flow conservation at all `u ∉ {s, t}`, and `x_{(u, v)} ∈ {0, 1}` on `E`. -/
def IsSSSPILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    (s t : V) (x : V → V → ℕ) : Prop :=
  ((∑ u ∈ G.outNeighbors s, (x s u : ℤ)) - (∑ v ∈ G.inNeighbors s, (x v s : ℤ)) = 1) ∧
  ((∑ u ∈ G.outNeighbors t, (x t u : ℤ)) - (∑ v ∈ G.inNeighbors t, (x v t : ℤ)) = -1) ∧
  (∀ u : V, u ≠ s → u ≠ t →
    (∑ v ∈ G.outNeighbors u, (x u v : ℤ)) - (∑ p ∈ G.inNeighbors u, (x p u : ℤ)) = 0) ∧
  (∀ u v : V, G.digraph.Adj u v → x u v = 0 ∨ x u v = 1)

/-- Every feasible solution to the `s ≠ t` SSSP ILP contains a simple directed path `p` from `s`
to `t` along edges carrying `x_{(u, v)} = 1` (via `TauCeti.Flow.exists_paths_card_eq_val`). -/
theorem exists_isPath_of_ssspILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} {x : V → V → ℕ} (hx : G.IsSSSPILPFeasible s t x) :
    ∃ p : G.Walk s t, p.IsPath ∧ ∀ a ∈ p.arrows, x a.1 a.2.1 = 1 := by
  classical
  let _ : ∀ u v, Fintype (G.digraph.AdjHom u v) := G.fintypeAdjHom
  let cap : Assignment G.digraph.AdjHom ℤ := fun _ _ _ ↦ 1
  have hmem : G.toIntAssignment x ∈ Set.Icc (0 : Assignment G.digraph.AdjHom ℤ) cap := by
    refine ⟨fun u v _ ↦ Int.natCast_nonneg (x u v), fun u v e ↦ ?_⟩
    rcases hx.2.2.2 u v e.down with h0 | h1
    · change (x u v : ℤ) ≤ 1; omega
    · change (x u v : ℤ) ≤ 1; omega
  have hcons : ∀ v, v ≠ s → v ≠ t → excessAt (G.toIntAssignment x) v = 0 := by
    intro v hvs hvt
    rw [G.excessAt_toIntAssignment]
    have h0 := hx.2.2.1 v hvs hvt
    omega
  have hex_t : excessAt (G.toIntAssignment x) t = 1 := by
    rw [G.excessAt_toIntAssignment]
    have ht := hx.2.1
    omega
  let f : Flow cap s t :=
    { toFun := G.toIntAssignment x
      mem_Icc := hmem
      conserve := hcons
      excessAt_sink_nonneg := by omega }
  have hf_le : ∀ ⦃u v : V⦄ (e : G.digraph.AdjHom u v), f.toFun e ≤ 1 := hmem.2
  obtain ⟨k, P, hk, hpath, harrows, _⟩ := Flow.exists_paths_card_eq_val f hf_le
  have hval : f.val = 1 := by
    rw [BoundedFlow.val_def]
    exact hex_t
  have hk1 : k = 1 := by omega
  subst hk1
  refine ⟨P ⟨0, Nat.zero_lt_one⟩, hpath ⟨0, Nat.zero_lt_one⟩, fun a ha ↦ ?_⟩
  have h1 := harrows ⟨0, Nat.zero_lt_one⟩ a ha
  change (x a.1 a.2.1 : ℤ) = 1 at h1
  omega

/-- Every feasible solution to the `s ≠ t` SSSP ILP has objective at least `G.dist s t`. -/
theorem dist_le_ilpObj_of_ssspILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} {x : V → V → ℕ} (hx : G.IsSSSPILPFeasible s t x) :
    G.dist s t ≤ (G.ilpObj x : ENNReal) := by
  classical
  obtain ⟨p, hpath, harrows⟩ := G.exists_isPath_of_ssspILPFeasible hx
  have hle : G.walkWeight p ≤ G.ilpObj x := by
    rw [G.walkWeight_eq_sum_arrows]
    exact G.sum_cost_walk_le_of_arrows hpath.nodup_arrows (fun a ha ↦ by rw [harrows a ha]) G.weight
  exact (G.dist_le_walkWeight p).trans (by exact_mod_cast hle)

/-- The indicator vector of any simple `s → t` path (`s ≠ t`) is feasible for the SSSP ILP with
objective equal to `G.walkWeight p`. -/
theorem walkIndicator_isSSSPILPFeasible [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s t : V} (hst : s ≠ t) {p : G.Walk s t} (hp : p.IsPath) :
    G.IsSSSPILPFeasible s t (G.walkIndicator p) ∧
      G.ilpObj (G.walkIndicator p) = G.walkWeight p := by
  let _ : ∀ u v, Fintype (G.digraph.AdjHom u v) := G.fintypeAdjHom
  have hbal : ∀ v : V,
      (∑ u ∈ G.outNeighbors v, (G.walkIndicator p v u : ℤ)) -
        (∑ u ∈ G.inNeighbors v, (G.walkIndicator p u v : ℤ)) =
      (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
    intro v
    have hex := G.excessAt_toIntAssignment (G.walkIndicator p) v
    rw [G.toIntAssignment_walkIndicator hp.nodup_arrows, excessAt_walkAssignment] at hex
    omega
  refine ⟨⟨?_, ?_, ?_, fun u v _ ↦ G.walkIndicator_zero_or_one p u v⟩, ?_⟩
  · simpa [hst] using hbal s
  · simpa [hst.symm] using hbal t
  · intro u hus hut
    simpa [hus, hut] using hbal u
  · unfold ilpObj
    rw [G.sum_cost_walkIndicator hp.nodup_arrows G.weight, G.walkWeight_eq_sum_arrows]

/-- **Exactness of the primal SSSP ILP (`s ≠ t`)** (`main.tex:586-595`): the ILP is feasible if
and only if `t` is reachable from `s`, and when reachable its minimum objective equals `G.dist s t`.
-/
theorem ssspILP_opt_eq_dist [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} (hst : s ≠ t) (hreach : G.dist s t ≠ ⊤) :
    IsLeast
      {w : ENNReal | ∃ x : V → V → ℕ, G.IsSSSPILPFeasible s t x ∧ (G.ilpObj x : ENNReal) = w}
      (G.dist s t) := by
  classical
  obtain ⟨p, hp, hpdist⟩ := G.exists_isPath_dist_eq (G.nonempty_walk_of_dist_ne_top hreach)
  obtain ⟨hfeas, hobj⟩ := G.walkIndicator_isSSSPILPFeasible hst hp
  refine ⟨⟨G.walkIndicator p, hfeas, by rw [hobj, hpdist]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact G.dist_le_ilpObj_of_ssspILPFeasible hx

/-- Feasibility characterization for the primal SSSP ILP (`s ≠ t`): feasible iff `G.dist s t ≠ ⊤`.
-/
theorem ssspILP_feasible_iff [Fintype V] [DecidableRel G.digraph.Adj]
    {s t : V} (hst : s ≠ t) :
    (∃ x : V → V → ℕ, G.IsSSSPILPFeasible s t x) ↔ G.dist s t ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (G.dist_le_ilpObj_of_ssspILPFeasible hx)
  · intro hreach
    obtain ⟨p, hp, _⟩ := G.exists_isPath_dist_eq (G.nonempty_walk_of_dist_ne_top hreach)
    exact ⟨G.walkIndicator p, (G.walkIndicator_isSSSPILPFeasible hst hp).1⟩

/-! ### Primal Cycle ILP for `s = t` (`main.tex:598-606`) -/

/-- General cycle extraction from any non-negative circulation with positive outflow at `s` (reused
for both the SSSP cycle ILP `main.tex:598-605` and the CSP cycle ILP `main.tex:790-800`): using
`TauCeti.nonempty_pathCycleDecomposition`, extracts a simple directed cycle `c` based at `s` all of
whose arrows carry `x_e ≥ 1`. -/
theorem exists_isCycle_of_circulation_out_pos [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {x : V → V → ℕ}
    (hout : 1 ≤ ∑ u ∈ G.outNeighbors s, x s u)
    (hcons : ∀ u : V,
      (∑ v ∈ G.outNeighbors u, (x u v : ℤ)) - (∑ p ∈ G.inNeighbors u, (x p u : ℤ)) = 0) :
    ∃ c : G.Walk s s, c.IsCycle ∧ ∀ a ∈ c.arrows, 1 ≤ x a.1 a.2.1 := by
  classical
  let _ : ∀ u v, Fintype (G.digraph.AdjHom u v) := G.fintypeAdjHom
  let f : Assignment G.digraph.AdjHom ℤ := G.toIntAssignment x
  have hf_nonneg : 0 ≤ f := fun u v _ ↦ Int.natCast_nonneg (x u v)
  have hcirc : IsCirculation f := by
    rw [isCirculation_iff]
    intro u
    rw [G.excessAt_toIntAssignment]
    have hu := hcons u
    omega
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition hf_nonneg
  have hpaths : D.paths = [] := D.paths_eq_nil hcirc
  have hcyc_eq : D.cycleAssignment = f := by
    have hadd := D.pathAssignment_add_cycleAssignment
    rw [D.pathAssignment_def, hpaths] at hadd
    simpa using hadd
  have hex_out : ∃ u ∈ G.outNeighbors s, 0 < x s u := by
    by_contra hall
    push Not at hall
    have hzero : ∑ u ∈ G.outNeighbors s, x s u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero (hall u hu)
    omega
  obtain ⟨u, hu_mem, hpos_x⟩ := hex_out
  have hsu : G.digraph.Adj s u := (G.mem_outNeighbors.1 hu_mem)
  have hpos_f : (0 : ℤ) < f ⟨hsu⟩ := by
    change (0 : ℤ) < (x s u : ℤ)
    omega
  have hsum_pos : (0 : ℤ) < ((D.cycles.map WeightedClosedWalk.assignment).sum) ⟨hsu⟩ := by
    rw [← D.cycleAssignment_def, hcyc_eq]
    exact hpos_f
  have hex_c : ∃ c ∈ D.cycles, (0 : ℤ) < c.assignment ⟨hsu⟩ := by
    by_contra hnone
    push Not at hnone
    have hle : ((D.cycles.map WeightedClosedWalk.assignment).sum) ⟨hsu⟩ ≤ 0 := by
      have hlist : ∀ l : List (WeightedClosedWalk G.digraph.AdjHom ℤ),
          (∀ c ∈ l, c.assignment ⟨hsu⟩ ≤ 0) →
          ((l.map WeightedClosedWalk.assignment).sum) ⟨hsu⟩ ≤ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hc0 := hl c (List.mem_cons_self ..)
          have hcs0 := ih (fun c' hc' ↦ hl c' (List.mem_cons_of_mem _ hc'))
          change c.assignment ⟨hsu⟩ + ((cs.map WeightedClosedWalk.assignment).sum) ⟨hsu⟩ ≤ 0
          omega
      exact hlist D.cycles hnone
    omega
  obtain ⟨c, hc_mem, hc_pos⟩ := hex_c
  have he_mem : (⟨s, u, ⟨hsu⟩⟩ : Σ a b, G.digraph.AdjHom a b) ∈ c.walk.arrows := by
    rw [c.assignment_def, walkAssignment_apply] at hc_pos
    by_contra hnot
    have hkill : ∀ (inst : DecidableEq (Σ a b, G.digraph.AdjHom a b)),
        ¬ (0 : ℤ) <
          @List.count _ (@instBEqOfDecidableEq _ inst) ⟨s, u, ⟨hsu⟩⟩ c.walk.arrows • c.weight :=
      fun inst ↦ by
        rw [@List.count_eq_zero _ (@instBEqOfDecidableEq _ inst) _ _ _ |>.2 hnot, zero_smul]
        exact lt_irrefl 0
    exact hkill _ hc_pos
  obtain ⟨p₁, p₂, hwalk_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_mem
  let q : G.Walk s s := ((ArrowWalk.nil s).cons ⟨hsu⟩).comp (p₂.comp p₁)
  have hq_pos : 0 < q.length := by
    dsimp only [q]
    rw [Walk.length_comp, Walk.length_cons, Walk.length_nil]
    omega
  have hq_sub : q.arrows ⊆ c.walk.arrows := by
    intro a ha
    dsimp only [q] at ha
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      ArrowWalk.arrows_comp] at ha
    rw [hwalk_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil]
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at ha ⊢
    rcases ha with rfl | h2 | h1
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl h1
  obtain ⟨c', hc'_cyc, hc'_sub⟩ := ArrowWalk.exists_isCycle_arrows_subset q hq_pos
  refine ⟨c', hc'_cyc, fun a ha ↦ ?_⟩
  have hpos_a := D.pos_of_mem_arrows_of_mem_cycles hc_mem (hq_sub (hc'_sub ha))
  change (0 : ℤ) < (x a.1 a.2.1 : ℤ) at hpos_a
  omega

/-- Feasibility for the primal cycle ILP (`s = t`, `main.tex:598-605`): unit outflow from `s`,
flow conservation at every vertex `u ∈ V`, and `x_{(u, v)} ∈ {0, 1}` on `E`. -/
def IsCycleILPFeasible [Fintype V] [DecidableRel G.digraph.Adj]
    (s : V) (x : V → V → ℕ) : Prop :=
  (∑ u ∈ G.outNeighbors s, x s u = 1) ∧
  (∀ u : V,
    (∑ v ∈ G.outNeighbors u, (x u v : ℤ)) - (∑ p ∈ G.inNeighbors u, (x p u : ℤ)) = 0) ∧
  (∀ u v : V, G.digraph.Adj u v → x u v = 0 ∨ x u v = 1)

/-- Outflow constraint of `IsCycleILPFeasible`. -/
theorem IsCycleILPFeasible.out_eq_one [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {x : V → V → ℕ} (hx : G.IsCycleILPFeasible s x) :
    ∑ u ∈ G.outNeighbors s, x s u = 1 :=
  hx.1

/-- Flow-conservation constraint of `IsCycleILPFeasible`. -/
theorem IsCycleILPFeasible.conserve [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {x : V → V → ℕ} (hx : G.IsCycleILPFeasible s x) (u : V) :
    (∑ v ∈ G.outNeighbors u, (x u v : ℤ)) - (∑ p ∈ G.inNeighbors u, (x p u : ℤ)) = 0 :=
  hx.2.1 u

/-- Binary-variable constraint of `IsCycleILPFeasible`. -/
theorem IsCycleILPFeasible.binary [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} {x : V → V → ℕ} (hx : G.IsCycleILPFeasible s x) {u v : V} (huv : G.digraph.Adj u v) :
    x u v = 0 ∨ x u v = 1 :=
  hx.2.2 u v huv

/-- Every feasible solution to the `s = t` cycle ILP has objective at least `G.cycleDist s`. -/
theorem cycleDist_le_ilpObj_of_cycleILPFeasible [Fintype V]
    [DecidableRel G.digraph.Adj] {s : V} {x : V → V → ℕ} (hx : G.IsCycleILPFeasible s x) :
    G.cycleDist s ≤ (G.ilpObj x : ENNReal) := by
  classical
  obtain ⟨c, hcyc, harrows⟩ :=
    G.exists_isCycle_of_circulation_out_pos (by rw [hx.1]) hx.2.1
  have hle : G.walkWeight c ≤ G.ilpObj x := by
    rw [G.walkWeight_eq_sum_arrows]
    exact G.sum_cost_walk_le_of_arrows
      (ArrowWalk.nodup_arrows_of_nodup_tail (ArrowWalk.isCycle_def c |>.1 hcyc).2)
      harrows G.weight
  exact (G.cycleDist_le_walkWeight c (ArrowWalk.isCycle_def c |>.1 hcyc).1).trans
    (by exact_mod_cast hle)

/-- The indicator vector of any simple directed cycle `c` based at `s` is feasible for the cycle
ILP (`main.tex:598-605`) with objective equal to `G.walkWeight c`. -/
theorem walkIndicator_isCycleILPFeasible [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {c : G.Walk s s} (hc : c.IsCycle) :
    G.IsCycleILPFeasible s (G.walkIndicator c) ∧ G.ilpObj (G.walkIndicator c) = G.walkWeight c := by
  let _ : ∀ u v, Fintype (G.digraph.AdjHom u v) := G.fintypeAdjHom
  have hc_def := (ArrowWalk.isCycle_def c).1 hc
  have hnodup : c.arrows.Nodup := ArrowWalk.nodup_arrows_of_nodup_tail hc_def.2
  have hcons : ∀ u : V,
      (∑ v ∈ G.outNeighbors u, (G.walkIndicator c u v : ℤ)) -
        (∑ p ∈ G.inNeighbors u, (G.walkIndicator c p u : ℤ)) = 0 := by
    intro u
    have hex := G.excessAt_toIntAssignment (G.walkIndicator c) u
    rw [G.toIntAssignment_walkIndicator hnodup,
      (isCirculation_iff _).1 (isCirculation_walkAssignment c (1 : ℤ)) u] at hex
    omega
  have hout : ∑ u ∈ G.outNeighbors s, G.walkIndicator c s u = 1 := by
    have hin_eq : (∑ p ∈ G.inNeighbors s, (G.walkIndicator c p s : ℤ)) =
        arrowSum (walkAssignment c (1 : ℤ)) Finset.univ {s} := by
      rw [← G.toIntAssignment_walkIndicator hnodup, arrowSum_def]
      simp only [Finset.sum_singleton]
      exact (G.sum_adjHom_in (G.walkIndicator c) s).symm
    have hcount : c.vertices.tail.count s = 1 := by
      have hs_mem : s ∈ c.vertices.tail := by
        have hlast := ArrowWalk.vertices_getLast? c
        have hverts := ArrowWalk.vertices_eq_cons_map_target_arrows c
        have hne_arrows : c.arrows ≠ [] := by
          intro hnil
          have := ArrowWalk.length_arrows c
          simp only [hnil, List.length_nil] at this
          omega
        have hne_tail : c.vertices.tail ≠ [] := by
          rw [hverts, List.tail_cons]
          exact mt List.map_eq_nil_iff.1 hne_arrows
        rw [hverts, List.tail_cons] at hne_tail ⊢
        rw [hverts] at hlast
        have hlast_tail : (c.arrows.map fun a ↦ a.2.1).getLast? = some s := by
          rwa [List.getLast?_cons_of_ne_nil hne_tail] at hlast
        exact List.mem_of_getLast? hlast_tail
      rw [List.Nodup.count hc_def.2]
      simp [hs_mem]
    rw [arrowSum_walkAssignment_univ_singleton, hcount, one_smul] at hin_eq
    have hcs := hcons s
    have hout_int : (∑ u ∈ G.outNeighbors s, (G.walkIndicator c s u : ℤ)) = 1 := by omega
    exact_mod_cast hout_int
  refine ⟨⟨hout, hcons, fun u v _ ↦ G.walkIndicator_zero_or_one c u v⟩, ?_⟩
  unfold ilpObj
  rw [G.sum_cost_walkIndicator hnodup G.weight, G.walkWeight_eq_sum_arrows]

/-- **Exactness of the primal cycle ILP (`s = t`)** (`main.tex:598-606`): when `s` lies on at least
one directed cycle, the minimum objective value of the cycle ILP equals `G.cycleDist s`. -/
theorem cycleILP_opt_eq_cycleDist [Fintype V] [DecidableRel G.digraph.Adj]
    {s : V} (hreach : G.cycleDist s ≠ ⊤) :
    IsLeast
      {w : ENNReal | ∃ x : V → V → ℕ, G.IsCycleILPFeasible s x ∧ (G.ilpObj x : ENNReal) = w}
      (G.cycleDist s) := by
  classical
  obtain ⟨c, hc, hcdist⟩ :=
    G.exists_isCycle_cycleDist_eq (G.exists_pos_cycle_of_cycleDist_ne_top hreach)
  obtain ⟨hfeas, hobj⟩ := G.walkIndicator_isCycleILPFeasible hc
  refine ⟨⟨G.walkIndicator c, hfeas, by rw [hobj, hcdist]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact G.cycleDist_le_ilpObj_of_cycleILPFeasible hx

/-- Feasibility characterization for the cycle ILP (`s = t`): feasible iff `G.cycleDist s ≠ ⊤`. -/
theorem cycleILP_feasible_iff [Fintype V] [DecidableRel G.digraph.Adj] {s : V} :
    (∃ x : V → V → ℕ, G.IsCycleILPFeasible s x) ↔ G.cycleDist s ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (G.cycleDist_le_ilpObj_of_cycleILPFeasible hx)
  · intro hreach
    obtain ⟨c, hc, _⟩ :=
      G.exists_isCycle_cycleDist_eq (G.exists_pos_cycle_of_cycleDist_ne_top hreach)
    exact ⟨G.walkIndicator c, (G.walkIndicator_isCycleILPFeasible hc).1⟩

/-- **Equivalence of the two `s = t` ILP formulations** (`main.tex:595-661`, Figure 1): the cycle
ILP on `G` at `s` and the `s → s'` SSSP ILP on the source-split graph `G.splitSource s` have the
exact same optimal value `G.cycleDist s`. -/
theorem cycleILP_eq_splitSource_ssspILP [Fintype V]
    {s : V} [DecidableRel (G.splitSource s).digraph.Adj] (hreach : G.cycleDist s ≠ ⊤) :
    IsLeast
      {w : ENNReal | ∃ x, (G.splitSource s).IsSSSPILPFeasible (some s) none x ∧
        ((G.splitSource s).ilpObj x : ENNReal) = w}
      (G.cycleDist s) := by
  have hsplit : (G.splitSource s).dist (some s) none = G.cycleDist s :=
    G.splitSource_dist_eq_cycleDist s
  rw [← hsplit]
  exact (G.splitSource s).ssspILP_opt_eq_dist (Option.some_ne_none s) (hsplit ▸ hreach)

end WeightedDigraph

/-! ### Non-degenerate intended-domain witness for Section I.4 -/

/-- A 3-vertex cyclic weighted digraph on `Fin 3` (`0 → 1` weight `2`, `1 → 2` weight `3`,
`0 → 2` weight `7`, `2 → 0` weight `4`) witnessing non-vacuity of the dual LP, primal `s ≠ t`
ILP, and primal `s = t` cycle ILP with non-trivial optimal paths (`dist 0 2 = 5 < 7`,
`cycleDist 0 = 9`). -/
private def ssspLPWitnessGraph : WeightedDigraph (Fin 3) where
  digraph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 3
    else if u = 0 ∧ v = 2 then 7
    else if u = 2 ∧ v = 0 then 4
    else 0

private instance instDecRelSSSPLPWitness : DecidableRel ssspLPWitnessGraph.digraph.Adj := by
  intro u v; unfold ssspLPWitnessGraph; dsimp only; infer_instance

/-- Joint non-vacuity witness for Section I.4: on a 3-vertex cyclic weighted graph with positive
distinct edge weights, all vertices are reachable from `0`, the dual LP optimum is uniquely
`d⋆ = (0, 2, 5)` (sum `7`), the `0 → 2` primal ILP optimum is `5`, and the `0 → 0` cycle ILP
optimum is `9`. -/
theorem ssspLP_and_ILP_nondegenerate_witness :
    ∃ (G : WeightedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj),
      (∀ v, G.dist 0 v ≠ ⊤) ∧
      (∃ d, G.IsSSSPLPFeasible 0 d ∧ ∑ v : Fin 3, d v = 7) ∧
      G.dist 0 2 = (5 : NNReal) ∧
      G.cycleDist 0 = (9 : NNReal) ∧
      (∃ x, G.IsSSSPILPFeasible 0 2 x ∧ G.ilpObj x = 5) ∧
      (∃ x, G.IsCycleILPFeasible 0 x ∧ G.ilpObj x = 9) := by
  let G := ssspLPWitnessGraph
  have h01 : G.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.digraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : G.digraph.Adj 2 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let p01 : G.Walk 0 1 := (ArrowWalk.nil 0).cons ⟨h01⟩
  let p02 : G.Walk 0 2 := p01.cons ⟨h12⟩
  let c0 : G.Walk 0 0 := p02.cons ⟨h20⟩
  have hw01 : G.walkWeight p01 = 2 := by
    simp [p01, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil, G,
      ssspLPWitnessGraph]
  have hw02 : G.walkWeight p02 = 5 := by
    simp only [p02, WeightedDigraph.walkWeight_cons, hw01]
    have : G.weight 1 2 = 3 := by simp [G, ssspLPWitnessGraph]
    rw [this]; norm_num
  have hwc0 : G.walkWeight c0 = 9 := by
    simp only [c0, WeightedDigraph.walkWeight_cons, hw02]
    have : G.weight 2 0 = 4 := by simp [G, ssspLPWitnessGraph]
    rw [this]; norm_num
  let d0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 5
  have hd0 : G.IsSSSPLPFeasible 0 d0 := by
    refine ⟨by simp [d0], fun u v huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [G, ssspLPWitnessGraph, d0] at huv ⊢ <;> norm_num
  have hdist0 : G.dist 0 0 = 0 := G.dist_self 0
  have hdist1 : G.dist 0 1 = (2 : NNReal) := by
    apply le_antisymm
    · rw [← hw01]; exact G.dist_le_walkWeight p01
    · refine G.le_dist_of_forall fun p ↦ ?_
      have h := G.ssspLP_le_walkWeight hd0 p
      simp only [d0, Fin.reduceEq, ↓reduceIte] at h
      exact_mod_cast h
  have hdist2 : G.dist 0 2 = (5 : NNReal) := by
    apply le_antisymm
    · rw [← hw02]; exact G.dist_le_walkWeight p02
    · refine G.le_dist_of_forall fun p ↦ ?_
      have h := G.ssspLP_le_walkWeight hd0 p
      simp only [d0, Fin.reduceEq, ↓reduceIte] at h
      exact_mod_cast h
  have hreach : ∀ v : Fin 3, G.dist 0 v ≠ ⊤ := by
    intro v
    fin_cases v
    · simp
    · simp [hdist1]
    · simp [hdist2]
  have hcyc9 : G.cycleDist 0 = (9 : NNReal) := by
    apply le_antisymm
    · rw [← hwc0]
      exact G.cycleDist_le_walkWeight c0 (by simp [c0, p02, p01])
    · refine G.le_cycleDist_of_forall fun p hplen ↦ ?_
      let _ : Quiver (Fin 3) := ⟨G.digraph.AdjHom⟩
      cases p with
      | nil =>
        have hlen0 : (ArrowWalk.nil (Q := G.digraph.AdjHom) (0 : Fin 3)).length = 0 := rfl
        rw [hlen0] at hplen
        exact (Nat.lt_irrefl 0 hplen).elim
      | @cons v _ q e =>
        have hv2 : v = 2 := by
          have he := e.down
          fin_cases v <;> simp [G, ssspLPWitnessGraph] at he ⊢
        subst hv2
        have hq5 : ((5 : NNReal) : ENNReal) ≤ (G.walkWeight q : ENNReal) := by
          rw [← hdist2]; exact G.dist_le_walkWeight q
        have h20w : G.weight 2 0 = 4 := by simp [G, ssspLPWitnessGraph]
        change ((9 : NNReal) : ENNReal) ≤ (G.walkWeight (ArrowWalk.cons q e) : ENNReal)
        rw [G.walkWeight_cons, h20w, ENNReal.coe_add]
        have h54 : ((9 : NNReal) : ENNReal) = ((5 : NNReal) : ENNReal) + ((4 : NNReal) : ENNReal) :=
          by norm_num
        rw [h54]
        exact add_le_add hq5 le_rfl
  have hp02_path : p02.IsPath := by
    rw [ArrowWalk.isPath_def]
    simp [p02, p01]
  have hc0_cyc : c0.IsCycle := by
    rw [ArrowWalk.isCycle_def]
    exact ⟨by simp [c0, p02, p01], by simp [c0, p02, p01]⟩
  have hilp2 := G.walkIndicator_isSSSPILPFeasible (by decide : (0 : Fin 3) ≠ 2) hp02_path
  have hilpc := G.walkIndicator_isCycleILPFeasible hc0_cyc
  refine ⟨G, instDecRelSSSPLPWitness, hreach, ⟨d0, hd0, ?_⟩, hdist2, hcyc9,
    ⟨G.walkIndicator p02, hilp2.1, hilp2.2.trans hw02⟩,
    ⟨G.walkIndicator c0, hilpc.1, hilpc.2.trans hwc0⟩⟩
  simp [Fin.sum_univ_three, d0]
  norm_num

end

end Papers.arxiv_2408_00899
