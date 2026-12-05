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

public import Papers.arxiv_2408_00899.ConstrainedShortestPath
public import Papers.arxiv_2408_00899.SSSPAlgorithms

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constrained Shortest Path Algorithms (Algorithms 6 and 7)

This module formalizes Algorithms 6 and 7 (`main.tex:704-788`) of Abderrahim Bendahi and Adrien
Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`):

* **Algorithm 6 — Constrained Bellman–Ford** (`main.tex:704-739`):
  - **Formalization note counterexample (`main.tex:727-730`)**: the literal pseudo-code swaps `ℓ`
    and `delay = ℓ - d(u, v)` (`d[u][ℓ] + ω(u, v) < d[v][delay]`), producing an unsound finite
    entry at `ℓ = 0` and leaving `d[1][1] = ⊤` on a 2-vertex edge
    (`cspBellmanFord_literal_counterexample`).
  - Repaired column-by-column Bellman–Ford (`cspBellmanFordRun`, $|V|-1$ passes per column
    handling zero-delay edges) with full correctness (`cspBellmanFordRun_correct`).
* **Algorithm 7 — Constrained Dijkstra** (`main.tex:745-788`):
  - **Formalization note counterexample (`main.tex:753, 769, 774`)**: popping `(delay, dist, u)`
    in delay-first order and returning immediately on `u = s'` returns weight `10` instead of `2`
    on a 3-vertex graph (`cspDijkstra_literal_earlyBreak_counterexample`).
  - Repaired state-expanded Dijkstra (`delayExpandedGraph`, `cspDijkstraRun`) with full
    correctness (`cspDijkstraRun_correct`) and distance-first early-break optimality
    (`cspDijkstra_earlyBreak_optimal`).
* **Joint non-degenerate intended-domain witness** (`csp_nondegenerate_witness`) covering both
  algorithms and both CSP ILP formulations on a 3-vertex cyclic graph.
-/

namespace Papers.arxiv_2408_00899

open TauCeti

public section

namespace NatDelayedDigraph

variable {V : Type*} (G : NatDelayedDigraph V)

/-! ### Algorithm 6: Constrained Bellman–Ford (`main.tex:704-739`) -/

/-- Initialization of the `n × (b + 1)` DP table (`main.tex:714-719`): `d[s][ℓ] = 0` and
`d[u][ℓ] = ⊤` for `u ≠ s`. -/
def cspBFInit [DecidableEq V] (s : V) : V → ℕ → ENNReal :=
  fun u _ ↦ if u = s then 0 else ⊤

/-- Literal Algorithm 6 edge update (`main.tex:726-731`, resolving the unbound typo `k` to `v`):
computes `delay = ℓ - d(u, v)` and relaxes `d[v][delay]` from `d[u][ℓ] + ω(u, v)` (swapping
source and target delay indices relative to `main.tex:699`). -/
noncomputable def cspBFLiteralEdge [DecidableEq V] (ℓ : ℕ) (u v : V) (d : V → ℕ → ENNReal) :
    V → ℕ → ENNReal :=
  if G.delay u v ≤ ℓ then
    let del := ℓ - G.delay u v
    if d u ℓ + (G.weight u v : ENNReal) < d v del then
      Function.update d v (Function.update (d v) del (d u ℓ + (G.weight u v : ENNReal)))
    else d
  else d

/-- Literal Algorithm 6 execution (`main.tex:714-735`). -/
noncomputable def cspBellmanFordLiteralRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (b : ℕ) : V → ℕ → ENNReal :=
  (List.range (b + 1)).foldl
    (fun d ℓ ↦
      (fun tab ↦ G.toWeightedDigraph.edges.toList.foldl
        (fun t e ↦ G.cspBFLiteralEdge ℓ e.1 e.2 t) tab)^[Fintype.card V - 1] d)
    (cspBFInit s)

/-- 2-vertex graph `0 → 1` with `ω(0, 1) = 1` and `d(0, 1) = 1` refuting the literal Algorithm 6
index order (`main.tex:727-730`). -/
private def cspBFLiteralGraph : NatDelayedDigraph (Fin 2) where
  digraph := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
  delay := fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0

private instance instDecRelCspBFLiteral : DecidableRel cspBFLiteralGraph.digraph.Adj := by
  intro u v; unfold cspBFLiteralGraph; dsimp only; infer_instance

/-- **Formalization note counterexample for literal Algorithm 6 (`main.tex:727-730`)**: on the
2-vertex graph `0 → 1` (`ω = 1`, `d = 1`) with bound `b = 1`, literal Algorithm 6 writes
`d[1][0] = 1 ≠ ⊤ = natCspDist 0 1 0` and leaves `d[1][1] = ⊤ ≠ 1 = natCspDist 0 1 1`. -/
theorem cspBellmanFord_literal_counterexample :
    ∃ (G : NatDelayedDigraph (Fin 2)) (_ : DecidableRel G.digraph.Adj),
      G.cspBellmanFordLiteralRun 0 1 1 0 = (1 : NNReal) ∧
      G.natCspDist 0 1 0 = ⊤ ∧
      G.cspBellmanFordLiteralRun 0 1 1 1 = ⊤ ∧
      G.natCspDist 0 1 1 = (1 : NNReal) := by
  let G := cspBFLiteralGraph
  have hedges : G.toWeightedDigraph.edges = {(0, 1)} := by
    ext ⟨u, v⟩
    simp only [WeightedDigraph.mem_edges, Finset.mem_singleton, Prod.mk.injEq, G, cspBFLiteralGraph]
  have htoList : G.toWeightedDigraph.edges.toList = [(0, 1)] := by
    rw [hedges]; simp
  have hrun_eq : G.cspBellmanFordLiteralRun 0 1 =
      G.cspBFLiteralEdge 1 0 1 (G.cspBFLiteralEdge 0 0 1 (cspBFInit 0)) := by
    unfold cspBellmanFordLiteralRun
    rw [htoList]
    have hr : List.range (1 + 1) = [0, 1] := rfl
    rw [hr]
    simp [Fintype.card_fin]
  have hstep0 : G.cspBFLiteralEdge 0 0 1 (cspBFInit 0) = cspBFInit 0 := by
    unfold cspBFLiteralEdge
    have : ¬ G.delay 0 1 ≤ 0 := by simp [G, cspBFLiteralGraph]
    simp [this]
  have hstep1 : G.cspBFLiteralEdge 1 0 1 (cspBFInit 0) =
      Function.update (cspBFInit 0) 1 (Function.update (cspBFInit 0 1) 0 (1 : NNReal)) := by
    unfold cspBFLiteralEdge
    have hd : G.delay 0 1 = 1 := by simp [G, cspBFLiteralGraph]
    have hw : G.weight 0 1 = 1 := by simp [G, cspBFLiteralGraph]
    simp only [hd, hw, le_refl, ↓reduceIte, Nat.sub_self, cspBFInit, Fin.reduceEq, zero_add]
    have hlt : ((1 : NNReal) : ENNReal) < ⊤ := ENNReal.coe_lt_top
    simp only [hlt, ↓reduceIte]
    rfl
  have hd0 : G.natCspDist 0 1 0 = ⊤ := by
    refine eq_top_iff.2 (G.le_natCspDist_of_forall fun p hp ↦ ?_)
    let _ : Quiver (Fin 2) := ⟨G.digraph.AdjHom⟩
    cases p with
    | @cons u _ q e =>
      have hu : u = 0 := e.down.1
      subst hu
      change G.natWalkDelay (ArrowWalk.cons q e) ≤ 0 at hp
      have hdel : G.delay 0 1 = 1 := by simp [G, cspBFLiteralGraph]
      rw [G.natWalkDelay_cons, hdel] at hp
      omega
  have hd1 : G.natCspDist 0 1 1 = (1 : NNReal) := by
    apply le_antisymm
    · let p01 : G.toWeightedDigraph.Walk 0 1 := (ArrowWalk.nil 0).cons ⟨⟨rfl, rfl⟩⟩
      have hw : G.toWeightedDigraph.walkWeight p01 = 1 := by simp [p01, G, cspBFLiteralGraph]
      have hd : G.natWalkDelay p01 = 1 := by simp [p01, G, cspBFLiteralGraph]
      rw [← hw]
      exact G.natCspDist_le_walkWeight p01 (by omega)
    · refine G.le_natCspDist_of_forall fun p _ ↦ ?_
      let _ : Quiver (Fin 2) := ⟨G.digraph.AdjHom⟩
      cases p with
      | @cons u _ q e =>
        have hu : u = 0 := e.down.1
        subst hu
        change ((1 : NNReal) : ENNReal) ≤
          (G.toWeightedDigraph.walkWeight (ArrowWalk.cons q e) : ENNReal)
        rw [G.toWeightedDigraph.walkWeight_cons]
        have hw : G.weight 0 1 = 1 := by simp [G, cspBFLiteralGraph]
        rw [hw, ENNReal.coe_add]
        exact le_add_self
  refine ⟨G, instDecRelCspBFLiteral, ?_, hd0, ?_, hd1⟩
  · rw [hrun_eq, hstep0, hstep1]; simp
  · rw [hrun_eq, hstep0, hstep1]; simp [cspBFInit]

/-- Repaired single-edge relaxation for column `ℓ` matching the recurrence at `main.tex:699`:
if `d(u, v) ≤ ℓ`, update `tab[v][ℓ] ← min(tab[v][ℓ], tab[u][ℓ - d(u, v)] + ω(u, v))`. -/
def cspBFRelaxEdge [DecidableEq V] (ℓ : ℕ) (u v : V) (tab : V → ℕ → ENNReal) :
    V → ℕ → ENNReal :=
  if G.delay u v ≤ ℓ then
    Function.update tab v
      (Function.update (tab v) ℓ
        (min (tab v ℓ) (tab u (ℓ - G.delay u v) + (G.weight u v : ENNReal))))
  else tab

/-- One full pass over `G.edges` for column `ℓ` (`main.tex:725-733`). -/
noncomputable def cspBFRelaxColumn [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (ℓ : ℕ) (tab : V → ℕ → ENNReal) : V → ℕ → ENNReal :=
  G.toWeightedDigraph.edges.toList.foldl (fun t e ↦ G.cspBFRelaxEdge ℓ e.1 e.2 t) tab

/-- Repaired Algorithm 6 (Constrained Bellman–Ford, `main.tex:698-735`): for each column
`ℓ = 0, ..., b`, applies `|V| - 1` relaxation passes over all edges (handling zero-delay edges). -/
noncomputable def cspBellmanFordRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (b : ℕ) : V → ℕ → ENNReal :=
  (List.range (b + 1)).foldl
    (fun tab ℓ ↦ (G.cspBFRelaxColumn ℓ)^[Fintype.card V - 1] tab)
    (cspBFInit s)

private theorem cspBFRelaxEdge_le [DecidableEq V] (ℓ : ℕ) (u v : V) (tab : V → ℕ → ENNReal)
    (w : V) (j : ℕ) : G.cspBFRelaxEdge ℓ u v tab w j ≤ tab w j := by
  unfold cspBFRelaxEdge
  split_ifs with hdel
  · by_cases hw : w = v
    · subst hw
      by_cases hj : j = ℓ
      · subst hj; simp
      · simp [hj]
    · simp [hw]
  · exact le_rfl

private theorem cspBFRelaxEdge_of_ne_col [DecidableEq V] {ℓ j : ℕ} (h : j ≠ ℓ) (u v : V)
    (tab : V → ℕ → ENNReal) (w : V) :
    G.cspBFRelaxEdge ℓ u v tab w j = tab w j := by
  unfold cspBFRelaxEdge
  split_ifs with hdel
  · by_cases hw : w = v
    · subst hw; simp [h]
    · simp [hw]
  · rfl

private theorem cspBFRelaxEdge_ge_natCspDist [DecidableEq V] {s : V} {ℓ : ℕ}
    {tab : V → ℕ → ENNReal} (hsound : ∀ w j, G.natCspDist s w j ≤ tab w j)
    {u v : V} (huv : G.digraph.Adj u v) (w : V) (j : ℕ) :
    G.natCspDist s w j ≤ G.cspBFRelaxEdge ℓ u v tab w j := by
  unfold cspBFRelaxEdge
  split_ifs with hdel
  · by_cases hw : w = v
    · subst hw
      by_cases hj : j = ℓ
      · subst hj
        simp only [Function.update_self, le_min_iff]
        exact ⟨hsound w j, (G.natCspDist_le_add_edge huv hdel).trans
          (add_le_add (hsound u (j - G.delay u w)) le_rfl)⟩
      · simp [hj, hsound w j]
    · simp [hw, hsound w j]
  · exact hsound w j

private theorem cspBFRelaxColumn_le [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (ℓ : ℕ) (tab : V → ℕ → ENNReal) (w : V) (j : ℕ) :
    G.cspBFRelaxColumn ℓ tab w j ≤ tab w j :=
  List.foldlRecOn (motive := fun (t : V → ℕ → ENNReal) ↦ t w j ≤ tab w j) _ _ le_rfl
    fun _ hb (e : V × V) _ ↦ (G.cspBFRelaxEdge_le ℓ e.1 e.2 _ w j).trans hb

private theorem cspBFRelaxColumn_of_ne_col [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] {ℓ j : ℕ} (h : j ≠ ℓ) (tab : V → ℕ → ENNReal) (w : V) :
    G.cspBFRelaxColumn ℓ tab w j = tab w j :=
  List.foldlRecOn (motive := fun (t : V → ℕ → ENNReal) ↦ t w j = tab w j) _ _ rfl
    fun _ hb (e : V × V) _ ↦ (G.cspBFRelaxEdge_of_ne_col h e.1 e.2 _ w).trans hb

private theorem cspBFRelaxColumn_ge_natCspDist [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] {s : V} {ℓ : ℕ} {tab : V → ℕ → ENNReal}
    (hsound : ∀ w j, G.natCspDist s w j ≤ tab w j) (w : V) (j : ℕ) :
    G.natCspDist s w j ≤ G.cspBFRelaxColumn ℓ tab w j :=
  (List.foldlRecOn
    (motive := fun (t : V → ℕ → ENNReal) ↦ ∀ x y, G.natCspDist s x y ≤ t x y) _ _ hsound
    fun _ hb (_ : V × V) he x y ↦ G.cspBFRelaxEdge_ge_natCspDist hb
      (G.toWeightedDigraph.mem_edges.1 (Finset.mem_toList.1 he)) x y) w j

private theorem cspBFRelaxColumn_apply_le [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] {ℓ : ℕ} {u v : V} (huv : G.digraph.Adj u v)
    (hdel : G.delay u v ≤ ℓ) (tab : V → ℕ → ENNReal) :
    G.cspBFRelaxColumn ℓ tab v ℓ ≤ tab u (ℓ - G.delay u v) + (G.weight u v : ENNReal) := by
  have hmem : (u, v) ∈ G.toWeightedDigraph.edges.toList :=
    Finset.mem_toList.2 (G.toWeightedDigraph.mem_edges.2 huv)
  have hfold : ∀ (l : List (V × V)) (t : V → ℕ → ENNReal),
      (u, v) ∈ l →
      (l.foldl (fun a e ↦ G.cspBFRelaxEdge ℓ e.1 e.2 a) t) v ℓ ≤
        t u (ℓ - G.delay u v) + (G.weight u v : ENNReal) := by
    intro l
    induction l with
    | nil => intro _ hm; exact (List.not_mem_nil hm).elim
    | cons e es ih =>
      intro t hm
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hm with rfl | hm'
      · have htail :
            (es.foldl (fun a x ↦ G.cspBFRelaxEdge ℓ x.1 x.2 a) (G.cspBFRelaxEdge ℓ u v t)) v ℓ ≤
            (G.cspBFRelaxEdge ℓ u v t) v ℓ :=
          List.foldlRecOn
            (motive := fun (a : V → ℕ → ENNReal) ↦ a v ℓ ≤ G.cspBFRelaxEdge ℓ u v t v ℓ)
            es _ le_rfl
            fun _ hb (x : V × V) _ ↦ (G.cspBFRelaxEdge_le ℓ x.1 x.2 _ v ℓ).trans hb
        have hstep : (G.cspBFRelaxEdge ℓ u v t) v ℓ ≤
            t u (ℓ - G.delay u v) + (G.weight u v : ENNReal) := by
          simp [cspBFRelaxEdge, hdel]
        exact htail.trans hstep
      · exact (ih (G.cspBFRelaxEdge ℓ e.1 e.2 t) hm').trans
          (add_le_add (G.cspBFRelaxEdge_le ℓ e.1 e.2 t u (ℓ - G.delay u v)) le_rfl)
  exact hfold _ tab hmem

/-- **Correctness of Algorithm 6 (Constrained Bellman–Ford, `main.tex:697-735`)**: for every
vertex `v` and every delay budget `ℓ ≤ b`, `G.cspBellmanFordRun s b v ℓ = G.natCspDist s v ℓ`
(including graphs containing zero-delay edges). -/
theorem cspBellmanFordRun_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (b : ℕ) (v : V) {ℓ : ℕ} (hℓ : ℓ ≤ b) :
    G.cspBellmanFordRun s b v ℓ = G.natCspDist s v ℓ := by
  have hinv : ∀ k : ℕ,
      let tab := (List.range k).foldl
        (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s)
      (∀ w j, G.natCspDist s w j ≤ tab w j) ∧
      (∀ j, tab s j = 0) ∧
      (∀ w j, j < k → tab w j = G.natCspDist s w j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun w j ↦ ?_, fun j ↦ by simp [cspBFInit], fun _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      simp only [List.range_zero, List.foldl_nil, cspBFInit]
      split_ifs with hw
      · subst hw; simp
      · exact le_top
    | succ k ih =>
      obtain ⟨hsound0, hsrc0, hexact0⟩ := ih
      let tab0 := (List.range k).foldl
        (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s)
      have hfold_eq : (List.range (k + 1)).foldl
          (fun t j ↦ (G.cspBFRelaxColumn j)^[Fintype.card V - 1] t) (cspBFInit s) =
          (G.cspBFRelaxColumn k)^[Fintype.card V - 1] tab0 := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hfold_eq]
      have hiter_sound : ∀ m w j, G.natCspDist s w j ≤ ((G.cspBFRelaxColumn k)^[m] tab0) w j := by
        intro m
        induction m with
        | zero => exact hsound0
        | succ m ihm =>
          intro w j
          rw [Function.iterate_succ_apply']
          exact G.cspBFRelaxColumn_ge_natCspDist ihm w j
      have hiter_other : ∀ m w j, j ≠ k →
          ((G.cspBFRelaxColumn k)^[m] tab0) w j = tab0 w j := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro w j hj
          rw [Function.iterate_succ_apply', G.cspBFRelaxColumn_of_ne_col hj, ihm w j hj]
      have hiter_le : ∀ m w j, ((G.cspBFRelaxColumn k)^[m] tab0) w j ≤ tab0 w j := by
        intro m
        induction m with
        | zero => intro _ _; exact le_rfl
        | succ m ihm =>
          intro w j
          rw [Function.iterate_succ_apply']
          exact (G.cspBFRelaxColumn_le k _ w j).trans (ihm w j)
      have hiter_mono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ w j,
          ((G.cspBFRelaxColumn k)^[m₂] tab0) w j ≤ ((G.cspBFRelaxColumn k)^[m₁] tab0) w j := by
        intro m₁ m₂ hle
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
        clear hle
        induction r with
        | zero => intro _ _; exact le_rfl
        | succ r ihr =>
          intro w j
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact (G.cspBFRelaxColumn_le k _ w j).trans (ihr w j)
      have hwalk_le : ∀ {w : V} (p : G.toWeightedDigraph.Walk s w),
          G.natWalkDelay p ≤ k →
          ((G.cspBFRelaxColumn k)^[p.length] tab0) w k ≤
            (G.toWeightedDigraph.walkWeight p : ENNReal) := by
        intro w p
        induction p using WeightedDigraph.Walk.induction with
        | nil =>
          intro _
          simp only [WeightedDigraph.Walk.length_nil, Function.iterate_zero, id_eq,
            WeightedDigraph.walkWeight_nil, ENNReal.coe_zero]
          exact (hsrc0 k).le
        | @cons u x q e ihq =>
          intro hpd
          rw [G.natWalkDelay_cons] at hpd
          rw [WeightedDigraph.Walk.length_cons, Function.iterate_succ_apply',
            G.toWeightedDigraph.walkWeight_cons, ENNReal.coe_add]
          have hdel : G.delay u x ≤ k := by omega
          have hstep :=
            G.cspBFRelaxColumn_apply_le e.down hdel ((G.cspBFRelaxColumn k)^[q.length] tab0)
          refine hstep.trans (add_le_add ?_ le_rfl)
          by_cases hz : G.delay u x = 0
          · rw [hz, Nat.sub_zero]
            exact ihq (by omega)
          · have hlt : k - G.delay u x < k := by omega
            rw [hiter_other q.length u (k - G.delay u x) (ne_of_lt hlt)]
            dsimp only [tab0]
            rw [hexact0 u (k - G.delay u x) hlt]
            exact G.natCspDist_le_walkWeight q (by omega)
      refine ⟨hiter_sound _, fun j ↦ le_antisymm ((hiter_le _ s j).trans (hsrc0 j).le) zero_le,
        fun w j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · rw [hiter_other _ w j (ne_of_lt hlt)]
        exact hexact0 w j hlt
      · apply le_antisymm _ (hiter_sound _ w j)
        refine G.le_natCspDist_of_forall fun p hpd ↦ ?_
        obtain ⟨q, hq, hqw, hqd⟩ := G.toDelayedDigraph.exists_isPath_walkWeight_walkDelay_le p
        have hqd' : G.natWalkDelay q ≤ j := by
          rw [← G.coe_natWalkDelay, ← G.coe_natWalkDelay] at hqd
          have : G.natWalkDelay q ≤ G.natWalkDelay p := by exact_mod_cast hqd
          omega
        have hqlen : q.length ≤ Fintype.card V - 1 := by
          have := G.toWeightedDigraph.isPath_length_lt_card hq
          omega
        calc ((G.cspBFRelaxColumn j)^[Fintype.card V - 1] tab0) w j
            ≤ ((G.cspBFRelaxColumn j)^[q.length] tab0) w j := hiter_mono _ _ hqlen w j
          _ ≤ (G.toWeightedDigraph.walkWeight q : ENNReal) := hwalk_le q hqd'
          _ ≤ (G.toWeightedDigraph.walkWeight p : ENNReal) := by exact_mod_cast hqw
  exact (hinv (b + 1)).2.2 v ℓ (Nat.lt_succ_of_le hℓ)

/-! ### Algorithm 7: Constrained Dijkstra (`main.tex:745-788`) -/

/-- State of literal Algorithm 7 (`main.tex:751-786`): distance matrix `dist`, priority queue
`queue` of tuples `(delay, dist, vertex)`, and `stopped` flag set when `u = s'` (`main.tex:774`).
-/
@[ext]
structure CspDijkstraLiteralState (V : Type*) where
  /-- Tentative distance table `d[u][ℓ]`. -/
  dist : V → ℕ → ENNReal
  /-- Pending queue entries `(delay, dist, vertex)`. -/
  queue : List (ℕ × ENNReal × V)
  /-- Whether early return on `u = target` (`main.tex:774`) has triggered. -/
  stopped : Bool

/-- One step of literal Algorithm 7 (`main.tex:768-786`, resolving the unbound typo `k` to `v`):
pops a tuple minimizing `delay` first (`main.tex:753, 769`), returns immediately if `u = target`
(`main.tex:774`), and otherwise relaxes outgoing edges. -/
noncomputable def cspDijkstraLiteralStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (target : V) (b : ℕ) (st : CspDijkstraLiteralState V) : CspDijkstraLiteralState V :=
  if st.stopped then st
  else
    match st.queue with
    | [] => { st with stopped := true }
    | x :: xs =>
      let best := xs.foldl (fun acc y ↦ if y.1 < acc.1 then y else acc) x
      let rest := st.queue.erase best
      if best.2.2 = target then
        { dist := st.dist, queue := rest, stopped := true }
      else if best.2.1 ≤ st.dist best.2.2 best.1 then
        let u := best.2.2
        let ℓ := best.1
        (G.toWeightedDigraph.outNeighbors u).toList.foldl
          (fun acc v ↦
            let del := ℓ + G.delay u v
            if del ≤ b ∧ acc.dist u ℓ + (G.weight u v : ENNReal) < acc.dist v del then
              let nw := acc.dist u ℓ + (G.weight u v : ENNReal)
              { dist := Function.update acc.dist v (Function.update (acc.dist v) del nw)
                queue := (del, nw, v) :: acc.queue
                stopped := false }
            else acc)
          { dist := st.dist, queue := rest, stopped := false }
      else
        { dist := st.dist, queue := rest, stopped := false }

/-- 3-vertex graph refuting literal Algorithm 7's delay-first priority queue + early break
(`main.tex:753, 769, 774`): `0 → 2` has `(ω = 10, d = 1)`, `0 → 1` has `(1, 2)`, `1 → 2` has
`(1, 0)`, with delay bound `b = 2`. -/
private def cspDijkLiteralGraph : NatDelayedDigraph (Fin 3) where
  digraph := { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦
    if u = 0 ∧ v = 2 then 10
    else if u = 0 ∧ v = 1 then 1
    else if u = 1 ∧ v = 2 then 1
    else 0
  delay := fun u v ↦
    if u = 0 ∧ v = 2 then 1
    else if u = 0 ∧ v = 1 then 2
    else 0

private instance instDecRelCspDijkLiteral : DecidableRel cspDijkLiteralGraph.digraph.Adj := by
  intro u v; unfold cspDijkLiteralGraph; dsimp only; infer_instance

/-- **Formalization note counterexample for literal Algorithm 7 (`main.tex:753, 769, 774`)**:
on `cspDijkLiteralGraph` with source `0`, target `2`, and bound `b = 2`, popping `(delay, dist, u)`
in delay-first order pops `(1, 10, 2)` before `(2, 1, 1)` and terminates immediately at `u = 2`,
leaving `⨅ ℓ ≤ 2, d[2][ℓ] = 10 ≠ 2 = G.natCspDist 0 2 2`. -/
theorem cspDijkstra_literal_earlyBreak_counterexample :
    ∃ (G : NatDelayedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj),
      let init : CspDijkstraLiteralState (Fin 3) :=
        { dist := fun u ℓ ↦ if u = 0 ∧ ℓ = 0 then 0 else ⊤
          queue := [(0, 0, 0)]
          stopped := false }
      let st2 := (G.cspDijkstraLiteralStep 2 2)^[2] init
      st2.stopped = true ∧
      (∀ ℓ : Fin 3, (10 : NNReal) ≤ st2.dist 2 ℓ.val) ∧
      st2.dist 2 1 = (10 : NNReal) ∧
      G.natCspDist 0 2 2 = (2 : NNReal) := by
  let G := cspDijkLiteralGraph
  let init : CspDijkstraLiteralState (Fin 3) :=
    { dist := fun u ℓ ↦ if u = 0 ∧ ℓ = 0 then 0 else ⊤
      queue := [(0, 0, 0)]
      stopped := false }
  have hout0 : G.toWeightedDigraph.outNeighbors 0 = {1, 2} := by
    ext v
    fin_cases v <;> simp [WeightedDigraph.mem_outNeighbors, G, cspDijkLiteralGraph]
  have hlist0 : (G.toWeightedDigraph.outNeighbors 0).toList = [1, 2] ∨
      (G.toWeightedDigraph.outNeighbors 0).toList = [2, 1] := by
    have hperm : (G.toWeightedDigraph.outNeighbors 0).toList.Perm [1, 2] := by
      have h1 : (({1, 2} : Finset (Fin 3)).toList).Perm [1, 2] := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).2 fun x ↦ ?_
        simp
      rwa [hout0]
    have hlen : (G.toWeightedDigraph.outNeighbors 0).toList.length = 2 := by
      rw [hperm.length_eq]; rfl
    match hl : (G.toWeightedDigraph.outNeighbors 0).toList with
    | [a, b] =>
      have h1 : (1 : Fin 3) ∈ [a, b] := by rw [← hl, hperm.mem_iff]; simp
      have h2 : (2 : Fin 3) ∈ [a, b] := by rw [← hl, hperm.mem_iff]; simp
      have hnd : ([a, b] : List (Fin 3)).Nodup := by rw [← hl]; exact Finset.nodup_toList _
      fin_cases a <;> fin_cases b <;> simp at h1 h2 hnd ⊢
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | _ :: _ :: _ :: _ => simp [hl] at hlen
  have hst2_spec :
      let st2 := (G.cspDijkstraLiteralStep 2 2)^[2] init
      st2.stopped = true ∧
      (∀ ℓ : Fin 3, (10 : NNReal) ≤ st2.dist 2 ℓ.val) ∧
      st2.dist 2 1 = (10 : NNReal) := by
    have hrun_case : ∀ l : List (Fin 3), (l = [1, 2] ∨ l = [2, 1]) →
        (G.toWeightedDigraph.outNeighbors 0).toList = l →
        let st2 := (G.cspDijkstraLiteralStep 2 2)^[2] init
        st2.stopped = true ∧
        (∀ ℓ : Fin 3, (10 : NNReal) ≤ st2.dist 2 ℓ.val) ∧
        st2.dist 2 1 = (10 : NNReal) := by
      intro l hl hleq
      rcases hl with rfl | rfl
      · have h1 : G.cspDijkstraLiteralStep 2 2 init =
            { dist := Function.update
                (Function.update init.dist 1 (Function.update (init.dist 1) 2 (1 : NNReal)))
                2 (Function.update (init.dist 2) 1 (10 : NNReal))
              queue := [(1, (10 : NNReal), 2), (2, (1 : NNReal), 1)]
              stopped := false } := by
          unfold cspDijkstraLiteralStep
          dsimp only [init]
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, List.erase_cons_head,
            Fin.reduceEq]
          rw [hleq]
          have hd01 : G.delay 0 1 = 2 := by simp [G, cspDijkLiteralGraph]
          have hw01 : G.weight 0 1 = 1 := by simp [G, cspDijkLiteralGraph]
          have hd02 : G.delay 0 2 = 1 := by simp [G, cspDijkLiteralGraph]
          have hw02 : G.weight 0 2 = 10 := by simp [G, cspDijkLiteralGraph]
          simp [hd01, hw01, hd02, hw02]
        have h2 : G.cspDijkstraLiteralStep 2 2 (G.cspDijkstraLiteralStep 2 2 init) =
            { dist := (G.cspDijkstraLiteralStep 2 2 init).dist
              queue := [(2, (1 : NNReal), 1)]
              stopped := true } := by
          rw [h1]
          unfold cspDijkstraLiteralStep
          simp
        rw [Function.iterate_succ_apply', Function.iterate_one, h2, h1]
        refine ⟨rfl, fun ℓ ↦ ?_, by simp⟩
        fin_cases ℓ <;> simp [init]
      · have h1 : G.cspDijkstraLiteralStep 2 2 init =
            { dist := Function.update
                (Function.update init.dist 2 (Function.update (init.dist 2) 1 (10 : NNReal)))
                1 (Function.update (init.dist 1) 2 (1 : NNReal))
              queue := [(2, (1 : NNReal), 1), (1, (10 : NNReal), 2)]
              stopped := false } := by
          unfold cspDijkstraLiteralStep
          dsimp only [init]
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, List.erase_cons_head,
            Fin.reduceEq]
          rw [hleq]
          have hd01 : G.delay 0 1 = 2 := by simp [G, cspDijkLiteralGraph]
          have hw01 : G.weight 0 1 = 1 := by simp [G, cspDijkLiteralGraph]
          have hd02 : G.delay 0 2 = 1 := by simp [G, cspDijkLiteralGraph]
          have hw02 : G.weight 0 2 = 10 := by simp [G, cspDijkLiteralGraph]
          simp [hd01, hw01, hd02, hw02]
        have h2 : G.cspDijkstraLiteralStep 2 2 (G.cspDijkstraLiteralStep 2 2 init) =
            { dist := (G.cspDijkstraLiteralStep 2 2 init).dist
              queue := [(2, (1 : NNReal), 1)]
              stopped := true } := by
          rw [h1]
          unfold cspDijkstraLiteralStep
          simp
        rw [Function.iterate_succ_apply', Function.iterate_one, h2, h1]
        refine ⟨rfl, fun ℓ ↦ ?_, by simp⟩
        fin_cases ℓ <;> simp [init]
    exact hrun_case _ hlist0 rfl
  have hdist2 : G.natCspDist 0 2 2 = (2 : NNReal) := by
    apply le_antisymm
    · let p : G.toWeightedDigraph.Walk 0 2 :=
        ((ArrowWalk.nil 0).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).cons ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      have hw : G.toWeightedDigraph.walkWeight p = 2 := by
        simp only [p, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil, G,
          cspDijkLiteralGraph]
        norm_num
      have hd : G.natWalkDelay p = 2 := by
        simp [p, G, cspDijkLiteralGraph]
      rw [← hw]
      exact G.natCspDist_le_walkWeight p (by omega)
    · refine G.le_natCspDist_of_forall fun p _ ↦ ?_
      let _ : Quiver (Fin 3) := ⟨G.digraph.AdjHom⟩
      cases p with
      | @cons u _ q e =>
        have hu : u = 0 ∨ u = 1 := by
          have he := e.down
          fin_cases u <;> simp [G, cspDijkLiteralGraph] at he ⊢
        rcases hu with rfl | rfl
        · change ((2 : NNReal) : ENNReal) ≤
            (G.toWeightedDigraph.walkWeight (ArrowWalk.cons q e) : ENNReal)
          rw [G.toWeightedDigraph.walkWeight_cons]
          have hw : G.weight 0 2 = 10 := by simp [G, cspDijkLiteralGraph]
          rw [hw, ENNReal.coe_add]
          calc ((2 : NNReal) : ENNReal) ≤ (10 : NNReal) := by norm_num
            _ ≤ (G.toWeightedDigraph.walkWeight q : ENNReal) + (10 : NNReal) := le_add_self
        · cases q with
          | @cons a _ r f =>
            have ha : a = 0 := by
              have hf := f.down
              fin_cases a <;> simp [G, cspDijkLiteralGraph] at hf ⊢
            subst ha
            change ((2 : NNReal) : ENNReal) ≤
              (G.toWeightedDigraph.walkWeight (ArrowWalk.cons (ArrowWalk.cons r f) e) : ENNReal)
            rw [G.toWeightedDigraph.walkWeight_cons, G.toWeightedDigraph.walkWeight_cons]
            have hw1 : G.weight 0 1 = 1 := by simp [G, cspDijkLiteralGraph]
            have hw2 : G.weight 1 2 = 1 := by simp [G, cspDijkLiteralGraph]
            rw [hw1, hw2, ENNReal.coe_add, ENNReal.coe_add]
            have h11 : ((2 : NNReal) : ENNReal) = (1 : NNReal) + (1 : NNReal) := by norm_num
            rw [h11, add_assoc]
            exact le_add_self
  exact ⟨G, instDecRelCspDijkLiteral, hst2_spec.1, hst2_spec.2.1, hst2_spec.2.2, hdist2⟩

/-- State-expanded weighted digraph on `V × Fin (b + 1)` for repaired Algorithm 7
(`main.tex:745-788`): `(u, ℓ₁) → (v, ℓ₂)` whenever `(u, v) ∈ E` and `ℓ₂ = ℓ₁ + d(u, v) ≤ b`. -/
@[expose]
def delayExpandedGraph (b : ℕ) : WeightedDigraph (V × Fin (b + 1)) where
  digraph :=
    { Adj := fun a c ↦ G.digraph.Adj a.1 c.1 ∧ c.2.val = a.2.val + G.delay a.1 c.1 }
  loopless := fun a h ↦ G.loopless a.1 h.1
  weight := fun a c ↦ G.weight a.1 c.1

/-- Project a walk in `G.delayExpandedGraph b` back to `G`. -/
private def projectExpandedWalk {b : ℕ} {a : V × Fin (b + 1)} :
    ∀ {c : V × Fin (b + 1)}, (G.delayExpandedGraph b).Walk a c →
      G.toWeightedDigraph.Walk a.1 c.1 := by
  let _ : Quiver (V × Fin (b + 1)) := ⟨(G.delayExpandedGraph b).digraph.AdjHom⟩
  intro c p
  induction p with
  | nil => exact ArrowWalk.nil a.1
  | @cons x y _ e ih => exact ih.cons ⟨e.down.1⟩

private theorem walkWeight_projectExpandedWalk {b : ℕ} {a c : V × Fin (b + 1)}
    (p : (G.delayExpandedGraph b).Walk a c) :
    G.toWeightedDigraph.walkWeight (G.projectExpandedWalk p) =
      (G.delayExpandedGraph b).walkWeight p := by
  induction p using WeightedDigraph.Walk.induction with
  | nil => simp [projectExpandedWalk]
  | cons q e ih =>
    change G.toWeightedDigraph.walkWeight ((G.projectExpandedWalk q).cons ⟨e.down.1⟩) = _
    rw [WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_cons, ih]
    rfl

private theorem natWalkDelay_projectExpandedWalk {b : ℕ} {a c : V × Fin (b + 1)}
    (p : (G.delayExpandedGraph b).Walk a c) :
    a.2.val + G.natWalkDelay (G.projectExpandedWalk p) = c.2.val := by
  induction p using WeightedDigraph.Walk.induction with
  | nil => simp [projectExpandedWalk]
  | cons q e ih =>
    change a.2.val + G.natWalkDelay ((G.projectExpandedWalk q).cons ⟨e.down.1⟩) = _
    rw [G.natWalkDelay_cons, ← Nat.add_assoc, ih]
    exact e.down.2.symm

/-- Lift a walk `p` in `G` with `G.natWalkDelay p ≤ b` to a weight-preserving walk in
`G.delayExpandedGraph b`. -/
private theorem exists_liftExpandedWalk {b : ℕ} {s t : V}
    (p : G.toWeightedDigraph.Walk s t) (hp : G.natWalkDelay p ≤ b) :
    ∃ P : (G.delayExpandedGraph b).Walk (s, ⟨0, Nat.zero_lt_succ b⟩)
        (t, ⟨G.natWalkDelay p, Nat.lt_succ_of_le hp⟩),
      (G.delayExpandedGraph b).walkWeight P = G.toWeightedDigraph.walkWeight p := by
  induction p using WeightedDigraph.Walk.induction with
  | nil =>
    have hz : (⟨G.natWalkDelay (ArrowWalk.nil s), Nat.lt_succ_of_le hp⟩ : Fin (b + 1)) =
        ⟨0, Nat.zero_lt_succ b⟩ := Fin.ext (G.natWalkDelay_nil s)
    rw [hz]
    exact ⟨ArrowWalk.nil _, by simp⟩
  | @cons u v q e ih =>
    have hcons_eq : G.natWalkDelay (ArrowWalk.cons q e) = G.natWalkDelay q + G.delay u v :=
      G.natWalkDelay_cons q e
    have hq : G.natWalkDelay q ≤ b := by omega
    obtain ⟨Q, hQ⟩ := ih hq
    have hadj : (G.delayExpandedGraph b).digraph.Adj
        (u, ⟨G.natWalkDelay q, Nat.lt_succ_of_le hq⟩)
        (v, ⟨G.natWalkDelay (ArrowWalk.cons q e), Nat.lt_succ_of_le hp⟩) :=
      ⟨e.down, hcons_eq⟩
    refine ⟨Q.cons (PLift.up hadj), ?_⟩
    rw [WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_cons, hQ]
    rfl

/-- Distances in `G.delayExpandedGraph b` characterize `G.natCspDist s t b`: taking the minimum
over all delay states `ℓ ∈ Fin (b + 1)` recovers `G.natCspDist s t b`. -/
theorem delayExpandedGraph_dist_eq (s t : V) (b : ℕ) :
    (⨅ ℓ : Fin (b + 1), (G.delayExpandedGraph b).dist (s, ⟨0, Nat.zero_lt_succ b⟩) (t, ℓ)) =
      G.natCspDist s t b := by
  apply le_antisymm
  · refine G.le_natCspDist_of_forall fun p hp ↦ ?_
    let ℓ : Fin (b + 1) := ⟨G.natWalkDelay p, Nat.lt_succ_of_le hp⟩
    obtain ⟨P, hP⟩ := G.exists_liftExpandedWalk p hp
    calc (⨅ ℓ : Fin (b + 1), (G.delayExpandedGraph b).dist (s, ⟨0, Nat.zero_lt_succ b⟩) (t, ℓ))
        ≤ (G.delayExpandedGraph b).dist (s, ⟨0, Nat.zero_lt_succ b⟩) (t, ℓ) := iInf_le _ ℓ
      _ ≤ ((G.delayExpandedGraph b).walkWeight P : ENNReal) :=
          (G.delayExpandedGraph b).dist_le_walkWeight P
      _ = (G.toWeightedDigraph.walkWeight p : ENNReal) := by rw [hP]
  · refine le_iInf fun ℓ ↦ (G.delayExpandedGraph b).le_dist_of_forall fun p ↦ ?_
    have hd : G.natWalkDelay (G.projectExpandedWalk p) ≤ b := by
      have h := G.natWalkDelay_projectExpandedWalk p
      simp only at h
      omega
    rw [← G.walkWeight_projectExpandedWalk p]
    exact G.natCspDist_le_walkWeight (G.projectExpandedWalk p) hd

/-- Repaired Algorithm 7 (Constrained Dijkstra, `main.tex:745-788`): runs distance-first Dijkstra
(`WeightedDigraph.dijkstraRun`) on the state-expanded graph `G.delayExpandedGraph b`. -/
noncomputable def cspDijkstraRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) (b : ℕ) : V × Fin (b + 1) → ENNReal :=
  let _ : DecidableRel (G.delayExpandedGraph b).digraph.Adj := fun a c ↦
    inferInstanceAs (Decidable (G.digraph.Adj a.1 c.1 ∧ c.2.val = a.2.val + G.delay a.1 c.1))
  ((G.delayExpandedGraph b).dijkstraRun (s, ⟨0, Nat.zero_lt_succ b⟩)).2

/-- **Correctness of repaired Algorithm 7 (Constrained Dijkstra, `main.tex:745-788`)**: running
distance-first Dijkstra on `V × Fin (b + 1)` computes the exact constrained shortest-path
distance `G.natCspDist s t b = ⨅ ℓ, d[t][ℓ]`. -/
theorem cspDijkstraRun_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s t : V) (b : ℕ) :
    (⨅ ℓ : Fin (b + 1), G.cspDijkstraRun s b (t, ℓ)) = G.natCspDist s t b := by
  rw [← G.delayExpandedGraph_dist_eq s t b]
  congr 1
  funext ℓ
  unfold cspDijkstraRun
  let _ : DecidableRel (G.delayExpandedGraph b).digraph.Adj := fun a c ↦
    inferInstanceAs (Decidable (G.digraph.Adj a.1 c.1 ∧ c.2.val = a.2.val + G.delay a.1 c.1))
  exact (G.delayExpandedGraph b).dijkstraRun_correct (s, ⟨0, Nat.zero_lt_succ b⟩) (t, ℓ)

/-- **Distance-first early-break optimality for repaired Algorithm 7 (`main.tex:774`)**: if the
priority queue orders states by distance first, then the very first time any state `(t, ℓ₀)` of
the target `t` is popped as a minimum-distance unsettled state, its distance equals
`G.natCspDist s t b`. -/
theorem cspDijkstra_earlyBreak_optimal {s t : V} {b : ℕ}
    {S : Finset (V × Fin (b + 1))} {d : V × Fin (b + 1) → ENNReal}
    (hinv : (G.delayExpandedGraph b).DijkstraInv (s, ⟨0, Nat.zero_lt_succ b⟩) S d)
    (hnone : ∀ ℓ : Fin (b + 1), (t, ℓ) ∉ S) {ℓ₀ : Fin (b + 1)}
    (hmin : ∀ x ∉ S, d (t, ℓ₀) ≤ d x) :
    d (t, ℓ₀) = G.natCspDist s t b := by
  have hex : d (t, ℓ₀) = (G.delayExpandedGraph b).dist (s, ⟨0, Nat.zero_lt_succ b⟩) (t, ℓ₀) :=
    hinv.exact_of_min (G.delayExpandedGraph b) (hnone ℓ₀) hmin
  rw [← G.delayExpandedGraph_dist_eq s t b]
  apply le_antisymm _ (hex ▸ iInf_le _ ℓ₀)
  refine le_iInf fun ℓ ↦ (G.delayExpandedGraph b).le_dist_of_forall fun p ↦ ?_
  have hcut : ∀ {v : V × Fin (b + 1)} (q : (G.delayExpandedGraph b).Walk
      (s, ⟨0, Nat.zero_lt_succ b⟩) v), v ∉ S →
      ∃ x ∉ S, d x ≤ ((G.delayExpandedGraph b).walkWeight q : ENNReal) := by
    intro v q
    induction q using WeightedDigraph.Walk.induction with
    | nil =>
      intro hv
      exact ⟨(s, ⟨0, Nat.zero_lt_succ b⟩), hv, by rw [hinv.source]; simp⟩
    | @cons a c r e ih =>
      intro hc
      rw [WeightedDigraph.walkWeight_cons, ENNReal.coe_add]
      by_cases ha : a ∈ S
      · refine ⟨c, hc, ?_⟩
        calc d c ≤ d a + ((G.delayExpandedGraph b).weight a c : ENNReal) :=
              hinv.relaxed a ha c hc e.down
          _ = (G.delayExpandedGraph b).dist (s, ⟨0, Nat.zero_lt_succ b⟩) a +
                ((G.delayExpandedGraph b).weight a c : ENNReal) := by rw [hinv.eq_of_mem a ha]
          _ ≤ ((G.delayExpandedGraph b).walkWeight r : ENNReal) +
                ((G.delayExpandedGraph b).weight a c : ENNReal) :=
              add_le_add ((G.delayExpandedGraph b).dist_le_walkWeight r) le_rfl
      · obtain ⟨x, hx, hxp⟩ := ih ha
        exact ⟨x, hx, hxp.trans le_self_add⟩
  obtain ⟨x, hx, hxp⟩ := hcut p (hnone ℓ)
  exact (hmin x hx).trans hxp

end NatDelayedDigraph

/-! ### Non-degenerate intended-domain witness for Section II -/

/-- A 3-vertex cyclic integer-delayed digraph (`0 → 1`: `(2, 1)`, `1 → 2`: `(3, 2)`,
`0 → 2`: `(1, 5)`, `2 → 0`: `(4, 1)`) witnessing non-vacuity of the CSP path/cycle ILPs,
Constrained Bellman–Ford, and Constrained Dijkstra with tight binding delay constraints. -/
private def cspWitnessGraph : NatDelayedDigraph (Fin 3) where
  digraph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) }
  loopless := by intro u h; fin_cases u <;> simp at h
  weight := fun u v ↦
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 3
    else if u = 0 ∧ v = 2 then 1
    else if u = 2 ∧ v = 0 then 4
    else 0
  delay := fun u v ↦
    if u = 0 ∧ v = 1 then 1
    else if u = 1 ∧ v = 2 then 2
    else if u = 0 ∧ v = 2 then 5
    else if u = 2 ∧ v = 0 then 1
    else 0

private instance instDecRelCspWitness : DecidableRel cspWitnessGraph.digraph.Adj := by
  intro u v; unfold cspWitnessGraph; dsimp only; infer_instance

/-- Joint non-vacuity witness for Section II: on `cspWitnessGraph` with delay budget `b = 4`, the
cheaper direct edge `0 → 2` (weight `1`, delay `5`) is infeasible, so the constrained shortest
path `0 → 1 → 2` has weight `5` (delay `3 ≤ 4`), the constrained shortest cycle `0 → 1 → 2 → 0`
has weight `9` (delay `4 ≤ 4`), and both CSP ILPs, Algorithm 6, and Algorithm 7 attain these exact
optima. -/
theorem csp_nondegenerate_witness :
    ∃ (G : NatDelayedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj),
      G.natCspDist 0 2 4 = (5 : NNReal) ∧
      G.toDelayedDigraph.cspCycleDist 0 4 = (9 : NNReal) ∧
      G.cspBellmanFordRun 0 4 2 4 = (5 : NNReal) ∧
      (⨅ ℓ : Fin 5, G.cspDijkstraRun 0 4 (2, ℓ)) = (5 : NNReal) ∧
      (∃ x, G.toDelayedDigraph.IsCSPPathILPFeasible 0 2 4 x ∧
        G.toWeightedDigraph.ilpObj x = 5) ∧
      (∃ x, G.toDelayedDigraph.IsCSPCycleILPFeasible 0 4 x ∧
        G.toWeightedDigraph.ilpObj x = 9) := by
  let G := cspWitnessGraph
  have h01 : G.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.digraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : G.digraph.Adj 2 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let p02 : G.toWeightedDigraph.Walk 0 2 := ((ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩
  let c0 : G.toWeightedDigraph.Walk 0 0 := p02.cons ⟨h20⟩
  have hwp02 : G.toWeightedDigraph.walkWeight p02 = 5 := by
    simp only [p02, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil, G,
      cspWitnessGraph]
    norm_num
  have hdp02 : G.natWalkDelay p02 = 3 := by
    simp [p02, G, cspWitnessGraph]
  have hwc0 : G.toWeightedDigraph.walkWeight c0 = 9 := by
    simp only [c0, WeightedDigraph.walkWeight_cons, hwp02]
    have : G.weight 2 0 = 4 := by simp [G, cspWitnessGraph]
    rw [this]; norm_num
  have hdc0 : G.natWalkDelay c0 = 4 := by
    simp only [c0, NatDelayedDigraph.natWalkDelay_cons, hdp02]
    have : G.delay 2 0 = 1 := by simp [G, cspWitnessGraph]
    rw [this]
  have hdist02 : G.natCspDist 0 2 4 = (5 : NNReal) := by
    apply le_antisymm
    · rw [← hwp02]; exact G.natCspDist_le_walkWeight p02 (by omega)
    · refine G.le_natCspDist_of_forall fun q hqd ↦ ?_
      let _ : Quiver (Fin 3) := ⟨G.digraph.AdjHom⟩
      cases q with
      | @cons u _ q' e =>
        have hu : u = 0 ∨ u = 1 := by
          have he := e.down
          fin_cases u <;> simp [G, cspWitnessGraph] at he ⊢
        rcases hu with rfl | rfl
        · change G.natWalkDelay (ArrowWalk.cons q' e) ≤ 4 at hqd
          have hd02 : G.delay 0 2 = 5 := by simp [G, cspWitnessGraph]
          rw [G.natWalkDelay_cons, hd02] at hqd
          omega
        · cases q' with
          | @cons a _ q'' f =>
            have ha : a = 0 := by
              have hf := f.down
              fin_cases a <;> simp [G, cspWitnessGraph] at hf ⊢
            subst ha
            change ((5 : NNReal) : ENNReal) ≤
              (G.toWeightedDigraph.walkWeight (ArrowWalk.cons (ArrowWalk.cons q'' f) e) : ENNReal)
            rw [G.toWeightedDigraph.walkWeight_cons, G.toWeightedDigraph.walkWeight_cons]
            have hw01 : G.weight 0 1 = 2 := by simp [G, cspWitnessGraph]
            have hw12 : G.weight 1 2 = 3 := by simp [G, cspWitnessGraph]
            rw [hw01, hw12, ENNReal.coe_add, ENNReal.coe_add]
            have h23 : ((5 : NNReal) : ENNReal) = (2 : NNReal) + (3 : NNReal) := by norm_num
            rw [h23, add_assoc]
            exact le_add_self
  have hcyc : G.toDelayedDigraph.cspCycleDist 0 4 = (9 : NNReal) := by
    apply le_antisymm
    · rw [← hwc0]
      have hlen : 0 < c0.length := by
        dsimp only [c0]
        rw [WeightedDigraph.Walk.length_cons]
        exact Nat.succ_pos _
      refine G.toDelayedDigraph.cspCycleDist_le_walkWeight c0 hlen ?_
      rw [← G.coe_natWalkDelay, hdc0]; norm_num
    · refine G.toDelayedDigraph.le_cspCycleDist_of_forall fun q hlen hqd ↦ ?_
      rw [← G.coe_natWalkDelay] at hqd
      have hqd' : G.natWalkDelay q ≤ 4 := by exact_mod_cast hqd
      let _ : Quiver (Fin 3) := ⟨G.digraph.AdjHom⟩
      cases q with
      | nil =>
        have h0 : (ArrowWalk.nil (Q := G.digraph.AdjHom) (0 : Fin 3)).length = 0 := rfl
        rw [h0] at hlen; exact (Nat.lt_irrefl 0 hlen).elim
      | @cons v _ q' e =>
        have hv : v = 2 := by
          have he := e.down
          fin_cases v <;> simp [G, cspWitnessGraph] at he ⊢
        subst hv
        have hd20 : G.delay 2 0 = 1 := by simp [G, cspWitnessGraph]
        have hq'd : G.natWalkDelay q' ≤ 4 := by
          have hcons := G.natWalkDelay_cons q' e
          change G.natWalkDelay (ArrowWalk.cons q' e) ≤ 4 at hqd'
          rw [hd20] at hcons; omega
        have hq'5 : ((5 : NNReal) : ENNReal) ≤ (G.toWeightedDigraph.walkWeight q' : ENNReal) := by
          rw [← hdist02]; exact G.natCspDist_le_walkWeight q' hq'd
        change ((9 : NNReal) : ENNReal) ≤
          (G.toWeightedDigraph.walkWeight (ArrowWalk.cons q' e) : ENNReal)
        rw [G.toWeightedDigraph.walkWeight_cons]
        have hw20 : G.weight 2 0 = 4 := by simp [G, cspWitnessGraph]
        rw [hw20, ENNReal.coe_add]
        have h54 : ((9 : NNReal) : ENNReal) = (5 : NNReal) + (4 : NNReal) := by norm_num
        rw [h54]
        exact add_le_add hq'5 le_rfl
  have hp02_path : p02.IsPath := by
    rw [ArrowWalk.isPath_def]; simp [p02]
  have hc0_cyc : c0.IsCycle := by
    rw [ArrowWalk.isCycle_def]
    exact ⟨by dsimp only [c0]; rw [WeightedDigraph.Walk.length_cons]; exact Nat.succ_pos _,
      by simp [c0, p02]⟩
  have hpath_ilp :=
    G.toWeightedDigraph.walkIndicator_isSSSPILPFeasible (by decide : (0 : Fin 3) ≠ 2) hp02_path
  have hcyc_ilp := G.toWeightedDigraph.walkIndicator_isCycleILPFeasible hc0_cyc
  have hp02_del : G.toDelayedDigraph.ilpDelay (G.toWeightedDigraph.walkIndicator p02) = 3 := by
    rw [G.toDelayedDigraph.ilpDelay_eq,
      G.toWeightedDigraph.sum_cost_walkIndicator hp02_path.nodup_arrows G.toDelayedDigraph.delay,
      ← G.toDelayedDigraph.walkDelay_eq_sum_arrows, ← G.coe_natWalkDelay, hdp02]
    norm_num
  have hc0_del : G.toDelayedDigraph.ilpDelay (G.toWeightedDigraph.walkIndicator c0) = 4 := by
    rw [G.toDelayedDigraph.ilpDelay_eq,
      G.toWeightedDigraph.sum_cost_walkIndicator
        (ArrowWalk.nodup_arrows_of_nodup_tail ((ArrowWalk.isCycle_def c0).1 hc0_cyc).2)
        G.toDelayedDigraph.delay,
      ← G.toDelayedDigraph.walkDelay_eq_sum_arrows, ← G.coe_natWalkDelay, hdc0]
    norm_num
  refine ⟨G, instDecRelCspWitness, hdist02, hcyc,
    (G.cspBellmanFordRun_correct 0 4 2 le_rfl).trans hdist02,
    (G.cspDijkstraRun_correct 0 2 4).trans hdist02,
    ⟨G.toWeightedDigraph.walkIndicator p02,
      DelayedDigraph.IsCSPPathILPFeasible.mk G.toDelayedDigraph hpath_ilp.1
        (by rw [hp02_del]; norm_num),
      hpath_ilp.2.trans hwp02⟩,
    ⟨G.toWeightedDigraph.walkIndicator c0,
      DelayedDigraph.IsCSPCycleILPFeasible.of_cycle G.toDelayedDigraph hcyc_ilp.1 (by rw [hc0_del]),
      hcyc_ilp.2.trans hwc0⟩⟩

end

end Papers.arxiv_2408_00899
