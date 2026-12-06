module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Bhoumik, Ritajit Majumdar,
   Susmita Sur-Kolay, "Resource-aware scheduling of multiple quantum circuits on a hardware
   device", arXiv:2407.08930, https://arxiv.org/abs/2407.08930. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2407_08930.CompatGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Timed BFS Connected-Component Decomposition for Algorithm 4 (`main.tex:388, 668`)

This module implements layer-by-layer Breadth-First Search (`bfsComponentsM`) inside `TimeM ℕ`
to decompose an arbitrary finite compatibility graph into its connected components `(V_g, E_g)`
in `O(|V| + |E|)` time (`≤ 2 * |V| + 2 * |E|` ticks), together with full component-partition
correctness (`bfsComponentsM_spec`) and edge-count (`bfsComponent_edges_length`) guarantees.

All declarations live in `namespace Papers.arxiv_2407_08930` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08930

open Cslib.Algorithms.Lean
open scoped Cslib.Algorithms.Lean.TimeM

private theorem list_sum_map_eq_finset_sum_nat {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.2 hl.1), ih hl.2]

/-- A connected component `(V_g, E_g)` extracted by BFS (`main.tex:388, 392`). -/
structure BFSComponent (V W : Type*) where
  /-- Seed vertex from which BFS discovered this component. -/
  seed : V
  /-- All vertices in this connected component. -/
  verts : List V
  /-- All undirected edges `{u, v}` in this component, oriented with `u < v`. -/
  edges : List (WeightedEdge V W)

private def getVis (vis : Array Bool) (i : ℕ) : Bool :=
  if h : i < vis.size then vis[i] else false

private def setVis (vis : Array Bool) (i : ℕ) : Array Bool :=
  vis.setIfInBounds i true

private theorem setVis_size (vis : Array Bool) (i : ℕ) :
    (setVis vis i).size = vis.size :=
  Array.size_setIfInBounds

private theorem getVis_setVis_self {vis : Array Bool} {i : ℕ} (hi : i < vis.size) :
    getVis (setVis vis i) i = true := by
  simp [getVis, setVis, hi]

private theorem getVis_setVis_ne {vis : Array Bool} {i j : ℕ} (hne : i ≠ j) :
    getVis (setVis vis i) j = getVis vis j := by
  by_cases h : j < vis.size
  · simp only [getVis, setVis]
    have h' : j < (vis.setIfInBounds i true).size := by
      rw [Array.size_setIfInBounds]; exact h
    simp only [h', ↓reduceDIte, h, Array.getElem_setIfInBounds]
    exact ite_eq_right (fun hc ↦ absurd hc hne)
  · simp only [getVis, setVis]
    have h' : ¬ j < (vis.setIfInBounds i true).size := by
      rw [Array.size_setIfInBounds]; exact h
    simp only [h', ↓reduceDIte, h]

private theorem getVis_setVis_of_true {vis : Array Bool} {i j : ℕ} (hj : getVis vis j = true) :
    getVis (setVis vis i) j = true := by
  by_cases hij : i = j
  · subst hij
    simp only [getVis] at hj
    split_ifs at hj with hi
    exact getVis_setVis_self hi
  · rwa [getVis_setVis_ne hij]

private theorem getVis_replicate_false (n i : ℕ) :
    getVis (Array.replicate n false) i = false := by
  simp only [getVis, Array.size_replicate]
  split_ifs with h
  · simp
  · rfl

private def unvisitedCount {V : Type*} (verts : List V) (idx : V → ℕ)
    (vis : Array Bool) : ℕ :=
  (verts.filter fun v ↦ !getVis vis (idx v)).length

private theorem unvisitedCount_le_length {V : Type*} (verts : List V) (idx : V → ℕ)
    (vis : Array Bool) :
    unvisitedCount verts idx vis ≤ verts.length :=
  List.length_filter_le _ _

private theorem unvisitedCount_mono {V : Type*} (verts : List V) (idx : V → ℕ)
    {vis₁ vis₂ : Array Bool}
    (hmono : ∀ x, getVis vis₁ (idx x) = true → getVis vis₂ (idx x) = true) :
    unvisitedCount verts idx vis₂ ≤ unvisitedCount verts idx vis₁ := by
  induction verts with
  | nil => simp [unvisitedCount]
  | cons x xs ih =>
    simp only [unvisitedCount, List.filter_cons] at ih ⊢
    cases h1 : getVis vis₁ (idx x) <;> cases h2 : getVis vis₂ (idx x)
    · simp only [Bool.not_false, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
    · simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.le_succ_of_le ih
    · exact absurd (hmono x h1) (by simp [h2])
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem unvisitedCount_lt {V : Type*} (verts : List V) (idx : V → ℕ)
    {vis₁ vis₂ : Array Bool}
    (hmono : ∀ x, getVis vis₁ (idx x) = true → getVis vis₂ (idx x) = true)
    {v : V} (hv : v ∈ verts) (h1 : getVis vis₁ (idx v) = false)
    (h2 : getVis vis₂ (idx v) = true) :
    unvisitedCount verts idx vis₂ < unvisitedCount verts idx vis₁ := by
  induction verts with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.mem_cons] at hv
    simp only [unvisitedCount, List.filter_cons]
    rcases hv with rfl | hv_xs
    · simp only [h1, h2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have hm := unvisitedCount_mono xs idx hmono
      simp only [unvisitedCount] at hm
      omega
    · have hlt := ih hv_xs
      simp only [unvisitedCount] at hlt
      cases hx1 : getVis vis₁ (idx x) <;> cases hx2 : getVis vis₂ (idx x)
      · simp only [Bool.not_false, ↓reduceIte, List.length_cons]; omega
      · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · exact absurd (hmono x hx1) (by simp [hx2])
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hlt

/-- Scans incident edges `es` of a dequeued vertex during BFS (`main.tex:388, 668`), marking
newly discovered neighbors in `vis`, appending them to `nextFront`, and recording edges oriented
with `e.u < e.v` in `compEdges`. -/
def bfsVisitNeighborsM {V W : Type*} [LinearOrder V]
    (idx : V → ℕ) :
    List (WeightedEdge V W) →
    Array Bool → List V → List (WeightedEdge V W) →
    TimeM ℕ (Array Bool × List V × List (WeightedEdge V W))
  | [], vis, nextFront, compEdges => ⟨(vis, nextFront, compEdges), 0⟩
  | e :: es, vis, nextFront, compEdges =>
      let compEdges' := if e.u < e.v then e :: compEdges else compEdges
      let v := e.v
      let rest :=
        if getVis vis (idx v) then
          bfsVisitNeighborsM idx es vis nextFront compEdges'
        else
          let vis' := setVis vis (idx v)
          bfsVisitNeighborsM idx es vis' (v :: nextFront) compEdges'
      ⟨rest.ret, 1 + rest.time⟩

private theorem bfsVisitNeighborsM_time {V W : Type*} [LinearOrder V]
    (idx : V → ℕ) (es : List (WeightedEdge V W)) (vis : Array Bool)
    (nextFront : List V) (compEdges : List (WeightedEdge V W)) :
    (bfsVisitNeighborsM idx es vis nextFront compEdges).time = es.length := by
  induction es generalizing vis nextFront compEdges with
  | nil => simp [bfsVisitNeighborsM]
  | cons e es ih =>
    simp only [bfsVisitNeighborsM, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private theorem bfsVisitNeighborsM_spec {V W : Type*} [LinearOrder V]
    {idx : V → ℕ} {n : ℕ}
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (es : List (WeightedEdge V W)) (vis : Array Bool)
    (nextFront : List V) (compEdges : List (WeightedEdge V W))
    (hsize : vis.size = n)
    (hnf_vis : ∀ w ∈ nextFront, getVis vis (idx w) = true)
    (hnf_nodup : nextFront.Nodup)
    (hes_nodup : (es.map WeightedEdge.v).Nodup)
    (hce_nodup : compEdges.Nodup)
    (hce_disj : ∀ e ∈ es, e ∉ compEdges) :
    let res := ⟪bfsVisitNeighborsM idx es vis nextFront compEdges⟫
    let vis' := res.1
    let nf' := res.2.1
    let ce' := res.2.2
    vis'.size = n ∧
      (∀ x, getVis vis (idx x) = true → getVis vis' (idx x) = true) ∧
      (∀ x, getVis vis' (idx x) = true ↔
        getVis vis (idx x) = true ∨ ∃ e ∈ es, e.v = x) ∧
      nf'.Nodup ∧
      (∀ w, w ∈ nf' ↔
        w ∈ nextFront ∨ (∃ e ∈ es, e.v = w ∧ getVis vis (idx w) = false)) ∧
      (∀ w ∈ nf', getVis vis' (idx w) = true) ∧
      ce'.Nodup ∧
      (∀ e, e ∈ ce' ↔ e ∈ compEdges ∨ (e ∈ es ∧ e.u < e.v)) := by
  induction es generalizing vis nextFront compEdges with
  | nil =>
    refine ⟨hsize, fun _ h ↦ h, by simp [bfsVisitNeighborsM], hnf_nodup,
      by simp [bfsVisitNeighborsM], fun w hw ↦ hnf_vis w hw, hce_nodup,
      by simp [bfsVisitNeighborsM]⟩
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hes_nodup
    let compEdges' := if e.u < e.v then e :: compEdges else compEdges
    have hce'_nodup : compEdges'.Nodup := by
      dsimp only [compEdges']
      split_ifs
      · exact List.nodup_cons.2 ⟨hce_disj e List.mem_cons_self, hce_nodup⟩
      · exact hce_nodup
    have hce'_disj : ∀ e' ∈ es, e' ∉ compEdges' := by
      intro e' he' hmem
      dsimp only [compEdges'] at hmem
      split_ifs at hmem
      · rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact hes_nodup.1 (List.mem_map.2 ⟨e', he', rfl⟩)
        · exact hce_disj e' (List.mem_cons_of_mem e he') hmem'
      · exact hce_disj e' (List.mem_cons_of_mem e he') hmem
    by_cases hv : getVis vis (idx e.v) = true
    · have hrec := ih vis nextFront compEdges' hsize hnf_vis hnf_nodup hes_nodup.2
        hce'_nodup hce'_disj
      simp only [bfsVisitNeighborsM, hv, ↓reduceIte]
      refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
      · intro x
        rw [hrec.2.2.1]
        constructor
        · rintro (hx | ⟨e', he', rfl⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', rfl⟩
        · rintro (hx | ⟨e', he', rfl⟩)
          · exact Or.inl hx
          · rcases List.mem_cons.1 he' with rfl | he''
            · exact Or.inl hv
            · exact Or.inr ⟨e', he'', rfl⟩
      · intro w
        rw [hrec.2.2.2.2.1]
        constructor
        · rintro (hw | ⟨e', he', rfl, hf⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', rfl, hf⟩
        · rintro (hw | ⟨e', he', rfl, hf⟩)
          · exact Or.inl hw
          · rcases List.mem_cons.1 he' with rfl | he''
            · rw [hv] at hf; exact absurd hf (by decide)
            · exact Or.inr ⟨e', he'', rfl, hf⟩
      · intro e'
        rw [hrec.2.2.2.2.2.2.2]
        simp only [compEdges', List.mem_cons]
        split_ifs with hlt
        · simp only [List.mem_cons]
          constructor
          · rintro ((rfl | h1) | ⟨h2, h3⟩)
            · exact Or.inr ⟨Or.inl rfl, hlt⟩
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inr h2, h3⟩
          · rintro (h1 | ⟨rfl | h2, h3⟩)
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨h2, h3⟩
        · constructor
          · rintro (h1 | ⟨h2, h3⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inr h2, h3⟩
          · rintro (h1 | ⟨rfl | h2, h3⟩)
            · exact Or.inl h1
            · exact absurd h3 hlt
            · exact Or.inr ⟨h2, h3⟩
    · have hvf : getVis vis (idx e.v) = false := Bool.eq_false_iff.2 hv
      let vis1 := setVis vis (idx e.v)
      have hvis1_size : vis1.size = n := by rw [setVis_size, hsize]
      have hv_lt : idx e.v < vis.size := by rw [hsize]; exact hidx_lt e.v
      have hv_true : getVis vis1 (idx e.v) = true := getVis_setVis_self hv_lt
      have hmono1 : ∀ x, getVis vis (idx x) = true → getVis vis1 (idx x) = true :=
        fun _ hx ↦ getVis_setVis_of_true hx
      have hnf1_vis : ∀ w ∈ e.v :: nextFront, getVis vis1 (idx w) = true := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hv_true
        · exact hmono1 w (hnf_vis w hw')
      have hnf1_nodup : (e.v :: nextFront).Nodup := by
        refine List.nodup_cons.2 ⟨fun hm ↦ ?_, hnf_nodup⟩
        have ht := hnf_vis e.v hm
        rw [hvf] at ht
        exact Bool.false_ne_true ht
      have hrec := ih vis1 (e.v :: nextFront) compEdges' hvis1_size hnf1_vis hnf1_nodup
        hes_nodup.2 hce'_nodup hce'_disj
      simp only [bfsVisitNeighborsM, hvf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrec.1, fun x hx ↦ hrec.2.1 x (hmono1 x hx), ?_, hrec.2.2.2.1, ?_,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
      · intro x
        rw [hrec.2.2.1]
        constructor
        · rintro (hx | ⟨e', he', rfl⟩)
          · by_cases heq : idx e.v = idx x
            · obtain rfl := hidx_inj e.v x heq
              exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
            · dsimp only [vis1] at hx
              rw [getVis_setVis_ne heq] at hx
              exact Or.inl hx
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', rfl⟩
        · rintro (hx | ⟨e', he', rfl⟩)
          · exact Or.inl (hmono1 x hx)
          · rcases List.mem_cons.1 he' with rfl | he''
            · exact Or.inl hv_true
            · exact Or.inr ⟨e', he'', rfl⟩
      · intro w
        rw [hrec.2.2.2.2.1]
        constructor
        · rintro (hw | ⟨e', he', rfl, hf⟩)
          · rcases List.mem_cons.1 hw with rfl | hw'
            · exact Or.inr ⟨e, List.mem_cons_self, rfl, hvf⟩
            · exact Or.inl hw'
          · have hvw : getVis vis (idx e'.v) = false := by
              by_contra hnt
              have ht := Bool.eq_true_of_not_eq_false hnt
              have := hmono1 e'.v ht
              rw [hf] at this
              exact Bool.false_ne_true this
            exact Or.inr ⟨e', List.mem_cons_of_mem e he', rfl, hvw⟩
        · rintro (hw | ⟨e', he', rfl, hf⟩)
          · exact Or.inl (List.mem_cons_of_mem e.v hw)
          · rcases List.mem_cons.1 he' with rfl | he''
            · exact Or.inl List.mem_cons_self
            · by_cases heq : idx e.v = idx e'.v
              · have heqv : e.v = e'.v := hidx_inj e.v e'.v heq
                exact Or.inl (heqv ▸ List.mem_cons_self)
              · right
                refine ⟨e', he'', rfl, ?_⟩
                dsimp only [vis1]
                rwa [getVis_setVis_ne heq]
      · intro e'
        rw [hrec.2.2.2.2.2.2.2]
        simp only [compEdges', List.mem_cons]
        split_ifs with hlt
        · simp only [List.mem_cons]
          constructor
          · rintro ((rfl | h1) | ⟨h2, h3⟩)
            · exact Or.inr ⟨Or.inl rfl, hlt⟩
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inr h2, h3⟩
          · rintro (h1 | ⟨rfl | h2, h3⟩)
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨h2, h3⟩
        · constructor
          · rintro (h1 | ⟨h2, h3⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inr h2, h3⟩
          · rintro (h1 | ⟨rfl | h2, h3⟩)
            · exact Or.inl h1
            · exact absurd h3 hlt
            · exact Or.inr ⟨h2, h3⟩

/-- Processes one BFS distance frontier (`main.tex:388, 668`). -/
def bfsLayerM {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ) :
    List V → Array Bool → List V → List V → List (WeightedEdge V W) →
    TimeM ℕ (Array Bool × List V × List V × List (WeightedEdge V W))
  | [], vis, nextFront, compVerts, compEdges =>
      ⟨(vis, nextFront, compVerts, compEdges), 0⟩
  | u :: us, vis, nextFront, compVerts, compEdges =>
      let step := bfsVisitNeighborsM idx (incEdges u) vis nextFront compEdges
      let res := step.ret
      let rest := bfsLayerM incEdges idx us res.1 res.2.1 (u :: compVerts) res.2.2
      ⟨rest.ret, 1 + step.time + rest.time⟩

private theorem bfsLayerM_time_and_verts {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ)
    (frontier : List V) (vis : Array Bool) (nextFront compVerts : List V)
    (compEdges : List (WeightedEdge V W)) :
    let res := bfsLayerM incEdges idx frontier vis nextFront compVerts compEdges
    res.time + compVerts.length + (compVerts.map fun u ↦ (incEdges u).length).sum =
      res.ret.2.2.1.length + (res.ret.2.2.1.map fun u ↦ (incEdges u).length).sum := by
  induction frontier generalizing vis nextFront compVerts compEdges with
  | nil => simp [bfsLayerM]
  | cons u us ih =>
    simp only [bfsLayerM]
    have hstep := bfsVisitNeighborsM_time idx (incEdges u) vis nextFront compEdges
    have hih := ih (bfsVisitNeighborsM idx (incEdges u) vis nextFront compEdges).ret.1
      (bfsVisitNeighborsM idx (incEdges u) vis nextFront compEdges).ret.2.1
      (u :: compVerts)
      (bfsVisitNeighborsM idx (incEdges u) vis nextFront compEdges).ret.2.2
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hih
    omega

private theorem bfsLayerM_spec {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    {idx : V → ℕ} {n : ℕ}
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (frontier : List V) (vis : Array Bool) (nextFront compVerts : List V)
    (compEdges : List (WeightedEdge V W))
    (hsize : vis.size = n)
    (hfront_nodup : frontier.Nodup)
    (hnf_vis : ∀ w ∈ nextFront, getVis vis (idx w) = true)
    (hnf_nodup : nextFront.Nodup)
    (hcv_nodup : compVerts.Nodup)
    (hdisj : ∀ w ∈ frontier, w ∉ compVerts)
    (hce_nodup : compEdges.Nodup)
    (hce_sub : ∀ e ∈ compEdges, e.u ∈ compVerts) :
    let res := ⟪bfsLayerM incEdges idx frontier vis nextFront compVerts compEdges⟫
    let vis' := res.1
    let nf' := res.2.1
    let cv' := res.2.2.1
    let ce' := res.2.2.2
    vis'.size = n ∧
      (∀ x, getVis vis (idx x) = true → getVis vis' (idx x) = true) ∧
      (∀ x, getVis vis' (idx x) = true ↔
        getVis vis (idx x) = true ∨ ∃ u ∈ frontier, G.Adj u x) ∧
      nf'.Nodup ∧
      (∀ w, w ∈ nf' ↔
        w ∈ nextFront ∨ (getVis vis (idx w) = false ∧ ∃ u ∈ frontier, G.Adj u w)) ∧
      (∀ w ∈ nf', getVis vis' (idx w) = true) ∧
      cv'.Nodup ∧
      (∀ w, w ∈ cv' ↔ w ∈ frontier ∨ w ∈ compVerts) ∧
      ce'.Nodup ∧
      (∀ e, e ∈ ce' ↔
        e ∈ compEdges ∨ (e.u ∈ frontier ∧ e ∈ incEdges e.u ∧ e.u < e.v)) ∧
      (∀ e ∈ ce', e.u ∈ cv') := by
  induction frontier generalizing vis nextFront compVerts compEdges with
  | nil =>
    refine ⟨hsize, fun _ h ↦ h, by simp [bfsLayerM], hnf_nodup, by simp [bfsLayerM],
      hnf_vis, hcv_nodup, by simp [bfsLayerM], hce_nodup, by simp [bfsLayerM], hce_sub⟩
  | cons u us ih =>
    rw [List.nodup_cons] at hfront_nodup
    have hu_not_cv : u ∉ compVerts := hdisj u List.mem_cons_self
    have hce_disj : ∀ e ∈ incEdges u, e ∉ compEdges := fun e he hm ↦ by
      have heu := (hinc_valid u e he).1
      exact hu_not_cv (heu ▸ hce_sub e hm)
    have hstep := bfsVisitNeighborsM_spec hidx_lt hidx_inj (incEdges u) vis nextFront compEdges
      hsize hnf_vis hnf_nodup (hinc_nodup u) hce_nodup hce_disj
    set stepRet := ⟪bfsVisitNeighborsM idx (incEdges u) vis nextFront compEdges⟫
    have hcv1_nodup : (u :: compVerts).Nodup := List.nodup_cons.2 ⟨hu_not_cv, hcv_nodup⟩
    have hdisj1 : ∀ w ∈ us, w ∉ u :: compVerts := fun w hw hm ↦ by
      rcases List.mem_cons.1 hm with rfl | hm'
      · exact hfront_nodup.1 hw
      · exact hdisj w (List.mem_cons_of_mem u hw) hm'
    have hce1_sub : ∀ e ∈ stepRet.2.2, e.u ∈ u :: compVerts := fun e he ↦ by
      rcases (hstep.2.2.2.2.2.2.2 e).1 he with h0 | ⟨hinc, _⟩
      · exact List.mem_cons_of_mem u (hce_sub e h0)
      · exact (hinc_valid u e hinc).1 ▸ List.mem_cons_self
    have hrec := ih stepRet.1 stepRet.2.1 (u :: compVerts) stepRet.2.2
      hstep.1 hfront_nodup.2 hstep.2.2.2.2.2.1 hstep.2.2.2.1 hcv1_nodup hdisj1
      hstep.2.2.2.2.2.2.1 hce1_sub
    have hadj_iff : ∀ x, (∃ e ∈ incEdges u, e.v = x) ↔ G.Adj u x := fun x ↦
      ⟨fun ⟨e, he, hv⟩ ↦ hv ▸ (hinc_valid u e he).2, hinc_complete u x⟩
    simp only [bfsLayerM]
    refine ⟨hrec.1, fun x hx ↦ hrec.2.1 x (hstep.2.1 x hx), ?_, hrec.2.2.2.1, ?_,
      hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2.2.1, ?_,
      hrec.2.2.2.2.2.2.2.2.2.2⟩
    · intro x
      rw [hrec.2.2.1, hstep.2.2.1, hadj_iff]
      constructor
      · rintro ((hx | hx) | ⟨w, hw, hadj⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, List.mem_cons_self, hx⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, hadj⟩
      · rintro (hx | ⟨w, hw, hadj⟩)
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.1 hw with rfl | hw'
          · exact Or.inl (Or.inr hadj)
          · exact Or.inr ⟨w, hw', hadj⟩
    · intro w
      rw [hrec.2.2.2.2.1, hstep.2.2.2.2.1]
      constructor
      · rintro ((hw | ⟨e, he, rfl, hvis⟩) | ⟨hvis1, w', hw', hadj⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨hvis, u, List.mem_cons_self, (hinc_valid u e he).2⟩
        · have hvis : getVis vis (idx w) = false := by
            by_contra hnt
            have ht := Bool.eq_true_of_not_eq_false hnt
            have := hstep.2.1 w ht
            rw [hvis1] at this
            exact Bool.false_ne_true this
          exact Or.inr ⟨hvis, w', List.mem_cons_of_mem u hw', hadj⟩
      · rintro (hw | ⟨hvis, w', hw', hadj⟩)
        · exact Or.inl (Or.inl hw)
        · rcases List.mem_cons.1 hw' with heq | hw''
          · rw [heq] at hadj
            obtain ⟨e, he, hv⟩ := hinc_complete u w hadj
            exact Or.inl (Or.inr ⟨e, he, hv, hvis⟩)
          · by_cases hvis1 : getVis stepRet.1 (idx w) = true
            · obtain h0 | ⟨e, he, rfl⟩ := (hstep.2.2.1 w).1 hvis1
              · rw [hvis] at h0; exact absurd h0 (by decide)
              · exact Or.inl (Or.inr ⟨e, he, rfl, hvis⟩)
            · exact Or.inr ⟨Bool.eq_false_iff.2 hvis1, w', hw'', hadj⟩
    · intro w
      rw [hrec.2.2.2.2.2.2.2.1]
      simp only [List.mem_cons]
      tauto
    · intro e
      rw [hrec.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2]
      simp only [List.mem_cons]
      constructor
      · rintro ((h0 | ⟨he, hlt⟩) | ⟨hu, he, hlt⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl (hinc_valid u e he).1, (hinc_valid u e he).1 ▸ he, hlt⟩
        · exact Or.inr ⟨Or.inr hu, he, hlt⟩
      · rintro (h0 | ⟨rfl | hu, he, hlt⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨he, hlt⟩)
        · exact Or.inr ⟨hu, he, hlt⟩

/-- Expands a single connected component layer-by-layer via BFS (`main.tex:388, 668`). -/
def bfsExpandM {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ) :
    ℕ → List V → Array Bool → List V → List (WeightedEdge V W) →
    TimeM ℕ (Array Bool × List V × List (WeightedEdge V W))
  | 0, _, vis, compVerts, compEdges => ⟨(vis, compVerts, compEdges), 0⟩
  | _ + 1, [], vis, compVerts, compEdges => ⟨(vis, compVerts, compEdges), 0⟩
  | fuel + 1, frontier, vis, compVerts, compEdges =>
      let layer := bfsLayerM incEdges idx frontier vis [] compVerts compEdges
      let res := layer.ret
      if res.2.1.isEmpty then
        ⟨(res.1, res.2.2.1, res.2.2.2), layer.time⟩
      else
        let rest := bfsExpandM incEdges idx fuel res.2.1 res.1 res.2.2.1 res.2.2.2
        ⟨rest.ret, layer.time + rest.time⟩

private theorem bfsExpandM_time_and_verts {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ)
    (fuel : ℕ) (frontier : List V) (vis : Array Bool) (compVerts : List V)
    (compEdges : List (WeightedEdge V W)) :
    let res := bfsExpandM incEdges idx fuel frontier vis compVerts compEdges
    res.time + compVerts.length + (compVerts.map fun u ↦ (incEdges u).length).sum =
      res.ret.2.1.length + (res.ret.2.1.map fun u ↦ (incEdges u).length).sum := by
  induction fuel generalizing frontier vis compVerts compEdges with
  | zero => simp [bfsExpandM]
  | succ fuel ih =>
    cases frontier with
    | nil => simp [bfsExpandM]
    | cons u us =>
      simp only [bfsExpandM]
      have hl := bfsLayerM_time_and_verts incEdges idx (u :: us) vis [] compVerts compEdges
      set layer := bfsLayerM incEdges idx (u :: us) vis [] compVerts compEdges
      split_ifs
      · exact hl
      · have hih := ih layer.ret.2.1 layer.ret.1 layer.ret.2.2.1 layer.ret.2.2.2
        dsimp only at hl hih ⊢
        omega

private theorem bfsExpandM_spec {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    {idx : V → ℕ} {n : ℕ} (verts : List V)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (prevVis : V → Bool)
    (c : G.ConnectedComponent)
    (hc_unvis : ∀ v ∈ c.supp, prevVis v = false) :
    ∀ (fuel : ℕ) (frontier : List V) (vis : Array Bool) (compVerts : List V)
      (compEdges : List (WeightedEdge V W)),
      vis.size = n →
      1 + unvisitedCount verts idx vis ≤ fuel →
      frontier ≠ [] →
      frontier.Nodup →
      compVerts.Nodup →
      (∀ w ∈ frontier, w ∉ compVerts) →
      (∀ w ∈ frontier, w ∈ c.supp) →
      (∀ w ∈ compVerts, w ∈ c.supp) →
      (∀ w, getVis vis (idx w) = true ↔ prevVis w = true ∨ w ∈ frontier ∨ w ∈ compVerts) →
      (∀ w ∈ compVerts, ∀ y, G.Adj w y → getVis vis (idx y) = true) →
      compEdges.Nodup →
      (∀ e ∈ compEdges, e.u ∈ compVerts) →
      (∀ e, e ∈ compEdges ↔ e.u ∈ compVerts ∧ e ∈ incEdges e.u ∧ e.u < e.v) →
      let res := ⟪bfsExpandM incEdges idx fuel frontier vis compVerts compEdges⟫
      let vis' := res.1
      let cv' := res.2.1
      let ce' := res.2.2
      vis'.size = n ∧
        (∀ w, getVis vis' (idx w) = true ↔ prevVis w = true ∨ w ∈ c.supp) ∧
        cv'.Nodup ∧
        (∀ w, w ∈ cv' ↔ w ∈ c.supp) ∧
        ce'.Nodup ∧
        (∀ e, e ∈ ce' ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro frontier vis compVerts compEdges hsize hfuel hne hfront_nd hcv_nd hdisj hfront_c
      hcv_c hvis_iff hcv_closed hce_nd hce_sub hce_iff
    cases frontier with
    | nil => exact absurd rfl hne
    | cons u us =>
      have hfront_vis : ∀ w ∈ u :: us, getVis vis (idx w) = true := fun w hw ↦
        (hvis_iff w).2 (Or.inr (Or.inl hw))
      have hlayer := bfsLayerM_spec hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
        (u :: us) vis [] compVerts compEdges hsize hfront_nd (fun _ h ↦ by simp at h)
        List.nodup_nil hcv_nd hdisj hce_nd hce_sub
      set layerRet := ⟪bfsLayerM incEdges idx (u :: us) vis [] compVerts compEdges⟫
      have hnf_c : ∀ w ∈ layerRet.2.1, w ∈ c.supp := by
        intro w hw
        obtain hnil | ⟨_, x, hx, hadj⟩ := (hlayer.2.2.2.2.1 w).1 hw
        · simp at hnil
        · have hx_c : x ∈ c := hfront_c x hx
          have heq : G.connectedComponentMk w = c := by
            rw [← hx_c]; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
          exact heq
      have hcv1_c : ∀ w ∈ layerRet.2.2.1, w ∈ c.supp := by
        intro w hw
        rcases (hlayer.2.2.2.2.2.2.2.1 w).1 hw with hf | hc
        · exact hfront_c w hf
        · exact hcv_c w hc
      have hvis1_iff : ∀ w, getVis layerRet.1 (idx w) = true ↔
          prevVis w = true ∨ w ∈ layerRet.2.1 ∨ w ∈ layerRet.2.2.1 := by
        intro w
        constructor
        · intro hw
          rcases (hlayer.2.2.1 w).1 hw with h0 | ⟨x, hx, hadj⟩
          · rcases (hvis_iff w).1 h0 with hp | hf | hc
            · exact Or.inl hp
            · exact Or.inr (Or.inr ((hlayer.2.2.2.2.2.2.2.1 w).2 (Or.inl hf)))
            · exact Or.inr (Or.inr ((hlayer.2.2.2.2.2.2.2.1 w).2 (Or.inr hc)))
          · by_cases hvis0 : getVis vis (idx w) = true
            · rcases (hvis_iff w).1 hvis0 with hp | hf | hc
              · exact Or.inl hp
              · exact Or.inr (Or.inr ((hlayer.2.2.2.2.2.2.2.1 w).2 (Or.inl hf)))
              · exact Or.inr (Or.inr ((hlayer.2.2.2.2.2.2.2.1 w).2 (Or.inr hc)))
            · exact Or.inr (Or.inl ((hlayer.2.2.2.2.1 w).2 (Or.inr ⟨Bool.eq_false_iff.2 hvis0,
                x, hx, hadj⟩)))
        · rintro (hp | hnf | hcv1)
          · exact hlayer.2.1 w ((hvis_iff w).2 (Or.inl hp))
          · exact hlayer.2.2.2.2.2.1 w hnf
          · rcases (hlayer.2.2.2.2.2.2.2.1 w).1 hcv1 with hf | hc
            · exact hlayer.2.1 w ((hvis_iff w).2 (Or.inr (Or.inl hf)))
            · exact hlayer.2.1 w ((hvis_iff w).2 (Or.inr (Or.inr hc)))
      have hcv1_closed : ∀ w ∈ layerRet.2.2.1, ∀ y,
          G.Adj w y → getVis layerRet.1 (idx y) = true := by
        intro w hw y hadj
        rcases (hlayer.2.2.2.2.2.2.2.1 w).1 hw with hf | hc
        · exact (hlayer.2.2.1 y).2 (Or.inr ⟨w, hf, hadj⟩)
        · exact hlayer.2.1 y (hcv_closed w hc y hadj)
      have hce1_iff : ∀ e, e ∈ layerRet.2.2.2 ↔
          e.u ∈ layerRet.2.2.1 ∧ e ∈ incEdges e.u ∧ e.u < e.v := by
        intro e
        rw [hlayer.2.2.2.2.2.2.2.2.2.1, hce_iff, hlayer.2.2.2.2.2.2.2.1]
        tauto
      simp only [bfsExpandM]
      by_cases hemp : layerRet.2.1.isEmpty = true
      · have hemp' := hemp
        dsimp only [layerRet] at hemp'
        simp only [hemp', ↓reduceIte]
        have hnf_nil : layerRet.2.1 = [] := List.isEmpty_iff.1 hemp
        have hc_sub_cv1 : ∀ w, w ∈ c.supp → w ∈ layerRet.2.2.1 := by
          intro w hw
          have hmem_seed : ∃ s ∈ layerRet.2.2.1, s ∈ c.supp :=
            ⟨u, (hlayer.2.2.2.2.2.2.2.1 u).2 (Or.inl List.mem_cons_self),
              hfront_c u List.mem_cons_self⟩
          obtain ⟨s, hs_cv1, hs_c⟩ := hmem_seed
          have hreach_sw : G.Reachable s w := by
            have h1 : s ∈ c := hs_c
            have h2 : w ∈ c := hw
            exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
          obtain ⟨p⟩ := hreach_sw
          induction p with
          | nil => exact hs_cv1
          | @cons a b d hadj _ ihp =>
            refine ihp hw ?_ ?_
            · have ha_vis : getVis layerRet.1 (idx b) = true := hcv1_closed a hs_cv1 b hadj
              rcases (hvis1_iff b).1 ha_vis with hp | hnf | hcv1'
              · have ha_c : a ∈ c := hs_c
                have hb_c : b ∈ c.supp := by
                  have : G.connectedComponentMk b = c := by
                    rw [← ha_c]; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
                  exact this
                exact absurd hp (by rw [hc_unvis b hb_c]; decide)
              · rw [hnf_nil] at hnf
                exact False.elim (List.not_mem_nil hnf)
              · exact hcv1'
            · have ha_c : a ∈ c := hs_c
              have : G.connectedComponentMk b = c := by
                rw [← ha_c]; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
              exact this
        have hcv1_iff : ∀ w, w ∈ layerRet.2.2.1 ↔ w ∈ c.supp := fun w ↦
          ⟨hcv1_c w, hc_sub_cv1 w⟩
        refine ⟨hlayer.1, fun w ↦ ?_, hlayer.2.2.2.2.2.2.1, hcv1_iff, hlayer.2.2.2.2.2.2.2.2.1, ?_⟩
        · rw [hvis1_iff, hnf_nil]
          simp only [List.not_mem_nil, false_or, hcv1_iff]
        · intro e
          rw [hce1_iff]
          simp only [hcv1_iff]
      · rw [ite_eq_right (fun hc ↦ absurd hc hemp)]
        have hnf_ne : layerRet.2.1 ≠ [] := fun h ↦ hemp (by simp [h])
        have hdisj1 : ∀ w ∈ layerRet.2.1, w ∉ layerRet.2.2.1 := by
          intro w hw hm
          obtain hnil | ⟨hvis0, _⟩ := (hlayer.2.2.2.2.1 w).1 hw
          · simp at hnil
          · rcases (hlayer.2.2.2.2.2.2.2.1 w).1 hm with hf | hc
            · rw [hfront_vis w hf] at hvis0; exact Bool.noConfusion hvis0
            · have := (hvis_iff w).2 (Or.inr (Or.inr hc))
              rw [this] at hvis0; exact Bool.noConfusion hvis0
        have hfuel1 : 1 + unvisitedCount verts idx layerRet.1 ≤ fuel := by
          cases hnf : layerRet.2.1 with
          | nil => exact absurd hnf hnf_ne
          | cons w0 ws0 =>
            have hw0_mem : w0 ∈ layerRet.2.1 := by rw [hnf]; exact List.mem_cons_self
            obtain hnil | ⟨hvis0, _⟩ := (hlayer.2.2.2.2.1 w0).1 hw0_mem
            · simp at hnil
            · have hvis1 : getVis layerRet.1 (idx w0) = true := hlayer.2.2.2.2.2.1 w0 hw0_mem
              have hlt := unvisitedCount_lt verts idx hlayer.2.1 (hverts_univ w0) hvis0 hvis1
              omega
        exact ih layerRet.2.1 layerRet.1 layerRet.2.2.1 layerRet.2.2.2
          hlayer.1 hfuel1 hnf_ne hlayer.2.2.2.1 hlayer.2.2.2.2.2.2.1 hdisj1 hnf_c hcv1_c
          hvis1_iff hcv1_closed hlayer.2.2.2.2.2.2.2.2.1 hlayer.2.2.2.2.2.2.2.2.2.2 hce1_iff

/-- Outer BFS loop over `verts`, starting a new BFS expansion from each unvisited vertex
(`main.tex:388, 668`). -/
def bfsComponentsGoM {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ) (fuel : ℕ) :
    List V → Array Bool → List (BFSComponent V W) →
    TimeM ℕ (Array Bool × List (BFSComponent V W))
  | [], vis, acc => ⟨(vis, acc), 0⟩
  | r :: rs, vis, acc =>
      if getVis vis (idx r) then
        let rest := bfsComponentsGoM incEdges idx fuel rs vis acc
        ⟨rest.ret, 1 + rest.time⟩
      else
        let vis0 := setVis vis (idx r)
        let compRes := bfsExpandM incEdges idx fuel [r] vis0 [] []
        let comp : BFSComponent V W := ⟨r, compRes.ret.2.1, compRes.ret.2.2⟩
        let rest := bfsComponentsGoM incEdges idx fuel rs compRes.ret.1 (comp :: acc)
        ⟨rest.ret, 1 + compRes.time + rest.time⟩

/-- **Genuine BFS connected-component decomposition (`main.tex:388, 668`)** in `TimeM ℕ`. -/
def bfsComponentsM {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ) (n : ℕ) (verts : List V) :
    TimeM ℕ (List (BFSComponent V W)) :=
  let res := bfsComponentsGoM incEdges idx verts.length verts (Array.replicate n false) []
  ⟨res.ret.2.reverse, res.time⟩

private theorem bfsComponentsGoM_time {V W : Type*} [LinearOrder V]
    (incEdges : V → List (WeightedEdge V W)) (idx : V → ℕ) (fuel : ℕ)
    (rs : List V) (vis : Array Bool) (acc : List (BFSComponent V W)) :
    let res := bfsComponentsGoM incEdges idx fuel rs vis acc
    ∃ newComps : List (BFSComponent V W),
      res.ret.2 = newComps.reverse ++ acc ∧
      res.time ≤ rs.length +
        (newComps.map fun cp ↦
          cp.verts.length + (cp.verts.map fun u ↦ (incEdges u).length).sum).sum := by
  induction rs generalizing vis acc with
  | nil => exact ⟨[], by simp [bfsComponentsGoM]⟩
  | cons r rs ih =>
    simp only [bfsComponentsGoM]
    split_ifs
    · obtain ⟨nc, heq, ht⟩ := ih vis acc
      refine ⟨nc, heq, ?_⟩
      simp only [List.length_cons]
      omega
    · let vis0 := setVis vis (idx r)
      let compRes := bfsExpandM incEdges idx fuel [r] vis0 [] []
      let comp : BFSComponent V W := ⟨r, compRes.ret.2.1, compRes.ret.2.2⟩
      have hexp := bfsExpandM_time_and_verts incEdges idx fuel [r] vis0 [] []
      simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero] at hexp
      obtain ⟨nc, heq, ht⟩ := ih compRes.ret.1 (comp :: acc)
      refine ⟨comp :: nc, ?_, ?_⟩
      · rw [heq]
        simp
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        dsimp only [vis0, compRes, comp] at hexp ht ⊢
        omega

private theorem bfsComponentsGoM_spec {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    {idx : V → ℕ} {n : ℕ} (verts : List V)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (rs : List V) (vis : Array Bool) (acc : List (BFSComponent V W))
    (hvis_size : vis.size = n)
    (hvis_closed : ∀ x y, getVis vis (idx x) = true → G.Adj x y → getVis vis (idx y) = true)
    (hacc_nodup : (acc.map fun cp ↦ G.connectedComponentMk cp.seed).Nodup)
    (hacc_vis : ∀ cp ∈ acc, ∀ v ∈ cp.verts, getVis vis (idx v) = true)
    (hvis_acc : ∀ v, getVis vis (idx v) = true →
      ∃ cp ∈ acc, G.connectedComponentMk v = G.connectedComponentMk cp.seed)
    (hacc_spec : ∀ cp ∈ acc,
      let c := G.connectedComponentMk cp.seed
      cp.verts ≠ [] ∧ cp.verts.Nodup ∧ (∀ v, v ∈ cp.verts ↔ v ∈ c.supp) ∧
        cp.edges.Nodup ∧
        (∀ e, e ∈ cp.edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v)) :
    let res := ⟪bfsComponentsGoM incEdges idx verts.length rs vis acc⟫
    res.1.size = n ∧
      (∀ r ∈ rs, getVis res.1 (idx r) = true) ∧
      (∀ v, getVis vis (idx v) = true → getVis res.1 (idx v) = true) ∧
      (res.2.map fun cp ↦ G.connectedComponentMk cp.seed).Nodup ∧
      (∀ v, getVis res.1 (idx v) = true →
        ∃ cp ∈ res.2, G.connectedComponentMk v = G.connectedComponentMk cp.seed) ∧
      (∀ cp ∈ res.2,
        let c := G.connectedComponentMk cp.seed
        cp.verts ≠ [] ∧ cp.verts.Nodup ∧ (∀ v, v ∈ cp.verts ↔ v ∈ c.supp) ∧
          cp.edges.Nodup ∧
          (∀ e, e ∈ cp.edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v)) := by
  induction rs generalizing vis acc with
  | nil =>
    refine ⟨hvis_size, fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ h,
      hacc_nodup, hvis_acc, hacc_spec⟩
  | cons r rs ih =>
    simp only [bfsComponentsGoM]
    by_cases hr : getVis vis (idx r) = true
    · simp only [hr, ↓reduceIte]
      have hrec := ih vis acc hvis_size hvis_closed hacc_nodup hacc_vis hvis_acc hacc_spec
      refine ⟨hrec.1, fun x hx ↦ ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hrec.2.2.1 x hr
      · exact hrec.2.1 x hx'
    · have hrf : getVis vis (idx r) = false := Bool.eq_false_iff.2 hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      let prevVis : V → Bool := fun v ↦ getVis vis (idx v)
      let c := G.connectedComponentMk r
      have hc_unvis : ∀ v ∈ c.supp, prevVis v = false := by
        intro v hv
        by_contra hnt
        have hvt := Bool.eq_true_of_not_eq_false hnt
        have hreach : G.Reachable v r := by
          have hv' : v ∈ c := hv
          exact SimpleGraph.ConnectedComponent.exact hv'
        obtain ⟨p⟩ := hreach
        have hstay : ∀ {a b : V} (q : G.Walk a b), prevVis a = true → prevVis b = true := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a x b hadj _ ihq => intro ha; exact ihq (hvis_closed a x ha hadj)
        have hrt := hstay p hvt
        dsimp only [prevVis] at hrt
        rw [hrf] at hrt
        exact Bool.false_ne_true hrt
      let vis0 := setVis vis (idx r)
      have hvis0_size : vis0.size = n := by rw [setVis_size, hvis_size]
      have hmono0 : ∀ x, getVis vis (idx x) = true → getVis vis0 (idx x) = true :=
        fun _ hx ↦ getVis_setVis_of_true hx
      have hr_lt : idx r < vis.size := by rw [hvis_size]; exact hidx_lt r
      have hr_vis0 : getVis vis0 (idx r) = true := getVis_setVis_self hr_lt
      have hfuel : 1 + unvisitedCount verts idx vis0 ≤ verts.length := by
        have hlt := unvisitedCount_lt verts idx hmono0 (hverts_univ r) hrf hr_vis0
        have hle := unvisitedCount_le_length verts idx vis
        omega
      have hvis0_iff : ∀ w,
          getVis vis0 (idx w) = true ↔ prevVis w = true ∨ w ∈ [r] ∨ w ∈ ([] : List V) := by
        intro w
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hw
          by_cases heq : idx r = idx w
          · exact Or.inr (hidx_inj r w heq).symm
          · dsimp only [vis0] at hw
            rw [getVis_setVis_ne heq] at hw
            exact Or.inl hw
        · rintro (hp | rfl)
          · exact hmono0 w hp
          · exact hr_vis0
      have hexp := bfsExpandM_spec verts hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup
        hinc_complete prevVis c hc_unvis verts.length [r] vis0 [] []
        hvis0_size hfuel (List.cons_ne_nil r []) (List.nodup_singleton r) List.nodup_nil
        (fun _ _ ↦ List.not_mem_nil)
        (fun w hw ↦ by simp only [List.mem_singleton] at hw; subst hw; rfl)
        (fun _ h ↦ by simp at h) hvis0_iff (fun _ h ↦ by simp at h)
        List.nodup_nil (fun _ h ↦ by simp at h) (fun _ ↦ by simp)
      set compRes := ⟪bfsExpandM incEdges idx verts.length [r] vis0 [] []⟫
      set comp : BFSComponent V W := ⟨r, compRes.2.1, compRes.2.2⟩
      have hvis1_closed : ∀ x y, getVis compRes.1 (idx x) = true → G.Adj x y →
          getVis compRes.1 (idx y) = true := by
        intro x y hx hadj
        rw [hexp.2.1] at hx ⊢
        rcases hx with hp | hc_x
        · exact Or.inl (hvis_closed x y hp hadj)
        · right
          have hx' : x ∈ c := hc_x
          have heq : G.connectedComponentMk y = c := by
            rw [← hx']; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
          exact heq
      have hacc1_nodup : ((comp :: acc).map fun cp ↦ G.connectedComponentMk cp.seed).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm ↦ ?_, hacc_nodup⟩
        rw [List.mem_map] at hm
        obtain ⟨cp, hcp, heq⟩ := hm
        have hmem_v : cp.seed ∈ cp.verts := by
          have := (hacc_spec cp hcp).2.2.1 cp.seed
          exact this.2 rfl
        have hvis_cp : getVis vis (idx cp.seed) = true := hacc_vis cp hcp cp.seed hmem_v
        have hc_eq : cp.seed ∈ c.supp := by
          change G.connectedComponentMk cp.seed = G.connectedComponentMk r
          exact heq
        exact Bool.false_ne_true (by rw [← hc_unvis cp.seed hc_eq]; exact hvis_cp)
      have hacc1_vis : ∀ cp' ∈ comp :: acc, ∀ v ∈ cp'.verts,
          getVis compRes.1 (idx v) = true := by
        intro cp' hcp' v hv
        rw [hexp.2.1]
        rcases List.mem_cons.1 hcp' with rfl | hcp0
        · exact Or.inr ((hexp.2.2.2.1 v).1 hv)
        · exact Or.inl (hacc_vis cp' hcp0 v hv)
      have hvis1_acc : ∀ v, getVis compRes.1 (idx v) = true →
          ∃ cp' ∈ comp :: acc, G.connectedComponentMk v = G.connectedComponentMk cp'.seed := by
        intro v hv
        rcases (hexp.2.1 v).1 hv with hp | hc_v
        · obtain ⟨cp', hcp', heq⟩ := hvis_acc v hp
          exact ⟨cp', List.mem_cons_of_mem comp hcp', heq⟩
        · exact ⟨comp, List.mem_cons_self, hc_v⟩
      have hacc1_spec : ∀ cp' ∈ comp :: acc,
          let c' := G.connectedComponentMk cp'.seed
          cp'.verts ≠ [] ∧ cp'.verts.Nodup ∧ (∀ v, v ∈ cp'.verts ↔ v ∈ c'.supp) ∧
            cp'.edges.Nodup ∧
            (∀ e, e ∈ cp'.edges ↔ e.u ∈ c'.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v) := by
        intro cp' hcp'
        rcases List.mem_cons.1 hcp' with rfl | hcp0
        · refine ⟨fun hnil ↦ ?_, hexp.2.2.1, hexp.2.2.2.1, hexp.2.2.2.2.1, hexp.2.2.2.2.2⟩
          have hr_in : r ∈ compRes.2.1 := (hexp.2.2.2.1 r).2 rfl
          change compRes.2.1 = [] at hnil
          rw [hnil] at hr_in
          simp at hr_in
        · exact hacc_spec cp' hcp0
      have hrec := ih compRes.1 (comp :: acc) hexp.1 hvis1_closed hacc1_nodup hacc1_vis
        hvis1_acc hacc1_spec
      refine ⟨hrec.1, fun x hx ↦ ?_, fun v hv ↦ hrec.2.2.1 v ((hexp.2.1 v).2 (Or.inl hv)),
        hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hrec.2.2.1 x ((hexp.2.1 x).2 (Or.inr rfl))
      · exact hrec.2.1 x hx'

/-- Full correctness and connected-component partition specification of `bfsComponentsM`. -/
theorem bfsComponentsM_spec {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    {idx : V → ℕ} {n : ℕ} (verts : List V)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v) :
    let cps := ⟪bfsComponentsM incEdges idx n verts⟫
    (cps.map fun cp ↦ G.connectedComponentMk cp.seed).Nodup ∧
      (∀ v : V, ∃ cp ∈ cps, G.connectedComponentMk v = G.connectedComponentMk cp.seed) ∧
      (∀ cp ∈ cps,
        let c := G.connectedComponentMk cp.seed
        cp.verts ≠ [] ∧ cp.verts.Nodup ∧ (∀ v, v ∈ cp.verts ↔ v ∈ c.supp) ∧
          cp.edges.Nodup ∧
          (∀ e, e ∈ cp.edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v)) := by
  have hspec := bfsComponentsGoM_spec (W := W) (G := G) (incEdges := incEdges) verts
    hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
    verts (Array.replicate n false) [] (Array.size_replicate)
    (fun _ _ h ↦ by simp [getVis_replicate_false] at h) List.nodup_nil
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp [getVis_replicate_false] at h)
    (fun _ h ↦ by simp at h)
  dsimp only [bfsComponentsM]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_reverse, List.nodup_reverse]
    exact hspec.2.2.2.1
  · intro v
    obtain ⟨cp, hcp, heq⟩ := hspec.2.2.2.2.1 v (hspec.2.1 v (hverts_univ v))
    exact ⟨cp, List.mem_reverse.2 hcp, heq⟩
  · intro cp hcp
    exact hspec.2.2.2.2.2 cp (List.mem_reverse.1 hcp)

/-- Exact BFS runtime bound (`main.tex:668`): `bfsComponentsM` terminates in at most
`2 * |V| + 2 * |E|` ticks. -/
theorem bfsComponentsM_time_le {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} [Finite V]
    {incEdges : V → List (WeightedEdge V W)}
    {idx : V → ℕ} {n : ℕ} (verts : List V)
    (hverts_nodup : verts.Nodup) (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n) (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v) :
    (bfsComponentsM incEdges idx n verts).time ≤ 2 * Nat.card V + 2 * G.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hspec := bfsComponentsGoM_spec (W := W) (G := G) (incEdges := incEdges) verts
    hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
    verts (Array.replicate n false) [] (Array.size_replicate)
    (fun _ _ h ↦ by simp [getVis_replicate_false] at h) List.nodup_nil
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp [getVis_replicate_false] at h)
    (fun _ h ↦ by simp at h)
  have htime := bfsComponentsGoM_time incEdges idx verts.length verts (Array.replicate n false) []
  obtain ⟨nc, heq, ht⟩ := htime
  have hnc_nodup : (nc.map fun cp ↦ G.connectedComponentMk cp.seed).Nodup := by
    have hnd := hspec.2.2.2.1
    rw [heq, List.append_nil, List.map_reverse, List.nodup_reverse] at hnd
    exact hnd
  have hnc_spec : ∀ cp ∈ nc,
      let c := G.connectedComponentMk cp.seed
      cp.verts ≠ [] ∧ cp.verts.Nodup ∧ (∀ v, v ∈ cp.verts ↔ v ∈ c.supp) := by
    intro cp hcp
    have hmem : cp ∈ ⟪bfsComponentsGoM incEdges idx verts.length verts
        (Array.replicate n false) []⟫.2 := by
      rw [heq, List.append_nil, List.mem_reverse]; exact hcp
    have hs := hspec.2.2.2.2.2 cp hmem
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hdeg_eq : ∀ u : V, (incEdges u).length = G.degree u := fun u ↦ by
    have hset : ((incEdges u).map WeightedEdge.v).toFinset = G.neighborFinset u := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨e, he, hv⟩ ↦ hv ▸ (hinc_valid u e he).2, hinc_complete u v⟩
    rw [← List.length_map (f := WeightedEdge.v), ← List.toFinset_card_of_nodup (hinc_nodup u),
      hset, SimpleGraph.degree]
  have hsum_V : (nc.map fun cp ↦ cp.verts.length).sum ≤ Nat.card V := by
    have hcomp_card : ∀ cp ∈ nc,
        cp.verts.length = (G.connectedComponentMk cp.seed).supp.ncard := by
      intro cp hcp
      have hs := hnc_spec cp hcp
      rw [← List.toFinset_card_of_nodup hs.2.1, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [hs.2.2 v]
    calc
      (nc.map fun cp ↦ cp.verts.length).sum
        = (nc.map fun cp ↦ (G.connectedComponentMk cp.seed).supp.ncard).sum := by
            congr 1; exact List.map_congr_left hcomp_card
      _ = ((nc.map fun cp ↦ G.connectedComponentMk cp.seed).map
            fun c : G.ConnectedComponent ↦ c.supp.ncard).sum := by
            rw [List.map_map]; rfl
      _ = ∑ c ∈ (nc.map fun cp ↦ G.connectedComponentMk cp.seed).toFinset, c.supp.ncard :=
            list_sum_map_eq_finset_sum_nat _ hnc_nodup
      _ ≤ ∑ c : G.ConnectedComponent, c.supp.ncard :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = Nat.card V := SimpleGraph.sum_connectedComponent_ncard_supp G
  have hsum_E : (nc.map fun cp ↦ (cp.verts.map fun u ↦ (incEdges u).length).sum).sum ≤
      2 * G.edgeSet.ncard := by
    have hcomp_deg : ∀ cp ∈ nc, (cp.verts.map fun u ↦ (incEdges u).length).sum =
        ∑ u ∈ (G.connectedComponentMk cp.seed).supp.toFinset, G.degree u := by
      intro cp hcp
      have hs := hnc_spec cp hcp
      rw [list_sum_map_eq_finset_sum_nat _ hs.2.1]
      refine Finset.sum_congr (by ext v; simp [hs.2.2 v]) fun u _ ↦ hdeg_eq u
    have hsplit_V : ∑ c : G.ConnectedComponent, ∑ u ∈ c.supp.toFinset, G.degree u =
        ∑ u : V, G.degree u := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset V) G.connectedComponentMk
        (fun u ↦ G.degree u)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr
        (by ext u; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]) fun _ _ ↦ rfl
    calc
      (nc.map fun cp ↦ (cp.verts.map fun u ↦ (incEdges u).length).sum).sum
        = (nc.map fun cp ↦
            ∑ u ∈ (G.connectedComponentMk cp.seed).supp.toFinset, G.degree u).sum := by
            congr 1; exact List.map_congr_left hcomp_deg
      _ = ((nc.map fun cp ↦ G.connectedComponentMk cp.seed).map
            fun c : G.ConnectedComponent ↦ ∑ u ∈ c.supp.toFinset, G.degree u).sum := by
            rw [List.map_map]; rfl
      _ = ∑ c ∈ (nc.map fun cp ↦ G.connectedComponentMk cp.seed).toFinset,
            ∑ u ∈ c.supp.toFinset, G.degree u :=
            list_sum_map_eq_finset_sum_nat _ hnc_nodup
      _ ≤ ∑ c : G.ConnectedComponent, ∑ u ∈ c.supp.toFinset, G.degree u :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ u : V, G.degree u := hsplit_V
      _ = 2 * G.edgeSet.ncard := by
            rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset]
            congr 2
            ext e
            simp
  have hverts_card : verts.length = Nat.card V := by
    rw [← List.toFinset_card_of_nodup hverts_nodup]
    have : verts.toFinset = Finset.univ := by ext v; simp [hverts_univ v]
    rw [this, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum_split : ∀ (l : List (BFSComponent V W)), (l.map fun cp ↦ cp.verts.length +
      (cp.verts.map fun u ↦ (incEdges u).length).sum).sum =
      (l.map fun cp ↦ cp.verts.length).sum +
      (l.map fun cp ↦ (cp.verts.map fun u ↦ (incEdges u).length).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  simp only [bfsComponentsM]
  rw [hsum_split nc] at ht
  omega

/-- Each BFS component collects exactly one directed representative `e.u < e.v` per undirected
edge in the induced component graph `c.toSimpleGraph`. -/
theorem bfsComponent_edges_length {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (c : G.ConnectedComponent) (edges : List (WeightedEdge V W))
    (hedges_nd : edges.Nodup)
    (hedges_iff : ∀ e, e ∈ edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v) :
    edges.length = c.toSimpleGraph.edgeSet.ncard := by
  classical
  have he_uniq : ∀ (l : List (WeightedEdge V W)), (l.map WeightedEdge.v).Nodup →
      ∀ {e₁ e₂ : WeightedEdge V W}, e₁ ∈ l → e₂ ∈ l → e₁.v = e₂.v → e₁ = e₂ := by
    intro l hl
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      intro e₁ e₂ h₁ h₂ heq
      rcases List.mem_cons.1 h₁ with rfl | h₁' <;> rcases List.mem_cons.1 h₂ with rfl | h₂'
      · rfl
      · exact absurd (heq ▸ List.mem_map.2 ⟨e₂, h₂', rfl⟩) hl.1
      · exact absurd (heq.symm ▸ List.mem_map.2 ⟨e₁, h₁', rfl⟩) hl.1
      · exact ih hl.2 h₁' h₂' heq
  have hinj_on : Set.InjOn (fun e : WeightedEdge V W ↦ s(e.u, e.v))
      (edges.toFinset : Set (WeightedEdge V W)) := by
    intro e₁ h₁ e₂ h₂ heq
    have hm₁ := (hedges_iff e₁).1 (List.mem_toFinset.1 h₁)
    have hm₂ := (hedges_iff e₂).1 (List.mem_toFinset.1 h₂)
    rcases Sym2.eq_iff.1 heq with ⟨hu, hv⟩ | ⟨h12, h21⟩
    · exact he_uniq (incEdges e₁.u) (hinc_nodup e₁.u) hm₁.2.1 (hu ▸ hm₂.2.1) hv
    · exact absurd (h12 ▸ h21 ▸ hm₁.2.2) (lt_asymm hm₂.2.2)
  have himg_eq : ((edges.toFinset.image fun e : WeightedEdge V W ↦ s(e.u, e.v) :
      Finset (Sym2 V)) : Set (Sym2 V)) =
      Sym2.map (Subtype.val : c.supp → V) '' c.toSimpleGraph.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_coe, Finset.mem_image, List.mem_toFinset, Set.mem_image]
      constructor
      · rintro ⟨e, he, heq⟩
        have hm := (hedges_iff e).1 he
        have hadj : G.Adj e.u e.v := (hinc_valid e.u e hm.2.1).2
        have hv_c : e.v ∈ c.supp := by
          have hx : e.u ∈ c := hm.1
          have : G.connectedComponentMk e.v = c := by
            rw [← hx]; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
          exact this
        refine ⟨s(⟨e.u, hm.1⟩, ⟨e.v, hv_c⟩), hadj, ?_⟩
        exact heq
      · rintro ⟨s', hs', heq⟩
        induction s' using Sym2.ind with
        | _ a b =>
          change s(a.1, b.1) = s(x, y) at heq
          have hadj : G.Adj a.1 b.1 := hs'
          have hne : a.1 ≠ b.1 := hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨e, he, hv⟩ := hinc_complete a.1 b.1 hadj
            have heu := (hinc_valid a.1 e he).1
            have he_in : e ∈ edges := (hedges_iff e).2 ⟨heu ▸ a.2, heu ▸ he, heu ▸ hv ▸ hlt⟩
            refine ⟨e, he_in, ?_⟩
            rw [heu, hv]; exact heq
          · obtain ⟨e, he, hv⟩ := hinc_complete b.1 a.1 hadj.symm
            have heu := (hinc_valid b.1 e he).1
            have he_in : e ∈ edges := (hedges_iff e).2 ⟨heu ▸ b.2, heu ▸ he, heu ▸ hv ▸ hlt⟩
            refine ⟨e, he_in, ?_⟩
            rw [heu, hv, Sym2.eq_swap]; exact heq
  have hinj_map : Function.Injective (Sym2.map (Subtype.val : c.supp → V)) :=
    Sym2.map.injective Subtype.val_injective
  calc
    edges.length = edges.toFinset.card := (List.toFinset_card_of_nodup hedges_nd).symm
    _ = (edges.toFinset.image fun e : WeightedEdge V W ↦ s(e.u, e.v)).card :=
        (Finset.card_image_of_injOn hinj_on).symm
    _ = ((edges.toFinset.image fun e : WeightedEdge V W ↦ s(e.u, e.v) :
          Finset (Sym2 V)) : Set (Sym2 V)).ncard := (Set.ncard_coe_finset _).symm
    _ = (Sym2.map (Subtype.val : c.supp → V) '' c.toSimpleGraph.edgeSet).ncard := by
        rw [himg_eq]
    _ = c.toSimpleGraph.edgeSet.ncard := Set.ncard_image_of_injective _ hinj_map

end Papers.arxiv_2407_08930
