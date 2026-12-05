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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The $k$ Shortest Paths Problem: Algorithm 8

This module formalizes Algorithm 8 and its structural, complexity, and optimality analysis from
Section III (`main.tex:805-849`) of Abderrahim Bendahi and Adrien Fradin, *On Constrained and
$k$ Shortest Paths* (`arXiv:2408.00899`):

* **Rooted walks (`RootedWalk`)**: directed walks starting from a fixed source `s` with arbitrary
  endpoint, identified injectively by their vertex sequence (`RootedWalk.vertices_injective`).
* **Algorithm 8 — Dijkstra-like $k$-shortest-walks algorithm** (`main.tex:810-849`):
  - Distinctness of all pushed and popped walks (`ksp_distinctness`, `main.tex:847`).
  - Iteration-indexed length bound: after iteration `i`, every walk in `S` has length `≤ i` and
    every extracted walk in `𝒫` has length `≤ i - 1` (`ksp_length_bound`, `main.tex:847, 849`).
  - Copy-work complexity bound `O(n k²)` across `k + 1` iterations (`ksp_work_bound`,
    `main.tex:849`).
  - Exactness & global optimality (`kspRun_correct`, `kspRun_sum_le_of_injective`): when at least
    `k` non-empty walks from `s` exist, `kspRun s k` returns `k` pairwise distinct non-empty walks
    of length `≤ k`, sorted in non-decreasing weight, whose weights are bounded above by every
    non-empty walk outside `𝒫` and whose sum minimizes the weight sum over all `k`-tuples of
    distinct non-empty walks.

The integer programming formulations and Figure 3 counterexample (`main.tex:851-905`) are
formalized in `Papers.arxiv_2408_00899.KShortestPathsIP`.
-/

namespace Papers.arxiv_2408_00899

open TauCeti

public section

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-! ### Rooted walks from a fixed source `s` -/

/-- A directed walk in `G` starting from a fixed source `s` with arbitrary target vertex. -/
structure RootedWalk (s : V) where
  /-- Target vertex of the walk. -/
  target : V
  /-- Underlying directed walk from `s` to `target`. -/
  walk : G.Walk s target

namespace RootedWalk

variable {G} {s : V}

/-- Vertex list of a rooted walk. -/
abbrev vertices (w : G.RootedWalk s) : List V := w.walk.vertices

/-- Edge count (length) of a rooted walk (`main.tex:847` footnote). -/
abbrev length (w : G.RootedWalk s) : ℕ := w.walk.length

/-- Total edge weight of a rooted walk (`main.tex:807`). -/
def weight (w : G.RootedWalk s) : NNReal := G.walkWeight w.walk

/-- Explicit walk-weight characterization of `RootedWalk.weight`. -/
theorem weight_eq (w : G.RootedWalk s) : w.weight = G.walkWeight w.walk := by
  rfl

/-- The empty walk `[s]` of length `0` and weight `0`. -/
abbrev nil (s : V) : G.RootedWalk s := ⟨s, ArrowWalk.nil s⟩

/-- Extend a rooted walk by one outgoing edge `(w.target, v)`. -/
abbrev snoc (w : G.RootedWalk s) {v : V} (h : G.digraph.Adj w.target v) : G.RootedWalk s :=
  ⟨v, w.walk.cons ⟨h⟩⟩

@[simp]
theorem vertices_nil : (nil (G := G) s).vertices = [s] :=
  ArrowWalk.vertices_nil s

@[simp]
theorem vertices_snoc (w : G.RootedWalk s) {v : V} (h : G.digraph.Adj w.target v) :
    (w.snoc h).vertices = w.vertices.concat v :=
  ArrowWalk.vertices_cons w.walk ⟨h⟩

@[simp]
theorem length_nil : (nil (G := G) s).length = 0 :=
  Walk.length_nil G s

@[simp]
theorem length_snoc (w : G.RootedWalk s) {v : V} (h : G.digraph.Adj w.target v) :
    (w.snoc h).length = w.length + 1 :=
  Walk.length_cons G w.walk ⟨h⟩

@[simp]
theorem weight_nil : (nil (G := G) s).weight = 0 :=
  G.walkWeight_nil s

@[simp]
theorem weight_snoc (w : G.RootedWalk s) {v : V} (h : G.digraph.Adj w.target v) :
    (w.snoc h).weight = w.weight + G.weight w.target v :=
  G.walkWeight_cons w.walk ⟨h⟩

/-- Because `G` is a simple directed graph (`Digraph`), a rooted walk is uniquely determined by
its vertex sequence. -/
theorem vertices_injective : Function.Injective (vertices (G := G) (s := s)) := by
  intro w₁ w₂ h
  rcases w₁ with ⟨t₁, p₁⟩
  rcases w₂ with ⟨t₂, p₂⟩
  have hlast : some t₁ = some t₂ := by
    rw [← ArrowWalk.vertices_getLast? p₁, ← ArrowWalk.vertices_getLast? p₂]
    exact congrArg List.getLast? h
  have ht : t₁ = t₂ := Option.some.inj hlast
  subst ht
  congr 1
  exact ArrowWalk.vertices_injective h

/-- Extending two rooted walks yields the same walk iff both prefix and added vertex coincide. -/
theorem snoc_eq_snoc_iff {w₁ w₂ : G.RootedWalk s} {v₁ v₂ : V}
    (h₁ : G.digraph.Adj w₁.target v₁) (h₂ : G.digraph.Adj w₂.target v₂) :
    w₁.snoc h₁ = w₂.snoc h₂ ↔ w₁ = w₂ ∧ v₁ = v₂ := by
  constructor
  · intro heq
    have hv := congrArg vertices heq
    simp only [vertices_snoc, List.concat_eq_append] at hv
    have ⟨hpref, hlast⟩ := List.append_inj hv (by
      have hlen := congrArg List.length hv
      simp only [List.length_append, List.length_singleton] at hlen
      omega)
    have hveq : v₁ = v₂ := by simpa using hlast
    exact ⟨vertices_injective hpref, hveq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A rooted walk of length `0` is `nil s`. -/
theorem eq_nil_of_length_eq_zero {w : G.RootedWalk s} (h : w.length = 0) : w = nil s := by
  rcases w with ⟨t, p⟩
  let _ : Quiver V := ⟨G.digraph.AdjHom⟩
  cases p with
  | nil => rfl
  | cons q e =>
    have hlen : (ArrowWalk.cons q e).length = q.length + 1 := Walk.length_cons G q e
    change (ArrowWalk.cons q e).length = 0 at h
    omega

/-- Every non-empty rooted walk splits uniquely as `w'.snoc h`. -/
theorem exists_snoc_of_length_pos {w : G.RootedWalk s} (h : 0 < w.length) :
    ∃ (w' : G.RootedWalk s) (hadj : G.digraph.Adj w'.target w.target), w = w'.snoc hadj := by
  rcases w with ⟨t, p⟩
  let _ : Quiver V := ⟨G.digraph.AdjHom⟩
  cases p with
  | nil =>
    have h0 : (ArrowWalk.nil (Q := G.digraph.AdjHom) s).length = 0 := rfl
    change 0 < (ArrowWalk.nil (Q := G.digraph.AdjHom) s).length at h
    omega
  | @cons u _ q e =>
    exact ⟨⟨u, q⟩, e.down, rfl⟩

/-- `nil s` is never equal to `w.snoc h`. -/
theorem nil_ne_snoc (w : G.RootedWalk s) {v : V} (h : G.digraph.Adj w.target v) :
    nil s ≠ w.snoc h := by
  intro heq
  have := congrArg length heq
  simp at this

end RootedWalk

/-! ### Algorithm 8: Dijkstra's algorithm for `k` shortest walks (`main.tex:810-849`) -/

/-- State of Algorithm 8 (`main.tex:815-818`): frontier `S` of candidate walks and list `𝒫` of
non-empty walks extracted in non-decreasing weight order. -/
@[ext]
structure KSPState (s : V) where
  /-- Active candidate walks `S` (`main.tex:816`). -/
  frontier : List (G.RootedWalk s)
  /-- Non-empty shortest walks `𝒫` extracted so far (`main.tex:818`). -/
  found : List (G.RootedWalk s)

/-- Initial state of Algorithm 8 (`main.tex:816-818`): `S = {[0, s]}`, `𝒫 = []`. -/
def kspInit (s : V) : G.KSPState s where
  frontier := [RootedWalk.nil s]
  found := []

/-- All single-edge extensions of `w` along `v ∈ N^+(w.target)` (`main.tex:838-841`). -/
noncomputable def kspExtensions [Fintype V] [DecidableRel G.digraph.Adj] {s : V}
    (w : G.RootedWalk s) : List (G.RootedWalk s) :=
  (G.outNeighbors w.target).toList.attach.map fun ⟨_, hv⟩ ↦
    w.snoc (G.mem_outNeighbors.1 (Finset.mem_toList.1 hv))

private theorem mem_kspExtensions [Fintype V] [DecidableRel G.digraph.Adj] {s : V}
    (w : G.RootedWalk s) (x : G.RootedWalk s) :
    x ∈ G.kspExtensions w ↔ ∃ (v : V) (h : G.digraph.Adj w.target v), x = w.snoc h := by
  unfold kspExtensions
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, hv, rfl⟩
    exact ⟨_, G.mem_outNeighbors.1 (Finset.mem_toList.1 hv), rfl⟩
  · rintro ⟨v, h, rfl⟩
    exact ⟨v, Finset.mem_toList.2 (G.mem_outNeighbors.2 h), rfl⟩

private theorem nodup_kspExtensions [Fintype V] [DecidableRel G.digraph.Adj] {s : V}
    (w : G.RootedWalk s) : (G.kspExtensions w).Nodup := by
  unfold kspExtensions
  have hnd : (G.outNeighbors w.target).toList.attach.Nodup :=
    List.nodup_attach.2 (Finset.nodup_toList _)
  refine hnd.map_on ?_
  rintro ⟨v₁, hv₁⟩ _ ⟨v₂, hv₂⟩ _ heq
  have hv := (RootedWalk.snoc_eq_snoc_iff _ _).1 heq |>.2
  exact Subtype.ext hv

private theorem length_kspExtensions_le [Fintype V] [DecidableRel G.digraph.Adj] {s : V}
    (w : G.RootedWalk s) : (G.kspExtensions w).length ≤ Fintype.card V := by
  unfold kspExtensions
  rw [List.length_map, List.length_attach, Finset.length_toList]
  exact Finset.card_le_univ _

/-- Select a minimum-weight walk from a non-empty list (`main.tex:826`). -/
private noncomputable def minWeightWalk {s : V} :
    ∀ l : List (G.RootedWalk s), l ≠ [] → G.RootedWalk s
  | [x], _ => x
  | x :: y :: xs, _ =>
    let m := minWeightWalk (y :: xs) (List.cons_ne_nil _ _)
    if x.weight ≤ m.weight then x else m
  | [], h => (h rfl).elim

private theorem minWeightWalk_mem {s : V} (l : List (G.RootedWalk s)) (hl : l ≠ []) :
    G.minWeightWalk l hl ∈ l := by
  match l with
  | [] => exact (hl rfl).elim
  | [x] => simp [minWeightWalk]
  | x :: y :: xs =>
    unfold minWeightWalk
    dsimp only
    split_ifs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (minWeightWalk_mem (y :: xs) (List.cons_ne_nil _ _))

private theorem minWeightWalk_le {s : V} (l : List (G.RootedWalk s)) (hl : l ≠ [])
    {w : G.RootedWalk s} (hw : w ∈ l) :
    (G.minWeightWalk l hl).weight ≤ w.weight := by
  match l with
  | [] => exact (hl rfl).elim
  | [x] =>
    simp only [List.mem_singleton] at hw
    subst hw; simp [minWeightWalk]
  | x :: y :: xs =>
    unfold minWeightWalk
    dsimp only
    have ihm := fun {z : G.RootedWalk s} (hz : z ∈ y :: xs) ↦
      minWeightWalk_le (y :: xs) (List.cons_ne_nil _ _) hz
    split_ifs with hle
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact le_rfl
      · exact hle.trans (ihm hw')
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact (not_le.1 hle).le
      · exact ihm hw'

/-- One iteration of Algorithm 8's `while` loop (`main.tex:824-842`): pops a minimum-weight walk
`w` from `S`, appends `w` to `𝒫` if `w.length > 0`, and pushes all outgoing extensions of `w` into
`S`. -/
noncomputable def kspStep [Fintype V] [DecidableRel G.digraph.Adj] {s : V} (st : G.KSPState s) :
    G.KSPState s := by
  classical
  exact
    if hl : st.frontier = [] then st
    else
      let w := G.minWeightWalk st.frontier hl
      let rest := st.frontier.erase w
      let found' := if 0 < w.length then st.found ++ [w] else st.found
      { frontier := rest ++ G.kspExtensions w
        found := found' }

/-- Copy-work performed by a single iteration of Algorithm 8 (`main.tex:849`): for each of the
`|N^+(w.target)|` extensions of the popped walk `w`, copying `[d, s, ..., v, u]` costs
`w.length + 1` vertex/edge entries. -/
noncomputable def kspStepCopyWork [Fintype V] [DecidableRel G.digraph.Adj] {s : V}
    (st : G.KSPState s) : ℕ :=
  if hl : st.frontier = [] then 0
  else
    let w := G.minWeightWalk st.frontier hl
    (G.kspExtensions w).length * (w.length + 1)

/-- Cumulative copy-work across `m` iterations of Algorithm 8 (`main.tex:849`). -/
noncomputable def kspTotalCopyWork [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (m : ℕ) : ℕ :=
  (List.range m).foldl
    (fun acc i ↦ acc + G.kspStepCopyWork ((G.kspStep)^[i] (G.kspInit s))) 0

/-- Execute Algorithm 8 for `k + 1` loop iterations to collect the `k` shortest non-empty walks
(`main.tex:824-843`; iteration 0 pops the empty walk `[0, s]` without appending to `𝒫`). -/
noncomputable def kspRun [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (k : ℕ) : G.KSPState s :=
  (G.kspStep)^[k + 1] (G.kspInit s)

/-- Loop invariant of Algorithm 8 after `i` iterations (`i ≥ 1`), with `P = nil s :: st.found`
representing all walks popped so far (`main.tex:847-849`). -/
structure KSPInv {s : V} (i : ℕ) (st : G.KSPState s) : Prop where
  /-- All extracted walks in `𝒫` are non-empty. -/
  found_pos : ∀ w ∈ st.found, 0 < w.length
  /-- All walks in `P = nil s :: 𝒫` are pairwise distinct. -/
  popped_nodup : (RootedWalk.nil s :: st.found).Nodup
  /-- All walks in the frontier `S` are pairwise distinct (`main.tex:847`, Assertion 1). -/
  frontier_nodup : st.frontier.Nodup
  /-- `P` and `S` are disjoint. -/
  disjoint : (RootedWalk.nil s :: st.found).Disjoint st.frontier
  /-- Length bound on popped walks: every walk in `P` has length `≤ i - 1`. -/
  popped_len : ∀ w ∈ (RootedWalk.nil s :: st.found), w.length ≤ i - 1
  /-- Length bound on frontier walks: every walk in `S` has length `≤ i` (`main.tex:847`). -/
  frontier_len : ∀ w ∈ st.frontier, 0 < w.length ∧ w.length ≤ i
  /-- `P` is prefix-closed: the parent of every non-empty walk in `P` lies in `P`. -/
  prefix_closed : ∀ (w' : G.RootedWalk s) {v : V} (h : G.digraph.Adj w'.target v),
    w'.snoc h ∈ (RootedWalk.nil s :: st.found) → w' ∈ (RootedWalk.nil s :: st.found)
  /-- Exact frontier characterization: a non-empty walk lies in `S` iff its parent is in `P` and
  it is not yet in `P`. -/
  frontier_iff : ∀ (w' : G.RootedWalk s) {v : V} (h : G.digraph.Adj w'.target v),
    w'.snoc h ∈ st.frontier ↔
      w' ∈ (RootedWalk.nil s :: st.found) ∧ w'.snoc h ∉ (RootedWalk.nil s :: st.found)
  /-- Extracted walks `P` are sorted in non-decreasing weight order. -/
  popped_sorted : (RootedWalk.nil s :: st.found).Pairwise (fun a b ↦ a.weight ≤ b.weight)
  /-- Every popped walk has weight `≤` every walk currently in the frontier `S`. -/
  popped_le_frontier : ∀ a ∈ (RootedWalk.nil s :: st.found), ∀ b ∈ st.frontier, a.weight ≤ b.weight
  /-- Cardinality: either `|𝒫| = i - 1`, or `S = []` (every walk in `G` has been exhausted). -/
  card_or_empty : st.found.length = i - 1 ∨ st.frontier = []

/-- Base case (`i = 1`): after popping `[0, s]`, `KSPInv 1 (kspStep (kspInit s))` holds. -/
theorem kspInv_one [Fintype V] [DecidableRel G.digraph.Adj] (s : V) :
    G.KSPInv 1 (G.kspStep (G.kspInit s)) := by
  have hstep :
      G.kspStep (G.kspInit s) = { frontier := G.kspExtensions (RootedWalk.nil s), found := [] } :=
    by unfold kspStep kspInit; simp [minWeightWalk]
  rw [hstep]
  refine ⟨fun _ h ↦ (List.not_mem_nil h).elim, by simp, G.nodup_kspExtensions _, ?_, ?_, ?_, ?_, ?_,
    by simp, ?_, Or.inl rfl⟩
  · intro w hw1 hw2
    simp only [List.mem_singleton] at hw1
    subst hw1
    obtain ⟨v, h, heq⟩ := (G.mem_kspExtensions _ _).1 hw2
    exact RootedWalk.nil_ne_snoc _ h heq
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst hw; simp
  · intro w hw
    obtain ⟨v, h, rfl⟩ := (G.mem_kspExtensions _ _).1 hw
    simp
  · intro w' v h hm
    simp only [List.mem_singleton] at hm
    exact (RootedWalk.nil_ne_snoc w' h hm.symm).elim
  · intro w' v h
    rw [G.mem_kspExtensions]
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨v', h', heq⟩
      obtain ⟨rfl, rfl⟩ := (RootedWalk.snoc_eq_snoc_iff h h').1 heq
      exact ⟨rfl, fun hnil ↦ RootedWalk.nil_ne_snoc _ h hnil.symm⟩
    · rintro ⟨rfl, _⟩
      exact ⟨v, h, rfl⟩
  · intro a ha b _
    simp only [List.mem_singleton] at ha
    subst ha; simp

/-- Inductive preservation of `KSPInv` under `kspStep` (`i ≥ 1` → `i + 1`). -/
theorem KSPInv.step [Fintype V] [DecidableRel G.digraph.Adj] {s : V} {i : ℕ} (hi : 1 ≤ i)
    {st : G.KSPState s} (h : G.KSPInv i st) :
    G.KSPInv (i + 1) (G.kspStep st) := by
  classical
  unfold kspStep
  split_ifs with hl
  · refine ⟨h.found_pos, h.popped_nodup, h.frontier_nodup, h.disjoint,
      fun w hw ↦ (h.popped_len w hw).trans (by omega),
      fun w hw ↦ ⟨(h.frontier_len w hw).1, (h.frontier_len w hw).2.trans (Nat.le_succ i)⟩,
      h.prefix_closed, h.frontier_iff, h.popped_sorted, h.popped_le_frontier, Or.inr hl⟩
  · let w := G.minWeightWalk st.frontier hl
    have hw_mem : w ∈ st.frontier := G.minWeightWalk_mem st.frontier hl
    have hw_pos : 0 < w.length := (h.frontier_len w hw_mem).1
    have hw_len : w.length ≤ i := (h.frontier_len w hw_mem).2
    have hw_not_pop : w ∉ (RootedWalk.nil s :: st.found) := fun hm ↦ h.disjoint hm hw_mem
    have hfound'_eq : (if 0 < w.length then st.found ++ [w] else st.found) = st.found ++ [w] := by
      simp only [hw_pos, ↓reduceIte]
    have hP'_eq : RootedWalk.nil s :: (st.found ++ [w]) =
        (RootedWalk.nil s :: st.found) ++ [w] := rfl
    have hext_not_P' : ∀ x ∈ G.kspExtensions w, x ∉ (RootedWalk.nil s :: st.found) ++ [w] := by
      intro x hx hm
      obtain ⟨v, hadj, rfl⟩ := (G.mem_kspExtensions w x).1 hx
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hP | hweq
      · exact hw_not_pop (h.prefix_closed w hadj hP)
      · have := congrArg RootedWalk.length hweq
        simp at this
    have hext_not_front : ∀ x ∈ G.kspExtensions w, x ∉ st.frontier := by
      intro x hx hm
      obtain ⟨v, hadj, rfl⟩ := (G.mem_kspExtensions w x).1 hx
      exact hw_not_pop ((h.frontier_iff w hadj).1 hm).1
    dsimp only
    rw [hfound'_eq]
    have hpop_nodup : ((RootedWalk.nil s :: st.found) ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨h.popped_nodup, List.nodup_singleton w, fun a ha b hb hab ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst hab
      exact hw_not_pop ha
    have hfront_nodup : (st.frontier.erase w ++ G.kspExtensions w).Nodup := by
      rw [List.nodup_append]
      refine ⟨h.frontier_nodup.erase w, G.nodup_kspExtensions w, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact hext_not_front a hb (List.mem_of_mem_erase ha)
    have hdisj : ((RootedWalk.nil s :: st.found) ++ [w]).Disjoint
        (st.frontier.erase w ++ G.kspExtensions w) := by
      intro x hx1 hx2
      rw [List.mem_append] at hx2
      rcases hx2 with her | hext
      · rw [List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with hP | rfl
        · exact h.disjoint hP (List.mem_of_mem_erase her)
        · exact (List.Nodup.mem_erase_iff h.frontier_nodup).1 her |>.1 rfl
      · exact hext_not_P' x hext hx1
    have hpref : ∀ (w' : G.RootedWalk s) {v : V} (hadj : G.digraph.Adj w'.target v),
        w'.snoc hadj ∈ (RootedWalk.nil s :: st.found) ++ [w] →
        w' ∈ (RootedWalk.nil s :: st.found) ++ [w] := by
      intro w' v hadj hm
      rw [List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with hP | hweq
      · exact Or.inl (h.prefix_closed w' hadj hP)
      · rw [← hweq] at hw_mem
        exact Or.inl ((h.frontier_iff w' hadj).1 hw_mem).1
    have hiff : ∀ (w' : G.RootedWalk s) {v : V} (hadj : G.digraph.Adj w'.target v),
        w'.snoc hadj ∈ st.frontier.erase w ++ G.kspExtensions w ↔
          w' ∈ (RootedWalk.nil s :: st.found) ++ [w] ∧
          w'.snoc hadj ∉ (RootedWalk.nil s :: st.found) ++ [w] := by
      intro w' v hadj
      rw [List.mem_append, List.Nodup.mem_erase_iff h.frontier_nodup, G.mem_kspExtensions]
      constructor
      · rintro (⟨hne, hf⟩ | ⟨v', h', heq⟩)
        · obtain ⟨hP, hnotP⟩ := (h.frontier_iff w' hadj).1 hf
          refine ⟨List.mem_append_left _ hP, fun hm ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hnotP h1
          · exact hne h2
        · obtain ⟨rfl, rfl⟩ := (RootedWalk.snoc_eq_snoc_iff hadj h').1 heq
          exact ⟨List.mem_append_right _ (List.mem_singleton_self w),
            hext_not_P' _ ((G.mem_kspExtensions _ _).2 ⟨v, hadj, rfl⟩)⟩
      · rintro ⟨hw'P', hnotP'⟩
        rw [List.mem_append, List.mem_singleton] at hw'P'
        have hnotP : w'.snoc hadj ∉ (RootedWalk.nil s :: st.found) :=
          fun hm ↦ hnotP' (List.mem_append_left _ hm)
        have hne : w'.snoc hadj ≠ w :=
          fun heq ↦ hnotP' (List.mem_append_right _ (List.mem_singleton.2 heq))
        rcases hw'P' with hP | rfl
        · exact Or.inl ⟨hne, (h.frontier_iff w' hadj).2 ⟨hP, hnotP⟩⟩
        · exact Or.inr ⟨v, hadj, rfl⟩
    have hsorted : ((RootedWalk.nil s :: st.found) ++ [w]).Pairwise
        (fun a b ↦ a.weight ≤ b.weight) := by
      rw [List.pairwise_append]
      refine ⟨h.popped_sorted, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact h.popped_le_frontier a ha w hw_mem
    have hle_front : ∀ a ∈ (RootedWalk.nil s :: st.found) ++ [w],
        ∀ b ∈ st.frontier.erase w ++ G.kspExtensions w, a.weight ≤ b.weight := by
      intro a ha b hb
      have hw_le_b : w.weight ≤ b.weight := by
        rw [List.mem_append] at hb
        rcases hb with her | hext
        · exact G.minWeightWalk_le st.frontier hl (List.mem_of_mem_erase her)
        · obtain ⟨v, hadj, rfl⟩ := (G.mem_kspExtensions w b).1 hext
          rw [RootedWalk.weight_snoc]
          exact le_self_add
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with hP | rfl
      · exact (h.popped_le_frontier a hP w hw_mem).trans hw_le_b
      · exact hw_le_b
    refine ⟨?_, hpop_nodup, hfront_nodup, hdisj, ?_, ?_, hpref, hiff, hsorted, hle_front, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact h.found_pos x hx'
      · exact hw_pos
    · intro x hx
      rw [hP'_eq, List.mem_append, List.mem_singleton] at hx
      rcases hx with hP | rfl
      · exact (h.popped_len x hP).trans (by omega)
      · omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with her | hext
      · have hfl := h.frontier_len x (List.mem_of_mem_erase her)
        exact ⟨hfl.1, hfl.2.trans (Nat.le_succ i)⟩
      · obtain ⟨v, hadj, rfl⟩ := (G.mem_kspExtensions w x).1 hext
        rw [RootedWalk.length_snoc]
        exact ⟨Nat.succ_pos _, Nat.succ_le_succ hw_len⟩
    · rcases h.card_or_empty with hcard | hem
      · left; rw [List.length_append, List.length_singleton]; omega
      · exact (hl hem).elim

/-- The Algorithm 8 invariant holds after every iteration `i ≥ 1` (`main.tex:847`). -/
theorem kspInv_iterate [Fintype V] [DecidableRel G.digraph.Adj] (s : V) {i : ℕ} (hi : 1 ≤ i) :
    G.KSPInv i ((G.kspStep)^[i] (G.kspInit s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m with
  | zero => simpa using G.kspInv_one s
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.step G (by omega)

/-- **Global cut lemma for Algorithm 8**: every walk `w` not yet popped has a prefix in the
current frontier `S` with weight `≤ w.weight`. -/
theorem KSPInv.exists_frontier_le_of_notMem {s : V} {i : ℕ} {st : G.KSPState s}
    (h : G.KSPInv i st) {w : G.RootedWalk s} (hw : w ∉ (RootedWalk.nil s :: st.found)) :
    ∃ f ∈ st.frontier, f.weight ≤ w.weight := by
  rcases w with ⟨t, p⟩
  induction p using Walk.induction with
  | nil => exact (hw (List.mem_cons_self ..)).elim
  | @cons u v q e ih =>
    let w' : G.RootedWalk s := ⟨u, q⟩
    have hsnoc : (⟨v, ArrowWalk.cons q e⟩ : G.RootedWalk s) = w'.snoc e.down := rfl
    by_cases hw' : w' ∈ (RootedWalk.nil s :: st.found)
    · refine ⟨w'.snoc e.down, (h.frontier_iff w' e.down).2 ⟨hw', hsnoc ▸ hw⟩, le_rfl⟩
    · obtain ⟨f, hf, hfw⟩ := ih hw'
      refine ⟨f, hf, hfw.trans ?_⟩
      change w'.weight ≤ (w'.snoc e.down).weight
      rw [RootedWalk.weight_snoc]
      exact le_self_add

/-- **Assertion 1 of Section III (`main.tex:847`)**: at every iteration `i ≥ 1`, all walks in the
frontier `S` and all extracted walks in `𝒫` are pairwise distinct. -/
theorem ksp_distinctness [Fintype V] [DecidableRel G.digraph.Adj] (s : V) {i : ℕ} (hi : 1 ≤ i) :
    let st := (G.kspStep)^[i] (G.kspInit s)
    st.frontier.Nodup ∧ st.found.Nodup ∧ st.found.Disjoint st.frontier := by
  have h := G.kspInv_iterate s hi
  exact ⟨h.frontier_nodup, (List.nodup_cons.1 h.popped_nodup).2,
    fun x hx1 hx2 ↦ h.disjoint (List.mem_cons_of_mem _ hx1) hx2⟩

/-- **Assertion 2 of Section III (`main.tex:847, 849`)**: after iteration `i ≥ 1`, every walk in
`S` has length `≤ i`, and every extracted walk in `𝒫` has length `≤ i - 1`; in particular, after
`k + 1` iterations (`kspRun s k`), every walk in `𝒫` has length `≤ k`. -/
theorem ksp_length_bound [Fintype V] [DecidableRel G.digraph.Adj] (s : V) {i : ℕ} (hi : 1 ≤ i) :
    let st := (G.kspStep)^[i] (G.kspInit s)
    (∀ w ∈ st.frontier, w.length ≤ i) ∧ (∀ w ∈ st.found, 0 < w.length ∧ w.length ≤ i - 1) := by
  have h := G.kspInv_iterate s hi
  exact ⟨fun w hw ↦ (h.frontier_len w hw).2,
    fun w hw ↦ ⟨h.found_pos w hw, h.popped_len w (List.mem_cons_of_mem _ hw)⟩⟩

/-- **Work bound of Section III (`main.tex:849`)**: across `k + 1` iterations of Algorithm 8, the
cumulative copy work across all walk extensions satisfies
`2 * kspTotalCopyWork s (k + 1) ≤ |V| * (k + 1) * (k + 2)` (establishing the $O(n k^2)$ bound). -/
theorem ksp_work_bound [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (k : ℕ) :
    2 * G.kspTotalCopyWork s (k + 1) ≤ Fintype.card V * (k + 1) * (k + 2) := by
  have hstep_le : ∀ j : ℕ,
      G.kspStepCopyWork ((G.kspStep)^[j] (G.kspInit s)) ≤ Fintype.card V * (j + 1) := by
    intro j
    unfold kspStepCopyWork
    split_ifs with hl
    · exact Nat.zero_le _
    · let w := G.minWeightWalk ((G.kspStep)^[j] (G.kspInit s)).frontier hl
      have hw_len : w.length ≤ j := by
        cases j with
        | zero =>
          have hmem := G.minWeightWalk_mem _ hl
          simp only [Function.iterate_zero, id_eq, kspInit, List.mem_singleton] at hmem
          have : w = RootedWalk.nil s := hmem
          simp [this]
        | succ m =>
          have hinv := G.kspInv_iterate s (Nat.succ_pos m)
          exact (hinv.frontier_len w (G.minWeightWalk_mem _ hl)).2
      exact Nat.mul_le_mul (G.length_kspExtensions_le w) (Nat.succ_le_succ hw_len)
  have hsum : ∀ m : ℕ, 2 * G.kspTotalCopyWork s m ≤ Fintype.card V * m * (m + 1) := by
    intro m
    induction m with
    | zero => simp [kspTotalCopyWork]
    | succ m ih =>
      unfold kspTotalCopyWork at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hs := hstep_le m
      have halg : Fintype.card V * m * (m + 1) + 2 * (Fintype.card V * (m + 1)) =
          Fintype.card V * (m + 1) * (m + 1 + 1) := by ring
      omega
  exact hsum (k + 1)

/-- **Correctness and optimality of Algorithm 8 (`main.tex:807-849`)**: whenever there exist at
least `k` distinct non-empty walks starting from `s`, `G.kspRun s k` returns a list `𝒫` of `k`
pairwise distinct non-empty walks of length `≤ k`, sorted in non-decreasing weight order, such that
every non-empty walk not in `𝒫` has weight at least the weight of every walk in `𝒫`. -/
theorem kspRun_correct [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (k : ℕ)
    (hcard : ∃ W : Fin k → G.RootedWalk s, Function.Injective W ∧ ∀ j, 0 < (W j).length) :
    let found := (G.kspRun s k).found
    found.length = k ∧
    found.Nodup ∧
    (∀ w ∈ found, 0 < w.length ∧ w.length ≤ k) ∧
    found.Pairwise (fun a b ↦ a.weight ≤ b.weight) ∧
    (∀ a ∈ found, ∀ w : G.RootedWalk s, 0 < w.length → w ∉ found → a.weight ≤ w.weight) := by
  classical
  have hinv := G.kspInv_iterate s (Nat.succ_pos k)
  change G.KSPInv (k + 1) (G.kspRun s k) at hinv
  have hlen : (G.kspRun s k).found.length = k := by
    rcases hinv.card_or_empty with h1 | hem
    · simpa using h1
    · obtain ⟨W, hWinj, hWpos⟩ := hcard
      have hsub : ∀ j : Fin k, W j ∈ (G.kspRun s k).found := by
        intro j
        by_contra hnot
        have hnotP : W j ∉ RootedWalk.nil s :: (G.kspRun s k).found := by
          simp only [List.mem_cons, not_or]
          refine ⟨fun heq ↦ ?_, hnot⟩
          have := congrArg RootedWalk.length heq
          have hj := hWpos j
          simp at this; omega
        obtain ⟨f, hf, _⟩ := hinv.exists_frontier_le_of_notMem G hnotP
        rw [hem] at hf
        exact (List.not_mem_nil hf).elim
      have hge : k ≤ (G.kspRun s k).found.length := by
        have hcard_im : (Finset.univ.image W).card = k := by
          rw [Finset.card_image_of_injective _ hWinj, Finset.card_fin]
        have hsub_fin : Finset.univ.image W ⊆ (G.kspRun s k).found.toFinset := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
          exact List.mem_toFinset.2 (hsub j)
        calc k = (Finset.univ.image W).card := hcard_im.symm
          _ ≤ (G.kspRun s k).found.toFinset.card := Finset.card_le_card hsub_fin
          _ ≤ (G.kspRun s k).found.length := List.toFinset_card_le _
      have hle : (G.kspRun s k).found.length ≤ k := by
        have hstep_len : ∀ m : ℕ, ((G.kspStep)^[m] (G.kspInit s)).found.length ≤ m - 1 := by
          intro m
          cases m with
          | zero => simp [kspInit]
          | succ m =>
            induction m with
            | zero =>
              have h1 : G.kspStep (G.kspInit s) =
                  { frontier := G.kspExtensions (RootedWalk.nil s), found := [] } := by
                unfold kspStep kspInit; simp [minWeightWalk]
              simp [h1]
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              have hstep_one : ∀ st : G.KSPState s,
                  (G.kspStep st).found.length ≤ st.found.length + 1 := by
                intro st
                unfold kspStep
                dsimp only
                split_ifs
                · omega
                · dsimp only; rw [List.length_append, List.length_singleton]
                · dsimp only; omega
              exact (hstep_one _).trans (by omega)
        exact hstep_len (k + 1)
      omega
  refine ⟨hlen, (List.nodup_cons.1 hinv.popped_nodup).2,
    fun w hw ↦ ⟨hinv.found_pos w hw, by simpa using hinv.popped_len w (List.mem_cons_of_mem _ hw)⟩,
    (List.pairwise_cons.1 hinv.popped_sorted).2, fun a ha w hwpos hwnot ↦ ?_⟩
  have hwnotP : w ∉ RootedWalk.nil s :: (G.kspRun s k).found := by
    simp only [List.mem_cons, not_or]
    refine ⟨fun heq ↦ ?_, hwnot⟩
    have := congrArg RootedWalk.length heq
    simp at this; omega
  obtain ⟨f, hf, hfw⟩ := hinv.exists_frontier_le_of_notMem G hwnotP
  exact (hinv.popped_le_frontier a (List.mem_cons_of_mem _ ha) f hf).trans hfw

/-- **Total-weight optimality of Algorithm 8**: the sum of weights of the `k` walks returned by
`G.kspRun s k` is less than or equal to the sum of weights of any `k` pairwise distinct non-empty
walks from `s`. -/
theorem kspRun_sum_le_of_injective [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (k : ℕ)
    {W : Fin k → G.RootedWalk s} (hWinj : Function.Injective W) (hWpos : ∀ j, 0 < (W j).length) :
    ((G.kspRun s k).found.map RootedWalk.weight).sum ≤ ∑ j : Fin k, (W j).weight := by
  classical
  obtain ⟨hlen, hnd, _, _, hopt⟩ := G.kspRun_correct s k ⟨W, hWinj, hWpos⟩
  let A : Finset (G.RootedWalk s) := (G.kspRun s k).found.toFinset
  let B : Finset (G.RootedWalk s) := Finset.univ.image W
  have hA_sum : ((G.kspRun s k).found.map RootedWalk.weight).sum = ∑ a ∈ A, a.weight :=
    (List.sum_toFinset _ hnd).symm
  have hB_sum : ∑ j : Fin k, (W j).weight = ∑ b ∈ B, b.weight :=
    (Finset.sum_image (f := RootedWalk.weight) fun _ _ _ _ h ↦ hWinj h).symm
  have hA_card : A.card = k := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hB_card : B.card = k := by rw [Finset.card_image_of_injective _ hWinj, Finset.card_fin]
  have hdiff_card : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [hA_card] at h1
    rw [Finset.inter_comm B A, hB_card] at h2
    omega
  have hsumA : ∑ a ∈ A, a.weight = (∑ a ∈ A \ B, a.weight) + ∑ a ∈ A ∩ B, a.weight := by
    have h := Finset.sum_sdiff (f := RootedWalk.weight)
      (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hsumB : ∑ b ∈ B, b.weight = (∑ b ∈ B \ A, b.weight) + ∑ b ∈ A ∩ B, b.weight := by
    have h := Finset.sum_sdiff (f := RootedWalk.weight)
      (Finset.inter_subset_left (s₁ := B) (s₂ := A))
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm B A] at h
    exact h.symm
  rw [hA_sum, hB_sum, hsumA, hsumB]
  refine add_le_add ?_ le_rfl
  by_cases hem : (A \ B).Nonempty
  · obtain ⟨a_max, ha_mem, ha_max⟩ := Finset.exists_max_image (A \ B) RootedWalk.weight hem
    have hle_all : ∀ b ∈ B \ A, a_max.weight ≤ b.weight := by
      intro b hb
      obtain ⟨hbB, hbnotA⟩ := Finset.mem_sdiff.1 hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hbB
      exact hopt a_max (List.mem_toFinset.1 (Finset.mem_sdiff.1 ha_mem).1) (W j) (hWpos j)
        (fun hm ↦ hbnotA (List.mem_toFinset.2 hm))
    calc ∑ a ∈ A \ B, a.weight
        ≤ ∑ _ ∈ A \ B, a_max.weight := Finset.sum_le_sum fun a ha ↦ ha_max a ha
      _ = ((A \ B).card : NNReal) * a_max.weight := by simp
      _ = ((B \ A).card : NNReal) * a_max.weight := by rw [hdiff_card]
      _ = ∑ _ ∈ B \ A, a_max.weight := by simp
      _ ≤ ∑ b ∈ B \ A, b.weight := Finset.sum_le_sum hle_all
  · rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem]
    simp

end WeightedDigraph

end

end Papers.arxiv_2408_00899
