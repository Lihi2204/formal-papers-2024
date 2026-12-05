module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "Solving the all pairs shortest
   path problem after minor update of a large dense graph", arXiv:2412.15122,
   https://arxiv.org/abs/2412.15122. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15122.Defs

import Mathlib.Data.Finset.Card

/-!
# Computable Dijkstra's Algorithm with Shortest-Path Reconstruction

This module provides a self-contained, executable implementation of Dijkstra's algorithm on
weighted directed graphs `W : Matrix V V (MinTropical R)` with non-negative edge weights
(`∀ a b, 1 ≤ W a b`), supporting the three subroutines invoked in Algorithms 5 and 7 of
`arXiv:2412.15122` (`main.tex:524, 530, 617`):

* `dijkstraOneToAll`: single-source shortest distances (`dijkstra_one_to_all_others`).
* `dijkstraOneToOne`: single-pair shortest distance with early termination when the target is
  settled (`dijkstra_one_to_one`).
* `dijkstraShortestPath`: single-pair shortest simple path reconstruction
  (`cal_path_by_dijkstra`), returning `none` iff unreachable and `some p` with `p.head? = some src`,
  `p.getLast? = some dst`, `p.Nodup`, and `walkWeight W src p.tail = D src dst` otherwise.

## Main results

* `Papers.arxiv_2412_15122.dijkstraOneToAll_eq`: exactness of one-to-all Dijkstra distances.
* `Papers.arxiv_2412_15122.dijkstraOneToOne_eq`: exactness of early-exit one-to-one Dijkstra.
* `Papers.arxiv_2412_15122.dijkstraShortestPath_eq_none_iff`: `none` iff unreachable.
* `Papers.arxiv_2412_15122.dijkstraShortestPath_correct`: exactness, endpoints, simplicity
  (`Nodup`), and optimal weight of reconstructed paths.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_2412_15122

section DijkstraImpl

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
variable {V : Type*} [DecidableEq V]

/-- State of Dijkstra's algorithm: settled vertices, tentative distances, and tentative simple
walks (stored as vertex lists after `src`). -/
structure DijkstraState (V : Type*) (R : Type*) where
  /-- Set of settled vertices whose shortest distances are finalized. -/
  settled : Finset V
  /-- Tentative shortest distance from `src` to each vertex. -/
  dist : V → MinTropical R
  /-- Tentative walk suffix from `src` (absent iff `dist v = 0`). -/
  path : V → Option (List V)

/-- Initial Dijkstra state with `settled = ∅`, `dist src = 1`, `path src = some []`, and `0`/`none`
elsewhere. -/
def dijkstraInit (src : V) : DijkstraState V R where
  settled := ∅
  dist v := if v = src then 1 else 0
  path v := if v = src then some [] else none

/-- Pick an unsettled vertex in `verts` with minimum finite (`≠ 0`) tentative distance, or `none`
if every unsettled vertex in `verts` has infinite distance `0`. -/
def pickMinUnsettled (verts : List V) (settled : Finset V) (dist : V → MinTropical R) :
    Option V :=
  match verts with
  | [] => none
  | v :: rest =>
    let best := pickMinUnsettled rest settled dist
    if v ∉ settled ∧ dist v ≠ 0 then
      match best with
      | none => some v
      | some u => if dist v ≤ dist u then some v else some u
    else best

private theorem pickMinUnsettled_eq_none {verts : List V} {settled : Finset V}
    {dist : V → MinTropical R}
    (h : pickMinUnsettled verts settled dist = none) :
    ∀ v ∈ verts, v ∈ settled ∨ dist v = 0 := by
  induction verts with
  | nil => intro v hv; simp at hv
  | cons a rest ih =>
    simp only [pickMinUnsettled] at h
    split_ifs at h with ha
    · cases hbest : pickMinUnsettled rest settled dist with
      | none => simp [hbest] at h
      | some u =>
        simp only [hbest] at h
        split_ifs at h
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · by_cases hmem : v ∈ settled
        · exact Or.inl hmem
        · by_contra hne
          push Not at hne
          exact ha ⟨hmem, hne.2⟩
      · exact ih h v hv'

private theorem pickMinUnsettled_eq_some {verts : List V} {settled : Finset V}
    {dist : V → MinTropical R} {u : V}
    (h : pickMinUnsettled verts settled dist = some u) :
    u ∈ verts ∧ u ∉ settled ∧ dist u ≠ 0 ∧ ∀ v ∈ verts, v ∉ settled → dist u ≤ dist v := by
  induction verts generalizing u with
  | nil => simp [pickMinUnsettled] at h
  | cons a rest ih =>
    simp only [pickMinUnsettled] at h
    split_ifs at h with ha
    · cases hbest : pickMinUnsettled rest settled dist with
      | none =>
        simp only [hbest, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, ha.1, ha.2, fun v hv hv_not ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact le_rfl
        · have h0 := (pickMinUnsettled_eq_none hbest v hv').resolve_left hv_not
          rw [h0]
          exact le_zero _
      | some w =>
        simp only [hbest] at h
        obtain ⟨hw_mem, hw_not, hw_ne, hw_min⟩ := ih hbest
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_self, ha.1, ha.2, fun v hv hv_not ↦ ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact le_rfl
          · exact hle.trans (hw_min v hv' hv_not)
        · simp only [Option.some.injEq] at h
          subst h
          have hlt : dist w ≤ dist a := le_of_not_ge hle
          refine ⟨List.mem_cons_of_mem _ hw_mem, hw_not, hw_ne, fun v hv hv_not ↦ ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hlt
          · exact hw_min v hv' hv_not
    · obtain ⟨hu_mem, hu_not, hu_ne, hu_min⟩ := ih h
      refine ⟨List.mem_cons_of_mem _ hu_mem, hu_not, hu_ne, fun v hv hv_not ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · have h0 : dist v = 0 := by
          by_contra hne
          exact ha ⟨hv_not, hne⟩
        rw [h0]
        exact le_zero _
      · exact hu_min v hv' hv_not

/-- One relaxation step of Dijkstra's algorithm: settle an unsettled vertex `u` of minimum finite
tentative distance (if any) and relax all outgoing edges from `u` to remaining unsettled
vertices. -/
def dijkstraStep (W : Matrix V V (MinTropical R)) (verts : List V) (st : DijkstraState V R) :
    DijkstraState V R :=
  match pickMinUnsettled verts st.settled st.dist with
  | none => st
  | some u =>
    let settled' := insert u st.settled
    { settled := settled'
      dist := fun v ↦
        if v ∉ settled' ∧ st.dist u * W u v < st.dist v then st.dist u * W u v else st.dist v
      path := fun v ↦
        if v ∉ settled' ∧ st.dist u * W u v < st.dist v then
          (st.path u).map (fun l ↦ l ++ [v])
        else st.path v }

/-- Run `k` iterations of `dijkstraStep`. -/
def dijkstraRun (W : Matrix V V (MinTropical R)) (verts : List V) (src : V) :
    ℕ → DijkstraState V R
  | 0 => dijkstraInit src
  | k + 1 => dijkstraStep W verts (dijkstraRun W verts src k)

/-- One early-exit step of single-pair Dijkstra: stops updating once `dst` is settled. -/
def dijkstraStepUntil (W : Matrix V V (MinTropical R)) (verts : List V) (dst : V)
    (st : DijkstraState V R) : DijkstraState V R :=
  if dst ∈ st.settled then st else dijkstraStep W verts st

/-- Run `k` iterations of early-exit single-pair Dijkstra targeting `dst`. -/
def dijkstraRunUntil (W : Matrix V V (MinTropical R)) (verts : List V) (src dst : V) :
    ℕ → DijkstraState V R
  | 0 => dijkstraInit src
  | k + 1 => dijkstraStepUntil W verts dst (dijkstraRunUntil W verts src dst k)

/-- Single-source shortest distances (`dijkstra_one_to_all_others` in Algorithm 5,
`main.tex:524`) computed by running `verts.length` Dijkstra steps. -/
def dijkstraOneToAll (W : Matrix V V (MinTropical R)) (verts : List V) (src : V) :
    V → MinTropical R :=
  (dijkstraRun W verts src verts.length).dist

/-- Single-pair shortest distance (`dijkstra_one_to_one` in Algorithm 5, `main.tex:530`)
with early exit once `dst` is settled. -/
def dijkstraOneToOne (W : Matrix V V (MinTropical R)) (verts : List V) (src dst : V) :
    MinTropical R :=
  (dijkstraRunUntil W verts src dst verts.length).dist dst

/-- Single-pair shortest simple path (`cal_path_by_dijkstra` in Algorithm 7, `main.tex:617`),
returning `none` when `dst` is unreachable from `src`, and `some (src :: suffix)` otherwise. -/
def dijkstraShortestPath (W : Matrix V V (MinTropical R)) (verts : List V) (src dst : V) :
    Option (List V) :=
  ((dijkstraRunUntil W verts src dst verts.length).path dst).map (fun l ↦ src :: l)

end DijkstraImpl

section DijkstraCorrectness

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
variable {V : Type*}

/-- Loop invariant for Dijkstra's algorithm with simple-walk witnesses. -/
private structure DijkstraInv (W D : Matrix V V (MinTropical R)) (src : V)
    (st : DijkstraState V R) : Prop where
  dist_src : st.dist src = 1
  exact_settled : ∀ v ∈ st.settled, st.dist v = D src v
  relaxed : ∀ a ∈ st.settled, ∀ b : V, st.dist b ≤ st.dist a * W a b
  path_sound : ∀ v : V,
    (st.dist v = 0 ∧ st.path v = none) ∨
    (v = src ∨ st.dist v ≠ 0) ∧
      ∃ l : List V, st.path v = some l ∧ (src :: l).Nodup ∧ l.getLastD src = v ∧
        walkWeight W src l = st.dist v ∧ ∀ x ∈ src :: l, x = v ∨ x ∈ st.settled

private theorem DijkstraInv.dist_ge {W D : Matrix V V (MinTropical R)} {src : V}
    {st : DijkstraState V R} (hD : IsShortestDistances W D)
    (hInv : DijkstraInv W D src st) (v : V) :
    D src v ≤ st.dist v := by
  rcases hInv.path_sound v with ⟨h0, _⟩ | ⟨_, l, _, _, hlast, hw, _⟩
  · rw [h0]
    exact le_zero _
  · rw [← hw]
    exact hlast ▸ le_walkWeight_of_isShortestDistances hD src l

private theorem DijkstraInv.cut {W D : Matrix V V (MinTropical R)} {src : V}
    {st : DijkstraState V R} (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D)
    (hInv : DijkstraInv W D src st) :
    ∀ (l : List V), l.getLastD src ∉ st.settled →
      ∃ x ∉ st.settled, st.dist x ≤ walkWeight W src l := by
  classical
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro hsrc
    exact ⟨src, hsrc, by rw [hInv.dist_src, walkWeight_nil]⟩
  | append_singleton p w ih =>
    intro hw_not
    have hlast_w : (p ++ [w]).getLastD src = w := by simp
    rw [hlast_w] at hw_not
    let a := p.getLastD src
    by_cases ha : a ∈ st.settled
    · refine ⟨w, hw_not, ?_⟩
      have hrel := hInv.relaxed a ha w
      have hex := hInv.exact_settled a ha
      have hwalk := le_walkWeight_of_isShortestDistances hD src p
      calc
        st.dist w ≤ st.dist a * W a w := hrel
        _ = D src a * W a w := by rw [hex]
        _ ≤ walkWeight W src p * W a w := mul_le_mul_left hwalk _
        _ = walkWeight W src (p ++ [w]) := by
            rw [walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one]
    · obtain ⟨x, hx_not, hx_le⟩ := ih ha
      refine ⟨x, hx_not, hx_le.trans ?_⟩
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one]
      exact le_mul_of_one_le_right' (hW a w)

private theorem DijkstraInv.eq_dist_of_done {W D : Matrix V V (MinTropical R)} {src : V}
    {st : DijkstraState V R} (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D)
    (hInv : DijkstraInv W D src st)
    (hdone : ∀ v : V, v ∈ st.settled ∨ st.dist v = 0) (v : V) :
    st.dist v = D src v := by
  classical
  by_cases hv : v ∈ st.settled
  · exact hInv.exact_settled v hv
  · have hv0 : st.dist v = 0 := (hdone v).resolve_left hv
    rw [hv0]
    refine (le_antisymm (le_zero (D src v)) ?_).symm
    refine (hD src v).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨x, hx_not, hx_le⟩ := hInv.cut hW hD l (hl.symm ▸ hv)
    have hx0 : st.dist x = 0 := (hdone x).resolve_left hx_not
    rwa [hx0] at hx_le

private theorem settled_eq_univ_of_length_le {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    {s : Finset V} (hcard : verts.length ≤ s.card) (v : V) : v ∈ s := by
  classical
  have hsub : s ⊆ verts.toFinset := fun x _ ↦ List.mem_toFinset.mpr (hverts x)
  have hle : verts.toFinset.card ≤ verts.length := List.toFinset_card_le verts
  have heq : s = verts.toFinset := Finset.eq_of_subset_of_card_le hsub (hle.trans hcard)
  rw [heq]
  exact List.mem_toFinset.mpr (hverts v)

variable [DecidableEq V]

private theorem dijkstraInv_init {W D : Matrix V V (MinTropical R)} {src : V} :
    DijkstraInv W D src (dijkstraInit src) where
  dist_src := by simp [dijkstraInit]
  exact_settled := by intro v hv; simp [dijkstraInit] at hv
  relaxed := by intro a ha; simp [dijkstraInit] at ha
  path_sound v := by
    by_cases hv : v = src
    · subst hv
      right
      refine ⟨Or.inl rfl, [], by simp [dijkstraInit], List.nodup_singleton _, rfl,
        by simp [dijkstraInit], ?_⟩
      intro x hx
      exact Or.inl (List.mem_singleton.mp hx)
    · left
      simp [dijkstraInit, hv]

private theorem DijkstraInv.step {W D : Matrix V V (MinTropical R)} {src : V}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D)
    {st : DijkstraState V R} (hInv : DijkstraInv W D src st) :
    DijkstraInv W D src (dijkstraStep W verts st) := by
  have hnc : NoNegCycle W := noNegCycle_of_nonneg hW
  unfold dijkstraStep
  cases hpick : pickMinUnsettled verts st.settled st.dist with
  | none => exact hInv
  | some u =>
    obtain ⟨_, hu_not, hu_ne, hu_min⟩ := pickMinUnsettled_eq_some hpick
    have hu_exact : st.dist u = D src u := by
      apply le_antisymm _ (hInv.dist_ge hD u)
      refine (hD src u).2 ?_
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨x, hx_not, hx_le⟩ := hInv.cut hW hD l (hl.symm ▸ hu_not)
      exact (hu_min x (hverts x) hx_not).trans hx_le
    have hpath_u : ∃ lᵤ : List V, st.path u = some lᵤ ∧ (src :: lᵤ).Nodup ∧
        lᵤ.getLastD src = u ∧ walkWeight W src lᵤ = st.dist u ∧
        ∀ x ∈ src :: lᵤ, x = u ∨ x ∈ st.settled := by
      rcases hInv.path_sound u with ⟨h0, _⟩ | ⟨_, hgood⟩
      · exact absurd h0 hu_ne
      · exact hgood
    obtain ⟨lᵤ, hpu, hnd_u, hlast_u, hwu, hmem_u⟩ := hpath_u
    have hD_le_edge : ∀ b : V, D src b ≤ st.dist u * W u b := by
      intro b
      rw [← hwu]
      have hwalk := le_walkWeight_of_isShortestDistances hD src (lᵤ ++ [b])
      simpa only [List.getLastD_append, List.getLastD_cons, List.getLastD_nil, walkWeight_append,
        hlast_u, walkWeight_cons, walkWeight_nil, mul_one] using hwalk
    have hsrc_not_lt : ¬ (src ∉ insert u st.settled ∧ st.dist u * W u src < st.dist src) := by
      intro h
      have hle : 1 ≤ st.dist u * W u src := by
        rw [← diag_eq_one_of_isShortestDistances hnc hD src]
        exact hD_le_edge src
      rw [hInv.dist_src] at h
      exact not_lt_of_ge hle h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hsrc_not_lt, ↓reduceIte]
      exact hInv.dist_src
    · intro v hv
      have hnot : ¬ (v ∉ insert u st.settled ∧ st.dist u * W u v < st.dist v) :=
        fun h ↦ h.1 hv
      simp only [hnot, ↓reduceIte]
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hu_exact
      · exact hInv.exact_settled v hv'
    · intro a ha b
      have ha_not : ¬ (a ∉ insert u st.settled ∧ st.dist u * W u a < st.dist a) :=
        fun h ↦ h.1 ha
      simp only [ha_not, ↓reduceIte]
      have hdist_le : (if b ∉ insert u st.settled ∧ st.dist u * W u b < st.dist b then
          st.dist u * W u b else st.dist b) ≤ st.dist b := by
        split_ifs with hb
        · exact le_of_lt hb.2
        · exact le_rfl
      rcases Finset.mem_insert.mp ha with ha_eq | ha'
      · rw [ha_eq]
        by_cases hb : b ∈ insert u st.settled
        · have hb_not : ¬ (b ∉ insert u st.settled ∧ st.dist u * W u b < st.dist b) :=
            fun h ↦ h.1 hb
          simp only [hb_not, ↓reduceIte]
          have hbe : st.dist b = D src b := by
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact hu_exact
            · exact hInv.exact_settled b hb'
          rw [hbe]
          exact hD_le_edge b
        · split_ifs with hlt
          · exact le_rfl
          · push Not at hlt
            exact hlt hb
      · exact hdist_le.trans (hInv.relaxed a ha' b)
    · intro v
      dsimp only
      split_ifs with hv
      · simp only [hpu, Option.map_some]
        right
        have hv_not_mem : v ∉ src :: lᵤ := by
          intro hmem
          rcases hmem_u v hmem with rfl | hset
          · exact hv.1 (Finset.mem_insert_self _ _)
          · exact hv.1 (Finset.mem_insert_of_mem hset)
        have hnd' : (src :: (lᵤ ++ [v])).Nodup := by
          have heq : src :: (lᵤ ++ [v]) = (src :: lᵤ) ++ [v] := rfl
          rw [heq, List.nodup_append]
          refine ⟨hnd_u, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton.mp hy]
          exact fun hxv ↦ hv_not_mem (hxv ▸ hx)
        have hne_new : st.dist u * W u v ≠ 0 :=
          ne_of_lt (lt_of_lt_of_le hv.2 (le_zero _))
        refine ⟨Or.inr hne_new, lᵤ ++ [v], rfl, hnd', by simp, ?_, ?_⟩
        · rw [walkWeight_append, hlast_u, hwu, walkWeight_cons, walkWeight_nil, mul_one]
        · intro x hx
          have heq : src :: (lᵤ ++ [v]) = (src :: lᵤ) ++ [v] := rfl
          rw [heq, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · right
            rcases hmem_u x hx' with rfl | hset
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hset
          · exact Or.inl rfl
      · rcases hInv.path_sound v with h0 | ⟨hne_v, l, hpl, hnd, hlast, hwl, hmem⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hne_v, l, hpl, hnd, hlast, hwl, fun x hx ↦ ?_⟩
          rcases hmem x hx with rfl | hset
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_insert_of_mem hset)

private theorem dijkstraInv_run {W D : Matrix V V (MinTropical R)} {src : V}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) (k : ℕ) :
    DijkstraInv W D src (dijkstraRun W verts src k) := by
  induction k with
  | zero => exact dijkstraInv_init
  | succ k ih => exact ih.step hverts hW hD

private theorem dijkstraInv_runUntil {W D : Matrix V V (MinTropical R)} {src dst : V}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) (k : ℕ) :
    DijkstraInv W D src (dijkstraRunUntil W verts src dst k) := by
  induction k with
  | zero => exact dijkstraInv_init
  | succ k ih =>
    unfold dijkstraRunUntil dijkstraStepUntil
    split_ifs
    · exact ih
    · exact ih.step hverts hW hD

private theorem dijkstraRun_progress (W : Matrix V V (MinTropical R)) (verts : List V)
    (src : V) (k : ℕ) :
    (∀ v ∈ verts, v ∈ (dijkstraRun W verts src k).settled ∨
      (dijkstraRun W verts src k).dist v = 0) ∨
    k ≤ (dijkstraRun W verts src k).settled.card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    unfold dijkstraRun dijkstraStep
    cases hpick : pickMinUnsettled verts (dijkstraRun W verts src k).settled
        (dijkstraRun W verts src k).dist with
    | none => exact Or.inl (pickMinUnsettled_eq_none hpick)
    | some u =>
      obtain ⟨_, hu_not, hu_ne, _⟩ := pickMinUnsettled_eq_some hpick
      rcases ih with hdone | hcard
      · exfalso
        have hu_mem : u ∈ verts := (pickMinUnsettled_eq_some hpick).1
        rcases hdone u hu_mem with hset | h0
        · exact hu_not hset
        · exact hu_ne h0
      · right
        simp only [Finset.card_insert_of_notMem hu_not]
        omega

private theorem dijkstraRunUntil_progress (W : Matrix V V (MinTropical R)) (verts : List V)
    (src dst : V) (k : ℕ) :
    dst ∈ (dijkstraRunUntil W verts src dst k).settled ∨
    (∀ v ∈ verts, v ∈ (dijkstraRunUntil W verts src dst k).settled ∨
      (dijkstraRunUntil W verts src dst k).dist v = 0) ∨
    k ≤ (dijkstraRunUntil W verts src dst k).settled.card := by
  induction k with
  | zero => exact Or.inr (Or.inr (Nat.zero_le _))
  | succ k ih =>
    unfold dijkstraRunUntil dijkstraStepUntil
    by_cases hdst : dst ∈ (dijkstraRunUntil W verts src dst k).settled
    · simp only [hdst, ↓reduceIte]
      exact Or.inl trivial
    · simp only [hdst, ↓reduceIte]
      unfold dijkstraStep
      cases hpick : pickMinUnsettled verts (dijkstraRunUntil W verts src dst k).settled
          (dijkstraRunUntil W verts src dst k).dist with
      | none => exact Or.inr (Or.inl (pickMinUnsettled_eq_none hpick))
      | some u =>
        obtain ⟨hu_mem, hu_not, hu_ne, _⟩ := pickMinUnsettled_eq_some hpick
        rcases ih with hdst' | hdone | hcard
        · exact absurd hdst' hdst
        · exfalso
          rcases hdone u hu_mem with hset | h0
          · exact hu_not hset
          · exact hu_ne h0
        · right
          right
          simp only [Finset.card_insert_of_notMem hu_not]
          omega

/-- **Correctness of `dijkstraOneToAll`**: on any graph with non-negative edge weights and any
complete vertex enumeration `verts`, one-to-all Dijkstra computes the exact shortest distances
from `src`. -/
theorem dijkstraOneToAll_eq {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) (src v : V) :
    dijkstraOneToAll W verts src v = D src v := by
  have hInv := dijkstraInv_run (src := src) hverts hW hD verts.length
  refine hInv.eq_dist_of_done hW hD (fun w ↦ ?_) v
  rcases dijkstraRun_progress W verts src verts.length with hdone | hcard
  · exact hdone w (hverts w)
  · exact Or.inl (settled_eq_univ_of_length_le hverts hcard w)

/-- **Correctness of early-exit `dijkstraOneToOne`**: on any graph with non-negative edge weights,
early-exit single-pair Dijkstra returns the exact shortest distance `D src dst`. -/
theorem dijkstraOneToOne_eq {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) (src dst : V) :
    dijkstraOneToOne W verts src dst = D src dst := by
  have hInv := dijkstraInv_runUntil (src := src) (dst := dst) hverts hW hD verts.length
  rcases dijkstraRunUntil_progress W verts src dst verts.length with hdst | hdone | hcard
  · exact hInv.exact_settled dst hdst
  · exact hInv.eq_dist_of_done hW hD (fun w ↦ hdone w (hverts w)) dst
  · exact hInv.exact_settled dst (settled_eq_univ_of_length_le hverts hcard dst)

/-- Whenever `dst ≠ src` is unreachable from `src` (`D src dst = 0`), `dijkstraShortestPath`
returns `none`. -/
theorem dijkstraShortestPath_eq_none_of_unreachable {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) {src dst : V}
    (hne : dst ≠ src) (h0 : D src dst = 0) :
    dijkstraShortestPath W verts src dst = none := by
  have hInv := dijkstraInv_runUntil (src := src) (dst := dst) hverts hW hD verts.length
  have hdist : (dijkstraRunUntil W verts src dst verts.length).dist dst = 0 :=
    (dijkstraOneToOne_eq hverts hW hD src dst).trans h0
  unfold dijkstraShortestPath
  rcases hInv.path_sound dst with ⟨_, hnone⟩ | ⟨hor, _⟩
  · simp [hnone]
  · rcases hor with hEq | hne0
    · exact absurd hEq hne
    · exact absurd hdist hne0

/-- For any nontrivial weight domain (`(1 : MinTropical R) ≠ 0`, i.e., `0 ≠ ⊤` in `R`),
`dijkstraShortestPath` returns `none` iff `dst` is unreachable from `src` (`D src dst = 0`). -/
theorem dijkstraShortestPath_eq_none_iff {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D)
    (hnt : (1 : MinTropical R) ≠ 0) (src dst : V) :
    dijkstraShortestPath W verts src dst = none ↔ D src dst = 0 := by
  have hInv := dijkstraInv_runUntil (src := src) (dst := dst) hverts hW hD verts.length
  have hdist : (dijkstraRunUntil W verts src dst verts.length).dist dst = D src dst :=
    dijkstraOneToOne_eq hverts hW hD src dst
  unfold dijkstraShortestPath
  rcases hInv.path_sound dst with ⟨h0, hnone⟩ | ⟨hor, l, hsome, _, _, _, _⟩
  · simp [hnone, ← hdist, h0]
  · constructor
    · intro h
      simp [hsome] at h
    · intro h0
      exfalso
      rcases hor with heq | hne0
      · rw [heq] at h0
        have hdiag : D src src = 1 :=
          diag_eq_one_of_isShortestDistances (noNegCycle_of_nonneg hW) hD src
        exact hnt (hdiag.symm.trans h0)
      · exact hne0 (hdist.trans h0)

omit [DecidableEq V] in
private theorem getLast?_cons_eq_some_getLastD :
    ∀ (a : V) (l : List V), (a :: l).getLast? = some (l.getLastD a)
  | _, [] => rfl
  | _, b :: rest => by
    rw [List.getLast?_cons_cons, List.getLastD_cons]
    exact getLast?_cons_eq_some_getLastD b rest

/-- **Correctness of `dijkstraShortestPath`**: whenever `dst` is reachable from `src`
(`D src dst ≠ 0`, or `dst = src`), `dijkstraShortestPath` returns `some p` where `p` is a simple
(`Nodup`) path starting at `src`, ending at `dst`, with optimal weight `D src dst`. -/
theorem dijkstraShortestPath_correct {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) {src dst : V}
    (hreach : D src dst ≠ 0) :
    ∃ p : List V, dijkstraShortestPath W verts src dst = some p ∧
      p.head? = some src ∧ p.getLast? = some dst ∧ p.Nodup ∧
      walkWeight W src p.tail = D src dst := by
  have hInv := dijkstraInv_runUntil (src := src) (dst := dst) hverts hW hD verts.length
  have hdist : (dijkstraRunUntil W verts src dst verts.length).dist dst = D src dst :=
    dijkstraOneToOne_eq hverts hW hD src dst
  rcases hInv.path_sound dst with ⟨h0, _⟩ | ⟨_, l, hsome, hnd, hlast, hwl, _⟩
  · exact absurd (hdist.symm.trans h0) hreach
  · refine ⟨src :: l, by simp [dijkstraShortestPath, hsome], rfl, ?_, hnd, ?_⟩
    · rw [getLast?_cons_eq_some_getLastD, hlast]
    · simp only [List.tail_cons, hwl, hdist]

/-- Any path `p` returned by `dijkstraShortestPath` is a valid simple shortest path from `src`
to `dst`. -/
theorem dijkstraShortestPath_of_some {W D : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hW : ∀ a b, 1 ≤ W a b) (hD : IsShortestDistances W D) {src dst : V} {p : List V}
    (hp : dijkstraShortestPath W verts src dst = some p) :
    p.head? = some src ∧ p.getLast? = some dst ∧ p.Nodup ∧
      walkWeight W src p.tail = D src dst := by
  have hInv := dijkstraInv_runUntil (src := src) (dst := dst) hverts hW hD verts.length
  have hdist : (dijkstraRunUntil W verts src dst verts.length).dist dst = D src dst :=
    dijkstraOneToOne_eq hverts hW hD src dst
  rcases hInv.path_sound dst with ⟨_, hnone⟩ | ⟨_, l, hsome, hnd, hlast, hwl, _⟩
  · simp [dijkstraShortestPath, hnone] at hp
  · simp only [dijkstraShortestPath, hsome, Option.map_some, Option.some.injEq] at hp
    subst hp
    refine ⟨rfl, ?_, hnd, by simp only [List.tail_cons, hwl, hdist]⟩
    rw [getLast?_cons_eq_some_getLastD, hlast]

end DijkstraCorrectness

end Papers.arxiv_2412_15122
