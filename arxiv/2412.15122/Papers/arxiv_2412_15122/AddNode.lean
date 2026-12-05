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
public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall

import Mathlib.Tactic.Ring

/-!
# APSP After Adding a Node (Section 3.1)

This module formalizes Section 3.1 (`main.tex:196-374`) of Gangli Liu,
*"Solving the all pairs shortest path problem after minor update of a large dense graph"*
(`arXiv:2412.15122`):

* **Theorem 1** (`\label{theorem2}`, `main.tex:203-218`):
  `theorem1_spd_from_new_prefix` (and tropical form `spd_from_added_node`).
* **Theorem 2** (`\label{theo_2_back}`, `main.tex:227-242`):
  `theorem2_spd_to_new_prefix` (and tropical form `spd_to_added_node`).
* **Corollary 1** (`\label{corollary1}`, `main.tex:248-261`):
  `corollary1_spd_from_added_node`.
* **Corollary 2** (`\label{corollary2}`, `main.tex:268-281`):
  `corollary2_spd_to_added_node`.
* **Theorem 3** (`\label{theorem3}`, `main.tex:286-306`):
  `theorem3_spd_update_prefix` (and tropical form `spd_between_old_of_add_node`).
* **Theorem 4** (`\label{theorem_spd_4}`, `main.tex:322-345`):
  `theorem4_unnecessary_node_prefix`.
* **Corollary 3** (`\label{corollary3}`, `main.tex:350-370`):
  `corollary3_unnecessary_removed_node`.
* **Warm-start node-addition APSP update** (`apspAddNode`, `isShortestDistances_apspAddNode`)
  and its `O(n^2)` arithmetic-query program (`apspAddNodeProgram`, `cost_apspAddNodeProgram`,
  `isShortestDistances_apspAddNodeProgram`), contrasted with cold-start
  `Cslib.Query.floydWarshall`.
-/

public section

open Cslib Cslib.Algorithms.ShortestPaths Cslib.Query MinTropical

namespace Papers.arxiv_2412_15122

section OptionAddNode

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type*}

/-- Canonical equivalence `Option (Fin n) ≃ Fin (n + 1)` mapping `none` to `Fin.last n` (the
`(n + 1)`-th node `G_{n+1}`) and `some i` to `i.castSucc` (node `G_i` in `G_{[1,n]}`). -/
def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => Fin.last n
    | some i => i.castSucc
  invFun j := if h : j.1 < n then some ⟨j.1, h⟩ else none
  left_inv
    | none => by simp
    | some i => by simp [i.2]
  right_inv j := by
    by_cases h : j.1 < n
    · simp [h]
    · have hlast : j = Fin.last n := Fin.ext <| by
        rw [Fin.val_last]
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.le_of_not_lt h)
      simp [hlast]

@[simp]
theorem optionFinEquiv_none (n : ℕ) : optionFinEquiv n none = Fin.last n := by
  simp [optionFinEquiv]

@[simp]
theorem optionFinEquiv_some (n : ℕ) (i : Fin n) : optionFinEquiv n (some i) = i.castSucc := by
  simp [optionFinEquiv]

private theorem untrop_min_eq (a b : MinTropical R) :
    untrop (min a b) = min (untrop a) (untrop b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (untrop_le_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (untrop_le_iff.mpr h)]

/-- Core forward add-node identity on `Option V`: the shortest distance from the newly added node
`none` to `some r` equals the tropical sum (minimum) over `t : V` of
`W' none (some t) * D t r`. -/
theorem spd_from_added_node [Fintype V]
    {W' D' : Matrix (Option V) (Option V) (MinTropical R)}
    {D : Matrix V V (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix some some) D)
    (hD' : IsShortestDistances W' D') (r : V) :
    D' none (some r) = ∑ t : V, W' none (some t) * D t r := by
  have hW : NoNegCycle (W'.submatrix some some) := noNegCycle_submatrix_fun hW' some
  apply le_antisymm
  · obtain ⟨t, -, hsum⟩ :=
      exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨r⟩) (fun t : V ↦ W' none (some t) * D t r)
    rw [hsum]
    rcases exists_nodup_walk_eq_of_isShortestDistances hW hD t r with h0 | ⟨l, _, hlast, hw⟩
    · rw [h0, mul_zero]
      exact le_zero _
    · have hwalk := le_walkWeight_of_isShortestDistances hD' none (some t :: l.map some)
      have hlast' : (some t :: l.map some).getLastD none = some r := by
        rw [List.getLastD_cons, List.getLastD_map, hlast]
      rw [hlast', walkWeight_cons, ← walkWeight_submatrix W' some t l, hw] at hwalk
      exact hwalk
  · refine (hD' none (some r)).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨l', hnd, hlast', hw'⟩ := exists_nodup_walk hW' none l
    have hlast_r : l'.getLastD none = some r := hlast'.trans hl
    cases l' with
    | nil =>
      simp only [List.getLastD_nil, reduceCtorEq] at hlast_r
    | cons v rest =>
      have hnone : none ∉ v :: rest := (List.nodup_cons.mp hnd).1
      cases v with
      | none => exact absurd List.mem_cons_self hnone
      | some t =>
        have hmem : ∀ x ∈ rest, ∃ y : V, some y = x := by
          intro x hx
          cases x with
          | none => exact absurd (List.mem_cons_of_mem _ hx) hnone
          | some y => exact ⟨y, rfl⟩
        obtain ⟨rest', hmap, hw_sub⟩ := exists_walk_lift (W := W') t rest hmem
        have hrest_last : rest'.getLastD t = r := by
          apply Option.some_injective
          rw [← List.getLastD_map (f := some), hmap]
          simpa only [List.getLastD_cons] using hlast_r
        have hDt : D t r ≤ walkWeight (W'.submatrix some some) t rest' :=
          hrest_last ▸ le_walkWeight_of_isShortestDistances hD t rest'
        calc
          ∑ s : V, W' none (some s) * D s r
              ≤ W' none (some t) * D t r := sum_le_of_mem _ (Finset.mem_univ t)
          _ ≤ W' none (some t) * walkWeight (W'.submatrix some some) t rest' :=
              mul_le_mul_right hDt _
          _ = walkWeight W' none (some t :: rest) := by rw [walkWeight_cons, hw_sub]
          _ ≤ walkWeight W' none l := hw'

/-- Core backward add-node identity on `Option V`: the shortest distance from `some r` to the
newly added node `none` equals the tropical sum (minimum) over `t : V` of
`D r t * W' (some t) none`. -/
theorem spd_to_added_node [Fintype V]
    {W' D' : Matrix (Option V) (Option V) (MinTropical R)}
    {D : Matrix V V (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix some some) D)
    (hD' : IsShortestDistances W' D') (r : V) :
    D' (some r) none = ∑ t : V, D r t * W' (some t) none := by
  have hW : NoNegCycle (W'.submatrix some some) := noNegCycle_submatrix_fun hW' some
  apply le_antisymm
  · obtain ⟨t, -, hsum⟩ :=
      exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨r⟩) (fun t : V ↦ D r t * W' (some t) none)
    rw [hsum]
    rcases exists_nodup_walk_eq_of_isShortestDistances hW hD r t with h0 | ⟨l, _, hlast, hw⟩
    · rw [h0, zero_mul]
      exact le_zero _
    · have hwalk := le_walkWeight_of_isShortestDistances hD' (some r) (l.map some ++ [none])
      have hlast_p : (l.map some).getLastD (some r) = some t := by
        rw [List.getLastD_map, hlast]
      rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil, walkWeight_append,
        hlast_p, ← walkWeight_submatrix W' some r l, hw, walkWeight_cons, walkWeight_nil,
        mul_one] at hwalk
      exact hwalk
  · refine (hD' (some r) none).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨l', hnd, hlast', hw'⟩ := exists_nodup_walk hW' (some r) l
    have hlast_none : l'.getLastD (some r) = none := hlast'.trans hl
    rcases List.eq_nil_or_concat l' with rfl | ⟨p, last, rfl⟩
    · simp only [List.getLastD_nil, reduceCtorEq] at hlast_none
    · have hlast_eq : last = none := by
        simpa only [List.concat_eq_append, List.getLastD_append, List.getLastD_cons,
          List.getLastD_nil] using hlast_none
      subst hlast_eq
      rw [List.concat_eq_append] at hnd hw'
      have hnd_tail : (p ++ [none]).Nodup := (List.nodup_cons.mp hnd).2
      have hnone_not_mem : none ∉ p := by
        intro hmem
        exact (List.nodup_append.mp hnd_tail).2.2 none hmem none List.mem_cons_self rfl
      have hmem : ∀ x ∈ p, ∃ y : V, some y = x := by
        intro x hx
        cases x with
        | none => exact absurd hx hnone_not_mem
        | some y => exact ⟨y, rfl⟩
      obtain ⟨p', hmap, hw_sub⟩ := exists_walk_lift (W := W') r p hmem
      let t : V := p'.getLastD r
      have hplast : p.getLastD (some r) = some t := by
        rw [← hmap, List.getLastD_map]
      have hDt : D r t ≤ walkWeight (W'.submatrix some some) r p' :=
        le_walkWeight_of_isShortestDistances hD r p'
      calc
        ∑ s : V, D r s * W' (some s) none
            ≤ D r t * W' (some t) none := sum_le_of_mem _ (Finset.mem_univ t)
        _ ≤ walkWeight (W'.submatrix some some) r p' * W' (some t) none :=
            mul_le_mul_left hDt _
        _ = walkWeight W' (some r) (p ++ [none]) := by
            rw [walkWeight_append, hplast, hw_sub, walkWeight_cons, walkWeight_nil, mul_one]
        _ ≤ walkWeight W' (some r) l := hw'

/-- Core old-pair update identity on `Option V`: for `i, j : V`,
`D' (some i) (some j) = min (D i j) (D' (some i) none * D' none (some j))`. -/
theorem spd_between_old_of_add_node [Finite V]
    {W' D' : Matrix (Option V) (Option V) (MinTropical R)}
    {D : Matrix V V (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix some some) D)
    (hD' : IsShortestDistances W' D') (i j : V) :
    D' (some i) (some j) = min (D i j) (D' (some i) none * D' none (some j)) := by
  apply le_antisymm
  · exact le_min
      (le_submatrix_of_isShortestDistances some hD' hD i j)
      (triangle_of_isShortestDistances hW' hD' (some i) none (some j))
  · refine (hD' (some i) (some j)).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    by_cases hmem : none ∈ l
    · obtain ⟨s, u, rfl⟩ := List.append_of_mem hmem
      have hs_last : (s ++ [none]).getLastD (some i) = none := by
        rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
      have hu_last : u.getLastD none = some j := by
        rw [List.append_cons, List.getLastD_append, hs_last] at hl
        exact hl
      have h1 : D' (some i) none ≤ walkWeight W' (some i) (s ++ [none]) := by
        have h := le_walkWeight_of_isShortestDistances hD' (some i) (s ++ [none])
        rwa [hs_last] at h
      have h2 : D' none (some j) ≤ walkWeight W' none u := by
        have h := le_walkWeight_of_isShortestDistances hD' none u
        rwa [hu_last] at h
      calc
        min (D i j) (D' (some i) none * D' none (some j))
            ≤ D' (some i) none * D' none (some j) := min_le_right _ _
        _ ≤ walkWeight W' (some i) (s ++ [none]) * walkWeight W' none u := mul_le_mul' h1 h2
        _ = walkWeight W' (some i) ((s ++ [none]) ++ u) := by
            rw [walkWeight_append W' (some i) (s ++ [none]) u, hs_last]
        _ = walkWeight W' (some i) (s ++ none :: u) := by
            rw [List.append_assoc, List.singleton_append]
    · have hlift_mem : ∀ x ∈ l, ∃ y : V, some y = x := by
        intro x hx
        cases x with
        | none => exact absurd hx hmem
        | some y => exact ⟨y, rfl⟩
      obtain ⟨l', hmap, hw_sub⟩ := exists_walk_lift (W := W') i l hlift_mem
      have hlast' : l'.getLastD i = j := by
        apply Option.some_injective
        rw [← List.getLastD_map (f := some), hmap, hl]
      calc
        min (D i j) (D' (some i) none * D' none (some j))
            ≤ D i j := min_le_left _ _
        _ ≤ walkWeight (W'.submatrix some some) i l' :=
            hlast' ▸ le_walkWeight_of_isShortestDistances hD i l'
        _ = walkWeight W' (some i) l := hw_sub

/-- Core strict-inequality invariance on `Option V`: if the shortest distance between `i` and `j`
in `W'` is strictly less than the shortest distance through `none`, then removing `none` does not
affect `SPD(i, j)`. -/
theorem spd_eq_of_lt_through_added_node [Finite V]
    {W' D' : Matrix (Option V) (Option V) (MinTropical R)}
    {D : Matrix V V (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix some some) D)
    (hD' : IsShortestDistances W' D') {i j : V}
    (hlt : D' (some i) (some j) < D' (some i) none * D' none (some j)) :
    D' (some i) (some j) = D i j := by
  have hmin := spd_between_old_of_add_node hW' hD hD' i j
  rw [hmin] at hlt ⊢
  rcases min_cases (D i j) (D' (some i) none * D' none (some j)) with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact heq
  · rw [heq] at hlt
    exact absurd hlt (lt_irrefl _)

end OptionAddNode

section PaperTheorems

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- **Theorem 1** (`\label{theorem2}`, `main.tex:203-218`):
For `r ∈ {1, …, n}`, let `f(t) = d(G_{n+1}, G_t) + SPD(G_t, G_r | G_{[1,n]})` for
`t ∈ {1, …, n}`. Then `SPD(G_{n+1}, G_r | G_{[1,n+1]}) = min { f(t) | t ∈ {1, …, n} }`. -/
theorem theorem1_spd_from_new_prefix {N n : ℕ} (hn : n < N)
    {W : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : NoNegCycle (prefixSubgraph W (n + 1) hn))
    {Dₙ : Matrix (Fin n) (Fin n) (MinTropical R)}
    {Dₙ₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MinTropical R)}
    (hDₙ : IsShortestDistances (prefixSubgraph W n hn.le) Dₙ)
    (hDₙ₁ : IsShortestDistances (prefixSubgraph W (n + 1) hn) Dₙ₁)
    (r : Fin n) :
    untrop (Dₙ₁ (Fin.last n) r.castSucc) =
      (Finset.univ.image (fun t : Fin n ↦
        untrop (W ⟨n, hn⟩ (Fin.castLE hn.le t)) + untrop (Dₙ t r))).min'
        (Finset.image_nonempty.mpr ⟨r, Finset.mem_univ r⟩) := by
  let e := optionFinEquiv n
  have hW' : NoNegCycle ((prefixSubgraph W (n + 1) hn).submatrix e e) :=
    hW.submatrix e
  have hD' : IsShortestDistances ((prefixSubgraph W (n + 1) hn).submatrix e e)
      (Dₙ₁.submatrix e e) :=
    hDₙ₁.submatrix e
  have hsub : ((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some =
      prefixSubgraph W n hn.le := by
    ext i j
    simp [e]
  have hD_sub : IsShortestDistances
      (((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some) Dₙ := by
    rwa [hsub]
  have hcore := spd_from_added_node hW' hD_sub hD' r
  have hlhs : (Dₙ₁.submatrix e e) none (some r) = Dₙ₁ (Fin.last n) r.castSucc := by
    simp [e]
  rw [hlhs] at hcore
  have hlast_cast : Fin.castLE hn (Fin.last n) = ⟨n, hn⟩ := Fin.ext rfl
  have hrhs : (∑ t : Fin n, ((prefixSubgraph W (n + 1) hn).submatrix e e) none (some t) * Dₙ t r) =
      ∑ t : Fin n, W ⟨n, hn⟩ (Fin.castLE hn.le t) * Dₙ t r := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [e, hlast_cast]
  rw [hrhs] at hcore
  rw [hcore, ← min'_image_eq_untrop_sum ⟨r, Finset.mem_univ r⟩]
  rfl

/-- **Theorem 2** (`\label{theo_2_back}`, `main.tex:227-242`):
For `r ∈ {1, …, n}`, let `f(t) = SPD(G_r, G_t | G_{[1,n]}) + d(G_t, G_{n+1})` for
`t ∈ {1, …, n}`. Then `SPD(G_r, G_{n+1} | G_{[1,n+1]}) = min { f(t) | t ∈ {1, …, n} }`. -/
theorem theorem2_spd_to_new_prefix {N n : ℕ} (hn : n < N)
    {W : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : NoNegCycle (prefixSubgraph W (n + 1) hn))
    {Dₙ : Matrix (Fin n) (Fin n) (MinTropical R)}
    {Dₙ₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MinTropical R)}
    (hDₙ : IsShortestDistances (prefixSubgraph W n hn.le) Dₙ)
    (hDₙ₁ : IsShortestDistances (prefixSubgraph W (n + 1) hn) Dₙ₁)
    (r : Fin n) :
    untrop (Dₙ₁ r.castSucc (Fin.last n)) =
      (Finset.univ.image (fun t : Fin n ↦
        untrop (Dₙ r t) + untrop (W (Fin.castLE hn.le t) ⟨n, hn⟩))).min'
        (Finset.image_nonempty.mpr ⟨r, Finset.mem_univ r⟩) := by
  let e := optionFinEquiv n
  have hW' : NoNegCycle ((prefixSubgraph W (n + 1) hn).submatrix e e) :=
    hW.submatrix e
  have hD' : IsShortestDistances ((prefixSubgraph W (n + 1) hn).submatrix e e)
      (Dₙ₁.submatrix e e) :=
    hDₙ₁.submatrix e
  have hsub : ((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some =
      prefixSubgraph W n hn.le := by
    ext i j
    simp [e]
  have hD_sub : IsShortestDistances
      (((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some) Dₙ := by
    rwa [hsub]
  have hcore := spd_to_added_node hW' hD_sub hD' r
  have hlhs : (Dₙ₁.submatrix e e) (some r) none = Dₙ₁ r.castSucc (Fin.last n) := by
    simp [e]
  rw [hlhs] at hcore
  have hlast_cast : Fin.castLE hn (Fin.last n) = ⟨n, hn⟩ := Fin.ext rfl
  have hrhs : (∑ t : Fin n, Dₙ r t * ((prefixSubgraph W (n + 1) hn).submatrix e e) (some t) none) =
      ∑ t : Fin n, Dₙ r t * W (Fin.castLE hn.le t) ⟨n, hn⟩ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [e, hlast_cast]
  rw [hrhs] at hcore
  rw [hcore, ← min'_image_eq_untrop_sum ⟨r, Finset.mem_univ r⟩]
  rfl

/-- **Corollary 1** (`\label{corollary1}`, `main.tex:248-261`):
For `G + p` (modelled by `addNodeGraph W outW inW selfW` on `Option V`) and `r ∈ V`,
`SPD(p, G_r | G + p) = min { d(p, G_t) + SPD(G_t, G_r | G) | t ∈ V }`. -/
theorem corollary1_spd_from_added_node {V : Type*} [Fintype V]
    {W D : Matrix V V (MinTropical R)} {outW inW : V → MinTropical R} {selfW : MinTropical R}
    {D' : Matrix (Option V) (Option V) (MinTropical R)}
    (hW' : NoNegCycle (addNodeGraph W outW inW selfW))
    (hD : IsShortestDistances W D)
    (hD' : IsShortestDistances (addNodeGraph W outW inW selfW) D')
    (r : V) :
    untrop (D' none (some r)) =
      (Finset.univ.image (fun t : V ↦ untrop (outW t) + untrop (D t r))).min'
        (Finset.image_nonempty.mpr ⟨r, Finset.mem_univ r⟩) := by
  have hD_sub : IsShortestDistances ((addNodeGraph W outW inW selfW).submatrix some some) D := by
    rwa [addNodeGraph_submatrix_some]
  have hcore := spd_from_added_node hW' hD_sub hD' r
  rw [hcore, ← min'_image_eq_untrop_sum ⟨r, Finset.mem_univ r⟩]
  simp only [addNodeGraph_none_some, untrop_mul]

/-- **Corollary 2** (`\label{corollary2}`, `main.tex:268-281`):
For `G + p` (modelled by `addNodeGraph W outW inW selfW` on `Option V`) and `r ∈ V`,
`SPD(G_r, p | G + p) = min { SPD(G_r, G_t | G) + d(G_t, p) | t ∈ V }`. -/
theorem corollary2_spd_to_added_node {V : Type*} [Fintype V]
    {W D : Matrix V V (MinTropical R)} {outW inW : V → MinTropical R} {selfW : MinTropical R}
    {D' : Matrix (Option V) (Option V) (MinTropical R)}
    (hW' : NoNegCycle (addNodeGraph W outW inW selfW))
    (hD : IsShortestDistances W D)
    (hD' : IsShortestDistances (addNodeGraph W outW inW selfW) D')
    (r : V) :
    untrop (D' (some r) none) =
      (Finset.univ.image (fun t : V ↦ untrop (D r t) + untrop (inW t))).min'
        (Finset.image_nonempty.mpr ⟨r, Finset.mem_univ r⟩) := by
  have hD_sub : IsShortestDistances ((addNodeGraph W outW inW selfW).submatrix some some) D := by
    rwa [addNodeGraph_submatrix_some]
  have hcore := spd_to_added_node hW' hD_sub hD' r
  rw [hcore, ← min'_image_eq_untrop_sum ⟨r, Finset.mem_univ r⟩]
  simp only [addNodeGraph_some_none, untrop_mul]

/-- **Theorem 3** (`\label{theorem3}`, `main.tex:286-306`):
For `i, j ∈ {1, …, n}`, let `x₁ = SPD(G_i, G_j | G_{[1,n]})`,
`t₁ = SPD(G_i, G_{n+1} | G_{[1,n+1]})`, `t₂ = SPD(G_{n+1}, G_j | G_{[1,n+1]})`, and
`x₂ = t₁ + t₂`. Then `SPD(G_i, G_j | G_{[1,n+1]}) = min(x₁, x₂)`. -/
theorem theorem3_spd_update_prefix {N n : ℕ} (hn : n < N)
    {W : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : NoNegCycle (prefixSubgraph W (n + 1) hn))
    {Dₙ : Matrix (Fin n) (Fin n) (MinTropical R)}
    {Dₙ₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MinTropical R)}
    (hDₙ : IsShortestDistances (prefixSubgraph W n hn.le) Dₙ)
    (hDₙ₁ : IsShortestDistances (prefixSubgraph W (n + 1) hn) Dₙ₁)
    (i j : Fin n) :
    untrop (Dₙ₁ i.castSucc j.castSucc) =
      min (untrop (Dₙ i j))
        (untrop (Dₙ₁ i.castSucc (Fin.last n)) + untrop (Dₙ₁ (Fin.last n) j.castSucc)) := by
  let e := optionFinEquiv n
  have hW' : NoNegCycle ((prefixSubgraph W (n + 1) hn).submatrix e e) := hW.submatrix e
  have hD' : IsShortestDistances ((prefixSubgraph W (n + 1) hn).submatrix e e)
      (Dₙ₁.submatrix e e) := hDₙ₁.submatrix e
  have hsub : ((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some =
      prefixSubgraph W n hn.le := by
    ext a b
    simp [e]
  have hD_sub : IsShortestDistances
      (((prefixSubgraph W (n + 1) hn).submatrix e e).submatrix some some) Dₙ := by
    rwa [hsub]
  have hcore := spd_between_old_of_add_node hW' hD_sub hD' i j
  have hres := congrArg untrop hcore
  simpa only [Matrix.submatrix_apply, optionFinEquiv_some, optionFinEquiv_none, untrop_min_eq,
    untrop_mul, e] using hres

/-- **Theorem 4** (`\label{theorem_spd_4}`, `main.tex:322-345`):
For `i, j ∈ {1, …, n}`, if
`SPD(G_i, G_j | G_{[1,n+1]}) < SPD(G_i, G_{n+1} | G_{[1,n+1]}) + SPD(G_{n+1}, G_j | G_{[1,n+1]})`,
then `SPD(G_i, G_j | G_{[1,n+1]}) = SPD(G_i, G_j | G_{[1,n]})`. -/
theorem theorem4_unnecessary_node_prefix {N n : ℕ} (hn : n < N)
    {W : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : NoNegCycle (prefixSubgraph W (n + 1) hn))
    {Dₙ : Matrix (Fin n) (Fin n) (MinTropical R)}
    {Dₙ₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MinTropical R)}
    (hDₙ : IsShortestDistances (prefixSubgraph W n hn.le) Dₙ)
    (hDₙ₁ : IsShortestDistances (prefixSubgraph W (n + 1) hn) Dₙ₁)
    (i j : Fin n)
    (hlt : untrop (Dₙ₁ i.castSucc j.castSucc) <
      untrop (Dₙ₁ i.castSucc (Fin.last n)) + untrop (Dₙ₁ (Fin.last n) j.castSucc)) :
    Dₙ₁ i.castSucc j.castSucc = Dₙ i j := by
  apply untrop_injective
  have hmin := theorem3_spd_update_prefix hn hW hDₙ hDₙ₁ i j
  rw [hmin] at hlt ⊢
  rcases min_cases (untrop (Dₙ i j))
      (untrop (Dₙ₁ i.castSucc (Fin.last n)) + untrop (Dₙ₁ (Fin.last n) j.castSucc)) with
    ⟨heq, _⟩ | ⟨heq, _⟩
  · exact heq
  · rw [heq] at hlt
    exact absurd hlt (lt_irrefl _)

/-- **Corollary 3** (`\label{corollary3}`, `main.tex:350-370`):
For `i, j, k ∈ V` with `i ≠ k` and `j ≠ k`, if
`SPD(G_i, G_j | G) < SPD(G_i, G_k | G) + SPD(G_k, G_j | G)`, then
`SPD(G_i, G_j | G) = SPD(G_i, G_j | G - G_k)`. -/
theorem corollary3_unnecessary_removed_node {V : Type*} [Finite V]
    {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D)
    {i j k : V} (hi : i ≠ k) (hj : j ≠ k)
    {Drem : Matrix {v : V // v ≠ k} {v : V // v ≠ k} (MinTropical R)}
    (hDrem : IsShortestDistances (removeNodeGraph W k) Drem)
    (hlt : untrop (D i j) < untrop (D i k) + untrop (D k j)) :
    D i j = Drem ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  let e := optionRemoveEquiv k
  have hW' : NoNegCycle (W.submatrix e e) := hW.submatrix e
  have hD' : IsShortestDistances (W.submatrix e e) (D.submatrix e e) := hD.submatrix e
  have hsub : (W.submatrix e e).submatrix some some = removeNodeGraph W k := by
    ext a b
    simp [e]
  have hD_sub : IsShortestDistances ((W.submatrix e e).submatrix some some) Drem := by
    rwa [hsub]
  have hlt' : (D.submatrix e e) (some ⟨i, hi⟩) (some ⟨j, hj⟩) <
      (D.submatrix e e) (some ⟨i, hi⟩) none * (D.submatrix e e) none (some ⟨j, hj⟩) := by
    rw [← untrop_lt_iff]
    simpa only [Matrix.submatrix_apply, optionRemoveEquiv_some, optionRemoveEquiv_none,
      untrop_mul, e] using hlt
  have hcore := spd_eq_of_lt_through_added_node hW' hD_sub hD' hlt'
  simpa only [Matrix.submatrix_apply, optionRemoveEquiv_some, e] using hcore

end PaperTheorems

section WarmStartAddNode

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- Warm-start APSP update after adding a single node `none` to `G` (Section 3.1,
`main.tex:200`, `501`, `568`), computing the new row and column via Corollaries 1 & 2 and
updating all old pairs via Theorem 3. -/
def apspAddNode {V : Type*} [Fintype V]
    (W' : Matrix (Option V) (Option V) (MinTropical R))
    (D : Matrix V V (MinTropical R)) :
    Matrix (Option V) (Option V) (MinTropical R) :=
  let fromNew : V → MinTropical R := fun r ↦ ∑ t : V, W' none (some t) * D t r
  let toNew : V → MinTropical R := fun r ↦ ∑ t : V, D r t * W' (some t) none
  fun u v ↦ match u, v with
    | none, none => 1
    | none, some r => fromNew r
    | some r, none => toNew r
    | some i, some j => min (D i j) (toNew i * fromNew j)

/-- **Correctness of warm-start node addition (`apspAddNode`)**: given `NoNegCycle W'` and the
precomputed APSP matrix `D` of `W'.submatrix some some`, `apspAddNode W' D` is the exact
shortest-distance matrix of `W'`. -/
theorem isShortestDistances_apspAddNode {V : Type*} [Fintype V]
    {W' : Matrix (Option V) (Option V) (MinTropical R)}
    {D : Matrix V V (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix some some) D) :
    IsShortestDistances W' (apspAddNode W' D) := by
  classical
  have hD' : IsShortestDistances W' ((1 + W') ^ (Fintype.card (Option V) - 1)) :=
    isShortestDistances_one_add_pow hW' le_rfl
  suffices h : apspAddNode W' D = (1 + W') ^ (Fintype.card (Option V) - 1) by
    rwa [h]
  ext u v
  cases u with
  | none =>
    cases v with
    | none =>
      simpa [apspAddNode] using (diag_eq_one_of_isShortestDistances hW' hD' none).symm
    | some r =>
      simpa [apspAddNode] using (spd_from_added_node hW' hD hD' r).symm
  | some i =>
    cases v with
    | none =>
      simpa [apspAddNode] using (spd_to_added_node hW' hD hD' i).symm
    | some j =>
      have hfrom := spd_from_added_node hW' hD hD' j
      have hto := spd_to_added_node hW' hD hD' i
      have hbet := spd_between_old_of_add_node hW' hD hD' i j
      simpa only [apspAddNode, ← hfrom, ← hto] using hbet.symm

end WarmStartAddNode

section QueryComplexityAddNode

/-- Arithmetic-query fold computing a tropical dot product `∑ t : Fin n, a t * b t`
using exactly `n` multiplications and `n` additions. -/
def tropicalDotProgram {S : Type} [Zero S] (n : ℕ) (a b : Fin n → S) :
    FreeM (ArithQuery S) S :=
  (List.finRange n).foldlM
    (fun acc t ↦ do
      let p ← ArithQuery.doMul (a t) (b t)
      ArithQuery.doAdd acc p)
    0

/-- Query cost of `tropicalDotProgram`: `n` multiplications and `n` additions. -/
theorem cost_tropicalDotProgram {S : Type} [Zero S]
    (oracle : {ι : Type} → ArithQuery S ι → ι) (cAdd cMul n : ℕ) (a b : Fin n → S) :
    (tropicalDotProgram n a b).cost oracle (ArithQuery.weight cAdd cMul) =
      n * (cAdd + cMul) := by
  have hstep : ∀ (acc : S) (t : Fin n),
      (do
        let p ← ArithQuery.doMul (a t) (b t)
        ArithQuery.doAdd acc p).cost oracle (ArithQuery.weight cAdd cMul) = cMul + cAdd := by
    intro acc t
    simp [ArithQuery.doMul, ArithQuery.doAdd, ArithQuery.weight]
  rw [tropicalDotProgram, FreeM.cost_foldlM oracle _ _ (cMul + cAdd) hstep,
    List.length_finRange, smul_eq_mul]
  ring

/-- Evaluation of `tropicalDotProgram` under an honest tropical oracle. -/
theorem eval_tropicalDotProgram {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → ArithQuery (MinTropical R) ι → ι)
    (hadd : ∀ x y, oracle (.add x y) = x + y)
    (hmul : ∀ x y, oracle (.mul x y) = x * y)
    (n : ℕ) (a b : Fin n → MinTropical R) :
    (tropicalDotProgram n a b).eval oracle = ∑ t : Fin n, a t * b t := by
  rw [tropicalDotProgram, FreeM.eval_foldlM oracle _
    (fun acc t ↦ acc + a t * b t)
    (fun acc t ↦ by simp [ArithQuery.doMul, ArithQuery.doAdd, hmul, hadd])]
  have hfold : ∀ (l : List (Fin n)) (init : MinTropical R),
      l.foldl (fun acc t ↦ acc + a t * b t) init = init + (l.map fun t ↦ a t * b t).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext t
  simp

/-- Warm-start node-addition APSP algorithm as an arithmetic query program on `Fin (n + 1)`
(`main.tex:200, 501`), taking the extended weight matrix `W'` on `Fin (n + 1)` and precomputed
APSP matrix `D` on `Fin n`. -/
def apspAddNodeProgram {S : Type} [Zero S] [One S] (n : ℕ)
    (W' : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (D : Matrix (Fin n) (Fin n) S) :
    FreeM (ArithQuery S) (Matrix (Fin (n + 1)) (Fin (n + 1)) S) := do
  let fromNew ← FreeM.tabulate n fun r ↦
    tropicalDotProgram n (fun t ↦ W' (Fin.last n) t.castSucc) (fun t ↦ D t r)
  let toNew ← FreeM.tabulate n fun r ↦
    tropicalDotProgram n (fun t ↦ D r t) (fun t ↦ W' t.castSucc (Fin.last n))
  let oldMat ← FreeM.tabulateMatrix n fun i j ↦ do
    let through ← ArithQuery.doMul (toNew i) (fromNew j)
    ArithQuery.doAdd (D i j) through
  return Matrix.of fun u v ↦
    match (optionFinEquiv n).symm u, (optionFinEquiv n).symm v with
    | none, none => 1
    | none, some r => fromNew r
    | some r, none => toNew r
    | some i, some j => oldMat i j

/-- **Worst-case `O(n^2)` complexity of warm-start node addition** (`main.tex:200, 501`):
`apspAddNodeProgram` makes exactly `3 * n ^ 2` multiplications and `3 * n ^ 2` additions,
strictly quadratic in `n` (compared to `(n + 1) ^ 3` for cold-start `Cslib.Query.floydWarshall`). -/
theorem cost_apspAddNodeProgram {S : Type} [Zero S] [One S]
    (oracle : {ι : Type} → ArithQuery S ι → ι) (cAdd cMul n : ℕ)
    (W' : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (D : Matrix (Fin n) (Fin n) S) :
    (apspAddNodeProgram n W' D).cost oracle (ArithQuery.weight cAdd cMul) =
      3 * n ^ 2 * (cAdd + cMul) := by
  simp only [apspAddNodeProgram, FreeM.cost_bind, FreeM.cost_pure, FreeM.cost_tabulate,
    FreeM.cost_tabulateMatrix, cost_tropicalDotProgram, FreeM.cost_lift, ArithQuery.doMul,
    ArithQuery.doAdd, ArithQuery.weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, add_zero]
  ring

/-- **Correctness of `apspAddNodeProgram`**: under an honest tropical oracle,
`apspAddNodeProgram` returns the exact shortest-distance matrix of `W'`. -/
theorem isShortestDistances_apspAddNodeProgram {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → ArithQuery (MinTropical R) ι → ι)
    (hadd : ∀ x y, oracle (.add x y) = x + y)
    (hmul : ∀ x y, oracle (.mul x y) = x * y)
    {n : ℕ} {W' : Matrix (Fin (n + 1)) (Fin (n + 1)) (MinTropical R)}
    {D : Matrix (Fin n) (Fin n) (MinTropical R)}
    (hW' : NoNegCycle W')
    (hD : IsShortestDistances (W'.submatrix Fin.castSucc Fin.castSucc) D) :
    IsShortestDistances W' ((apspAddNodeProgram n W' D).eval oracle) := by
  let e := optionFinEquiv n
  have hW_opt : NoNegCycle (W'.submatrix e e) := hW'.submatrix e
  have hsub : (W'.submatrix e e).submatrix some some = W'.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    simp [e]
  have hD_opt : IsShortestDistances ((W'.submatrix e e).submatrix some some) D := by
    rwa [hsub]
  have hapsp : IsShortestDistances (W'.submatrix e e) (apspAddNode (W'.submatrix e e) D) :=
    isShortestDistances_apspAddNode hW_opt hD_opt
  have hback : IsShortestDistances ((W'.submatrix e e).submatrix e.symm e.symm)
      ((apspAddNode (W'.submatrix e e) D).submatrix e.symm e.symm) :=
    hapsp.submatrix e.symm
  have hW_id : (W'.submatrix e e).submatrix e.symm e.symm = W' := by
    ext i j
    simp
  rw [hW_id] at hback
  suffices heq : (apspAddNodeProgram n W' D).eval oracle =
      (apspAddNode (W'.submatrix e e) D).submatrix e.symm e.symm by
    rwa [heq]
  ext u v
  simp only [apspAddNodeProgram, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_tabulate,
    FreeM.eval_tabulateMatrix, eval_tropicalDotProgram oracle hadd hmul, FreeM.eval_lift,
    ArithQuery.doMul, ArithQuery.doAdd, hmul, hadd, Matrix.of_apply, Matrix.submatrix_apply]
  cases hu : e.symm u <;> cases hv : e.symm v <;>
    simp only [apspAddNode, Matrix.submatrix_apply, optionFinEquiv_none, optionFinEquiv_some, e]
  · apply untrop_injective
    rw [untrop_add, untrop_min_eq]

end QueryComplexityAddNode

end Papers.arxiv_2412_15122
