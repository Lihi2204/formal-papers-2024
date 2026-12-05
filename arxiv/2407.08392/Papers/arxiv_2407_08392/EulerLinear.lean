module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Linear-Time Zipper Hierholzer Euler Circuit Algorithm (`arXiv:2407.08392`)

Implements `zipperEulerCircuit` in `TimeM ℕ`: a linear-time `O(|H|)` version of Hierholzer's
algorithm on loopless finite multigraphs over `Fin n`, producing a genuine
`Cslib.Algorithms.Lean.Euler.IsEulerCircuit H u w`.

## Main definitions

* `Papers.arxiv_2407_08392.zipperEulerCircuit`: linear-time `O(|H|)` Euler circuit construction
  in `TimeM ℕ`.

## Main results

* `zipperEulerCircuit_isEulerCircuit`: when every vertex has even degree in `H`, `H` has no
  self-loops, and every edge is connected to `u`, `zipperEulerCircuit H u` returns an
  `IsEulerCircuit H u`.
* `zipperEulerCircuit_time_le`: runs in `≤ 12 * H.length + 6` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler

/-! ### Indexed adjacency structure and remaining-edge multigraph -/

/-- Build undirected adjacency lists indexed by edge IDs `0, ..., H.length - 1` in `H.length`
ticks. -/
private def buildAdjAux {n : ℕ} :
    ℕ → List (Fin n × Fin n) → (Fin n → List (Fin n × ℕ)) →
    TimeM ℕ (Fin n → List (Fin n × ℕ))
  | _, [], adj => pure adj
  | id, (u, v) :: rest, adj => do
      let _ ← TimeM.tick 1
      let adj₁ : Fin n → List (Fin n × ℕ) := fun x =>
        let l0 := adj x
        let l1 := if x = u then (v, id) :: l0 else l0
        if x = v then (u, id) :: l1 else l1
      buildAdjAux (id + 1) rest adj₁

private theorem buildAdjAux_time {n : ℕ} (id : ℕ) (H : List (Fin n × Fin n))
    (adj : Fin n → List (Fin n × ℕ)) :
    (buildAdjAux id H adj).time = H.length := by
  induction H generalizing id adj with
  | nil => simp [buildAdjAux]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [buildAdjAux, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

/-- Total number of entries across all adjacency lists of `Fin n`. -/
private def adjSize {n : ℕ} (adj : Fin n → List (Fin n × ℕ)) : ℕ :=
  ((List.finRange n).map fun v => (adj v).length).sum

/-- The list of still-unused edges of `H` according to `used : ℕ → Bool`. -/
private def remEdges {n : ℕ} (H : List (Fin n × Fin n)) (used : ℕ → Bool) :
    List (Fin n × Fin n) :=
  (H.zipIdx.filter fun p => !used p.2).map Prod.fst

/-- Invariant relating the indexed adjacency table `adj`, edge-used bitmap `used`, and loopless
edge list `H`. -/
private structure AdjInv {n : ℕ} (H : List (Fin n × Fin n))
    (adj : Fin n → List (Fin n × ℕ)) (used : ℕ → Bool) : Prop where
  sound : ∀ x y id, (y, id) ∈ adj x → used id = false →
    ∃ (hi : id < H.length), undirected (H[id]'hi) = undirected (x, y)
  complete : ∀ id (hi : id < H.length), used id = false →
    ((H[id]'hi).2, id) ∈ adj (H[id]'hi).1 ∧ ((H[id]'hi).1, id) ∈ adj (H[id]'hi).2

private theorem adjSize_update_cons {n : ℕ} (adj : Fin n → List (Fin n × ℕ))
    (x : Fin n) (e : Fin n × ℕ) (rest : List (Fin n × ℕ)) (hx : adj x = e :: rest) :
    adjSize (fun v => if v = x then rest else adj v) + 1 = adjSize adj := by
  unfold adjSize
  have hgen : ∀ L : List (Fin n), L.Nodup → x ∈ L →
      (L.map fun v => (if v = x then rest else adj v).length).sum + 1 =
      (L.map fun v => (adj v).length).sum := by
    intro L hnd hmem
    induction L with
    | nil => simp at hmem
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hrest : tl.map (fun v => (if v = x then rest else adj v).length) =
            tl.map (fun v => (adj v).length) := by
          apply List.map_congr_left
          intro v hv
          have hne : v ≠ x := fun hEq => hnd.1 (hEq ▸ hv)
          simp [hne]
        rw [hrest, hx]
        simp only [↓reduceIte, List.length_cons]
        omega
      · have hne : a ≠ x := fun hEq => hnd.1 (hEq ▸ htl)
        simp only [hne, ↓reduceIte]
        have := ih hnd.2 htl
        omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange x)

private theorem adjSize_buildAdjAux {n : ℕ} :
    ∀ (id : ℕ) (H : List (Fin n × Fin n)) (adj : Fin n → List (Fin n × ℕ)),
      adjSize (buildAdjAux id H adj).ret = adjSize adj + 2 * H.length := by
  intro id H
  induction H generalizing id with
  | nil => intro adj; simp [buildAdjAux]
  | cons e rest ih =>
    intro adj
    rcases e with ⟨u, v⟩
    simp only [buildAdjAux, TimeM.ret_bind, ih, List.length_cons]
    have hstep : ∀ (a : Fin n) (p : Fin n × ℕ) (f : Fin n → List (Fin n × ℕ)),
        adjSize (fun x => if x = a then p :: f x else f x) = adjSize f + 1 := by
      intro a p f
      have h := adjSize_update_cons (fun x => if x = a then p :: f x else f x) a p (f a)
        (by simp)
      have heq : (fun x => if x = a then f a else if x = a then p :: f x else f x) = f := by
        funext x; by_cases hx : x = a <;> simp [hx]
      rw [heq] at h
      omega
    have h1 := hstep u (v, id) adj
    have h2 := hstep v (u, id) (fun x => if x = u then (v, id) :: adj x else adj x)
    have heq2 : (fun x =>
        let l0 := adj x
        let l1 := if x = u then (v, id) :: l0 else l0
        if x = v then (u, id) :: l1 else l1) =
        (fun x => if x = v then (u, id) :: (if x = u then (v, id) :: adj x else adj x)
          else if x = u then (v, id) :: adj x else adj x) := rfl
    rw [heq2, h2, h1]
    omega

private theorem buildAdj_spec {n : ℕ} (H : List (Fin n × Fin n)) :
    AdjInv H (buildAdjAux 0 H (fun _ => [])).ret (fun _ => false) ∧
    adjSize (buildAdjAux 0 H (fun _ => [])).ret = 2 * H.length := by
  have hgen : ∀ (k : ℕ) (L : List (Fin n × Fin n)) (adj0 : Fin n → List (Fin n × ℕ)),
      (∀ x y id, (y, id) ∈ (buildAdjAux k L adj0).ret x ↔
        (y, id) ∈ adj0 x ∨
        ∃ (i : ℕ) (hi : i < L.length), id = k + i ∧
          ((x = (L[i]'hi).1 ∧ y = (L[i]'hi).2) ∨ (x = (L[i]'hi).2 ∧ y = (L[i]'hi).1))) := by
    intro k L
    induction L generalizing k with
    | nil => intro adj0 x y id; simp [buildAdjAux]
    | cons e rest ih =>
      intro adj0 x y id
      rcases e with ⟨u, v⟩
      simp only [buildAdjAux, TimeM.ret_bind, ih]
      constructor
      · rintro (h0 | ⟨i, hi, hid, hxy⟩)
        · split_ifs at h0 with hxv hxu hxu'
          · rcases List.mem_cons.mp h0 with hEq | h0'
            · rcases Prod.mk.injEq .. ▸ hEq with ⟨rfl, rfl⟩
              right; exact ⟨0, by simp, by omega, Or.inr ⟨hxv, rfl⟩⟩
            · rcases List.mem_cons.mp h0' with hEq | h0''
              · rcases Prod.mk.injEq .. ▸ hEq with ⟨rfl, rfl⟩
                right; exact ⟨0, by simp, by omega, Or.inl ⟨hxu, rfl⟩⟩
              · left; exact h0''
          · rcases List.mem_cons.mp h0 with hEq | h0'
            · rcases Prod.mk.injEq .. ▸ hEq with ⟨rfl, rfl⟩
              right; exact ⟨0, by simp, by omega, Or.inr ⟨hxv, rfl⟩⟩
            · left; exact h0'
          · rcases List.mem_cons.mp h0 with hEq | h0'
            · rcases Prod.mk.injEq .. ▸ hEq with ⟨rfl, rfl⟩
              right; exact ⟨0, by simp, by omega, Or.inl ⟨hxu', rfl⟩⟩
            · left; exact h0'
          · left; exact h0
        · right
          refine ⟨i + 1, by simp; omega, by omega, ?_⟩
          simpa only [List.getElem_cons_succ] using hxy
      · rintro (h0 | ⟨i, hi, hid, hxy⟩)
        · left
          split_ifs <;> simp [h0]
        · cases i with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero] at hid hxy
            left
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · subst hid; by_cases h : x = y <;> simp [h]
            · subst hid; simp
          | succ j =>
            right
            refine ⟨j, by simp at hi; omega, by omega, ?_⟩
            simpa only [List.getElem_cons_succ] using hxy
  have hmem := hgen 0 H (fun _ => [])
  have hsize := adjSize_buildAdjAux 0 H (fun _ => [])
  have hzero : adjSize (fun _ : Fin n => ([] : List (Fin n × ℕ))) = 0 := by
    unfold adjSize
    exact List.sum_eq_zero (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
  refine ⟨⟨?_, ?_⟩, by omega⟩
  · intro x y id hxy _
    have h1 := (hmem x y id).mp hxy
    simp only [List.not_mem_nil, false_or, Nat.zero_add] at h1
    obtain ⟨i, hi, rfl, hpair⟩ := h1
    refine ⟨hi, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [undirected, Sym2.eq_swap]
  · intro id hi _
    constructor
    · exact (hmem _ _ _).mpr (Or.inr ⟨id, hi, by omega, Or.inl ⟨rfl, rfl⟩⟩)
    · exact (hmem _ _ _).mpr (Or.inr ⟨id, hi, by omega, Or.inr ⟨rfl, rfl⟩⟩)

/-! ### Helper lemmas on `remEdges` and `used` updates -/

private theorem remEdges_init {n : ℕ} (H : List (Fin n × Fin n)) :
    remEdges H (fun _ => false) = H := by
  unfold remEdges
  have hfilt : (H.zipIdx.filter fun _ => !false) = H.zipIdx := by
    rw [List.filter_eq_self]; intro _ _; rfl
  rw [hfilt]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

private theorem remEdges_mark_used {n : ℕ} (H : List (Fin n × Fin n)) (used : ℕ → Bool)
    {id : ℕ} (hi : id < H.length) (hunused : used id = false) :
    (remEdges H used).Perm
      ((H[id]'hi) :: remEdges H (fun k => if k = id then true else used k)) := by
  have hgen : ∀ (k : ℕ) (L : List (Fin n × Fin n)) (j : ℕ) (hj : j < L.length),
      used (k + j) = false →
      ((L.zipIdx k).filter fun p => !used p.2).Perm
        ((L[j]'hj, k + j) ::
          ((L.zipIdx k).filter fun p => !(if p.2 = k + j then true else used p.2))) := by
    intro k L
    induction L generalizing k with
    | nil => intro _ hj; simp at hj
    | cons e rest ih =>
      intro j hj hun
      simp only [List.zipIdx_cons, List.filter_cons]
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true] at hun ⊢
        simp only [hun, Bool.not_false, ↓reduceIte]
        have hcongr : (rest.zipIdx (k + 1)).filter (fun p => !used p.2) =
            (rest.zipIdx (k + 1)).filter (fun p => !(if p.2 = k then true else used p.2)) := by
          apply List.filter_congr
          intro p hp
          have hge : k + 1 ≤ p.2 := by
            have := List.mem_zipIdx hp; omega
          have hne : p.2 ≠ k := by omega
          simp [hne]
        rw [hcongr]
      | succ j' =>
        have hne : k ≠ k + (j' + 1) := by omega
        have hrec := ih (k + 1) j' (by simp at hj; omega)
          (by rwa [show k + 1 + j' = k + (j' + 1) by omega])
        have hidx : k + 1 + j' = k + (j' + 1) := by omega
        simp only [hidx] at hrec
        simp only [hne, ↓reduceIte, List.getElem_cons_succ]
        cases used k with
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hrec
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact (List.Perm.cons (e, k) hrec).trans (List.Perm.swap _ _ _)
  have h1 := hgen 0 H id hi (by simpa using hunused)
  have h2 := h1.map Prod.fst
  simpa only [remEdges, List.map_cons, Nat.zero_add] using h2

private theorem degree_remEdges_zero_of_adj_nil {n : ℕ} {H : List (Fin n × Fin n)}
    {adj : Fin n → List (Fin n × ℕ)} {used : ℕ → Bool} (hinv : AdjInv H adj used)
    {x : Fin n} (hnil : adj x = []) : degree (remEdges H used) x = 0 := by
  unfold degree
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  simp only [remEdges, List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
  obtain ⟨⟨e', id⟩, ⟨hzip, hun⟩, rfl⟩ := he
  have hmem := List.mem_zipIdx hzip
  have hi : id < H.length := by omega
  have heq : e' = H[id]'hi := by
    have hidx_eq : ∀ (k : ℕ) (L : List (Fin n × Fin n)) (p : (Fin n × Fin n) × ℕ),
        p ∈ L.zipIdx k → ∃ (hj : p.2 - k < L.length), L[p.2 - k]'hj = p.1 := by
      intro k L; induction L generalizing k with
      | nil => intro p hp; simp at hp
      | cons a tl ih =>
        intro p hp
        simp only [List.zipIdx_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨by simp, by simp⟩
        · obtain ⟨hj, hEq⟩ := ih (k + 1) p hp'
          have hge : k + 1 ≤ p.2 := by have := List.mem_zipIdx hp'; omega
          refine ⟨by simp; omega, ?_⟩
          have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
          exact hEq
    obtain ⟨hj, hEq⟩ := hidx_eq 0 H (e', id) hzip
    simp only [Nat.sub_zero] at hEq
    exact hEq.symm
  obtain ⟨hc1, hc2⟩ := hinv.complete id hi hun
  rw [← heq] at hc1 hc2
  have hne1 : x ≠ e'.1 := fun h => by rw [← h, hnil] at hc1; simp at hc1
  have hne2 : x ≠ e'.2 := fun h => by rw [← h, hnil] at hc2; simp at hc2
  simp [ends, hne1, hne2]

private theorem adjInv_pop_used {n : ℕ} {H : List (Fin n × Fin n)}
    {adj : Fin n → List (Fin n × ℕ)} {used : ℕ → Bool} (hinv : AdjInv H adj used)
    {x y : Fin n} {id : ℕ} {rest : List (Fin n × ℕ)}
    (hx : adj x = (y, id) :: rest) (hused : used id = true) :
    AdjInv H (fun v => if v = x then rest else adj v) used := by
  refine ⟨?_, ?_⟩
  · intro u w id' hm hun
    by_cases hux : u = x
    · subst hux; simp only [↓reduceIte] at hm
      exact hinv.sound u w id' (by rw [hx]; exact List.mem_cons_of_mem _ hm) hun
    · simp only [hux, ↓reduceIte] at hm
      exact hinv.sound u w id' hm hun
  · intro id' hi hun
    have hne : id' ≠ id := fun hEq => by rw [hEq, hused] at hun; cases hun
    obtain ⟨hc1, hc2⟩ := hinv.complete id' hi hun
    constructor
    · by_cases h1 : (H[id']'hi).1 = x
      · rw [h1] at hc1 ⊢; rw [hx, List.mem_cons] at hc1
        simp only [↓reduceIte]
        exact hc1.resolve_left (fun h => hne (congrArg Prod.snd h))
      · simp only [h1, ↓reduceIte]; exact hc1
    · by_cases h2 : (H[id']'hi).2 = x
      · rw [h2] at hc2 ⊢; rw [hx, List.mem_cons] at hc2
        simp only [↓reduceIte]
        exact hc2.resolve_left (fun h => hne (congrArg Prod.snd h))
      · simp only [h2, ↓reduceIte]; exact hc2

private theorem adjInv_take_edge {n : ℕ} {H : List (Fin n × Fin n)}
    {adj : Fin n → List (Fin n × ℕ)} {used : ℕ → Bool} (hinv : AdjInv H adj used)
    {x y : Fin n} {id : ℕ} {rest : List (Fin n × ℕ)}
    (hx : adj x = (y, id) :: rest) :
    AdjInv H (fun v => if v = x then rest else adj v)
      (fun k => if k = id then true else used k) := by
  refine ⟨?_, ?_⟩
  · intro u w id' hm hun
    have hne : id' ≠ id := fun hEq => by subst hEq; simp at hun
    simp only [hne, ↓reduceIte] at hun
    by_cases hux : u = x
    · subst hux; simp only [↓reduceIte] at hm
      exact hinv.sound u w id' (by rw [hx]; exact List.mem_cons_of_mem _ hm) hun
    · simp only [hux, ↓reduceIte] at hm
      exact hinv.sound u w id' hm hun
  · intro id' hi hun
    have hne : id' ≠ id := fun hEq => by subst hEq; simp at hun
    simp only [hne, ↓reduceIte] at hun
    obtain ⟨hc1, hc2⟩ := hinv.complete id' hi hun
    constructor
    · by_cases h1 : (H[id']'hi).1 = x
      · rw [h1] at hc1 ⊢; rw [hx, List.mem_cons] at hc1
        simp only [↓reduceIte]
        exact hc1.resolve_left (fun h => hne (congrArg Prod.snd h))
      · simp only [h1, ↓reduceIte]; exact hc1
    · by_cases h2 : (H[id']'hi).2 = x
      · rw [h2] at hc2 ⊢; rw [hx, List.mem_cons] at hc2
        simp only [↓reduceIte]
        exact hc2.resolve_left (fun h => hne (congrArg Prod.snd h))
      · simp only [h2, ↓reduceIte]; exact hc2

/-! ### Greedy linear-time closed walk (`walkFromFast`) -/

/-- Follow unused edges greedily from `cur`, popping `adj` entries as they are inspected. -/
private def walkFromFast {n : ℕ} :
    ℕ → Fin n → (Fin n → List (Fin n × ℕ)) → (ℕ → Bool) →
    TimeM ℕ (List (Fin n) × (Fin n → List (Fin n × ℕ)) × (ℕ → Bool))
  | 0, cur, adj, used => pure ([cur], adj, used)
  | fuel + 1, cur, adj, used => do
      let _ ← TimeM.tick 1
      match adj cur with
      | [] => pure ([cur], adj, used)
      | (y, id) :: rest =>
          let adj₁ := fun v => if v = cur then rest else adj v
          if used id then
            walkFromFast fuel cur adj₁ used
          else
            let used₁ := fun k => if k = id then true else used k
            let (w, adj₂, used₂) ← walkFromFast fuel y adj₁ used₁
            pure (cur :: w, adj₂, used₂)

private theorem le_sum_of_mem_nat {a : ℕ} {L : List ℕ} (h : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem walkFromFast_spec {n : ℕ} {H : List (Fin n × Fin n)} :
    ∀ (fuel : ℕ) (cur target : Fin n) (adj : Fin n → List (Fin n × ℕ)) (used : ℕ → Bool),
      AdjInv H adj used →
      adjSize adj ≤ fuel →
      (∀ z, (degree (remEdges H used) z + (if z = cur then 1 else 0) +
        (if z = target then 1 else 0)) % 2 = 0) →
      let res := (walkFromFast fuel cur adj used).ret
      res.1.head? = some cur ∧
      res.1.getLast? = some target ∧
      AdjInv H res.2.1 res.2.2 ∧
      ((remEdges H used).map undirected).Perm
        ((res.1.consecutivePairs ++ remEdges H res.2.2).map undirected) ∧
      (∀ z, Even (degree (remEdges H res.2.2) z)) ∧
      adjSize res.2.1 + (res.1.length - 1) ≤ adjSize adj ∧
      (walkFromFast fuel cur adj used).time + adjSize res.2.1 ≤ adjSize adj + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur target adj used hinv hfuel hpar
    have hzero : adjSize adj = 0 := Nat.le_zero.mp hfuel
    have hnil : adj cur = [] := by
      have hle : (adj cur).length ≤ adjSize adj := by
        unfold adjSize
        exact le_sum_of_mem_nat (List.mem_map.mpr ⟨cur, List.mem_finRange cur, rfl⟩)
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hdeg0 := degree_remEdges_zero_of_adj_nil hinv hnil
    have hct : cur = target := by
      by_contra hne
      have hp := hpar cur
      rw [hdeg0] at hp
      simp [hne] at hp
    subst hct
    simp only [walkFromFast, TimeM.ret_pure, TimeM.time_pure, List.head?_cons,
      List.getLast?_singleton, List.consecutivePairs_singleton, List.nil_append,
      List.length_singleton, Nat.sub_self, Nat.add_zero]
    refine ⟨trivial, trivial, hinv, List.Perm.refl _, fun z => ?_, le_refl _, by omega⟩
    have hp := hpar z
    refine ⟨degree (remEdges H used) z / 2, ?_⟩
    by_cases hz : z = cur
    · subst hz; simp at hp; omega
    · simp [hz] at hp; omega
  | succ f ih =>
    intro cur target adj used hinv hfuel hpar
    cases hadj : adj cur with
    | nil =>
      have hdeg0 := degree_remEdges_zero_of_adj_nil hinv hadj
      have hct : cur = target := by
        by_contra hne
        have hp := hpar cur
        rw [hdeg0] at hp
        simp [hne] at hp
      subst hct
      simp only [walkFromFast, hadj, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        TimeM.ret_pure, TimeM.time_pure, List.head?_cons, List.getLast?_singleton,
        List.consecutivePairs_singleton, List.nil_append, List.length_singleton, Nat.sub_self,
        Nat.add_zero]
      refine ⟨trivial, trivial, hinv, List.Perm.refl _, fun z => ?_, le_refl _, by omega⟩
      have hp := hpar z
      refine ⟨degree (remEdges H used) z / 2, ?_⟩
      by_cases hz : z = cur
      · subst hz; simp at hp; omega
      · simp [hz] at hp; omega
    | cons entry rest =>
      rcases entry with ⟨y, id⟩
      let adj₁ : Fin n → List (Fin n × ℕ) := fun v => if v = cur then rest else adj v
      have hsize1 : adjSize adj₁ + 1 = adjSize adj := adjSize_update_cons adj cur (y, id) rest hadj
      cases hused : used id with
      | true =>
        have hinv1 := adjInv_pop_used hinv hadj hused
        have hrec := ih cur target adj₁ used hinv1 (by omega) hpar
        simp only [walkFromFast, hadj, hused, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick]
        change (walkFromFast f cur adj₁ used).ret.1.head? = some cur ∧
          (walkFromFast f cur adj₁ used).ret.1.getLast? = some target ∧
          AdjInv H (walkFromFast f cur adj₁ used).ret.2.1 (walkFromFast f cur adj₁ used).ret.2.2 ∧
          ((remEdges H used).map undirected).Perm
            (((walkFromFast f cur adj₁ used).ret.1.consecutivePairs ++
              remEdges H (walkFromFast f cur adj₁ used).ret.2.2).map undirected) ∧
          (∀ z, Even (degree (remEdges H (walkFromFast f cur adj₁ used).ret.2.2) z)) ∧
          adjSize (walkFromFast f cur adj₁ used).ret.2.1 +
            ((walkFromFast f cur adj₁ used).ret.1.length - 1) ≤ adjSize adj ∧
          1 + (walkFromFast f cur adj₁ used).time +
            adjSize (walkFromFast f cur adj₁ used).ret.2.1 ≤ adjSize adj + 1
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, by have := hrec.2.2.2.2.2.2; omega⟩
      | false =>
        let used₁ : ℕ → Bool := fun k => if k = id then true else used k
        obtain ⟨hi, hund⟩ := hinv.sound cur y id (by rw [hadj]; exact List.mem_cons_self) hused
        have hperm_rem : (remEdges H used).Perm ((H[id]'hi) :: remEdges H used₁) :=
          remEdges_mark_used H used hi hused
        have hdeg_step : ∀ z, degree (remEdges H used) z =
            ends z (cur, y) + degree (remEdges H used₁) z := by
          intro z
          have h3 := degree_eq_of_perm (H := remEdges H used) (K := (cur, y) :: remEdges H used₁)
            (by simpa only [List.map_cons, hund] using hperm_rem.map undirected) z
          rw [h3, degree_cons]
        have hpar₁ : ∀ z, (degree (remEdges H used₁) z + (if z = y then 1 else 0) +
            (if z = target then 1 else 0)) % 2 = 0 := by
          intro z
          have hp := hpar z
          rw [hdeg_step z] at hp
          simp only [ends] at hp
          by_cases h1 : z = cur <;> by_cases h2 : z = y <;> by_cases h3 : z = target <;>
            simp [h1, h2, h3] at hp ⊢ <;> omega
        have hinv1 := adjInv_take_edge hinv hadj
        have hrec := ih y target adj₁ used₁ hinv1 (by omega) hpar₁
        obtain ⟨w_tl, hw_eq⟩ := List.head?_eq_some_iff.mp hrec.1
        simp only [walkFromFast, hadj, hused, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
          TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure]
        change (cur :: (walkFromFast f y adj₁ used₁).ret.1).head? = some cur ∧
          (cur :: (walkFromFast f y adj₁ used₁).ret.1).getLast? = some target ∧
          AdjInv H (walkFromFast f y adj₁ used₁).ret.2.1 (walkFromFast f y adj₁ used₁).ret.2.2 ∧
          ((remEdges H used).map undirected).Perm
            (((cur :: (walkFromFast f y adj₁ used₁).ret.1).consecutivePairs ++
              remEdges H (walkFromFast f y adj₁ used₁).ret.2.2).map undirected) ∧
          (∀ z, Even (degree (remEdges H (walkFromFast f y adj₁ used₁).ret.2.2) z)) ∧
          adjSize (walkFromFast f y adj₁ used₁).ret.2.1 +
            ((cur :: (walkFromFast f y adj₁ used₁).ret.1).length - 1) ≤ adjSize adj ∧
          1 + ((walkFromFast f y adj₁ used₁).time + 0) +
            adjSize (walkFromFast f y adj₁ used₁).ret.2.1 ≤ adjSize adj + 1
        refine ⟨rfl, ?_, hrec.2.2.1, ?_, hrec.2.2.2.2.1, ?_, ?_⟩
        · rw [List.getLast?_cons_of_ne_nil (by rw [hw_eq]; simp)]
          exact hrec.2.1
        · rw [hw_eq, List.consecutivePairs_cons_cons, List.cons_append, List.map_cons]
          have hp1 : ((remEdges H used).map undirected).Perm
              (undirected (cur, y) :: (remEdges H used₁).map undirected) := by
            simpa only [List.map_cons, hund] using hperm_rem.map undirected
          exact hp1.trans (List.Perm.cons _ (by simpa only [hw_eq] using hrec.2.2.2.1))
        · have hlen_pos : 1 ≤ (walkFromFast f y adj₁ used₁).ret.1.length := by rw [hw_eq]; simp
          have h1 := hrec.2.2.2.2.2.1
          simp only [List.length_cons]
          omega
        · have h2 := hrec.2.2.2.2.2.2
          omega

/-! ### Linear-time Zipper Hierholzer (`zipperLoop` and `zipperEulerCircuit`) -/

/-- Zipper loop splicing closed walks from every vertex of `right` that still has unused incident
edges, maintaining `W = left.reverse ++ right`. -/
private def zipperLoop {n : ℕ} :
    ℕ → List (Fin n) → List (Fin n) → (Fin n → List (Fin n × ℕ)) → (ℕ → Bool) →
    TimeM ℕ (List (Fin n))
  | 0, left, right, _, _ => pure (left.reverse ++ right)
  | _ + 1, left, [], _, _ => pure left.reverse
  | fuel + 1, left, x :: xs, adj, used => do
      let _ ← TimeM.tick 1
      match adj x with
      | [] => zipperLoop fuel (x :: left) xs adj used
      | (y, id) :: rest =>
          let adj₁ := fun v => if v = x then rest else adj v
          if used id then
            zipperLoop fuel left (x :: xs) adj₁ used
          else
            let used₁ := fun k => if k = id then true else used k
            let (trail, adj₂, used₂) ← walkFromFast (adjSize adj₁) y adj₁ used₁
            zipperLoop fuel left (x :: (trail ++ xs)) adj₂ used₂

private theorem zipperLoop_spec {n : ℕ} {H : List (Fin n × Fin n)} {u : Fin n}
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) :
    ∀ (fuel : ℕ) (left right : List (Fin n)) (adj : Fin n → List (Fin n × ℕ)) (used : ℕ → Bool),
      AdjInv H adj used →
      (left.reverse ++ right).head? = some u →
      (left.reverse ++ right).getLast? = some u →
      (H.map undirected).Perm
        (((left.reverse ++ right).consecutivePairs ++ remEdges H used).map undirected) →
      (∀ z, Even (degree (remEdges H used) z)) →
      (∀ z ∈ left, degree (remEdges H used) z = 0) →
      right.length + 2 * adjSize adj ≤ fuel →
      IsEulerCircuit H u (zipperLoop fuel left right adj used).ret ∧
      (zipperLoop fuel left right adj used).time ≤ right.length + 3 * adjSize adj := by
  intro fuel
  induction fuel with
  | zero =>
    intro left right adj used hinv hhd hlst hperm hev hleft hfuel
    have hr0 : right = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha0 : adjSize adj = 0 := by omega
    subst hr0
    rw [List.append_nil] at hhd hlst hperm
    have hrem0 : remEdges H used = [] := by
      refine eq_nil_of_forall_not_touches (List.mem_of_mem_head? hhd) hconn hperm ?_
      intro z hz e he
      have hdeg0 := hleft z (List.mem_reverse.mp hz)
      unfold degree at hdeg0
      have he0 : ends z e = 0 := by
        have hle : ends z e ≤ ((remEdges H used).map (ends z)).sum :=
          le_sum_of_mem_nat (List.mem_map.mpr ⟨e, he, rfl⟩)
        omega
      unfold ends at he0
      by_cases h1 : z = e.1 <;> by_cases h2 : z = e.2 <;> simp [touches, h1, h2] at he0 ⊢
    rw [hrem0, List.append_nil] at hperm
    simp only [zipperLoop, List.append_nil, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨⟨hhd, hlst, hperm.symm⟩, Nat.zero_le _⟩
  | succ f ih =>
    intro left right adj used hinv hhd hlst hperm hev hleft hfuel
    cases right with
    | nil =>
      rw [List.append_nil] at hhd hlst hperm
      have hrem0 : remEdges H used = [] := by
        refine eq_nil_of_forall_not_touches (List.mem_of_mem_head? hhd) hconn hperm ?_
        intro z hz e he
        have hdeg0 := hleft z (List.mem_reverse.mp hz)
        unfold degree at hdeg0
        have he0 : ends z e = 0 := by
          have hle : ends z e ≤ ((remEdges H used).map (ends z)).sum :=
            le_sum_of_mem_nat (List.mem_map.mpr ⟨e, he, rfl⟩)
          omega
        unfold ends at he0
        by_cases h1 : z = e.1 <;> by_cases h2 : z = e.2 <;> simp [touches, h1, h2] at he0 ⊢
      rw [hrem0, List.append_nil] at hperm
      simp only [zipperLoop, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨⟨hhd, hlst, hperm.symm⟩, Nat.zero_le _⟩
    | cons x xs =>
      cases hadj : adj x with
      | nil =>
        have hdegx := degree_remEdges_zero_of_adj_nil hinv hadj
        have hcat : (x :: left).reverse ++ xs = left.reverse ++ (x :: xs) := by simp
        have hleft' : ∀ z ∈ x :: left, degree (remEdges H used) z = 0 := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzl
          · exact hdegx
          · exact hleft z hzl
        have hrec := ih (x :: left) xs adj used hinv (hcat ▸ hhd) (hcat ▸ hlst) (hcat ▸ hperm)
          hev hleft' (by simp only [List.length_cons] at hfuel; omega)
        simp only [zipperLoop, hadj, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
          List.length_cons]
        exact ⟨hrec.1, by have := hrec.2; omega⟩
      | cons entry rest =>
        rcases entry with ⟨y, id⟩
        let adj₁ : Fin n → List (Fin n × ℕ) := fun v => if v = x then rest else adj v
        have hsize1 : adjSize adj₁ + 1 = adjSize adj := adjSize_update_cons adj x (y, id) rest hadj
        cases hused : used id with
        | true =>
          have hinv1 := adjInv_pop_used hinv hadj hused
          have hrec := ih left (x :: xs) adj₁ used hinv1 hhd hlst hperm hev hleft (by omega)
          simp only [zipperLoop, hadj, hused, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            TimeM.time_tick]
          change IsEulerCircuit H u (zipperLoop f left (x :: xs) adj₁ used).ret ∧
            1 + (zipperLoop f left (x :: xs) adj₁ used).time ≤ (x :: xs).length + 3 * adjSize adj
          exact ⟨hrec.1, by have := hrec.2; omega⟩
        | false =>
          let used₁ : ℕ → Bool := fun k => if k = id then true else used k
          obtain ⟨hi, hund⟩ := hinv.sound x y id (by rw [hadj]; exact List.mem_cons_self) hused
          have hperm_rem : (remEdges H used).Perm ((H[id]'hi) :: remEdges H used₁) :=
            remEdges_mark_used H used hi hused
          have hdeg_step : ∀ z, degree (remEdges H used) z =
              ends z (x, y) + degree (remEdges H used₁) z := by
            intro z
            have h3 := degree_eq_of_perm (H := remEdges H used) (K := (x, y) :: remEdges H used₁)
              (by simpa only [List.map_cons, hund] using hperm_rem.map undirected) z
            rw [h3, degree_cons]
          have hpar₁ : ∀ z, (degree (remEdges H used₁) z + (if z = y then 1 else 0) +
              (if z = x then 1 else 0)) % 2 = 0 := by
            intro z
            have hp := Nat.even_iff.mp (hev z)
            rw [hdeg_step z] at hp
            simp only [ends] at hp
            by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp [h1, h2] at hp ⊢ <;> omega
          have hinv1 := adjInv_take_edge hinv hadj
          have hwf := walkFromFast_spec (adjSize adj₁) y x adj₁ used₁ hinv1 (le_refl _) hpar₁
          let res := (walkFromFast (adjSize adj₁) y adj₁ used₁).ret
          obtain ⟨t_tl, htrail_eq⟩ := List.head?_eq_some_iff.mp hwf.1
          let cyc := x :: res.1
          have hcyc_hd : cyc.head? = some x := rfl
          have hcyc_lst : cyc.getLast? = some x := by
            change (x :: res.1).getLast? = some x
            rw [List.getLast?_cons_of_ne_nil (by rw [htrail_eq]; simp)]
            exact hwf.2.1
          have hcat_W : left.reverse ++ (x :: (res.1 ++ xs)) = left.reverse ++ cyc ++ xs := by
            simp [cyc, List.append_assoc]
          have hhd' : (left.reverse ++ (x :: (res.1 ++ xs))).head? = some u := by
            rw [hcat_W, head?_append_append hcyc_hd]; exact hhd
          have hlst' : (left.reverse ++ (x :: (res.1 ++ xs))).getLast? = some u := by
            rw [hcat_W, getLast?_append_append hcyc_lst]; exact hlst
          have hrem_split : ((remEdges H used).map undirected).Perm
              ((cyc.consecutivePairs ++ remEdges H res.2.2).map undirected) := by
            change ((remEdges H used).map undirected).Perm
              (((x :: res.1).consecutivePairs ++ remEdges H res.2.2).map undirected)
            rw [htrail_eq, List.consecutivePairs_cons_cons, List.cons_append, List.map_cons]
            have hp1 : ((remEdges H used).map undirected).Perm
                (undirected (x, y) :: (remEdges H used₁).map undirected) := by
              simpa only [List.map_cons, hund] using hperm_rem.map undirected
            exact hp1.trans (List.Perm.cons _ (by simpa only [htrail_eq] using hwf.2.2.2.1))
          have hperm' : (H.map undirected).Perm
              (((left.reverse ++ (x :: (res.1 ++ xs))).consecutivePairs ++
                remEdges H res.2.2).map undirected) := by
            rw [hcat_W]
            have hcp :=
              consecutivePairs_append_append (A := left.reverse) (B := xs) hcyc_hd hcyc_lst
            rw [List.map_append] at hperm ⊢
            refine (hperm.trans (List.Perm.append_left _ hrem_split)).trans ?_
            simpa only [List.map_append, List.append_assoc] using ((hcp.append_right _).map _).symm
          have hleft' : ∀ z ∈ left, degree (remEdges H res.2.2) z = 0 := by
            intro z hz
            have hdeg0 := hleft z hz
            have h1 := degree_eq_of_perm hrem_split z
            rw [hdeg0, degree_append] at h1
            omega
          have hlen_trail_pos : 1 ≤ res.1.length := by rw [htrail_eq]; simp
          have hadj_drop : adjSize res.2.1 + res.1.length ≤ adjSize adj := by
            have := hwf.2.2.2.2.2.1
            dsimp only [res] at hlen_trail_pos ⊢
            omega
          have hrec := ih left (x :: (res.1 ++ xs)) res.2.1 res.2.2 hwf.2.2.1 hhd' hlst' hperm'
            hwf.2.2.2.2.1 hleft' (by
              simp only [List.length_cons, List.length_append] at hfuel ⊢; omega)
          simp only [zipperLoop, hadj, hused, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
            TimeM.time_bind, TimeM.time_tick]
          change IsEulerCircuit H u (zipperLoop f left (x :: (res.1 ++ xs)) res.2.1 res.2.2).ret ∧
            1 + ((walkFromFast (adjSize adj₁) y adj₁ used₁).time +
              (zipperLoop f left (x :: (res.1 ++ xs)) res.2.1 res.2.2).time) ≤
            (x :: xs).length + 3 * adjSize adj
          refine ⟨hrec.1, ?_⟩
          have ht1 := hwf.2.2.2.2.2.2
          have ht2 := hrec.2
          simp only [List.length_cons, List.length_append] at ht2 ⊢
          dsimp only [res] at ht2 hadj_drop hlen_trail_pos ⊢
          omega

/-- Linear-time `O(|H|)` Zipper Hierholzer Euler circuit algorithm in `TimeM ℕ`. -/
def zipperEulerCircuit {n : ℕ} (H : List (Fin n × Fin n)) (u : Fin n) : TimeM ℕ (List (Fin n)) := do
  let adj ← buildAdjAux 0 H (fun _ => [])
  let (w0, adj1, used1) ← walkFromFast (2 * H.length) u adj (fun _ => false)
  zipperLoop (5 * H.length + 1) [] w0 adj1 used1

/-- Correctness and linear `O(|H|)` time bound for `zipperEulerCircuit`. -/
theorem zipperEulerCircuit_spec_and_time {n : ℕ} {H : List (Fin n × Fin n)} {u : Fin n}
    (heven : ∀ x : Fin n, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) :
    IsEulerCircuit H u (zipperEulerCircuit H u).ret ∧
    (zipperEulerCircuit H u).time ≤ 12 * H.length + 6 := by
  obtain ⟨hinv0, hsize0⟩ := buildAdj_spec H
  let adj0 := (buildAdjAux 0 H (fun _ => [])).ret
  have hsize0' : adjSize adj0 = 2 * H.length := hsize0
  have hrem0 : remEdges H (fun _ => false) = H := remEdges_init H
  have hpar0 : ∀ z, (degree (remEdges H (fun _ => false)) z +
      (if z = u then 1 else 0) + (if z = u then 1 else 0)) % 2 = 0 := by
    intro z; rw [hrem0]
    have := Nat.even_iff.mp (heven z)
    split_ifs <;> omega
  have hwf := walkFromFast_spec (2 * H.length) u u adj0 (fun _ => false) hinv0 (by omega) hpar0
  let res := (walkFromFast (2 * H.length) u adj0 (fun _ => false)).ret
  have hpos : 1 ≤ res.1.length := by
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hwf.1; rw [htl]; simp
  have hdrop : adjSize res.2.1 + (res.1.length - 1) ≤ adjSize adj0 := hwf.2.2.2.2.2.1
  have ht1 : (walkFromFast (2 * H.length) u adj0 (fun _ => false)).time + adjSize res.2.1 ≤
      adjSize adj0 + 1 := hwf.2.2.2.2.2.2
  have hzip := zipperLoop_spec hconn (5 * H.length + 1) [] res.1 res.2.1 res.2.2 hwf.2.2.1
    (by simpa using hwf.1) (by simpa using hwf.2.1)
    (by simpa only [List.reverse_nil, List.nil_append, hrem0] using hwf.2.2.2.1)
    hwf.2.2.2.2.1 (by simp) (by omega)
  simp only [zipperEulerCircuit, TimeM.ret_bind, TimeM.time_bind]
  change IsEulerCircuit H u (zipperLoop (5 * H.length + 1) [] res.1 res.2.1 res.2.2).ret ∧
    (buildAdjAux 0 H (fun _ => [])).time +
      ((walkFromFast (2 * H.length) u adj0 (fun _ => false)).time +
        (zipperLoop (5 * H.length + 1) [] res.1 res.2.1 res.2.2).time) ≤
    12 * H.length + 6
  refine ⟨hzip.1, ?_⟩
  have ht0 := buildAdjAux_time 0 H (fun _ => [])
  have ht2 := hzip.2
  omega

theorem zipperEulerCircuit_isEulerCircuit {n : ℕ} {H : List (Fin n × Fin n)} {u : Fin n}
    (heven : ∀ x : Fin n, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) :
    IsEulerCircuit H u (zipperEulerCircuit H u).ret :=
  (zipperEulerCircuit_spec_and_time heven hconn).1

theorem zipperEulerCircuit_time_le {n : ℕ} {H : List (Fin n × Fin n)} {u : Fin n}
    (heven : ∀ x : Fin n, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) :
    (zipperEulerCircuit H u).time ≤ 12 * H.length + 6 :=
  (zipperEulerCircuit_spec_and_time heven hconn).2

end Papers.arxiv_2407_08392
