module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00921.OutTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Polytrees: Algorithm 1, Claims 1–7, Theorem 13, and Polyforest Corollary

Formalizes Algorithm 1 (`MINSUM oriented trees`), Claims 1–7, Theorem `thm:forests`, and the
polyforest corollary from Section 4 of `arXiv:2402.00921`.

## Main definitions

* `Papers.arxiv_2402_00921.AdjLists`: duplicate-free incoming and outgoing adjacency lists for
  a digraph `G`.
* `Papers.arxiv_2402_00921.PolytreeState`, `polytreeInit`, `polytreeStep`, `polytreeIter`,
  `polytreeAllocation`: executable formalization of Algorithm 1 (`MINSUM oriented trees`).

## Main results

* `Papers.arxiv_2402_00921.polytree_claim1_notnullifonlist` (Claim `notnullifonlist`),
  `polytree_claim2_notnull` (Claim `notnull`),
  `polytree_claim3_adding_to_L` (Claim `adding-to-L`),
  `polytree_claim4_complete_allocation` (Claim `complete-allocation`),
  `polytree_claim5_listconnected` (Claim `listconnected`),
  `polytree_claim6_predecessors` (Claim `predecessors`),
  `polytree_claim7_morethangood` (Claim `morethangood`): all seven correctness claims for
  Algorithm 1.
* `Papers.arxiv_2402_00921.polytreeAllocation_isGood`, `polytreeAllocation_isOptimal`,
  `polyforest_exists_good_allocation` (Theorem `thm:forests` & polyforest corollary): every
  finite polytree and polyforest admits a good (hence optimal) allocation for every `k`.
* `Papers.arxiv_2402_00921.examplePolytree_algorithm1_optimal`: joint non-vacuity of Theorem
  `thm:forests` on the 8-vertex polytree of Example `ex:diss`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation

/-! ### Algorithm 1 (`MINSUM oriented trees`) -/

/-- Valid duplicate-free incoming and outgoing adjacency lists for a digraph `G`. Parameterizing
Algorithm 1 by `AdjLists G` allows exact step-for-step matching with the linear-time CSR Word-RAM
implementation. -/
structure AdjLists {V : Type*} (G : Digraph V) where
  /-- Incoming neighbors of each vertex. -/
  inList : V → List V
  /-- Outgoing neighbors of each vertex. -/
  outList : V → List V
  in_nodup : ∀ v, (inList v).Nodup
  out_nodup : ∀ v, (outList v).Nodup
  mem_inList : ∀ u v, u ∈ inList v ↔ G.Adj u v
  mem_outList : ∀ v u, u ∈ outList v ↔ G.Adj v u

/-- Canonical adjacency lists for any finite digraph `G`. -/
noncomputable def AdjLists.ofFintype {V : Type*} [Fintype V] (G : Digraph V) : AdjLists G where
  inList v := (inNeighbors G v).toList
  outList v := (outNeighbors G v).toList
  in_nodup v := Finset.nodup_toList _
  out_nodup v := Finset.nodup_toList _
  mem_inList u v := by simp [Finset.mem_toList, mem_inNeighbors]
  mem_outList v u := by simp [Finset.mem_toList, mem_outNeighbors]

/-- State of Algorithm 1 (`MINSUM oriented trees`): active vertex deque `list`, current label
`q : V → Option (Fin k)`, and assigned allocation labeling `label : V → Option (Fin k)`. -/
structure PolytreeState (V : Type*) (k : ℕ) where
  /-- Active list `L` of vertices. -/
  list : List V
  /-- Dynamic agent hint `q(v) ∈ K ∪ {NULL}`. -/
  q : V → Option (Fin k)
  /-- Partial item-to-agent labeling representing `π`. -/
  label : V → Option (Fin k)

/-- Initial state of Algorithm 1 starting from source `s`: `L = [s]`, `q(s) = k - 1`, all other
`q(u) = NULL`, and empty allocation `π`. -/
def polytreeInit {V : Type*} [DecidableEq V] (s : V) (k : ℕ) (hk : 0 < k) :
    PolytreeState V k where
  list := [s]
  q := Function.update (fun _ => none) s (some ⟨k - 1, by omega⟩)
  label := fun _ => none

/-- One iteration of the `while` loop of Algorithm 1 (`MINSUM oriented trees`). -/
def polytreeStep {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) (st : PolytreeState V k) : PolytreeState V k :=
  match st.list with
  | [] => st
  | v :: rest =>
    match (adj.inList v).find? fun u => (st.q u).isNone with
    | some u =>
      { list := u :: v :: rest
        q := Function.update st.q u (st.q v)
        label := st.label }
    | none =>
      let qv := st.q v
      let nextQ := qv.map fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩
      let newOut := (adj.outList v).filter fun u => (st.q u).isNone
      { list := rest ++ newOut
        q := fun x => if x ∈ adj.outList v then nextQ else st.q x
        label := Function.update st.label v qv }

/-- State of Algorithm 1 after `t` iterations of the `while` loop. -/
def polytreeIter {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) (s : V) (t : ℕ) : PolytreeState V k :=
  (polytreeStep adj hk)^[t] (polytreeInit s k hk)

theorem polytreeIter_zero {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) (s : V) :
    polytreeIter adj hk s 0 = polytreeInit s k hk := by rfl

theorem polytreeIter_succ {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) (s : V) (t : ℕ) :
    polytreeIter adj hk s (t + 1) = polytreeStep adj hk (polytreeIter adj hk s t) :=
  Function.iterate_succ_apply' (polytreeStep adj hk) t (polytreeInit s k hk)

/-- Final allocation produced by Algorithm 1 for any finite polytree `G`, adjacency lists `adj`,
starting source `s`, and `k` agents. -/
noncomputable def polytreeAllocation {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (adj : AdjLists G) (s : V) (k : ℕ) : Allocation V (Fin k) :=
  if hk : 0 < k then
    Allocation.ofLabeling (polytreeIter adj hk s (2 * Fintype.card V)).label
  else Allocation.empty

theorem polytreeInit_list {V : Type*} [DecidableEq V] (s : V) (k : ℕ) (hk : 0 < k) :
    (polytreeInit s k hk).list = [s] := by rfl

theorem polytreeInit_q {V : Type*} [DecidableEq V] (s : V) (k : ℕ) (hk : 0 < k) :
    (polytreeInit s k hk).q = Function.update (fun _ => none) s (some ⟨k - 1, by omega⟩) := by rfl

theorem polytreeInit_label {V : Type*} [DecidableEq V] (s : V) (k : ℕ) (hk : 0 < k) :
    (polytreeInit s k hk).label = fun _ => none := by rfl

theorem polytreeStep_nil {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} (h : st.list = []) :
    polytreeStep adj hk st = st := by
  simp [polytreeStep, h]

theorem polytreeStep_cons_some {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} {v : V} {rest : List V} {u : V}
    (hl : st.list = v :: rest)
    (hf : (adj.inList v).find? (fun x => (st.q x).isNone) = some u) :
    polytreeStep adj hk st =
      { list := u :: v :: rest
        q := Function.update st.q u (st.q v)
        label := st.label } := by
  simp [polytreeStep, hl, hf]

theorem polytreeStep_cons_none {V : Type*} [DecidableEq V] {G : Digraph V} (adj : AdjLists G)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} {v : V} {rest : List V}
    (hl : st.list = v :: rest)
    (hf : (adj.inList v).find? (fun x => (st.q x).isNone) = none) :
    polytreeStep adj hk st =
      { list := rest ++ (adj.outList v).filter fun u => (st.q u).isNone
        q := fun x =>
          if x ∈ adj.outList v then (st.q v).map fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩
          else st.q x
        label := Function.update st.label v (st.q v) } := by
  simp [polytreeStep, hl, hf]

theorem polytreeAllocation_toLabeling_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (adj : AdjLists G) (s : V) {k : ℕ} (hk : 0 < k) :
    (polytreeAllocation adj s k).toLabeling =
      (polytreeIter adj hk s (2 * Fintype.card V)).label := by
  simp [polytreeAllocation, hk, Allocation.toLabeling_ofLabeling]

section Algorithm1Proof

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}

/-- Full step invariant of Algorithm 1 capturing Claims 1–7 simultaneously. -/
private structure PolytreeFullInv (G : Digraph V) (s : V) {k : ℕ} (hk : 0 < k)
    (st : PolytreeState V k) : Prop where
  s_seen : (st.q s).isSome
  q_isSome_iff : ∀ x, (st.q x).isSome ↔ x ∈ st.list ∨ (st.label x).isSome
  list_disjoint_label : ∀ x ∈ st.list, st.label x = none
  list_nodup : st.list.Nodup
  label_eq_q : ∀ x a, st.label x = some a → st.q x = some a
  seen_connected : SetConnected (underlying G) {x | (st.q x).isSome}
  list_order : ∀ x ∈ st.list, ∀ y ∈ pred G x, y ∈ st.list →
    st.list.idxOf y < st.list.idxOf x
  pred_assigned : ∀ x, (st.label x).isSome → ∀ y ∈ pred G x, (st.label y).isSome
  assigned_out_seen : ∀ x, (st.label x).isSome → ∀ y, G.Adj x y → (st.q y).isSome
  at_most_one_in_list : ∀ x ∈ st.list, ∀ w₁ ∈ st.list, ∀ w₂ ∈ st.list,
    G.Adj w₁ x → G.Adj w₂ x → w₁ = w₂
  has_base : ∃ base : V → Fin k,
    (∀ x a, st.label x = some a →
      a.val = ((base x).val + (pred G x).card) % k ∧
      (Finset.univ.filter fun j : Fin k => ∃ y ∈ predClosed G x, st.label y = some j) =
        modRange k hk (base x) (predClosed G x).card) ∧
    (∀ x ∈ st.list, ∀ qx, st.q x = some qx →
      let A := (inNeighbors G x).filter fun w => (st.label w).isSome
      let M := ∑ w ∈ A, (predClosed G w).card
      qx.val = ((base x).val + M) % k ∧
      (Finset.univ.filter fun j : Fin k =>
        ∃ w ∈ A, ∃ y ∈ predClosed G w, st.label y = some j) =
        modRange k hk (base x) M) ∧
    (∀ u ∈ st.list, ∀ x ∈ st.list, G.Adj u x → st.q x = some (base u))

private theorem polytreeFullInv_init (hT : IsPolytree G) (s : V) {k : ℕ} (hk : 0 < k) :
    PolytreeFullInv G s hk (polytreeInit s k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [polytreeInit]
  · intro x
    by_cases hx : x = s
    · subst hx; simp [polytreeInit]
    · simp [polytreeInit, hx]
  · intro x _; rfl
  · exact List.nodup_singleton s
  · intro x a h; simp [polytreeInit] at h
  · rw [setConnected_iff]
    intro a ha b hb
    have ha' : a = s := by by_contra hne; simp [polytreeInit, hne] at ha
    have hb' : b = s := by by_contra hne; simp [polytreeInit, hne] at hb
    subst a; subst b
    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst x; simp [polytreeInit]⟩
  · intro x hx y hy hyL
    simp only [polytreeInit, List.mem_singleton] at hx hyL
    subst x; subst y
    exact (not_self_mem_pred G s hy).elim
  · intro x hx; simp [polytreeInit] at hx
  · intro x hx; simp [polytreeInit] at hx
  · intro x hx w₁ hw₁ w₂ hw₂ _ _
    simp only [polytreeInit, List.mem_singleton] at hw₁ hw₂
    exact hw₁.trans hw₂.symm
  · refine ⟨fun _ => ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
    · intro x a h; simp [polytreeInit] at h
    · intro x hx qx hqx
      simp only [polytreeInit, List.mem_singleton] at hx
      subst x
      simp only [polytreeInit, Function.update_self, Option.some.injEq] at hqx
      subst qx
      simp [polytreeInit, modRange_zero, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    · intro u hu x hx hux
      simp only [polytreeInit, List.mem_singleton] at hu hx
      subst u; subst x
      exact (hT.isDAG.irrefl s hux).elim

private theorem polytreeFullInv_step (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} (hinv : PolytreeFullInv G s hk st) :
    PolytreeFullInv G s hk (polytreeStep adj hk st) := by
  cases hlist : st.list with
  | nil => simpa [polytreeStep, hlist] using hinv
  | cons v rest =>
    have hv_mem : v ∈ st.list := by simp [hlist]
    have hv_seen : (st.q v).isSome := (hinv.q_isSome_iff v).mpr (Or.inl hv_mem)
    obtain ⟨qv, hqv⟩ := Option.isSome_iff_exists.mp hv_seen
    have hv_unassigned : st.label v = none := hinv.list_disjoint_label v hv_mem
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp (hlist ▸ hinv.list_nodup)).2
    have hv_not_rest : v ∉ rest := (List.nodup_cons.mp (hlist ▸ hinv.list_nodup)).1
    obtain ⟨base, hbase_ass, hbase_list, hbase_edge⟩ := hinv.has_base
    simp only [polytreeStep, hlist]
    cases hfind : (adj.inList v).find? (fun u => (st.q u).isNone) with
    | some u =>
      have hu_in : u ∈ adj.inList v := List.mem_of_find?_eq_some hfind
      have huv : G.Adj u v := (adj.mem_inList u v).mp hu_in
      have hu_isNone : (st.q u).isNone = true := by
        simpa using @List.find?_some _ (fun x => (st.q x).isNone) _ _ hfind
      have hu_none : st.q u = none := Option.isNone_iff_eq_none.mp hu_isNone
      have hu_not_seen : ¬ (st.q u).isSome := by simp [hu_none]
      have hu_not_list : u ∉ st.list := fun h => hu_not_seen ((hinv.q_isSome_iff u).mpr (Or.inl h))
      have hu_not_ass : st.label u = none := by
        cases h : st.label u with
        | none => rfl
        | some a => exact (hu_not_seen ((hinv.q_isSome_iff u).mpr (Or.inr (by simp [h])))).elim
      have huv_undir : (underlying G).Adj u v :=
        underlying_adj.mpr ⟨hT.isDAG.ne_of_adj huv, Or.inl huv⟩
      have hpred_u_unseen : ∀ z ∈ predClosed G u, ¬ (st.q z).isSome := by
        intro z hz hzseen
        exact avoidWalk_disjoint_of_connected hT.isTree.isAcyclic hinv.seen_connected
          hv_seen hu_not_seen huv_undir hzseen (avoidWalk_of_predClosed hT.isDAG huv hz)
      have hseen_eq : {x | (Function.update st.q u (st.q v) x).isSome} =
          insert u {x | (st.q x).isSome} := by
        ext x
        by_cases hxu : x = u
        · subst x; simp [hqv]
        · simp [hxu]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hsu : s = u
        · subst s; simp [hqv]
        · simp [Function.update_of_ne hsu, hinv.s_seen]
      · intro x
        by_cases hxu : x = u
        · subst x; simp [hqv]
        · simp only [Function.update_of_ne hxu, List.mem_cons, hxu, false_or]
          simpa [hlist] using hinv.q_isSome_iff x
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu_not_ass
        · exact hinv.list_disjoint_label x (hlist ▸ hx')
      · exact List.nodup_cons.mpr ⟨hlist ▸ hu_not_list, hlist ▸ hinv.list_nodup⟩
      · intro x a hxa
        have hxu : x ≠ u := fun h => by rw [h, hu_not_ass] at hxa; cases hxa
        dsimp only
        rw [Function.update_of_ne hxu]
        exact hinv.label_eq_q x a hxa
      · rw [hseen_eq]
        exact setConnected_insert_of_adj hinv.seen_connected hv_seen huv_undir.symm
      · intro x hx y hy hyL
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x
          exfalso
          have hy_predClosed : y ∈ predClosed G u :=
            (mem_predClosed G).mpr ((mem_pred_of_isDAG G hT.isDAG).mp hy).to_reflTransGen
          rcases List.mem_cons.mp hyL with hyu | hy'
          · subst y; exact not_self_mem_pred G u hy
          · exact hpred_u_unseen y hy_predClosed ((hinv.q_isSome_iff y).mpr (Or.inl (hlist ▸ hy')))
        · rcases List.mem_cons.mp hyL with hyu | hy'
          · subst y
            have hxne : x ≠ u := fun h => hu_not_list (hlist ▸ h ▸ hx')
            simp only [List.idxOf_cons_self]
            rw [List.idxOf_cons_ne _ hxne.symm]
            exact Nat.zero_lt_succ _
          · have hxne : x ≠ u := fun h => hu_not_list (hlist ▸ h ▸ hx')
            have hyne : y ≠ u := fun h => hu_not_list (hlist ▸ h ▸ hy')
            rw [List.idxOf_cons_ne _ hxne.symm, List.idxOf_cons_ne _ hyne.symm]
            have hord := hinv.list_order x (hlist ▸ hx') y hy (hlist ▸ hy')
            rw [hlist] at hord
            exact Nat.succ_lt_succ hord
      · exact hinv.pred_assigned
      · intro x hx y hxy
        by_cases hyu : y = u
        · subst y; simp [hqv]
        · dsimp only
          rw [Function.update_of_ne hyu]
          exact hinv.assigned_out_seen x hx y hxy
      · intro x hx w₁ hw₁ w₂ hw₂ h1 h2
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x
          exfalso
          rcases List.mem_cons.mp hw₁ with hw1u | hw₁'
          · subst w₁; exact hT.isDAG.irrefl u h1
          · exact hpred_u_unseen w₁ ((mem_predClosed G).mpr (ReflTransGen.single h1))
              ((hinv.q_isSome_iff w₁).mpr (Or.inl (hlist ▸ hw₁')))
        · rcases List.mem_cons.mp hw₁ with hw1u | hw₁' <;>
          rcases List.mem_cons.mp hw₂ with hw2u | hw₂'
          · exact hw1u.trans hw2u.symm
          · subst w₁
            have hxv : x = v := unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
              hv_seen hu_not_seen huv_undir ((hinv.q_isSome_iff x).mpr (Or.inl (hlist ▸ hx')))
              (underlying_adj.mpr ⟨hT.isDAG.ne_of_adj h1, Or.inl h1⟩)
            subst x
            have hidx := hinv.list_order v hv_mem w₂
              ((mem_pred_of_isDAG G hT.isDAG).mpr (TransGen.single h2)) (hlist ▸ hw₂')
            simp [hlist] at hidx
          · subst w₂
            have hxv : x = v := unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
              hv_seen hu_not_seen huv_undir ((hinv.q_isSome_iff x).mpr (Or.inl (hlist ▸ hx')))
              (underlying_adj.mpr ⟨hT.isDAG.ne_of_adj h2, Or.inl h2⟩)
            subst x
            have hidx := hinv.list_order v hv_mem w₁
              ((mem_pred_of_isDAG G hT.isDAG).mpr (TransGen.single h1)) (hlist ▸ hw₁')
            simp [hlist] at hidx
          · exact hinv.at_most_one_in_list x (hlist ▸ hx') w₁ (hlist ▸ hw₁')
              w₂ (hlist ▸ hw₂') h1 h2
      · refine ⟨Function.update base u qv, ?_, ?_, ?_⟩
        · intro x a hxa
          have hxu : x ≠ u := fun h => by rw [h, hu_not_ass] at hxa; cases hxa
          rw [Function.update_of_ne hxu]
          exact hbase_ass x a hxa
        · intro x hx qx hqx
          rcases List.mem_cons.mp hx with hxu | hx'
          · subst x
            simp only [Function.update_self, hqv, Option.some.injEq] at hqx
            subst qx
            have hA : ((inNeighbors G u).filter fun w => (st.label w).isSome) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              rw [Finset.mem_filter, mem_inNeighbors] at hw
              exact hpred_u_unseen w ((mem_predClosed G).mpr (ReflTransGen.single hw.1))
                ((hinv.q_isSome_iff w).mpr (Or.inr hw.2))
            dsimp only
            rw [hA, Function.update_self]
            simp [modRange_zero, Nat.mod_eq_of_lt qv.isLt]
          · have hxu : x ≠ u := fun h => hu_not_list (hlist ▸ h ▸ hx')
            dsimp only at hqx ⊢
            rw [Function.update_of_ne hxu] at hqx ⊢
            exact hbase_list x (hlist ▸ hx') qx hqx
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with hau | ha' <;>
          rcases List.mem_cons.mp hb with hbu | hb'
          · subst a; subst b; exact (hT.isDAG.irrefl u hab).elim
          · subst a
            have hbv : b = v := unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
              hv_seen hu_not_seen huv_undir ((hinv.q_isSome_iff b).mpr (Or.inl (hlist ▸ hb')))
              (underlying_adj.mpr ⟨hT.isDAG.ne_of_adj hab, Or.inl hab⟩)
            subst b
            have hvu : v ≠ u := (hT.isDAG.ne_of_adj huv).symm
            dsimp only
            rw [Function.update_of_ne hvu, Function.update_self, hqv]
          · subst b
            exfalso
            exact hpred_u_unseen a ((mem_predClosed G).mpr (ReflTransGen.single hab))
              ((hinv.q_isSome_iff a).mpr (Or.inl (hlist ▸ ha')))
          · have hau : a ≠ u := fun h => hu_not_list (hlist ▸ h ▸ ha')
            have hbu : b ≠ u := fun h => hu_not_list (hlist ▸ h ▸ hb')
            dsimp only
            rw [Function.update_of_ne hbu, Function.update_of_ne hau]
            exact hbase_edge a (hlist ▸ ha') b (hlist ▸ hb') hab
    | none =>
      have hall_in_seen : ∀ w, G.Adj w v → (st.q w).isSome := by
        intro w hwv
        have hnot := List.find?_eq_none.mp hfind w ((adj.mem_inList w v).mpr hwv)
        cases hqw : st.q w with
        | none => simp [hqw] at hnot
        | some _ => simp
      have hall_in_ass : ∀ w, G.Adj w v → (st.label w).isSome := by
        intro w hwv
        rcases (hinv.q_isSome_iff w).mp (hall_in_seen w hwv) with hwL | hwA
        · have hidx := hinv.list_order v hv_mem w
            ((mem_pred_of_isDAG G hT.isDAG).mpr (TransGen.single hwv)) hwL
          simp [hlist] at hidx
        · exact hwA
      let nextQ : Fin k := ⟨(qv.val + 1) % k, Nat.mod_lt _ hk⟩
      let newOut : List V := (adj.outList v).filter fun u => (st.q u).isNone
      let q' : V → Option (Fin k) := fun x => if x ∈ adj.outList v then some nextQ else st.q x
      let lab' : V → Option (Fin k) := Function.update st.label v (some qv)
      have hv_not_out : v ∉ adj.outList v := fun h => hT.isDAG.irrefl v ((adj.mem_outList v v).mp h)
      have hnewOut_unseen : ∀ u ∈ newOut, ¬ (st.q u).isSome := by
        intro u hu
        have hnone : (st.q u).isNone = true := (List.mem_filter.mp hu).2
        simp [Option.isNone_iff_eq_none.mp hnone]
      have hnewOut_adj : ∀ u ∈ newOut, G.Adj v u := fun u hu =>
        (adj.mem_outList v u).mp (List.mem_filter.mp hu).1
      have hnewOut_not_list : ∀ u ∈ newOut, u ∉ st.list := fun u hu hmem =>
        hnewOut_unseen u hu ((hinv.q_isSome_iff u).mpr (Or.inl hmem))
      have hnewOut_not_ass : ∀ u ∈ newOut, st.label u = none := fun u hu => by
        cases h : st.label u with
        | none => rfl
        | some _ =>
          exact (hnewOut_unseen u hu ((hinv.q_isSome_iff u).mpr (Or.inr (by simp [h])))).elim
      have hout_not_ass : ∀ u ∈ adj.outList v, st.label u = none := by
        intro u hu
        cases h : st.label u with
        | none => rfl
        | some _ =>
          have hvu : G.Adj v u := (adj.mem_outList v u).mp hu
          have hv_ass := hinv.pred_assigned u (by simp [h]) v
            ((mem_pred_of_isDAG G hT.isDAG).mpr (TransGen.single hvu))
          simp [hv_unassigned] at hv_ass
      have hseen_eq : {x | (q' x).isSome} =
          {x | (st.q x).isSome} ∪ {x | x ∈ adj.outList v} := by
        ext x; by_cases hx : x ∈ adj.outList v <;> simp [q', hx]
      have hA_v : ((inNeighbors G v).filter fun w => (st.label w).isSome) = inNeighbors G v := by
        ext w
        simp only [Finset.mem_filter, mem_inNeighbors, and_iff_left_iff_imp]
        exact hall_in_ass w
      have hv_base := hbase_list v hv_mem qv hqv
      dsimp only at hv_base
      rw [hA_v, ← card_pred_eq_sum_inNeighbors hT.isPolyforest v] at hv_base
      have hstate_eq : PolytreeState.mk (rest ++ newOut)
          (fun x => if x ∈ adj.outList v then
            (st.q v).map (fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩) else st.q x)
          (Function.update st.label v (st.q v)) =
        PolytreeState.mk (rest ++ newOut) q' lab' := by
        simp [q', lab', hqv, nextQ]
      dsimp only
      rw [show PolytreeState.mk (rest ++ (adj.outList v).filter fun u => (st.q u).isNone)
          (fun x => if x ∈ adj.outList v then
            (st.q v).map (fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩) else st.q x)
          (Function.update st.label v (st.q v)) =
          PolytreeState.mk (rest ++ newOut) q' lab' from hstate_eq]
      have hno_edge_new : ∀ a ∈ rest ++ newOut, ∀ b ∈ rest ++ newOut,
          G.Adj a b → a ∈ rest ∧ b ∈ rest := by
        intro a ha b hb hab
        have ha_not_new : a ∉ newOut := by
          intro han
          have hva : G.Adj v a := hnewOut_adj a han
          have hav_undir : (underlying G).Adj a v :=
            underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hva).symm, Or.inr hva⟩
          have hab_undir : (underlying G).Adj a b :=
            underlying_adj.mpr ⟨hT.isDAG.ne_of_adj hab, Or.inl hab⟩
          rcases List.mem_append.mp hb with hbr | hbn
          · have hbv : b = v := unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
              hv_seen (hnewOut_unseen a han) hav_undir
              ((hinv.q_isSome_iff b).mpr (Or.inl (by simp [hlist, hbr]))) hab_undir
            exact hv_not_rest (hbv ▸ hbr)
          · have hvb : G.Adj v b := hnewOut_adj b hbn
            exact not_avoidWalk_of_ne_adj hT.isTree.isAcyclic hav_undir
              (underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hvb).symm, Or.inr hvb⟩)
              (hT.isDAG.ne_of_adj hab)
              (avoidWalk_iff.mpr ⟨SimpleGraph.Walk.cons hab_undir SimpleGraph.Walk.nil,
                by simp [hT.isDAG.ne_of_adj hva, hT.isDAG.ne_of_adj hvb]⟩)
        have hb_not_new : b ∉ newOut := by
          intro hbn
          have hvb : G.Adj v b := hnewOut_adj b hbn
          have hbv_undir : (underlying G).Adj b v :=
            underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hvb).symm, Or.inr hvb⟩
          have hba_undir : (underlying G).Adj b a :=
            underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hab).symm, Or.inr hab⟩
          have har : a ∈ rest := (List.mem_append.mp ha).resolve_right ha_not_new
          have hav : a = v := unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
            hv_seen (hnewOut_unseen b hbn) hbv_undir
            ((hinv.q_isSome_iff a).mpr (Or.inl (by simp [hlist, har]))) hba_undir
          exact hv_not_rest (hav ▸ har)
        exact ⟨(List.mem_append.mp ha).resolve_right ha_not_new,
               (List.mem_append.mp hb).resolve_right hb_not_new⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hs : s ∈ adj.outList v
        · simp [q', hs]
        · simp [q', hs, hinv.s_seen]
      · intro x
        by_cases hxv : x = v
        · subst hxv; simp [q', lab', hv_not_out, hqv]
        · by_cases hxout : x ∈ adj.outList v
          · have hnotass := hout_not_ass x hxout
            by_cases hxseen : (st.q x).isSome
            · have hxL : x ∈ st.list :=
                ((hinv.q_isSome_iff x).mp hxseen).resolve_right (by simp [hnotass])
              have hxrest : x ∈ rest := (List.mem_cons.mp (hlist ▸ hxL)).resolve_left hxv
              simp [q', lab', hxout, hxrest]
            · have hxnew : x ∈ newOut := List.mem_filter.mpr ⟨hxout, by
                cases h : st.q x with
                | none => rfl
                | some _ => simp [h] at hxseen⟩
              simp [q', lab', hxout, hxnew]
          · have hxnotnew : x ∉ newOut := fun h => hxout (List.mem_filter.mp h).1
            simp only [q', hxout, ↓reduceIte, lab', Function.update_of_ne hxv, List.mem_append,
              hxnotnew, or_false]
            have hiff := hinv.q_isSome_iff x
            simpa [hlist, hxv] using hiff
      · intro x hx
        rcases List.mem_append.mp hx with hxrest | hxnew
        · have hxv : x ≠ v := fun h => hv_not_rest (h ▸ hxrest)
          simp only [lab', Function.update_of_ne hxv]
          exact hinv.list_disjoint_label x (by simp [hlist, hxrest])
        · have hxv : x ≠ v := fun h => hv_not_out (h ▸ (List.mem_filter.mp hxnew).1)
          simp only [lab', Function.update_of_ne hxv]
          exact hnewOut_not_ass x hxnew
      · rw [List.nodup_append]
        refine ⟨hrest_nodup, (adj.out_nodup v).filter _, fun x hxrest y hynew heq => ?_⟩
        subst heq
        exact hnewOut_not_list x hynew (by simp [hlist, hxrest])
      · intro x a hxa
        by_cases hxv : x = v
        · subst x
          simp only [lab', Function.update_self, Option.some.injEq] at hxa
          subst a
          simp [q', hv_not_out, hqv]
        · simp only [lab', Function.update_of_ne hxv] at hxa
          have hxnotout : x ∉ adj.outList v := fun h => by
            rw [hout_not_ass x h] at hxa; cases hxa
          simp only [q', hxnotout, ↓reduceIte]
          exact hinv.label_eq_q x a hxa
      · rw [hseen_eq]
        exact setConnected_union_star hinv.seen_connected hv_seen fun u hu =>
          have hvu := (adj.mem_outList v u).mp hu
          underlying_adj.mpr ⟨hT.isDAG.ne_of_adj hvu, Or.inl hvu⟩
      · intro x hx y hy hyL
        have hno_new_pred : ∀ u ∈ newOut, ∀ z ∈ rest ++ newOut, ¬ TransGen G.Adj u z := by
          intro u hu z hz huz
          have hvu : G.Adj v u := hnewOut_adj u hu
          have huv_undir : (underlying G).Adj u v :=
            underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hvu).symm, Or.inr hvu⟩
          have haw : AvoidWalk G v u z :=
            avoidWalk_of_succClosed hT.isDAG hvu ((mem_succClosed G).mpr huz.to_reflTransGen)
          rcases List.mem_append.mp hz with hzrest | hznew
          · exact avoidWalk_disjoint_of_connected hT.isTree.isAcyclic hinv.seen_connected
              hv_seen (hnewOut_unseen u hu) huv_undir
              ((hinv.q_isSome_iff z).mpr (Or.inl (by simp [hlist, hzrest]))) haw
          · have hne_uz : u ≠ z := hT.isDAG.ne_of_transGen huz
            have hvz : G.Adj v z := hnewOut_adj z hznew
            exact not_avoidWalk_of_ne_adj hT.isTree.isAcyclic huv_undir
              (underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hvz).symm, Or.inr hvz⟩) hne_uz haw
        have hy_rest : y ∈ rest := by
          rcases List.mem_append.mp hyL with hyr | hyn
          · exact hyr
          · exact (hno_new_pred y hyn x hx ((mem_pred_of_isDAG G hT.isDAG).mp hy)).elim
        rcases List.mem_append.mp hx with hxrest | hxnew
        · rw [List.idxOf_append_of_mem hy_rest, List.idxOf_append_of_mem hxrest]
          have h1 := hinv.list_order x (by simp [hlist, hxrest]) y hy (by simp [hlist, hy_rest])
          have hxv : x ≠ v := fun h => hv_not_rest (h ▸ hxrest)
          have hyv : y ≠ v := fun h => hv_not_rest (h ▸ hy_rest)
          simp only [hlist, List.idxOf_cons_ne _ hxv.symm, List.idxOf_cons_ne _ hyv.symm] at h1
          omega
        · rw [List.idxOf_append_of_mem hy_rest]
          have hx_not_rest : x ∉ rest := fun h => hnewOut_not_list x hxnew (by simp [hlist, h])
          rw [List.idxOf_append_of_notMem hx_not_rest]
          have hlt := List.idxOf_lt_length_iff.mpr hy_rest
          omega
      · intro x hx y hy
        by_cases hxv : x = v
        · subst x
          rw [pred_eq_biUnion_inNeighbors G hT.isDAG v, Finset.mem_biUnion] at hy
          obtain ⟨w, hwv, hyw⟩ := hy
          have hw_ass := hall_in_ass w ((mem_inNeighbors G).mp hwv)
          have hy_ass : (st.label y).isSome := by
            rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed G).mp hyw) with rfl | hyt
            · exact hw_ass
            · exact hinv.pred_assigned w hw_ass y ((mem_pred_of_isDAG G hT.isDAG).mpr hyt)
          by_cases hyv : y = v
          · subst y; simp [lab']
          · simp [lab', Function.update_of_ne hyv, hy_ass]
        · simp only [lab', Function.update_of_ne hxv] at hx
          by_cases hyv : y = v
          · subst y; simp [lab']
          · simp only [lab', Function.update_of_ne hyv]
            exact hinv.pred_assigned x hx y hy
      · intro x hx y hxy
        by_cases hxv : x = v
        · subst x
          have hyo : y ∈ adj.outList v := (adj.mem_outList v y).mpr hxy
          simp [q', hyo]
        · simp only [lab', Function.update_of_ne hxv] at hx
          by_cases hyo : y ∈ adj.outList v
          · simp [q', hyo]
          · simp [q', hyo, hinv.assigned_out_seen x hx y hxy]
      · intro x hx w₁ hw₁ w₂ hw₂ h1 h2
        have h1' := hno_edge_new w₁ hw₁ x hx h1
        have h2' := hno_edge_new w₂ hw₂ x hx h2
        exact hinv.at_most_one_in_list x (by simp [hlist, h1'.2]) w₁ (by simp [hlist, h1'.1])
          w₂ (by simp [hlist, h2'.1]) h1 h2
      · let base' : V → Fin k := fun x => if x ∈ newOut then base v else base x
        have hpredClosed_v_agents :
            (Finset.univ.filter fun j : Fin k => ∃ y ∈ predClosed G v, lab' y = some j) =
              modRange k hk (base v) (predClosed G v).card := by
          ext j
          rw [card_predClosed, modRange_succ]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, predClosed_eq_insert_pred,
            Finset.mem_insert]
          constructor
          · rintro ⟨y, rfl | hyp, hyj⟩
            · left
              simp only [lab', Function.update_self, Option.some.injEq] at hyj
              exact Fin.ext (by rw [← hyj, hv_base.1])
            · right
              have hyv : y ≠ v := fun h => not_self_mem_pred G v (h ▸ hyp)
              simp only [lab', Function.update_of_ne hyv] at hyj
              rw [pred_eq_biUnion_inNeighbors G hT.isDAG v, Finset.mem_biUnion] at hyp
              obtain ⟨w, hwv, hyw⟩ := hyp
              have hmem : j ∈ Finset.univ.filter fun j' : Fin k =>
                  ∃ w' ∈ inNeighbors G v, ∃ y' ∈ predClosed G w', st.label y' = some j' := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨w, hwv, y, hyw, hyj⟩
              rwa [hv_base.2] at hmem
          · rintro (rfl | hmr)
            · refine ⟨v, Or.inl rfl, ?_⟩
              simp only [lab', Function.update_self, Option.some.injEq]
              exact Fin.ext hv_base.1
            · rw [← hv_base.2, Finset.mem_filter] at hmr
              obtain ⟨-, w, hwv, y, hyw, hyj⟩ := hmr
              have hyp : y ∈ pred G v := by
                rw [pred_eq_biUnion_inNeighbors G hT.isDAG v, Finset.mem_biUnion]
                exact ⟨w, hwv, hyw⟩
              have hyv : y ≠ v := fun h => not_self_mem_pred G v (h ▸ hyp)
              exact ⟨y, Or.inr hyp, by simp only [lab', Function.update_of_ne hyv]; exact hyj⟩
        refine ⟨base', ?_, ?_, ?_⟩
        · intro x a hxa
          by_cases hxv : x = v
          · subst x
            simp only [lab', Function.update_self, Option.some.injEq] at hxa
            subst a
            have hv_not_new : v ∉ newOut := fun h => hv_not_out (List.mem_filter.mp h).1
            simp only [base', hv_not_new, ↓reduceIte]
            exact ⟨hv_base.1, hpredClosed_v_agents⟩
          · simp only [lab', Function.update_of_ne hxv] at hxa
            have hx_not_new : x ∉ newOut := fun h => by
              rw [hnewOut_not_ass x h] at hxa; cases hxa
            simp only [base', hx_not_new, ↓reduceIte]
            have hba := hbase_ass x a hxa
            refine ⟨hba.1, ?_⟩
            rw [← hba.2]
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, hyx, hyj⟩
              have hyv : y ≠ v := by
                intro heq; subst y
                have hv_ass := hinv.pred_assigned x (by simp [hxa]) v
                  ((mem_pred_of_isDAG G hT.isDAG).mpr
                    ((reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed G).mp hyx)).resolve_left
                      hxv))
                simp [hv_unassigned] at hv_ass
              exact ⟨y, hyx, by simpa [lab', Function.update_of_ne hyv] using hyj⟩
            · rintro ⟨y, hyx, hyj⟩
              have hyv : y ≠ v := fun h => by rw [h, hv_unassigned] at hyj; cases hyj
              exact ⟨y, hyx, by simp only [lab', Function.update_of_ne hyv]; exact hyj⟩
        · intro x hx qx hqx
          rcases List.mem_append.mp hx with hxrest | hxnew
          · have hx_not_new : x ∉ newOut := fun h => hnewOut_not_list x h (by simp [hlist, hxrest])
            have hbase'_x : base' x = base x := by simp [base', hx_not_new]
            by_cases hxout : x ∈ adj.outList v
            · have hvx : G.Adj v x := (adj.mem_outList v x).mp hxout
              simp only [q', hxout, ↓reduceIte, Option.some.injEq] at hqx
              subst qx
              have hbase_vx : st.q x = some (base v) :=
                hbase_edge v hv_mem x (by simp [hlist, hxrest]) hvx
              have hx_prev := hbase_list x (by simp [hlist, hxrest]) (base v) hbase_vx
              dsimp only at hx_prev
              set A_old := (inNeighbors G x).filter fun w => (st.label w).isSome
              set A_new := (inNeighbors G x).filter fun w => (lab' w).isSome
              have hv_not_Aold : v ∉ A_old := by simp [A_old, hv_unassigned]
              have hA_eq : A_new = insert v A_old := by
                ext w
                by_cases hwv : w = v
                · subst w; simp [A_new, lab', mem_inNeighbors, hvx]
                · simp [A_new, A_old, lab', hwv]
              have hM_eq : (∑ w ∈ A_new, (predClosed G w).card) =
                  (∑ w ∈ A_old, (predClosed G w).card) + (predClosed G v).card := by
                rw [hA_eq, Finset.sum_insert hv_not_Aold, Nat.add_comm]
              dsimp only
              rw [hbase'_x]
              change nextQ.val = ((base x).val + ∑ w ∈ A_new, (predClosed G w).card) % k ∧
                (Finset.univ.filter fun j : Fin k =>
                  ∃ w ∈ A_new, ∃ y ∈ predClosed G w, lab' y = some j) =
                modRange k hk (base x) (∑ w ∈ A_new, (predClosed G w).card)
              rw [hM_eq]
              refine ⟨?_, ?_⟩
              · simp only [nextQ]
                rw [hv_base.1, Nat.mod_add_mod, ← Nat.add_assoc, Nat.add_assoc (base v).val,
                  ← card_predClosed G v, hx_prev.1, Nat.mod_add_mod]
              · rw [modRange_add]
                have hbase_mod : (⟨((base x).val + ∑ w ∈ A_old, (predClosed G w).card) % k,
                    Nat.mod_lt _ hk⟩ : Fin k) = base v := Fin.ext hx_prev.1.symm
                rw [hbase_mod, ← hpredClosed_v_agents, ← hx_prev.2]
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  hA_eq, Finset.mem_insert]
                constructor
                · rintro ⟨w, rfl | hw, y, hyw, hyj⟩
                  · exact Or.inr ⟨y, hyw, hyj⟩
                  · left
                    have hyv : y ≠ v := by
                      intro heq; subst y
                      have hwa : (st.label w).isSome := (Finset.mem_filter.mp hw).2
                      have hne_wv : w ≠ v := fun h => hv_not_Aold (h ▸ hw)
                      have hv_ass := hinv.pred_assigned w hwa v
                        ((mem_pred_of_isDAG G hT.isDAG).mpr
                          ((reflTransGen_iff_eq_or_transGen.mp
                            ((mem_predClosed G).mp hyw)).resolve_left hne_wv))
                      simp [hv_unassigned] at hv_ass
                    exact ⟨w, hw, y, hyw, by simpa [lab', Function.update_of_ne hyv] using hyj⟩
                · rintro (⟨w, hw, y, hyw, hyj⟩ | ⟨y, hyv, hyj⟩)
                  · have hyne : y ≠ v := fun h => by rw [h, hv_unassigned] at hyj; cases hyj
                    exact ⟨w, Or.inr hw, y, hyw,
                      by simp only [lab', Function.update_of_ne hyne]; exact hyj⟩
                  · exact ⟨v, Or.inl rfl, y, hyv, hyj⟩
            · simp only [q', hxout, ↓reduceIte] at hqx
              have hnot_adj : ¬ G.Adj v x := fun h => hxout ((adj.mem_outList v x).mpr h)
              have hx_prev := hbase_list x (by simp [hlist, hxrest]) qx hqx
              dsimp only at hx_prev ⊢
              rw [hbase'_x]
              have hA_eq : ((inNeighbors G x).filter fun w => (lab' w).isSome) =
                  (inNeighbors G x).filter fun w => (st.label w).isSome := by
                ext w
                by_cases hwv : w = v
                · subst w; simp [mem_inNeighbors, hnot_adj]
                · simp [lab', Function.update_of_ne hwv]
              rw [hA_eq]
              refine ⟨hx_prev.1, ?_⟩
              rw [← hx_prev.2]
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨w, hw, y, hyw, hyj⟩
                have hwa : (st.label w).isSome := hw.2
                have hwv : w ≠ v := fun h => by rw [h, hv_unassigned] at hwa; simp at hwa
                have hyv : y ≠ v := by
                  intro heq; subst y
                  have hv_ass := hinv.pred_assigned w hwa v
                    ((mem_pred_of_isDAG G hT.isDAG).mpr
                      ((reflTransGen_iff_eq_or_transGen.mp
                        ((mem_predClosed G).mp hyw)).resolve_left hwv))
                  simp [hv_unassigned] at hv_ass
                exact ⟨w, hw, y, hyw, by simpa [lab', Function.update_of_ne hyv] using hyj⟩
              · rintro ⟨w, hw, y, hyw, hyj⟩
                have hyv : y ≠ v := fun h => by rw [h, hv_unassigned] at hyj; cases hyj
                exact ⟨w, hw, y, hyw, by simp only [lab', Function.update_of_ne hyv]; exact hyj⟩
          · have hxout : x ∈ adj.outList v := (List.mem_filter.mp hxnew).1
            have hvx : G.Adj v x := (adj.mem_outList v x).mp hxout
            simp only [q', hxout, ↓reduceIte, Option.some.injEq] at hqx
            subst qx
            have hA_eq : ((inNeighbors G x).filter fun w => (lab' w).isSome) = {v} := by
              ext w
              simp only [Finset.mem_filter, mem_inNeighbors, Finset.mem_singleton]
              constructor
              · rintro ⟨hwx, hwa⟩
                by_cases hwv : w = v
                · exact hwv
                · simp only [lab', Function.update_of_ne hwv] at hwa
                  exact unique_neighbor_in_connected hT.isTree.isAcyclic hinv.seen_connected
                    hv_seen (hnewOut_unseen x hxnew)
                    (underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hvx).symm, Or.inr hvx⟩)
                    ((hinv.q_isSome_iff w).mpr (Or.inr hwa))
                    (underlying_adj.mpr ⟨(hT.isDAG.ne_of_adj hwx).symm, Or.inr hwx⟩)
              · rintro rfl; exact ⟨hvx, by simp [lab']⟩
            dsimp only
            rw [hA_eq]
            simp only [base', hxnew, ↓reduceIte, Finset.sum_singleton, Finset.mem_singleton,
              exists_eq_left]
            refine ⟨?_, hpredClosed_v_agents⟩
            simp only [nextQ]
            rw [hv_base.1, Nat.mod_add_mod, Nat.add_assoc, ← card_predClosed G v]
        · intro a ha b hb hab
          have hab' := hno_edge_new a ha b hb hab
          have ha_not_new : a ∉ newOut := fun h => hnewOut_not_list a h (by simp [hlist, hab'.1])
          have hnot_vb : ¬ G.Adj v b := by
            intro hvb
            have hav : a = v := hinv.at_most_one_in_list b (by simp [hlist, hab'.2])
              a (by simp [hlist, hab'.1]) v hv_mem hab hvb
            exact hv_not_rest (hav ▸ hab'.1)
          have hb_not_out : b ∉ adj.outList v := fun h => hnot_vb ((adj.mem_outList v b).mp h)
          simp only [q', hb_not_out, ↓reduceIte, base', ha_not_new]
          exact hbase_edge a (by simp [hlist, hab'.1]) b (by simp [hlist, hab'.2]) hab

private theorem polytreeFullInv_iter (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    PolytreeFullInv G s hk (polytreeIter adj hk s t) := by
  induction t with
  | zero => exact polytreeFullInv_init hT s hk
  | succ t ih => rw [polytreeIter_succ]; exact polytreeFullInv_step hT adj s hk ih

/-- Monotonicity of `seen` and `label` across iterations of Algorithm 1. -/
private theorem polytreeStep_mono (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} (hinv : PolytreeFullInv G s hk st) :
    (∀ x, (st.q x).isSome → ((polytreeStep adj hk st).q x).isSome) ∧
    (∀ x a, st.label x = some a → (polytreeStep adj hk st).label x = some a) := by
  cases hlist : st.list with
  | nil => exact ⟨fun _ h => by simpa [polytreeStep, hlist] using h,
                  fun _ _ h => by simpa [polytreeStep, hlist] using h⟩
  | cons v rest =>
    have hv_mem : v ∈ st.list := by simp [hlist]
    have hv_seen : (st.q v).isSome := (hinv.q_isSome_iff v).mpr (Or.inl hv_mem)
    obtain ⟨qv, hqv⟩ := Option.isSome_iff_exists.mp hv_seen
    have hv_unass : st.label v = none := hinv.list_disjoint_label v hv_mem
    cases hfind : (adj.inList v).find? fun u => (st.q u).isNone with
    | some u =>
      refine ⟨fun x hx => ?_, fun x a h => by simpa [polytreeStep, hlist, hfind] using h⟩
      simp only [polytreeStep, hlist, hfind]
      by_cases hxu : x = u
      · subst x; simp [hqv]
      · simp [Function.update_of_ne hxu, hx]
    | none =>
      refine ⟨fun x hx => ?_, fun x a hxa => ?_⟩
      · simp only [polytreeStep, hlist, hfind]
        by_cases hxo : x ∈ adj.outList v
        · simp [hxo, hqv]
        · simp [hxo, hx]
      · simp only [polytreeStep, hlist, hfind]
        have hxv : x ≠ v := fun h => by rw [h, hv_unass] at hxa; cases hxa
        rw [Function.update_of_ne hxv]; exact hxa

omit [Fintype V] in
private theorem polytreeIter_mono [Finite V] (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (∀ x, ((polytreeIter adj hk s t₁).q x).isSome → ((polytreeIter adj hk s t₂).q x).isSome) ∧
    (∀ x a, (polytreeIter adj hk s t₁).label x = some a →
      (polytreeIter adj hk s t₂).label x = some a) := by
  have _ : Fintype V := Fintype.ofFinite V
  induction hle with
  | refl => exact ⟨fun _ h => h, fun _ _ h => h⟩
  | @step m _ ih =>
    have hst := polytreeStep_mono adj s hk (polytreeFullInv_iter hT adj s hk m)
    rw [polytreeIter_succ]
    exact ⟨fun x hx => hst.1 x (ih.1 x hx), fun x a hxa => hst.2 x a (ih.2 x a hxa)⟩

/-- Strict progress of the measure `|seen| + |assigned|` on every non-empty step. -/
private theorem polytreeStep_progress (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) {st : PolytreeState V k} (hinv : PolytreeFullInv G s hk st)
    (hne : st.list ≠ []) :
    (Finset.univ.filter fun x => (st.q x).isSome).card +
      (Finset.univ.filter fun x => (st.label x).isSome).card <
    (Finset.univ.filter fun x => ((polytreeStep adj hk st).q x).isSome).card +
      (Finset.univ.filter fun x => ((polytreeStep adj hk st).label x).isSome).card := by
  have hmono := polytreeStep_mono adj s hk hinv
  have hsub_q : (Finset.univ.filter fun x => (st.q x).isSome) ⊆
      Finset.univ.filter fun x => ((polytreeStep adj hk st).q x).isSome := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hmono.1 x hx
  have hsub_l : (Finset.univ.filter fun x => (st.label x).isSome) ⊆
      Finset.univ.filter fun x => ((polytreeStep adj hk st).label x).isSome := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
    simp [hmono.2 x a ha]
  cases hlist : st.list with
  | nil => exact (hne hlist).elim
  | cons v rest =>
    have hv_mem : v ∈ st.list := by simp [hlist]
    have hv_seen : (st.q v).isSome := (hinv.q_isSome_iff v).mpr (Or.inl hv_mem)
    obtain ⟨qv, hqv⟩ := Option.isSome_iff_exists.mp hv_seen
    have hv_unass : st.label v = none := hinv.list_disjoint_label v hv_mem
    cases hfind : (adj.inList v).find? fun u => (st.q u).isNone with
    | some u =>
      have hu_isNone : (st.q u).isNone = true := by
        simpa using @List.find?_some _ (fun x => (st.q x).isNone) _ _ hfind
      have hu_none : st.q u = none := Option.isNone_iff_eq_none.mp hu_isNone
      have hss : (Finset.univ.filter fun x => (st.q x).isSome) ⊂
          Finset.univ.filter fun x => ((polytreeStep adj hk st).q x).isSome := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub_q, fun heq => ?_⟩
        have hu_mem : u ∈ Finset.univ.filter fun x => ((polytreeStep adj hk st).q x).isSome := by
          simp [polytreeStep, hlist, hfind, hqv]
        rw [← heq, Finset.mem_filter] at hu_mem
        simp [hu_none] at hu_mem
      have h1 := Finset.card_lt_card hss
      have h2 := Finset.card_le_card hsub_l
      omega
    | none =>
      have hss : (Finset.univ.filter fun x => (st.label x).isSome) ⊂
          Finset.univ.filter fun x => ((polytreeStep adj hk st).label x).isSome := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub_l, fun heq => ?_⟩
        have hv_lmem : v ∈ Finset.univ.filter fun x =>
            ((polytreeStep adj hk st).label x).isSome := by
          simp [polytreeStep, hlist, hfind, hqv]
        rw [← heq, Finset.mem_filter] at hv_lmem
        simp [hv_unass] at hv_lmem
      have h1 := Finset.card_le_card hsub_q
      have h2 := Finset.card_lt_card hss
      omega

private theorem polytreeIter_list_empty (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) :
    (polytreeIter adj hk s (2 * Fintype.card V)).list = [] := by
  by_contra hne
  have hgrow : ∀ t ≤ 2 * Fintype.card V,
      t + 1 ≤ (Finset.univ.filter fun x => ((polytreeIter adj hk s t).q x).isSome).card +
        (Finset.univ.filter fun x => ((polytreeIter adj hk s t).label x).isSome).card := by
    intro t ht
    induction t with
    | zero =>
      have hs : s ∈ Finset.univ.filter fun x => ((polytreeIter adj hk s 0).q x).isSome := by
        simp [polytreeIter_zero, polytreeInit]
      have hpos := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    | succ t ih =>
      have hne_t : (polytreeIter adj hk s t).list ≠ [] := by
        intro hnil
        have hfix : ∀ m, (polytreeIter adj hk s (t + m)).list = [] := by
          intro m
          induction m with
          | zero => exact hnil
          | succ m ihm =>
            rw [← Nat.add_assoc, polytreeIter_succ]
            simp [polytreeStep, ihm]
        have hfin := hfix (2 * Fintype.card V - t)
        rw [Nat.add_sub_cancel' (by omega)] at hfin
        exact hne hfin
      have hstep := polytreeStep_progress adj s hk (polytreeFullInv_iter hT adj s hk t) hne_t
      rw [← polytreeIter_succ] at hstep
      have hprev := ih (by omega)
      omega
  have h1 := hgrow (2 * Fintype.card V) le_rfl
  have h2 : (Finset.univ.filter fun x =>
      ((polytreeIter adj hk s (2 * Fintype.card V)).q x).isSome).card ≤ Fintype.card V :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h3 : (Finset.univ.filter fun x =>
      ((polytreeIter adj hk s (2 * Fintype.card V)).label x).isSome).card ≤ Fintype.card V :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

omit [Fintype V] in
/-- **Claim 1 (`notnullifonlist`)**: at every iteration `t` of Algorithm 1, `q(x) ∈ K` iff `x` is
currently in `L` or was in `L` at some earlier iteration `j ≤ t`. -/
theorem polytree_claim1_notnullifonlist [Finite V] (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) (x : V) :
    ((polytreeIter adj hk s t).q x).isSome ↔
      ∃ j ≤ t, x ∈ (polytreeIter adj hk s j).list := by
  have _ : Fintype V := Fintype.ofFinite V
  induction t with
  | zero =>
    constructor
    · intro h
      have hinv := polytreeFullInv_iter hT adj s hk 0
      rcases (hinv.q_isSome_iff x).mp h with hx | hx
      · exact ⟨0, le_rfl, hx⟩
      · simp [polytreeIter_zero, polytreeInit] at hx
    · rintro ⟨j, hj, hmem⟩
      have hj0 : j = 0 := by omega
      subst j
      exact ((polytreeFullInv_iter hT adj s hk 0).q_isSome_iff x).mpr (Or.inl hmem)
  | succ t ih =>
    have hinv := polytreeFullInv_iter hT adj s hk (t + 1)
    constructor
    · intro h
      rcases (hinv.q_isSome_iff x).mp h with hx | hx
      · exact ⟨t + 1, le_rfl, hx⟩
      · by_cases hprev : ((polytreeIter adj hk s t).q x).isSome
        · obtain ⟨j, hj, hmem⟩ := ih.mp hprev
          exact ⟨j, by omega, hmem⟩
        · exfalso
          have hst := polytreeFullInv_iter hT adj s hk t
          cases hlist : (polytreeIter adj hk s t).list with
          | nil =>
            rw [polytreeIter_succ, polytreeStep, hlist] at hx
            exact hprev ((hst.q_isSome_iff x).mpr (Or.inr hx))
          | cons v rest =>
            rw [polytreeIter_succ, polytreeStep, hlist] at hx
            cases hfind : (adj.inList v).find? fun u =>
                ((polytreeIter adj hk s t).q u).isNone with
            | some u =>
              simp only [hfind] at hx
              exact hprev ((hst.q_isSome_iff x).mpr (Or.inr hx))
            | none =>
              simp only [hfind] at hx
              by_cases hxv : x = v
              · subst x
                exact hprev ((hst.q_isSome_iff v).mpr (Or.inl (by simp [hlist])))
              · simp only [Function.update_of_ne hxv] at hx
                exact hprev ((hst.q_isSome_iff x).mpr (Or.inr hx))
    · rintro ⟨j, hj, hmem⟩
      have hqj : ((polytreeIter adj hk s j).q x).isSome :=
        ((polytreeFullInv_iter hT adj s hk j).q_isSome_iff x).mpr (Or.inl hmem)
      exact (polytreeIter_mono hT adj s hk hj).1 x hqj

omit [Fintype V] in
/-- **Claim 2 (`notnull`)**: whenever Algorithm 1 assigns a vertex `x` to `q(x)` at step `t`, the
value `q(x)` is a valid agent in `Fin k` (not `NULL`). -/
theorem polytree_claim2_notnull [Finite V] (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) (v : V) (rest : List V)
    (hhead : (polytreeIter adj hk s t).list = v :: rest) :
    ((polytreeIter adj hk s t).q v).isSome := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ((polytreeFullInv_iter hT adj s hk t).q_isSome_iff v).mpr (Or.inl (by simp [hhead]))

omit [Fintype V] in
/-- **Claim 3 (`adding-to-L`)**: each vertex `x` enters the list `L` at most once (once `x` leaves
`L`, it never re-enters `L` at any later iteration). -/
theorem polytree_claim3_adding_to_L [Finite V] (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (x : V) {t₁ t₂ t₃ : ℕ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (h1 : x ∈ (polytreeIter adj hk s t₁).list)
    (h2 : x ∉ (polytreeIter adj hk s t₂).list) :
    x ∉ (polytreeIter adj hk s t₃).list := by
  have _ : Fintype V := Fintype.ofFinite V
  have hq1 : ((polytreeIter adj hk s t₁).q x).isSome :=
    ((polytreeFullInv_iter hT adj s hk t₁).q_isSome_iff x).mpr (Or.inl h1)
  have hq2 : ((polytreeIter adj hk s t₂).q x).isSome :=
    (polytreeIter_mono hT adj s hk h12).1 x hq1
  have hlab2 : ((polytreeIter adj hk s t₂).label x).isSome :=
    ((polytreeFullInv_iter hT adj s hk t₂).q_isSome_iff x).mp hq2 |>.resolve_left h2
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hlab2
  have hlab3 := (polytreeIter_mono hT adj s hk h23).2 x a ha
  intro h3
  have hnone := (polytreeFullInv_iter hT adj s hk t₃).list_disjoint_label x h3
  rw [hnone] at hlab3
  cases hlab3

/-- **Claim 4 (`complete-allocation`)**: Algorithm 1 terminates within `2 |V|` iterations, and
every vertex `x ∈ V` is assigned to an agent in `Fin k` exactly once (its assigned agent never
changes once set). -/
theorem polytree_claim4_complete_allocation (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) :
    (polytreeIter adj hk s (2 * Fintype.card V)).list = [] ∧
    (∀ x : V, ((polytreeIter adj hk s (2 * Fintype.card V)).label x).isSome) ∧
    (∀ x t₁ t₂ a, t₁ ≤ t₂ → (polytreeIter adj hk s t₁).label x = some a →
      (polytreeIter adj hk s t₂).label x = some a) := by
  have hempty := polytreeIter_list_empty hT adj s hk
  have hinv := polytreeFullInv_iter hT adj s hk (2 * Fintype.card V)
  have hall : ∀ x : V, ((polytreeIter adj hk s (2 * Fintype.card V)).label x).isSome := by
    have hlab_iff_q : ∀ y, ((polytreeIter adj hk s (2 * Fintype.card V)).label y).isSome ↔
        ((polytreeIter adj hk s (2 * Fintype.card V)).q y).isSome := by
      intro y
      rw [hinv.q_isSome_iff y, hempty]
      simp
    intro x
    obtain ⟨p⟩ := hT.isTree.connected s x
    have hwalk : ∀ {a b : V}, (underlying G).Walk a b →
        ((polytreeIter adj hk s (2 * Fintype.card V)).label a).isSome →
        ((polytreeIter adj hk s (2 * Fintype.card V)).label b).isSome := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a c b hac w ih =>
        intro ha
        apply ih
        rcases (underlying_adj.mp hac).2 with hdir | hrev
        · exact (hlab_iff_q c).mpr (hinv.assigned_out_seen a ha c hdir)
        · exact hinv.pred_assigned a ha c
            ((mem_pred_of_isDAG G hT.isDAG).mpr (TransGen.single hrev))
    exact hwalk p ((hlab_iff_q s).mpr hinv.s_seen)
  exact ⟨hempty, hall, fun x t₁ t₂ a hle h => (polytreeIter_mono hT adj s hk hle).2 x a h⟩

/-- **Claim 5 (`listconnected`)**: at every iteration `t`, (a) for every `x ∈ L`, every
predecessor `y ∈ pred(x) ∩ L` appears strictly before `x` in `L`, and (b) the vertices with
`q(x) ∈ K` induce a weakly connected subgraph of `G`. -/
theorem polytree_claim5_listconnected (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (∀ x ∈ (polytreeIter adj hk s t).list, ∀ y ∈ pred G x,
      y ∈ (polytreeIter adj hk s t).list →
        (polytreeIter adj hk s t).list.idxOf y < (polytreeIter adj hk s t).list.idxOf x) ∧
    SetConnected (underlying G) {x | ((polytreeIter adj hk s t).q x).isSome} :=
  ⟨(polytreeFullInv_iter hT adj s hk t).list_order,
   (polytreeFullInv_iter hT adj s hk t).seen_connected⟩

/-- **Claim 6 (`predecessors`)**: whenever vertex `x` is assigned to an agent at iteration `t`,
every strict predecessor `y ∈ pred(x)` has already been assigned. -/
theorem polytree_claim6_predecessors (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) (x : V)
    (hx : ((polytreeIter adj hk s t).label x).isSome) :
    ∀ y ∈ pred G x, ((polytreeIter adj hk s t).label y).isSome :=
  (polytreeFullInv_iter hT adj s hk t).pred_assigned x hx

/-- **Claim 7 (`morethangood`)**: at any iteration `t` where `x` has been assigned to `q(x) = qx`,
either (a) every agent in `Fin k` dominates `x`, or (b) the set of agents assigned items in
`pred[x]` is the cyclic interval `[qx - |pred(x)|, qx]_k` of size `|pred[x]|`. -/
theorem polytree_claim7_morethangood (hT : IsPolytree G) (adj : AdjLists G) (s : V)
    {k : ℕ} (hk : 0 < k) (t : ℕ) (x : V) (qx : Fin k)
    (hx : (polytreeIter adj hk s t).label x = some qx) :
    let dom := Finset.univ.filter fun j : Fin k =>
      ∃ y ∈ predClosed G x, (polytreeIter adj hk s t).label y = some j
    dom = Finset.univ ∨
      (dom = cyclicInterval k hk ((qx.val : ℤ) - (pred G x).card) (qx.val : ℤ) ∧
        dom.card = (predClosed G x).card) := by
  have hinv := polytreeFullInv_iter hT adj s hk t
  obtain ⟨base, hbase_ass, -, -⟩ := hinv.has_base
  obtain ⟨hqval, hdom_eq⟩ := hbase_ass x qx hx
  dsimp only
  rw [hdom_eq]
  by_cases hge : k ≤ (predClosed G x).card
  · exact Or.inl (modRange_eq_univ_of_le hk (base x) hge)
  · right
    have hlt : (predClosed G x).card ≤ k := by omega
    have hpos : 0 < (predClosed G x).card := card_predClosed_pos G x
    have hsub : (predClosed G x).card - 1 = (pred G x).card := by rw [card_predClosed]; omega
    have hci := modRange_eq_cyclicInterval hk (base x) qx hpos hlt (by rw [hsub]; exact hqval)
    rw [hsub] at hci
    exact ⟨hci, by rw [card_modRange, min_eq_right hlt]⟩

/-- **Theorem `thm:forests` (goodness)**: Algorithm 1 produces a good allocation on every finite
polytree `G` for every `k`. -/
theorem polytreeAllocation_isGood (hT : IsPolytree G) (adj : AdjLists G) (s : V) (k : ℕ) :
    IsGood G (polytreeAllocation adj s k) := by
  unfold polytreeAllocation
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    rw [isGood_iff_card_dominatingAgents]
    intro v
    have hcomp := polytree_claim4_complete_allocation hT adj s hk
    obtain ⟨qv, hqv⟩ := Option.isSome_iff_exists.mp (hcomp.2.1 v)
    have hinv := polytreeFullInv_iter hT adj s hk (2 * Fintype.card V)
    obtain ⟨base, hbase_ass, -, -⟩ := hinv.has_base
    obtain ⟨-, hdom_eq⟩ := hbase_ass v qv hqv
    have hset : dominatingAgents G
        (Allocation.ofLabeling (polytreeIter adj hk s (2 * Fintype.card V)).label) v =
        Finset.univ.filter fun j : Fin k =>
          ∃ y ∈ predClosed G v, (polytreeIter adj hk s (2 * Fintype.card V)).label y = some j := by
      ext j
      simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
        Allocation.toLabeling_ofLabeling, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset, hdom_eq, card_modRange, Fintype.card_fin]
  · simp only [hk, ↓reduceDIte]
    rw [isGood_iff_card_dominatingAgents]
    intro v
    have hk0 : k = 0 := by omega
    subst k
    have hemp : dominatingAgents G (Allocation.empty : Allocation V (Fin 0)) v = ∅ := by
      ext i; exact Fin.elim0 i
    simp [hemp]

/-- **Theorem `thm:forests` (optimality)**: Algorithm 1 produces an optimal allocation minimizing
total dissatisfaction on every finite polytree `G` for every `k`. -/
theorem polytreeAllocation_isOptimal (hT : IsPolytree G) (adj : AdjLists G) (s : V) (k : ℕ) :
    IsOptimal G (polytreeAllocation adj s k) :=
  (polytreeAllocation_isGood hT adj s k).isOptimal

omit [DecidableEq V] in
/-- **Polyforest corollary (Theorem `thm:forests` + Observation `obs:disconnected`)**: every finite
polyforest admits a good (hence optimal) allocation for every `k`. -/
theorem polyforest_exists_good_allocation (hF : IsPolyforest G) (k : ℕ) :
    ∃ π : Allocation V (Fin k), IsGood G π ∧ IsOptimal G π := by
  classical
  let H := underlying G
  let comp (c : H.ConnectedComponent) := {v : V // H.connectedComponentMk v = c}
  let subG (c : H.ConnectedComponent) : Digraph (comp c) :=
    ⟨fun a b => G.Adj a.1 b.1⟩
  have hsub_polytree : ∀ c : H.ConnectedComponent, IsPolytree (subG c) := by
    intro c
    have _ : Nonempty (comp c) := let ⟨v, hv⟩ := c.exists_rep; ⟨⟨v, hv⟩⟩
    rw [isPolytree_iff]
    refine ⟨hF.isDAG.induce, SimpleGraph.IsTree.mk (SimpleGraph.Connected.mk ?_) ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩
      have hreach : H.Reachable a b :=
        SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
      obtain ⟨p⟩ := hreach
      have hwalk : ∀ {x y : V} (hx : H.connectedComponentMk x = c)
          (hy : H.connectedComponentMk y = c) (w : H.Walk x y),
          (underlying (subG c)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x z y hxz w ih =>
          have hzc : H.connectedComponentMk z = c :=
            (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxz)).symm.trans hx
          have hadj : (underlying (subG c)).Adj ⟨x, hx⟩ ⟨z, hzc⟩ := by
            rw [underlying_adj]
            refine ⟨fun h => hxz.ne (congrArg Subtype.val h), (underlying_adj.mp hxz).2⟩
          exact (SimpleGraph.Adj.reachable hadj).trans (ih hzc hy)
      exact hwalk ha hb p
    · have hcomap : (underlying (subG c)) ≤ H.comap Subtype.val := by
        intro a b hab
        rw [underlying_adj] at hab
        exact underlying_adj.mpr ⟨fun h => hab.1 (Subtype.ext h), hab.2⟩
      exact (hF.isAcyclic.of_comap (Function.Embedding.subtype _)).anti hcomap
  let lab_c (c : H.ConnectedComponent) : comp c → Option (Fin k) :=
    let s : comp c := (hsub_polytree c).isTree.connected.nonempty.some
    (polytreeAllocation (AdjLists.ofFintype (subG c)) s k).toLabeling
  let π : Allocation V (Fin k) :=
    Allocation.ofLabeling fun v => lab_c (H.connectedComponentMk v) ⟨v, rfl⟩
  have hlab_cast : ∀ {c₁ c₂ : H.ConnectedComponent} (h : c₁ = c₂) (u : V)
      (hu : H.connectedComponentMk u = c₁),
      lab_c c₁ ⟨u, hu⟩ = lab_c c₂ ⟨u, hu.trans h⟩ := by
    rintro c₁ _ rfl u hu; rfl
  have hgood : IsGood G π := by
    rw [isGood_iff_card_dominatingAgents]
    intro v
    set c := H.connectedComponentMk v
    let s : comp c := (hsub_polytree c).isTree.connected.nonempty.some
    let πc := polytreeAllocation (AdjLists.ofFintype (subG c)) s k
    have hcgood := (isGood_iff_card_dominatingAgents.mp
      (polytreeAllocation_isGood (hsub_polytree c) (AdjLists.ofFintype (subG c)) s k)) ⟨v, rfl⟩
    have hreach_sub : ∀ {a b : V}, ReflTransGen G.Adj a b →
        H.connectedComponentMk a = H.connectedComponentMk b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | @tail x y _ hxy ih =>
        exact ih.trans (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (underlying_adj.mpr ⟨hF.isDAG.ne_of_adj hxy, Or.inl hxy⟩)))
    have hlift_rtg : ∀ {a b : comp c},
        ReflTransGen (subG c).Adj a b ↔ ReflTransGen G.Adj a.1 b.1 := by
      intro a b
      constructor
      · intro h
        induction h with
        | refl => exact ReflTransGen.refl
        | tail _ e ih => exact ReflTransGen.tail ih e
      · intro h
        have haux : ∀ {x y : V} (hx : H.connectedComponentMk x = c)
            (hy : H.connectedComponentMk y = c),
            ReflTransGen G.Adj x y → ReflTransGen (subG c).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hx hy hxy
          induction hxy with
          | refl => exact ReflTransGen.refl
          | @tail u w hxu huw ih =>
            have huc : H.connectedComponentMk u = c := (hreach_sub hxu).symm.trans hx
            exact ReflTransGen.tail (ih huc) huw
        exact haux a.2 b.2 h
    have hdom_eq : dominatingAgents G π v = dominatingAgents (subG c) πc ⟨v, rfl⟩ := by
      ext i
      simp only [mem_dominatingAgents, agentDominates_iff_predClosed, mem_predClosed,
        π, Allocation.toLabeling_ofLabeling]
      constructor
      · rintro ⟨u, huv, hlu⟩
        have huc : H.connectedComponentMk u = c := hreach_sub huv
        refine ⟨⟨u, huc⟩, hlift_rtg.mpr huv, ?_⟩
        change lab_c c ⟨u, huc⟩ = some i
        rw [← hlab_cast huc u rfl]
        exact hlu
      · rintro ⟨⟨u, huc⟩, huv, hlu⟩
        refine ⟨u, hlift_rtg.mp huv, ?_⟩
        rw [hlab_cast huc u rfl]
        exact hlu
    have hpred_card : (predClosed G v).card = (predClosed (subG c) ⟨v, rfl⟩).card := by
      symm
      refine Finset.card_nbij Subtype.val (fun u hu => ?_)
        (fun _ _ _ _ h => Subtype.ext h) ?_
      · exact (mem_predClosed G).mpr (hlift_rtg.mp ((mem_predClosed (subG c)).mp hu))
      · intro u hu
        have huv := (mem_predClosed G).mp hu
        have huc : H.connectedComponentMk u = c := hreach_sub huv
        exact ⟨⟨u, huc⟩, (mem_predClosed (subG c)).mpr (hlift_rtg.mpr huv), rfl⟩
    rw [hdom_eq, hpred_card]
    exact hcgood
  exact ⟨π, hgood, hgood.isOptimal⟩

end Algorithm1Proof

/-! ### Joint non-vacuity of Theorem `thm:forests` on Example `ex:diss` -/

/-- Joint non-vacuity of **Theorem `thm:forests`** on the 8-vertex polytree of Example
`ex:diss`, together with its ground-truth dissatisfactions `δ(a₁) = 2`, `δ(a₂) = 5`, `δ(a₃) = 4`. -/
theorem examplePolytree_dissatisfactions :
    dissatisfaction examplePolytree exampleAllocation 0 = 2 ∧
    dissatisfaction examplePolytree exampleAllocation 1 = 5 ∧
    dissatisfaction examplePolytree exampleAllocation 2 = 4 ∧
    IsGood examplePolytree
      (polytreeAllocation (AdjLists.ofFintype examplePolytree) 0 3) ∧
    IsOptimal examplePolytree
      (polytreeAllocation (AdjLists.ofFintype examplePolytree) 0 3) :=
  ⟨examplePolytree_dissatisfactions_base.1,
   examplePolytree_dissatisfactions_base.2.1,
   examplePolytree_dissatisfactions_base.2.2,
   polytreeAllocation_isGood examplePolytree_isPolytree _ 0 3,
   polytreeAllocation_isOptimal examplePolytree_isPolytree _ 0 3⟩

end Papers.arxiv_2402_00921
