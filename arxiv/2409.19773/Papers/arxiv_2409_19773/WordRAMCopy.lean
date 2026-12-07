module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.WordRAMDefs
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith

/-!
# Concrete Word-RAM Edge-List Copying and Appending Specifications

This module provides active-sublist helper lemmas and `ExecWithin` correctness and step-count
specifications for the concrete `Cslib.WordRAM` copying and edge-list appending primitives defined
in `WordRAMDefs.lean` and used across pruning (`WordRAMPrune.lean`) and Algorithms 2.1 and 4.1
(`WordRAMAlgos.lean`).
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

/-! ### Active-edge sublist helpers -/

/-- Sublist of edges `es[j]` at indices `j < bound` with `act j = 1`. -/
def activeSublist (es : List (ℕ × ℕ)) (act : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    if _ : k < es.length then
      if act k = 1 then activeSublist es act k ++ [es[k]]
      else activeSublist es act k
    else activeSublist es act k

/-- Sublist of edges `es[j]` at indices `j < bound`, `j ≠ skip`, with `act j = 1`. -/
def activeSublistExcept (es : List (ℕ × ℕ)) (act : ℕ → ℕ) (skip : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    if _ : k < es.length then
      if k ≠ skip ∧ act k = 1 then activeSublistExcept es act skip k ++ [es[k]]
      else activeSublistExcept es act skip k
    else activeSublistExcept es act skip k

theorem activeSublist_length_le (es : List (ℕ × ℕ)) (act : ℕ → ℕ) (k : ℕ) :
    (activeSublist es act k).length ≤ k := by
  induction k with
  | zero => simp [activeSublist]
  | succ k ih =>
    unfold activeSublist
    split_ifs
    · simp; omega
    · exact ih.trans (Nat.le_succ k)
    · exact ih.trans (Nat.le_succ k)

theorem activeSublistExcept_length_le (es : List (ℕ × ℕ)) (act : ℕ → ℕ) (skip k : ℕ) :
    (activeSublistExcept es act skip k).length ≤ k := by
  induction k with
  | zero => simp [activeSublistExcept]
  | succ k ih =>
    unfold activeSublistExcept
    split_ifs
    · simp; omega
    · exact ih.trans (Nat.le_succ k)
    · exact ih.trans (Nat.le_succ k)

theorem mem_activeSublist_iff {es : List (ℕ × ℕ)} {act : ℕ → ℕ} {k : ℕ} {e : ℕ × ℕ} :
    e ∈ activeSublist es act k ↔ ∃ j < k, ∃ hj : j < es.length, act j = 1 ∧ es[j] = e := by
  induction k with
  | zero => simp [activeSublist]
  | succ k ih =>
    unfold activeSublist
    split_ifs with hk hact
    · simp only [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨j, hj1, hj2, hja, hje⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hja, hje⟩
        · exact ⟨k, Nat.lt_succ_self k, hk, hact, rfl⟩
      · rintro ⟨j, hj1, hj2, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact Or.inl ⟨j, hjlt, hj2, hja, hje⟩
        · exact Or.inr hje.symm
    · simp only [ih]
      constructor
      · rintro ⟨j, hj1, hj2, hja, hje⟩
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hja, hje⟩
      · rintro ⟨j, hj1, hj2, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact ⟨j, hjlt, hj2, hja, hje⟩
        · exact (hact hja).elim
    · simp only [ih]
      constructor
      · rintro ⟨j, hj1, hj2, hja, hje⟩
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hja, hje⟩
      · rintro ⟨j, hj1, hj2, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact ⟨j, hjlt, hj2, hja, hje⟩
        · exact (hk hj2).elim

theorem mem_activeSublistExcept_iff {es : List (ℕ × ℕ)} {act : ℕ → ℕ} {skip k : ℕ}
    {e : ℕ × ℕ} :
    e ∈ activeSublistExcept es act skip k ↔
      ∃ j < k, ∃ hj : j < es.length, j ≠ skip ∧ act j = 1 ∧ es[j] = e := by
  induction k with
  | zero => simp [activeSublistExcept]
  | succ k ih =>
    unfold activeSublistExcept
    split_ifs with hk hcond
    · simp only [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨j, hj1, hj2, hjs, hja, hje⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hjs, hja, hje⟩
        · exact ⟨k, Nat.lt_succ_self k, hk, hcond.1, hcond.2, rfl⟩
      · rintro ⟨j, hj1, hj2, hjs, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact Or.inl ⟨j, hjlt, hj2, hjs, hja, hje⟩
        · exact Or.inr hje.symm
    · simp only [ih]
      constructor
      · rintro ⟨j, hj1, hj2, hjs, hja, hje⟩
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hjs, hja, hje⟩
      · rintro ⟨j, hj1, hj2, hjs, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact ⟨j, hjlt, hj2, hjs, hja, hje⟩
        · exact (hcond ⟨hjs, hja⟩).elim
    · simp only [ih]
      constructor
      · rintro ⟨j, hj1, hj2, hjs, hja, hje⟩
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hjs, hja, hje⟩
      · rintro ⟨j, hj1, hj2, hjs, hja, hje⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjlt | rfl
        · exact ⟨j, hjlt, hj2, hjs, hja, hje⟩
        · exact (hk hj2).elim

theorem nodup_activeSublist {es : List (ℕ × ℕ)} (hnodup : es.Nodup) (act : ℕ → ℕ) (k : ℕ) :
    (activeSublist es act k).Nodup := by
  induction k with
  | zero => simp [activeSublist]
  | succ k ih =>
    unfold activeSublist
    split_ifs with hk hact
    · refine ih.append (List.nodup_singleton es[k]) ?_
      intro e he1 he2
      simp only [List.mem_singleton] at he2
      subst he2
      obtain ⟨j, hj1, hj2, _, hje⟩ := mem_activeSublist_iff.mp he1
      have hne : j ≠ k := Nat.ne_of_lt hj1
      exact hne ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨j, hj2⟩) (a₂ := ⟨k, hk⟩)
        hje |> congrArg Fin.val)
    · exact ih
    · exact ih

theorem nodup_activeSublistExcept {es : List (ℕ × ℕ)} (hnodup : es.Nodup)
    (act : ℕ → ℕ) (skip k : ℕ) :
    (activeSublistExcept es act skip k).Nodup := by
  induction k with
  | zero => simp [activeSublistExcept]
  | succ k ih =>
    unfold activeSublistExcept
    split_ifs with hk hcond
    · refine ih.append (List.nodup_singleton es[k]) ?_
      intro e he1 he2
      simp only [List.mem_singleton] at he2
      subst he2
      obtain ⟨j, hj1, hj2, _, _, hje⟩ := mem_activeSublistExcept_iff.mp he1
      have hne : j ≠ k := Nat.ne_of_lt hj1
      exact hne ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨j, hj2⟩) (a₂ := ⟨k, hk⟩)
        hje |> congrArg Fin.val)
    · exact ih
    · exact ih

theorem validEdges_activeSublist {n : ℕ} {es : List (ℕ × ℕ)} (hes : ValidEdges n es)
    (act : ℕ → ℕ) (k : ℕ) :
    ValidEdges n (activeSublist es act k) :=
  ⟨fun e he ↦ by
    obtain ⟨j, _, hj, _, rfl⟩ := mem_activeSublist_iff.mp he
    exact hes.1 es[j] (List.getElem_mem hj),
   nodup_activeSublist hes.2 act k⟩

theorem validEdges_activeSublistExcept {n : ℕ} {es : List (ℕ × ℕ)} (hes : ValidEdges n es)
    (act : ℕ → ℕ) (skip k : ℕ) :
    ValidEdges n (activeSublistExcept es act skip k) :=
  ⟨fun e he ↦ by
    obtain ⟨j, _, hj, _, _, rfl⟩ := mem_activeSublistExcept_iff.mp he
    exact hes.1 es[j] (List.getElem_mem hj),
   nodup_activeSublistExcept hes.2 act skip k⟩

theorem activeSublist_all_one {es : List (ℕ × ℕ)} {act : ℕ → ℕ} (h : ∀ j < es.length, act j = 1) :
    activeSublist es act es.length = es := by
  have htake : ∀ k ≤ es.length, activeSublist es act k = es.take k := by
    intro k hk
    induction k with
    | zero => simp [activeSublist]
    | succ k ih =>
      have hk' : k < es.length := hk
      simp only [activeSublist, hk', ↓reduceDIte, h k hk', ↓reduceIte,
        ih (Nat.le_of_lt hk'), List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
  simpa using htake es.length le_rfl

theorem edgesToDigraph_activeSublist_le {n : ℕ} {es : List (ℕ × ℕ)} (act : ℕ → ℕ) (k : ℕ) :
    edgesToDigraph n (activeSublist es act k) ≤ edgesToDigraph n es := by
  intro u v huv
  obtain ⟨j, _, hj, _, hje⟩ := mem_activeSublist_iff.mp huv
  change (u.val, v.val) ∈ es
  exact hje ▸ List.getElem_mem hj

theorem edgesToDigraph_activeSublist_mono_act {n : ℕ} {es : List (ℕ × ℕ)}
    {act₁ act₂ : ℕ → ℕ} (h : ∀ j < es.length, act₁ j = 1 → act₂ j = 1) :
    edgesToDigraph n (activeSublist es act₁ es.length) ≤
      edgesToDigraph n (activeSublist es act₂ es.length) := by
  intro u v huv
  obtain ⟨j, _, hj, ha1, hje⟩ := mem_activeSublist_iff.mp huv
  exact mem_activeSublist_iff.mpr ⟨j, hj, hj, h j hj ha1, hje⟩

theorem edgesToDigraph_activeSublistExcept {n : ℕ} {es : List (ℕ × ℕ)} (hes : ValidEdges n es)
    {act : ℕ → ℕ} {i : ℕ} (hi : i < es.length) (hacti : act i = 1) :
    edgesToDigraph n (activeSublistExcept es act i es.length) =
      edgesToDigraph n (activeSublist es act es.length) \
        edgeDigraph ⟨es[i].1, (hes.1 _ (List.getElem_mem hi)).1⟩
          ⟨es[i].2, (hes.1 _ (List.getElem_mem hi)).2⟩ := by
  ext u v
  simp only [edgesToDigraph_adj, mem_activeSublistExcept_iff, sdiff_edgeDigraph_adj,
    mem_activeSublist_iff, Fin.ext_iff]
  constructor
  · rintro ⟨j, hj1, hj2, hne, hactj, hje⟩
    refine ⟨⟨j, hj1, hj2, hactj, hje⟩, fun ⟨hu, hv⟩ ↦ hne ?_⟩
    have heq : es[j] = es[i] := Prod.ext (by rw [hje, hu]) (by rw [hje, hv])
    exact (List.nodup_iff_injective_getElem.mp hes.2) (a₁ := ⟨j, hj2⟩) (a₂ := ⟨i, hi⟩)
      heq |> congrArg Fin.val
  · rintro ⟨⟨j, hj1, hj2, hactj, hje⟩, hne⟩
    refine ⟨j, hj1, hj2, fun hij ↦ hne ?_, hactj, hje⟩
    subst hij
    exact ⟨congrArg Prod.fst hje.symm, congrArg Prod.snd hje.symm⟩

theorem edgesToDigraph_activeSublist_update_zero {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) {act : ℕ → ℕ} {i : ℕ} (hi : i < es.length) (hacti : act i = 1) :
    edgesToDigraph n (activeSublist es (Function.update act i 0) es.length) =
      edgesToDigraph n (activeSublist es act es.length) \
        edgeDigraph ⟨es[i].1, (hes.1 _ (List.getElem_mem hi)).1⟩
          ⟨es[i].2, (hes.1 _ (List.getElem_mem hi)).2⟩ := by
  rw [← edgesToDigraph_activeSublistExcept hes hi hacti]
  ext u v
  simp only [edgesToDigraph_adj, mem_activeSublist_iff, mem_activeSublistExcept_iff]
  constructor
  · rintro ⟨j, hj1, hj2, hactj, hje⟩
    by_cases hij : j = i
    · subst hij; simp at hactj
    · exact ⟨j, hj1, hj2, hij, by simpa [Function.update_of_ne hij] using hactj, hje⟩
  · rintro ⟨j, hj1, hj2, hij, hactj, hje⟩
    exact ⟨j, hj1, hj2, by simpa [Function.update_of_ne hij] using hactj, hje⟩

/-! ### Functional edge-list appending helpers -/

/-- Functional specification of `appendEdgeListCode rev`. -/
@[expose] def appendEdges (rev : Bool) (src init : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  src.foldl (fun acc e ↦ insertEdge (if rev then (e.2, e.1) else e) acc) init

/-- Functional specification of `appendSkipEdgeListCode rev`. -/
@[expose] def appendSkipEdges (rev : Bool) (y : ℕ) (src init : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  src.foldl
    (fun acc e ↦
      let p := if rev then (e.2, e.1) else e
      insertEdge (skipIdx y p.1, skipIdx y p.2) acc)
    init

theorem appendEdges_def (rev : Bool) (src init : List (ℕ × ℕ)) :
    appendEdges rev src init =
      src.foldl (fun acc e ↦ insertEdge (if rev then (e.2, e.1) else e) acc) init := rfl

theorem appendSkipEdges_def (rev : Bool) (y : ℕ) (src init : List (ℕ × ℕ)) :
    appendSkipEdges rev y src init =
      src.foldl
        (fun acc e ↦
          let p := if rev then (e.2, e.1) else e
          insertEdge (skipIdx y p.1, skipIdx y p.2) acc)
        init := rfl

theorem length_appendEdges_le (rev : Bool) (src init : List (ℕ × ℕ)) :
    (appendEdges rev src init).length ≤ init.length + src.length := by
  induction src generalizing init with
  | nil => simp [appendEdges]
  | cons e src ih =>
    rw [appendEdges, List.foldl_cons, List.length_cons]
    have h1 : (appendEdges rev src (insertEdge (if rev then (e.2, e.1) else e) init)).length ≤
        (insertEdge (if rev then (e.2, e.1) else e) init).length + src.length :=
      ih (insertEdge (if rev then (e.2, e.1) else e) init)
    have h2 := length_insertEdge_le (if rev then (e.2, e.1) else e) init
    exact h1.trans (by omega)

theorem length_appendSkipEdges_le (rev : Bool) (y : ℕ) (src init : List (ℕ × ℕ)) :
    (appendSkipEdges rev y src init).length ≤ init.length + src.length := by
  induction src generalizing init with
  | nil => simp [appendSkipEdges]
  | cons e src ih =>
    rw [appendSkipEdges, List.foldl_cons, List.length_cons]
    let p := if rev then (e.2, e.1) else e
    have h1 : (appendSkipEdges rev y src (insertEdge (skipIdx y p.1, skipIdx y p.2) init)).length ≤
        (insertEdge (skipIdx y p.1, skipIdx y p.2) init).length + src.length :=
      ih (insertEdge (skipIdx y p.1, skipIdx y p.2) init)
    have h2 := length_insertEdge_le (skipIdx y p.1, skipIdx y p.2) init
    exact h1.trans (by omega)

theorem validEdges_appendEdges {n : ℕ} (rev : Bool) {src init : List (ℕ × ℕ)}
    (hsrc : ∀ e ∈ src, e.1 < n ∧ e.2 < n) (hinit : ValidEdges n init) :
    ValidEdges n (appendEdges rev src init) := by
  induction src generalizing init with
  | nil => simpa [appendEdges] using hinit
  | cons e src ih =>
    have he := hsrc e (by simp)
    have hstep : ValidEdges n (insertEdge (if rev then (e.2, e.1) else e) init) := by
      cases rev
      · exact validEdges_insertEdge hinit he.1 he.2
      · exact validEdges_insertEdge hinit he.2 he.1
    exact ih (fun e' he' ↦ hsrc e' (by simp [he'])) hstep

theorem validEdges_appendSkipEdges {n : ℕ} (rev : Bool) (y : ℕ) {src init : List (ℕ × ℕ)}
    (hsrc : ∀ e ∈ src, e.1 < n - 1 ∧ e.2 < n - 1) (hinit : ValidEdges n init) :
    ValidEdges n (appendSkipEdges rev y src init) := by
  induction src generalizing init with
  | nil => simpa [appendSkipEdges] using hinit
  | cons e src ih =>
    have he := hsrc e (by simp)
    have hstep : ValidEdges n (insertEdge
        (skipIdx y (if rev then (e.2, e.1) else e).1,
          skipIdx y (if rev then (e.2, e.1) else e).2) init) := by
      cases rev
      · exact validEdges_insertEdge hinit (skipIdx_lt he.1) (skipIdx_lt he.2)
      · exact validEdges_insertEdge hinit (skipIdx_lt he.2) (skipIdx_lt he.1)
    exact ih (fun e' he' ↦ hsrc e' (by simp [he'])) hstep

theorem mem_appendEdges_iff (rev : Bool) (src init : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ appendEdges rev src init ↔ p ∈ init ∨ (if rev then (p.2, p.1) else p) ∈ src := by
  induction src generalizing init with
  | nil => simp [appendEdges]
  | cons e src ih =>
    rw [appendEdges, List.foldl_cons]
    change p ∈ appendEdges rev src (insertEdge (if rev then (e.2, e.1) else e) init) ↔ _
    rw [ih]
    have hins : p ∈ insertEdge (if rev then (e.2, e.1) else e) init ↔
        p ∈ init ∨ p = (if rev then (e.2, e.1) else e) :=
      mem_insertEdge_iff (if rev then (e.2, e.1) else e) p init
    rw [hins, List.mem_cons]
    cases rev
    · simp [Prod.ext_iff, or_assoc]
    · simp only [↓reduceIte, Prod.ext_iff, or_assoc]
      tauto

theorem mem_appendSkipEdges_iff (rev : Bool) (y : ℕ) (src init : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ appendSkipEdges rev y src init ↔
      p ∈ init ∨ ∃ e ∈ src,
        (skipIdx y (if rev then e.2 else e.1), skipIdx y (if rev then e.1 else e.2)) = p := by
  induction src generalizing init with
  | nil => simp [appendSkipEdges]
  | cons e src ih =>
    rw [appendSkipEdges, List.foldl_cons]
    change p ∈ appendSkipEdges rev y src
      (insertEdge (skipIdx y (if rev then (e.2, e.1) else e).1,
        skipIdx y (if rev then (e.2, e.1) else e).2) init) ↔ _
    rw [ih]
    have hins : p ∈ insertEdge
        (skipIdx y (if rev then (e.2, e.1) else e).1,
          skipIdx y (if rev then (e.2, e.1) else e).2) init ↔
        p ∈ init ∨
          (skipIdx y (if rev then e.2 else e.1),
            skipIdx y (if rev then e.1 else e.2)) = p := by
      rw [mem_insertEdge_iff]
      cases rev <;> simp [eq_comm]
    simp only [hins]
    constructor
    · rintro ((hp | hpe) | ⟨x, hx, hxp⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨e, List.mem_cons_self, hpe⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
    · rintro (hp | ⟨x, hmem, hxp⟩)
      · exact Or.inl (Or.inl hp)
      · rcases List.mem_cons.mp hmem with rfl | hx
        · exact Or.inl (Or.inr hxp)
        · exact Or.inr ⟨x, hx, hxp⟩

theorem edgesToDigraph_appendEdges {n : ℕ} (rev : Bool) (src init : List (ℕ × ℕ)) :
    edgesToDigraph n (appendEdges rev src init) =
      edgesToDigraph n init ⊔
        (if rev then (edgesToDigraph n src).reverse else edgesToDigraph n src) := by
  ext u v
  cases rev <;>
    simp only [edgesToDigraph_adj, mem_appendEdges_iff, Digraph.sup_adj, Digraph.reverse_adj,
      Bool.false_eq_true, ↓reduceIte]

theorem edgesToDigraph_appendSkipEdges {n : ℕ} (rev : Bool) (y : ℕ) (src init : List (ℕ × ℕ)) :
    edgesToDigraph n (appendSkipEdges rev y src init) =
      edgesToDigraph n init ⊔
        (if rev then
          (edgesToDigraph n (src.map fun e ↦ (skipIdx y e.1, skipIdx y e.2))).reverse
        else edgesToDigraph n (src.map fun e ↦ (skipIdx y e.1, skipIdx y e.2))) := by
  ext u v
  cases rev
  · simp only [edgesToDigraph_adj, mem_appendSkipEdges_iff, Bool.false_eq_true, ↓reduceIte,
      Digraph.sup_adj, List.mem_map, Prod.mk.injEq]
  · simp only [edgesToDigraph_adj, mem_appendSkipEdges_iff, ↓reduceIte,
      Digraph.sup_adj, Digraph.reverse_adj, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨e, he, heq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, heq.2, heq.1⟩
    · rintro (h | ⟨e, he, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, h2, h1⟩

/-! ### Shared Word-RAM copying and appending primitives -/

section CopyCode

open MainReg

/-- Copy the `n`-entry Boolean vector `T` from `mem[3..3 + n)` into `mem[rWb + 2..rWb + 2 + n)`.
Uses `rJ, rPtr, rTmp1`. -/
def copyBoolVecToWbCode : Code .standard 40 :=
  ram[
    rJ ← cZero;
    while rJ < rN do [
      rPtr ← cThree + rJ;
      rTmp1 ← *rPtr;
      rPtr ← rJ + cTwo;
      rPtr ← rWb + rPtr;
      *rPtr ← rTmp1;
      rJ ← rJ + cOne
    ]
  ]

private def writePairAtCode (rBase rOff : Fin 40) : Code .standard 40 :=
  ram[
    rPtr ← rK + rK;
    rPtr ← rPtr + rOff;
    rPtr ← rBase + rPtr;
    *rPtr ← rTmp1;
    rPtr ← rPtr + cOne;
    *rPtr ← rTmp2;
    rK ← rK + cOne
  ]

/-- Copy all edges `j < rLen` with `j ≠ rI` and `mem[rFlagBase + j] = 1` into `rWb + rDstOff`,
storing the copied count in `rK`. Source edges come from `3 + n + 2 * j` (`fromInput = true`) or
`rResBase + 1 + 2 * j` (`fromInput = false`). Uses `rK, rJ, rPtr, rTmp1, rTmp2, rTmp3`. -/
def copyActiveExceptCode (fromInput : Bool) (rFlagBase rLen rDstOff : Fin 40) :
    Code .standard 40 :=
  let readPair :=
    if fromInput then
      ram[
        rPtr ← rJ + rJ;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
    else
      ram[
        rPtr ← rJ + rJ;
        rTmp3 ← rPtr + cOne;
        rTmp3 ← rResBase + rTmp3;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
  ram[
    rK ← cZero;
    rJ ← cZero;
    while rJ < rLen do [
      if rJ = rI then [
        rTmp3 ← cZero
      ] else [
        rPtr ← rFlagBase + rJ;
        rTmp1 ← *rPtr;
        if rTmp1 = cOne then [
          ⟪readPair⟫;
          ⟪writePairAtCode rWb rDstOff⟫
        ] else [
          rTmp3 ← cZero
        ]
      ];
      rJ ← rJ + cOne
    ]
  ]

/-- Copy surviving edges (`mem[rActBase + i] = 1`) from the input edge list `3 + n` into
`rResBase` (`mem[rResBase] = k`, pairs at `rResBase + 1..`). -/
def copyInputActiveToResCode : Code .standard 40 :=
  ram[
    rK ← cZero;
    rI ← cZero;
    while rI < rM do [
      rPtr ← rActBase + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3;
        ⟪writePairAtCode rResBase cOne⟫
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ];
    *rResBase ← rK
  ]

/-- Copy surviving edges (`mem[rFlagBase + i] = 1`) into `rOutBase` as `encodeEdgeList`. -/
def copyActiveToOutCode (fromInput : Bool) (rFlagBase rLen : Fin 40) : Code .standard 40 :=
  let readPair :=
    if fromInput then
      ram[
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
    else
      ram[
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cOne;
        rTmp3 ← rResBase + rTmp3;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
  ram[
    rK ← cZero;
    rI ← cZero;
    while rI < rLen do [
      rPtr ← rFlagBase + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        ⟪readPair⟫;
        ⟪writePairAtCode rOutBase cTwo⟫
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ];
    rPtr ← rK + rK;
    rPtr ← rPtr + cOne;
    *rOutBase ← rPtr;
    rPtr ← rOutBase + cOne;
    *rPtr ← rK
  ]

private lemma holdsEdges_append_write2 {dstBase : ℕ} (p1 p2 : ℕ) {sub : List (ℕ × ℕ)} {e : ℕ × ℕ}
    {mem mem' : ℕ → ℕ} (hzed : HoldsEdges dstBase sub mem)
    (hp1 : p1 = dstBase + 2 * sub.length) (hp2 : p2 = dstBase + 2 * sub.length + 1)
    (h1 : mem' p1 = e.1) (h2 : mem' p2 = e.2)
    (hold : ∀ a, a ≠ p1 → a ≠ p2 → mem' a = mem a) :
    HoldsEdges dstBase (sub ++ [e]) mem' := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
  · obtain ⟨h0i, h1i⟩ := hzed i hilt
    rw [List.getElem_append_left hilt,
      hold _ (by omega) (by omega), hold _ (by omega) (by omega)]
    exact ⟨h0i, h1i⟩
  · rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [← hp2, ← hp1]
    exact ⟨h1, h2⟩

theorem copyBoolVecToWbCode_spec {w n wb : ℕ} {T : Fin n → Bool} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (h3 : x.regs cThree = 3) (hn : x.regs rN = n) (hwb : x.regs rWb = wb)
    (hT : HoldsBoolVec 3 T x.mem) (hdisj : 3 + n ≤ wb) (hfit : Fits w (wb + 2 + n)) :
    ∃ y, ExecWithin w copyBoolVecToWbCode x y (8 * n + 3) ∧
      HoldsBoolVec (wb + 2) T y.mem ∧
      (∀ a, ¬(wb + 2 ≤ a ∧ a < wb + 2 + n) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rJ → r ≠ rPtr → r ≠ rTmp1 → y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := copyBoolVecToWbCode) ?_
  unfold copyBoolVecToWbCode
  wram_exec [h0]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rWb = wb ∧
    (∀ i < j, ∀ hi : i < n, z.mem (wb + 2 + i) = (T ⟨i, hi⟩).toNat) ∧
    (∀ a, ¬(wb + 2 ≤ a ∧ a < wb + 2 + j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rJ → r ≠ rPtr → r ≠ rTmp1 → z.regs r = x.regs r)
  let body : Code .standard 40 :=
    ram[
      rPtr ← cThree + rJ;
      rTmp1 ← *rPtr;
      rPtr ← rJ + cTwo;
      rPtr ← rWb + rPtr;
      *rPtr ← rTmp1;
      rJ ← rJ + cOne
    ]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := n) (T := 6)
    (index := rJ) (limit := rN) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hz3, hzn, hzwb, hmem, hframe, hregs⟩
      set j := z.regs rJ
      have hj_eq : z.regs rJ = j := rfl
      have hj_lt : j < n := hlt
      have hnot : ¬(wb + 2 ≤ 3 + j ∧ 3 + j < wb + 2 + j) := by omega
      have hsrc : z.mem (3 + j) = (T ⟨j, hj_lt⟩).toNat := by
        rw [hframe (3 + j) hnot]
        exact hT ⟨j, hj_lt⟩
      have hfit1 : Fits w (3 + j) := hfit.of_le (by omega)
      have hfit2 : Fits w (j + 2) := hfit.of_le (by omega)
      have hfit3 : Fits w (wb + (j + 2)) := hfit.of_le (by omega)
      have hfit4 : Fits w (j + 1) := hfit.of_le (by omega)
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hz3, hz2, hzwb, hz1, hj_eq, hsrc]
      refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp [hzn], by wram_simp [hzwb], ?_, ?_, ?_⟩, by wram_simp⟩
      · intro i hi hni
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · have hne : wb + 2 + i ≠ wb + (j + 2) := by omega
          wram_simp
          exact hmem i hilt hni
        · wram_simp
      · intro a ha
        have ha1 : a ≠ wb + (j + 2) := by omega
        have ha2 : ¬(wb + 2 ≤ a ∧ a < wb + 2 + j) := by omega
        wram_simp
        exact hframe a ha2
      · intro r hrJ hrP hr1
        wram_simp [hregs r hrJ hrP hr1])
    (x := x.set rJ 0) (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [hn], by wram_simp [hwb],
      fun _ hi _ ↦ absurd hi (Nat.not_lt_zero _),
      fun _ _ ↦ rfl, fun r hrJ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, -, hmem, hframe, hregs⟩, _⟩
  refine ⟨by omega, fun v ↦ hmem v.val v.isLt v.isLt, hframe, fun r hrJ hrP hr1 ↦ ?_⟩
  rw [hregs r hrJ hrP hr1]

theorem copyActiveExceptCode_spec {w n resBase flagBase dstOff wb skip : ℕ}
    (fromInput : Bool) {rFlagBase rLen rDstOff : Fin 40}
    (hrFK : rFlagBase ≠ rK) (hrFJ : rFlagBase ≠ rJ)
    (hrFP : rFlagBase ≠ rPtr) (hrF1 : rFlagBase ≠ rTmp1) (hrF2 : rFlagBase ≠ rTmp2)
    (hrF3 : rFlagBase ≠ rTmp3)
    (hrLK : rLen ≠ rK) (hrLJ : rLen ≠ rJ)
    (hrLP : rLen ≠ rPtr) (hrL1 : rLen ≠ rTmp1) (hrL2 : rLen ≠ rTmp2)
    (hrL3 : rLen ≠ rTmp3)
    (hrDK : rDstOff ≠ rK) (hrDJ : rDstOff ≠ rJ)
    (hrDP : rDstOff ≠ rPtr) (hrD1 : rDstOff ≠ rTmp1) (hrD2 : rDstOff ≠ rTmp2)
    (hrD3 : rDstOff ≠ rTmp3)
    {es : List (ℕ × ℕ)} {act : ℕ → ℕ} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hrb : x.regs rResBase = resBase)
    (hfb : x.regs rFlagBase = flagBase) (hl : x.regs rLen = es.length)
    (hdst : x.regs rDstOff = dstOff) (hwb : x.regs rWb = wb) (hi : x.regs rI = skip)
    (hed : HoldsEdges (if fromInput then 3 + n else resBase + 1) es x.mem)
    (hact : ∀ j < es.length, x.mem (flagBase + j) = act j)
    (hdisj_src : (if fromInput then 3 + n else resBase + 1) + 2 * es.length ≤ wb + dstOff)
    (hdisj_flag : flagBase + es.length ≤ wb + dstOff)
    (hfit : Fits w (wb + dstOff + 2 * es.length)) :
    ∃ y, ExecWithin w (copyActiveExceptCode fromInput rFlagBase rLen rDstOff) x y
        (21 * es.length + 4) ∧
      y.regs rK = (activeSublistExcept es act skip es.length).length ∧
      HoldsEdges (wb + dstOff) (activeSublistExcept es act skip es.length) y.mem ∧
      (∀ a, ¬(wb + dstOff ≤ a ∧ a < wb + dstOff + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rK → r ≠ rJ → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w)
    (c := copyActiveExceptCode fromInput rFlagBase rLen rDstOff) ?_
  unfold copyActiveExceptCode
  wram_exec [h0]
  let srcBase := if fromInput then 3 + n else resBase + 1
  let readPair :=
    if fromInput then
      ram[
        rPtr ← rJ + rJ;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
    else
      ram[
        rPtr ← rJ + rJ;
        rTmp3 ← rPtr + cOne;
        rTmp3 ← rResBase + rTmp3;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
  let body : Code .standard 40 :=
    ram[
      if rJ = rI then [
        rTmp3 ← cZero
      ] else [
        rPtr ← rFlagBase + rJ;
        rTmp1 ← *rPtr;
        if rTmp1 = cOne then [
          ⟪readPair⟫;
          ⟪writePairAtCode rWb rDstOff⟫
        ] else [
          rTmp3 ← cZero
        ]
      ];
      rJ ← rJ + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rResBase = resBase ∧
    z.regs rFlagBase = flagBase ∧ z.regs rLen = es.length ∧
    z.regs rDstOff = dstOff ∧ z.regs rWb = wb ∧ z.regs rI = skip ∧
    z.regs rK = (activeSublistExcept es act skip j).length ∧
    HoldsEdges (wb + dstOff) (activeSublistExcept es act skip j) z.mem ∧
    (∀ a, ¬(wb + dstOff ≤ a ∧ a < wb + dstOff + 2 * es.length) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rK → r ≠ rJ → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 19)
    (index := rJ) (limit := rLen) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz3, hzn, hzrb, hzfb, hzl, hzdst, hzwb, hzi, hzk, hzed,
        hframe, hregs⟩
      set j := z.regs rJ
      have hj_eq : z.regs rJ = j := rfl
      have hj_lt : j < es.length := hlt
      have hlen_le : (activeSublistExcept es act skip j).length ≤ j :=
        activeSublistExcept_length_le es act skip j
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      by_cases hji : j = skip
      · have hsub : activeSublistExcept es act skip (j + 1) =
            activeSublistExcept es act skip j := by
          simp [activeSublistExcept, hji]
        wram_exec [hzi, hz1, hz0, hj_eq, hji]
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
          by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzfb], by wram_simp [hzl],
          by wram_simp [hzdst], by wram_simp [hzwb], by wram_simp [hzi],
          by wram_simp [hsub, hzk], by simpa [hsub] using hzed, hframe, ?_⟩,
          by wram_simp [hji]⟩
        intro r hrK hrJ hrP hr1 hr2 hr3
        wram_simp [hregs r hrK hrJ hrP hr1 hr2 hr3]
      · have hfit_fj : Fits w (flagBase + j) := hfit.of_le (by omega)
        have hm_flag : z.mem (flagBase + j) = act j := by
          rw [hframe (flagBase + j) (by omega)]
          exact hact j hj_lt
        by_cases ha1 : act j = 1
        · have hsub : activeSublistExcept es act skip (j + 1) =
              activeSublistExcept es act skip j ++ [es[j]] := by
            simp [activeSublistExcept, hj_lt, hji, ha1]
          let k := (activeSublistExcept es act skip j).length
          have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
          have hfit_kk : Fits w (k + k) := hfit.of_le (by omega)
          have hfit_kkd : Fits w (k + k + dstOff) := hfit.of_le (by omega)
          have hfit_dst1 : Fits w (wb + (k + k + dstOff)) := hfit.of_le (by omega)
          have hfit_dst2 : Fits w (wb + (k + k + dstOff) + 1) := hfit.of_le (by omega)
          have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
          obtain ⟨hs1, hs2⟩ := hed j hj_lt
          have hmem_s1 : z.mem (srcBase + 2 * j) = es[j].1 := by
            rw [hframe (srcBase + 2 * j) (by omega)]
            exact hs1
          have hmem_s2 : z.mem (srcBase + 2 * j + 1) = es[j].2 := by
            rw [hframe (srcBase + 2 * j + 1) (by omega)]
            exact hs2
          cases fromInput
          · simp only [Bool.false_eq_true, ↓reduceIte] at srcBase hmem_s1 hmem_s2 hdisj_src
            have hfit_s1 : Fits w (j + j + 1) := hfit.of_le (by omega)
            have hfit_s2 : Fits w (resBase + (j + j + 1)) := hfit.of_le (by omega)
            have hfit_s3 : Fits w (resBase + (j + j + 1) + 1) := hfit.of_le (by omega)
            have hs1' : z.mem (resBase + (j + j + 1)) = es[j].1 := by
              rw [show resBase + (j + j + 1) = resBase + 1 + 2 * j by omega]
              exact hmem_s1
            have hs2' : z.mem (resBase + (j + j + 1) + 1) = es[j].2 := by
              rw [show resBase + (j + j + 1) + 1 = resBase + 1 + 2 * j + 1 by omega]
              exact hmem_s2
            dsimp only [readPair]
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold writePairAtCode
            wram_exec [hzi, hzfb, hz1, hzrb, hzdst, hzwb, hzk, hj_eq, hji, hm_flag, ha1,
              hs1', hs2']
            refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
              by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzfb], by wram_simp [hzl],
              by wram_simp [hzdst], by wram_simp [hzwb], by wram_simp [hzi],
              by wram_simp [hsub, hzk, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
              by wram_simp⟩
            · rw [hsub]
              exact holdsEdges_append_write2 (wb + (k + k + dstOff)) (wb + (k + k + dstOff) + 1)
                hzed (by omega) (by omega)
                (by have hne1 : wb + (k + k + dstOff) ≠ wb + (k + k + dstOff) + 1 := by omega
                    wram_simp)
                (by wram_simp)
                (fun a ha1' ha2' ↦ by wram_simp)
            · intro a ha
              have ha1' : a ≠ wb + (k + k + dstOff) := by omega
              have ha2' : a ≠ wb + (k + k + dstOff) + 1 := by omega
              wram_simp
              exact hframe a ha
            · intro r hrK hrJ hrP hr1 hr2 hr3
              wram_simp [hregs r hrK hrJ hrP hr1 hr2 hr3]
          · simp only [↓reduceIte] at srcBase hmem_s1 hmem_s2 hdisj_src
            have hfit_s1 : Fits w (j + j + 3) := hfit.of_le (by omega)
            have hfit_s2 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
            have hfit_s3 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
            have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
              rw [show j + j + 3 + n = 3 + n + 2 * j by omega]
              exact hmem_s1
            have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
              rw [show j + j + 3 + n + 1 = 3 + n + 2 * j + 1 by omega]
              exact hmem_s2
            dsimp only [readPair]
            simp only [↓reduceIte]
            unfold writePairAtCode
            wram_exec [hzi, hzfb, hz1, hz3, hzn, hzdst, hzwb, hzk, hj_eq, hji, hm_flag, ha1,
              hs1', hs2']
            refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
              by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzfb], by wram_simp [hzl],
              by wram_simp [hzdst], by wram_simp [hzwb], by wram_simp [hzi],
              by wram_simp [hsub, hzk, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
              by wram_simp⟩
            · rw [hsub]
              exact holdsEdges_append_write2 (wb + (k + k + dstOff)) (wb + (k + k + dstOff) + 1)
                hzed (by omega) (by omega)
                (by have hne1 : wb + (k + k + dstOff) ≠ wb + (k + k + dstOff) + 1 := by omega
                    wram_simp)
                (by wram_simp)
                (fun a ha1' ha2' ↦ by wram_simp)
            · intro a ha
              have ha1' : a ≠ wb + (k + k + dstOff) := by omega
              have ha2' : a ≠ wb + (k + k + dstOff) + 1 := by omega
              wram_simp
              exact hframe a ha
            · intro r hrK hrJ hrP hr1 hr2 hr3
              wram_simp [hregs r hrK hrJ hrP hr1 hr2 hr3]
        · have hsub : activeSublistExcept es act skip (j + 1) =
              activeSublistExcept es act skip j := by
            simp [activeSublistExcept, hj_lt, ha1]
          wram_exec [hzi, hzfb, hz1, hz0, hj_eq, hji, hm_flag, ha1]
          refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
            by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzfb], by wram_simp [hzl],
            by wram_simp [hzdst], by wram_simp [hzwb], by wram_simp [hzi],
            by wram_simp [hsub, hzk], by simpa [hsub] using hzed, hframe, ?_⟩, by wram_simp⟩
          intro r hrK hrJ hrP hr1 hr2 hr3
          wram_simp [hregs r hrK hrJ hrP hr1 hr2 hr3])
    (x := (x.set rK 0).set rJ 0) (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h3], by wram_simp [hn],
      by wram_simp [hrb], by wram_simp [hfb], by wram_simp [hl], by wram_simp [hdst],
      by wram_simp [hwb], by wram_simp [hi], by wram_simp [activeSublistExcept]; rfl,
      fun _ h ↦ by simp [activeSublistExcept] at h, fun _ _ ↦ rfl,
      fun r hrK hrJ _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, -, -, -, -, -, hyk, hyed, hframe, hregs⟩, _⟩
  refine ⟨by omega, hyk, hyed, hframe, fun r hrK hrJ hrP hr1 hr2 hr3 ↦ ?_⟩
  rw [hregs r hrK hrJ hrP hr1 hr2 hr3]

theorem copyInputActiveToResCode_spec {w n actBase resBase : ℕ}
    {es : List (ℕ × ℕ)} {act : ℕ → ℕ} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hab : x.regs rActBase = actBase) (hrb : x.regs rResBase = resBase)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hact : ∀ j < es.length, x.mem (actBase + j) = act j)
    (hdisj_src : 3 + n + 2 * es.length ≤ resBase)
    (hdisj_act : actBase + es.length ≤ resBase)
    (hfit : Fits w (resBase + 1 + 2 * es.length)) :
    ∃ y, ExecWithin w copyInputActiveToResCode x y (19 * es.length + 5) ∧
      y.mem resBase = (activeSublist es act es.length).length ∧
      HoldsEdges (resBase + 1) (activeSublist es act es.length) y.mem ∧
      (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := copyInputActiveToResCode) ?_
  unfold copyInputActiveToResCode
  wram_exec [h0]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧
    z.regs rActBase = actBase ∧ z.regs rResBase = resBase ∧
    z.regs rK = (activeSublist es act j).length ∧
    HoldsEdges (resBase + 1) (activeSublist es act j) z.mem ∧
    (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * es.length) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      z.regs r = x.regs r)
  let body : Code .standard 40 :=
    ram[
      rPtr ← rActBase + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3;
        ⟪writePairAtCode rResBase cOne⟫
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 17)
    (index := rI) (limit := rM) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz3, hzn, hzm, hzab, hzrb, hzk, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      have hlen_le : (activeSublist es act j).length ≤ j := activeSublist_length_le es act j
      have hfit_aj : Fits w (actBase + j) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      have hm_flag : z.mem (actBase + j) = act j := by
        rw [hframe (actBase + j) (by omega)]
        exact hact j hj_lt
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      by_cases ha1 : act j = 1
      · have hsub : activeSublist es act (j + 1) = activeSublist es act j ++ [es[j]] := by
          simp [activeSublist, hj_lt, ha1]
        let k := (activeSublist es act j).length
        have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
        have hfit_s1 : Fits w (j + j + 3) := hfit.of_le (by omega)
        have hfit_s2 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
        have hfit_s3 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
        have hfit_kk : Fits w (k + k) := hfit.of_le (by omega)
        have hfit_kk1 : Fits w (k + k + 1) := hfit.of_le (by omega)
        have hfit_dst1 : Fits w (resBase + (k + k + 1)) := hfit.of_le (by omega)
        have hfit_dst2 : Fits w (resBase + (k + k + 1) + 1) := hfit.of_le (by omega)
        have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
        obtain ⟨hs1, hs2⟩ := hed j hj_lt
        have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
          rw [hframe (j + j + 3 + n) (by omega), show j + j + 3 + n = 3 + n + 2 * j by omega]
          exact hs1
        have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
          rw [hframe (j + j + 3 + n + 1) (by omega),
            show j + j + 3 + n + 1 = 3 + n + 2 * j + 1 by omega]
          exact hs2
        unfold writePairAtCode
        wram_exec [hzab, hz1, hz3, hzn, hzrb, hzk, hj_eq, hm_flag, ha1, hs1', hs2']
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
          by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzab], by wram_simp [hzrb],
          by wram_simp [hsub, hzk, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
          by wram_simp⟩
        · rw [hsub]
          exact holdsEdges_append_write2 (resBase + (k + k + 1)) (resBase + (k + k + 1) + 1)
            hzed (by omega) (by omega)
            (by have hne1 : resBase + (k + k + 1) ≠ resBase + (k + k + 1) + 1 := by omega
                wram_simp)
            (by wram_simp)
            (fun a ha1' ha2' ↦ by wram_simp)
        · intro a ha
          have ha1' : a ≠ resBase + (k + k + 1) := by omega
          have ha2' : a ≠ resBase + (k + k + 1) + 1 := by omega
          wram_simp
          exact hframe a ha
        · intro r hrI hrK hrP hr1 hr2 hr3
          wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3]
      · have hsub : activeSublist es act (j + 1) = activeSublist es act j := by
          simp [activeSublist, hj_lt, ha1]
        wram_exec [hzab, hz1, hz0, hj_eq, hm_flag, ha1]
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
          by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzab], by wram_simp [hzrb],
          by wram_simp [hsub, hzk], by simpa [hsub] using hzed, hframe, ?_⟩, by wram_simp⟩
        intro r hrI hrK hrP hr1 hr2 hr3
        wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3])
    (x := (x.set rK 0).set rI 0) (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h3], by wram_simp [hn],
      by wram_simp [hm], by wram_simp [hab], by wram_simp [hrb],
      by wram_simp [activeSublist]; rfl, fun _ h ↦ by simp [activeSublist] at h,
      fun _ _ ↦ rfl, fun r hrI hrK _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro z ⟨⟨-, -, -, -, -, -, hzrb, hzk, hzed, hframe, hregs⟩, _⟩
  wram_exec [hzrb, hzk]
  refine ⟨by wram_simp, ?_, ?_, ?_⟩
  · intro i hi
    have hne1 : resBase + 1 + 2 * i ≠ resBase := by omega
    have hne2 : resBase + 1 + 2 * i + 1 ≠ resBase := by omega
    obtain ⟨h0i, h1i⟩ := hzed i hi
    wram_simp
    exact ⟨h0i, h1i⟩
  · intro a ha
    have ha1 : a ≠ resBase := by omega
    wram_simp
    exact hframe a ha
  · intro r hrI hrK hrP hr1 hr2 hr3
    wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3]

theorem copyActiveToOutCode_spec {w n resBase flagBase outBase : ℕ}
    (fromInput : Bool) {rFlagBase rLen : Fin 40}
    (hrFI : rFlagBase ≠ rI) (hrFK : rFlagBase ≠ rK) (hrFP : rFlagBase ≠ rPtr)
    (hrF1 : rFlagBase ≠ rTmp1) (hrF2 : rFlagBase ≠ rTmp2) (hrF3 : rFlagBase ≠ rTmp3)
    (hrLI : rLen ≠ rI) (hrLK : rLen ≠ rK) (hrLP : rLen ≠ rPtr)
    (hrL1 : rLen ≠ rTmp1) (hrL2 : rLen ≠ rTmp2) (hrL3 : rLen ≠ rTmp3)
    {es : List (ℕ × ℕ)} {act : ℕ → ℕ} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hrb : x.regs rResBase = resBase) (hob : x.regs rOutBase = outBase)
    (hfb : x.regs rFlagBase = flagBase) (hl : x.regs rLen = es.length)
    (hed : HoldsEdges (if fromInput then 3 + n else resBase + 1) es x.mem)
    (hact : ∀ j < es.length, x.mem (flagBase + j) = act j)
    (hdisj_src : (if fromInput then 3 + n else resBase + 1) + 2 * es.length ≤ outBase)
    (hdisj_flag : flagBase + es.length ≤ outBase)
    (hfit : Fits w (outBase + 2 + 2 * es.length)) :
    ∃ y, ExecWithin w (copyActiveToOutCode fromInput rFlagBase rLen) x y (20 * es.length + 10) ∧
      outputList y.mem outBase = encodeEdgeList (activeSublist es act es.length) ∧
      (∀ a, ¬(outBase ≤ a ∧ a < outBase + 2 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := copyActiveToOutCode fromInput rFlagBase rLen) ?_
  unfold copyActiveToOutCode
  wram_exec [h0]
  let srcBase := if fromInput then 3 + n else resBase + 1
  let readPair :=
    if fromInput then
      ram[
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cThree;
        rTmp3 ← rTmp3 + rN;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
    else
      ram[
        rPtr ← rI + rI;
        rTmp3 ← rPtr + cOne;
        rTmp3 ← rResBase + rTmp3;
        rTmp1 ← *rTmp3;
        rTmp3 ← rTmp3 + cOne;
        rTmp2 ← *rTmp3
      ]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rFlagBase + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        ⟪readPair⟫;
        ⟪writePairAtCode rOutBase cTwo⟫
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rResBase = resBase ∧ z.regs rOutBase = outBase ∧
    z.regs rFlagBase = flagBase ∧ z.regs rLen = es.length ∧
    z.regs rK = (activeSublist es act j).length ∧
    HoldsEdges (outBase + 2) (activeSublist es act j) z.mem ∧
    (∀ a, ¬(outBase ≤ a ∧ a < outBase + 2 + 2 * es.length) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 17)
    (index := rI) (limit := rLen) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hz3, hzn, hzrb, hzob, hzfb, hzl, hzk, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      have hlen_le : (activeSublist es act j).length ≤ j := activeSublist_length_le es act j
      have hfit_fj : Fits w (flagBase + j) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      have hm_flag : z.mem (flagBase + j) = act j := by
        rw [hframe (flagBase + j) (by omega)]
        exact hact j hj_lt
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      by_cases ha1 : act j = 1
      · have hsub : activeSublist es act (j + 1) = activeSublist es act j ++ [es[j]] := by
          simp [activeSublist, hj_lt, ha1]
        let k := (activeSublist es act j).length
        have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
        have hfit_kk : Fits w (k + k) := hfit.of_le (by omega)
        have hfit_kk2 : Fits w (k + k + 2) := hfit.of_le (by omega)
        have hfit_dst1 : Fits w (outBase + (k + k + 2)) := hfit.of_le (by omega)
        have hfit_dst2 : Fits w (outBase + (k + k + 2) + 1) := hfit.of_le (by omega)
        have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
        obtain ⟨hs1, hs2⟩ := hed j hj_lt
        have hmem_s1 : z.mem (srcBase + 2 * j) = es[j].1 := by
          rw [hframe (srcBase + 2 * j) (by omega)]
          exact hs1
        have hmem_s2 : z.mem (srcBase + 2 * j + 1) = es[j].2 := by
          rw [hframe (srcBase + 2 * j + 1) (by omega)]
          exact hs2
        cases fromInput
        · simp only [Bool.false_eq_true, ↓reduceIte] at srcBase hmem_s1 hmem_s2 hdisj_src
          have hfit_s1 : Fits w (j + j + 1) := hfit.of_le (by omega)
          have hfit_s2 : Fits w (resBase + (j + j + 1)) := hfit.of_le (by omega)
          have hfit_s3 : Fits w (resBase + (j + j + 1) + 1) := hfit.of_le (by omega)
          have hs1' : z.mem (resBase + (j + j + 1)) = es[j].1 := by
            rw [show resBase + (j + j + 1) = resBase + 1 + 2 * j by omega]
            exact hmem_s1
          have hs2' : z.mem (resBase + (j + j + 1) + 1) = es[j].2 := by
            rw [show resBase + (j + j + 1) + 1 = resBase + 1 + 2 * j + 1 by omega]
            exact hmem_s2
          dsimp only [readPair]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold writePairAtCode
          wram_exec [hzfb, hz1, hzrb, hz2, hzob, hzk, hj_eq, hm_flag, ha1, hs1', hs2']
          refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
            by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzob],
            by wram_simp [hzfb], by wram_simp [hzl],
            by wram_simp [hsub, hzk, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
            by wram_simp⟩
          · rw [hsub]
            exact holdsEdges_append_write2 (outBase + (k + k + 2)) (outBase + (k + k + 2) + 1)
              hzed (by omega) (by omega)
              (by have hne1 : outBase + (k + k + 2) ≠ outBase + (k + k + 2) + 1 := by omega
                  wram_simp)
              (by wram_simp)
              (fun a ha1' ha2' ↦ by wram_simp)
          · intro a ha
            have ha1' : a ≠ outBase + (k + k + 2) := by omega
            have ha2' : a ≠ outBase + (k + k + 2) + 1 := by omega
            wram_simp
            exact hframe a ha
          · intro r hrI hrK hrP hr1 hr2 hr3
            wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3]
        · simp only [↓reduceIte] at srcBase hmem_s1 hmem_s2 hdisj_src
          have hfit_s1 : Fits w (j + j + 3) := hfit.of_le (by omega)
          have hfit_s2 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
          have hfit_s3 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
          have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
            rw [show j + j + 3 + n = 3 + n + 2 * j by omega]
            exact hmem_s1
          have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
            rw [show j + j + 3 + n + 1 = 3 + n + 2 * j + 1 by omega]
            exact hmem_s2
          dsimp only [readPair]
          simp only [↓reduceIte]
          unfold writePairAtCode
          wram_exec [hzfb, hz1, hz3, hzn, hz2, hzob, hzk, hj_eq, hm_flag, ha1, hs1', hs2']
          refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
            by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzob],
            by wram_simp [hzfb], by wram_simp [hzl],
            by wram_simp [hsub, hzk, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
            by wram_simp⟩
          · rw [hsub]
            exact holdsEdges_append_write2 (outBase + (k + k + 2)) (outBase + (k + k + 2) + 1)
              hzed (by omega) (by omega)
              (by have hne1 : outBase + (k + k + 2) ≠ outBase + (k + k + 2) + 1 := by omega
                  wram_simp)
              (by wram_simp)
              (fun a ha1' ha2' ↦ by wram_simp)
          · intro a ha
            have ha1' : a ≠ outBase + (k + k + 2) := by omega
            have ha2' : a ≠ outBase + (k + k + 2) + 1 := by omega
            wram_simp
            exact hframe a ha
          · intro r hrI hrK hrP hr1 hr2 hr3
            wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3]
      · have hsub : activeSublist es act (j + 1) = activeSublist es act j := by
          simp [activeSublist, hj_lt, ha1]
        wram_exec [hzfb, hz1, hz0, hj_eq, hm_flag, ha1]
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzrb], by wram_simp [hzob],
          by wram_simp [hzfb], by wram_simp [hzl], by wram_simp [hsub, hzk],
          by simpa [hsub] using hzed, hframe, ?_⟩, by wram_simp⟩
        intro r hrI hrK hrP hr1 hr2 hr3
        wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3])
    (x := (x.set rK 0).set rI 0) (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [hn], by wram_simp [hrb], by wram_simp [hob], by wram_simp [hfb],
      by wram_simp [hl], by wram_simp [activeSublist]; rfl,
      fun _ h ↦ by simp [activeSublist] at h, fun _ _ ↦ rfl,
      fun r hrI hrK _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro z ⟨⟨-, hz1, -, -, -, -, hzob, -, -, hzk, hzed, hframe, hregs⟩, _⟩
  let k := (activeSublist es act es.length).length
  have hk_le : k ≤ es.length := activeSublist_length_le es act es.length
  have hfit1 : Fits w (k + k) := hfit.of_le (by omega)
  have hfit2 : Fits w (k + k + 1) := hfit.of_le (by omega)
  have hfit3 : Fits w (outBase + 1) := hfit.of_le (by omega)
  wram_exec [hz1, hzob, hzk]
  refine ⟨?_, ?_, ?_⟩
  · refine outputList_encodeEdgeList ?_ ?_ ?_
    · wram_simp
      omega
    · wram_simp
    · intro i hi
      have hne1 : outBase + 2 + 2 * i ≠ outBase := by omega
      have hne2 : outBase + 2 + 2 * i ≠ outBase + 1 := by omega
      have hne3 : outBase + 2 + 2 * i + 1 ≠ outBase := by omega
      have hne4 : outBase + 2 + 2 * i + 1 ≠ outBase + 1 := by omega
      obtain ⟨h0i, h1i⟩ := hzed i hi
      wram_simp
      exact ⟨h0i, h1i⟩
  · intro a ha
    have ha1 : a ≠ outBase := by omega
    have ha2 : a ≠ outBase + 1 := by omega
    wram_simp
    exact hframe a ha
  · intro r hrI hrK hrP hr1 hr2 hr3
    wram_simp [hregs r hrI hrK hrP hr1 hr2 hr3]

end CopyCode

end

end Papers.arxiv_2409_19773
