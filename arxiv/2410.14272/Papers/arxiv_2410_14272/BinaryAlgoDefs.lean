module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2410_14272.StructuralEF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Executable Binary Orientation Algorithms and Polynomial-Time Complexity

This module defines the polynomial-time edge-orientation procedures (`findEFXBinary`,
`findEFBinary`, `decideBinaryEF`) for **Theorem 5 (`thm:EFexists01`)** and **Theorem 9
(`thm:EFXutil`)** of Neeldhara Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations for
Graphical Valuations"* (`arXiv:2410.14272`), together with `sym2_fin_eq`, semantic APIs, and
`ComputableInPolyTime` proofs.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Small list and `Sym2` utilities -/

/-- Index lookup helper for `List.getD` when the index is strictly in bounds. -/
theorem list_getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Unordered pairs in `Fin n` are equal if their `Nat`-valued images are equal. -/
theorem sym2_fin_eq {n : ℕ} {a b u v : Fin n}
    (h : s(u.val, v.val) = s(a.val, b.val)) : s(a, b) = s(u, v) :=
  Sym2.map.injective Fin.val_injective (by simpa using h.symm)

/-! ### Executable definitions and semantic interface -/

section Defs

/-- Check whether an encoded graphical instance has `{0, 1}` valuations on all declared edges. -/
def isBinaryBool (I : EncodedGraphicalInstance) : Bool :=
  I.edges.all fun e =>
    (decide (e.valU = 0) || decide (e.valU = 1)) &&
      (decide (e.valV = 0) || decide (e.valV = 1))

theorem isBinaryBool_eq_true_iff {I : EncodedGraphicalInstance} (hwf : I.WellFormed) :
    isBinaryBool I = true ↔ I.toGraphicalInstance.IsBinary := by
  rw [isBinaryBool, List.all_eq_true, I.toGraphicalInstance.isBinary_iff]
  constructor
  · intro h i p
    by_cases hp : p ∈ I.toSimpleGraph.edgeSet
    · refine Sym2.ind (fun a b hab => ?_) p hp
      obtain ⟨_, e, he, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
      have hval := I.toGraphicalInstance_val_edge hwf he
      have hbe := h e he
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbe
      let u : Fin I.numAgents := ⟨e.u, (hwf.1 e he).1⟩
      let v : Fin I.numAgents := ⟨e.v, (hwf.1 e he).2.1⟩
      have hpair : s(a, b) = s(u, v) := sym2_fin_eq hsym
      rw [hpair]
      by_cases hi : i ∈ s(u, v)
      · rcases Sym2.mem_iff.1 hi with rfl | rfl
        · rw [hval.2.1]; exact hbe.1
        · rw [hval.2.2]; exact hbe.2
      · exact Or.inl (I.toGraphicalInstance.val_eq_zero_of_notMem i s(u, v) hi)
    · exact Or.inl (I.toGraphicalInstance.val_eq_zero_of_not_edge i p hp)
  · intro h e he
    have hval := I.toGraphicalInstance_val_edge hwf he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hval.2.1 ▸ h _ _, hval.2.2 ▸ h _ _⟩

theorem edge_vals_binary_of_isBinary {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (hbin : I.toGraphicalInstance.IsBinary) {e : WeightedEdge} (he : e ∈ I.edges) :
    (e.valU = 0 ∨ e.valU = 1) ∧ (e.valV = 0 ∨ e.valV = 1) := by
  have h := (isBinaryBool_eq_true_iff hwf).2 hbin
  rw [isBinaryBool, List.all_eq_true] at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h e he

/-- Phase 1: orient every asymmetric `{0, 1}`-edge toward its `1`-endpoint, leaving `(1, 1)` and
`(0, 0)` edges unoriented (`none`). -/
def initBinaryOwners (I : EncodedGraphicalInstance) : List (Option ℕ) :=
  I.edges.map fun e =>
    if e.valU = 1 ∧ e.valV = 0 then some e.u
    else if e.valU = 0 ∧ e.valV = 1 then some e.v
    else none

theorem initBinaryOwners_length (I : EncodedGraphicalInstance) :
    (initBinaryOwners I).length = I.edges.length := by
  simp [initBinaryOwners]

theorem initBinaryOwners_getD (I : EncodedGraphicalInstance) (idx : Fin I.edges.length) :
    (initBinaryOwners I).getD idx.val none =
      if I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 0 then some I.edges[idx.val].u
      else if I.edges[idx.val].valU = 0 ∧ I.edges[idx.val].valV = 1 then some I.edges[idx.val].v
      else none := by
  rw [list_getD_of_lt _ _ (by simp [initBinaryOwners, idx.isLt])]
  simp [initBinaryOwners]

/-- Whether vertex `v` is currently satisfied (already owns some oriented edge). -/
def isSatBool (owners : List (Option ℕ)) (v : ℕ) : Bool :=
  owners.any fun o => o.elim false fun w => decide (w = v)

theorem isSatBool_eq_true_iff {owners : List (Option ℕ)} {v : ℕ} :
    isSatBool owners v = true ↔ ∃ idx : Fin owners.length, owners.getD idx.val none = some v := by
  simp only [isSatBool, List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hmatch⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    cases h : owners[j] with
    | none => simp [h] at hmatch
    | some w =>
      simp only [h, Option.elim_some, decide_eq_true_eq] at hmatch
      exact ⟨⟨j, hj⟩, by rw [list_getD_of_lt owners none hj, h, hmatch]⟩
  · rintro ⟨idx, hidx⟩
    rw [list_getD_of_lt owners none idx.isLt] at hidx
    refine ⟨some v, ?_, by simp⟩
    rw [← hidx]
    exact List.getElem_mem idx.isLt

/-- Whether edge `e` with current status `o` is an active (unoriented `(1, 1)`) edge. -/
def isActiveEdge (e : WeightedEdge) (o : Option ℕ) : Bool :=
  o.isNone && decide (e.valU = 1) && decide (e.valV = 1)

theorem isActiveEdge_eq_true_iff (e : WeightedEdge) (o : Option ℕ) :
    isActiveEdge e o = true ↔ o = none ∧ e.valU = 1 ∧ e.valV = 1 := by
  simp [isActiveEdge, and_assoc]

theorem isActiveEdge_some (e : WeightedEdge) (w : ℕ) :
    isActiveEdge e (some w) = false := by
  simp [isActiveEdge]

/-- Number of active `(1, 1)`-edges currently incident to vertex `v`. -/
def activeDeg (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) (v : ℕ) : ℕ :=
  (I.edges.zip owners).countP fun p =>
    isActiveEdge p.1 p.2 && (decide (p.1.u = v) || decide (p.1.v = v))

theorem activeDeg_eq_countP (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) (v : ℕ) :
    activeDeg I owners v =
      (I.edges.zip owners).countP fun p =>
        isActiveEdge p.1 p.2 && (decide (p.1.u = v) || decide (p.1.v = v)) := by
  rfl

/-- Count of active `(1, 1)`-edges at state `owners`. -/
def activeCount (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : ℕ :=
  (I.edges.zip owners).countP fun p => isActiveEdge p.1 p.2

theorem activeCount_eq_countP (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    activeCount I owners = (I.edges.zip owners).countP fun p => isActiveEdge p.1 p.2 := by
  rfl

/-- Choice of one active edge to orient in a single step, returning `(edgeIndex, recipient)`. -/
def chooseOrientMove (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    Option (ℕ × ℕ) :=
  let indexed := (I.edges.zip owners).zipIdx
  match indexed.find? fun t =>
      isActiveEdge t.1.1 t.1.2 && (isSatBool owners t.1.1.u || isSatBool owners t.1.1.v) with
  | some t =>
    let w := if isSatBool owners t.1.1.u && !isSatBool owners t.1.1.v then t.1.1.v else t.1.1.u
    some (t.2, w)
  | none =>
    match indexed.find? fun t =>
        isActiveEdge t.1.1 t.1.2 &&
          (decide (activeDeg I owners t.1.1.u = 1) || decide (activeDeg I owners t.1.1.v = 1)) with
    | some t =>
      let w := if activeDeg I owners t.1.1.u = 1 then t.1.1.u else t.1.1.v
      some (t.2, w)
    | none =>
      match indexed.find? fun t => isActiveEdge t.1.1 t.1.2 with
      | some t => some (t.2, t.1.1.u)
      | none => none

/-- Extract the priority-case specification of `chooseOrientMove I owners = some (idx, w)`. -/
theorem chooseOrientMove_spec {I : EncodedGraphicalInstance}
    {owners : List (Option ℕ)} (hlen : owners.length = I.edges.length)
    {idx w : ℕ} (hmove : chooseOrientMove I owners = some (idx, w)) :
    ∃ hlt : idx < I.edges.length,
      isActiveEdge I.edges[idx] (owners.getD idx none) = true ∧
      (w = I.edges[idx].u ∨ w = I.edges[idx].v) ∧
      (let e := I.edges[idx]
       ((isSatBool owners e.u = true ∨ isSatBool owners e.v = true) ∧
         (w = if isSatBool owners e.u && !isSatBool owners e.v then e.v else e.u)) ∨
       ((∀ j : Fin I.edges.length,
           isActiveEdge I.edges[j.val] (owners.getD j.val none) = true →
             isSatBool owners I.edges[j.val].u = false ∧
             isSatBool owners I.edges[j.val].v = false) ∧
         activeDeg I owners w = 1) ∨
       ((∀ j : Fin I.edges.length,
           isActiveEdge I.edges[j.val] (owners.getD j.val none) = true →
             isSatBool owners I.edges[j.val].u = false ∧
             isSatBool owners I.edges[j.val].v = false ∧
             activeDeg I owners I.edges[j.val].u ≠ 1 ∧
             activeDeg I owners I.edges[j.val].v ≠ 1) ∧
         w = e.u)) := by
  have hzip_len : (I.edges.zip owners).length = I.edges.length := by simp [hlen]
  have hmem_zipIdx : ∀ t ∈ (I.edges.zip owners).zipIdx,
      ∃ hlt : t.2 < I.edges.length, t.1 = (I.edges[t.2], owners.getD t.2 none) := by
    intro t ht
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ht)
    have hlt' : t.2 < I.edges.length := by omega
    refine ⟨hlt', ?_⟩
    rw [← hget, List.getElem_zip, list_getD_of_lt owners none (by omega)]
  have hnone_forall : ∀ P : (WeightedEdge × Option ℕ) × ℕ → Bool,
      ((I.edges.zip owners).zipIdx.find? P = none) →
      ∀ j : Fin I.edges.length,
        P ((I.edges[j.val], owners.getD j.val none), j.val) = false := by
    intro P hnone j
    have hall := List.find?_eq_none.1 hnone
    have hj_mem : ((I.edges[j.val], owners.getD j.val none), j.val) ∈
        (I.edges.zip owners).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      refine ⟨by omega, ?_⟩
      rw [List.getElem_zip, list_getD_of_lt owners none (by omega)]
    exact Bool.eq_false_iff.2 (hall _ hj_mem)
  unfold chooseOrientMove at hmove
  dsimp only at hmove
  cases hf1 : ((I.edges.zip owners).zipIdx.find? fun t =>
      isActiveEdge t.1.1 t.1.2 && (isSatBool owners t.1.1.u || isSatBool owners t.1.1.v)) with
  | some t =>
    rw [hf1] at hmove
    injection hmove with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hlt, ht_eq⟩ := hmem_zipIdx t (List.mem_of_find?_eq_some hf1)
    have hpt := List.find?_some hf1
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hpt
    refine ⟨hlt, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simpa [ht_eq] using hpt.1
    · split_ifs <;> simp [ht_eq]
    · simpa [ht_eq] using hpt.2
    · rw [ht_eq]
  | none =>
    rw [hf1] at hmove
    have hno1 : ∀ j : Fin I.edges.length,
        isActiveEdge I.edges[j.val] (owners.getD j.val none) = true →
          isSatBool owners I.edges[j.val].u = false ∧
          isSatBool owners I.edges[j.val].v = false := by
      intro j hact
      have h0 := hnone_forall _ hf1 j
      simp only [hact, Bool.true_and, Bool.or_eq_false_iff] at h0
      exact h0
    cases hf2 : ((I.edges.zip owners).zipIdx.find? fun t =>
        isActiveEdge t.1.1 t.1.2 &&
          (decide (activeDeg I owners t.1.1.u = 1) ||
            decide (activeDeg I owners t.1.1.v = 1))) with
    | some t =>
      rw [hf2] at hmove
      injection hmove with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hlt, ht_eq⟩ := hmem_zipIdx t (List.mem_of_find?_eq_some hf2)
      have hpt := List.find?_some hf2
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpt
      refine ⟨hlt, ?_, ?_, Or.inr (Or.inl ⟨hno1, ?_⟩)⟩
      · simpa [ht_eq] using hpt.1
      · split_ifs <;> simp [ht_eq]
      · split_ifs with hdu
        · exact hdu
        · exact hpt.2.resolve_left hdu
    | none =>
      rw [hf2] at hmove
      have hno2 : ∀ j : Fin I.edges.length,
          isActiveEdge I.edges[j.val] (owners.getD j.val none) = true →
            activeDeg I owners I.edges[j.val].u ≠ 1 ∧
            activeDeg I owners I.edges[j.val].v ≠ 1 := by
        intro j hact
        have h0 := hnone_forall _ hf2 j
        simp only [hact, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
        exact h0
      cases hf3 : ((I.edges.zip owners).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2) with
      | some t =>
        rw [hf3] at hmove
        injection hmove with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨hlt, ht_eq⟩ := hmem_zipIdx t (List.mem_of_find?_eq_some hf3)
        have hpt := List.find?_some hf3
        refine ⟨hlt, ?_, Or.inl (by simp [ht_eq]),
          Or.inr (Or.inr ⟨fun j hact => ⟨(hno1 j hact).1, (hno1 j hact).2,
            (hno2 j hact).1, (hno2 j hact).2⟩, by simp [ht_eq]⟩)⟩
        simpa [ht_eq] using hpt
      | none =>
        rw [hf3] at hmove
        cases hmove

/-- When `chooseOrientMove I owners = none`, there are zero active `(1, 1)`-edges left. -/
theorem activeCount_eq_zero_of_chooseOrientMove_none {I : EncodedGraphicalInstance}
    {owners : List (Option ℕ)}
    (hnone : chooseOrientMove I owners = none) : activeCount I owners = 0 := by
  unfold chooseOrientMove at hnone
  dsimp only at hnone
  cases hf1 : ((I.edges.zip owners).zipIdx.find? fun t =>
      isActiveEdge t.1.1 t.1.2 && (isSatBool owners t.1.1.u || isSatBool owners t.1.1.v)) with
  | some t => rw [hf1] at hnone; cases hnone
  | none =>
    rw [hf1] at hnone
    cases hf2 : ((I.edges.zip owners).zipIdx.find? fun t =>
        isActiveEdge t.1.1 t.1.2 &&
          (decide (activeDeg I owners t.1.1.u = 1) ||
            decide (activeDeg I owners t.1.1.v = 1))) with
    | some t => rw [hf2] at hnone; cases hnone
    | none =>
      rw [hf2] at hnone
      cases hf3 : ((I.edges.zip owners).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2) with
      | some t => rw [hf3] at hnone; cases hnone
      | none =>
        rw [activeCount, List.countP_eq_zero]
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hmem : ((I.edges.zip owners)[j], j) ∈ (I.edges.zip owners).zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
          exact ⟨hj, rfl⟩
        exact List.find?_eq_none.1 hf3 _ hmem

/-- Single step of the unified binary orientation algorithm. -/
def orientBinaryStep (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    List (Option ℕ) :=
  (chooseOrientMove I owners).elim owners fun mv => owners.set mv.1 (some mv.2)

theorem orientBinaryStep_of_none {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    (h : chooseOrientMove I owners = none) :
    orientBinaryStep I owners = owners := by
  simp [orientBinaryStep, h]

theorem orientBinaryStep_of_some {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {idx w : ℕ} (h : chooseOrientMove I owners = some (idx, w)) :
    orientBinaryStep I owners = owners.set idx (some w) := by
  simp [orientBinaryStep, h]

/-- Run `|E|` steps of `orientBinaryStep` starting from `initBinaryOwners I`. -/
def orientBinaryLoop (I : EncodedGraphicalInstance) : List (Option ℕ) :=
  (orientBinaryStep I)^[I.edges.length] (initBinaryOwners I)

theorem orientBinaryLoop_eq_iterate (I : EncodedGraphicalInstance) :
    orientBinaryLoop I = (orientBinaryStep I)^[I.edges.length] (initBinaryOwners I) := by
  rfl

/-- Choose a non-envied vertex for `(0, 0)`-edges: an unsatisfied vertex `< numAgents` if one
exists, else `0`. -/
def chooseNonEnvied (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : ℕ :=
  ((List.range I.numAgents).find? fun v => !isSatBool owners v).getD 0

theorem chooseNonEnvied_lt {I : EncodedGraphicalInstance} (hpos : 0 < I.numAgents)
    (owners : List (Option ℕ)) : chooseNonEnvied I owners < I.numAgents := by
  unfold chooseNonEnvied
  cases hf : (List.range I.numAgents).find? fun v => !isSatBool owners v with
  | none => simpa using hpos
  | some v => exact List.mem_range.1 (List.mem_of_find?_eq_some hf)

theorem chooseNonEnvied_not_sat {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {i : Fin I.numAgents} (hi : isSatBool owners i.val = false) :
    isSatBool owners (chooseNonEnvied I owners) = false := by
  unfold chooseNonEnvied
  have hsome : ((List.range I.numAgents).find? fun v => !isSatBool owners v).isSome := by
    rw [List.find?_isSome]
    exact ⟨i.val, List.mem_range.2 i.isLt, by simp [hi]⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
  have hp := List.find?_some hv
  simp only [Bool.not_eq_true'] at hp
  simp [hv, hp]

/-- Complete the partial orientation `owners` by assigning all remaining `none` (`(0, 0)`) edges
to a non-envied vertex. -/
def finalizeBinaryOwners (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : List ℕ :=
  let w := chooseNonEnvied I owners
  owners.map fun o => o.getD w

theorem finalizeBinaryOwners_length (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    (finalizeBinaryOwners I owners).length = owners.length := by
  simp [finalizeBinaryOwners]

theorem finalizeBinaryOwners_getElem (I : EncodedGraphicalInstance) (owners : List (Option ℕ))
    {i : ℕ} (hi : i < owners.length) :
    (finalizeBinaryOwners I owners)[i]'(by simp [finalizeBinaryOwners, hi]) =
      (owners.getD i none).getD (chooseNonEnvied I owners) := by
  simp only [finalizeBinaryOwners, List.getElem_map]
  rw [list_getD_of_lt owners none hi]

theorem mem_finalizeBinaryOwners {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {w : ℕ} (hw : w ∈ finalizeBinaryOwners I owners) :
    w = chooseNonEnvied I owners ∨ some w ∈ owners := by
  simp only [finalizeBinaryOwners, List.mem_map] at hw
  obtain ⟨o, ho, rfl⟩ := hw
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ho

/-- Constructive polynomial-time algorithm for **Theorem 9 (`thm:EFXutil`)**: returns an owner
list (aligned with `I.edges`) representing a non-wasteful EFX allocation of `I`. -/
def findEFXBinary (I : EncodedGraphicalInstance) : List ℕ :=
  finalizeBinaryOwners I (orientBinaryLoop I)

theorem findEFXBinary_eq (I : EncodedGraphicalInstance) :
    findEFXBinary I = finalizeBinaryOwners I (orientBinaryLoop I) := by
  rfl

/-- Check whether every agent who values at least one edge at `1` is satisfied under `owners`. -/
def allPositiveSatBool (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : Bool :=
  I.edges.all fun e =>
    (decide (e.valU = 0) || isSatBool owners e.u) &&
      (decide (e.valV = 0) || isSatBool owners e.v)

theorem allPositiveSatBool_eq_true_iff (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    allPositiveSatBool I owners = true ↔
      ∀ e ∈ I.edges,
        (e.valU = 0 ∨ isSatBool owners e.u = true) ∧
          (e.valV = 0 ∨ isSatBool owners e.v = true) := by
  simp [allPositiveSatBool]

/-- Constructive polynomial-time algorithm for **Theorem 5 (`thm:EFexists01`)**: returns `some`
owner list of an EF orientation if `I` is a well-formed `{0, 1}`-graphical instance admitting an
EF allocation, and `none` otherwise. -/
def findEFBinary (I : EncodedGraphicalInstance) : Option (List ℕ) :=
  if I.wellFormedBool && isBinaryBool I then
    let owners := orientBinaryLoop I
    if allPositiveSatBool I owners then
      some (finalizeBinaryOwners I owners)
    else none
  else none

theorem findEFBinary_eq (I : EncodedGraphicalInstance) :
    findEFBinary I =
      if I.wellFormedBool && isBinaryBool I then
        if allPositiveSatBool I (orientBinaryLoop I) then
          some (findEFXBinary I)
        else none
      else none := by
  rfl

/-- Decision procedure for `BinaryEFGraphical`. -/
def decideBinaryEF (I : EncodedGraphicalInstance) : Bool :=
  (findEFBinary I).isSome

theorem decideBinaryEF_eq_isSome (I : EncodedGraphicalInstance) :
    decideBinaryEF I = (findEFBinary I).isSome := by
  rfl

end Defs

/-! ### Polynomial-time complexity proofs (`ComputableInPolyTime`) -/

section PolyTime

attribute [local fun_prop] encWeightedEdge_u_polyTime encWeightedEdge_v_polyTime
  encWeightedEdge_valU_polyTime encWeightedEdge_valV_polyTime encWeightedEdge_mk_polyTime
  encGraphicalInstance_numAgents_polyTime encGraphicalInstance_edges_polyTime
  encGraphicalInstance_mk_polyTime

@[fun_prop]
theorem computableInPolyTime_isBinaryBool :
    ComputableInPolyTime isBinaryBool encGraphicalInstance encBool := by
  unfold isBinaryBool
  refine allWithInput (by fun_prop) ?_
  fun_prop

@[fun_prop]
theorem computableInPolyTime_initBinaryOwners :
    ComputableInPolyTime initBinaryOwners encGraphicalInstance (encList (encOption encNat)) := by
  unfold initBinaryOwners
  refine mapWithInput (by fun_prop) ?_
  have hc1 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × WeightedEdge =>
        decide (p.2.valU = 1 ∧ p.2.valV = 0))
      (encPair encGraphicalInstance encWeightedEdge) encBool := by
    have : (fun p : EncodedGraphicalInstance × WeightedEdge =>
        decide (p.2.valU = 1 ∧ p.2.valV = 0)) =
        fun p => decide (p.2.valU = 1) && decide (p.2.valV = 0) := by
      funext p; simp
    rw [this]; fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × WeightedEdge =>
        decide (p.2.valU = 0 ∧ p.2.valV = 1))
      (encPair encGraphicalInstance encWeightedEdge) encBool := by
    have : (fun p : EncodedGraphicalInstance × WeightedEdge =>
        decide (p.2.valU = 0 ∧ p.2.valV = 1)) =
        fun p => decide (p.2.valU = 0) && decide (p.2.valV = 1) := by
      funext p; simp
    rw [this]; fun_prop
  have h1 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × WeightedEdge =>
        if decide (p.2.valU = 1 ∧ p.2.valV = 0) then some p.2.u
        else if decide (p.2.valU = 0 ∧ p.2.valV = 1) then some p.2.v
        else none)
      (encPair encGraphicalInstance encWeightedEdge) (encOption encNat) :=
    hc1.ite (by fun_prop) (hc2.ite (by fun_prop) (const none))
  exact h1.of_enc_eq fun p => by simp

@[fun_prop]
theorem computableInPolyTime_isSatBool :
    ComputableInPolyTime (fun p : List (Option ℕ) × ℕ => isSatBool p.1 p.2)
      (encPair (encList (encOption encNat)) encNat) encBool := by
  unfold isSatBool
  refine anyWithInput (fst _ _) ?_
  exact optionElimWithInput (snd _ _) (const false) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_isActiveEdge :
    ComputableInPolyTime (fun p : WeightedEdge × Option ℕ => isActiveEdge p.1 p.2)
      (encPair encWeightedEdge (encOption encNat)) encBool := by
  unfold isActiveEdge
  have hnone : ComputableInPolyTime (fun p : WeightedEdge × Option ℕ => p.2.isNone)
      (encPair encWeightedEdge (encOption encNat)) encBool :=
    (optionElimWithInput (snd _ _) (const true) (const false)).of_enc_eq fun p => by
      cases p.2 <;> rfl
  exact bool_and' (bool_and' hnone (by fun_prop)) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_activeDeg :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List (Option ℕ)) × ℕ => activeDeg p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList (encOption encNat))) encNat) encUnary := by
  unfold activeDeg
  refine countPWithInput (by fun_prop) ?_
  fun_prop

@[fun_prop]
theorem computableInPolyTime_chooseOrientMove :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => chooseOrientMove p.1 p.2)
      (encPair encGraphicalInstance (encList (encOption encNat)))
      (encOption (encPair encUnary encNat)) := by
  unfold chooseOrientMove
  let encS := encPair encGraphicalInstance (encList (encOption encNat))
  let encT := encPair (encPair encWeightedEdge (encOption encNat)) encUnary
  have hidx : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => (p.1.edges.zip p.2).zipIdx)
      encS (encList encT) := by fun_prop
  have hf1 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        (p.1.edges.zip p.2).zipIdx.find? fun t =>
          isActiveEdge t.1.1 t.1.2 && (isSatBool p.2 t.1.1.u || isSatBool p.2 t.1.1.v))
      encS (encOption encT) := by
    refine findWithInput hidx ?_
    have ha : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isActiveEdge q.2.1.1 q.2.1.2)
        (encPair encS encT) encBool :=
      computableInPolyTime_isActiveEdge.comp (by fun_prop)
    have hsu : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isSatBool q.1.2 q.2.1.1.u)
        (encPair encS encT) encBool :=
      computableInPolyTime_isSatBool.comp
        (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst encS encT)).prod
          (by fun_prop))
    have hsv : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isSatBool q.1.2 q.2.1.1.v)
        (encPair encS encT) encBool :=
      computableInPolyTime_isSatBool.comp
        (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst encS encT)).prod
          (by fun_prop))
    exact bool_and' ha (bool_or' hsu hsv)
  have hf2 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        (p.1.edges.zip p.2).zipIdx.find? fun t =>
          isActiveEdge t.1.1 t.1.2 &&
            (decide (activeDeg p.1 p.2 t.1.1.u = 1) || decide (activeDeg p.1 p.2 t.1.1.v = 1)))
      encS (encOption encT) := by
    refine findWithInput hidx ?_
    have ha : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isActiveEdge q.2.1.1 q.2.1.2)
        (encPair encS encT) encBool :=
      computableInPolyTime_isActiveEdge.comp (by fun_prop)
    have hdu : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => activeDeg q.1.1 q.1.2 q.2.1.1.u)
        (encPair encS encT) encUnary :=
      computableInPolyTime_activeDeg.comp ((fst encS encT).prod (by fun_prop))
    have hdv : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => activeDeg q.1.1 q.1.2 q.2.1.1.v)
        (encPair encS encT) encUnary :=
      computableInPolyTime_activeDeg.comp ((fst encS encT).prod (by fun_prop))
    exact bool_and' ha (bool_or' (hdu.decide_eq' (const 1)) (hdv.decide_eq' (const 1)))
  have hf3 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        (p.1.edges.zip p.2).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2)
      encS (encOption encT) :=
    findWithInput hidx (computableInPolyTime_isActiveEdge.comp (by fun_prop))
  have hbr3 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        ((p.1.edges.zip p.2).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2).elim none
          fun t => some (t.2, t.1.1.u))
      encS (encOption (encPair encUnary encNat)) :=
    optionElimWithInput hf3 (const none) (by fun_prop)
  have hbr2 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        ((p.1.edges.zip p.2).zipIdx.find? fun t =>
          isActiveEdge t.1.1 t.1.2 &&
            (decide (activeDeg p.1 p.2 t.1.1.u = 1) ||
              decide (activeDeg p.1 p.2 t.1.1.v = 1))).elim
          (((p.1.edges.zip p.2).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2).elim none
            fun t => some (t.2, t.1.1.u))
          fun t => some (t.2,
            if decide (activeDeg p.1 p.2 t.1.1.u = 1) then t.1.1.u else t.1.1.v))
      encS (encOption (encPair encUnary encNat)) := by
    refine optionElimWithInput hf2 hbr3 ?_
    have hdu : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => activeDeg q.1.1 q.1.2 q.2.1.1.u)
        (encPair encS encT) encUnary :=
      computableInPolyTime_activeDeg.comp ((fst encS encT).prod (by fun_prop))
    have hw : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) =>
        if decide (activeDeg q.1.1 q.1.2 q.2.1.1.u = 1) then q.2.1.1.u else q.2.1.1.v)
        (encPair encS encT) encNat :=
      (hdu.decide_eq' (const 1)).ite (by fun_prop) (by fun_prop)
    exact (optionSome (encPair encUnary encNat)).comp
      ((by fun_prop : ComputableInPolyTime _ (encPair encS encT) encUnary).prod hw)
  have hbr1 : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        ((p.1.edges.zip p.2).zipIdx.find? fun t =>
          isActiveEdge t.1.1 t.1.2 && (isSatBool p.2 t.1.1.u || isSatBool p.2 t.1.1.v)).elim
          (((p.1.edges.zip p.2).zipIdx.find? fun t =>
            isActiveEdge t.1.1 t.1.2 &&
              (decide (activeDeg p.1 p.2 t.1.1.u = 1) ||
                decide (activeDeg p.1 p.2 t.1.1.v = 1))).elim
            (((p.1.edges.zip p.2).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2).elim none
              fun t => some (t.2, t.1.1.u))
            fun t => some (t.2,
              if decide (activeDeg p.1 p.2 t.1.1.u = 1) then t.1.1.u else t.1.1.v))
          fun t => some (t.2,
            if isSatBool p.2 t.1.1.u && !isSatBool p.2 t.1.1.v then t.1.1.v else t.1.1.u))
      encS (encOption (encPair encUnary encNat)) := by
    refine optionElimWithInput hf1 hbr2 ?_
    have hsu : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isSatBool q.1.2 q.2.1.1.u)
        (encPair encS encT) encBool :=
      computableInPolyTime_isSatBool.comp
        (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst encS encT)).prod
          (by fun_prop))
    have hsv : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) => isSatBool q.1.2 q.2.1.1.v)
        (encPair encS encT) encBool :=
      computableInPolyTime_isSatBool.comp
        (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst encS encT)).prod
          (by fun_prop))
    have hw : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × List (Option ℕ)) ×
        ((WeightedEdge × Option ℕ) × ℕ) =>
        if isSatBool q.1.2 q.2.1.1.u && !isSatBool q.1.2 q.2.1.1.v then q.2.1.1.v else q.2.1.1.u)
        (encPair encS encT) encNat :=
      (bool_and' hsu (bool_not.comp hsv)).ite (by fun_prop) (by fun_prop)
    exact (optionSome (encPair encUnary encNat)).comp
      ((by fun_prop : ComputableInPolyTime _ (encPair encS encT) encUnary).prod hw)
  exact hbr1.of_enc_eq fun p => by
    congr 1
    dsimp only
    cases (p.1.edges.zip p.2).zipIdx.find? fun t =>
        isActiveEdge t.1.1 t.1.2 && (isSatBool p.2 t.1.1.u || isSatBool p.2 t.1.1.v) with
    | some t => rfl
    | none =>
      cases (p.1.edges.zip p.2).zipIdx.find? fun t =>
          isActiveEdge t.1.1 t.1.2 &&
            (decide (activeDeg p.1 p.2 t.1.1.u = 1) || decide (activeDeg p.1 p.2 t.1.1.v = 1)) with
      | some t => simp
      | none =>
        cases (p.1.edges.zip p.2).zipIdx.find? fun t => isActiveEdge t.1.1 t.1.2 with
        | some t => rfl
        | none => rfl

@[fun_prop]
theorem computableInPolyTime_orientBinaryStep :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => orientBinaryStep p.1 p.2)
      (encPair encGraphicalInstance (encList (encOption encNat)))
      (encList (encOption encNat)) := by
  unfold orientBinaryStep
  refine optionElimWithInput computableInPolyTime_chooseOrientMove (snd _ _) ?_
  exact listSetWithInput (encOption encNat) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem length_encList_owners_le (I : EncodedGraphicalInstance)
    (owners : List (Option ℕ)) (hlen : owners.length = I.edges.length)
    (hmem : ∀ o ∈ owners, o = none ∨ ∃ e ∈ I.edges, o = some e.u ∨ o = some e.v) :
    (encList (encOption encNat) owners).length ≤
      I.edges.length * (2 * (encGraphicalInstance I).length + 7) := by
  have hbound : ∀ o ∈ owners,
      (encOption encNat o).length ≤ (encGraphicalInstance I).length + 3 := by
    intro o ho
    rcases hmem o ho with rfl | ⟨e, he, rfl | rfl⟩
    · simp [encOption]
    · have h1 : (encNat e.u).length ≤ (encWeightedEdge e).length :=
        encWeightedEdge_u_length_le e
      have h2 : (encWeightedEdge e).length ≤ (encList encWeightedEdge I.edges).length :=
        length_le_encList_of_mem _ he
      have h3 : (encList encWeightedEdge I.edges).length ≤ (encGraphicalInstance I).length :=
        encGraphicalInstance_edges_length_le I
      have hopt : (encOption encNat (some e.u)).length = (encNat e.u).length + 1 := rfl
      omega
    · have h1 : (encNat e.v).length ≤ (encWeightedEdge e).length :=
        encWeightedEdge_v_length_le e
      have h2 : (encWeightedEdge e).length ≤ (encList encWeightedEdge I.edges).length :=
        length_le_encList_of_mem _ he
      have h3 : (encList encWeightedEdge I.edges).length ≤ (encGraphicalInstance I).length :=
        encGraphicalInstance_edges_length_le I
      have hopt : (encOption encNat (some e.v)).length = (encNat e.v).length + 1 := rfl
      omega
  have hle := length_encList_le (encOption encNat) owners hbound
  rw [hlen] at hle
  calc (encList (encOption encNat) owners).length
      ≤ I.edges.length * (2 * ((encGraphicalInstance I).length + 3) + 1) := hle
    _ = I.edges.length * (2 * (encGraphicalInstance I).length + 7) := by ring

/-- `orientBinaryLoop` runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_orientBinaryLoop :
    ComputableInPolyTime orientBinaryLoop encGraphicalInstance (encList (encOption encNat)) := by
  unfold orientBinaryLoop
  let inv : EncodedGraphicalInstance → ℕ → List (Option ℕ) → Prop := fun I _ st =>
    st.length = I.edges.length ∧
      ∀ o ∈ st, o = none ∨ ∃ e ∈ I.edges, o = some e.u ∨ o = some e.v
  have hcount : ComputableInPolyTime (fun I : EncodedGraphicalInstance => I.edges.length)
      encGraphicalInstance encUnary :=
    (length_list encWeightedEdge).comp (by fun_prop)
  have hsize : PolyBounded (fun I : EncodedGraphicalInstance => (encGraphicalInstance I).length)
      (fun I => I.edges.length * (2 * (encGraphicalInstance I).length + 7)) :=
    PolyBounded.of_forall_le 10 2 fun I => by
      have h1 := length_le_length_encList encWeightedEdge I.edges
      have h2 := encGraphicalInstance_edges_length_le I
      have hle : I.edges.length ≤ (encGraphicalInstance I).length := by omega
      nlinarith
  refine (iterateWith_spec (par := id) id' hcount computableInPolyTime_initBinaryOwners
    computableInPolyTime_orientBinaryStep inv ?_ ?_ hsize ?_).1
  · intro I
    refine ⟨by simp [initBinaryOwners], fun o ho => ?_⟩
    simp only [initBinaryOwners, List.mem_map] at ho
    obtain ⟨e, he, rfl⟩ := ho
    split_ifs
    · exact Or.inr ⟨e, he, Or.inl rfl⟩
    · exact Or.inr ⟨e, he, Or.inr rfl⟩
    · exact Or.inl rfl
  · intro I _ st _ ⟨hlen, hmem⟩
    dsimp only [id]
    unfold orientBinaryStep
    cases hmv : chooseOrientMove I st with
    | none => exact ⟨hlen, hmem⟩
    | some mv =>
      rcases mv with ⟨idx, w⟩
      obtain ⟨hlt, -, hw_end, -⟩ := chooseOrientMove_spec hlen hmv
      refine ⟨by simp [hlen], fun o ho => ?_⟩
      rcases List.mem_or_eq_of_mem_set ho with hold | rfl
      · exact hmem o hold
      · exact Or.inr ⟨I.edges[idx], List.getElem_mem hlt,
          hw_end.imp (congrArg some) (congrArg some)⟩
  · intro I _ st _ ⟨hlen, hmem⟩
    exact length_encList_owners_le I st hlen hmem

@[fun_prop]
theorem computableInPolyTime_chooseNonEnvied :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => chooseNonEnvied p.1 p.2)
      (encPair encGraphicalInstance (encList (encOption encNat))) encNat := by
  unfold chooseNonEnvied
  have hrange : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => List.range p.1.numAgents)
      (encPair encGraphicalInstance (encList (encOption encNat))) (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun p : EncodedGraphicalInstance × List (Option ℕ) => (List.range p.1.numAgents).map id)
        (encPair encGraphicalInstance (encList (encOption encNat))) (encList encNat) :=
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (by fun_prop))
        (unary_to_binary.comp (snd _ _))
    exact hmap.of_enc_eq fun p => congrArg (encList encNat) (List.map_id _).symm
  have hfind : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) =>
        (List.range p.1.numAgents).find? fun v => !isSatBool p.2 v)
      (encPair encGraphicalInstance (encList (encOption encNat))) (encOption encNat) :=
    findWithInput hrange
      (bool_not.comp (computableInPolyTime_isSatBool.comp
        (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst _ _)).prod (snd _ _))))
  exact (optionElimWithInput hfind (const 0) (snd _ _)).of_enc_eq fun p => by
    cases (List.range p.1.numAgents).find? fun v => !isSatBool p.2 v <;> rfl

@[fun_prop]
theorem computableInPolyTime_finalizeBinaryOwners :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => finalizeBinaryOwners p.1 p.2)
      (encPair encGraphicalInstance (encList (encOption encNat))) (encList encNat) := by
  unfold finalizeBinaryOwners
  refine mapWithInput (snd _ _) ?_
  exact (optionElimWithInput (snd _ _) (computableInPolyTime_chooseNonEnvied.comp (fst _ _))
    (snd _ _)).of_enc_eq fun p => by cases p.2 <;> rfl

/-- **Theorem 9 (`thm:EFXutil`, polynomial-time algorithm):** `findEFXBinary` runs in polynomial
time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_findEFXBinary :
    ComputableInPolyTime findEFXBinary encGraphicalInstance (encList encNat) := by
  unfold findEFXBinary
  exact computableInPolyTime_finalizeBinaryOwners.comp
    (id'.prod computableInPolyTime_orientBinaryLoop)

@[fun_prop]
theorem computableInPolyTime_allPositiveSatBool :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List (Option ℕ) => allPositiveSatBool p.1 p.2)
      (encPair encGraphicalInstance (encList (encOption encNat))) encBool := by
  unfold allPositiveSatBool
  refine allWithInput (by fun_prop) ?_
  have hsu : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List (Option ℕ)) × WeightedEdge =>
        isSatBool q.1.2 q.2.u)
      (encPair (encPair encGraphicalInstance (encList (encOption encNat))) encWeightedEdge)
      encBool :=
    computableInPolyTime_isSatBool.comp
      (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst _ _)).prod (by fun_prop))
  have hsv : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List (Option ℕ)) × WeightedEdge =>
        isSatBool q.1.2 q.2.v)
      (encPair (encPair encGraphicalInstance (encList (encOption encNat))) encWeightedEdge)
      encBool :=
    computableInPolyTime_isSatBool.comp
      (((snd encGraphicalInstance (encList (encOption encNat))).comp (fst _ _)).prod (by fun_prop))
  exact bool_and' (bool_or' (by fun_prop) hsu) (bool_or' (by fun_prop) hsv)

/-- **Theorem 5 (`thm:EFexists01`, polynomial-time search):** `findEFBinary` runs in polynomial time
on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_findEFBinary :
    ComputableInPolyTime findEFBinary encGraphicalInstance (encOption (encList encNat)) := by
  unfold findEFBinary
  have hcheck : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => I.wellFormedBool && isBinaryBool I)
      encGraphicalInstance encBool :=
    bool_and' EncodedGraphicalInstance.computableInPolyTime_wellFormedBool
      computableInPolyTime_isBinaryBool
  have hall : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => allPositiveSatBool I (orientBinaryLoop I))
      encGraphicalInstance encBool :=
    computableInPolyTime_allPositiveSatBool.comp (id'.prod computableInPolyTime_orientBinaryLoop)
  have hfin : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => some (finalizeBinaryOwners I (orientBinaryLoop I)))
      encGraphicalInstance (encOption (encList encNat)) :=
    (optionSome (encList encNat)).comp
      (computableInPolyTime_finalizeBinaryOwners.comp
        (id'.prod computableInPolyTime_orientBinaryLoop))
  exact hcheck.ite (hall.ite hfin (const none)) (const none)

/-- **Theorem 5 (`thm:EFexists01`, decision):** `decideBinaryEF` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decideBinaryEF :
    ComputableInPolyTime decideBinaryEF encGraphicalInstance encBool := by
  unfold decideBinaryEF
  exact (optionElimWithInput computableInPolyTime_findEFBinary (const false)
    (const true)).of_enc_eq fun I => by cases findEFBinary I <;> rfl

end PolyTime

end Papers.arxiv_2410_14272
