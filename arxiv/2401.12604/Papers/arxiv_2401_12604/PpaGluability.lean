module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.Ppa
import Papers.arxiv_2401_12604.SodBasic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gluability of `Lonely`, `PPA^{dt} ⊈ PAP^{dt}`, and `Leaf` 1-Hop Completion Disproof

This module completes the `PPA^{dt}` separation in Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604, `main.tex:1488–1517`):

## Main results

* `isGluable_lonelyRel`, `isPolyLogGluable_lonelyFamily`: `Lonely` is
  `(poly(log n), poly(log n))`-gluable via closed-matching completion.
* `lonelyFamily_not_mem_PAPdt`, `leafFamily_not_mem_PAPdt`, `not_PPAdt_subset_PAPdt`:
  **Corollary (`main.tex:1515`)**, `PPA^{dt} ⊈ PAP^{dt}`.
* `leafOneHopComplete`, `leafOneHopComplete_not_gluable`: explicit disproof of the 1-hop
  completion construction for `Leaf_N` at `main.tex:1494`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### Gluability of `Lonely_{2m+1}` and `PPA^{dt} ⊈ PAP^{dt}` -/

/-- Query all `bitWidth M` bits of `f(u)` in `Lonely_M` and return `f(u) : Fin M`. -/
private def queryLonelyNode {M : ℕ} (hM : 0 < M) (u : Fin M) :
    DecisionTree (Fin (M * bitWidth M)) (Fin M) :=
  dtQueryList
    (fun a => decodeFin M hM fun b => a (finProdFinEquiv (u, b)))
    ((List.finRange (bitWidth M)).map fun b => finProdFinEquiv (u, b))
    (fun _ => false)

private theorem depth_queryLonelyNode {M : ℕ} (hM : 0 < M) (u : Fin M) :
    (queryLonelyNode hM u).depth ≤ bitWidth M := by
  unfold queryLonelyNode
  rw [depth_dtQueryList, List.length_map, List.length_finRange]

private theorem eval_queryLonelyNode {M : ℕ} (hM : 0 < M) (u : Fin M)
    (x : Fin (M * bitWidth M) → Bool) :
    (queryLonelyNode hM u).eval x = decodeLonelyPtr hM x u := by
  unfold queryLonelyNode
  rw [decodeLonelyPtr_apply, eval_dtQueryList]
  congr 1; funext b
  have hmem : finProdFinEquiv (u, b) ∈
      (List.finRange (bitWidth M)).map fun b' => finProdFinEquiv (u, b') :=
    List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
  simp [hmem]

/-- Helper: every bit of `u`'s pointer is queried along every path of `queryLonelyNode hM u`,
so every leaf `(C', v)` in `treeLeavesAux C (queryLonelyNode hM u)` fixes all bits of `u` to `v`. -/
private theorem treeLeavesAux_dtQueryList_vars {ι β : Type*} [DecidableEq ι]
    (f : (ι → Bool) → β) (qs : List ι) (acc : ι → Bool) (C : Conjunction ι) :
    ∀ p ∈ treeLeavesAux C (dtQueryList f qs acc), ∀ q ∈ qs, q ∈ p.1.vars := by
  induction qs generalizing acc C with
  | nil => intro p _ q hq; cases hq
  | cons q₀ rest ih =>
    intro p hp q hq
    rw [dtQueryList_cons, treeLeavesAux_node] at hp
    split_ifs at hp with hpos hneg
    · have hsub := treeLeavesAux_subset C _ p hp
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_union_left _ (hsub.1 hpos)
      · exact ih _ C p hp q hq'
    · have hsub := treeLeavesAux_subset C _ p hp
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_union_right _ (hsub.2 hneg)
      · exact ih _ C p hp q hq'
    · rcases List.mem_append.mp hp with hp0 | hp1
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Finset.mem_union_right _
            ((treeLeavesAux_subset _ _ p hp0).2 (by simp [Conjunction.neg_extend_false]))
        · exact ih _ _ p hp0 q hq'
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Finset.mem_union_left _
            ((treeLeavesAux_subset _ _ p hp1).1 (by simp [Conjunction.pos_extend_true]))
        · exact ih _ _ p hp1 q hq'

/-- Monadic sequencing of two decision trees. -/
private def dtSeq {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node q t₀ t₁, k => .node q (dtSeq t₀ k) (dtSeq t₁ k)

private theorem depth_dtSeq_le {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (d : ℕ) (hk : ∀ a, (k a).depth ≤ d) :
    (dtSeq t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simp [dtSeq, DecisionTree.depth, hk a]
  | node q t₀ t₁ ih₀ ih₁ =>
    simp only [dtSeq, DecisionTree.depth]
    omega

/-- Sequential completion loop over a list of `Lonely_M` vertices. -/
private def lonelyCompleteList {M : ℕ} (hM : 0 < M) :
    List (Fin M) → DecisionTree (Fin (M * bitWidth M)) Unit
  | [] => .leaf ()
  | u :: rest =>
    dtSeq (queryLonelyNode hM u) fun v =>
      dtSeq (queryLonelyNode hM v) fun _ =>
        lonelyCompleteList hM rest

private theorem depth_lonelyCompleteList {M : ℕ} (hM : 0 < M) (us : List (Fin M)) :
    (lonelyCompleteList hM us).depth ≤ us.length * (2 * bitWidth M) := by
  induction us with
  | nil => simp [lonelyCompleteList]
  | cons u rest ih =>
    simp only [lonelyCompleteList, List.length_cons]
    have h1 := depth_dtSeq_le (queryLonelyNode hM u) (fun v =>
      dtSeq (queryLonelyNode hM v) fun _ => lonelyCompleteList hM rest)
      (bitWidth M + rest.length * (2 * bitWidth M)) fun v => by
        have h2 := depth_dtSeq_le (queryLonelyNode hM v) (fun _ => lonelyCompleteList hM rest)
          (rest.length * (2 * bitWidth M)) (fun _ => ih)
        have hd := depth_queryLonelyNode hM v
        omega
    have hd := depth_queryLonelyNode hM u
    calc (dtSeq (queryLonelyNode hM u) _).depth
        ≤ (queryLonelyNode hM u).depth + (bitWidth M + rest.length * (2 * bitWidth M)) := h1
      _ ≤ bitWidth M + (bitWidth M + rest.length * (2 * bitWidth M)) := by omega
      _ = (rest.length + 1) * (2 * bitWidth M) := by ring

private theorem treeLeavesAux_dtSeq_mem {ι α β : Type*} [DecidableEq ι]
    (C : Conjunction ι) (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (p : Conjunction ι × β) (hp : p ∈ treeLeavesAux C (dtSeq t k)) :
    ∃ a C₁, (C₁, a) ∈ treeLeavesAux C t ∧ p ∈ treeLeavesAux C₁ (k a) := by
  induction t generalizing C with
  | leaf a =>
    exact ⟨a, C, by simp [treeLeavesAux_leaf], by simpa [dtSeq] using hp⟩
  | node q t₀ t₁ ih₀ ih₁ =>
    unfold dtSeq at hp; rw [treeLeavesAux_node] at hp
    split_ifs at hp with hpos hneg
    · obtain ⟨a, C₁, h1, h2⟩ := ih₁ C hp
      exact ⟨a, C₁, by rw [treeLeavesAux_node]; simp [hpos, h1], h2⟩
    · obtain ⟨a, C₁, h1, h2⟩ := ih₀ C hp
      exact ⟨a, C₁, by rw [treeLeavesAux_node]; simp [hpos, hneg, h1], h2⟩
    · rcases List.mem_append.mp hp with hp0 | hp1
      · obtain ⟨a, C₁, h1, h2⟩ := ih₀ _ hp0
        exact ⟨a, C₁, by rw [treeLeavesAux_node]; simp [hpos, hneg, h1], h2⟩
      · obtain ⟨a, C₁, h1, h2⟩ := ih₁ _ hp1
        exact ⟨a, C₁, by rw [treeLeavesAux_node]; simp [hpos, hneg, h1], h2⟩

private theorem treeLeavesAux_dtSeq_subset {ι α β : Type*} [DecidableEq ι]
    (C : Conjunction ι) (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (p : Conjunction ι × β) (hp : p ∈ treeLeavesAux C (dtSeq t k)) :
    ∃ a C₁, (C₁, a) ∈ treeLeavesAux C t ∧ C₁.pos ⊆ p.1.pos ∧ C₁.neg ⊆ p.1.neg ∧
      p ∈ treeLeavesAux C₁ (k a) := by
  obtain ⟨a, C₁, h1, h2⟩ := treeLeavesAux_dtSeq_mem C t k p hp
  obtain ⟨hp1, hn1⟩ := treeLeavesAux_subset C₁ (k a) p h2
  exact ⟨a, C₁, h1, hp1, hn1, h2⟩

/-- If `C'` is a leaf of `treeLeavesAux C (lonelyCompleteList hM us)` and `u ∈ us`, then `C'`
fixes all bits of `f(u)` to some `v` AND fixes all bits of `f(v)` to some `w`. -/
private theorem lonelyCompleteList_fixes_pair {M : ℕ} (hM : 0 < M)
    (us : List (Fin M)) (C C' : Conjunction (Fin (M * bitWidth M)))
    (hp : (C', ()) ∈ treeLeavesAux C (lonelyCompleteList hM us)) :
    ∀ u ∈ us, ∃ v w : Fin M,
      (∀ b : Fin (bitWidth M), finProdFinEquiv (u, b) ∈ C'.vars) ∧
      (∀ b : Fin (bitWidth M), finProdFinEquiv (v, b) ∈ C'.vars) ∧
      (∀ x, C'.Satisfies x → decodeLonelyPtr hM x u = v ∧ decodeLonelyPtr hM x v = w) := by
  induction us generalizing C with
  | nil => intro u hu; cases hu
  | cons u₀ rest ih =>
    intro u hu
    unfold lonelyCompleteList at hp
    obtain ⟨v, C₁, hC₁, hp1, hn1, hrest1⟩ := treeLeavesAux_dtSeq_subset C _ _ _ hp
    obtain ⟨w, C₂, hC₂, hp2, hn2, hrest2⟩ := treeLeavesAux_dtSeq_subset C₁ _ _ _ hrest1
    rcases List.mem_cons.mp hu with rfl | hu'
    · refine ⟨v, w, ?_, ?_, ?_⟩
      · intro b
        have hmem : finProdFinEquiv (u, b) ∈
            (List.finRange (bitWidth M)).map fun b' => finProdFinEquiv (u, b') :=
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
        have hvar := treeLeavesAux_dtQueryList_vars _ _ _ C (C₁, v) hC₁ _ hmem
        rcases Finset.mem_union.mp hvar with h | h
        · exact Finset.mem_union_left _ (hp1 h)
        · exact Finset.mem_union_right _ (hn1 h)
      · intro b
        have hmem : finProdFinEquiv (v, b) ∈
            (List.finRange (bitWidth M)).map fun b' => finProdFinEquiv (v, b') :=
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
        have hvar := treeLeavesAux_dtQueryList_vars _ _ _ C₁ (C₂, w) hC₂ _ hmem
        rcases Finset.mem_union.mp hvar with h | h
        · exact Finset.mem_union_left _ (hp2 h)
        · exact Finset.mem_union_right _ (hn2 h)
      · intro x hsat
        have hsat1 : C₁.Satisfies x :=
          ⟨fun i hi => hsat.1 i (hp1 hi), fun j hj => hsat.2 j (hn1 hj)⟩
        have hsat2 : C₂.Satisfies x :=
          ⟨fun i hi => hsat.1 i (hp2 hi), fun j hj => hsat.2 j (hn2 hj)⟩
        have hev1 := (treeLeavesAux_eval C (queryLonelyNode hM u) (C₁, v) hC₁ x hsat1).2
        have hev2 := (treeLeavesAux_eval C₁ (queryLonelyNode hM v) (C₂, w) hC₂ x hsat2).2
        rw [eval_queryLonelyNode] at hev1 hev2
        exact ⟨hev1, hev2⟩
    · exact ih C₂ hrest2 u hu'

/-- Variables added by `dtQueryList` on `qs` lie in `qs`. -/
private theorem treeLeavesAux_dtQueryList_vars_subset {α β : Type*} [DecidableEq α]
    (f : (α → Bool) → β) (qs : List α) (acc : α → Bool) (A B : Conjunction α) (b : β)
    (h : (B, b) ∈ treeLeavesAux A (dtQueryList f qs acc)) :
    B.vars ⊆ A.vars ∪ qs.toFinset := by
  induction qs generalizing acc A with
  | nil =>
    rw [dtQueryList_nil, treeLeavesAux_leaf] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]; exact Finset.subset_union_left
  | cons q₀ qr ihq =>
    rw [dtQueryList_cons, treeLeavesAux_node] at h
    split_ifs at h
    · exact (ihq _ A h).trans (Finset.union_subset_union_right (by simp))
    · exact (ihq _ A h).trans (Finset.union_subset_union_right (by simp))
    · rcases List.mem_append.mp h with h0 | h1
      · refine (ihq _ _ h0).trans fun z hz => ?_
        rw [Conjunction.vars_extend] at hz
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
        tauto
      · refine (ihq _ _ h1).trans fun z hz => ?_
        rw [Conjunction.vars_extend] at hz
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
        tauto

/-- Every input `x` satisfying `C` reaches some leaf `(C', out) ∈ treeLeavesAux C T` with
`C'.Satisfies x`. -/
private theorem exists_mem_treeLeavesAux_satisfies {α β : Type*} [DecidableEq α]
    (C : Conjunction α) (T : DecisionTree α β) (x : α → Bool) (hx : C.Satisfies x) :
    ∃ p ∈ treeLeavesAux C T, p.1.Satisfies x := by
  induction T generalizing C with
  | leaf o => exact ⟨(C, o), by simp [treeLeavesAux_leaf], hx⟩
  | node q t₀ t₁ ih₀ ih₁ =>
    rw [treeLeavesAux_node]
    split_ifs with hq1 hq0
    · exact ih₁ C hx
    · exact ih₀ C hx
    · cases hxq : x q with
      | false =>
        have hq : q ∉ C.vars := by simp [Conjunction.mem_vars_iff, hq1, hq0]
        have hx' : (C.extend q false hq).Satisfies x := by
          refine ⟨fun i hi => hx.1 i (by simpa [Conjunction.pos_extend_false] using hi),
            fun j hj => ?_⟩
          simp only [Conjunction.neg_extend_false, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · exact hxq
          · exact hx.2 j hj'
        obtain ⟨p, hp, hps⟩ := ih₀ _ hx'
        exact ⟨p, List.mem_append_left _ hp, hps⟩
      | true =>
        have hq : q ∉ C.vars := by simp [Conjunction.mem_vars_iff, hq1, hq0]
        have hx' : (C.extend q true hq).Satisfies x := by
          refine ⟨fun i hi => ?_,
            fun j hj => hx.2 j (by simpa [Conjunction.neg_extend_true] using hj)⟩
          simp only [Conjunction.pos_extend_true, Finset.mem_insert] at hi
          rcases hi with rfl | hi'
          · exact hxq
          · exact hx.1 i hi'
        obtain ⟨p, hp, hps⟩ := ih₁ _ hx'
        exact ⟨p, List.mem_append_right _ hp, hps⟩

/-- Every node touched by a leaf `C'` of `lonelyCompleteList hM us` is either already in `C` or
one of the vertices `u, v` queried along `us` (at most `|us| * 2` nodes when
`lonelyNodesOf C.vars ⊆ us`). -/
private theorem lonelyCompleteList_touched_closed {M : ℕ} (hM : 0 < M)
    (us : List (Fin M)) (C C' : Conjunction (Fin (M * bitWidth M)))
    (hCsub : ∀ u ∈ lonelyNodesOf C.vars, u ∈ us)
    (hp : (C', ()) ∈ treeLeavesAux C (lonelyCompleteList hM us))
    (hnonwit : ¬ C'.Witnesses (lonelyRel M hM)) :
    (lonelyNodesOf C'.vars).card ≤ 2 * us.length ∧
    ∀ u ∈ lonelyNodesOf C'.vars, ∃ v ∈ lonelyNodesOf C'.vars,
      v ≠ u ∧
      ∀ x, C'.Satisfies x → decodeLonelyPtr hM x u = v ∧ decodeLonelyPtr hM x v = u := by
  classical
  -- First show `C'` is satisfiable (standard witness `x₀ i = decide (i ∈ C'.pos)`).
  let x₀ : Fin (M * bitWidth M) → Bool := fun i => decide (i ∈ C'.pos)
  have hx₀ : C'.Satisfies x₀ := by
    refine ⟨fun i hi => by simp [x₀, hi], fun j hj => ?_⟩
    have hnp : j ∉ C'.pos := Finset.disjoint_right.mp C'.disj hj
    simp [x₀, hnp]
  -- Track the exact set of nodes touched by `C'`: only `u` and `f(u)` for `u ∈ us`!
  have hnodes_sub : ∀ (ws : List (Fin M)) (D D' : Conjunction (Fin (M * bitWidth M))),
      (D', ()) ∈ treeLeavesAux D (lonelyCompleteList hM ws) →
      ∀ x, D'.Satisfies x →
      lonelyNodesOf D'.vars ⊆
        lonelyNodesOf D.vars ∪
          (ws.toFinset ∪ ws.toFinset.image (decodeLonelyPtr hM x)) := by
    intro ws
    induction ws with
    | nil =>
      intro D D' hmem _ _
      simp only [lonelyCompleteList, treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq,
        and_true] at hmem
      subst hmem; exact Finset.subset_union_left
    | cons u₀ rest ih =>
      intro D D' hmem x hsat
      unfold lonelyCompleteList at hmem
      obtain ⟨v, D₁, hD₁, hp1, hn1, hrest1⟩ := treeLeavesAux_dtSeq_subset D _ _ _ hmem
      obtain ⟨w, D₂, hD₂, hp2, hn2, hrest2⟩ := treeLeavesAux_dtSeq_subset D₁ _ _ _ hrest1
      have hsat1 : D₁.Satisfies x := ⟨fun i hi => hsat.1 i (hp1 hi), fun j hj => hsat.2 j (hn1 hj)⟩
      have hsat2 : D₂.Satisfies x := ⟨fun i hi => hsat.1 i (hp2 hi), fun j hj => hsat.2 j (hn2 hj)⟩
      have hv_eq : decodeLonelyPtr hM x u₀ = v := by
        have := (treeLeavesAux_eval D (queryLonelyNode hM u₀) (D₁, v) hD₁ x hsat1).2
        rwa [eval_queryLonelyNode] at this
      have hD₁_nodes : lonelyNodesOf D₁.vars ⊆ insert u₀ (lonelyNodesOf D.vars) := by
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hz
        have hsub := treeLeavesAux_dtQueryList_vars_subset _ _ _ D D₁ v hD₁ hidx
        rcases Finset.mem_union.mp hsub with hD | hq
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx, hD, rfl⟩)
        · rw [List.mem_toFinset, List.mem_map] at hq
          obtain ⟨b, _, rfl⟩ := hq
          simp
      have hD₂_nodes : lonelyNodesOf D₂.vars ⊆ insert v (lonelyNodesOf D₁.vars) := by
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hz
        have hsub := treeLeavesAux_dtQueryList_vars_subset _ _ _ D₁ D₂ w hD₂ hidx
        rcases Finset.mem_union.mp hsub with hD | hq
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx, hD, rfl⟩)
        · rw [List.mem_toFinset, List.mem_map] at hq
          obtain ⟨b, _, rfl⟩ := hq
          simp
      have hrec := ih D₂ D' hrest2 x hsat
      refine hrec.trans fun z hz => ?_
      simp only [List.toFinset_cons, Finset.image_insert, Finset.mem_union,
        Finset.mem_insert] at hz ⊢
      rcases hz with hD2 | hrest
      · rcases Finset.mem_insert.mp (hD₂_nodes hD2) with rfl | hD1
        · exact Or.inr (Or.inr (Or.inl hv_eq.symm))
        · rcases Finset.mem_insert.mp (hD₁_nodes hD1) with rfl | hD
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl hD
      · rcases hrest with h1 | h2
        · exact Or.inr (Or.inl (Or.inr h1))
        · exact Or.inr (Or.inr (Or.inr h2))
  have hsub_all := hnodes_sub us C C' hp x₀ hx₀
  have hsub_us : lonelyNodesOf C'.vars ⊆
      us.toFinset ∪ us.toFinset.image (decodeLonelyPtr hM x₀) := by
    refine hsub_all.trans fun z hz => ?_
    rcases Finset.mem_union.mp hz with hC | hrest
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (hCsub z hC))
    · exact hrest
  -- Every `u ∈ us` is properly matched on ALL extensions of `C'` (else `C'` witnesses `u`!)
  have hus_matched : ∀ u ∈ us,
      let v := decodeLonelyPtr hM x₀ u
      v ≠ u ∧ v ∈ lonelyNodesOf C'.vars ∧
      ∀ x, C'.Satisfies x → decodeLonelyPtr hM x u = v ∧ decodeLonelyPtr hM x v = u := by
    intro u hu
    obtain ⟨v, w, _, hv_vars, hfix⟩ := lonelyCompleteList_fixes_pair hM us C C' hp u hu
    have hv_eq : decodeLonelyPtr hM x₀ u = v := (hfix x₀ hx₀).1
    have hne : v ≠ u := by
      intro heq
      apply hnonwit
      refine ⟨u, fun x hsat hmat => ?_⟩
      have h1 := (hfix x hsat).1
      rw [heq] at h1; exact hmat.1 h1
    have hwu : w = u := by
      by_contra hne_w
      apply hnonwit
      refine ⟨u, fun x hsat hmat => ?_⟩
      obtain ⟨h1, h2⟩ := hfix x hsat
      have h3 := hmat.2; rw [h1, h2] at h3; exact hne_w h3
    subst hwu
    have hv_mem : v ∈ lonelyNodesOf C'.vars := by
      let b0 : Fin (bitWidth M) := ⟨0, one_le_bitWidth M⟩
      exact Finset.mem_image.mpr ⟨finProdFinEquiv (v, b0), hv_vars b0, by simp⟩
    simpa [hv_eq] using ⟨hne, hv_mem, hfix⟩
  refine ⟨?_, ?_⟩
  · calc (lonelyNodesOf C'.vars).card
        ≤ (us.toFinset ∪ us.toFinset.image (decodeLonelyPtr hM x₀)).card :=
          Finset.card_le_card hsub_us
      _ ≤ us.toFinset.card + (us.toFinset.image (decodeLonelyPtr hM x₀)).card :=
          Finset.card_union_le _ _
      _ ≤ us.toFinset.card + us.toFinset.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ us.length + us.length :=
        Nat.add_le_add (List.toFinset_card_le us) (List.toFinset_card_le us)
      _ = 2 * us.length := by ring
  · intro u hu
    rcases Finset.mem_union.mp (hsub_us hu) with hu1 | hu2
    · have hu_mem := List.mem_toFinset.mp hu1
      obtain ⟨hne, hv_mem, hfix⟩ := hus_matched u hu_mem
      exact ⟨decodeLonelyPtr hM x₀ u, hv_mem, hne, hfix⟩
    · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu2
      have hu₁_mem := List.mem_toFinset.mp hu₁
      obtain ⟨hne, _, hfix⟩ := hus_matched u₁ hu₁_mem
      have hu₁_vars : u₁ ∈ lonelyNodesOf C'.vars := by
        obtain ⟨_, _, hu1_v, _, _⟩ := lonelyCompleteList_fixes_pair hM us C C' hp u₁ hu₁_mem
        let b0 : Fin (bitWidth M) := ⟨0, one_le_bitWidth M⟩
        exact Finset.mem_image.mpr ⟨finProdFinEquiv (u₁, b0), hu1_v b0, by simp⟩
      exact ⟨u₁, hu₁_vars, hne.symm, fun x hsat => ⟨(hfix x hsat).2, (hfix x hsat).1⟩⟩

/-- Fresh-pairing adversary for `Lonely_{2m+1}`: given a closed fixed-point-free partial matching
`P` (`∀ u v, P u = some v → v ≠ u ∧ P v = some u`) of size `|dom P| + 2 * dHard + 3 ≤ 2*m + 1`,
no depth-`≤ dHard` decision tree finds a lonely node on all total extensions of `P`. -/
private theorem lonely_adversary {m dHard : ℕ} :
    ∀ (P : Fin (2 * m + 1) → Option (Fin (2 * m + 1))),
      (∀ u v, P u = some v → v ≠ u ∧ P v = some u) →
      (Finset.univ.filter fun u => (P u).isSome).card + 2 * dHard + 3 ≤ 2 * m + 1 →
      ∀ (T : DecisionTree (Fin ((2 * m + 1) * bitWidth (2 * m + 1))) (Fin (2 * m + 1))),
        T.depth ≤ dHard →
        ∃ g : Fin (2 * m + 1) → Fin (2 * m + 1),
          (∀ u v, P u = some v → g u = v) ∧
          lonelyMatched (by omega) (encodeMap g) (T.eval (encodeMap g)) := by
  classical
  let M := 2 * m + 1
  have hM : 0 < M := by omega
  have hdec : ∀ (g : Fin M → Fin M) (u : Fin M), decodeLonelyPtr hM (encodeMap g) u = g u := by
    intro g u
    rw [decodeLonelyPtr_apply]
    have hb : (fun b => encodeMap g (finProdFinEquiv (u, b))) = encodeFin (g u) := by
      funext b; simp [encodeMap_apply]
    rw [hb, decodeFin_encodeFin hM]
  induction dHard with
  | zero =>
    intro P hP hcard T hTd
    have hT0 : T.depth = 0 := Nat.eq_zero_of_le_zero hTd
    cases T with
    | leaf o =>
      let domP := Finset.univ.filter fun u : Fin M => (P u).isSome
      by_cases ho : o ∈ domP
      · obtain ⟨v, hov⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ho).2
        let g : Fin M → Fin M := fun u => (P u).getD u
        refine ⟨g, fun u w huw => by simp [g, huw], ?_⟩
        rw [DecisionTree.eval_leaf, lonelyMatched_iff, hdec, hdec]
        have h1 := hP o v hov
        simp [g, hov, h1.1, h1.2]
      · -- `o ∉ domP`; since `|domP| + 3 ≤ M`, pick a fresh `w ∉ insert o domP` and match `{o, w}`!
        have hlt : (insert o domP).card < (Finset.univ : Finset (Fin M)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := Finset.card_insert_le o domP
          dsimp only [domP, M] at this ⊢; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwo : w ≠ o := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
        have hw_dom : w ∉ domP := fun h => hw (Finset.mem_insert_of_mem h)
        let g : Fin M → Fin M := fun u =>
          if u = o then w else if u = w then o else (P u).getD u
        refine ⟨g, fun u z huz => ?_, ?_⟩
        · have hu_dom : u ∈ domP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [huz]⟩
          have huo : u ≠ o := fun h => ho (h ▸ hu_dom)
          have huw : u ≠ w := fun h => hw_dom (h ▸ hu_dom)
          simp [g, huo, huw, huz]
        · rw [DecisionTree.eval_leaf, lonelyMatched_iff, hdec, hdec]
          simp [g, hwo]
    | node _ _ _ => simp [DecisionTree.depth] at hT0
  | succ d ih =>
    intro P hP hcard T hTd
    cases T with
    | leaf o =>
      exact ih P hP (by omega) (.leaf o) (Nat.zero_le d)
    | node idx t₀ t₁ =>
      have hd0 : t₀.depth ≤ d := by simp [DecisionTree.depth] at hTd; omega
      have hd1 : t₁.depth ≤ d := by simp [DecisionTree.depth] at hTd; omega
      let u := (finProdFinEquiv.symm idx).1
      let b := (finProdFinEquiv.symm idx).2
      cases hu : P u with
      | some v =>
        by_cases hbit : encodeFin v b = true
        · obtain ⟨g, hgP, hgM⟩ := ih P hP (by omega) t₁ hd1
          refine ⟨g, hgP, ?_⟩
          have hidx : encodeMap g idx = true := by
            rw [encodeMap_apply]; change encodeFin (g u) b = true
            rw [hgP u v hu]; exact hbit
          simpa [DecisionTree.eval, hidx] using hgM
        · obtain ⟨g, hgP, hgM⟩ := ih P hP (by omega) t₀ hd0
          refine ⟨g, hgP, ?_⟩
          have hidx : encodeMap g idx = false := by
            rw [encodeMap_apply]; change encodeFin (g u) b = false
            rw [hgP u v hu]
            cases h : encodeFin v b <;> simp_all
          simpa [DecisionTree.eval, hidx] using hgM
      | none =>
        let domP := Finset.univ.filter fun z : Fin M => (P z).isSome
        have hu_not : u ∉ domP := by simp [domP, hu]
        have hlt : (insert u domP).card < (Finset.univ : Finset (Fin M)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := Finset.card_insert_le u domP
          dsimp only [domP, M] at this ⊢; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwu : w ≠ u := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
        have hw_not : w ∉ domP := fun h => hw (Finset.mem_insert_of_mem h)
        have hw_none : P w = none := by
          cases h : P w with | none => rfl | some z => exact False.elim (hw_not (by simp [domP, h]))
        let P' : Fin M → Option (Fin M) :=
          Function.update (Function.update P u (some w)) w (some u)
        have hP' : ∀ a c, P' a = some c → c ≠ a ∧ P' c = some a := by
          intro a c hac
          by_cases haw : a = w
          · subst haw; simp only [P', Function.update_self, Option.some.injEq] at hac; subst hac
            exact ⟨hwu.symm, by simp [P', Function.update_of_ne hwu.symm]⟩
          · rw [show P' a =
            Function.update P u (some w) a by simp [P', Function.update_of_ne haw]] at hac
            by_cases hau : a = u
            · subst hau; simp only [Function.update_self, Option.some.injEq] at hac; subst hac
              exact ⟨hwu, by simp [P']⟩
            · rw [Function.update_of_ne hau] at hac
              obtain ⟨hne, hback⟩ := hP a c hac
              have hcw : c ≠ w := fun h => by subst h; rw [hw_none] at hback; cases hback
              have hcu : c ≠ u := fun h => by subst h; rw [hu] at hback; cases hback
              exact ⟨hne, by simp [P', Function.update_of_ne hcw, Function.update_of_ne hcu, hback]⟩
        have hcard' : (Finset.univ.filter fun z : Fin M => (P' z).isSome).card + 2 * d + 3 ≤ M := by
          have hsub : (Finset.univ.filter fun z : Fin M => (P' z).isSome) ⊆
              insert w (insert u domP) := by
            intro z hz
            have hS := (Finset.mem_filter.mp hz).2
            by_cases hzw : z = w
            · exact Finset.mem_insert.mpr (Or.inl hzw)
            · by_cases hzu : z = u
              · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hzu))
              · simp only [P', Function.update_of_ne hzw, Function.update_of_ne hzu] at hS
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩))
          have hle := (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
          dsimp only [domP, M] at hle ⊢; omega
        have hP_of_P' : ∀ (g : Fin M → Fin M),
            (∀ a c, P' a = some c → g a = c) → ∀ a c, P a = some c → g a = c := by
          intro g hg a c hac
          have haw : a ≠ w := fun h => by subst h; rw [hw_none] at hac; cases hac
          have hau : a ≠ u := fun h => by subst h; rw [hu] at hac; cases hac
          exact hg a c (by simp [P', Function.update_of_ne haw, Function.update_of_ne hau, hac])
        by_cases hbit : encodeFin w b = true
        · obtain ⟨g, hgP', hgM⟩ := ih P' hP' hcard' t₁ hd1
          refine ⟨g, hP_of_P' g hgP', ?_⟩
          have hgu : g u = w := hgP' u w (by simp [P', Function.update_of_ne hwu.symm])
          have hidx : encodeMap g idx = true := by
            rw [encodeMap_apply]; change encodeFin (g u) b = true
            rw [hgu]; exact hbit
          simpa [DecisionTree.eval, hidx] using hgM
        · obtain ⟨g, hgP', hgM⟩ := ih P' hP' hcard' t₀ hd0
          refine ⟨g, hP_of_P' g hgP', ?_⟩
          have hgu : g u = w := hgP' u w (by simp [P', Function.update_of_ne hwu.symm])
          have hidx : encodeMap g idx = false := by
            rw [encodeMap_apply]; change encodeFin (g u) b = false
            rw [hgu]; cases h : encodeFin w b <;> simp_all
          simpa [DecisionTree.eval, hidx] using hgM

/-- `Lonely_{2m+1}` is `(d, 2 * d * bitWidth (2*m + 1), dHard, t)`-gluable whenever
`2 * t * d + 2 * dHard + 3 ≤ 2 * m + 1`. -/
theorem isGluable_lonelyRel (m d dHard t : ℕ) (hbound : 2 * t * d + 2 * dHard + 3 ≤ 2 * m + 1) :
    Nonempty (IsGluable (lonelyRel (2 * m + 1) (by omega)) d (2 * d * bitWidth (2 * m + 1))
      dHard t) := by
  classical
  let M := 2 * m + 1
  have hM : 0 < M := by omega
  refine ⟨⟨fun C _ => lonelyCompleteList hM ((lonelyNodesOf C.vars).sort (· ≤ ·)), ?_, ?_⟩⟩
  · intro C hC
    refine (depth_lonelyCompleteList hM _).trans ?_
    rw [Finset.length_sort]
    have hcard : (lonelyNodesOf C.vars).card ≤ d :=
      Finset.card_image_le.trans (C.card_vars.symm ▸ hC)
    calc (lonelyNodesOf C.vars).card * (2 * bitWidth M)
        ≤ d * (2 * bitWidth M) := Nat.mul_le_mul_right _ hcard
      _ = 2 * d * bitWidth M := by ring
  · intro Cs hdeg C's hcomp hnonwit hcons
    let Cmerge := Conjunction.mergeFinset (Finset.univ.image C's) hcons
    -- Build the joint closed partial matching `P` on `⋃_i lonelyNodesOf (C's i).vars`!
    let xM : Fin (M * bitWidth M) → Bool := fun j => decide (j ∈ Cmerge.pos)
    have hxM : Cmerge.Satisfies xM := by
      refine ⟨fun i hi => by simp [xM, hi], fun j hj => ?_⟩
      have hnp : j ∉ Cmerge.pos := Finset.disjoint_right.mp Cmerge.disj hj
      simp [xM, hnp]
    have hxM_i : ∀ i : Fin t, (C's i).Satisfies xM := fun i =>
      ⟨fun a ha => hxM.1 a (by
          dsimp only [Cmerge]; rw [Conjunction.pos_mergeFinset]
          exact Finset.mem_biUnion.mpr ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ha⟩),
       fun b hb => hxM.2 b (by
          dsimp only [Cmerge]; rw [Conjunction.neg_mergeFinset]
          exact Finset.mem_biUnion.mpr ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hb⟩)⟩
    have hclosed_i : ∀ i : Fin t,
        (lonelyNodesOf (C's i).vars).card ≤ 2 * d ∧
        ∀ u ∈ lonelyNodesOf (C's i).vars, ∃ v ∈ lonelyNodesOf (C's i).vars,
          v ≠ u ∧ ∀ x, (C's i).Satisfies x →
            decodeLonelyPtr hM x u = v ∧ decodeLonelyPtr hM x v = u := by
      intro i
      have hsub : ∀ u ∈ lonelyNodesOf (Cs i).vars,
          u ∈ (lonelyNodesOf (Cs i).vars).sort (· ≤ ·) := fun u hu =>
        (Finset.mem_sort (r := (· ≤ ·))).mpr hu
      obtain ⟨hcard, hpair⟩ := lonelyCompleteList_touched_closed hM _ (Cs i) (C's i) hsub
        (hcomp i) (hnonwit i)
      refine ⟨hcard.trans ?_, hpair⟩
      rw [Finset.length_sort]
      have h1 : (lonelyNodesOf (Cs i).vars).card ≤ d :=
        Finset.card_image_le.trans ((Cs i).card_vars.symm ▸ hdeg i)
      omega
    let V : Finset (Fin M) := Finset.univ.biUnion fun i : Fin t => lonelyNodesOf (C's i).vars
    have hV_card : V.card ≤ 2 * t * d := by
      calc V.card ≤ ∑ i : Fin t, (lonelyNodesOf (C's i).vars).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin t, 2 * d := Finset.sum_le_sum fun i _ => (hclosed_i i).1
        _ = t * (2 * d) := by simp
        _ = 2 * t * d := by ring
    let P : Fin M → Option (Fin M) := fun u =>
      if u ∈ V then some (decodeLonelyPtr hM xM u) else none
    have hP_valid : ∀ u v, P u = some v → v ≠ u ∧ P v = some u := by
      intro u v huv
      dsimp only [P] at huv
      by_cases huV : u ∈ V
      · simp only [huV, ↓reduceIte, Option.some.injEq] at huv
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huV
        obtain ⟨v', hv'i, hne, hfix⟩ := (hclosed_i i).2 u hui
        obtain ⟨h1, h2⟩ := hfix xM (hxM_i i)
        have hveq : v = v' := huv.symm.trans h1
        subst hveq
        have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv'i⟩
        exact ⟨hne, by simp [P, hvV, h2]⟩
      · simp only [huV, ↓reduceIte] at huv; cases huv
    have hP_card : (Finset.univ.filter fun u => (P u).isSome).card + 2 * dHard + 3 ≤ M := by
      have hdom : (Finset.univ.filter fun u => (P u).isSome) = V := by
        ext u; simp [P]
      rw [hdom]; omega
    -- Now prove `QueryComplexityGt (restrictRel (lonelyRel M hM) Cmerge.toPartialAssignment)
    -- dHard`!
    intro T hTd hTsol
    let T' := T.restrict Cmerge.toPartialAssignment
    have hT'd : T'.depth ≤ dHard := (DecisionTree.depth_restrict_le _ _).trans hTd
    obtain ⟨g, hgP, hgM⟩ := lonely_adversary P hP_valid hP_card T' hT'd
    let xFinal : Fin (M * bitWidth M) → Bool := Cmerge.toPartialAssignment.fill (encodeMap g)
    have hsat_final : Cmerge.Satisfies xFinal :=
      (Cmerge.satisfies_iff_agrees xFinal).mpr (PartialAssignment.agrees_fill _ _)
    have hsat_final_i : ∀ i : Fin t, (C's i).Satisfies xFinal := fun i =>
      ⟨fun a ha => hsat_final.1 a (by
          dsimp only [Cmerge]; rw [Conjunction.pos_mergeFinset]
          exact Finset.mem_biUnion.mpr ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ha⟩),
       fun b hb => hsat_final.2 b (by
          dsimp only [Cmerge]; rw [Conjunction.neg_mergeFinset]
          exact Finset.mem_biUnion.mpr ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hb⟩)⟩
    have hdec_final : ∀ u : Fin M, decodeLonelyPtr hM xFinal u = g u := by
      intro u
      by_cases huV : u ∈ V
      · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huV
        obtain ⟨v', _, _, hfix⟩ := (hclosed_i i).2 u hui
        have h1 := (hfix xFinal (hsat_final_i i)).1
        have h2 := (hfix xM (hxM_i i)).1
        have h3 := hgP u (decodeLonelyPtr hM xM u) (by simp [P, huV])
        rw [h1, ← h2, h3]
      · have hbits : ∀ b : Fin (bitWidth M),
            xFinal (finProdFinEquiv (u, b)) = encodeMap g (finProdFinEquiv (u, b)) := by
          intro b
          let idx := finProdFinEquiv (u, b)
          have hnot_vars : idx ∉ Cmerge.vars := by
            intro hmem
            apply huV
            rcases Finset.mem_union.mp hmem with hp | hn
            · obtain ⟨C', hC', hi⟩ := Finset.mem_biUnion.mp hp
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_image.mpr ⟨idx, Finset.mem_union_left _ hi, by simp [idx]⟩⟩
            · obtain ⟨C', hC', hi⟩ := Finset.mem_biUnion.mp hn
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_image.mpr ⟨idx, Finset.mem_union_right _ hi, by simp [idx]⟩⟩
          have hnp : idx ∉ Cmerge.pos := fun h => hnot_vars (Finset.mem_union_left _ h)
          have hnn : idx ∉ Cmerge.neg := fun h => hnot_vars (Finset.mem_union_right _ h)
          simp [xFinal, Conjunction.toPartialAssignment_apply, idx, hnp, hnn]
        have hdec_g : decodeLonelyPtr hM (encodeMap g) u = g u := by
          rw [decodeLonelyPtr_apply]
          have hb : (fun b => encodeMap g (finProdFinEquiv (u, b))) = encodeFin (g u) := by
            funext b; simp [encodeMap_apply]
          rw [hb, decodeFin_encodeFin hM]
        rw [← hdec_g, decodeLonelyPtr_apply, decodeLonelyPtr_apply]
        congr 1; exact funext hbits
    have hfill_idem : Cmerge.toPartialAssignment.fill xFinal = xFinal := by
      funext idx
      simp only [xFinal, PartialAssignment.fill]
      cases Cmerge.toPartialAssignment idx <;> rfl
    have hT_eq : T'.eval (encodeMap g) = T.eval xFinal := by
      simp only [T', DecisionTree.eval_restrict, xFinal]
    have hsol := hTsol xFinal
    rw [restrictRel_iff, hfill_idem] at hsol
    apply hsol
    rw [lonelyMatched_iff] at hgM ⊢
    rw [hT_eq] at hgM
    have hdec_g : ∀ u : Fin M, decodeLonelyPtr hM (encodeMap g) u = g u := by
      intro u
      rw [decodeLonelyPtr_apply]
      have hb : (fun b => encodeMap g (finProdFinEquiv (u, b))) = encodeFin (g u) := by
        funext b; simp [encodeMap_apply]
      rw [hb, decodeFin_encodeFin hM]
    rw [hdec_g, hdec_g] at hgM
    rw [hdec_final, hdec_final]
    exact hgM

/-- `Lonely` is `(poly(log n), poly(log n))`-gluable. -/
theorem isPolyLogGluable_lonelyFamily : IsPolyLogGluable lonelyFamily := by
  intro A a B b
  -- Choose completion-depth polynomial `2 * (A * L^a + A) * bitWidth M ≤ (2*A) * L^(a+1) + (2*A)`!
  -- And threshold `n₀` large enough that `2 * t * d + 2 * d + 3 ≤ 2 * 2^n + 1` for all `n ≥ n₀`!
  let K := 4 * A + 1
  have hlog_le : ∀ n : ℕ, logSize (lonelyFamily.inputLen n) ≤ 2 * n + 8 := by
    intro n
    rw [lonelyFamily_inputLen]
    set M := 2 * 2 ^ n + 1
    have hM_le : M ≤ 2 ^ (n + 2) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      omega
    have hbw : bitWidth M ≤ n + 2 := by
      rw [bitWidth_eq_max]
      have : Nat.clog 2 M ≤ n + 2 :=
        (Nat.clog_mono_right 2 hM_le).trans (by rw [Nat.clog_pow 2 _ (by omega)])
      omega
    have hmul : M * bitWidth M ≤ 2 ^ (2 * n + 5) := by
      have hbw_pow : n + 2 ≤ 2 ^ (n + 3) := by
        have := Nat.lt_two_pow_self (n := n + 2)
        have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [pow_succ']
        omega
      calc M * bitWidth M ≤ 2 ^ (n + 2) * (n + 2) := Nat.mul_le_mul hM_le hbw
        _ ≤ 2 ^ (n + 2) * 2 ^ (n + 3) := Nat.mul_le_mul_left _ hbw_pow
        _ = 2 ^ (2 * n + 5) := by rw [← pow_add]; congr 1; omega
    exact (logSize_mono hmul).trans ((logSize_two_pow_le _).trans (by omega))
  -- Find `n₀ ≥ 1` such that `∀ n ≥ n₀, 2 * (B * L^b + B + 1) * (A * L^a + A) + 3 ≤ 2 * 2^n + 1`!
  let deg := a + b + 1
  let Pcoef := 2 * (2 * B + 2) * (2 * A + 2) * 10 ^ deg + 10
  obtain ⟨n₀, _, hn₀⟩ := exists_poly_lt_two_pow_for_all Pcoef deg 1
  refine ⟨K, a + 1, max n₀ 1, fun n hn => ?_⟩
  set L := logSize (lonelyFamily.inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  have hn1 : 1 ≤ n := le_trans (le_max_right n₀ 1) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left n₀ 1) hn
  set M := 2 * 2 ^ n + 1
  have hbw_le : bitWidth M ≤ L := by
    have h1 : M ≤ lonelyFamily.inputLen n := Nat.le_mul_of_pos_right M (one_le_bitWidth M)
    have h2 : Nat.clog 2 M ≤ L := Nat.clog_mono_right 2 (by omega)
    rw [bitWidth_eq_max]; omega
  have hL_le_10n : L ≤ 10 * n := by have := hlog_le n; omega
  have hbound : 2 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) + 3 ≤ M := by
    have hB1 : B * L ^ b + B + 1 ≤ (2 * B + 1) * L ^ b := by
      have : 1 ≤ L ^ b := one_le_pow₀ hL1; nlinarith
    have hA1 : A * L ^ a + A ≤ (2 * A) * L ^ a := by
      have : 1 ≤ L ^ a := one_le_pow₀ hL1; nlinarith
    have hprod : 2 * (B * L ^ b + B + 1) * (A * L ^ a + A) ≤
        2 * (2 * B + 2) * (2 * A + 2) * L ^ (a + b) := by
      calc 2 * (B * L ^ b + B + 1) * (A * L ^ a + A)
          ≤ 2 * ((2 * B + 1) * L ^ b) * ((2 * A) * L ^ a) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB1) hA1
        _ = (2 * (2 * B + 1) * (2 * A)) * (L ^ a * L ^ b) := by ring
        _ = (2 * (2 * B + 1) * (2 * A)) * L ^ (a + b) := by rw [← pow_add]
        _ ≤ (2 * (2 * B + 2) * (2 * A + 2)) * L ^ (a + b) :=
            Nat.mul_le_mul_right _ (by nlinarith)
    have hLdeg : L ^ (a + b) ≤ 10 ^ deg * n ^ deg := by
      have h1 : L ^ (a + b) ≤ L ^ deg := Nat.pow_le_pow_right hL1 (by dsimp [deg]; omega)
      calc L ^ (a + b) ≤ L ^ deg := h1
        _ ≤ (10 * n) ^ deg := Nat.pow_le_pow_left hL_le_10n deg
        _ = 10 ^ deg * n ^ deg := Nat.mul_pow 10 n deg
    have hlt := hn₀ n hn0
    have hn_pow : 1 ≤ n ^ deg := Nat.one_le_pow _ _ hn1
    have hstep : 2 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) + 3 ≤
        Pcoef * n ^ deg := by
      have hLHS : 2 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) =
          2 * (B * L ^ b + B + 1) * (A * L ^ a + A) := by ring
      have h2 : 2 * (2 * B + 2) * (2 * A + 2) * L ^ (a + b) ≤
          2 * (2 * B + 2) * (2 * A + 2) * (10 ^ deg * n ^ deg) :=
        Nat.mul_le_mul_left _ hLdeg
      dsimp only [Pcoef]
      nlinarith
    dsimp only [M]; omega
  obtain ⟨G⟩ := isGluable_lonelyRel (2 ^ n) (A * L ^ a + A) (A * L ^ a + A) (B * L ^ b + B) hbound
  have hdComp_le : 2 * (A * L ^ a + A) * bitWidth M ≤ K * L ^ (a + 1) + K := by
    have hLa : L ^ a * L = L ^ (a + 1) := (pow_succ L a).symm
    have hL1p : L ≤ L ^ (a + 1) := le_self_pow₀ hL1 (by omega)
    calc 2 * (A * L ^ a + A) * bitWidth M
        ≤ 2 * (A * L ^ a + A) * L := Nat.mul_le_mul_left _ hbw_le
      _ = 2 * A * (L ^ a * L) + 2 * A * L := by ring
      _ = 2 * A * L ^ (a + 1) + 2 * A * L := by rw [hLa]
      _ ≤ 2 * A * L ^ (a + 1) + 2 * A * L ^ (a + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hL1p) _
      _ = 4 * A * L ^ (a + 1) := by ring
      _ ≤ K * L ^ (a + 1) + K := by dsimp only [K]; nlinarith
  exact ⟨{ complete := G.complete
           depth_le := fun C hC => (G.depth_le C hC).trans hdComp_le
           hard := G.hard }⟩

/-- `Lonely ∉ PAP^{dt}`: immediate from `isPolyLogGluable_lonelyFamily`,
`lonelyFamily_not_mem_PPADSdt`, and Theorem `thm:gluable-implies-pap`. -/
theorem lonelyFamily_not_mem_PAPdt : lonelyFamily ∉ PAPdt :=
  not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt
    lonelyFamily isPolyLogGluable_lonelyFamily lonelyFamily_not_mem_PPADSdt

/-- `Leaf ∉ PAP^{dt}`: since `Lonely ∈ PPA^{dt}` (`Lonely ≤ Leaf`) and `PAP^{dt}` is closed
downward under `PolyLogRed`. -/
theorem leafFamily_not_mem_PAPdt : leafFamily ∉ PAPdt :=
  fun hred => lonelyFamily_not_mem_PAPdt (polyLogRed_trans lonelyFamily_mem_PPAdt hred)

/-- **Corollary (`main.tex:1515`)**: `PPA^{dt} ⊈ PAP^{dt}`. -/
theorem not_PPAdt_subset_PAPdt : ¬ (PPAdt ⊆ PAPdt) :=
  fun hsub => leafFamily_not_mem_PAPdt (hsub (polyLogRed_refl leafFamily))

/-! ### Disproof of the 1-Hop Completion for `Leaf_N` (`main.tex:1488–1500`) -/

/-- Query both neighbor pointers of node `u` in `Leaf_N`. -/
private def queryLeafNode {N : ℕ} (hN : 0 < N) (u : Fin N) :
    DecisionTree (Fin (N * (2 * bitWidth N))) (Fin N × Fin N) :=
  dtQueryList
    (fun a => (decodeLeafPtr0 hN a u, decodeLeafPtr1 hN a u))
    (((List.finRange (bitWidth N)).map fun b =>
        finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) ++
     ((List.finRange (bitWidth N)).map fun b =>
        finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))))
    (fun _ => false)

/-- Explicit 1-hop completion tree described in `main.tex:1494`: for each node `u` queried by `C`,
query `N(u)` and then query `N(v)` for each declared neighbor `v ∈ N(u)`. -/
def leafOneHopComplete {N : ℕ} (hN : 0 < N)
    (C : Conjunction (Fin (N * (2 * bitWidth N)))) :
    DecisionTree (Fin (N * (2 * bitWidth N))) Unit :=
  let nodes := (C.vars.image fun idx => (finProdFinEquiv.symm idx).1).sort (· ≤ ·)
  nodes.foldr (fun u acc =>
    dtSeq (queryLeafNode hN u) fun p =>
      dtSeq (queryLeafNode hN p.1) fun _ =>
        dtSeq (queryLeafNode hN p.2) fun _ => acc) (.leaf ())

/-- Conjunction fixing both pointers of node `u` in `Leaf_N` to `(p0, p1)`. -/
private def leafFixNode {N : ℕ} (u p0 p1 : Fin N) :
    Conjunction (Fin (N * (2 * bitWidth N))) :=
  let bitOf (side : Fin 2) (b : Fin (bitWidth N)) : Fin (N * (2 * bitWidth N)) :=
    finProdFinEquiv (u, finProdFinEquiv (side, b))
  let allIdx : Finset (Fin (N * (2 * bitWidth N))) :=
    (Finset.univ.image fun b => bitOf 0 b) ∪ (Finset.univ.image fun b => bitOf 1 b)
  let valOf (idx : Fin (N * (2 * bitWidth N))) : Bool :=
    let p2 := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
    if p2.1.val = 0 then encodeFin p0 p2.2 else encodeFin p1 p2.2
  ⟨allIdx.filter fun idx => valOf idx = true,
   allIdx.filter fun idx => valOf idx = false,
   Finset.disjoint_left.mpr fun idx h1 h2 => by
     have e1 := (Finset.mem_filter.mp h1).2
     have e2 := (Finset.mem_filter.mp h2).2
     rw [e1] at e2; cases e2⟩

private theorem leafFixNode_satisfies_iff {N : ℕ} (u p0 p1 : Fin N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) :
    (leafFixNode u p0 p1).Satisfies x ↔
      (∀ b : Fin (bitWidth N),
        x (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) = encodeFin p0 b) ∧
      (∀ b : Fin (bitWidth N),
        x (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) = encodeFin p1 b) := by
  constructor
  · intro ⟨hp, hn⟩
    constructor <;> intro b
    · let idx := finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))
      have hmem : idx ∈ (Finset.univ.image fun b' =>
          finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b'))) ∪
          (Finset.univ.image fun b' =>
          finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b'))) :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      cases hb : encodeFin p0 b
      · exact hn idx (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
      · exact hp idx (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
    · let idx := finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))
      have hmem : idx ∈ (Finset.univ.image fun b' =>
          finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b'))) ∪
          (Finset.univ.image fun b' =>
          finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b'))) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      cases hb : encodeFin p1 b
      · exact hn idx (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
      · exact hp idx (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
  · rintro ⟨h0, h1⟩
    refine ⟨fun idx hidx => ?_, fun idx hidx => ?_⟩
    · obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp hidx
      rcases Finset.mem_union.mp hmem with hL | hR
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte] at hval
        rw [h0 b, hval]
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
        simp only [Equiv.symm_apply_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hval
        rw [h1 b, hval]
    · obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp hidx
      rcases Finset.mem_union.mp hmem with hL | hR
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte] at hval
        rw [h0 b, hval]
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
        simp only [Equiv.symm_apply_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hval
        rw [h1 b, hval]

/-- **Public Disproof of the 1-Hop `Leaf_N` Completion (`main.tex:1494`)**:
for every `N ≥ 5`, there exist two conjunctions `C₁, C₂` of degree `2 * bitWidth N` and two
completions `C'₁, C'₂` produced by `leafOneHopComplete` such that:
1. `C'₁` and `C'₂` are each non-witnessing for `Leaf_N`,
2. `C'₁` and `C'₂` are consistent,
3. yet their merge `C'₁ ∧ C'₂` **witnesses** vertex `1` as a proper leaf (`DT = 0`)! -/
theorem leafOneHopComplete_not_gluable (N : ℕ) (hN5 : 5 ≤ N) :
    let hN : 0 < N := by omega
    ∃ (C₁ C₂ C'₁ C'₂ : Conjunction (Fin (N * (2 * bitWidth N)))),
      C₁.deg ≤ 2 * bitWidth N ∧ C₂.deg ≤ 2 * bitWidth N ∧
      (C'₁, ()) ∈ treeLeavesAux C₁ (leafOneHopComplete hN C₁) ∧
      (C'₂, ()) ∈ treeLeavesAux C₂ (leafOneHopComplete hN C₂) ∧
      ¬ C'₁.Witnesses (leafRel N hN) ∧ ¬ C'₂.Witnesses (leafRel N hN) ∧
      ∃ hcons : C'₁.Consistent C'₂, (C'₁.merge C'₂ hcons).Witnesses (leafRel N hN) := by
  intro hN
  classical
  let v0 : Fin N := ⟨0, by omega⟩
  let v1 : Fin N := ⟨1, by omega⟩
  let v2 : Fin N := ⟨2, by omega⟩
  let v3 : Fin N := ⟨3, by omega⟩
  let v4 : Fin N := ⟨4, by omega⟩
  let C₁ := leafFixNode v0 v1 v1
  let C₂ := leafFixNode v2 v2 v2
  -- Graph `x₁`: path `0 — 1 — 2 — 3` (unique proper leaf `3`);
  -- Graph `x₁'`: path `0 — 1 — 2 — 4` (unique proper leaf `4`);
  -- Graph `x₂`: path `0 — 3` with `2` isolated (unique proper leaf `3`);
  -- Graph `x₂'`: path `0 — 4` with `2` isolated (unique proper leaf `4`);
  -- Graph `xMerge`: `0 — 1` (with `p(1)=(0,2)`), `2` isolated (`p(2)=(2,2)`), so `1` is a leaf!
  let mkGraph (p : Fin N → Fin N × Fin N) : Fin (N * (2 * bitWidth N)) → Bool := fun idx =>
    let p1 := finProdFinEquiv.symm idx
    let p2 := finProdFinEquiv.symm p1.2
    if p2.1.val = 0 then encodeFin (p p1.1).1 p2.2 else encodeFin (p p1.1).2 p2.2
  have hmk_bit0 : ∀ p u b,
      mkGraph p (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) = encodeFin (p u).1 b :=
    fun p u b => by simp only [mkGraph, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
  have hmk_bit1 : ∀ p u b,
      mkGraph p (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) = encodeFin (p u).2 b :=
    fun p u b => by
      simp only [mkGraph, Equiv.symm_apply_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  have hmk_p0 : ∀ p u, decodeLeafPtr0 hN (mkGraph p) u = (p u).1 := fun p u => by
    rw [decodeLeafPtr0_apply]; simp only [hmk_bit0]; exact decodeFin_encodeFin hN (p u).1
  have hmk_p1 : ∀ p u, decodeLeafPtr1 hN (mkGraph p) u = (p u).2 := fun p u => by
    rw [decodeLeafPtr1_apply]; simp only [hmk_bit1]; exact decodeFin_encodeFin hN (p u).2
  let g1 : Fin N → Fin N × Fin N := fun u =>
    if u = v0 then (v1, v1)
    else if u = v1 then (v0, v2)
    else if u = v2 then (v1, v3)
    else if u = v3 then (v2, v3)
    else (u, u)
  let g1' : Fin N → Fin N × Fin N := fun u =>
    if u = v0 then (v1, v1)
    else if u = v1 then (v0, v2)
    else if u = v2 then (v1, v4)
    else if u = v4 then (v2, v4)
    else (u, u)
  let g2 : Fin N → Fin N × Fin N := fun u =>
    if u = v0 then (v3, v3)
    else if u = v3 then (v0, v3)
    else (u, u)
  let g2' : Fin N → Fin N × Fin N := fun u =>
    if u = v0 then (v4, v4)
    else if u = v4 then (v0, v4)
    else (u, u)
  -- Take the unique leaves `C'₁` (at `mkGraph g1`) and `C'₂` (at `mkGraph g2`)!
  have hsatC1 : C₁.Satisfies (mkGraph g1) := by
    rw [leafFixNode_satisfies_iff]
    exact ⟨fun b => by rw [hmk_bit0]; simp [g1], fun b => by rw [hmk_bit1]; simp [g1]⟩
  have hsatC2 : C₂.Satisfies (mkGraph g2) := by
    rw [leafFixNode_satisfies_iff]
    have h20 : v2 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v2, v0] at this
    have h23 : v2 ≠ v3 := by intro h; have := congrArg Fin.val h; simp [v2, v3] at this
    exact ⟨fun b => by rw [hmk_bit0]; simp [g2, h20, h23],
           fun b => by rw [hmk_bit1]; simp [g2, h20, h23]⟩
  obtain ⟨⟨C'₁, ⟨⟩⟩, hC'₁_mem, hC'₁_sat⟩ :=
    exists_mem_treeLeavesAux_satisfies C₁ (leafOneHopComplete hN C₁) (mkGraph g1) hsatC1
  obtain ⟨⟨C'₂, ⟨⟩⟩, hC'₂_mem, hC'₂_sat⟩ :=
    exists_mem_treeLeavesAux_satisfies C₂ (leafOneHopComplete hN C₂) (mkGraph g2) hsatC2
  -- Characterize variables of `C'₁` (only nodes `v0` and `v1`!) and `C'₂` (only node `v2`!)!
  have hfix_deg : ∀ u p0 p1 : Fin N, (leafFixNode u p0 p1).deg ≤ 2 * bitWidth N := by
    intro u p0 p1
    rw [← Conjunction.card_vars]
    have hsub : (leafFixNode u p0 p1).vars ⊆
        (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) ∪
        (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) := by
      intro idx hidx
      rcases Finset.mem_union.mp hidx with h | h <;> exact (Finset.mem_filter.mp h).1
    calc (leafFixNode u p0 p1).vars.card
        ≤ ((Finset.univ.image fun b : Fin (bitWidth N) =>
              finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) ∪
            (Finset.univ.image fun b : Fin (bitWidth N) =>
              finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.image fun b : Fin (bitWidth N) =>
              finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))).card +
            (Finset.univ.image fun b : Fin (bitWidth N) =>
              finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))).card :=
            Finset.card_union_le _ _
      _ ≤ bitWidth N + bitWidth N := Nat.add_le_add
            (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * bitWidth N := by ring
  have hfix_nodes : ∀ u p0 p1 : Fin N,
      ((leafFixNode u p0 p1).vars.image fun idx => (finProdFinEquiv.symm idx).1) = {u} := by
    intro u p0 p1
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      have hmem : idx ∈ (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) ∪
          (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) := by
        rcases Finset.mem_union.mp hidx with h | h <;> exact (Finset.mem_filter.mp h).1
      rcases Finset.mem_union.mp hmem with hL | hR
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL; simp
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR; simp
    · intro hz; rw [hz]
      let b0 : Fin (bitWidth N) := ⟨0, one_le_bitWidth N⟩
      let idx := finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b0))
      refine ⟨idx, ?_, by simp [idx]⟩
      have hmem : idx ∈ (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) ∪
          (Finset.univ.image fun b : Fin (bitWidth N) =>
          finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b0))
      cases hb : encodeFin p0 b0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, by simp [idx, hb]⟩)
  -- Helper: `dtQueryList` on `queryLeafNode hN u` ONLY adds variables of node `u`!
  have hql_vars : ∀ (u : Fin N) (A B : Conjunction (Fin (N * (2 * bitWidth N))))
    (p : Fin N × Fin N),
      (B, p) ∈ treeLeavesAux A (queryLeafNode hN u) →
      (∀ idx ∈ B.vars, idx ∈ A.vars ∨ (finProdFinEquiv.symm idx).1 = u) ∧
      (∀ b : Fin (bitWidth N),
        finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)) ∈ B.vars ∧
        finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)) ∈ B.vars) ∧
      (∀ x, B.Satisfies x → decodeLeafPtr0 hN x u = p.1 ∧ decodeLeafPtr1 hN x u = p.2) := by
    intro u A B p hmem
    refine ⟨fun idx hidx => ?_, fun b => ?_, fun x hsat => ?_⟩
    · have hsub := treeLeavesAux_dtQueryList_vars_subset _ _ _ A B p hmem hidx
      rcases Finset.mem_union.mp hsub with hA | hq
      · exact Or.inl hA
      · rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map] at hq
        rcases hq with ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ <;> exact Or.inr (by simp)
    · have hm0 : finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)) ∈
          (((List.finRange (bitWidth N)).map fun b' =>
              finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b'))) ++
           ((List.finRange (bitWidth N)).map fun b' =>
              finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b')))) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
      have hm1 : finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)) ∈
          (((List.finRange (bitWidth N)).map fun b' =>
              finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b'))) ++
           ((List.finRange (bitWidth N)).map fun b' =>
              finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b')))) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
      exact ⟨treeLeavesAux_dtQueryList_vars _ _ _ A (B, p) hmem _ hm0,
             treeLeavesAux_dtQueryList_vars _ _ _ A (B, p) hmem _ hm1⟩
    · have hev := (treeLeavesAux_eval A (queryLeafNode hN u) (B, p) hmem x hsat).2
      unfold queryLeafNode at hev
      rw [eval_dtQueryList] at hev
      let qs : List (Fin (N * (2 * bitWidth N))) :=
        ((List.finRange (bitWidth N)).map fun b' =>
            finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b'))) ++
        ((List.finRange (bitWidth N)).map fun b' =>
            finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b')))
      have h0 : decodeLeafPtr0 hN (fun j => if j ∈ qs then x j else false) u =
        decodeLeafPtr0 hN x u := by
        rw [decodeLeafPtr0_apply, decodeLeafPtr0_apply]; congr 1; funext b
        have hm : finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)) ∈ qs :=
          List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
        simp [hm]
      have h1 : decodeLeafPtr1 hN (fun j => if j ∈ qs then x j else false) u =
        decodeLeafPtr1 hN x u := by
        rw [decodeLeafPtr1_apply, decodeLeafPtr1_apply]; congr 1; funext b
        have hm : finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)) ∈ qs :=
          List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
        simp [hm]
      change (decodeLeafPtr0 hN (fun j => if j ∈ qs then x j else false) u,
              decodeLeafPtr1 hN (fun j => if j ∈ qs then x j else false) u) = p at hev
      rw [h0, h1] at hev
      exact Prod.mk.inj hev
  -- Unpack `C'₁`: `leafOneHopComplete hN C₁` queries ONLY node `v0` (gets `(v1, v1)`) then `v1`!
  have hC1_info : (∀ idx ∈ C'₁.vars, (finProdFinEquiv.symm idx).1 = v0 ∨
      (finProdFinEquiv.symm idx).1 = v1) ∧
      (∀ x, C'₁.Satisfies x →
        decodeLeafPtr0 hN x v0 = v1 ∧ decodeLeafPtr1 hN x v0 = v1 ∧
        decodeLeafPtr0 hN x v1 = v0 ∧ decodeLeafPtr1 hN x v1 = v2) := by
    have hsort : (C₁.vars.image fun idx => (finProdFinEquiv.symm idx).1).sort (· ≤ ·) = [v0] := by
      rw [hfix_nodes]; simp
    have hmem := hC'₁_mem
    unfold leafOneHopComplete at hmem
    rw [hsort] at hmem
    simp only [List.foldr_cons, List.foldr_nil] at hmem
    obtain ⟨p0, D₁, hD₁, hp1, hn1, hr1⟩ := treeLeavesAux_dtSeq_subset C₁ _ _ _ hmem
    obtain ⟨p1, D₂, hD₂, hp2, hn2, hr2⟩ := treeLeavesAux_dtSeq_subset D₁ _ _ _ hr1
    obtain ⟨p2, D₃, hD₃, hp3, hn3, hr3⟩ := treeLeavesAux_dtSeq_subset D₂ _ _ _ hr2
    simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq, and_true] at hr3
    subst hr3
    have hsatD1 : D₁.Satisfies (mkGraph g1) :=
      ⟨fun i hi => hC'₁_sat.1 i (hp1 hi), fun j hj => hC'₁_sat.2 j (hn1 hj)⟩
    have hsatD2 : D₂.Satisfies (mkGraph g1) :=
      ⟨fun i hi => hC'₁_sat.1 i (hp2 hi), fun j hj => hC'₁_sat.2 j (hn2 hj)⟩
    obtain ⟨hvD1, _, hfixD1⟩ := hql_vars v0 C₁ D₁ p0 hD₁
    have hp0_eq : p0 = (v1, v1) := by
      obtain ⟨e1, e2⟩ := hfixD1 (mkGraph g1) hsatD1
      rw [hmk_p0] at e1; rw [hmk_p1] at e2
      exact Prod.ext (by simpa [g1] using e1.symm) (by simpa [g1] using e2.symm)
    subst hp0_eq
    obtain ⟨hvD2, _, hfixD2⟩ := hql_vars v1 D₁ D₂ p1 hD₂
    have hp1_eq : p1 = (v0, v2) := by
      obtain ⟨e1, e2⟩ := hfixD2 (mkGraph g1) hsatD2
      rw [hmk_p0] at e1; rw [hmk_p1] at e2
      have h10 : v1 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v1, v0] at this
      exact Prod.ext (by simpa [g1, h10] using e1.symm) (by simpa [g1, h10] using e2.symm)
    subst hp1_eq
    obtain ⟨hvD3, _, _⟩ := hql_vars v1 D₂ C'₁ p2 hD₃
    refine ⟨fun idx hidx => ?_, fun x hsat => ?_⟩
    · rcases hvD3 idx hidx with h2 | h
      · rcases hvD2 idx h2 with h1 | h
        · rcases hvD1 idx h1 with h0 | h
          · left
            have : (finProdFinEquiv.symm idx).1 ∈ ({v0} : Finset (Fin N)) := by
              rw [← hfix_nodes v0 v1 v1]; exact Finset.mem_image_of_mem _ h0
            exact Finset.mem_singleton.mp this
          · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr h
    · have h1 := hfixD1 x ⟨fun i hi => hsat.1 i (hp1 hi), fun j hj => hsat.2 j (hn1 hj)⟩
      have h2 := hfixD2 x ⟨fun i hi => hsat.1 i (hp2 hi), fun j hj => hsat.2 j (hn2 hj)⟩
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  -- Unpack `C'₂`: `leafOneHopComplete hN C₂` queries ONLY node `v2` (gets `(v2, v2)`)!
  have hC2_info : (∀ idx ∈ C'₂.vars, (finProdFinEquiv.symm idx).1 = v2) ∧
      (∀ x, C'₂.Satisfies x → decodeLeafPtr0 hN x v2 = v2 ∧ decodeLeafPtr1 hN x v2 = v2) := by
    have hsort : (C₂.vars.image fun idx => (finProdFinEquiv.symm idx).1).sort (· ≤ ·) = [v2] := by
      rw [hfix_nodes]; simp
    have hmem := hC'₂_mem
    unfold leafOneHopComplete at hmem
    rw [hsort] at hmem
    simp only [List.foldr_cons, List.foldr_nil] at hmem
    obtain ⟨p0, D₁, hD₁, hp1, hn1, hr1⟩ := treeLeavesAux_dtSeq_subset C₂ _ _ _ hmem
    obtain ⟨p1, D₂, hD₂, hp2, hn2, hr2⟩ := treeLeavesAux_dtSeq_subset D₁ _ _ _ hr1
    obtain ⟨p2, D₃, hD₃, hp3, hn3, hr3⟩ := treeLeavesAux_dtSeq_subset D₂ _ _ _ hr2
    simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq, and_true] at hr3
    subst hr3
    have hsatD1 : D₁.Satisfies (mkGraph g2) :=
      ⟨fun i hi => hC'₂_sat.1 i (hp1 hi), fun j hj => hC'₂_sat.2 j (hn1 hj)⟩
    obtain ⟨hvD1, _, hfixD1⟩ := hql_vars v2 C₂ D₁ p0 hD₁
    have hp0_eq : p0 = (v2, v2) := by
      obtain ⟨e1, e2⟩ := hfixD1 (mkGraph g2) hsatD1
      rw [hmk_p0] at e1; rw [hmk_p1] at e2
      have h20 : v2 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v2, v0] at this
      have h23 : v2 ≠ v3 := by intro h; have := congrArg Fin.val h; simp [v2, v3] at this
      exact Prod.ext (by simpa [g2, h20, h23] using e1.symm)
        (by simpa [g2, h20, h23] using e2.symm)
    subst hp0_eq
    obtain ⟨hvD2, _, _⟩ := hql_vars v2 D₁ D₂ p1 hD₂
    obtain ⟨hvD3, _, _⟩ := hql_vars v2 D₂ C'₂ p2 hD₃
    refine ⟨fun idx hidx => ?_, fun x hsat =>
      hfixD1 x ⟨fun i hi => hsat.1 i (hp1 hi), fun j hj => hsat.2 j (hn1 hj)⟩⟩
    rcases hvD3 idx hidx with h2 | h
    · rcases hvD2 idx h2 with h1 | h
      · rcases hvD1 idx h1 with h0 | h
        · have : (finProdFinEquiv.symm idx).1 ∈ ({v2} : Finset (Fin N)) := by
            rw [← hfix_nodes v2 v2 v2]; exact Finset.mem_image_of_mem _ h0
          exact Finset.mem_singleton.mp this
        · exact h
      · exact h
    · exact h
  -- Disjoint variables ⇒ `C'₁` and `C'₂` are consistent!
  have hcons : C'₁.Consistent C'₂ := by
    have hdisj_v : Disjoint C'₁.vars C'₂.vars := Finset.disjoint_left.mpr fun idx h1 h2 => by
      have e2 := hC2_info.1 idx h2
      rcases hC1_info.1 idx h1 with e1 | e1
      · have : v0 = v2 := e1.symm.trans e2
        have := congrArg Fin.val this; simp [v0, v2] at this
      · have : v1 = v2 := e1.symm.trans e2
        have := congrArg Fin.val this; simp [v1, v2] at this
    exact ⟨Disjoint.mono Finset.subset_union_left Finset.subset_union_right hdisj_v,
           Disjoint.mono Finset.subset_union_right Finset.subset_union_left hdisj_v⟩
  -- Helper: compute unique solutions of `g1`, `g1'`, `g2`, `g2'`!
  have h10 : v1 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v1, v0] at this
  have h20 : v2 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v2, v0] at this
  have h21 : v2 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v2, v1] at this
  have h30 : v3 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v3, v0] at this
  have h31 : v3 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v3, v1] at this
  have h32 : v3 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v3, v2] at this
  have h40 : v4 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v4, v0] at this
  have h41 : v4 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v4, v1] at this
  have h42 : v4 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v4, v2] at this
  have hsol_g1 : ∀ u, leafRel N hN (mkGraph g1) u → u = v3 := by
    intro u hu
    have hdeg_g1 : ∀ z : Fin N,
        leafDeg hN (mkGraph g1) z = if z = v0 ∨ z = v3 then 1 else if z = v1 ∨
          z = v2 then 2 else 0 := by
      intro z
      rw [leafDeg_eq_card]
      by_cases hz0 : z = v0
      · subst hz0
        have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1) v0 w) = {v1} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
          constructor
          · rintro ⟨_, h1, _⟩
            simp only [g1, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton, or_self] at h1
            exact h1.2
          · rintro rfl; exact ⟨h10.symm, by simp [g1, h10], by simp [g1, h10, h10.symm]⟩
        rw [hs, Finset.card_singleton]; simp
      · by_cases hz3 : z = v3
        · subst hz3
          have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1) v3 w) = {v2} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
            constructor
            · rintro ⟨_, h1, _⟩
              simp only [g1, h30, h31, h32, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton] at h1
              exact h1.2.resolve_right h1.1
            · rintro rfl; refine ⟨h32, by simp [g1, h30, h31, h32, h32.symm], ?_⟩
              simp [g1, h20, h21, h32]
          rw [hs, Finset.card_singleton]; simp
        · by_cases hz1 : z = v1
          · subst hz1
            have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1) v1 w) = {v0, v2} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
              constructor
              · rintro ⟨_, h1, _⟩
                simp only [g1, h10, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_singleton] at h1
                exact h1.2
              · rintro (rfl | rfl)
                · exact ⟨h10, by simp [g1, h10, h10.symm], by simp [g1, h10]⟩
                · exact ⟨h21.symm, by simp [g1, h10, h21], by simp [g1, h20, h21, h21.symm]⟩
            rw [hs, Finset.card_pair h20.symm]; simp [hz0, hz3]
          · by_cases hz2 : z = v2
            · subst hz2
              have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1) v2 w) = {v1, v3} := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
                constructor
                · rintro ⟨_, h1, _⟩
                  simp only [g1, h20, h21, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                    Finset.mem_singleton] at h1
                  exact h1.2
                · rintro (rfl | rfl)
                  · exact ⟨h21, by simp [g1, h20, h21, h21.symm], by simp [g1, h10, h21]⟩
                  · exact ⟨h32.symm, by simp [g1, h20, h21, h32], by simp [g1, h30, h31, h32,
                    h32.symm]⟩
              rw [hs, Finset.card_pair h31.symm]; simp [hz0, hz3]
            · have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1) z w) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro w _ hadj
                have h1 := hadj.2.1
                simp only [leafNbrs_eq_erase, hmk_p0, hmk_p1, g1, hz0, hz1, hz2, hz3, ↓reduceIte,
                  Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1.2 with h | h <;> exact h1.1 h
              rw [hs, Finset.card_empty]; simp [hz0, hz1, hz2, hz3]
    rcases hu with ⟨rfl, hnl⟩ | ⟨hne0, hl⟩
    · exfalso; apply hnl; rw [leafIsLeaf_iff]; rw [hdeg_g1 v0]; simp
    · rw [leafIsLeaf_iff] at hl; rw [hdeg_g1 u] at hl
      split_ifs at hl with h1 h2
      · rcases h1 with rfl | rfl
        · exact False.elim (hne0 rfl)
        · rfl
      · omega
  have hsol_g1' : ∀ u, leafRel N hN (mkGraph g1') u → u = v4 := by
    intro u hu
    have hdeg_g1' : ∀ z : Fin N,
        leafDeg hN (mkGraph g1') z = if z = v0 ∨ z = v4 then 1 else if z = v1 ∨
          z = v2 then 2 else 0 := by
      intro z
      rw [leafDeg_eq_card]
      by_cases hz0 : z = v0
      · subst hz0
        have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1') v0 w) = {v1} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
          constructor
          · rintro ⟨_, h1, _⟩
            simp only [g1', ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton, or_self] at h1
            exact h1.2
          · rintro rfl; exact ⟨h10.symm, by simp [g1', h10], by simp [g1', h10, h10.symm]⟩
        rw [hs, Finset.card_singleton]; simp
      · by_cases hz4 : z = v4
        · subst hz4
          have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1') v4 w) = {v2} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
            constructor
            · rintro ⟨_, h1, _⟩
              simp only [g1', h40, h41, h42, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton] at h1
              exact h1.2.resolve_right h1.1
            · rintro rfl; exact ⟨h42, by simp [g1', h40, h41, h42, h42.symm], by simp [g1', h20,
              h21, h42]⟩
          rw [hs, Finset.card_singleton]; simp
        · by_cases hz1 : z = v1
          · subst hz1
            have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1') v1 w) = {v0, v2} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
              constructor
              · rintro ⟨_, h1, _⟩
                simp only [g1', h10, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_singleton] at h1
                exact h1.2
              · rintro (rfl | rfl)
                · exact ⟨h10, by simp [g1', h10, h10.symm], by simp [g1', h10]⟩
                · exact ⟨h21.symm, by simp [g1', h10, h21], by simp [g1', h20, h21, h21.symm]⟩
            rw [hs, Finset.card_pair h20.symm]; simp [hz0, hz4]
          · by_cases hz2 : z = v2
            · subst hz2
              have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1') v2 w) = {v1, v4} := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
                constructor
                · rintro ⟨_, h1, _⟩
                  simp only [g1', h20, h21, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                    Finset.mem_singleton] at h1
                  exact h1.2
                · rintro (rfl | rfl)
                  · exact ⟨h21, by simp [g1', h20, h21, h21.symm], by simp [g1', h10, h21]⟩
                  · exact ⟨h42.symm, by simp [g1', h20, h21, h42], by simp [g1', h40, h41, h42,
                    h42.symm]⟩
              rw [hs, Finset.card_pair h41.symm]; simp [hz0, hz4]
            · have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g1') z w) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro w _ hadj
                have h1 := hadj.2.1
                simp only [leafNbrs_eq_erase, hmk_p0, hmk_p1, g1', hz0, hz1, hz2, hz4, ↓reduceIte,
                  Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1.2 with h | h <;> exact h1.1 h
              rw [hs, Finset.card_empty]; simp [hz0, hz1, hz2, hz4]
    rcases hu with ⟨rfl, hnl⟩ | ⟨hne0, hl⟩
    · exfalso; apply hnl; rw [leafIsLeaf_iff]; rw [hdeg_g1' v0]; simp
    · rw [leafIsLeaf_iff] at hl; rw [hdeg_g1' u] at hl
      split_ifs at hl with h1 h2
      · rcases h1 with rfl | rfl
        · exact False.elim (hne0 rfl)
        · rfl
      · omega
  have hsol_g2 : ∀ u, leafRel N hN (mkGraph g2) u → u = v3 := by
    intro u hu
    have hdeg_g2 : ∀ z : Fin N, leafDeg hN (mkGraph g2) z = if z = v0 ∨ z = v3 then 1 else 0 := by
      intro z; rw [leafDeg_eq_card]
      have h30 : v3 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v3, v0] at this
      by_cases hz0 : z = v0
      · subst hz0
        have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2) v0 w) = {v3} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
          constructor
          · rintro ⟨_, h1, _⟩
            simp only [g2, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton, or_self] at h1
            exact h1.2
          · rintro rfl; exact ⟨h30.symm, by simp [g2, h30], by simp [g2, h30, h30.symm]⟩
        rw [hs, Finset.card_singleton]; simp
      · by_cases hz3 : z = v3
        · subst hz3
          have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2) v3 w) = {v0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
            constructor
            · rintro ⟨_, h1, _⟩
              simp only [g2, h30, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton] at h1
              exact h1.2.resolve_right h1.1
            · rintro rfl; exact ⟨h30, by simp [g2, h30, h30.symm], by simp [g2, h30]⟩
          rw [hs, Finset.card_singleton]; simp
        · have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2) z w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro w _ hadj
            have h1 := hadj.2.1
            simp only [leafNbrs_eq_erase, hmk_p0, hmk_p1, g2, hz0, hz3, ↓reduceIte,
              Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1.2 with h | h <;> exact h1.1 h
          rw [hs, Finset.card_empty]; simp [hz0, hz3]
    rcases hu with ⟨rfl, hnl⟩ | ⟨hne0, hl⟩
    · exfalso; apply hnl; rw [leafIsLeaf_iff]; rw [hdeg_g2 v0]; simp
    · rw [leafIsLeaf_iff] at hl; rw [hdeg_g2 u] at hl
      split_ifs at hl with h1
      rcases h1 with rfl | rfl
      · exact False.elim (hne0 rfl)
      · rfl
  have hsol_g2' : ∀ u, leafRel N hN (mkGraph g2') u → u = v4 := by
    intro u hu
    have hdeg_g2' : ∀ z : Fin N, leafDeg hN (mkGraph g2') z = if z = v0 ∨ z = v4 then 1 else 0 := by
      intro z; rw [leafDeg_eq_card]
      have h40 : v4 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v4, v0] at this
      by_cases hz0 : z = v0
      · subst hz0
        have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2') v0 w) = {v4} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
          constructor
          · rintro ⟨_, h1, _⟩
            simp only [g2', ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton, or_self] at h1
            exact h1.2
          · rintro rfl; exact ⟨h40.symm, by simp [g2', h40], by simp [g2', h40, h40.symm]⟩
        rw [hs, Finset.card_singleton]; simp
      · by_cases hz4 : z = v4
        · subst hz4
          have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2') v4 w) = {v0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              leafAdj_iff, leafNbrs_eq_erase, hmk_p0, hmk_p1]
            constructor
            · rintro ⟨_, h1, _⟩
              simp only [g2', h40, ↓reduceIte, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton] at h1
              exact h1.2.resolve_right h1.1
            · rintro rfl; exact ⟨h40, by simp [g2', h40, h40.symm], by simp [g2', h40]⟩
          rw [hs, Finset.card_singleton]; simp
        · have hs : (Finset.univ.filter fun w => leafAdj hN (mkGraph g2') z w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro w _ hadj
            have h1 := hadj.2.1
            simp only [leafNbrs_eq_erase, hmk_p0, hmk_p1, g2', hz0, hz4, ↓reduceIte,
              Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1.2 with h | h <;> exact h1.1 h
          rw [hs, Finset.card_empty]; simp [hz0, hz4]
    rcases hu with ⟨rfl, hnl⟩ | ⟨hne0, hl⟩
    · exfalso; apply hnl; rw [leafIsLeaf_iff]; rw [hdeg_g2' v0]; simp
    · rw [leafIsLeaf_iff] at hl; rw [hdeg_g2' u] at hl
      split_ifs at hl with h1
      rcases h1 with rfl | rfl
      · exact False.elim (hne0 rfl)
      · rfl
  have h34 : v3 ≠ v4 := by intro h; have := congrArg Fin.val h; simp [v3, v4] at this
  refine ⟨C₁, C₂, C'₁, C'₂, hfix_deg _ _ _, hfix_deg _ _ _, hC'₁_mem, hC'₂_mem, ?_, ?_, hcons, ?_⟩
  · -- `C'₁` is non-witnessing (`g1` and `g1'` both satisfy `C'₁` with disjoint solutions).
    rintro ⟨o, ho⟩
    have hsat1' : C'₁.Satisfies (mkGraph g1') := by
      have hagree : ∀ idx ∈ C'₁.vars, mkGraph g1' idx = mkGraph g1 idx := by
        intro idx hidx
        rcases hC1_info.1 idx hidx with h | h
        · dsimp only [mkGraph]; rw [h]; simp [g1, g1']
        · have h10 : v1 ≠ v0 := by intro e; have := congrArg Fin.val e; simp [v1, v0] at this
          dsimp only [mkGraph]; rw [h]; simp [g1, g1', h10]
      exact ⟨fun i hi => by rw [hagree i (Finset.mem_union_left _ hi)]; exact hC'₁_sat.1 i hi,
             fun j hj => by rw [hagree j (Finset.mem_union_right _ hj)]; exact hC'₁_sat.2 j hj⟩
    exact h34 ((hsol_g1 o (ho _ hC'₁_sat)).symm.trans (hsol_g1' o (ho _ hsat1')))
  · -- `C'₂` is non-witnessing (`g2` and `g2'` both satisfy `C'₂` with disjoint solutions).
    rintro ⟨o, ho⟩
    have hsat2' : C'₂.Satisfies (mkGraph g2') := by
      have hagree : ∀ idx ∈ C'₂.vars, mkGraph g2' idx = mkGraph g2 idx := by
        intro idx hidx
        have h := hC2_info.1 idx hidx
        have h20 : v2 ≠ v0 := by intro e; have := congrArg Fin.val e; simp [v2, v0] at this
        have h23 : v2 ≠ v3 := by intro e; have := congrArg Fin.val e; simp [v2, v3] at this
        have h24 : v2 ≠ v4 := by intro e; have := congrArg Fin.val e; simp [v2, v4] at this
        dsimp only [mkGraph]; rw [h]; simp [g2, g2', h20, h23, h24]
      exact ⟨fun i hi => by rw [hagree i (Finset.mem_union_left _ hi)]; exact hC'₂_sat.1 i hi,
             fun j hj => by rw [hagree j (Finset.mem_union_right _ hj)]; exact hC'₂_sat.2 j hj⟩
    exact h34 ((hsol_g2 o (ho _ hC'₂_sat)).symm.trans (hsol_g2' o (ho _ hsat2')))
  · -- Yet `C'₁.merge C'₂ hcons` WITNESSES vertex `v1` as a proper leaf!
    refine ⟨v1, fun x hsat => Or.inr ⟨by
      intro h; have := congrArg Fin.val h; simp [v1] at this, ?_⟩⟩
    have hsat1 : C'₁.Satisfies x :=
      ⟨fun i hi => hsat.1 i (Finset.mem_union_left _ hi),
       fun j hj => hsat.2 j (Finset.mem_union_left _ hj)⟩
    have hsat2 : C'₂.Satisfies x :=
      ⟨fun i hi => hsat.1 i (Finset.mem_union_right _ hi),
       fun j hj => hsat.2 j (Finset.mem_union_right _ hj)⟩
    obtain ⟨hp00, hp01, hp10, hp11⟩ := hC1_info.2 x hsat1
    obtain ⟨hp20, hp21⟩ := hC2_info.2 x hsat2
    rw [leafIsLeaf_iff, leafDeg_eq_card]
    have hset : (Finset.univ.filter fun w => leafAdj hN x v1 w) = {v0} := by
      apply Finset.ext; intro w
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, leafAdj_iff, leafNbrs_eq_erase]
      have h10 : v1 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v1, v0] at this
      have h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
      constructor
      · rintro ⟨_, h1, h2⟩
        rw [hp10, hp11] at h1
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1.2 with rfl | rfl
        · rfl
        · rw [hp20, hp21] at h2
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2.2 with h | h <;> exact False.elim (h12 h)
      · rintro rfl
        refine ⟨h10, ?_, ?_⟩
        · rw [hp10, hp11]; simp [h10.symm]
        · rw [hp00, hp01]; simp [h10]
    rw [hset, Finset.card_singleton]

end Papers.arxiv_2401_12604
