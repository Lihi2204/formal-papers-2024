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

public import Papers.arxiv_2401_12604.Gluability
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Sink-of-DAG`, `PLS^{dt}`, and Gluability (`lem:glueable`)

This module formalizes the `Sink-of-DAG` (`SoD_N`) problem, the query complexity class `PLS^{dt}`,
and Lemma `lem:glueable` (`main.tex:1523–1565`) from Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):

## Main definitions

* `decodeSodActive`, `decodeSodSucc`, `sodRel`, `sodFamily`, `PLSdt`: the `Sink-of-DAG` (`SoD_N`)
  total search problem on the `N × N` grid and the class `PLS^{dt}`.

## Main results

* `isTotal_sodRel`: totality of `SoD_N` for every `N ≥ 1`.
* `isGluable_sodRel`, `isPolyLogGluable_sodFamily`: **Lemma `lem:glueable`** (`main.tex:1545`),
  `SoD` is `(poly(log n), poly(log n))`-gluable.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### `Sink-of-DAG` (`SoD_N`) and `PLS^{dt}` (`main.tex:1523–1534`) -/

/-- Index of the active bit `a_u` of grid node `u = (i, j) : Fin N × Fin N` in `SoD_N`. -/
@[expose] def sodActiveIdx {N : ℕ} (u : Fin N × Fin N) :
    Fin ((N * N) * (1 + bitWidth N)) :=
  finProdFinEquiv (finProdFinEquiv u, ⟨0, by omega⟩)

/-- Index of the `b`-th bit of the successor pointer `s_u` of grid node `u` in `SoD_N`. -/
@[expose] def sodSuccIdx {N : ℕ} (u : Fin N × Fin N) (b : Fin (bitWidth N)) :
    Fin ((N * N) * (1 + bitWidth N)) :=
  finProdFinEquiv (finProdFinEquiv u, ⟨b.val + 1, by omega⟩)

/-- Grid node `(i, j)` associated with bit index `idx` of `SoD_N`. -/
@[expose] def sodNodeOfIdx {N : ℕ} (idx : Fin ((N * N) * (1 + bitWidth N))) : Fin N × Fin N :=
  finProdFinEquiv.symm (finProdFinEquiv.symm idx).1

theorem sodActiveIdx_eq {N : ℕ} (u : Fin N × Fin N) :
    sodActiveIdx u = finProdFinEquiv (finProdFinEquiv u, ⟨0, by omega⟩) := rfl

theorem sodSuccIdx_eq {N : ℕ} (u : Fin N × Fin N) (b : Fin (bitWidth N)) :
    sodSuccIdx u b = finProdFinEquiv (finProdFinEquiv u, ⟨b.val + 1, by omega⟩) := rfl

theorem sodNodeOfIdx_active {N : ℕ} (u : Fin N × Fin N) :
    sodNodeOfIdx (sodActiveIdx u) = u := by simp [sodNodeOfIdx, sodActiveIdx]

theorem sodNodeOfIdx_succ {N : ℕ} (u : Fin N × Fin N) (b : Fin (bitWidth N)) :
    sodNodeOfIdx (sodSuccIdx u b) = u := by simp [sodNodeOfIdx, sodSuccIdx]

theorem sodSuccIdx_ne_sodActiveIdx {N : ℕ} (u v : Fin N × Fin N) (b : Fin (bitWidth N)) :
    sodSuccIdx u b ≠ sodActiveIdx v := fun heq => by
  have hslot := congrArg (fun idx => (finProdFinEquiv.symm idx).2.val) heq
  simp [sodSuccIdx, sodActiveIdx] at hslot

/-- Decode the active bit `a_u` of grid node `u` in `SoD_N`. -/
@[expose] def decodeSodActive {N : ℕ}
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) (u : Fin N × Fin N) : Bool :=
  x (sodActiveIdx u)

theorem decodeSodActive_apply {N : ℕ}
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) (u : Fin N × Fin N) :
    decodeSodActive x u = x (sodActiveIdx u) := rfl

/-- Decode the successor column `s_u : Fin N` of grid node `u` in `SoD_N`. -/
@[expose] def decodeSodSucc {N : ℕ} (hN : 0 < N)
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) (u : Fin N × Fin N) : Fin N :=
  decodeFin N hN fun b => x (sodSuccIdx u b)

theorem decodeSodSucc_apply {N : ℕ} (hN : 0 < N)
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) (u : Fin N × Fin N) :
    decodeSodSucc hN x u = decodeFin N hN fun b => x (sodSuccIdx u b) := rfl

/-- The `Sink-of-DAG` (`SoD_N`) query total search problem (`main.tex:1523`):
output a grid node `u = (i, j)` that is either:
1. `(0, 0)` if `(0, 0)` is inactive,
2. `(N - 1, j)` if `(N - 1, j)` is active, or
3. `(i, j)` (`i + 1 < N`) if `(i, j)` is active and `(i + 1, s_(i, j))` is inactive. -/
@[expose] def sodRel (N : ℕ) (hN : 0 < N) :
    QueryRel (Fin ((N * N) * (1 + bitWidth N))) (Fin N × Fin N) :=
  fun x u =>
    (u = (⟨0, hN⟩, ⟨0, hN⟩) ∧ decodeSodActive x u = false) ∨
    (u.1.val = N - 1 ∧ decodeSodActive x u = true) ∨
    (∃ hi : u.1.val + 1 < N,
      decodeSodActive x u = true ∧
      decodeSodActive x (⟨u.1.val + 1, hi⟩, decodeSodSucc hN x u) = false)

theorem sodRel_iff {N : ℕ} (hN : 0 < N) (x : Fin ((N * N) * (1 + bitWidth N)) → Bool)
    (u : Fin N × Fin N) :
    sodRel N hN x u ↔
      (u = (⟨0, hN⟩, ⟨0, hN⟩) ∧ decodeSodActive x u = false) ∨
      (u.1.val = N - 1 ∧ decodeSodActive x u = true) ∨
      (∃ hi : u.1.val + 1 < N,
        decodeSodActive x u = true ∧
        decodeSodActive x (⟨u.1.val + 1, hi⟩, decodeSodSucc hN x u) = false) := Iff.rfl

/-- Totality of `SoD_N` for every `N ≥ 1`. -/
theorem isTotal_sodRel {N : ℕ} (hN : 0 < N) : IsTotal (sodRel N hN) := by
  intro x
  -- Follow an active chain downwards starting from `(0, 0)`!
  have hwalk : ∀ k : ℕ, ∀ (r : Fin N) (c : Fin N),
      r.val + k = N - 1 → decodeSodActive x (r, c) = true → ∃ u, sodRel N hN x u := by
    intro k
    induction k with
    | zero =>
      intro r c hr hact
      exact ⟨(r, c), Or.inr (Or.inl ⟨by omega, hact⟩)⟩
    | succ k ih =>
      intro r c hr hact
      have hlt : r.val + 1 < N := by omega
      let c' := decodeSodSucc hN x (r, c)
      cases hnext : decodeSodActive x (⟨r.val + 1, hlt⟩, c') with
      | false =>
        exact ⟨(r, c), Or.inr (Or.inr ⟨hlt, hact, hnext⟩)⟩
      | true =>
        exact ih ⟨r.val + 1, hlt⟩ c' (by dsimp; omega) hnext
  cases h0 : decodeSodActive x (⟨0, hN⟩, ⟨0, hN⟩) with
  | false => exact ⟨(⟨0, hN⟩, ⟨0, hN⟩), Or.inl ⟨rfl, h0⟩⟩
  | true => exact hwalk (N - 1) ⟨0, hN⟩ ⟨0, hN⟩ (by dsimp; omega) h0

/-- The `Sink-of-DAG` query total search family on the `2 ^ n × 2 ^ n` grid. -/
@[expose] def sodFamily : SearchFamily where
  inputLen n := (2 ^ n * 2 ^ n) * (1 + bitWidth (2 ^ n))
  Out n := Fin (2 ^ n) × Fin (2 ^ n)
  rel n := sodRel (2 ^ n) (Nat.two_pow_pos n)
  total n := isTotal_sodRel (Nat.two_pow_pos n)

theorem sodFamily_inputLen (n : ℕ) :
    sodFamily.inputLen n = (2 ^ n * 2 ^ n) * (1 + bitWidth (2 ^ n)) := rfl

/-- Complexity class `PLS^{dt}`: query total search problems `poly(log n)`-reducible to `SoD`. -/
@[expose] def PLSdt : Set SearchFamily :=
  { R | PolyLogRed R sodFamily }

/-! ### Helper Lemmas on `dtQueryList` and `dtSeq` for `SoD_N` Completion -/

/-- Monadic sequencing of two decision trees. -/
@[expose] def sodDtSeq {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node q t₀ t₁, k => .node q (sodDtSeq t₀ k) (sodDtSeq t₁ k)

theorem depth_sodDtSeq_le {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (d : ℕ) (hk : ∀ a, (k a).depth ≤ d) :
    (sodDtSeq t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simp [sodDtSeq, DecisionTree.depth, hk a]
  | node q t₀ t₁ ih₀ ih₁ =>
    simp only [sodDtSeq, DecisionTree.depth]
    omega

/-- Deterministic sorted node list of a finite grid vertex set via `finProdFinEquiv`. -/
@[expose] def sodSortedNodes {N : ℕ} (S : Finset (Fin N × Fin N)) : List (Fin N × Fin N) :=
  ((S.image finProdFinEquiv).sort (· ≤ ·)).map finProdFinEquiv.symm

theorem length_sodSortedNodes {N : ℕ} (S : Finset (Fin N × Fin N)) :
    (sodSortedNodes S).length = S.card := by
  unfold sodSortedNodes
  rw [List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ finProdFinEquiv.injective]

theorem mem_sodSortedNodes {N : ℕ} {S : Finset (Fin N × Fin N)} {u : Fin N × Fin N} :
    u ∈ sodSortedNodes S ↔ u ∈ S := by
  unfold sodSortedNodes
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨v, hv, rfl⟩, h⟩
    rw [Equiv.symm_apply_apply] at h; exact h ▸ hv
  · intro hu
    exact ⟨finProdFinEquiv u, ⟨u, hu, rfl⟩, Equiv.symm_apply_apply _ _⟩

theorem treeLeavesAux_dtSeq_subset' {ι α β : Type*} [DecidableEq ι]
    (C : Conjunction ι) (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (p : Conjunction ι × β) (hp : p ∈ treeLeavesAux C (sodDtSeq t k)) :
    ∃ a C₁, (C₁, a) ∈ treeLeavesAux C t ∧ C₁.pos ⊆ p.1.pos ∧ C₁.neg ⊆ p.1.neg ∧
      p ∈ treeLeavesAux C₁ (k a) := by
  have hmem : ∃ a C₁, (C₁, a) ∈ treeLeavesAux C t ∧ p ∈ treeLeavesAux C₁ (k a) := by
    induction t generalizing C with
    | leaf a => exact ⟨a, C, by simp [treeLeavesAux_leaf], by simpa [sodDtSeq] using hp⟩
    | node q t₀ t₁ ih₀ ih₁ =>
      unfold sodDtSeq at hp
      rw [treeLeavesAux_node] at hp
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
  obtain ⟨a, C₁, h1, h2⟩ := hmem
  obtain ⟨hp1, hn1⟩ := treeLeavesAux_subset C₁ (k a) p h2
  exact ⟨a, C₁, h1, hp1, hn1, h2⟩

private theorem treeLeavesAux_dtQueryList_sub {ι β : Type*} [DecidableEq ι]
    (f : (ι → Bool) → β) (qs : List ι) (acc : ι → Bool) (C D : Conjunction ι) (b : β)
    (hp : (D, b) ∈ treeLeavesAux C (dtQueryList f qs acc)) :
    D.vars ⊆ C.vars ∪ qs.toFinset := by
  classical
  induction qs generalizing acc C with
  | nil =>
    rw [dtQueryList_nil, treeLeavesAux_leaf] at hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rw [hp.1]; exact Finset.subset_union_left
  | cons q₀ rest ih =>
    rw [dtQueryList_cons, treeLeavesAux_node] at hp
    split_ifs at hp
    · exact (ih _ C hp).trans (Finset.union_subset_union_right (by simp))
    · exact (ih _ C hp).trans (Finset.union_subset_union_right (by simp))
    · rcases List.mem_append.mp hp with h0 | h1
      · refine (ih _ _ h0).trans fun z hz => ?_
        rw [Conjunction.vars_extend] at hz
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢; tauto
      · refine (ih _ _ h1).trans fun z hz => ?_
        rw [Conjunction.vars_extend] at hz
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢; tauto

/-- Query `a_u` and `s_u` of grid node `u` in `SoD_N` (depth `1 + bitWidth N`). -/
private def querySodNode {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N) :
    DecisionTree (Fin ((N * N) * (1 + bitWidth N))) (Bool × Fin N) :=
  dtQueryList
    (fun a => (decodeSodActive a u, decodeSodSucc hN a u))
    (sodActiveIdx u :: (List.finRange (bitWidth N)).map fun b => sodSuccIdx u b)
    (fun _ => false)

/-- Query only the active bit `a_u` of grid node `u` in `SoD_N` (depth `1`). -/
private def querySodActive {N : ℕ} (u : Fin N × Fin N) :
    DecisionTree (Fin ((N * N) * (1 + bitWidth N))) Bool :=
  .node (sodActiveIdx u) (.leaf false) (.leaf true)

private theorem depth_querySodNode {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N) :
    (querySodNode hN u).depth ≤ 1 + bitWidth N := by
  unfold querySodNode
  rw [depth_dtQueryList, List.length_cons, List.length_map, List.length_finRange]; omega

private theorem eval_querySodNode {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N)
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) :
    (querySodNode hN u).eval x = (decodeSodActive x u, decodeSodSucc hN x u) := by
  unfold querySodNode decodeSodActive decodeSodSucc
  rw [eval_dtQueryList]
  have ha : sodActiveIdx u ∈
      sodActiveIdx u :: (List.finRange (bitWidth N)).map (fun b => sodSuccIdx u b) :=
    List.mem_cons_self
  congr 1
  · simp [ha]
  · congr 1; funext b
    have hb : sodSuccIdx u b ∈
        sodActiveIdx u :: (List.finRange (bitWidth N)).map (fun b' => sodSuccIdx u b') :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
    simp [hb]

private theorem eval_querySodActive {N : ℕ} (u : Fin N × Fin N)
    (x : Fin ((N * N) * (1 + bitWidth N)) → Bool) :
    (querySodActive u).eval x = decodeSodActive x u := by
  unfold querySodActive decodeSodActive
  cases h : x (sodActiveIdx u) <;> simp [DecisionTree.eval, h]

/-- Follow the successor chain downward for `steps` steps starting from an active node `u`,
guaranteed to witness a sink of Type 2 or Type 3 whenever `u.1 + steps ≥ N - 1`! -/
def sodWalkDown {N : ℕ} (hN : 0 < N) :
    ℕ → Fin N × Fin N → DecisionTree (Fin ((N * N) * (1 + bitWidth N))) Unit
  | 0, _ => .leaf ()
  | k + 1, u =>
    if hlt : u.1.val + 1 < N then
      sodDtSeq (querySodNode hN u) fun p =>
        let next : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, p.2)
        sodDtSeq (querySodActive next) fun act =>
          if act then sodWalkDown hN k next else .leaf ()
    else .leaf ()

private theorem depth_sodWalkDown {N : ℕ} (hN : 0 < N) (k : ℕ) (u : Fin N × Fin N) :
    (sodWalkDown hN k u).depth ≤ k * (bitWidth N + 2) := by
  induction k generalizing u with
  | zero => simp [sodWalkDown]
  | succ k ih =>
    simp only [sodWalkDown]
    split_ifs with hlt
    · refine (depth_sodDtSeq_le (querySodNode hN u) _ (1 + k * (bitWidth N + 2))
        fun p => ?_).trans ?_
      · refine (depth_sodDtSeq_le (querySodActive _) _ (k * (bitWidth N + 2))
          fun act => ?_).trans ?_
        · split_ifs
          · exact ih _
          · simp
        · simp [querySodActive, DecisionTree.depth]
      · have h1 := depth_querySodNode hN u
        calc (querySodNode hN u).depth + (1 + k * (bitWidth N + 2))
            ≤ (1 + bitWidth N) + (1 + k * (bitWidth N + 2)) := by omega
          _ = (k + 1) * (bitWidth N + 2) := by ring
    · simp

/-- Any leaf of `sodWalkDown hN k u` starting from a conjunction `C` that already fixes `a_u = true`
(with `N - 1 ≤ u.1.val + k`) is WITNESSING for `SoD_N`! -/
theorem sodWalkDown_witnesses {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ∀ (u : Fin N × Fin N) (C C' : Conjunction (Fin ((N * N) * (1 + bitWidth N)))),
      N - 1 ≤ u.1.val + k →
      (∀ x, C.Satisfies x → decodeSodActive x u = true) →
      (C', ()) ∈ treeLeavesAux C (sodWalkDown hN k u) →
      C'.Witnesses (sodRel N hN) := by
  induction k with
  | zero =>
    intro u C C' hrow hact hmem
    simp only [sodWalkDown, treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq, and_true] at hmem
    subst hmem
    exact ⟨u, fun x hsat => Or.inr (Or.inl ⟨by omega, hact x hsat⟩)⟩
  | succ k ih =>
    intro u C C' hrow hact hmem
    simp only [sodWalkDown] at hmem
    split_ifs at hmem with hlt
    · obtain ⟨p, C₁, hC₁, hp1, hn1, hr1⟩ := treeLeavesAux_dtSeq_subset' C _ _ _ hmem
      obtain ⟨act, C₂, hC₂, hp2, hn2, hr2⟩ := treeLeavesAux_dtSeq_subset' C₁ _ _ _ hr1
      let next : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, p.2)
      have hsat_sub : ∀ {A B : Conjunction (Fin ((N * N) * (1 + bitWidth N)))} {x},
          A.pos ⊆ B.pos → A.neg ⊆ B.neg → B.Satisfies x → A.Satisfies x :=
        fun hp hn hx => ⟨fun i hi => hx.1 i (hp hi), fun j hj => hx.2 j (hn hj)⟩
      have hact_next : ∀ x, C₂.Satisfies x → decodeSodActive x next = act := by
        intro x hx
        have hev := (treeLeavesAux_eval C₁ (querySodActive next) (C₂, act) hC₂ x hx).2
        rwa [eval_querySodActive] at hev
      cases act with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, treeLeavesAux_leaf, List.mem_singleton,
          Prod.mk.injEq, and_true] at hr2
        subst hr2
        refine ⟨u, fun x hsat => Or.inr (Or.inr ⟨hlt, ?_, ?_⟩)⟩
        · obtain ⟨hp0, hn0⟩ := treeLeavesAux_subset C (querySodNode hN u) (C₁, p) hC₁
          exact hact x (hsat_sub (hp0.trans hp1) (hn0.trans hn1) hsat)
        · have hC₁_sat := hsat_sub hp1 hn1 hsat
          have hev1 := (treeLeavesAux_eval C (querySodNode hN u) (C₁, p) hC₁ x hC₁_sat).2
          rw [eval_querySodNode] at hev1
          have hs_eq : decodeSodSucc hN x u = p.2 := (Prod.mk.inj hev1).2
          rw [hs_eq]
          exact hact_next x hsat
      | true =>
        simp only [↓reduceIte] at hr2
        exact ih next C₂ C' (by dsimp [next]; omega) hact_next hr2
    · simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq, and_true] at hmem
      subst hmem
      exact ⟨u, fun x hsat => Or.inr (Or.inl ⟨by omega, hact x hsat⟩)⟩

/-- Phase 1 of `SoD_N` completion: for each node `u ∈ us`, query `(a_u, s_u)` and (if `u.1 + 1 < N`)
query `a_(u.1 + 1, s_u)`; return an optional active node found at row `≥ thr`! -/
def sodCompletePhase1 {N : ℕ} (hN : 0 < N) (thr : ℕ) :
    List (Fin N × Fin N) → Option (Fin N × Fin N) →
    DecisionTree (Fin ((N * N) * (1 + bitWidth N))) (Option (Fin N × Fin N))
  | [], found => .leaf found
  | u :: rest, found =>
    sodDtSeq (querySodNode hN u) fun p =>
      let found1 := if found.isSome then found else if p.1 && decide (thr ≤
        u.1.val) then some u else none
      if hlt : u.1.val + 1 < N then
        let next : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, p.2)
        sodDtSeq (querySodActive next) fun actNext =>
          let found2 := if found1.isSome then found1
            else if actNext && decide (thr ≤ u.1.val + 1) then some next else none
          sodCompletePhase1 hN thr rest found2
      else
        sodCompletePhase1 hN thr rest found1

/-- Complete `SoD_N` completion tree (`lem:glueable`, `main.tex:1551–1554`):
run Phase 1 on all grid nodes touched by `C`; if any queried node at row `≥ N - dHard - 2` is
active, run `sodWalkDown` from it to witness a sink! -/
@[expose] def sodCompleteTree {N : ℕ} (hN : 0 < N) (dHard : ℕ)
    (C : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) :
    DecisionTree (Fin ((N * N) * (1 + bitWidth N))) Unit :=
  let nodes := sodSortedNodes (C.vars.image sodNodeOfIdx)
  sodDtSeq (sodCompletePhase1 hN (N - dHard - 2) nodes none) fun found =>
    match found with
    | none => .leaf ()
    | some u => sodWalkDown hN (dHard + 2) u

theorem sodCompleteTree_eq {N : ℕ} (hN : 0 < N) (dHard : ℕ)
    (C : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) :
    sodCompleteTree hN dHard C =
      sodDtSeq (sodCompletePhase1 hN (N - dHard - 2)
        (sodSortedNodes (C.vars.image sodNodeOfIdx)) none) fun found =>
        match found with | none => .leaf () | some u => sodWalkDown hN (dHard + 2) u := rfl

private theorem depth_sodCompletePhase1 {N : ℕ} (hN : 0 < N) (thr : ℕ)
    (us : List (Fin N × Fin N)) (found : Option (Fin N × Fin N)) :
    (sodCompletePhase1 hN thr us found).depth ≤ us.length * (bitWidth N + 2) := by
  induction us generalizing found with
  | nil => simp [sodCompletePhase1]
  | cons u rest ih =>
    unfold sodCompletePhase1
    simp only [List.length_cons]
    refine (depth_sodDtSeq_le (querySodNode hN u) _ (1 + rest.length * (bitWidth N +
      2)) fun p => ?_).trans ?_
    · by_cases hlt : u.1.val + 1 < N
      · simp only [hlt, ↓reduceDIte]
        refine (depth_sodDtSeq_le (querySodActive _) _ (rest.length * (bitWidth N + 2))
          fun _ => ih _).trans ?_
        simp [querySodActive, DecisionTree.depth]
      · simp only [hlt, ↓reduceDIte]
        exact (ih _).trans (Nat.le_add_left _ 1)
    · have h1 := depth_querySodNode hN u
      calc (querySodNode hN u).depth + (1 + rest.length * (bitWidth N + 2))
          ≤ (1 + bitWidth N) + (1 + rest.length * (bitWidth N + 2)) := by omega
        _ = (rest.length + 1) * (bitWidth N + 2) := by ring

theorem depth_sodCompleteTree {N : ℕ} (hN : 0 < N) (dHard : ℕ)
    (C : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) :
    (sodCompleteTree hN dHard C).depth ≤ (C.deg + dHard + 2) * (bitWidth N + 2) := by
  unfold sodCompleteTree
  refine (depth_sodDtSeq_le _ _ ((dHard + 2) * (bitWidth N + 2)) fun found => ?_).trans ?_
  · cases found with
    | none => simp
    | some u => exact depth_sodWalkDown hN (dHard + 2) u
  · have h1 := depth_sodCompletePhase1 hN (N - dHard - 2)
      (sodSortedNodes (C.vars.image sodNodeOfIdx)) none
    rw [length_sodSortedNodes] at h1
    have hcard : (C.vars.image sodNodeOfIdx).card ≤ C.deg :=
      Finset.card_image_le.trans C.card_vars.le
    calc (sodCompletePhase1 hN (N - dHard - 2)
            (sodSortedNodes (C.vars.image sodNodeOfIdx)) none).depth +
          (dHard + 2) * (bitWidth N + 2)
        ≤ (C.vars.image sodNodeOfIdx).card * (bitWidth N + 2) +
            (dHard + 2) * (bitWidth N + 2) := Nat.add_le_add_right h1 _
      _ ≤ C.deg * (bitWidth N + 2) + (dHard + 2) * (bitWidth N + 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _
      _ = (C.deg + dHard + 2) * (bitWidth N + 2) := by ring

/-- Structural properties of a leaf `(C', found)` of `sodCompletePhase1`:
1. If `found = some w`, then `thr ≤ w.1.val` and `C'` fixes `a_w = true`.
2. If `found = none`, then:
   - `C'.vars` touches at most `|C.vars.image sodNodeOfIdx| + 2 * us.length` grid nodes,
   - for EVERY `u ∈ us`: `C'` fixes `a_u`, `s_u`, and (if `u.1 + 1 < N`) `a_(u.1 + 1, s_u)`;
     if `a_u = true` then `u.1 < thr`, and if `a_(u.1 + 1, s_u) = true` then `u.1 + 1 < thr`,
   - every bit of `s_w` in `C'.vars` has `w ∈ C.vars.image sodNodeOfIdx ∪ us.toFinset`. -/
theorem sodCompletePhase1_spec {N : ℕ} (hN : 0 < N) (thr : ℕ)
    (us : List (Fin N × Fin N)) (found0 : Option (Fin N × Fin N))
    (C C' : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) (found : Option (Fin N × Fin N))
    (hfound0 : ∀ w, found0 = some w → thr ≤ w.1.val ∧ ∀ x, C.Satisfies x →
      decodeSodActive x w = true)
    (hp : (C', found) ∈ treeLeavesAux C (sodCompletePhase1 hN thr us found0)) :
    (∀ w, found = some w → thr ≤ w.1.val ∧ ∀ x, C'.Satisfies x → decodeSodActive x w = true) ∧
    (found = none →
      (C'.vars.image sodNodeOfIdx).card ≤ (C.vars.image sodNodeOfIdx).card + 2 * us.length ∧
      (∀ idx ∈ C'.vars, idx ∈ C.vars ∨ sodNodeOfIdx idx ∈ us ∨
        ∃ u ∈ us, ∃ (hlt : u.1.val + 1 < N) (c : Fin N),
          idx = sodActiveIdx (⟨u.1.val + 1, hlt⟩, c) ∧
          (∀ x, C'.Satisfies x → decodeSodSucc hN x u = c) ∧
          (∀ x, C'.Satisfies x → decodeSodActive x (⟨u.1.val + 1, hlt⟩, c) = true →
            u.1.val + 1 < thr)) ∧
      (∀ u ∈ us, ∃ (act : Bool) (c : Fin N),
        (∀ x, C'.Satisfies x → decodeSodActive x u = act ∧ decodeSodSucc hN x u = c) ∧
        (act = true → u.1.val < thr) ∧
        (∀ hlt : u.1.val + 1 < N, ∃ actNext : Bool,
          (∀ x, C'.Satisfies x → decodeSodActive x (⟨u.1.val + 1, hlt⟩, c) = actNext) ∧
          (actNext = true → u.1.val + 1 < thr)))) := by
  classical
  induction us generalizing found0 C with
  | nil =>
    simp only [sodCompletePhase1, treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    refine ⟨hfound0, fun _ => ⟨by simp, fun idx hidx => Or.inl hidx, fun _ hu => nomatch hu⟩⟩
  | cons u rest ih =>
    unfold sodCompletePhase1 at hp
    obtain ⟨p, C₁, hC₁, hp1, hn1, hr1⟩ := treeLeavesAux_dtSeq_subset' C _ _ _ hp
    have hsat_sub : ∀ {A B : Conjunction (Fin ((N * N) * (1 + bitWidth N)))} {x},
        A.pos ⊆ B.pos → A.neg ⊆ B.neg → B.Satisfies x → A.Satisfies x :=
      fun hp hn hx => ⟨fun i hi => hx.1 i (hp hi), fun j hj => hx.2 j (hn hj)⟩
    obtain ⟨hp01, hn01⟩ := treeLeavesAux_subset C (querySodNode hN u) (C₁, p) hC₁
    have hfix_u : ∀ x, C₁.Satisfies x → decodeSodActive x u = p.1 ∧ decodeSodSucc hN x u = p.2 := by
      intro x hx
      have hev := (treeLeavesAux_eval C (querySodNode hN u) (C₁, p) hC₁ x hx).2
      rw [eval_querySodNode] at hev
      exact Prod.mk.inj hev
    have hC₁_vars : ∀ idx ∈ C₁.vars, idx ∈ C.vars ∨ sodNodeOfIdx idx = u := by
      intro idx hidx
      have hsub := treeLeavesAux_dtQueryList_sub _ _ _ C C₁ p hC₁ hidx
      rcases Finset.mem_union.mp hsub with hC | hq
      · exact Or.inl hC
      · rw [List.mem_toFinset, List.mem_cons, List.mem_map] at hq
        rcases hq with rfl | ⟨b, _, rfl⟩
        · exact Or.inr (by simp [sodNodeOfIdx, sodActiveIdx])
        · exact Or.inr (by simp [sodNodeOfIdx, sodSuccIdx])
    have hC₁_nodes : C₁.vars.image sodNodeOfIdx ⊆ insert u (C.vars.image sodNodeOfIdx) := by
      intro z hz
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hz
      rcases hC₁_vars idx hidx with hC | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC)
      · exact Finset.mem_insert.mpr (Or.inl heq)
    let found1 := if found0.isSome then found0
      else if p.1 && decide (thr ≤ u.1.val) then some u else none
    have hfound1 : ∀ w, found1 = some w → thr ≤ w.1.val ∧
        ∀ x, C₁.Satisfies x → decodeSodActive x w = true := by
      intro w hw
      dsimp only [found1] at hw
      by_cases h0 : found0.isSome
      · simp only [h0, ↓reduceIte] at hw
        obtain ⟨hrow, hact⟩ := hfound0 w hw
        exact ⟨hrow, fun x hx => hact x (hsat_sub hp01 hn01 hx)⟩
      · have h0f : found0.isSome = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hw
        by_cases hc : (p.1 && decide (thr ≤ u.1.val)) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hw; subst hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨hc.2, fun x hx => (hfix_u x hx).1.trans hc.1⟩
        · simp only [hc, ↓reduceIte, reduceCtorEq] at hw
    by_cases hlt : u.1.val + 1 < N
    · simp only [hlt, ↓reduceDIte] at hr1
      let next : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, p.2)
      obtain ⟨actNext, C₂, hC₂, hp2, hn2, hr2⟩ := treeLeavesAux_dtSeq_subset' C₁ _ _ _ hr1
      obtain ⟨hp12, hn12⟩ := treeLeavesAux_subset C₁ (querySodActive next) (C₂, actNext) hC₂
      have hfix_next : ∀ x, C₂.Satisfies x → decodeSodActive x next = actNext := by
        intro x hx
        have hev := (treeLeavesAux_eval C₁ (querySodActive next) (C₂, actNext) hC₂ x hx).2
        rwa [eval_querySodActive] at hev
      have hC₂_vars : ∀ idx ∈ C₂.vars, idx ∈ C₁.vars ∨ idx = sodActiveIdx next := by
        intro idx hidx
        unfold querySodActive at hC₂
        rw [treeLeavesAux_node] at hC₂
        split_ifs at hC₂
        · simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq] at hC₂
          rw [← hC₂.1]; exact Or.inl hidx
        · simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq] at hC₂
          rw [← hC₂.1]; exact Or.inl hidx
        · rcases List.mem_append.mp hC₂ with h0 | h1
          · simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq] at h0
            rw [h0.1, Conjunction.vars_extend] at hidx
            simp only [Finset.mem_insert] at hidx
            dsimp only [next]; tauto
          · simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq] at h1
            rw [h1.1, Conjunction.vars_extend] at hidx
            simp only [Finset.mem_insert] at hidx
            dsimp only [next]; tauto
      have hC₂_nodes : C₂.vars.image sodNodeOfIdx ⊆
          insert next (insert u (C.vars.image sodNodeOfIdx)) := by
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hz
        rcases hC₂_vars idx hidx with h1 | rfl
        · exact Finset.mem_insert_of_mem (hC₁_nodes (Finset.mem_image_of_mem _ h1))
        · exact Finset.mem_insert.mpr (Or.inl (by simp [sodNodeOfIdx, sodActiveIdx]))
      let found2 := if found1.isSome then found1
        else if actNext && decide (thr ≤ u.1.val + 1) then some next else none
      have hfound2 : ∀ w, found2 = some w → thr ≤ w.1.val ∧
          ∀ x, C₂.Satisfies x → decodeSodActive x w = true := by
        intro w hw
        dsimp only [found2] at hw
        by_cases h1 : found1.isSome
        · simp only [h1, ↓reduceIte] at hw
          obtain ⟨hrow, hact⟩ := hfound1 w hw
          exact ⟨hrow, fun x hx => hact x (hsat_sub hp12 hn12 hx)⟩
        · have h1f : found1.isSome = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hw
          by_cases hc : (actNext && decide (thr ≤ u.1.val + 1)) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hw; subst hw
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨hc.2, fun x hx => (hfix_next x hx).trans hc.1⟩
          · simp only [hc, ↓reduceIte, reduceCtorEq] at hw
      obtain ⟨ih_some, ih_none⟩ := ih found2 C₂ hfound2 hr2
      refine ⟨ih_some, fun hnone => ?_⟩
      -- If `found = none`, then `found2` must ALSO be `none` (since `found2 = some w → found = some
      -- w`!)
      have hfound2_none : found2 = none := by
        cases hf2 : found2 with
        | none => rfl
        | some w =>
          exfalso
          have hpres : ∀ (ws : List (Fin N × Fin N)) (f0 : Option (Fin N × Fin N))
              (A B : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) (f : Option (Fin N × Fin N)),
              f0.isSome → (B, f) ∈ treeLeavesAux A (sodCompletePhase1 hN thr ws f0) → f = f0 := by
            intro ws
            induction ws with
            | nil =>
              intro f0 A B f _ h
              simp only [sodCompletePhase1, treeLeavesAux_leaf, List.mem_singleton,
                Prod.mk.injEq] at h
              exact h.2
            | cons a ar iha =>
              intro f0 A B f hf0 h
              unfold sodCompletePhase1 at h
              obtain ⟨q, A₁, _, _, _, ha1⟩ := treeLeavesAux_dtSeq_subset' A _ _ _ h
              simp only [hf0, ↓reduceIte] at ha1
              split_ifs at ha1
              · obtain ⟨_, A₂, _, _, _, ha2⟩ := treeLeavesAux_dtSeq_subset' A₁ _ _ _ ha1
                exact iha f0 A₂ B f hf0 ha2
              · exact iha f0 A₁ B f hf0 ha1
          have hfeq := hpres rest found2 C₂ C' found (by simp [hf2]) hr2
          rw [hnone, hf2] at hfeq; cases hfeq
      have hfound1_none : found1 = none := by
        dsimp only [found2] at hfound2_none
        by_cases h1 : found1.isSome
        · simp only [h1, ↓reduceIte] at hfound2_none; exact hfound2_none
        · cases h : found1 <;> simp_all
      have hp1_lt : p.1 = true → u.1.val < thr := by
        intro hp1t
        by_contra hge
        have hle : thr ≤ u.1.val := by omega
        dsimp only [found1] at hfound1_none
        by_cases h0 : found0.isSome
        · simp only [h0, ↓reduceIte] at hfound1_none
          rw [hfound1_none] at h0; simp at h0
        · simp [h0, hp1t, hle] at hfound1_none
      have hactN_lt : actNext = true → u.1.val + 1 < thr := by
        intro haN
        by_contra hge
        have hle : thr ≤ u.1.val + 1 := by omega
        dsimp only [found2] at hfound2_none
        simp [hfound1_none, haN, hle] at hfound2_none
      obtain ⟨hcard_r, hvars_r, hnodes_r⟩ := ih_none hnone
      refine ⟨?_, ?_, ?_⟩
      · have hle2 : (C₂.vars.image sodNodeOfIdx).card ≤ (C.vars.image sodNodeOfIdx).card + 2 :=
          (Finset.card_le_card hC₂_nodes).trans
            ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
        simp only [List.length_cons]; omega
      · intro idx hidx
        rcases hvars_r idx hidx with h2 | hr | ⟨w, hw, hltw, cw, rfl, hfw, htw⟩
        · rcases hC₂_vars idx h2 with h1 | rfl
          · rcases hC₁_vars idx h1 with hC | heq
            · exact Or.inl hC
            · exact Or.inr (Or.inl (by rw [heq]; exact List.mem_cons_self))
          · exact Or.inr (Or.inr ⟨u, List.mem_cons_self, hlt, p.2, rfl,
              fun x hx => (hfix_u x (hsat_sub hp1 hn1 hx)).2,
              fun x hx ha => hactN_lt ((hfix_next x (hsat_sub hp2 hn2 hx)).symm.trans ha)⟩)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hr))
        · exact Or.inr (Or.inr ⟨w, List.mem_cons_of_mem _ hw, hltw, cw, rfl, hfw, htw⟩)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · refine ⟨p.1, p.2, fun x hx => hfix_u x (hsat_sub hp1 hn1 hx), hp1_lt, fun hlt' => ?_⟩
          exact ⟨actNext, fun x hx => hfix_next x (hsat_sub hp2 hn2 hx), hactN_lt⟩
        · exact hnodes_r w hw'
    · -- `u` is on row `N - 1` (so `¬ u.1.val + 1 < N`)!
      simp only [hlt, ↓reduceDIte] at hr1
      obtain ⟨ih_some, ih_none⟩ := ih found1 C₁ hfound1 hr1
      refine ⟨ih_some, fun hnone => ?_⟩
      have hfound1_none : found1 = none := by
        cases hf1 : found1 with
        | none => rfl
        | some w =>
          exfalso
          have hpres : ∀ (ws : List (Fin N × Fin N)) (f0 : Option (Fin N × Fin N))
              (A B : Conjunction (Fin ((N * N) * (1 + bitWidth N)))) (f : Option (Fin N × Fin N)),
              f0.isSome → (B, f) ∈ treeLeavesAux A (sodCompletePhase1 hN thr ws f0) → f = f0 := by
            intro ws
            induction ws with
            | nil =>
              intro f0 A B f _ h
              simp only [sodCompletePhase1, treeLeavesAux_leaf, List.mem_singleton,
                Prod.mk.injEq] at h
              exact h.2
            | cons a ar iha =>
              intro f0 A B f hf0 h
              unfold sodCompletePhase1 at h
              obtain ⟨q, A₁, _, _, _, ha1⟩ := treeLeavesAux_dtSeq_subset' A _ _ _ h
              simp only [hf0, ↓reduceIte] at ha1
              split_ifs at ha1
              · obtain ⟨_, A₂, _, _, _, ha2⟩ := treeLeavesAux_dtSeq_subset' A₁ _ _ _ ha1
                exact iha f0 A₂ B f hf0 ha2
              · exact iha f0 A₁ B f hf0 ha1
          have hfeq := hpres rest found1 C₁ C' found (by simp [hf1]) hr1
          rw [hnone, hf1] at hfeq; cases hfeq
      have hp1_lt : p.1 = true → u.1.val < thr := by
        intro hp1t
        by_contra hge
        have hle : thr ≤ u.1.val := by omega
        dsimp only [found1] at hfound1_none
        by_cases h0 : found0.isSome
        · simp only [h0, ↓reduceIte] at hfound1_none
          rw [hfound1_none] at h0; simp at h0
        · simp [h0, hp1t, hle] at hfound1_none
      obtain ⟨hcard_r, hvars_r, hnodes_r⟩ := ih_none hnone
      refine ⟨?_, ?_, ?_⟩
      · have hle1 : (C₁.vars.image sodNodeOfIdx).card ≤ (C.vars.image sodNodeOfIdx).card + 1 :=
          (Finset.card_le_card hC₁_nodes).trans (Finset.card_insert_le _ _)
        simp only [List.length_cons]; omega
      · intro idx hidx
        rcases hvars_r idx hidx with h1 | hr | ⟨w, hw, hltw, cw, rfl, hfw, htw⟩
        · rcases hC₁_vars idx h1 with hC | heq
          · exact Or.inl hC
          · exact Or.inr (Or.inl (by rw [heq]; exact List.mem_cons_self))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hr))
        · exact Or.inr (Or.inr ⟨w, List.mem_cons_of_mem _ hw, hltw, cw, rfl, hfw, htw⟩)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨p.1, p.2, fun x hx => hfix_u x (hsat_sub hp1 hn1 hx), hp1_lt,
            fun hlt' => False.elim (hlt hlt')⟩
        · exact hnodes_r w hw'

/-- Partial grid state for the `SoD_N` adversary. -/
structure SodState (N : ℕ) where
  /-- Known active-bit assignments `a_u ∈ {none, some false, some true}` per grid node. -/
  active : Fin N × Fin N → Option Bool
  /-- Known successor-column assignments `s_u ∈ Option (Fin N)` per grid node. -/
  succ : Fin N × Fin N → Option (Fin N)

/-- Set of grid nodes touched (either active bit or successor pointer fixed) by `P`. -/
@[expose] noncomputable def SodState.touched {N : ℕ} (P : SodState N) : Finset (Fin N × Fin N) :=
  by
    classical
    exact Finset.univ.filter fun u => (P.active u).isSome ∨ (P.succ u).isSome

theorem SodState.mem_touched_iff {N : ℕ} (P : SodState N) (u : Fin N × Fin N) :
    u ∈ P.touched ↔ (P.active u).isSome ∨ (P.succ u).isSome := by
  classical
  simp [SodState.touched]

/-- Invariant for an adversary `SodState` keeping all active nodes strictly above `rowBound`
and avoiding any sink. -/
@[expose] def SodState.Valid {N : ℕ} (hN : 0 < N) (rowBound : ℕ) (P : SodState N) : Prop :=
  P.active (⟨0, hN⟩, ⟨0, hN⟩) ≠ some false ∧
  (∀ u, (P.succ u).isSome → (P.active u).isSome) ∧
  (∀ u, P.active u = some true → u.1.val < rowBound) ∧
  (∀ u c, P.active u = some true → P.succ u = some c →
    ∀ hlt : u.1.val + 1 < N, P.active (⟨u.1.val + 1, hlt⟩, c) = some true)

/-- Encode full grid active bits `act` and successor pointers `suc` into a flat `SoD_N` string. -/
@[expose] def sodEncodeGrid {N : ℕ} (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N) :
    Fin ((N * N) * (1 + bitWidth N)) → Bool :=
  fun idx =>
    let p1 := finProdFinEquiv.symm idx
    let u := finProdFinEquiv.symm p1.1
    if h0 : p1.2.val = 0 then act u
    else encodeFin (suc u) ⟨p1.2.val - 1, by omega⟩

theorem sodEncodeGrid_succIdx {N : ℕ} (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N)
    (u : Fin N × Fin N) (b : Fin (bitWidth N)) :
    sodEncodeGrid act suc (sodSuccIdx u b) = encodeFin (suc u) b := by
  simp [sodEncodeGrid, sodSuccIdx]

theorem decodeSodActive_encodeGrid {N : ℕ} (act : Fin N × Fin N → Bool)
    (suc : Fin N × Fin N → Fin N) (u : Fin N × Fin N) :
    decodeSodActive (sodEncodeGrid act suc) u = act u := by
  simp [decodeSodActive, sodEncodeGrid, sodActiveIdx]

theorem decodeSodSucc_encodeGrid {N : ℕ} (hN : 0 < N) (act : Fin N × Fin N → Bool)
    (suc : Fin N × Fin N → Fin N) (u : Fin N × Fin N) :
    decodeSodSucc hN (sodEncodeGrid act suc) u = suc u := by
  unfold decodeSodSucc sodEncodeGrid sodSuccIdx
  have hb : (fun b : Fin (bitWidth N) =>
      let p1 := finProdFinEquiv.symm
        (finProdFinEquiv (finProdFinEquiv u, (⟨b.val + 1, by omega⟩ : Fin (1 + bitWidth N))))
      let u' := finProdFinEquiv.symm p1.1
      if h0 : p1.2.val = 0 then act u' else encodeFin (suc u') ⟨p1.2.val - 1, by omega⟩) =
      encodeFin (suc u) := by
    funext b
    simp only [Equiv.symm_apply_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
  rw [hb, decodeFin_encodeFin hN]

/-- Elementary exponential dominance: for any `A, c, m : ℕ`, there exists `n₀ ≥ m` such that
`A * n ^ c < 2 ^ n` for all `n ≥ n₀`. -/
theorem exists_poly_lt_two_pow_for_all (A c m : ℕ) :
    ∃ n₀ ≥ m, ∀ n ≥ n₀, A * n ^ c < 2 ^ n := by
  have hkle : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j < 2
      · have hj1 : j = 1 := by omega
        subst hj1; decide
      · have := ih (by omega); rw [pow_succ']; omega
  have hlin : ∀ t : ℕ, ∃ k ≥ 2, t * k + 1 < 2 ^ k := by
    intro t
    induction t with
    | zero => exact ⟨2, le_rfl, by decide⟩
    | succ t ih =>
      obtain ⟨k, hk2, hk⟩ := ih
      refine ⟨k + 2, by omega, ?_⟩
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      have h2t : 2 * t ≤ t * k := by rw [Nat.mul_comm 2 t]; exact Nat.mul_le_mul_left t hk2
      have hstep : (t + 1) * (k + 2) + 1 = (t * k + 1) + 2 * t + (k + 2) := by ring
      have := hkle k hk2; omega
  have hgrow : ∀ n : ℕ, 2 * c ≤ n → (n + 1) ^ c ≤ 2 * n ^ c := by
    intro n hn
    by_cases hc : c = 0
    · subst hc; simp
    · have haux : ∀ k ≤ c, (n + 1) ^ k * (2 * c - k) ≤ 2 * c * n ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have hstep : (n + 1) * (2 * c - (k + 1)) ≤ n * (2 * c - k) := by
            have hsub : 2 * c - k = (2 * c - (k + 1)) + 1 := by omega
            have hle : 2 * c - (k + 1) ≤ n := by omega
            rw [hsub]; nlinarith
          calc (n + 1) ^ (k + 1) * (2 * c - (k + 1))
              = (n + 1) ^ k * ((n + 1) * (2 * c - (k + 1))) := by rw [pow_succ]; ring
            _ ≤ (n + 1) ^ k * (n * (2 * c - k)) := Nat.mul_le_mul_left _ hstep
            _ = n * ((n + 1) ^ k * (2 * c - k)) := by ring
            _ ≤ n * (2 * c * n ^ k) := Nat.mul_le_mul_left _ h1
            _ = 2 * c * n ^ (k + 1) := by rw [pow_succ]; ring
      have hc_le := haux c le_rfl
      have hsub : 2 * c - c = c := by omega
      rw [hsub] at hc_le
      have hmul : (n + 1) ^ c * c ≤ (2 * n ^ c) * c := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨k0, hk2, hk⟩ := hlin (A + c + m + 2 * c + 2)
  let k := max k0 (m + 2 * c + 2)
  have hk_ge : k0 ≤ k := le_max_left _ _
  have hbase : A * (2 ^ k) ^ c < 2 ^ (2 ^ k) := by
    have hk_lt : A + c * k < 2 ^ k := by
      have hstep_k : ∀ j, k0 ≤ j → (A + c + 1) * j + 1 < 2 ^ j := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => simp; nlinarith
        | succ d ih =>
          have h1 := ih (by omega)
          have h2 : 2 ^ (k0 + (d + 1)) = 2 * 2 ^ (k0 + d) := by rw [← Nat.add_assoc, pow_succ']
          have h3 : (A + c + 1) * (k0 + (d + 1)) + 1 =
              ((A + c + 1) * (k0 + d) + 1) + (A + c + 1) := by ring
          have h4 : A + c + 1 ≤ (A + c + 1) * (k0 + d) + 1 := by nlinarith
          omega
      have := hstep_k k hk_ge
      have hk1 : 1 ≤ k := by omega
      nlinarith
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    calc A * (2 ^ k) ^ c ≤ 2 ^ A * 2 ^ (k * c) := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ hA
      _ = 2 ^ (A + k * c) := (pow_add 2 _ _).symm
      _ < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by omega) (by rw [Nat.mul_comm]; omega)
  refine ⟨2 ^ k, ?_, fun n hn => ?_⟩
  · have : k < 2 ^ k := Nat.lt_two_pow_self
    have : m ≤ k := le_trans (by omega : m ≤ m + 2 * c + 2) (le_max_right _ _)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      have hprev := ih (by omega)
      have hge : 2 * c ≤ 2 ^ k + d := by
        have : k < 2 ^ k := Nat.lt_two_pow_self
        have : 2 * c ≤ k := le_trans (by omega : 2 * c ≤ m + 2 * c + 2) (le_max_right _ _)
        omega
      have hg := hgrow (2 ^ k + d) hge
      rw [← Nat.add_assoc, pow_succ']
      calc A * (2 ^ k + d + 1) ^ c ≤ A * (2 * (2 ^ k + d) ^ c) := Nat.mul_le_mul_left A hg
        _ = 2 * (A * (2 ^ k + d) ^ c) := by ring
        _ < 2 * 2 ^ (2 ^ k + d) := Nat.mul_lt_mul_of_pos_left hprev (by omega)

end Papers.arxiv_2401_12604
