module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.NFBDD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Normalization Helpers and Append-Only DAG Builder (Lemma 1 Infrastructure)

Provides reachability, liveness (`0`-reduction), `∨`-flattening, and a pure append-only `RawDAG`
builder with separated validity invariants (`RawDAG.IsValid`) supporting `1`-completion and
alternation padding for `Papers.arxiv_2406_16515.MakeComplete`
(Lemma 1, `lemma:makeComplete`, `main.tex:170-181`).

## Main definitions

* `Papers.arxiv_2406_16515.NBDD.reachableSet`: nodes reachable from `B.source`.
* `Papers.arxiv_2406_16515.NBDD.isLive`: bottom-up satisfiability check (`0`-reduction).
* `Papers.arxiv_2406_16515.NBDD.orHitsOne`, `NBDD.orDecChildren`: `∨`-flattening and `1`-sink
  absorption.
* `Papers.arxiv_2406_16515.NBDD.RawDAG`, `RawDAG.IsValid`: append-only normalized DAG builder.

## Main results

* `Papers.arxiv_2406_16515.NBDD.card_reachableSet_le_size_add_one`: at most `|B| + 1` reachable
  nodes.
* `Papers.arxiv_2406_16515.NBDD.isLive_eq_true_iff`: `isLive` characterizes satisfiable nodes.
* `Papers.arxiv_2406_16515.NBDD.orDecChildren_eval_and_nonempty`: flattened decision children
  preserve semantics.
* `Papers.arxiv_2406_16515.NBDD.RawDAG.padDecisionList_spec`: variable-set padding preserves
  validity, semantics, and the `O(n)` per-node edge bound.
-/

public section

namespace Papers.arxiv_2406_16515

open Finset

namespace NBDD

variable {n : ℕ}

/-! ### Reachable nodes and liveness (`0`-reduction) -/

/-- The set of nodes reachable from `B.source` (including `B.source`). -/
@[expose]
def reachableSet (B : NBDD n) : Finset (Fin B.numNodes) :=
  insert B.source (B.descendants B.source)

/-- Every child of a reachable node is reachable. -/
theorem mem_reachableSet_of_child (B : NBDD n) {q c : Fin B.numNodes}
    (hq : q ∈ B.reachableSet) (hc : c ∈ (B.kind q).children) : c ∈ B.reachableSet := by
  rw [reachableSet, Finset.mem_insert] at hq ⊢
  right
  rcases hq with rfl | hdesc
  · exact B.mem_descendants_of_mem_children hc
  · exact B.mem_descendants_trans hdesc (B.mem_descendants_of_mem_children hc)

/-- Any strict descendant of a reachable node is reachable. -/
theorem mem_reachableSet_of_descendant (B : NBDD n) {q d : Fin B.numNodes}
    (hq : q ∈ B.reachableSet) (hd : d ∈ B.descendants q) : d ∈ B.reachableSet := by
  rw [reachableSet, Finset.mem_insert] at hq ⊢
  rcases hq with rfl | hqdesc
  · exact Or.inr hd
  · exact Or.inr (B.mem_descendants_trans hqdesc hd)

private theorem exists_parent_of_mem_descendants (B : NBDD n) {u : Fin B.numNodes}
    (hu : u ∈ B.descendants B.source) :
    ∃ p ∈ B.reachableSet, u ∈ (B.kind p).children := by
  suffices ∀ (q : Fin B.numNodes), q ∈ B.reachableSet → u ∈ B.descendants q →
      ∃ p ∈ B.reachableSet, u ∈ (B.kind p).children from
    this B.source (Finset.mem_insert_self _ _) hu
  intro q hq huq
  induction hqv : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqv
    obtain ⟨c, hc, huc⟩ := (B.mem_descendants_iff q u).mp huq
    rcases huc with rfl | huc
    · exact ⟨q, hq, hc⟩
    · exact ih c.val (B.isDag q c hc) c (B.mem_reachableSet_of_child hq hc) huc rfl

/-- The number of reachable nodes is at most `B.size + 1`. -/
theorem card_reachableSet_le_size_add_one (B : NBDD n) :
    B.reachableSet.card ≤ B.size + 1 := by
  classical
  have hsub : B.descendants B.source ⊆
      B.reachableSet.biUnion (fun p => (B.kind p).children.toFinset) := by
    intro u hu
    obtain ⟨p, hp, hup⟩ := B.exists_parent_of_mem_descendants hu
    exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hup⟩
  have hcard_desc : (B.descendants B.source).card ≤ B.size := by
    calc (B.descendants B.source).card
        ≤ (B.reachableSet.biUnion fun p => (B.kind p).children.toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ B.reachableSet, ((B.kind p).children.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ B.reachableSet, (B.kind p).outDegree :=
          Finset.sum_le_sum fun p _ =>
            (List.toFinset_card_le _).trans_eq (NodeKind.length_children_eq_outDegree _)
      _ ≤ ∑ p : Fin B.numNodes, (B.kind p).outDegree :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  calc B.reachableSet.card
      ≤ (B.descendants B.source).card + 1 := Finset.card_insert_le _ _
    _ ≤ B.size + 1 := Nat.add_le_add_right hcard_desc 1

/-- Bottom-up liveness check: whether node `q` has at least one accepting path (`0`-reduction). -/
def isLive (B : NBDD n) (q : Fin B.numNodes) : Bool :=
  match h : B.kind q with
  | .sink0 => false
  | .sink1 => true
  | .decision _ q1 q0 =>
    have hlt1 : q1.val < q.val := B.isDag q q1 (by rw [h]; simp)
    have hlt0 : q0.val < q.val := B.isDag q q0 (by rw [h]; simp)
    isLive B q1 || isLive B q0
  | .orNode cs =>
    cs.attach.any fun ⟨c, hc⟩ =>
      have hlt : c.val < q.val := B.isDag q c (by rw [h]; exact hc)
      isLive B c
termination_by q.val

private theorem any_attach_eq' {α : Type*} (l : List α) (f : α → Bool) :
    (l.attach.any fun x => f x.1) = l.any f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.any_cons, List.any_map]
    exact congrArg (f a || ·) ih

@[simp]
theorem isLive_zeroSink (B : NBDD n) : B.isLive B.zeroSink = false := by
  rw [isLive]
  split <;> rename_i h <;> rw [B.kind_zeroSink] at h <;> cases h

@[simp]
theorem isLive_oneSink (B : NBDD n) : B.isLive B.oneSink = true := by
  rw [isLive]
  split <;> rename_i h <;> rw [B.kind_oneSink] at h <;> cases h

/-- Unfolding `isLive` at a decision node. -/
theorem isLive_decision (B : NBDD n) {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) :
    B.isLive q = (B.isLive q1 || B.isLive q0) := by
  conv_lhs => rw [isLive]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  rfl

/-- Unfolding `isLive` at a `∨`-node. -/
theorem isLive_orNode (B : NBDD n) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) :
    B.isLive q = cs.any B.isLive := by
  conv_lhs => rw [isLive]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  exact any_attach_eq' cs B.isLive

/-- In a free nFBDD, `B.isLive q = true` if and only if `q` has at least one model. -/
theorem isLive_eq_true_iff (B : NBDD n) (hfree : B.IsFree) (q : Fin B.numNodes) :
    B.isLive q = true ↔ ∃ α : Fin n → Bool, B.evalNode q α = true := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 =>
      rw [(B.sink0_iff q).mp hk, B.isLive_zeroSink]
      simp
    | sink1 =>
      rw [(B.sink1_iff q).mp hk, B.isLive_oneSink]
      exact ⟨fun _ => ⟨fun _ => false, B.evalNode_oneSink _⟩, fun _ => rfl⟩
    | decision x q1 q0 =>
      rw [B.isLive_decision hk, Bool.or_eq_true]
      have h1lt : q1.val < q.val := B.isDag q q1 (by rw [hk]; simp)
      have h0lt : q0.val < q.val := B.isDag q q0 (by rw [hk]; simp)
      have ih1 := ih q1.val h1lt q1 rfl
      have ih0 := ih q0.val h0lt q0 rfl
      have ⟨hx1, hx0⟩ := hfree q x q1 q0 hk
      constructor
      · rintro (h1 | h0)
        · obtain ⟨α, hα⟩ := ih1.mp h1
          refine ⟨Function.update α x true, ?_⟩
          rw [B.evalNode_decision hk]
          simp only [Function.update_self, ↓reduceIte]
          rw [← hα]
          exact B.evalNode_congr_var q1 fun y hy => by
            have hyne : y ≠ x := fun h => hx1 (h ▸ hy)
            simp [Function.update, hyne]
        · obtain ⟨α, hα⟩ := ih0.mp h0
          refine ⟨Function.update α x false, ?_⟩
          rw [B.evalNode_decision hk]
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
          rw [← hα]
          exact B.evalNode_congr_var q0 fun y hy => by
            have hyne : y ≠ x := fun h => hx0 (h ▸ hy)
            simp [Function.update, hyne]
      · rintro ⟨α, hα⟩
        rw [B.evalNode_decision hk] at hα
        cases hax : α x with
        | true =>
          simp only [hax, ↓reduceIte] at hα
          exact Or.inl (ih1.mpr ⟨α, hα⟩)
        | false =>
          simp only [hax, Bool.false_eq_true, ↓reduceIte] at hα
          exact Or.inr (ih0.mpr ⟨α, hα⟩)
    | orNode cs =>
      rw [B.isLive_orNode hk, List.any_eq_true]
      constructor
      · rintro ⟨c, hc, hlc⟩
        have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
        obtain ⟨α, hα⟩ := (ih c.val hlt c rfl).mp hlc
        exact ⟨α, by rw [B.evalNode_orNode hk, List.any_eq_true]; exact ⟨c, hc, hα⟩⟩
      · rintro ⟨α, hα⟩
        rw [B.evalNode_orNode hk, List.any_eq_true] at hα
        obtain ⟨c, hc, hev⟩ := hα
        have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
        exact ⟨c, hc, (ih c.val hlt c rfl).mpr ⟨α, hev⟩⟩

/-- Dead nodes evaluate to `false` on every assignment. -/
theorem evalNode_eq_false_of_not_isLive (B : NBDD n) (hfree : B.IsFree) {q : Fin B.numNodes}
    (hdead : B.isLive q = false) (α : Fin n → Bool) : B.evalNode q α = false := by
  cases h : B.evalNode q α with
  | false => rfl
  | true =>
    have hlive : B.isLive q = true := (B.isLive_eq_true_iff hfree q).mpr ⟨α, h⟩
    rw [hdead] at hlive
    cases hlive

/-! ### Stage 2: `∨`-flattening and `1`-sink absorption -/

/-- Whether node `q` reaches the `1`-sink purely through `∨`-node transitions. -/
def orHitsOne (B : NBDD n) (q : Fin B.numNodes) : Bool :=
  match h : B.kind q with
  | .sink0 => false
  | .sink1 => true
  | .decision _ _ _ => false
  | .orNode cs =>
    cs.attach.any fun ⟨c, hc⟩ =>
      have hlt : c.val < q.val := B.isDag q c (by rw [h]; exact hc)
      B.isLive c && orHitsOne B c
termination_by q.val

/-- The deduplicated list of live decision-node children reachable from `q` via `∨`-node edges. -/
def orDecChildren (B : NBDD n) (q : Fin B.numNodes) : List (Fin B.numNodes) :=
  match h : B.kind q with
  | .sink0 => []
  | .sink1 => []
  | .decision _ _ _ => if B.isLive q then [q] else []
  | .orNode cs =>
    (cs.attach.flatMap fun ⟨c, hc⟩ =>
      have hlt : c.val < q.val := B.isDag q c (by rw [h]; exact hc)
      if B.isLive c then orDecChildren B c else []).dedup
termination_by q.val

private theorem flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f a ++ ·) ih

/-- Unfolding `orHitsOne` at a `∨`-node. -/
theorem orHitsOne_orNode (B : NBDD n) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) :
    B.orHitsOne q = cs.any fun c => B.isLive c && B.orHitsOne c := by
  conv_lhs => rw [orHitsOne]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  exact any_attach_eq' cs (fun c => B.isLive c && B.orHitsOne c)

/-- Unfolding `orHitsOne` at a decision node. -/
theorem orHitsOne_decision (B : NBDD n) {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) : B.orHitsOne q = false := by
  conv_lhs => rw [orHitsOne]
  split <;> rename_i h <;> rw [hk] at h <;> cases h

@[simp]
theorem orHitsOne_oneSink (B : NBDD n) : B.orHitsOne B.oneSink = true := by
  rw [orHitsOne]
  split <;> rename_i h <;> rw [B.kind_oneSink] at h <;> cases h

@[simp]
theorem orHitsOne_zeroSink (B : NBDD n) : B.orHitsOne B.zeroSink = false := by
  rw [orHitsOne]
  split <;> rename_i h <;> rw [B.kind_zeroSink] at h <;> cases h

/-- Unfolding `orDecChildren` at a decision node. -/
theorem orDecChildren_decision (B : NBDD n) {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) :
    B.orDecChildren q = if B.isLive q then [q] else [] := by
  conv_lhs => rw [orDecChildren]
  split <;> rename_i h <;> rw [hk] at h <;> cases h

/-- Unfolding `orDecChildren` at a `∨`-node. -/
theorem orDecChildren_orNode (B : NBDD n) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) :
    B.orDecChildren q =
      (cs.flatMap fun c => if B.isLive c then B.orDecChildren c else []).dedup := by
  conv_lhs => rw [orDecChildren]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  exact congrArg List.dedup
    (flatMap_attach_eq cs fun c => if B.isLive c then B.orDecChildren c else [])

/-- If `orHitsOne q = true`, then `q` evaluates to `true` on every assignment. -/
theorem evalNode_eq_true_of_orHitsOne (B : NBDD n) (q : Fin B.numNodes)
    (h1 : B.orHitsOne q = true) (α : Fin n → Bool) : B.evalNode q α = true := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 => rw [(B.sink0_iff q).mp hk, B.orHitsOne_zeroSink] at h1; cases h1
    | sink1 => rw [(B.sink1_iff q).mp hk, B.evalNode_oneSink]
    | decision x q1 q0 => rw [B.orHitsOne_decision hk] at h1; cases h1
    | orNode cs =>
      rw [B.orHitsOne_orNode hk, List.any_eq_true] at h1
      obtain ⟨c, hc, hlc⟩ := h1
      simp only [Bool.and_eq_true] at hlc
      rw [B.evalNode_orNode hk, List.any_eq_true]
      exact ⟨c, hc, ih c.val (B.isDag q c (by rw [hk]; exact hc)) c hlc.2 rfl⟩

/-- Properties of every element of `orDecChildren q`. -/
theorem mem_orDecChildren_spec (B : NBDD n) (q d : Fin B.numNodes)
    (hd : d ∈ B.orDecChildren q) :
    B.isLive d = true ∧ (B.kind d).isDecision = true ∧
      (d = q ∨ d ∈ B.descendants q) ∧ B.var d ⊆ B.var q := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 =>
      rw [orDecChildren] at hd
      split at hd <;> rename_i h <;> rw [hk] at h <;> cases h
      simp at hd
    | sink1 =>
      rw [orDecChildren] at hd
      split at hd <;> rename_i h <;> rw [hk] at h <;> cases h
      simp at hd
    | decision x q1 q0 =>
      rw [B.orDecChildren_decision hk] at hd
      split_ifs at hd with hl
      · simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨hl, by simp [hk], Or.inl rfl, Subset.rfl⟩
      · simp at hd
    | orNode cs =>
      rw [B.orDecChildren_orNode hk, List.mem_dedup, List.mem_flatMap] at hd
      obtain ⟨c, hc, hdc⟩ := hd
      split_ifs at hdc with hlc
      · have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
        obtain ⟨hld, hdec, hcd, hvar⟩ := ih c.val hlt c hdc rfl
        have hdesc : d ∈ B.descendants q :=
          (B.mem_descendants_iff q d).mpr ⟨c, by rw [hk]; exact hc, hcd⟩
        exact ⟨hld, hdec, Or.inr hdesc,
          hvar.trans (B.var_subset_of_mem_children (by rw [hk]; exact hc))⟩
      · simp at hdc

/-- When `q` is a `∨`-node, every element of `orDecChildren q` is a strict descendant of `q`. -/
theorem mem_descendants_of_mem_orDecChildren_orNode (B : NBDD n) {q d : Fin B.numNodes}
    {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs) (hd : d ∈ B.orDecChildren q) :
    d ∈ B.descendants q := by
  obtain ⟨_, hdec, hEq | hdesc, _⟩ := B.mem_orDecChildren_spec q d hd
  · subst hEq; simp [hk] at hdec
  · exact hdesc

/-- When `q` is live and `orHitsOne q = false`, `orDecChildren q` is nonempty and semantically
equivalent to `q`. -/
theorem orDecChildren_eval_and_nonempty (B : NBDD n) (hfree : B.IsFree) (q : Fin B.numNodes)
    (hlive : B.isLive q = true) (hno1 : B.orHitsOne q = false) :
    B.orDecChildren q ≠ [] ∧
      ∀ α : Fin n → Bool, B.evalNode q α = (B.orDecChildren q).any fun d => B.evalNode d α := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 => rw [(B.sink0_iff q).mp hk, B.isLive_zeroSink] at hlive; cases hlive
    | sink1 => rw [(B.sink1_iff q).mp hk, B.orHitsOne_oneSink] at hno1; cases hno1
    | decision x q1 q0 =>
      rw [B.orDecChildren_decision hk, ite_eq_left hlive]
      exact ⟨by simp, fun α => by simp⟩
    | orNode cs =>
      rw [B.orDecChildren_orNode hk]
      have hno1_c : ∀ c ∈ cs, B.isLive c = true → B.orHitsOne c = false := by
        intro c hc hlc
        cases h1 : B.orHitsOne c with
        | false => rfl
        | true =>
          have : B.orHitsOne q = true := by
            rw [B.orHitsOne_orNode hk, List.any_eq_true]
            exact ⟨c, hc, by simp [hlc, h1]⟩
          rw [hno1] at this; cases this
      constructor
      · intro hempty
        rw [B.isLive_orNode hk, List.any_eq_true] at hlive
        obtain ⟨c, hc, hlc⟩ := hlive
        have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
        have hne := (ih c.val hlt c hlc (hno1_c c hc hlc) rfl).1
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
        have hmem : d ∈ (cs.flatMap fun c => if B.isLive c then B.orDecChildren c else []).dedup :=
          List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨c, hc, by simp [hlc, hd]⟩)
        rw [hempty] at hmem
        simp at hmem
      · intro α
        rw [B.evalNode_orNode hk]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_dedup, List.mem_flatMap]
        constructor
        · rintro ⟨c, hc, hev⟩
          have hlc : B.isLive c = true := (B.isLive_eq_true_iff hfree c).mpr ⟨α, hev⟩
          have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
          have hceval := (ih c.val hlt c hlc (hno1_c c hc hlc) rfl).2 α
          rw [hev] at hceval
          obtain ⟨d, hd, hdev⟩ := List.any_eq_true.mp hceval.symm
          exact ⟨d, ⟨c, hc, by simp [hlc, hd]⟩, hdev⟩
        · rintro ⟨d, ⟨c, hc, hd⟩, hdev⟩
          split_ifs at hd with hlc
          · have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
            have hceval := (ih c.val hlt c hlc (hno1_c c hc hlc) rfl).2 α
            refine ⟨c, hc, ?_⟩
            rw [hceval, List.any_eq_true]
            exact ⟨d, hd, hdev⟩
          · simp at hd

/-- `orDecChildren q` has length at most `B.reachableSet.card` for any reachable `∨`-node `q`. -/
theorem length_orDecChildren_le (B : NBDD n) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (hq : q ∈ B.reachableSet) :
    (B.orDecChildren q).length ≤ B.reachableSet.card := by
  have hnodup : (B.orDecChildren q).Nodup := by
    rw [B.orDecChildren_orNode hk]
    exact List.nodup_dedup _
  have hsub : (B.orDecChildren q).toFinset ⊆ B.reachableSet := by
    intro d hd
    have hd' := List.mem_toFinset.mp hd
    have hdesc := B.mem_descendants_of_mem_orDecChildren_orNode hk hd'
    rw [reachableSet, Finset.mem_insert] at hq ⊢
    rcases hq with rfl | hqdesc
    · exact Or.inr hdesc
    · exact Or.inr (B.mem_descendants_trans hqdesc hdesc)
  calc (B.orDecChildren q).length
      = (B.orDecChildren q).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ B.reachableSet.card := Finset.card_le_card hsub

/-! ### Stage 3 & 4: Pure append-only `RawDAG` builder with separated validity invariants -/

/-- Raw `ℕ`-indexed node kind used during bottom-up DAG construction before sealing into `NBDD`. -/
inductive RawKind (n : ℕ) : Type
  /-- Raw `0`-sink. -/
  | sink0 : RawKind n
  /-- Raw `1`-sink. -/
  | sink1 : RawKind n
  /-- Raw decision node `ite(x, child1, child0)`. -/
  | decision (x : Fin n) (child1 child0 : ℕ) : RawKind n
  /-- Raw `∨`-node with ordered children. -/
  | orNode (children : List ℕ) : RawKind n
  deriving DecidableEq

/-- Children list of a `RawKind`. -/
@[expose]
def RawKind.children {n : ℕ} : RawKind n → List ℕ
  | .sink0 => []
  | .sink1 => []
  | .decision _ q1 q0 => [q1, q0]
  | .orNode cs => cs

/-- Out-degree of a `RawKind`. -/
@[expose]
def RawKind.outDegree {n : ℕ} : RawKind n → ℕ
  | .sink0 => 0
  | .sink1 => 0
  | .decision _ _ _ => 2
  | .orNode cs => cs.length

/-- Whether a `RawKind` is a decision node. -/
@[expose]
def RawKind.isDecision {n : ℕ} : RawKind n → Bool
  | .decision _ _ _ => true
  | _ => false

/-- Whether a `RawKind` is a `∨`-node. -/
@[expose]
def RawKind.isOr {n : ℕ} : RawKind n → Bool
  | .orNode _ => true
  | _ => false

/-- Whether a `RawKind` is a sink. -/
@[expose]
def RawKind.isSink {n : ℕ} : RawKind n → Bool
  | .sink0 => true
  | .sink1 => true
  | _ => false

@[simp]
theorem RawKind.children_sink0 {n : ℕ} : (RawKind.sink0 : RawKind n).children = [] := rfl

@[simp]
theorem RawKind.children_sink1 {n : ℕ} : (RawKind.sink1 : RawKind n).children = [] := rfl

@[simp]
theorem RawKind.children_decision {n : ℕ} (x : Fin n) (q1 q0 : ℕ) :
    (RawKind.decision x q1 q0 : RawKind n).children = [q1, q0] := rfl

@[simp]
theorem RawKind.children_orNode {n : ℕ} (cs : List ℕ) :
    (RawKind.orNode cs : RawKind n).children = cs := rfl

@[simp]
theorem RawKind.outDegree_sink0 {n : ℕ} : (RawKind.sink0 : RawKind n).outDegree = 0 := rfl

@[simp]
theorem RawKind.outDegree_sink1 {n : ℕ} : (RawKind.sink1 : RawKind n).outDegree = 0 := rfl

@[simp]
theorem RawKind.outDegree_decision {n : ℕ} (x : Fin n) (q1 q0 : ℕ) :
    (RawKind.decision x q1 q0 : RawKind n).outDegree = 2 := rfl

@[simp]
theorem RawKind.outDegree_orNode {n : ℕ} (cs : List ℕ) :
    (RawKind.orNode cs : RawKind n).outDegree = cs.length := rfl

@[simp]
theorem RawKind.isOr_sink0 {n : ℕ} : (RawKind.sink0 : RawKind n).isOr = false := rfl

@[simp]
theorem RawKind.isOr_sink1 {n : ℕ} : (RawKind.sink1 : RawKind n).isOr = false := rfl

@[simp]
theorem RawKind.isOr_decision {n : ℕ} (x : Fin n) (q1 q0 : ℕ) :
    (RawKind.decision x q1 q0 : RawKind n).isOr = false := rfl

@[simp]
theorem RawKind.isOr_orNode {n : ℕ} (cs : List ℕ) :
    (RawKind.orNode cs : RawKind n).isOr = true := rfl

@[simp]
theorem RawKind.isSink_sink0 {n : ℕ} : (RawKind.sink0 : RawKind n).isSink = true := rfl

@[simp]
theorem RawKind.isSink_sink1 {n : ℕ} : (RawKind.sink1 : RawKind n).isSink = true := rfl

@[simp]
theorem RawKind.isSink_decision {n : ℕ} (x : Fin n) (q1 q0 : ℕ) :
    (RawKind.decision x q1 q0 : RawKind n).isSink = false := rfl

@[simp]
theorem RawKind.isSink_orNode {n : ℕ} (cs : List ℕ) :
    (RawKind.orNode cs : RawKind n).isSink = false := rfl

/-- Pure append-only DAG data (nodes and their recorded variable sets). -/
@[ext]
structure RawDAG (n : ℕ) : Type where
  /-- List of raw nodes in topological order (`0 = sink0`, `1 = sink1`). -/
  nodes : List (RawKind n)
  /-- Variable set `var(i)` of each node `i`. -/
  nodeVar : List (Finset (Fin n))

namespace RawDAG

/-- Node kind at index `i` (defaulting to `.sink0` out of bounds). -/
@[expose]
def kindAt {n : ℕ} (G : RawDAG n) (i : ℕ) : RawKind n :=
  G.nodes.getD i .sink0

/-- Recorded variable set at index `i` (defaulting to `∅` out of bounds). -/
@[expose]
def varAt {n : ℕ} (G : RawDAG n) (i : ℕ) : Finset (Fin n) :=
  G.nodeVar.getD i ∅

/-- Total edge count of a `RawDAG`. -/
@[expose]
def edgeCount {n : ℕ} (G : RawDAG n) : ℕ :=
  (G.nodes.map RawKind.outDegree).sum

/-- `edgeCount` written as a finite sum over `Fin G.nodes.length`. -/
theorem edgeCount_eq_sum_fin {n : ℕ} (G : RawDAG n) :
    G.edgeCount = ∑ v : Fin G.nodes.length, (G.nodes[v.val]'v.isLt).outDegree := by
  unfold edgeCount
  have haux : ∀ (l : List (RawKind n)),
      (∑ i : Fin l.length, (l[i.val]'i.isLt).outDegree) = (l.map RawKind.outDegree).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      change (∑ i : Fin (t.length + 1), ((a :: t)[i.val]'i.isLt).outDegree) = _
      rw [Fin.sum_univ_succ]
      simp [List.map_cons, List.sum_cons, ih]
  exact (haux G.nodes).symm

/-- Initial `RawDAG` containing only `0`-sink (`0`) and `1`-sink (`1`). -/
@[expose]
def init (n : ℕ) : RawDAG n :=
  ⟨[.sink0, .sink1], [∅, ∅]⟩

/-- Append a decision node `ite(x, q1, q0)` with variable set `insert x V`. -/
@[expose]
def pushDecision {n : ℕ} (G : RawDAG n) (x : Fin n) (q1 q0 : ℕ) (V : Finset (Fin n)) : RawDAG n :=
  ⟨G.nodes ++ [.decision x q1 q0], G.nodeVar ++ [insert x V]⟩

/-- Append a `∨`-node with children `cs` and variable set `V`. -/
@[expose]
def pushOr {n : ℕ} (G : RawDAG n) (cs : List ℕ) (V : Finset (Fin n)) : RawDAG n :=
  ⟨G.nodes ++ [.orNode cs], G.nodeVar ++ [V]⟩

/-- Evaluation of node `i` inside `RawDAG n` (guarded by strict topological descent `c < i`). -/
def evalRaw {n : ℕ} (G : RawDAG n) (i : ℕ) (α : Fin n → Bool) : Bool :=
  match G.kindAt i with
  | .sink0 => false
  | .sink1 => true
  | .decision x q1 q0 =>
    if _ : q1 < i then
      if _ : q0 < i then
        if α x then evalRaw G q1 α else evalRaw G q0 α
      else false
    else false
  | .orNode cs =>
    cs.any fun c => if _ : c < i then evalRaw G c α else false
termination_by i

/-- Separated validity predicate on `RawDAG n`: topological DAG with unique sinks at `0, 1`,
and local read-once, `0`-reduced, alternating, and `1`-complete invariants. -/
structure IsValid {n : ℕ} (G : RawDAG n) : Prop where
  /-- Equal lengths of `nodeVar` and `nodes`. -/
  len_var : G.nodeVar.length = G.nodes.length
  /-- At least the two sinks exist. -/
  two_le : 2 ≤ G.nodes.length
  /-- Node `0` is `sink0`. -/
  h0 : G.kindAt 0 = .sink0
  /-- Node `1` is `sink1`. -/
  h1 : G.kindAt 1 = .sink1
  /-- `var(0) = ∅`. -/
  var0 : G.varAt 0 = ∅
  /-- `var(1) = ∅`. -/
  var1 : G.varAt 1 = ∅
  /-- Acyclicity: every edge points to a strictly smaller index. -/
  isDag : ∀ i < G.nodes.length, ∀ c ∈ (G.kindAt i).children, c < i
  /-- Unique `0`-sink at index `0`. -/
  sink0_only : ∀ i < G.nodes.length, G.kindAt i = .sink0 ↔ i = 0
  /-- Unique `1`-sink at index `1`. -/
  sink1_only : ∀ i < G.nodes.length, G.kindAt i = .sink1 ↔ i = 1
  /-- Local read-once invariant. -/
  localFree : ∀ i < G.nodes.length, ∀ x q1 q0,
    G.kindAt i = .decision x q1 q0 → x ∉ G.varAt q1 ∧ x ∉ G.varAt q0
  /-- Local `0`-reduced invariant. -/
  localZeroRed :
    (∀ i < G.nodes.length, ∀ x q1 q0,
      G.kindAt i = .decision x q1 q0 → ¬(q1 = 0 ∧ q0 = 0)) ∧
    (∀ i < G.nodes.length, ∀ cs, G.kindAt i = .orNode cs → cs ≠ [] ∧ 0 ∉ cs)
  /-- Local alternating invariant. -/
  localAlt :
    (∀ i < G.nodes.length, ∀ cs, G.kindAt i = .orNode cs →
      ∀ c ∈ cs, (G.kindAt c).isDecision = true) ∧
    (∀ i < G.nodes.length, ∀ x q1 q0, G.kindAt i = .decision x q1 q0 →
      ((G.kindAt q1).isOr = true ∨ (G.kindAt q1).isSink = true) ∧
      ((G.kindAt q0).isOr = true ∨ (G.kindAt q0).isSink = true))
  /-- Local `1`-complete variable-set invariant. -/
  localVar :
    (∀ i < G.nodes.length, ∀ x q1 q0, G.kindAt i = .decision x q1 q0 →
      G.varAt i = insert x (G.varAt q1 ∪ G.varAt q0) ∧
      (q1 ≠ 0 → G.varAt q1 = (G.varAt i).erase x) ∧
      (q0 ≠ 0 → G.varAt q0 = (G.varAt i).erase x)) ∧
    (∀ i < G.nodes.length, ∀ cs, G.kindAt i = .orNode cs →
      ∀ c ∈ cs, G.varAt c = G.varAt i)

/-- Extension relation: `G'` appends nodes after `G` without modifying existing entries. -/
structure Extends {n : ℕ} (G G' : RawDAG n) : Prop where
  /-- Length grows monotonically. -/
  len_le : G.nodes.length ≤ G'.nodes.length
  /-- Existing node kinds are unchanged. -/
  kindAt_eq : ∀ i < G.nodes.length, G'.kindAt i = G.kindAt i
  /-- Existing variable sets are unchanged. -/
  varAt_eq : ∀ i < G.nodes.length, G'.varAt i = G.varAt i

/-- Reflexivity of `Extends`. -/
theorem Extends.refl {n : ℕ} (G : RawDAG n) : G.Extends G :=
  ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Transitivity of `Extends`. -/
theorem Extends.trans {n : ℕ} {G₁ G₂ G₃ : RawDAG n}
    (h12 : G₁.Extends G₂) (h23 : G₂.Extends G₃) : G₁.Extends G₃ :=
  ⟨h12.len_le.trans h23.len_le,
    fun i hi => (h23.kindAt_eq i (hi.trans_le h12.len_le)).trans (h12.kindAt_eq i hi),
    fun i hi => (h23.varAt_eq i (hi.trans_le h12.len_le)).trans (h12.varAt_eq i hi)⟩

private theorem getD_append_singleton_lt {α : Type*} (l : List α) (a d : α) {i : ℕ}
    (hi : i < l.length) : (l ++ [a]).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_singleton_self {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- `init n` is a valid `RawDAG`. -/
theorem isValid_init (n : ℕ) : (init n).IsValid where
  len_var := rfl
  two_le := le_rfl
  h0 := rfl
  h1 := rfl
  var0 := rfl
  var1 := rfl
  isDag := by
    intro i hi c hc
    match i with
    | 0 => simp [init, kindAt, RawKind.children] at hc
    | 1 => simp [init, kindAt, RawKind.children] at hc
    | i + 2 => simp [init] at hi
  sink0_only := by
    intro i hi
    match i with
    | 0 => simp [init, kindAt]
    | 1 => simp [init, kindAt]
    | i + 2 => simp [init] at hi
  sink1_only := by
    intro i hi
    match i with
    | 0 => simp [init, kindAt]
    | 1 => simp [init, kindAt]
    | i + 2 => simp [init] at hi
  localFree := by
    intro i hi x q1 q0 h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi
  localZeroRed := ⟨by
    intro i hi x q1 q0 h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi,
    by
    intro i hi cs h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi⟩
  localAlt := ⟨by
    intro i hi cs h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi,
    by
    intro i hi x q1 q0 h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi⟩
  localVar := ⟨by
    intro i hi x q1 q0 h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi,
    by
    intro i hi cs h
    match i with
    | 0 => simp [init, kindAt] at h
    | 1 => simp [init, kindAt] at h
    | i + 2 => simp [init] at hi⟩

@[simp]
theorem edgeCount_init (n : ℕ) : (init n).edgeCount = 0 := by
  simp [init, edgeCount, RawKind.outDegree]

/-- Evaluation at `0`-sink is `false`. -/
theorem evalRaw_zero {n : ℕ} {G : RawDAG n} (hG : G.IsValid) (α : Fin n → Bool) :
    G.evalRaw 0 α = false := by
  rw [evalRaw, hG.h0]

/-- Evaluation at `1`-sink is `true`. -/
theorem evalRaw_one {n : ℕ} {G : RawDAG n} (hG : G.IsValid) (α : Fin n → Bool) :
    G.evalRaw 1 α = true := by
  rw [evalRaw, hG.h1]

/-- Unfolding `evalRaw` at a valid decision node. -/
theorem evalRaw_decision {n : ℕ} {G : RawDAG n} (hG : G.IsValid) {i : ℕ} (hi : i < G.nodes.length)
    {x : Fin n} {q1 q0 : ℕ} (hk : G.kindAt i = .decision x q1 q0) (α : Fin n → Bool) :
    G.evalRaw i α = if α x then G.evalRaw q1 α else G.evalRaw q0 α := by
  have h1 : q1 < i := hG.isDag i hi q1 (by rw [hk]; simp [RawKind.children])
  have h0 : q0 < i := hG.isDag i hi q0 (by rw [hk]; simp [RawKind.children])
  conv_lhs => rw [evalRaw]
  simp only [hk, h1, h0, ↓reduceDIte]

/-- Unfolding `evalRaw` at a valid `∨`-node. -/
theorem evalRaw_orNode {n : ℕ} {G : RawDAG n} (hG : G.IsValid) {i : ℕ} (hi : i < G.nodes.length)
    {cs : List ℕ} (hk : G.kindAt i = .orNode cs) (α : Fin n → Bool) :
    G.evalRaw i α = cs.any fun c => G.evalRaw c α := by
  conv_lhs => rw [evalRaw]
  simp only [hk]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    have hlt : c < i := hG.isDag i hi c (by rw [hk]; exact hc)
    simp only [hlt, ↓reduceDIte] at h
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    have hlt : c < i := hG.isDag i hi c (by rw [hk]; exact hc)
    exact ⟨c, hc, by simp only [hlt, ↓reduceDIte]; exact h⟩

/-- Evaluation of existing nodes is invariant under `Extends`. -/
theorem Extends.evalRaw_eq {n : ℕ} {G G' : RawDAG n} (hG : G.IsValid) (hG' : G'.IsValid)
    (hext : G.Extends G') (i : ℕ) (hi : i < G.nodes.length) (α : Fin n → Bool) :
    G'.evalRaw i α = G.evalRaw i α := by
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    have hkeq := hext.kindAt_eq k hi
    cases hk : G.kindAt k with
    | sink0 =>
      have hk0 : k = 0 := (hG.sink0_only k hi).mp hk
      subst hk0
      rw [evalRaw_zero hG', evalRaw_zero hG]
    | sink1 =>
      have hk1 : k = 1 := (hG.sink1_only k hi).mp hk
      subst hk1
      rw [evalRaw_one hG', evalRaw_one hG]
    | decision x q1 q0 =>
      have h1lt : q1 < k := hG.isDag k hi q1 (by rw [hk]; simp [RawKind.children])
      have h0lt : q0 < k := hG.isDag k hi q0 (by rw [hk]; simp [RawKind.children])
      rw [evalRaw_decision hG' (hi.trans_le hext.len_le) (hkeq.trans hk),
        evalRaw_decision hG hi hk, ih q1 h1lt (h1lt.trans hi), ih q0 h0lt (h0lt.trans hi)]
    | orNode cs =>
      rw [evalRaw_orNode hG' (hi.trans_le hext.len_le) (hkeq.trans hk),
        evalRaw_orNode hG hi hk]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨c, hc, h⟩
        have hlt : c < k := hG.isDag k hi c (by rw [hk]; exact hc)
        exact ⟨c, hc, (ih c hlt (hlt.trans hi)).symm ▸ h⟩
      · rintro ⟨c, hc, h⟩
        have hlt : c < k := hG.isDag k hi c (by rw [hk]; exact hc)
        exact ⟨c, hc, (ih c hlt (hlt.trans hi)) ▸ h⟩

/-! ### `pushDecision` and `pushOr` specification lemmas -/

/-- `pushDecision` extends `G` and appends the new decision node at index `G.nodes.length`. -/
theorem pushDecision_props {n : ℕ} {G : RawDAG n} (hG : G.IsValid)
    (x : Fin n) (q1 q0 : ℕ) (V : Finset (Fin n)) :
    let G' := G.pushDecision x q1 q0 V
    G.Extends G' ∧
    G'.nodes.length = G.nodes.length + 1 ∧
    G'.kindAt G.nodes.length = .decision x q1 q0 ∧
    G'.varAt G.nodes.length = insert x V ∧
    G'.edgeCount = G.edgeCount + 2 := by
  refine ⟨⟨by simp [pushDecision],
      fun i hi => getD_append_singleton_lt _ _ _ hi,
      fun i hi => getD_append_singleton_lt _ _ _ (hG.len_var.symm ▸ hi)⟩,
    by simp [pushDecision],
    getD_append_singleton_self _ _ _,
    by rw [varAt, pushDecision, ← hG.len_var]; exact getD_append_singleton_self _ _ _,
    by simp [pushDecision, edgeCount, RawKind.outDegree]⟩

/-- `pushDecision` preserves `RawDAG.IsValid`. -/
theorem isValid_pushDecision {n : ℕ} {G : RawDAG n} (hG : G.IsValid)
    (x : Fin n) (q1 q0 : ℕ) (hq1 : q1 < G.nodes.length) (hq0 : q0 < G.nodes.length)
    (hne : ¬(q1 = 0 ∧ q0 = 0))
    (halt1 : (G.kindAt q1).isOr = true ∨ (G.kindAt q1).isSink = true)
    (halt0 : (G.kindAt q0).isOr = true ∨ (G.kindAt q0).isSink = true)
    (V : Finset (Fin n)) (hxV : x ∉ V)
    (hV1 : q1 ≠ 0 → G.varAt q1 = V) (hV0 : q0 ≠ 0 → G.varAt q0 = V) :
    (G.pushDecision x q1 q0 V).IsValid := by
  obtain ⟨hExt, hlen, hkind_new, hvar_new, _⟩ := pushDecision_props hG x q1 q0 V
  set G' := G.pushDecision x q1 q0 V
  have hV_union : G.varAt q1 ∪ G.varAt q0 = V := by
    by_cases h1 : q1 = 0
    · have h0 : q0 ≠ 0 := fun h0 => hne ⟨h1, h0⟩
      rw [h1, hG.var0, Finset.empty_union, hV0 h0]
    · by_cases h0 : q0 = 0
      · rw [h0, hG.var0, Finset.union_empty, hV1 h1]
      · rw [hV1 h1, hV0 h0, Finset.union_idempotent]
  have hx1 : x ∉ G.varAt q1 := by
    by_cases h1 : q1 = 0
    · rw [h1, hG.var0]; simp
    · rw [hV1 h1]; exact hxV
  have hx0 : x ∉ G.varAt q0 := by
    by_cases h0 : q0 = 0
    · rw [h0, hG.var0]; simp
    · rw [hV0 h0]; exact hxV
  refine
    { len_var := by simp [G', pushDecision, hG.len_var]
      two_le := by have := hG.two_le; omega
      h0 := (hExt.kindAt_eq 0 (by have := hG.two_le; omega)).trans hG.h0
      h1 := (hExt.kindAt_eq 1 (by have := hG.two_le; omega)).trans hG.h1
      var0 := (hExt.varAt_eq 0 (by have := hG.two_le; omega)).trans hG.var0
      var1 := (hExt.varAt_eq 1 (by have := hG.two_le; omega)).trans hG.var1
      isDag := ?_
      sink0_only := ?_
      sink1_only := ?_
      localFree := ?_
      localZeroRed := ⟨?_, ?_⟩
      localAlt := ⟨?_, ?_⟩
      localVar := ⟨?_, ?_⟩ }
  · intro i hi c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hc; exact hG.isDag i hlt c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hc
      simp only [RawKind.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  · intro i hi
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt]; exact hG.sink0_only i hlt
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new]; have := hG.two_le
      simp only [reduceCtorEq, false_iff]; omega
  · intro i hi
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt]; exact hG.sink1_only i hlt
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new]; have := hG.two_le
      simp only [reduceCtorEq, false_iff]; omega
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.varAt_eq a ha, hExt.varAt_eq b hb]
      exact hG.localFree i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
      rw [hExt.varAt_eq q1 hq1, hExt.varAt_eq q0 hq0]
      exact ⟨hx1, hx0⟩
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk; exact hG.localZeroRed.1 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk; exact hne
  · intro i hi cs hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk; exact hG.localZeroRed.2 i hlt cs hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi cs hk c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have hclt : c < G.nodes.length := (hG.isDag i hlt c (by rw [hk]; exact hc)).trans hlt
      rw [hExt.kindAt_eq c hclt]; exact hG.localAlt.1 i hlt cs hk c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.kindAt_eq a ha, hExt.kindAt_eq b hb]; exact hG.localAlt.2 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
      rw [hExt.kindAt_eq q1 hq1, hExt.kindAt_eq q0 hq0]; exact ⟨halt1, halt0⟩
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.varAt_eq i hlt, hExt.varAt_eq a ha, hExt.varAt_eq b hb]
      exact hG.localVar.1 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
      rw [hvar_new, hExt.varAt_eq q1 hq1, hExt.varAt_eq q0 hq0, hV_union, Finset.erase_insert hxV]
      exact ⟨rfl, hV1, hV0⟩
  · intro i hi cs hk c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have hclt : c < G.nodes.length := (hG.isDag i hlt c (by rw [hk]; exact hc)).trans hlt
      rw [hExt.varAt_eq i hlt, hExt.varAt_eq c hclt]
      exact hG.localVar.2 i hlt cs hk c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk

/-- `pushOr` extends `G` and appends the new `∨`-node at index `G.nodes.length`. -/
theorem pushOr_props {n : ℕ} {G : RawDAG n} (hG : G.IsValid)
    (cs : List ℕ) (V : Finset (Fin n)) :
    let G' := G.pushOr cs V
    G.Extends G' ∧
    G'.nodes.length = G.nodes.length + 1 ∧
    G'.kindAt G.nodes.length = .orNode cs ∧
    G'.varAt G.nodes.length = V ∧
    G'.edgeCount = G.edgeCount + cs.length := by
  refine ⟨⟨by simp [pushOr],
      fun i hi => getD_append_singleton_lt _ _ _ hi,
      fun i hi => getD_append_singleton_lt _ _ _ (hG.len_var.symm ▸ hi)⟩,
    by simp [pushOr],
    getD_append_singleton_self _ _ _,
    by rw [varAt, pushOr, ← hG.len_var]; exact getD_append_singleton_self _ _ _,
    by simp [pushOr, edgeCount, RawKind.outDegree]⟩

/-- `pushOr` preserves `RawDAG.IsValid`. -/
theorem isValid_pushOr {n : ℕ} {G : RawDAG n} (hG : G.IsValid)
    (cs : List ℕ) (hne : cs ≠ []) (hbound : ∀ c ∈ cs, c < G.nodes.length)
    (hdec : ∀ c ∈ cs, (G.kindAt c).isDecision = true)
    (V : Finset (Fin n)) (hV : ∀ c ∈ cs, G.varAt c = V) :
    (G.pushOr cs V).IsValid := by
  obtain ⟨hExt, hlen, hkind_new, hvar_new, _⟩ := pushOr_props hG cs V
  set G' := G.pushOr cs V
  have hno0 : 0 ∉ cs := by
    intro h0; have hd := hdec 0 h0; rw [hG.h0] at hd; simp [RawKind.isDecision] at hd
  refine
    { len_var := by simp [G', pushOr, hG.len_var]
      two_le := by have := hG.two_le; omega
      h0 := (hExt.kindAt_eq 0 (by have := hG.two_le; omega)).trans hG.h0
      h1 := (hExt.kindAt_eq 1 (by have := hG.two_le; omega)).trans hG.h1
      var0 := (hExt.varAt_eq 0 (by have := hG.two_le; omega)).trans hG.var0
      var1 := (hExt.varAt_eq 1 (by have := hG.two_le; omega)).trans hG.var1
      isDag := ?_
      sink0_only := ?_
      sink1_only := ?_
      localFree := ?_
      localZeroRed := ⟨?_, ?_⟩
      localAlt := ⟨?_, ?_⟩
      localVar := ⟨?_, ?_⟩ }
  · intro i hi c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hc; exact hG.isDag i hlt c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hc; exact hbound c hc
  · intro i hi
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt]; exact hG.sink0_only i hlt
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new]; have := hG.two_le
      simp only [reduceCtorEq, false_iff]; omega
  · intro i hi
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt]; exact hG.sink1_only i hlt
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new]; have := hG.two_le
      simp only [reduceCtorEq, false_iff]; omega
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.varAt_eq a ha, hExt.varAt_eq b hb]; exact hG.localFree i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk; exact hG.localZeroRed.1 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi cs' hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk; exact hG.localZeroRed.2 i hlt cs' hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk; exact ⟨hne, hno0⟩
  · intro i hi cs' hk c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have hclt : c < G.nodes.length := (hG.isDag i hlt c (by rw [hk]; exact hc)).trans hlt
      rw [hExt.kindAt_eq c hclt]; exact hG.localAlt.1 i hlt cs' hk c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
      rw [hExt.kindAt_eq c (hbound c hc)]; exact hdec c hc
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.kindAt_eq a ha, hExt.kindAt_eq b hb]; exact hG.localAlt.2 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi y a b hk
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have ha : a < G.nodes.length :=
        (hG.isDag i hlt a (by rw [hk]; simp [RawKind.children])).trans hlt
      have hb : b < G.nodes.length :=
        (hG.isDag i hlt b (by rw [hk]; simp [RawKind.children])).trans hlt
      rw [hExt.varAt_eq i hlt, hExt.varAt_eq a ha, hExt.varAt_eq b hb]
      exact hG.localVar.1 i hlt y a b hk
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
  · intro i hi cs' hk c hc
    by_cases hlt : i < G.nodes.length
    · rw [hExt.kindAt_eq i hlt] at hk
      have hclt : c < G.nodes.length := (hG.isDag i hlt c (by rw [hk]; exact hc)).trans hlt
      rw [hExt.varAt_eq i hlt, hExt.varAt_eq c hclt]
      exact hG.localVar.2 i hlt cs' hk c hc
    · have heq : i = G.nodes.length := by omega
      subst heq; rw [hkind_new] at hk; cases hk
      rw [hvar_new, hExt.varAt_eq c (hbound c hc)]; exact hV c hc

/-! ### Pure padding functions and their specification theorems -/

/-- Pad a non-`0`-sink `orNode`/`sink1` node `u` by adding alternating `ite(x, ·, ·)` and
1-child `∨`-nodes for each `x ∈ xs`. -/
def padToOr {n : ℕ} (G : RawDAG n) (u : ℕ) : List (Fin n) → RawDAG n × ℕ
  | [] => (G, u)
  | x :: rest =>
    let V0 := G.varAt u
    let d := G.nodes.length
    let G1 := G.pushDecision x u u V0
    let o := G1.nodes.length
    let G2 := G1.pushOr [d] (insert x V0)
    padToOr G2 o rest

/-- Specification of `padToOr`. -/
theorem padToOr_spec {n : ℕ} (xs : List (Fin n)) (G : RawDAG n) (u : ℕ)
    (hG : G.IsValid) (hu : u < G.nodes.length) (hu0 : u ≠ 0)
    (halt : (G.kindAt u).isOr = true ∨ (G.kindAt u).isSink = true)
    (hnodup : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ G.varAt u) :
    let res := padToOr G u xs
    res.1.IsValid ∧ G.Extends res.1 ∧ res.2 < res.1.nodes.length ∧ res.2 ≠ 0 ∧
    ((res.1.kindAt res.2).isOr = true ∨ (res.1.kindAt res.2).isSink = true) ∧
    res.1.varAt res.2 = G.varAt u ∪ xs.toFinset ∧
    (∀ α, res.1.evalRaw res.2 α = G.evalRaw u α) ∧
    res.1.edgeCount ≤ G.edgeCount + 3 * xs.length := by
  induction xs generalizing G u with
  | nil =>
    exact ⟨hG, Extends.refl G, hu, hu0, halt, by simp [padToOr], fun _ => rfl, by simp [padToOr]⟩
  | cons x rest ih =>
    have hnd := List.nodup_cons.mp hnodup
    have hxV0 : x ∉ G.varAt u := hdisj x List.mem_cons_self
    let V0 := G.varAt u
    let d := G.nodes.length
    let G1 := G.pushDecision x u u V0
    obtain ⟨hExt1, hlen1, hd_kind, hd_var, hd_edge⟩ := pushDecision_props hG x u u V0
    have hG1 : G1.IsValid :=
      isValid_pushDecision hG x u u hu hu (fun h => hu0 h.1) halt halt V0 hxV0
        (fun _ => rfl) (fun _ => rfl)
    have hd_lt : d < G1.nodes.length := by dsimp only [d, G1]; omega
    have hd_eval : ∀ α, G1.evalRaw d α = G.evalRaw u α := fun α => by
      rw [evalRaw_decision hG1 hd_lt hd_kind, hExt1.evalRaw_eq hG hG1 u hu α]
      cases α x <;> rfl
    let o := G1.nodes.length
    let G2 := G1.pushOr [d] (insert x V0)
    obtain ⟨hExt2, hlen2, ho_kind, ho_var, ho_edge⟩ := pushOr_props hG1 [d] (insert x V0)
    have hG2 : G2.IsValid :=
      isValid_pushOr hG1 [d] (by simp)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hd_lt)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; rw [hd_kind]; rfl)
        (insert x V0)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hd_var)
    have ho_lt : o < G2.nodes.length := by dsimp only [o, G2]; omega
    have ho_ne0 : o ≠ 0 := by have := hG1.two_le; dsimp only [o]; omega
    have ho_eval : ∀ α, G2.evalRaw o α = G.evalRaw u α := fun α => by
      rw [evalRaw_orNode hG2 ho_lt ho_kind]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hExt2.evalRaw_eq hG1 hG2 d hd_lt α, hd_eval α]
    have hdisj_rest : ∀ y ∈ rest, y ∉ G2.varAt o := by
      intro y hy
      rw [ho_var, Finset.mem_insert]
      rintro (rfl | hyV0)
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyV0
    have hrec := ih G2 o hG2 ho_lt ho_ne0 (Or.inl (by rw [ho_kind]; rfl)) hnd.2 hdisj_rest
    rcases hrec with ⟨hGv, hExtR, hltR, hne0R, haltR, hvarR, hevalR, hedgeR⟩
    simp only [padToOr]
    refine ⟨hGv, (hExt1.trans hExt2).trans hExtR, hltR, hne0R, haltR, ?_,
      fun α => (hevalR α).trans (ho_eval α), ?_⟩
    · rw [hvarR, ho_var]
      ext z
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    · simp only [List.length_cons, List.length_nil, Nat.zero_add] at ho_edge ⊢
      exact hedgeR.trans (by rw [ho_edge, hd_edge]; omega)

/-- Wrap a decision node in a 1-child `∨`-node if needed, then pad with `xs`. -/
def ensureOrAndPad {n : ℕ} (G : RawDAG n) (u : ℕ) (xs : List (Fin n)) : RawDAG n × ℕ :=
  if (G.kindAt u).isDecision = true then
    let o := G.nodes.length
    let G1 := G.pushOr [u] (G.varAt u)
    padToOr G1 o xs
  else
    padToOr G u xs

/-- Specification of `ensureOrAndPad`. -/
theorem ensureOrAndPad_spec {n : ℕ} (G : RawDAG n) (u : ℕ) (xs : List (Fin n))
    (hG : G.IsValid) (hu : u < G.nodes.length) (hu0 : u ≠ 0)
    (hnodup : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ G.varAt u) :
    let res := ensureOrAndPad G u xs
    res.1.IsValid ∧ G.Extends res.1 ∧ res.2 < res.1.nodes.length ∧ res.2 ≠ 0 ∧
    ((res.1.kindAt res.2).isOr = true ∨ (res.1.kindAt res.2).isSink = true) ∧
    res.1.varAt res.2 = G.varAt u ∪ xs.toFinset ∧
    (∀ α, res.1.evalRaw res.2 α = G.evalRaw u α) ∧
    res.1.edgeCount ≤ G.edgeCount + 3 * xs.length + 1 := by
  dsimp only [ensureOrAndPad]
  split_ifs with hdec
  · let o := G.nodes.length
    let G1 := G.pushOr [u] (G.varAt u)
    obtain ⟨hExt1, hlen1, ho_kind, ho_var, ho_edge⟩ := pushOr_props hG [u] (G.varAt u)
    have hG1 : G1.IsValid :=
      isValid_pushOr hG [u] (by simp)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hu)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hdec)
        (G.varAt u)
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; rfl)
    have ho_lt : o < G1.nodes.length := by dsimp only [o, G1]; omega
    have ho_ne0 : o ≠ 0 := by have := hG.two_le; dsimp only [o]; omega
    have ho_eval : ∀ α, G1.evalRaw o α = G.evalRaw u α := fun α => by
      rw [evalRaw_orNode hG1 ho_lt ho_kind]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      exact hExt1.evalRaw_eq hG hG1 u hu α
    have hdisj1 : ∀ x ∈ xs, x ∉ G1.varAt o := by rw [ho_var]; exact hdisj
    obtain ⟨hGv, hExtR, hltR, hne0R, haltR, hvarR, hevalR, hedgeR⟩ :=
      padToOr_spec xs G1 o hG1 ho_lt ho_ne0 (Or.inl (by rw [ho_kind]; rfl)) hnodup hdisj1
    refine ⟨hGv, hExt1.trans hExtR, hltR, hne0R, haltR, by rw [hvarR, ho_var],
      fun α => (hevalR α).trans (ho_eval α), ?_⟩
    simp only [List.length_singleton] at ho_edge
    exact hedgeR.trans (by rw [ho_edge]; omega)
  · have halt : (G.kindAt u).isOr = true ∨ (G.kindAt u).isSink = true := by
      cases hku : G.kindAt u with
      | sink0 => exact Or.inr rfl
      | sink1 => exact Or.inr rfl
      | orNode _ => exact Or.inl rfl
      | decision _ _ _ => simp [hku, RawKind.isDecision] at hdec
    obtain ⟨hGv, hExtR, hltR, hne0R, haltR, hvarR, hevalR, hedgeR⟩ :=
      padToOr_spec xs G u hG hu hu0 halt hnodup hdisj
    exact ⟨hGv, hExtR, hltR, hne0R, haltR, hvarR, hevalR, by omega⟩

/-- Pad a decision node `u` with `xs` so that the result is again a decision node. -/
def padDecisionToDecision {n : ℕ} (G : RawDAG n) (u : ℕ) : List (Fin n) → RawDAG n × ℕ
  | [] => (G, u)
  | x :: rest =>
    let r := ensureOrAndPad G u rest
    let d := r.1.nodes.length
    (r.1.pushDecision x r.2 r.2 (r.1.varAt r.2), d)

/-- Specification of `padDecisionToDecision`. -/
theorem padDecisionToDecision_spec {n : ℕ} (G : RawDAG n) (u : ℕ) (xs : List (Fin n))
    (hG : G.IsValid) (hu : u < G.nodes.length) (hdec : (G.kindAt u).isDecision = true)
    (hnodup : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ G.varAt u) :
    let res := padDecisionToDecision G u xs
    res.1.IsValid ∧ G.Extends res.1 ∧ res.2 < res.1.nodes.length ∧
    (res.1.kindAt res.2).isDecision = true ∧
    res.1.varAt res.2 = G.varAt u ∪ xs.toFinset ∧
    (∀ α, res.1.evalRaw res.2 α = G.evalRaw u α) ∧
    res.1.edgeCount ≤ G.edgeCount + 3 * xs.length := by
  cases xs with
  | nil =>
    exact ⟨hG, Extends.refl G, hu, hdec, by simp [padDecisionToDecision], fun _ => rfl,
      by simp [padDecisionToDecision]⟩
  | cons x rest =>
    have hnd := List.nodup_cons.mp hnodup
    have hu0 : u ≠ 0 := by
      intro h0; subst h0; rw [hG.h0] at hdec; simp [RawKind.isDecision] at hdec
    have hdisj_rest : ∀ y ∈ rest, y ∉ G.varAt u :=
      fun y hy => hdisj y (List.mem_cons_of_mem x hy)
    let r := ensureOrAndPad G u rest
    obtain ⟨hGr, hExtR, hltR, hne0R, haltR, hvarR, hevalR, hedgeR⟩ :=
      ensureOrAndPad_spec G u rest hG hu hu0 hnd.2 hdisj_rest
    have hxVw : x ∉ r.1.varAt r.2 := by
      rw [hvarR, Finset.mem_union, List.mem_toFinset]
      rintro (hxu | hxrest)
      · exact hdisj x List.mem_cons_self hxu
      · exact hnd.1 hxrest
    let d := r.1.nodes.length
    let G2 := r.1.pushDecision x r.2 r.2 (r.1.varAt r.2)
    obtain ⟨hExt2, hlen2, hd_kind, hd_var, hd_edge⟩ :=
      pushDecision_props hGr x r.2 r.2 (r.1.varAt r.2)
    have hG2 : G2.IsValid :=
      isValid_pushDecision hGr x r.2 r.2 hltR hltR (fun h => hne0R h.1) haltR haltR
        (r.1.varAt r.2) hxVw (fun _ => rfl) (fun _ => rfl)
    have hd_lt : d < G2.nodes.length := by
      change r.1.nodes.length < (r.1.pushDecision x r.2 r.2 (r.1.varAt r.2)).nodes.length
      rw [hlen2]
      exact Nat.lt_succ_self _
    simp only [padDecisionToDecision]
    refine ⟨hG2, hExtR.trans hExt2, hd_lt, by rw [hd_kind]; rfl, ?_, ?_, ?_⟩
    · rw [hd_var, hvarR]
      ext z
      simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union]
      tauto
    · intro α
      rw [evalRaw_decision hG2 hd_lt hd_kind, hExt2.evalRaw_eq hGr hG2 r.2 hltR α, hevalR α]
      cases α x <;> rfl
    · simp only [List.length_cons]
      rw [hd_edge]
      omega

/-- Pad a list of decision-node indices in `G` up to a common variable set `V`. -/
def padDecisionList {n : ℕ} (G : RawDAG n) (V : Finset (Fin n)) : List ℕ → RawDAG n × List ℕ
  | [] => (G, [])
  | d :: rest =>
    let miss : List (Fin n) := (V \ G.varAt d).sort (· ≤ ·)
    let r1 := padDecisionToDecision G d miss
    let r2 := padDecisionList r1.1 V rest
    (r2.1, r1.2 :: r2.2)

/-- Specification of `padDecisionList`. -/
theorem padDecisionList_spec {n : ℕ} (ds : List ℕ) (G : RawDAG n) (V : Finset (Fin n))
    (hG : G.IsValid) (hbound : ∀ d ∈ ds, d < G.nodes.length)
    (hdec : ∀ d ∈ ds, (G.kindAt d).isDecision = true)
    (hsub : ∀ d ∈ ds, G.varAt d ⊆ V) :
    let res := padDecisionList G V ds
    res.1.IsValid ∧ G.Extends res.1 ∧ res.2.length = ds.length ∧
    (∀ c ∈ res.2, c < res.1.nodes.length) ∧
    (∀ c ∈ res.2, (res.1.kindAt c).isDecision = true) ∧
    (∀ c ∈ res.2, res.1.varAt c = V) ∧
    (∀ α, (∃ d ∈ ds, G.evalRaw d α = true) ↔ (∃ c ∈ res.2, res.1.evalRaw c α = true)) ∧
    res.1.edgeCount ≤ G.edgeCount + 3 * n * ds.length := by
  induction ds generalizing G with
  | nil =>
    exact ⟨hG, Extends.refl G, rfl, fun _ h => by simp [padDecisionList] at h,
      fun _ h => by simp [padDecisionList] at h, fun _ h => by simp [padDecisionList] at h,
      fun _ => by simp [padDecisionList], by simp [padDecisionList]⟩
  | cons d rest ih =>
    have hd : d < G.nodes.length := hbound d List.mem_cons_self
    have hd_dec : (G.kindAt d).isDecision = true := hdec d List.mem_cons_self
    have hd_sub : G.varAt d ⊆ V := hsub d List.mem_cons_self
    let miss : List (Fin n) := (V \ G.varAt d).sort (· ≤ ·)
    have hnodup : miss.Nodup := Finset.sort_nodup _ _
    have hmem_m : ∀ x, x ∈ miss ↔ x ∈ V \ G.varAt d := fun x => Finset.mem_sort _
    have hdisj : ∀ x ∈ miss, x ∉ G.varAt d :=
      fun x hx => (Finset.mem_sdiff.mp ((hmem_m x).mp hx)).2
    have hlen_m : miss.length ≤ n := by
      rw [Finset.length_sort]
      simpa [Fintype.card_fin] using Finset.card_le_univ (V \ G.varAt d)
    let r1 := padDecisionToDecision G d miss
    obtain ⟨hG1, hExt1, hlt1, hdec1, hvar1, heval1, hedge1⟩ :=
      padDecisionToDecision_spec G d miss hG hd hd_dec hnodup hdisj
    have hc1_varV : r1.1.varAt r1.2 = V := by
      rw [hvar1]
      ext x
      simp only [Finset.mem_union, List.mem_toFinset, hmem_m, Finset.mem_sdiff]
      constructor
      · rintro (hx | ⟨hxV, _⟩)
        · exact hd_sub hx
        · exact hxV
      · intro hxV
        by_cases hxd : x ∈ G.varAt d
        · exact Or.inl hxd
        · exact Or.inr ⟨hxV, hxd⟩
    let r2 := padDecisionList r1.1 V rest
    obtain ⟨hG2, hExt2, hlen2, hbound2, hdec2, hvar2, heval2, hedge2⟩ :=
      ih r1.1 hG1
        (fun u hu => (hbound u (List.mem_cons_of_mem d hu)).trans_le hExt1.len_le)
        (fun u hu => by
          rw [hExt1.kindAt_eq u (hbound u (List.mem_cons_of_mem d hu))]
          exact hdec u (List.mem_cons_of_mem d hu))
        (fun u hu => by
          rw [hExt1.varAt_eq u (hbound u (List.mem_cons_of_mem d hu))]
          exact hsub u (List.mem_cons_of_mem d hu))
    simp only [padDecisionList]
    refine ⟨hG2, hExt1.trans hExt2, congrArg Nat.succ hlen2, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt1.trans_le hExt2.len_le
      · exact hbound2 y hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hExt2.kindAt_eq r1.2 hlt1]; exact hdec1
      · exact hdec2 y hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hExt2.varAt_eq r1.2 hlt1]; exact hc1_varV
      · exact hvar2 y hy
    · intro α
      constructor
      · rintro ⟨u, hu, huev⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · refine ⟨r1.2, List.mem_cons_self, ?_⟩
          rw [hExt2.evalRaw_eq hG1 hG2 r1.2 hlt1 α, heval1 α, huev]
        · have ⟨y, hy, hyev⟩ := (heval2 α).mp
            ⟨u, hu, by
              rw [hExt1.evalRaw_eq hG hG1 u (hbound u (List.mem_cons_of_mem d hu)) α]
              exact huev⟩
          exact ⟨y, List.mem_cons_of_mem r1.2 hy, hyev⟩
      · rintro ⟨y, hy, hyev⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hExt2.evalRaw_eq hG1 hG2 r1.2 hlt1 α, heval1 α] at hyev
          exact ⟨d, List.mem_cons_self, hyev⟩
        · have ⟨u, hu, huev⟩ := (heval2 α).mpr ⟨y, hy, hyev⟩
          rw [hExt1.evalRaw_eq hG hG1 u (hbound u (List.mem_cons_of_mem d hu)) α] at huev
          exact ⟨u, List.mem_cons_of_mem d hu, huev⟩
    · have h3 : 3 * miss.length ≤ 3 * n := Nat.mul_le_mul_left 3 hlen_m
      have h1 : r1.1.edgeCount ≤ G.edgeCount + 3 * miss.length := hedge1
      have h2 : r2.1.edgeCount ≤ r1.1.edgeCount + 3 * n * rest.length := hedge2
      change r2.1.edgeCount ≤ G.edgeCount + 3 * n * (d :: rest).length
      simp only [List.length_cons, Nat.mul_succ]
      omega

end RawDAG

end NBDD

end Papers.arxiv_2406_16515
