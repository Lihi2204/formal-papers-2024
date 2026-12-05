module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Norouzifar, Marcus Dees, Wil van der
   Aalst, "Imposing Rules in Process Discovery: an Inductive Mining Approach", arXiv:2408.17326,
   https://arxiv.org/abs/2408.17326. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic

import Cslib.Computability.Languages.Language
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Common

/-!
# Preliminaries: Event Logs, Process Trees, Languages, and Directly-Follows Graphs

Formalizes Section 4 of Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`):

## Main definitions

- `Papers.arxiv_2408_17326.Trace`, `Papers.arxiv_2408_17326.EventLog`: traces `σ ∈ A*`
  and event logs `L ∈ B(A*)` as multisets of traces (Section 4, Definition of Event log).
- `Papers.arxiv_2408_17326.IsInterleaving`, `Papers.arxiv_2408_17326.shuffleLang`:
  concurrent interleaving (shuffle product) on traces and Mathlib's `Language α`.
- `Papers.arxiv_2408_17326.Operator`, `Papers.arxiv_2408_17326.ProcessTree`:
  block-structured process trees over `{→, ×, ∧, ↺}` and silent activity `τ`
  (Section 4, Definition of Process tree).
- `Papers.arxiv_2408_17326.ProcessTree.activities`,
  `Papers.arxiv_2408_17326.ProcessTree.language`,
  `Papers.arxiv_2408_17326.ProcessTree.treesOver`: activity alphabet, trace-language
  semantics `φ`, and exact-alphabet tree family `M_Σ`.
- `Papers.arxiv_2408_17326.DirectlyFollowsGraph`, `Papers.arxiv_2408_17326.dfg`:
  directly-follows graph `G(L) = (Σ, E)` extracted from an event log using Mathlib's `Digraph`.

## Main results

- `Papers.arxiv_2408_17326.ProcessTree.exists_mem_language`: every process tree has a nonempty
  language (deadlock-freedom).
- `Papers.arxiv_2408_17326.ProcessTree.mem_activities_of_mem_language`: every event in a
  generated trace belongs to the tree's activity alphabet.
- `Papers.arxiv_2408_17326.ProcessTree.exists_trace_mem_of_mem_activities`: every activity
  occurring in a process tree is reachable in some trace of its language.
- `Papers.arxiv_2408_17326.ProcessTree.treesOver_nonempty`: every finite activity set admits
  a process tree whose activity set equals it.
-/

public section

namespace Papers.arxiv_2408_17326

universe u

/-! ### Section 4: Event Logs -/

/-- A trace `σ ∈ A*` is a finite sequence of activities (Section 4, Definition of Event log). -/
public abbrev Trace (α : Type u) : Type u := List α

/-- An event log `L ∈ B(A*)` is a finite multiset of traces
(Section 4, Definition of Event log). -/
public abbrev EventLog (α : Type u) : Type u := Multiset (Trace α)

/-! ### Interleaving (Shuffle Product) on Traces and Languages -/

/-- `IsInterleaving u v w` holds when trace `w` is an arbitrary concurrent interleaving (shuffle)
of traces `u` and `v`. -/
inductive IsInterleaving {α : Type u} : List α → List α → List α → Prop
  | nil_nil : IsInterleaving [] [] []
  | cons_left (a : α) {u v w : List α} :
      IsInterleaving u v w → IsInterleaving (a :: u) v (a :: w)
  | cons_right (b : α) {u v w : List α} :
      IsInterleaving u v w → IsInterleaving u (b :: v) (b :: w)

/-- Interleaving of `[]` with `v` yields `v`. -/
theorem isInterleaving_nil_left {α : Type u} : ∀ (v : List α), IsInterleaving [] v v
  | [] => .nil_nil
  | b :: v => .cons_right b (isInterleaving_nil_left v)

/-- Interleaving of `u` with `[]` yields `u`. -/
theorem isInterleaving_nil_right {α : Type u} : ∀ (u : List α), IsInterleaving u [] u
  | [] => .nil_nil
  | a :: u => .cons_left a (isInterleaving_nil_right u)

/-- Interleaving with `[]` on the left forces `w = v`. -/
@[simp]
theorem isInterleaving_nil_left_iff {α : Type u} {v w : List α} :
    IsInterleaving [] v w ↔ w = v := by
  constructor
  · intro h
    generalize hu : ([] : List α) = u at h
    induction h with
    | nil_nil => rfl
    | cons_left _ _ _ => cases hu
    | cons_right b _ ih => exact congrArg (b :: ·) (ih hu)
  · intro h
    rw [h]
    exact isInterleaving_nil_left v

/-- Interleaving with `[]` on the right forces `w = u`. -/
@[simp]
theorem isInterleaving_nil_right_iff {α : Type u} {u w : List α} :
    IsInterleaving u [] w ↔ w = u := by
  constructor
  · intro h
    generalize hv : ([] : List α) = v at h
    induction h with
    | nil_nil => rfl
    | cons_left a _ ih => exact congrArg (a :: ·) (ih hv)
    | cons_right _ _ _ => cases hv
  · intro h
    rw [h]
    exact isInterleaving_nil_right u

/-- Interleaving is symmetric in its first two arguments. -/
theorem IsInterleaving.symm {α : Type u} {u v w : List α} (h : IsInterleaving u v w) :
    IsInterleaving v u w := by
  induction h with
  | nil_nil => exact .nil_nil
  | cons_left a _ ih => exact .cons_right a ih
  | cons_right b _ ih => exact .cons_left b ih

/-- Interleaving is symmetric (iff form). -/
theorem isInterleaving_comm {α : Type u} {u v w : List α} :
    IsInterleaving u v w ↔ IsInterleaving v u w :=
  ⟨IsInterleaving.symm, IsInterleaving.symm⟩

/-- Concatenation `u ++ v` is an interleaving of `u` and `v`. -/
theorem isInterleaving_append {α : Type u} : ∀ (u v : List α), IsInterleaving u v (u ++ v)
  | [], v => isInterleaving_nil_left v
  | a :: u, v => .cons_left a (isInterleaving_append u v)

/-- Reversed concatenation `v ++ u` is an interleaving of `u` and `v`. -/
theorem isInterleaving_append_right {α : Type u} (u v : List α) :
    IsInterleaving u v (v ++ u) :=
  (isInterleaving_append v u).symm

/-- Concatenating two interleavings yields an interleaving of the concatenations. -/
theorem IsInterleaving.append {α : Type u} {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : IsInterleaving u₁ v₁ w₁) (h₂ : IsInterleaving u₂ v₂ w₂) :
    IsInterleaving (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil_nil => exact h₂
  | cons_left a _ ih => exact .cons_left a ih
  | cons_right b _ ih => exact .cons_right b ih

/-- Splitting an interleaving `w = w₁ ++ w₂` induces compatible splits of `u` and `v`. -/
theorem IsInterleaving.split_append {α : Type u} {u v w₁ w₂ : List α}
    (h : IsInterleaving u v (w₁ ++ w₂)) :
    ∃ u₁ u₂ v₁ v₂, u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧
      IsInterleaving u₁ v₁ w₁ ∧ IsInterleaving u₂ v₂ w₂ := by
  generalize hw : w₁ ++ w₂ = w at h
  induction h generalizing w₁ w₂ with
  | nil_nil =>
    have hw₁ : w₁ = [] := by
      cases w₁ <;> simp at hw
      rfl
    have hw₂ : w₂ = [] := by
      subst hw₁
      simpa using hw.symm
    subst hw₁ hw₂
    exact ⟨[], [], [], [], rfl, rfl, .nil_nil, .nil_nil⟩
  | cons_left a h' ih =>
    cases w₁ with
    | nil =>
      simp only [List.nil_append] at hw
      subst hw
      exact ⟨[], a :: _, [], _, rfl, rfl, .nil_nil, .cons_left a h'⟩
    | cons x w₁' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      rcases ih rfl with ⟨u₁, u₂, v₁, v₂, rfl, rfl, h₁, h₂⟩
      exact ⟨x :: u₁, u₂, v₁, v₂, rfl, rfl, .cons_left x h₁, h₂⟩
  | cons_right b h' ih =>
    cases w₁ with
    | nil =>
      simp only [List.nil_append] at hw
      subst hw
      exact ⟨[], _, [], b :: _, rfl, rfl, .nil_nil, .cons_right b h'⟩
    | cons x w₁' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      rcases ih rfl with ⟨u₁, u₂, v₁, v₂, rfl, rfl, h₁, h₂⟩
      exact ⟨u₁, u₂, x :: v₁, v₂, rfl, rfl, .cons_right x h₁, h₂⟩

/-- Membership in an interleaving equals membership in either component trace. -/
theorem IsInterleaving.mem_iff {α : Type u} {u v w : List α}
    (h : IsInterleaving u v w) (x : α) : x ∈ w ↔ x ∈ u ∨ x ∈ v := by
  induction h with
  | nil_nil => simp
  | cons_left a _ ih =>
    simp only [List.mem_cons, ih]
    tauto
  | cons_right b _ ih =>
    simp only [List.mem_cons, ih]
    tauto

/-- Multiplicity in an interleaving equals the sum of multiplicities. -/
theorem IsInterleaving.count_eq {α : Type u} [BEq α] {u v w : List α}
    (h : IsInterleaving u v w) (x : α) : w.count x = u.count x + v.count x := by
  induction h with
  | nil_nil => simp
  | cons_left a _ ih =>
    simp only [List.count_cons, ih]
    omega
  | cons_right b _ ih =>
    simp only [List.count_cons, ih]
    omega

/-- The length of an interleaving is the sum of the component lengths. -/
theorem IsInterleaving.length_eq {α : Type u} {u v w : List α}
    (h : IsInterleaving u v w) : w.length = u.length + v.length := by
  induction h with
  | nil_nil => rfl
  | cons_left _ _ ih => simp [ih]; omega
  | cons_right _ _ ih => simp [ih]; omega

/-- Both component traces are sublists of any interleaving. -/
theorem IsInterleaving.sublist_left {α : Type u} {u v w : List α}
    (h : IsInterleaving u v w) : u.Sublist w := by
  induction h with
  | nil_nil => exact .slnil
  | cons_left a _ ih => exact .cons_cons a ih
  | cons_right b _ ih => exact .cons b ih

/-- Both component traces are sublists of any interleaving (right component). -/
theorem IsInterleaving.sublist_right {α : Type u} {u v w : List α}
    (h : IsInterleaving u v w) : v.Sublist w :=
  h.symm.sublist_left

/-- Relative ordering of pairs from `u` is preserved when interleaving with a trace `v`
disjoint from `{a, b}`: if `w` has `a` strictly before `b` and neither belongs to `v`,
then `u` already has `a` strictly before `b`. -/
theorem IsInterleaving.exists_order_left {α : Type u} {u v w : List α}
    (h : IsInterleaving u v w) {a b : α} (hav : a ∉ v) (hbv : b ∉ v)
    {i j : ℕ} (hij : i < j) (hj : j < w.length) (hi : w[i] = a) (hb : w[j] = b) :
    ∃ (i' j' : ℕ) (h1 : i' < j') (h2 : j' < u.length), u[i'] = a ∧ u[j'] = b := by
  induction h generalizing i j with
  | nil_nil => simp at hj
  | @cons_left c u' v' w' h' ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero] at hi
        simp only [List.getElem_cons_succ] at hb
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        have hmem : b ∈ u' := by
          have hb_w : b ∈ w' := hb ▸ List.getElem_mem hj
          exact ((h'.mem_iff b).mp hb_w).resolve_right hbv
        rcases List.getElem_of_mem hmem with ⟨k, hk, hbk⟩
        exact ⟨0, k + 1, Nat.zero_lt_succ k, by simp [hk], hi, by simpa using hbk⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hi hb
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        rcases ih hav hbv (by omega) hj hi hb with ⟨p, q, hpq, hq, hp, hqb⟩
        exact ⟨p + 1, q + 1, by omega, by simp [hq], by simpa using hp, by simpa using hqb⟩
  | @cons_right d u' v' w' h' ih =>
    have hda : d ≠ a := fun hEq => hav (hEq ▸ List.mem_cons_self)
    have hav' : a ∉ v' := fun hm => hav (List.mem_cons_of_mem d hm)
    have hbv' : b ∉ v' := fun hm => hbv (List.mem_cons_of_mem d hm)
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hi
      exact absurd hi hda
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hi hb
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        exact ih hav' hbv' (by omega) hj hi hb

/-- Shuffle product (concurrent interleaving) of two formal languages. -/
def shuffleLang {α : Type u} (L₁ L₂ : Language α) : Language α :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, IsInterleaving u v w}

/-- Membership in `shuffleLang`. -/
theorem mem_shuffleLang {α : Type u} {L₁ L₂ : Language α} {w : List α} :
    w ∈ shuffleLang L₁ L₂ ↔ ∃ u ∈ L₁, ∃ v ∈ L₂, IsInterleaving u v w := by
  rfl

/-- Right identity `1 = {[]}` for `shuffleLang`. -/
@[simp]
theorem shuffleLang_one {α : Type u} (L : Language α) : shuffleLang L 1 = L := by
  ext w
  simp only [mem_shuffleLang, Language.mem_one]
  constructor
  · rintro ⟨u, hu, _, rfl, h⟩
    rw [isInterleaving_nil_right_iff] at h
    exact h ▸ hu
  · intro hw
    exact ⟨w, hw, [], rfl, isInterleaving_nil_right w⟩

/-- Left identity `1 = {[]}` for `shuffleLang`. -/
@[simp]
theorem one_shuffleLang {α : Type u} (L : Language α) : shuffleLang 1 L = L := by
  ext w
  simp only [mem_shuffleLang, Language.mem_one]
  constructor
  · rintro ⟨_, rfl, v, hv, h⟩
    rw [isInterleaving_nil_left_iff] at h
    exact h ▸ hv
  · intro hw
    exact ⟨[], rfl, w, hw, isInterleaving_nil_left w⟩

/-- Commutativity of `shuffleLang`. -/
theorem shuffleLang_comm {α : Type u} (L₁ L₂ : Language α) :
    shuffleLang L₁ L₂ = shuffleLang L₂ L₁ := by
  ext w
  simp only [mem_shuffleLang]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩,
         fun ⟨v, hv, u, hu, h⟩ => ⟨u, hu, v, hv, h.symm⟩⟩

/-! ### Section 4: Process Trees and Language Semantics -/

/-- The four process-tree operators `⨁ = {→, ×, ∧, ↺}`
(Section 4, Definition of Process tree). -/
inductive Operator : Type
  | seq
  | xor
  | par
  | loop
  deriving DecidableEq, Repr

/-- Block-structured process trees over activity universe `α`
(Section 4, Definition of Process tree). Every operator node carries a nonempty sequence of
children represented by its first child `head` and remaining children `tail`. -/
inductive ProcessTree (α : Type u) : Type u
  | tau : ProcessTree α
  | leaf (a : α) : ProcessTree α
  | node (op : Operator) (head : ProcessTree α) (tail : List (ProcessTree α)) : ProcessTree α

namespace ProcessTree

/-- Smart constructor for a binary operator node `⊕(M₁, M₂)`. -/
def binary {α : Type u} (op : Operator) (M₁ M₂ : ProcessTree α) : ProcessTree α :=
  .node op M₁ [M₂]

/-- Activities appearing in a list of process trees. -/
def activitiesList {α : Type u} : List (ProcessTree α) → Set α
  | [] => ∅
  | t :: ts => activities t ∪ activitiesList ts
where
  /-- Set of visible activities occurring as leaves of a process tree. -/
  activities {α : Type u} : ProcessTree α → Set α
    | .tau => ∅
    | .leaf a => {a}
    | .node _ head tail => activities head ∪ activitiesList tail

/-- Set of visible activities occurring as leaves of a process tree. -/
def activities {α : Type u} : ProcessTree α → Set α :=
  activitiesList.activities

@[simp]
theorem activities_tau {α : Type u} : (ProcessTree.tau : ProcessTree α).activities = ∅ := by
  rfl

@[simp]
theorem activities_leaf {α : Type u} (a : α) : (ProcessTree.leaf a).activities = {a} := by
  rfl

@[simp]
theorem activities_node {α : Type u} (op : Operator) (head : ProcessTree α)
    (tail : List (ProcessTree α)) :
    (ProcessTree.node op head tail).activities =
      head.activities ∪ activitiesList tail := by
  rfl

@[simp]
theorem activitiesList_nil {α : Type u} : activitiesList ([] : List (ProcessTree α)) = ∅ := by
  rfl

@[simp]
theorem activitiesList_cons {α : Type u} (t : ProcessTree α) (ts : List (ProcessTree α)) :
    activitiesList (t :: ts) = t.activities ∪ activitiesList ts := by
  rfl

@[simp]
theorem activities_binary {α : Type u} (op : Operator) (M₁ M₂ : ProcessTree α) :
    (ProcessTree.binary op M₁ M₂).activities = M₁.activities ∪ M₂.activities := by
  simp [binary, activities_node, activitiesList_cons, activitiesList_nil]

/-- Characterization of membership in `activitiesList`. -/
theorem mem_activitiesList_iff {α : Type u} {ts : List (ProcessTree α)} {a : α} :
    a ∈ activitiesList ts ↔ ∃ t ∈ ts, a ∈ t.activities := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- Process-tree language semantics `φ : M_Σ → P(Σ*)` valued in Mathlib's `Language α`
(Section 4, lines 167–176). -/
def languageList {α : Type u} (op : Operator) : List (ProcessTree α) → Language α
  | [] =>
    match op with
    | .seq => 1
    | .xor => 0
    | .par => 1
    | .loop => 0
  | t :: ts =>
    match op with
    | .seq => language t * languageList .seq ts
    | .xor => language t + languageList .xor ts
    | .par => shuffleLang (language t) (languageList .par ts)
    | .loop => language t + languageList .loop ts
where
  /-- Trace language `φ(M)` of a process tree `M`. -/
  language {α : Type u} : ProcessTree α → Language α
    | .tau => 1
    | .leaf a => {[a]}
    | .node .seq head tail => language head * languageList .seq tail
    | .node .xor head tail => language head + languageList .xor tail
    | .node .par head tail => shuffleLang (language head) (languageList .par tail)
    | .node .loop head tail =>
        language head * KStar.kstar (languageList .loop tail * language head)

/-- Trace language `φ(M)` of a process tree `M` (Section 4). -/
def language {α : Type u} : ProcessTree α → Language α :=
  languageList.language

@[simp]
theorem language_tau {α : Type u} : (ProcessTree.tau : ProcessTree α).language = 1 := by
  rfl

@[simp]
theorem language_leaf {α : Type u} (a : α) : (ProcessTree.leaf a).language = {[a]} := by
  rfl

@[simp]
theorem language_node_seq {α : Type u} (head : ProcessTree α) (tail : List (ProcessTree α)) :
    (ProcessTree.node .seq head tail).language = head.language * languageList .seq tail := by
  rfl

@[simp]
theorem language_node_xor {α : Type u} (head : ProcessTree α) (tail : List (ProcessTree α)) :
    (ProcessTree.node .xor head tail).language = head.language + languageList .xor tail := by
  rfl

@[simp]
theorem language_node_par {α : Type u} (head : ProcessTree α) (tail : List (ProcessTree α)) :
    (ProcessTree.node .par head tail).language =
      shuffleLang head.language (languageList .par tail) := by
  rfl

@[simp]
theorem language_node_loop {α : Type u} (head : ProcessTree α) (tail : List (ProcessTree α)) :
    (ProcessTree.node .loop head tail).language =
      head.language * KStar.kstar (languageList .loop tail * head.language) := by
  rfl

@[simp]
theorem languageList_seq_nil {α : Type u} :
    languageList .seq ([] : List (ProcessTree α)) = 1 := by
  rfl

@[simp]
theorem languageList_xor_nil {α : Type u} :
    languageList .xor ([] : List (ProcessTree α)) = 0 := by
  rfl

@[simp]
theorem languageList_par_nil {α : Type u} :
    languageList .par ([] : List (ProcessTree α)) = 1 := by
  rfl

@[simp]
theorem languageList_loop_nil {α : Type u} :
    languageList .loop ([] : List (ProcessTree α)) = 0 := by
  rfl

@[simp]
theorem languageList_seq_cons {α : Type u} (t : ProcessTree α) (ts : List (ProcessTree α)) :
    languageList .seq (t :: ts) = t.language * languageList .seq ts := by
  rfl

@[simp]
theorem languageList_xor_cons {α : Type u} (t : ProcessTree α) (ts : List (ProcessTree α)) :
    languageList .xor (t :: ts) = t.language + languageList .xor ts := by
  rfl

@[simp]
theorem languageList_par_cons {α : Type u} (t : ProcessTree α) (ts : List (ProcessTree α)) :
    languageList .par (t :: ts) = shuffleLang t.language (languageList .par ts) := by
  rfl

@[simp]
theorem languageList_loop_cons {α : Type u} (t : ProcessTree α) (ts : List (ProcessTree α)) :
    languageList .loop (t :: ts) = t.language + languageList .loop ts := by
  rfl

/-- Language of a binary sequence node `→(M₁, M₂)`. -/
@[simp]
theorem language_binary_seq {α : Type u} (M₁ M₂ : ProcessTree α) :
    (ProcessTree.binary .seq M₁ M₂).language = M₁.language * M₂.language := by
  simp [binary]

/-- Language of a binary exclusive-choice node `×(M₁, M₂)`. -/
@[simp]
theorem language_binary_xor {α : Type u} (M₁ M₂ : ProcessTree α) :
    (ProcessTree.binary .xor M₁ M₂).language = M₁.language + M₂.language := by
  simp [binary]

/-- Language of a binary parallel node `∧(M₁, M₂)`. -/
@[simp]
theorem language_binary_par {α : Type u} (M₁ M₂ : ProcessTree α) :
    (ProcessTree.binary .par M₁ M₂).language = shuffleLang M₁.language M₂.language := by
  simp [binary]

/-- Language of a binary loop node `↺(M₁, M₂)`. -/
@[simp]
theorem language_binary_loop {α : Type u} (M₁ M₂ : ProcessTree α) :
    (ProcessTree.binary .loop M₁ M₂).language =
      M₁.language * KStar.kstar (M₂.language * M₁.language) := by
  simp [binary]

/-- Concatenation belongs to a binary sequence node's language. -/
theorem mem_language_binary_seq {α : Type u} {M₁ M₂ : ProcessTree α} {σ₁ σ₂ : List α}
    (h₁ : σ₁ ∈ M₁.language) (h₂ : σ₂ ∈ M₂.language) :
    σ₁ ++ σ₂ ∈ (binary .seq M₁ M₂).language := by
  rw [language_binary_seq]
  exact Language.append_mem_mul h₁ h₂

/-- Left branch trace belongs to a binary exclusive-choice node's language. -/
theorem mem_language_binary_xor_left {α : Type u} {M₁ M₂ : ProcessTree α} {σ₁ : List α}
    (h₁ : σ₁ ∈ M₁.language) : σ₁ ∈ (binary .xor M₁ M₂).language := by
  rw [language_binary_xor, Language.mem_add]
  exact Or.inl h₁

/-- Right branch trace belongs to a binary exclusive-choice node's language. -/
theorem mem_language_binary_xor_right {α : Type u} {M₁ M₂ : ProcessTree α} {σ₂ : List α}
    (h₂ : σ₂ ∈ M₂.language) : σ₂ ∈ (binary .xor M₁ M₂).language := by
  rw [language_binary_xor, Language.mem_add]
  exact Or.inr h₂

/-- Interleaving belongs to a binary parallel node's language. -/
theorem mem_language_binary_par {α : Type u} {M₁ M₂ : ProcessTree α} {σ₁ σ₂ w : List α}
    (h₁ : σ₁ ∈ M₁.language) (h₂ : σ₂ ∈ M₂.language) (hint : IsInterleaving σ₁ σ₂ w) :
    w ∈ (binary .par M₁ M₂).language := by
  rw [language_binary_par, mem_shuffleLang]
  exact ⟨σ₁, h₁, σ₂, h₂, hint⟩

/-- Zero-iteration trace in a binary loop: `σ₁ ∈ φ(M₁)` implies `σ₁ ∈ φ(↺(M₁, M₂))`. -/
theorem mem_language_binary_loop_zero {α : Type u} {M₁ M₂ : ProcessTree α} {σ₁ : List α}
    (h₁ : σ₁ ∈ M₁.language) : σ₁ ∈ (binary .loop M₁ M₂).language := by
  rw [language_binary_loop, Language.mem_mul]
  exact ⟨σ₁, h₁, [], Language.nil_mem_kstar _, List.append_nil _⟩

/-- One-iteration trace in a binary loop: `σ₁ ++ σ₂ ++ σ₁' ∈ φ(↺(M₁, M₂))`. -/
theorem mem_language_binary_loop_one {α : Type u} {M₁ M₂ : ProcessTree α}
    {σ₁ σ₂ σ₁' : List α} (h₁ : σ₁ ∈ M₁.language) (h₂ : σ₂ ∈ M₂.language)
    (h₁' : σ₁' ∈ M₁.language) :
    σ₁ ++ σ₂ ++ σ₁' ∈ (binary .loop M₁ M₂).language := by
  rw [language_binary_loop, Language.mem_mul]
  refine ⟨σ₁, h₁, σ₂ ++ σ₁', ?_, by simp [List.append_assoc]⟩
  rw [Language.mem_kstar]
  refine ⟨[σ₂ ++ σ₁'], by simp, ?_⟩
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact Language.append_mem_mul h₂ h₁'

/-- Two-iteration trace in a binary loop: `σ₁ ++ σ₂ ++ σ₁' ++ σ₂' ++ σ₁'' ∈ φ(↺(M₁, M₂))`. -/
theorem mem_language_binary_loop_two {α : Type u} {M₁ M₂ : ProcessTree α}
    {σ₁ σ₂ σ₁' σ₂' σ₁'' : List α}
    (h₁ : σ₁ ∈ M₁.language) (h₂ : σ₂ ∈ M₂.language) (h₁' : σ₁' ∈ M₁.language)
    (h₂' : σ₂' ∈ M₂.language) (h₁'' : σ₁'' ∈ M₁.language) :
    σ₁ ++ σ₂ ++ σ₁' ++ σ₂' ++ σ₁'' ∈ (binary .loop M₁ M₂).language := by
  rw [language_binary_loop, Language.mem_mul]
  refine ⟨σ₁, h₁, (σ₂ ++ σ₁') ++ (σ₂' ++ σ₁''), ?_, by simp [List.append_assoc]⟩
  rw [Language.mem_kstar]
  refine ⟨[σ₂ ++ σ₁', σ₂' ++ σ₁''], by simp, ?_⟩
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact Language.append_mem_mul h₂ h₁'
  · exact Language.append_mem_mul h₂' h₁''

/-- Helper: `languageList .loop ts` equals `languageList .xor ts`. -/
theorem languageList_loop_eq_xor {α : Type u} (ts : List (ProcessTree α)) :
    languageList .loop ts = languageList .xor ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Structural induction principle for `ProcessTree α`. -/
theorem rec_on_tree {α : Type u} {P : ProcessTree α → Prop}
    (htau : P .tau)
    (hleaf : ∀ a, P (.leaf a))
    (hnode : ∀ op head tail, P head → (∀ t ∈ tail, P t) → P (.node op head tail)) :
    ∀ M : ProcessTree α, P M := by
  intro M
  have haux : ∀ n (M : ProcessTree α), sizeOf M ≤ n → P M := by
    intro n
    induction n with
    | zero =>
      intro M hM
      cases M <;> simp at hM
    | succ n ih =>
      intro M hM
      cases M with
      | tau => exact htau
      | leaf a => exact hleaf a
      | node op head tail =>
        apply hnode op head tail
        · apply ih
          simp only [node.sizeOf_spec] at hM
          omega
        · intro t ht
          apply ih
          have hts : sizeOf t < sizeOf tail := List.sizeOf_lt_of_mem ht
          simp only [node.sizeOf_spec] at hM
          omega
  exact haux (sizeOf M) M (le_refl _)

private theorem exists_mem_languageList_seq {α : Type u} {ts : List (ProcessTree α)}
    (h : ∀ t ∈ ts, ∃ σ, σ ∈ t.language) : ∃ σ, σ ∈ languageList .seq ts := by
  induction ts with
  | nil => exact ⟨[], Language.nil_mem_one⟩
  | cons t ts ih =>
    rcases h t List.mem_cons_self with ⟨σ₁, hσ₁⟩
    rcases ih (fun x hx => h x (List.mem_cons_of_mem t hx)) with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁ ++ σ₂, Language.append_mem_mul hσ₁ hσ₂⟩

private theorem exists_mem_languageList_par {α : Type u} {ts : List (ProcessTree α)}
    (h : ∀ t ∈ ts, ∃ σ, σ ∈ t.language) : ∃ σ, σ ∈ languageList .par ts := by
  induction ts with
  | nil => exact ⟨[], Language.nil_mem_one⟩
  | cons t ts ih =>
    rcases h t List.mem_cons_self with ⟨σ₁, hσ₁⟩
    rcases ih (fun x hx => h x (List.mem_cons_of_mem t hx)) with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁ ++ σ₂, σ₁, hσ₁, σ₂, hσ₂, isInterleaving_append σ₁ σ₂⟩

/-- Every process tree has a nonempty language (soundness / deadlock-freedom). -/
theorem exists_mem_language {α : Type u} (M : ProcessTree α) : ∃ σ, σ ∈ M.language := by
  induction M using rec_on_tree with
  | htau => exact ⟨[], Language.nil_mem_one⟩
  | hleaf a => exact ⟨[a], (Language.mem_singleton _ _).mpr rfl⟩
  | hnode op head tail ih_head ih_tail =>
    rcases ih_head with ⟨σh, hσh⟩
    cases op with
    | seq =>
      rcases exists_mem_languageList_seq ih_tail with ⟨σt, hσt⟩
      exact ⟨σh ++ σt, Language.append_mem_mul hσh hσt⟩
    | xor => exact ⟨σh, Or.inl hσh⟩
    | par =>
      rcases exists_mem_languageList_par ih_tail with ⟨σt, hσt⟩
      exact ⟨σh ++ σt, σh, hσh, σt, hσt, isInterleaving_append σh σt⟩
    | loop =>
      refine ⟨σh, ?_⟩
      rw [language_node_loop, Language.mem_mul]
      exact ⟨σh, hσh, [], Language.nil_mem_kstar _, List.append_nil _⟩

/-- Every activity appearing in a trace of `φ(M)` belongs to `M.activities`. -/
theorem mem_activities_of_mem_language {α : Type u} {M : ProcessTree α} {σ : List α} {a : α}
    (hσ : σ ∈ M.language) (ha : a ∈ σ) : a ∈ M.activities := by
  induction M using rec_on_tree generalizing σ with
  | htau =>
    rw [language_tau, Language.mem_one] at hσ
    subst hσ
    simp at ha
  | hleaf b =>
    rw [language_leaf, Language.mem_singleton] at hσ
    subst hσ
    simpa using ha
  | hnode op head tail ih_head ih_tail =>
    cases op with
    | seq =>
      rw [language_node_seq, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rw [List.mem_append] at ha
      rcases ha with hau | hav
      · exact Or.inl (ih_head hu hau)
      · right
        clear ih_head u hu
        induction tail generalizing v with
        | nil =>
          rw [languageList_seq_nil, Language.mem_one] at hv
          subst hv
          simp at hav
        | cons t ts ih =>
          rw [languageList_seq_cons, Language.mem_mul] at hv
          rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          rw [List.mem_append] at hav
          rcases hav with hv₁a | hv₂a
          · exact Or.inl (ih_tail t List.mem_cons_self hv₁ hv₁a)
          · exact Or.inr (ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) v₂ hv₂ hv₂a)
    | xor =>
      rw [language_node_xor, Language.mem_add] at hσ
      rcases hσ with hh | ht
      · exact Or.inl (ih_head hh ha)
      · right
        clear ih_head
        induction tail with
        | nil => exact absurd ht (Language.notMem_zero _)
        | cons t ts ih =>
          rw [languageList_xor_cons, Language.mem_add] at ht
          rcases ht with h1 | h2
          · exact Or.inl (ih_tail t List.mem_cons_self h1 ha)
          · exact Or.inr (ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2)
    | par =>
      rw [language_node_par, mem_shuffleLang] at hσ
      rcases hσ with ⟨u, hu, v, hv, hint⟩
      rw [hint.mem_iff] at ha
      rcases ha with hau | hav
      · exact Or.inl (ih_head hu hau)
      · right
        clear ih_head u hu hint
        induction tail generalizing v with
        | nil =>
          rw [languageList_par_nil, Language.mem_one] at hv
          subst hv
          simp at hav
        | cons t ts ih =>
          rw [languageList_par_cons, mem_shuffleLang] at hv
          rcases hv with ⟨v₁, hv₁, v₂, hv₂, hint'⟩
          rw [hint'.mem_iff] at hav
          rcases hav with hv₁a | hv₂a
          · exact Or.inl (ih_tail t List.mem_cons_self hv₁ hv₁a)
          · exact Or.inr (ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) v₂ hv₂ hv₂a)
    | loop =>
      rw [language_node_loop, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rw [List.mem_append] at ha
      rcases ha with hau | hav
      · exact Or.inl (ih_head hu hau)
      · rw [Language.mem_kstar] at hv
        rcases hv with ⟨L, rfl, hL⟩
        rw [List.mem_flatten] at hav
        rcases hav with ⟨y, hyL, hay⟩
        have hy := hL y hyL
        rw [Language.mem_mul] at hy
        rcases hy with ⟨r, hr, b, hb, rfl⟩
        rw [List.mem_append] at hay
        rcases hay with har | hab
        · right
          clear ih_head u hu L hL hyL b hb
          induction tail with
          | nil => exact absurd hr (Language.notMem_zero _)
          | cons t ts ih =>
            rw [languageList_loop_cons, Language.mem_add] at hr
            rcases hr with h1 | h2
            · exact Or.inl (ih_tail t List.mem_cons_self h1 har)
            · exact Or.inr (ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2)
        · exact Or.inl (ih_head hb hab)

/-- Every activity occurring as a leaf of a process tree `M` occurs in at least one trace of
`φ(M)` (absence of dead activities). -/
theorem exists_trace_mem_of_mem_activities {α : Type u} {M : ProcessTree α} {a : α}
    (ha : a ∈ M.activities) : ∃ σ ∈ M.language, a ∈ σ := by
  induction M using rec_on_tree with
  | htau => simp at ha
  | hleaf b =>
    simp only [activities_leaf, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨[a], (Language.mem_singleton _ _).mpr rfl, List.mem_cons_self⟩
  | hnode op head tail ih_head ih_tail =>
    rw [activities_node, Set.mem_union] at ha
    cases op with
    | seq =>
      rcases ha with hh | ht
      · rcases ih_head hh with ⟨σh, hσh, hah⟩
        rcases exists_mem_languageList_seq (fun t _ => t.exists_mem_language) with ⟨σt, hσt⟩
        exact ⟨σh ++ σt, Language.append_mem_mul hσh hσt, List.mem_append_left _ hah⟩
      · rcases head.exists_mem_language with ⟨σh, hσh⟩
        have htl_mem : ∃ σt ∈ languageList .seq tail, a ∈ σt := by
          clear ih_head σh hσh
          induction tail with
          | nil => simp at ht
          | cons t ts ih =>
            rw [activitiesList_cons, Set.mem_union] at ht
            rcases ht with h1 | h2
            · rcases ih_tail t List.mem_cons_self h1 with ⟨σ₁, hσ₁, ha₁⟩
              rcases exists_mem_languageList_seq (fun s _ => s.exists_mem_language) with
                ⟨σ₂, hσ₂⟩
              exact ⟨σ₁ ++ σ₂, Language.append_mem_mul hσ₁ hσ₂, List.mem_append_left _ ha₁⟩
            · rcases t.exists_mem_language with ⟨σ₁, hσ₁⟩
              rcases ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2 with
                ⟨σ₂, hσ₂, ha₂⟩
              exact ⟨σ₁ ++ σ₂, Language.append_mem_mul hσ₁ hσ₂, List.mem_append_right _ ha₂⟩
        rcases htl_mem with ⟨σt, hσt, hat⟩
        exact ⟨σh ++ σt, Language.append_mem_mul hσh hσt, List.mem_append_right _ hat⟩
    | xor =>
      rcases ha with hh | ht
      · rcases ih_head hh with ⟨σh, hσh, hah⟩
        exact ⟨σh, Or.inl hσh, hah⟩
      · have htl_mem : ∃ σt ∈ languageList .xor tail, a ∈ σt := by
          clear ih_head
          induction tail with
          | nil => simp at ht
          | cons t ts ih =>
            rw [activitiesList_cons, Set.mem_union] at ht
            rcases ht with h1 | h2
            · rcases ih_tail t List.mem_cons_self h1 with ⟨σ₁, hσ₁, ha₁⟩
              exact ⟨σ₁, Or.inl hσ₁, ha₁⟩
            · rcases ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2 with
                ⟨σ₂, hσ₂, ha₂⟩
              exact ⟨σ₂, Or.inr hσ₂, ha₂⟩
        rcases htl_mem with ⟨σt, hσt, hat⟩
        exact ⟨σt, Or.inr hσt, hat⟩
    | par =>
      rcases ha with hh | ht
      · rcases ih_head hh with ⟨σh, hσh, hah⟩
        rcases exists_mem_languageList_par (fun t _ => t.exists_mem_language) with ⟨σt, hσt⟩
        exact ⟨σh ++ σt, ⟨σh, hσh, σt, hσt, isInterleaving_append σh σt⟩,
          List.mem_append_left _ hah⟩
      · rcases head.exists_mem_language with ⟨σh, hσh⟩
        have htl_mem : ∃ σt ∈ languageList .par tail, a ∈ σt := by
          clear ih_head σh hσh
          induction tail with
          | nil => simp at ht
          | cons t ts ih =>
            rw [activitiesList_cons, Set.mem_union] at ht
            rcases ht with h1 | h2
            · rcases ih_tail t List.mem_cons_self h1 with ⟨σ₁, hσ₁, ha₁⟩
              rcases exists_mem_languageList_par (fun s _ => s.exists_mem_language) with
                ⟨σ₂, hσ₂⟩
              exact ⟨σ₁ ++ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, isInterleaving_append σ₁ σ₂⟩,
                List.mem_append_left _ ha₁⟩
            · rcases t.exists_mem_language with ⟨σ₁, hσ₁⟩
              rcases ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2 with
                ⟨σ₂, hσ₂, ha₂⟩
              exact ⟨σ₁ ++ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, isInterleaving_append σ₁ σ₂⟩,
                List.mem_append_right _ ha₂⟩
        rcases htl_mem with ⟨σt, hσt, hat⟩
        exact ⟨σh ++ σt, ⟨σh, hσh, σt, hσt, isInterleaving_append σh σt⟩,
          List.mem_append_right _ hat⟩
    | loop =>
      rcases ha with hh | ht
      · rcases ih_head hh with ⟨σh, hσh, hah⟩
        refine ⟨σh, ?_, hah⟩
        rw [language_node_loop, Language.mem_mul]
        exact ⟨σh, hσh, [], Language.nil_mem_kstar _, List.append_nil _⟩
      · rcases head.exists_mem_language with ⟨σh, hσh⟩
        have htl_mem : ∃ σt ∈ languageList .loop tail, a ∈ σt := by
          clear ih_head σh hσh
          induction tail with
          | nil => simp at ht
          | cons t ts ih =>
            rw [activitiesList_cons, Set.mem_union] at ht
            rcases ht with h1 | h2
            · rcases ih_tail t List.mem_cons_self h1 with ⟨σ₁, hσ₁, ha₁⟩
              exact ⟨σ₁, Or.inl hσ₁, ha₁⟩
            · rcases ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)) h2 with
                ⟨σ₂, hσ₂, ha₂⟩
              exact ⟨σ₂, Or.inr hσ₂, ha₂⟩
        rcases htl_mem with ⟨σt, hσt, hat⟩
        refine ⟨σh ++ σt ++ σh, ?_, ?_⟩
        · rw [language_node_loop, Language.mem_mul]
          refine ⟨σh, hσh, σt ++ σh, ?_, by simp [List.append_assoc]⟩
          rw [Language.mem_kstar]
          refine ⟨[σt ++ σh], by simp, ?_⟩
          intro y hy
          simp only [List.mem_singleton] at hy
          subst hy
          exact Language.append_mem_mul hσt hσh
        · simp [hat]

/-- Every process tree has finitely many activities. -/
theorem activities_finite {α : Type u} (M : ProcessTree α) : M.activities.Finite := by
  induction M using rec_on_tree with
  | htau => exact Set.finite_empty
  | hleaf a => exact Set.finite_singleton a
  | hnode op head tail ih_head ih_tail =>
    rw [activities_node]
    refine ih_head.union ?_
    induction tail with
    | nil => exact Set.finite_empty
    | cons t ts ih =>
      rw [activitiesList_cons]
      exact (ih_tail t List.mem_cons_self).union
        (ih (fun x hx => ih_tail x (List.mem_cons_of_mem t hx)))

/-- The family `M_S` of all process trees over exact activity set `S`
(Section 4, Definition of Process tree). -/
def treesOver {α : Type u} (S : Set α) : Set (ProcessTree α) :=
  {M | M.activities = S}

/-- Membership characterization for `treesOver`. -/
theorem mem_treesOver {α : Type u} {S : Set α} {M : ProcessTree α} :
    M ∈ treesOver S ↔ M.activities = S := by
  rfl

/-- Build a sequential process tree executing a list of activities in order (or `τ` if empty). -/
def seqOfList {α : Type u} : List α → ProcessTree α
  | [] => .tau
  | [a] => .leaf a
  | a :: b :: rest => .node .seq (.leaf a) ((b :: rest).map .leaf)

/-- Activities of `seqOfList l` equal the set of elements of `l`. -/
theorem activities_seqOfList {α : Type u} (l : List α) :
    (seqOfList l).activities = {x | x ∈ l} := by
  cases l with
  | nil => simp [seqOfList]
  | cons a rest =>
    cases rest with
    | nil =>
      ext x
      simp [seqOfList]
    | cons b tail =>
      have hmap : ∀ (xs : List α), activitiesList (xs.map .leaf) = {x | x ∈ xs} := by
        intro xs
        induction xs with
        | nil => simp
        | cons y ys ih =>
          ext z
          simp [activitiesList_cons, ih]
      ext x
      simp only [seqOfList, activities_node, activities_leaf, hmap,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]

/-- The language of `seqOfList l` is the singleton `{l}`. -/
theorem language_seqOfList {α : Type u} (l : List α) :
    (seqOfList l).language = {l} := by
  cases l with
  | nil =>
    ext σ
    simp [seqOfList, Language.mem_one, Language.mem_singleton]
  | cons a rest =>
    cases rest with
    | nil => simp [seqOfList]
    | cons b tail =>
      have hmap : ∀ (xs : List α), languageList .seq (xs.map .leaf) = {xs} := by
        intro xs
        induction xs with
        | nil =>
          ext σ
          simp [Language.mem_one, Language.mem_singleton]
        | cons y ys ih =>
          ext σ
          simp only [List.map_cons, languageList_seq_cons, language_leaf, ih, Language.mem_mul,
            Language.mem_singleton]
          constructor
          · rintro ⟨_, rfl, _, rfl, rfl⟩
            rfl
          · rintro rfl
            exact ⟨[y], rfl, ys, rfl, rfl⟩
      ext σ
      simp only [seqOfList, language_node_seq, language_leaf, hmap, Language.mem_mul,
        Language.mem_singleton]
      constructor
      · rintro ⟨_, rfl, _, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨[a], rfl, b :: tail, rfl, rfl⟩

/-- Build an exclusive-choice process tree over a list of activities (or `τ` if empty). -/
def xorOfList {α : Type u} : List α → ProcessTree α
  | [] => .tau
  | [a] => .leaf a
  | a :: b :: rest => .node .xor (.leaf a) ((b :: rest).map .leaf)

/-- Activities of `xorOfList l` equal the set of elements of `l`. -/
theorem activities_xorOfList {α : Type u} (l : List α) :
    (xorOfList l).activities = {x | x ∈ l} := by
  cases l with
  | nil => simp [xorOfList]
  | cons a rest =>
    cases rest with
    | nil =>
      ext x
      simp [xorOfList]
    | cons b tail =>
      have hmap : ∀ (xs : List α), activitiesList (xs.map .leaf) = {x | x ∈ xs} := by
        intro xs
        induction xs with
        | nil => simp
        | cons y ys ih =>
          ext z
          simp [activitiesList_cons, ih]
      ext x
      simp only [xorOfList, activities_node, activities_leaf, hmap,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]

/-- Every trace in `φ(xorOfList l)` has length at most 1 (empty iff `l = []`, singleton `[x]`
with `x ∈ l` otherwise). -/
theorem mem_language_xorOfList {α : Type u} {l : List α} {σ : List α}
    (hσ : σ ∈ (xorOfList l).language) :
    (l = [] ∧ σ = []) ∨ (∃ x ∈ l, σ = [x]) := by
  cases l with
  | nil =>
    rw [xorOfList, language_tau, Language.mem_one] at hσ
    exact Or.inl ⟨rfl, hσ⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [xorOfList, language_leaf, Language.mem_singleton] at hσ
      exact Or.inr ⟨a, List.mem_cons_self, hσ⟩
    | cons b tail =>
      have hmap : ∀ (xs : List α), σ ∈ languageList .xor (xs.map .leaf) →
          ∃ x ∈ xs, σ = [x] := by
        intro xs
        induction xs with
        | nil =>
          intro h
          exact absurd h (Language.notMem_zero _)
        | cons y ys ih =>
          intro h
          rw [List.map_cons, languageList_xor_cons, Language.mem_add] at h
          rcases h with h1 | h2
          · rw [language_leaf, Language.mem_singleton] at h1
            exact ⟨y, List.mem_cons_self, h1⟩
          · rcases ih h2 with ⟨x, hx, rfl⟩
            exact ⟨x, List.mem_cons_of_mem y hx, rfl⟩
      rw [xorOfList, language_node_xor, Language.mem_add] at hσ
      rcases hσ with h1 | h2
      · rw [language_leaf, Language.mem_singleton] at h1
        exact Or.inr ⟨a, List.mem_cons_self, h1⟩
      · rcases hmap (b :: tail) h2 with ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, List.mem_cons_of_mem a hx, rfl⟩

/-- Every finite set `s : Finset α` admits a nodup list with the same elements. -/
private theorem finset_exists_nodup_list {α : Type u} (s : Finset α) :
    ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s := by
  rcases s with ⟨m, hnd⟩
  induction m using Quotient.inductionOn with
  | h l =>
    refine ⟨l, Multiset.coe_nodup.mp hnd, fun x => ?_⟩
    simp [Finset.mem_def]

/-- Every finite set `s : Finset α` admits a sequential process tree with exact activity set `s`
whose unique trace is nodup and visits every element of `s` once. -/
theorem exists_seq_tree_over {α : Type u} (s : Finset α) :
    ∃ (l : List α), l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧
      seqOfList l ∈ treesOver (s : Set α) ∧ (seqOfList l).language = {l} := by
  obtain ⟨l, hnd, hmem⟩ := finset_exists_nodup_list s
  refine ⟨l, hnd, hmem, ?_, language_seqOfList l⟩
  rw [treesOver, Set.mem_ofPred_eq, activities_seqOfList]
  ext x
  exact hmem x

/-- Every finite set `s : Finset α` admits an exclusive-choice process tree with exact activity
set `s` whose traces all have length at most 1. -/
theorem exists_xor_tree_over {α : Type u} (s : Finset α) :
    ∃ M ∈ treesOver (s : Set α), ∀ σ ∈ M.language, σ.length ≤ 1 := by
  obtain ⟨l, _, hmem⟩ := finset_exists_nodup_list s
  refine ⟨xorOfList l, ?_, ?_⟩
  · rw [treesOver, Set.mem_ofPred_eq, activities_xorOfList]
    ext x
    exact hmem x
  · intro σ hσ
    rcases mem_language_xorOfList hσ with ⟨_, rfl⟩ | ⟨x, _, rfl⟩
    · simp
    · simp

/-- For any finite set `s : Finset α` containing distinct elements `a ≠ b`, there is a sequential
process tree over `s` whose unique trace has `a` strictly before `b` and visits each element of
`s` exactly once. -/
theorem exists_ordered_seq_tree_over {α : Type u} (s : Finset α) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ (l : List α), l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧
      seqOfList l ∈ treesOver (s : Set α) ∧ (seqOfList l).language = {l} ∧
      ∃ rest : List α, l = a :: b :: rest := by
  classical
  let s' : Finset α := (s.erase a).erase b
  obtain ⟨rest, hnd_rest, hmem_rest⟩ := finset_exists_nodup_list s'
  have ha_not : a ∉ rest := by
    intro h
    have hmem' : a ∈ s' := (hmem_rest a).mp h
    simp [s'] at hmem'
  have hb_not : b ∉ rest := by
    intro h
    have hmem' : b ∈ s' := (hmem_rest b).mp h
    simp [s'] at hmem'
  let l : List α := a :: b :: rest
  have hnd : l.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_cons.mpr ⟨hb_not, hnd_rest⟩⟩
    simp [hab, ha_not]
  have hmem : ∀ x, x ∈ l ↔ x ∈ s := by
    intro x
    simp only [l, List.mem_cons, hmem_rest, s', Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hxs⟩)
      · exact ha
      · exact hb
      · exact hxs
    · intro hxs
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · exact Or.inr (Or.inr ⟨hxb, hxa, hxs⟩)
  refine ⟨l, hnd, hmem, ?_, language_seqOfList l, rest, rfl⟩
  rw [treesOver, Set.mem_ofPred_eq, activities_seqOfList]
  ext x
  exact hmem x

/-- `treesOver (s : Set α)` is always nonempty for finite `s : Finset α`. -/
theorem treesOver_nonempty {α : Type u} (s : Finset α) : (treesOver (s : Set α)).Nonempty := by
  obtain ⟨l, _, _, hM, _⟩ := exists_seq_tree_over s
  exact ⟨seqOfList l, hM⟩

end ProcessTree

/-! ### Section 4: Directly-Follows Graph `G(L)` -/

/-- A directly-follows graph `G = (Σ, E)` pairing an activity set with a Mathlib `Digraph`
(Section 4, lines 178–179). -/
@[ext]
structure DirectlyFollowsGraph (α : Type u) : Type u where
  /-- Activity universe `Σ` of the graph. -/
  activities : Set α
  /-- Directly-follows edge relation `E` as a `Digraph`. -/
  graph : Digraph α

/-- Extract the directly-follows graph `G(L) = (Σ, E)` from an event log `L`
(Section 4, lines 178–179):
`Σ = {a | ∃ σ ∈ L, a ∈ σ}` and
`E = {(a₁, a₂) | ∃ σ ∈ L, ∃ i, i + 1 < σ.length ∧ σ[i] = a₁ ∧ σ[i + 1] = a₂}`. -/
def dfg {α : Type u} (L : EventLog α) : DirectlyFollowsGraph α where
  activities := {a | ∃ σ ∈ L, a ∈ σ}
  graph := ⟨fun a₁ a₂ =>
    ∃ σ ∈ L, ∃ (i : ℕ) (hi : i + 1 < σ.length), σ[i] = a₁ ∧ σ[i + 1] = a₂⟩

/-- Membership characterization for `(dfg L).activities`. -/
theorem mem_dfg_activities {α : Type u} {L : EventLog α} {a : α} :
    a ∈ (dfg L).activities ↔ ∃ σ ∈ L, a ∈ σ := by
  rfl

/-- Adjacency characterization for `(dfg L).graph`. -/
theorem dfg_adj_iff {α : Type u} {L : EventLog α} {a₁ a₂ : α} :
    (dfg L).graph.Adj a₁ a₂ ↔
      ∃ σ ∈ L, ∃ (i : ℕ) (hi : i + 1 < σ.length), σ[i] = a₁ ∧ σ[i + 1] = a₂ := by
  rfl

/-- Endpoints of every directly-follows edge belong to `(dfg L).activities`. -/
theorem dfg_adj_mem_activities {α : Type u} {L : EventLog α} {a₁ a₂ : α}
    (h : (dfg L).graph.Adj a₁ a₂) :
    a₁ ∈ (dfg L).activities ∧ a₂ ∈ (dfg L).activities := by
  rcases h with ⟨σ, hσ, i, hi, rfl, rfl⟩
  exact ⟨⟨σ, hσ, List.getElem_mem (Nat.lt_of_succ_lt hi)⟩, ⟨σ, hσ, List.getElem_mem hi⟩⟩

/-- The activity set of any finite event log is finite. -/
theorem dfg_activities_finite {α : Type u} (L : EventLog α) : (dfg L).activities.Finite := by
  induction L using Multiset.induction_on with
  | empty =>
    have h : (dfg (0 : EventLog α)).activities = ∅ := by
      ext a
      simp [dfg]
    rw [h]
    exact Set.finite_empty
  | cons σ s ih =>
    have h : (dfg (σ ::ₘ s)).activities = {a | a ∈ σ} ∪ (dfg s).activities := by
      ext a
      simp only [dfg, Set.mem_ofPred_eq, Multiset.mem_cons, Set.mem_union]
      constructor
      · rintro ⟨τ, rfl | hτ, ha⟩
        · exact Or.inl ha
        · exact Or.inr ⟨τ, hτ, ha⟩
      · rintro (ha | ⟨τ, hτ, ha⟩)
        · exact ⟨σ, Or.inl rfl, ha⟩
        · exact ⟨τ, Or.inr hτ, ha⟩
    rw [h]
    exact (List.finite_toSet σ).union ih

end Papers.arxiv_2408_17326

end
