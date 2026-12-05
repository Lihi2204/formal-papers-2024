module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.Dedup

/-!
# Offline Zero-Merge Bucket Sweep: Definitions and Primitives

This internal module defines the zero-merge bucket sweep simulator used by
`Papers.arxiv_2410_00209.PersistentPred` to achieve `O(E)` word space and `O((log w)^2)`
persistent predecessor query time over `E` insert/delete events on keys `< 2 ^ w` (`4 ≤ w`).
Its invariant proof lives in `Papers.arxiv_2410_00209.BucketSweepProof`.

## Main definitions

* `Papers.arxiv_2410_00209.SweepEvent`: timestamped key insertion or deletion.
* `Papers.arxiv_2410_00209.activeKeysAt`: exact sorted active key list after `step` events.
* `Papers.arxiv_2410_00209.ValidEvents`: validity predicate for alternating insert/delete sweeps.
* `Papers.arxiv_2410_00209.BucketSweep.SweepState`, `BucketSweep.runSweep`: zero-merge bucket
  sweep simulator maintaining live slots, epoch logs, `epochHist`, `prevHist`, and `xFastLogs`.
* `Papers.arxiv_2410_00209.BucketSweep.SweepInv`: master invariant structure.
-/

public section

namespace Papers.arxiv_2410_00209

/-- A sweep-line update event at timestamp `time` on key `key` with optional payload `P`. -/
inductive SweepEvent (P : Type) where
  | insert (time key : ℕ) (payload : P)
  | delete (time key : ℕ)

namespace SweepEvent

variable {P : Type}

/-- Timestamp of a sweep event. -/
@[expose] def time : SweepEvent P → ℕ
  | .insert t _ _ => t
  | .delete t _ => t

/-- Key affected by a sweep event. -/
@[expose] def key : SweepEvent P → ℕ
  | .insert _ k _ => k
  | .delete _ k => k

@[simp] theorem time_insert (t k : ℕ) (p : P) : (SweepEvent.insert t k p).time = t := rfl

@[simp] theorem time_delete (t k : ℕ) : (SweepEvent.delete t k : SweepEvent P).time = t := rfl

@[simp] theorem key_insert (t k : ℕ) (p : P) : (SweepEvent.insert t k p).key = k := rfl

@[simp] theorem key_delete (t k : ℕ) : (SweepEvent.delete t k : SweepEvent P).key = k := rfl

end SweepEvent

/-! ## Sorted-List Insert / Erase Primitives -/

/-- Insert `k` into a strictly increasing list `l` (no-op if already present). -/
@[expose] def sortedInsert (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | a :: rest =>
    if k < a then k :: a :: rest
    else if k = a then a :: rest
    else a :: sortedInsert k rest

/-- Erase `k` from a strictly increasing list `l`. -/
@[expose] def sortedErase (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    if k = a then rest
    else a :: sortedErase k rest

theorem mem_sortedInsert_iff (k x : ℕ) (l : List ℕ) :
    x ∈ sortedInsert k l ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [sortedInsert]
  | cons a rest ih =>
    unfold sortedInsert
    split_ifs with h1 h2
    · simp only [List.mem_cons]
    · subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

theorem pairwise_sortedInsert {l : List ℕ} (hl : l.Pairwise (· < ·)) (k : ℕ) :
    (sortedInsert k l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortedInsert]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    unfold sortedInsert
    split_ifs with h1 h2
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact h1
      · exact lt_trans h1 (hl.1 y hrest)
    · rw [List.pairwise_cons]; exact hl
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hl.2⟩
      rw [mem_sortedInsert_iff] at hy
      rcases hy with rfl | hrest
      · omega
      · exact hl.1 y hrest

theorem length_sortedInsert_le (k : ℕ) (l : List ℕ) :
    (sortedInsert k l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [sortedInsert]
  | cons a rest ih =>
    unfold sortedInsert
    split_ifs <;> simp; omega

theorem length_le_sortedInsert (k : ℕ) (l : List ℕ) :
    l.length ≤ (sortedInsert k l).length := by
  induction l with
  | nil => simp [sortedInsert]
  | cons a rest ih =>
    unfold sortedInsert
    split_ifs <;> simp; omega

theorem mem_sortedErase_iff {l : List ℕ} (hl : l.Pairwise (· < ·)) (k x : ℕ) :
    x ∈ sortedErase k l ↔ x ∈ l ∧ x ≠ k := by
  induction l with
  | nil => simp [sortedErase]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    unfold sortedErase
    split_ifs with h1
    · subst h1
      constructor
      · intro hx; exact ⟨List.mem_cons_of_mem _ hx, ne_of_gt (hl.1 x hx)⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
    · simp only [List.mem_cons, ih hl.2]
      constructor
      · rintro (rfl | ⟨hmem, hne⟩)
        · exact ⟨Or.inl rfl, Ne.symm h1⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨rfl | hmem, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hmem, hne⟩

theorem pairwise_sortedErase {l : List ℕ} (hl : l.Pairwise (· < ·)) (k : ℕ) :
    (sortedErase k l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortedErase]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    unfold sortedErase
    split_ifs
    · exact hl.2
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => hl.1 y ((mem_sortedErase_iff hl.2 k y).mp hy).1, ih hl.2⟩

theorem length_sortedErase_le (k : ℕ) (l : List ℕ) :
    (sortedErase k l).length ≤ l.length := by
  induction l with
  | nil => simp [sortedErase]
  | cons a rest ih =>
    unfold sortedErase
    split_ifs <;> simp; omega

theorem length_le_sortedErase_succ (k : ℕ) (l : List ℕ) :
    l.length ≤ (sortedErase k l).length + 1 := by
  induction l with
  | nil => simp [sortedErase]
  | cons a rest ih =>
    unfold sortedErase
    split_ifs <;> simp; omega

theorem append_sortedInsert_append {l₁ a l₂ : List ℕ} {k : ℕ}
    (hl₁ : ∀ x ∈ l₁, x < k) (hl₂ : ∀ x ∈ l₂, k < x) (ha : a.Pairwise (· < ·)) :
    l₁ ++ sortedInsert k a ++ l₂ = sortedInsert k (l₁ ++ a ++ l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append]
    induction a with
    | nil =>
      cases l₂ with
      | nil => simp [sortedInsert]
      | cons b rest =>
        have hkb : k < b := hl₂ b List.mem_cons_self
        simp [sortedInsert, hkb]
    | cons x rest ih =>
      rw [List.pairwise_cons] at ha
      simp only [List.cons_append]
      unfold sortedInsert
      split_ifs with h1 h2
      · rfl
      · rfl
      · simp only [List.cons_append, ih ha.2]
  | cons x rest ih =>
    have hxk : x < k := hl₁ x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < k := fun y hy => hl₁ y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append]
    conv_rhs => unfold sortedInsert
    simp only [show ¬ (k < x) by omega, show ¬ (k = x) by omega, ↓reduceIte]
    rw [← ih hrest]

theorem append_sortedErase_append {l₁ a l₂ : List ℕ} {k : ℕ}
    (hl₁ : ∀ x ∈ l₁, x ≠ k) (hl₂ : ∀ x ∈ l₂, x ≠ k) :
    l₁ ++ sortedErase k a ++ l₂ = sortedErase k (l₁ ++ a ++ l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append]
    induction a with
    | nil =>
      simp only [sortedErase, List.nil_append]
      symm
      induction l₂ with
      | nil => rfl
      | cons b rest ih2 =>
        have hne : k ≠ b := Ne.symm (hl₂ b List.mem_cons_self)
        simp only [sortedErase, hne, ↓reduceIte]
        congr 1
        exact ih2 fun x hx => hl₂ x (List.mem_cons_of_mem b hx)
    | cons x rest ih =>
      simp only [List.cons_append]
      unfold sortedErase
      split_ifs
      · rfl
      · simp only [List.cons_append, ih]
  | cons x rest ih =>
    have hne : k ≠ x := Ne.symm (hl₁ x List.mem_cons_self)
    have hrest : ∀ y ∈ rest, y ≠ k := fun y hy => hl₁ y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append]
    conv_rhs => unfold sortedErase
    simp only [hne, ↓reduceIte]
    rw [← ih hrest]

/-- Active sorted key list after processing `events` one by one. -/
@[expose] def activeKeysFold {P : Type} : List (SweepEvent P) → List ℕ
  | [] => []
  | e :: rest =>
    let cur := activeKeysFold rest
    match e with
    | .insert _ k _ => sortedInsert k cur
    | .delete _ k => sortedErase k cur

/-- Exact active sorted key list after the first `step` events of `events`. -/
@[expose] def activeKeysAt {P : Type} (events : List (SweepEvent P)) (step : ℕ) : List ℕ :=
  activeKeysFold (events.take step).reverse

theorem activeKeysAt_zero {P : Type} (events : List (SweepEvent P)) :
    activeKeysAt events 0 = [] := rfl

theorem activeKeysAt_succ {P : Type} {events : List (SweepEvent P)} {s : ℕ}
    (hs : s < events.length) :
    activeKeysAt events (s + 1) =
      match events[s]'hs with
      | .insert _ k _ => sortedInsert k (activeKeysAt events s)
      | .delete _ k => sortedErase k (activeKeysAt events s) := by
  unfold activeKeysAt
  rw [List.take_succ_eq_append_getElem hs, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  rfl

theorem activeKeysAt_succ_of_ge {P : Type} {events : List (SweepEvent P)} {s : ℕ}
    (hs : events.length ≤ s) :
    activeKeysAt events (s + 1) = activeKeysAt events s := by
  have htake : events.take (s + 1) = events.take s := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le hs]
  simp [activeKeysAt, htake]

theorem pairwise_activeKeysAt {P : Type} (events : List (SweepEvent P)) (step : ℕ) :
    (activeKeysAt events step).Pairwise (· < ·) := by
  induction step with
  | zero => simp [activeKeysAt_zero]
  | succ s ih =>
    by_cases hs : s < events.length
    · rw [activeKeysAt_succ hs]
      cases events[s]'hs with
      | insert _ k _ => exact pairwise_sortedInsert ih k
      | delete _ k => exact pairwise_sortedErase ih k
    · have htake : events.take (s + 1) = events.take s := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [activeKeysAt, htake] using ih

/-- A sequence of sweep events is valid for bitwidth `w` if all keys are `< 2 ^ w` and every
insertion acts on a currently absent key while every deletion acts on a currently present key. -/
@[expose] def ValidEvents {P : Type} (w : ℕ) (events : List (SweepEvent P)) : Prop :=
  (∀ e ∈ events, e.key < 2 ^ w) ∧
    ∀ (s : ℕ) (hs : s < events.length),
      match events[s]'hs with
      | .insert _ k _ => k ∉ activeKeysAt events s
      | .delete _ k => k ∈ activeKeysAt events s

/-! ## Zero-Merge Bucket Sweep Simulator -/

namespace BucketSweep

/-- A live bucket slot during the offline sweep. -/
structure LiveSlot where
  /-- Unique slot identifier. -/
  sid : ℕ
  /-- Lower separator key of the slot interval. -/
  sep : ℕ
  /-- Number of active keys when the slot was created. -/
  initSize : ℕ
  /-- Total updates processed in this slot since creation. -/
  totalUpd : ℕ
  /-- Updates processed in the current epoch of this slot. -/
  epochUpd : ℕ
  /-- Index of the current `EpochLog` in `SweepState.epochs`. -/
  ebid : ℕ
  /-- Current sorted list of active keys in this slot. -/
  active : List ℕ

/-- An immutable epoch log recording its sorted key universe (size `≤ 5 * w`) and timestamped
snapshots `(step, activeKeys)` (length `≤ w`). -/
structure EpochLog where
  /-- Sorted universe of keys appearing in this epoch. -/
  keys : List ℕ
  /-- Reverse-chronological `(step, activeKeys)` snapshots in this epoch. -/
  snaps : List (ℕ × List ℕ)

/-- Persistent X-fast trie entry: `(minSep, minSid, maxSep, maxSid)`. -/
abbrev XFastVal := ℕ × ℕ × ℕ × ℕ

/-- Full simulation state of the zero-merge bucket sweep at step `step`. -/
structure SweepState where
  /-- Number of sweep events processed so far. -/
  step : ℕ
  /-- Ordered list of currently live bucket slots. -/
  live : List LiveSlot
  /-- Next fresh slot identifier to allocate. -/
  nextSid : ℕ
  /-- Accumulated immutable epoch logs. -/
  epochs : List EpochLog
  /-- Per-slot reverse-chronological history of `(step, ebid)`. -/
  epochHist : List (ℕ × List (ℕ × ℕ))
  /-- Per-slot reverse-chronological history of `(step, prevSid?)`. -/
  prevHist : List (ℕ × List (ℕ × Option ℕ))
  /-- Per-level persistent X-fast trie histories over `w + 1` prefix levels. -/
  xFastLogs : List (List (ℕ × List (ℕ × Option XFastVal)))
  /-- Count of structural split/rebuild events performed so far. -/
  numStruct : ℕ
  /-- Count of epoch-refresh events performed so far. -/
  numRefresh : ℕ

/-- Look up the latest value at or before `t` in a reverse-chronological history `(step, v)` list
(entries appended at the front in strictly increasing step order). -/
@[expose] def histLatest {α : Type} (h : List (ℕ × α)) (t : ℕ) : Option α :=
  (h.find? fun p => decide (p.1 ≤ t)).map Prod.snd

@[simp] theorem histLatest_nil {α : Type} (t : ℕ) :
    histLatest ([] : List (ℕ × α)) t = none := rfl

theorem histLatest_cons_of_gt {α : Type} {h : List (ℕ × α)} {s t : ℕ} {v : α}
    (hgt : t < s) : histLatest ((s, v) :: h) t = histLatest h t := by
  unfold histLatest
  simp [show ¬ (s ≤ t) by omega]

theorem histLatest_cons_of_le {α : Type} {h : List (ℕ × α)} {s t : ℕ} {v : α}
    (hle : s ≤ t) : histLatest ((s, v) :: h) t = some v := by
  unfold histLatest
  simp [hle]

theorem histLatest_mem {α : Type} {h : List (ℕ × α)} {t : ℕ} {v : α}
    (hv : histLatest h t = some v) : ∃ s, (s, v) ∈ h := by
  unfold histLatest at hv
  cases hf : h.find? (fun p => decide (p.1 ≤ t)) with
  | none => rw [hf] at hv; cases hv
  | some p =>
    rw [hf] at hv
    have hpv : p.2 = v := Option.some.inj hv
    exact ⟨p.1, hpv ▸ List.mem_of_find?_eq_some hf⟩

theorem histLatest_eq_of_all_le {α : Type} {h : List (ℕ × α)} {m : ℕ}
    (hall : ∀ p ∈ h, p.1 ≤ m) :
    histLatest h m = h.head?.map Prod.snd := by
  cases h with
  | nil => rfl
  | cons a rest =>
    have ha : a.1 ≤ m := hall a List.mem_cons_self
    simp [histLatest, ha]

theorem histLatest_eq_of_all_le_mono {α : Type} {h : List (ℕ × α)} {m m' : ℕ}
    (hall : ∀ p ∈ h, p.1 ≤ m) (hle : m ≤ m') :
    histLatest h m' = histLatest h m := by
  rw [histLatest_eq_of_all_le hall, histLatest_eq_of_all_le (fun p hp => le_trans (hall p hp) hle)]

/-- Prepend `(s, v)` to the history of key `k` inside an association list. -/
@[expose] def assocPush {α : Type} (k s : ℕ) (v : α) :
    List (ℕ × List (ℕ × α)) → List (ℕ × List (ℕ × α))
  | [] => [(k, [(s, v)])]
  | (k', h) :: rest =>
    if k' = k then (k', (s, v) :: h) :: rest
    else (k', h) :: assocPush k s v rest

/-- Look up the history list of key `k` in an association list. -/
@[expose] def assocGet {α : Type} (k : ℕ) : List (ℕ × List (ℕ × α)) → List (ℕ × α)
  | [] => []
  | (k', h) :: rest => if k' = k then h else assocGet k rest

@[simp] theorem assocGet_nil {α : Type} (k : ℕ) :
    assocGet k ([] : List (ℕ × List (ℕ × α))) = [] := rfl

@[simp] theorem assocGet_cons {α : Type} (k k' : ℕ) (h : List (ℕ × α))
    (rest : List (ℕ × List (ℕ × α))) :
    assocGet k ((k', h) :: rest) = if k' = k then h else assocGet k rest := rfl

theorem assocGet_assocPush {α : Type} (k k' s : ℕ) (v : α) (l : List (ℕ × List (ℕ × α))) :
    assocGet k' (assocPush k s v l) =
      if k' = k then (s, v) :: assocGet k l else assocGet k' l := by
  induction l with
  | nil =>
    unfold assocPush assocGet
    by_cases h : k = k'
    · subst h; simp
    · have h' : k' ≠ k := Ne.symm h
      simp [h, h', assocGet]
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    unfold assocPush
    by_cases ha : a = k
    · subst ha
      simp only [↓reduceIte, assocGet]
      by_cases h1 : k' = a
      · subst h1; simp
      · have h2 : a ≠ k' := Ne.symm h1
        simp [h1, h2]
    · simp only [ha, ↓reduceIte, assocGet]
      by_cases hk' : a = k'
      · subst hk'
        simp only [↓reduceIte, show a ≠ k from ha]
      · simp only [hk', ↓reduceIte, ih]

theorem mem_assocGet_imp {α : Type} {k : ℕ} {l : List (ℕ × List (ℕ × α))}
    {p : ℕ × α} (hp : p ∈ assocGet k l) :
    ∃ e ∈ l, e.1 = k ∧ p ∈ e.2 := by
  induction l with
  | nil => simp [assocGet] at hp
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    unfold assocGet at hp
    split_ifs at hp with ha
    · exact ⟨(a, h), List.mem_cons_self, ha, hp⟩
    · obtain ⟨e, he, he1, he2⟩ := ih hp
      exact ⟨e, List.mem_cons_of_mem _ he, he1, he2⟩

theorem mem_assocPush_cases {α : Type} {k s : ℕ} {v : α} {l : List (ℕ × List (ℕ × α))}
    {e : ℕ × List (ℕ × α)} (he : e ∈ assocPush k s v l) :
    (e.1 = k ∧ e.2 = (s, v) :: assocGet k l) ∨ e ∈ l := by
  induction l with
  | nil =>
    simp only [assocPush, List.mem_singleton] at he
    subst he
    exact Or.inl ⟨rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    unfold assocPush at he
    split_ifs at he with ha
    · rcases List.mem_cons.mp he with rfl | hrest
      · subst ha; exact Or.inl ⟨rfl, by simp [assocGet]⟩
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    · rcases List.mem_cons.mp he with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hrest with ⟨h1, h2⟩ | hmem
        · exact Or.inl ⟨h1, by simp [assocGet, ha, h2]⟩
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- Sum of history lengths across an association list. -/
@[expose] def assocTotalLen {α : Type} (l : List (ℕ × List (ℕ × α))) : ℕ :=
  (l.map fun p => p.2.length).sum

@[simp] theorem assocTotalLen_nil {α : Type} :
    assocTotalLen ([] : List (ℕ × List (ℕ × α))) = 0 := rfl

@[simp] theorem assocTotalLen_cons {α : Type} (p : ℕ × List (ℕ × α))
    (rest : List (ℕ × List (ℕ × α))) :
    assocTotalLen (p :: rest) = p.2.length + assocTotalLen rest := rfl

theorem assocTotalLen_assocPush {α : Type} (k s : ℕ) (v : α) (l : List (ℕ × List (ℕ × α))) :
    assocTotalLen (assocPush k s v l) = assocTotalLen l + 1 := by
  induction l with
  | nil => simp [assocTotalLen, assocPush]
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    unfold assocPush
    split_ifs
    · simp [assocTotalLen]; omega
    · simp only [assocTotalLen, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem nodup_assocPush {α : Type} {l : List (ℕ × List (ℕ × α))}
    (hnd : (l.map Prod.fst).Nodup) (k s : ℕ) (v : α) :
    ((assocPush k s v l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [assocPush]
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold assocPush
    split_ifs with ha
    · rw [List.map_cons, List.nodup_cons]; exact hnd
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      rcases mem_assocPush_cases he with ⟨heq, _⟩ | hmem'
      · exact ha heq
      · exact hnd.1 (List.mem_map.mpr ⟨e, hmem', rfl⟩)

theorem assocGet_eq_of_nodup {α : Type} {l : List (ℕ × List (ℕ × α))}
    (hnd : (l.map Prod.fst).Nodup) {e : ℕ × List (ℕ × α)} (he : e ∈ l) :
    assocGet e.1 l = e.2 := by
  induction l with
  | nil => simp at he
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hrest
    · simp [assocGet]
    · have hne : a ≠ e.1 := fun h => hnd.1 (List.mem_map.mpr ⟨e, hrest, h.symm⟩)
      simp [assocGet, hne, ih hnd.2 hrest]

/-- Compute the X-fast summary `(minSep, minSid, maxSep, maxSid)` of all live slots whose separator
matches `pref` at level `ℓ`. -/
@[expose] def xFastSummaryAt (w ℓ pref : ℕ) (live : List LiveSlot) : Option XFastVal :=
  let ms := live.filter fun sl => decide (sl.sep / 2 ^ (w - ℓ) = pref)
  match ms.head?, ms.getLast? with
  | some a, some b => some (a.sep, a.sid, b.sep, b.sid)
  | _, _ => none

@[simp] theorem xFastSummaryAt_singleton (w ℓ pref : ℕ) (sl : LiveSlot) :
    xFastSummaryAt w ℓ pref [sl] =
      if sl.sep / 2 ^ (w - ℓ) = pref then some (sl.sep, sl.sid, sl.sep, sl.sid) else none := by
  unfold xFastSummaryAt
  by_cases h : sl.sep / 2 ^ (w - ℓ) = pref <;> simp [h]

theorem xFastSummaryAt_eq_of_filter_map_eq {w ℓ pref : ℕ} {l₁ l₂ : List LiveSlot}
    (heq : ((l₁.filter fun sl => decide (sl.sep / 2 ^ (w - ℓ) = pref)).map
        fun sl => (sl.sep, sl.sid)) =
      ((l₂.filter fun sl => decide (sl.sep / 2 ^ (w - ℓ) = pref)).map
        fun sl => (sl.sep, sl.sid))) :
    xFastSummaryAt w ℓ pref l₁ = xFastSummaryAt w ℓ pref l₂ := by
  unfold xFastSummaryAt
  set m₁ := l₁.filter fun sl => decide (sl.sep / 2 ^ (w - ℓ) = pref)
  set m₂ := l₂.filter fun sl => decide (sl.sep / 2 ^ (w - ℓ) = pref)
  have hhd : m₁.head?.map (fun sl => (sl.sep, sl.sid)) =
      m₂.head?.map (fun sl => (sl.sep, sl.sid)) := by
    rw [← List.head?_map, ← List.head?_map, heq]
  have hlt : m₁.getLast?.map (fun sl => (sl.sep, sl.sid)) =
      m₂.getLast?.map (fun sl => (sl.sep, sl.sid)) := by
    rw [← List.getLast?_map, ← List.getLast?_map, heq]
  cases ha1 : m₁.head? <;> cases ha2 : m₂.head? <;>
    cases hb1 : m₁.getLast? <;> cases hb2 : m₂.getLast? <;>
    simp_all

/-- Update all `w + 1` levels of `xFastLogs` after a single separator `u` is inserted or removed,
recording the new summary of prefix `u / 2 ^ (w - ℓ)` at step `s`. -/
@[expose] def pushXFast (w s u : ℕ) (live : List LiveSlot)
    (logs : List (List (ℕ × List (ℕ × Option XFastVal)))) :
    List (List (ℕ × List (ℕ × Option XFastVal))) :=
  (List.range (w + 1)).map fun ℓ =>
    let pref := u / 2 ^ (w - ℓ)
    let lvl := logs.getD ℓ []
    assocPush pref s (xFastSummaryAt w ℓ pref live) lvl

theorem pushXFast_len {w s u : ℕ} {live : List LiveSlot}
    {logs : List (List (ℕ × List (ℕ × Option XFastVal)))} :
    (pushXFast w s u live logs).length = w + 1 := by
  simp [pushXFast]

theorem pushXFast_getElem {w s u : ℕ} {live : List LiveSlot}
    {logs : List (List (ℕ × List (ℕ × Option XFastVal)))}
    (hlen : logs.length = w + 1) {ℓ : ℕ} (hℓ : ℓ ≤ w) :
    (pushXFast w s u live logs)[ℓ]'(by rw [pushXFast_len]; omega) =
      assocPush (u / 2 ^ (w - ℓ)) s (xFastSummaryAt w ℓ (u / 2 ^ (w - ℓ)) live)
        (logs[ℓ]'(by rw [hlen]; omega)) := by
  simp only [pushXFast, List.getElem_map, List.getElem_range]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]
  rfl

/-- Initial sweep state at step `0` with one empty head slot (`sid = 0`, `sep = 0`, `ebid = 0`). -/
@[expose] def initState (w : ℕ) : SweepState :=
  { step := 0
    live := [{ sid := 0, sep := 0, initSize := 0, totalUpd := 0, epochUpd := 0,
               ebid := 0, active := [] }]
    nextSid := 1
    epochs := [{ keys := [], snaps := [(0, [])] }]
    epochHist := [(0, [(0, 0)])]
    prevHist := [(0, [(0, none)])]
    xFastLogs := (List.range (w + 1)).map fun _ => [(0, [(0, some (0, 0, 0, 0))])]
    numStruct := 0
    numRefresh := 0 }

@[simp] theorem initState_step (w : ℕ) : (initState w).step = 0 := rfl

@[simp] theorem initState_live (w : ℕ) :
    (initState w).live =
      [{ sid := 0, sep := 0, initSize := 0, totalUpd := 0, epochUpd := 0,
         ebid := 0, active := [] }] := rfl

@[simp] theorem initState_nextSid (w : ℕ) : (initState w).nextSid = 1 := rfl

@[simp] theorem initState_epochs (w : ℕ) :
    (initState w).epochs = [{ keys := [], snaps := [(0, [])] }] := rfl

@[simp] theorem initState_epochHist (w : ℕ) :
    (initState w).epochHist = [(0, [(0, 0)])] := rfl

@[simp] theorem initState_prevHist (w : ℕ) :
    (initState w).prevHist = [(0, [(0, none)])] := rfl

@[simp] theorem initState_xFastLogs (w : ℕ) :
    (initState w).xFastLogs =
      (List.range (w + 1)).map fun _ => [(0, [(0, some (0, 0, 0, 0))])] := rfl

@[simp] theorem initState_numStruct (w : ℕ) : (initState w).numStruct = 0 := rfl

@[simp] theorem initState_numRefresh (w : ℕ) : (initState w).numRefresh = 0 := rfl

/-- Find the index of the rightmost live slot with `sl.sep ≤ k` (always `< live.length` when
`live` is nonempty with `live[0].sep = 0`). -/
@[expose] def findSlotIdx (live : List LiveSlot) (k : ℕ) : ℕ :=
  let idxs := (List.range live.length).filter fun i =>
    match live[i]? with
    | some sl => decide (sl.sep ≤ k)
    | none => false
  idxs.getLastD 0

/-- Append a key `k` (if new) and snapshot `(s, active)` to epoch `ebid` in `epochs`. -/
@[expose] def updateEpochLog (epochs : List EpochLog) (ebid s k : ℕ) (active : List ℕ) :
    List EpochLog :=
  epochs.modify ebid fun el =>
    { keys := sortedInsert k el.keys, snaps := (s, active) :: el.snaps }

private theorem list_getElem_modify_aux {α : Type} (l : List α) (f : α → α) (i j : ℕ)
    (hj : j < (l.modify i f).length) :
    (l.modify i f)[j]'hj = if j = i then f (l[j]'(by simpa using hj))
      else l[j]'(by simpa using hj) := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases i with
    | zero => cases j <;> simp
    | succ i' =>
      cases j with
      | zero => simp
      | succ j' => simpa [List.modify] using ih i' j' (by simpa [List.modify] using hj)

@[simp] theorem length_updateEpochLog (epochs : List EpochLog) (ebid s k : ℕ)
    (active : List ℕ) :
    (updateEpochLog epochs ebid s k active).length = epochs.length := by
  simp [updateEpochLog]

theorem getElem_updateEpochLog_self {epochs : List EpochLog} {ebid s k : ℕ}
    {active : List ℕ} (h : ebid < epochs.length) :
    (updateEpochLog epochs ebid s k active)[ebid]'(by rw [length_updateEpochLog]; exact h) =
      { keys := sortedInsert k (epochs[ebid]'h).keys,
        snaps := (s, active) :: (epochs[ebid]'h).snaps } := by
  simp [updateEpochLog]

theorem getElem_updateEpochLog_ne {epochs : List EpochLog} {ebid s k j : ℕ}
    {active : List ℕ} (hj : j < epochs.length) (hne : j ≠ ebid) :
    (updateEpochLog epochs ebid s k active)[j]'(by rw [length_updateEpochLog]; exact hj) =
      epochs[j]'hj := by
  simpa [updateEpochLog, hne] using list_getElem_modify_aux epochs
    (fun el => { keys := sortedInsert k el.keys, snaps := (s, active) :: el.snaps })
    ebid j (by simpa using hj)

/-- Execute one sweep event on state `st` (at step `s = st.step + 1`), enforcing the zero-merge
split (`|active| > 4 * w`), empty non-head drop (`active = [] ∧ sep > 0`), and epoch refresh
(`epochUpd = w`) rules. -/
@[expose] def stepSweep {P : Type} (w : ℕ) (st : SweepState) (ev : SweepEvent P) : SweepState :=
  let s := st.step + 1
  let k := ev.key
  let idx := findSlotIdx st.live k
  match st.live[idx]? with
  | none => { st with step := s }
  | some sl =>
    let newActive :=
      match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active
    let newTotal := sl.totalUpd + 1
    let newEpochUpd := sl.epochUpd + 1
    let pre := st.live.take idx
    let post := st.live.drop (idx + 1)
    if 4 * w < newActive.length then
      let leftAct := newActive.take (2 * w)
      let rightAct := newActive.drop (2 * w)
      let sepR := rightAct.headD 0
      let sidR := st.nextSid
      let ebidL := st.epochs.length
      let ebidR := st.epochs.length + 1
      let slL : LiveSlot :=
        { sid := sl.sid, sep := sl.sep, initSize := leftAct.length,
          totalUpd := 0, epochUpd := 0, ebid := ebidL, active := leftAct }
      let slR : LiveSlot :=
        { sid := sidR, sep := sepR, initSize := rightAct.length,
          totalUpd := 0, epochUpd := 0, ebid := ebidR, active := rightAct }
      let newLive := pre ++ [slL, slR] ++ post
      let newEpochs := st.epochs ++
        [{ keys := leftAct, snaps := [(s, leftAct)] },
         { keys := rightAct, snaps := [(s, rightAct)] }]
      let eh1 := assocPush sl.sid s ebidL st.epochHist
      let eh2 := assocPush sidR s ebidR eh1
      let ph1 := assocPush sidR s (some sl.sid) st.prevHist
      let ph2 :=
        match post.head? with
        | some slNext => assocPush slNext.sid s (some sidR) ph1
        | none => ph1
      let xf := pushXFast w s sepR newLive st.xFastLogs
      { step := s, live := newLive, nextSid := sidR + 1, epochs := newEpochs,
        epochHist := eh2, prevHist := ph2, xFastLogs := xf,
        numStruct := st.numStruct + 1, numRefresh := st.numRefresh }
    else if newActive.isEmpty ∧ 0 < sl.sep then
      let newLive := pre ++ post
      let ph :=
        match pre.getLast?, post.head? with
        | some slPrev, some slNext => assocPush slNext.sid s (some slPrev.sid) st.prevHist
        | _, _ => st.prevHist
      let xf := pushXFast w s sl.sep newLive st.xFastLogs
      { step := s, live := newLive, nextSid := st.nextSid, epochs := st.epochs,
        epochHist := st.epochHist, prevHist := ph, xFastLogs := xf,
        numStruct := st.numStruct + 1, numRefresh := st.numRefresh }
    else if w ≤ newEpochUpd then
      let ebidNew := st.epochs.length
      let sl' : LiveSlot :=
        { sl with epochUpd := 0, ebid := ebidNew, active := newActive, totalUpd := newTotal }
      let newLive := pre ++ [sl'] ++ post
      let newEpochs := st.epochs ++ [{ keys := newActive, snaps := [(s, newActive)] }]
      let eh := assocPush sl.sid s ebidNew st.epochHist
      { step := s, live := newLive, nextSid := st.nextSid, epochs := newEpochs,
        epochHist := eh, prevHist := st.prevHist, xFastLogs := st.xFastLogs,
        numStruct := st.numStruct, numRefresh := st.numRefresh + 1 }
    else
      let sl' : LiveSlot :=
        { sl with epochUpd := newEpochUpd, active := newActive, totalUpd := newTotal }
      let newLive := pre ++ [sl'] ++ post
      let newEpochs := updateEpochLog st.epochs sl.ebid s k newActive
      { step := s, live := newLive, nextSid := st.nextSid, epochs := newEpochs,
        epochHist := st.epochHist, prevHist := st.prevHist, xFastLogs := st.xFastLogs,
        numStruct := st.numStruct, numRefresh := st.numRefresh }

/-- Run the zero-merge bucket sweep on the first `m` events of `events`. -/
@[expose] def runSweepPrefix {P : Type} (w : ℕ) (events : List (SweepEvent P)) :
    ℕ → SweepState
  | 0 => initState w
  | m + 1 =>
    match events[m]? with
    | some ev => stepSweep w (runSweepPrefix w events m) ev
    | none => runSweepPrefix w events m

@[simp] theorem runSweepPrefix_zero {P : Type} (w : ℕ) (events : List (SweepEvent P)) :
    runSweepPrefix w events 0 = initState w := rfl

theorem runSweepPrefix_succ_of_lt {P : Type} (w : ℕ) {events : List (SweepEvent P)} {m : ℕ}
    (hm : m < events.length) :
    runSweepPrefix w events (m + 1) = stepSweep w (runSweepPrefix w events m) (events[m]'hm) := by
  simp [runSweepPrefix, List.getElem?_eq_getElem hm]

/-- Branch 1 equation for `stepSweep`: bucket split when `4 * w < newActive.length`. -/
theorem stepSweep_split {P : Type} {w : ℕ} {st : SweepState} {ev : SweepEvent P}
    {sl : LiveSlot} (hget : st.live[findSlotIdx st.live ev.key]? = some sl)
    (hsplit : 4 * w < (match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).length) :
    let s := st.step + 1
    let idx := findSlotIdx st.live ev.key
    let newActive := match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active
    let pre := st.live.take idx
    let post := st.live.drop (idx + 1)
    let leftAct := newActive.take (2 * w)
    let rightAct := newActive.drop (2 * w)
    let sepR := rightAct.headD 0
    let sidR := st.nextSid
    let ebidL := st.epochs.length
    let ebidR := st.epochs.length + 1
    let slL : LiveSlot :=
      { sid := sl.sid, sep := sl.sep, initSize := leftAct.length,
        totalUpd := 0, epochUpd := 0, ebid := ebidL, active := leftAct }
    let slR : LiveSlot :=
      { sid := sidR, sep := sepR, initSize := rightAct.length,
        totalUpd := 0, epochUpd := 0, ebid := ebidR, active := rightAct }
    let newLive := pre ++ [slL, slR] ++ post
    let newEpochs := st.epochs ++
      [{ keys := leftAct, snaps := [(s, leftAct)] },
       { keys := rightAct, snaps := [(s, rightAct)] }]
    let eh2 := assocPush sidR s ebidR (assocPush sl.sid s ebidL st.epochHist)
    let ph1 := assocPush sidR s (some sl.sid) st.prevHist
    let ph2 := match post.head? with
      | some slNext => assocPush slNext.sid s (some sidR) ph1
      | none => ph1
    stepSweep w st ev =
      { step := s, live := newLive, nextSid := sidR + 1, epochs := newEpochs,
        epochHist := eh2, prevHist := ph2,
        xFastLogs := pushXFast w s sepR newLive st.xFastLogs,
        numStruct := st.numStruct + 1, numRefresh := st.numRefresh } := by
  unfold stepSweep
  dsimp only
  rw [hget]
  dsimp only
  simp only [hsplit, ↓reduceIte]

/-- Branch 2 equation for `stepSweep`: dropping an empty non-head bucket. -/
theorem stepSweep_drop {P : Type} {w : ℕ} {st : SweepState} {ev : SweepEvent P}
    {sl : LiveSlot} (hget : st.live[findSlotIdx st.live ev.key]? = some sl)
    (hnsplit : ¬ 4 * w < (match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).length)
    (hdrop : (match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).isEmpty ∧ 0 < sl.sep) :
    let s := st.step + 1
    let idx := findSlotIdx st.live ev.key
    let pre := st.live.take idx
    let post := st.live.drop (idx + 1)
    let newLive := pre ++ post
    let ph := match pre.getLast?, post.head? with
      | some slPrev, some slNext => assocPush slNext.sid s (some slPrev.sid) st.prevHist
      | _, _ => st.prevHist
    stepSweep w st ev =
      { step := s, live := newLive, nextSid := st.nextSid, epochs := st.epochs,
        epochHist := st.epochHist, prevHist := ph,
        xFastLogs := pushXFast w s sl.sep newLive st.xFastLogs,
        numStruct := st.numStruct + 1, numRefresh := st.numRefresh } := by
  unfold stepSweep
  dsimp only
  rw [hget]
  dsimp only
  simp only [hnsplit, hdrop, and_self, ↓reduceIte]

/-- Branch 3 equation for `stepSweep`: epoch refresh when `w ≤ sl.epochUpd + 1`. -/
theorem stepSweep_refresh {P : Type} {w : ℕ} {st : SweepState} {ev : SweepEvent P}
    {sl : LiveSlot} (hget : st.live[findSlotIdx st.live ev.key]? = some sl)
    (hnsplit : ¬ 4 * w < (match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).length)
    (hndrop : ¬ ((match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).isEmpty ∧ 0 < sl.sep))
    (hrefresh : w ≤ sl.epochUpd + 1) :
    let s := st.step + 1
    let idx := findSlotIdx st.live ev.key
    let newActive := match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active
    let pre := st.live.take idx
    let post := st.live.drop (idx + 1)
    let ebidNew := st.epochs.length
    let sl' : LiveSlot :=
      { sl with epochUpd := 0, ebid := ebidNew, active := newActive, totalUpd := sl.totalUpd + 1 }
    let newLive := pre ++ [sl'] ++ post
    let newEpochs := st.epochs ++ [{ keys := newActive, snaps := [(s, newActive)] }]
    stepSweep w st ev =
      { step := s, live := newLive, nextSid := st.nextSid, epochs := newEpochs,
        epochHist := assocPush sl.sid s ebidNew st.epochHist,
        prevHist := st.prevHist, xFastLogs := st.xFastLogs,
        numStruct := st.numStruct, numRefresh := st.numRefresh + 1 } := by
  unfold stepSweep
  dsimp only
  rw [hget]
  dsimp only
  simp only [hnsplit, hndrop, hrefresh, ↓reduceIte]

/-- Branch 4 equation for `stepSweep`: in-place epoch update. -/
theorem stepSweep_inplace {P : Type} {w : ℕ} {st : SweepState} {ev : SweepEvent P}
    {sl : LiveSlot} (hget : st.live[findSlotIdx st.live ev.key]? = some sl)
    (hnsplit : ¬ 4 * w < (match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).length)
    (hndrop : ¬ ((match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active).isEmpty ∧ 0 < sl.sep))
    (hnrefresh : ¬ w ≤ sl.epochUpd + 1) :
    let s := st.step + 1
    let idx := findSlotIdx st.live ev.key
    let newActive := match ev with
      | .insert _ k' _ => sortedInsert k' sl.active
      | .delete _ k' => sortedErase k' sl.active
    let pre := st.live.take idx
    let post := st.live.drop (idx + 1)
    let sl' : LiveSlot :=
      { sl with epochUpd := sl.epochUpd + 1, active := newActive, totalUpd := sl.totalUpd + 1 }
    let newLive := pre ++ [sl'] ++ post
    stepSweep w st ev =
      { step := s, live := newLive, nextSid := st.nextSid,
        epochs := updateEpochLog st.epochs sl.ebid s ev.key newActive,
        epochHist := st.epochHist, prevHist := st.prevHist, xFastLogs := st.xFastLogs,
        numStruct := st.numStruct, numRefresh := st.numRefresh } := by
  unfold stepSweep
  dsimp only
  rw [hget]
  dsimp only
  simp only [hnsplit, hndrop, hnrefresh, ↓reduceIte]

/-- Full sweep result after processing all `events`. -/
@[expose] def runSweep {P : Type} (w : ℕ) (events : List (SweepEvent P)) : SweepState :=
  runSweepPrefix w events events.length

/-- Exact separator-interval membership predicate for slot `i` of `live`. -/
@[expose] def InSlotInterval (live : List LiveSlot) (i : ℕ) (x : ℕ) : Prop :=
  ∃ hi : i < live.length,
    (live[i]'hi).sep ≤ x ∧ ∀ hi1 : i + 1 < live.length, x < (live[i + 1]'hi1).sep

/-- Structural and historical invariants of `SweepState` at step `m` (`m ≤ events.length`)
for `4 ≤ w`. -/
structure SweepInv {P : Type} (w : ℕ) (events : List (SweepEvent P)) (m : ℕ)
    (st : SweepState) : Prop where
  step_eq : st.step = m
  live_ne : st.live ≠ []
  head_sep : ∀ h : 0 < st.live.length, (st.live[0]'h).sep = 0
  sep_strict : (st.live.map LiveSlot.sep).Pairwise (· < ·)
  sep_bound : ∀ sl ∈ st.live, sl.sep < 2 ^ w
  sid_lt : ∀ sl ∈ st.live, sl.sid < st.nextSid
  sid_nodup : (st.live.map LiveSlot.sid).Nodup
  ebid_lt : ∀ sl ∈ st.live, sl.ebid < st.epochs.length
  ebid_nodup : (st.live.map LiveSlot.ebid).Nodup
  nonhead_nonempty : ∀ sl ∈ st.live, 0 < sl.sep → sl.active ≠ []
  active_sorted : ∀ sl ∈ st.live, sl.active.Pairwise (· < ·)
  active_le_4w : ∀ sl ∈ st.live, sl.active.length ≤ 4 * w
  epochUpd_lt : ∀ sl ∈ st.live, sl.epochUpd < w
  initSize_le : ∀ sl ∈ st.live, sl.initSize ≤ 2 * w + 1
  nonhead_initSize : ∀ sl ∈ st.live, 0 < sl.sep → 2 * w ≤ sl.initSize
  drift_up : ∀ sl ∈ st.live, sl.active.length ≤ sl.initSize + sl.totalUpd
  drift_down : ∀ sl ∈ st.live, sl.initSize ≤ sl.active.length + sl.totalUpd
  partition_flatten : (st.live.map LiveSlot.active).flatten = activeKeysAt events m
  partition_bounds : ∀ (i : ℕ) (hi : i < st.live.length) x,
    x ∈ (st.live[i]'hi).active → InSlotInterval st.live i x
  cur_epoch_snaps : ∀ sl ∈ st.live,
    ∃ (he : sl.ebid < st.epochs.length),
      let el := st.epochs[sl.ebid]'he
      el.keys.length ≤ 4 * w + sl.epochUpd ∧ el.snaps.length = sl.epochUpd + 1
  all_epochs_valid : ∀ el ∈ st.epochs,
    el.keys.Pairwise (· < ·) ∧
      el.keys.length ≤ 5 * w ∧
      el.snaps.length ≤ w ∧
      (el.snaps.map Prod.fst).Pairwise (· > ·) ∧
      (∀ p ∈ el.snaps, p.1 ≤ m ∧ p.2.Pairwise (· < ·) ∧ ∀ x ∈ p.2, x ∈ el.keys)
  hist_nodup_e : (st.epochHist.map Prod.fst).Nodup
  hist_nodup_p : (st.prevHist.map Prod.fst).Nodup
  hist_steps_e : ∀ p ∈ st.epochHist, p.1 < st.nextSid ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
    ∀ q ∈ p.2, q.1 ≤ m ∧ q.2 < st.epochs.length
  hist_steps_p : ∀ p ∈ st.prevHist, p.1 < st.nextSid ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
    ∀ q ∈ p.2, q.1 ≤ m ∧ ∀ psid, q.2 = some psid → psid < st.nextSid
  xFast_len : st.xFastLogs.length = w + 1
  xFast_valid : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ w),
    let lvl := st.xFastLogs[ℓ]'(by rw [xFast_len]; omega)
    (lvl.map Prod.fst).Nodup ∧
      ∀ p ∈ lvl, p.1 < 2 ^ w ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
        ∀ q ∈ p.2, q.1 ≤ m
  hist_replay : ∀ t ≤ m,
    let stT := runSweepPrefix w events t
    (∀ sl ∈ stT.live,
      histLatest (assocGet sl.sid st.epochHist) t = some sl.ebid ∧
      ∃ (he : sl.ebid < st.epochs.length),
        histLatest (st.epochs[sl.ebid]'he).snaps t = some sl.active) ∧
    (∀ (i : ℕ) (hi : i < stT.live.length),
      histLatest (assocGet (stT.live[i]'hi).sid st.prevHist) t =
        if h0 : 0 < i then some (some (stT.live[i - 1]'(by omega)).sid) else some none) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ w) (pref : ℕ),
      let lvl := st.xFastLogs[ℓ]'(by rw [xFast_len]; omega)
      (histLatest (assocGet pref lvl) t).join = xFastSummaryAt w ℓ pref stT.live)
  pot_struct : (st.live.map LiveSlot.totalUpd).sum + 2 * w * st.numStruct ≤ m
  pot_refresh : (st.live.map LiveSlot.epochUpd).sum + w * st.numRefresh ≤ m
  nextSid_le : st.nextSid ≤ 1 + st.numStruct
  epochs_le : st.epochs.length ≤ 1 + 2 * st.numStruct + st.numRefresh
  epochHist_tot : assocTotalLen st.epochHist ≤ 1 + 2 * st.numStruct + st.numRefresh
  prevHist_tot : assocTotalLen st.prevHist ≤ 1 + 2 * st.numStruct
  xFast_tot : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ w),
    assocTotalLen (st.xFastLogs[ℓ]'(by rw [xFast_len]; omega)) ≤ 1 + st.numStruct

end BucketSweep

end Papers.arxiv_2410_00209
