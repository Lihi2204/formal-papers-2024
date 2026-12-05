module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hünkar Can Tunç, Ameya Prashant Deshmukh,
   Berk Çirisci, Constantin Enea, Andreas Pavlogiannis, "CSSTs: A Dynamic Data Structure for
   Partial Orders in Concurrent Execution Analysis", arXiv:2403.17818,
   https://arxiv.org/abs/2403.17818. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2403_17818.SuffixMinArray

import Mathlib.Data.Finset.Insert

/-!
# Minima-Indexed Sparse Segment Trees (SSTs)

This module formalizes minima-indexed Sparse Segment Trees (SSTs) supporting Section
`sec:incremental_ds` of `arXiv:2403.17818`
(*CSSTs: A Dynamic Data Structure for Partial Orders in Concurrent Execution Analysis*,
`main.tex`).

## Main definitions

- `SST`: binary tree with minima indexing (`pos`, `val`, `left`, `right`).
- `SST.Valid`: dyadic-interval and rightmost-minimum heap invariant.
- `SST.queryMin`, `SST.queryArgleq`, `SST.delete`, `SST.insert`, `SST.update`: executable
  single-path operations and exact step-count functions (`*Steps`).
- `SuffixMinSST`: bundled valid SST representing a suffix minima array `Fin m → ℕ∞`.

## Main results

- `SuffixMinSST.edgeHeight_le_min`: edge height of an SST is bounded by
  `min (Nat.clog 2 m) (arrayDensity T.toArray)` (Lemma `lem:sparse_tree_height`, `main.tex:232`).
- `SuffixMinSST.minQuery_eq`, `SuffixMinSST.argleqQuery_eq`, `SuffixMinSST.toArray_updateEntry`:
  exact functional correctness of `min`, `argleq`, and `update`.
- `SuffixMinSST.minQuerySteps_le`, `SuffixMinSST.argleqQuerySteps_le`,
  `SuffixMinSST.updateEntrySteps_le`: exact `O(height)` step bounds.
-/

public section

namespace Papers.arxiv_2403_17818

/-- Minima-indexed Sparse Segment Tree storing finite entries `(pos, val)`. -/
inductive SST where
  /-- Empty subtree (represents all `⊤` entries on its dyadic interval). -/
  | nil : SST
  /-- Node storing the rightmost minimum `(pos, val)` among non-ancestor entries in its interval,
  with left and right subtrees covering the two halves of the interval. -/
  | node (pos : ℕ) (val : ℕ) (left right : SST) : SST
  deriving DecidableEq

namespace SST

/-- Minima-indexing preference: `(p₁, v₁)` beats `(p₂, v₂)` iff `v₁ < v₂` or
(`v₁ = v₂` and `p₂ < p₁`), breaking minimum ties by rightmost index. -/
def beats (p₁ v₁ p₂ v₂ : ℕ) : Bool :=
  decide (v₁ < v₂ ∨ (v₁ = v₂ ∧ p₂ < p₁))

/-- Predicate form of `beats`. -/
theorem beats_eq_true_iff {p₁ v₁ p₂ v₂ : ℕ} :
    beats p₁ v₁ p₂ v₂ = true ↔ v₁ < v₂ ∨ (v₁ = v₂ ∧ p₂ < p₁) := by
  simp [beats]

private theorem beats_trans {p₁ v₁ p₂ v₂ p₃ v₃ : ℕ}
    (h₁ : beats p₁ v₁ p₂ v₂ = true) (h₂ : beats p₂ v₂ p₃ v₃ = true) :
    beats p₁ v₁ p₃ v₃ = true := by
  rw [beats_eq_true_iff] at h₁ h₂ ⊢
  omega

private theorem beats_of_false_of_ne {p₁ v₁ p₂ v₂ : ℕ}
    (hf : beats p₁ v₁ p₂ v₂ = false) (hne : p₁ ≠ p₂) :
    beats p₂ v₂ p₁ v₁ = true := by
  have hnot : ¬ (v₁ < v₂ ∨ (v₁ = v₂ ∧ p₂ < p₁)) := by
    intro h
    have ht := beats_eq_true_iff.mpr h
    rw [hf] at ht
    exact Bool.false_ne_true ht
  rw [beats_eq_true_iff]
  omega

private theorem le_of_beats {p₁ v₁ p₂ v₂ : ℕ} (h : beats p₁ v₁ p₂ v₂ = true) : v₁ ≤ v₂ := by
  rw [beats_eq_true_iff] at h
  omega

/-- Set of array indices stored in an SST. -/
def keys : SST → Finset ℕ
  | .nil => ∅
  | .node p _ l r => Insert.insert p (l.keys ∪ r.keys)

/-- Partial map `ℕ → ℕ∞` represented by an SST. -/
noncomputable def toMap : SST → ℕ → ℕ∞
  | .nil, _ => ⊤
  | .node p v l r, q => if q = p then (v : ℕ∞) else min (l.toMap q) (r.toMap q)

/-- Index stored at the root of an SST (`0` if empty). -/
def rootPos : SST → ℕ
  | .nil => 0
  | .node p _ _ _ => p

/-- Value stored at the root of an SST (`⊤` if empty). -/
def rootVal : SST → ℕ∞
  | .nil => ⊤
  | .node _ v _ _ => (v : ℕ∞)

/-- Boolean check `t.rootVal ≤ a`. -/
def rootLe (t : SST) (a : ℕ) : Bool :=
  match t with
  | .nil => false
  | .node _ v _ _ => decide (v ≤ a)

private theorem min_top_right (x : ℕ∞) : min x ⊤ = x :=
  min_eq_left le_top

private theorem min_top_left (x : ℕ∞) : min ⊤ x = x :=
  min_eq_right le_top

private theorem rootLe_eq_true_iff (t : SST) (a : ℕ) :
    t.rootLe a = true ↔ t.rootVal ≤ (a : ℕ∞) := by
  cases t with
  | nil =>
    simp only [rootLe, rootVal, Bool.false_eq_true, false_iff]
    exact fun hle ↦ not_lt_of_ge hle (ENat.natCast_lt_top a)
  | node _ v _ _ =>
    simp only [rootLe, rootVal, decide_eq_true_eq, ENat.natCast_le_natCast]

/-- Number of nodes allocated in an SST. -/
def nodeCount : SST → ℕ
  | .nil => 0
  | .node _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Node-count height (number of nodes on the longest root-to-leaf path). -/
def nodeHeight : SST → ℕ
  | .nil => 0
  | .node _ _ l r => 1 + max l.nodeHeight r.nodeHeight

/-- Edge height (number of edges on the longest root-to-leaf path; `0` for empty or leaf). -/
def edgeHeight : SST → ℕ
  | .nil => 0
  | .node _ _ .nil .nil => 0
  | .node _ _ l r => 1 + max l.edgeHeight r.edgeHeight

/-- `nodeHeight` never exceeds `nodeCount`. -/
theorem nodeHeight_le_nodeCount (t : SST) : t.nodeHeight ≤ t.nodeCount := by
  induction t with
  | nil => exact le_rfl
  | node _ _ l r ihl ihr =>
    simp only [nodeHeight, nodeCount]
    omega

/-- `edgeHeight` never exceeds `nodeCount`. -/
theorem edgeHeight_le_nodeCount (t : SST) : t.edgeHeight ≤ t.nodeCount := by
  induction t with
  | nil => exact le_rfl
  | node _ _ l r ihl ihr =>
    cases l <;> cases r
    · simp [edgeHeight]
    · simp only [edgeHeight, nodeCount] at ihl ihr ⊢; omega
    · simp only [edgeHeight, nodeCount] at ihl ihr ⊢; omega
    · simp only [edgeHeight, nodeCount] at ihl ihr ⊢; omega

/-- `nodeHeight` is at most `edgeHeight + 1`. -/
theorem nodeHeight_le_edgeHeight_add_one (t : SST) : t.nodeHeight ≤ t.edgeHeight + 1 := by
  induction t with
  | nil => simp [nodeHeight, edgeHeight]
  | node _ _ l r ihl ihr =>
    cases l <;> cases r
    · simp [nodeHeight, edgeHeight]
    · simp only [nodeHeight, edgeHeight] at ihl ihr ⊢; omega
    · simp only [nodeHeight, edgeHeight] at ihl ihr ⊢; omega
    · simp only [nodeHeight, edgeHeight] at ihl ihr ⊢; omega

private theorem toMap_eq_top_of_notMem_keys (t : SST) {q : ℕ} (hq : q ∉ t.keys) :
    t.toMap q = ⊤ := by
  induction t with
  | nil => rfl
  | node p v l r ihl ihr =>
    simp only [keys, Finset.mem_insert, Finset.mem_union, not_or] at hq
    rcases hq with ⟨hne, hl, hr⟩
    simp [toMap, hne, ihl hl, ihr hr]

private theorem toMap_lt_top_of_mem_keys (t : SST) {q : ℕ} (hq : q ∈ t.keys) :
    t.toMap q < ⊤ := by
  induction t with
  | nil => simp [keys] at hq
  | node p v l r ihl ihr =>
    simp only [keys, Finset.mem_insert, Finset.mem_union] at hq
    by_cases hqp : q = p
    · simp [toMap, hqp, ENat.natCast_lt_top]
    · simp only [toMap, hqp, ↓reduceIte]
      rcases hq with rfl | hl | hr
      · exact (hqp rfl).elim
      · exact lt_of_le_of_lt (min_le_left _ _) (ihl hl)
      · exact lt_of_le_of_lt (min_le_right _ _) (ihr hr)

/-- A position `q` has a finite entry in `t.toMap` iff `q ∈ t.keys`. -/
theorem toMap_ne_top_iff (t : SST) (q : ℕ) : t.toMap q ≠ ⊤ ↔ q ∈ t.keys := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (t.toMap_eq_top_of_notMem_keys hnot)
  · intro hmem
    exact ne_of_lt (t.toMap_lt_top_of_mem_keys hmem)

private theorem mem_keys_of_toMap_le (t : SST) {q a : ℕ} (hq : t.toMap q ≤ (a : ℕ∞)) :
    q ∈ t.keys :=
  (t.toMap_ne_top_iff q).mp (ne_of_lt (lt_of_le_of_lt hq (ENat.natCast_lt_top a)))

/-- Minima-indexing invariant for an SST over the closed dyadic interval `[lo, hi]`. -/
inductive Valid : ℕ → ℕ → SST → Prop where
  /-- An empty tree is valid over any interval `[lo, hi]`. -/
  | nil {lo hi : ℕ} : Valid lo hi .nil
  /-- A non-empty node `(p, v)` with children `l, r` over `[lo, hi]`. -/
  | node {lo hi p v : ℕ} {l r : SST}
      (hlo : lo ≤ p)
      (hhi : p ≤ hi)
      (hleaf : lo = hi → l = .nil ∧ r = .nil)
      (hl : lo < hi → Valid lo ((lo + hi) / 2) l)
      (hr : lo < hi → Valid ((lo + hi) / 2 + 1) hi r)
      (hp_l : p ∉ l.keys)
      (hp_r : p ∉ r.keys)
      (hmin_l : ∀ q ∈ l.keys, beats p v q (l.toMap q).toNat = true)
      (hmin_r : ∀ q ∈ r.keys, beats p v q (r.toMap q).toNat = true) :
      Valid lo hi (.node p v l r)

/-- All keys in a valid SST over `[lo, hi]` lie in `[lo, hi]`. -/
theorem Valid.mem_keys_bounds {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) {q : ℕ}
    (hq : q ∈ t.keys) : lo ≤ q ∧ q ≤ hi := by
  induction hv with
  | nil => simp [keys] at hq
  | @node lo hi p _ _ _ hlo hhi hleaf _ _ _ _ _ _ ihl ihr =>
    simp only [keys, Finset.mem_insert, Finset.mem_union] at hq
    rcases hq with rfl | hql | hqr
    · exact ⟨hlo, hhi⟩
    · by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, _⟩
        simp [keys] at hql
      · have hlt : lo < hi := by omega
        have ⟨h₁, h₂⟩ := ihl hlt hql
        exact ⟨h₁, by omega⟩
    · by_cases heq : lo = hi
      · rcases hleaf heq with ⟨_, rfl⟩
        simp [keys] at hqr
      · have hlt : lo < hi := by omega
        have ⟨h₁, h₂⟩ := ihr hlt hqr
        exact ⟨by omega, h₂⟩

private theorem Valid.disjoint_children {lo hi p v : ℕ} {l r : SST}
    (hv : (SST.node p v l r).Valid lo hi) : Disjoint l.keys r.keys := by
  cases hv with
  | node hlo hhi hleaf hl hr _ _ _ _ =>
    rw [Finset.disjoint_left]
    intro q hql hqr
    by_cases heq : lo = hi
    · rcases hleaf heq with ⟨rfl, _⟩
      simp [keys] at hql
    · have hlt : lo < hi := by omega
      have h₁ := (hl hlt).mem_keys_bounds hql
      have h₂ := (hr hlt).mem_keys_bounds hqr
      omega

/-- Every node in a valid SST stores a distinct key, so `t.nodeCount = t.keys.card`. -/
theorem Valid.nodeCount_eq_card_keys {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) :
    t.nodeCount = t.keys.card := by
  induction hv with
  | nil => simp [nodeCount, keys]
  | @node lo hi p v l r hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r ihl ihr =>
    have hdisj : Disjoint l.keys r.keys :=
      (Valid.node hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r).disjoint_children
    have hp_lr : p ∉ l.keys ∪ r.keys := by simp [hp_l, hp_r]
    simp only [nodeCount, keys, Finset.card_insert_of_notMem hp_lr,
      Finset.card_union_of_disjoint hdisj]
    by_cases heq : lo = hi
    · rcases hleaf heq with ⟨rfl, rfl⟩
      simp [nodeCount, keys]
    · have hlt : lo < hi := by omega
      rw [ihl hlt, ihr hlt]
      omega

private theorem Valid.rootVal_le_toMap {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) (q : ℕ) :
    t.rootVal ≤ t.toMap q := by
  cases hv with
  | nil => exact le_rfl
  | @node _ _ _ _ l r _ _ _ _ _ _ _ hmin_l hmin_r =>
    simp only [rootVal, toMap]
    split_ifs with hqp
    · exact le_rfl
    · refine le_min ?_ ?_
      · by_cases hql : q ∈ l.keys
        · have hne : l.toMap q ≠ ⊤ := (l.toMap_ne_top_iff q).mpr hql
          rw [← ENat.natCast_toNat hne]
          exact ENat.natCast_le_natCast.mpr (le_of_beats (hmin_l q hql))
        · rw [l.toMap_eq_top_of_notMem_keys hql]
          exact le_top
      · by_cases hqr : q ∈ r.keys
        · have hne : r.toMap q ≠ ⊤ := (r.toMap_ne_top_iff q).mpr hqr
          rw [← ENat.natCast_toNat hne]
          exact ENat.natCast_le_natCast.mpr (le_of_beats (hmin_r q hqr))
        · rw [r.toMap_eq_top_of_notMem_keys hqr]
          exact le_top

private theorem Valid.toMap_left_of_mem {lo hi p v : ℕ} {l r : SST}
    (hv : (SST.node p v l r).Valid lo hi) {q : ℕ} (hq : q ∈ l.keys) :
    (SST.node p v l r).toMap q = l.toMap q := by
  have hdisj := hv.disjoint_children
  cases hv with
  | node _ _ _ _ _ hp_l _ _ _ =>
    have hqp : q ≠ p := fun heq ↦ hp_l (heq ▸ hq)
    have hqr : q ∉ r.keys := Finset.disjoint_left.mp hdisj hq
    simp [toMap, hqp, r.toMap_eq_top_of_notMem_keys hqr]

private theorem Valid.toMap_right_of_mem {lo hi p v : ℕ} {l r : SST}
    (hv : (SST.node p v l r).Valid lo hi) {q : ℕ} (hq : q ∈ r.keys) :
    (SST.node p v l r).toMap q = r.toMap q := by
  have hdisj := hv.disjoint_children
  cases hv with
  | node _ _ _ _ _ _ hp_r _ _ =>
    have hqp : q ≠ p := fun heq ↦ hp_r (heq ▸ hq)
    have hql : q ∉ l.keys := Finset.disjoint_right.mp hdisj hq
    simp [toMap, hqp, l.toMap_eq_top_of_notMem_keys hql]

private theorem Valid.beats_of_mem_erase_root {lo hi p v : ℕ} {l r : SST}
    (hv : (SST.node p v l r).Valid lo hi) {q : ℕ}
    (hq : q ∈ (SST.node p v l r).keys.erase p) :
    beats p v q ((SST.node p v l r).toMap q).toNat = true := by
  have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqmem : q ∈ (SST.node p v l r).keys := (Finset.mem_erase.mp hq).2
  cases hv with
  | node hlo hhi hleaf hl hr hp_l hp_r hml hmr =>
    have hfull := Valid.node hlo hhi hleaf hl hr hp_l hp_r hml hmr
    simp only [keys, Finset.mem_insert, Finset.mem_union] at hqmem
    rcases hqmem with rfl | hql' | hqr'
    · exact (hqne rfl).elim
    · rw [hfull.toMap_left_of_mem hql']
      exact hml q hql'
    · rw [hfull.toMap_right_of_mem hqr']
      exact hmr q hqr'

private theorem clog_two_half_succ_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 ((len + 1) / 2) + 1 ≤ Nat.clog 2 len := by
  have hle_pow : len ≤ 2 ^ Nat.clog 2 len :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl
  have hpos : 1 ≤ Nat.clog 2 len := by
    by_contra h0
    have hzero : Nat.clog 2 len = 0 := by omega
    rw [hzero, pow_zero] at hle_pow
    omega
  set c := Nat.clog 2 len - 1
  have hc_eq : Nat.clog 2 len = c + 1 := by omega
  rw [hc_eq, pow_succ'] at hle_pow
  have hhalf : (len + 1) / 2 ≤ 2 ^ c := by omega
  have hclog : Nat.clog 2 ((len + 1) / 2) ≤ c :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhalf
  omega

/-- Edge height of a valid SST over `[lo, hi]` is at most `Nat.clog 2 (hi - lo + 1)`. -/
theorem Valid.edgeHeight_le_clog {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) :
    t.edgeHeight ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hv with
  | nil => simp [edgeHeight]
  | @node lo hi _ _ l r hlo hhi hleaf _ _ _ _ _ _ ihl ihr =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [edgeHeight]
      | node _ _ _ _ =>
        have hlt : lo < hi := by
          by_contra hge
          cases (hleaf (by omega)).2
        have hsub : hi - ((lo + hi) / 2 + 1) + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
        have hr_le := (ihr hlt).trans (Nat.clog_mono_right 2 hsub)
        have hstep := clog_two_half_succ_le (len := hi - lo + 1) (by omega)
        simp only [edgeHeight]
        omega
    | node _ _ _ _ =>
      have hlt : lo < hi := by
        by_contra hge
        cases (hleaf (by omega)).1
      have hsub_l : (lo + hi) / 2 - lo + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have hsub_r : hi - ((lo + hi) / 2 + 1) + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have hl_le := (ihl hlt).trans (Nat.clog_mono_right 2 hsub_l)
      have hr_le := (ihr hlt).trans (Nat.clog_mono_right 2 hsub_r)
      have hstep := clog_two_half_succ_le (len := hi - lo + 1) (by omega)
      simp only [edgeHeight]
      omega

/-! #### Suffix Minimum Query (`queryMin`) -/

/-- Single-path suffix minimum query `min_{q ≥ i} t.toMap q`. -/
noncomputable def queryMin (t : SST) (lo hi i : ℕ) : ℕ∞ :=
  match t with
  | .nil => ⊤
  | .node p v l r =>
      if i ≤ p then
        (v : ℕ∞)
      else
        let mid := (lo + hi) / 2
        if mid < i then queryMin r (mid + 1) hi i
        else min (queryMin l lo mid i) r.rootVal

/-- Exact node-visit step count of `queryMin`. -/
def queryMinSteps (t : SST) (lo hi i : ℕ) : ℕ :=
  match t with
  | .nil => 1
  | .node p _ l r =>
      if i ≤ p then
        1
      else
        let mid := (lo + hi) / 2
        if mid < i then 1 + queryMinSteps r (mid + 1) hi i
        else 1 + queryMinSteps l lo mid i

/-- `queryMin` visits at most `t.nodeHeight + 1` nodes. -/
theorem queryMinSteps_le (t : SST) (lo hi i : ℕ) :
    t.queryMinSteps lo hi i ≤ t.nodeHeight + 1 := by
  induction t generalizing lo hi with
  | nil => simp [queryMinSteps, nodeHeight]
  | node _ _ l r ihl ihr =>
    simp only [queryMinSteps, nodeHeight]
    split_ifs
    · omega
    · have := ihr ((lo + hi) / 2 + 1) hi; omega
    · have := ihl lo ((lo + hi) / 2); omega

/-- `queryMin` is a lower bound for all suffix entries `t.toMap q` (`i ≤ q`). -/
theorem Valid.queryMin_le_toMap {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) (i q : ℕ)
    (hiq : i ≤ q) : t.queryMin lo hi i ≤ t.toMap q := by
  induction hv with
  | nil => exact le_top
  | @node lo hi p v l r hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r ihl ihr =>
    have hfull := Valid.node hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r
    simp only [queryMin]
    split_ifs with hip hmid
    · exact hfull.rootVal_le_toMap q
    · have hqp : q ≠ p := by omega
      by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        simp [queryMin, toMap, hqp]
      · have hlt : lo < hi := by omega
        have hql : q ∉ l.keys := fun hmem ↦ by
          have hb := (hl hlt).mem_keys_bounds hmem
          omega
        simp only [toMap, hqp, ↓reduceIte, l.toMap_eq_top_of_notMem_keys hql,
          min_top_left]
        exact ihr hlt
    · have hqp : q ≠ p := by omega
      by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        simp [queryMin, rootVal, toMap, hqp]
      · have hlt : lo < hi := by omega
        simp only [toMap, hqp, ↓reduceIte]
        exact min_le_min (ihl hlt) ((hr hlt).rootVal_le_toMap q)

/-- `queryMin` is the greatest lower bound for all suffix entries `t.toMap q` (`i ≤ q`). -/
theorem Valid.le_queryMin {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) (i : ℕ) :
    ∀ {b : ℕ∞}, (∀ q, i ≤ q → b ≤ t.toMap q) → b ≤ t.queryMin lo hi i := by
  induction hv with
  | nil =>
    intro _ _
    exact le_top
  | @node lo hi p v l r hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r ihl ihr =>
    intro b hb
    have hfull := Valid.node hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r
    simp only [queryMin]
    split_ifs with hip hmid
    · simpa [toMap] using hb p hip
    · by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        exact le_top
      · have hlt : lo < hi := by omega
        refine ihr hlt fun q hiq ↦ ?_
        by_cases hqr : q ∈ r.keys
        · rw [← hfull.toMap_right_of_mem hqr]
          exact hb q hiq
        · rw [r.toMap_eq_top_of_notMem_keys hqr]
          exact le_top
    · by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        exact le_top
      · have hlt : lo < hi := by omega
        refine le_min ?_ ?_
        · refine ihl hlt fun q hiq ↦ ?_
          by_cases hql : q ∈ l.keys
          · rw [← hfull.toMap_left_of_mem hql]
            exact hb q hiq
          · rw [l.toMap_eq_top_of_notMem_keys hql]
            exact le_top
        · cases r with
          | nil => exact le_top
          | node rp rv rl rr =>
            have hrp_mem : rp ∈ (SST.node rp rv rl rr).keys := by simp [keys]
            have hrp_b := (hr hlt).mem_keys_bounds hrp_mem
            have hbp := hb rp (by omega)
            rw [hfull.toMap_right_of_mem hrp_mem] at hbp
            simpa [toMap, rootVal] using hbp

/-! #### Predecessor / `argleq` Query (`queryArgleq`) -/

/-- Auxiliary maximum combining a known index `x` with an optional index `Option ℕ`. -/
def optMax (x : ℕ) : Option ℕ → Option ℕ
  | none => some x
  | some y => some (max x y)

/-- Single-path `argleq` query returning the largest index `q` with `t.toMap q ≤ a`. -/
def queryArgleq (t : SST) (lo hi a : ℕ) : Option ℕ :=
  match t with
  | .nil => none
  | .node p v l r =>
      if a < v then
        none
      else
        let mid := (lo + hi) / 2
        if mid < p then
          optMax p (queryArgleq r (mid + 1) hi a)
        else if r.rootLe a then
          queryArgleq r (mid + 1) hi a
        else
          optMax p (queryArgleq l lo mid a)

/-- Exact node-visit step count of `queryArgleq`. -/
def queryArgleqSteps (t : SST) (lo hi a : ℕ) : ℕ :=
  match t with
  | .nil => 1
  | .node p v l r =>
      if a < v then
        1
      else
        let mid := (lo + hi) / 2
        if mid < p then
          1 + queryArgleqSteps r (mid + 1) hi a
        else if r.rootLe a then
          1 + queryArgleqSteps r (mid + 1) hi a
        else
          1 + queryArgleqSteps l lo mid a

/-- `queryArgleq` visits at most `t.nodeHeight + 1` nodes. -/
theorem queryArgleqSteps_le (t : SST) (lo hi a : ℕ) :
    t.queryArgleqSteps lo hi a ≤ t.nodeHeight + 1 := by
  induction t generalizing lo hi with
  | nil => simp [queryArgleqSteps, nodeHeight]
  | node p v l r ihl ihr =>
    simp only [queryArgleqSteps, nodeHeight]
    split_ifs
    · omega
    · have := ihr ((lo + hi) / 2 + 1) hi; omega
    · have := ihr ((lo + hi) / 2 + 1) hi; omega
    · have := ihl lo ((lo + hi) / 2); omega

private theorem Valid.queryArgleq_spec {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) (a : ℕ) :
    match t.queryArgleq lo hi a with
    | none => ∀ q, ¬ (t.toMap q ≤ (a : ℕ∞))
    | some x => t.toMap x ≤ (a : ℕ∞) ∧ ∀ q, t.toMap q ≤ (a : ℕ∞) → q ≤ x := by
  induction hv with
  | nil =>
    intro q hle
    exact not_lt_of_ge hle (ENat.natCast_lt_top a)
  | @node lo hi p v l r hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r ihl ihr =>
    have hfull := Valid.node hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r
    simp only [queryArgleq]
    split_ifs with hav hmidp hrle
    · intro q hle
      exact not_lt_of_ge ((hfull.rootVal_le_toMap q).trans hle) (ENat.natCast_lt_natCast.mpr hav)
    · have hlt : lo < hi := by omega
      have hspec_r := ihr hlt
      cases hq_r : r.queryArgleq ((lo + hi) / 2 + 1) hi a with
      | none =>
        rw [hq_r] at hspec_r
        simp only [optMax]
        refine ⟨by simp only [toMap, ↓reduceIte]; exact ENat.natCast_le_natCast.mpr (by omega),
          fun q hq ↦ ?_⟩
        have hq_key := (SST.node p v l r).mem_keys_of_toMap_le hq
        simp only [keys, Finset.mem_insert, Finset.mem_union] at hq_key
        rcases hq_key with rfl | hql | hqr
        · exact le_rfl
        · have hb := (hl hlt).mem_keys_bounds hql; omega
        · rw [hfull.toMap_right_of_mem hqr] at hq
          exact (hspec_r q hq).elim
      | some y =>
        rw [hq_r] at hspec_r
        rcases hspec_r with ⟨hy_le, hy_max⟩
        have hy_key := r.mem_keys_of_toMap_le hy_le
        simp only [optMax]
        refine ⟨?_, fun q hq ↦ ?_⟩
        · rcases le_total p y with hpy | hyp
          · rw [max_eq_right hpy, hfull.toMap_right_of_mem hy_key]; exact hy_le
          · rw [max_eq_left hyp]
            simp only [toMap, ↓reduceIte]
            exact ENat.natCast_le_natCast.mpr (by omega)
        · have hq_key := (SST.node p v l r).mem_keys_of_toMap_le hq
          simp only [keys, Finset.mem_insert, Finset.mem_union] at hq_key
          rcases hq_key with rfl | hql | hqr
          · exact le_max_left q y
          · have hb := (hl hlt).mem_keys_bounds hql
            exact le_trans (by omega) (le_max_left p y)
          · rw [hfull.toMap_right_of_mem hqr] at hq
            exact le_trans (hy_max q hq) (le_max_right p y)
    · by_cases heq : lo = hi
      · rcases hleaf heq with ⟨_, rfl⟩
        simp [rootLe] at hrle
      · have hlt : lo < hi := by omega
        have hspec_r := ihr hlt
        cases hq_r : r.queryArgleq ((lo + hi) / 2 + 1) hi a with
        | none =>
          rw [hq_r] at hspec_r
          have hr_val := (r.rootLe_eq_true_iff a).mp hrle
          cases r with
          | nil => exact (not_lt_of_ge hr_val (ENat.natCast_lt_top a)).elim
          | node rp rv rl rr =>
            exact (hspec_r rp (by simpa [toMap, rootVal] using hr_val)).elim
        | some y =>
          rw [hq_r] at hspec_r
          rcases hspec_r with ⟨hy_le, hy_max⟩
          have hy_key := r.mem_keys_of_toMap_le hy_le
          have hy_b := (hr hlt).mem_keys_bounds hy_key
          refine ⟨by rw [hfull.toMap_right_of_mem hy_key]; exact hy_le, fun q hq ↦ ?_⟩
          have hq_key := (SST.node p v l r).mem_keys_of_toMap_le hq
          simp only [keys, Finset.mem_insert, Finset.mem_union] at hq_key
          rcases hq_key with rfl | hql | hqr
          · omega
          · have hb := (hl hlt).mem_keys_bounds hql; omega
          · rw [hfull.toMap_right_of_mem hqr] at hq; exact hy_max q hq
    · have hnot_r : ∀ q, ¬ (r.toMap q ≤ (a : ℕ∞)) := by
        intro q hqr
        by_cases heq : lo = hi
        · rcases hleaf heq with ⟨_, rfl⟩
          exact not_lt_of_ge hqr (ENat.natCast_lt_top a)
        · have hlt : lo < hi := by omega
          exact hrle ((r.rootLe_eq_true_iff a).mpr (((hr hlt).rootVal_le_toMap q).trans hqr))
      by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        simp only [queryArgleq, optMax]
        refine ⟨by simp only [toMap, ↓reduceIte]; exact ENat.natCast_le_natCast.mpr (by omega),
          fun q hq ↦ ?_⟩
        have hq_key := (SST.node p v .nil .nil).mem_keys_of_toMap_le hq
        simp only [keys, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false]
          at hq_key
        exact le_of_eq hq_key
      · have hlt : lo < hi := by omega
        have hspec_l := ihl hlt
        cases hq_l : l.queryArgleq lo ((lo + hi) / 2) a with
        | none =>
          rw [hq_l] at hspec_l
          simp only [optMax]
          refine ⟨by simp only [toMap, ↓reduceIte]; exact ENat.natCast_le_natCast.mpr (by omega),
          fun q hq ↦ ?_⟩
          have hq_key := (SST.node p v l r).mem_keys_of_toMap_le hq
          simp only [keys, Finset.mem_insert, Finset.mem_union] at hq_key
          rcases hq_key with rfl | hql | hqr
          · exact le_rfl
          · rw [hfull.toMap_left_of_mem hql] at hq; exact (hspec_l q hq).elim
          · rw [hfull.toMap_right_of_mem hqr] at hq; exact (hnot_r q hq).elim
        | some y =>
          rw [hq_l] at hspec_l
          rcases hspec_l with ⟨hy_le, hy_max⟩
          have hy_key := l.mem_keys_of_toMap_le hy_le
          simp only [optMax]
          refine ⟨?_, fun q hq ↦ ?_⟩
          · rcases le_total p y with hpy | hyp
            · rw [max_eq_right hpy, hfull.toMap_left_of_mem hy_key]; exact hy_le
            · rw [max_eq_left hyp]
              simp only [toMap, ↓reduceIte]
              exact ENat.natCast_le_natCast.mpr (by omega)
          · have hq_key := (SST.node p v l r).mem_keys_of_toMap_le hq
            simp only [keys, Finset.mem_insert, Finset.mem_union] at hq_key
            rcases hq_key with rfl | hql | hqr
            · exact le_max_left q y
            · rw [hfull.toMap_left_of_mem hql] at hq
              exact le_trans (hy_max q hq) (le_max_right p y)
            · rw [hfull.toMap_right_of_mem hqr] at hq
              exact (hnot_r q hq).elim

/-! #### Deletion (`popRoot`, `delete`), Insertion (`insert`), and Update (`update`) -/

/-- Remove the root entry of a non-empty SST by promoting the higher-priority child root along a
single root-to-leaf path. -/
def popRoot : SST → SST
  | .nil => .nil
  | .node _ _ l r =>
      match l, r with
      | .nil, .nil => .nil
      | .nil, r@(.node rp rv _ _) => .node rp rv .nil (popRoot r)
      | l@(.node lp lv _ _), .nil => .node lp lv (popRoot l) .nil
      | l@(.node lp lv _ _), r@(.node rp rv _ _) =>
          if rv ≤ lv then .node rp rv l (popRoot r)
          else .node lp lv (popRoot l) r

/-- Exact node-visit step count of `popRoot`. -/
def popRootSteps : SST → ℕ
  | .nil => 1
  | .node _ _ l r =>
      match l, r with
      | .nil, .nil => 1
      | .nil, r@(.node _ _ _ _) => 1 + popRootSteps r
      | l@(.node _ _ _ _), .nil => 1 + popRootSteps l
      | l@(.node _ lv _ _), r@(.node _ rv _ _) =>
          if rv ≤ lv then 1 + popRootSteps r
          else 1 + popRootSteps l

private theorem popRootSteps_le (t : SST) : t.popRootSteps ≤ t.nodeHeight + 1 := by
  induction t with
  | nil => simp [popRootSteps, nodeHeight]
  | node _ _ l r ihl ihr =>
    cases l <;> cases r
    · simp [popRootSteps, nodeHeight]
    · simp only [popRootSteps, nodeHeight] at ihr ⊢; omega
    · simp only [popRootSteps, nodeHeight] at ihl ⊢; omega
    · simp only [popRootSteps, nodeHeight] at ihl ihr ⊢
      split_ifs <;> omega

private theorem nodeHeight_popRoot_le (t : SST) : t.popRoot.nodeHeight ≤ t.nodeHeight := by
  induction t with
  | nil => simp [popRoot, nodeHeight]
  | node _ _ l r ihl ihr =>
    cases l <;> cases r
    · simp [popRoot, nodeHeight]
    · simp only [popRoot, nodeHeight] at ihr ⊢; omega
    · simp only [popRoot, nodeHeight] at ihl ⊢; omega
    · simp only [popRoot, nodeHeight] at ihl ihr ⊢
      split_ifs <;> simp only [nodeHeight] <;> omega

private theorem popRoot_keys_aux {p cp : ℕ} {A B B' : Finset ℕ}
    (hpA : p ∉ A) (hpB : p ∉ B) (hcpB : cp ∈ B) (hB' : B' = B.erase cp) :
    Insert.insert cp (A ∪ B') = (Insert.insert p (A ∪ B)).erase p := by
  ext q
  rw [hB']
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro (rfl | hqA | ⟨_, hqB⟩)
    · exact ⟨fun h ↦ hpB (h ▸ hcpB), Or.inr (Or.inr hcpB)⟩
    · exact ⟨fun h ↦ hpA (h ▸ hqA), Or.inr (Or.inl hqA)⟩
    · exact ⟨fun h ↦ hpB (h ▸ hqB), Or.inr (Or.inr hqB)⟩
  · rintro ⟨hqp, rfl | hqA | hqB⟩
    · exact (hqp rfl).elim
    · exact Or.inr (Or.inl hqA)
    · by_cases hqcp : q = cp
      · exact Or.inl hqcp
      · exact Or.inr (Or.inr ⟨hqcp, hqB⟩)

private theorem popRoot_toMap_aux {p v cp cv : ℕ} {s c : SST}
    (hps : p ∉ s.keys) (hpc : p ∉ c.keys) (hcp_not_s : cp ∉ s.keys)
    (hcp_val : c.toMap cp = (cv : ℕ∞))
    (hc_m : ∀ q, c.popRoot.toMap q = if q = cp then ⊤ else c.toMap q)
    (hcp_mem : cp ∈ c.keys) (q : ℕ) :
    (if q = cp then (cv : ℕ∞) else min (s.toMap q) (c.popRoot.toMap q)) =
      if q = p then ⊤ else if q = p then (v : ℕ∞) else min (s.toMap q) (c.toMap q) := by
  rw [hc_m q]
  by_cases hqp : q = p
  · subst hqp
    have hqcp : q ≠ cp := fun h ↦ hpc (h ▸ hcp_mem)
    simp [hqcp, s.toMap_eq_top_of_notMem_keys hps, c.toMap_eq_top_of_notMem_keys hpc]
  · simp only [hqp, ↓reduceIte]
    by_cases hqcp : q = cp
    · subst hqcp
      simp [s.toMap_eq_top_of_notMem_keys hcp_not_s, hcp_val]
    · simp [hqcp]

private theorem Valid.popRoot_spec {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) :
    t.popRoot.Valid lo hi ∧
    (t ≠ .nil → t.popRoot.keys = t.keys.erase t.rootPos ∧
      ∀ q, t.popRoot.toMap q = if q = t.rootPos then ⊤ else t.toMap q) := by
  induction hv with
  | nil => exact ⟨by simp only [popRoot]; exact Valid.nil, fun h ↦ (h rfl).elim⟩
  | @node lo hi p v l r hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r ihl ihr =>
    have hfull := Valid.node hlo hhi hleaf hl hr hp_l hp_r hmin_l hmin_r
    have hdisj := hfull.disjoint_children
    cases l with
    | nil =>
      cases r with
      | nil =>
        refine ⟨by simp only [popRoot]; exact Valid.nil, fun _ ↦ ⟨?_, ?_⟩⟩
        · ext q; simp [popRoot, keys, rootPos]
        · intro q; simp [popRoot, toMap, rootPos]
      | node rp rv rl rr =>
        have hlt : lo < hi := by by_contra hge; cases (hleaf (by omega)).2
        have hr_valid := hr hlt
        obtain ⟨hr_v, hr_rest⟩ := ihr hlt
        obtain ⟨hr_k, hr_m⟩ := hr_rest (fun h ↦ by cases h)
        simp only [rootPos] at hr_k hr_m
        have hrp_mem : rp ∈ (SST.node rp rv rl rr).keys := by simp [keys]
        have hrp_b := hr_valid.mem_keys_bounds hrp_mem
        have hpop : (SST.node p v .nil (.node rp rv rl rr)).popRoot =
            SST.node rp rv .nil (SST.node rp rv rl rr).popRoot := by
          simp [popRoot]
        have hvalid_res : (SST.node p v .nil (.node rp rv rl rr)).popRoot.Valid lo hi := by
          rw [hpop]
          refine Valid.node (by omega) hrp_b.2 (fun _ ↦ by omega) (fun _ ↦ Valid.nil)
            (fun _ ↦ hr_v) (by simp [keys]) (by rw [hr_k]; exact Finset.notMem_erase _ _)
            (fun q hq ↦ by simp [keys] at hq) (fun q hq ↦ ?_)
          rw [hr_k] at hq
          simp only [hr_m q, (Finset.mem_erase.mp hq).1, ↓reduceIte]
          exact hr_valid.beats_of_mem_erase_root hq
        refine ⟨hvalid_res, fun _ ↦ ⟨?_, ?_⟩⟩
        · rw [hpop]; simp only [rootPos]
          exact popRoot_keys_aux hp_l hp_r hrp_mem hr_k
        · intro q; rw [hpop]; simp only [rootPos]
          exact popRoot_toMap_aux hp_l hp_r (by simp [keys]) (by simp [toMap]) hr_m hrp_mem q
    | node lp lv ll lr =>
      have hlt : lo < hi := by by_contra hge; cases (hleaf (by omega)).1
      have hl_valid := hl hlt
      obtain ⟨hl_v, hl_rest⟩ := ihl hlt
      obtain ⟨hl_k, hl_m⟩ := hl_rest (fun h ↦ by cases h)
      simp only [rootPos] at hl_k hl_m
      have hlp_mem : lp ∈ (SST.node lp lv ll lr).keys := by simp [keys]
      have hlp_b := hl_valid.mem_keys_bounds hlp_mem
      cases r with
      | nil =>
        have hpop : (SST.node p v (.node lp lv ll lr) .nil).popRoot =
            SST.node lp lv (SST.node lp lv ll lr).popRoot .nil := by
          simp [popRoot]
        have hvalid_res : (SST.node p v (.node lp lv ll lr) .nil).popRoot.Valid lo hi := by
          rw [hpop]
          refine Valid.node hlp_b.1 (by omega) (fun _ ↦ by omega) (fun _ ↦ hl_v)
            (fun _ ↦ Valid.nil) (by rw [hl_k]; exact Finset.notMem_erase _ _) (by simp [keys])
            (fun q hq ↦ ?_) (fun q hq ↦ by simp [keys] at hq)
          rw [hl_k] at hq
          simp only [hl_m q, (Finset.mem_erase.mp hq).1, ↓reduceIte]
          exact hl_valid.beats_of_mem_erase_root hq
        refine ⟨hvalid_res, fun _ ↦ ⟨?_, ?_⟩⟩
        · rw [hpop]; simp only [rootPos]
          change Insert.insert lp ((SST.node lp lv ll lr).popRoot.keys ∪ SST.nil.keys) =
            (Insert.insert p ((SST.node lp lv ll lr).keys ∪ SST.nil.keys)).erase p
          rw [Finset.union_comm _ SST.nil.keys, Finset.union_comm _ SST.nil.keys]
          exact popRoot_keys_aux hp_r hp_l hlp_mem hl_k
        · intro q; rw [hpop]; simp only [rootPos]
          change (if q = lp then (lv : ℕ∞)
            else min ((SST.node lp lv ll lr).popRoot.toMap q) (SST.nil.toMap q)) =
            if q = p then ⊤ else if q = p then (v : ℕ∞)
            else min ((SST.node lp lv ll lr).toMap q) (SST.nil.toMap q)
          rw [min_comm _ (SST.nil.toMap q), min_comm _ (SST.nil.toMap q)]
          exact popRoot_toMap_aux hp_r hp_l (by simp [keys]) (by simp [toMap]) hl_m hlp_mem q
      | node rp rv rl rr =>
        have hr_valid := hr hlt
        obtain ⟨hr_v, hr_rest⟩ := ihr hlt
        obtain ⟨hr_k, hr_m⟩ := hr_rest (fun h ↦ by cases h)
        simp only [rootPos] at hr_k hr_m
        have hrp_mem : rp ∈ (SST.node rp rv rl rr).keys := by simp [keys]
        have hrp_b := hr_valid.mem_keys_bounds hrp_mem
        by_cases hrv : rv ≤ lv
        · have hpop : (SST.node p v (.node lp lv ll lr) (.node rp rv rl rr)).popRoot =
              SST.node rp rv (.node lp lv ll lr) (SST.node rp rv rl rr).popRoot := by
            simp [popRoot, hrv]
          have hvalid_res :
              (SST.node p v (.node lp lv ll lr) (.node rp rv rl rr)).popRoot.Valid lo hi := by
            rw [hpop]
            refine Valid.node (by omega) hrp_b.2 (fun _ ↦ by omega) (fun _ ↦ hl_valid)
              (fun _ ↦ hr_v) (Finset.disjoint_right.mp hdisj hrp_mem)
              (by rw [hr_k]; exact Finset.notMem_erase _ _) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
            · have hqb := hl_valid.mem_keys_bounds hq
              have hne := ((SST.node lp lv ll lr).toMap_ne_top_iff q).mpr hq
              have hrl := hl_valid.rootVal_le_toMap q
              dsimp only [rootVal] at hrl
              rw [← ENat.natCast_toNat hne] at hrl
              have hle_q : lv ≤ ((SST.node lp lv ll lr).toMap q).toNat :=
                ENat.natCast_le_natCast.mp hrl
              rw [beats_eq_true_iff]
              omega
            · rw [hr_k] at hq
              simp only [hr_m q, (Finset.mem_erase.mp hq).1, ↓reduceIte]
              exact hr_valid.beats_of_mem_erase_root hq
          refine ⟨hvalid_res, fun _ ↦ ⟨?_, ?_⟩⟩
          · rw [hpop]; simp only [rootPos]
            exact popRoot_keys_aux hp_l hp_r hrp_mem hr_k
          · intro q; rw [hpop]; simp only [rootPos]
            exact popRoot_toMap_aux hp_l hp_r (Finset.disjoint_right.mp hdisj hrp_mem)
              (by simp [toMap]) hr_m hrp_mem q
        · have hpop : (SST.node p v (.node lp lv ll lr) (.node rp rv rl rr)).popRoot =
              SST.node lp lv (SST.node lp lv ll lr).popRoot (.node rp rv rl rr) := by
            simp [popRoot, hrv]
          have hvalid_res :
              (SST.node p v (.node lp lv ll lr) (.node rp rv rl rr)).popRoot.Valid lo hi := by
            rw [hpop]
            refine Valid.node hlp_b.1 (by omega) (fun _ ↦ by omega) (fun _ ↦ hl_v)
              (fun _ ↦ hr_valid) (by rw [hl_k]; exact Finset.notMem_erase _ _)
              (Finset.disjoint_left.mp hdisj hlp_mem) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
            · rw [hl_k] at hq
              simp only [hl_m q, (Finset.mem_erase.mp hq).1, ↓reduceIte]
              exact hl_valid.beats_of_mem_erase_root hq
            · have hne := ((SST.node rp rv rl rr).toMap_ne_top_iff q).mpr hq
              have hrr := hr_valid.rootVal_le_toMap q
              dsimp only [rootVal] at hrr
              rw [← ENat.natCast_toNat hne] at hrr
              have hle_q : rv ≤ ((SST.node rp rv rl rr).toMap q).toNat :=
                ENat.natCast_le_natCast.mp hrr
              rw [beats_eq_true_iff]
              omega
          refine ⟨hvalid_res, fun _ ↦ ⟨?_, ?_⟩⟩
          · rw [hpop]; simp only [rootPos]
            change Insert.insert lp
                ((SST.node lp lv ll lr).popRoot.keys ∪ (SST.node rp rv rl rr).keys) =
              (Insert.insert p
                ((SST.node lp lv ll lr).keys ∪ (SST.node rp rv rl rr).keys)).erase p
            rw [Finset.union_comm _ (SST.node rp rv rl rr).keys,
              Finset.union_comm _ (SST.node rp rv rl rr).keys]
            exact popRoot_keys_aux hp_r hp_l hlp_mem hl_k
          · intro q; rw [hpop]; simp only [rootPos]
            change (if q = lp then (lv : ℕ∞)
              else min ((SST.node lp lv ll lr).popRoot.toMap q)
                ((SST.node rp rv rl rr).toMap q)) =
              if q = p then ⊤ else if q = p then (v : ℕ∞)
              else min ((SST.node lp lv ll lr).toMap q) ((SST.node rp rv rl rr).toMap q)
            rw [min_comm _ ((SST.node rp rv rl rr).toMap q),
              min_comm _ ((SST.node rp rv rl rr).toMap q)]
            exact popRoot_toMap_aux hp_r hp_l (Finset.disjoint_left.mp hdisj hlp_mem)
              (by simp [toMap]) hl_m hlp_mem q

/-- Delete the entry at position `p` (if present) from an SST over `[lo, hi]`. -/
def delete (t : SST) (lo hi p : ℕ) : SST :=
  match t with
  | .nil => .nil
  | .node q w l r =>
      if q = p then
        popRoot (.node q w l r)
      else
        let mid := (lo + hi) / 2
        if p ≤ mid then .node q w (delete l lo mid p) r
        else .node q w l (delete r (mid + 1) hi p)

/-- Exact node-visit step count of `delete`. -/
def deleteSteps (t : SST) (lo hi p : ℕ) : ℕ :=
  match t with
  | .nil => 1
  | .node q w l r =>
      if q = p then
        popRootSteps (.node q w l r)
      else
        let mid := (lo + hi) / 2
        if p ≤ mid then 1 + deleteSteps l lo mid p
        else 1 + deleteSteps r (mid + 1) hi p

/-- `delete` visits at most `t.nodeHeight + 1` nodes. -/
theorem deleteSteps_le (t : SST) (lo hi p : ℕ) :
    t.deleteSteps lo hi p ≤ t.nodeHeight + 1 := by
  induction t generalizing lo hi with
  | nil => simp [deleteSteps, nodeHeight]
  | node q w l r ihl ihr =>
    simp only [deleteSteps]
    split_ifs
    · exact popRootSteps_le (.node q w l r)
    · simp only [nodeHeight]; have := ihl lo ((lo + hi) / 2); omega
    · simp only [nodeHeight]; have := ihr ((lo + hi) / 2 + 1) hi; omega

/-- `delete` never increases `nodeHeight`. -/
theorem nodeHeight_delete_le (t : SST) (lo hi p : ℕ) :
    (t.delete lo hi p).nodeHeight ≤ t.nodeHeight := by
  induction t generalizing lo hi with
  | nil => exact le_rfl
  | node q w l r ihl ihr =>
    simp only [delete]
    split_ifs
    · exact nodeHeight_popRoot_le (.node q w l r)
    · simp only [nodeHeight]; have := ihl lo ((lo + hi) / 2); omega
    · simp only [nodeHeight]; have := ihr ((lo + hi) / 2 + 1) hi; omega

private theorem Valid.delete_spec {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi) (p : ℕ) :
    (t.delete lo hi p).Valid lo hi ∧
    (t.delete lo hi p).keys = t.keys.erase p ∧
    ∀ x, (t.delete lo hi p).toMap x = if x = p then ⊤ else t.toMap x := by
  induction hv with
  | nil =>
    refine ⟨Valid.nil, by simp [delete, keys], fun x ↦ by simp [delete, toMap]⟩
  | @node lo hi q w l r hlo hhi hleaf hl hr hq_l hq_r hmin_l hmin_r ihl ihr =>
    have hfull := Valid.node hlo hhi hleaf hl hr hq_l hq_r hmin_l hmin_r
    simp only [delete]
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨hv', hrest⟩ := hfull.popRoot_spec
      obtain ⟨hk', hm'⟩ := hrest (fun h ↦ by cases h)
      simp only [rootPos] at hk' hm'
      refine ⟨by simpa using hv', by simpa using hk', fun x ↦ ?_⟩
      simp only [↓reduceIte]
      have hmx := hm' x
      by_cases hxq : x = q
      · subst hxq; simpa using hmx
      · simp only [hxq, ↓reduceIte] at hmx ⊢; exact hmx
    · simp only [hqp, ↓reduceIte]
      by_cases heq : lo = hi
      · rcases hleaf heq with ⟨rfl, rfl⟩
        have hqp' : p ≠ q := Ne.symm hqp
        have hsame :
            (if p ≤ (lo + hi) / 2 then SST.node q w (SST.nil.delete lo ((lo + hi) / 2) p) .nil
            else SST.node q w .nil (SST.nil.delete ((lo + hi) / 2 + 1) hi p)) =
            SST.node q w .nil .nil := by
          split_ifs <;> rfl
        rw [hsame]
        refine ⟨hfull, ?_, ?_⟩
        · ext x; simp [keys, hqp']
        · intro x; by_cases hxp : x = p <;> simp [toMap, hxp, hqp']
      · have hlt : lo < hi := by omega
        split_ifs with hpmid
        · obtain ⟨hl_v, hl_k, hl_m⟩ := ihl hlt
          have hp_not_r : p ∉ r.keys := fun hpr ↦ by
            have hb := (hr hlt).mem_keys_bounds hpr
            omega
          have hvalid_res : (SST.node q w (l.delete lo ((lo + hi) / 2) p) r).Valid lo hi := by
            refine Valid.node hlo hhi (fun _ ↦ by omega) (fun _ ↦ hl_v) (fun _ ↦ hr hlt)
              (by rw [hl_k]; exact fun h ↦ hq_l (Finset.mem_of_mem_erase h)) hq_r ?_ hmin_r
            intro x hx
            rw [hl_k] at hx
            simp only [hl_m x, (Finset.mem_erase.mp hx).1, ↓reduceIte]
            exact hmin_l x (Finset.mem_erase.mp hx).2
          refine ⟨hvalid_res, ?_, ?_⟩
          · ext x
            simp only [keys, hl_k, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hxp, hxl⟩ | hxr)
              · exact ⟨hqp, Or.inl rfl⟩
              · exact ⟨hxp, Or.inr (Or.inl hxl)⟩
              · exact ⟨fun h ↦ hp_not_r (h ▸ hxr), Or.inr (Or.inr hxr)⟩
            · rintro ⟨hxp, rfl | hxl | hxr⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨hxp, hxl⟩)
              · exact Or.inr (Or.inr hxr)
          · intro x
            simp only [toMap, hl_m x]
            by_cases hxp : x = p
            · subst hxp
              simp [Ne.symm hqp, r.toMap_eq_top_of_notMem_keys hp_not_r]
            · simp [hxp]
        · obtain ⟨hr_v, hr_k, hr_m⟩ := ihr hlt
          have hp_not_l : p ∉ l.keys := fun hpl ↦ by
            have hb := (hl hlt).mem_keys_bounds hpl
            omega
          have hvalid_res :
              (SST.node q w l (r.delete ((lo + hi) / 2 + 1) hi p)).Valid lo hi := by
            refine Valid.node hlo hhi (fun _ ↦ by omega) (fun _ ↦ hl hlt) (fun _ ↦ hr_v)
              hq_l (by rw [hr_k]; exact fun h ↦ hq_r (Finset.mem_of_mem_erase h)) hmin_l ?_
            intro x hx
            rw [hr_k] at hx
            simp only [hr_m x, (Finset.mem_erase.mp hx).1, ↓reduceIte]
            exact hmin_r x (Finset.mem_erase.mp hx).2
          refine ⟨hvalid_res, ?_, ?_⟩
          · ext x
            simp only [keys, hr_k, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (rfl | hxl | ⟨hxp, hxr⟩)
              · exact ⟨hqp, Or.inl rfl⟩
              · exact ⟨fun h ↦ hp_not_l (h ▸ hxl), Or.inr (Or.inl hxl)⟩
              · exact ⟨hxp, Or.inr (Or.inr hxr)⟩
            · rintro ⟨hxp, rfl | hxl | hxr⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hxl)
              · exact Or.inr (Or.inr ⟨hxp, hxr⟩)
          · intro x
            simp only [toMap, hr_m x]
            by_cases hxp : x = p
            · subst hxp
              simp [Ne.symm hqp, l.toMap_eq_top_of_notMem_keys hp_not_l]
            · simp [hxp]

/-- Insert a fresh entry `(p, v)` (`p ∉ t.keys`, `lo ≤ p ≤ hi`) into an SST along a single
root-to-leaf path. -/
def insert (t : SST) (lo hi p v : ℕ) : SST :=
  match t with
  | .nil => .node p v .nil .nil
  | .node q w l r =>
      let mid := (lo + hi) / 2
      if beats p v q w then
        if q ≤ mid then .node p v (insert l lo mid q w) r
        else .node p v l (insert r (mid + 1) hi q w)
      else
        if p ≤ mid then .node q w (insert l lo mid p v) r
        else .node q w l (insert r (mid + 1) hi p v)

/-- Exact node-visit step count of `insert`. -/
def insertSteps (t : SST) (lo hi p v : ℕ) : ℕ :=
  match t with
  | .nil => 1
  | .node q w l r =>
      let mid := (lo + hi) / 2
      if beats p v q w then
        if q ≤ mid then 1 + insertSteps l lo mid q w
        else 1 + insertSteps r (mid + 1) hi q w
      else
        if p ≤ mid then 1 + insertSteps l lo mid p v
        else 1 + insertSteps r (mid + 1) hi p v

/-- `insert` visits at most `t.nodeHeight + 1` nodes. -/
theorem insertSteps_le (t : SST) (lo hi p v : ℕ) :
    t.insertSteps lo hi p v ≤ t.nodeHeight + 1 := by
  induction t generalizing lo hi p v with
  | nil => simp [insertSteps, nodeHeight]
  | node q w l r ihl ihr =>
    simp only [insertSteps, nodeHeight]
    split_ifs
    · have := ihl lo ((lo + hi) / 2) q w; omega
    · have := ihr ((lo + hi) / 2 + 1) hi q w; omega
    · have := ihl lo ((lo + hi) / 2) p v; omega
    · have := ihr ((lo + hi) / 2 + 1) hi p v; omega

private theorem Valid.insert_spec {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi)
    {p v : ℕ} (hplo : lo ≤ p) (hphi : p ≤ hi) (hp_not : p ∉ t.keys) :
    (t.insert lo hi p v).Valid lo hi ∧
    (t.insert lo hi p v).keys = Insert.insert p t.keys ∧
    ∀ x, (t.insert lo hi p v).toMap x = if x = p then (v : ℕ∞) else t.toMap x := by
  induction hv generalizing p v with
  | nil =>
    refine ⟨Valid.node hplo hphi (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ Valid.nil) (fun _ ↦ Valid.nil)
        (by simp [keys]) (by simp [keys]) (fun _ h ↦ by simp [keys] at h)
        (fun _ h ↦ by simp [keys] at h), ?_, ?_⟩
    · ext x; simp [insert, keys]
    · intro x; simp [insert, toMap]
  | @node lo hi q w l r hlo hhi _ hl hr hq_l hq_r hmin_l hmin_r ihl ihr =>
    simp only [keys, Finset.mem_insert, Finset.mem_union, not_or] at hp_not
    rcases hp_not with ⟨hpq, hp_l, hp_r⟩
    have hlt : lo < hi := by omega
    simp only [insert]
    by_cases hbeats : beats p v q w = true
    · simp only [hbeats, ↓reduceIte]
      by_cases hqmid : q ≤ (lo + hi) / 2
      · simp only [hqmid, ↓reduceIte]
        obtain ⟨hl_v, hl_k, hl_m⟩ := ihl hlt hlo hqmid hq_l
        have hvalid_res : (SST.node p v (l.insert lo ((lo + hi) / 2) q w) r).Valid lo hi := by
          refine Valid.node hplo hphi (fun _ ↦ by omega) (fun _ ↦ hl_v) (fun _ ↦ hr hlt)
            (by rw [hl_k]; simp [hpq, hp_l]) hp_r ?_ (fun x hx ↦ beats_trans hbeats (hmin_r x hx))
          intro x hx
          rw [hl_k, Finset.mem_insert] at hx
          rw [hl_m x]
          rcases hx with rfl | hxl
          · simp only [↓reduceIte, ENat.toNat_natCast]
            exact hbeats
          · have hxq : x ≠ q := fun h ↦ hq_l (h ▸ hxl)
            simp only [hxq, ↓reduceIte]
            exact beats_trans hbeats (hmin_l x hxl)
        refine ⟨hvalid_res, ?_, ?_⟩
        · ext x
          simp only [keys, hl_k, Finset.mem_insert, Finset.mem_union]
          by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]
        · intro x
          simp only [toMap, hl_m x]
          by_cases hxp : x = p
          · subst hxp; simp
          · by_cases hxq : x = q
            · subst hxq; simp [hxp, r.toMap_eq_top_of_notMem_keys hq_r]
            · simp [hxp, hxq]
      · simp only [hqmid, ↓reduceIte]
        obtain ⟨hr_v, hr_k, hr_m⟩ := ihr hlt (by omega) hhi hq_r
        have hvalid_res : (SST.node p v l (r.insert ((lo + hi) / 2 + 1) hi q w)).Valid lo hi := by
          refine Valid.node hplo hphi (fun _ ↦ by omega) (fun _ ↦ hl hlt) (fun _ ↦ hr_v)
            hp_l (by rw [hr_k]; simp [hpq, hp_r]) (fun x hx ↦ beats_trans hbeats (hmin_l x hx)) ?_
          intro x hx
          rw [hr_k, Finset.mem_insert] at hx
          rw [hr_m x]
          rcases hx with rfl | hxr
          · simp only [↓reduceIte, ENat.toNat_natCast]
            exact hbeats
          · have hxq : x ≠ q := fun h ↦ hq_r (h ▸ hxr)
            simp only [hxq, ↓reduceIte]
            exact beats_trans hbeats (hmin_r x hxr)
        refine ⟨hvalid_res, ?_, ?_⟩
        · ext x
          simp only [keys, hr_k, Finset.mem_insert, Finset.mem_union]
          by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]
        · intro x
          simp only [toMap, hr_m x]
          by_cases hxp : x = p
          · subst hxp; simp
          · by_cases hxq : x = q
            · subst hxq; simp [hxp, l.toMap_eq_top_of_notMem_keys hq_l]
            · simp [hxp, hxq]
    · have hbeats_f : beats p v q w = false := Bool.eq_false_iff.mpr hbeats
      simp only [hbeats_f, Bool.false_eq_true, ↓reduceIte]
      have hbeats_rev := beats_of_false_of_ne hbeats_f hpq
      by_cases hpmid : p ≤ (lo + hi) / 2
      · simp only [hpmid, ↓reduceIte]
        obtain ⟨hl_v, hl_k, hl_m⟩ := ihl hlt hplo hpmid hp_l
        have hvalid_res : (SST.node q w (l.insert lo ((lo + hi) / 2) p v) r).Valid lo hi := by
          refine Valid.node hlo hhi (fun _ ↦ by omega) (fun _ ↦ hl_v) (fun _ ↦ hr hlt)
            (by rw [hl_k]; simp [Ne.symm hpq, hq_l]) hq_r ?_ hmin_r
          intro x hx
          rw [hl_k, Finset.mem_insert] at hx
          rw [hl_m x]
          rcases hx with rfl | hxl
          · simp only [↓reduceIte, ENat.toNat_natCast]
            exact hbeats_rev
          · have hxp : x ≠ p := fun h ↦ hp_l (h ▸ hxl)
            simp only [hxp, ↓reduceIte]
            exact hmin_l x hxl
        refine ⟨hvalid_res, ?_, ?_⟩
        · ext x
          simp only [keys, hl_k, Finset.mem_insert, Finset.mem_union]
          by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]
        · intro x
          simp only [toMap, hl_m x]
          by_cases hxp : x = p
          · subst hxp; simp [hpq, r.toMap_eq_top_of_notMem_keys hp_r]
          · simp [hxp]
      · simp only [hpmid, ↓reduceIte]
        obtain ⟨hr_v, hr_k, hr_m⟩ := ihr hlt (by omega) hphi hp_r
        have hvalid_res : (SST.node q w l (r.insert ((lo + hi) / 2 + 1) hi p v)).Valid lo hi := by
          refine Valid.node hlo hhi (fun _ ↦ by omega) (fun _ ↦ hl hlt) (fun _ ↦ hr_v)
            hq_l (by rw [hr_k]; simp [Ne.symm hpq, hq_r]) hmin_l ?_
          intro x hx
          rw [hr_k, Finset.mem_insert] at hx
          rw [hr_m x]
          rcases hx with rfl | hxr
          · simp only [↓reduceIte, ENat.toNat_natCast]
            exact hbeats_rev
          · have hxp : x ≠ p := fun h ↦ hp_r (h ▸ hxr)
            simp only [hxp, ↓reduceIte]
            exact hmin_r x hxr
        refine ⟨hvalid_res, ?_, ?_⟩
        · ext x
          simp only [keys, hr_k, Finset.mem_insert, Finset.mem_union]
          by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]
        · intro x
          simp only [toMap, hr_m x]
          by_cases hxp : x = p
          · subst hxp; simp [hpq, l.toMap_eq_top_of_notMem_keys hp_l]
          · simp [hxp]

/-- Set `A[p] := v` in an SST over `[lo, hi]` via delete-then-insert along single paths. -/
def update (t : SST) (lo hi p v : ℕ) : SST :=
  (t.delete lo hi p).insert lo hi p v

/-- Exact node-visit step count of `update`. -/
def updateSteps (t : SST) (lo hi p v : ℕ) : ℕ :=
  t.deleteSteps lo hi p + (t.delete lo hi p).insertSteps lo hi p v

/-- `update` visits at most `2 * t.nodeHeight + 2` nodes. -/
theorem updateSteps_le (t : SST) (lo hi p v : ℕ) :
    t.updateSteps lo hi p v ≤ 2 * t.nodeHeight + 2 := by
  have h₁ := t.deleteSteps_le lo hi p
  have h₂ := (t.delete lo hi p).insertSteps_le lo hi p v
  have h₃ := t.nodeHeight_delete_le lo hi p
  unfold updateSteps
  omega

/-- `update` preserves validity and updates `toMap` pointwise at `p`. -/
theorem Valid.update_spec {lo hi : ℕ} {t : SST} (hv : t.Valid lo hi)
    {p v : ℕ} (hplo : lo ≤ p) (hphi : p ≤ hi) :
    (t.update lo hi p v).Valid lo hi ∧
    ∀ x, (t.update lo hi p v).toMap x = if x = p then (v : ℕ∞) else t.toMap x := by
  obtain ⟨hd_v, hd_k, hd_m⟩ := hv.delete_spec p
  have hp_not : p ∉ (t.delete lo hi p).keys := by
    rw [hd_k]
    exact Finset.notMem_erase p t.keys
  obtain ⟨hi_v, _, hi_m⟩ := hd_v.insert_spec hplo hphi hp_not
  refine ⟨hi_v, fun x ↦ ?_⟩
  unfold update
  rw [hi_m x, hd_m x]
  by_cases hxp : x = p <;> simp [hxp]

end SST

/-! ### Bundled Sparse Segment Tree Over `Fin m` -/

/-- A valid minima-indexed Sparse Segment Tree representing a suffix minima array `Fin m → ℕ∞`. -/
@[ext]
structure SuffixMinSST (m : ℕ) where
  /-- The underlying minima-indexed Sparse Segment Tree. -/
  tree : SST
  /-- Structural validity on `[0, m - 1]` (or empty when `m = 0`). -/
  valid : if m = 0 then tree = .nil else tree.Valid 0 (m - 1)

namespace SuffixMinSST

/-- Empty SST representing the all-`⊤` array of length `m`. -/
def empty (m : ℕ) : SuffixMinSST m where
  tree := .nil
  valid := by
    split_ifs
    · rfl
    · exact SST.Valid.nil

/-- The logical array `Fin m → ℕ∞` represented by a `SuffixMinSST m`. -/
noncomputable def toArray {m : ℕ} (T : SuffixMinSST m) (i : Fin m) : ℕ∞ :=
  T.tree.toMap i.val

/-- The empty SST represents the constant `⊤` array. -/
theorem toArray_empty (m : ℕ) (i : Fin m) : (empty m).toArray i = ⊤ := by
  rfl

/-- Number of allocated nodes in `T`. -/
def nodeCount {m : ℕ} (T : SuffixMinSST m) : ℕ :=
  T.tree.nodeCount

/-- Node-count height of `T`. -/
def nodeHeight {m : ℕ} (T : SuffixMinSST m) : ℕ :=
  T.tree.nodeHeight

/-- Edge height of `T`. -/
def edgeHeight {m : ℕ} (T : SuffixMinSST m) : ℕ :=
  T.tree.edgeHeight

/-- The empty SST has `0` nodes. -/
theorem nodeCount_empty (m : ℕ) : (empty m).nodeCount = 0 := by
  rfl

/-- The number of allocated nodes in `T` equals the density of `T.toArray`. -/
theorem nodeCount_eq_arrayDensity {m : ℕ} (T : SuffixMinSST m) :
    T.nodeCount = arrayDensity T.toArray := by
  by_cases hm : m = 0
  · subst hm
    have hnil : T.tree = .nil := by simpa using T.valid
    have hsup : arraySupport T.toArray = ∅ := by
      ext j
      exact Fin.elim0 j
    rw [nodeCount, hnil, arrayDensity_eq_card_support, hsup]
    rfl
  · have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
    rw [nodeCount, hv.nodeCount_eq_card_keys, arrayDensity_eq_card_support]
    symm
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj
      exact (T.tree.toMap_ne_top_iff j.val).mp (mem_arraySupport_iff.mp hj)
    · intro q hq
      have hqb := hv.mem_keys_bounds hq
      have hlt : q < m := by omega
      refine ⟨⟨q, hlt⟩, mem_arraySupport_iff.mpr ((T.tree.toMap_ne_top_iff q).mpr hq), rfl⟩

/-- **Lemma (`lem:sparse_tree_height`, cited at `main.tex:232`)**: The edge height of an SST over
an array of length `m` is bounded by both `Nat.clog 2 m` and `arrayDensity T.toArray`. -/
theorem edgeHeight_le_min {m : ℕ} (T : SuffixMinSST m) :
    T.edgeHeight ≤ min (Nat.clog 2 m) (arrayDensity T.toArray) := by
  refine le_min ?_ ?_
  · by_cases hm : m = 0
    · subst hm
      have hnil : T.tree = .nil := by simpa using T.valid
      simp [edgeHeight, hnil, SST.edgeHeight]
    · have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
      have hle := hv.edgeHeight_le_clog
      have hlen : m - 1 - 0 + 1 = m := by omega
      rw [hlen] at hle
      exact hle
  · rw [← T.nodeCount_eq_arrayDensity]
    exact T.tree.edgeHeight_le_nodeCount

/-- The node height of an SST is bounded by `min (Nat.clog 2 m + 1) (arrayDensity T.toArray)`. -/
theorem nodeHeight_le_min {m : ℕ} (T : SuffixMinSST m) :
    T.nodeHeight ≤ min (Nat.clog 2 m + 1) (arrayDensity T.toArray) := by
  refine le_min ?_ ?_
  · exact (T.tree.nodeHeight_le_edgeHeight_add_one).trans
      (Nat.add_le_add_right (T.edgeHeight_le_min.trans (min_le_left _ _)) 1)
  · rw [← T.nodeCount_eq_arrayDensity]
    exact T.tree.nodeHeight_le_nodeCount

/-- Suffix minimum query `min(T, i)` executed on the SST. -/
noncomputable def minQuery {m : ℕ} (T : SuffixMinSST m) (i : Fin m) : ℕ∞ :=
  T.tree.queryMin 0 (m - 1) i.val

/-- Exact step count of `minQuery`. -/
def minQuerySteps {m : ℕ} (T : SuffixMinSST m) (i : Fin m) : ℕ :=
  T.tree.queryMinSteps 0 (m - 1) i.val

/-- `minQuery` computes the exact suffix minimum `suffixMin T.toArray i`. -/
theorem minQuery_eq {m : ℕ} (T : SuffixMinSST m) (i : Fin m) :
    T.minQuery i = suffixMin T.toArray i := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
  apply le_antisymm
  · exact le_suffixMin fun j hij ↦ hv.queryMin_le_toMap i.val j.val hij
  · refine hv.le_queryMin i.val fun q hiq ↦ ?_
    by_cases hqm : q < m
    · exact suffixMin_le (j := ⟨q, hqm⟩) hiq
    · have hnot : q ∉ T.tree.keys := fun hmem ↦ by
        have hb := hv.mem_keys_bounds hmem
        omega
      rw [T.tree.toMap_eq_top_of_notMem_keys hnot]
      exact le_top

/-- `minQuery` takes at most `T.nodeHeight + 1` steps. -/
theorem minQuerySteps_le {m : ℕ} (T : SuffixMinSST m) (i : Fin m) :
    T.minQuerySteps i ≤ T.nodeHeight + 1 :=
  T.tree.queryMinSteps_le 0 (m - 1) i.val

/-- Predecessor query `argleq(T, a)` executed on the SST, returning `Option (Fin m)`. -/
def argleqQuery {m : ℕ} (T : SuffixMinSST m) (a : ℕ) : Option (Fin m) :=
  match T.tree.queryArgleq 0 (m - 1) a with
  | none => none
  | some q => if h : q < m then some ⟨q, h⟩ else none

/-- Exact step count of `argleqQuery`. -/
def argleqQuerySteps {m : ℕ} (T : SuffixMinSST m) (a : ℕ) : ℕ :=
  T.tree.queryArgleqSteps 0 (m - 1) a

/-- `argleqQuery` computes the exact array predecessor `argleq T.toArray a`. -/
theorem argleqQuery_eq {m : ℕ} (T : SuffixMinSST m) (a : ℕ) :
    T.argleqQuery a = argleq T.toArray a := by
  by_cases hm : m = 0
  · subst hm
    have hnil : T.tree = .nil := by simpa using T.valid
    have hnone : argleq T.toArray a = none := argleq_eq_none_iff.mpr fun j ↦ Fin.elim0 j
    simp [argleqQuery, hnil, SST.queryArgleq, hnone]
  · have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
    have hspec := hv.queryArgleq_spec a
    unfold argleqQuery
    cases hq : T.tree.queryArgleq 0 (m - 1) a with
    | none =>
      rw [hq] at hspec
      symm
      exact argleq_eq_none_iff.mpr fun j ↦ hspec j.val
    | some q =>
      rw [hq] at hspec
      rcases hspec with ⟨hq_le, hq_max⟩
      have hq_key := T.tree.mem_keys_of_toMap_le hq_le
      have hqb := hv.mem_keys_bounds hq_key
      have hq_lt : q < m := by omega
      simp only [hq_lt, ↓reduceDIte]
      symm
      exact argleq_eq_some_iff.mpr ⟨hq_le, fun j' hj' ↦ hq_max j'.val hj'⟩

/-- `argleqQuery` takes at most `T.nodeHeight + 1` steps. -/
theorem argleqQuerySteps_le {m : ℕ} (T : SuffixMinSST m) (a : ℕ) :
    T.argleqQuerySteps a ≤ T.nodeHeight + 1 :=
  T.tree.queryArgleqSteps_le 0 (m - 1) a

/-- Pointwise update `update(T, i, v)` setting `A[i] := v` in the SST. -/
def updateEntry {m : ℕ} (T : SuffixMinSST m) (i : Fin m) (v : ℕ) : SuffixMinSST m where
  tree := T.tree.update 0 (m - 1) i.val v
  valid := by
    have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
    have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
    simpa [hm] using (hv.update_spec (Nat.zero_le i.val) (Nat.le_sub_one_of_lt i.isLt)).1

/-- Exact step count of `updateEntry`. -/
def updateEntrySteps {m : ℕ} (T : SuffixMinSST m) (i : Fin m) (v : ℕ) : ℕ :=
  T.tree.updateSteps 0 (m - 1) i.val v

/-- `updateEntry` updates `toArray` pointwise at `i` to `(v : ℕ∞)`. -/
theorem toArray_updateEntry {m : ℕ} (T : SuffixMinSST m) (i : Fin m) (v : ℕ) (j : Fin m) :
    (T.updateEntry i v).toArray j = if j = i then (v : ℕ∞) else T.toArray j := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hv : T.tree.Valid 0 (m - 1) := by simpa [hm] using T.valid
  have hspec :=
    (hv.update_spec (v := v) (Nat.zero_le i.val) (Nat.le_sub_one_of_lt i.isLt)).2 j.val
  simpa [updateEntry, toArray, Fin.ext_iff] using hspec

/-- `updateEntry` takes at most `2 * T.nodeHeight + 2` steps. -/
theorem updateEntrySteps_le {m : ℕ} (T : SuffixMinSST m) (i : Fin m) (v : ℕ) :
    T.updateEntrySteps i v ≤ 2 * T.nodeHeight + 2 :=
  T.tree.updateSteps_le 0 (m - 1) i.val v

end SuffixMinSST

end Papers.arxiv_2403_17818

end
