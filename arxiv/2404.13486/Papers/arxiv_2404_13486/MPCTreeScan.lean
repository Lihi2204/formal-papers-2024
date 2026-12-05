module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.MPCModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `B`-ary Tree Prefix-Scan Protocol: Definitions and Upsweep Invariant

This module defines the `2 * L`-round deterministic `B`-ary tree prefix-scan protocol
`treePrefixProto` over any associative monoid `(M, op, e)` (`\label{lem:tools_prefix}`,
`main.tex:332-335`) and proves its upsweep invariant (`treePrefixProto_upsweep`), providing
clean equation lemmas consumed by `MPCToolsBasic.lean` for the downsweep phase, full array
prefix scans, and congestion-free parallel replication.

## Main definitions

- `TreeMsg`: message type `(ℕ × ℕ × M) ⊕ (ℕ × M)` carrying upsweep child aggregates and
  downsweep prefix values.
- `treePrefixProto`: `2 * L`-round deterministic `B`-ary tree prefix-scan protocol.
- `rangeProd`, `expectedChildren`: monoid range product and expected child aggregate list.

## Main results

- `rangeProd_empty`, `rangeProd_single`, `rangeProd_append`: monoid range-product algebra.
- `scanChildren_expectedChildren`: local scan of expected child aggregates produces exact
  child prefix values.
- `treePrefixProto_upsweep`: exact upsweep state invariant through round `r ≤ L`.
-/

public section

namespace Papers.arxiv_2404_13486

section TreePrefixDefs

variable {M : Type*}

/-- Message type for the `2 * L`-round `B`-ary tree prefix-scan protocol over monoid `M`:
- `Sum.inl (d, c, val)`: saved child aggregate at level `d < L`, child slot `c < B`, value `val`.
- `Sum.inr (d, pref)`: exclusive prefix value `pref` at level `d ≤ L` (initial value at round `0`
  is stored as `Sum.inr (0, v u)`). -/
abbrev TreeMsg (M : Type*) := (ℕ × ℕ × M) ⊕ (ℕ × M)

/-- Filter `mem` to its level-`d` saved child records `(c, agg)`. -/
def getLevelChildren (d : ℕ) (mem : List (TreeMsg M)) : List (ℕ × M) :=
  mem.filterMap fun x ↦
    match x with
    | Sum.inl (d', c, v) => if d' = d then some (c, v) else none
    | Sum.inr _ => none

/-- `getLevelChildren d` depends only on `leftItems mem`. -/
theorem getLevelChildren_eq_leftItems (d : ℕ) (mem : List (TreeMsg M)) :
    getLevelChildren d mem =
      (leftItems mem).filterMap fun t ↦ if t.1 = d then some (t.2.1, t.2.2) else none := by
  induction mem with
  | nil => simp [getLevelChildren]
  | cons x t ih =>
    cases x with
    | inl a =>
      simp only [getLevelChildren, leftItems_cons_inl, List.filterMap_cons] at ih ⊢; rw [ih]
    | inr b =>
      simp only [getLevelChildren, leftItems_cons_inr, List.filterMap_cons] at ih ⊢; rw [ih]

/-- Fold all saved child aggregates at level `d` stored in `mem`. -/
def foldLevelAgg (op : M → M → M) (e : M) (d : ℕ) (mem : List (TreeMsg M)) : M :=
  ((getLevelChildren d mem).map Prod.snd).foldl op e

/-- Extract the unique `Sum.inr (d, v)` value in `mem`, defaulting to `e`. -/
def getLevelVal (e : M) (d : ℕ) (mem : List (TreeMsg M)) : M :=
  match mem.findSome? fun x ↦
    match x with
    | Sum.inl _ => none
    | Sum.inr (d', v) => if d' = d then some v else none
  with
  | some v => v
  | none => e

/-- `getLevelVal e d` depends only on `rightItems mem`. -/
theorem getLevelVal_eq_rightItems (e : M) (d : ℕ) (mem : List (TreeMsg M)) :
    getLevelVal e d mem =
      match (rightItems mem).findSome? fun p ↦ if p.1 = d then some p.2 else none with
      | some v => v
      | none => e := by
  induction mem with
  | nil => simp [getLevelVal]
  | cons x t ih =>
    cases x with
    | inl a =>
      simp only [getLevelVal, rightItems_cons_inl, List.findSome?_cons] at ih ⊢
      exact ih
    | inr b =>
      simp only [getLevelVal, rightItems_cons_inr, List.findSome?_cons] at ih ⊢
      by_cases hb : b.1 = d
      · simp [hb]
      · simp only [hb, ↓reduceIte]; exact ih

/-- Local exclusive prefix scan of a list of `(c, agg)` pairs starting from `acc`. -/
def scanChildren (op : M → M → M) (acc : M) : List (ℕ × M) → List (ℕ × M)
  | [] => []
  | (c, a) :: t => (c, acc) :: scanChildren op (op acc a) t

/-- Length preservation for `scanChildren`. -/
theorem scanChildren_length (op : M → M → M) (acc : M) (l : List (ℕ × M)) :
    (scanChildren op acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons p t ih => simp [scanChildren, ih]

/-- Local exclusive prefix scan of a list `l : List M` starting from `acc`. -/
def scanListExcl (op : M → M → M) (acc : M) : List M → List (M × M)
  | [] => []
  | x :: t => (x, acc) :: scanListExcl op (op acc x) t

/-- Length preservation for `scanListExcl`. -/
theorem scanListExcl_length (op : M → M → M) (acc : M) (l : List M) :
    (scanListExcl op acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons x t ih => simp [scanListExcl, ih]

/-- Cons equation for `scanListExcl`. -/
theorem scanListExcl_cons (op : M → M → M) (acc x : M) (t : List M) :
    scanListExcl op acc (x :: t) = (x, acc) :: scanListExcl op (op acc x) t := by rfl

/-- Nil equation for `scanListExcl`. -/
@[simp]
theorem scanListExcl_nil (op : M → M → M) (acc : M) :
    scanListExcl op acc [] = [] := by rfl

/-- Local inclusive prefix scan of a list `l : List M` starting from `acc`. -/
def scanListIncl (op : M → M → M) (acc : M) : List M → List (M × M)
  | [] => []
  | x :: t => (x, op acc x) :: scanListIncl op (op acc x) t

/-- Length preservation for `scanListIncl`. -/
theorem scanListIncl_length (op : M → M → M) (acc : M) (l : List M) :
    (scanListIncl op acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons x t ih => simp [scanListIncl, ih]

/-- Cons equation for `scanListIncl`. -/
theorem scanListIncl_cons (op : M → M → M) (acc x : M) (t : List M) :
    scanListIncl op acc (x :: t) = (x, op acc x) :: scanListIncl op (op acc x) t := by rfl

/-- Nil equation for `scanListIncl`. -/
@[simp]
theorem scanListIncl_nil (op : M → M → M) (acc : M) :
    scanListIncl op acc [] = [] := by rfl

/-- `2 * L`-round deterministic `B`-ary tree prefix-scan protocol over monoid `(M, op, e)` on `m`
machines (`1 ≤ B`, `m ≤ B ^ L`). -/
def treePrefixProto (m B L : ℕ) (op : M → M → M) (e : M) : MPCProtocol m (TreeMsg M) where
  step r u mem :=
    let keepInl := (leftItems mem).map fun x ↦ (u, Sum.inl x)
    if r < L then
      if u.val % B ^ r = 0 then
        let agg := if r = 0 then getLevelVal e 0 mem else foldLevelAgg op e (r - 1) mem
        let parentVal := (u.val / B ^ (r + 1)) * B ^ (r + 1)
        have hple : parentVal ≤ u.val := Nat.div_mul_le_self u.val (B ^ (r + 1))
        let parent : Fin m := ⟨parentVal, lt_of_le_of_lt hple u.isLt⟩
        let childIdx := (u.val / B ^ r) % B
        keepInl ++ [(parent, Sum.inl (r, childIdx, agg))]
      else
        keepInl
    else if r < 2 * L then
      let d := 2 * L - 1 - r
      if u.val % B ^ (d + 1) = 0 then
        let pref := if r = L then e else getLevelVal e (d + 1) mem
        let scanned := scanChildren op pref (getLevelChildren d mem)
        let downMsgs := scanned.filterMap fun p ↦
          if hlt : u.val + p.1 * B ^ d < m then
            some (⟨u.val + p.1 * B ^ d, hlt⟩, Sum.inr (d, p.2))
          else none
        keepInl ++ downMsgs
      else
        keepInl
    else
      mem.map fun x ↦ (u, x)

/-- Step equation for `treePrefixProto` during the upsweep phase (`r < L`). -/
theorem treePrefixProto_step_upsweep {m B L : ℕ} (op : M → M → M) (e : M)
    {r : ℕ} (hr : r < L) (u : Fin m) (mem : List (TreeMsg M)) :
    (treePrefixProto m B L op e).step r u mem =
      (leftItems mem).map (fun x ↦ (u, Sum.inl x)) ++
      if u.val % B ^ r = 0 then
        let agg := if r = 0 then getLevelVal e 0 mem else foldLevelAgg op e (r - 1) mem
        [(⟨(u.val / B ^ (r + 1)) * B ^ (r + 1),
            lt_of_le_of_lt (Nat.div_mul_le_self u.val (B ^ (r + 1))) u.isLt⟩,
          Sum.inl (r, (u.val / B ^ r) % B, agg))]
      else [] := by
  change (if r < L then _ else _) = _
  simp only [hr, ↓reduceIte]
  split_ifs <;> simp

/-- Step equation for `treePrefixProto` during the downsweep phase (`L ≤ r < 2 * L`). -/
theorem treePrefixProto_step_downsweep {m B L : ℕ} (op : M → M → M) (e : M)
    {r : ℕ} (hr1 : L ≤ r) (hr2 : r < 2 * L) (u : Fin m) (mem : List (TreeMsg M)) :
    (treePrefixProto m B L op e).step r u mem =
      let d := 2 * L - 1 - r
      (leftItems mem).map (fun x ↦ (u, Sum.inl x)) ++
      if u.val % B ^ (d + 1) = 0 then
        let pref := if r = L then e else getLevelVal e (d + 1) mem
        (scanChildren op pref (getLevelChildren d mem)).filterMap fun p ↦
          if hlt : u.val + p.1 * B ^ d < m then
            some (⟨u.val + p.1 * B ^ d, hlt⟩, Sum.inr (d, p.2))
          else none
      else [] := by
  have hnot : ¬ (r < L) := by omega
  change (if r < L then _ else if r < 2 * L then _ else _) = _
  simp only [hnot, hr2, ↓reduceIte]
  split_ifs <;> simp

/-- Monoid product of `v` over machine indices in `[lo, hi)`. -/
def rangeProd (op : M → M → M) (e : M) {m : ℕ} (v : Fin m → M) (lo hi : ℕ) : M :=
  ((List.finRange m).filterMap fun u : Fin m ↦
    if lo ≤ u.val ∧ u.val < hi then some (v u) else none).foldl op e

private lemma foldl_op_shift (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a) (a : M) (l : List M) :
    l.foldl op a = op a (l.foldl op e) := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, hright]
  | cons x t ih =>
    simp only [List.foldl_cons, hleft]
    rw [ih (op a x), ih x, hassoc]

private lemma foldl_op_append (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a) (l₁ l₂ : List M) :
    (l₁ ++ l₂).foldl op e = op (l₁.foldl op e) (l₂.foldl op e) := by
  rw [List.foldl_append, foldl_op_shift op e hassoc hleft hright]

/-- `rangeProd` over an empty range `[lo, hi)` (`hi ≤ lo`) equals `e`. -/
theorem rangeProd_empty (op : M → M → M) (e : M) {m : ℕ} (v : Fin m → M)
    {lo hi : ℕ} (h : hi ≤ lo) : rangeProd op e v lo hi = e := by
  unfold rangeProd
  have hnil : ((List.finRange m).filterMap fun u : Fin m ↦
      if lo ≤ u.val ∧ u.val < hi then some (v u) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro u _
    have hnot : ¬ (lo ≤ u.val ∧ u.val < hi) := by omega
    simp [hnot]
  rw [hnil]; rfl

/-- `rangeProd` over a singleton range `[u, u + 1)` equals `v u`. -/
theorem rangeProd_single (op : M → M → M) (e : M) (hleft : ∀ a, op e a = a)
    {m : ℕ} (v : Fin m → M) (u : Fin m) :
    rangeProd op e v u.val (u.val + 1) = v u := by
  unfold rangeProd
  have hfilt : ((List.finRange m).filterMap fun w : Fin m ↦
      if u.val ≤ w.val ∧ w.val < u.val + 1 then some (v w) else none) = [v u] := by
    have hiff : ∀ w : Fin m, (u.val ≤ w.val ∧ w.val < u.val + 1) ↔ w = u := by
      intro w
      constructor
      · intro h; exact Fin.ext (by omega)
      · intro h; subst h; omega
    have h1 : ∀ L : List (Fin m),
        (L.filterMap fun w : Fin m ↦
          if u.val ≤ w.val ∧ w.val < u.val + 1 then some (v w) else none) =
        (L.filter fun w : Fin m ↦ decide (w = u)).map v := by
      intro L
      induction L with
      | nil => rfl
      | cons w t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hw : w = u
        · subst hw
          have hw' : w.val ≤ w.val ∧ w.val < w.val + 1 := by omega
          simp only [hw', and_self, decide_true, ↓reduceIte, List.map_cons, ih]
        · have hw' : ¬ (u.val ≤ w.val ∧ w.val < u.val + 1) := fun h ↦ hw ((hiff w).mp h)
          simp only [hw, hw', decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    rw [h1]
    have h2 : ((List.finRange m).filter fun w : Fin m ↦ decide (w = u)) = [u] := by
      have hsub : ∀ l : List (Fin m), l.Nodup → u ∈ l →
          (l.filter fun w ↦ decide (w = u)) = [u] := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons w t ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hw : w = u
          · subst hw
            simp only [decide_true, ↓reduceIte]
            have hnil : (t.filter fun x ↦ decide (x = w)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp [show x ≠ w from fun h ↦ hnd.1 (h ▸ hx)]
            rw [hnil]
          · simp only [decide_eq_true_eq, hw, ↓reduceIte]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hw
            · exact ih hnd.2 ht
      exact hsub (List.finRange m) (List.nodup_finRange m) (List.mem_finRange u)
    rw [h2]; rfl
  rw [hfilt]; simp [hleft]

/-- Splitting `rangeProd` across `[lo, mid)` and `[mid, hi)`. -/
theorem rangeProd_append (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m : ℕ} (v : Fin m → M) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    rangeProd op e v lo hi = op (rangeProd op e v lo mid) (rangeProd op e v mid hi) := by
  unfold rangeProd
  rw [← foldl_op_append op e hassoc hleft hright]
  congr 1
  have hsplit : ∀ l : List (Fin m), l.Pairwise (· < ·) →
      (l.filterMap fun u : Fin m ↦ if lo ≤ u.val ∧ u.val < hi then some (v u) else none) =
      (l.filterMap fun u : Fin m ↦ if lo ≤ u.val ∧ u.val < mid then some (v u) else none) ++
      (l.filterMap fun u : Fin m ↦ if mid ≤ u.val ∧ u.val < hi then some (v u) else none) := by
    intro l hp
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.pairwise_cons] at hp
      simp only [List.filterMap_cons]
      by_cases ha_lo : lo ≤ a.val
      · by_cases ha_mid : a.val < mid
        · have ha_hi : a.val < hi := by omega
          have hnot_mid : ¬ (mid ≤ a.val) := by omega
          simp [ha_lo, ha_mid, ha_hi, hnot_mid, ih hp.2]
        · have hleft_nil : (t.filterMap fun u : Fin m ↦
              if lo ≤ u.val ∧ u.val < mid then some (v u) else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro u hu
            have hlt : a.val < u.val := hp.1 u hu
            have : ¬ (lo ≤ u.val ∧ u.val < mid) := by omega
            simp [this]
          by_cases ha_hi : a.val < hi
          · have hge : mid ≤ a.val := by omega
            simp [ha_lo, ha_mid, ha_hi, hge, ih hp.2, hleft_nil]
          · simp [ha_hi, ha_mid, ih hp.2]
      · simp [ha_lo, show ¬ (mid ≤ a.val) by omega, ih hp.2]
  exact hsplit (List.finRange m) (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
    simp only [List.getElem_finRange]; exact hab)

/-- Expected saved child records at level `d` on machine `u`. -/
def expectedChildren (op : M → M → M) (e : M) {m : ℕ} (B : ℕ) (v : Fin m → M)
    (d : ℕ) (u : Fin m) : List (ℕ × M) :=
  if u.val % B ^ (d + 1) = 0 then
    (List.range B).filterMap fun c ↦
      if u.val + c * B ^ d < m then
        some (c, rangeProd op e v (u.val + c * B ^ d) (u.val + (c + 1) * B ^ d))
      else none
  else []

/-- `expectedChildren` always has length at most `B`. -/
theorem expectedChildren_length_le (op : M → M → M) (e : M) {m : ℕ} (B : ℕ) (v : Fin m → M)
    (d : ℕ) (u : Fin m) : (expectedChildren op e B v d u).length ≤ B := by
  unfold expectedChildren
  split_ifs
  · exact le_trans (List.length_filterMap_le _ _) (by simp)
  · simp

/-- Folding `expectedChildren` across all `c < B` equals `rangeProd` over the full parent block
`[u, u + B ^ (d + 1))`. -/
theorem fold_expectedChildren (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B : ℕ} (v : Fin m → M) (d : ℕ) (u : Fin m) (hdiv : u.val % B ^ (d + 1) = 0) :
    ((expectedChildren op e B v d u).map Prod.snd).foldl op e =
      rangeProd op e v u.val (u.val + B ^ (d + 1)) := by
  unfold expectedChildren
  simp only [hdiv, ↓reduceIte]
  have hprefix : ∀ k : ℕ, k ≤ B →
      (((List.range k).filterMap fun c ↦
        if u.val + c * B ^ d < m then
          some (c, rangeProd op e v (u.val + c * B ^ d) (u.val + (c + 1) * B ^ d))
        else none).map Prod.snd).foldl op e =
      rangeProd op e v u.val (u.val + k * B ^ d) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [rangeProd_empty op e v (le_refl u.val)]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.filterMap_append, List.map_append,
        foldl_op_append op e hassoc hleft hright, ih (by omega)]
      rw [rangeProd_append op e hassoc hleft hright v
        (Nat.le_add_right _ _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) u.val)]
      congr 1
      simp only [List.filterMap_cons, List.filterMap_nil]
      by_cases hlt : u.val + k * B ^ d < m
      · simp [hlt, hleft]
      · simp only [hlt, ↓reduceIte, List.map_nil, List.foldl_nil]
        symm
        unfold rangeProd
        have hnil : ((List.finRange m).filterMap fun w : Fin m ↦
            if u.val + k * B ^ d ≤ w.val ∧ w.val < u.val + (k + 1) * B ^ d
            then some (v w) else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro w _
          have : w.val < m := w.isLt
          have hnot : ¬ (u.val + k * B ^ d ≤ w.val ∧ w.val < u.val + (k + 1) * B ^ d) := by omega
          simp [hnot]
        rw [hnil]; rfl
  have h := hprefix B le_rfl
  rw [pow_succ'] at *
  exact h

/-- `scanChildren` on `expectedChildren` starting from `rangeProd 0 u` computes `rangeProd 0 (u +
c * B ^ d)` for every child `c`. -/
theorem scanChildren_expectedChildren (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B : ℕ} (v : Fin m → M) (d : ℕ) (u : Fin m) (hdiv : u.val % B ^ (d + 1) = 0) :
    scanChildren op (rangeProd op e v 0 u.val) (expectedChildren op e B v d u) =
      (List.range B).filterMap fun c ↦
        if u.val + c * B ^ d < m then
          some (c, rangeProd op e v 0 (u.val + c * B ^ d))
        else none := by
  unfold expectedChildren
  simp only [hdiv, ↓reduceIte]
  have haux : ∀ (k : ℕ) (start : ℕ),
      scanChildren op (rangeProd op e v 0 (u.val + start * B ^ d))
        (((List.range k).map (start + ·)).filterMap fun c ↦
          if u.val + c * B ^ d < m then
            some (c, rangeProd op e v (u.val + c * B ^ d) (u.val + (c + 1) * B ^ d))
          else none) =
      ((List.range k).map (start + ·)).filterMap fun c ↦
        if u.val + c * B ^ d < m then
          some (c, rangeProd op e v 0 (u.val + c * B ^ d))
        else none := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro start
      have hr : (List.range (k + 1)).map (start + ·) =
          start :: (List.range k).map ((start + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg (start :: ·) (List.map_congr_left fun x _ ↦ by dsimp; omega)
      rw [hr, List.filterMap_cons, List.filterMap_cons]
      by_cases hlt : u.val + start * B ^ d < m
      · simp only [hlt, ↓reduceIte, scanChildren]
        congr 1
        have hcomb : op (rangeProd op e v 0 (u.val + start * B ^ d))
            (rangeProd op e v (u.val + start * B ^ d) (u.val + (start + 1) * B ^ d)) =
            rangeProd op e v 0 (u.val + (start + 1) * B ^ d) :=
          (rangeProd_append op e hassoc hleft hright v (Nat.zero_le _)
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ start)) u.val)).symm
        rw [hcomb]
        exact ih (start + 1)
      · simp only [hlt, ↓reduceIte]
        have hnil1 : (((List.range k).map ((start + 1) + ·)).filterMap fun c ↦
            if u.val + c * B ^ d < m then
              some (c, rangeProd op e v (u.val + c * B ^ d) (u.val + (c + 1) * B ^ d))
            else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro c hc
          rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
          have hge : start * B ^ d ≤ (start + 1 + x) * B ^ d :=
            Nat.mul_le_mul_right _ (by omega)
          have hnot : ¬ (u.val + (start + 1 + x) * B ^ d < m) := by omega
          simp [hnot]
        have hnil2 : (((List.range k).map ((start + 1) + ·)).filterMap fun c ↦
            if u.val + c * B ^ d < m then
              some (c, rangeProd op e v 0 (u.val + c * B ^ d))
            else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro c hc
          rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
          have hge : start * B ^ d ≤ (start + 1 + x) * B ^ d :=
            Nat.mul_le_mul_right _ (by omega)
          have hnot : ¬ (u.val + (start + 1 + x) * B ^ d < m) := by omega
          simp [hnot]
        rw [hnil1, hnil2]; rfl
  have h0 := haux B 0
  have hmap0 : (List.range B).map (0 + ·) = List.range B := by simp
  rw [hmap0] at h0
  simpa using h0

/-- Upsweep state invariant for `treePrefixProto` at round `r ≤ L`. -/
theorem treePrefixProto_upsweep (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (v : Fin m → M) {r : ℕ} (hr : r ≤ L) :
    ∀ u : Fin m,
      (∀ d : ℕ, getLevelChildren d
        ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u) =
        if d < r then expectedChildren op e B v d u else []) ∧
      (leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u)).length ≤
        r * B ∧
      rightItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u) =
        if r = 0 then [(0, v u)] else [] := by
  induction r with
  | zero =>
    intro u
    refine ⟨fun d ↦ ?_, by simp, by simp⟩
    simp [getLevelChildren]
  | succ r ih =>
    have hrL : r < L := by omega
    have hprev_agg : ∀ w : Fin m, w.val % B ^ r = 0 →
        (if r = 0 then
          getLevelVal e 0 ((treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) r w)
        else
          foldLevelAgg op e (r - 1)
            ((treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) r w)) =
        rangeProd op e v w.val (w.val + B ^ r) := by
      intro w hw
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte, MPCProtocol.run_zero, getLevelVal, List.findSome?_cons, pow_zero]
        exact (rangeProd_single op e hleft v w).symm
      · simp only [hr0, ↓reduceIte, foldLevelAgg]
        have hch := (ih (by omega) w).1 (r - 1)
        have hlt : r - 1 < r := by omega
        simp only [hlt, ↓reduceIte] at hch
        rw [hch]
        have hrEq : r - 1 + 1 = r := by omega
        have hw' : w.val % B ^ (r - 1 + 1) = 0 := by rw [hrEq]; exact hw
        have hf := fold_expectedChildren op e hassoc hleft hright v (r - 1) w hw'
        rw [hrEq] at hf
        exact hf
    have hnext_split : ∀ u : Fin m,
        let st := (treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) r
        let st' := (treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) (r + 1)
        leftItems (st' u) =
          leftItems (st u) ++
            ((expectedChildren op e B v r u).map fun p ↦ (r, p.1, p.2)) ∧
        rightItems (st' u) = [] := by
      intro u
      dsimp only
      let st := (treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) r
      have hmsg_eq : ∀ w : Fin m,
          (treePrefixProto m B L op e).step r w (st w) =
          (leftItems (st w)).map (fun x ↦ (w, Sum.inl x)) ++
          if w.val % B ^ r = 0 then
            let parentVal := (w.val / B ^ (r + 1)) * B ^ (r + 1)
            [(⟨parentVal, lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt⟩,
              Sum.inl (r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r)))]
          else [] := by
        intro w
        rw [treePrefixProto_step_upsweep op e hrL w (st w)]
        by_cases hw : w.val % B ^ r = 0
        · simp only [hw, ↓reduceIte]
          change _ ++ [(_, Sum.inl (_, _, if r = 0 then _ else _))] = _
          rw [hprev_agg w hw]
        · simp only [hw, ↓reduceIte]
      have hdeliver : (treePrefixProto m B L op e).run (fun x ↦ [Sum.inr (0, v x)]) (r + 1) u =
          deliver (fun w ↦ (treePrefixProto m B L op e).step r w (st w)) u := by
        rw [MPCProtocol.run_succ, MPCProtocol.stepRound_apply]
      rw [hdeliver]
      simp_rw [hmsg_eq]
      have hleft_deliver : ∀ (f g : Fin m → List (Fin m × TreeMsg M)),
          leftItems (deliver (fun w ↦ f w ++ g w) u) =
            (List.finRange m).flatMap fun w ↦
              leftItems ((f w).filterMap fun p ↦ if p.1 = u then some p.2 else none) ++
              leftItems ((g w).filterMap fun p ↦ if p.1 = u then some p.2 else none) := by
        intro f g
        rw [deliver_eq_flatMap, leftItems_flatMap]
        refine List.flatMap_congr fun w _ ↦ ?_
        rw [List.filterMap_append, leftItems_append]
      have hright_nil : rightItems (deliver (fun w ↦
          (leftItems (st w)).map (fun x ↦ (w, (Sum.inl x : TreeMsg M))) ++
          if w.val % B ^ r = 0 then
            let parentVal := (w.val / B ^ (r + 1)) * B ^ (r + 1)
            [(⟨parentVal, lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt⟩,
              Sum.inl (r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r)))]
          else []) u) = [] := by
        rw [rightItems_eq_nil_iff]
        intro x hx b
        rw [mem_deliver_iff] at hx
        rcases hx with ⟨w, hwmem⟩
        rcases List.mem_append.mp hwmem with hp1' | hp2'
        · rcases List.mem_map.mp hp1' with ⟨y, _, hy⟩
          cases hy; intro h; cases h
        · split_ifs at hp2' with hw
          · simp only [List.mem_singleton] at hp2'
            cases hp2'; intro h; cases h
          · cases hp2'
      have hleft_eq : leftItems (deliver (fun w ↦
          (leftItems (st w)).map (fun x ↦ (w, (Sum.inl x : TreeMsg M))) ++
          if w.val % B ^ r = 0 then
            let parentVal := (w.val / B ^ (r + 1)) * B ^ (r + 1)
            [(⟨parentVal, lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt⟩,
              Sum.inl (r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r)))]
          else []) u) =
          leftItems (st u) ++ (expectedChildren op e B v r u).map fun p ↦ (r, p.1, p.2) := by
        rw [hleft_deliver]
        let fPart : Fin m → List (ℕ × ℕ × M) := fun w ↦
          if w = u then leftItems (st u) else []
        let gPart : Fin m → List (ℕ × ℕ × M) := fun w ↦
          if w.val % B ^ r = 0 ∧ (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val then
            [(r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r))]
          else []
        have hcongr : ∀ w : Fin m,
            leftItems (((leftItems (st w)).map fun x ↦ (w, (Sum.inl x : TreeMsg M))).filterMap
              fun p ↦ if p.1 = u then some p.2 else none) ++
            leftItems ((if w.val % B ^ r = 0 then
              [(⟨(w.val / B ^ (r + 1)) * B ^ (r + 1),
                lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt⟩,
                (Sum.inl (r, (w.val / B ^ r) % B,
                  rangeProd op e v w.val (w.val + B ^ r)) : TreeMsg M))]
              else []).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
            fPart w ++ gPart w := by
          intro w
          congr 1
          · dsimp only [fPart]
            by_cases hwu : w = u
            · subst hwu; simp only [↓reduceIte]
              generalize leftItems (st w) = xs
              induction xs with
              | nil => simp
              | cons a t _ => simp
            · simp only [hwu, ↓reduceIte]
              generalize leftItems (st w) = xs
              induction xs with
              | nil => simp
              | cons a t _ => simp [hwu]
          · dsimp only [gPart]
            by_cases hw : w.val % B ^ r = 0
            · simp only [hw, true_and, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
              by_cases hp : (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val
              · simp [hp]
              · have hfin : (⟨(w.val / B ^ (r + 1)) * B ^ (r + 1),
                    lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt⟩ : Fin m) ≠ u :=
                  fun h ↦ hp (congrArg Fin.val h)
                simp [hp, hfin]
            · simp [hw]
        simp_rw [hcongr]
        have hfg_comm : ∀ (l : List (Fin m)), l.Pairwise (· < ·) → u ∈ l →
            (l.flatMap fun w ↦ fPart w ++ gPart w) = leftItems (st u) ++ l.flatMap gPart := by
          intro l hpair hmem
          induction l with
          | nil => cases hmem
          | cons a t iht =>
            rw [List.pairwise_cons] at hpair
            simp only [List.flatMap_cons]
            by_cases hau : a = u
            · subst hau
              have hf_a : fPart a = leftItems (st a) := by simp [fPart]
              have hf_t : (t.flatMap fun w ↦ fPart w ++ gPart w) = t.flatMap gPart := by
                refine List.flatMap_congr fun w hw ↦ ?_
                have hne : w ≠ a := ne_of_gt (hpair.1 w hw)
                simp [fPart, hne]
              rw [hf_a, hf_t, List.append_assoc]
            · have hf_a : fPart a = [] := by simp [fPart, hau]
              have hu_t : u ∈ t := by
                rcases List.mem_cons.mp hmem with rfl | ht
                · exact absurd rfl hau
                · exact ht
              have hlt : a.val < u.val := hpair.1 u hu_t
              have hg_a : gPart a = [] := by
                dsimp only [gPart]
                have hnot : ¬ (a.val % B ^ r = 0 ∧
                    (a.val / B ^ (r + 1)) * B ^ (r + 1) = u.val) := by
                  intro h
                  have hle := Nat.div_mul_le_self a.val (B ^ (r + 1))
                  omega
                simp [hnot]
              rw [hf_a, hg_a, List.nil_append, List.nil_append, List.nil_append]
              exact iht hpair.2 hu_t
        rw [hfg_comm (List.finRange m)
          (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
            simp only [List.getElem_finRange]; exact hab)
          (List.mem_finRange u)]
        congr 1
        unfold expectedChildren
        by_cases hdiv : u.val % B ^ (r + 1) = 0
        · simp only [hdiv, ↓reduceIte]
          have hpow_pos : 0 < B ^ r := pow_pos hB r
          have hpow1_pos : 0 < B ^ (r + 1) := pow_pos hB (r + 1)
          have hg_eq : (List.finRange m).flatMap gPart =
              ((List.finRange m).filter fun w : Fin m ↦
                decide (w.val % B ^ r = 0 ∧ (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val)).map
                fun w ↦ (r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r)) := by
            generalize List.finRange m = L
            induction L with
            | nil => rfl
            | cons w t iht =>
              simp only [List.flatMap_cons, List.filter_cons]
              by_cases hc : w.val % B ^ r = 0 ∧ (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val
              · have hgw : gPart w =
                    [(r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r))] := by
                  simp only [gPart, hc, and_self, ↓reduceIte]
                simp only [hgw, hc, and_self, decide_true, ↓reduceIte, List.singleton_append,
                  List.map_cons, iht]
              · have hgw : gPart w = [] := by simp only [gPart, hc, ↓reduceIte]
                simp only [hgw, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.nil_append, iht]
          rw [hg_eq]
          have hW_eq : ((List.finRange m).filter fun w : Fin m ↦
                decide (w.val % B ^ r = 0 ∧ (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val)) =
              (List.range B).filterMap fun c ↦
                if hlt : u.val + c * B ^ r < m then some ⟨u.val + c * B ^ r, hlt⟩ else none := by
            have hpw1 : ((List.finRange m).filter fun w : Fin m ↦
                decide (w.val % B ^ r = 0 ∧
                  (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val)).Pairwise (· < ·) :=
              (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
                simp only [List.getElem_finRange]; exact hab).filter _
            have hpw2 : ((List.range B).filterMap fun c ↦
                if hlt : u.val + c * B ^ r < m then some (⟨u.val + c * B ^ r, hlt⟩ : Fin m)
                else none).Pairwise (· < ·) := by
              have haux : ∀ l : List ℕ, l.Pairwise (· < ·) →
                  (l.filterMap fun c ↦
                    if hlt : u.val + c * B ^ r < m then some (⟨u.val + c * B ^ r, hlt⟩ : Fin m)
                    else none).Pairwise (· < ·) := by
                intro l hp
                induction l with
                | nil => simp
                | cons c t iht =>
                  rw [List.pairwise_cons] at hp
                  simp only [List.filterMap_cons]
                  by_cases hlt : u.val + c * B ^ r < m
                  · simp only [hlt, ↓reduceDIte, List.pairwise_cons]
                    refine ⟨fun y hy ↦ ?_, iht hp.2⟩
                    rcases List.mem_filterMap.mp hy with ⟨c', hc', hEq⟩
                    split_ifs at hEq with hlt'
                    simp only [Option.some.injEq] at hEq
                    subst hEq
                    change u.val + c * B ^ r < u.val + c' * B ^ r
                    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (hp.1 c' hc') hpow_pos) _
                  · simp only [hlt, ↓reduceDIte]; exact iht hp.2
              exact haux (List.range B) (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
                simp only [List.getElem_range]; exact hab)
            have hmem_iff : ∀ w : Fin m,
                w ∈ ((List.finRange m).filter fun x : Fin m ↦
                  decide (x.val % B ^ r = 0 ∧ (x.val / B ^ (r + 1)) * B ^ (r + 1) = u.val)) ↔
                w ∈ (List.range B).filterMap fun c ↦
                  if hlt : u.val + c * B ^ r < m then some ⟨u.val + c * B ^ r, hlt⟩ else none := by
              intro w
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                List.mem_filterMap, List.mem_range]
              constructor
              · rintro ⟨hmod, hpar⟩
                let c := (w.val / B ^ r) % B
                have hcB : c < B := Nat.mod_lt _ hB
                have hwEq : u.val + c * B ^ r = w.val := by
                  have h1 := Nat.div_add_mod w.val (B ^ r)
                  rw [hmod, add_zero] at h1
                  have h2 := Nat.div_add_mod (w.val / B ^ r) B
                  have h3 : (w.val / B ^ r) / B = w.val / B ^ (r + 1) := by
                    rw [Nat.div_div_eq_div_mul, ← pow_succ]
                  rw [h3] at h2
                  have h4 : B ^ (r + 1) = B ^ r * B := pow_succ B r
                  calc u.val + c * B ^ r
                      = (w.val / B ^ (r + 1)) * (B ^ r * B) + ((w.val / B ^ r) % B) * B ^ r := by
                        rw [← hpar, h4]
                    _ = B ^ r * (B * (w.val / B ^ (r + 1)) + (w.val / B ^ r) % B) := by ring
                    _ = B ^ r * (w.val / B ^ r) := by rw [h2]
                    _ = w.val := h1
                have hlt : u.val + c * B ^ r < m := hwEq ▸ w.isLt
                exact ⟨c, hcB, by
                  simp only [hlt, ↓reduceDIte, Option.some.injEq]
                  exact Fin.ext hwEq⟩
              · rintro ⟨c, hcB, hEq⟩
                split_ifs at hEq with hlt
                simp only [Option.some.injEq] at hEq
                subst hEq
                have huq := Nat.div_add_mod u.val (B ^ (r + 1))
                rw [hdiv, add_zero] at huq
                have h4 : B ^ (r + 1) = B ^ r * B := pow_succ B r
                have hw_mul : u.val + c * B ^ r =
                    B ^ r * (B * (u.val / B ^ (r + 1)) + c) := by
                  calc u.val + c * B ^ r
                      = (B ^ r * B) * (u.val / B ^ (r + 1)) + c * B ^ r := by rw [← h4, huq]
                    _ = B ^ r * (B * (u.val / B ^ (r + 1)) + c) := by ring
                refine ⟨?_, ?_⟩
                · change (u.val + c * B ^ r) % B ^ r = 0
                  rw [hw_mul, Nat.mul_mod_right]
                · change ((u.val + c * B ^ r) / B ^ (r + 1)) * B ^ (r + 1) = u.val
                  have hdiv1 : (u.val + c * B ^ r) / B ^ (r + 1) = u.val / B ^ (r + 1) := by
                    have hlt_rem : c * B ^ r < B ^ (r + 1) := by
                      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hcB hpow_pos
                    have hdecomp : u.val + c * B ^ r =
                        B ^ (r + 1) * (u.val / B ^ (r + 1)) + c * B ^ r := by rw [huq]
                    rw [hdecomp, Nat.mul_add_div hpow1_pos, Nat.div_eq_of_lt hlt_rem, add_zero]
                  rw [hdiv1, mul_comm, huq]
            have hperm : ((List.finRange m).filter fun x : Fin m ↦
                decide (x.val % B ^ r = 0 ∧ (x.val / B ^ (r + 1)) * B ^ (r + 1) = u.val)).Perm
                ((List.range B).filterMap fun c ↦
                  if hlt : u.val + c * B ^ r < m then some ⟨u.val + c * B ^ r, hlt⟩ else none) :=
              (List.perm_ext_iff_of_nodup (List.Pairwise.imp ne_of_lt hpw1)
                (List.Pairwise.imp ne_of_lt hpw2)).mpr hmem_iff
            have huniq_fin : ∀ (xs ys : List (Fin m)), xs.Perm ys →
                xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → xs = ys := by
              intro xs
              induction xs with
              | nil => intro ys hp _ _; exact hp.nil_eq
              | cons x xt iht =>
                intro ys hp hx hy
                cases ys with
                | nil => exact absurd hp.symm.nil_eq (by simp)
                | cons y yt =>
                  rw [List.pairwise_cons] at hx hy
                  have hxy : x = y := by
                    rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hxt
                    · rfl
                    · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hyt
                      · rfl
                      · exact absurd (lt_trans (hy.1 x hxt) (hx.1 y hyt)) (lt_irrefl _)
                  subst hxy
                  exact congrArg (x :: ·) (iht yt hp.cons_inv hx.2 hy.2)
            exact huniq_fin _ _ hperm hpw1 hpw2
          rw [hW_eq]
          have hmap_fm : ∀ l : List ℕ, (∀ c ∈ l, c < B) →
              ((l.filterMap fun c ↦
                  if hlt : u.val + c * B ^ r < m then some (⟨u.val + c * B ^ r, hlt⟩ : Fin m)
                  else none).map
                fun w : Fin m ↦ (r, (w.val / B ^ r) % B, rangeProd op e v w.val (w.val + B ^ r))) =
              (l.filterMap fun c ↦
                if u.val + c * B ^ r < m then
                  some (c, rangeProd op e v (u.val + c * B ^ r) (u.val + (c + 1) * B ^ r))
                else none).map fun p ↦ (r, p.1, p.2) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons c t iht =>
              have hcB : c < B := hl c List.mem_cons_self
              simp only [List.filterMap_cons]
              by_cases hlt : u.val + c * B ^ r < m
              · simp only [hlt, ↓reduceDIte, ↓reduceIte, List.map_cons]
                congr 1
                · have hmodc : ((u.val + c * B ^ r) / B ^ r) % B = c := by
                    have huq := Nat.div_add_mod u.val (B ^ (r + 1))
                    rw [hdiv, add_zero] at huq
                    have h4 : B ^ (r + 1) = B ^ r * B := pow_succ B r
                    have hmul : u.val + c * B ^ r =
                        B ^ r * (B * (u.val / B ^ (r + 1)) + c) := by
                      calc u.val + c * B ^ r
                          = (B ^ r * B) * (u.val / B ^ (r + 1)) + c * B ^ r := by rw [← h4, huq]
                        _ = B ^ r * (B * (u.val / B ^ (r + 1)) + c) := by ring
                    rw [hmul, Nat.mul_div_cancel_left _ hpow_pos, Nat.mul_add_mod,
                      Nat.mod_eq_of_lt hcB]
                  have hadd : u.val + c * B ^ r + B ^ r = u.val + (c + 1) * B ^ r := by ring
                  simp only [hmodc, hadd]
                · exact iht fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
              · simp only [hlt, ↓reduceDIte, ↓reduceIte]
                exact iht fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
          exact hmap_fm (List.range B) fun c hc ↦ List.mem_range.mp hc
        · simp only [hdiv, ↓reduceIte, List.map_nil]
          rw [List.flatMap_eq_nil_iff]
          intro w _
          dsimp only [gPart]
          have hnot : ¬ (w.val % B ^ r = 0 ∧ (w.val / B ^ (r + 1)) * B ^ (r + 1) = u.val) := by
            rintro ⟨_, heq⟩
            have h0 : ((w.val / B ^ (r + 1)) * B ^ (r + 1)) % B ^ (r + 1) = 0 :=
              Nat.mul_mod_left _ _
            rw [heq] at h0
            exact hdiv h0
          simp [hnot]
      exact ⟨hleft_eq, hright_nil⟩
    intro u
    have hsp := hnext_split u
    have hprev := ih (by omega) u
    have hch_len : (expectedChildren op e B v r u).length ≤ B :=
      expectedChildren_length_le op e B v r u
    refine ⟨?_, ?_, ?_⟩
    · intro d
      rw [getLevelChildren_eq_leftItems, hsp.1, List.filterMap_append,
        ← getLevelChildren_eq_leftItems, hprev.1 d]
      by_cases hlt : d < r
      · have hlt1 : d < r + 1 := by omega
        have hne : r ≠ d := by omega
        have hnil : (((expectedChildren op e B v r u).map fun p ↦ (r, p.1, p.2)).filterMap
            fun t ↦ if t.1 = d then some (t.2.1, t.2.2) else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro t ht
          rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
          simp [hne]
        simp [hlt, hlt1, hnil]
      · by_cases hEq : d = r
        · subst hEq
          have hlt1 : d < d + 1 := Nat.lt_succ_self d
          have hmap : (((expectedChildren op e B v d u).map fun p ↦ (d, p.1, p.2)).filterMap
              fun t ↦ if t.1 = d then some (t.2.1, t.2.2) else none) =
              expectedChildren op e B v d u := by
            generalize expectedChildren op e B v d u = L
            induction L with
            | nil => rfl
            | cons p t iht => simp
          simp [hlt1, hmap]
        · have hnot1 : ¬ (d < r + 1) := by omega
          have hne : r ≠ d := by omega
          have hnil : (((expectedChildren op e B v r u).map fun p ↦ (r, p.1, p.2)).filterMap
              fun t ↦ if t.1 = d then some (t.2.1, t.2.2) else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro t ht
            rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
            simp [hne]
          simp [hlt, hnot1, hnil]
    · rw [hsp.1, List.length_append, List.length_map]
      have h1 := hprev.2.1
      have h2 : (r + 1) * B = r * B + B := Nat.succ_mul r B
      omega
    · rw [hsp.2]; simp

end TreePrefixDefs

section MessageInvariants

/-- Mapping every message payload through `ι` commutes with `deliver`. -/
theorem deliver_map {m : ℕ} {W₁ W₂ : Type*} (f : Fin m → List (Fin m × W₁)) (ι : W₁ → W₂)
    (v : Fin m) :
    deliver (fun u ↦ (f u).map fun p ↦ (p.1, ι p.2)) v = (deliver f v).map ι := by
  rw [deliver_eq_flatMap, deliver_eq_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun u _ ↦ ?_
  induction f u with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, List.filterMap_cons]
    by_cases h : p.1 = v <;> simp [h, ih]

/-- Embed a protocol `P : MPCProtocol m W₁` into a larger message type `W₂` via injection `ι` and
partial left-inverse `π`. -/
def MPCProtocol.embed {m : ℕ} {W₁ W₂ : Type*} (ι : W₁ → W₂) (π : W₂ → Option W₁)
    (P : MPCProtocol m W₁) : MPCProtocol m W₂ where
  step r u mem := (P.step r u (mem.filterMap π)).map fun p ↦ (p.1, ι p.2)

/-- Step equation for `MPCProtocol.embed`. -/
theorem MPCProtocol.embed_step {m : ℕ} {W₁ W₂ : Type*} (ι : W₁ → W₂) (π : W₂ → Option W₁)
    (P : MPCProtocol m W₁) (r : ℕ) (u : Fin m) (mem : List W₂) :
    (P.embed ι π).step r u mem = (P.step r u (mem.filterMap π)).map fun p ↦ (p.1, ι p.2) := by rfl

/-- Exact simulation of `MPCProtocol.embed`. -/
theorem MPCProtocol.run_embed {m : ℕ} {W₁ W₂ : Type*} (ι : W₁ → W₂) (π : W₂ → Option W₁)
    (hπ : ∀ x, π (ι x) = some x) (P : MPCProtocol m W₁) (init : Fin m → List W₁) (r : ℕ) :
    (P.embed ι π).run (fun u ↦ (init u).map ι) r = fun u ↦ (P.run init r u).map ι := by
  have hfm : ∀ l : List W₁, (l.map ι).filterMap π = l := fun l ↦ by
    induction l with | nil => rfl | cons x t ih => simp [hπ, ih]
  induction r with
  | zero => funext u; rw [run_zero, run_zero]
  | succ k ih =>
    funext v; rw [run_succ, stepRound_apply, ih, run_succ, stepRound_apply]
    simp only [embed_step, hfm]; exact deliver_map (fun u ↦ P.step k u (P.run init k u)) ι v

/-- Space preservation for `MPCProtocol.embed` (zero space overhead). -/
theorem MPCProtocol.respectsSpace_embed {m : ℕ} {W₁ W₂ : Type*} (ι : W₁ → W₂) (π : W₂ → Option W₁)
    (hπ : ∀ x, π (ι x) = some x) {P : MPCProtocol m W₁} {init : Fin m → List W₁} {R s : ℕ}
    (hP : P.RespectsSpace init R s) :
    (P.embed ι π).RespectsSpace (fun u ↦ (init u).map ι) R s := by
  have hfm : ∀ l : List W₁, (l.map ι).filterMap π = l := fun l ↦ by
    induction l with | nil => rfl | cons x t ih => simp [hπ, ih]
  rw [respectsSpace_iff] at hP ⊢
  refine ⟨fun u ↦ by simpa using hP.1 u, fun r hr u ↦ ?_, fun r hr u ↦ ?_⟩
  · rw [run_embed ι π hπ]; simp only [embed_step, hfm, List.length_map]; exact hP.2.1 r hr u
  · rw [run_embed ι π hπ]; simpa using hP.2.2 r hr u

private lemma mem_leftItems_iff {A B : Type*} {a : A} {l : List (A ⊕ B)} :
    a ∈ leftItems l ↔ Sum.inl a ∈ l := by
  induction l with
  | nil => simp
  | cons x t ih => cases x <;> simp [ih]

private lemma mem_rightItems_iff {A B : Type*} {b : B} {l : List (A ⊕ B)} :
    b ∈ rightItems l ↔ Sum.inr b ∈ l := by
  induction l with
  | nil => simp
  | cons x t ih => cases x <;> simp [ih]

/-- Invariant asserting that every initial message and every message sent in rounds `0 ≤ r < R`
satisfies predicate `Good`. -/
def MPCProtocol.PreservesGood {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) (R : ℕ) (Good : W → Prop) : Prop :=
  (∀ u, ∀ x ∈ init u, Good x) ∧
  (∀ r < R, ∀ u, ∀ p ∈ P.step r u (P.run init r u), Good p.2)

/-- Unfolding characterization of `MPCProtocol.PreservesGood`. -/
theorem MPCProtocol.preservesGood_iff {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) (R : ℕ) (Good : W → Prop) :
    P.PreservesGood init R Good ↔
      (∀ u, ∀ x ∈ init u, Good x) ∧
      (∀ r < R, ∀ u, ∀ p ∈ P.step r u (P.run init r u), Good p.2) := by rfl

/-- `PreservesGood` for `idle`. -/
theorem MPCProtocol.preservesGood_idle {m : ℕ} {W : Type*} (init : Fin m → List W) (R : ℕ)
    (Good : W → Prop) (hinit : ∀ u, ∀ x ∈ init u, Good x) :
    (MPCProtocol.idle m W).PreservesGood init R Good :=
  ⟨hinit, fun _ _ u p hp ↦ by
    rw [idle_step, run_idle] at hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hinit u x hx⟩

/-- Every message held in `P.run init r u` (`r ≤ R`) satisfies `Good`. -/
theorem MPCProtocol.preservesGood_run_mem {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R : ℕ} {Good : W → Prop} (hG : P.PreservesGood init R Good)
    {r : ℕ} (hr : r ≤ R) (u : Fin m) {x : W} (hx : x ∈ P.run init r u) : Good x := by
  cases r with
  | zero => rw [run_zero] at hx; exact hG.1 u x hx
  | succ k =>
    rcases (mem_deliver_iff _ _ _).mp (by rwa [run_succ, stepRound_apply] at hx) with ⟨v, hv⟩
    exact hG.2 k (by omega) v (u, x) hv

/-- Weakening a `PreservesGood` predicate. -/
theorem MPCProtocol.preservesGood_mono {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R : ℕ} {G₁ G₂ : W → Prop}
    (h : P.PreservesGood init R G₁) (himp : ∀ x, G₁ x → G₂ x) :
    P.PreservesGood init R G₂ :=
  ⟨fun u x hx ↦ himp x (h.1 u x hx), fun r hr u p hp ↦ himp p.2 (h.2 r hr u p hp)⟩

/-- `PreservesGood` for `localStep`. -/
theorem MPCProtocol.preservesGood_localStep {m : ℕ} {W : Type*} (f : Fin m → List W → List W)
    (init : Fin m → List W) (Good : W → Prop)
    (hinit : ∀ u, ∀ x ∈ init u, Good x) (hout : ∀ u, ∀ x ∈ f u (init u), Good x) :
    (MPCProtocol.localStep f).PreservesGood init 1 Good := by
  refine ⟨hinit, fun r hr u p hp ↦ ?_⟩
  have hr0 : r = 0 := by omega
  subst hr0; rw [localStep_step, run_zero] at hp
  rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hout u x hx

/-- `PreservesGood` for `route`. -/
theorem MPCProtocol.preservesGood_route {m : ℕ} {W : Type*}
    (f : Fin m → List W → List (Fin m × W)) (init : Fin m → List W) (Good : W → Prop)
    (hinit : ∀ u, ∀ x ∈ init u, Good x) (hout : ∀ u, ∀ p ∈ f u (init u), Good p.2) :
    (MPCProtocol.route f).PreservesGood init 1 Good := by
  refine ⟨hinit, fun r hr u p hp ↦ ?_⟩
  have hr0 : r = 0 := by omega
  subst hr0; rw [route_step, run_zero] at hp; exact hout u p hp

/-- `PreservesGood` for `seq`. -/
theorem MPCProtocol.preservesGood_seq {m : ℕ} {W : Type*} {P₁ P₂ : MPCProtocol m W}
    {init : Fin m → List W} {R₁ R₂ : ℕ} {Good : W → Prop}
    (h₁ : P₁.PreservesGood init R₁ Good) (h₂ : P₂.PreservesGood (P₁.run init R₁) R₂ Good) :
    (P₁.seq R₁ P₂).PreservesGood init (R₁ + R₂) Good := by
  refine ⟨h₁.1, fun r hr u p hp ↦ ?_⟩
  rw [seq_step] at hp
  by_cases hlt : r < R₁
  · simp only [hlt, ↓reduceIte] at hp; rw [run_seq_le _ _ _ _ (le_of_lt hlt)] at hp
    exact h₁.2 r hlt u p hp
  · simp only [hlt, ↓reduceIte] at hp
    have hrEq : r = R₁ + (r - R₁) := by omega
    rw [hrEq, run_seq, Nat.add_sub_cancel_left] at hp
    exact h₂.2 (r - R₁) (by omega) u p hp

/-- `PreservesGood` for `liftLeft`. -/
theorem MPCProtocol.preservesGood_liftLeft {m : ℕ} {L R : Type*} {P : MPCProtocol m L}
    {init : Fin m → List (L ⊕ R)} {k : ℕ} {GoodL : L → Prop} {GoodR : R → Prop}
    (hL : P.PreservesGood (fun u ↦ leftItems (init u)) k GoodL)
    (hR : ∀ u, ∀ y ∈ rightItems (init u), GoodR y) :
    P.liftLeft.PreservesGood init k (Sum.elim GoodL GoodR) := by
  refine ⟨fun u x hx ↦ ?_, fun r hr u p hp ↦ ?_⟩
  · cases x with
    | inl a => exact hL.1 u a (mem_leftItems_iff.mpr hx)
    | inr b => exact hR u b (mem_rightItems_iff.mpr hx)
  · rw [liftLeft_step] at hp; simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [(run_liftLeft P init r u).1] at hq; exact hL.2 r hr u q hq
    · rw [(run_liftLeft P init r u).2] at hy; exact hR u y hy

/-- `PreservesGood` for `embed`. -/
theorem MPCProtocol.preservesGood_embed {m : ℕ} {W₁ W₂ : Type*} (ι : W₁ → W₂) (π : W₂ → Option W₁)
    (hπ : ∀ x, π (ι x) = some x) {P : MPCProtocol m W₁} {init : Fin m → List W₁} {R : ℕ}
    {Good₁ : W₁ → Prop} {Good₂ : W₂ → Prop}
    (hP : P.PreservesGood init R Good₁) (hι : ∀ x, Good₁ x → Good₂ (ι x)) :
    (P.embed ι π).PreservesGood (fun u ↦ (init u).map ι) R Good₂ := by
  have hfm : ∀ l : List W₁, (l.map ι).filterMap π = l := fun l ↦ by
    induction l with | nil => rfl | cons x t ih => simp [hπ, ih]
  refine ⟨fun u y hy ↦ ?_, fun r hr u p hp ↦ ?_⟩
  · rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hι x (hP.1 u x hx)
  · rw [embed_step, run_embed ι π hπ, hfm] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hι q.2 (hP.2 r hr u q hq)

/-- `PreservesGood` for `padRounds`. -/
theorem MPCProtocol.preservesGood_padRounds {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R₁ R' : ℕ} {Good : W → Prop}
    (hP : P.PreservesGood init R₁ Good) (h : R₁ ≤ R') :
    (P.padRounds R₁).PreservesGood init R' Good := by
  have hEq : R' = R₁ + (R' - R₁) := by omega
  rw [hEq, padRounds_eq]
  exact preservesGood_seq hP ⟨fun u _ hx ↦ preservesGood_run_mem hP le_rfl u hx,
    fun r _ u p hp ↦ by
      rw [idle_step, run_idle] at hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      exact preservesGood_run_mem hP le_rfl u hx⟩

/-- `PreservesGood` for `batchParallel`. -/
theorem MPCProtocol.preservesGood_batchParallel {m : ℕ} {W : Type*} (H m_sub : ℕ)
    (hHm : H * m_sub ≤ m) (hsub : 0 < m_sub) (P : Fin H → MPCProtocol m_sub W)
    (init : Fin m → List W) (R : ℕ) (Good : W → Prop)
    (hP : ∀ q : Fin H, (P q).PreservesGood (fun j ↦ init (sliceMachine H m_sub hHm q j)) R Good)
    (hIdle : ∀ u : Fin m, H * m_sub ≤ u.val → ∀ x ∈ init u, Good x) :
    (MPCProtocol.batchParallel H m_sub hHm hsub P).PreservesGood init R Good := by
  refine ⟨fun u x hx ↦ ?_, fun r hr u p hp ↦ ?_⟩
  · by_cases hu : u.val < H * m_sub
    · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      have huEq : u = sliceMachine H m_sub hHm q i := Fin.ext (by
        rw [sliceMachine_val]; exact (Nat.div_add_mod' u.val m_sub).symm)
      rw [huEq] at hx; exact (hP q).1 i x hx
    · exact hIdle u (le_of_not_gt hu) x hx
  · rw [batchParallel_step] at hp
    by_cases hu : u.val < H * m_sub
    · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      have huEq : u = sliceMachine H m_sub hHm q i := Fin.ext (by
        rw [sliceMachine_val]; exact (Nat.div_add_mod' u.val m_sub).symm)
      have hrun : (MPCProtocol.batchParallel H m_sub hHm hsub P).run init r u =
          (P q).run (fun j ↦ init (sliceMachine H m_sub hHm q j)) r i := by
        rw [huEq]; exact (run_batchParallel H m_sub hHm hsub P init r).1 q i
      simp only [hu, ↓reduceDIte] at hp; rw [hrun] at hp
      rcases List.mem_map.mp hp with ⟨q', hq', rfl⟩; exact (hP q).2 r hr i q' hq'
    · simp only [hu, ↓reduceDIte] at hp
      rw [(run_batchParallel H m_sub hHm hsub P init r).2 u (le_of_not_gt hu)] at hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hIdle u (le_of_not_gt hu) x hx

/-- Bounded-level predicate on `TreeMsg M`: every level index is `≤ L` and child index is `< B`. -/
def TreeMsgGood {M : Type*} (B L : ℕ) : TreeMsg M → Prop
  | Sum.inl (lv, cid, _) => lv ≤ L ∧ cid < B
  | Sum.inr (lv, _) => lv ≤ L

/-- Characterization of `TreeMsgGood` on upsweep messages. -/
theorem treeMsgGood_inl {M : Type*} (B L lv cid : ℕ) (x : M) :
    TreeMsgGood B L (Sum.inl (lv, cid, x)) ↔ lv ≤ L ∧ cid < B := by rfl

/-- Characterization of `TreeMsgGood` on downsweep messages. -/
theorem treeMsgGood_inr {M : Type*} (B L lv : ℕ) (x : M) :
    TreeMsgGood B L (Sum.inr (lv, x)) ↔ lv ≤ L := by rfl

/-- `treePrefixProto` preserves `TreeMsgGood B L` throughout all `2 * L` rounds. -/
theorem treePrefixProto_preservesGood {M : Type*} (op : M → M → M) (e : M)
    {m B L : ℕ} (hB : 0 < B) (v : Fin m → M) :
    (treePrefixProto m B L op e).PreservesGood (fun u ↦ [Sum.inr (0, v u)]) (2 * L)
      (TreeMsgGood B L) := by
  have hStepOf : ∀ (r : ℕ) (hr : r < 2 * L) (u : Fin m) (mem : List (TreeMsg M))
      (_ : ∀ x ∈ mem, TreeMsgGood B L x) (p : Fin m × TreeMsg M),
      p ∈ (treePrefixProto m B L op e).step r u mem → TreeMsgGood B L p.2 := by
    intro r hr u mem hmem p hp
    by_cases hrL : r < L
    · rw [treePrefixProto_step_upsweep op e hrL] at hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨a, ha, rfl⟩ | h2
      · exact hmem (Sum.inl a) (mem_leftItems_iff.mp ha)
      · by_cases hmod : u.val % B ^ r = 0
        · simp only [hmod, ↓reduceIte, List.mem_singleton] at h2
          rw [h2]; exact ⟨le_of_lt hrL, Nat.mod_lt _ hB⟩
        · simp [hmod] at h2
    · rw [treePrefixProto_step_downsweep op e (le_of_not_gt hrL) hr] at hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨a, ha, rfl⟩ | h2
      · exact hmem (Sum.inl a) (mem_leftItems_iff.mp ha)
      · by_cases hmod : u.val % B ^ (2 * L - 1 - r + 1) = 0
        · simp only [hmod, ↓reduceIte, List.mem_filterMap] at h2
          rcases h2 with ⟨q, _, hq⟩
          by_cases hlt : u.val + q.1 * B ^ (2 * L - 1 - r) < m
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hq
            rw [← hq]; change 2 * L - 1 - r ≤ L; omega
          · simp [hlt] at hq
        · simp [hmod] at h2
  have hGood : ∀ r ≤ 2 * L,
      ∀ u, ∀ x ∈ (treePrefixProto m B L op e).run (fun u ↦ [Sum.inr (0, v u)]) r u,
        TreeMsgGood B L x := by
    intro r
    induction r with
    | zero =>
      intro _ u x hx
      rw [MPCProtocol.run_zero] at hx
      simp only [List.mem_singleton] at hx
      subst hx; exact Nat.zero_le L
    | succ k ih =>
      intro hk u x hx
      rw [MPCProtocol.run_succ, MPCProtocol.stepRound_apply, mem_deliver_iff] at hx
      rcases hx with ⟨w, hw⟩
      exact hStepOf k (by omega) w _ (ih (by omega) w) (u, x) hw
  refine ⟨fun u x hx ↦ ?_, fun r hr u p hp ↦ hStepOf r hr u _ (hGood r (le_of_lt hr) u) p hp⟩
  simp only [List.mem_singleton] at hx
  subst hx; exact Nat.zero_le L

end MessageInvariants

end Papers.arxiv_2404_13486
