module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Sublists

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Davenport–Schinzel Sequences: Definitions, Linear Bounds, and Alphabet Scaling

This module develops the foundational theory of $(n, s)$ Davenport–Schinzel sequences referenced
in Section 2, Section 3, and Appendix B of Chan, He, and Xue, *Enclosing Points with Geometric
Objects* (`arXiv:2402.17322`), proved unconditionally under standard Lean axioms:

- `alternatingWord`, `AvoidsAlt`, `IsDSSequence`, and `dsMax` ($\lambda_s(n)$): definitions of
  Davenport–Schinzel sequences and their maximum length over an $n$-letter alphabet.
- `dedupAdj`, `adjEqCount`, and `adjEqCount_flatten_le`: adjacent-duplicate compression and
  block-boundary excess bounds.
- `length_le_of_isDSSequence`: universal quadratic bound $|w| \le (s + 1) n^2 + 1$, giving
  finiteness and attainment (`exists_dsMax_witness`) of `dsMax s n`.
- `dsMax_one`, `dsMax_two_le`, `length_flatten_le_of_avoidsAlt_three`,
  `length_flatten_le_of_avoidsAlt_four`: exact linear bounds for orders $s = 1, 2$ and block lists.
- `dsMax_add_le`, `dsMax_mul_four_le`, `exists_dsMax_mul_four_le`: superadditivity and the
  alphabet-scaling bound $\lambda_s(4n) \le 32 \lambda_s(n)$ ($n \ge 2, s \ge 1$).
-/

public section

namespace Papers.arxiv_2402_17322

open Finset List

/-! ### Alternating words, Davenport–Schinzel sequences, and adjacent deduplication -/

section DSDefs

/-- The alternating word of length `k` starting with `a`, then `b`, then `a`, ... -/
def alternatingWord {α : Type*} (a b : α) : ℕ → List α
  | 0 => []
  | k + 1 => a :: alternatingWord b a k

@[simp]
theorem alternatingWord_zero {α : Type*} (a b : α) : alternatingWord a b 0 = [] := by
  rw [alternatingWord]

@[simp]
theorem alternatingWord_succ {α : Type*} (a b : α) (k : ℕ) :
    alternatingWord a b (k + 1) = a :: alternatingWord b a k := by
  rw [alternatingWord]

@[simp]
theorem length_alternatingWord {α : Type*} (a b : α) :
    ∀ k : ℕ, (alternatingWord a b k).length = k
  | 0 => by simp
  | k + 1 => by simp [alternatingWord_succ, length_alternatingWord b a k]

/-- Shorter alternating words are sublists of longer ones with the same starting letters. -/
theorem alternatingWord_sublist_of_le {α : Type*} (a b : α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    alternatingWord a b k₁ <+ alternatingWord a b k₂ := by
  induction k₁ generalizing a b k₂ with
  | zero => exact List.nil_sublist _
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [alternatingWord_succ]
      exact List.Sublist.cons_cons a (ih b a (Nat.le_of_succ_le_succ h))

/-- Mapping a list preserves alternating words. -/
theorem map_alternatingWord {α β : Type*} (f : α → β) (a b : α) :
    ∀ k : ℕ, (alternatingWord a b k).map f = alternatingWord (f a) (f b) k
  | 0 => by simp
  | k + 1 => by simp [alternatingWord_succ, map_alternatingWord f b a k]

/-- Concatenating two copies of an alternating pair builds longer alternating words. -/
theorem alternatingWord_two_mul_succ {α : Type*} (a b : α) (k : ℕ) :
    alternatingWord a b (2 * (k + 1)) = a :: b :: alternatingWord a b (2 * k) := by
  have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [h, alternatingWord_succ, alternatingWord_succ]

/-- A list `w` avoids alternating subsequences of length `k` between distinct letters. -/
def AvoidsAlt {α : Type*} (k : ℕ) (w : List α) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (alternatingWord a b k <+ w)

theorem avoidsAlt_iff {α : Type*} {k : ℕ} {w : List α} :
    AvoidsAlt k w ↔ ∀ a b : α, a ≠ b → ¬ (alternatingWord a b k <+ w) := Iff.rfl

/-- `AvoidsAlt` is inherited by sublists. -/
theorem AvoidsAlt.of_sublist {α : Type*} {k : ℕ} {w₁ w₂ : List α}
    (hsub : w₁ <+ w₂) (h : AvoidsAlt k w₂) : AvoidsAlt k w₁ :=
  fun a b hab hlt ↦ h a b hab (hlt.trans hsub)

/-- `AvoidsAlt` is monotone in `k`. -/
theorem AvoidsAlt.mono {α : Type*} {k₁ k₂ : ℕ} {w : List α}
    (hle : k₁ ≤ k₂) (h : AvoidsAlt k₁ w) : AvoidsAlt k₂ w :=
  fun a b hab hlt ↦ h a b hab ((alternatingWord_sublist_of_le a b hle).trans hlt)

/-- An injective map preserves `AvoidsAlt k` for `2 ≤ k`. -/
theorem avoidsAlt_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {k : ℕ} (hk : 2 ≤ k) {w : List α} : AvoidsAlt k (w.map f) ↔ AvoidsAlt k w := by
  constructor
  · intro h a b hab hsub
    apply h (f a) (f b) (fun heq ↦ hab (hf heq))
    rw [← map_alternatingWord]
    exact hsub.map f
  · intro h x y hxy hsub
    obtain ⟨u, hu_sub, hu_map⟩ := List.sublist_map_iff.mp hsub
    have hpull : ∀ m (v : List α) (x' y' : β),
        v.map f = alternatingWord x' y' (m + 2) →
          ∃ a b : α, f a = x' ∧ f b = y' ∧ v = alternatingWord a b (m + 2) := by
      intro m
      induction m with
      | zero =>
        intro v x' y' hv
        rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · simp at hv
        · simp at hv
        · simp only [List.map_cons, List.map_nil, alternatingWord_succ, alternatingWord_zero,
            List.cons.injEq, and_true] at hv
          exact ⟨a, b, hv.1, hv.2, rfl⟩
        · simp at hv
      | succ m ih =>
        intro v x' y' hv
        rcases v with _ | ⟨a, t⟩
        · simp at hv
        · rw [List.map_cons, alternatingWord_succ] at hv
          obtain ⟨hfa, ht_map⟩ := List.cons.inj hv
          obtain ⟨b, a', hb, ha', ht⟩ := ih t y' x' ht_map
          have haa' : a = a' := hf (hfa.trans ha'.symm)
          subst haa'
          exact ⟨a, b, hfa, hb, by
            rw [show m + 1 + 2 = (m + 2) + 1 by omega, alternatingWord_succ, ht]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨a, b, hfa, hfb, rfl⟩ := hpull m u x y hu_map.symm
    exact h a b (fun hab ↦ hxy (hfa.symm.trans (congrArg f hab |>.trans hfb))) hu_sub

/-- A list `w` is an **order-`s` Davenport–Schinzel sequence** if no two consecutive elements are
equal and `w` avoids alternating subsequences of length `s + 2`. -/
def IsDSSequence {α : Type*} (s : ℕ) (w : List α) : Prop :=
  w.IsChain (· ≠ ·) ∧ AvoidsAlt (s + 2) w

theorem isDSSequence_iff {α : Type*} {s : ℕ} {w : List α} :
    IsDSSequence s w ↔ w.IsChain (· ≠ ·) ∧ AvoidsAlt (s + 2) w := Iff.rfl

theorem IsDSSequence.isChain {α : Type*} {s : ℕ} {w : List α} (h : IsDSSequence s w) :
    w.IsChain (· ≠ ·) := h.1

theorem IsDSSequence.avoidsAlt {α : Type*} {s : ℕ} {w : List α} (h : IsDSSequence s w) :
    AvoidsAlt (s + 2) w := h.2

/-- Deduplicate consecutive equal elements of a list. -/
def dedupAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then dedupAdj (b :: t) else a :: dedupAdj (b :: t)

/-- Count adjacent equal pairs in a list. -/
def adjEqCount {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 1 else 0) + adjEqCount (b :: t)

@[simp]
theorem dedupAdj_nil {α : Type*} [DecidableEq α] : dedupAdj ([] : List α) = [] := by
  rw [dedupAdj]

@[simp]
theorem dedupAdj_singleton {α : Type*} [DecidableEq α] (a : α) : dedupAdj [a] = [a] := by
  rw [dedupAdj]

/-- Recursive unfolding of `dedupAdj` on a list of length at least `2`. -/
theorem dedupAdj_cons_cons {α : Type*} [DecidableEq α] (a b : α) (t : List α) :
    dedupAdj (a :: b :: t) = if a = b then dedupAdj (b :: t) else a :: dedupAdj (b :: t) := by
  rw [dedupAdj]

/-- `dedupAdj w` is a sublist of `w`. -/
theorem dedupAdj_sublist {α : Type*} [DecidableEq α] : ∀ w : List α, dedupAdj w <+ w
  | [] => List.Sublist.slnil
  | [_] => List.Sublist.refl _
  | a :: b :: t => by
    unfold dedupAdj
    split_ifs
    · exact (dedupAdj_sublist (b :: t)).trans (List.sublist_cons_self a (b :: t))
    · exact List.Sublist.cons_cons a (dedupAdj_sublist (b :: t))

private theorem head?_dedupAdj {α : Type*} [DecidableEq α] :
    ∀ w : List α, (dedupAdj w).head? = w.head?
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    unfold dedupAdj
    split_ifs with h
    · rw [head?_dedupAdj (b :: t), head?_cons, head?_cons, h]
    · rfl

/-- `dedupAdj w` has no two adjacent equal elements. -/
theorem isChain_ne_dedupAdj {α : Type*} [DecidableEq α] :
    ∀ w : List α, (dedupAdj w).IsChain (· ≠ ·)
  | [] => by rw [dedupAdj_nil]; exact List.isChain_nil
  | [a] => by rw [dedupAdj_singleton]; exact List.isChain_singleton a
  | a :: b :: t => by
    unfold dedupAdj
    split_ifs with h
    · exact isChain_ne_dedupAdj (b :: t)
    · have htail := isChain_ne_dedupAdj (b :: t)
      have hhead : (dedupAdj (b :: t)).head? = some b := head?_dedupAdj (b :: t)
      cases hdt : dedupAdj (b :: t) with
      | nil => rw [hdt] at hhead; simp at hhead
      | cons c cs =>
        rw [hdt] at hhead htail
        simp only [head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact List.isChain_cons.mpr ⟨by simp [h], htail⟩

/-- Length identity `w.length = (dedupAdj w).length + adjEqCount w`. -/
theorem length_eq_dedupAdj_add_adjEqCount {α : Type*} [DecidableEq α] :
    ∀ w : List α, w.length = (dedupAdj w).length + adjEqCount w
  | [] => by simp [dedupAdj, adjEqCount]
  | [_] => by simp [dedupAdj, adjEqCount]
  | a :: b :: t => by
    unfold dedupAdj adjEqCount
    have ih := length_eq_dedupAdj_add_adjEqCount (b :: t)
    split_ifs <;> simp only [length_cons] at ih ⊢ <;> omega

private theorem adjEqCount_append_le {α : Type*} [DecidableEq α] :
    ∀ u v : List α, adjEqCount (u ++ v) ≤ adjEqCount u + 1 + adjEqCount v
  | [], v => by simp [adjEqCount]
  | [x], [] => by simp [adjEqCount]
  | [x], y :: t => by
    simp only [cons_append, nil_append, adjEqCount]
    split_ifs <;> omega
  | x :: y :: t, v => by
    simp only [cons_append, adjEqCount]
    have ih := adjEqCount_append_le (y :: t) v
    simp only [cons_append] at ih
    split_ifs <;> omega

private theorem adjEqCount_eq_zero_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {b : List α}, b.Nodup → adjEqCount b = 0
  | [], _ => by simp [adjEqCount]
  | [_], _ => by simp [adjEqCount]
  | a :: b :: t, hnd => by
    have hne : a ≠ b := by
      rw [List.nodup_cons] at hnd
      intro hab
      exact hnd.1 (hab ▸ mem_cons_self)
    have htail : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    simp [adjEqCount, hne, adjEqCount_eq_zero_of_nodup htail]

/-- Flattening `m` duplicate-free blocks has at most `m` adjacent equal pairs. -/
theorem adjEqCount_flatten_le {α : Type*} [DecidableEq α] :
    ∀ (B : List (List α)), (∀ b ∈ B, b.Nodup) → adjEqCount B.flatten ≤ B.length
  | [], _ => by simp [adjEqCount]
  | b :: Bs, hnd => by
    rw [flatten_cons, length_cons]
    have hb : adjEqCount b = 0 := adjEqCount_eq_zero_of_nodup (hnd b mem_cons_self)
    have hBs : adjEqCount Bs.flatten ≤ Bs.length :=
      adjEqCount_flatten_le Bs (fun x hx ↦ hnd x (mem_cons_of_mem b hx))
    have hle := adjEqCount_append_le b Bs.flatten
    omega

/-- Any `AvoidsAlt (s + 2)` word yields a `DS(s)` sequence upon adjacent deduplication. -/
theorem isDSSequence_dedupAdj {α : Type*} [DecidableEq α] {s : ℕ} {w : List α}
    (h : AvoidsAlt (s + 2) w) : IsDSSequence s (dedupAdj w) :=
  ⟨isChain_ne_dedupAdj w, h.of_sublist (dedupAdj_sublist w)⟩

/-- Appending one element increases `(dedupAdj u).length` iff the last element differs. -/
theorem length_dedupAdj_append_singleton {α : Type*} [DecidableEq α] :
    ∀ (u : List α) (a : α),
      (dedupAdj (u ++ [a])).length =
        (dedupAdj u).length + if u.getLast? = some a then 0 else 1
  | [], a => by simp [dedupAdj]
  | [x], a => by
    change (dedupAdj (x :: a :: [])).length = (dedupAdj [x]).length +
      if [x].getLast? = some a then 0 else 1
    simp only [dedupAdj, getLast?_singleton]
    split_ifs with h <;> simp [h]
  | x :: y :: t, a => by
    have ih := length_dedupAdj_append_singleton (y :: t) a
    have hlast : (x :: y :: t).getLast? = (y :: t).getLast? := by
      simp [getLast?_cons_cons]
    rw [hlast]
    change (dedupAdj (x :: y :: (t ++ [a]))).length = (dedupAdj (x :: y :: t)).length +
      if (y :: t).getLast? = some a then 0 else 1
    conv_lhs => rw [dedupAdj]
    conv_rhs => rw [dedupAdj]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      exact ih
    · simp only [hxy, ↓reduceIte, length_cons]
      have : (dedupAdj (y :: (t ++ [a]))).length =
          (dedupAdj (y :: t)).length + if (y :: t).getLast? = some a then 0 else 1 := ih
      omega

end DSDefs

/-! ### Universal quadratic bound and `dsMax` ($\lambda_s(n)$) -/

section UniversalBound

private theorem sublist_alternatingWord_of_pairs {α : Type*} (a b : α) (hab : a ≠ b)
    (w : List α) :
    ∀ (idxs : List ℕ),
      idxs.Pairwise (· < ·) →
      (∀ i ∈ idxs, ∃ hi : i + 1 < w.length, w[i]'(by omega) = a ∧ w[i + 1]'hi = b) →
      alternatingWord a b (2 * idxs.length) <+ w := by
  intro idxs hpw hgood
  suffices ∀ (start : ℕ) (L : List ℕ),
      L.Pairwise (· < ·) →
      (∀ i ∈ L, start ≤ i ∧ ∃ hi : i + 1 < w.length, w[i]'(by omega) = a ∧ w[i + 1]'hi = b) →
      alternatingWord a b (2 * L.length) <+ w.drop start by
    simpa using this 0 idxs hpw (fun i hi ↦ ⟨Nat.zero_le i, hgood i hi⟩)
  intro start L
  induction L generalizing start with
  | nil =>
    intro _ _
    simp
  | cons i rest ih =>
    intro hpw hgood
    obtain ⟨hstart, hi_lt, hwi, hwi1⟩ := hgood i mem_cons_self
    have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hrest_gt : ∀ j ∈ rest, i + 2 ≤ j := by
      intro j hj
      have hij : i < j := (List.pairwise_cons.mp hpw).1 j hj
      obtain ⟨_, hj_lt, hwj, _⟩ := hgood j (mem_cons_of_mem i hj)
      by_contra hlt
      have hjeq : j = i + 1 := by omega
      subst hjeq
      exact hab (hwj.symm.trans hwi1)
    have htail : alternatingWord a b (2 * rest.length) <+ w.drop (i + 2) :=
      ih (i + 2) hrest_pw (fun j hj ↦ ⟨hrest_gt j hj, (hgood j (mem_cons_of_mem i hj)).2⟩)
    have hdrop1 : w.drop i = a :: b :: w.drop (i + 2) := by
      have h1 : w.drop i = w[i]'(by omega) :: w.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have h2 : w.drop (i + 1) = w[i + 1]'hi_lt :: w.drop (i + 2) :=
        List.drop_eq_getElem_cons hi_lt
      rw [h1, h2, hwi, hwi1]
    have hdrop_sub : w.drop i <+ w.drop start := by
      have hsplit : w.drop start = (w.drop start).take (i - start) ++ w.drop i := by
        have hdd : (w.drop start).drop (i - start) = w.drop i := by
          rw [List.drop_drop, Nat.add_sub_cancel' hstart]
        rw [← hdd, List.take_append_drop]
      rw [hsplit]
      exact List.sublist_append_right _ _
    rw [length_cons, alternatingWord_two_mul_succ]
    refine (List.Sublist.cons_cons a (List.Sublist.cons_cons b htail)).trans ?_
    rw [← hdrop1]
    exact hdrop_sub

private theorem isChain_ne_getElem {α : Type*} {w : List α} (h : w.IsChain (· ≠ ·))
    {i : ℕ} (hi : i + 1 < w.length) : w[i]'(by omega) ≠ w[i + 1]'hi := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact (List.isChain_cons.mp h).1 b rfl
      | succ i' => exact ih (List.isChain_cons.mp h).2 (by simp at hi ⊢; omega)

/-- Universal quadratic upper bound: every `DS(s)` sequence over a finite type `α` has length at
most `(s + 1) * (Fintype.card α) ^ 2 + 1`. -/
theorem length_le_of_isDSSequence {α : Type*} [Fintype α] {s : ℕ}
    {w : List α} (h : IsDSSequence s w) :
    w.length ≤ (s + 1) * (Fintype.card α) ^ 2 + 1 := by
  classical
  by_cases hw : w.length ≤ 1
  · omega
  let m := w.length - 1
  let f : Fin m → α × α := fun idx ↦
    (w[idx.1]'(by omega), w[idx.1 + 1]'(by omega))
  have hfiber : ∀ p : α × α, (Finset.univ.filter fun idx : Fin m ↦ f idx = p).card ≤ s + 1 := by
    intro ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      have hempty : (Finset.univ.filter fun idx : Fin m ↦ f idx = (a, a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro idx hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.mk.injEq] at hmem
        exact isChain_ne_getElem h.1 (by omega : idx.1 + 1 < w.length) (hmem.1.trans hmem.2.symm)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · set S := Finset.univ.filter fun idx : Fin m ↦ f idx = (a, b)
      let idxs : List ℕ := (S.image Fin.val).sort (· ≤ ·)
      have hlen : idxs.length = S.card := by
        rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
      have hpw : idxs.Pairwise (· < ·) := by
        have hnd := Finset.sort_nodup (S.image Fin.val) (· ≤ ·)
        have hle := Finset.pairwise_sort (S.image Fin.val) (· ≤ ·)
        have haux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
          intro l
          induction l with
          | nil => intro _ _; exact List.Pairwise.nil
          | cons x t ih =>
            intro h1 h2
            rw [List.pairwise_cons] at h1 ⊢
            rw [List.nodup_cons] at h2
            exact ⟨fun y hy ↦ lt_of_le_of_ne (h1.1 y hy) (fun hxy ↦ h2.1 (hxy ▸ hy)),
              ih h1.2 h2.2⟩
        exact haux idxs hle hnd
      have hgood :
          ∀ i ∈ idxs, ∃ hi : i + 1 < w.length, w[i]'(by omega) = a ∧ w[i + 1]'hi = b := by
        intro i hi
        have himem : i ∈ S.image Fin.val := (Finset.mem_sort (· ≤ ·)).mp hi
        obtain ⟨idx, hidxS, rfl⟩ := Finset.mem_image.mp himem
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.mk.injEq] at hidxS
        exact ⟨by omega, hidxS.1, hidxS.2⟩
      have hsub := sublist_alternatingWord_of_pairs a b hab w idxs hpw hgood
      by_contra hgt
      have hle : s + 2 ≤ 2 * idxs.length := by omega
      exact h.2 a b hab ((alternatingWord_sublist_of_le a b hle).trans hsub)
  have hsum : m = ∑ p : α × α, (Finset.univ.filter fun idx : Fin m ↦ f idx = p).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Finset.univ : Finset (α × α))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_fin] using h
  have hbound : m ≤ ∑ _p : α × α, (s + 1) := by
    rw [hsum]
    exact Finset.sum_le_sum fun p _ ↦ hfiber p
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.nsmul_eq_mul] at hbound
  have hsq : Fintype.card α * Fintype.card α = (Fintype.card α) ^ 2 := (sq _).symm
  rw [hsq, Nat.mul_comm] at hbound
  omega

/-- Length bound for a `DS(s)` word whose entries all belong to a finite set `A`. -/
theorem length_le_of_isDSSequence_subset {α : Type*} {s : ℕ}
    {w : List α} {A : Finset α} (h : IsDSSequence s w) (hsub : ∀ x ∈ w, x ∈ A) :
    w.length ≤ (s + 1) * A.card ^ 2 + 1 := by
  let w' : List A := w.pmap (fun x hx ↦ ⟨x, hx⟩) hsub
  have hw'_map : w'.map Subtype.val = w := by
    dsimp [w']
    rw [List.map_pmap]
    simp
  have hw'_len : w'.length = w.length := by simp [w']
  have hds' : IsDSSequence s w' := by
    refine ⟨?_, (avoidsAlt_map_iff Subtype.val_injective (by omega)).mp (hw'_map.symm ▸ h.2)⟩
    have hc : (w'.map Subtype.val).IsChain (· ≠ ·) := hw'_map.symm ▸ h.1
    rw [List.isChain_map] at hc
    exact hc.imp fun {x y} hne hxy ↦ hne (congrArg Subtype.val hxy)
  have hle := length_le_of_isDSSequence hds'
  rwa [hw'_len, Fintype.card_coe] at hle

/-- The maximum length $\lambda_s(n)$ of an $(n, s)$ Davenport–Schinzel sequence. -/
noncomputable def dsMax (s n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ w : List (Fin n), IsDSSequence s w ∧ w.length = k}

private theorem bddAbove_dsLengths (s n : ℕ) :
    BddAbove {k : ℕ | ∃ w : List (Fin n), IsDSSequence s w ∧ w.length = k} :=
  ⟨(s + 1) * n ^ 2 + 1, by
    rintro k ⟨w, hw, rfl⟩
    simpa [Fintype.card_fin] using length_le_of_isDSSequence hw⟩

private theorem nonempty_dsLengths (s n : ℕ) :
    {k : ℕ | ∃ w : List (Fin n), IsDSSequence s w ∧ w.length = k}.Nonempty :=
  ⟨0, [], ⟨List.isChain_nil, fun a b _ hsub ↦ by
    have hlen := hsub.length_le
    simp at hlen⟩, rfl⟩

/-- Every `DS(s)` sequence over `Fin n` has length at most `dsMax s n`. -/
theorem length_le_dsMax {s n : ℕ} {w : List (Fin n)} (h : IsDSSequence s w) :
    w.length ≤ dsMax s n :=
  le_csSup (bddAbove_dsLengths s n) ⟨w, h, rfl⟩

/-- Every `DS(s)` sequence over an alphabet of cardinality at most `n` has length at most
`dsMax s n`. -/
theorem length_le_dsMax_of_card_le {α : Type*} {s n : ℕ}
    {w : List α} {A : Finset α} (h : IsDSSequence s w) (hsub : ∀ x ∈ w, x ∈ A)
    (hcard : A.card ≤ n) : w.length ≤ dsMax s n := by
  let e : A ≃ Fin A.card := (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))
  let f : A → Fin n := fun x ↦ Fin.castLE hcard (e x)
  have hf : Function.Injective f := (Fin.castLE_injective hcard).comp e.injective
  let wA : List A := w.pmap (fun x hx ↦ ⟨x, hx⟩) hsub
  have hwA_map : wA.map Subtype.val = w := by
    dsimp [wA]
    rw [List.map_pmap]
    simp
  have hwA_ds : IsDSSequence s wA := by
    refine ⟨?_, (avoidsAlt_map_iff Subtype.val_injective (by omega)).mp (hwA_map.symm ▸ h.2)⟩
    have hc : (wA.map Subtype.val).IsChain (· ≠ ·) := hwA_map.symm ▸ h.1
    rw [List.isChain_map] at hc
    exact hc.imp fun {x y} hne hxy ↦ hne (congrArg Subtype.val hxy)
  let wF : List (Fin n) := wA.map f
  have hwF_ds : IsDSSequence s wF := by
    refine ⟨?_, (avoidsAlt_map_iff hf (by omega)).mpr hwA_ds.2⟩
    rw [List.isChain_map]
    exact hwA_ds.1.imp fun {x y} hne hxy ↦ hne (hf hxy)
  have hle := length_le_dsMax hwF_ds
  simpa [wF, wA] using hle

/-- Attainment of `dsMax s n`: there exists a `DS(s)` word over `Fin n` of length `dsMax s n`. -/
theorem exists_dsMax_witness (s n : ℕ) :
    ∃ w : List (Fin n), IsDSSequence s w ∧ w.length = dsMax s n :=
  Nat.sSup_mem (nonempty_dsLengths s n) (bddAbove_dsLengths s n)

/-- For `s ≥ 1`, `n ≤ dsMax s n`. -/
theorem le_dsMax_of_one_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : n ≤ dsMax s n := by
  let w : List (Fin n) := List.finRange n
  have hnd : w.Nodup := List.nodup_finRange n
  have hds : IsDSSequence s w := by
    refine ⟨hnd.isChain, fun a b hab hsub ↦ ?_⟩
    have h3 : alternatingWord a b 3 <+ w :=
      (alternatingWord_sublist_of_le a b (by omega)).trans hsub
    have hnd3 : (alternatingWord a b 3).Nodup := hnd.sublist h3
    simp [alternatingWord] at hnd3
  have hle := length_le_dsMax hds
  simpa [w] using hle

/-- `dsMax` is monotone in `s`. -/
theorem dsMax_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (n : ℕ) : dsMax s₁ n ≤ dsMax s₂ n := by
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness s₁ n
  rw [← hlen]
  exact length_le_dsMax ⟨hw.1, hw.2.mono (by omega)⟩

/-- `dsMax` is monotone in `n`. -/
theorem dsMax_mono_right (s : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : dsMax s n₁ ≤ dsMax s n₂ := by
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness s n₁
  let w' := w.map (Fin.castLE hn)
  have hw' : IsDSSequence s w' := by
    refine ⟨?_, (avoidsAlt_map_iff (Fin.castLE_injective hn) (by omega)).mpr hw.2⟩
    rw [List.isChain_map]
    exact hw.1.imp fun {x y} hne hxy ↦ hne (Fin.castLE_injective hn hxy)
  have hle := length_le_dsMax hw'
  simpa [w', hlen] using hle

/-- Superadditivity of `dsMax s` for `1 ≤ s`: `dsMax s m + dsMax s n ≤ dsMax s (m + n)`. -/
theorem dsMax_add_le {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    dsMax s m + dsMax s n ≤ dsMax s (m + n) := by
  obtain ⟨w₁, hw₁, hlen₁⟩ := exists_dsMax_witness s m
  obtain ⟨w₂, hw₂, hlen₂⟩ := exists_dsMax_witness s n
  let u₁ := w₁.map (Fin.castAdd n)
  let u₂ := w₂.map (Fin.natAdd m)
  have hdisj : ∀ x ∈ u₁, ∀ y ∈ u₂, x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have hval := congrArg Fin.val hxy
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hu₁ : IsDSSequence s u₁ := by
    refine ⟨?_, (avoidsAlt_map_iff (Fin.castAdd_injective m n) (by omega)).mpr hw₁.2⟩
    rw [List.isChain_map]
    exact hw₁.1.imp fun {x y} hne hxy ↦ hne (Fin.castAdd_injective m n hxy)
  have hu₂ : IsDSSequence s u₂ := by
    refine ⟨?_, (avoidsAlt_map_iff (Fin.natAdd_injective n m) (by omega)).mpr hw₂.2⟩
    rw [List.isChain_map]
    exact hw₂.1.imp fun {x y} hne hxy ↦ hne (Fin.natAdd_injective n m hxy)
  have hcat_ds : IsDSSequence s (u₁ ++ u₂) := by
    refine ⟨List.isChain_append.mpr ⟨hu₁.1, hu₂.1, fun x hx y hy ↦
      hdisj x (List.mem_of_getLast? hx) y (List.mem_of_head? hy)⟩, fun a b hab hsub ↦ ?_⟩
    obtain ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩ := List.sublist_append_iff.mp hsub
    have hmem_alt : ∀ (k : ℕ) (a' b' : Fin (m + n)),
        ∀ x ∈ alternatingWord a' b' k, x = a' ∨ x = b' := by
      intro k
      induction k with
      | zero => intro _ _ x hx; simp at hx
      | succ k ih =>
        intro a' b' x hx
        rw [alternatingWord_succ, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact (ih b' a' x hx).symm
    by_cases h1 : l₁ = []
    · subst h1
      simp only [nil_append] at hl_eq
      exact hu₂.2 a b hab (hl_eq ▸ hl₂)
    · by_cases h2 : l₂ = []
      · subst h2
        simp only [append_nil] at hl_eq
        exact hu₁.2 a b hab (hl_eq ▸ hl₁)
      · have hlen_sum : l₁.length + l₂.length = s + 2 := by
          have := congrArg List.length hl_eq
          simp only [length_append, length_alternatingWord] at this
          exact this.symm
        have hl1_pos : 1 ≤ l₁.length := List.length_pos_of_ne_nil h1
        have hl2_pos : 1 ≤ l₂.length := List.length_pos_of_ne_nil h2
        rcases (by omega : 2 ≤ l₁.length ∨ 2 ≤ l₂.length) with hge | hge
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l₂ h2
          have hx_ab : x = a ∨ x = b :=
            hmem_alt (s + 2) a b x (hl_eq ▸ mem_append_right l₁ hx)
          have h0 : l₁[0]'(by omega) = a := by
            have := congrArg (fun L ↦ L[0]?) hl_eq
            have hs0 : (alternatingWord a b (s + 2))[0]? = some a := by
              rw [show s + 2 = (s + 1) + 1 from rfl, alternatingWord_succ]; rfl
            rw [hs0, List.getElem?_append_left (by omega)] at this
            simp only [getElem?_eq_getElem (by omega : 0 < l₁.length), Option.some.injEq] at this
            exact this.symm
          have h1' : l₁[1]'(by omega) = b := by
            have := congrArg (fun L ↦ L[1]?) hl_eq
            have hs1 : (alternatingWord a b (s + 2))[1]? = some b := by
              rw [show s + 2 = s + 1 + 1 from rfl, alternatingWord_succ, alternatingWord_succ]; rfl
            rw [hs1, List.getElem?_append_left (by omega)] at this
            simp only [getElem?_eq_getElem (by omega : 1 < l₁.length), Option.some.injEq] at this
            exact this.symm
          have ha1 : a ∈ u₁ := hl₁.subset (h0 ▸ getElem_mem (by omega))
          have hb1 : b ∈ u₁ := hl₁.subset (h1' ▸ getElem_mem (by omega))
          have hx2 : x ∈ u₂ := hl₂.subset hx
          rcases hx_ab with rfl | rfl
          · exact hdisj x ha1 x hx2 rfl
          · exact hdisj x hb1 x hx2 rfl
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l₁ h1
          have hx_ab : x = a ∨ x = b :=
            hmem_alt (s + 2) a b x (hl_eq ▸ mem_append_left l₂ hx)
          have hadj : ∀ k (c d : Fin (m + n)) (i : ℕ) (hi : i + 1 < k),
              ((alternatingWord c d k)[i]'(by rw [length_alternatingWord]; omega) = c ∧
                (alternatingWord c d k)[i + 1]'(by rw [length_alternatingWord]; omega) = d) ∨
              ((alternatingWord c d k)[i]'(by rw [length_alternatingWord]; omega) = d ∧
                (alternatingWord c d k)[i + 1]'(by rw [length_alternatingWord]; omega) = c) := by
            intro k
            induction k with
            | zero => intro _ _ _ hi; omega
            | succ k ih =>
              intro c d i hi
              cases i with
              | zero =>
                cases k with
                | zero => omega
                | succ k' => left; simp [alternatingWord_succ]
              | succ i' =>
                have h := ih d c i' (by omega)
                simpa [alternatingWord_succ] using h.symm
          have hi : l₁.length + 1 < s + 2 := by omega
          have hpair := hadj (s + 2) a b l₁.length hi
          have heq0 : (alternatingWord a b (s + 2))[l₁.length]'(by
                rw [length_alternatingWord]; omega) = l₂[0]'(by omega) := by
            have hget : (l₁ ++ l₂)[l₁.length]'(by rw [List.length_append]; omega) =
                l₂[l₁.length - l₁.length]'(by omega) :=
              List.getElem_append_right (le_refl _)
            simp only [Nat.sub_self] at hget
            exact (List.getElem_of_eq hl_eq _).trans hget
          have heq1 : (alternatingWord a b (s + 2))[l₁.length + 1]'(by
                rw [length_alternatingWord]; omega) = l₂[1]'(by omega) := by
            have hget : (l₁ ++ l₂)[l₁.length + 1]'(by rw [List.length_append]; omega) =
                l₂[l₁.length + 1 - l₁.length]'(by omega) :=
              List.getElem_append_right (by omega)
            have hsub1 : l₁.length + 1 - l₁.length = 1 := by omega
            simp only [hsub1] at hget
            exact (List.getElem_of_eq hl_eq _).trans hget
          rw [heq0, heq1] at hpair
          have h0m : l₂[0]'(by omega) ∈ u₂ := hl₂.subset (getElem_mem (by omega))
          have h1m : l₂[1]'(by omega) ∈ u₂ := hl₂.subset (getElem_mem (by omega))
          have ha2 : a ∈ u₂ := hpair.elim (fun h ↦ h.1 ▸ h0m) (fun h ↦ h.2 ▸ h1m)
          have hb2 : b ∈ u₂ := hpair.elim (fun h ↦ h.2 ▸ h1m) (fun h ↦ h.1 ▸ h0m)
          have hx1 : x ∈ u₁ := hl₁.subset hx
          rcases hx_ab with rfl | rfl
          · exact hdisj x hx1 x ha2 rfl
          · exact hdisj x hx1 x hb2 rfl
  have hle := length_le_dsMax hcat_ds
  simpa [u₁, u₂, hlen₁, hlen₂] using hle

end UniversalBound

/-! ### Linear bounds for $s = 1, 2$ and block-partition base lemmas -/

section LinearBounds

/-- Any `aba`-free list of `m` duplicate-free blocks over `A` has flattened length at most
`A.card + m`. -/
theorem length_flatten_le_of_avoidsAlt_three {α : Type*}
    (B : List (List α)) (A : Finset α)
    (hnd : ∀ b ∈ B, b.Nodup)
    (hsub : ∀ x ∈ B.flatten, x ∈ A)
    (halt : AvoidsAlt 3 B.flatten) :
    B.flatten.length ≤ A.card + B.length := by
  classical
  have haux : ∀ (L : List (List α)) (S : Finset α),
      (∀ b ∈ L, b.Nodup) →
      (∀ x ∈ L.flatten, x ∈ S) →
      AvoidsAlt 3 L.flatten →
      L.flatten.length ≤ S.card + L.length := by
    intro L
    induction L with
    | nil =>
      intro S _ _ _
      simp
    | cons b Bs ih =>
      intro S hndL hsubL haltL
      rw [flatten_cons, length_append, length_cons]
      have hb_nd : b.Nodup := hndL b mem_cons_self
      have hBs_nd : ∀ c ∈ Bs, c.Nodup := fun c hc ↦ hndL c (mem_cons_of_mem b hc)
      have hBs_alt : AvoidsAlt 3 Bs.flatten :=
        haltL.of_sublist (List.sublist_append_right b Bs.flatten)
      cases hb_eq : b.reverse with
      | nil =>
        have hb_nil : b = [] := List.reverse_eq_nil_iff.mp hb_eq
        subst hb_nil
        have hrec := ih S hBs_nd (fun x hx ↦ hsubL x (by simp [hx])) hBs_alt
        simp only [length_nil, zero_add]
        omega
      | cons last revInit =>
        let init := revInit.reverse
        have hb_split : b = init ++ [last] := by
          have := congrArg List.reverse hb_eq
          simpa [init] using this
        have hinit_nd : init.Nodup := by
          rw [hb_split] at hb_nd
          exact (List.nodup_append.mp hb_nd).1
        have hinit_not_last : last ∉ init := by
          rw [hb_split] at hb_nd
          intro hmem
          exact (List.nodup_append.mp hb_nd).2.2 last hmem last mem_cons_self rfl
        have hinit_disj_Bs : ∀ x ∈ init, x ∉ Bs.flatten := by
          intro x hx hBs
          have hne : x ≠ last := fun h ↦ hinit_not_last (h ▸ hx)
          have hxl : [x, last] <+ b := by
            rw [hb_split]
            exact (List.singleton_sublist.mpr hx).append (List.Sublist.refl [last])
          have h3 : alternatingWord x last 3 <+ b ++ Bs.flatten := by
            have heq : alternatingWord x last 3 = [x, last] ++ [x] := by
              simp [alternatingWord_succ, alternatingWord_zero]
            rw [heq]
            exact hxl.append (List.singleton_sublist.mpr hBs)
          exact haltL x last hne h3
        let S' := S \ init.toFinset
        have hinit_sub_S : init.toFinset ⊆ S := by
          intro x hx
          exact hsubL x (mem_append_left _ (hb_split ▸ mem_append_left _ (List.mem_toFinset.mp hx)))
        have hBs_sub_S' : ∀ x ∈ Bs.flatten, x ∈ S' := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hsubL x (mem_append_right _ hx),
            fun hmem ↦ hinit_disj_Bs x (List.mem_toFinset.mp hmem) hx⟩
        have hrec := ih S' hBs_nd hBs_sub_S' hBs_alt
        have hcard_S' : S'.card + init.toFinset.card = S.card :=
          Finset.card_sdiff_add_card_eq_card hinit_sub_S
        have hinit_card : init.toFinset.card = init.length := List.toFinset_card_of_nodup hinit_nd
        have hb_len : b.length = init.length + 1 := by rw [hb_split, length_append]; simp
        omega
  exact haux B A hnd hsub halt

/-- Exact value $\lambda_1(n) = n$. -/
theorem dsMax_one (n : ℕ) : dsMax 1 n = n := by
  refine le_antisymm ?_ (le_dsMax_of_one_le (le_refl 1) n)
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness 1 n
  rw [← hlen]
  have hnd : w.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hget
    by_contra hne
    have hval_ne : i ≠ j := fun h ↦ hne (Fin.ext h)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi hget.symm (Ne.symm hne) (Ne.symm hval_ne) (by omega)
    have hlt1 : i + 1 < j := by
      by_contra hge
      have hjeq : j = i + 1 := by omega
      subst hjeq
      exact isChain_ne_getElem hw.1 hj hget
    have hab : w[i]'hi ≠ w[i + 1]'(by omega) := isChain_ne_getElem hw.1 (by omega)
    have hsub3 : [w[i]'hi, w[i + 1]'(by omega), w[j]'hj] <+ w := by
      have hsplit : w = w.take (i + 1) ++ (w.drop (i + 1)).take (j - (i + 1)) ++ w.drop j := by
        have hs : (w.drop (i + 1)).take (j - (i + 1)) ++ w.drop j = w.drop (i + 1) := by
          have hd : w.drop j = (w.drop (i + 1)).drop (j - (i + 1)) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hd, List.take_append_drop]
        rw [List.append_assoc, hs, List.take_append_drop]
      have h1 : [w[i]'hi] <+ w.take (i + 1) :=
        List.singleton_sublist.mpr (by
          have : (w.take (i + 1))[i]'(by simp; omega) = w[i]'hi := List.getElem_take
          rw [← this]; exact List.getElem_mem _)
      have h2 : [w[i + 1]'(by omega)] <+ (w.drop (i + 1)).take (j - (i + 1)) :=
        List.singleton_sublist.mpr (by
          have : ((w.drop (i + 1)).take (j - (i + 1)))[0]'(by simp; omega) =
              w[i + 1]'(by omega) := by simp
          rw [← this]; exact List.getElem_mem _)
      have h3 : [w[j]'hj] <+ w.drop j :=
        List.singleton_sublist.mpr (by
          have : (w.drop j)[0]'(by simp; omega) = w[j]'hj := by simp
          rw [← this]; exact List.getElem_mem _)
      have hres := (h1.append h2).append h3
      rwa [← hsplit] at hres
    dsimp only at hget
    rw [← hget] at hsub3
    exact hw.2 (w[i]'hi) (w[i + 1]'(by omega)) hab (by
      simpa [alternatingWord_succ, alternatingWord_zero] using hsub3)
  have hle : w.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hle
  exact hle

/-- Every `DS(2)` word over a finite alphabet `A` has length at most `2 * A.card`. -/
theorem length_le_two_mul_of_isDSSequence_two {α : Type*} :
    ∀ (k : ℕ) (w : List α) (A : Finset α),
      A.card ≤ k → IsDSSequence 2 w → (∀ x ∈ w, x ∈ A) → w.length ≤ 2 * k
  | 0, w, A, hk, _, hsub => by
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    cases w with
    | nil => simp
    | cons a _ => exact absurd (hsub a mem_cons_self) (by simp [hA])
  | k + 1, w, A, hk, hds, hsub => by
    classical
    by_cases hnd : w.Nodup
    · have hle : w.length ≤ A.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx ↦ hsub x (List.mem_toFinset.mp hx)
      omega
    · have hex_pair : ∃ d : ℕ, ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
          i < j ∧ w[i]'hi = w[j]'hj ∧ j - i = d := by
        by_contra hno
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hij | hji
        · exact hno ⟨j - i, i, j, hi, hj, hij, heq, rfl⟩
        · exact hno ⟨i - j, j, i, hj, hi, hji, heq.symm, rfl⟩
      let d₀ := Nat.find hex_pair
      obtain ⟨i, j, hi, hj, hij, hwij, hd₀⟩ := Nat.find_spec hex_pair
      have hmin : ∀ i' j' (hi' : i' < w.length) (hj' : j' < w.length),
          i' < j' → w[i']'hi' = w[j']'hj' → d₀ ≤ j' - i' := by
        intro i' j' hi' hj' hij' heq'
        exact Nat.find_min' hex_pair ⟨i', j', hi', hj', hij', heq', rfl⟩
      have hlt1 : i + 1 < j := by
        by_contra hge
        have hjeq : j = i + 1 := by omega
        subst hjeq
        exact isChain_ne_getElem hds.1 hj hwij
      let a := w[i]'hi
      let b := w[i + 1]'(by omega)
      have hab : a ≠ b := isChain_ne_getElem hds.1 (by omega)
      have hsub4 : ∀ p₁ p₂ p₃ p₄ (h1 : p₁ < w.length) (h2 : p₂ < w.length)
          (h3 : p₃ < w.length) (h4 : p₄ < w.length),
          p₁ < p₂ → p₂ < p₃ → p₃ < p₄ →
          [w[p₁]'h1, w[p₂]'h2, w[p₃]'h3, w[p₄]'h4] <+ w := by
        intro p₁ p₂ p₃ p₄ h1 h2 h3 h4 h12 h23 h34
        have hsplit : w = w.take (p₁ + 1) ++ ((w.drop (p₁ + 1)).take (p₂ - p₁) ++
            ((w.drop (p₂ + 1)).take (p₃ - p₂) ++ w.drop (p₃ + 1))) := by
          have hs3 : (w.drop (p₂ + 1)).take (p₃ - p₂) ++ w.drop (p₃ + 1) = w.drop (p₂ + 1) := by
            have hdrop : w.drop (p₃ + 1) = (w.drop (p₂ + 1)).drop (p₃ - p₂) := by
              rw [List.drop_drop]; congr 1; omega
            rw [hdrop, List.take_append_drop]
          have hs2 : (w.drop (p₁ + 1)).take (p₂ - p₁) ++ w.drop (p₂ + 1) = w.drop (p₁ + 1) := by
            have hdrop : w.drop (p₂ + 1) = (w.drop (p₁ + 1)).drop (p₂ - p₁) := by
              rw [List.drop_drop]; congr 1; omega
            rw [hdrop, List.take_append_drop]
          rw [hs3, hs2, List.take_append_drop]
        have hm1 : [w[p₁]'h1] <+ w.take (p₁ + 1) := List.singleton_sublist.mpr (by
          have : (w.take (p₁ + 1))[p₁]'(by simp; omega) = w[p₁]'h1 := List.getElem_take
          rw [← this]; exact List.getElem_mem _)
        have hm2 : [w[p₂]'h2] <+ (w.drop (p₁ + 1)).take (p₂ - p₁) := List.singleton_sublist.mpr (by
          have : ((w.drop (p₁ + 1)).take (p₂ - p₁))[p₂ - (p₁ + 1)]'(by simp; omega) =
              w[p₂]'h2 := by
            simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [← this]; exact List.getElem_mem _)
        have hm3 : [w[p₃]'h3] <+ (w.drop (p₂ + 1)).take (p₃ - p₂) := List.singleton_sublist.mpr (by
          have : ((w.drop (p₂ + 1)).take (p₃ - p₂))[p₃ - (p₂ + 1)]'(by simp; omega) =
              w[p₃]'h3 := by
            simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [← this]; exact List.getElem_mem _)
        have hm4 : [w[p₄]'h4] <+ w.drop (p₃ + 1) := List.singleton_sublist.mpr (by
          have : (w.drop (p₃ + 1))[p₄ - (p₃ + 1)]'(by simp; omega) = w[p₄]'h4 := by
            simp only [List.getElem_drop]; congr 1; omega
          rw [← this]; exact List.getElem_mem _)
        have hres := hm1.append (hm2.append (hm3.append hm4))
        rwa [← hsplit] at hres
      have hb_uniq : ∀ r (hr : r < w.length), w[r]'hr = b → r = i + 1 := by
        intro r hr hwr
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hri | rfl
          · have h4 := hsub4 r i (i + 1) j hr hi (by omega) hj hri (Nat.lt_succ_self i) hlt1
            rw [hwr, ← hwij] at h4
            exact hds.2 b a hab.symm
              (by simpa [alternatingWord_succ, alternatingWord_zero] using h4)
          · exact hab hwr
        · rcases lt_or_ge r j with hrj | hjr
          · have hle := hmin (i + 1) r (by omega) hr hgt hwr.symm
            omega
          · rcases eq_or_lt_of_le hjr with rfl | hjr'
            · exact hab (hwij.trans hwr)
            · have h4 := hsub4 i (i + 1) j r hi (by omega) hj hr (Nat.lt_succ_self i) hlt1 hjr'
              rw [hwr, ← hwij] at h4
              exact hds.2 a b hab (by simpa [alternatingWord_succ, alternatingWord_zero] using h4)
      let u := w.take (i + 1)
      let v := w.drop (i + 2)
      have hw_eq : w = u ++ b :: v := by
        have hdrop : w.drop (i + 1) = b :: v := List.drop_eq_getElem_cons (by omega)
        rw [← hdrop, List.take_append_drop]
      have hb_not_uv : ∀ x ∈ u ++ v, x ≠ b := by
        intro x hx hxb
        subst hxb
        rcases mem_append.mp hx with hxu | hxv
        · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hxu
          have hr' : r < w.length := by simp [u] at hr; omega
          have hwget : w[r]'hr' = b := by
            simpa [u, List.getElem_take] using hget
          have := hb_uniq r hr' hwget
          simp [u] at hr; omega
        · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hxv
          have hr' : i + 2 + r < w.length := by simp [v] at hr; omega
          have hwget : w[i + 2 + r]'hr' = b := by
            simpa [v, List.getElem_drop] using hget
          have := hb_uniq (i + 2 + r) hr' hwget
          omega
      have huv_sub_w : u ++ v <+ w := by
        rw [hw_eq]
        exact (List.Sublist.refl u).append (List.sublist_cons_self b v)
      have hu_chain : u.IsChain (· ≠ ·) := hds.1.take (i + 1)
      have hv_chain : v.IsChain (· ≠ ·) := hds.1.drop (i + 2)
      have haux_chain : ∀ L : List α, L.IsChain (· ≠ ·) → adjEqCount L = 0 := by
        intro L
        induction L with
        | nil => intro _; simp [adjEqCount]
        | cons x t ihL =>
          cases t with
          | nil => intro _; simp [adjEqCount]
          | cons y ys =>
            intro hc
            have hxy : x ≠ y := (List.isChain_cons.mp hc).1 y rfl
            have htail : (y :: ys).IsChain (· ≠ ·) := (List.isChain_cons.mp hc).2
            simp [adjEqCount, hxy, ihL htail]
      have hne_u : adjEqCount u = 0 := haux_chain u hu_chain
      have hne_v : adjEqCount v = 0 := haux_chain v hv_chain
      have hadj_uv : adjEqCount (u ++ v) ≤ 1 := by
        have hle := adjEqCount_append_le u v
        omega
      let w' := dedupAdj (u ++ v)
      have hw'_ds : IsDSSequence 2 w' := isDSSequence_dedupAdj (hds.2.of_sublist huv_sub_w)
      have hbA : b ∈ A := hsub b (hw_eq ▸ mem_append_right u mem_cons_self)
      have hw'_sub_A : ∀ x ∈ w', x ∈ A.erase b := fun x hx ↦ by
        have hxuv : x ∈ u ++ v := (dedupAdj_sublist _).subset hx
        exact Finset.mem_erase.mpr ⟨hb_not_uv x hxuv, hsub x (huv_sub_w.subset hxuv)⟩
      have hcard_erase : (A.erase b).card ≤ k := by
        have := Finset.card_erase_of_mem hbA
        omega
      have hrec := length_le_two_mul_of_isDSSequence_two k w' (A.erase b) hcard_erase hw'_ds
        hw'_sub_A
      have hlen_uv : (u ++ v).length = w'.length + adjEqCount (u ++ v) :=
        length_eq_dedupAdj_add_adjEqCount (u ++ v)
      have hlen_w : w.length = (u ++ v).length + 1 := by
        rw [hw_eq, length_append, length_cons, length_append]
        omega
      omega

/-- Linear bound $\lambda_2(n) \le 2 n$. -/
theorem dsMax_two_le (n : ℕ) : dsMax 2 n ≤ 2 * n := by
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness 2 n
  rw [← hlen]
  exact length_le_two_mul_of_isDSSequence_two n w Finset.univ (by simp) hw
    (fun _ _ ↦ Finset.mem_univ _)

/-- Any `abab`-free list of `m` duplicate-free blocks over `A` has flattened length at most
`2 * A.card + m`. -/
theorem length_flatten_le_of_avoidsAlt_four {α : Type*}
    (B : List (List α)) (A : Finset α)
    (hnd : ∀ b ∈ B, b.Nodup)
    (hsub : ∀ x ∈ B.flatten, x ∈ A)
    (halt : AvoidsAlt 4 B.flatten) :
    B.flatten.length ≤ 2 * A.card + B.length := by
  classical
  have h1 := length_eq_dedupAdj_add_adjEqCount B.flatten
  have h2 := adjEqCount_flatten_le B hnd
  have h3 := length_le_two_mul_of_isDSSequence_two A.card (dedupAdj B.flatten) A (le_refl _)
    (isDSSequence_dedupAdj halt) (fun x hx ↦ hsub x ((dedupAdj_sublist _).subset hx))
  omega

end LinearBounds

/-! ### Alphabet-scaling bound $\lambda_s(4n) \le 32 \lambda_s(n)$ -/

section AlphabetScaling

private theorem card_survived_le_length_dedupAdj_filter {α : Type*} [DecidableEq α]
    (w : List α) (hc : w.IsChain (· ≠ ·)) (T : Finset α) :
    (Finset.univ.filter fun i : Fin w.length ↦
      w[i.1]'i.2 ∈ T ∧
      ∀ j : Fin w.length, j.1 < i.1 → w[j.1]'j.2 = w[i.1]'i.2 →
        ∃ k : Fin w.length, j.1 < k.1 ∧ k.1 < i.1 ∧ w[k.1]'k.2 ∈ T ∧
          w[k.1]'k.2 ≠ w[i.1]'i.2).card ≤
      (dedupAdj (w.filter (· ∈ T))).length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    have hu_chain : u.IsChain (· ≠ ·) := (List.isChain_append.mp hc).1
    have ih' := ih hu_chain
    set S_all := Finset.univ.filter fun i : Fin (u ++ [a]).length ↦
      (u ++ [a])[i.1]'i.2 ∈ T ∧
      ∀ j : Fin (u ++ [a]).length, j.1 < i.1 →
        (u ++ [a])[j.1]'j.2 = (u ++ [a])[i.1]'i.2 →
        ∃ k : Fin (u ++ [a]).length, j.1 < k.1 ∧ k.1 < i.1 ∧
          (u ++ [a])[k.1]'k.2 ∈ T ∧ (u ++ [a])[k.1]'k.2 ≠ (u ++ [a])[i.1]'i.2
    set S_u := Finset.univ.filter fun i : Fin u.length ↦
      u[i.1]'i.2 ∈ T ∧
      ∀ j : Fin u.length, j.1 < i.1 → u[j.1]'j.2 = u[i.1]'i.2 →
        ∃ k : Fin u.length, j.1 < k.1 ∧ k.1 < i.1 ∧ u[k.1]'k.2 ∈ T ∧ u[k.1]'k.2 ≠ u[i.1]'i.2
    have hlen_ua : (u ++ [a]).length = u.length + 1 := by simp
    let lastIdx : Fin (u ++ [a]).length := ⟨u.length, by omega⟩
    let emb : Fin u.length ↪ Fin (u ++ [a]).length :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub_split : S_all ⊆ S_u.map emb ∪
        (if lastIdx ∈ S_all then {lastIdx} else ∅) := by
      intro i hi
      by_cases hil : i.1 < u.length
      · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨i.1, hil⟩, ?_, Fin.ext rfl⟩)
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and]
        have hget_i : (u ++ [a])[i.1]'i.2 = u[i.1]'hil := List.getElem_append_left hil
        rw [hget_i] at hi
        refine ⟨hi.1, fun j hji hget_j ↦ ?_⟩
        have hj' : (emb j).1 < i.1 := hji
        have hget_j' : (u ++ [a])[(emb j).1]'(emb j).2 = u[i.1]'hil := by
          change (u ++ [a])[j.1]'(by omega) = u[i.1]'hil
          rw [List.getElem_append_left j.2]
          exact hget_j
        obtain ⟨k, hjk, hki, hkT, hkne⟩ := hi.2 (emb j) hj' hget_j'
        have hku : k.1 < u.length := lt_trans hki hil
        have hget_k : (u ++ [a])[k.1]'k.2 = u[k.1]'hku := List.getElem_append_left hku
        rw [hget_k] at hkT hkne
        exact ⟨⟨k.1, hku⟩, hjk, hki, hkT, hkne⟩
      · have hifeq : i = lastIdx := Fin.ext (by
          have hi2 : i.1 < u.length + 1 := hlen_ua ▸ i.2
          change i.1 = u.length
          omega)
        subst hifeq
        exact Finset.mem_union_right _ (by simp [hi])
    have hcard_le : S_all.card ≤ S_u.card + if lastIdx ∈ S_all then 1 else 0 := by
      let S_last : Finset (Fin (u ++ [a]).length) := if lastIdx ∈ S_all then {lastIdx} else ∅
      calc S_all.card
          ≤ (S_u.map emb ∪ S_last).card := Finset.card_le_card hsub_split
        _ ≤ (S_u.map emb).card + S_last.card := Finset.card_union_le _ _
        _ = S_u.card + if lastIdx ∈ S_all then 1 else 0 := by
            rw [Finset.card_map]
            dsimp [S_last]
            split_ifs <;> simp
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    by_cases haT : a ∈ T
    · simp only [haT, decide_true, ↓reduceIte]
      rw [length_dedupAdj_append_singleton]
      by_cases hlast : lastIdx ∈ S_all
      · have hne_last : (u.filter (· ∈ T)).getLast? ≠ some a := by
          intro heq
          have hmem_f : a ∈ u.filter (· ∈ T) := List.mem_of_getLast? heq
          have hmem_u : a ∈ u := (List.mem_filter.mp hmem_f).1
          set occs := Finset.univ.filter fun j : Fin u.length ↦ u[j.1]'j.2 = a
          have hoccs_ne : occs.Nonempty := by
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem_u
            exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩⟩
          let j₀ := occs.max' hoccs_ne
          have hj₀_eq : u[j₀.1]'j₀.2 = a :=
            (Finset.mem_filter.mp (Finset.max'_mem occs hoccs_ne)).2
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hlast
          have hlast_get : (u ++ [a])[lastIdx.1]'lastIdx.2 = a := by simp [lastIdx]
          rw [hlast_get] at hlast
          have hj₀_get : (u ++ [a])[(emb j₀).1]'(emb j₀).2 = a := by
            change (u ++ [a])[j₀.1]'(by omega) = a
            rw [List.getElem_append_left j₀.2]
            exact hj₀_eq
          obtain ⟨k, hjk, hkl, hkT, hkne⟩ := hlast.2 (emb j₀) j₀.2 hj₀_get
          have hjk' : j₀.1 < k.1 := hjk
          have hku : k.1 < u.length := hkl
          have hk_get : (u ++ [a])[k.1]'k.2 = u[k.1]'hku := List.getElem_append_left hku
          rw [hk_get] at hkT hkne
          have hsplit : u = u.take (j₀.1 + 1) ++ u.drop (j₀.1 + 1) :=
            (List.take_append_drop _ _).symm
          have hdrop_ne : (u.drop (j₀.1 + 1)).filter (· ∈ T) ≠ [] := by
            intro hempty
            have hmem_d : u[k.1]'hku ∈ u.drop (j₀.1 + 1) := by
              have : (u.drop (j₀.1 + 1))[k.1 - (j₀.1 + 1)]'(by simp; omega) = u[k.1]'hku := by
                simp only [List.getElem_drop]; congr 1; omega
              rw [← this]; exact List.getElem_mem _
            have hmem_df : u[k.1]'hku ∈ (u.drop (j₀.1 + 1)).filter (· ∈ T) :=
              List.mem_filter.mpr ⟨hmem_d, decide_eq_true_eq.mpr hkT⟩
            rw [hempty] at hmem_df
            simp at hmem_df
          have hlast_drop : (u.filter (· ∈ T)).getLast? =
              ((u.drop (j₀.1 + 1)).filter (· ∈ T)).getLast? := by
            conv_lhs => rw [hsplit, List.filter_append]
            exact List.getLast?_append_of_ne_nil _ hdrop_ne
          rw [hlast_drop] at heq
          have ha_drop : a ∈ u.drop (j₀.1 + 1) :=
            (List.mem_filter.mp (List.mem_of_getLast? heq)).1
          obtain ⟨r, hr, hrget⟩ := List.getElem_of_mem ha_drop
          have hr' : j₀.1 + 1 + r < u.length := by simp at hr; omega
          have hwget : u[j₀.1 + 1 + r]'hr' = a := by
            simpa [List.getElem_drop] using hrget
          have hmem_occs : (⟨j₀.1 + 1 + r, hr'⟩ : Fin u.length) ∈ occs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwget⟩
          have hle_max : (⟨j₀.1 + 1 + r, hr'⟩ : Fin u.length) ≤ j₀ :=
            Finset.le_max' occs _ hmem_occs
          change j₀.1 + 1 + r ≤ j₀.1 at hle_max
          omega
        rw [ite_eq_left hlast] at hcard_le
        rw [ite_eq_right hne_last]
        omega
      · rw [ite_eq_right hlast] at hcard_le
        omega
    · simp only [haT, decide_false, Bool.false_eq_true, ↓reduceIte, append_nil]
      have hlast_not : lastIdx ∉ S_all := by
        intro hmem
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, lastIdx] at hmem
        have hget : (u ++ [a])[u.length]'(by omega) = a := by simp
        rw [hget] at hmem
        exact haT hmem.1
      rw [ite_eq_right hlast_not] at hcard_le
      omega

/-- Alphabet-scaling lemma: for `1 ≤ s` and `2 ≤ n`, `dsMax s (4 * n) ≤ 32 * dsMax s n`. -/
theorem dsMax_mul_four_le {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    dsMax s (4 * n) ≤ 32 * dsMax s n := by
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness s (4 * n)
  let U : Finset (Fin (4 * n)) := Finset.univ
  let P : Finset (Finset (Fin (4 * n))) := U.powersetCard n
  let isFirst : Fin w.length → Prop := fun i ↦
    ∀ j : Fin w.length, j.1 < i.1 → w[j.1]'j.2 ≠ w[i.1]'i.2
  classical
  let FirstIdxs : Finset (Fin w.length) := Finset.univ.filter isFirst
  let LaterIdxs : Finset (Fin w.length) := Finset.univ.filter (fun i ↦ ¬ isFirst i)
  have hfirst_le : FirstIdxs.card ≤ 4 * n := by
    have hinj : Set.InjOn (fun i : Fin w.length ↦ w[i.1]'i.2) (FirstIdxs : Set (Fin w.length)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, FirstIdxs, Finset.mem_filter, Finset.mem_univ, true_and,
        isFirst] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hj i hlt heq
      · exact hi j hgt heq.symm
    calc FirstIdxs.card
        = (FirstIdxs.image fun i : Fin w.length ↦ w[i.1]'i.2).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin (4 * n)) := Finset.card_le_univ _
      _ = 4 * n := Fintype.card_fin _
  have hsplit_len : w.length = FirstIdxs.card + LaterIdxs.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.length)))
      isFirst
    simpa [FirstIdxs, LaterIdxs, Fintype.card_fin] using h.symm
  have hlater_witness : ∀ i ∈ LaterIdxs, ∃ b : Fin (4 * n), b ≠ w[i.1]'i.2 ∧
      ∀ T : Finset (Fin (4 * n)), w[i.1]'i.2 ∈ T → b ∈ T →
        ∀ j : Fin w.length, j.1 < i.1 → w[j.1]'j.2 = w[i.1]'i.2 →
          ∃ k : Fin w.length, j.1 < k.1 ∧ k.1 < i.1 ∧ w[k.1]'k.2 ∈ T ∧
            w[k.1]'k.2 ≠ w[i.1]'i.2 := by
    intro i hi
    simp only [LaterIdxs, Finset.mem_filter, Finset.mem_univ, true_and, isFirst, not_forall,
      not_not] at hi
    set prevs := Finset.univ.filter fun j : Fin w.length ↦ j.1 < i.1 ∧ w[j.1]'j.2 = w[i.1]'i.2
    have hprevs_ne : prevs.Nonempty := by
      obtain ⟨j, hji, hjeq⟩ := hi
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hjeq⟩⟩
    let j₀ := prevs.max' hprevs_ne
    have hj₀ := (Finset.mem_filter.mp (Finset.max'_mem prevs hprevs_ne)).2
    have hlt1 : j₀.1 + 1 < i.1 := by
      by_contra hge
      have hieq : i.1 = j₀.1 + 1 := by omega
      have hne := isChain_ne_getElem hw.1 (by omega : j₀.1 + 1 < w.length)
      have hget : w[j₀.1 + 1]'(by omega) = w[i.1]'i.2 := by congr 1; exact hieq.symm
      exact hne (hj₀.2.trans hget.symm)
    let k₀ : Fin w.length := ⟨j₀.1 + 1, by omega⟩
    have hne_b : w[k₀.1]'k₀.2 ≠ w[i.1]'i.2 := by
      have hne := isChain_ne_getElem hw.1 (by omega : j₀.1 + 1 < w.length)
      exact fun heq ↦ hne (hj₀.2.trans heq.symm)
    refine ⟨w[k₀.1]'k₀.2, hne_b, fun T _ hbT j hji hjeq ↦ ?_⟩
    have hj_le : j ≤ j₀ :=
      Finset.le_max' prevs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hjeq⟩)
    exact ⟨k₀, by change j.1 < j₀.1 + 1; exact Nat.lt_succ_of_le hj_le, hlt1, hbT, hne_b⟩
  choose partner hpartner_ne hpartner_spec using hlater_witness
  have hcount_pair : ∀ (a b : Fin (4 * n)), a ≠ b →
      (P.filter fun T ↦ a ∈ T ∧ b ∈ T).card = Nat.choose (4 * n - 2) (n - 2) := by
    intro a b hab
    let rest := (U.erase a).erase b
    have hrest_card : rest.card = 4 * n - 2 := by
      have haU : a ∈ U := Finset.mem_univ a
      have hbUa : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hbUa, Finset.card_erase_of_mem haU]
      simp [U]
      omega
    have hbij : (P.filter fun T ↦ a ∈ T ∧ b ∈ T).card = (rest.powersetCard (n - 2)).card := by
      refine Finset.card_bij (fun T _ ↦ (T.erase a).erase b) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, P, Finset.mem_powersetCard] at hT
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_erase] at hx
          exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, Finset.mem_univ x⟩⟩
        · have hbTa : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hT.2.2⟩
          rw [Finset.card_erase_of_mem hbTa, Finset.card_erase_of_mem hT.2.1, hT.1.2]
          omega
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter] at hT₁ hT₂
        ext x
        by_cases hxa : x = a
        · subst hxa; exact iff_of_true hT₁.2.1 hT₂.2.1
        · by_cases hxb : x = b
          · subst hxb; exact iff_of_true hT₁.2.2 hT₂.2.2
          · have h1 : x ∈ (T₁.erase a).erase b ↔ x ∈ T₁ := by
              simp [Finset.mem_erase, hxa, hxb]
            have h2 : x ∈ (T₂.erase a).erase b ↔ x ∈ T₂ := by
              simp [Finset.mem_erase, hxa, hxb]
            rw [← h1, ← h2, heq]
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have haS : a ∉ S := fun h ↦ by
          have := hS.1 h
          simp [rest] at this
        have hbS : b ∉ S := fun h ↦ by
          have := hS.1 h
          simp [rest] at this
        refine ⟨insert a (insert b S), ?_, ?_⟩
        · simp only [Finset.mem_filter, P, Finset.mem_powersetCard]
          refine ⟨⟨fun _ _ ↦ Finset.mem_univ _, ?_⟩,
            Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
          have ha_ins : a ∉ insert b S := by simp [hab, haS]
          rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbS, hS.2]
          omega
        · ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxb, hxa, rfl | rfl | hxS⟩
            · exact absurd rfl hxa
            · exact absurd rfl hxb
            · exact hxS
          · intro hxS
            exact ⟨fun h ↦ hbS (h ▸ hxS), fun h ↦ haS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
    rw [hbij, Finset.card_powersetCard, hrest_card]
  have hlower : LaterIdxs.card * Nat.choose (4 * n - 2) (n - 2) ≤
      ∑ T ∈ P, (dedupAdj (w.filter (· ∈ T))).length := by
    have hsum_eq : LaterIdxs.card * Nat.choose (4 * n - 2) (n - 2) =
        ∑ i ∈ LaterIdxs.attach,
          (P.filter fun T ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).card := by
      rw [← Finset.card_attach (s := LaterIdxs), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (hcount_pair (w[i.1.1]'i.1.2) (partner i.1 i.2) (hpartner_ne i.1 i.2).symm).symm
    rw [hsum_eq]
    have hswap :
        ∑ i ∈ LaterIdxs.attach,
          (P.filter fun T ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).card =
        ∑ T ∈ P,
          (LaterIdxs.attach.filter fun i ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    refine le_trans ?_ (card_survived_le_length_dedupAdj_filter w hw.1 T)
    have hmap_sub :
        (LaterIdxs.attach.filter fun i ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).image
          Subtype.val ⊆
        Finset.univ.filter fun i : Fin w.length ↦
          w[i.1]'i.2 ∈ T ∧
          ∀ j : Fin w.length, j.1 < i.1 → w[j.1]'j.2 = w[i.1]'i.2 →
            ∃ k : Fin w.length, j.1 < k.1 ∧ k.1 < i.1 ∧ w[k.1]'k.2 ∈ T ∧
              w[k.1]'k.2 ≠ w[i.1]'i.2 := by
      intro i hi
      obtain ⟨⟨i', hi'⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1,
        hpartner_spec i' hi' T hmem.1 hmem.2⟩
    calc (LaterIdxs.attach.filter fun i ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).card
        = ((LaterIdxs.attach.filter fun i ↦ w[i.1.1]'i.1.2 ∈ T ∧ partner i.1 i.2 ∈ T).image
            Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := Finset.card_le_card hmap_sub
  have hupper : ∑ T ∈ P, (dedupAdj (w.filter (· ∈ T))).length ≤
      Nat.choose (4 * n) n * dsMax s n := by
    have hP_card : P.card = Nat.choose (4 * n) n := by
      simp [P, U, Finset.card_powersetCard]
    calc ∑ T ∈ P, (dedupAdj (w.filter (· ∈ T))).length
        ≤ ∑ _T ∈ P, dsMax s n := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hT_card : T.card = n := (Finset.mem_powersetCard.mp hT).2
          have hds_T : IsDSSequence s (dedupAdj (w.filter (· ∈ T))) :=
            isDSSequence_dedupAdj (hw.2.of_sublist (List.filter_sublist))
          refine length_le_dsMax_of_card_le hds_T (fun x hx ↦ ?_) hT_card.le
          exact of_decide_eq_true (List.mem_filter.mp ((dedupAdj_sublist _).subset hx)).2
      _ = Nat.choose (4 * n) n * dsMax s n := by
          simp [hP_card]
  have hcomb : LaterIdxs.card * Nat.choose (4 * n - 2) (n - 2) ≤
      Nat.choose (4 * n) n * dsMax s n := hlower.trans hupper
  have hchoose_absorb :
      ∀ a b : ℕ, (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b <;> simp [Nat.choose]
    | succ a ih =>
      intro b
      cases b with
      | zero => simp [Nat.choose]; omega
      | succ b =>
        rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.succ_eq_add_one]
        have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
          Nat.choose_succ_succ a b
        have h1 := ih b
        have h2 := ih (b + 1)
        calc (a + 1 + 1) * (a + 1).choose (b + 1)
            = (a + 1) * (a.choose b + a.choose (b + 1)) + (a + 1).choose (b + 1) := by
              rw [Nat.add_mul, one_mul, ← h3]
          _ = (a + 1) * a.choose b + (a + 1) * a.choose (b + 1) + (a + 1).choose (b + 1) := by
              rw [Nat.mul_add]
          _ = (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1 + 1) * (b + 1 + 1) +
                (a + 1).choose (b + 1) := by rw [h1, h2]
          _ = ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) * (b + 1 + 1) := by ring
  have hbinom_id :
      Nat.choose (4 * n) n * (n * (n - 1)) =
        Nat.choose (4 * n - 2) (n - 2) * (4 * n * (4 * n - 1)) := by
    have h1 : 4 * n = (4 * n - 1) + 1 := by omega
    have h2 : n = (n - 1) + 1 := by omega
    have h3 : 4 * n - 1 = (4 * n - 2) + 1 := by omega
    have h4 : n - 1 = (n - 2) + 1 := by omega
    have hs1 : ((4 * n - 1) + 1) * Nat.choose (4 * n - 1) (n - 1) =
        Nat.choose ((4 * n - 1) + 1) ((n - 1) + 1) * ((n - 1) + 1) :=
      hchoose_absorb (4 * n - 1) (n - 1)
    have hs2 : ((4 * n - 2) + 1) * Nat.choose (4 * n - 2) (n - 2) =
        Nat.choose ((4 * n - 2) + 1) ((n - 2) + 1) * ((n - 2) + 1) :=
      hchoose_absorb (4 * n - 2) (n - 2)
    rw [← h1, ← h2] at hs1
    rw [← h3, ← h4] at hs2
    nlinarith
  have hpos_ch : 0 < Nat.choose (4 * n - 2) (n - 2) :=
    Nat.choose_pos (by omega)
  have hmul_le : LaterIdxs.card * (n * (n - 1)) ≤ 4 * n * (4 * n - 1) * dsMax s n := by
    have h1 : LaterIdxs.card * (n * (n - 1)) * Nat.choose (4 * n - 2) (n - 2) ≤
        4 * n * (4 * n - 1) * dsMax s n * Nat.choose (4 * n - 2) (n - 2) := by
      calc LaterIdxs.card * (n * (n - 1)) * Nat.choose (4 * n - 2) (n - 2)
          = (LaterIdxs.card * Nat.choose (4 * n - 2) (n - 2)) * (n * (n - 1)) := by ring
        _ ≤ (Nat.choose (4 * n) n * dsMax s n) * (n * (n - 1)) :=
            Nat.mul_le_mul_right _ hcomb
        _ = (Nat.choose (4 * n) n * (n * (n - 1))) * dsMax s n := by ring
        _ = (Nat.choose (4 * n - 2) (n - 2) * (4 * n * (4 * n - 1))) * dsMax s n := by
            rw [hbinom_id]
        _ = 4 * n * (4 * n - 1) * dsMax s n * Nat.choose (4 * n - 2) (n - 2) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos_ch
  have hratio : 4 * n * (4 * n - 1) ≤ 28 * (n * (n - 1)) := by
    zify [show 1 ≤ n by omega, show 1 ≤ 4 * n by omega]
    nlinarith
  have hlater_le : LaterIdxs.card ≤ 28 * dsMax s n := by
    have hpos_nn : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have h1 : LaterIdxs.card * (n * (n - 1)) ≤ (28 * dsMax s n) * (n * (n - 1)) :=
      hmul_le.trans (by
        calc 4 * n * (4 * n - 1) * dsMax s n
            ≤ (28 * (n * (n - 1))) * dsMax s n := Nat.mul_le_mul_right _ hratio
          _ = (28 * dsMax s n) * (n * (n - 1)) := by ring)
    exact Nat.le_of_mul_le_mul_right h1 hpos_nn
  have hn_le_ds : n ≤ dsMax s n := le_dsMax_of_one_le hs n
  rw [← hlen, hsplit_len]
  omega

/-- Constant-factor alphabet scaling for all `n ≥ 1` and `s ≥ 1`. -/
theorem exists_dsMax_mul_four_le {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → dsMax s (4 * n) ≤ C * dsMax s n := by
  refine ⟨max 32 (dsMax s 4), le_trans (by norm_num) (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h1 : 1 ≤ dsMax s 1 := le_dsMax_of_one_le hs 1
    calc dsMax s (4 * 1)
        = dsMax s 4 := by norm_num
      _ ≤ max 32 (dsMax s 4) * 1 := by simp
      _ ≤ max 32 (dsMax s 4) * dsMax s 1 := Nat.mul_le_mul_left _ h1
  · exact (dsMax_mul_four_le hs hgt).trans
      (Nat.mul_le_mul_right _ (le_max_left 32 (dsMax s 4)))

end AlphabetScaling

end Papers.arxiv_2402_17322
