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

public import Papers.arxiv_2404_13486.SubunitMongeOps
public import TauCeti.Combinatorics.Young.RobinsonSchensted

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations for Semi-Local LIS and Tiskin Matrix Multiplication

This module proves the exact combinatorial identities backing Section 4 (`main.tex:225-255,
640-681`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication,
with Applications to LIS* (`arXiv:2404.13486`):

1. **Longest increasing subsequences (`lisLength`)**: exact specification via `IsGreatest`,
   order-embedding characterization of sublists, order-isomorphism invariance, and a bridge to
   the first-row length of `TauCeti.robinsonSchensted` for duplicate-free words.
2. **Tie-breaking rank compression (`tieBreakRank`)**: strict-LIS-preserving reduction from any
   sequence `a : Fin n → α` over a linear order to a permutation `π : Equiv.Perm (Fin n)` valid
   simultaneously on every subsegment `[l, r)`.
3. **Tiskin's semi-local LIS identity (`elemLISMat`, `intervalLISMat`)**: for any permutation
   `π : Equiv.Perm (Fin n)`, the `boxdot` product of elementary upper-triangular sub-permutation
   matrices satisfies `distMatrix P_π l r + lisLength (subseg π l r) = r - l` for all `l ≤ r`,
   and `lisLength (List.ofFn π) = n - #{r | (P_π r).isSome}`.

## Main definitions

- `lisLength`, `tieBreakRank`
- `elemLISMat`, `intervalLISMat`, `lisLengthBounded`

## Main results

- `isGreatest_lisLength`, `lisLength_eq_robinsonSchensted_row0`
- `lisLength_subseg_tieBreakRank`
- `intervalLISMat_add`, `semilocal_lis_identity`, `global_lis_eq_sub_card`
-/

public section

namespace Papers.arxiv_2404_13486

open scoped List

/-! ### Part 1: Longest Increasing Subsequence Specification & Order-Embedding Bijection -/

section LISBasic

private lemma foldl_max_spec (xs : List ℕ) (a : ℕ) :
    a ≤ xs.foldl max a ∧ (∀ x ∈ xs, x ≤ xs.foldl max a) ∧
      (xs.foldl max a = a ∨ xs.foldl max a ∈ xs) := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons b tl ih =>
    simp only [List.foldl_cons]
    rcases ih (max a b) with ⟨hge, hmem, hval⟩
    refine ⟨le_trans (le_max_left a b) hge, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with hx' | htl
      · rw [hx']; exact le_trans (le_max_right a b) hge
      · exact hmem x htl
    · rcases hval with heq | hin
      · rw [heq]
        rcases le_total a b with hab | hba
        · exact Or.inr (by rw [max_eq_right hab]; exact List.mem_cons_self ..)
        · exact Or.inl (max_eq_left hba)
      · exact Or.inr (List.mem_cons_of_mem b hin)

/-- The exact length of a longest strictly increasing subsequence of `l`. -/
def lisLength {α : Type*} [LinearOrder α] (l : List α) : ℕ :=
  ((l.sublists.filter fun s ↦ decide (s.Pairwise (· < ·))).map List.length).foldl max 0

/-- Every strictly increasing subsequence of `l` has length at most `lisLength l`. -/
theorem length_le_lisLength {α : Type*} [LinearOrder α] {l s : List α}
    (hs : s <+ l) (hinc : s.Pairwise (· < ·)) : s.length ≤ lisLength l := by
  unfold lisLength
  refine (foldl_max_spec _ 0).2.1 s.length ?_
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_sublists.mpr hs, decide_eq_true hinc⟩,
    rfl⟩

/-- There exists a strictly increasing subsequence of `l` achieving `lisLength l`. -/
theorem exists_lis_sublist {α : Type*} [LinearOrder α] (l : List α) :
    ∃ s : List α, s <+ l ∧ s.Pairwise (· < ·) ∧ s.length = lisLength l := by
  unfold lisLength
  have hval := (foldl_max_spec
    ((l.sublists.filter fun s ↦ decide (s.Pairwise (· < ·))).map List.length) 0).2.2
  rcases hval with h0 | hmem
  · exact ⟨[], List.nil_sublist l, List.Pairwise.nil, by simp [h0]⟩
  · rcases List.mem_map.mp hmem with ⟨s, hs, hlen⟩
    rcases List.mem_filter.mp hs with ⟨hsub, hinc⟩
    exact ⟨s, List.mem_sublists.mp hsub, of_decide_eq_true hinc, hlen⟩

/-- `lisLength l` is the greatest length of a strictly increasing subsequence of `l`. -/
theorem isGreatest_lisLength {α : Type*} [LinearOrder α] (l : List α) :
    IsGreatest {k | ∃ s : List α, s <+ l ∧ s.Pairwise (· < ·) ∧ s.length = k} (lisLength l) :=
  ⟨exists_lis_sublist l, fun _ ⟨_, hs, hinc, hlen⟩ ↦ hlen ▸ length_le_lisLength hs hinc⟩

/-- `lisLength` of the empty list is `0`. -/
@[simp] theorem lisLength_nil {α : Type*} [LinearOrder α] : lisLength ([] : List α) = 0 := by
  rcases exists_lis_sublist ([] : List α) with ⟨s, hs, _, hlen⟩
  rw [List.sublist_nil.mp hs] at hlen; exact hlen.symm

/-- `lisLength l` is at most `l.length`. -/
theorem lisLength_le_length {α : Type*} [LinearOrder α] (l : List α) :
    lisLength l ≤ l.length := by
  rcases exists_lis_sublist l with ⟨s, hs, _, hlen⟩
  exact hlen ▸ hs.length_le

/-- `lisLength` is monotone under `List.Sublist`. -/
theorem lisLength_mono_sublist {α : Type*} [LinearOrder α] {l₁ l₂ : List α} (h : l₁ <+ l₂) :
    lisLength l₁ ≤ lisLength l₂ := by
  rcases exists_lis_sublist l₁ with ⟨s, hs, hinc, hlen⟩
  exact hlen ▸ length_le_lisLength (hs.trans h) hinc

private lemma getElem_cons_sub_one {α : Type*} (a : α) (tl : List α) {k : ℕ}
    (hk : k < (a :: tl).length) (hpos : 0 < k) :
    (a :: tl)[k] = tl[k - 1]'(by simp at hk; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- Sampling a list along a strictly increasing index map produces a sublist. -/
theorem sublist_of_orderEmb {α : Type*} {k : ℕ} (l : List α) (f : Fin k ↪o Fin l.length) :
    List.ofFn (fun t : Fin k ↦ l[(f t).val]) <+ l := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ k' => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ k'⟩)
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      by_cases h0 : (f 0).val = 0
      · let g : Fin k' ↪o Fin tl.length :=
          OrderEmbedding.ofStrictMono
            (fun t : Fin k' ↦
              ⟨(f t.succ).val - 1, by
                have hgt : (f 0).val < (f t.succ).val := f.strictMono (Fin.succ_pos t)
                have hlt := (f t.succ).isLt; simp at hlt; omega⟩)
            (fun x y hxy ↦ by
              have hlt : (f x.succ).val < (f y.succ).val :=
                f.strictMono (Fin.succ_lt_succ_iff.mpr hxy)
              have hgt : (f 0).val < (f x.succ).val := f.strictMono (Fin.succ_pos x)
              change (f x.succ).val - 1 < (f y.succ).val - 1; omega)
        have hhead : (a :: tl)[(f 0).val] = a := by simp [h0]
        rw [List.ofFn_succ, hhead]
        refine List.Sublist.cons_cons a ?_
        have heq : (List.ofFn fun t : Fin k' ↦ (a :: tl)[(f t.succ).val]) =
            List.ofFn fun t : Fin k' ↦ tl[(g t).val] := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          simp only [List.getElem_ofFn]
          have hgt : (f 0).val < (f (⟨i, by simpa using hi⟩ : Fin k').succ).val :=
            f.strictMono (Fin.succ_pos _)
          exact getElem_cons_sub_one a tl _ (by omega)
        rw [heq]; exact ih g
      · let g : Fin (k' + 1) ↪o Fin tl.length :=
          OrderEmbedding.ofStrictMono
            (fun t : Fin (k' + 1) ↦
              ⟨(f t).val - 1, by
                have hge : (f 0).val ≤ (f t).val := f.monotone (Fin.zero_le t)
                have hlt := (f t).isLt; simp at hlt; omega⟩)
            (fun x y hxy ↦ by
              have hlt : (f x).val < (f y).val := f.strictMono hxy
              have hge : (f 0).val ≤ (f x).val := f.monotone (Fin.zero_le x)
              change (f x).val - 1 < (f y).val - 1; omega)
        refine List.Sublist.cons a ?_
        have heq : (List.ofFn fun t : Fin (k' + 1) ↦ (a :: tl)[(f t).val]) =
            List.ofFn fun t : Fin (k' + 1) ↦ tl[(g t).val] := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          simp only [List.getElem_ofFn]
          have hge : (f 0).val ≤ (f ⟨i, by simpa using hi⟩).val := f.monotone (Fin.zero_le _)
          exact getElem_cons_sub_one a tl _ (by omega)
        rw [heq]; exact ih g

/-- Every sublist `s <+ l` arises from a strictly increasing index map
`Fin s.length ↪o Fin l.length`. -/
theorem exists_orderEmb_of_sublist {α : Type*} {s l : List α} (h : s <+ l) :
    ∃ f : Fin s.length ↪o Fin l.length, ∀ t : Fin s.length, s[t.val] = l[(f t).val] := by
  induction h with
  | slnil => exact ⟨RelEmbedding.refl _, fun t ↦ Fin.elim0 t⟩
  | @cons l₁ l₂ a _ ih =>
    rcases ih with ⟨f, hf⟩
    let g : Fin l₁.length ↪o Fin (a :: l₂).length :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(f t).val + 1, Nat.succ_lt_succ (f t).isLt⟩)
        (fun x y hxy ↦ Nat.succ_lt_succ (f.strictMono hxy))
    exact ⟨g, fun t ↦ by
      have hg : (g t).val = (f t).val + 1 := rfl
      simpa only [hg, List.getElem_cons_succ] using hf t⟩
  | @cons_cons l₁ l₂ a _ ih =>
    rcases ih with ⟨f, hf⟩
    let g : Fin (a :: l₁).length ↪o Fin (a :: l₂).length :=
      OrderEmbedding.ofStrictMono
        (fun t ↦
          if h0 : t.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
          else ⟨(f ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1,
            Nat.succ_lt_succ (f _).isLt⟩)
        (fun x y hxy ↦ by
          by_cases hx : x.val = 0
          · have hy : y.val ≠ 0 := by omega
            simp only [hx, ↓reduceDIte, hy]
            exact Nat.zero_lt_succ _
          · have hy : y.val ≠ 0 := by omega
            simp only [hx, ↓reduceDIte, hy]
            exact Nat.succ_lt_succ (f.strictMono (show x.val - 1 < y.val - 1 by omega)))
    refine ⟨g, fun t ↦ ?_⟩
    have hg_eq : g t =
        if h0 : t.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else ⟨(f ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1,
          Nat.succ_lt_succ (f _).isLt⟩ := rfl
    by_cases ht : t.val = 0
    · have hg : (g t).val = 0 := by rw [hg_eq]; simp [ht]
      simp [ht, hg]
    · have hg : (g t).val = (f ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1 := by
        rw [hg_eq]; simp [ht]
      have h1 : (a :: l₁)[t.val] = l₁[t.val - 1]'(by have := t.isLt; simp at this; omega) :=
        getElem_cons_sub_one a l₁ _ (by omega)
      have h2 := hf ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩
      have h3 : (a :: l₂)[(g t).val] =
          l₂[(f ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val] := by
        simp only [hg, List.getElem_cons_succ]
      exact h1.trans (h2.trans h3.symm)

/-- Indexed characterization of strictly increasing subsequences of length `k`. -/
theorem exists_strictInc_sublist_iff {α : Type*} [LinearOrder α] (l : List α) (k : ℕ) :
    (∃ s : List α, s <+ l ∧ s.Pairwise (· < ·) ∧ s.length = k) ↔
      ∃ f : Fin k ↪o Fin l.length, ∀ a b : Fin k, a < b → l[(f a).val] < l[(f b).val] := by
  constructor
  · rintro ⟨s, hs, hinc, rfl⟩
    rcases exists_orderEmb_of_sublist hs with ⟨f, hf⟩
    refine ⟨f, fun a b hab ↦ ?_⟩
    rw [← hf a, ← hf b]
    exact List.pairwise_iff_getElem.mp hinc a.val b.val a.isLt b.isLt hab
  · rintro ⟨f, hinc⟩
    refine ⟨List.ofFn (fun t : Fin k ↦ l[(f t).val]), sublist_of_orderEmb l f, ?_, by simp⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hinc ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij

/-- Order-isomorphic lists have identical `lisLength`. -/
theorem lisLength_congr_order {α β : Type*} [LinearOrder α] [LinearOrder β]
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    (hord : ∀ (i j : ℕ) (hi : i < l₁.length) (hj : j < l₁.length),
      i < j → (l₁[i] < l₁[j] ↔ l₂[i]'(hlen ▸ hi) < l₂[j]'(hlen ▸ hj))) :
    lisLength l₁ = lisLength l₂ := by
  have hiff : ∀ k, (∃ s, s <+ l₁ ∧ s.Pairwise (· < ·) ∧ s.length = k) ↔
      (∃ s, s <+ l₂ ∧ s.Pairwise (· < ·) ∧ s.length = k) := by
    intro k
    rw [exists_strictInc_sublist_iff, exists_strictInc_sublist_iff]
    constructor
    · rintro ⟨f, hf⟩
      let g : Fin k ↪o Fin l₂.length :=
        OrderEmbedding.ofStrictMono (fun t ↦ ⟨(f t).val, hlen ▸ (f t).isLt⟩)
          (fun a b hab ↦ f.strictMono hab)
      exact ⟨g, fun a b hab ↦ (hord (f a).val (f b).val (f a).isLt (f b).isLt
        (f.strictMono hab)).mp (hf a b hab)⟩
    · rintro ⟨g, hg⟩
      let f : Fin k ↪o Fin l₁.length :=
        OrderEmbedding.ofStrictMono (fun t ↦ ⟨(g t).val, hlen.symm ▸ (g t).isLt⟩)
          (fun a b hab ↦ g.strictMono hab)
      exact ⟨f, fun a b hab ↦ (hord (g a).val (g b).val (hlen.symm ▸ (g a).isLt)
        (hlen.symm ▸ (g b).isLt) (g.strictMono hab)).mpr (hg a b hab)⟩
  have h1 := isGreatest_lisLength l₁
  have h2 := isGreatest_lisLength l₂
  exact le_antisymm (h2.2 ((hiff _).mp h1.1)) (h1.2 ((hiff _).mpr h2.1))

end LISBasic

/-! ### Part 2: Bridge to `TauCeti.robinsonSchensted` -/

section RobinsonSchenstedBridge

private lemma rowInsert_getD_zero {α : Type*} [LinearOrder α] (x : α) (T : List (List α)) :
    (TauCeti.rowInsert x T).getD 0 [] = (TauCeti.rowBump x (T.getD 0 [])).1 := by
  have hgetD : ∀ L : List (List α), L.getD 0 [] = L.headD [] := fun L ↦ by cases L <;> rfl
  rw [hgetD, hgetD, TauCeti.headD_rowInsert]

private lemma rowBump_getElem_le {α : Type*} [LinearOrder α] (x : α) (row : List α)
    (j : ℕ) (hj : j < row.length) :
    ∃ hj' : j < (TauCeti.rowBump x row).1.length,
      (TauCeti.rowBump x row).1[j]'hj' ≤ row[j] := by
  cases hb : (TauCeti.rowBump x row).2 with
  | none =>
    have hle := (TauCeti.rowBump_snd_eq_none_iff x row).mp hb
    rw [TauCeti.rowBump_of_forall_le x row hle]
    refine ⟨by simp; omega, ?_⟩
    simp [List.getElem_append_left hj]
  | some y =>
    rcases TauCeti.exists_set_of_rowBump_snd_eq_some hb with ⟨p, hp, hset, hy, _, hxy⟩
    rw [hset]
    refine ⟨by simp [hj], ?_⟩
    by_cases hjp : j = p
    · subst hjp; simp [List.getElem_set_self, hy, le_of_lt hxy]
    · simp [List.getElem_set_of_ne (Ne.symm hjp)]

private lemma row0_robinsonSchensted_spec {α : Type*} [LinearOrder α] (w : List α) :
    (∀ s : List α, s <+ w → s.Pairwise (· ≤ ·) → ∀ hk : 0 < s.length,
      ∃ hlen : s.length ≤ ((TauCeti.robinsonSchensted w).1.getD 0 []).length,
        ((TauCeti.robinsonSchensted w).1.getD 0 [])[s.length - 1]'(by omega) ≤
          s[s.length - 1]'(by omega)) ∧
    (∀ (j : ℕ) (hj : j < ((TauCeti.robinsonSchensted w).1.getD 0 []).length),
      ∃ s : List α, s <+ w ∧ s.Pairwise (· ≤ ·) ∧
        ∃ hlen : s.length = j + 1,
          s[j]'(by omega) = ((TauCeti.robinsonSchensted w).1.getD 0 [])[j]) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun s hs _ hk ↦ ?_, fun j hj ↦ by simp at hj⟩
    rw [List.sublist_nil.mp hs] at hk; simp at hk
  | append_singleton w x ih =>
    set r := (TauCeti.robinsonSchensted w).1.getD 0 []
    have hr_new : (TauCeti.robinsonSchensted (w ++ [x])).1.getD 0 [] = (TauCeti.rowBump x r).1 := by
      rw [TauCeti.robinsonSchensted_append_singleton, rowInsert_getD_zero]
    suffices h : ∀ L : List α, L = (TauCeti.rowBump x r).1 →
        (∀ s : List α, s <+ w ++ [x] → s.Pairwise (· ≤ ·) → ∀ hk : 0 < s.length,
          ∃ hlen : s.length ≤ L.length,
            L[s.length - 1]'(by omega) ≤ s[s.length - 1]'(by omega)) ∧
        (∀ (j : ℕ) (hj : j < L.length),
          ∃ s : List α, s <+ w ++ [x] ∧ s.Pairwise (· ≤ ·) ∧
            ∃ hlen : s.length = j + 1, s[j]'(by omega) = L[j]) from
      h _ hr_new
    rintro _ rfl
    have hr_sort : r.SortedLE := by
      have ht := TauCeti.isTableauRows_robinsonSchensted_fst w
      cases hT : (TauCeti.robinsonSchensted w).1 with
      | nil =>
        have hr_nil : r = [] := by simp [r, hT]
        rw [hr_nil]; exact List.sortedLE_nil
      | cons r0 rs =>
        rw [hT] at ht
        have hr_eq : r = r0 := by simp [r, hT]
        rw [hr_eq]; exact ht.sortedLE r0 List.mem_cons_self
    constructor
    · intro s hs hinc hk
      rcases List.sublist_append_iff.mp hs with ⟨s₁, s₂, rfl, hs₁, hs₂⟩
      rcases List.sublist_singleton.mp hs₂ with rfl | rfl
      · simp only [List.append_nil] at hk hinc ⊢
        rcases ih.1 s₁ hs₁ hinc hk with ⟨hlen, hle⟩
        have hlen' : s₁.length ≤ r.length := hlen
        rcases rowBump_getElem_le x r (s₁.length - 1) (by omega) with ⟨hj', hrb⟩
        have hlen'' : s₁.length ≤ (TauCeti.rowBump x r).1.length := by
          have hl := TauCeti.length_rowBump x r
          cases hb' : (TauCeti.rowBump x r).2 <;> simp [hb'] at hl <;> omega
        exact ⟨hlen'', le_trans hrb hle⟩
      · cases hb : (TauCeti.rowBump x r).2 with
        | none =>
          have hall := (TauCeti.rowBump_snd_eq_none_iff x r).mp hb
          rw [TauCeti.rowBump_of_forall_le x r hall]
          by_cases hs1 : s₁.length = 0
          · have hnil : s₁ = [] := List.eq_nil_of_length_eq_zero hs1
            subst hnil
            refine ⟨by simp, ?_⟩
            by_cases hr0 : r.length = 0
            · have hrn : r = [] := List.eq_nil_of_length_eq_zero hr0; simp [hrn]
            · simp only [List.nil_append, List.length_singleton, Nat.sub_self,
                List.getElem_singleton]
              rw [List.getElem_append_left (by omega)]
              exact hall _ (List.getElem_mem _)
          · have hinc1 : s₁.Pairwise (· ≤ ·) := (List.pairwise_append.mp hinc).1
            rcases ih.1 s₁ hs₁ hinc1 (by omega) with ⟨hlen, _⟩
            have hlen' : s₁.length ≤ r.length := hlen
            refine ⟨by simp; omega, ?_⟩
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
              List.getElem_append_right (le_refl s₁.length), Nat.sub_self, List.getElem_singleton]
            by_cases hlt : s₁.length < r.length
            · rw [List.getElem_append_left hlt]; exact hall _ (List.getElem_mem _)
            · have heq : s₁.length = r.length := by omega
              simp [heq]
        | some y =>
          rcases TauCeti.exists_set_of_rowBump_snd_eq_some hb with ⟨p, hp, hset, hy, hprev, hxy⟩
          rw [hset]
          by_cases hs1 : s₁.length = 0
          · have hnil : s₁ = [] := List.eq_nil_of_length_eq_zero hs1
            subst hnil
            refine ⟨by simp; omega, ?_⟩
            simp only [List.nil_append, List.length_singleton, Nat.sub_self,
              List.getElem_singleton]
            by_cases hp0 : p = 0
            · subst hp0; simp [List.getElem_set_self]
            · rw [List.getElem_set_of_ne hp0]
              exact hprev 0 (by omega)
          · have hinc1 : s₁.Pairwise (· ≤ ·) := (List.pairwise_append.mp hinc).1
            have hlast_le : s₁[s₁.length - 1]'(by omega) ≤ x :=
              (List.pairwise_append.mp hinc).2.2 _ (List.getElem_mem _) x
                (List.mem_singleton_self x)
            rcases ih.1 s₁ hs₁ hinc1 (by omega) with ⟨hlen, hle⟩
            have hlen' : s₁.length ≤ r.length := hlen
            have hp_ge : s₁.length ≤ p := by
              by_contra hlt
              push Not at hlt
              have hle_p : p ≤ s₁.length - 1 := by omega
              have hmon : r[p]'hp ≤ r[s₁.length - 1]'(by omega) := by
                rcases eq_or_lt_of_le hle_p with heqp | hltp
                · subst heqp; exact le_rfl
                · exact List.pairwise_iff_getElem.mp hr_sort.pairwise p (s₁.length - 1) hp
                    (by omega) hltp
              have h1 : x < r[s₁.length - 1]'(by omega) := lt_of_lt_of_le (hy ▸ hxy) hmon
              have h2 : r[s₁.length - 1]'(by omega) ≤ x := le_trans hle hlast_le
              exact not_lt_of_ge h2 h1
            refine ⟨by simp; omega, ?_⟩
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
              List.getElem_append_right (le_refl s₁.length), Nat.sub_self, List.getElem_singleton]
            by_cases heq : s₁.length = p
            · subst heq; simp [List.getElem_set_self]
            · rw [List.getElem_set_of_ne (Ne.symm heq)]
              exact hprev s₁.length (by omega)
    · intro j hj
      cases hb : (TauCeti.rowBump x r).2 with
      | none =>
        have hall := (TauCeti.rowBump_snd_eq_none_iff x r).mp hb
        revert hj
        rw [TauCeti.rowBump_of_forall_le x r hall]
        intro hj
        by_cases hlt : j < r.length
        · rcases ih.2 j hlt with ⟨s, hs, hinc, hlen, hlast⟩
          exact ⟨s, hs.trans (List.sublist_append_left w [x]), hinc, hlen,
            by rw [List.getElem_append_left hlt]; exact hlast⟩
        · have hjr : j = r.length := by simp at hj; omega
          subst hjr
          by_cases hr0 : r.length = 0
          · refine ⟨[x], List.sublist_append_right w [x], List.pairwise_singleton _ _,
              by simp [hr0], by simp [hr0]⟩
          · have hr_len : ((TauCeti.robinsonSchensted w).1.getD 0 []).length = r.length := rfl
            rcases ih.2 (r.length - 1) (by omega) with ⟨s, hs, hinc, hlen, hlast⟩
            refine ⟨s ++ [x], hs.append (List.Sublist.refl [x]), ?_, by simp [hlen]; omega, ?_⟩
            · rw [List.pairwise_append]
              refine ⟨hinc, List.pairwise_singleton _ _, fun a ha b hb' ↦ ?_⟩
              rw [List.mem_singleton.mp hb']
              rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
              have hle_last : s[idx] ≤ s[r.length - 1]'(by omega) := by
                by_cases heq : idx = r.length - 1
                · subst heq; exact le_rfl
                · exact List.pairwise_iff_getElem.mp hinc idx (r.length - 1) hidx (by omega)
                    (by omega)
              exact le_trans hle_last (hlast ▸ hall _ (List.getElem_mem _))
            · simp [hlen, Nat.sub_add_cancel (by omega : 1 ≤ r.length)]
      | some y =>
        rcases TauCeti.exists_set_of_rowBump_snd_eq_some hb with ⟨p, hp, hset, _, hprev, _⟩
        revert hj
        rw [hset]
        intro hj
        by_cases hjp : j = p
        · rcases hjp with rfl
          by_cases hj0 : j = 0
          · subst hj0
            exact ⟨[x], List.sublist_append_right w [x], List.pairwise_singleton _ _, rfl,
              by simp [List.getElem_set_self]⟩
          · have hr_len : ((TauCeti.robinsonSchensted w).1.getD 0 []).length = r.length := rfl
            rcases ih.2 (j - 1) (by omega) with ⟨s, hs, hinc, hlen, hlast⟩
            refine ⟨s ++ [x], hs.append (List.Sublist.refl [x]), ?_, by simp [hlen]; omega, ?_⟩
            · rw [List.pairwise_append]
              refine ⟨hinc, List.pairwise_singleton _ _, fun a ha b hb' ↦ ?_⟩
              rw [List.mem_singleton.mp hb']
              rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
              have hle_last : s[idx] ≤ s[j - 1]'(by omega) := by
                by_cases heq : idx = j - 1
                · subst heq; exact le_rfl
                · exact List.pairwise_iff_getElem.mp hinc idx (j - 1) hidx (by omega) (by omega)
              exact le_trans hle_last (hlast ▸ hprev (j - 1) (by omega))
            · simp [hlen, Nat.sub_add_cancel (by omega : 1 ≤ j), List.getElem_set_self]
        · have hjr : j < r.length := by simpa using hj
          rcases ih.2 j hjr with ⟨s, hs, hinc, hlen, hlast⟩
          exact ⟨s, hs.trans (List.sublist_append_left w [x]), hinc, hlen,
            by rw [List.getElem_set_of_ne (Ne.symm hjp)]; exact hlast⟩

/-- **Schensted's first-row theorem (bridging to `TauCeti.robinsonSchensted`)**: for any
duplicate-free word `w`, the length of the first row of its Robinson–Schensted insertion tableau
equals `lisLength w`. -/
theorem lisLength_eq_robinsonSchensted_row0 {α : Type*} [LinearOrder α] {w : List α}
    (hnd : w.Nodup) :
    lisLength w = ((TauCeti.robinsonSchensted w).1.getD 0 []).length := by
  have hspec := row0_robinsonSchensted_spec w
  apply le_antisymm
  · rcases exists_lis_sublist w with ⟨s, hs, hinc, hlen⟩
    rw [← hlen]
    by_cases hs0 : s.length = 0
    · omega
    · exact (hspec.1 s hs (hinc.imp le_of_lt) (by omega)).1
  · by_cases hr0 : ((TauCeti.robinsonSchensted w).1.getD 0 []).length = 0
    · omega
    · rcases hspec.2 (((TauCeti.robinsonSchensted w).1.getD 0 []).length - 1) (by omega) with
        ⟨s, hs, hinc, hlen, _⟩
      have hs_nd : s.Nodup := hnd.sublist hs
      have hstrict : s.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hle := List.pairwise_iff_getElem.mp hinc i j hi hj hij
        have hne : s[i] ≠ s[j] := fun heq ↦ by
          have hinj := List.nodup_iff_injective_getElem.mp hs_nd
          have hfeq : (⟨i, hi⟩ : Fin s.length) = ⟨j, hj⟩ := hinj heq
          have hv := congrArg Fin.val hfeq
          dsimp only at hv; omega
        exact lt_of_le_of_ne hle hne
      have := length_le_lisLength hs hstrict
      omega

end RobinsonSchenstedBridge

/-! ### Part 3: Tie-Breaking Rank Compression -/

section TieBreak

/-- Tie-broken comparison key `(a i, dual i)` that strictly orders equal elements in reverse index
order so that equal values can never form a strictly increasing subsequence. -/
def tieBreakKey {α : Type*} {n : ℕ} (a : Fin n → α) (i : Fin n) :
    Lex (α × OrderDual (Fin n)) :=
  toLex (a i, OrderDual.toDual i)

/-- `tieBreakKey a` is injective for every sequence `a`. -/
theorem tieBreakKey_injective {α : Type*} {n : ℕ} (a : Fin n → α) :
    Function.Injective (tieBreakKey a) := by
  intro i j h
  have h2 := congrArg (fun x ↦ OrderDual.ofDual (ofLex x).2) h
  simpa [tieBreakKey] using h2

/-- For `i < j`, `tieBreakKey a i < tieBreakKey a j` iff `a i < a j`. -/
theorem tieBreakKey_lt_iff_of_lt {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    {i j : Fin n} (hij : i < j) :
    tieBreakKey a i < tieBreakKey a j ↔ a i < a j := by
  simp only [tieBreakKey, Prod.Lex.toLex_lt_toLex]
  have hnot : ¬ OrderDual.toDual i < OrderDual.toDual j :=
    not_lt_of_gt (OrderDual.toDual_lt_toDual.mpr hij)
  simp [hnot]

/-- The permutation `tieBreakRank a : Equiv.Perm (Fin n)` assigning each index `i` its rank
`#{k | tieBreakKey a k < tieBreakKey a i}` in the tie-broken sorted order. -/
noncomputable def tieBreakRank {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦
      ⟨(Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i).card, by
        have hss : (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i) ⊂
            Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
          have hmem : i ∈ Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i := by
            rw [heq]; exact Finset.mem_univ i
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hlt := Finset.card_lt_card hss
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        exact hlt⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨by
      intro i j hij
      have hcard : (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i).card =
          (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a j).card :=
        congrArg Fin.val hij
      rcases lt_trichotomy (tieBreakKey a i) (tieBreakKey a j) with hlt | heq | hgt
      · exfalso
        have hss : (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i) ⊂
            (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a j) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro k hk
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hlt⟩
        exact absurd hcard (ne_of_lt (Finset.card_lt_card hss))
      · exact tieBreakKey_injective a heq
      · exfalso
        have hss : (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a j) ⊂
            (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
              fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro k hk
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hgt⟩
        exact absurd hcard.symm (ne_of_lt (Finset.card_lt_card hss)), rfl⟩)

/-- `tieBreakRank a` preserves the strict order of `tieBreakKey a`. -/
theorem tieBreakRank_lt_iff {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α) (i j : Fin n) :
    tieBreakRank a i < tieBreakRank a j ↔ tieBreakKey a i < tieBreakKey a j := by
  have hmono : ∀ u v : Fin n, tieBreakKey a u < tieBreakKey a v →
      tieBreakRank a u < tieBreakRank a v := by
    intro u v huv
    change (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a u).card <
      (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a v).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 huv⟩
  constructor
  · intro hlt
    rcases lt_trichotomy (tieBreakKey a i) (tieBreakKey a j) with h | heq | hgt
    · exact h
    · rw [tieBreakKey_injective a heq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hmono j i hgt)) (lt_irrefl _)
  · exact hmono i j

/-- `tieBreakRank a` preserves `lisLength` on EVERY subsegment `[l, r)` simultaneously. -/
theorem lisLength_subseg_tieBreakRank {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    (l r : ℕ) :
    lisLength (((List.ofFn a).drop l).take (r - l)) =
      lisLength (((List.ofFn (tieBreakRank a)).drop l).take (r - l)) := by
  refine lisLength_congr_order (by simp) fun i j hi hj hij ↦ ?_
  have hi' : l + i < n := by simp at hi; omega
  have hj' : l + j < n := by simp at hj; omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [tieBreakRank_lt_iff, tieBreakKey_lt_iff_of_lt a (show (⟨l + i, hi'⟩ : Fin n) < ⟨l + j, hj'⟩
    from Nat.add_lt_add_left hij l)]

/-- Any permutation whose values are ordered identically to `tieBreakKey a` equals
`tieBreakRank a`. -/
theorem eq_tieBreakRank_of_lt_iff {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    (π : Equiv.Perm (Fin n))
    (hord : ∀ i j : Fin n, π i < π j ↔ tieBreakKey a i < tieBreakKey a j) :
    π = tieBreakRank a := by
  ext i
  change (π i).val = (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i).card
  have hset : (Finset.univ.filter fun k : Fin n ↦ tieBreakKey a k < tieBreakKey a i) =
      Finset.univ.filter fun k : Fin n ↦ (π k).val < (π i).val := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hord k i).symm
  rw [hset]
  have hbij : (Finset.univ.filter fun k : Fin n ↦ (π k).val < (π i).val).card =
      (Finset.range (π i).val).card := by
    refine Finset.card_bij (fun k _ ↦ (π k).val) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact π.injective (Fin.ext h)
    · intro v hv
      have hlt := Finset.mem_range.mp hv
      refine ⟨π.symm ⟨v, lt_trans hlt (π i).isLt⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hlt
  rw [hbij, Finset.card_range]

end TieBreak

/-! ### Part 4: Tiskin's Semi-Local LIS Identity -/

section TiskinLIS

/-- Elementary upper-triangular sub-permutation matrix deleting the single diagonal entry `(p, p)`
from the `n × n` identity matrix. -/
def elemLISMat (n : ℕ) (p : Fin n) : Fin n ≃. Fin n where
  toFun r := if r = p then none else some r
  invFun c := if c = p then none else some c
  inv r c := by split_ifs <;> simp_all [eq_comm]

/-- Evaluation formula for `elemLISMat n p`. -/
theorem elemLISMat_apply (n : ℕ) (p r : Fin n) :
    elemLISMat n p r = if r = p then none else some r := by
  simp [elemLISMat]

/-- `elemLISMat n p` is upper-triangular. -/
theorem isUpperTriangular_elemLISMat (n : ℕ) (p : Fin n) :
    IsUpperTriangular (elemLISMat n p) := by
  rw [isUpperTriangular_iff]
  intro r c hrc
  change (if r = p then none else some r) = some c at hrc
  by_cases h : r = p
  · simp [h] at hrc
  · simp only [h, ↓reduceIte, Option.some.injEq] at hrc
    rw [hrc]

/-- Exact distribution matrix of `elemLISMat n p`: for `i ≤ j`, it equals
`(j - i) - [i ≤ p < j]`, and for `j ≤ i` it equals `0`. -/
theorem distMatrix_elemLISMat (n : ℕ) (p : Fin n) (i j : Fin (n + 1)) :
    distMatrix ((elemLISMat n p).toMatrix : Matrix (Fin n) (Fin n) ℕ) i j =
      if i.val ≤ j.val then
        (j.val - i.val) - if i.val ≤ p.val ∧ p.val < j.val then 1 else 0
      else 0 := by
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ↓reduceIte]
    simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def, elemLISMat,
      PEquiv.coe_mk_apply]
    have hrow : ∀ r : Fin n,
        (∑ c : Fin n,
          if i.val ≤ r.val ∧ c.val < j.val then
            (if (if r = p then none else some r) = some c then 1 else 0) else 0) =
        if i.val ≤ r.val ∧ r.val < j.val ∧ r ≠ p then 1 else 0 := fun r ↦ by
      by_cases hrp : r = p
      · subst hrp; simp
      · simp only [hrp, ↓reduceIte, Option.some.injEq]
        have h1 : ∀ c : Fin n,
            (if i.val ≤ r.val ∧ c.val < j.val then (if r = c then 1 else 0) else 0) =
            if c = r then (if i.val ≤ r.val ∧ r.val < j.val then 1 else 0) else 0 := fun c ↦ by
          by_cases h : c = r
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ r]; simp [hrp]
    simp_rw [hrow]; rw [Finset.sum_boole, Nat.cast_id]
    let S := Finset.univ.filter fun r : Fin n ↦ i.val ≤ r.val ∧ r.val < j.val
    have hS : S.card = j.val - i.val := by
      have hbij : S.card = (Finset.Ico i.val j.val).card := by
        refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro v hv
          rcases Finset.mem_Ico.mp hv with ⟨h1, h2⟩
          exact ⟨⟨v, lt_of_lt_of_le h2 (Nat.le_of_lt_succ j.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hfilt : (Finset.univ.filter fun r : Fin n ↦ i.val ≤ r.val ∧ r.val < j.val ∧ r ≠ p) =
        S.erase p := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
      tauto
    rw [hfilt]
    by_cases hp : i.val ≤ p.val ∧ p.val < j.val
    · have hpmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [Finset.card_erase_of_mem hpmem, hS]; simp [hp]
    · have hpnot : p ∉ S := fun h ↦ hp (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem hpnot, hS]; simp [hp]
  · simp only [hij, ↓reduceIte]
    exact distMatrix_eq_zero_of_isUpperTriangular (isUpperTriangular_elemLISMat n p)
      (show j ≤ i by change j.val ≤ i.val; omega)

/-- Tiskin's value-interval sub-permutation matrix for a permutation `π : Equiv.Perm (Fin n)`:
the `boxdot` product of `elemLISMat n (π.symm v)` over `v ∈ [lo, lo + len)`. -/
def intervalLISMat {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (lo len : ℕ) → lo + len ≤ n → Fin n ≃. Fin n
  | _, 0, _ => PEquiv.refl (Fin n)
  | lo, len + 1, h =>
    boxdot (intervalLISMat π lo len (by omega)) (elemLISMat n (π.symm ⟨lo + len, by omega⟩))

/-- A unit-length interval `intervalLISMat π lo 1 h` equals `elemLISMat n (π.symm ⟨lo, _⟩)`. -/
theorem intervalLISMat_one {n : ℕ} (π : Equiv.Perm (Fin n)) (lo : ℕ) (h : lo + 1 ≤ n) :
    intervalLISMat π lo 1 h = elemLISMat n (π.symm ⟨lo, by omega⟩) := by
  change boxdot (PEquiv.refl (Fin n)) (elemLISMat n (π.symm ⟨lo + 0, by omega⟩)) = _
  rw [boxdot_refl_left]; congr 2

/-- `intervalLISMat` splits multiplicatively across adjacent value intervals. -/
theorem intervalLISMat_add {n : ℕ} (π : Equiv.Perm (Fin n)) (lo len₁ len₂ : ℕ)
    (h : lo + (len₁ + len₂) ≤ n) :
    boxdot (intervalLISMat π lo len₁ (by omega)) (intervalLISMat π (lo + len₁) len₂ (by omega)) =
      intervalLISMat π lo (len₁ + len₂) h := by
  induction len₂ with
  | zero =>
    simp only [intervalLISMat, Nat.add_zero]
    exact boxdot_refl_right _
  | succ len₂ ih =>
    have hidx : (⟨lo + len₁ + len₂, by omega⟩ : Fin n) = ⟨lo + (len₁ + len₂), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    change boxdot (intervalLISMat π lo len₁ (by omega))
        (boxdot (intervalLISMat π (lo + len₁) len₂ (by omega))
          (elemLISMat n (π.symm ⟨lo + len₁ + len₂, by omega⟩))) =
      boxdot (intervalLISMat π lo (len₁ + len₂) (by omega))
        (elemLISMat n (π.symm ⟨lo + (len₁ + len₂), by omega⟩))
    rw [← boxdot_assoc, ih (by omega), hidx]

/-- `intervalLISMat π lo len h` is upper-triangular. -/
theorem isUpperTriangular_intervalLISMat {n : ℕ} (π : Equiv.Perm (Fin n)) (lo len : ℕ)
    (h : lo + len ≤ n) : IsUpperTriangular (intervalLISMat π lo len h) := by
  induction len with
  | zero =>
    rw [isUpperTriangular_iff]
    intro r c hrc
    simp only [intervalLISMat, PEquiv.refl_apply, Option.some.injEq] at hrc
    rw [hrc]
  | succ len ih =>
    exact isUpperTriangular_boxdot (ih (by omega)) (isUpperTriangular_elemLISMat n _)

/-- Every index `r` whose value `π r` lies outside `[lo, lo + len)` is fixed by
`intervalLISMat π lo len h`. -/
theorem intervalLISMat_eq_some_of_not_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (lo len : ℕ)
    (h : lo + len ≤ n) (r : Fin n) (hout : ¬ (lo ≤ (π r).val ∧ (π r).val < lo + len)) :
    intervalLISMat π lo len h r = some r := by
  induction len with
  | zero => simp [intervalLISMat]
  | succ len ih =>
    have h1 : intervalLISMat π lo len (by omega) r = some r := ih (by omega) (by omega)
    have hne : r ≠ π.symm ⟨lo + len, by omega⟩ := by
      intro heq
      have := congrArg π heq
      simp only [Equiv.apply_symm_apply] at this
      have hval : (π r).val = lo + len := congrArg Fin.val this
      omega
    have h2 : elemLISMat n (π.symm ⟨lo + len, by omega⟩) r = some r := by
      simp [elemLISMat, hne]
    -- Use `boxdot_upperTriangular_restrict` on the complement of `{r}`!
    let emb : Fin (n - 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun x : Fin (n - 1) ↦
          if hlt : x.val < r.val then ⟨x.val, lt_trans hlt r.isLt⟩
          else ⟨x.val + 1, by have := x.isLt; have := r.isLt; omega⟩)
        (fun x y hxy ↦ by
          dsimp only
          split_ifs with hx hy hy <;> simp only [Fin.lt_def] <;> omega)
    have hr_not : r ∉ Set.range emb := by
      rintro ⟨x, hx⟩
      have hval : (if x.val < r.val then x.val else x.val + 1) = r.val := by
        have hv := congrArg Fin.val hx
        change (if hlt : x.val < r.val then (⟨x.val, _⟩ : Fin n) else ⟨x.val + 1, _⟩).val = r.val
          at hv
        split_ifs at hv <;> simpa [*] using hv
      split_ifs at hval <;> omega
    have hmem_emb : ∀ u : Fin n, u ≠ r → u ∈ Set.range emb := fun u hu ↦ by
      by_cases hlt : u.val < r.val
      · refine ⟨⟨u.val, by have := r.isLt; omega⟩, Fin.ext ?_⟩
        change (if h : u.val < r.val then (⟨u.val, _⟩ : Fin n) else _).val = u.val
        simp [hlt]
      · refine ⟨⟨u.val - 1, by have := u.isLt; have := Fin.val_ne_of_ne hu; omega⟩, Fin.ext ?_⟩
        have hgt : r.val < u.val := by have := Fin.val_ne_of_ne hu; omega
        have hnot : ¬ u.val - 1 < r.val := by omega
        change (if h : u.val - 1 < r.val then _ else (⟨u.val - 1 + 1, _⟩ : Fin n)).val = u.val
        simp [hnot]; omega
    let restr : (Fin n ≃. Fin n) → (∀ u, u ∉ Set.range emb → u = r) →
        (f : Fin n ≃. Fin n) → (f r = some r) → Fin (n - 1) ≃. Fin (n - 1) :=
      fun _ _ f hfr ↦
        { toFun := fun x ↦
            (f (emb x)).bind fun y ↦
              Fin.find? (fun y' : Fin (n - 1) ↦ decide (emb y' = y))
          invFun := fun y ↦
            (f.symm (emb y)).bind fun x ↦
              Fin.find? (fun x' : Fin (n - 1) ↦ decide (emb x' = x))
          inv := fun x y ↦ by
            have hfind : ∀ u v, Fin.find? (fun z : Fin (n - 1) ↦ decide (emb z = u)) = some v ↔
                emb v = u := fun u v ↦ by
              rw [fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
                emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)),
                decide_eq_true_eq]
            simp only [Option.bind_eq_some_iff, hfind]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ⟨emb y, f.eq_some_iff.mp ha, rfl⟩
            · rintro ⟨b, hb, rfl⟩; exact ⟨emb x, f.eq_some_iff.mpr hb, rfl⟩ }
    have hnot_eq : ∀ u, u ∉ Set.range emb → u = r := fun u hu ↦ by
      by_contra hne'; exact hu (hmem_emb u hne')
    let A := intervalLISMat π lo len (by omega)
    let B := elemLISMat n (π.symm ⟨lo + len, by omega⟩)
    let A' := restr A hnot_eq A h1
    let B' := restr B hnot_eq B h2
    have hfind : ∀ u v, Fin.find? (fun z : Fin (n - 1) ↦ decide (emb z = u)) = some v ↔
        emb v = u := fun u v ↦ by
      rw [fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
        emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)),
        decide_eq_true_eq]
    have hA_in : ∀ r' c', A (emb r') = some (emb c') ↔ A' r' = some c' := fun r' c' ↦ by
      simp only [A', restr, PEquiv.coe_mk_apply, Option.bind_eq_some_iff, hfind]
      constructor
      · intro hA; exact ⟨emb c', hA, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    have hB_in : ∀ r' c', B (emb r') = some (emb c') ↔ B' r' = some c' := fun r' c' ↦ by
      simp only [B', restr, PEquiv.coe_mk_apply, Option.bind_eq_some_iff, hfind]
      constructor
      · intro hB; exact ⟨emb c', hB, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    have hres := boxdot_upperTriangular_restrict emb A B A' B'
      (isUpperTriangular_intervalLISMat π lo len (by omega))
      (isUpperTriangular_elemLISMat n _)
      (fun u hu ↦ by rw [hnot_eq u hu]; exact h1)
      (fun u hu ↦ by rw [hnot_eq u hu]; exact h2)
      hA_in hB_in
    exact hres.1 r hr_not

/-- Length of the longest strictly increasing subsequence of `π` restricted to positions `[i, j)`
and values `< k`. -/
def lisLengthBounded {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : ℕ) : ℕ :=
  lisLength ((((List.ofFn π).drop i).take (j - i)).filter fun x : Fin n ↦ decide (x.val < k))

private lemma lisLengthBounded_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : ℕ) :
    lisLengthBounded π i j 0 = 0 := by
  unfold lisLengthBounded
  have hnil : ((((List.ofFn π).drop i).take (j - i)).filter fun x : Fin n ↦ decide (x.val < 0)) =
      [] := List.filter_eq_nil_iff.mpr fun _ _ ↦ by simp
  rw [hnil, lisLength_nil]

private lemma lisLengthBounded_n {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : ℕ) :
    lisLengthBounded π i j n = lisLength (((List.ofFn π).drop i).take (j - i)) := by
  unfold lisLengthBounded
  have hall : ((((List.ofFn π).drop i).take (j - i)).filter fun x : Fin n ↦ decide (x.val < n)) =
      ((List.ofFn π).drop i).take (j - i) :=
    List.filter_eq_self.mpr fun x _ ↦ decide_eq_true x.isLt
  rw [hall]

private lemma lisLengthBounded_le_sub {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : ℕ) :
    lisLengthBounded π i j k ≤ j - i := by
  refine le_trans (lisLength_le_length _) (le_trans (List.length_filter_le _ _) ?_)
  simp

private lemma lisLengthBounded_mono_right {n : ℕ} (π : Equiv.Perm (Fin n)) {i j₁ j₂ k : ℕ}
    (hj : j₁ ≤ j₂) : lisLengthBounded π i j₁ k ≤ lisLengthBounded π i j₂ k := by
  unfold lisLengthBounded
  refine lisLength_mono_sublist (List.Sublist.filter _ ?_)
  have h1 : j₁ - i ≤ j₂ - i := Nat.sub_le_sub_right hj i
  have hsplit : (((List.ofFn π).drop i).take (j₂ - i)) =
      (((List.ofFn π).drop i).take (j₁ - i)) ++
        ((((List.ofFn π).drop i).take (j₂ - i)).drop (j₁ - i)) := by
    have htake : ((((List.ofFn π).drop i).take (j₂ - i)).take (j₁ - i)) =
        ((List.ofFn π).drop i).take (j₁ - i) := by
      rw [List.take_take, min_eq_left h1]
    conv_lhs => rw [← List.take_append_drop (j₁ - i) (((List.ofFn π).drop i).take (j₂ - i))]
    rw [htake]
  rw [hsplit]
  exact List.sublist_append_left _ _

private lemma lisLengthBounded_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {i j k : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) (hk : k < n) :
    let p := (π.symm ⟨k, hk⟩).val
    lisLengthBounded π i j (k + 1) =
      if i ≤ p ∧ p < j then max (lisLengthBounded π i j k) (lisLengthBounded π i p k + 1)
      else lisLengthBounded π i j k := by
  intro p
  let seg : List (Fin n) := ((List.ofFn π).drop i).take (j - i)
  have hseg_len : seg.length = j - i := by simp [seg]; omega
  have hseg_get : ∀ (t : ℕ) (ht : t < seg.length),
      seg[t] = π ⟨i + t, by omega⟩ := fun t ht ↦ by
    simp [seg]
  have hp_val : π ⟨p, (π.symm ⟨k, hk⟩).isLt⟩ = ⟨k, hk⟩ := by
    change π (π.symm ⟨k, hk⟩) = ⟨k, hk⟩; exact π.apply_symm_apply _
  have hp_uniq : ∀ u : Fin n, (π u).val = k → u.val = p := fun u hu ↦ by
    have h1 : π u = ⟨k, hk⟩ := Fin.ext hu
    have h2 : u = π.symm ⟨k, hk⟩ := by rw [← h1, Equiv.symm_apply_apply]
    exact congrArg Fin.val h2
  have hsub_char : ∀ (q : ℕ) (hq : q ≤ n) (hiq : i ≤ q) (m : ℕ) (len : ℕ),
      (∃ s : List (Fin n),
        s <+ ((((List.ofFn π).drop i).take (q - i)).filter fun x ↦ decide (x.val < m)) ∧
        s.Pairwise (· < ·) ∧ s.length = len) ↔
      ∃ f : Fin len ↪o Fin n,
        (∀ t, i ≤ (f t).val ∧ (f t).val < q) ∧
        (∀ t, (π (f t)).val < m) ∧
        (∀ a b, a < b → (π (f a)).val < (π (f b)).val) := by
    intro q hq hiq m len
    constructor
    · rintro ⟨s, hs, hinc, rfl⟩
      have hsub : s <+ ((List.ofFn π).drop i).take (q - i) := hs.trans (List.filter_sublist)
      have hall : ∀ x ∈ s, x.val < m := fun x hx ↦
        of_decide_eq_true (List.mem_filter.mp (hs.subset hx)).2
      rcases exists_orderEmb_of_sublist hsub with ⟨g, hg⟩
      have hlen_tq : (((List.ofFn π).drop i).take (q - i)).length = q - i := by simp; omega
      let f : Fin s.length ↪o Fin n :=
        OrderEmbedding.ofStrictMono
          (fun t ↦ ⟨i + (g t).val, by have := (g t).isLt; omega⟩)
          (fun a b hab ↦ Nat.add_lt_add_left (g.strictMono hab) i)
      refine ⟨f, fun t ↦ ⟨show i ≤ i + (g t).val by omega,
          show i + (g t).val < q by have := (g t).isLt; omega⟩, fun t ↦ ?_,
        fun a b hab ↦ ?_⟩
      · have hpi : π (f t) = s[t.val] := by
          have := hg t; simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] at this
          exact this.symm
        rw [hpi]; exact hall _ (List.getElem_mem _)
      · have ha : π (f a) = s[a.val] := by
          have := hg a; simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] at this
          exact this.symm
        have hb : π (f b) = s[b.val] := by
          have := hg b; simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] at this
          exact this.symm
        rw [ha, hb]; exact List.pairwise_iff_getElem.mp hinc a.val b.val a.isLt b.isLt hab
    · rintro ⟨f, hpos, hval, hinc⟩
      let segq := ((List.ofFn π).drop i).take (q - i)
      have hlen_tq : segq.length = q - i := by simp [segq]; omega
      let g : Fin len ↪o Fin segq.length :=
        OrderEmbedding.ofStrictMono
          (fun t ↦ ⟨(f t).val - i, by have := hpos t; omega⟩)
          (fun a b hab ↦ by
            have ha := hpos a; have hb := hpos b; have hlt := f.strictMono hab
            change (f a).val - i < (f b).val - i; omega)
      let s : List (Fin n) := List.ofFn fun t : Fin len ↦ segq[(g t).val]
      have hs_eq : ∀ t : Fin len, segq[(g t).val] = π (f t) := fun t ↦ by
        simp only [segq, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        congr 1; apply Fin.ext
        have hgt : (g t).val = (f t).val - i := rfl
        have := (hpos t).1; dsimp only []; rw [hgt]; omega
      have hs_sub : s <+ segq := sublist_of_orderEmb segq g
      have hs_filt : s <+ segq.filter (fun x : Fin n ↦ decide (x.val < m)) := by
        have h1 : s = s.filter (fun x : Fin n ↦ decide (x.val < m)) := by
          symm; refine List.filter_eq_self.mpr fun x hx ↦ ?_
          rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
          rw [hs_eq t]; exact decide_eq_true (hval t)
        rw [h1]; exact hs_sub.filter _
      refine ⟨s, hs_filt, ?_, by simp [s]⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [s, List.getElem_ofFn, hs_eq]
      exact hinc ⟨a, by simpa [s] using ha⟩ ⟨b, by simpa [s] using hb⟩ hab
  apply le_antisymm
  · rcases exists_lis_sublist
      ((((List.ofFn π).drop i).take (j - i)).filter fun x : Fin n ↦ decide (x.val < k + 1)) with
      ⟨s, hs, hinc, hlen⟩
    change s.length = lisLengthBounded π i j (k + 1) at hlen
    rw [← hlen]
    rcases (hsub_char j hj hij (k + 1) s.length).mp ⟨s, hs, hinc, rfl⟩ with ⟨f, hpos, hval, hstr⟩
    by_cases hex : ∃ t : Fin s.length, (π (f t)).val = k
    · rcases hex with ⟨t₀, ht₀⟩
      have hfp : (f t₀).val = p := hp_uniq (f t₀) ht₀
      have hp_in : i ≤ p ∧ p < j := hfp ▸ hpos t₀
      simp only [hp_in, and_self, ↓reduceIte]
      have ht₀_last : t₀.val + 1 = s.length := by
        by_contra hne
        have hlt : t₀.val + 1 < s.length := by have := t₀.isLt; omega
        have h1 := hstr t₀ ⟨t₀.val + 1, hlt⟩ (by change t₀.val < t₀.val + 1; omega)
        have h2 := hval ⟨t₀.val + 1, hlt⟩
        omega
      let f' : Fin t₀.val ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun t ↦ f ⟨t.val, lt_trans t.isLt t₀.isLt⟩)
          (fun a b hab ↦ f.strictMono hab)
      have hf'_pos : ∀ t : Fin t₀.val, i ≤ (f' t).val ∧ (f' t).val < p := fun t ↦
        ⟨(hpos _).1, hfp ▸ f.strictMono (show (⟨t.val, _⟩ : Fin s.length) < t₀ from t.isLt)⟩
      have hf'_val : ∀ t : Fin t₀.val, (π (f' t)).val < k := fun t ↦
        ht₀ ▸ hstr ⟨t.val, lt_trans t.isLt t₀.isLt⟩ t₀ t.isLt
      rcases (hsub_char p (by omega) hp_in.1 k t₀.val).mpr
        ⟨f', hf'_pos, hf'_val, fun a b hab ↦ hstr _ _ hab⟩ with ⟨s', hs', hinc', hlen'⟩
      have hle' := length_le_lisLength hs' hinc'
      change s'.length ≤ lisLengthBounded π i p k at hle'
      rw [hlen'] at hle'
      exact le_trans (by omega : s.length ≤ lisLengthBounded π i p k + 1) (le_max_right _ _)
    · push Not at hex
      have hval' : ∀ t, (π (f t)).val < k := fun t ↦ by
        have h1 := hval t; have h2 := hex t; omega
      rcases (hsub_char j hj hij k s.length).mpr ⟨f, hpos, hval', hstr⟩ with ⟨s', hs', hinc', hlen'⟩
      have hle' := length_le_lisLength hs' hinc'
      change s'.length ≤ lisLengthBounded π i j k at hle'
      rw [hlen'] at hle'
      split_ifs
      · exact le_trans hle' (le_max_left _ _)
      · exact hle'
  · have hle_k : lisLengthBounded π i j k ≤ lisLengthBounded π i j (k + 1) := by
      rcases exists_lis_sublist
        ((((List.ofFn π).drop i).take (j - i)).filter fun x : Fin n ↦ decide (x.val < k)) with
        ⟨s, hs, hinc, hlen⟩
      rcases (hsub_char j hj hij k s.length).mp ⟨s, hs, hinc, rfl⟩ with ⟨f, hpos, hval, hstr⟩
      rcases (hsub_char j hj hij (k + 1) s.length).mpr
        ⟨f, hpos, fun t ↦ Nat.lt_succ_of_lt (hval t), hstr⟩ with ⟨s', hs', hinc', hlen'⟩
      have := length_le_lisLength hs' hinc'
      change s'.length ≤ lisLengthBounded π i j (k + 1) at this
      change s.length = lisLengthBounded π i j k at hlen
      omega
    split_ifs with hp_in
    · refine max_le hle_k ?_
      rcases exists_lis_sublist
        ((((List.ofFn π).drop i).take (p - i)).filter fun x : Fin n ↦ decide (x.val < k)) with
        ⟨s, hs, hinc, hlen⟩
      change s.length = lisLengthBounded π i p k at hlen
      rcases (hsub_char p (by omega) hp_in.1 k s.length).mp ⟨s, hs, hinc, rfl⟩ with
        ⟨f, hpos, hval, hstr⟩
      let f' : Fin (s.length + 1) ↪o Fin n :=
        OrderEmbedding.ofStrictMono
          (fun t ↦ if hlt : t.val < s.length then f ⟨t.val, hlt⟩ else ⟨p, (π.symm ⟨k, hk⟩).isLt⟩)
          (fun a b hab ↦ by
            by_cases ha : a.val < s.length <;> by_cases hb : b.val < s.length
            · simp only [ha, hb, ↓reduceDIte]; exact f.strictMono hab
            · simp only [ha, hb, ↓reduceDIte]; exact (hpos ⟨a.val, ha⟩).2
            · exfalso; have := b.isLt; omega
            · exfalso; have := a.isLt; have := b.isLt; omega)
      have hf'_apply : ∀ t : Fin (s.length + 1),
          f' t = if hlt : t.val < s.length then f ⟨t.val, hlt⟩ else ⟨p, (π.symm ⟨k, hk⟩).isLt⟩ :=
        fun _ ↦ rfl
      have hf'_pos : ∀ t, i ≤ (f' t).val ∧ (f' t).val < j := fun t ↦ by
        rw [hf'_apply]
        split_ifs with ht
        · exact ⟨(hpos ⟨t.val, ht⟩).1, lt_trans (hpos ⟨t.val, ht⟩).2 hp_in.2⟩
        · exact hp_in
      have hf'_val : ∀ t, (π (f' t)).val < k + 1 := fun t ↦ by
        rw [hf'_apply]
        split_ifs with ht
        · exact Nat.lt_succ_of_lt (hval ⟨t.val, ht⟩)
        · rw [hp_val]; exact Nat.lt_succ_self k
      have hf'_str : ∀ a b, a < b → (π (f' a)).val < (π (f' b)).val := fun a b hab ↦ by
        rw [hf'_apply, hf'_apply]
        by_cases ha : a.val < s.length <;> by_cases hb : b.val < s.length
        · simp only [ha, hb, ↓reduceDIte]; exact hstr _ _ hab
        · simp only [ha, hb, ↓reduceDIte]; rw [hp_val]; exact hval ⟨a.val, ha⟩
        · exfalso; have := b.isLt; omega
        · exfalso; have := a.isLt; have := b.isLt; omega
      rcases (hsub_char j hj hij (k + 1) (s.length + 1)).mpr
        ⟨f', hf'_pos, hf'_val, hf'_str⟩ with ⟨s', hs', hinc', hlen'⟩
      have := length_le_lisLength hs' hinc'
      change s'.length ≤ lisLengthBounded π i j (k + 1) at this
      omega
    · exact hle_k

/-- Core inductive identity for Tiskin's semi-local LIS matrix: for all `k ≤ n` and `i ≤ j`,
`distMatrix (intervalLISMat π 0 k hk) i j + lisLengthBounded π i j k = j - i`. -/
theorem distMatrix_prefixLISMat {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    distMatrix ((intervalLISMat π 0 k (by omega)).toMatrix : Matrix (Fin n) (Fin n) ℕ) i j +
      lisLengthBounded π i.val j.val k = j.val - i.val := by
  induction k generalizing i j with
  | zero =>
    rw [lisLengthBounded_zero, Nat.add_zero]
    simp only [intervalLISMat, distMatrix_eq_sum, PEquiv.toMatrix_apply, PEquiv.refl_apply,
      Option.mem_def, Option.some.injEq]
    have hrow : ∀ r : Fin n,
        (∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val then (if r = c then 1 else 0) else 0) =
        if i.val ≤ r.val ∧ r.val < j.val then 1 else 0 := fun r ↦ by
      have h1 : ∀ c : Fin n,
          (if i.val ≤ r.val ∧ c.val < j.val then (if r = c then 1 else 0) else 0) =
          if c = r then (if i.val ≤ r.val ∧ r.val < j.val then 1 else 0) else 0 := fun c ↦ by
        by_cases h : c = r
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ r]; simp
    simp_rw [hrow]; rw [Finset.sum_boole, Nat.cast_id]
    have hbij : (Finset.univ.filter fun r : Fin n ↦ i.val ≤ r.val ∧ r.val < j.val).card =
        (Finset.Ico i.val j.val).card := by
      refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro v hv
        rcases Finset.mem_Ico.mp hv with ⟨h1, h2⟩
        exact ⟨⟨v, lt_of_lt_of_le h2 (Nat.le_of_lt_succ j.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  | succ k ih =>
    let p : Fin n := π.symm ⟨0 + k, by omega⟩
    let Dk := distMatrix ((intervalLISMat π 0 k (by omega)).toMatrix : Matrix (Fin n) (Fin n) ℕ)
    let Ep := distMatrix ((elemLISMat n p).toMatrix : Matrix (Fin n) (Fin n) ℕ)
    have hstep : distMatrix ((intervalLISMat π 0 (k + 1) (by omega)).toMatrix :
        Matrix (Fin n) (Fin n) ℕ) i j = minPlusProd Dk Ep i j := by
      change distMatrix ((boxdot (intervalLISMat π 0 k (by omega)) (elemLISMat n p)).toMatrix :
        Matrix (Fin n) (Fin n) ℕ) i j = _
      rw [distMatrix_boxdot]
    rw [hstep]
    have hLk_succ := lisLengthBounded_succ π (show i.val ≤ j.val from hij)
      (Nat.le_of_lt_succ j.isLt) (by omega : k < n)
    have hp_eq : (π.symm ⟨k, by omega⟩).val = p.val := by simp [p]
    rw [hp_eq] at hLk_succ
    have hle_j :
        minPlusProd Dk Ep i j + lisLengthBounded π i.val j.val (k + 1) ≤ j.val - i.val := by
      rw [hLk_succ]
      split_ifs with hp_in
      · have h1 : minPlusProd Dk Ep i j ≤ Dk i j + Ep j j := minPlusProd_le Dk Ep i j j
        have hEp_jj : Ep j j = 0 := by simp [Ep, distMatrix_elemLISMat]
        have hDk_ij : Dk i j + lisLengthBounded π i.val j.val k = j.val - i.val :=
          ih (by omega) i j hij
        have hbound1 : minPlusProd Dk Ep i j + lisLengthBounded π i.val j.val k ≤
            j.val - i.val := by omega
        let pFin : Fin (n + 1) := ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
        have h2 : minPlusProd Dk Ep i j ≤ Dk i pFin + Ep pFin j := minPlusProd_le Dk Ep i pFin j
        have hEp_pj : Ep pFin j = j.val - p.val - 1 := by
          simp [Ep, distMatrix_elemLISMat, pFin, le_of_lt hp_in.2, hp_in.2]
        have hDk_ip : Dk i pFin + lisLengthBounded π i.val p.val k = p.val - i.val :=
          ih (by omega) i pFin (show i ≤ pFin from hp_in.1)
        have hbound2 : minPlusProd Dk Ep i j + (lisLengthBounded π i.val p.val k + 1) ≤
            j.val - i.val := by
          have hlb := lisLengthBounded_le_sub π i.val p.val k
          omega
        rcases le_total (lisLengthBounded π i.val j.val k)
            (lisLengthBounded π i.val p.val k + 1) with hle | hle
        · rw [max_eq_right hle]; exact hbound2
        · rw [max_eq_left hle]; exact hbound1
      · have h1 : minPlusProd Dk Ep i j ≤ Dk i j + Ep j j := minPlusProd_le Dk Ep i j j
        have hEp_jj : Ep j j = 0 := by simp [Ep, distMatrix_elemLISMat]
        have hDk_ij : Dk i j + lisLengthBounded π i.val j.val k = j.val - i.val :=
          ih (by omega) i j hij
        omega
    have hge_j :
        j.val - i.val ≤ minPlusProd Dk Ep i j + lisLengthBounded π i.val j.val (k + 1) := by
      rcases exists_eq_minPlusProd Dk Ep i j with ⟨t, ht⟩
      rw [ht, hLk_succ]
      by_cases hti : t.val < i.val
      · have hEp_tj :
            Ep t j = (j.val - t.val) - if t.val ≤ p.val ∧ p.val < j.val then 1 else 0 := by
          simp [Ep, distMatrix_elemLISMat, show t.val ≤ j.val by have : i.val ≤ j.val := hij; omega]
        have hEp_ij :
            Ep i j = (j.val - i.val) - if i.val ≤ p.val ∧ p.val < j.val then 1 else 0 := by
          simp [Ep, distMatrix_elemLISMat, show i.val ≤ j.val from hij]
        have hcmp : Ep i j ≤ Ep t j := by
          rw [hEp_tj, hEp_ij]; split_ifs <;> omega
        have hlb : lisLengthBounded π i.val j.val k ≤ j.val - i.val :=
          lisLengthBounded_le_sub π i.val j.val k
        have h0 : 0 ≤ Dk i t := Nat.zero_le _
        split_ifs with hp_in
        · have : 1 ≤ lisLengthBounded π i.val p.val k + 1 := by omega
          have hEp_val : Ep i j = j.val - i.val - 1 := by rw [hEp_ij]; simp [hp_in]
          have hmx := le_max_right (lisLengthBounded π i.val j.val k)
            (lisLengthBounded π i.val p.val k + 1)
          omega
        · have hEp_val : Ep i j = j.val - i.val := by rw [hEp_ij]; simp [hp_in]
          omega
      · by_cases htj : j.val < t.val
        · have hDk_mono : Dk i j ≤ Dk i t :=
            distMatrix_monotone_col _ i (show j ≤ t by change j.val ≤ t.val; omega)
          have hDk_ij : Dk i j + lisLengthBounded π i.val j.val k = j.val - i.val :=
            ih (by omega) i j hij
          split_ifs
          · have hmx := le_max_left (lisLengthBounded π i.val j.val k)
              (lisLengthBounded π i.val p.val k + 1)
            omega
          · omega
        · have hit : i ≤ t := by change i.val ≤ t.val; omega
          have htj' : t ≤ j := by change t.val ≤ j.val; omega
          have hDk_it : Dk i t + lisLengthBounded π i.val t.val k = t.val - i.val :=
            ih (by omega) i t hit
          have hEp_tj : Ep t j =
              (j.val - t.val) - if t.val ≤ p.val ∧ p.val < j.val then 1 else 0 := by
            simp [Ep, distMatrix_elemLISMat, show t.val ≤ j.val from htj']
          have hlb_it := lisLengthBounded_le_sub π i.val t.val k
          split_ifs at hEp_tj with htp
          · have hp_in : i.val ≤ p.val ∧ p.val < j.val := ⟨by omega, htp.2⟩
            simp only [hp_in, and_self, ↓reduceIte]
            have hmono := lisLengthBounded_mono_right π (i := i.val) (k := k) htp.1
            have hmx := le_max_right (lisLengthBounded π i.val j.val k)
              (lisLengthBounded π i.val p.val k + 1)
            omega
          · have hmono := lisLengthBounded_mono_right π (i := i.val) (k := k)
              (show t.val ≤ j.val from htj')
            split_ifs
            · have hmx := le_max_left (lisLengthBounded π i.val j.val k)
                (lisLengthBounded π i.val p.val k + 1)
              omega
            · omega
    exact le_antisymm hle_j hge_j

/-- **Tiskin's semi-local LIS identity**: for every permutation `π : Equiv.Perm (Fin n)` and every
subsegment `[l, r)` (`0 ≤ l ≤ r ≤ n`), the distribution matrix of `intervalLISMat π 0 n (by omega)`
satisfies `D(l, r) + lisLength (subseg π l r) = r - l`. -/
theorem semilocal_lis_identity {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin (n + 1)) (hlr : l ≤ r) :
    distMatrix ((intervalLISMat π 0 n (by omega)).toMatrix :
        Matrix (Fin n) (Fin n) ℕ) l r +
      lisLength (((List.ofFn π).drop l.val).take (r.val - l.val)) = r.val - l.val := by
  have h := distMatrix_prefixLISMat π n le_rfl l r hlr
  rw [lisLengthBounded_n] at h
  exact h

/-- **Global LIS count formula**: `lisLength (List.ofFn π)` equals `n` minus the number of
nonzero entries in `intervalLISMat π 0 n (by omega)`. -/
theorem global_lis_eq_sub_card {n : ℕ} (π : Equiv.Perm (Fin n)) :
    lisLength (List.ofFn π) =
      n - (Finset.univ.filter fun r : Fin n ↦
        (intervalLISMat π 0 n (by omega) r).isSome).card := by
  have h := semilocal_lis_identity π 0 (Fin.last n) (Fin.zero_le _)
  simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero, List.drop_zero,
    List.take_of_length_le (by simp : (List.ofFn π).length ≤ n)] at h
  have hdist : distMatrix ((intervalLISMat π 0 n (by omega)).toMatrix :
        Matrix (Fin n) (Fin n) ℕ) 0 (Fin.last n) =
      (Finset.univ.filter fun r : Fin n ↦
        (intervalLISMat π 0 n (by omega) r).isSome).card := by
    simp only [distMatrix_eq_sum, Fin.val_zero, Fin.val_last, Nat.zero_le, true_and,
      PEquiv.toMatrix_apply, Option.mem_def]
    have hrow : ∀ r : Fin n,
        (∑ c : Fin n,
          if c.val < n then
            (if intervalLISMat π 0 n (by omega) r = some c then 1 else 0)
          else 0) =
        if (intervalLISMat π 0 n (by omega) r).isSome then 1 else 0 := fun r ↦ by
      cases hval : intervalLISMat π 0 n (by omega) r with
      | none => simp
      | some c₀ =>
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        have h1 : ∀ c : Fin n,
            (if c.val < n then (if c₀ = c then 1 else 0) else 0) =
            if c = c₀ then 1 else 0 := fun c ↦ by simp [c.isLt, eq_comm]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ c₀]; simp
    simp_rw [hrow]; rw [Finset.sum_boole, Nat.cast_id]
  rw [hdist] at h; omega

end TiskinLIS

end Papers.arxiv_2404_13486
