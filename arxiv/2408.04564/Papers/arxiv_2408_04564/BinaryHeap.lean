module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Basic

/-!
# Balanced Binary Max-Heap with Verified Logarithmic Comparison Bounds

This module implements a computable array-backed balanced binary max-heap parameterized by an
arbitrary key function `key : α → κ` into any `[LinearOrder κ]`. It provides the heap
machinery required for Johnson's sparse polynomial multiplication algorithm (§4.2), two-level
ideal-membership verification without product construction (§4.3), trailing-coefficient
min-heap verification via `OrderDual κ` (§4.3), and geobucket-heap multiplication (§4.4) in
James Harold Davenport, *First steps towards Computational Polynomials in Lean*
(`arXiv:2408.04564`, `main.tex`).

## Main definitions

- `IsMaxHeap`: complete binary max-heap order invariant on `Array α`.
- `BinaryMaxHeap`: bundled array-backed binary max-heap.
- `BinaryMaxHeap.pushWithCost`: heap insertion with sift-up and exact comparison counter.
- `BinaryMaxHeap.popMaxWithCost`: maximum extraction with sift-down and exact comparison counter.
- `BinaryMaxHeap.replaceMaxWithCost`: fused extract-max and insert with a single sift-down.

## Main results

- `BinaryMaxHeap.root_max`: the root element attains the maximum key among all heap entries.
- `BinaryMaxHeap.pushWithCost_spec`: insertion performs at most `Nat.log 2 (h.size + 1)`
  key comparisons and preserves multiset membership (`Perm`).
- `BinaryMaxHeap.popMaxWithCost_spec` and `BinaryMaxHeap.replaceMaxWithCost_spec`:
  extraction and extract-replace each perform at most `2 * Nat.log 2 h.size` key comparisons
  while preserving multiset semantics (`Perm`).
-/

public section

namespace Papers.arxiv_2408_04564

section HeapInvariant

variable {α κ : Type*} [LinearOrder κ]

/-- Complete binary max-heap invariant on an array `a`: every non-root element has key at most
that of its parent `(i - 1) / 2`. -/
def IsMaxHeap (key : α → κ) (a : Array α) : Prop :=
  ∀ (i : ℕ) (hi : i < a.size), 0 < i → key a[i] ≤ key a[(i - 1) / 2]

/-- Invariant during sift-up at `idx`: `IsMaxHeap` holds everywhere except possibly between
`idx` and its parent, and every child of `idx` already sits below the parent of `idx`. -/
private def IsMaxHeapExceptUp (key : α → κ) (a : Array α) (idx : ℕ) : Prop :=
  (∀ (i : ℕ) (hi : i < a.size), 0 < i → i ≠ idx → key a[i] ≤ key a[(i - 1) / 2]) ∧
  (∀ (c : ℕ) (hc : c < a.size) (hidx0 : 0 < idx) (hcp : (c - 1) / 2 = idx),
    key a[c] ≤ key (a[(idx - 1) / 2]'(by omega)))

/-- Invariant during sift-down at `idx`: `IsMaxHeap` holds for all nodes whose parent is not
`idx`, and whenever `idx > 0` every child of `idx` has key at most the parent of `idx`. -/
private def IsMaxHeapExceptDown (key : α → κ) (a : Array α) (idx : ℕ) : Prop :=
  (∀ (i : ℕ) (hi : i < a.size), 0 < i → (i - 1) / 2 ≠ idx → key a[i] ≤ key a[(i - 1) / 2]) ∧
  (∀ (c : ℕ) (hc : c < a.size) (hidx0 : 0 < idx) (hcp : (c - 1) / 2 = idx),
    key a[c] ≤ key (a[(idx - 1) / 2]'(by omega)))

private theorem list_count_set_eq [DecidableEq α] (l : List α) (k : ℕ) (hk : k < l.length)
    (v x : α) :
    (l.set k v).count x + (if l[k] = x then 1 else 0) =
      l.count x + (if v = x then 1 else 0) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero =>
          simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
          split_ifs <;> omega
      | succ k' =>
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
          have h := ih k' (by simpa using hk)
          omega

private theorem array_toList_swap_perm (a : Array α) (i j : ℕ) (hi : i < a.size)
    (hj : j < a.size) : (a.swap i j hi hj).toList.Perm a.toList := by
  classical
  by_cases hij : i = j
  · subst hij
    have hsw : a.swap i i hi hj = a := by
      apply Array.ext
      · simp
      · intro k hk1 hk2
        rw [Array.getElem_swap]
        split_ifs with h1 <;> simp_all
    rw [hsw]
  · rw [Array.toList_swap, List.perm_iff_count]
    intro x
    have hi' : i < a.toList.length := by simpa using hi
    have hj' : j < a.toList.length := by simpa using hj
    have hj'' : j < (a.toList.set i a[j]).length := by simpa using hj'
    have h1 := list_count_set_eq a.toList i hi' a[j] x
    have h2 := list_count_set_eq (a.toList.set i a[j]) j hj'' a[i] x
    have hget_j : (a.toList.set i a[j])[j]'hj'' = a[j] := by
      rw [List.getElem_set_ne (by omega : i ≠ j), Array.getElem_toList]
    have hget_i : a.toList[i]'hi' = a[i] := Array.getElem_toList hi
    rw [hget_j] at h2
    rw [hget_i] at h1
    omega

private theorem array_getElem_swap_self_left (a : Array α) (i j : ℕ) (hi : i < a.size)
    (hj : j < a.size) : (a.swap i j hi hj)[i]'(by simpa using hi) = a[j] := by
  rw [Array.getElem_swap]
  by_cases h : i = j
  · subst h; simp
  · simp

private theorem array_getElem_swap_self_right (a : Array α) (i j : ℕ) (hi : i < a.size)
    (hj : j < a.size) : (a.swap i j hi hj)[j]'(by simpa using hj) = a[i] := by
  rw [Array.getElem_swap]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem array_getElem_swap_of_ne (a : Array α) (i j k : ℕ) (hi : i < a.size)
    (hj : j < a.size) (hk : k < a.size) (hki : k ≠ i) (hkj : k ≠ j) :
    (a.swap i j hi hj)[k]'(by simpa using hk) = a[k] := by
  rw [Array.getElem_swap]
  simp [hki, hkj]

/-- The root element `a[0]` attains the maximum key among all entries of a binary max-heap. -/
theorem IsMaxHeap.root_max {key : α → κ} {a : Array α} (h : IsMaxHeap key a)
    {i : ℕ} (hi : i < a.size) :
    key a[i] ≤ key a[0] := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · subst hn; exact le_rfl
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hp_lt : (n - 1) / 2 < n := by omega
        have hp_sz : (n - 1) / 2 < a.size := lt_trans hp_lt hi
        exact le_trans (h n hi hpos) (ih ((n - 1) / 2) hp_lt hp_sz)

/-- Sift element at `idx` upward to restore the max-heap invariant, returning the updated array
and exact number of key comparisons performed. -/
def siftUpWithCost (key : α → κ) (a : Array α) (idx : ℕ) (hidx : idx < a.size) :
    Array α × ℕ :=
  if h0 : 0 < idx then
    let p := (idx - 1) / 2
    have hp : p < a.size := by omega
    if key a[p] < key a[idx] then
      let a' := a.swap p idx hp hidx
      let res := siftUpWithCost key a' p (by simpa [a'] using hp)
      (res.1, res.2 + 1)
    else
      (a, 1)
  else
    (a, 0)
termination_by idx

private theorem siftUpWithCost_spec (key : α → κ) (idx : ℕ) :
    ∀ (a : Array α) (hidx : idx < a.size), IsMaxHeapExceptUp key a idx →
      let res := siftUpWithCost key a idx hidx
      res.1.size = a.size ∧
      res.1.toList.Perm a.toList ∧
      IsMaxHeap key res.1 ∧
      res.2 ≤ Nat.log 2 (idx + 1) := by
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro a hidx hinv
      unfold siftUpWithCost
      by_cases h0 : 0 < idx
      · simp only [h0, ↓reduceDIte]
        let p := (idx - 1) / 2
        have hp_lt : p < idx := by omega
        have hp : p < a.size := lt_trans hp_lt hidx
        by_cases hlt : key a[(idx - 1) / 2] < key a[idx]
        · simp only [hlt, ↓reduceIte]
          let a' := a.swap p idx hp hidx
          have ha'_size : a'.size = a.size := by simp [a']
          have hp' : p < a'.size := by rw [ha'_size]; exact hp
          have hinv' : IsMaxHeapExceptUp key a' p := by
            constructor
            · intro i hi hi0 hip
              have hi_a : i < a.size := by rwa [ha'_size] at hi
              have hpi_a : (i - 1) / 2 < a.size := by omega
              by_cases h_i_idx : i = idx
              · have hpar : (i - 1) / 2 = p := by rw [h_i_idx]
                have hget_i : a'[i]'hi = a[p] := by
                  simp [a', h_i_idx]
                have hget_p : a'[(i - 1) / 2]'(by omega) = a[idx] := by
                  simp [a', hpar]
                rw [hget_i, hget_p]
                exact le_of_lt hlt
              · by_cases h_par_p : (i - 1) / 2 = p
                · have hget_i : a'[i]'hi = a[i] :=
                    array_getElem_swap_of_ne a p idx i hp hidx hi_a hip h_i_idx
                  have hget_p : a'[(i - 1) / 2]'(by omega) = a[idx] := by
                    simp [a', h_par_p]
                  rw [hget_i, hget_p]
                  have hle : key a[i] ≤ key a[p] := by
                    have h1 := hinv.1 i hi_a hi0 h_i_idx
                    simpa [h_par_p] using h1
                  exact le_trans hle (le_of_lt hlt)
                · by_cases h_par_idx : (i - 1) / 2 = idx
                  · have hget_i : a'[i]'hi = a[i] :=
                      array_getElem_swap_of_ne a p idx i hp hidx hi_a hip h_i_idx
                    have hget_p : a'[(i - 1) / 2]'(by omega) = a[p] := by
                      simp [a', h_par_idx]
                    rw [hget_i, hget_p]
                    exact hinv.2 i hi_a h0 h_par_idx
                  · have hget_i : a'[i]'hi = a[i] :=
                      array_getElem_swap_of_ne a p idx i hp hidx hi_a hip h_i_idx
                    have hget_p : a'[(i - 1) / 2]'(by omega) = a[(i - 1) / 2] :=
                      array_getElem_swap_of_ne a p idx ((i - 1) / 2) hp hidx hpi_a h_par_p h_par_idx
                    rw [hget_i, hget_p]
                    exact hinv.1 i hi_a hi0 h_i_idx
            · intro c hc hp0 hcp
              have hc_a : c < a.size := by rwa [ha'_size] at hc
              have hpp_lt : (p - 1) / 2 < p := by omega
              have hpp_a : (p - 1) / 2 < a.size := lt_trans hpp_lt hp
              have hpp_ne_p : (p - 1) / 2 ≠ p := ne_of_lt hpp_lt
              have hpp_ne_idx : (p - 1) / 2 ≠ idx := ne_of_lt (lt_trans hpp_lt hp_lt)
              have hget_pp : a'[(p - 1) / 2]'(by omega) = a[(p - 1) / 2] :=
                array_getElem_swap_of_ne a p idx ((p - 1) / 2) hp hidx hpp_a hpp_ne_p hpp_ne_idx
              rw [hget_pp]
              have hc_ne_p : c ≠ p := by omega
              by_cases hc_idx : c = idx
              · have hget_c : a'[c]'hc = a[p] := by
                  simp [a', hc_idx]
                rw [hget_c]
                exact hinv.1 p hp hp0 (ne_of_lt hp_lt)
              · have hget_c : a'[c]'hc = a[c] :=
                  array_getElem_swap_of_ne a p idx c hp hidx hc_a hc_ne_p hc_idx
                rw [hget_c]
                have h1 : key a[c] ≤ key a[p] := by
                  have hle := hinv.1 c hc_a (by omega) hc_idx
                  simpa [hcp] using hle
                exact le_trans h1 (hinv.1 p hp hp0 (ne_of_lt hp_lt))
          obtain ⟨hsz, hperm, hheap, hcost⟩ := ih p hp_lt a' hp' hinv'
          refine ⟨by rw [hsz, ha'_size],
            hperm.trans (array_toList_swap_perm a p idx hp hidx), hheap, ?_⟩
          have hlog : Nat.log 2 (p + 1) + 1 ≤ Nat.log 2 (idx + 1) := by
            have hmul : (p + 1) * 2 ≤ idx + 1 := by omega
            have h1 : Nat.log 2 ((p + 1) * 2) = Nat.log 2 (p + 1) + 1 :=
              Nat.log_mul_base (by omega) (by omega)
            rw [← h1]
            exact Nat.log_mono_right hmul
          change (siftUpWithCost key a' p hp').2 + 1 ≤ Nat.log 2 (idx + 1)
          omega
        · simp only [hlt, ↓reduceIte]
          refine ⟨trivial, List.Perm.refl _, ?_, ?_⟩
          · intro i hi hi0
            by_cases h_eq : i = idx
            · subst h_eq; exact not_lt.mp hlt
            · exact hinv.1 i hi hi0 h_eq
          · have h2 : 2 ≤ idx + 1 := by omega
            have hlog1 : 1 ≤ Nat.log 2 (idx + 1) := by
              have : Nat.log 2 2 = 1 := by decide
              rw [← this]
              exact Nat.log_mono_right h2
            exact hlog1
      · simp only [h0, ↓reduceDIte]
        have hidx0 : idx = 0 := by omega
        subst hidx0
        refine ⟨trivial, List.Perm.refl _, ?_, Nat.zero_le _⟩
        intro i hi hi0
        exact hinv.1 i hi hi0 (by omega)

/-- Sift element at `idx` downward to restore the max-heap invariant, returning the updated
array and exact number of key comparisons performed. -/
def siftDownWithCost (key : α → κ) (a : Array α) (idx : ℕ) (hidx : idx < a.size) :
    Array α × ℕ :=
  if hl : 2 * idx + 1 < a.size then
    if hr : 2 * idx + 2 < a.size then
      if key a[2 * idx + 1] < key a[2 * idx + 2] then
        if key a[idx] < key a[2 * idx + 2] then
          let a' := a.swap idx (2 * idx + 2) hidx hr
          let res := siftDownWithCost key a' (2 * idx + 2) (by simpa [a'] using hr)
          (res.1, res.2 + 2)
        else
          (a, 2)
      else
        if key a[idx] < key a[2 * idx + 1] then
          let a' := a.swap idx (2 * idx + 1) hidx hl
          let res := siftDownWithCost key a' (2 * idx + 1) (by simpa [a'] using hl)
          (res.1, res.2 + 2)
        else
          (a, 2)
    else
      if key a[idx] < key a[2 * idx + 1] then
        let a' := a.swap idx (2 * idx + 1) hidx hl
        let res := siftDownWithCost key a' (2 * idx + 1) (by simpa [a'] using hl)
        (res.1, res.2 + 1)
      else
        (a, 1)
  else
    (a, 0)
termination_by a.size - idx
decreasing_by
  all_goals simp only [Array.size_swap]; omega

private theorem swap_down_inv (key : α → κ) (a : Array α) (idx c : ℕ)
    (hidx : idx < a.size) (hc : c < a.size)
    (hc_par : (c - 1) / 2 = idx)
    (hinv : IsMaxHeapExceptDown key a idx)
    (hmax : ∀ (ch : ℕ) (hch : ch < a.size), 0 < ch → (ch - 1) / 2 = idx → key a[ch] ≤ key a[c])
    (hlt : key a[idx] < key a[c]) :
    IsMaxHeapExceptDown key (a.swap idx c hidx hc) c := by
  let a' := a.swap idx c hidx hc
  have ha'_size : a'.size = a.size := by simp [a']
  constructor
  · intro i hi hi0 hip
    have hi_a : i < a.size := by rwa [ha'_size] at hi
    have hpi_a : (i - 1) / 2 < a.size := by omega
    by_cases hi_idx : i = idx
    · have hpar_ne_idx : (i - 1) / 2 ≠ idx := by omega
      have hpar_ne_c : (i - 1) / 2 ≠ c := by omega
      have hget_i : a'[i]'hi = a[c] := by
        simp [a', hi_idx]
      have hget_p : a'[(i - 1) / 2]'(by omega) = a[(i - 1) / 2] :=
        array_getElem_swap_of_ne a idx c ((i - 1) / 2) hidx hc hpi_a hpar_ne_idx hpar_ne_c
      rw [hget_i, hget_p]
      have h2 := hinv.2 c hc (by omega) hc_par
      simpa [hi_idx] using h2
    · by_cases hi_c : i = c
      · have hpar_i : (i - 1) / 2 = idx := by rw [hi_c, hc_par]
        have hget_i : a'[i]'hi = a[idx] := by
          simp [a', hi_c]
        have hget_p : a'[(i - 1) / 2]'(by omega) = a[c] := by
          simp [a', hpar_i]
        rw [hget_i, hget_p]
        exact le_of_lt hlt
      · by_cases hpar_idx : (i - 1) / 2 = idx
        · have hget_i : a'[i]'hi = a[i] :=
            array_getElem_swap_of_ne a idx c i hidx hc hi_a hi_idx hi_c
          have hget_p : a'[(i - 1) / 2]'(by omega) = a[c] := by
            simp [a', hpar_idx]
          rw [hget_i, hget_p]
          exact hmax i hi_a hi0 hpar_idx
        · have hget_i : a'[i]'hi = a[i] :=
            array_getElem_swap_of_ne a idx c i hidx hc hi_a hi_idx hi_c
          have hget_p : a'[(i - 1) / 2]'(by omega) = a[(i - 1) / 2] :=
            array_getElem_swap_of_ne a idx c ((i - 1) / 2) hidx hc hpi_a hpar_idx hip
          rw [hget_i, hget_p]
          exact hinv.1 i hi_a hi0 hpar_idx
  · intro ch hch _ hch_par
    have hch_a : ch < a.size := by rwa [ha'_size] at hch
    have hch_ne_idx : ch ≠ idx := by omega
    have hch_ne_c : ch ≠ c := by omega
    have hget_ch : a'[ch]'hch = a[ch] :=
      array_getElem_swap_of_ne a idx c ch hidx hc hch_a hch_ne_idx hch_ne_c
    have hget_p : a'[(c - 1) / 2]'(by omega) = a[c] := by
      simp [a', hc_par]
    rw [hget_ch, hget_p]
    have hle := hinv.1 ch hch_a (by omega) (by omega)
    simpa [hch_par] using hle

private theorem log_step_child (idx c sz : ℕ) (hc : c < sz) (hmul : (idx + 1) * 2 ≤ c + 1) :
    Nat.log 2 (idx + 1) + 1 ≤ Nat.log 2 (c + 1) ∧ Nat.log 2 (c + 1) ≤ Nat.log 2 sz := by
  constructor
  · have h1 : Nat.log 2 ((idx + 1) * 2) = Nat.log 2 (idx + 1) + 1 :=
      Nat.log_mul_base (by omega) (by omega)
    rw [← h1]
    exact Nat.log_mono_right hmul
  · exact Nat.log_mono_right (by omega)

private theorem siftDownWithCost_spec (key : α → κ) (d : ℕ) :
    ∀ (a : Array α) (idx : ℕ) (hidx : idx < a.size), a.size - idx = d →
      IsMaxHeapExceptDown key a idx →
      let res := siftDownWithCost key a idx hidx
      res.1.size = a.size ∧
      res.1.toList.Perm a.toList ∧
      IsMaxHeap key res.1 ∧
      res.2 ≤ 2 * (Nat.log 2 a.size - Nat.log 2 (idx + 1)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a idx hidx hd hinv
      unfold siftDownWithCost
      by_cases hl : 2 * idx + 1 < a.size
      · simp only [hl, ↓reduceDIte]
        by_cases hr : 2 * idx + 2 < a.size
        · simp only [hr, ↓reduceDIte]
          by_cases hlr : key a[2 * idx + 1] < key a[2 * idx + 2]
          · simp only [hlr, ↓reduceIte]
            have hmax : ∀ (ch : ℕ) (hch : ch < a.size), 0 < ch → (ch - 1) / 2 = idx →
                key a[ch] ≤ key a[2 * idx + 2] := by
              intro ch hch hch0 hpar
              rcases (by omega : ch = 2 * idx + 1 ∨ ch = 2 * idx + 2) with rfl | rfl
              · exact le_of_lt hlr
              · exact le_rfl
            have hlog := log_step_child idx (2 * idx + 2) a.size hr (by omega)
            by_cases hlt : key a[idx] < key a[2 * idx + 2]
            · simp only [hlt, ↓reduceIte]
              let a' := a.swap idx (2 * idx + 2) hidx hr
              have ha'_sz : a'.size = a.size := by simp [a']
              have hinv' := swap_down_inv key a idx (2 * idx + 2) hidx hr (by omega) hinv hmax hlt
              have hc' : 2 * idx + 2 < a'.size := by rw [ha'_sz]; exact hr
              obtain ⟨hsz, hperm, hheap, hcost⟩ :=
                ih (a'.size - (2 * idx + 2)) (by rw [ha'_sz]; omega) a' (2 * idx + 2) hc' rfl hinv'
              refine ⟨by rw [hsz, ha'_sz],
                hperm.trans (array_toList_swap_perm a idx (2 * idx + 2) hidx hr), hheap, ?_⟩
              rw [ha'_sz] at hcost
              change (siftDownWithCost key a' (2 * idx + 2) hc').2 + 2 ≤ _
              omega
            · simp only [hlt, ↓reduceIte]
              refine ⟨trivial, List.Perm.refl _, ?_, by omega⟩
              intro i hi hi0
              by_cases hpar : (i - 1) / 2 = idx
              · have h2 : key a[2 * idx + 2] ≤ key a[(i - 1) / 2] := by
                  simpa [hpar] using not_lt.mp hlt
                exact le_trans (hmax i hi hi0 hpar) h2
              · exact hinv.1 i hi hi0 hpar
          · simp only [hlr, ↓reduceIte]
            have hmax : ∀ (ch : ℕ) (hch : ch < a.size), 0 < ch → (ch - 1) / 2 = idx →
                key a[ch] ≤ key a[2 * idx + 1] := by
              intro ch hch hch0 hpar
              rcases (by omega : ch = 2 * idx + 1 ∨ ch = 2 * idx + 2) with rfl | rfl
              · exact le_rfl
              · exact not_lt.mp hlr
            have hlog := log_step_child idx (2 * idx + 1) a.size hl (by omega)
            by_cases hlt : key a[idx] < key a[2 * idx + 1]
            · simp only [hlt, ↓reduceIte]
              let a' := a.swap idx (2 * idx + 1) hidx hl
              have ha'_sz : a'.size = a.size := by simp [a']
              have hinv' := swap_down_inv key a idx (2 * idx + 1) hidx hl (by omega) hinv hmax hlt
              have hc' : 2 * idx + 1 < a'.size := by rw [ha'_sz]; exact hl
              obtain ⟨hsz, hperm, hheap, hcost⟩ :=
                ih (a'.size - (2 * idx + 1)) (by rw [ha'_sz]; omega) a' (2 * idx + 1) hc' rfl hinv'
              refine ⟨by rw [hsz, ha'_sz],
                hperm.trans (array_toList_swap_perm a idx (2 * idx + 1) hidx hl), hheap, ?_⟩
              rw [ha'_sz] at hcost
              change (siftDownWithCost key a' (2 * idx + 1) hc').2 + 2 ≤ _
              omega
            · simp only [hlt, ↓reduceIte]
              refine ⟨trivial, List.Perm.refl _, ?_, by omega⟩
              intro i hi hi0
              by_cases hpar : (i - 1) / 2 = idx
              · have h2 : key a[2 * idx + 1] ≤ key a[(i - 1) / 2] := by
                  simpa [hpar] using not_lt.mp hlt
                exact le_trans (hmax i hi hi0 hpar) h2
              · exact hinv.1 i hi hi0 hpar
        · simp only [hr, ↓reduceDIte]
          have hmax : ∀ (ch : ℕ) (hch : ch < a.size), 0 < ch → (ch - 1) / 2 = idx →
              key a[ch] ≤ key a[2 * idx + 1] := by
            intro ch hch hch0 hpar
            have hch_eq : ch = 2 * idx + 1 := by omega
            subst hch_eq; exact le_rfl
          have hlog := log_step_child idx (2 * idx + 1) a.size hl (by omega)
          by_cases hlt : key a[idx] < key a[2 * idx + 1]
          · simp only [hlt, ↓reduceIte]
            let a' := a.swap idx (2 * idx + 1) hidx hl
            have ha'_sz : a'.size = a.size := by simp [a']
            have hinv' := swap_down_inv key a idx (2 * idx + 1) hidx hl (by omega) hinv hmax hlt
            have hc' : 2 * idx + 1 < a'.size := by rw [ha'_sz]; exact hl
            obtain ⟨hsz, hperm, hheap, hcost⟩ :=
              ih (a'.size - (2 * idx + 1)) (by rw [ha'_sz]; omega) a' (2 * idx + 1) hc' rfl hinv'
            refine ⟨by rw [hsz, ha'_sz],
              hperm.trans (array_toList_swap_perm a idx (2 * idx + 1) hidx hl), hheap, ?_⟩
            rw [ha'_sz] at hcost
            change (siftDownWithCost key a' (2 * idx + 1) hc').2 + 1 ≤ _
            omega
          · simp only [hlt, ↓reduceIte]
            refine ⟨trivial, List.Perm.refl _, ?_, by omega⟩
            intro i hi hi0
            by_cases hpar : (i - 1) / 2 = idx
            · have h2 : key a[2 * idx + 1] ≤ key a[(i - 1) / 2] := by
                simpa [hpar] using not_lt.mp hlt
              exact le_trans (hmax i hi hi0 hpar) h2
            · exact hinv.1 i hi hi0 hpar
      · simp only [hl, ↓reduceDIte]
        refine ⟨trivial, List.Perm.refl _, ?_, Nat.zero_le _⟩
        intro i hi hi0
        exact hinv.1 i hi hi0 (by omega)

/-- Bundled array-backed balanced binary max-heap over elements of type `α` ordered by
`key : α → κ`. -/
@[ext]
structure BinaryMaxHeap (key : α → κ) where
  /-- Backing array storing the complete binary tree in level order. -/
  data : Array α
  /-- Complete binary max-heap invariant. -/
  isHeap : IsMaxHeap key data

/-- Empty binary max-heap. -/
def BinaryMaxHeap.empty (key : α → κ) : BinaryMaxHeap key where
  data := #[]
  isHeap := fun _ hi _ ↦ absurd hi (Nat.not_lt_zero _)

/-- The backing array of `BinaryMaxHeap.empty` is empty. -/
@[simp]
theorem BinaryMaxHeap.empty_data (key : α → κ) : (BinaryMaxHeap.empty key).data = #[] := by
  simp [BinaryMaxHeap.empty]

/-- Number of entries currently stored in the binary max-heap. -/
abbrev BinaryMaxHeap.size {key : α → κ} (h : BinaryMaxHeap key) : ℕ :=
  h.data.size

/-- The size of `BinaryMaxHeap.empty` is `0`. -/
@[simp]
theorem BinaryMaxHeap.empty_size (key : α → κ) : (BinaryMaxHeap.empty key).size = 0 := by
  simp [BinaryMaxHeap.empty]

/-- Every element in a non-empty binary max-heap has key at most the root key. -/
theorem BinaryMaxHeap.root_max {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size)
    {x : α} (hx : x ∈ h.data.toList) :
    key x ≤ key (h.data[0]'hne) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < h.data.size := by simpa using hi
  rw [Array.getElem_toList hi']
  exact h.isHeap.root_max hi'

/-- Insert `x` into a binary max-heap, returning the new heap and the number of key
comparisons performed. -/
def BinaryMaxHeap.pushWithCost {key : α → κ} (h : BinaryMaxHeap key) (x : α) :
    BinaryMaxHeap key × ℕ :=
  let a := h.data.push x
  let idx := h.data.size
  have hidx : idx < a.size := by simp [a, idx]
  have hinv : IsMaxHeapExceptUp key a idx := by
    constructor
    · intro i hi hi0 hi_ne
      have hi_lt : i < h.data.size := by simp [a, idx] at hi hi_ne ⊢; omega
      have hpar_lt : (i - 1) / 2 < h.data.size := by omega
      have hget_i : a[i]'hi = h.data[i]'hi_lt := by simp [a, Array.getElem_push_lt hi_lt]
      have hget_p : a[(i - 1) / 2]'(by omega) = h.data[(i - 1) / 2]'hpar_lt := by
        simp [a, Array.getElem_push_lt hpar_lt]
      rw [hget_i, hget_p]
      exact h.isHeap i hi_lt hi0
    · intro c hc _ hcp
      exfalso
      simp [a] at hc
      omega
  let res := siftUpWithCost key a idx hidx
  have hspec := siftUpWithCost_spec key idx a hidx hinv
  (⟨res.1, hspec.2.2.1⟩, res.2)

/-- Specification of `BinaryMaxHeap.pushWithCost`: size grows by 1, multiset gains `x`, and
key comparisons are at most `Nat.log 2 (h.size + 1)`. -/
theorem BinaryMaxHeap.pushWithCost_spec {key : α → κ} (h : BinaryMaxHeap key) (x : α) :
    let res := h.pushWithCost x
    res.1.size = h.size + 1 ∧
    res.1.data.toList.Perm (x :: h.data.toList) ∧
    res.2 ≤ Nat.log 2 (h.size + 1) := by
  dsimp only [BinaryMaxHeap.pushWithCost, BinaryMaxHeap.size]
  let a := h.data.push x
  let idx := h.data.size
  have hidx : idx < a.size := by simp [a, idx]
  have hinv : IsMaxHeapExceptUp key a idx := by
    constructor
    · intro i hi hi0 hi_ne
      have hi_lt : i < h.data.size := by simp [a, idx] at hi hi_ne ⊢; omega
      have hpar_lt : (i - 1) / 2 < h.data.size := by omega
      have hget_i : a[i]'hi = h.data[i]'hi_lt := by simp [a, Array.getElem_push_lt hi_lt]
      have hget_p : a[(i - 1) / 2]'(by omega) = h.data[(i - 1) / 2]'hpar_lt := by
        simp [a, Array.getElem_push_lt hpar_lt]
      rw [hget_i, hget_p]
      exact h.isHeap i hi_lt hi0
    · intro c hc _ hcp
      exfalso
      simp [a] at hc
      omega
  have hspec := siftUpWithCost_spec key idx a hidx hinv
  refine ⟨by simpa [a] using hspec.1, ?_, hspec.2.2.2⟩
  have hpush_perm : a.toList.Perm (x :: h.data.toList) := by
    simp only [a, Array.toList_push]
    exact List.perm_append_singleton x h.data.toList
  exact hspec.2.1.trans hpush_perm

private theorem pop_set_inv {key : α → κ} (h : BinaryMaxHeap key) (hgt : 1 < h.data.size) :
    let lastVal := h.data[h.data.size - 1]'(by omega)
    let a := h.data.pop.set 0 lastVal (by simp; omega)
    IsMaxHeapExceptDown key a 0 := by
  intro lastVal a
  constructor
  · intro i hi hi0 hpar
    have hi_lt : i < h.data.size - 1 := by simpa [a] using hi
    have hget_i : a[i]'hi = h.data[i]'(by omega) := by
      dsimp only [a]
      rw [Array.getElem_set]
      have hne : (0 : ℕ) ≠ i := by omega
      simp only [hne, ↓reduceIte, Array.getElem_pop]
    have hget_p : a[(i - 1) / 2]'(by omega) = h.data[(i - 1) / 2]'(by omega) := by
      dsimp only [a]
      rw [Array.getElem_set]
      have hne : (0 : ℕ) ≠ (i - 1) / 2 := by omega
      simp only [hne, ↓reduceIte, Array.getElem_pop]
    rw [hget_i, hget_p]
    exact h.isHeap i (by omega) hi0
  · intro _ _ h0 _
    exact absurd h0 (Nat.lt_irrefl 0)

/-- Extract the maximum element from a non-empty binary max-heap, returning
`(maxElem, remainingHeap, comparisons)`. -/
def BinaryMaxHeap.popMaxWithCost {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size) :
    α × BinaryMaxHeap key × ℕ :=
  let top := h.data[0]'hne
  if h1 : h.data.size = 1 then
    (top, BinaryMaxHeap.empty key, 0)
  else
    have hgt : 1 < h.data.size := by change 0 < h.data.size at hne; omega
    let lastVal := h.data[h.data.size - 1]'(by omega)
    let a := h.data.pop.set 0 lastVal (by simp; omega)
    have ha_pos : 0 < a.size := by simp [a]; omega
    have hinv : IsMaxHeapExceptDown key a 0 := pop_set_inv h hgt
    let res := siftDownWithCost key a 0 ha_pos
    have hspec := siftDownWithCost_spec key (a.size - 0) a 0 ha_pos rfl hinv
    (top, ⟨res.1, hspec.2.2.1⟩, res.2)

private theorem pop_set_zero_perm (d : Array α) (hgt : 1 < d.size) :
    let top := d[0]'(by omega)
    let lastVal := d[d.size - 1]'(by omega)
    let a := d.pop.set 0 lastVal (by simp; omega)
    d.toList.Perm (top :: a.toList) := by
  intro top lastVal a
  cases hl : d.toList with
  | nil =>
      have hlen : d.toList.length = d.size := Array.length_toList
      rw [hl] at hlen; simp at hlen; omega
  | cons x xs =>
      have hxs_ne : xs ≠ [] := by
        intro hnil
        have hlen : d.toList.length = d.size := Array.length_toList
        rw [hl, hnil] at hlen; simp at hlen; omega
      obtain ⟨mid, b, hxs_eq⟩ := List.eq_nil_or_concat xs |>.resolve_left hxs_ne
      have hxs_app : xs = mid ++ [b] := by simpa [List.concat_eq_append] using hxs_eq
      have hx : top = x := by
        change d[0]'(by omega) = x
        rw [← Array.getElem_toList (by omega : 0 < d.size)]
        simp [hl]
      have hb : lastVal = b := by
        change d[d.size - 1]'(by omega) = b
        have hlen : d.size = mid.length + 2 := by
          have := Array.length_toList (xs := d)
          rw [hl, hxs_app] at this; simp at this; omega
        rw [← Array.getElem_toList (by omega : d.size - 1 < d.size)]
        simp [hl, hxs_app, hlen]
      have hpop : d.pop.toList = x :: mid := by
        rw [Array.toList_pop, hl, hxs_app]
        have hcat : x :: (mid ++ [b]) = (x :: mid) ++ [b] := rfl
        rw [hcat, List.dropLast_concat]
      have ha_list : a.toList = b :: mid := by
        dsimp only [a]
        rw [Array.toList_set, hpop, hb, List.set_cons_zero]
      rw [ha_list, hx, hxs_app]
      exact List.Perm.cons x (List.perm_append_singleton b mid)

/-- The extracted element of `BinaryMaxHeap.popMaxWithCost` is the root `h.data[0]`. -/
@[simp]
theorem BinaryMaxHeap.popMaxWithCost_fst {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size) :
    (h.popMaxWithCost hne).1 = h.data[0]'hne := by
  unfold BinaryMaxHeap.popMaxWithCost
  split_ifs <;> rfl

/-- Specification of `BinaryMaxHeap.popMaxWithCost`: extracts a maximum-key element, reduces
size by 1, preserves multiset semantics, and uses at most `2 * Nat.log 2 h.size` comparisons. -/
theorem BinaryMaxHeap.popMaxWithCost_spec {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size) :
    let res := h.popMaxWithCost hne
    (∀ x ∈ h.data.toList, key x ≤ key res.1) ∧
    res.2.1.size = h.size - 1 ∧
    h.data.toList.Perm (res.1 :: res.2.1.data.toList) ∧
    res.2.2 ≤ 2 * Nat.log 2 h.size := by
  dsimp only [BinaryMaxHeap.popMaxWithCost, BinaryMaxHeap.size]
  by_cases h1 : h.data.size = 1
  · simp only [h1, ↓reduceDIte]
    refine ⟨fun x hx ↦ BinaryMaxHeap.root_max h hne hx,
      by simp [BinaryMaxHeap.empty], ?_, Nat.zero_le _⟩
    cases hl : h.data.toList with
    | nil =>
        have hlen : h.data.toList.length = h.data.size := Array.length_toList
        rw [hl] at hlen; simp at hlen; omega
    | cons x xs =>
        have hxs : xs = [] := by
          have hlen : h.data.toList.length = h.data.size := Array.length_toList
          rw [hl, List.length_cons, h1] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hxs
        have hx : h.data[0]'hne = x := by
          rw [← Array.getElem_toList hne]; simp [hl]
        simp [BinaryMaxHeap.empty, hx]
  · simp only [h1, ↓reduceDIte]
    have hgt : 1 < h.data.size := by change 0 < h.data.size at hne; omega
    let lastVal := h.data[h.data.size - 1]'(by omega)
    let a := h.data.pop.set 0 lastVal (by simp; omega)
    have ha_pos : 0 < a.size := by simp [a]; omega
    have hinv : IsMaxHeapExceptDown key a 0 := pop_set_inv h hgt
    have hspec := siftDownWithCost_spec key (a.size - 0) a 0 ha_pos rfl hinv
    have ha_sz : a.size = h.data.size - 1 := by simp [a]
    refine ⟨fun x hx ↦ BinaryMaxHeap.root_max h hne hx, by rw [hspec.1, ha_sz], ?_, ?_⟩
    · have hperm0 := pop_set_zero_perm h.data hgt
      exact hperm0.trans (List.Perm.cons _ hspec.2.1.symm)
    · have hlog1 : Nat.log 2 1 = 0 := by decide
      have hlog_mono : Nat.log 2 a.size ≤ Nat.log 2 h.data.size := by
        rw [ha_sz]
        exact Nat.log_mono_right (Nat.sub_le _ _)
      have hcost : (siftDownWithCost key a 0 ha_pos).2 ≤ 2 * Nat.log 2 a.size := by
        simpa [hlog1] using hspec.2.2.2
      exact le_trans hcost (Nat.mul_le_mul_left 2 hlog_mono)

private theorem set_zero_inv {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size) (y : α) :
    IsMaxHeapExceptDown key (h.data.set 0 y hne) 0 := by
  constructor
  · intro i hi hi0 hpar
    have hi_lt : i < h.data.size := by simpa using hi
    have hget_i : (h.data.set 0 y hne)[i]'hi = h.data[i]'hi_lt := by
      rw [Array.getElem_set]
      have hne0 : (0 : ℕ) ≠ i := by omega
      simp only [hne0, ↓reduceIte]
    have hget_p : (h.data.set 0 y hne)[(i - 1) / 2]'(by omega) =
        h.data[(i - 1) / 2]'(by omega) := by
      rw [Array.getElem_set]
      have hne0 : (0 : ℕ) ≠ (i - 1) / 2 := by omega
      simp only [hne0, ↓reduceIte]
    rw [hget_i, hget_p]
    exact h.isHeap i hi_lt hi0
  · intro _ _ h0 _
    exact absurd h0 (Nat.lt_irrefl 0)

/-- Fused extract-max and insert `y` in a single sift-down on a non-empty binary max-heap,
returning `(maxElem, updatedHeap, comparisons)`. -/
def BinaryMaxHeap.replaceMaxWithCost {key : α → κ} (h : BinaryMaxHeap key) (hne : 0 < h.size)
    (y : α) : α × BinaryMaxHeap key × ℕ :=
  let top := h.data[0]'hne
  let a := h.data.set 0 y hne
  have ha_pos : 0 < a.size := by simpa [a] using hne
  have hinv : IsMaxHeapExceptDown key a 0 := set_zero_inv h hne y
  let res := siftDownWithCost key a 0 ha_pos
  have hspec := siftDownWithCost_spec key (a.size - 0) a 0 ha_pos rfl hinv
  (top, ⟨res.1, hspec.2.2.1⟩, res.2)

/-- The extracted element of `BinaryMaxHeap.replaceMaxWithCost` is the root `h.data[0]`. -/
@[simp]
theorem BinaryMaxHeap.replaceMaxWithCost_fst {key : α → κ} (h : BinaryMaxHeap key)
    (hne : 0 < h.size) (y : α) :
    (h.replaceMaxWithCost hne y).1 = h.data[0]'hne := by
  simp [BinaryMaxHeap.replaceMaxWithCost]

/-- Specification of `BinaryMaxHeap.replaceMaxWithCost`: extracts a maximum-key element,
preserves heap size, replaces the root by `y` in the multiset, and performs at most
`2 * Nat.log 2 h.size` key comparisons. -/
theorem BinaryMaxHeap.replaceMaxWithCost_spec {key : α → κ} (h : BinaryMaxHeap key)
    (hne : 0 < h.size) (y : α) :
    let res := h.replaceMaxWithCost hne y
    (∀ x ∈ h.data.toList, key x ≤ key res.1) ∧
    res.2.1.size = h.size ∧
    (y :: h.data.toList).Perm (res.1 :: res.2.1.data.toList) ∧
    res.2.2 ≤ 2 * Nat.log 2 h.size := by
  dsimp only [BinaryMaxHeap.replaceMaxWithCost, BinaryMaxHeap.size]
  let a := h.data.set 0 y hne
  have ha_pos : 0 < a.size := by simpa [a] using hne
  have hinv : IsMaxHeapExceptDown key a 0 := set_zero_inv h hne y
  have hspec := siftDownWithCost_spec key (a.size - 0) a 0 ha_pos rfl hinv
  have ha_sz : a.size = h.data.size := by simp [a]
  refine ⟨fun x hx ↦ BinaryMaxHeap.root_max h hne hx, by rw [hspec.1, ha_sz], ?_, ?_⟩
  · have hperm0 : (y :: h.data.toList).Perm (h.data[0]'hne :: a.toList) := by
      cases hl : h.data.toList with
      | nil =>
          have hlen : h.data.toList.length = h.data.size := Array.length_toList
          rw [hl] at hlen; simp at hlen; omega
      | cons x xs =>
          have hx : h.data[0]'hne = x := by
            rw [← Array.getElem_toList hne]; simp [hl]
          have ha_list : a.toList = y :: xs := by
            dsimp only [a]
            rw [Array.toList_set, hl, List.set_cons_zero]
          rw [hx, ha_list]
          exact List.Perm.swap x y xs
    exact hperm0.trans (List.Perm.cons _ hspec.2.1.symm)
  · have hlog1 : Nat.log 2 1 = 0 := by decide
    have hcost := hspec.2.2.2
    rw [ha_sz, hlog1, Nat.sub_zero] at hcost
    exact hcost

end HeapInvariant

end Papers.arxiv_2408_04564
