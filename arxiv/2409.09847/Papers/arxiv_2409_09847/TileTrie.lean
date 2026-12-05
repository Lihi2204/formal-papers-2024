module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.BitTrie
public import Papers.arxiv_2409_09847.PatternCode
import Mathlib.Tactic.Ring

/-!
# Fast Supertile Trie Extraction and Cardinality Certification

This module implements the computable grid generator `fastTileList` and sliding-window binary
trie `tileTrie` for finite squiral supertiles $T_k$, verifies the membership specification
`tileTrie_spec`, and provides the kernel-checked bridge theorems `finitePatterns_eq_of_trie_eq`
and `ncard_finitePatterns_eq_trie_card` used downstream in `SmallPlateaus.lean` to prove
Example `ex:patterncount` and small-dimension initial pattern counts from Section 2 of
Johan Nilsson, *The Pattern Complexity of the Squiral Tiling* (`arXiv:2409.09847v1`), under
standard Lean axioms.

## Main declarations

- Computable supertile grid and sliding-window trie construction:
  `Papers.arxiv_2409_09847.fastTileList`, `Papers.arxiv_2409_09847.rowWinCode`,
  `Papers.arxiv_2409_09847.rowAllWinCodes`, `Papers.arxiv_2409_09847.tileRowMasks`,
  `Papers.arxiv_2409_09847.combineRows`, `Papers.arxiv_2409_09847.rowTries`,
  `Papers.arxiv_2409_09847.tileTrie`.
- Specification and finite-pattern bridge theorems:
  `Papers.arxiv_2409_09847.tileTrie_spec`,
  `Papers.arxiv_2409_09847.finitePatterns_eq_of_trie_eq`,
  `Papers.arxiv_2409_09847.ncard_finitePatterns_eq_trie_card`.

## Source correspondence

- `squiral.tex`:
  - Section 2 (`\label{ex:patterncount}`, lines `188–199`): computational enumeration and
    equality-certification infrastructure supporting `SmallPlateaus.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Fast `List (List ℕ)` table of the supertile $T_k$. -/
@[expose] def fastTileList : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 => (fastTileList n).flatMap fun row ↦ [0, 1, 2].map fun dr ↦
      row.flatMap fun a ↦ [0, 1, 2].map fun dc ↦
        let b := if dr ≠ 1 ∧ dc ≠ 1 then 1 else 0
        if a = 0 then b else 1 - b

private theorem flatMap_three_length {α β : Type*} (xs : List α) (g : α → List β)
    (hg : ∀ x ∈ xs, (g x).length = 3) :
    (xs.flatMap g).length = 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hg x (by simp), ih (fun y hy ↦ hg y (by simp [hy]))]
    omega

private theorem flatMap_three_getElem {α β : Type*} (xs : List α) (g : α → List β)
    (hg : ∀ x ∈ xs, (g x).length = 3) (q r : ℕ) (hq : q < xs.length) (hr : r < 3) :
    (xs.flatMap g)[3 * q + r]'(by rw [flatMap_three_length xs g hg]; omega) =
      (g (xs[q]'hq))[r]'(by rw [hg _ (List.getElem_mem hq)]; exact hr) := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases q with
    | zero =>
      simp only [Nat.mul_zero, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hg x (by simp)]; exact hr)]
    | succ q =>
      simp only [List.getElem_cons_succ]
      have hlen : (g x).length = 3 := hg x (by simp)
      have hge : (g x).length ≤ 3 * (q + 1) + r := by omega
      rw [List.getElem_append_right hge]
      have hidx : 3 * (q + 1) + r - (g x).length = 3 * q + r := by omega
      simp only [hidx]
      exact ih (fun y hy ↦ hg y (by simp [hy])) q (by simpa using hq)

private theorem fastTileList_dims (k : ℕ) :
    (fastTileList k).length = 3 ^ k ∧ ∀ row ∈ fastTileList k, row.length = 3 ^ k := by
  induction k with
  | zero => simp [fastTileList]
  | succ k ih =>
    rcases ih with ⟨hlen, hrows⟩
    have hrow3 : ∀ row ∈ fastTileList k,
        ([0, 1, 2].map fun dr ↦
          row.flatMap fun a ↦ [0, 1, 2].map fun dc ↦
            let b := if dr ≠ 1 ∧ dc ≠ 1 then 1 else 0
            if a = 0 then b else 1 - b).length = 3 := fun _ _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [fastTileList, flatMap_three_length _ _ hrow3, hlen, pow_succ']
    · intro r' hr'
      simp only [fastTileList, List.mem_flatMap, List.mem_map] at hr'
      rcases hr' with ⟨row, hrow, dr, _, rfl⟩
      have hcol3 : ∀ a ∈ row,
          ([0, 1, 2].map fun dc ↦
            let b := if dr ≠ 1 ∧ dc ≠ 1 then 1 else 0
            if a = 0 then b else 1 - b).length = 3 := fun _ _ ↦ rfl
      rw [flatMap_three_length _ _ hcol3, hrows row hrow, pow_succ']

private theorem fastTileList_getElem (k : ℕ) (r c : Fin (3 ^ k)) :
    ((fastTileList k)[r.1]'(by rw [(fastTileList_dims k).1]; exact r.2))[c.1]'(by
      rw [(fastTileList_dims k).2 _ (List.getElem_mem _)]; exact c.2) =
      (squiralSupertile k r c).1 := by
  induction k with
  | zero =>
    have hr' : r = 0 := Fin.ext (by omega)
    have hc' : c = 0 := Fin.ext (by omega)
    subst hr'; subst hc'
    simp [fastTileList, squiralSupertile_zero_apply]
  | succ k ih =>
    have hp := pow_succ' 3 k
    rw [squiralSupertile_succ_apply, substMatrix_apply]
    have hr_div : r.1 / 3 < (fastTileList k).length := by
      rw [(fastTileList_dims k).1]; have := r.2; omega
    have hr_mod : r.1 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hrow_idx : 3 * (r.1 / 3) + r.1 % 3 = r.1 := Nat.div_add_mod r.1 3
    have hrow_k_len : ((fastTileList k)[r.1 / 3]'hr_div).length = 3 ^ k :=
      (fastTileList_dims k).2 _ (List.getElem_mem hr_div)
    have hc_div : c.1 / 3 < ((fastTileList k)[r.1 / 3]'hr_div).length := by
      rw [hrow_k_len]; have := c.2; omega
    have hc_mod : c.1 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hcol_idx : 3 * (c.1 / 3) + c.1 % 3 = c.1 := Nat.div_add_mod c.1 3
    have hstep_row := flatMap_three_getElem (fastTileList k)
      (fun row ↦ [0, 1, 2].map fun dr ↦
        row.flatMap fun a ↦ [0, 1, 2].map fun dc ↦
          let b := if dr ≠ 1 ∧ dc ≠ 1 then 1 else 0
          if a = 0 then b else 1 - b)
      (fun _ _ ↦ rfl) (r.1 / 3) (r.1 % 3) hr_div hr_mod
    have hrow_eq : (fastTileList (k + 1))[r.1]'(by
          rw [(fastTileList_dims (k + 1)).1]; exact r.2) =
        ((fastTileList k)[r.1 / 3]'hr_div).flatMap (fun a ↦ [0, 1, 2].map fun dc ↦
          let b := if [0, 1, 2][r.1 % 3]'hr_mod ≠ 1 ∧ dc ≠ 1 then 1 else 0
          if a = 0 then b else 1 - b) := by
      have htmp : (fastTileList (k + 1))[3 * (r.1 / 3) + r.1 % 3]'(by
            rw [(fastTileList_dims (k + 1)).1, hrow_idx]; exact r.2) =
          ((fastTileList k)[r.1 / 3]'hr_div).flatMap (fun a ↦ [0, 1, 2].map fun dc ↦
            let b := if [0, 1, 2][r.1 % 3]'hr_mod ≠ 1 ∧ dc ≠ 1 then 1 else 0
            if a = 0 then b else 1 - b) := by
        simpa only [fastTileList, List.getElem_map] using hstep_row
      simpa only [hrow_idx] using htmp
    have hstep_col := flatMap_three_getElem ((fastTileList k)[r.1 / 3]'hr_div)
      (fun a ↦ [0, 1, 2].map fun dc ↦
        let b := if [0, 1, 2][r.1 % 3]'hr_mod ≠ 1 ∧ dc ≠ 1 then 1 else 0
        if a = 0 then b else 1 - b)
      (fun _ _ ↦ rfl) (c.1 / 3) (c.1 % 3) hc_div hc_mod
    have hprev := ih ⟨r.1 / 3, by have := r.2; omega⟩ ⟨c.1 / 3, by have := c.2; omega⟩
    have hdr_val : [0, 1, 2][r.1 % 3]'hr_mod = r.1 % 3 := by
      rcases (show r.1 % 3 = 0 ∨ r.1 % 3 = 1 ∨ r.1 % 3 = 2 by omega) with h | h | h <;> simp [h]
    have hdc_val : [0, 1, 2][c.1 % 3]'hc_mod = c.1 % 3 := by
      rcases (show c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2 by omega) with h | h | h <;> simp [h]
    have hcell :
        ((fastTileList (k + 1))[r.1]'(by rw [(fastTileList_dims (k + 1)).1]; exact r.2))[c.1]'(by
          rw [(fastTileList_dims (k + 1)).2 _ (List.getElem_mem _)]; exact c.2) =
        (let b := if r.1 % 3 ≠ 1 ∧ c.1 % 3 ≠ 1 then 1 else 0
         if (squiralSupertile k ⟨r.1 / 3, by have := r.2; omega⟩
             ⟨c.1 / 3, by have := c.2; omega⟩).1 = 0 then b else 1 - b) := by
      have hcol_flat : (((fastTileList k)[r.1 / 3]'hr_div).flatMap (fun a ↦
            [0, 1, 2].map fun dc ↦
              let b := if [0, 1, 2][r.1 % 3]'hr_mod ≠ 1 ∧ dc ≠ 1 then 1 else 0
              if a = 0 then b else 1 - b))[3 * (c.1 / 3) + c.1 % 3]'(by
            rw [flatMap_three_length _ _ (fun _ _ ↦ rfl), hrow_k_len, hcol_idx]; omega) =
          (let b := if r.1 % 3 ≠ 1 ∧ c.1 % 3 ≠ 1 then 1 else 0
           if (squiralSupertile k ⟨r.1 / 3, by have := r.2; omega⟩
               ⟨c.1 / 3, by have := c.2; omega⟩).1 = 0 then b else 1 - b) := by
        rw [hstep_col, List.getElem_map, hdr_val, hdc_val]
        dsimp only at hprev ⊢
        rw [hprev]
      simp only [hrow_eq]
      simpa only [hcol_idx] using hcol_flat
    rw [hcell]
    set a := squiralSupertile k ⟨r.1 / 3, by have := r.2; omega⟩ ⟨c.1 / 3, by have := c.2; omega⟩
    have ha : a.1 = 0 ∨ a.1 = 1 := by omega
    rcases ha with ha0 | ha1
    · have ha' : a = 0 := Fin.ext ha0
      rw [ha0, ha']
      simp only [↓reduceIte, squiralBlock_zero_apply]
      split_ifs <;> simp
    · have ha' : a = 1 := Fin.ext ha1
      rw [ha1, ha']
      change (1 - if r.1 % 3 ≠ 1 ∧ c.1 % 3 ≠ 1 then 1 else 0) =
        (squiralBlock 1 ⟨r.1 % 3, hr_mod⟩ ⟨c.1 % 3, hc_mod⟩).1
      rw [squiralBlock_one_apply, squiralBlock_zero_apply]
      split_ifs <;> decide

/-- Row window bitmask for a single $n$-column slice of a binary row. -/
@[expose] def rowWinCode : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, x :: xs => x * 2 ^ n + rowWinCode n xs
  | _ + 1, [] => 0

/-- Sliding window codes of width $n$ along a binary row. -/
@[expose] def rowAllWinCodes (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, xs => rowWinCode n xs :: rowAllWinCodes n k (xs.drop 1)

/-- Matrix of sliding row-window codes for all rows of a grid. -/
@[expose] def tileRowMasks (g : List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  g.map fun row ↦ rowAllWinCodes n (row.length + 1 - n) row

/-- Combine $m$ consecutive rows of $n$-bit window codes into $(m \times n)$-pattern codes. -/
@[expose] def combineRows (n : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | r :: rs => rs.foldl (fun acc r' ↦ List.zipWith (fun a b ↦ a * 2 ^ n + b) acc r') r

/-- Build a `BitTrie` for each row window position. -/
@[expose] def rowTries (m n d : ℕ) (masks : List (List ℕ)) : ℕ → List BitTrie
  | 0 => []
  | k + 1 =>
    BitTrie.insertList d (combineRows n (masks.take m)) .empty :: rowTries m n d (masks.drop 1) k

/-- Fast `BitTrie` of all $m \times n$ pattern codes occurring in the supertile $T_k$. -/
@[expose] def tileTrie (k m n : ℕ) : BitTrie :=
  let g := fastTileList k
  if m ≤ g.length ∧ n ≤ (g.headD []).length then
    let masks := tileRowMasks g n
    let ts := rowTries m n (m * n) masks (g.length + 1 - m)
    BitTrie.treeUnionFuel ts.length ts
  else .empty

private theorem rowWinCode_eq_foldl {n : ℕ} (xs : List ℕ) (hn : n ≤ xs.length) :
    rowWinCode n xs =
      (List.finRange n).foldl (fun acc j ↦ 2 * acc + xs[j.1]'(by have := j.2; omega)) 0 := by
  induction n generalizing xs with
  | zero => simp [rowWinCode]
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      simp only [rowWinCode, List.finRange_succ, List.foldl_cons, List.foldl_map,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        Nat.mul_zero, zero_add]
      rw [ih xs (by simpa using hn)]
      suffices ∀ (k : ℕ) (g : Fin k → ℕ) (a : ℕ),
          (List.finRange k).foldl (fun acc t ↦ 2 * acc + g t) a =
            a * 2 ^ k + (List.finRange k).foldl (fun acc t ↦ 2 * acc + g t) 0 by
        simpa [Nat.add_comm] using
          (this n (fun j ↦ xs[j.1]'(by have := j.2; simp at hn; omega)) x).symm
      intro k
      induction k with
      | zero => intro _ a; simp
      | succ k ihk =>
        intro g a
        simp only [List.finRange_succ, List.foldl_cons, List.foldl_map, Nat.mul_zero, zero_add]
        rw [ihk (fun t ↦ g t.succ) (2 * a + g 0), ihk (fun t ↦ g t.succ) (g 0)]
        ring

private theorem rowAllWinCodes_length (n k : ℕ) (xs : List ℕ) :
    (rowAllWinCodes n k xs).length = k := by
  induction k generalizing xs with
  | zero => simp [rowAllWinCodes]
  | succ k ih => simp [rowAllWinCodes, ih]

private theorem rowAllWinCodes_getElem {n k : ℕ} (xs : List ℕ) {c : ℕ} (hc : c < k) :
    (rowAllWinCodes n k xs)[c]'(by rw [rowAllWinCodes_length]; exact hc) =
      rowWinCode n (xs.drop c) := by
  induction k generalizing xs c with
  | zero => simp at hc
  | succ k ih =>
    cases c with
    | zero => simp [rowAllWinCodes]
    | succ c =>
      simp only [rowAllWinCodes, List.getElem_cons_succ]
      rw [ih (xs.drop 1) (by omega), List.drop_drop, Nat.add_comm 1 c]

private theorem combineRows_length (n : ℕ) (r : List ℕ) (rs : List (List ℕ))
    (hrs : ∀ r' ∈ rs, r'.length = r.length) :
    (combineRows n (r :: rs)).length = r.length := by
  dsimp only [combineRows]
  suffices ∀ (xs : List (List ℕ)) (acc : List ℕ),
      acc.length = r.length → (∀ x ∈ xs, x.length = r.length) →
      (xs.foldl (fun acc r' ↦ List.zipWith (fun a b ↦ a * 2 ^ n + b) acc r') acc).length =
        r.length from
    this rs r rfl hrs
  intro xs
  induction xs with
  | nil => intro acc h _; exact h
  | cons x xs ih =>
    intro acc hacc hxs
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun y hy ↦ hxs y (by simp [hy]))
    simp [hacc, hxs x (by simp)]

private theorem combineRows_getD (n : ℕ) (r : List ℕ) (rs : List (List ℕ))
    (hrs : ∀ r' ∈ rs, r'.length = r.length) {c : ℕ} (hc : c < r.length) :
    (combineRows n (r :: rs)).getD c 0 =
      (r :: rs).foldl (fun acc row ↦ acc * 2 ^ n + row.getD c 0) 0 := by
  dsimp only [combineRows]
  simp only [List.foldl_cons, Nat.zero_mul, zero_add]
  suffices ∀ (xs : List (List ℕ)) (acc : List ℕ) (a0 : ℕ),
      acc.length = r.length → (∀ x ∈ xs, x.length = r.length) →
      acc.getD c 0 = a0 →
      (xs.foldl (fun acc r' ↦ List.zipWith (fun a b ↦ a * 2 ^ n + b) acc r') acc).getD c 0 =
        xs.foldl (fun a row ↦ a * 2 ^ n + row.getD c 0) a0 by
    exact this rs r (r.getD c 0) rfl hrs rfl
  intro xs
  induction xs with
  | nil => intro acc a0 _ _ h; exact h
  | cons x xs ih =>
    intro acc a0 hacc hxs ha0
    simp only [List.foldl_cons]
    have hx : x.length = r.length := hxs x (by simp)
    refine ih _ _ ?_ (fun y hy ↦ hxs y (by simp [hy])) ?_
    · simp [hacc, hx]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
      have h1 : c < acc.length := by omega
      have h2 : c < x.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
      have hacc_eq : acc[c] = a0 := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using ha0
      have hx_eq : x[c] = x.getD c 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      simp [hacc_eq, hx_eq]

private theorem list_foldl_take_eq_finRange {α : Type*} (m : ℕ) (l : List α) (hm : m ≤ l.length)
    (g : ℕ → α → ℕ) (a0 : ℕ) :
    (l.take m).foldl g a0 =
      (List.finRange m).foldl (fun a i ↦ g a (l[i.1]'(by have := i.2; omega))) a0 := by
  induction m generalizing l a0 with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp at hm
    | cons x l =>
      simp only [List.take_succ_cons, List.foldl_cons, List.finRange_succ, List.foldl_map,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      exact ih l (by simpa using hm) (g a0 x)

private theorem mem_rowTries {m n : ℕ} (masks : List (List ℕ)) (k : ℕ)
    (d : ℕ) (hd : d = m * n) (x : ℕ)
    (hbounds : ∀ y ∈ masks.flatMap id, y < 2 ^ n)
    (hlen : ∃ L, ∀ r ∈ masks, r.length = L) :
    (∃ t ∈ rowTries m n d masks k, t.mem d x = true) ↔
      ∃ r < k, x ∈ combineRows n ((masks.drop r).take m) := by
  induction k generalizing masks with
  | zero => simp [rowTries]
  | succ k ih =>
    simp only [rowTries, List.mem_cons]
    have htake : combineRows n (masks.take m) = combineRows n ((masks.drop 0).take m) := by simp
    have hlt_pow : ∀ y ∈ combineRows n (masks.take m), y < 2 ^ d := by
      intro y hy
      cases hmt : masks.take m with
      | nil => rw [hmt] at hy; simp [combineRows] at hy
      | cons r0 rs0 =>
        have hr0m : r0 ∈ masks :=
          List.mem_of_mem_take (hmt ▸ List.mem_cons_self (a := r0) (l := rs0))
        have hlen_rs : ∀ r' ∈ rs0, r'.length = r0.length := by
          obtain ⟨L, hL⟩ := hlen
          intro r' hr'
          have hr'm : r' ∈ masks :=
            List.mem_of_mem_take (hmt ▸ List.mem_cons_of_mem r0 hr')
          rw [hL r0 hr0m, hL r' hr'm]
        rw [hmt] at hy
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hy
        have hc' : c < r0.length := by rwa [combineRows_length n r0 rs0 hlen_rs] at hc
        have hgetD : (combineRows n (r0 :: rs0))[c] = (combineRows n (r0 :: rs0)).getD c 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
        rw [hgetD, combineRows_getD n r0 rs0 hlen_rs hc']
        have hrow_lt : ∀ row ∈ r0 :: rs0, row.getD c 0 < 2 ^ n := by
          intro row hrow
          have hrowm : row ∈ masks := List.mem_of_mem_take (hmt ▸ hrow)
          have hclen : c < row.length := by
            obtain ⟨L, hL⟩ := hlen
            rw [hL row hrowm, ← hL r0 hr0m]; exact hc'
          have hmem_row : row.getD c 0 ∈ row := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclen]
            exact List.getElem_mem hclen
          exact hbounds _ (List.mem_flatMap.mpr ⟨row, hrowm, hmem_row⟩)
        have hlen_sum : (r0 :: rs0).length ≤ m := by
          have := List.length_take_le m masks; rw [hmt] at this; exact this
        suffices ∀ (xs : List (List ℕ)) (a : ℕ),
            (∀ z ∈ xs, z.getD c 0 < 2 ^ n) →
            xs.foldl (fun acc row ↦ acc * 2 ^ n + row.getD c 0) a <
              (a + 1) * 2 ^ (xs.length * n) by
          have hbd := this (r0 :: rs0) 0 hrow_lt
          simp only [zero_add, one_mul] at hbd
          have hpowle : 2 ^ ((r0 :: rs0).length * n) ≤ 2 ^ d := by
            rw [hd]
            exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n hlen_sum)
          exact lt_of_lt_of_le hbd hpowle
        intro xs
        induction xs with
        | nil => intro a _; simp
        | cons x0 xs0 ihxs =>
          intro a hx0
          simp only [List.foldl_cons, List.length_cons]
          have hst := ihxs (a * 2 ^ n + x0.getD c 0) (fun z hz ↦ hx0 z (by simp [hz]))
          have hpow : 2 ^ ((xs0.length + 1) * n) = 2 ^ n * 2 ^ (xs0.length * n) := by
            rw [Nat.succ_mul, add_comm, pow_add]
          have hx0_lt : x0.getD c 0 < 2 ^ n := hx0 x0 (by simp)
          have hle1 : a * 2 ^ n + x0.getD c 0 + 1 ≤ (a + 1) * 2 ^ n := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hle : (a * 2 ^ n + x0.getD c 0 + 1) * 2 ^ (xs0.length * n) ≤
              (a + 1) * 2 ^ ((xs0.length + 1) * n) := by
            rw [hpow, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ hle1
          exact lt_of_lt_of_le hst hle
    have hhead : (BitTrie.insertList d (combineRows n (masks.take m)) .empty).mem d x = true ↔
        x ∈ combineRows n ((masks.drop 0).take m) := by
      rw [BitTrie.mem_insertList _ hlt_pow (BitTrie.wf_empty d), BitTrie.mem_empty]
      simp [htake]
    have hdrop_bounds : ∀ y ∈ (masks.drop 1).flatMap id, y < 2 ^ n := by
      intro y hy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨r, hr, hyr⟩
      exact hbounds y (List.mem_flatMap.mpr ⟨r, List.mem_of_mem_drop hr, hyr⟩)
    have hdrop_len : ∃ L, ∀ r ∈ masks.drop 1, r.length = L := by
      obtain ⟨L, hL⟩ := hlen
      exact ⟨L, fun r hr ↦ hL r (List.mem_of_mem_drop hr)⟩
    have ih' := ih (masks.drop 1) hdrop_bounds hdrop_len
    constructor
    · rintro ⟨t, rfl | ht, htx⟩
      · exact ⟨0, by omega, hhead.mp htx⟩
      · obtain ⟨r, hr, hrx⟩ := ih'.mp ⟨t, ht, htx⟩
        rw [List.drop_drop, Nat.add_comm 1 r] at hrx
        exact ⟨r + 1, by omega, hrx⟩
    · rintro ⟨r, hr, hrx⟩
      cases r with
      | zero => exact ⟨_, Or.inl rfl, hhead.mpr hrx⟩
      | succ r =>
        rw [Nat.add_comm r 1, ← List.drop_drop] at hrx
        obtain ⟨t, ht, htx⟩ := ih'.mpr ⟨r, by omega, hrx⟩
        exact ⟨t, Or.inr ht, htx⟩

private theorem mem_combineRows_drop_take_iff {k m n r : ℕ}
    (hm₁ : 1 ≤ m) (hn : n ≤ 3 ^ k) (hrm : r + m ≤ 3 ^ k) (x : ℕ) :
    x ∈ combineRows n (((tileRowMasks (fastTileList k) n).drop r).take m) ↔
      ∃ (c : ℕ) (hc : c + n ≤ 3 ^ k),
        patternCode (submatrixAt (squiralSupertile k) r c m n hrm hc) = x := by
  set g := fastTileList k
  have hg_len : g.length = 3 ^ k := (fastTileList_dims k).1
  have hg_rows : ∀ row ∈ g, row.length = 3 ^ k := (fastTileList_dims k).2
  set masks := tileRowMasks g n
  have hmasks_len : masks.length = 3 ^ k := by simp [masks, tileRowMasks, hg_len]
  have hmasks_rows : ∀ row ∈ masks, row.length = 3 ^ k + 1 - n := by
    intro row hrow
    simp only [masks, tileRowMasks, List.mem_map] at hrow
    rcases hrow with ⟨gr, hgr, rfl⟩
    rw [rowAllWinCodes_length, hg_rows gr hgr]
  have hdrop_len : m ≤ (masks.drop r).length := by rw [List.length_drop, hmasks_len]; omega
  have hdrop_nonempty : (masks.drop r).take m ≠ [] := by
    intro hnil
    have : ((masks.drop r).take m).length = 0 := by rw [hnil]; simp
    rw [List.length_take_of_le hdrop_len] at this; omega
  cases hmt : (masks.drop r).take m with
  | nil => exact absurd hmt hdrop_nonempty
  | cons r0 rs0 =>
    have hr0m : r0 ∈ masks :=
      List.mem_of_mem_drop (List.mem_of_mem_take (by rw [hmt]; simp))
    have hlen_rs : ∀ r' ∈ rs0, r'.length = r0.length := by
      intro r' hr'
      have hr'm : r' ∈ masks :=
        List.mem_of_mem_drop (List.mem_of_mem_take (by rw [hmt]; exact List.mem_cons_of_mem _ hr'))
      rw [hmasks_rows r0 hr0m, hmasks_rows r' hr'm]
    have hr0_len : r0.length = 3 ^ k + 1 - n := hmasks_rows r0 hr0m
    have hcomb_len : (combineRows n (r0 :: rs0)).length = 3 ^ k + 1 - n := by
      rw [combineRows_length n r0 rs0 hlen_rs, hr0_len]
    have hcomb_getElem : ∀ (c : ℕ) (hc : c + n ≤ 3 ^ k),
        (combineRows n (r0 :: rs0))[c]'(by rw [hcomb_len]; omega) =
          patternCode (submatrixAt (squiralSupertile k) r c m n hrm hc) := by
      intro c hc
      have hc' : c < 3 ^ k + 1 - n := by omega
      have hc_comb : c < (combineRows n (r0 :: rs0)).length := by rw [hcomb_len]; exact hc'
      have hgetD : (combineRows n (r0 :: rs0))[c]'(by rw [hcomb_len]; omega) =
          (combineRows n (r0 :: rs0)).getD c 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_comb, Option.getD_some]
      rw [hgetD, combineRows_getD n r0 rs0 hlen_rs (by rw [hr0_len]; exact hc'), ← hmt,
        list_foldl_take_eq_finRange m (masks.drop r) hdrop_len, patternCode_def]
      congr 1
      funext acc i
      congr 1
      have hi_lt : r + i.1 < 3 ^ k := by have := i.2; omega
      have hi_masks : r + i.1 < masks.length := by rw [hmasks_len]; exact hi_lt
      have hi_drop : i.1 < (masks.drop r).length := by rw [List.length_drop]; omega
      have hi_g : r + i.1 < g.length := by rw [hg_len]; exact hi_lt
      have hrow_g_len : (g[r + i.1]'hi_g).length = 3 ^ k := hg_rows _ (List.getElem_mem hi_g)
      have hrow_eq : (masks.drop r)[i.1]'hi_drop =
          rowAllWinCodes n (3 ^ k + 1 - n) (g[r + i.1]'hi_g) := by
        rw [List.getElem_drop]
        simp only [masks, tileRowMasks, List.getElem_map, hrow_g_len]
      have hrow_len : ((masks.drop r)[i.1]'hi_drop).length = 3 ^ k + 1 - n := by
        rw [hrow_eq, rowAllWinCodes_length]
      have hgetD_i : ((masks.drop r)[i.1]'hi_drop).getD c 0 =
          (masks[r + i.1]'hi_masks)[c]'(by
            rw [hmasks_rows _ (List.getElem_mem hi_masks)]; exact hc') := by
        have hc_i : c < ((masks.drop r)[i.1]'hi_drop).length := by rw [hrow_len]; exact hc'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_i]
        simp only [Option.getD_some, List.getElem_drop]
      have hmask_elem : masks[r + i.1]'hi_masks =
          rowAllWinCodes n (3 ^ k + 1 - n) (g[r + i.1]'hi_g) := by
        simp only [masks, tileRowMasks, List.getElem_map, hrow_g_len]
      rw [hgetD_i]
      simp only [hmask_elem]
      rw [rowAllWinCodes_getElem _ hc', rowWinCode_eq_foldl _ (by
        rw [List.length_drop, hrow_g_len]; omega), rowMask_def]
      congr 1
      funext racc j
      simp only [submatrixAt_apply, List.getElem_drop]
      have hcell := fastTileList_getElem k ⟨r + i.1, hi_lt⟩ ⟨c + j.1, by have := j.2; omega⟩
      exact congrArg (2 * racc + ·) hcell
    constructor
    · intro hx
      obtain ⟨c, hc_len, rfl⟩ := List.mem_iff_getElem.mp hx
      have hc : c + n ≤ 3 ^ k := by rw [hcomb_len] at hc_len; omega
      exact ⟨c, hc, (hcomb_getElem c hc).symm⟩
    · rintro ⟨c, hc, rfl⟩
      rw [← hcomb_getElem c hc]
      exact List.getElem_mem (by rw [hcomb_len]; omega)

/-- Correctness specification of `tileTrie k m n` for $m, n \ge 1$. -/
theorem tileTrie_spec {k m n : ℕ} (hm₁ : 1 ≤ m) (hn₁ : 1 ≤ n) :
    (tileTrie k m n).WF (m * n) ∧
      ∀ x, (tileTrie k m n).mem (m * n) x = true ↔
        ∃ A ∈ finitePatterns (squiralSupertile k) m n, patternCode A = x := by
  dsimp only [tileTrie]
  set g := fastTileList k
  have hg_len : g.length = 3 ^ k := (fastTileList_dims k).1
  have hg_rows : ∀ row ∈ g, row.length = 3 ^ k := (fastTileList_dims k).2
  have hg_head : (g.headD []).length = 3 ^ k := by
    cases hg : g with
    | nil =>
      have h3 : 0 < 3 ^ k := Nat.pow_pos (by omega)
      rw [hg] at hg_len
      simp at hg_len
      omega
    | cons r rs => exact hg_rows r (by simp [hg])
  split_ifs with hdim
  · have hm : m ≤ 3 ^ k := by omega
    have hn : n ≤ 3 ^ k := by omega
    set masks := tileRowMasks g n
    have hmasks_len : masks.length = 3 ^ k := by simp [masks, tileRowMasks, hg_len]
    have hmasks_rows : ∀ r ∈ masks, r.length = 3 ^ k + 1 - n := by
      intro r hr
      simp only [masks, tileRowMasks, List.mem_map] at hr
      rcases hr with ⟨row, hrow, rfl⟩
      rw [rowAllWinCodes_length, hg_rows row hrow]
    have hmasks_bounds : ∀ y ∈ masks.flatMap id, y < 2 ^ n := by
      intro y hy
      simp only [List.mem_flatMap, id_eq, masks, tileRowMasks, List.mem_map] at hy
      rcases hy with ⟨_, ⟨row, hrow, rfl⟩, hy⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hy
      have hc_row : c < row.length + 1 - n := by rwa [rowAllWinCodes_length] at hc
      have hc' : c < 3 ^ k + 1 - n := by rwa [hg_rows row hrow] at hc_row
      have hrow_len_n : n ≤ row.length := by rw [hg_rows row hrow]; exact hn
      rw [rowAllWinCodes_getElem row hc_row, rowWinCode_eq_foldl _ (by
        rw [List.length_drop, hg_rows row hrow]; omega)]
      obtain ⟨r0_val, hr0_lt, hr0_eq⟩ := List.mem_iff_getElem.mp hrow
      let r0 : Fin (3 ^ k) := ⟨r0_val, by rw [← hg_len]; exact hr0_lt⟩
      have hr0_row : g[r0.1]'(by rw [hg_len]; exact r0.2) = row := hr0_eq
      subst hr0_row
      suffices ∀ (t : ℕ) (f : Fin t → ℕ) (hf : ∀ j, f j < 2) (a : ℕ),
          (List.finRange t).foldl (fun acc j ↦ 2 * acc + f j) a < (a + 1) * 2 ^ t by
        simpa using this n (fun j ↦ (g[r0.1].drop c)[j.1]'(by
          rw [List.length_drop, hg_rows _ (List.getElem_mem _)]; have := j.2; omega))
          (fun j ↦ by
            simp only [List.getElem_drop]
            have hc_lt : c + j.1 < 3 ^ k := by have := j.2; omega
            have hcell := fastTileList_getElem k r0 ⟨c + j.1, hc_lt⟩
            change (g[r0.1]'(by rw [hg_len]; exact r0.2))[c + j.1]'(by
              rw [hg_rows _ (List.getElem_mem _)]; exact hc_lt) < 2
            rw [hcell]
            exact (squiralSupertile k r0 ⟨c + j.1, hc_lt⟩).2) 0
      intro t
      induction t with
      | zero => intro _ _ a; simp
      | succ t iht =>
        intro f hf a
        simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
        have hst := iht (fun j ↦ f j.succ) (fun j ↦ hf j.succ) (2 * a + f 0)
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
        have hle : (2 * a + f 0 + 1) * 2 ^ t ≤ (a + 1) * 2 ^ (t + 1) := by
          rw [hpow, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by have := hf 0; omega)
        exact lt_of_lt_of_le hst hle
    set ts := rowTries m n (m * n) masks (g.length + 1 - m)
    have hts_wf : ∀ t ∈ ts, t.WF (m * n) := by
      suffices ∀ (k0 : ℕ) (ms : List (List ℕ)) (t : BitTrie),
          t ∈ rowTries m n (m * n) ms k0 → t.WF (m * n) from
        fun t ht ↦ this (g.length + 1 - m) masks t ht
      intro k0
      induction k0 with
      | zero => intro ms t ht; simp [rowTries] at ht
      | succ k0 ihk =>
        intro ms t ht
        simp only [rowTries, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact BitTrie.wf_insertList _ (BitTrie.wf_empty _)
        · exact ihk _ t ht
    refine ⟨BitTrie.wf_treeUnionFuel ts.length ts hts_wf, fun x ↦ ?_⟩
    rw [BitTrie.mem_treeUnionFuel ts.length ts (Nat.le_succ _) hts_wf,
      mem_rowTries masks (g.length + 1 - m) (m * n) rfl x
        hmasks_bounds ⟨3 ^ k + 1 - n, hmasks_rows⟩]
    simp only [mem_finitePatterns]
    constructor
    · rintro ⟨r, hr, hrx⟩
      have hrm : r + m ≤ 3 ^ k := by rw [hg_len] at hr; omega
      obtain ⟨c, hc, hcode⟩ := (mem_combineRows_drop_take_iff hm₁ hn hrm x).mp hrx
      exact ⟨submatrixAt (squiralSupertile k) r c m n hrm hc, ⟨r, c, hrm, hc, rfl⟩, hcode⟩
    · rintro ⟨A, ⟨r, c, hr, hc, rfl⟩, rfl⟩
      refine ⟨r, by rw [hg_len]; omega, ?_⟩
      exact (mem_combineRows_drop_take_iff hm₁ hn hr _).mpr ⟨c, hc, rfl⟩
  · refine ⟨BitTrie.wf_empty (m * n), fun x ↦ ?_⟩
    simp only [BitTrie.mem_empty, Bool.false_eq_true, false_iff, not_exists, not_and,
      mem_finitePatterns]
    rintro A ⟨r, c, hr, hc, _⟩ _
    exact hdim ⟨by omega, by omega⟩

/-- Two finite supertiles have equal $m \times n$ pattern sets when their tries have mutual subset
certificates. -/
theorem finitePatterns_eq_of_trie_eq {k₁ k₂ m n : ℕ}
    (hm₁ : 1 ≤ m) (hn₁ : 1 ≤ n)
    (h12 : (tileTrie k₁ m n).subset (tileTrie k₂ m n) = true)
    (h21 : (tileTrie k₂ m n).subset (tileTrie k₁ m n) = true) :
    finitePatterns (squiralSupertile k₁) m n = finitePatterns (squiralSupertile k₂) m n := by
  have ⟨hwf1, hspec1⟩ := tileTrie_spec (k := k₁) hm₁ hn₁
  have ⟨hwf2, hspec2⟩ := tileTrie_spec (k := k₂) hm₁ hn₁
  have himg : patternCode '' finitePatterns (squiralSupertile k₁) m n =
      patternCode '' finitePatterns (squiralSupertile k₂) m n := by
    ext x
    simp only [Set.mem_image, ← hspec1, ← hspec2]
    exact ⟨BitTrie.mem_of_subset hwf1 hwf2 h12 x, BitTrie.mem_of_subset hwf2 hwf1 h21 x⟩
  exact Set.image_injective.mpr patternCode_injective himg

/-- Exact cardinality of `finitePatterns (squiralSupertile k) m n` via `(tileTrie k m n).card`. -/
theorem ncard_finitePatterns_eq_trie_card {k m n : ℕ} (hm₁ : 1 ≤ m) (hn₁ : 1 ≤ n) :
    (finitePatterns (squiralSupertile k) m n).ncard = (tileTrie k m n).card := by
  have ⟨hwf, hspec⟩ := tileTrie_spec (k := k) hm₁ hn₁
  have himg : (patternCode '' finitePatterns (squiralSupertile k) m n).ncard =
      (finitePatterns (squiralSupertile k) m n).ncard :=
    Set.ncard_image_of_injective _ patternCode_injective
  have hset : patternCode '' finitePatterns (squiralSupertile k) m n =
      {x | (tileTrie k m n).mem (m * n) x = true} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact (hspec x).symm
  rw [← himg, hset, ← BitTrie.card_eq_ncard hwf]

end Papers.arxiv_2409_09847
