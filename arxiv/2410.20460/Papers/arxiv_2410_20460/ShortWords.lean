module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Alexander N. Wilson,
   "Centralizers in the plactic monoid", arXiv:2410.20460 (v1), https://arxiv.org/abs/2410.20460.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20460.Necessary
public import PaperLib.Combinatorics.Plactic.Basic
public import PaperLib.Combinatorics.Plactic.ColumnInsertion
public import PaperLib.Combinatorics.Plactic.Greene

/-!
# Short-Word Centralizers in the Plactic Monoid

This module formalizes Section 3 (`\label{csu}`, *Commuting with short $u$*) of Sagan and Wilson,
characterizing centralizers `centralizer u` in the plactic monoid over `ℕ+` for words `u` of
length `1`, `2`, and `3`:

- **Single-letter centralizers (`u = [a]`)**: column characterization
  (`mem_centralizer_singleton_iff_col`, Theorem `\label{|u|=1:col}`) and row-count
  characterization (`mem_centralizer_singleton_iff_row`, Theorem `\label{|u|=1:row}`).
- **Centralizer of `u = [1]` and Yamanouchi words**: equivalence with an all-`1` top row,
  equality `\mathrm{lwi}(w) = \mathrm{lwi}(w, 1)` of longest weakly increasing subsequence
  lengths, and characterization of `{1, 2}`-words commuting with `[1]` as Yamanouchi words
  (`mem_centralizer_one_iff_row_zero`, `row_zero_all_one_iff_lwi`, `mem_centralizer_one_iff_lwi`,
  `mem_centralizer_one_iff_isYamanouchi`, Corollary `\label{C(1)}`).
- **Centralizers of `[1, 2]` and `[2, 1, 2]`**: column characterizations via singleton columns
  and two-element columns (`mem_centralizer_one_two_iff_col`, Theorem `\label{C(12):col}`, and
  `mem_centralizer_two_one_two_iff_col`, Theorem `\label{C(212):col}`).

## Main declarations

- **Column-insertion bridge**: `transposeTableau_rowInsert_of_forall_le`,
  `forall_mem_of_colInsertCols_eq_append_singleton`,
  `colInsert_eq_rowInsert_iff_forall_mem_transposeTableau`.
- **Single-letter centralizers**: `mem_centralizer_singleton_iff_col`,
  `forall_mem_transposeTableau_iff_row_countP`, `mem_centralizer_singleton_iff_row`.
- **Centralizer of `1` and Yamanouchi words**: `longestWeaklyIncreasing`,
  `longestWeaklyIncreasingEndingWith`, `mem_centralizer_one_iff_row_zero`,
  `row_zero_all_one_iff_lwi`, `mem_centralizer_one_iff_lwi`, `IsYamanouchi`,
  `mem_centralizer_one_iff_isYamanouchi`.
- **Short `{1, 2}`-word centralizers**: `mem_centralizer_one_two_iff_col`,
  `mem_centralizer_two_one_two_iff_col`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).

## Source correspondence

Source file: `main.tex`
(`arXiv:2410.20460v1`, Section 3 `\label{csu}`)

- `\label{|u|=1:row}`: `mem_centralizer_singleton_iff_row`.
- `\label{|u|=1:col}`: `mem_centralizer_singleton_iff_col`.
- `\label{C(1)}`: `longestWeaklyIncreasing`, `longestWeaklyIncreasingEndingWith`,
  `mem_centralizer_one_iff_row_zero`, `row_zero_all_one_iff_lwi`, `mem_centralizer_one_iff_lwi`,
  `IsYamanouchi`, `mem_centralizer_one_iff_isYamanouchi`.
- `\label{C(12):col}`: `mem_centralizer_one_two_iff_col`.
- `\label{C(212):col}`: `mem_centralizer_two_one_two_iff_col`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic

/-! ### Column-insertion bridge for single-letter centralizers -/

section ColInsertBridge

private theorem filterMap_getElem?_eq_nil_of_sortedGE {α : Type*} {M : List (List α)}
    (hM : (M.map List.length).SortedGE) {j : ℕ} (hj : (M.headD []).length ≤ j) :
    M.filterMap (fun r ↦ r[j]?) = [] := by
  cases M with
  | nil => rfl
  | cons r rs =>
    simp only [List.headD_cons] at hj
    rw [List.filterMap_eq_nil_iff]; intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact List.getElem?_eq_none hj
    · rw [List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at hM
      exact List.getElem?_eq_none ((hM.1 row.length (List.mem_map_of_mem hrow)).trans hj)

/-- Transposing `rowInsert a T` when `a` is at least every entry in row `0` of `T` appends a new
singleton column `[a]` at the right end of `transposeTableau T`. -/
theorem transposeTableau_rowInsert_of_forall_le {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {a : ℕ+} (hle : ∀ x ∈ T.getD 0 [], x ≤ a) :
    transposeTableau (rowInsert a T) = transposeTableau T ++ [[a]] := by
  have hhead : ∀ z ∈ T.headD [], z ≤ a := by cases T with | nil => simp | cons r rs => exact hle
  rw [rowInsert_of_forall_le hhead]
  cases T with
  | nil => simp [transposeTableau_def]
  | cons row rows =>
    obtain ⟨-, -, habove, hrows⟩ := List.isTableauRows_cons.mp hT
    rw [appendToRow_zero_cons, transposeTableau_def, List.headD_cons, List.length_append,
      List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · rw [transposeTableau_def, List.headD_cons]
      refine List.map_congr_left fun j hj ↦ ?_
      simp [List.filterMap_cons, List.getElem?_append_left (List.mem_range.mp hj)]
    · have hhead_rows : (rows.headD []).length ≤ row.length := by
        cases rows with | nil => simp | cons lower _ => exact habove.length_le
      simp [filterMap_getElem?_eq_nil_of_sortedGE hrows.sortedGE_map_length hhead_rows]

/-- If column-inserting `x` into a list of strictly increasing columns leaves every existing column
unchanged and appends `[x]` at the right end, then every column already contains `x`. -/
theorem forall_mem_of_colInsertCols_eq_append_singleton {α : Type*} [LinearOrder α] {x : α}
    {cols : List (List α)} (hs : ∀ col ∈ cols, col.SortedLT)
    (heq : colInsertCols x cols = cols ++ [[x]]) :
    ∀ col ∈ cols, x ∈ col := by
  induction cols with
  | nil => simp
  | cons col cols ih =>
    have hcol_sort : col.SortedLT := hs col List.mem_cons_self
    rw [colInsertCols_def, List.cons_append, List.cons.injEq] at heq
    have hx_col : x ∈ col := heq.1 ▸ mem_colBump_fst_self x col
    have hb : (colBump x col).2 = some x :=
      congrArg Prod.snd (colBump_eq_self_of_mem hcol_sort hx_col)
    have heq_tail : colInsertCols x cols = cols ++ [[x]] := by simpa [hb] using heq.2
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc
    · exact hx_col
    · exact ih (fun c' hc' ↦ hs c' (List.mem_cons_of_mem _ hc')) heq_tail c hc

/-- When `a` is at least every entry in row `0` of a semistandard tableau `T`, left insertion
`colInsert a T` agrees with right insertion `rowInsert a T` if and only if every column of `T`
contains `a`. -/
theorem colInsert_eq_rowInsert_iff_forall_mem_transposeTableau {T : List (List ℕ+)}
    (hT : T.IsTableauRows) {a : ℕ+} (hle : ∀ x ∈ T.getD 0 [], x ≤ a) :
    colInsert a T = rowInsert a T ↔ ∀ col ∈ transposeTableau T, a ∈ col := by
  constructor
  · intro heq
    have hcols : colInsertCols a (transposeTableau T) = transposeTableau T ++ [[a]] := by
      rw [← transposeTableau_colInsert hT a, heq, transposeTableau_rowInsert_of_forall_le hT hle]
    exact forall_mem_of_colInsertCols_eq_append_singleton
      (isTableauCols_transposeTableau hT).sortedLT hcols
  · intro hcol
    have hhead : ∀ z ∈ T.headD [], z ≤ a := by cases T with | nil => simp | cons r rs => exact hle
    rw [colInsert_of_forall_mem_transposeTableau hT hcol, rowInsert_of_forall_le hhead]

/-- If every column of a semistandard tableau `T` contains `a`, then every entry in row `0` of `T`
is at most `a`. -/
theorem le_of_mem_row_zero_of_forall_mem_transposeTableau {α : Type*} [LinearOrder α]
    {T : List (List α)} (hT : T.IsTableauRows) {a : α}
    (hcol : ∀ col ∈ transposeTableau T, a ∈ col) {x : α} (hx : x ∈ T.getD 0 []) : x ≤ a := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj0 : j < (T.headD []).length := by cases T with | nil => simp at hj | cons r rs => exact hj
  have hjC : j < (transposeTableau T).length := by rwa [length_transposeTableau]
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem (hcol _ (List.getElem_mem hjC))
  have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
  have hi0 : 0 < (transposeTableau T)[j].length := Nat.zero_lt_of_lt hi
  rw [List.getD_eq_getElem _ _ hjC, List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hj] at hq
  rw [← Option.some.inj hq, ← hai]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact le_rfl
  · exact ((List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp
      ((isTableauCols_transposeTableau hT).sortedLT _ (List.getElem_mem hjC))))
        0 i hi0 hi hipos).le

end ColInsertBridge

/-! ### Single-letter centralizers: column and row characterizations -/

section SingletonCentralizer

/-- **Theorem**: a word `w : List ℕ+` belongs to `centralizer [a]` if and
only if every column of `insertionTableau w` contains `a`. -/
theorem mem_centralizer_singleton_iff_col (a : ℕ+) (w : List ℕ+) :
    w ∈ centralizer [a] ↔ ∀ col ∈ transposeTableau (insertionTableau w), a ∈ col := by
  have hT := isTableauRows_insertionTableau w
  have hcomm : w ∈ centralizer [a] ↔
      colInsert a (insertionTableau w) = rowInsert a (insertionTableau w) := by
    rw [mem_centralizer_iff_insertionTableau_eq, show [a] ++ w = a :: w from rfl,
      insertionTableau_cons, insertionTableau_append_singleton]
  rw [hcomm]
  refine ⟨fun heq ↦ ?_, fun hcol ↦ (colInsert_eq_rowInsert_iff_forall_mem_transposeTableau hT
    (fun x hx ↦ le_of_mem_row_zero_of_forall_mem_transposeTableau hT hcol hx)).mpr hcol⟩
  have hle := le_of_mem_row_zero_of_mem_centralizer (hcomm.mpr heq) (by simp) List.mem_cons_self
  exact (colInsert_eq_rowInsert_iff_forall_mem_transposeTableau hT hle).mp heq

private theorem lt_countP_iff_of_sortedLE {α : Type*} [Preorder α] {row : List α}
    (hs : row.SortedLE) {P : α → Bool}
    (hdown : ∀ {x y : α}, x ≤ y → P y = true → P x = true) (j : ℕ) :
    j < row.countP P ↔ ∃ hj : j < row.length, P row[j] = true := by
  induction row generalizing j with
  | nil => simp
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp (List.sortedLE_iff_pairwise.mp hs)
    have hxs : xs.SortedLE := List.sortedLE_iff_pairwise.mpr hpw.2
    rw [List.countP_cons]
    by_cases hPx : P x = true
    · simp only [hPx, ↓reduceIte]
      cases j with
      | zero => exact ⟨fun _ ↦ ⟨Nat.zero_lt_succ _, hPx⟩, fun _ ↦ Nat.zero_lt_succ _⟩
      | succ j =>
        rw [Nat.add_lt_add_iff_right, ih hxs j]
        simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
    · have hPx_false : P x = false := Bool.eq_false_iff.mpr hPx
      have hxs_zero : xs.countP P = 0 :=
        List.countP_eq_zero.mpr fun z hz hPz ↦ hPx (hdown (hpw.1 z hz) hPz)
      simp only [hPx_false, Bool.false_eq_true, ↓reduceIte, hxs_zero, add_zero, Nat.not_lt_zero,
        false_iff, not_exists]
      intro hj hPz
      have hle0 : x ≤ (x :: xs)[j] := by
        cases j with | zero => exact le_rfl | succ j => exact hpw.1 _ (List.getElem_mem _)
      exact hPx (hdown hle0 hPz)

private theorem countP_le_of_sortedLE_imp {α : Type*} [Preorder α] {r₁ r₂ : List α}
    (hs₁ : r₁.SortedLE) (hs₂ : r₂.SortedLE) {P₁ P₂ : α → Bool}
    (hd₁ : ∀ {x y : α}, x ≤ y → P₁ y = true → P₁ x = true)
    (hd₂ : ∀ {x y : α}, x ≤ y → P₂ y = true → P₂ x = true)
    (himp : ∀ j, (∃ hj : j < r₁.length, P₁ r₁[j] = true) → ∃ hj : j < r₂.length, P₂ r₂[j] = true) :
    r₁.countP P₁ ≤ r₂.countP P₂ := by
  by_contra hgt
  obtain ⟨hj, hP⟩ := (lt_countP_iff_of_sortedLE hs₁ hd₁ (r₂.countP P₂)).mp (Nat.not_le.mp hgt)
  exact lt_irrefl _ ((lt_countP_iff_of_sortedLE hs₂ hd₂ (r₂.countP P₂)).mpr (himp _ ⟨hj, hP⟩))

private theorem mem_iff_col_iff_of_sortedLT {α : Type*} [LinearOrder α] {col : List α}
    (hs : col.SortedLT) (a : α) :
    a ∈ col ↔
      (∃ h0 : 0 < col.length, col[0] ≤ a) ∧
        ∀ i : ℕ, ((∃ hi : i < col.length, col[i] < a) ↔
          (∃ hi1 : i + 1 < col.length, col[i + 1] ≤ a)) := by
  have hpw := List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hs)
  constructor
  · intro ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    refine ⟨⟨Nat.zero_lt_of_lt hk, ?_⟩, fun i ↦ ⟨fun ⟨hi, hlt⟩ ↦ ?_, fun ⟨hi1, hle⟩ ↦ ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_rfl
      · exact (hpw 0 k (Nat.zero_lt_of_lt hk) hk hkpos).le
    · have hik : i < k := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hki
        · exact lt_irrefl _ hlt
        · exact not_lt.mpr (hpw k i hk hi hki).le hlt
      have hik1 : i + 1 ≤ k := Nat.succ_le_of_lt hik
      refine ⟨hik1.trans_lt hk, ?_⟩
      rcases eq_or_lt_of_le hik1 with rfl | hik'
      · exact le_rfl
      · exact (hpw (i + 1) k (hik1.trans_lt hk) hk hik').le
    · exact ⟨Nat.lt_of_succ_lt hi1, (hpw i (i + 1) (Nat.lt_of_succ_lt hi1) hi1
        (Nat.lt_succ_self i)).trans_le hle⟩
  · rintro ⟨⟨h0, hle0⟩, hstep⟩
    suffices hreach : ∀ d k (hk : k < col.length), col.length - k ≤ d → col[k] ≤ a → a ∈ col from
      hreach col.length 0 h0 (Nat.sub_zero _).le hle0
    intro d
    induction d with
    | zero => intro k hk hd _; omega
    | succ d ih =>
      intro k hk hd hlek
      rcases eq_or_lt_of_le hlek with rfl | hltk
      · exact List.getElem_mem hk
      · obtain ⟨hk1, hlek1⟩ := (hstep k).mp ⟨hk, hltk⟩
        exact ih (k + 1) hk1 (by omega) hlek1

private theorem lt_getD_transposeTableau_iff {α : Type*} {M : List (List α)}
    (hM : (M.map List.length).SortedGE) (j i : ℕ) :
    i < ((transposeTableau M).getD j []).length ↔ j < (M.getD i []).length := by
  have hq := getElem?_getD_transposeTableau hM j i
  constructor
  · intro hi; rw [List.getElem?_eq_getElem hi] at hq
    by_contra hj; rw [List.getElem?_eq_none (Nat.not_lt.mp hj)] at hq; cases hq
  · intro hj; rw [List.getElem?_eq_getElem hj] at hq
    by_contra hi; rw [List.getElem?_eq_none (Nat.not_lt.mp hi)] at hq; cases hq

/-- Column-vs-row equivalence for a single letter `a` in any semistandard tableau `T`: every
column of `T` contains `a` iff row `0` is bounded above by `a` and
`#(row i < a) = #(row (i + 1) ≤ a)` for every `i`. -/
theorem forall_mem_transposeTableau_iff_row_countP {α : Type*} [LinearOrder α]
    {T : List (List α)} (hT : T.IsTableauRows) (a : α) :
    (∀ col ∈ transposeTableau T, a ∈ col) ↔
      (∀ x ∈ T.getD 0 [], x ≤ a) ∧
        ∀ i : ℕ, (T.getD i []).countP (· < a) = (T.getD (i + 1) []).countP (· ≤ a) := by
  have hM := hT.sortedGE_map_length
  have hC := isTableauCols_transposeTableau hT
  have hsort_row (i : ℕ) : (T.getD i []).SortedLE := by
    by_cases hi : i < T.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hT.sortedLE _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; exact List.sortedLE_nil
  have hcell (P : α → Prop) (j i : ℕ) :
      (∃ hj : j < (T.getD i []).length, P (T.getD i [])[j]) ↔
        ∃ hi : i < ((transposeTableau T).getD j []).length,
          P ((transposeTableau T).getD j [])[i] := by
    constructor
    · rintro ⟨hj, hP⟩
      have hi := (lt_getD_transposeTableau_iff hM j i).mpr hj
      have hq := getElem?_getD_transposeTableau hM j i
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at hq
      exact ⟨hi, hq ▸ hP⟩
    · rintro ⟨hi, hP⟩
      have hj := (lt_getD_transposeTableau_iff hM j i).mp hi
      have hq := getElem?_getD_transposeTableau hM j i
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at hq
      exact ⟨hj, hq.symm ▸ hP⟩
  have hrow0_iff :
      (∀ x ∈ T.getD 0 [], x ≤ a) ↔
        ∀ (j : ℕ) (hj : j < (transposeTableau T).length),
          ∃ h0 : 0 < (transposeTableau T)[j].length, (transposeTableau T)[j][0] ≤ a := by
    constructor
    · intro h0 j hj
      have hj0 : j < (T.getD 0 []).length := by
        cases T with | nil => simp at hj | cons row rows => simpa [length_transposeTableau] using hj
      obtain ⟨hi0, hle⟩ := (hcell (· ≤ a) j 0).mp ⟨hj0, h0 _ (List.getElem_mem hj0)⟩
      simp only [List.getD_eq_getElem _ _ hj] at hi0 hle; exact ⟨hi0, hle⟩
    · intro hcol x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjC : j < (transposeTableau T).length := by
        cases T with | nil => simp at hj | cons row rows => simpa [length_transposeTableau] using hj
      obtain ⟨h0, hle⟩ := hcol j hjC
      have hex : ∃ h0 : 0 < ((transposeTableau T).getD j []).length,
          ((transposeTableau T).getD j [])[0] ≤ a := by
        simp only [List.getD_eq_getElem _ _ hjC]; exact ⟨h0, hle⟩
      exact ((hcell (· ≤ a) j 0).mpr hex).2
  have hrow_iff :
      (∀ i : ℕ, (T.getD i []).countP (· < a) = (T.getD (i + 1) []).countP (· ≤ a)) ↔
        ∀ (j : ℕ) (hj : j < (transposeTableau T).length) (i : ℕ),
          (∃ hi : i < (transposeTableau T)[j].length, (transposeTableau T)[j][i] < a) ↔
            ∃ hi1 : i + 1 < (transposeTableau T)[j].length, (transposeTableau T)[j][i + 1] ≤ a := by
    have hnat : ∀ i : ℕ,
        (T.getD i []).countP (· < a) = (T.getD (i + 1) []).countP (· ≤ a) ↔
          ∀ j : ℕ,
            (∃ hi : i < ((transposeTableau T).getD j []).length,
              ((transposeTableau T).getD j [])[i] < a) ↔
              ∃ hi1 : i + 1 < ((transposeTableau T).getD j []).length,
                ((transposeTableau T).getD j [])[i + 1] ≤ a := by
      intro i
      have hd1 : ∀ {x y : α}, x ≤ y → decide (y < a) = true → decide (x < a) = true := by
        intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact hxy.trans_lt hy
      have hd2 : ∀ {x y : α}, x ≤ y → decide (y ≤ a) = true → decide (x ≤ a) = true := by
        intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact hxy.trans hy
      refine ⟨fun heq j ↦ ?_, fun hall ↦ le_antisymm ?_ ?_⟩
      · have hjlt : j < (T.getD i []).countP (· < a) ↔
            j < (T.getD (i + 1) []).countP (· ≤ a) := by rw [heq]
        rw [lt_countP_iff_of_sortedLE (hsort_row i) hd1,
            lt_countP_iff_of_sortedLE (hsort_row (i + 1)) hd2] at hjlt
        simp only [decide_eq_true_eq] at hjlt
        rwa [hcell (· < a) j i, hcell (· ≤ a) j (i + 1)] at hjlt
      · refine countP_le_of_sortedLE_imp (hsort_row i) (hsort_row (i + 1)) hd1 hd2 fun j hj ↦ ?_
        simp only [decide_eq_true_eq] at hj ⊢
        exact (hcell (· ≤ a) j (i + 1)).mpr ((hall j).mp ((hcell (· < a) j i).mp hj))
      · refine countP_le_of_sortedLE_imp (hsort_row (i + 1)) (hsort_row i) hd2 hd1 fun j hj ↦ ?_
        simp only [decide_eq_true_eq] at hj ⊢
        exact (hcell (· < a) j i).mpr ((hall j).mpr ((hcell (· ≤ a) j (i + 1)).mp hj))
    simp_rw [hnat]
    refine ⟨fun h j hj i ↦ by
        have hij := h i j; simp only [List.getD_eq_getElem _ _ hj] at hij; exact hij,
      fun h i j ↦ ?_⟩
    by_cases hj : j < (transposeTableau T).length
    · simp only [List.getD_eq_getElem _ _ hj]; exact h j hj i
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hj)]; simp
  rw [hrow0_iff, hrow_iff]
  refine ⟨fun hall ↦ ⟨fun j hj ↦
      ((mem_iff_col_iff_of_sortedLT (hC.sortedLT _ (List.getElem_mem hj)) a).mp
        (hall _ (List.getElem_mem hj))).1,
    fun j hj i ↦
      ((mem_iff_col_iff_of_sortedLT (hC.sortedLT _ (List.getElem_mem hj)) a).mp
        (hall _ (List.getElem_mem hj))).2 i⟩, fun ⟨h0, hstep⟩ col hcol ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
  exact (mem_iff_col_iff_of_sortedLT (hC.sortedLT _ (List.getElem_mem hj)) a).mpr
    ⟨h0 j hj, hstep j hj⟩

/-- **Theorem**: a word `w : List ℕ+` belongs to `centralizer [a]` if and
only if every entry in row `0` of `insertionTableau w` is at most `a` and for every `i : ℕ`, the
number of entries `< a` in row `i` equals the number of entries `≤ a` in row `i + 1`. -/
theorem mem_centralizer_singleton_iff_row (a : ℕ+) (w : List ℕ+) :
    w ∈ centralizer [a] ↔
      (∀ x ∈ (insertionTableau w).getD 0 [], x ≤ a) ∧
        ∀ i : ℕ, ((insertionTableau w).getD i []).countP (· < a) =
          ((insertionTableau w).getD (i + 1) []).countP (· ≤ a) :=
  (mem_centralizer_singleton_iff_col a w).trans
    (forall_mem_transposeTableau_iff_row_countP (isTableauRows_insertionTableau w) a)

end SingletonCentralizer

/-! ### Centralizer of `1`, longest weakly increasing subsequences, and Yamanouchi words -/

section CentralizerOneAndYamanouchi

/-- The length `\mathrm{lwi}(w)` of a longest weakly increasing subsequence of `w : List ℕ+`. -/
noncomputable def longestWeaklyIncreasing (w : List ℕ+) : ℕ := greeneInc w 1

/-- Unfolds `longestWeaklyIncreasing`. -/
theorem longestWeaklyIncreasing_def (w : List ℕ+) :
    longestWeaklyIncreasing w = greeneInc w 1 := rfl

@[simp]
theorem longestWeaklyIncreasing_nil : longestWeaklyIncreasing [] = 0 := greeneInc_nil 1

/-- By Schensted's theorem, `longestWeaklyIncreasing w` equals the length of row `0` of
`insertionTableau w`. -/
theorem longestWeaklyIncreasing_eq_length_row_zero (w : List ℕ+) :
    longestWeaklyIncreasing w = ((insertionTableau w).getD 0 []).length := by
  have hhead : (robinsonSchensted w).1.getD 0 [] = (robinsonSchensted w).1.headD [] := by
    cases (robinsonSchensted w).1 <;> rfl
  rw [longestWeaklyIncreasing_def, greeneInc_one, ← hhead, insertionTableau_def]

/-- Predicate on a position subset `S : Finset (Fin w.length)` expressing that the selected
letters form a weakly increasing subsequence of `w` whose rightmost selected letter equals `a`. -/
def IsWeaklyIncEndingWithPos (w : List ℕ+) (a : ℕ+) (S : Finset (Fin w.length)) : Prop :=
  IsKIncreasingSubword w 1 S ∧ ∃ p ∈ S, w[p.1] = a ∧ ∀ q ∈ S, q ≤ p

/-- The length `\mathrm{lwi}(w, a)` of a longest weakly increasing subsequence of `w : List ℕ+`
ending with `a` (and `0` if no such subsequence exists). -/
noncomputable def longestWeaklyIncreasingEndingWith (w : List ℕ+) (a : ℕ+) : ℕ :=
  (@Finset.filter (Finset (Fin w.length)) (IsWeaklyIncEndingWithPos w a)
    (Classical.decPred _) Finset.univ).sup Finset.card

/-- Unfolds `longestWeaklyIncreasingEndingWith`. -/
theorem longestWeaklyIncreasingEndingWith_def (w : List ℕ+) (a : ℕ+) :
    longestWeaklyIncreasingEndingWith w a =
      (@Finset.filter (Finset (Fin w.length)) (IsWeaklyIncEndingWithPos w a)
        (Classical.decPred _) Finset.univ).sup Finset.card := rfl

@[simp]
theorem longestWeaklyIncreasingEndingWith_nil (a : ℕ+) :
    longestWeaklyIncreasingEndingWith [] a = 0 := by
  classical
  rw [longestWeaklyIncreasingEndingWith_def]
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun S _ ↦ by simpa using Finset.card_le_univ S

/-- A weakly increasing subsequence of `w` ending with `a` is in particular a weakly increasing
subsequence of `w`. -/
theorem longestWeaklyIncreasingEndingWith_le (w : List ℕ+) (a : ℕ+) :
    longestWeaklyIncreasingEndingWith w a ≤ longestWeaklyIncreasing w := by
  classical
  rw [longestWeaklyIncreasingEndingWith_def, longestWeaklyIncreasing_def]
  exact Finset.sup_le fun S hS ↦ card_le_greeneInc (Finset.mem_filter.mp hS).2.1

/-- Lower-bound characterization of `longestWeaklyIncreasingEndingWith w a` for positive `m`. -/
theorem pos_le_longestWeaklyIncreasingEndingWith_iff {w : List ℕ+} {a : ℕ+} {m : ℕ}
    (hm : 0 < m) :
    m ≤ longestWeaklyIncreasingEndingWith w a ↔
      ∃ S : Finset (Fin w.length),
        IsKIncreasingSubword w 1 S ∧ (∃ p ∈ S, w[p.1] = a ∧ ∀ q ∈ S, q ≤ p) ∧ m ≤ S.card := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨S, h1, h2, hcard⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hsup : longestWeaklyIncreasingEndingWith w a ≤ m - 1 := by
      rw [longestWeaklyIncreasingEndingWith_def]
      exact Finset.sup_le fun S hS ↦
        Nat.le_sub_one_of_lt (hno S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2)
    omega
  · rw [longestWeaklyIncreasingEndingWith_def]
    exact hcard.trans
      (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩))

/-- **Corollary (`\label{C(1)}`, `(a) ↔ (b)`)**: `w ∈ centralizer [1]` iff every entry in row `0`
of `insertionTableau w` equals `1`. -/
theorem mem_centralizer_one_iff_row_zero (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔ ∀ x ∈ (insertionTableau w).getD 0 [], x = 1 := by
  rw [mem_centralizer_singleton_iff_row]
  refine ⟨fun ⟨hle, _⟩ x hx ↦ le_antisymm (hle x hx) x.pos,
    fun h1 ↦ ⟨fun x hx ↦ (h1 x hx).le, fun i ↦ ?_⟩⟩
  have hlt : ((insertionTableau w).getD i []).countP (· < (1 : ℕ+)) = 0 :=
    List.countP_eq_zero.mpr fun x _ hx ↦ by
      simp only [decide_eq_true_eq] at hx; exact not_lt.mpr x.pos hx
  have hle : ((insertionTableau w).getD (i + 1) []).countP (· ≤ (1 : ℕ+)) = 0 :=
    List.countP_eq_zero.mpr fun x hx hle1 ↦ by
      simp only [decide_eq_true_eq] at hle1
      have h2 := row_succ_le_of_mem_getD (isTableauRows_insertionTableau w) hx
      have h1' : (x : ℕ) ≤ 1 := hle1; omega
  rw [hlt, hle]

private theorem eq_one_of_lt_two {x : ℕ+} (hx : x < 2) : x = 1 :=
  Subtype.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.succ_le_of_lt x.2))

private theorem card_filter_eq_one_eq_count (w : List ℕ+) :
    (Finset.univ.filter fun i : Fin w.length ↦ w[i.1] = 1).card = w.count (1 : ℕ+) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [Finset.card_filter, Fin.sum_univ_succ, List.length_cons, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
    rw [← Finset.card_filter, ih]
    split_ifs <;> simp_all [Nat.add_comm]

/-- **Corollary (`\label{C(1)}`, `(b) ↔ (c)`)**: every entry in row `0` of `insertionTableau w`
equals `1` if and only if `longestWeaklyIncreasing w = longestWeaklyIncreasingEndingWith w 1`. -/
theorem row_zero_all_one_iff_lwi (w : List ℕ+) :
    (∀ x ∈ (insertionTableau w).getD 0 [], x = 1) ↔
      longestWeaklyIncreasing w = longestWeaklyIncreasingEndingWith w 1 := by
  let R₀ := (insertionTableau w).getD 0 []
  have hlwi : longestWeaklyIncreasing w = R₀.length := longestWeaklyIncreasing_eq_length_row_zero w
  constructor
  · intro hall
    rcases Nat.eq_zero_or_pos R₀.length with h0 | hpos
    · exact le_antisymm (by rw [hlwi, h0]; exact Nat.zero_le _)
        (longestWeaklyIncreasingEndingWith_le w 1)
    · refine le_antisymm ?_ (longestWeaklyIncreasingEndingWith_le w 1)
      rw [hlwi, pos_le_longestWeaklyIncreasingEndingWith_iff hpos]
      let S : Finset (Fin w.length) := Finset.univ.filter fun i : Fin w.length ↦ w[i.1] = 1
      have hR₀_le_w : R₀.length ≤ w.count (1 : ℕ+) := by
        rw [← List.count_eq_length.mpr fun x hx ↦ (hall x hx).symm,
          ← (flatten_insertionTableau_perm w).count_eq (1 : ℕ+)]
        cases hT : insertionTableau w <;> simp
      have hScard : S.card = w.count (1 : ℕ+) := card_filter_eq_one_eq_count w
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨S, (isKIncreasingSubword_iff w 1 S).mpr ⟨fun _ ↦ 0, fun i j _ _ ↦ ?_⟩,
        ⟨S.max' hSne, S.max'_mem hSne, (Finset.mem_filter.mp (S.max'_mem hSne)).2, S.le_max'⟩,
        by omega⟩
      have hi1 : w[i.1] = 1 := (Finset.mem_filter.mp i.2).2
      have hj1 : w[j.1] = 1 := (Finset.mem_filter.mp j.2).2
      rw [hi1, hj1]
  · intro heq
    rcases Nat.eq_zero_or_pos R₀.length with h0 | hpos
    · intro x hx
      have hnil : (insertionTableau w).getD 0 [] = [] := List.length_eq_zero_iff.mp h0
      rw [hnil] at hx; simp at hx
    · obtain ⟨S, hinc, ⟨p, hpS, hwp, hpmax⟩, hcard⟩ :=
        (pos_le_longestWeaklyIncreasingEndingWith_iff hpos).mp (by rw [← heq, hlwi])
      obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff w 1 S).mp hinc
      have hall1 : ∀ q ∈ S, w[q.1] = 1 := fun q hq ↦
        (eq_or_lt_of_le (hpmax q hq)).elim (· ▸ hwp) fun hlt ↦
          le_antisymm (hwp ▸ hc ⟨q, hq⟩ ⟨p, hpS⟩ hlt (Subsingleton.elim _ _)) w[q.1].pos
      have hS_le_w : S.card ≤ w.count (1 : ℕ+) :=
        (Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall1 i hi⟩).trans_eq
            (card_filter_eq_one_eq_count w)
      have hflatten_count : (insertionTableau w).flatten.count (1 : ℕ+) = R₀.count (1 : ℕ+) := by
        cases hT : insertionTableau w with
        | nil => simp [R₀, hT]
        | cons r rs =>
          simp only [R₀, hT, List.getD_cons_zero, List.flatten_cons, List.count_append]
          suffices hrs : rs.flatten.count (1 : ℕ+) = 0 by omega
          rw [List.count_eq_zero]; intro hmem
          obtain ⟨row, hrow, h1⟩ := List.mem_flatten.mp hmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
          have hge := row_succ_le_of_mem_getD (isTableauRows_insertionTableau w) (i := i + 1)
            (by rw [hT, List.getD_cons_succ, List.getD_eq_getElem _ _ hi]; exact h1)
          simp at hge
      have hR₀_count : R₀.count (1 : ℕ+) = R₀.length := by
        have := List.count_le_length (a := (1 : ℕ+)) (l := R₀)
        have := (flatten_insertionTableau_perm w).count_eq (1 : ℕ+); omega
      exact fun x hx ↦ (List.count_eq_length.mp hR₀_count x hx).symm

/-- **Corollary (`\label{C(1)}`, `(a) ↔ (c)`)**: `w ∈ centralizer [1]` iff
`longestWeaklyIncreasing w = longestWeaklyIncreasingEndingWith w 1`. -/
theorem mem_centralizer_one_iff_lwi (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔
      longestWeaklyIncreasing w = longestWeaklyIncreasingEndingWith w 1 :=
  (mem_centralizer_one_iff_row_zero w).trans (row_zero_all_one_iff_lwi w)

/-- A word `w : List ℕ+` is **Yamanouchi** if every suffix `s` of `w` contains at least as many
occurrences of `i` as of `i + 1` for every `i : ℕ+`. -/
def IsYamanouchi (w : List ℕ+) : Prop :=
  ∀ s : List ℕ+, s <:+ w → ∀ i : ℕ+, s.count (i + 1) ≤ s.count i

/-- Unfolds `IsYamanouchi`. -/
theorem isYamanouchi_def (w : List ℕ+) :
    IsYamanouchi w ↔ ∀ s : List ℕ+, s <:+ w → ∀ i : ℕ+, s.count (i + 1) ≤ s.count i := Iff.rfl

@[simp]
theorem isYamanouchi_nil : IsYamanouchi [] := fun s hs i ↦ by
  rw [List.suffix_nil.mp hs]; simp

theorem isYamanouchi_cons_iff {a : ℕ+} {w : List ℕ+} :
    IsYamanouchi (a :: w) ↔
      IsYamanouchi w ∧ ∀ i : ℕ+, (a :: w).count (i + 1) ≤ (a :: w).count i :=
  ⟨fun h ↦ ⟨fun s hs i ↦ h s (hs.trans (List.suffix_cons a w)) i, h (a :: w) (List.suffix_refl _)⟩,
    fun ⟨hw, hself⟩ s hs i ↦ (List.suffix_cons_iff.mp hs).elim (· ▸ hself i) (fun hs' ↦ hw s hs' i)⟩

private theorem colInsertCols_append_of_forall_mem {α : Type*} [LinearOrder α] {y : α}
    {L rest : List (List α)} (hs : ∀ col ∈ L, col.SortedLT) (hy : ∀ col ∈ L, y ∈ col) :
    colInsertCols y (L ++ rest) = L ++ colInsertCols y rest := by
  induction L with
  | nil => rfl
  | cons col L ih =>
    rw [List.cons_append, colInsertCols_cons_of_mem _ (hs col List.mem_cons_self)
      (hy col List.mem_cons_self), ih (fun c hc ↦ hs c (List.mem_cons_of_mem _ hc))
      (fun c hc ↦ hy c (List.mem_cons_of_mem _ hc)), List.cons_append]

private theorem colInsertCols_two_replicate_two (q : ℕ) :
    colInsertCols (2 : ℕ+) (List.replicate q [2]) = List.replicate (q + 1) [2] := by
  rw [colInsertCols_of_forall_mem
      (fun _ hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide)
      (fun _ hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; simp),
    List.replicate_succ']

private theorem colInsertCols_one_replicate_one_two (s q : ℕ) :
    colInsertCols (1 : ℕ+) (List.replicate s [1] ++ List.replicate q [2]) =
      List.replicate (s + 1) [1] ++ List.replicate q [2] := by
  rw [colInsertCols_append_of_forall_mem
    (fun _ hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide)
    (fun _ hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; simp)]
  cases q with
  | zero => simp [List.replicate_succ']
  | succ q =>
    rw [List.replicate_succ, colInsertCols_def]; dsimp only
    rw [colBump_cons_of_le [] (by decide : (1 : ℕ+) ≤ 2),
      Option.elim_some, colInsertCols_two_replicate_two]; dsimp only
    simp only [List.replicate_succ', List.append_assoc,
      List.singleton_append, ← List.replicate_succ]

private theorem colInsertCols_two_replicate_one_succ (s q : ℕ) :
    colInsertCols (2 : ℕ+) (List.replicate (s + 1) [1] ++ List.replicate q [2]) =
      [1, 2] :: List.replicate s [1] ++ List.replicate q [2] := by
  rw [List.replicate_succ, List.cons_append, colInsertCols_def]; dsimp only
  rw [colBump_cons_of_lt [] (by decide : (1 : ℕ+) < 2),
    colBump_nil, Option.elim_none, List.cons_append]

private theorem colInsertCols_one_blocks {L : List (List ℕ+)}
    (hL_sort : ∀ col ∈ L, col.SortedLT) (hL1 : ∀ col ∈ L, (1 : ℕ+) ∈ col) (s q : ℕ) :
    colInsertCols (1 : ℕ+) (L ++ List.replicate s [1] ++ List.replicate q [2]) =
      L ++ List.replicate (s + 1) [1] ++ List.replicate q [2] := by
  rw [List.append_assoc L, colInsertCols_append_of_forall_mem hL_sort hL1,
    colInsertCols_one_replicate_one_two, ← List.append_assoc]

private theorem colInsertCols_two_blocks_zero {L : List (List ℕ+)}
    (hL_sort : ∀ col ∈ L, col.SortedLT) (hL2 : ∀ col ∈ L, (2 : ℕ+) ∈ col) (q : ℕ) :
    colInsertCols (2 : ℕ+) (L ++ List.replicate 0 [1] ++ List.replicate q [2]) =
      L ++ List.replicate 0 [1] ++ List.replicate (q + 1) [2] := by
  rw [List.replicate_zero, List.append_nil,
    colInsertCols_append_of_forall_mem hL_sort hL2, colInsertCols_two_replicate_two]

private theorem colInsertCols_two_blocks_succ {L : List (List ℕ+)}
    (hL_sort : ∀ col ∈ L, col.SortedLT) (hL2 : ∀ col ∈ L, (2 : ℕ+) ∈ col) (s q : ℕ) :
    colInsertCols (2 : ℕ+) (L ++ List.replicate (s + 1) [1] ++ List.replicate q [2]) =
      (L ++ [[1, 2]]) ++ List.replicate s [1] ++ List.replicate q [2] := by
  rw [List.append_assoc L, colInsertCols_append_of_forall_mem hL_sort hL2,
    colInsertCols_two_replicate_one_succ]; simp [List.append_assoc]

private theorem eq_one_or_two_of_le_two {a : ℕ+} (ha : (a : ℕ) ≤ 2) : a = 1 ∨ a = 2 := by
  rcases lt_trichotomy a 2 with hlt | rfl | hgt
  · exact Or.inl (eq_one_of_lt_two hlt)
  · exact Or.inr rfl
  · exact absurd hgt (not_lt.mpr ha)

private theorem exists_one_two_col_blocks (w : List ℕ+) (hw2 : ∀ x ∈ w, (x : ℕ) ≤ 2) :
    ∃ r s q : ℕ,
      transposeTableau (insertionTableau w) =
        List.replicate r [1, 2] ++ List.replicate s [1] ++ List.replicate q [2] ∧
      r + s = w.count 1 ∧ r + q = w.count 2 := by
  have hrep12_sort : ∀ r : ℕ, ∀ col ∈ List.replicate r [(1 : ℕ+), 2], col.SortedLT :=
    fun r col hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide
  induction w with
  | nil => exact ⟨0, 0, 0, by simp, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨r, s, q, hC, hr1, hr2⟩ := ih fun x hx ↦ hw2 x (List.mem_cons_of_mem _ hx)
    have hstep : transposeTableau (insertionTableau (a :: w)) =
        colInsertCols a (transposeTableau (insertionTableau w)) := by
      rw [insertionTableau_cons, transposeTableau_colInsert (isTableauRows_insertionTableau w) a]
    rcases eq_one_or_two_of_le_two (hw2 a List.mem_cons_self) with rfl | rfl
    · refine ⟨r, s + 1, q, ?_, by simp; omega, by simp [hr2]⟩
      rw [hstep, hC, colInsertCols_one_blocks (hrep12_sort r) (by simp)]
    · cases s with
      | zero =>
        refine ⟨r, 0, q + 1, ?_, by simp [hr1], by simp; omega⟩
        rw [hstep, hC, colInsertCols_two_blocks_zero (hrep12_sort r) (by simp)]
      | succ s =>
        refine ⟨r + 1, s, q, ?_, by simp; omega, by simp; omega⟩
        rw [hstep, hC, colInsertCols_two_blocks_succ (hrep12_sort r) (by simp)]
        simp [List.replicate_succ', List.append_assoc]

private theorem one_in_replicate_blocks_iff (r s q : ℕ) :
    (∀ col ∈ List.replicate r [(1 : ℕ+), 2] ++ List.replicate s [1] ++ List.replicate q [2],
      (1 : ℕ+) ∈ col) ↔ q = 0 := by
  constructor
  · intro h; by_contra hq0
    have := h [2] (List.mem_append_right _ (List.mem_replicate.mpr ⟨hq0, rfl⟩)); simp at this
  · rintro rfl col hcol
    simp only [List.mem_append, List.replicate_zero, List.not_mem_nil, or_false,
      List.mem_replicate] at hcol
    rcases hcol with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- **Corollary (`\label{C(1)}`, `(d) ↔ (e)`)**: a word `w : List ℕ+` with letters in `{1, 2}`
lies in `centralizer [1]` if and only if `w` is a Yamanouchi word. -/
theorem mem_centralizer_one_iff_isYamanouchi (w : List ℕ+) (hw2 : ∀ x ∈ w, (x : ℕ) ≤ 2) :
    w ∈ centralizer [(1 : ℕ+)] ↔ IsYamanouchi w := by
  have hrep12_sort : ∀ r : ℕ, ∀ col ∈ List.replicate r [(1 : ℕ+), 2], col.SortedLT :=
    fun r col hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide
  induction w with
  | nil => simp
  | cons a w ih =>
    have hw2' : ∀ x ∈ w, (x : ℕ) ≤ 2 := fun x hx ↦ hw2 x (List.mem_cons_of_mem _ hx)
    have hcons_iff : (a :: w) ∈ centralizer [(1 : ℕ+)] ↔
        w ∈ centralizer [(1 : ℕ+)] ∧ (a :: w).count 2 ≤ (a :: w).count 1 := by
      obtain ⟨r, s, q, hC, hr1, hr2⟩ := exists_one_two_col_blocks w hw2'
      have hw_iff : w ∈ centralizer [(1 : ℕ+)] ↔ q = 0 := by
        rw [mem_centralizer_singleton_iff_col, hC, one_in_replicate_blocks_iff]
      have hstep : transposeTableau (insertionTableau (a :: w)) =
          colInsertCols a (transposeTableau (insertionTableau w)) := by
        rw [insertionTableau_cons, transposeTableau_colInsert (isTableauRows_insertionTableau w) a]
      rcases eq_one_or_two_of_le_two (hw2 a List.mem_cons_self) with rfl | rfl
      · have h12 : (1 : ℕ+) ≠ 2 := by decide
        have haw_iff : ((1 : ℕ+) :: w) ∈ centralizer [(1 : ℕ+)] ↔ q = 0 := by
          rw [mem_centralizer_singleton_iff_col, hstep, hC,
            colInsertCols_one_blocks (hrep12_sort r) (by simp), one_in_replicate_blocks_iff]
        rw [haw_iff, hw_iff]
        refine ⟨fun hq ↦ ⟨hq, ?_⟩, fun ⟨hq, _⟩ ↦ hq⟩
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, h12, add_zero]; omega
      · have h21 : (2 : ℕ+) ≠ 1 := by decide
        cases s with
        | zero =>
          have haw_iff : ((2 : ℕ+) :: w) ∈ centralizer [(1 : ℕ+)] ↔ q + 1 = 0 := by
            rw [mem_centralizer_singleton_iff_col, hstep, hC,
              colInsertCols_two_blocks_zero (hrep12_sort r) (by simp), one_in_replicate_blocks_iff]
          rw [haw_iff, hw_iff]
          refine ⟨fun hq1 ↦ by omega, fun ⟨hq, hcnt⟩ ↦ ?_⟩
          simp only [List.count_cons, beq_iff_eq, ↓reduceIte, h21, add_zero] at hcnt; omega
        | succ s =>
          have haw_iff : ((2 : ℕ+) :: w) ∈ centralizer [(1 : ℕ+)] ↔ q = 0 := by
            rw [mem_centralizer_singleton_iff_col, hstep, hC,
              colInsertCols_two_blocks_succ (hrep12_sort r) (by simp), ← List.replicate_succ']
            exact one_in_replicate_blocks_iff (r + 1) s q
          rw [haw_iff, hw_iff]
          refine ⟨fun hq ↦ ⟨hq, ?_⟩, fun ⟨hq, _⟩ ↦ hq⟩
          simp only [List.count_cons, beq_iff_eq, ↓reduceIte, h21, add_zero]; omega
    have hih : w ∈ centralizer [(1 : ℕ+)] ↔ IsYamanouchi w := ih hw2'
    rw [hcons_iff, isYamanouchi_cons_iff]
    refine ⟨fun ⟨hw1, hcnt⟩ ↦ ⟨hih.mp hw1, fun i ↦ ?_⟩, fun ⟨hy, hall⟩ ↦ ⟨hih.mpr hy, hall 1⟩⟩
    rcases lt_trichotomy i 1 with hlt | rfl | hgt
    · exact absurd hlt (not_lt.mpr (Nat.succ_le_of_lt i.2))
    · exact hcnt
    · have h0 : (a :: w).count (i + 1) = 0 := List.count_eq_zero.mpr fun hmem ↦ by
        have h1 : 1 < (i : ℕ) := hgt; have h2 : (i : ℕ) + 1 ≤ 2 := hw2 _ hmem; omega
      rw [h0]; exact Nat.zero_le _

end CentralizerOneAndYamanouchi

/-! ### Centralizers of `[1, 2]` and `[2, 1, 2]` -/

section ShortOneTwoCentralizers

private theorem split_cols_of_isTwoRowOneTwoCols {C : List (List ℕ+)} (hC : C.IsTableauCols)
    (ha : ∀ col ∈ C, col.length = 1 → col = [1] ∨ col = [2])
    (hb : ∀ col ∈ C, 2 ≤ col.length → (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    ∃ (L : List (List ℕ+)) (s q : ℕ),
      C = L ++ List.replicate s [1] ++ List.replicate q [2] ∧
      ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col := by
  induction C with
  | nil => exact ⟨[], 0, 0, rfl, by simp⟩
  | cons col C ih =>
    obtain ⟨hne, hs, hleft, hC'⟩ := List.isTableauCols_cons.mp hC
    obtain ⟨L, s, q, hCeq, hL⟩ := ih hC'
      (fun c hc ↦ ha c (List.mem_cons_of_mem _ hc)) (fun c hc ↦ hb c (List.mem_cons_of_mem _ hc))
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)) with hlen1 | hlen2
    · have hcol12 : col = [1] ∨ col = [2] := ha col List.mem_cons_self hlen1.symm
      have hLnil : L = [] := by
        cases L with
        | nil => rfl
        | cons c L =>
          have hhead : (C.headD []).length ≤ col.length := hleft.length_le
          rw [hCeq] at hhead; simp only [List.cons_append, List.headD_cons, ← hlen1] at hhead
          have := (hL c List.mem_cons_self).1; omega
      subst hLnil
      rcases hcol12 with rfl | rfl
      · exact ⟨[], s + 1, q, by simp [hCeq, List.replicate_succ], by simp⟩
      · have hszero : s = 0 := by
          cases s with
          | zero => rfl
          | succ s =>
            have hle := hleft.getElem_le 0 (by simp) (by simp [hCeq, List.replicate_succ])
            simp [hCeq, List.replicate_succ] at hle
        subst hszero; exact ⟨[], 0, q + 1, by simp [hCeq, List.replicate_succ], by simp⟩
    · have hcol_in := hb col List.mem_cons_self hlen2
      refine ⟨col :: L, s, q, by rw [hCeq, List.cons_append, List.cons_append], fun c hc ↦ ?_⟩
      exact (List.mem_cons.mp hc).elim (· ▸ ⟨hlen2, hs, hcol_in⟩) (hL c)

private theorem head_two_of_cols_blocks {L : List (List ℕ+)}
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    ∀ col ∈ L, col[0]? = some 1 ∧ col[1]? = some 2 := by
  intro col hcol
  obtain ⟨hlen, hsort, h1, h2⟩ := hL col hcol
  have hpw := List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hsort)
  have h0 : col[0] = 1 := by
    obtain ⟨i, hi, h1i⟩ := List.getElem_of_mem h1
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact h1i
    · exact le_antisymm ((hpw 0 i (by omega) hi hipos).le.trans h1i.le) col[0].pos
  have h1' : col[1] = 2 := by
    obtain ⟨i, hi, h2i⟩ := List.getElem_of_mem h2
    rcases lt_trichotomy i 1 with hilt | rfl | higt
    · have hi0 : i = 0 := by omega
      subst hi0; rw [h0] at h2i; cases h2i
    · exact h2i
    · have hgt1 : (1 : ℕ+) < col[1] := by
        have hlt := hpw 0 1 (by omega) (by omega) Nat.zero_lt_one; rw [h0] at hlt; exact hlt
      have hle2 : col[1] ≤ (2 : ℕ+) := by
        have hle := (hpw 1 i (by omega) hi higt).le; rw [h2i] at hle; exact hle
      rcases lt_trichotomy col[1] 2 with hlt | heq | hgt
      · exact absurd (eq_one_of_lt_two hlt ▸ hgt1) (lt_irrefl 1)
      · exact heq
      · exact absurd hgt (not_lt.mpr hle2)
  exact ⟨by simp [List.getElem?_eq_getElem (by omega : 0 < col.length), h0],
         by simp [List.getElem?_eq_getElem (by omega : 1 < col.length), h1']⟩

private theorem row01_of_cols_blocks {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {L : List (List ℕ+)} {s q : ℕ}
    (hC : transposeTableau T = L ++ List.replicate s [1] ++ List.replicate q [2])
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    T.getD 0 [] = List.replicate (L.length + s) 1 ++ List.replicate q 2 ∧
      T.getD 1 [] = List.replicate L.length 2 := by
  have hL01 := head_two_of_cols_blocks hL
  refine ⟨?_, ?_⟩
  · have hlen0 : (T.getD 0 []).length = L.length + s + q := by
      have hhead : (T.getD 0 []).length = (transposeTableau T).length := by
        cases T <;> simp [length_transposeTableau]
      rw [hhead, hC]; simp; omega
    refine List.ext_getElem (by rw [hlen0]; simp) fun j hj1 _ ↦ ?_
    have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
    rw [List.getElem?_eq_getElem hj1, hC, List.getD_eq_getElem _ _ (by simp; omega)] at hq
    by_cases hjL : j < L.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hjL,
        (hL01 L[j] (List.getElem_mem hjL)).1, Option.some.injEq] at hq
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; exact hq.symm
    · by_cases hjLs : j < L.length + s
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (Nat.not_lt.mp hjL), List.getElem_replicate] at hq
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp_all
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hq
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; simp_all
  · have hlen1 : (T.getD 1 []).length = L.length := by
      have hlen1' : (T.getD 1 []).length =
          (transposeTableau T).countP (fun col ↦ decide (1 < col.length)) := by
        conv_lhs => rw [← transposeTableau_transposeTableau_of_rows hT]
        exact length_getD_transposeTableau (isTableauCols_transposeTableau hT).sortedGE_map_length 1
      rw [hlen1', hC, List.countP_append, List.countP_append,
        List.countP_eq_length.mpr fun col hc ↦
          decide_eq_true (Nat.lt_of_lt_of_le Nat.one_lt_two (hL col hc).1),
        List.countP_eq_zero.mpr fun col hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide,
        List.countP_eq_zero.mpr fun col hc ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc; decide]
      omega
    refine List.ext_getElem (by rw [hlen1]; simp) fun j hj1 _ ↦ ?_
    have hjL : j < L.length := hlen1 ▸ hj1
    have hjC : j < (transposeTableau T).length := by rw [hC]; simp; omega
    have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 1
    have hcolj : (transposeTableau T)[j] = L[j] := by simp [hC, List.getElem_append_left, hjL]
    rw [List.getElem?_eq_getElem hj1, List.getD_eq_getElem _ _ hjC, hcolj,
      (hL01 L[j] (List.getElem_mem hjL)).2, Option.some.injEq] at hq
    rw [List.getElem_replicate]; exact hq.symm

private theorem rowInsert_two_of_cols_blocks {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {L : List (List ℕ+)} {s q : ℕ}
    (hC : transposeTableau T = L ++ List.replicate s [1] ++ List.replicate q [2])
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    transposeTableau (rowInsert 2 T) = L ++ List.replicate s [1] ++ List.replicate (q + 1) [2] := by
  have hrow0_le2 : ∀ x ∈ T.getD 0 [], x ≤ 2 := by
    rw [(row01_of_cols_blocks hT hC hL).1]; intro x hx
    rcases List.mem_append.mp hx with hx | hx <;>
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx <;> decide
  rw [transposeTableau_rowInsert_of_forall_le hT hrow0_le2, hC,
    List.append_assoc, List.replicate_succ']

private theorem rowInsert_one_of_cols_blocks_zero {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {L : List (List ℕ+)} {s : ℕ}
    (hC : transposeTableau T = L ++ List.replicate s [1] ++ List.replicate 0 [2])
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    transposeTableau (rowInsert 1 T) = L ++ List.replicate (s + 1) [1] ++ List.replicate 0 [2] := by
  have hrow0_le1 : ∀ x ∈ T.getD 0 [], x ≤ 1 := by
    rw [(row01_of_cols_blocks hT hC hL).1, List.replicate_zero, List.append_nil]
    intro x hx; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx; exact le_rfl
  rw [transposeTableau_rowInsert_of_forall_le hT hrow0_le1, hC, List.replicate_zero,
    List.append_nil, List.append_nil, List.append_assoc, List.replicate_succ']

private theorem getElem?_target_blocks (L : List (List ℕ+)) (s q j : ℕ) :
    ((L ++ [[(1 : ℕ+), 2]]) ++ List.replicate s [1] ++ List.replicate q [2])[j]? =
      if j < L.length then L[j]?
      else if j = L.length then some [1, 2]
      else if j < L.length + 1 + s then some [1]
      else if j < L.length + 1 + s + q then some [2]
      else none := by
  simp only [List.getElem?_append, List.length_append, List.length_singleton, List.length_replicate,
    List.getElem?_singleton, List.getElem?_replicate]
  split_ifs <;> first | rfl | omega

private theorem rowInsert_one_of_cols_blocks_succ {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {L : List (List ℕ+)} {s q : ℕ}
    (hC : transposeTableau T = L ++ List.replicate s [1] ++ List.replicate (q + 1) [2])
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    transposeTableau (rowInsert 1 T) =
      (L ++ [[1, 2]]) ++ List.replicate s [1] ++ List.replicate q [2] := by
  have hL01 := head_two_of_cols_blocks hL
  obtain ⟨hrow0, hrow1⟩ := row01_of_cols_blocks hT hC hL
  rcases hTeq : T with _ | ⟨r₀, rs⟩
  · simp [hTeq] at hrow0
  have hT_cons : (r₀ :: rs).IsTableauRows := hTeq ▸ hT
  obtain ⟨-, _, _, hrs⟩ := List.isTableauRows_cons.mp hT_cons
  simp only [hTeq, List.getD_cons_zero, List.getD_cons_succ] at hrow0 hrow1
  have hb1 : rowBump (1 : ℕ+) r₀ =
      (List.replicate (L.length + s + 1) 1 ++ List.replicate q 2, some (2 : ℕ+)) := by
    rw [hrow0, List.replicate_succ,
      rowBump_append (1 : ℕ+) (List.replicate (L.length + s) 1) (2 :: List.replicate q 2)
        (fun z hz ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hz; exact le_rfl),
      rowBump_cons_of_lt _ (by decide), List.replicate_succ', List.append_assoc]
    simp
  have hrow1_le2 : ∀ z ∈ rs.headD [], z ≤ (2 : ℕ+) := by
    have hhead : rs.headD [] = rs.getD 0 [] := by cases rs <;> rfl
    rw [hhead, hrow1]; intro z hz; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hz; exact le_rfl
  have hr1 : rowInsert (1 : ℕ+) (r₀ :: rs) =
      (List.replicate (L.length + s + 1) 1 ++ List.replicate q 2) :: appendToRow 2 0 rs := by
    rw [rowInsert_cons_of_eq_some rs (congrArg Prod.snd hb1), congrArg Prod.fst hb1,
      rowInsert_of_forall_le hrow1_le2]
  have hT1 : (rowInsert (1 : ℕ+) (r₀ :: rs)).IsTableauRows := hT_cons.rowInsert 1
  rw [hr1] at hT1 ⊢
  have hlen_lhs : (transposeTableau ((List.replicate (L.length + s + 1) (1 : ℕ+) ++
      List.replicate q 2) :: appendToRow 2 0 rs)).length = L.length + 1 + s + q := by
    rw [length_transposeTableau]; simp; omega
  refine List.ext_getElem (by rw [hlen_lhs]; simp; omega) fun j hj1 hj2 ↦ ?_
  have hcol_rhs :
      ((L ++ [[(1 : ℕ+), 2]]) ++ List.replicate s [1] ++ List.replicate q [2])[j] =
        if j < L.length then L.getD j []
        else if j = L.length then [1, 2]
        else if j < L.length + 1 + s then [1]
        else [2] := by
    have hq := getElem?_target_blocks L s q j
    rw [List.getElem?_eq_getElem hj2] at hq
    split_ifs at hq ⊢ <;> simp_all
  rw [hcol_rhs]
  refine List.ext_getElem? fun i ↦ ?_
  rw [← List.getD_eq_getElem _ _ hj1,
    getElem?_getD_transposeTableau hT1.sortedGE_map_length j i]
  rcases i with _ | _ | i
  · simp only [List.getD_cons_zero]
    by_cases hjL : j < L.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [hjL, (by omega : j < L.length + s + 1), (hL01 L[j] (List.getElem_mem hjL)).1]
    · simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      split_ifs <;> first | rfl | omega
  · have happ0 : (appendToRow (2 : ℕ+) 0 rs).getD 0 [] = List.replicate (L.length + 1) 2 := by
      have hget := getD_appendToRow (2 : ℕ+) (k := 0) (rows := rs) (Nat.zero_le _) 0
      simp only [↓reduceIte] at hget; rw [hget, hrow1, ← List.replicate_succ']
    simp only [List.getD_cons_succ, happ0]
    by_cases hjL : j < L.length
    · rw [List.getElem?_replicate]
      simp [hjL, (by omega : j < L.length + 1), (hL01 L[j] (List.getElem_mem hjL)).2]
    · simp only [List.getElem?_replicate]; split_ifs <;> first | rfl | omega
  · have happ_succ : (appendToRow (2 : ℕ+) 0 rs).getD (i + 1) [] = rs.getD (i + 1) [] := by
      rw [getD_appendToRow (2 : ℕ+) (k := 0) (rows := rs) (Nat.zero_le _) (i + 1)]; rfl
    simp only [List.getD_cons_succ, happ_succ]
    have hq_orig := getElem?_getD_transposeTableau hT_cons.sortedGE_map_length j (i + 2)
    simp only [List.getD_cons_succ] at hq_orig
    by_cases hjL : j < L.length
    · have h1 :
          transposeTableau (r₀ :: rs) = L ++ List.replicate s [1] ++ List.replicate (q + 1) [2] :=
        hTeq ▸ hC
      have hcolj : (transposeTableau (r₀ :: rs)).getD j [] = L[j] := by
        rw [h1, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left hjL]
      rw [hcolj] at hq_orig
      simp only [hjL, ↓reduceIte, List.getD_eq_getElem _ _ hjL]; exact hq_orig.symm
    · have hlen_rs : (rs.getD (i + 1) []).length ≤ L.length := by
        have hle0 := antitone_nat_of_succ_le (f := fun k ↦ (rs.getD k []).length)
          hrs.length_getD_succ_le (Nat.zero_le (i + 1))
        dsimp only at hle0; rwa [hrow1, List.length_replicate] at hle0
      rw [List.getElem?_eq_none (hlen_rs.trans (Nat.not_lt.mp hjL))]; symm; split_ifs <;> rfl

private theorem hL_append_one_two {L : List (List ℕ+)}
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    ∀ col ∈ L ++ [[(1 : ℕ+), 2]],
      2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col := fun col hc ↦
  (List.mem_append.mp hc).elim (hL col) fun h ↦ by
    simp only [List.mem_singleton] at h; subst h; exact ⟨le_rfl, by decide, by simp⟩

private theorem singleton_cols_one_or_two_of_row0_le_two {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (hrow0 : ∀ x ∈ T.getD 0 [], x ≤ (2 : ℕ+)) :
    ∀ col ∈ transposeTableau T, col.length = 1 → col = [1] ∨ col = [2] := by
  intro col hcol hlen
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨j, hj, hcol_eq⟩ := List.getElem_of_mem hcol
  have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
  rw [List.getD_eq_getElem _ _ hj, hcol_eq, List.getElem?_singleton] at hq
  rcases eq_one_or_two_of_le_two (hrow0 x (List.mem_of_getElem? hq.symm)) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mem_one_two_of_length_ge_two_of_row1_eq_two {T : List (List ℕ+)}
    (hT : T.IsTableauRows) (hrow1 : ∀ y ∈ T.getD 1 [], y = (2 : ℕ+)) :
    ∀ col ∈ transposeTableau T, 2 ≤ col.length → (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col := by
  have hC := isTableauCols_transposeTableau hT
  intro col hcol hlen2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
  have hq1 := getElem?_getD_transposeTableau hT.sortedGE_map_length j 1
  rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem (by omega : 1 < _)] at hq1
  have hc1_eq2 : (transposeTableau T)[j][1] = 2 := hrow1 _ (List.mem_of_getElem? hq1.symm)
  have h01 := (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp
    (hC.sortedLT _ (List.getElem_mem hj)))) 0 1 (by omega) hlen2 Nat.zero_lt_one
  rw [hc1_eq2] at h01
  have hc0_eq1 : (transposeTableau T)[j][0] = 1 := eq_one_of_lt_two h01
  exact ⟨hc0_eq1 ▸ List.getElem_mem (by omega), hc1_eq2 ▸ List.getElem_mem (by omega)⟩

private theorem no_head_two_colInsertCols_of_gt_two :
    ∀ {z : ℕ+}, (2 : ℕ+) < z →
      ∀ cols : List (List ℕ+), (∀ col ∈ cols, col.headD 1 ≠ 2) →
        ∀ col ∈ colInsertCols z cols, col.headD 1 ≠ 2 := by
  intro z hz cols
  induction cols generalizing z with
  | nil =>
    intro _ col hcol; rw [colInsertCols_nil, List.mem_singleton] at hcol; subst hcol; simp [hz.ne']
  | cons c cs ih =>
    intro hno col hcol
    have hc_no := hno c List.mem_cons_self
    have hcs_no : ∀ c' ∈ cs, c'.headD 1 ≠ 2 := fun c' hc' ↦ hno c' (List.mem_cons_of_mem _ hc')
    have hc_head : (colBump z c).1.headD 1 ≠ 2 := by
      cases c with
      | nil => simp [hz.ne']
      | cons x xs =>
        by_cases hzx : z ≤ x
        · rw [colBump_cons_of_le xs hzx]; simp [hz.ne']
        · rw [colBump_cons_of_lt xs (not_le.mp hzx)]; exact hc_no
    cases hb : (colBump z c).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cs hb, List.mem_cons] at hcol
      exact hcol.elim (· ▸ hc_head) (hcs_no col)
    | some y =>
      rw [colInsertCols_cons_of_eq_some cs hb, List.mem_cons] at hcol
      exact hcol.elim (· ▸ hc_head) (ih (hz.trans_le (le_of_colBump_snd_eq_some hb)) hcs_no col)

private theorem no_head_two_colInsertCols_one (cols : List (List ℕ+))
    (hno : ∀ col ∈ cols, col.headD 1 ≠ 2) :
    ∀ col ∈ colInsertCols (1 : ℕ+) cols, col.headD 1 ≠ 2 := by
  induction cols with
  | nil => intro col hcol; rw [colInsertCols_nil, List.mem_singleton] at hcol; subst hcol; decide
  | cons c cs ih =>
    intro col hcol
    have hc_no := hno c List.mem_cons_self
    have hcs_no : ∀ c' ∈ cs, c'.headD 1 ≠ 2 := fun c' hc' ↦ hno c' (List.mem_cons_of_mem _ hc')
    have hc_head : (colBump 1 c).1.headD 1 = 1 := by
      cases c with | nil => rfl | cons x xs => rw [colBump_cons_of_le xs x.pos]; rfl
    cases hb : (colBump 1 c).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cs hb, List.mem_cons] at hcol
      rcases hcol with rfl | hcol
      · rw [hc_head]; decide
      · exact hcs_no col hcol
    | some y =>
      rw [colInsertCols_cons_of_eq_some cs hb, List.mem_cons] at hcol
      rcases hcol with rfl | hcol
      · rw [hc_head]; decide
      · rcases lt_trichotomy y 2 with hlt | rfl | hgt
        · obtain rfl := eq_one_of_lt_two hlt; exact ih hcs_no col hcol
        · exfalso
          cases c with
          | nil => simp at hb
          | cons x xs =>
            rw [colBump_cons_of_le xs x.pos, Option.some.injEq] at hb; subst hb; exact hc_no rfl
        · exact no_head_two_colInsertCols_of_gt_two hgt cs hcs_no col hcol

private theorem no_head_two_colInsertCols_two_of_snd_gt_two :
    ∀ cols : List (List ℕ+), cols.IsTableauCols →
      (∀ col ∈ cols, col.headD 1 = 1) →
      (∃ col ∈ cols, ∃ z, (2 : ℕ+) < z ∧ col[1]? = some z) →
      ∀ col ∈ colInsertCols (2 : ℕ+) cols, col.headD 1 ≠ 2 := by
  intro cols
  induction cols with
  | nil => intro _ _ ⟨_, h, _⟩; simp at h
  | cons c cs ih =>
    intro hcols htop ⟨col₀, hcol₀, z₀, hz₀, hz₀_snd⟩ col hcol
    have hc1 := htop c List.mem_cons_self
    have hcs1 : ∀ c' ∈ cs, c'.headD 1 = 1 := fun c' hc' ↦ htop c' (List.mem_cons_of_mem _ hc')
    have hcs_no : ∀ c' ∈ cs, c'.headD 1 ≠ 2 := fun c' hc' ↦ by rw [hcs1 c' hc']; decide
    have hcs_cols := (List.isTableauCols_cons.mp hcols).2.2.2
    have hc_head : (colBump 2 c).1.headD 1 = 1 := by
      cases c with
      | nil => exact absurd rfl (List.isTableauCols_cons.mp hcols).1
      | cons x xs =>
        simp only [List.headD_cons] at hc1; subst hc1; rw [colBump_cons_of_lt xs (by decide)]; rfl
    cases hb : (colBump 2 c).2 with
    | none =>
      exfalso
      have hc_lt2 := (colBump_snd_eq_none_iff 2 c).mp hb
      have hc_len1 : c.length ≤ 1 := by
        by_contra hlen2; have hgt1 : 1 < c.length := by omega
        cases c with
        | nil => simp at hgt1
        | cons c0 cs' =>
          simp only [List.headD_cons] at hc1; subst hc1
          have h01 := (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp
            (hcols.sortedLT _ List.mem_cons_self))) 0 1 (by omega) hgt1 Nat.zero_lt_one
          have hx1 := eq_one_of_lt_two (hc_lt2 _ (List.getElem_mem hgt1))
          rw [hx1] at h01; exact lt_irrefl _ h01
      have hcol₀_len2 : 2 ≤ col₀.length := by
        rcases col₀ with _ | ⟨_, _ | _⟩ <;> simp at hz₀_snd ⊢
      rcases List.mem_cons.mp hcol₀ with rfl | hcol₀'
      · omega
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcol₀'
        have hlen_le := (List.pairwise_iff_getElem.mp hcols.isChain.pairwise
          0 (idx + 1) (by simp) (by simp; omega) (Nat.zero_lt_succ idx)).length_le
        simp at hlen_le; omega
    | some w' =>
      rw [colInsertCols_cons_of_eq_some cs hb, List.mem_cons] at hcol
      rcases hcol with rfl | hcol
      · rw [hc_head]; decide
      · rcases lt_trichotomy w' 2 with hlt | rfl | hgt
        · obtain rfl := eq_one_of_lt_two hlt
          exact absurd (le_of_colBump_snd_eq_some hb) (by decide)
        · rcases List.mem_cons.mp hcol₀ with rfl | hcol₀'
          · exfalso
            rcases col₀ with _ | ⟨x, _ | ⟨x₁, xs'⟩⟩
            · simp at hb
            · simp at hz₀_snd
            · simp only [List.headD_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq] at hc1 hz₀_snd
              obtain rfl : z₀ = x₁ := hz₀_snd.symm
              subst hc1
              rw [colBump_cons_of_lt (z₀ :: xs') (by decide : (1 : ℕ+) < 2),
                colBump_cons_of_le xs' hz₀.le, Option.some.injEq] at hb
              subst hb; exact lt_irrefl _ hz₀
          · exact ih hcs_cols hcs1 ⟨col₀, hcol₀', z₀, hz₀, hz₀_snd⟩ col hcol
        · exact no_head_two_colInsertCols_of_gt_two hgt cs hcs_no col hcol

private theorem colInsertCols_one_two_blocks {L : List (List ℕ+)} {s q : ℕ}
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    colInsertCols 1 (colInsertCols 2 (L ++ List.replicate (s + 1) [1] ++ List.replicate q [2])) =
      (L ++ [[1, 2]]) ++ List.replicate (s + 1) [1] ++ List.replicate q [2] := by
  rw [colInsertCols_two_blocks_succ (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.2),
    colInsertCols_one_blocks (fun c hc ↦ (hL_append_one_two hL c hc).2.1)
      (fun c hc ↦ (hL_append_one_two hL c hc).2.2.1)]

private theorem rowInsert_two_one_two_of_cols_blocks {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {L : List (List ℕ+)} {s q : ℕ}
    (hC : transposeTableau T = L ++ List.replicate s [1] ++ List.replicate q [2])
    (hL : ∀ col ∈ L, 2 ≤ col.length ∧ col.SortedLT ∧ (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) :
    transposeTableau (rowInsert 2 (rowInsert 1 (rowInsert 2 T))) =
      (L ++ [[1, 2]]) ++ List.replicate s [1] ++ List.replicate (q + 1) [2] :=
  rowInsert_two_of_cols_blocks ((hT.rowInsert 2).rowInsert 1)
    (rowInsert_one_of_cols_blocks_succ (hT.rowInsert 2)
      (rowInsert_two_of_cols_blocks hT hC hL) hL) (hL_append_one_two hL)

/-- **Theorem**: a word `w : List ℕ+` belongs to `centralizer [1, 2]` if
and only if every singleton column of `insertionTableau w` is `[1]` or `[2]`, both `[1]` and `[2]`
occur whenever any singleton column exists, and every column of length at least `2` contains both
`1` and `2`. -/
theorem mem_centralizer_one_two_iff_col (w : List ℕ+) :
    w ∈ centralizer [1, 2] ↔
      (∀ col ∈ transposeTableau (insertionTableau w), col.length = 1 → col = [1] ∨ col = [2]) ∧
      ((∃ col ∈ transposeTableau (insertionTableau w), col.length = 1) →
        ([1] ∈ transposeTableau (insertionTableau w) ∧
          [2] ∈ transposeTableau (insertionTableau w))) ∧
      (∀ col ∈ transposeTableau (insertionTableau w),
        2 ≤ col.length → (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) := by
  have hT : (insertionTableau w).IsTableauRows := isTableauRows_insertionTableau w
  have hC : (transposeTableau (insertionTableau w)).IsTableauCols :=
    isTableauCols_transposeTableau hT
  have hcomm_iff : w ∈ centralizer [1, 2] ↔
      colInsert 1 (colInsert 2 (insertionTableau w)) =
        rowInsert 2 (rowInsert 1 (insertionTableau w)) := by
    rw [mem_centralizer_iff_insertionTableau_eq,
      show ([1, 2] : List ℕ+) ++ w = 1 :: (2 :: w) from rfl,
      show w ++ ([1, 2] : List ℕ+) = (w ++ [1]) ++ [2] by simp [List.append_assoc],
      insertionTableau_cons, insertionTableau_cons,
      insertionTableau_append_singleton, insertionTableau_append_singleton]
  constructor
  · intro hw
    have hrow0_le2 : ∀ x ∈ (insertionTableau w).getD 0 [], x ≤ 2 :=
      le_of_mem_row_zero_of_mem_centralizer hw (by decide) (by simp)
    have ha1 := singleton_cols_one_or_two_of_row0_le_two hT hrow0_le2
    have hrow1_eq2 : ∀ y ∈ (insertionTableau w).getD 1 [], y = 2 := by
      intro y hy
      have hy_ge2 : (2 : ℕ+) ≤ y := row_succ_le_of_mem_getD hT hy
      by_cases h2in : (2 : ℕ+) ∈ (insertionTableau w).getD 0 []
      · have hne : (rowBump (1 : ℕ+) ((insertionTableau w).getD 0 [])).2 ≠ none := by
          rw [ne_eq, rowBump_snd_eq_none_iff]; exact fun hall ↦ absurd (hall 2 h2in) (by decide)
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
        have hz_le2 : z ≤ 2 := hrow0_le2 z (mem_of_rowBump_snd_eq_some hz)
        have hz_gt1 : (1 : ℕ+) < z := lt_of_rowBump_snd_eq_some (x := (1 : ℕ+)) hz
        have hz_eq2 : z = 2 := by
          rcases lt_trichotomy z 2 with hlt | rfl | hgt
          · exact absurd (eq_one_of_lt_two hlt ▸ hz_gt1) (lt_irrefl 1)
          · rfl
          · exact absurd hgt (not_lt.mpr hz_le2)
        have hb_top : (rowBump (1 : ℕ+) ((insertionTableau w).getD 0 [])).2 = some 2 := hz_eq2 ▸ hz
        have htr1 : rowInsertTrace (1 : ℕ+) (insertionTableau w) 1 = some 2 := by
          rcases hTeq : insertionTableau w with _ | ⟨r, rs⟩
          · simp [hTeq] at h2in
          · simp only [hTeq, List.getD_cons_zero] at hb_top
            rw [rowInsertTrace_succ_cons_of_eq_some rs hb_top, rowInsertTrace_zero]
        by_contra hy_ne2
        have hy_gt2 : (2 : ℕ+) < y := by
          rcases lt_trichotomy y 2 with hlt | rfl | hgt
          · exact absurd hlt (not_lt.mpr hy_ge2)
          · exact absurd rfl hy_ne2
          · exact hgt
        have hne_row1 : (rowBump (2 : ℕ+) ((insertionTableau w).getD 1 [])).2 ≠ none := by
          rw [ne_eq, rowBump_snd_eq_none_iff]
          exact fun hall ↦ absurd (hall y hy) (not_le.mpr hy_gt2)
        obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.mp hne_row1
        have hz'_gt2 : (2 : ℕ+) < z' := lt_of_rowBump_snd_eq_some hz'
        have hz'_not : z' ∉ ([1, 2] : List ℕ+) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(lt_trans (by decide : (1 : ℕ+) < 2) hz'_gt2).ne', hz'_gt2.ne'⟩
        have htr2 : rowInsertTrace (1 : ℕ+) (insertionTableau (w ++ [])) 2 = some z' := by
          rw [List.append_nil, rowInsertTrace_succ, htr1, Option.bind_some, hz']
        exact rowInsertTrace_ne_of_mem_centralizer (u := [1, 2]) (u₁ := []) (u₂ := [2])
          hw rfl hz'_not 1 htr2
      · have hall1 : ∀ x ∈ (insertionTableau w).getD 0 [], x = 1 := fun x hx ↦ by
          rcases lt_trichotomy x 2 with hlt | rfl | hgt
          · exact eq_one_of_lt_two hlt
          · exact absurd hx h2in
          · exact absurd hgt (not_lt.mpr (hrow0_le2 x hx))
        have hC_top1 : ∀ col ∈ transposeTableau (insertionTableau w), col.headD 1 = 1 := by
          intro col hcol; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
          have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
          rw [List.getD_eq_getElem _ _ hj] at hq
          obtain ⟨c0, cs, hc_eq⟩ := List.exists_cons_of_ne_nil
            (fun h0 ↦ hC.nil_notMem (h0 ▸ List.getElem_mem hj))
          rw [hc_eq] at hq ⊢; simp only [List.headD_cons]
          exact hall1 c0 (List.mem_of_getElem? hq.symm)
        by_contra hy_ne2
        have hy_gt2 : (2 : ℕ+) < y := by
          rcases lt_trichotomy y 2 with hlt | rfl | hgt
          · exact absurd hlt (not_lt.mpr hy_ge2)
          · exact absurd rfl hy_ne2
          · exact hgt
        have h2_in_rhs : (2 : ℕ+) ∈ (rowInsert 2 (rowInsert 1 (insertionTableau w))).getD 0 [] := by
          rcases hTeq : insertionTableau w with _ | ⟨r, rs⟩
          · simp [rowInsert_of_forall_le]
          · have hr1 : rowInsert 1 (r :: rs) = appendToRow 1 0 (r :: rs) := by
              rw [rowInsert_of_forall_le]; simpa [hTeq] using fun x hx ↦ (hall1 x hx).le
            rw [hr1, rowInsert_of_forall_le]
            · simp
            · simp only [appendToRow_zero_cons, List.headD_cons,
                List.mem_append, List.mem_singleton]
              rintro x (hx | rfl)
              · exact hrow0_le2 x (by rw [hTeq]; exact hx)
              · decide
        obtain ⟨j, hj, hyt⟩ := List.getElem_of_mem hy
        have hq_y := getElem?_getD_transposeTableau hT.sortedGE_map_length j 1
        have hjC : j < (transposeTableau (insertionTableau w)).length := by
          rcases hTeq : insertionTableau w with _ | ⟨r, rs⟩
          · simp [hTeq] at hy
          · simp only [hTeq, List.getD_cons_succ] at hj
            have hle := (List.isTableauRows_cons.mp (hTeq ▸ hT)).2.2.1.length_le
            simp only [length_transposeTableau, List.headD_cons]
            exact hj.trans_le (by cases rs <;> simp at hle ⊢; omega)
        rw [List.getD_eq_getElem _ _ hjC, List.getElem?_eq_getElem hj, hyt] at hq_y
        have hno2_cols := no_head_two_colInsertCols_one _
          (no_head_two_colInsertCols_two_of_snd_gt_two _ hC hC_top1
            ⟨(transposeTableau (insertionTableau w))[j], List.getElem_mem hjC, y, hy_gt2, hq_y⟩)
        have h2_in_lhs : (2 : ℕ+) ∈ (colInsert 1 (colInsert 2 (insertionTableau w))).getD 0 [] :=
          hcomm_iff.mp hw ▸ h2_in_rhs
        obtain ⟨j₂, hj₂, h2j₂⟩ := List.getElem_of_mem h2_in_lhs
        have hq₂ := getElem?_getD_transposeTableau
          ((hT.colInsert 2).colInsert 1).sortedGE_map_length j₂ 0
        rw [List.getElem?_eq_getElem hj₂, h2j₂,
          transposeTableau_colInsert (hT.colInsert 2) 1, transposeTableau_colInsert hT 2] at hq₂
        have hj₂C : j₂ < (colInsertCols 1
            (colInsertCols 2 (transposeTableau (insertionTableau w)))).length := by
          rcases hTeq : colInsert 1 (colInsert 2 (insertionTableau w)) with _ | ⟨r, rs⟩
          · simp [hTeq] at hj₂
          · simp only [hTeq, List.getD_cons_zero] at hj₂
            have htr := congrArg transposeTableau hTeq
            rw [transposeTableau_colInsert (hT.colInsert 2) 1,
              transposeTableau_colInsert hT 2] at htr
            rw [htr, length_transposeTableau, List.headD_cons]; exact hj₂
        rw [List.getD_eq_getElem _ _ hj₂C] at hq₂
        cases hcol_eq : (colInsertCols 1
            (colInsertCols 2 (transposeTableau (insertionTableau w))))[j₂] with
        | nil => simp [hcol_eq] at hq₂
        | cons c0 cs =>
          simp only [hcol_eq, List.getElem?_cons_zero, Option.some.injEq] at hq₂
          exact hno2_cols _ (hcol_eq ▸ List.getElem_mem hj₂C) (by simp [hq₂])
    have hb := mem_one_two_of_length_ge_two_of_row1_eq_two hT hrow1_eq2
    refine ⟨ha1, ?_, hb⟩
    rintro ⟨col₀, hcol₀, _⟩
    obtain ⟨L, s, q, hCeq, hL⟩ := split_cols_of_isTwoRowOneTwoCols hC ha1 hb
    have hsq_pos : 0 < s + q := by
      rw [hCeq, List.mem_append, List.mem_append, List.mem_replicate, List.mem_replicate] at hcol₀
      rcases hcol₀ with (h | _) | _ <;> [exact absurd (hL col₀ h).1 (by omega); omega; omega]
    have hlen_eq :
        (colInsertCols 1 (colInsertCols 2 (transposeTableau (insertionTableau w)))).length =
          (transposeTableau (rowInsert 2 (rowInsert 1 (insertionTableau w)))).length := by
      have htr := congrArg (List.length ∘ transposeTableau) (hcomm_iff.mp hw)
      dsimp only [Function.comp_apply] at htr
      rwa [transposeTableau_colInsert (hT.colInsert 2) 1,
        transposeTableau_colInsert hT 2] at htr
    have hs_pos : 0 < s := by
      by_contra hs0; obtain rfl : s = 0 := by omega
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      rw [hCeq,
        colInsertCols_two_blocks_zero (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.2),
        colInsertCols_one_blocks (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.1),
        rowInsert_two_of_cols_blocks (hT.rowInsert 1)
          (rowInsert_one_of_cols_blocks_succ hT (q := q') hCeq hL) (hL_append_one_two hL)]
        at hlen_eq; simp at hlen_eq
    have hq_pos : 0 < q := by
      by_contra hq0; obtain rfl : q = 0 := by omega
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [hCeq, colInsertCols_one_two_blocks hL, rowInsert_two_of_cols_blocks (hT.rowInsert 1)
          (rowInsert_one_of_cols_blocks_zero hT hCeq hL) hL] at hlen_eq; simp at hlen_eq
    rw [hCeq]
    exact ⟨List.mem_append_left _
        (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)),
      List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)⟩
  · rintro ⟨ha1, ha2, hb⟩
    rw [hcomm_iff]
    obtain ⟨L, s, q, hCeq, hL⟩ := split_cols_of_isTwoRowOneTwoCols hC ha1 hb
    rw [← transposeTableau_transposeTableau_of_rows ((hT.colInsert 2).colInsert 1),
      ← transposeTableau_transposeTableau_of_rows ((hT.rowInsert 1).rowInsert 2),
      transposeTableau_colInsert (hT.colInsert 2) 1, transposeTableau_colInsert hT 2, hCeq]
    cases q with
    | zero =>
      cases s with
      | zero =>
        rw [rowInsert_two_of_cols_blocks (hT.rowInsert 1)
            (rowInsert_one_of_cols_blocks_zero hT hCeq hL) hL,
          colInsertCols_two_blocks_zero (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.2),
          colInsertCols_one_blocks (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.1)]
      | succ s =>
        exfalso
        have h2in := (ha2 ⟨[1], hCeq ▸ List.mem_append_left _
          (List.mem_append_right _ (List.mem_replicate.mpr ⟨Nat.succ_ne_zero s, rfl⟩)), rfl⟩).2
        rw [hCeq, List.mem_append, List.mem_append, List.mem_replicate, List.mem_replicate] at h2in
        rcases h2in with (h | ⟨_, h12⟩) | ⟨h0, _⟩ <;>
          [exact absurd (hL [2] h).1 (by simp); simp at h12; omega]
    | succ q =>
      have hs_pos : 0 < s := by
        have h1in := (ha2 ⟨[2], hCeq ▸ List.mem_append_right _
          (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩).1
        rw [hCeq, List.mem_append, List.mem_append, List.mem_replicate, List.mem_replicate] at h1in
        rcases h1in with (h | _) | ⟨_, h21⟩ <;>
          [exact absurd (hL [1] h).1 (by simp); omega; simp at h21]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [rowInsert_two_of_cols_blocks (hT.rowInsert 1)
          (rowInsert_one_of_cols_blocks_succ hT hCeq hL) (hL_append_one_two hL),
        colInsertCols_one_two_blocks hL]

/-- **Theorem**: a word `w : List ℕ+` belongs to `centralizer [2, 1, 2]` if
and only if every singleton column of `insertionTableau w` is `[2]` and every column of length at
least `2` contains both `1` and `2`. -/
theorem mem_centralizer_two_one_two_iff_col (w : List ℕ+) :
    w ∈ centralizer [2, 1, 2] ↔
      (∀ col ∈ transposeTableau (insertionTableau w), col.length = 1 → col = [2]) ∧
      (∀ col ∈ transposeTableau (insertionTableau w),
        2 ≤ col.length → (1 : ℕ+) ∈ col ∧ (2 : ℕ+) ∈ col) := by
  have hT : (insertionTableau w).IsTableauRows := isTableauRows_insertionTableau w
  have hC : (transposeTableau (insertionTableau w)).IsTableauCols :=
    isTableauCols_transposeTableau hT
  have hcomm_iff : w ∈ centralizer [2, 1, 2] ↔
      colInsert 2 (colInsert 1 (colInsert 2 (insertionTableau w))) =
        rowInsert 2 (rowInsert 1 (rowInsert 2 (insertionTableau w))) := by
    rw [mem_centralizer_iff_insertionTableau_eq,
      show ([2, 1, 2] : List ℕ+) ++ w = 2 :: (1 :: (2 :: w)) from rfl,
      show w ++ ([2, 1, 2] : List ℕ+) = ((w ++ [2]) ++ [1]) ++ [2] by simp [List.append_assoc],
      insertionTableau_cons, insertionTableau_cons, insertionTableau_cons,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_append_singleton]
  constructor
  · intro hw
    have hdesc : descSeq (2 : ℕ+) 2 = [2, 1] := by
      rw [descSeq_succ (2 : ℕ+) (k := 1) (by decide), descSeq_one]; rfl
    have hsub : List.Sublist (descSeq (2 : ℕ+) 2) [2, 1, 2] := by
      rw [hdesc]
      exact List.Sublist.cons_cons 2 (List.Sublist.cons_cons 1 (List.Sublist.cons 2 .slnil))
    have hrows01_le2 : ∀ i < 2, ∀ x ∈ (insertionTableau w).getD i [], x ≤ 2 :=
      le_of_mem_row_of_sublist_descSeq (by decide) hw (by decide) hsub
    have hb := mem_one_two_of_length_ge_two_of_row1_eq_two hT fun y hy ↦
      le_antisymm (hrows01_le2 1 (by decide) y hy) (row_succ_le_of_mem_getD hT hy)
    have ha1 := singleton_cols_one_or_two_of_row0_le_two hT (hrows01_le2 0 (by decide))
    obtain ⟨L, s, q, hCeq, hL⟩ := split_cols_of_isTwoRowOneTwoCols hC ha1 hb
    have hs_zero : s = 0 := by
      by_contra hs0; obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      have htr := congrArg (List.length ∘ transposeTableau) (hcomm_iff.mp hw)
      dsimp only [Function.comp_apply] at htr
      rw [transposeTableau_colInsert ((hT.colInsert 2).colInsert 1) 2,
        transposeTableau_colInsert (hT.colInsert 2) 1, transposeTableau_colInsert hT 2, hCeq,
        colInsertCols_one_two_blocks hL,
        colInsertCols_two_blocks_succ (fun c hc ↦ (hL_append_one_two hL c hc).2.1)
          (fun c hc ↦ (hL_append_one_two hL c hc).2.2.2),
        rowInsert_two_one_two_of_cols_blocks hT hCeq hL] at htr; simp at htr; omega
    refine ⟨fun col hcol hlen1 ↦ ?_, hb⟩
    rw [hCeq, hs_zero, List.replicate_zero, List.append_nil,
      List.mem_append, List.mem_replicate] at hcol
    exact hcol.elim (fun h ↦ absurd (hL col h).1 (by omega)) (·.2)
  · rintro ⟨ha, hb⟩
    rw [hcomm_iff]
    obtain ⟨L, s, q, hCeq, hL⟩ :=
      split_cols_of_isTwoRowOneTwoCols hC (fun col hcol hlen ↦ Or.inr (ha col hcol hlen)) hb
    have hs_zero : s = 0 := by
      by_contra hs0
      have h1in : ([(1 : ℕ+)] : List ℕ+) ∈ transposeTableau (insertionTableau w) := by
        rw [hCeq]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨hs0, rfl⟩))
      have h12 := ha [1] h1in rfl; simp at h12
    subst hs_zero
    rw [← transposeTableau_transposeTableau_of_rows (((hT.colInsert 2).colInsert 1).colInsert 2),
      ← transposeTableau_transposeTableau_of_rows (((hT.rowInsert 2).rowInsert 1).rowInsert 2),
      transposeTableau_colInsert ((hT.colInsert 2).colInsert 1) 2,
      transposeTableau_colInsert (hT.colInsert 2) 1,
      transposeTableau_colInsert hT 2, hCeq, rowInsert_two_one_two_of_cols_blocks hT hCeq hL,
      colInsertCols_two_blocks_zero (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.2),
      colInsertCols_one_blocks (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.1),
      Nat.zero_add,
      colInsertCols_two_blocks_succ (fun c hc ↦ (hL c hc).2.1) (fun c hc ↦ (hL c hc).2.2.2)]

end ShortOneTwoCentralizers

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private theorem insertionTableau_two_one_two :
    insertionTableau ([2, 1, 2] : List ℕ+) = [[1, 2], [2]] := by
  rw [show ([2, 1, 2] : List ℕ+) = ([2] ++ [1]) ++ [2] from rfl,
    insertionTableau_append_singleton, insertionTableau_append_singleton,
    insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (2 : ℕ+)) (by simp),
    rowBump_cons_of_lt [] (by decide : (1 : ℕ+) < 2), rowInsert_nil,
    rowInsert_cons_of_eq_none [[(2 : ℕ+)]] (by simp)]; simp

private theorem insertionTableau_one_two_one :
    insertionTableau ([1, 2, 1] : List ℕ+) = [[1, 1], [2]] := by
  rw [show ([1, 2, 1] : List ℕ+) = ([1] ++ [2]) ++ [1] from rfl,
    insertionTableau_append_singleton, insertionTableau_append_singleton,
    insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
    rowBump_cons_of_le (x := (2 : ℕ+)) [] (by decide : (1 : ℕ+) ≤ 2),
    rowInsert_cons_of_eq_some [] (y := (2 : ℕ+)) (by simp), rowBump_nil]; dsimp only
  rw [rowBump_cons_of_le [2] (by decide : (1 : ℕ+) ≤ 1),
    rowBump_cons_of_lt [] (by decide : (1 : ℕ+) < 2), rowInsert_nil]

private theorem insertionTableau_one_two : insertionTableau ([1, 2] : List ℕ+) = [[1, 2]] := by
  rw [show ([1, 2] : List ℕ+) = [1] ++ [2] from rfl, insertionTableau_append_singleton,
    insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp)]; simp

private theorem insertionTableau_two_one : insertionTableau ([2, 1] : List ℕ+) = [[1], [2]] := by
  rw [show ([2, 1] : List ℕ+) = [2] ++ [1] from rfl, insertionTableau_append_singleton,
    insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (2 : ℕ+)) (by simp),
    rowBump_cons_of_lt [] (by decide : (1 : ℕ+) < 2), rowInsert_nil]

/-- Non-vacuity witness for `mem_centralizer_singleton_iff_col` and
`mem_centralizer_singleton_iff_row`: `[2, 1, 2]` commutes with `[2]`. -/
theorem two_one_two_mem_centralizer_two :
    ([2, 1, 2] : List ℕ+) ∈ centralizer [(2 : ℕ+)] ∧
      (∀ col ∈ transposeTableau (insertionTableau ([2, 1, 2] : List ℕ+)), (2 : ℕ+) ∈ col) ∧
      ∀ i : ℕ, ((insertionTableau ([2, 1, 2] : List ℕ+)).getD i []).countP (· < (2 : ℕ+)) =
        ((insertionTableau ([2, 1, 2] : List ℕ+)).getD (i + 1) []).countP (· ≤ (2 : ℕ+)) := by
  have hcol : ∀ col ∈ transposeTableau (insertionTableau ([2, 1, 2] : List ℕ+)),
      (2 : ℕ+) ∈ col := by
    rw [insertionTableau_two_one_two, transposeTableau_def]; simp [List.range_succ, List.range_zero]
  have hmem := (mem_centralizer_singleton_iff_col (2 : ℕ+) [2, 1, 2]).mpr hcol
  exact ⟨hmem, hcol, ((mem_centralizer_singleton_iff_row (2 : ℕ+) [2, 1, 2]).mp hmem).2⟩

/-- Non-vacuity witness for Corollary `\label{C(1)}`: `[1, 2, 1]` commutes with `[1]`, is a
Yamanouchi word, and satisfies `longestWeaklyIncreasing [1, 2, 1] = 2 =
longestWeaklyIncreasingEndingWith [1, 2, 1] 1`. -/
theorem one_two_one_mem_centralizer_one_and_yamanouchi :
    ([1, 2, 1] : List ℕ+) ∈ centralizer [(1 : ℕ+)] ∧
      IsYamanouchi ([1, 2, 1] : List ℕ+) ∧
      longestWeaklyIncreasing ([1, 2, 1] : List ℕ+) = 2 ∧
      longestWeaklyIncreasingEndingWith ([1, 2, 1] : List ℕ+) 1 = 2 := by
  have hrow0 : ∀ x ∈ (insertionTableau ([1, 2, 1] : List ℕ+)).getD 0 [], x = 1 := by
    rw [insertionTableau_one_two_one]; simp
  have hmem := (mem_centralizer_one_iff_row_zero [1, 2, 1]).mpr hrow0
  have hlwi1 : longestWeaklyIncreasing ([1, 2, 1] : List ℕ+) = 2 := by
    rw [longestWeaklyIncreasing_eq_length_row_zero, insertionTableau_one_two_one]; rfl
  exact ⟨hmem, (mem_centralizer_one_iff_isYamanouchi [1, 2, 1] (by decide)).mp hmem,
    hlwi1, ((row_zero_all_one_iff_lwi [1, 2, 1]).mp hrow0).symm.trans hlwi1⟩

/-- Negative witness for Corollary `\label{C(1)}`: `[1, 2, 2]` is not Yamanouchi and does not
belong to `centralizer [1]`. -/
theorem one_two_two_not_yamanouchi :
    ¬ IsYamanouchi ([1, 2, 2] : List ℕ+) ∧ ([1, 2, 2] : List ℕ+) ∉ centralizer [(1 : ℕ+)] := by
  have hny : ¬ IsYamanouchi ([1, 2, 2] : List ℕ+) := fun hy ↦ by
    have h2 := hy [(2 : ℕ+)] ⟨[1, 2], rfl⟩ 1; simp [show (1 : ℕ+) + 1 = 2 from rfl] at h2
  exact ⟨hny, fun hmem ↦ hny ((mem_centralizer_one_iff_isYamanouchi [1, 2, 2] (by decide)).mp hmem)⟩

/-- Non-vacuity witness for Theorem `\label{C(12):col}` covering both cases (`[1, 2]` and `[2, 1]`)
and a negative witness (`[1]`). -/
theorem centralizer_one_two_witnesses :
    ([1, 2] : List ℕ+) ∈ centralizer [1, 2] ∧
      ([2, 1] : List ℕ+) ∈ centralizer [1, 2] ∧
      ([(1 : ℕ+)] : List ℕ+) ∉ centralizer [1, 2] :=
  ⟨self_mem_centralizer [1, 2],
    by rw [mem_centralizer_one_two_iff_col, insertionTableau_two_one, transposeTableau_def]
       simp [List.range_succ, List.range_zero],
    by rw [mem_centralizer_one_two_iff_col, insertionTableau_singleton, transposeTableau_def]
       simp [List.range_succ, List.range_zero]⟩

/-- Non-vacuity witness for Theorem `\label{C(212):col}`: `[2, 1, 2]` lies in
`centralizer [2, 1, 2]`, whereas `[1, 2]` does not. -/
theorem centralizer_two_one_two_witnesses :
    ([2, 1, 2] : List ℕ+) ∈ centralizer [2, 1, 2] ∧
      ([1, 2] : List ℕ+) ∉ centralizer [2, 1, 2] :=
  ⟨self_mem_centralizer [2, 1, 2],
    by rw [mem_centralizer_two_one_two_iff_col, insertionTableau_one_two, transposeTableau_def]
       simp [List.range_succ, List.range_zero]⟩

end Witnesses

end Papers.arxiv_2410_20460
