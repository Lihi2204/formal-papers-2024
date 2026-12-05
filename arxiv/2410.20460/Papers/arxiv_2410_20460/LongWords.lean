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
public import PaperLib.Combinatorics.Plactic.Knuth

/-!
# Centralizers of Arbitrary-Length Words in the Plactic Monoid

This module formalizes Section 4 (`\label{clu}`: *Commuting with longer $u$*) of Bruce E. Sagan
and Alexander N. Wilson, *Centralizers in the plactic monoid*, establishing the inclusion
`centralizer u ⊆ centralizer (wordPow u k)`, the constancy `centralizer (List.replicate k a) =
centralizer [a]` for `1 ≤ k`, and the row-maximum characterization of `centralizer (descSeq m m)`.

## Main declarations

- **Word powers**: `wordPow`, `wordPow_def`, `wordPow_zero`, `wordPow_succ`, `wordPow_singleton`,
  `knuthEquiv_wordPow`, `centralizer_subset_centralizer_wordPow`.
- **Repeated-letter centralizer**: `centralizer_replicate_eq`, `centralizer_wordPow_singleton_eq`.
- **Decreasing-run centralizer**: `mem_centralizer_descSeq_iff`.
- **Witnesses**: `centralizer_two_two_two_eq`, `two_one_two_mem_centralizer_two_two_two`,
  `one_two_notMem_centralizer_two_two_two`, `four_three_two_one_mem_centralizer_three_two_one`,
  `four_two_one_notMem_centralizer_three_two_one`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).

## Source correspondence

Source file: `main.tex` (`arXiv:2410.20460v1`, Section 4)

- Lemma `\label{u^k}`: `wordPow`, `centralizer_subset_centralizer_wordPow`.
- Theorem `\label{C(a^k)}`: `centralizer_replicate_eq`, `centralizer_wordPow_singleton_eq`.
- Theorem `\label{C(m...1)}`: `mem_centralizer_descSeq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic

/-! ### Word powers $u^k$ and Lemma `\label{u^k}` -/

section WordPow

/-- The `k`-fold concatenation `u^k` of a positive-integer word `u : List ℕ+`. -/
def wordPow (u : List ℕ+) (k : ℕ) : List ℕ+ := (List.replicate k u).flatten

/-- Unfolds `wordPow`. -/
theorem wordPow_def (u : List ℕ+) (k : ℕ) : wordPow u k = (List.replicate k u).flatten := rfl

@[simp]
theorem wordPow_zero (u : List ℕ+) : wordPow u 0 = [] := rfl

@[simp]
theorem wordPow_succ (u : List ℕ+) (k : ℕ) : wordPow u (k + 1) = u ++ wordPow u k := rfl

theorem wordPow_one (u : List ℕ+) : wordPow u 1 = u := by simp

/-- Appending one more copy of `u` on the right increases the exponent by `1`. -/
theorem wordPow_succ_right (u : List ℕ+) (k : ℕ) : wordPow u (k + 1) = wordPow u k ++ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [wordPow_succ, ih]
    rw [← List.append_assoc, ← wordPow_succ]

@[simp]
theorem length_wordPow (u : List ℕ+) (k : ℕ) : (wordPow u k).length = k * u.length := by
  simp [wordPow]

/-- For a single-letter word `[a]`, `wordPow [a] k` is `List.replicate k a`. -/
@[simp]
theorem wordPow_singleton (a : ℕ+) (k : ℕ) : wordPow [a] k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ, ih]; rfl

/-- Knuth equivalence is preserved under taking `k`-th word powers. -/
theorem knuthEquiv_wordPow {u v : List ℕ+} (h : KnuthEquiv u v) (k : ℕ) :
    KnuthEquiv (wordPow u k) (wordPow v k) := by
  induction k with
  | zero => exact knuthEquiv_refl []
  | succ k ih => exact h.append ih

/-- **Lemma**: every word commuting with `u` in the plactic monoid commutes with
`wordPow u k` for every `k : ℕ`. -/
theorem centralizer_subset_centralizer_wordPow (u : List ℕ+) (k : ℕ) :
    centralizer u ⊆ centralizer (wordPow u k) := by
  intro w hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mem_centralizer_iff, wordPow_succ_right, List.append_assoc]
    refine knuthEquiv_trans (hw.append_left (wordPow u k)) ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact ih.append_right u

end WordPow

/-! ### Centralizer of a repeated letter: Theorem `\label{C(a^k)}` -/

section RepeatedLetterCentralizer

private theorem transposeTableau_appendToRow_zero {α : Type*} [Preorder α]
    {S : List (List α)} (hS : S.IsTableauRows) (a : α) :
    transposeTableau (appendToRow a 0 S) = transposeTableau S ++ [[a]] := by
  cases S with
  | nil => rw [appendToRow_nil, transposeTableau_nil, transposeTableau_def]; simp
  | cons row rows =>
    obtain ⟨-, -, habove, hrows⟩ := List.isTableauRows_cons.mp hS
    rw [appendToRow_zero_cons, transposeTableau_def, List.headD_cons, List.length_append,
      List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · rw [transposeTableau_def, List.headD_cons]
      refine List.map_congr_left fun j hj ↦ ?_
      have hj' : j < row.length := List.mem_range.mp hj
      simp [List.filterMap_cons, List.getElem?_append_left hj']
    · have hhead : (rows.headD []).length ≤ row.length := by
        cases rows with
        | nil => simp
        | cons lower _ => exact habove.length_le
      have hnil : rows.filterMap (fun r ↦ r[row.length]?) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        have hrows_sort := List.sortedGE_iff_pairwise.mp hrows.sortedGE_map_length
        have hlen : r.length ≤ row.length := by
          cases rows with
          | nil => simp at hr
          | cons lower rs =>
            have hrows_pw := List.pairwise_cons.mp hrows_sort
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hhead
            · exact (hrows_pw.1 r.length (List.mem_map_of_mem hr')).trans hhead
        exact List.getElem?_eq_none hlen
      simp [hnil]

private theorem transposeTableau_foldl_rowInsert_replicate {a : ℕ+} :
    ∀ (m : ℕ) {S : List (List ℕ+)}, S.IsTableauRows → (∀ x ∈ S.headD [], x ≤ a) →
      ((List.replicate m a).foldl (fun U x ↦ rowInsert x U) S).IsTableauRows ∧
        (∀ x ∈ ((List.replicate m a).foldl (fun U x ↦ rowInsert x U) S).headD [], x ≤ a) ∧
        transposeTableau ((List.replicate m a).foldl (fun U x ↦ rowInsert x U) S) =
          transposeTableau S ++ List.replicate m [a]
  | 0, _, hS, hle => ⟨hS, hle, by simp⟩
  | m + 1, S, hS, hle => by
    rw [List.replicate_succ, List.foldl_cons, rowInsert_of_forall_le hle]
    have hle0 : ∀ x ∈ S.getD 0 [], x ≤ a := by
      cases S with
      | nil => simp
      | cons r rs => simpa using hle
    have hS' : (appendToRow a 0 S).IsTableauRows :=
      hS.appendToRow hle0 (fun _ hk ↦ by omega)
    have hle' : ∀ x ∈ (appendToRow a 0 S).headD [], x ≤ a := by
      cases S with
      | nil => simp
      | cons r rs =>
        simp only [appendToRow_zero_cons, List.headD_cons, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact hle x hx
        · exact le_rfl
    obtain ⟨h1, h2, h3⟩ := transposeTableau_foldl_rowInsert_replicate m hS' hle'
    refine ⟨h1, h2, ?_⟩
    rw [h3, transposeTableau_appendToRow_zero hS a, List.append_assoc, List.singleton_append,
      ← List.replicate_succ]

private theorem transposeTableau_foldr_colInsert {α : Type*} [LinearOrder α] :
    ∀ (u : List α) {S : List (List α)}, S.IsTableauRows →
      (u.foldr colInsert S).IsTableauRows ∧
        transposeTableau (u.foldr colInsert S) = u.foldr colInsertCols (transposeTableau S)
  | [], _, hS => ⟨hS, rfl⟩
  | x :: u, S, hS => by
    obtain ⟨h1, h2⟩ := transposeTableau_foldr_colInsert u hS
    rw [List.foldr_cons, List.foldr_cons, transposeTableau_colInsert h1 x, h2]
    exact ⟨h1.colInsert x, rfl⟩

private theorem colInsertCols_length_le_and_eq_iff {α : Type*} [LinearOrder α] (x : α) :
    ∀ {cols : List (List α)}, cols.IsTableauCols →
      (colInsertCols x cols).length ≤ cols.length + 1 ∧
        ((colInsertCols x cols).length = cols.length + 1 →
          ∃ (cols' : List (List α)) (z : α),
            colInsertCols x cols = cols' ++ [[z]] ∧ x ≤ z ∧ (z = x ↔ ∀ col ∈ cols, x ∈ col))
  | [], _ =>
    ⟨le_rfl, fun _ ↦ ⟨[], x, rfl, le_rfl, by simp⟩⟩
  | col :: cols, hC => by
    obtain ⟨-, hs, -, hcols⟩ := List.isTableauCols_cons.mp hC
    cases hb : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols hb]
      exact ⟨by simp, fun hlen ↦ by simp at hlen⟩
    | some y =>
      rw [colInsertCols_cons_of_eq_some cols hb]
      obtain ⟨ih_le, ih_eq⟩ := colInsertCols_length_le_and_eq_iff y hcols
      refine ⟨by simpa using Nat.succ_le_succ ih_le, fun hlen ↦ ?_⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨cols', z, hform, hyz, hiff⟩ := ih_eq hlen
      have hxy : x ≤ y := le_of_colBump_snd_eq_some hb
      have hy_mem : y ∈ col := mem_of_colBump_snd_eq_some hb
      refine ⟨(colBump x col).1 :: cols', z, by simp [hform], hxy.trans hyz, ?_⟩
      constructor
      · intro hzx
        have hyx : y = x := le_antisymm (hzx ▸ hyz) hxy
        subst hyx
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hy_mem, hiff.mp hzx⟩
      · intro hall
        have hx_col : x ∈ col := hall col List.mem_cons_self
        have hyx : y = x := Option.some.inj
          (hb.symm.trans (congrArg Prod.snd (colBump_eq_self_of_mem hs hx_col)))
        subst hyx
        exact hiff.mpr fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)

private theorem colInsertCols_append_singleton_of_length_eq {α : Type*} [LinearOrder α] (x z : α) :
    ∀ {D' : List (List α)},
      (colInsertCols x (D' ++ [[z]])).length = (D' ++ [[z]]).length + 1 →
        ∃ D'', colInsertCols x (D' ++ [[z]]) = D'' ++ [[z]]
  | [], hlen => by
    by_cases hxz : x ≤ z
    · rw [List.nil_append, colInsertCols_cons_of_eq_some [] (y := z) (by simp [hxz]),
        colBump_cons_of_le [] hxz, colInsertCols_nil]
      exact ⟨[[x]], rfl⟩
    · rw [List.nil_append, colInsertCols_cons_of_eq_none [] (by simp [not_le.mp hxz])] at hlen
      simp at hlen
  | col :: D', hlen => by
    rw [List.cons_append] at hlen ⊢
    cases hb : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none _ hb] at hlen
      simp at hlen
    | some y =>
      rw [colInsertCols_cons_of_eq_some _ hb] at hlen ⊢
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨D'', hD''⟩ := colInsertCols_append_singleton_of_length_eq y z hlen
      exact ⟨(colBump x col).1 :: D'', by simp [hD'']⟩

private theorem foldr_colInsertCols_replicate_length {α : Type*} [LinearOrder α] (a : α) :
    ∀ (m : ℕ) (D : List (List α)), D.IsTableauCols →
      ((List.replicate m a).foldr colInsertCols D).length ≤ D.length + m ∧
        (∀ (D' : List (List α)) (z : α), D = D' ++ [[z]] →
          ((List.replicate m a).foldr colInsertCols D).length = D.length + m →
            ∃ D'', (List.replicate m a).foldr colInsertCols D = D'' ++ [[z]])
  | 0, D, _ => ⟨by simp, fun D' z hD _ ↦ ⟨D', by simpa using hD⟩⟩
  | m + 1, D, hD => by
    rw [List.replicate_succ, List.foldr_cons]
    obtain ⟨ih_le, ih_end⟩ := foldr_colInsertCols_replicate_length a m D hD
    have hD_m : ((List.replicate m a).foldr colInsertCols D).IsTableauCols := by
      clear ih_le ih_end
      induction m with
      | zero => exact hD
      | succ m ih => rw [List.replicate_succ, List.foldr_cons]; exact ih.colInsertCols a
    obtain ⟨hstep_le, _⟩ := colInsertCols_length_le_and_eq_iff a hD_m
    refine ⟨hstep_le.trans (by omega), fun D' z hD_eq hlen ↦ ?_⟩
    have hmid_len : ((List.replicate m a).foldr colInsertCols D).length = D.length + m := by omega
    obtain ⟨D'', hD''⟩ := ih_end D' z hD_eq hmid_len
    have hlen' : (colInsertCols a (D'' ++ [[z]])).length = (D'' ++ [[z]]).length + 1 := by
      rw [← hD'', hlen, hmid_len]; omega
    rw [hD'']
    exact colInsertCols_append_singleton_of_length_eq a z hlen'

private theorem replicate_succ_eq_append_singleton {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.replicate_succ]
    rw [ih, ← List.cons_append, ← List.replicate_succ, ih]

/-- **Theorem**: for every positive integer `a : ℕ+` and every `k ≥ 1`, the
centralizer of `List.replicate k a` in the plactic monoid coincides with `centralizer [a]`. -/
theorem centralizer_replicate_eq {a : ℕ+} {k : ℕ} (hk : 1 ≤ k) :
    centralizer (List.replicate k a) = centralizer [a] := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let T := insertionTableau w
    have hT : T.IsTableauRows := isTableauRows_insertionTableau w
    let C := transposeTableau T
    have hC : C.IsTableauCols := isTableauCols_transposeTableau hT
    have hrow0 : ∀ x ∈ T.headD [], x ≤ a := by
      have h0 := le_of_mem_row_zero_of_mem_centralizer hw
        (fun x hx ↦ (List.mem_replicate.mp hx).2.le)
        (List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩)
      cases hTeq : T with
      | nil => simp
      | cons r rs => simpa [T, hTeq] using h0
    have hright :
        transposeTableau (insertionTableau (w ++ List.replicate (m + 1) a)) =
          C ++ List.replicate (m + 1) [a] := by
      rw [insertionTableau_append]
      exact (transposeTableau_foldl_rowInsert_replicate (m + 1) hT hrow0).2.2
    have hleft :
        transposeTableau (insertionTableau (List.replicate (m + 1) a ++ w)) =
          (List.replicate m a).foldr colInsertCols (colInsertCols a C) := by
      rw [insertionTableau_append_left,
        (transposeTableau_foldr_colInsert (List.replicate (m + 1) a) hT).2,
        replicate_succ_eq_append_singleton, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have heq_cols :
        (List.replicate m a).foldr colInsertCols (colInsertCols a C) =
          C ++ List.replicate (m + 1) [a] := by
      rw [← hleft, ← hright, mem_centralizer_iff_insertionTableau_eq.mp hw]
    obtain ⟨hstep_le, hstep_eq⟩ := colInsertCols_length_le_and_eq_iff a hC
    obtain ⟨hm_le, hm_end⟩ := foldr_colInsertCols_replicate_length a m _ (hC.colInsertCols a)
    have htot_len :
        ((List.replicate m a).foldr colInsertCols (colInsertCols a C)).length =
          C.length + (m + 1) := by
      rw [heq_cols, List.length_append, List.length_replicate]
    have h1_len : (colInsertCols a C).length = C.length + 1 := by omega
    obtain ⟨C₁, z, hC₁, haz, hz_iff⟩ := hstep_eq h1_len
    have hm_len : ((List.replicate m a).foldr colInsertCols (colInsertCols a C)).length =
        (colInsertCols a C).length + m := by omega
    obtain ⟨C₂, hC₂⟩ := hm_end C₁ z hC₁ hm_len
    have hlast_eq : (C₂ ++ [[z]]).getLast? = (C ++ List.replicate (m + 1) [a]).getLast? :=
      congrArg List.getLast? (hC₂.symm.trans heq_cols)
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      replicate_succ_eq_append_singleton, ← List.append_assoc,
      List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hlast_eq
    have hza : z = a := List.singleton_inj.mp (Option.some.inj hlast_eq)
    have hall_mem : ∀ col ∈ transposeTableau T, a ∈ col := hz_iff.mp hza
    rw [mem_centralizer_iff_insertionTableau_eq, List.singleton_append, insertionTableau_cons,
      insertionTableau_append_singleton, colInsert_of_forall_mem_transposeTableau hT hall_mem,
      rowInsert_of_forall_le hrow0]
  · simpa [wordPow_singleton] using centralizer_subset_centralizer_wordPow [a] k

/-- Word-power form of Theorem `\label{C(a^k)}`: `centralizer (wordPow [a] k) = centralizer [a]`
for all `1 ≤ k`. -/
theorem centralizer_wordPow_singleton_eq {a : ℕ+} {k : ℕ} (hk : 1 ≤ k) :
    centralizer (wordPow [a] k) = centralizer [a] := by
  rw [wordPow_singleton]; exact centralizer_replicate_eq hk

end RepeatedLetterCentralizer

/-! ### Centralizer of the decreasing run $m(m-1)\cdots 1$: Theorem `\label{C(m...1)}` -/

section DecreasingRunCentralizer

@[simp]
private theorem toPNat_coe (n : ℕ) (h : 0 < n) : ((Nat.toPNat n h : ℕ)) = n := rfl

private def insertSorted (b : ℕ+) : List ℕ+ → List ℕ+
  | [] => [b]
  | x :: xs => if b < x then b :: x :: xs else x :: insertSorted b xs

private theorem insertSorted_eq_append_singleton_of_forall_le {b : ℕ+} :
    ∀ {row : List ℕ+}, (∀ x ∈ row, x ≤ b) → insertSorted b row = row ++ [b]
  | [], _ => rfl
  | x :: xs, h => by
    have hxb : x ≤ b := h x List.mem_cons_self
    simp [insertSorted, not_lt.mpr hxb,
      insertSorted_eq_append_singleton_of_forall_le fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private theorem insertSorted_eq_cons_of_forall_le {b : ℕ+} :
    ∀ {row : List ℕ+}, (∀ x ∈ row, b ≤ x) → insertSorted b row = b :: row
  | [], _ => rfl
  | x :: xs, h => by
    have hbx : b ≤ x := h x List.mem_cons_self
    by_cases hlt : b < x
    · simp [insertSorted, hlt]
    · have heq : b = x := le_antisymm hbx (not_lt.mp hlt)
      subst heq
      have ih := insertSorted_eq_cons_of_forall_le fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
      simp [insertSorted, ih]

private theorem rowBump_insertSorted_of_succ_eq {a b : ℕ+} (hab : (a : ℕ) + 1 = (b : ℕ)) :
    ∀ {row : List ℕ+}, row.SortedLE →
      rowBump a (insertSorted b row) = (insertSorted a row, some b)
  | [], _ => by
    have hlt : a < b := by rw [← PNat.coe_lt_coe]; omega
    simp [insertSorted, rowBump_cons_of_lt [] hlt]
  | x :: xs, hrow => by
    have hxs : xs.SortedLE := (List.sortedLE_cons.mp hrow).2
    have hab_lt : a < b := by rw [← PNat.coe_lt_coe]; omega
    by_cases hbx : b < x
    · have hax : a < x := hab_lt.trans hbx
      simp only [insertSorted, hbx, hax, ↓reduceIte]
      exact rowBump_cons_of_lt (x :: xs) hab_lt
    · have hxb : x ≤ b := not_lt.mp hbx
      rcases eq_or_lt_of_le hxb with rfl | hlt
      · have halt : a < x := by rw [← PNat.coe_lt_coe]; omega
        have hins_x : insertSorted x xs = x :: xs :=
          insertSorted_eq_cons_of_forall_le (List.sortedLE_cons.mp hrow).1
        simp only [insertSorted, lt_irrefl, ↓reduceIte, halt, rowBump_cons_of_lt _ halt, hins_x]
      · have hxa : x ≤ a := by rw [← PNat.coe_le_coe, ← PNat.coe_lt_coe] at *; omega
        have hnax : ¬ (a < x) := not_lt.mpr hxa
        simp only [insertSorted, hbx, hnax, ↓reduceIte, rowBump_cons_of_le _ hxa,
          rowBump_insertSorted_of_succ_eq hab hxs]

private theorem sortedLE_getD {T : List (List ℕ+)} (hT : T.IsTableauRows) (i : ℕ) :
    (T.getD i []).SortedLE := by
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hT.sortedLE _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact List.sortedLE_nil

private theorem rowInsert_descSeq_rem {T : List (List ℕ+)} {m : ℕ+} {j : ℕ}
    (hj : j + 1 ≤ (m : ℕ)) (hT : T.IsTableauRows)
    (hbound : ∀ x ∈ T.getD j [], x ≤ m) :
    ∀ (rem : ℕ) (hrem : rem ≤ j) (U : List (List ℕ+)),
      (∀ r, j - rem ≤ r → r < j →
        U.getD (r - (j - rem)) [] =
          insertSorted (Nat.toPNat ((m : ℕ) - j + 1 + r) (by omega)) (T.getD r [])) →
      (∀ r, j ≤ r → U.getD (r - (j - rem)) [] = T.getD r []) →
      let w := Nat.toPNat ((m : ℕ) - j + (j - rem)) (by omega)
      ∀ i : ℕ, (rowInsert w U).getD i [] =
        if _ : i < rem + 1 then
          insertSorted (Nat.toPNat ((m : ℕ) - (j + 1) + 1 + (j - rem + i)) (by omega))
            (T.getD (j - rem + i) [])
        else T.getD (j - rem + i) []
  | 0, _, U, _, hU_ge, i => by
    have hw : Nat.toPNat ((m : ℕ) - j + (j - 0)) (by omega) = m :=
      PNat.eq (by simp; omega)
    have hU0 : U.getD 0 [] = T.getD j [] := by simpa using hU_ge j le_rfl
    have hU0_le : ∀ x ∈ U.headD [], x ≤ m := by
      cases U with
      | nil => simp
      | cons r rs =>
        simp only [List.getD_cons_zero] at hU0
        simpa [hU0] using hbound
    rw [hw, rowInsert_of_forall_le hU0_le]
    cases i with
    | zero =>
      have hm_eq : Nat.toPNat ((m : ℕ) - (j + 1) + 1 + j) (by omega) = m :=
        PNat.eq (by simp only [toPNat_coe]; omega)
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero, Nat.add_zero, hm_eq]
      rw [insertSorted_eq_append_singleton_of_forall_le hbound]
      cases U with
      | nil =>
        simp only [List.getD_nil] at hU0
        rw [appendToRow_nil, List.getD_cons_zero, ← hU0, List.nil_append]
      | cons r rs =>
        simp only [List.getD_cons_zero] at hU0
        rw [appendToRow_zero_cons, List.getD_cons_zero, hU0]
    | succ i =>
      simp only [Nat.add_lt_add_iff_right, Nat.not_lt_zero, ↓reduceDIte]
      have hUi : U.getD (i + 1) [] = T.getD (j - 0 + (i + 1)) [] := by
        simpa [show j - 0 + (i + 1) - (j - 0) = i + 1 by omega] using
          hU_ge (j - 0 + (i + 1)) (by omega)
      cases U with
      | nil =>
        simp only [appendToRow_nil]
        simpa using hUi
      | cons r rs =>
        simp only [appendToRow_zero_cons, List.getD_cons_succ] at hUi ⊢
        exact hUi
  | rem + 1, hrem, U, hU_lt, hU_ge, i => by
    let k := j - (rem + 1)
    have hk_lt : k < j := by omega
    have hk_succ : k + 1 = j - rem := by omega
    let w := Nat.toPNat ((m : ℕ) - j + k) (by omega)
    let b := Nat.toPNat ((m : ℕ) - j + 1 + k) (by omega)
    have hU0 : U.getD 0 [] = insertSorted b (T.getD k []) := by
      simpa [k] using hU_lt k le_rfl hk_lt
    have hU_ne : U ≠ [] := by
      intro hnil
      rw [hnil, List.getD_nil] at hU0
      have hne_ins : ∀ row, insertSorted b row ≠ [] := by
        intro row
        cases row <;> simp [insertSorted]; split <;> simp
      exact absurd hU0.symm (hne_ins _)
    obtain ⟨r₀, U', rfl⟩ := List.exists_cons_of_ne_nil hU_ne
    simp only [List.getD_cons_zero] at hU0
    have hwb : (w : ℕ) + 1 = (b : ℕ) := by simp only [w, b, toPNat_coe]; omega
    have hbump := rowBump_insertSorted_of_succ_eq hwb (sortedLE_getD hT k)
    rw [hU0, rowInsert_cons_of_eq_some U' (congrArg Prod.snd hbump), congrArg Prod.fst hbump]
    cases i with
    | zero =>
      have hw_eq : w = Nat.toPNat ((m : ℕ) - (j + 1) + 1 + (k + 0)) (by omega) :=
        PNat.eq (by simp only [w, toPNat_coe]; omega)
      simp [k, hw_eq]
    | succ i =>
      rw [List.getD_cons_succ]
      have hb_eq : b = Nat.toPNat ((m : ℕ) - j + (j - rem)) (by omega) :=
        PNat.eq (by simp only [b, toPNat_coe]; omega)
      rw [hb_eq]
      have ih := rowInsert_descSeq_rem hj hT hbound rem (by omega) U'
        (fun r hr1 hr2 ↦ by
          have h := hU_lt r (by omega) hr2
          rw [show r - k = (r - (j - rem)) + 1 by omega, List.getD_cons_succ] at h
          exact h)
        (fun r hr ↦ by
          have h := hU_ge r hr
          rw [show r - k = (r - (j - rem)) + 1 by omega, List.getD_cons_succ] at h
          exact h) i
      rw [ih]
      by_cases hi : i < rem + 1
      · have hi' : i + 1 < rem + 1 + 1 := Nat.succ_lt_succ hi
        have hidx : j - rem + i = k + (i + 1) := by omega
        have hval : Nat.toPNat ((m : ℕ) - (j + 1) + 1 + (j - rem + i)) (by omega) =
            Nat.toPNat ((m : ℕ) - (j + 1) + 1 + (k + (i + 1))) (by omega) :=
          PNat.eq (by simp only [toPNat_coe]; omega)
        rw [hval]
        simp [k, hi, hi', hidx]
      · have hi' : ¬ (i + 1 < rem + 1 + 1) := by omega
        have hidx : j - rem + i = k + (i + 1) := by omega
        simp [k, hi, hi', hidx]

private theorem insertionTableau_append_descSeq {T : List (List ℕ+)} {m : ℕ+}
    (hT : T.IsTableauRows) (hbound : ∀ i < (m : ℕ), ∀ x ∈ T.getD i [], x ≤ m) :
    ∀ (j : ℕ) (hj : j ≤ (m : ℕ)),
      let S := (descSeq m j).foldl (fun U x ↦ rowInsert x U) T
      S.IsTableauRows ∧
        ∀ i : ℕ, S.getD i [] =
          if _ : i < j then
            insertSorted (Nat.toPNat ((m : ℕ) - j + 1 + i) (by omega)) (T.getD i [])
          else T.getD i []
  | 0, _ => ⟨hT, fun i ↦ by simp⟩
  | j + 1, hj => by
    obtain ⟨hS, hS_get⟩ := insertionTableau_append_descSeq hT hbound j (by omega)
    rw [descSeq_succ m hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hS.rowInsert _, fun i ↦ ?_⟩
    have hstep := rowInsert_descSeq_rem hj hT (hbound j (by omega)) j le_rfl
      ((descSeq m j).foldl (fun U x ↦ rowInsert x U) T)
      (fun r _ hr ↦ by rw [Nat.sub_self, Nat.sub_zero, hS_get r]; simp [hr])
      (fun r hr ↦ by rw [Nat.sub_self, Nat.sub_zero, hS_get r]; simp [not_lt.mpr hr]) i
    simpa using hstep

private def ascSeq (j : ℕ) : List ℕ+ :=
  (List.range j).map fun i ↦ Nat.toPNat (i + 1) (Nat.succ_pos i)

private theorem ascSeq_succ (j : ℕ) :
    ascSeq (j + 1) = ascSeq j ++ [Nat.toPNat (j + 1) (Nat.succ_pos j)] := by
  simp [ascSeq, List.range_succ]

private theorem reverse_descSeq_self (m : ℕ+) : (descSeq m m).reverse = ascSeq (m : ℕ) := by
  refine List.ext_getElem (by simp [ascSeq]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < (m : ℕ) := by simpa [ascSeq] using hi₂
  have hi_len : (m : ℕ) - 1 - i < (descSeq m m).length := by simp; omega
  simp only [List.getElem_reverse, length_descSeq, ascSeq, List.getElem_map, List.getElem_range]
  rw [getElem_descSeq m le_rfl hi_len]
  exact PNat.eq (by simp only [toPNat_coe]; omega)

private def colBumpTrace {α : Type*} [LinearOrder α] (x : α) (C : List (List α)) : ℕ → Option α
  | 0 => some x
  | p + 1 => (colBumpTrace x C p).bind fun z ↦ (colBump z (C.getD p [])).2

private theorem getD_colInsertCols_eq_colBumpTrace {α : Type*} [LinearOrder α]
    (x : α) (C : List (List α)) (p : ℕ) :
    (colInsertCols x C).getD p [] =
      (colBumpTrace x C p).elim (C.getD p []) (fun z ↦ (colBump z (C.getD p [])).1) := by
  induction C generalizing x p with
  | nil =>
    cases p with
    | zero => simp [colBumpTrace]
    | succ p =>
      have hnone : colBumpTrace x [] (p + 1) = none := by
        induction p with
        | zero => rfl
        | succ p ih => rw [colBumpTrace, ih]; rfl
      simp [hnone]
  | cons col cols ih =>
    cases p with
    | zero =>
      cases hb : (colBump x col).2 <;>
        simp [colBumpTrace, colInsertCols_cons_of_eq_none, colInsertCols_cons_of_eq_some, hb]
    | succ p =>
      cases hb : (colBump x col).2 with
      | none =>
        rw [colInsertCols_cons_of_eq_none cols hb, List.getD_cons_succ]
        have hnone : ∀ q, colBumpTrace x (col :: cols) (q + 1) = none := by
          intro q
          induction q with
          | zero => simp [colBumpTrace, hb]
          | succ q ihq => rw [colBumpTrace, ihq]; rfl
        simp [hnone p]
      | some y =>
        rw [colInsertCols_cons_of_eq_some cols hb, List.getD_cons_succ]
        have htr : ∀ q, colBumpTrace x (col :: cols) (q + 1) = colBumpTrace y cols q := by
          intro q
          induction q with
          | zero => simp [colBumpTrace, hb]
          | succ q ihq => rw [colBumpTrace, ihq]; rfl
        rw [htr p]; exact ih y p

private theorem eq_of_getD_eq_of_nil_notMem {α : Type*} {A B : List (List α)}
    (hA : [] ∉ A) (hB : [] ∉ B) (hget : ∀ i, A.getD i [] = B.getD i []) : A = B := by
  have hlen : A.length = B.length := by
    by_contra hcon
    rcases lt_trichotomy A.length B.length with hlt | heq | hlt
    · have hi := hget A.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at hi
      exact hB (hi.symm ▸ List.getElem_mem hlt)
    · exact hcon heq
    · have hi := hget B.length
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_default _ _ le_rfl] at hi
      exact hA (hi ▸ List.getElem_mem hlt)
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  rw [← List.getD_eq_getElem _ [] hi₁, ← List.getD_eq_getElem _ [] hi₂]
  exact hget i

private theorem getD_transposeTableau_split {α : Type*} (p : ℕ) :
    ∀ (j : ℕ) (U : List (List α)), (U.map List.length).SortedGE →
      (transposeTableau U).getD p [] =
        ((List.range j).filterMap fun i ↦ (U.getD i [])[p]?) ++
          (transposeTableau (U.drop j)).getD p []
  | 0, U, _ => by simp
  | j + 1, [], _ => by simp [transposeTableau]
  | j + 1, r :: rs, hU => by
    have hrs : (rs.map List.length).SortedGE := by
      rw [List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at hU
      exact List.sortedGE_iff_pairwise.mpr hU.2
    have hhead : (rs.headD []).length ≤ r.length := by
      cases rs with
      | nil => simp
      | cons r' _ =>
        rw [List.map_cons, List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at hU
        exact hU.1 r'.length List.mem_cons_self
    have hcons : (transposeTableau (r :: rs)).getD p [] =
        r[p]?.toList ++ (transposeTableau rs).getD p [] := by
      by_cases hp : p < r.length
      · have hp' : p < (transposeTableau (r :: rs)).length := by simpa using hp
        rw [List.getD_eq_getElem _ _ hp', getElem_transposeTableau, List.filterMap_cons,
          List.getElem?_eq_getElem hp]
        simp only [Option.toList_some, List.singleton_append]
        congr 1
        by_cases hprs : p < (rs.headD []).length
        · have hprs' : p < (transposeTableau rs).length := by rwa [length_transposeTableau]
          rw [List.getD_eq_getElem _ _ hprs', getElem_transposeTableau]
        · rw [List.getD_eq_default _ _ (by rw [length_transposeTableau]; exact not_lt.mp hprs),
            List.filterMap_eq_nil_iff]
          intro row hrow
          have hlen : row.length ≤ p := by
            cases rs with
            | nil => simp at hrow
            | cons r' rs' =>
              have hrs_pw := List.pairwise_cons.mp (List.sortedGE_iff_pairwise.mp hrs)
              rcases List.mem_cons.mp hrow with rfl | hrow'
              · exact not_lt.mp hprs
              · exact (hrs_pw.1 row.length (List.mem_map_of_mem hrow')).trans (not_lt.mp hprs)
          exact List.getElem?_eq_none hlen
      · rw [List.getD_eq_default _ _ (by simp [not_lt.mp hp]),
          List.getD_eq_default _ _ (by rw [length_transposeTableau]; omega),
          List.getElem?_eq_none (not_lt.mp hp), Option.toList_none, List.nil_append]
    rw [hcons, getD_transposeTableau_split p j rs hrs, List.range_succ_eq_map,
      List.filterMap_cons, List.getD_cons_zero, List.drop_succ_cons, List.filterMap_map]
    simp only [Function.comp_def, List.getD_cons_succ]
    cases r[p]? <;> simp

private theorem getD_drop_eq {α : Type*} :
    ∀ (a b : ℕ) (L : List (List α)), (L.drop a).getD b [] = L.getD (a + b) []
  | 0, b, L => by simp
  | a + 1, b, [] => by simp
  | a + 1, b, r :: rs => by
    rw [List.drop_succ_cons, getD_drop_eq a b rs, show a + 1 + b = a + b + 1 by omega,
      List.getD_cons_succ]

private theorem drop_eq_of_getD_eq {α : Type*} {A B : List (List α)}
    (hA : [] ∉ A) (hB : [] ∉ B) (j : ℕ) (hget : ∀ i, j ≤ i → A.getD i [] = B.getD i []) :
    A.drop j = B.drop j := by
  refine eq_of_getD_eq_of_nil_notMem (fun h ↦ hA (List.mem_of_mem_drop h))
    (fun h ↦ hB (List.mem_of_mem_drop h)) fun i ↦ ?_
  rw [getD_drop_eq, getD_drop_eq]
  exact hget (j + i) (by omega)

private theorem getD_transposeTableau_drop_eq {α : Type*} [Preorder α] {U : List (List α)}
    (hU : U.IsTableauRows) (j p : ℕ) :
    (transposeTableau (U.drop j)).getD p [] =
      (U.getD j [])[p]?.toList ++ (transposeTableau (U.drop (j + 1))).getD p [] := by
  have hdrop : (U.drop j).IsTableauRows :=
    ⟨fun h ↦ hU.nil_notMem (List.mem_of_mem_drop h),
      fun r hr ↦ hU.sortedLE r (List.mem_of_mem_drop hr), hU.isChain.drop j⟩
  rw [getD_transposeTableau_split p 1 (U.drop j) hdrop.sortedGE_map_length, List.range_one,
    List.filterMap_cons, List.filterMap_nil, getD_drop_eq, Nat.add_zero, List.drop_drop]
  cases (U.getD j [])[p]? <;> simp

private theorem isRowAbove_getD_of_lt {α : Type*} [Preorder α] {T : List (List α)}
    (hT : T.IsTableauRows) {i j : ℕ} (hij : i < j) :
    (T.getD i []).IsRowAbove (T.getD j []) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction d with
  | zero => exact hT.isRowAbove_getD i
  | succ d ih =>
    rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]
    exact ih.trans (hT.isRowAbove_getD _)

private theorem colInsert_ascSeq_step {T S : List (List ℕ+)} {j : ℕ}
    (hT : T.IsTableauRows) (hS : S.IsTableauRows)
    (hS_lt : ∀ i < j, S.getD i [] = Nat.toPNat (i + 1) (Nat.succ_pos i) :: T.getD i [])
    (hS_ge : ∀ i, j ≤ i → S.getD i [] = T.getD i []) :
    let x := Nat.toPNat (j + 1) (Nat.succ_pos j)
    ∀ i : ℕ, (colInsert x S).getD i [] =
      if _ : i < j + 1 then Nat.toPNat (i + 1) (Nat.succ_pos i) :: T.getD i []
      else T.getD i [] := by
  intro x
  let V : List (List ℕ+) := (List.range (max T.length (j + 1))).map fun i ↦
    if hi : i < j + 1 then Nat.toPNat (i + 1) (Nat.succ_pos i) :: T.getD i [] else T.getD i []
  have hV_get : ∀ i : ℕ, V.getD i [] =
      if hi : i < j + 1 then Nat.toPNat (i + 1) (Nat.succ_pos i) :: T.getD i []
      else T.getD i [] := by
    intro i
    by_cases hi : i < max T.length (j + 1)
    · rw [List.getD_eq_getElem _ _ (by simpa [V] using hi)]; simp [V]
    · rw [List.getD_eq_default _ _ (by simpa [V] using not_lt.mp hi)]
      have hi1 : ¬ (i < j + 1) := by omega
      have hi2 : T.length ≤ i := by omega
      simp only [hi1, ↓reduceDIte]
      exact (List.getD_eq_default T [] hi2).symm
  have hV_tab : V.IsTableauRows := by
    refine ⟨?_, ?_, List.Pairwise.isChain (List.pairwise_iff_getElem.mpr ?_)⟩
    · simp only [V, List.mem_map, List.mem_range, not_exists, not_and]
      intro i hi hnil
      by_cases hij : i < j + 1
      · simp [hij] at hnil
      · simp only [hij, ↓reduceDIte] at hnil
        have hiT : i < T.length := by omega
        rw [List.getD_eq_getElem _ _ hiT] at hnil
        exact hT.nil_notMem (hnil ▸ List.getElem_mem hiT)
    · intro row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      by_cases hij : i < j + 1
      · simp only [hij, ↓reduceDIte, List.sortedLE_cons]
        exact ⟨fun y hy ↦ by
          rw [← PNat.coe_le_coe]; exact row_succ_le_of_mem_getD hT hy, sortedLE_getD hT i⟩
      · simp only [hij, ↓reduceDIte]; exact sortedLE_getD hT i
    · intro i₁ i₂ hi₁ hi₂ hi₁₂
      rw [← List.getD_eq_getElem _ [] hi₁, ← List.getD_eq_getElem _ [] hi₂]
      suffices hadj : ∀ k : ℕ, (V.getD k []).IsRowAbove (V.getD (k + 1) []) by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi₁₂
        clear hi₁ hi₂ hi₁₂
        induction d with
        | zero => exact hadj i₁
        | succ d ih =>
          rw [show i₁ + (d + 1) + 1 = i₁ + d + 1 + 1 by omega]
          exact ih.trans (hadj _)
      intro k
      rw [hV_get k, hV_get (k + 1)]
      by_cases hk1 : k + 1 < j + 1
      · have hk0 : k < j + 1 := Nat.lt_of_succ_lt hk1
        simp only [hk0, hk1, ↓reduceDIte]
        have hab := hT.isRowAbove_getD k
        refine ⟨Nat.succ_le_succ hab.length_le, fun c hu hl ↦ ?_⟩
        cases c with
        | zero =>
          rw [← PNat.coe_lt_coe]
          simp only [List.getElem_cons_zero, toPNat_coe]
          omega
        | succ c =>
          simp only [List.getElem_cons_succ]
          exact hab.getElem_lt c (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hl)
      · by_cases hk0 : k < j + 1
        · simp only [hk0, hk1, ↓reduceDIte]
          have hab := hT.isRowAbove_getD k
          refine ⟨hab.length_le.trans (Nat.le_succ _), fun c hu hl ↦ ?_⟩
          cases c with
          | zero =>
            rw [← PNat.coe_lt_coe]
            have hge := row_succ_le_of_mem_getD hT (List.getElem_mem hl)
            simp only [List.getElem_cons_zero, toPNat_coe]
            omega
          | succ c =>
            simp only [List.getElem_cons_succ]
            have hu' : c + 1 < (T.getD k []).length := lt_of_lt_of_le hl hab.length_le
            have hsort := sortedLE_getD hT k
            have hle := (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp hsort))
              c (c + 1) (Nat.lt_of_succ_lt hu') hu' (Nat.lt_succ_self c)
            exact hle.trans_lt (hab.getElem_lt (c + 1) hu' hl)
        · simp only [hk0, hk1, ↓reduceDIte]
          exact hT.isRowAbove_getD k
  have hS_drop : S.drop j = T.drop j := drop_eq_of_getD_eq hS.nil_notMem hT.nil_notMem j hS_ge
  have hV_drop : V.drop (j + 1) = T.drop (j + 1) :=
    drop_eq_of_getD_eq hV_tab.nil_notMem hT.nil_notMem (j + 1) fun i hi ↦ by
      rw [hV_get]; simp [not_lt.mpr hi]
  have hS_col0 : (transposeTableau S).getD 0 [] =
      ascSeq j ++ (transposeTableau (T.drop j)).getD 0 [] := by
    rw [getD_transposeTableau_split 0 j S hS.sortedGE_map_length, hS_drop]
    congr 1
    have haux : ∀ k ≤ j, ((List.range k).filterMap fun i ↦ (S.getD i [])[0]?) = ascSeq k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hkj
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          ihk (Nat.le_of_succ_le hkj), hS_lt k (Nat.lt_of_succ_le hkj), ascSeq_succ]
        rfl
    exact haux j le_rfl
  have hV_col0 : (transposeTableau V).getD 0 [] =
      ascSeq (j + 1) ++ (transposeTableau (T.drop (j + 1))).getD 0 [] := by
    rw [getD_transposeTableau_split 0 (j + 1) V hV_tab.sortedGE_map_length, hV_drop]
    congr 1
    have haux : ∀ k ≤ j + 1,
        ((List.range k).filterMap fun i ↦ (V.getD i [])[0]?) = ascSeq k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hkj
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          ihk (Nat.le_of_succ_le hkj), hV_get k, ascSeq_succ]
        simp [Nat.lt_of_succ_le hkj]
    exact haux (j + 1) le_rfl
  have hS_col_succ (p : ℕ) : (transposeTableau S).getD (p + 1) [] =
      ((List.range j).filterMap fun i ↦ (T.getD i [])[p]?) ++
        (transposeTableau (T.drop j)).getD (p + 1) [] := by
    rw [getD_transposeTableau_split (p + 1) j S hS.sortedGE_map_length, hS_drop]
    congr 1
    refine List.filterMap_congr fun i hi ↦ ?_
    rw [hS_lt i (List.mem_range.mp hi)]; rfl
  have hV_col_succ (p : ℕ) : (transposeTableau V).getD (p + 1) [] =
      ((List.range (j + 1)).filterMap fun i ↦ (T.getD i [])[p]?) ++
        (transposeTableau (T.drop (j + 1))).getD (p + 1) [] := by
    rw [getD_transposeTableau_split (p + 1) (j + 1) V hV_tab.sortedGE_map_length, hV_drop]
    congr 1
    refine List.filterMap_congr fun i hi ↦ ?_
    rw [hV_get i]; simp [List.mem_range.mp hi]
  have hdrop_getD_eq_nil (q : ℕ) (hq : (T.getD j [])[q]? = none) :
      (transposeTableau (T.drop (j + 1))).getD q [] = [] := by
    refine List.getD_eq_default _ _ ?_
    rw [length_transposeTableau]
    have hlen_j : (T.getD j []).length ≤ q := List.getElem?_eq_none_iff.mp hq
    have hlen_j1 : (T.getD (j + 1) []).length ≤ (T.getD j []).length := hT.length_getD_succ_le j
    have hhead : ((T.drop (j + 1)).headD []).length ≤ (T.getD (j + 1) []).length := by
      cases h : T.drop (j + 1) with
      | nil => simp
      | cons r _ =>
        have hr : r = T.getD (j + 1) [] := by
          have := getD_drop_eq (j + 1) 0 T; rw [h] at this; simpa using this
        simp [hr]
    omega
  have hasc_lt : ∀ z ∈ ascSeq j, z < x := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    rw [← PNat.coe_lt_coe]
    have := List.mem_range.mp hi
    simp only [x, toPNat_coe]
    omega
  have htrace_succ : ∀ p : ℕ,
      colBumpTrace x (transposeTableau S) (p + 1) = (T.getD j [])[p]? := by
    intro p
    induction p with
    | zero =>
      simp only [colBumpTrace, Option.bind_some]
      rw [hS_col0, getD_transposeTableau_drop_eq hT j 0]
      cases h0 : (T.getD j [])[0]? with
      | none =>
        rw [hdrop_getD_eq_nil 0 h0, List.append_nil, colBump_append x (ascSeq j) _ hasc_lt]
        simp
      | some y =>
        have hy : x ≤ y := by
          rw [← PNat.coe_le_coe]
          have hge := row_succ_le_of_mem_getD hT (List.mem_of_getElem? h0)
          simp only [x, toPNat_coe]
          omega
        simp [colBump_append x (ascSeq j) _ hasc_lt, colBump_cons_of_le _ hy]
    | succ p ih =>
      rw [colBumpTrace, ih, hS_col_succ p, getD_transposeTableau_drop_eq hT j (p + 1)]
      cases hp : (T.getD j [])[p]? with
      | none =>
        have hlen_j : (T.getD j []).length ≤ p := List.getElem?_eq_none_iff.mp hp
        rw [List.getElem?_eq_none (show p + 1 ≥ (T.getD j []).length by omega)]
        simp
      | some z =>
        have hz_lt : ∀ u ∈ ((List.range j).filterMap fun i ↦ (T.getD i [])[p]?), u < z := by
          intro u hu
          obtain ⟨i, hi, hiu⟩ := List.mem_filterMap.mp hu
          obtain ⟨hp_i, rfl⟩ := List.getElem?_eq_some_iff.mp hiu
          obtain ⟨hp_j, hzj⟩ := List.getElem?_eq_some_iff.mp hp
          rw [← hzj]
          exact (isRowAbove_getD_of_lt hT (List.mem_range.mp hi)).getElem_lt p hp_i hp_j
        simp only [Option.bind_some, colBump_append z _ _ hz_lt]
        cases hp1 : (T.getD j [])[p + 1]? with
        | none =>
          rw [hdrop_getD_eq_nil (p + 1) hp1]
          simp
        | some w =>
          have hzw : z ≤ w := by
            obtain ⟨hp_j, rfl⟩ := List.getElem?_eq_some_iff.mp hp
            obtain ⟨hp1_j, rfl⟩ := List.getElem?_eq_some_iff.mp hp1
            exact (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp
              (sortedLE_getD hT j))) p (p + 1) hp_j hp1_j (Nat.lt_succ_self p)
          simp [colBump_cons_of_le _ hzw]
  suffices hcol_eq : transposeTableau V = colInsertCols x (transposeTableau S) by
    have hV_eq : V = colInsert x S := by
      rw [colInsert_def, ← hcol_eq, transposeTableau_transposeTableau_of_rows hV_tab]
    intro i; rw [← hV_eq, hV_get]
  refine eq_of_getD_eq_of_nil_notMem (nil_notMem_transposeTableau _)
    ((isTableauCols_transposeTableau hS).colInsertCols x).nil_notMem fun p ↦ ?_
  rw [getD_colInsertCols_eq_colBumpTrace]
  cases p with
  | zero =>
    simp only [colBumpTrace, Option.elim_some]
    rw [hS_col0, hV_col0, getD_transposeTableau_drop_eq hT j 0, ascSeq_succ]
    cases h0 : (T.getD j [])[0]? with
    | none =>
      rw [hdrop_getD_eq_nil 0 h0, List.append_nil, colBump_append x (ascSeq j) _ hasc_lt]
      simp [x]
    | some y =>
      have hy : x ≤ y := by
        rw [← PNat.coe_le_coe]
        have hge := row_succ_le_of_mem_getD hT (List.mem_of_getElem? h0)
        simp only [x, toPNat_coe]
        omega
      simp only [Option.toList_some, colBump_append x (ascSeq j) _ hasc_lt,
        colBump_cons_of_le _ hy, List.append_assoc, List.singleton_append]
      rfl
  | succ p =>
    rw [htrace_succ p, hS_col_succ p, hV_col_succ p, getD_transposeTableau_drop_eq hT j (p + 1),
      List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases hp : (T.getD j [])[p]? with
    | none =>
      have hlen_j : (T.getD j []).length ≤ p := List.getElem?_eq_none_iff.mp hp
      simp only [Option.elim_none,
        List.getElem?_eq_none (show p + 1 ≥ (T.getD j []).length by omega),
        Option.toList_none, List.nil_append, List.append_nil]
    | some z =>
      have hz_lt : ∀ u ∈ ((List.range j).filterMap fun i ↦ (T.getD i [])[p]?), u < z := by
        intro u hu
        obtain ⟨i, hi, hiu⟩ := List.mem_filterMap.mp hu
        obtain ⟨hp_i, rfl⟩ := List.getElem?_eq_some_iff.mp hiu
        obtain ⟨hp_j, hzj⟩ := List.getElem?_eq_some_iff.mp hp
        rw [← hzj]
        exact (isRowAbove_getD_of_lt hT (List.mem_range.mp hi)).getElem_lt p hp_i hp_j
      simp only [Option.elim_some, colBump_append z _ _ hz_lt,
        List.append_assoc, List.singleton_append]
      cases hp1 : (T.getD j [])[p + 1]? with
      | none =>
        rw [hdrop_getD_eq_nil (p + 1) hp1]
        simp
      | some w =>
        have hzw : z ≤ w := by
          obtain ⟨hp_j, rfl⟩ := List.getElem?_eq_some_iff.mp hp
          obtain ⟨hp1_j, rfl⟩ := List.getElem?_eq_some_iff.mp hp1
          exact (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp
            (sortedLE_getD hT j))) p (p + 1) hp_j hp1_j (Nat.lt_succ_self p)
        simp [colBump_cons_of_le _ hzw]

private theorem foldl_colInsert_ascSeq {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    ∀ (j : ℕ),
      let S := (ascSeq j).foldl (fun U x ↦ colInsert x U) T
      S.IsTableauRows ∧
        ∀ i : ℕ, S.getD i [] =
          if _ : i < j then Nat.toPNat (i + 1) (Nat.succ_pos i) :: T.getD i []
          else T.getD i []
  | 0 => ⟨hT, fun i ↦ by simp [ascSeq]⟩
  | j + 1 => by
    obtain ⟨hS, hS_get⟩ := foldl_colInsert_ascSeq hT j
    rw [ascSeq_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hS.colInsert _, fun i ↦ ?_⟩
    exact colInsert_ascSeq_step hT hS
      (fun r hr ↦ by simp only [hS_get r, hr, ↓reduceDIte])
      (fun r hr ↦ by simp only [hS_get r, not_lt.mpr hr, ↓reduceDIte]) i

/-- **Theorem**: a word `w : List ℕ+` commutes in the plactic monoid with
the decreasing sequence `descSeq m m` (`m, m - 1, …, 1`) if and only if every entry in the first
`m` rows (`0 ≤ i < m`) of `insertionTableau w` is at most `m`. -/
theorem mem_centralizer_descSeq_iff (m : ℕ+) (w : List ℕ+) :
    w ∈ centralizer (descSeq m m) ↔
      ∀ i < (m : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ m := by
  constructor
  · intro hw
    refine le_of_mem_row_of_sublist_descSeq le_rfl hw ?_ (List.Sublist.refl _)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by have := List.mem_range.mp hj; omega)]
    omega
  · intro hbound
    let T := insertionTableau w
    have hT : T.IsTableauRows := isTableauRows_insertionTableau w
    obtain ⟨hR, hR_get⟩ := insertionTableau_append_descSeq hT hbound (m : ℕ) le_rfl
    obtain ⟨hL, hL_get⟩ := foldl_colInsert_ascSeq hT (m : ℕ)
    have hfold_rev : (descSeq m m).foldr colInsert T =
        (ascSeq (m : ℕ)).foldl (fun U x ↦ colInsert x U) T := by
      rw [← reverse_descSeq_self, ← List.foldl_reverse]
    rw [mem_centralizer_iff_insertionTableau_eq, insertionTableau_append w (descSeq m m),
      insertionTableau_append_left (descSeq m m) w, hfold_rev]
    refine eq_of_getD_eq_of_nil_notMem hL.nil_notMem hR.nil_notMem fun i ↦ ?_
    rw [hL_get i, hR_get i]
    by_cases hi : i < (m : ℕ)
    · simp only [hi, ↓reduceDIte]
      have hidx : Nat.toPNat ((m : ℕ) - (m : ℕ) + 1 + i) (by omega) =
          Nat.toPNat (i + 1) (Nat.succ_pos i) := PNat.eq (by simp only [toPNat_coe]; omega)
      rw [hidx, insertSorted_eq_cons_of_forall_le]
      intro x hx
      rw [← PNat.coe_le_coe]
      simpa using row_succ_le_of_mem_getD hT hx
    · simp [hi]

end DecreasingRunCentralizer

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private theorem descSeq_three_three : descSeq (3 : ℕ+) 3 = [3, 2, 1] := by
  rw [descSeq_succ (3 : ℕ+) (k := 2) (by decide),
    descSeq_succ (3 : ℕ+) (k := 1) (by decide), descSeq_one]
  rfl

/-- Concrete equality witness for Theorem `\label{C(a^k)}`:
`centralizer [2, 2, 2] = centralizer [2]`. -/
theorem centralizer_two_two_two_eq :
    centralizer ([(2 : ℕ+), 2, 2]) = centralizer [(2 : ℕ+)] :=
  centralizer_replicate_eq (a := (2 : ℕ+)) (k := 3) (by decide)

/-- Positive non-vacuity witness on `centralizer [2, 2, 2]`: `[2, 1, 2]` commutes with `[2, 2, 2]`
because `insertionTableau [2, 1, 2] = [[1, 2], [2]]` has row `0` bounded above by `2` and `2` in
every column. -/
theorem two_one_two_mem_centralizer_two_two_two :
    ([2, 1, 2] : List ℕ+) ∈ centralizer [2, 2, 2] := by
  have h12 : (1 : ℕ+) < 2 := by decide
  rw [centralizer_two_two_two_eq, mem_centralizer_iff]
  exact knuthEquiv_symm (knuthEquiv_bac_bca [] [2] h12 le_rfl)

/-- Negative witness on `centralizer [2, 2, 2]`: `[1, 2]` does not commute with `[2, 2, 2]`
because `insertionTableau ([2] ++ [1, 2]) = [[1, 2], [2]] ≠ [[1, 2, 2]] = insertionTableau ([1, 2]
++ [2])`. -/
theorem one_two_notMem_centralizer_two_two_two :
    ([1, 2] : List ℕ+) ∉ centralizer [2, 2, 2] := by
  rw [centralizer_two_two_two_eq, mem_centralizer_iff_insertionTableau_eq]
  intro heq
  have h12 : (1 : ℕ+) < 2 := by decide
  have hL : insertionTableau ([(2 : ℕ+)] ++ [1, 2]) = [[1, 2], [2]] := by
    rw [show ([(2 : ℕ+)] ++ [1, 2]) = ([2] ++ [1]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (2 : ℕ+)) (by simp [h12]),
      rowBump_cons_of_lt [] h12, rowInsert_nil,
      rowInsert_cons_of_eq_none [[(2 : ℕ+)]] (by simp), rowBump_of_forall_le _ _ (by simp)]
    simp
  have hR : insertionTableau ([(1 : ℕ+), 2] ++ [2]) = [[1, 2, 2]] := by
    rw [show ([(1 : ℕ+), 2] ++ [2]) = ([1] ++ [2]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp [h12.le]),
      rowBump_of_forall_le _ _ (by simp [h12.le]),
      rowInsert_cons_of_eq_none [] (by simp [h12.le]),
      rowBump_of_forall_le _ _ (by simp [h12.le])]
    simp
  rw [hL, hR] at heq
  cases heq

/-- Positive witness for Theorem `\label{C(m...1)}`: `[4, 3, 2, 1] ∈ centralizer [3, 2, 1]`, with
insertion tableau `[[1], [2], [3], [4]]` satisfying the first-three-row bound `≤ 3` and showing
sharpness at row `3`. -/
theorem four_three_two_one_mem_centralizer_three_two_one :
    ([4, 3, 2, 1] : List ℕ+) ∈ centralizer [3, 2, 1] ∧
      (4 : ℕ+) ∈ (insertionTableau ([4, 3, 2, 1] : List ℕ+)).getD 3 [] := by
  have h12 : (1 : ℕ+) < 2 := by decide
  have h23 : (2 : ℕ+) < 3 := by decide
  have h34 : (3 : ℕ+) < 4 := by decide
  have htab : insertionTableau ([4, 3, 2, 1] : List ℕ+) = [[1], [2], [3], [4]] := by
    rw [show ([4, 3, 2, 1] : List ℕ+) = ((([4] ++ [3]) ++ [2]) ++ [1]) by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_append_singleton, insertionTableau_singleton,
      rowInsert_cons_of_eq_some [] (y := (4 : ℕ+)) (by simp [h34]),
      rowBump_cons_of_lt [] h34, rowInsert_nil,
      rowInsert_cons_of_eq_some [[(4 : ℕ+)]] (y := (3 : ℕ+)) (by simp [h23]),
      rowBump_cons_of_lt [] h23, rowInsert_cons_of_eq_some [] (y := (4 : ℕ+)) (by simp [h34]),
      rowBump_cons_of_lt [] h34, rowInsert_nil,
      rowInsert_cons_of_eq_some [[(3 : ℕ+)], [(4 : ℕ+)]] (y := (2 : ℕ+)) (by simp [h12]),
      rowBump_cons_of_lt [] h12, rowInsert_cons_of_eq_some [[(4 : ℕ+)]] (y := (3 : ℕ+))
        (by simp [h23]),
      rowBump_cons_of_lt [] h23, rowInsert_cons_of_eq_some [] (y := (4 : ℕ+)) (by simp [h34]),
      rowBump_cons_of_lt [] h34, rowInsert_nil]
  refine ⟨?_, by rw [htab]; simp⟩
  conv_lhs =>
    rw [show ([3, 2, 1] : List ℕ+) = descSeq (3 : ℕ+) ((3 : ℕ+) : ℕ) from
      descSeq_three_three.symm]
  rw [mem_centralizer_descSeq_iff]
  intro i hi x hx
  rw [htab] at hx
  rcases i with _ | _ | _ | i
  · simp only [List.getD_cons_zero, List.mem_singleton] at hx; subst hx; decide
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hx; subst hx; decide
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hx; subst hx; decide
  · simp at hi; omega

/-- Negative witness for Theorem `\label{C(m...1)}`: `[4, 2, 1] ∉ centralizer [3, 2, 1]`, deduced
from `mem_centralizer_descSeq_iff` because row `2` of `insertionTableau [4, 2, 1] = [[1], [2], [4]]`
contains `4 > 3`. -/
theorem four_two_one_notMem_centralizer_three_two_one :
    ([4, 2, 1] : List ℕ+) ∉ centralizer [3, 2, 1] := by
  rw [show ([3, 2, 1] : List ℕ+) = descSeq (3 : ℕ+) ((3 : ℕ+) : ℕ) from descSeq_three_three.symm,
    mem_centralizer_descSeq_iff]
  intro hbound
  have h12 : (1 : ℕ+) < 2 := by decide
  have h24 : (2 : ℕ+) < 4 := by decide
  have htab : insertionTableau ([4, 2, 1] : List ℕ+) = [[1], [2], [4]] := by
    rw [show ([4, 2, 1] : List ℕ+) = (([4] ++ [2]) ++ [1]) by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (4 : ℕ+)) (by simp [h24]),
      rowBump_cons_of_lt [] h24, rowInsert_nil,
      rowInsert_cons_of_eq_some [[(4 : ℕ+)]] (y := (2 : ℕ+)) (by simp [h12]),
      rowBump_cons_of_lt [] h12, rowInsert_cons_of_eq_some [] (y := (4 : ℕ+)) (by simp [h24]),
      rowBump_cons_of_lt [] h24, rowInsert_nil]
  exact absurd (hbound 2 (by simp) (4 : ℕ+) (by rw [htab]; simp)) (by decide)

end Witnesses

end Papers.arxiv_2410_20460
