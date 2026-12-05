module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Turaev, "Principal ideals in a
   plactic monoid always intersect", arXiv:2410.11047, https://arxiv.org/abs/2410.11047.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Plactic


/-!
# Decreasing Column Generators and Ordered Column Products in `FreeMonoid.Plactic (Fin n)`

This module formalizes the column-generator calculus from Section 3 of Daniel Turaev,
*"Principal ideals in a plactic monoid always intersect"* (`arXiv:2410.11047`):

1. Decreasing column words `colList n i`, `colWord n i`, and elements `colElem n i`
   ($f_i = n(n-1)\cdots i$ in $1$-indexed notation) in `FreeMonoid.Plactic (Fin n)`.
2. Ordered column products `colProd n x` ($X = f_0^{x_0} f_1^{x_1} \cdots f_{n-1}^{x_{n-1}}$) and
   their explicit Schensted tableau rows `colProdRows n x` (`isTableauRows_colProdRows`,
   `tableauOf_colProd`).
3. Single-letter right-multiplication rules `colProd_mul_of_lt` and `colProd_mul_of_last` for
   `colProd n x * FreeMonoid.Plactic.of i`.

## Main declarations

* `Papers.arxiv_2410_11047.colList`, `Papers.arxiv_2410_11047.colWord`,
  `Papers.arxiv_2410_11047.colElem`, `Papers.arxiv_2410_11047.colProd`: decreasing column
  generators and ordered column products in `FreeMonoid.Plactic (Fin n)`.
* `Papers.arxiv_2410_11047.colProdRow`, `Papers.arxiv_2410_11047.colProdRows`,
  `Papers.arxiv_2410_11047.isTableauRows_colProdRows`,
  `Papers.arxiv_2410_11047.tableauOf_colProd`: explicit Schensted tableau representation of
  `colProd n x`.
* `Papers.arxiv_2410_11047.colProd_mul_of_lt`, `Papers.arxiv_2410_11047.colProd_mul_of_last`:
  single-generator right multiplication on `colProd n x`.

## Source correspondence

* `main.tex`:
  * Section 3, lines 217--231: column generators $f_i$, normal form
    $X = f_1^{x_1} \cdots f_n^{x_n}$, and right multiplication $X \cdot i$ bumping the leftmost
    available entry in the bottom row.

## Formalization Notes

None.
-/

public section

open List TauCeti FreeMonoid

namespace Papers.arxiv_2410_11047

section ColumnGenerators

/-- The strictly decreasing list `[n - 1, n - 2, ..., i]` in `Fin n` (representing the column
`f_i` in `0`-indexed coordinates). -/
def colList (n : ℕ) (i : Fin n) : List (Fin n) :=
  have := i.isLt
  (List.range (n - i.val)).map fun k => ⟨n - 1 - k, by omega⟩

/-- Length of `colList n i`. -/
@[simp]
theorem length_colList (n : ℕ) (i : Fin n) : (colList n i).length = n - i.val := by
  simp [colList]

/-- Entry evaluation for `colList n i`. -/
theorem getElem_colList {n : ℕ} (i : Fin n) {k : ℕ} (hk : k < n - i.val) :
    (colList n i)[k]'(by simp [hk]) = ⟨n - 1 - k, by omega⟩ := by
  simp [colList]

/-- Option entry evaluation for `colList n i`. -/
theorem getElem?_colList (n : ℕ) (i : Fin n) (k : ℕ) :
    (colList n i)[k]? = if hk : k < n - i.val then some ⟨n - 1 - k, by omega⟩ else none := by
  by_cases hk : k < n - i.val
  · rw [dite_eq_left hk, List.getElem?_eq_getElem (by simp [hk]), getElem_colList i hk]
  · rw [dite_eq_right hk, List.getElem?_eq_none (by simp; omega)]

/-- The column `f_i` as a word in `FreeMonoid (Fin n)`. -/
def colWord (n : ℕ) (i : Fin n) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (colList n i)

/-- The column generator `f_i` in `Plactic (Fin n)`. -/
def colElem (n : ℕ) (i : Fin n) : Plactic (Fin n) :=
  Plactic.mk (colWord n i)

/-- The ordered column product `X = f_0^{x_0} f_1^{x_1} ⋯ f_{n-1}^{x_{n-1}}` in `Plactic (Fin n)`
for an exponent tuple `x : Fin n → ℕ`. -/
def colProd (n : ℕ) (x : Fin n → ℕ) : Plactic (Fin n) :=
  ((List.finRange n).map fun i => colElem n i ^ x i).prod

private def prefixSum (n : ℕ) (x : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, if hk : k < n then x ⟨k, hk⟩ else 0

@[simp]
private lemma prefixSum_zero (n : ℕ) (x : Fin n → ℕ) : prefixSum n x 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_succ_of_lt {n m : ℕ} (x : Fin n → ℕ) (hm : m < n) :
    prefixSum n x (m + 1) = prefixSum n x m + x ⟨m, hm⟩ := by
  simp [prefixSum, Finset.sum_range_succ, hm]

private lemma prefixSum_mono {n p q : ℕ} (x : Fin n → ℕ) (hpq : p ≤ q) :
    prefixSum n x p ≤ prefixSum n x q :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hpq)

private lemma single_le_prefixSum {n k m : ℕ} (x : Fin n → ℕ) (hkm : k < m) (hkn : k < n) :
    x ⟨k, hkn⟩ ≤ prefixSum n x m := by
  have h1 : prefixSum n x (k + 1) ≤ prefixSum n x m := prefixSum_mono x (Nat.succ_le_of_lt hkm)
  rw [prefixSum_succ_of_lt x hkn] at h1
  omega

private def rowBlocks (n r : ℕ) (x : Fin n → ℕ) : ∀ m : ℕ, m + r ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm =>
    rowBlocks n r x m (by omega) ++ List.replicate (x ⟨m, by omega⟩) ⟨m + r, by omega⟩

private lemma length_rowBlocks (n r : ℕ) (x : Fin n → ℕ) (m : ℕ) (hm : m + r ≤ n) :
    (rowBlocks n r x m hm).length = prefixSum n x m := by
  induction m with
  | zero => simp [rowBlocks]
  | succ m ih =>
    simp only [rowBlocks, List.length_append, List.length_replicate]
    rw [ih (by omega), prefixSum_succ_of_lt x (by omega)]

private lemma mem_rowBlocks_lt (n r : ℕ) (x : Fin n → ℕ) (m : ℕ) (hm : m + r ≤ n)
    {a : Fin n} (ha : a ∈ rowBlocks n r x m hm) : a.val < m + r := by
  induction m with
  | zero => simp [rowBlocks] at ha
  | succ m ih =>
    simp only [rowBlocks, List.mem_append, List.mem_replicate] at ha
    rcases ha with ha | ⟨-, rfl⟩
    · have := ih (by omega) ha
      omega
    · dsimp
      omega

private lemma rowBlocks_sortedLE (n r : ℕ) (x : Fin n → ℕ) (m : ℕ) (hm : m + r ≤ n) :
    (rowBlocks n r x m hm).SortedLE := by
  induction m with
  | zero => exact List.sortedLE_nil
  | succ m ih =>
    simp only [rowBlocks]
    refine List.sortedLE_append.mpr ⟨ih (by omega), ?_, ?_⟩
    · rw [List.sortedLE_iff_pairwise]
      exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
      have hlt := mem_rowBlocks_lt n r x m (by omega) ha
      exact Fin.mk_le_mk.mpr (by omega)

private lemma rowBlocks_getElem?_eq_some_iff (n r : ℕ) (x : Fin n → ℕ) (m : ℕ) (hm : m + r ≤ n)
    (c : ℕ) (a : Fin n) :
    (rowBlocks n r x m hm)[c]? = some a ↔
      ∃ (j : ℕ) (hj : j < m), a = ⟨j + r, by omega⟩ ∧
        prefixSum n x j ≤ c ∧ c < prefixSum n x (j + 1) := by
  induction m with
  | zero => simp [rowBlocks]
  | succ m ih =>
    simp only [rowBlocks]
    by_cases hc : c < (rowBlocks n r x m (by omega)).length
    · rw [List.getElem?_append_left hc, ih (by omega)]
      rw [length_rowBlocks] at hc
      constructor
      · rintro ⟨j, hj, rfl, hlo, hhi⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl, hlo, hhi⟩
      · rintro ⟨j, hj, rfl, hlo, hhi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact ⟨j, hj', rfl, hlo, hhi⟩
        · omega
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hc), List.getElem?_replicate]
      rw [length_rowBlocks] at hc
      have hge : prefixSum n x m ≤ c := Nat.le_of_not_lt hc
      constructor
      · intro hsome
        split_ifs at hsome with hlt
        rw [length_rowBlocks] at hlt
        simp only [Option.some.injEq] at hsome
        refine ⟨m, Nat.lt_succ_self m, hsome.symm, hge, ?_⟩
        rw [prefixSum_succ_of_lt x (by omega)]
        omega
      · rintro ⟨j, hj, rfl, hlo, hhi⟩
        have hjm : j = m := by
          by_contra hne
          have hsum_le := prefixSum_mono x (by omega : j + 1 ≤ m)
          omega
        subst hjm
        rw [prefixSum_succ_of_lt x (by omega)] at hhi
        rw [length_rowBlocks, ite_eq_left (by omega)]

/-- The `r`-th top-to-bottom row of the Schensted tableau associated to `colProd n x`. -/
def colProdRow (n : ℕ) (x : Fin n → ℕ) (r : ℕ) : List (Fin n) :=
  if hr : r < n then rowBlocks n r x (n - r) (by omega) else []

/-- The list of nonempty rows of the Schensted tableau associated to `colProd n x`. -/
def colProdRows (n : ℕ) (x : Fin n → ℕ) : List (List (Fin n)) :=
  ((List.range n).map (colProdRow n x)).filter (· ≠ [])

private lemma length_colProdRow (n : ℕ) (x : Fin n → ℕ) (r : ℕ) :
    (colProdRow n x r).length = prefixSum n x (n - r) := by
  by_cases hr : r < n
  · simp [colProdRow, hr, length_rowBlocks]
  · have hnr : n - r = 0 := by omega
    simp [colProdRow, hr, hnr]

private lemma colProdRow_getElem?_eq_some_iff (n : ℕ) (x : Fin n → ℕ) (r c : ℕ) (a : Fin n) :
    (colProdRow n x r)[c]? = some a ↔
      ∃ (j : ℕ) (hj : j + r < n), a = ⟨j + r, hj⟩ ∧
        prefixSum n x j ≤ c ∧ c < prefixSum n x (j + 1) := by
  by_cases hr : r < n
  · simp only [colProdRow, dite_eq_left hr]
    rw [rowBlocks_getElem?_eq_some_iff]
    constructor
    · rintro ⟨j, hj, rfl, hlo, hhi⟩
      exact ⟨j, by omega, rfl, hlo, hhi⟩
    · rintro ⟨j, hj, rfl, hlo, hhi⟩
      exact ⟨j, by omega, rfl, hlo, hhi⟩
  · simp only [colProdRow, dite_eq_right hr, List.getElem?_nil]
    constructor
    · intro h; cases h
    · rintro ⟨j, hj, _⟩; omega

private lemma isRowAbove_colProdRow (n : ℕ) (x : Fin n → ℕ) {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    (colProdRow n x r₁).IsRowAbove (colProdRow n x r₂) := by
  refine ⟨?_, fun c hc₁ hc₂ => ?_⟩
  · rw [length_colProdRow, length_colProdRow]
    exact prefixSum_mono x (by omega)
  · have hsome₂ : (colProdRow n x r₂)[c]? = some (colProdRow n x r₂)[c] :=
      List.getElem?_eq_getElem hc₂
    obtain ⟨j, hj₂, ha₂, hlo, hhi⟩ := (colProdRow_getElem?_eq_some_iff n x r₂ c _).mp hsome₂
    have hj₁ : j + r₁ < n := by omega
    have hsome₁ : (colProdRow n x r₁)[c]? = some ⟨j + r₁, hj₁⟩ :=
      (colProdRow_getElem?_eq_some_iff n x r₁ c _).mpr ⟨j, hj₁, rfl, hlo, hhi⟩
    rw [List.getElem?_eq_getElem hc₁, Option.some.injEq] at hsome₁
    rw [hsome₁, ha₂]
    exact Fin.mk_lt_mk.mpr (by omega)

/-- `colProdRows n x` is a valid semistandard tableau (`List.IsTableauRows`). -/
theorem isTableauRows_colProdRows (n : ℕ) (x : Fin n → ℕ) :
    (colProdRows n x).IsTableauRows := by
  refine ⟨?_, ?_, ?_⟩
  · simp [colProdRows]
  · intro row hrow
    simp only [colProdRows, List.mem_filter, List.mem_map, List.mem_range] at hrow
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := hrow
    simp only [colProdRow, dite_eq_left hr]
    exact rowBlocks_sortedLE n r x (n - r) (by omega)
  · have hchain : ((List.range n).map (colProdRow n x)).IsChain IsRowAbove := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact isRowAbove_colProdRow n x (Nat.lt_succ_self i)
    exact hchain.sublist List.filter_sublist

private lemma exists_unique_fin_interval (n : ℕ) (x : Fin n → ℕ) {c : ℕ}
    (hc : c < prefixSum n x n) :
    ∃ i : Fin n, prefixSum n x i.val ≤ c ∧ c < prefixSum n x (i.val + 1) := by
  induction n with
  | zero => simp at hc
  | succ n ih =>
    rw [prefixSum_succ_of_lt x (Nat.lt_succ_self n)] at hc
    have hpref : prefixSum n.succ x n = prefixSum n (fun j => x j.castSucc) n := by
      simp only [prefixSum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hk' : k < n + 1 := Nat.lt_succ_of_lt hk
      simp [hk, hk']
    rw [hpref] at hc
    by_cases hc' : c < prefixSum n (fun j => x j.castSucc) n
    · obtain ⟨i, hlo, hhi⟩ := ih (fun j => x j.castSucc) hc'
      have h1 : prefixSum n.succ x i.val = prefixSum n (fun j => x j.castSucc) i.val := by
        simp only [prefixSum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hkn : k < n := lt_trans hk i.isLt
        have hkn' : k < n + 1 := Nat.lt_succ_of_lt hkn
        simp [hkn, hkn']
      have h2 : prefixSum n.succ x (i.val + 1) =
          prefixSum n (fun j => x j.castSucc) (i.val + 1) := by
        simp only [prefixSum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hkn : k < n := lt_of_lt_of_le hk i.isLt
        have hkn' : k < n + 1 := Nat.lt_succ_of_lt hkn
        simp [hkn, hkn']
      exact ⟨i.castSucc, by dsimp; rw [h1]; exact hlo, by dsimp; rw [h2]; exact hhi⟩
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
      · dsimp; rw [hpref]; exact Nat.le_of_not_lt hc'
      · rw [prefixSum_succ_of_lt x (Nat.lt_succ_self n), hpref]; exact hc

private lemma filter_ne_nil_cons {α : Type*} (a : List α) (l : List (List α)) :
    (a :: l).filter (· ≠ []) = if a = [] then l.filter (· ≠ []) else a :: l.filter (· ≠ []) := by
  by_cases ha : a = []
  · subst ha; simp
  · simp [ha]

private lemma colAt_filter_ne_nil {α : Type*} (rows : List (List α)) (c : ℕ) :
    (rows.filter (· ≠ [])).colAt c = rows.colAt c := by
  have go : ∀ l : List (List α),
      (l.filter (· ≠ [])).filterMap (·[c]?) = l.filterMap (·[c]?) := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      by_cases hr : r = []
      · subst hr
        rw [filter_ne_nil_cons, ite_eq_left rfl, List.filterMap_cons, List.getElem?_nil, ih]
      · rw [filter_ne_nil_cons, ite_eq_right hr, List.filterMap_cons, List.filterMap_cons, ih]
  rw [List.colAt_def, List.colAt_def, ← List.filter_reverse, go rows.reverse]

private lemma colAt_colProdRows (n : ℕ) (x : Fin n → ℕ) {c : ℕ}
    (hc : c < prefixSum n x n) :
    (colProdRows n x).colAt c = colList n (exists_unique_fin_interval n x hc).choose := by
  generalize hi_def : (exists_unique_fin_interval n x hc).choose = i
  have hspec := (exists_unique_fin_interval n x hc).choose_spec
  rw [hi_def] at hspec
  obtain ⟨hlo, hhi⟩ := hspec
  have hilt : i.val < n := i.isLt
  generalize hm_def : i.val = m
  rw [hm_def] at hilt hlo hhi
  rw [colProdRows, colAt_filter_ne_nil, List.colAt_def, ← List.map_reverse, List.filterMap_map]
  have hrev : (List.range n).reverse = (List.range n).map fun k => n - 1 - k := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    simp [List.getElem_reverse]
  rw [hrev, List.filterMap_map]
  have hsplit : List.range n =
      List.range m ++ (List.range (n - m)).map (· + m) := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ => ?_
    simp only [List.length_range] at hk₁
    by_cases hk : k < m
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_range, List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]
      omega
  rw [hsplit, List.filterMap_append, List.filterMap_map]
  have hleft : (List.range m).filterMap
      (fun k => (colProdRow n x (n - 1 - k))[c]?) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k hk
    rw [List.mem_range] at hk
    rw [List.getElem?_eq_none_iff, length_colProdRow]
    have hle : n - (n - 1 - k) ≤ m := by omega
    have hsum := prefixSum_mono x hle
    omega
  have hright : (List.range (n - m)).filterMap
      (fun k => (colProdRow n x (n - 1 - (k + m)))[c]?) = colList n i := by
    have hall : ∀ k ∈ List.range (n - m),
        (colProdRow n x (n - 1 - (k + m)))[c]? = some ⟨n - 1 - k, by omega⟩ := by
      intro k hk
      rw [List.mem_range] at hk
      rw [colProdRow_getElem?_eq_some_iff]
      refine ⟨m, by omega, ?_, hlo, hhi⟩
      congr 1
      omega
    have hmap : ∀ l : List ℕ, (∀ k ∈ l, k < n - m) →
        l.filterMap (fun k => (colProdRow n x (n - 1 - (k + m)))[c]?) =
          l.map fun k => ⟨n - 1 - k, by omega⟩ := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : a < n - m := hl a List.mem_cons_self
        rw [List.filterMap_cons, hall a (List.mem_range.mpr ha), List.map_cons]
        dsimp only
        congr 1
        exact ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    rw [hmap (List.range (n - m)) (fun k hk => List.mem_range.mp hk), colList, hm_def]
  exact (congrArg₂ (· ++ ·) hleft hright).trans (List.nil_append _)

private lemma headD_length_colProdRows (n : ℕ) (x : Fin n → ℕ) :
    ((colProdRows n x).headD []).length = prefixSum n x n := by
  by_cases hsum : prefixSum n x n = 0
  · have hall : ∀ r ∈ List.range n, colProdRow n x r = [] := by
      intro r hr
      rw [List.mem_range] at hr
      rw [← List.length_eq_zero_iff, length_colProdRow]
      have hs := prefixSum_mono x (by omega : n - r ≤ n)
      omega
    have hemp : colProdRows n x = [] := by
      simp only [colProdRows, List.filter_eq_nil_iff, List.mem_map]
      rintro _ ⟨r, hr, rfl⟩
      simp [hall r hr]
    simp [hemp, hsum]
  · obtain _ | n := n
    · simp at hsum
    · have h0ne : colProdRow n.succ x 0 ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [length_colProdRow] at this
        simp at this
        omega
      have hhead : (colProdRows n.succ x).headD [] = colProdRow n.succ x 0 := by
        simp only [colProdRows, List.range_succ_eq_map, List.map_cons, List.filter_cons,
          decide_not, Bool.not_eq_true', decide_eq_false_iff_not, h0ne, not_false_eq_true,
          ↓reduceIte, List.headD_cons]
      rw [hhead, length_colProdRow]
      simp

private lemma colReading_colProdRows (n : ℕ) (x : Fin n → ℕ) :
    (colProdRows n x).colReading =
      (List.range n).flatMap fun j =>
        (List.replicate (if hj : j < n then x ⟨j, hj⟩ else 0)
          (if hj : j < n then colList n ⟨j, hj⟩ else [])).flatten := by
  rw [List.colReading_def, headD_length_colProdRows]
  have go : ∀ (m : ℕ) (hm : m ≤ n),
      (List.range (prefixSum n x m)).flatMap (colAt (colProdRows n x)) =
        (List.range m).flatMap fun j =>
          (List.replicate (if hj : j < n then x ⟨j, hj⟩ else 0)
            (if hj : j < n then colList n ⟨j, hj⟩ else [])).flatten := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmn : m < n := by omega
      rw [prefixSum_succ_of_lt x hmn, List.range_add, List.flatMap_append, ih (by omega),
        List.range_succ, List.flatMap_append, List.flatMap_singleton, dite_eq_left hmn,
        dite_eq_left hmn]
      congr 1
      set base := prefixSum n x m
      set cnt := x ⟨m, hmn⟩
      have hconst : ∀ t ∈ List.range cnt,
          (colProdRows n x).colAt (base + t) = colList n ⟨m, hmn⟩ := by
        intro t ht
        rw [List.mem_range] at ht
        have hc : base + t < prefixSum n x n := by
          have hs := prefixSum_mono x hm
          rw [prefixSum_succ_of_lt x hmn] at hs
          omega
        rw [colAt_colProdRows n x hc]
        congr 1
        generalize hj_def : (exists_unique_fin_interval n x hc).choose = j
        have hspec := (exists_unique_fin_interval n x hc).choose_spec
        rw [hj_def] at hspec
        obtain ⟨hlo, hhi⟩ := hspec
        have hjm : j = ⟨m, hmn⟩ := by
          ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · dsimp only at hlt
            have hs := prefixSum_mono x (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one] at hs
            omega
          · dsimp only at hgt
            have hs := prefixSum_mono x (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_eq_add_one, prefixSum_succ_of_lt x hmn] at hs
            omega
        exact hjm
      have hrep : ∀ k ≤ cnt,
          ((List.range k).map (base + ·)).flatMap (colAt (colProdRows n x)) =
            (List.replicate k (colList n ⟨m, hmn⟩)).flatten := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, hconst k (List.mem_range.mpr hk),
            List.replicate_succ', List.flatten_append, List.flatten_singleton]
          congr 1
          exact ihk (Nat.le_of_lt hk)
      exact hrep cnt le_rfl
  exact go n le_rfl

/-- The Schensted insertion tableau of `colProd n x` is `colProdRows n x`. -/
theorem tableauOf_colProd (n : ℕ) (x : Fin n → ℕ) :
    (Plactic.tableauOf (colProd n x)).1 = colProdRows n x := by
  have hmk : Plactic.mk (FreeMonoid.ofList (colProdRows n x).colReading) = colProd n x := by
    rw [colReading_colProdRows, colProd]
    have hprod : ∀ (m : ℕ) (hm : m ≤ n),
        Plactic.mk (FreeMonoid.ofList ((List.range m).flatMap fun j =>
          (List.replicate (if hj : j < n then x ⟨j, hj⟩ else 0)
            (if hj : j < n then colList n ⟨j, hj⟩ else [])).flatten)) =
        ((List.range m).map fun j =>
          if hj : j < n then colElem n ⟨j, hj⟩ ^ x ⟨j, hj⟩ else 1).prod := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmn : m < n := by omega
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, FreeMonoid.ofList_append,
          map_mul Plactic.mk, ih (by omega), List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, dite_eq_left hmn, dite_eq_left hmn, dite_eq_left hmn]
        congr 1
        set c := x ⟨m, hmn⟩
        induction c with
        | zero => simp
        | succ c ihc =>
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
            FreeMonoid.ofList_append, map_mul Plactic.mk, ihc, pow_succ]
          rfl
    rw [hprod n le_rfl]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    simp at hk₁
    simp [hk₁]
  rw [← hmk]
  exact congrArg Subtype.val
    (Plactic.tableauOf_mk_colReading ⟨colProdRows n x, isTableauRows_colProdRows n x⟩)

end ColumnGenerators

section RightMultiplication

private def rangeFrom (r n : ℕ) : List ℕ :=
  (List.range (n - r)).map (r + ·)

private lemma mem_rangeFrom {r n s : ℕ} : s ∈ rangeFrom r n ↔ r ≤ s ∧ s < n := by
  simp only [rangeFrom, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · rintro ⟨hrs, hsn⟩
    exact ⟨s - r, by omega, by omega⟩

private lemma rangeFrom_eq_cons {r n : ℕ} (h : r < n) :
    rangeFrom r n = r :: rangeFrom (r + 1) n := by
  have hsub : n - r = (n - (r + 1)) + 1 := by omega
  simp only [rangeFrom, hsub, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  dsimp
  omega

private lemma rangeFrom_zero (n : ℕ) : rangeFrom 0 n = List.range n := by
  simp [rangeFrom]

private lemma rowBlocks_split (n r : ℕ) (x : Fin n → ℕ) {p q : ℕ} (hpq : p ≤ q) (hq : q + r ≤ n) :
    ∃ tail : List (Fin n),
      rowBlocks n r x q hq = rowBlocks n r x p (by omega) ++ tail ∧
      ∀ z ∈ tail, p + r ≤ z.val := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := by omega
    exact ⟨[], rfl, by simp⟩
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨tail, htail, hz⟩ := ih (by omega) (by omega)
      refine ⟨tail ++ List.replicate (x ⟨q, by omega⟩) ⟨q + r, by omega⟩, ?_, ?_⟩
      · simp only [rowBlocks, htail, List.append_assoc]
      · intro z hmem
        simp only [List.mem_append, List.mem_replicate] at hmem
        rcases hmem with hmem | ⟨-, rfl⟩
        · exact hz z hmem
        · dsimp; omega

private lemma rowBlocks_congr_lt (n r : ℕ) {x y : Fin n → ℕ} {m : ℕ} (hm : m + r ≤ n)
    (hxy : ∀ k (hk : k < m), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    rowBlocks n r x m hm = rowBlocks n r y m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmr : m + r ≤ n := by omega
    simp only [rowBlocks]
    rw [ih hmr (fun k hk => hxy k (Nat.lt_succ_of_lt hk)), hxy m (Nat.lt_succ_self m)]

private lemma drop_rowBlocks_congr (n r : ℕ) {x y : Fin n → ℕ} {p q : ℕ} (hpq : p ≤ q)
    (hq : q + r ≤ n) (hxy : ∀ k (_hk1 : p ≤ k) (hk2 : k < q), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    (rowBlocks n r x q hq).drop (rowBlocks n r x p (by omega)).length =
      (rowBlocks n r y q hq).drop (rowBlocks n r y p (by omega)).length := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := by omega
    rfl
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · simp
    · have hqr : q + r ≤ n := by omega
      simp only [rowBlocks]
      have hlen_x :
          (rowBlocks n r x p (by omega)).length ≤ (rowBlocks n r x q hqr).length := by
        rw [length_rowBlocks, length_rowBlocks]
        exact prefixSum_mono x (by omega)
      have hlen_y :
          (rowBlocks n r y p (by omega)).length ≤ (rowBlocks n r y q hqr).length := by
        rw [length_rowBlocks, length_rowBlocks]
        exact prefixSum_mono y (by omega)
      rw [List.drop_append_of_le_length hlen_x, List.drop_append_of_le_length hlen_y,
        ih (by omega) hqr (fun k _hk1 hk2 => hxy k _hk1 (Nat.lt_succ_of_lt hk2)),
        hxy q (by omega) (Nat.lt_succ_self q)]

private lemma stepUpdate_eq_of_ne {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 < n)
    {k : ℕ} (hkn : k < n) (hki : k ≠ i.val) (hki1 : k ≠ i.val + 1) :
    Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
      (x ⟨i.val + 1, hi⟩ - 1) ⟨k, hkn⟩ = x ⟨k, hkn⟩ := by
  have hne1 : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
  have hne2 : (⟨k, hkn⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := fun h => hki1 (congrArg Fin.val h)
  simp [Function.update_of_ne hne2, Function.update_of_ne hne1]

private lemma rowBlocks_congr_stepUpdate_lt {n : ℕ} (r m : ℕ) (hm : m + r ≤ n)
    (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 < n) (hmi : m ≤ i.val) :
    rowBlocks n r x m hm =
      rowBlocks n r
        (Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
          (x ⟨i.val + 1, hi⟩ - 1)) m hm :=
  rowBlocks_congr_lt n r _ fun k hk =>
    (stepUpdate_eq_of_ne x hi (by omega) (by omega) (by omega)).symm

private lemma rowBump_colProdRow_lt {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 < n)
    (hx : 1 ≤ x ⟨i.val + 1, hi⟩) {r : ℕ} (hr : r + i.val + 1 < n) :
    let x' := Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
      (x ⟨i.val + 1, hi⟩ - 1)
    rowBump ⟨i.val + r, by omega⟩ (colProdRow n x r) =
      (colProdRow n x' r, some ⟨i.val + r + 1, by omega⟩) := by
  intro x'
  simp only [colProdRow, dite_eq_left (by omega : r < n)]
  obtain ⟨tail, htail, _⟩ := rowBlocks_split n r x (p := i.val + 2) (q := n - r)
    (by omega) (by omega)
  have hx_prefix : rowBlocks n r x i.val (by omega) = rowBlocks n r x' i.val (by omega) :=
    rowBlocks_congr_stepUpdate_lt r i.val (by omega) x hi le_rfl
  have hxi' : x' i = x i + 1 := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by
      have := congrArg Fin.val h; change i.val = i.val + 1 at this; omega
    simp [x', Function.update_of_ne hne]
  have hxi1' : x' ⟨i.val + 1, hi⟩ = x ⟨i.val + 1, hi⟩ - 1 := by
    simp [x']
  have h1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
  have hidx2 : (⟨i.val + 1 + r, by omega⟩ : Fin n) = ⟨i.val + r + 1, by omega⟩ :=
    Fin.ext (Nat.add_right_comm i.val 1 r)
  have hsplit_x : rowBlocks n r x (n - r) (by omega) =
      (rowBlocks n r x i.val (by omega) ++ List.replicate (x i) ⟨i.val + r, by omega⟩) ++
        (⟨i.val + r + 1, by omega⟩ ::
          List.replicate (x ⟨i.val + 1, hi⟩ - 1) ⟨i.val + r + 1, by omega⟩) ++
        tail := by
    rw [htail]
    simp only [rowBlocks, h1, hidx2, List.append_assoc]
    congr 2
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hx
    rw [hc, Nat.add_comm 1 c, Nat.add_sub_cancel, List.replicate_succ]
  have hsplit_x' : rowBlocks n r x' (n - r) (by omega) =
      (rowBlocks n r x i.val (by omega) ++ List.replicate (x i) ⟨i.val + r, by omega⟩) ++
        (⟨i.val + r, by omega⟩ ::
          List.replicate (x ⟨i.val + 1, hi⟩ - 1) ⟨i.val + r + 1, by omega⟩) ++
        tail := by
    obtain ⟨tail', htail', _⟩ := rowBlocks_split n r x' (p := i.val + 2) (q := n - r)
      (by omega) (by omega)
    have htail_eq : tail' = tail := by
      have h1d := congrArg (List.drop (rowBlocks n r x (i.val + 2) (by omega)).length) htail
      have h2d := congrArg (List.drop (rowBlocks n r x' (i.val + 2) (by omega)).length) htail'
      rw [List.drop_left] at h1d h2d
      have hdrop := drop_rowBlocks_congr n r (x := x) (y := x') (p := i.val + 2) (q := n - r)
        (by omega) (by omega) fun k hk1 _ =>
          (stepUpdate_eq_of_ne x hi (by omega) (by omega) (by omega)).symm
      rw [← h1d, ← h2d, hdrop]
    rw [htail', htail_eq]
    have hstep : rowBlocks n r x' (i.val + 2) (by omega) =
        (rowBlocks n r x i.val (by omega) ++ List.replicate (x i) ⟨i.val + r, by omega⟩) ++
          (⟨i.val + r, by omega⟩ ::
            List.replicate (x ⟨i.val + 1, hi⟩ - 1) ⟨i.val + r + 1, by omega⟩) := by
      simp only [rowBlocks, hx_prefix, h1, hxi', hxi1', hidx2, List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [hstep]
  rw [hsplit_x, hsplit_x']
  have hpref_le :
      ∀ z ∈ rowBlocks n r x i.val (by omega) ++ List.replicate (x i) ⟨i.val + r, by omega⟩,
        z ≤ ⟨i.val + r, by omega⟩ := by
    intro z hz
    simp only [List.mem_append, List.mem_replicate] at hz
    rcases hz with hz | ⟨-, rfl⟩
    · exact Fin.mk_le_mk.mpr (Nat.le_of_lt (mem_rowBlocks_lt n r x i.val _ hz))
    · exact le_rfl
  have hlt_bump : (⟨i.val + r, by omega⟩ : Fin n) < ⟨i.val + r + 1, by omega⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  rw [List.append_assoc, rowBump_append _ _ _ hpref_le, List.cons_append, rowBump_cons,
    ite_eq_left hlt_bump]
  simp [List.append_assoc]

private lemma rowBump_colProdRow_top {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 < n)
    {r : ℕ} (hr : r + i.val + 1 = n) :
    let x' := Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
      (x ⟨i.val + 1, hi⟩ - 1)
    rowBump ⟨i.val + r, by omega⟩ (colProdRow n x r) = (colProdRow n x' r, none) := by
  intro x'
  have hnr : n - r = i.val + 1 := by omega
  simp only [colProdRow, dite_eq_left (by omega : r < n)]
  have hle : ∀ z ∈ rowBlocks n r x (n - r) (by omega), z ≤ ⟨i.val + r, by omega⟩ := by
    intro z hz
    have hlt := mem_rowBlocks_lt n r x (n - r) (by omega) hz
    exact Fin.mk_le_mk.mpr (by omega)
  rw [rowBump_of_forall_le _ _ hle]
  congr 1
  have hrow_eq : ∀ (y : Fin n → ℕ) (m : ℕ) (hm : m + r ≤ n), m = i.val + 1 →
      rowBlocks n r y m hm = rowBlocks n r y (i.val + 1) (by omega) := by
    rintro y _ _ rfl
    rfl
  rw [hrow_eq x (n - r) _ hnr, hrow_eq x' (n - r) _ hnr]
  simp only [rowBlocks]
  have hx_prefix : rowBlocks n r x i.val (by omega) = rowBlocks n r x' i.val (by omega) :=
    rowBlocks_congr_stepUpdate_lt r i.val (by omega) x hi le_rfl
  have hxi' : x' i = x i + 1 := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by
      have := congrArg Fin.val h; change i.val = i.val + 1 at this; omega
    simp [x', Function.update_of_ne hne]
  have h1i : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
  rw [hx_prefix, h1i, hxi', List.replicate_succ', List.append_assoc]

/-- Right multiplication of `colProd n x` by a generator `Plactic.of i` with `i.val + 1 < n` and
`1 ≤ x ⟨i.val + 1, hi⟩` increments the exponent of `i` and decrements the exponent of `i + 1`. -/
theorem colProd_mul_of_lt {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 < n)
    (hx : 1 ≤ x ⟨i.val + 1, hi⟩) :
    colProd n x * Plactic.of i =
      colProd n (Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
        (x ⟨i.val + 1, hi⟩ - 1)) := by
  set x' := Function.update (Function.update x i (x i + 1)) ⟨i.val + 1, hi⟩
    (x ⟨i.val + 1, hi⟩ - 1)
  apply Plactic.tableauEquiv.injective
  apply Subtype.ext
  change (Plactic.tableauEquiv (colProd n x * Plactic.of i)).1 =
    (Plactic.tableauEquiv (colProd n x')).1
  rw [Plactic.tableauEquiv_apply, Plactic.tableauEquiv_apply, Plactic.tableauOf_mul_of,
    tableauOf_colProd, tableauOf_colProd]
  have hsuff : ∀ (d r : ℕ) (hd : n - r = d) (hr : r + i.val + 1 ≤ n),
      rowInsert ⟨i.val + r, by omega⟩
          (((rangeFrom r n).map (colProdRow n x)).filter (· ≠ [])) =
        ((rangeFrom r n).map (colProdRow n x')).filter (· ≠ []) := by
    intro d
    induction d with
    | zero =>
      intro r hd hr
      omega
    | succ d ih =>
      intro r hd hr
      rcases Nat.eq_or_lt_of_le hr with heq | hlt
      · have hrc : r < n := by omega
        rw [rangeFrom_eq_cons hrc, List.map_cons, filter_ne_nil_cons, List.map_cons,
          filter_ne_nil_cons]
        have hne_x' : colProdRow n x' r ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [length_colProdRow] at this
          simp only [List.length_nil] at this
          have hpos : 0 < x' i := by
            have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by
              have := congrArg Fin.val h; change i.val = i.val + 1 at this; omega
            simp [x', Function.update_of_ne hne]
          have hle := single_le_prefixSum x' (by omega : i.val < n - r) i.isLt
          simp only [Fin.eta] at hle
          omega
        have htail_eq :
            ((rangeFrom (r + 1) n).map (colProdRow n x)).filter (· ≠ []) =
              ((rangeFrom (r + 1) n).map (colProdRow n x')).filter (· ≠ []) := by
          congr 1
          refine List.map_congr_left fun s hs => ?_
          rw [mem_rangeFrom] at hs
          simp only [colProdRow, dite_eq_left hs.2]
          exact rowBlocks_congr_stepUpdate_lt s (n - s) (by omega) x hi (by omega)
        by_cases hne_x : colProdRow n x r = []
        · have hall_x :
              ((rangeFrom (r + 1) n).map (colProdRow n x)).filter (· ≠ []) = [] := by
            rw [List.filter_eq_nil_iff]
            intro row hrow
            simp only [List.mem_map, mem_rangeFrom] at hrow
            obtain ⟨s, hs, rfl⟩ := hrow
            simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
            have hab := isRowAbove_colProdRow n x (by omega : r < s)
            have hlen := hab.length_le
            rw [hne_x, List.length_nil] at hlen
            exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
          have hrow_x' : colProdRow n x' r = [⟨i.val + r, by omega⟩] := by
            have hb := rowBump_colProdRow_top x hi heq
            rw [hne_x, rowBump_nil, Prod.mk.injEq] at hb
            exact hb.1.symm
          rw [ite_eq_left hne_x, ite_eq_right hne_x', hall_x, rowInsert_nil, hrow_x', ← htail_eq,
            hall_x]
        · rw [ite_eq_right hne_x, ite_eq_right hne_x']
          have hb := rowBump_colProdRow_top x hi heq
          rw [rowInsert_cons_of_eq_none _ (congrArg Prod.snd hb), hb, htail_eq]
      · have hrc : r < n := by omega
        have hne_x : colProdRow n x r ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [length_colProdRow] at this
          simp only [List.length_nil] at this
          have hle := single_le_prefixSum x (by omega : i.val + 1 < n - r) hi
          omega
        have hne_x' : colProdRow n x' r ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [length_colProdRow] at this
          simp only [List.length_nil] at this
          have hpos : 0 < x' i := by
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by
              intro h; have := congrArg Fin.val h; change i.val = i.val + 1 at this; omega
            simp [x', Function.update_of_ne hne]
          have hle := single_le_prefixSum x' (by omega : i.val < n - r) i.isLt
          simp only [Fin.eta] at hle
          omega
        rw [rangeFrom_eq_cons hrc, List.map_cons, filter_ne_nil_cons, List.map_cons,
          filter_ne_nil_cons, ite_eq_right hne_x, ite_eq_right hne_x']
        have hb := rowBump_colProdRow_lt x hi hx hlt
        rw [rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb), hb]
        congr 1
        have hidx : (⟨i.val + r + 1, by omega⟩ : Fin n) = ⟨i.val + (r + 1), by omega⟩ :=
          Fin.ext (Nat.add_assoc i.val r 1)
        rw [hidx]
        exact ih (r + 1) (by omega) (by omega)
  have h0 := hsuff n 0 (Nat.sub_zero n) (by omega)
  simp only [Nat.add_zero, Fin.eta, rangeFrom_zero] at h0
  exact h0

/-- Right multiplication of `colProd n x` by the largest generator `i` (`i.val + 1 = n`)
increments `x i` by `1`. -/
theorem colProd_mul_of_last {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : i.val + 1 = n) :
    colProd n x * Plactic.of i = colProd n (Function.update x i (x i + 1)) := by
  set x' := Function.update x i (x i + 1)
  apply Plactic.tableauEquiv.injective
  apply Subtype.ext
  change (Plactic.tableauEquiv (colProd n x * Plactic.of i)).1 =
    (Plactic.tableauEquiv (colProd n x')).1
  rw [Plactic.tableauEquiv_apply, Plactic.tableauEquiv_apply, Plactic.tableauOf_mul_of,
    tableauOf_colProd, tableauOf_colProd]
  obtain _ | n := n
  · exact Fin.elim0 i
  · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.succ.inj hi)
    have h0_eq : colProdRow n.succ x' 0 = colProdRow n.succ x 0 ++ [i] := by
      simp only [colProdRow, dite_eq_left (Nat.zero_lt_succ n), Nat.sub_zero, rowBlocks,
        Nat.add_zero]
      have hpref : rowBlocks n.succ 0 x n (by omega) = rowBlocks n.succ 0 x' n (by omega) := by
        refine rowBlocks_congr_lt n.succ 0 _ fun k hk => ?_
        have hne : (⟨k, by omega⟩ : Fin n.succ) ≠ i := by
          intro h; have := congrArg Fin.val h; change k = i.val at this; omega
        simp [x', Function.update_of_ne hne]
      have hxi' : x' i = x i + 1 := Function.update_self i (x i + 1) x
      have hn_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin n.succ) = i := hi_eq.symm
      rw [hpref, hn_eq, hxi', List.replicate_succ', List.append_assoc]
    have h0_ne' : colProdRow n.succ x' 0 ≠ [] := by
      rw [h0_eq]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil i [])
    have htail :
        ((rangeFrom 1 n.succ).map (colProdRow n.succ x)).filter (· ≠ []) =
          ((rangeFrom 1 n.succ).map (colProdRow n.succ x')).filter (· ≠ []) := by
      congr 1
      refine List.map_congr_left fun s hs => ?_
      rw [mem_rangeFrom] at hs
      simp only [colProdRow, dite_eq_left hs.2]
      refine rowBlocks_congr_lt n.succ s _ fun k hk => ?_
      have hne : (⟨k, by omega⟩ : Fin n.succ) ≠ i := by
        intro h; have := congrArg Fin.val h; change k = i.val at this; omega
      simp [x', Function.update_of_ne hne]
    by_cases h0_ne : colProdRow n.succ x 0 = []
    · have hall_nil :
          ((rangeFrom 1 n.succ).map (colProdRow n.succ x)).filter (· ≠ []) = [] := by
        rw [List.filter_eq_nil_iff]
        intro row hrow
        simp only [List.mem_map, mem_rangeFrom] at hrow
        obtain ⟨s, hs, rfl⟩ := hrow
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        have hab := isRowAbove_colProdRow n.succ x (by omega : 0 < s)
        have hlen := hab.length_le
        rw [h0_ne, List.length_nil] at hlen
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      have hcols_x : colProdRows n.succ x = [] := by
        simp only [colProdRows, ← rangeFrom_zero, rangeFrom_eq_cons (Nat.zero_lt_succ n),
          List.map_cons, filter_ne_nil_cons, ite_eq_left h0_ne, hall_nil]
      have hcols_x' : colProdRows n.succ x' = [[i]] := by
        simp only [colProdRows, ← rangeFrom_zero, rangeFrom_eq_cons (Nat.zero_lt_succ n),
          List.map_cons, filter_ne_nil_cons, ← htail, hall_nil, h0_eq, h0_ne, List.nil_append]
        rfl
      rw [hcols_x, hcols_x', rowInsert_nil]
    · have hcols_x : colProdRows n.succ x =
          colProdRow n.succ x 0 ::
            ((rangeFrom 1 n.succ).map (colProdRow n.succ x)).filter (· ≠ []) := by
        simp only [colProdRows, ← rangeFrom_zero, rangeFrom_eq_cons (Nat.zero_lt_succ n),
          List.map_cons, filter_ne_nil_cons, ite_eq_right h0_ne]
      have hcols_x' : colProdRows n.succ x' =
          colProdRow n.succ x' 0 ::
            ((rangeFrom 1 n.succ).map (colProdRow n.succ x')).filter (· ≠ []) := by
        simp only [colProdRows, ← rangeFrom_zero, rangeFrom_eq_cons (Nat.zero_lt_succ n),
          List.map_cons, filter_ne_nil_cons, ite_eq_right h0_ne']
      have hle : ∀ z ∈ colProdRow n.succ x 0, z ≤ i := fun z _ => by
        rw [hi_eq]
        exact Fin.mk_le_mk.mpr (Nat.le_of_lt_succ z.isLt)
      rw [hcols_x, hcols_x', rowInsert_of_forall_le hle, appendToRow_zero_cons, h0_eq, htail]

end RightMultiplication

end Papers.arxiv_2410_11047
