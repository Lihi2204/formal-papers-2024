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
public import Papers.arxiv_2410_20460.ShortWords
public import Papers.arxiv_2410_20460.LongWords
public import PaperLib.Combinatorics.Plactic.PPartition
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Polynomiality and Explicit Enumerations for Plactic Centralizers

Formalization of Section 5 (`\label{e}`: *Enumeration*) of Bruce E. Sagan and Alexander N. Wilson,
*"Centralizers in the plactic monoid"*, `arXiv:2410.20460` (`arXiv:2410.20460v1`, lines 1103--1218):
eventual polynomiality of $c_{n, m}(u)$ in $m$ for $n > r$ (Theorem `\label{poly}`), the boundary
behavior at $n = r$, corollaries for $u \in \{1, 12, k(k-1)\cdots 1\}$, and the eight explicit
binomial expansions of $c_{n, m}(1)$ for $1 \le n \le 8$ (Theorem `\label{c_nm(1)}`).

## Main declarations
* `dropRows`, `TopRowsSSYT`, `ssytSplitEquiv`, `card_topRowsSSYT_ofPartition_ones`
* `exists_poly_centralizerCount_of_topRows_pred`, `exists_poly_centralizerCount_of_gt`,
  `exists_poly_centralizerCount_eq_rank`, `exists_poly_centralizerCount_eq_rank_poly`,
  `centralizerCount_two_descSeq_two_eq_four`
* `exists_poly_centralizerCount_one`, `exists_poly_centralizerCount_one_two`,
  `exists_poly_centralizerCount_descSeq`, `centralizerCount_one_eq_one`--`centralizerCount_eight_eq`

## References
* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).
* R. P. Stanley, *Ordered Structures and Partitions*, Mem. Amer. Math. Soc. 119 (1972);
  *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Univ. Press (2012), Section 3.15.

Source: `main.tex` (`arXiv:2410.20460v1`, lines 1103--1218).
Source discrepancies: Theorem `\label{poly}` and Corollary parts `(b)` and `(c)` claim leading
coefficient `1 / (n - r)!` for all `n ≥ r`; this holds for `n ≥ r + 1` (and `n = r = 1`),
while at `n = r ≥ 2` the count is a constant polynomial of degree `0` that can exceed `1`
(e.g. `c_{2, m}([2, 1]) = 4` for all `m ≥ 2`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic
open scoped Polynomial

/-! ### 1. Young diagram row truncation and shifted SSYT decomposition -/
section DiagramRowSplit

/-- Removing the top `r` rows of a Young diagram `μ`, shifting row indices down by `r`. -/
def dropRows (μ : YoungDiagram) (r : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.rowLens.drop r) (List.sortedGE_iff_pairwise.mpr
    ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist (List.drop_sublist r μ.rowLens)))

@[simp, grind =] theorem rowLen_dropRows (μ : YoungDiagram) (r i : ℕ) :
    (dropRows μ r).rowLen i = μ.rowLen (i + r) := by
  by_cases hi : i < (μ.rowLens.drop r).length
  · simpa [dropRows, List.getElem_drop, Nat.add_comm] using
      YoungDiagram.rowLen_ofRowLens (w := μ.rowLens.drop r) (hw := _) ⟨i, hi⟩
  · have hnot : (i, 0) ∉ dropRows μ r := by
      rw [dropRows, YoungDiagram.mem_ofRowLens]; exact fun h ↦ hi h.1
    have hz : (dropRows μ r).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hlen : μ.colLen 0 ≤ i + r := by
      rw [← YoungDiagram.length_rowLens]; simp only [List.length_drop, not_lt] at hi; omega
    rw [hz, YoungDiagram.rowLen_eq_zero_of_colLen_le hlen]

@[simp, grind =] theorem mem_dropRows {μ : YoungDiagram} {r i j : ℕ} :
    (i, j) ∈ dropRows μ r ↔ (i + r, j) ∈ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_dropRows]

private lemma colLen_dropRows_le (μ : YoungDiagram) (r : ℕ) :
    (dropRows μ r).colLen 0 ≤ μ.colLen 0 - r := by
  rcases Nat.eq_zero_or_pos ((dropRows μ r).colLen 0) with h0 | hpos
  · omega
  · have := YoungDiagram.mem_iff_lt_colLen.mp (mem_dropRows.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.zero_lt_one))); omega

/-- The cells of `μ` partition into the top `r` rows and `dropRows μ r`. -/
theorem card_add_sum_rowLen_dropRows (μ : YoungDiagram) (r : ℕ) :
    (∑ i ∈ Finset.range r, μ.rowLen i) + (dropRows μ r).card = μ.card := by
  let k := max (μ.colLen 0) r
  have hk_bot : (dropRows μ r).colLen 0 ≤ k - r :=
    (colLen_dropRows_le μ r).trans (Nat.sub_le_sub_right (le_max_left _ _) r)
  have hcard_top : μ.card = ∑ i ∈ Finset.range k, μ.rowLen i := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
    exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hnot ↦
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp (Finset.mem_range.not.mp hnot))
  have hcard_bot : (dropRows μ r).card = ∑ i ∈ Finset.range (k - r), μ.rowLen (r + i) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (dropRows μ r) le_rfl,
      Finset.sum_subset (Finset.range_mono hk_bot) fun i _ hnot ↦
        YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp (Finset.mem_range.not.mp hnot))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rowLen_dropRows, Nat.add_comm]
  rw [hcard_top, hcard_bot, ← Finset.sum_range_add, Nat.add_sub_of_le (le_max_right _ _)]

/-- For any partition `μ ≠ (1^n)` of `n` and any `1 ≤ r < n`, dropping `r` rows leaves strictly
fewer than `n - r` cells. -/
theorem card_dropRows_lt_of_ne_ones {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {μ : n.Partition} (hne : μ ≠ TauCeti.Nat.Partition.ones n) :
    (dropRows (YoungDiagram.ofPartition μ) r).card < n - r := by
  set D := YoungDiagram.ofPartition μ
  have htot := card_add_sum_rowLen_dropRows D r; rw [YoungDiagram.card_ofPartition] at htot
  rcases Nat.eq_zero_or_pos (D.rowLen (r - 1)) with hr0 | hrpos
  · have hbot0 : (dropRows D r).card = 0 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen (dropRows D r) le_rfl]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [rowLen_dropRows]; have hle := D.rowLen_anti (r - 1) (i + r) (by omega); omega
    omega
  · have hge1 : ∀ i ∈ Finset.range r, 1 ≤ D.rowLen i := fun i hi ↦ by
      have hle := D.rowLen_anti i (r - 1) (by have := Finset.mem_range.mp hi; omega); omega
    by_contra hnot_lt
    have hsum_eq : ∑ i ∈ Finset.range r, D.rowLen i = r :=
      le_antisymm (by omega) (by simpa using Finset.sum_le_sum hge1)
    have hrow0 : D.rowLen 0 = 1 := by
      have h0_mem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have h0_ge := hge1 0 h0_mem; by_contra hne1
      have h1 := Finset.sum_le_sum (s := (Finset.range r).erase 0) fun i hi ↦
        hge1 i (Finset.mem_of_mem_erase hi)
      rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem, Finset.card_range, smul_eq_mul,
        mul_one] at h1
      rw [← Finset.add_sum_erase _ _ h0_mem] at hsum_eq; omega
    have hall_le1 : ∀ p ∈ μ.parts, p ≤ 1 := fun p hp ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hp)
      have hget0 : D.rowLen 0 = (μ.parts.sort (· ≥ ·)).getD 0 0 :=
        YoungDiagram.rowLen_ofPartition μ 0
      rw [hget0, List.getD_eq_getElem _ _ (by omega)] at hrow0
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · have hle := (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.parts (· ≥ ·)))
          0 k (by omega) hk hkpos; omega
    have hparts_rep : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun p hp ↦ le_antisymm (hall_le1 p hp) (μ.parts_pos hp)⟩
    have hcard_n : μ.parts.card = n := by
      have hs := congrArg Multiset.sum hparts_rep
      rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs.symm
    exact hne (Nat.Partition.ext (by rw [TauCeti.Nat.Partition.ones_parts, hparts_rep, hcard_n]))

private lemma add_one_le_ssyt {μ : YoungDiagram} {P : SemistandardYoungTableau μ}
    (hpos : ∀ c ∈ μ.cells, 1 ≤ P c.1 c.2) {i j : ℕ} (hij : (i, j) ∈ μ) : i + 1 ≤ P i j := by
  induction i with
  | zero => exact hpos (0, j) ((YoungDiagram.mem_cells _).mpr hij)
  | succ i ih => exact Nat.succ_le_of_lt ((ih (μ.up_left_mem (Nat.le_succ i) le_rfl hij)).trans_lt
      (P.col_strict (Nat.lt_succ_self i) hij))

/-- Canonical representation of a valid top-`r` filling of `μ` with entries in `{1, …, r}`,
extended deterministically below row `r` by `i + 1`. -/
def TopRowsSSYT (μ : YoungDiagram) (r : ℕ) : Type :=
  {T : SemistandardYoungTableau μ //
    (∀ c ∈ μ.cells, 1 ≤ T c.1 c.2 ∧ (c.1 < r → T c.1 c.2 ≤ r)) ∧
      ∀ c ∈ μ.cells, r ≤ c.1 → T c.1 c.2 = c.1 + 1}

instance instFiniteTopRowsSSYT (μ : YoungDiagram) (r : ℕ) : Finite (TopRowsSSYT μ r) := by
  let B := max r (μ.colLen 0) + 1; have := TauCeti.finite_boundedSSYT B μ
  refine Finite.of_injective (fun T ↦ (⟨T.1, fun i j hij ↦ ?_⟩ : TauCeti.BoundedSSYT B μ))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hc : (i, j) ∈ μ.cells := (YoungDiagram.mem_cells _).mpr hij
  by_cases hir : i < r
  · have hle : T.1 i j ≤ r := (T.2.1 (i, j) hc).2 hir; dsimp [B]; omega
  · have heq : T.1 i j = i + 1 := T.2.2 (i, j) hc (Nat.not_lt.mp hir)
    have hcol := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hij)
    dsimp [B]; omega

/-- Top-`r` restriction of a semistandard Young tableau `P`, extended by `i + 1` below row `r`. -/
def splitTopSSYT (μ : YoungDiagram) (r : ℕ) (P : SemistandardYoungTableau μ)
    (hTop : ∀ c ∈ μ.cells, c.1 < r → P c.1 c.2 ≤ r) : SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then if i < r then P i j else i + 1 else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]
    by_cases hir : i < r
    · simp [hir, P.row_weak hj h₂]
    · simp [hir]
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
    by_cases hi₂ : i₂ < r
    · simp [hi.trans hi₂, hi₂, P.col_strict hi h₂]
    · by_cases hi₁ : i₁ < r
      · have hle : P i₁ j ≤ r := hTop (i₁, j) ((YoungDiagram.mem_cells _).mpr h₁) hi₁
        simp [hi₁, hi₂]; omega
      · simp [hi₁, hi₂]; omega
  zeros' hnot := ite_eq_right hnot

/-- Bottom rows `≥ r` of a semistandard Young tableau `P` on `dropRows μ r`. -/
def splitBotSSYT (μ : YoungDiagram) (r : ℕ) (P : SemistandardYoungTableau μ) :
    SemistandardYoungTableau (dropRows μ r) where
  entry i j := if (i + r, j) ∈ μ then P (i + r) j else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    have h₂' : (i + r, j₂) ∈ μ := mem_dropRows.mp h₂
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂'), ite_eq_left h₂']; exact P.row_weak hj h₂'
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₂' : (i₂ + r, j) ∈ μ := mem_dropRows.mp h₂
    rw [ite_eq_left (μ.up_left_mem (Nat.add_le_add_right hi.le r) le_rfl h₂'), ite_eq_left h₂']
    exact P.col_strict (Nat.add_lt_add_right hi r) h₂'
  zeros' hnot := ite_eq_right fun h ↦ hnot (mem_dropRows.mpr h)

/-- Glue a top-`r` filling and a shifted tableau on `dropRows μ r` back into shape `μ`. -/
def mergeSplitSSYT (μ : YoungDiagram) (r : ℕ) (P' : TopRowsSSYT μ r)
    (P'' : SemistandardYoungTableau (dropRows μ r))
    (hBot : ∀ c ∈ (dropRows μ r).cells, r < P'' c.1 c.2) : SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then if i < r then P'.1 i j else P'' (i - r) j else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]; by_cases hir : i < r
    · simp [hir, P'.1.row_weak hj h₂]
    · have h₂' : (i - r, j₂) ∈ dropRows μ r := by
        rw [mem_dropRows, Nat.sub_add_cancel (Nat.not_lt.mp hir)]; exact h₂
      simp [hir, P''.row_weak hj h₂']
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
    by_cases hi₂ : i₂ < r
    · simp [hi.trans hi₂, hi₂, P'.1.col_strict hi h₂]
    · have h₂' : (i₂ - r, j) ∈ dropRows μ r := by
        rw [mem_dropRows, Nat.sub_add_cancel (Nat.not_lt.mp hi₂)]; exact h₂
      by_cases hi₁ : i₁ < r
      · have hle : P'.1 i₁ j ≤ r := (P'.2.1 (i₁, j) ((YoungDiagram.mem_cells _).mpr h₁)).2 hi₁
        have hgt : r < P'' (i₂ - r) j := hBot (i₂ - r, j) ((YoungDiagram.mem_cells _).mpr h₂')
        simp [hi₁, hi₂]; omega
      · simp [hi₁, hi₂, P''.col_strict (by omega : i₁ - r < i₂ - r) h₂']
  zeros' hnot := ite_eq_right hnot

/-- The top `r` rows of `splitTopSSYT μ r P hTop` agree with those of `P`. -/
theorem toRows_take_splitTopSSYT (μ : YoungDiagram) (r : ℕ) (P : SemistandardYoungTableau μ)
    (hTop : ∀ c ∈ μ.cells, c.1 < r → P c.1 c.2 ≤ r) :
    (splitTopSSYT μ r P hTop).toRows.take r = P.toRows.take r := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_take, SemistandardYoungTableau.getElem_toRows, List.ofFn_inj]; funext j
  change (if (i, j.1) ∈ μ then if i < r then P i j.1 else i + 1 else 0) = P i j.1
  rw [ite_eq_left (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt),
    ite_eq_left (lt_min_iff.mp (by simpa using hi₁)).1]

/-- The top `r` rows of `mergeSplitSSYT μ r P' P'' hBot` agree with those of `P'`. -/
theorem toRows_take_mergeSplitSSYT (μ : YoungDiagram) (r : ℕ) (P' : TopRowsSSYT μ r)
    (P'' : SemistandardYoungTableau (dropRows μ r))
    (hBot : ∀ c ∈ (dropRows μ r).cells, r < P'' c.1 c.2) :
    (mergeSplitSSYT μ r P' P'' hBot).toRows.take r = P'.1.toRows.take r := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_take, SemistandardYoungTableau.getElem_toRows, List.ofFn_inj]; funext j
  change (if (i, j.1) ∈ μ then if i < r then P'.1 i j.1 else P'' (i - r) j.1 else 0) = P'.1 i j.1
  rw [ite_eq_left (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt),
    ite_eq_left (lt_min_iff.mp (by simpa using hi₁)).1]

/-- Splitting a semistandard Young tableau of shape `μ` with entries in `{1, …, m}` whose top `r`
rows have entries `≤ r` (and satisfy a top-`r`-row predicate `Ψ`) into a top-`r` filling and a
shifted semistandard Young tableau on `dropRows μ r` with entries in `{r + 1, …, m}`. -/
def ssytSplitEquiv (μ : YoungDiagram) {r m : ℕ} (hrm : r ≤ m) (Ψ : List (List ℕ) → Prop) :
    {P : SemistandardYoungTableau μ //
      (∀ c ∈ μ.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
      (∀ c ∈ μ.cells, c.1 < r → P c.1 c.2 ≤ r) ∧ Ψ (P.toRows.take r)} ≃
      {P' : TopRowsSSYT μ r // Ψ (P'.1.toRows.take r)} ×
        {P'' : SemistandardYoungTableau (dropRows μ r) //
          ∀ c ∈ (dropRows μ r).cells, r < P'' c.1 c.2 ∧ P'' c.1 c.2 ≤ m} where
  toFun P :=
    ⟨⟨⟨splitTopSSYT μ r P.1 P.2.2.1, ⟨fun c hc ↦ by
          change 1 ≤ (if (c.1, c.2) ∈ μ then if c.1 < r then P.1 c.1 c.2 else c.1 + 1 else 0) ∧
            (c.1 < r → (if (c.1, c.2) ∈ μ then if c.1 < r then P.1 c.1 c.2 else c.1 + 1 else 0) ≤ r)
          rw [ite_eq_left ((YoungDiagram.mem_cells _).mp hc)]
          by_cases hcr : c.1 < r <;> simp [hcr, (P.2.1 c hc).1, P.2.2.1 c hc],
        fun c hc hcr ↦ by
          change (if (c.1, c.2) ∈ μ then if c.1 < r then P.1 c.1 c.2 else c.1 + 1 else 0) = c.1 + 1
          rw [ite_eq_left ((YoungDiagram.mem_cells _).mp hc), ite_eq_right (Nat.not_lt.mpr hcr)]⟩⟩,
      (toRows_take_splitTopSSYT μ r P.1 P.2.2.1) ▸ P.2.2.2⟩,
      ⟨splitBotSSYT μ r P.1, fun c hc ↦ by
        have hc' : (c.1 + r, c.2) ∈ μ := mem_dropRows.mp ((YoungDiagram.mem_cells _).mp hc)
        change r < (if (c.1 + r, c.2) ∈ μ then P.1 (c.1 + r) c.2 else 0) ∧
          (if (c.1 + r, c.2) ∈ μ then P.1 (c.1 + r) c.2 else 0) ≤ m
        rw [ite_eq_left hc']; have hlo := add_one_le_ssyt (fun d hd ↦ (P.2.1 d hd).1) hc'
        have hhi : P.1 (c.1 + r) c.2 ≤ m :=
          (P.2.1 (c.1 + r, c.2) ((YoungDiagram.mem_cells _).mpr hc')).2; omega⟩⟩
  invFun pair :=
    ⟨mergeSplitSSYT μ r pair.1.1 pair.2.1 (fun c hc ↦ (pair.2.2 c hc).1), ⟨fun c hc ↦ by
        have hc' : c ∈ μ := (YoungDiagram.mem_cells _).mp hc
        change 1 ≤ (if (c.1, c.2) ∈ μ then if c.1 < r then pair.1.1.1 c.1 c.2
            else pair.2.1 (c.1 - r) c.2 else 0) ∧
          (if (c.1, c.2) ∈ μ then if c.1 < r then pair.1.1.1 c.1 c.2
            else pair.2.1 (c.1 - r) c.2 else 0) ≤ m
        rw [ite_eq_left hc']; by_cases hcr : c.1 < r
        · have h1 : 1 ≤ pair.1.1.1 c.1 c.2 := (pair.1.1.2.1 c hc).1
          have h2 : pair.1.1.1 c.1 c.2 ≤ r := (pair.1.1.2.1 c hc).2 hcr
          rw [ite_eq_left hcr]; omega
        · have hc'' : (c.1 - r, c.2) ∈ dropRows μ r := by
            rw [mem_dropRows, Nat.sub_add_cancel (Nat.not_lt.mp hcr)]; exact hc'
          have hb := pair.2.2 (c.1 - r, c.2) ((YoungDiagram.mem_cells _).mpr hc'')
          dsimp only at hb; rw [ite_eq_right hcr]; omega,
      fun c hc hcr ↦ by
        change (if (c.1, c.2) ∈ μ then if c.1 < r then pair.1.1.1 c.1 c.2
          else pair.2.1 (c.1 - r) c.2 else 0) ≤ r
        rw [ite_eq_left ((YoungDiagram.mem_cells _).mp hc), ite_eq_left hcr]
        exact (pair.1.1.2.1 c hc).2 hcr,
      (toRows_take_mergeSplitSSYT μ r pair.1.1 pair.2.1 (fun c hc ↦ (pair.2.2 c hc).1)) ▸
        pair.1.2⟩⟩
  left_inv P := Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
    change (if (i, j) ∈ μ then
      if i < r then (if (i, j) ∈ μ then if i < r then P.1 i j else i + 1 else 0)
      else (if (i - r + r, j) ∈ μ then P.1 (i - r + r) j else 0) else 0) = P.1 i j
    by_cases hij : (i, j) ∈ μ
    · by_cases hir : i < r
      · simp [hij, hir]
      · simp [hij, hir, Nat.sub_add_cancel (Nat.not_lt.mp hir)]
    · rw [ite_eq_right hij]; exact (P.1.zeros hij).symm)
  right_inv pair := Prod.ext
    (Subtype.ext (Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
      change (if (i, j) ∈ μ then
        if i < r then
          (if (i, j) ∈ μ then if i < r then pair.1.1.1 i j else pair.2.1 (i - r) j else 0)
        else i + 1 else 0) = pair.1.1.1 i j
      by_cases hij : (i, j) ∈ μ
      · by_cases hir : i < r
        · simp [hij, hir]
        · rw [ite_eq_left hij, ite_eq_right hir]
          exact (pair.1.1.2.2 (i, j) ((YoungDiagram.mem_cells _).mpr hij) (Nat.not_lt.mp hir)).symm
      · rw [ite_eq_right hij]; exact (pair.1.1.1.zeros hij).symm)))
    (Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
      change (if (i + r, j) ∈ μ then
        (if (i + r, j) ∈ μ then if i + r < r then pair.1.1.1 (i + r) j
          else pair.2.1 (i + r - r) j else 0) else 0) = pair.2.1 i j
      by_cases hij : (i + r, j) ∈ μ
      · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_right (by omega : ¬i + r < r),
          Nat.add_sub_cancel]
      · rw [ite_eq_right hij]; exact (pair.2.1.zeros (mem_dropRows.not.mpr hij)).symm))

/-- For the single-column partition `(1^n)` (`r ≤ n`), there is a unique valid top-`r` filling
(namely `1, 2, …, r` down the first `r` rows), so `Nat.card` equals `1` whenever `Ψ` holds on
that filling. -/
theorem card_topRowsSSYT_ofPartition_ones {n r : ℕ} (hrn : r ≤ n)
    {Ψ : List (List ℕ) → Prop} (hΨ : Ψ (List.ofFn fun i : Fin r ↦ [i.1 + 1])) :
    Nat.card {P' : TopRowsSSYT (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) r //
      Ψ (P'.1.toRows.take r)} = 1 := by
  let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)
  have hcol : μ.colLen 0 = n := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have hmem_iff : ∀ i j : ℕ, (i, j) ∈ μ ↔ i < n ∧ j = 0 := fun i j ↦ by
    rw [YoungDiagram.mem_iff_of_rowLen_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one n 0),
      hcol]
  have hrowLen : ∀ i < n, μ.rowLen i = 1 := fun i hi ↦ by
    have hpos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp ((hmem_iff i 0).mpr ⟨hi, rfl⟩)
    have hle : μ.rowLen i ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one n i; omega
  let T₀ : SemistandardYoungTableau μ :=
    { entry := fun i j ↦ if i < n ∧ j = 0 then i + 1 else 0
      row_weak' := fun {i j₁ j₂} hj h₂ ↦ by have := (hmem_iff i j₂).mp h₂; omega
      col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
        have h2 := (hmem_iff i₂ j).mp h₂
        rw [ite_eq_left (show i₁ < n ∧ j = 0 from ⟨hi.trans h2.1, h2.2⟩), ite_eq_left h2]
        exact Nat.add_lt_add_right hi 1
      zeros' := fun hnot ↦ ite_eq_right fun h ↦ hnot ((hmem_iff _ _).mpr h) }
  have hT₀_app (i j : ℕ) : T₀ i j = if i < n ∧ j = 0 then i + 1 else 0 := rfl
  have hT₀_take : T₀.toRows.take r = List.ofFn fun i : Fin r ↦ [i.1 + 1] := by
    refine List.ext_getElem (by simp [hcol, Nat.min_eq_left hrn]) fun i hi₁ _ ↦ ?_
    have hir : i < r := by simpa [hcol, Nat.min_eq_left hrn] using hi₁
    simp only [List.getElem_take, SemistandardYoungTableau.getElem_toRows, List.getElem_ofFn,
      hrowLen i (hir.trans_le hrn)]
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    obtain rfl : j = 0 := by simp at hj₁; omega
    simp [hT₀_app, hir.trans_le hrn]
  let P₀ : {P' : TopRowsSSYT μ r // Ψ (P'.1.toRows.take r)} :=
    ⟨⟨T₀, ⟨fun c hc ↦ by
        rw [hT₀_app, ite_eq_left ((hmem_iff c.1 c.2).mp ((YoungDiagram.mem_cells _).mp hc))]; omega,
      fun c hc _ ↦ by
        rw [hT₀_app, ite_eq_left ((hmem_iff c.1 c.2).mp ((YoungDiagram.mem_cells _).mp hc))]⟩⟩,
      hT₀_take ▸ hΨ⟩
  refine @Nat.card_unique _ ⟨P₀⟩ ⟨fun P Q ↦ ?_⟩
  suffices huniq : ∀ R : TopRowsSSYT μ r, R.1 = T₀ from
    Subtype.ext (Subtype.ext ((huniq P.1).trans (huniq Q.1).symm))
  intro R; refine SemistandardYoungTableau.ext fun i j ↦ ?_
  by_cases hij : (i, j) ∈ μ
  · obtain ⟨hin, rfl⟩ := (hmem_iff i j).mp hij; rw [hT₀_app, ite_eq_left ⟨hin, rfl⟩]
    by_cases hir : i < r
    · have hle_step : ∀ d (hid : i + d < r), R.1 i 0 + d ≤ R.1 (i + d) 0 := fun d ↦ by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hid; have := ih (by omega)
          have := R.1.col_strict (by omega : i + d < i + d + 1)
            ((hmem_iff (i + d + 1) 0).mpr ⟨hid.trans_le hrn, rfl⟩)
          change R.1 i 0 + (d + 1) ≤ R.1 (i + d + 1) 0; omega
      have htop := hle_step (r - 1 - i) (by omega)
      rw [show i + (r - 1 - i) = r - 1 by omega] at htop
      have hr_le : R.1 (r - 1) 0 ≤ r := (R.2.1 (r - 1, 0) ((YoungDiagram.mem_cells _).mpr
        ((hmem_iff (r - 1) 0).mpr ⟨by omega, rfl⟩))).2 (by omega)
      have hge := add_one_le_ssyt (fun c hc ↦ (R.2.1 c hc).1) hij; omega
    · exact R.2.2 (i, 0) ((YoungDiagram.mem_cells _).mpr hij) (Nat.not_lt.mp hir)
  · rw [R.1.zeros hij, T₀.zeros hij]

end DiagramRowSplit

/-! ### 2. General polynomiality theorem and boundary at `n = r` -/

section GeneralPolynomiality

private lemma getD_map_val (T : List (List ℕ+)) (i : ℕ) :
    (T.map (List.map PNat.val)).getD i [] = (T.getD i []).map PNat.val := by
  cases h : T[i]? <;> simp [List.getD_eq_getElem?_getD, h]
private noncomputable def topRowsCount (μ : YoungDiagram) (r : ℕ) (Ψ : List (List ℕ) → Prop) : ℕ :=
  Nat.card {P' : TopRowsSSYT μ r // Ψ (P'.1.toRows.take r)}
private noncomputable def shiftedSSYTCount (μ : YoungDiagram) (r m : ℕ) : ℕ :=
  Nat.card {P'' : SemistandardYoungTableau (dropRows μ r) //
    ∀ c ∈ (dropRows μ r).cells, r < P'' c.1 c.2 ∧ P'' c.1 c.2 ≤ m}
private lemma natDegree_X_sub_C (a : ℚ) : (Polynomial.X - Polynomial.C a).natDegree = 1 := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_X_add_C]
private lemma leadingCoeff_X_sub_C (a : ℚ) : (Polynomial.X - Polynomial.C a).leadingCoeff = 1 := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.leadingCoeff_X_add_C]
private lemma exists_poly_choose_sub (r k : ℕ) :
    ∃ q : Polynomial ℚ, q.natDegree = k ∧ q.leadingCoeff = ((Nat.factorial k : ℚ))⁻¹ ∧
      ∀ m : ℕ, r + k ≤ m → (((m - r).choose k : ℕ) : ℚ) = q.eval (m : ℚ) := by
  let q : Polynomial ℚ := Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
    (descPochhammer ℚ k).comp (Polynomial.X - Polynomial.C (r : ℚ))
  refine ⟨q, ?_, ?_, fun m hm ↦ ?_⟩ <;> dsimp only [q]
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))),
      Polynomial.natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp ((natDegree_X_sub_C _).symm ▸ one_ne_zero),
      (monic_descPochhammer ℚ k).leadingCoeff, leadingCoeff_X_sub_C, one_pow, mul_one, mul_one]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_sub (by omega : r ≤ m),
      Nat.cast_choose_eq_descPochhammer_div ℚ (m - r) k, div_eq_inv_mul]

private lemma exists_poly_shifted_ssyt_top (μ : YoungDiagram) (r cTop : ℕ) (hcTop : 0 < cTop) :
    ∃ q : Polynomial ℚ, q.natDegree = (dropRows μ r).card ∧ 0 < q.leadingCoeff ∧
      ∀ m : ℕ, r + 1 ≤ m → ((cTop * shiftedSSYTCount μ r m : ℕ) : ℚ) = q.eval (m : ℚ) := by
  let μ'' := dropRows μ r
  let P₀ : Polynomial ℚ := Order.pPartitionPoly (OrderDual ↥μ''.cells)
    (YoungDiagram.rowRightToLeftLabeling μ'')
  let q : Polynomial ℚ :=
    Polynomial.C (cTop : ℚ) * P₀.comp (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : ℚ))
  refine ⟨q, ?_, ?_, fun m hm ↦ ?_⟩ <;> dsimp only [q, P₀, shiftedSSYTCount]
  · rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hcTop.ne'), Polynomial.natDegree_comp,
      Order.natDegree_pPartitionPoly, natDegree_X_sub_C, mul_one]
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp ((natDegree_X_sub_C _).symm ▸ one_ne_zero),
      leadingCoeff_X_sub_C, one_pow, mul_one]
    exact mul_pos (Nat.cast_pos.mpr hcTop) (Order.leadingCoeff_pPartitionPoly_pos _ _)
  · rw [Nat.cast_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_sub hm,
      show m - (r + 1) = m - r - 1 by omega,
      ← YoungDiagram.card_boundedSSYT_eq_pPartitionPoly μ'' (by omega),
      Nat.card_congr (YoungDiagram.shiftedSSYTEquivBoundedSSYT μ'' r m)]

private lemma centralizerCount_eq_sum_top_bot (u : List ℕ+) (r : ℕ+) {n m : ℕ} (_hrm : (r : ℕ) ≤ m)
    (Ψ : List (List ℕ) → Prop)
    (hiff : ∀ w : List ℕ+, w ∈ centralizer u ↔
      (∀ i < (r : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ r) ∧
        Ψ (((insertionTableau w).map (List.map PNat.val)).take (r : ℕ))) :
    centralizerCount n m u = ∑ μ : n.Partition,
      (topRowsCount (YoungDiagram.ofPartition μ) (r : ℕ) Ψ *
        standardCount (YoungDiagram.ofPartition μ)) *
      shiftedSSYTCount (YoungDiagram.ofPartition μ) (r : ℕ) m := by
  let Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop :=
    fun μ P ↦ (∀ c ∈ (YoungDiagram.ofPartition μ).cells, c.1 < (r : ℕ) → P c.1 c.2 ≤ (r : ℕ)) ∧
      Ψ (P.toRows.take (r : ℕ))
  rw [centralizerCount_eq_sum_partition_of_rows_iff n m u Φ]
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcard :=
      Nat.card_congr (ssytSplitEquiv (YoungDiagram.ofPartition μ) (r := (r : ℕ)) (m := m) _hrm Ψ)
    rw [Nat.card_prod] at hcard
    have hassoc : Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ Φ μ P} =
      Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, c.1 < (r : ℕ) → P c.1 c.2 ≤ (r : ℕ)) ∧
        Ψ (P.toRows.take (r : ℕ))} :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
        fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp only [topRowsCount, shiftedSSYTCount]; rw [hassoc, hcard, mul_right_comm]
  · intro w _ _ μ P hP; rw [hiff w, ← hP]
    refine and_congr ⟨fun hrow c hc hcr ↦ ?_, fun hcell i hi x hx ↦ ?_⟩ Iff.rfl
    · have hmem_row : P c.1 c.2 ∈ P.toRows.getD c.1 [] := by
        rw [P.getD_toRows]; exact List.mem_ofFn.mpr
          ⟨⟨c.2, YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hc)⟩, rfl⟩
      rw [hP, getD_map_val] at hmem_row; obtain ⟨x, hx, hval⟩ := List.mem_map.mp hmem_row
      rw [← hval, PNat.coe_le_coe]; exact hrow c.1 hcr x hx
    · have hx' : (x : ℕ) ∈ P.toRows.getD i [] := by
        rw [hP, getD_map_val]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      rw [P.getD_toRows] at hx'; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx'; rw [← PNat.coe_le_coe]
      exact hj ▸ hcell (i, j.1) ((YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)) hi

private lemma exists_poly_ones_term {n r : ℕ} (hrn : r < n) {Ψ : List (List ℕ) → Prop}
    (hones : Ψ (List.ofFn fun i : Fin r ↦ [i.1 + 1])) :
    ∃ q₁ : Polynomial ℚ, q₁.natDegree = n - r ∧ q₁.leadingCoeff = ((Nat.factorial (n - r) : ℚ))⁻¹ ∧
      ∀ m : ℕ, n ≤ m →
        (((topRowsCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) r Ψ *
          standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n))) *
          shiftedSSYTCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) r m : ℕ) : ℚ) =
          q₁.eval (m : ℚ) := by
  obtain ⟨q₁, hdeg₁, hlc₁, heval₁⟩ := exists_poly_choose_sub r (n - r); refine ⟨q₁, hdeg₁, hlc₁, ?_⟩
  intro m hm
  have hdiag_eq : dropRows (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) r =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - r)) := by
    have hsort_rep (k : ℕ) :
        ((TauCeti.Nat.Partition.ones k).parts.sort (· ≥ ·)) = List.replicate k 1 := by
      rw [TauCeti.Nat.Partition.ones_parts]
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
        (Multiset.pairwise_sort _ _) (List.pairwise_replicate.mpr (Or.inr le_rfl))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_dropRows,
      YoungDiagram.rowLen_ofPartition, hsort_rep, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    by_cases hi : i + r < n
    · rw [ite_eq_left hi, ite_eq_left (by omega : i < n - r)]
    · rw [ite_eq_right hi, ite_eq_right (by omega : ¬i < n - r)]
  have hbot : shiftedSSYTCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) r m =
      (m - r).choose (n - r) := by
    dsimp only [shiftedSSYTCount]
    rw [Nat.card_congr (YoungDiagram.shiftedSSYTEquivBoundedSSYT _ r m), hdiag_eq,
      show m - r = (m - r - 1) + 1 by omega, YoungDiagram.card_boundedSSYT_ofPartition_ones]
  dsimp only [topRowsCount]; rw [card_topRowsSSYT_ofPartition_ones hrn.le hones,
    TauCeti.standardCount_eq_one_of_rowLen_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one n 0),
    hbot, one_mul, one_mul]; exact heval₁ m (by omega)

/-- **Generalized Theorem**: if for a word `u : List ℕ+`, positive integer `r : ℕ+`
with `(r : ℕ) < n`, and top-`r`-row predicate `Ψ`, membership `w ∈ centralizer u` is equivalent to
the first `r` rows of `insertionTableau w` having entries `≤ r` and satisfying `Ψ`, and `Ψ` holds
on the canonical single-column prefix `[1, 2, …, r]`, then for all `m ≥ n`, `centralizerCount n m u`
equals a rational polynomial of degree `n - r` with leading coefficient `1 / (n - r)!`. -/
theorem exists_poly_centralizerCount_of_topRows_pred (u : List ℕ+) (r : ℕ+) {n : ℕ}
    (hrn : (r : ℕ) < n) (Ψ : List (List ℕ) → Prop)
    (hiff : ∀ w : List ℕ+, w ∈ centralizer u ↔
      (∀ i < (r : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ r) ∧
        Ψ (((insertionTableau w).map (List.map PNat.val)).take (r : ℕ)))
    (hones : Ψ (List.ofFn fun i : Fin (r : ℕ) ↦ [i.1 + 1])) :
    ∃ p : Polynomial ℚ,
      p.natDegree = n - (r : ℕ) ∧ p.leadingCoeff = ((Nat.factorial (n - (r : ℕ)) : ℚ))⁻¹ ∧
        ∀ m : ℕ, n ≤ m → (centralizerCount n m u : ℚ) = p.eval (m : ℚ) := by
  obtain ⟨q₁, hq₁_deg, hq₁_lc, hq₁_eval⟩ := exists_poly_ones_term hrn hones
  generalize hμ₁ : TauCeti.Nat.Partition.ones n = μ₁; rw [hμ₁] at hq₁_eval
  have hother : ∀ μ ∈ (Finset.univ.erase μ₁ : Finset n.Partition),
      ∃ q : Polynomial ℚ, q.natDegree < n - (r : ℕ) ∧ ∀ m : ℕ, n ≤ m →
        (((topRowsCount (YoungDiagram.ofPartition μ) (r : ℕ) Ψ *
          standardCount (YoungDiagram.ofPartition μ)) *
          shiftedSSYTCount (YoungDiagram.ofPartition μ) (r : ℕ) m : ℕ) : ℚ) = q.eval (m : ℚ) := by
    intro μ hμ; have hne : μ ≠ μ₁ := (Finset.mem_erase.mp hμ).1
    let cTop := topRowsCount (YoungDiagram.ofPartition μ) (r : ℕ) Ψ *
      standardCount (YoungDiagram.ofPartition μ)
    rcases Nat.eq_zero_or_pos cTop with hc0 | hcpos
    · refine ⟨0, ?_, fun m _ ↦ by simp [cTop, hc0]⟩; simp; omega
    · obtain ⟨q, hdeg, _, heval⟩ :=
        exists_poly_shifted_ssyt_top (YoungDiagram.ofPartition μ) (r : ℕ) cTop hcpos
      refine ⟨q, ?_, fun m hm ↦ heval m (by omega)⟩
      rw [hdeg]; exact card_dropRows_lt_of_ne_ones r.pos hrn (hμ₁ ▸ hne)
  choose qOther hqOther_deg hqOther_eval using hother
  let qRest : Polynomial ℚ :=
    ∑ μ ∈ (Finset.univ.erase μ₁ : Finset n.Partition).attach, qOther μ.1 μ.2
  have hqRest_deg : qRest.natDegree < n - (r : ℕ) := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]; exact ⟨by omega, fun μ _ ↦ hqOther_deg μ.1 μ.2⟩
  have hlt_deg : qRest.natDegree < q₁.natDegree := by omega
  have hdeg_add : (q₁ + qRest).natDegree = q₁.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg
  refine ⟨q₁ + qRest, hdeg_add.trans hq₁_deg, ?_, fun m hm ↦ ?_⟩
  · rw [Polynomial.leadingCoeff, hdeg_add, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg, add_zero]; exact hq₁_lc
  · rw [centralizerCount_eq_sum_top_bot u r (by omega) Ψ hiff, Nat.cast_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ μ₁), Polynomial.eval_add, hq₁_eval m hm]
    congr 1; dsimp only [qRest]; rw [Polynomial.eval_finsetSum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun μ _ ↦ hqOther_eval μ.1 μ.2 m hm

/-- **Theorem**: if for a word `u : List ℕ+` and positive integer `r : ℕ+` with
`(r : ℕ) < n`, a word `w` commutes with `u` if and only if every entry in the first `r` rows of
`insertionTableau w` is at most `r`, then for all `m ≥ n`, `centralizerCount n m u` agrees with a
rational polynomial of degree `n - r` and leading coefficient `1 / (n - r)!`. -/
theorem exists_poly_centralizerCount_of_gt (u : List ℕ+) (r : ℕ+) {n : ℕ} (hrn : (r : ℕ) < n)
    (hiff : ∀ w : List ℕ+, w ∈ centralizer u ↔
      ∀ i < (r : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ r) :
    ∃ p : Polynomial ℚ,
      p.natDegree = n - (r : ℕ) ∧ p.leadingCoeff = ((Nat.factorial (n - (r : ℕ)) : ℚ))⁻¹ ∧
        ∀ m : ℕ, n ≤ m → (centralizerCount n m u : ℚ) = p.eval (m : ℚ) :=
  exists_poly_centralizerCount_of_topRows_pred u r hrn (fun _ ↦ True)
    (fun w ↦ (hiff w).trans ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩) trivial

/-- **Boundary behavior of Theorem at `n = r`**: when `n = (r : ℕ)`,
`centralizerCount (r : ℕ) m u` is constant for all `m ≥ (r : ℕ)` and at least `1`. -/
theorem exists_poly_centralizerCount_eq_rank (u : List ℕ+) (r : ℕ+)
    (hiff : ∀ w : List ℕ+, w ∈ centralizer u ↔
      ∀ i < (r : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ r) :
    1 ≤ centralizerCount (r : ℕ) (r : ℕ) u ∧
      ∀ m : ℕ, (r : ℕ) ≤ m → centralizerCount (r : ℕ) m u = centralizerCount (r : ℕ) (r : ℕ) u := by
  have hw₀ : descSeq r (r : ℕ) ∈ centralizer u :=
    (hiff (descSeq r (r : ℕ))).mpr
      ((mem_centralizer_descSeq_iff r (descSeq r (r : ℕ))).mp (self_mem_centralizer _))
  have hw₀_le : ∀ x ∈ descSeq r (r : ℕ), (x : ℕ) ≤ (r : ℕ) := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj; rw [PNat.toPNat'_coe (by omega)]; omega
  have hpos : 1 ≤ centralizerCount (r : ℕ) (r : ℕ) u :=
    have := finite_centralizer_length_le (r : ℕ) (r : ℕ) u
    Nat.card_pos_iff.mpr ⟨⟨descSeq r (r : ℕ), hw₀, length_descSeq r (r : ℕ), hw₀_le⟩, inferInstance⟩
  refine ⟨hpos, fun m hm ↦ ?_⟩; rw [centralizerCount_def, centralizerCount_def]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨w.1, w.2.1, w.2.2.1, fun x hx ↦ ?_⟩
      invFun := fun w ↦ ⟨w.1, w.2.1, w.2.2.1, fun x hx ↦ (w.2.2.2 x hx).trans hm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  obtain ⟨row, hrow, hxr⟩ :=
    List.mem_flatten.mp ((flatten_insertionTableau_perm w.1).mem_iff.mpr hx)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow; have hT := isTableauRows_insertionTableau w.1
  have hir : i < (r : ℕ) := by
    by_contra hge
    have h1 : ∀ L : List (List ℕ+), [] ∉ L → L.length ≤ L.flatten.length := fun L ↦ by
      induction L with
      | nil => intro _; simp
      | cons a L ih =>
        intro hnil; have := List.length_pos_iff.mpr fun h ↦ hnil (h ▸ List.mem_cons_self)
        have := ih fun h ↦ hnil (List.mem_cons_of_mem _ h)
        simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
    have := (List.take_sublist (i + 1) (insertionTableau w.1)).flatten.length_le
    have := h1 ((insertionTableau w.1).take (i + 1)) fun h ↦ hT.nil_notMem (List.mem_of_mem_take h)
    have := List.length_take_of_le (i := i + 1) (l := insertionTableau w.1) (by omega)
    have := (flatten_insertionTableau_perm w.1).length_eq.trans w.2.2.1; omega
  rw [PNat.coe_le_coe]
  exact (hiff w.1).mp w.2.1 i hir x (by rw [List.getD_eq_getElem _ _ hi]; exact hxr)

/-- Polynomial-statement form of `exists_poly_centralizerCount_eq_rank` at `n = r`: for `m ≥ r`,
`centralizerCount r m u` agrees with a constant polynomial of degree `0 = r - r`. -/
theorem exists_poly_centralizerCount_eq_rank_poly (u : List ℕ+) (r : ℕ+)
    (hiff : ∀ w : List ℕ+, w ∈ centralizer u ↔
      ∀ i < (r : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ r) :
    ∃ p : Polynomial ℚ, p.natDegree = (r : ℕ) - (r : ℕ) ∧ 1 ≤ p.leadingCoeff ∧
      ∀ m : ℕ, (r : ℕ) ≤ m → (centralizerCount (r : ℕ) m u : ℚ) = p.eval (m : ℚ) := by
  obtain ⟨hpos, hconst⟩ := exists_poly_centralizerCount_eq_rank u r hiff
  refine ⟨Polynomial.C (centralizerCount (r : ℕ) (r : ℕ) u : ℚ), by simp, ?_, fun m hm ↦ ?_⟩
  · rw [Polynomial.leadingCoeff_C]; exact_mod_cast hpos
  · rw [Polynomial.eval_C, hconst m hm]

/-- **Boundary counterexample at `n = r = 2`**: for `u = descSeq (2 : ℕ+) 2 = [2, 1]` and `n = 2`,
`centralizerCount 2 m [2, 1] = 4` for all `m ≥ 2` (since all `4` two-letter words over `{1, 2}`
commute with `[2, 1]`), demonstrating why Theorem `\label{poly}` requires `n > r` rather than
`n ≥ r` for the leading coefficient `1 / (n - r)!` (`4 ≠ 1 / 0! = 1`). -/
theorem centralizerCount_two_descSeq_two_eq_four (m : ℕ) (hm : 2 ≤ m) :
    centralizerCount 2 m (descSeq (2 : ℕ+) 2) = 4 := by
  have hconst := (exists_poly_centralizerCount_eq_rank (descSeq (2 : ℕ+) 2) (2 : ℕ+)
    (mem_centralizer_descSeq_iff (2 : ℕ+))).2 m hm
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl] at hconst; rw [hconst, centralizerCount_def]
  have hequiv : {w : List ℕ+ // w ∈ centralizer (descSeq (2 : ℕ+) 2) ∧ w.length = 2 ∧
      ∀ x ∈ w, (x : ℕ) ≤ 2} ≃ (Fin 2 → Fin 2) :=
    { toFun := fun w i ↦ ⟨(w.1[i.1]'(w.2.2.1.symm ▸ i.2) : ℕ) - 1, by
        have hi : i.1 < w.1.length := w.2.2.1.symm ▸ i.2
        have := w.2.2.2 _ (List.getElem_mem hi); have := (w.1[i.1]'hi).pos; omega⟩
      invFun := fun f ↦
        let w : List ℕ+ := [Nat.toPNat ((f 0 : ℕ) + 1) (Nat.succ_pos _),
          Nat.toPNat ((f 1 : ℕ) + 1) (Nat.succ_pos _)]
        have hw_le : ∀ x ∈ w, (x : ℕ) ≤ 2 := fun x hx ↦ by
          simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp [Nat.toPNat] <;> omega
        have hw_mem : w ∈ centralizer (descSeq (2 : ℕ+) 2) := by
          rw [show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl, mem_centralizer_descSeq_iff]; intro i _ x hx
          have hx_flat : x ∈ (insertionTableau w).flatten :=
            List.mem_flatten.mpr ⟨(insertionTableau w).getD i [], by
              by_cases hlen : i < (insertionTableau w).length
              · rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
              · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlen)] at hx; simp at hx, hx⟩
          rw [← PNat.coe_le_coe]
          exact hw_le x ((flatten_insertionTableau_perm w).mem_iff.mp hx_flat)
        ⟨w, hw_mem, rfl, hw_le⟩
      left_inv := fun w ↦ Subtype.ext <| by
        rcases w with ⟨_ | ⟨a, _ | ⟨b, _ | c⟩⟩, _, hlen, hle⟩ <;> simp at hlen
        have := a.pos; have := hle a List.mem_cons_self
        have := b.pos; have := hle b (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Nat.toPNat]
        exact List.cons_eq_cons.mpr ⟨PNat.eq (by simp; omega),
          List.cons_eq_cons.mpr ⟨PNat.eq (by simp; omega), rfl⟩⟩
      right_inv := fun f ↦ by ext i; fin_cases i <;> dsimp <;> simp [Nat.toPNat] }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]; decide

end GeneralPolynomiality

/-! ### 3. Polynomiality corollaries for `u = 1`, `u = 12`, and `u = k(k-1)⋯1` -/

section PolynomialityCorollaries

private lemma mem_centralizer_one_iff_row_lt_one (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔
      ∀ i < ((1 : ℕ+) : ℕ), ∀ x ∈ (insertionTableau w).getD i [], x ≤ (1 : ℕ+) :=
  (mem_centralizer_one_iff_row_zero w).trans
    ⟨fun h i hi x hx ↦ by obtain rfl : i = 0 := (by simp at hi; omega); exact (h x hx).le,
     fun h x hx ↦ le_antisymm (h 0 (by simp) x hx) x.pos⟩

/-- **Corollary (`(a)`)**: for every `n ≥ 1`, `centralizerCount n m [(1 : ℕ+)]` agrees for all
`m ≥ n` with a rational polynomial of degree `n - 1` and leading coefficient `1 / (n - 1)!`. -/
theorem exists_poly_centralizerCount_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : Polynomial ℚ,
      p.natDegree = n - 1 ∧ p.leadingCoeff = ((Nat.factorial (n - 1) : ℚ))⁻¹ ∧
        ∀ m : ℕ, n ≤ m → (centralizerCount n m [(1 : ℕ+)] : ℚ) = p.eval (m : ℚ) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · refine ⟨Polynomial.C 1, by simp, by simp, fun m hm ↦ ?_⟩
    have hconst := (exists_poly_centralizerCount_eq_rank [(1 : ℕ+)] (1 : ℕ+)
      mem_centralizer_one_iff_row_lt_one).2
    rw [show ((1 : ℕ+) : ℕ) = 1 from rfl] at hconst
    rw [hconst m hm, ← hconst 2 (by decide), centralizerCount_one_two_singleton_one]; simp
  · exact exists_poly_centralizerCount_of_gt [(1 : ℕ+)] (1 : ℕ+) hgt
      mem_centralizer_one_iff_row_lt_one

private lemma mem_centralizer_one_two_iff_top_two (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+), 2] ↔
      (∀ i < 2, ∀ x ∈ (insertionTableau w).getD i [], x ≤ (2 : ℕ+)) ∧
        let rows := ((insertionTableau w).map (List.map PNat.val)).take 2
        (rows.getD 1 []).length < (rows.getD 0 []).length →
          1 ∈ (rows.getD 0 []).drop (rows.getD 1 []).length ∧
            2 ∈ (rows.getD 0 []).drop (rows.getD 1 []).length := by
  generalize hT : insertionTableau w = T
  have hT_rows : T.IsTableauRows := hT ▸ isTableauRows_insertionTableau w
  have hlen01 : (T.getD 1 []).length ≤ (T.getD 0 []).length := hT_rows.length_getD_succ_le 0
  have hC : (transposeTableau T).IsTableauCols := isTableauCols_transposeTableau hT_rows
  have hlenC : (transposeTableau T).length = (T.getD 0 []).length := by
    cases T <;> simp [length_transposeTableau]
  have hpw (j : ℕ) (hjC : j < (transposeTableau T).length) :
      ((transposeTableau T)[j]).Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (hC.sortedLT _ (List.getElem_mem hjC))
  have hrow_map (i : ℕ) (hi : i < 2) :
      ((T.map (List.map PNat.val)).take 2).getD i [] = (T.getD i []).map PNat.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi,
      ← List.getD_eq_getElem?_getD, getD_map_val]
  have hcol_sing (j : ℕ) (hj : j < (transposeTableau T).length) :
      (transposeTableau T)[j].length = 1 ↔ (T.getD 1 []).length ≤ j ∧ j < (T.getD 0 []).length := by
    have hj0 : j < (T.getD 0 []).length := hlenC ▸ hj
    have hq1 := getElem?_getD_transposeTableau hT_rows.sortedGE_map_length j 1
    rw [List.getD_eq_getElem _ _ hj] at hq1; constructor
    · intro hlen1; refine ⟨?_, hj0⟩; by_contra hlt1
      rw [List.getElem?_eq_getElem (Nat.not_le.mp hlt1)] at hq1
      have : 1 < (transposeTableau T)[j].length := by
        by_contra hle1; rw [List.getElem?_eq_none (by omega)] at hq1; cases hq1
      omega
    · rintro ⟨hge1, _⟩; rw [List.getElem?_eq_none hge1] at hq1
      have hle1 : (transposeTableau T)[j].length ≤ 1 := List.getElem?_eq_none_iff.mp hq1
      have hpos : 0 < (transposeTableau T)[j].length :=
        List.length_pos_iff.mpr fun hnil ↦ hC.nil_notMem (hnil ▸ List.getElem_mem hj)
      omega
  have hcol_entry (j i : ℕ) (hj : j < (T.getD i []).length)
      (hjC : j < (transposeTableau T).length) :
      ∃ hiC : i < (transposeTableau T)[j].length,
        (transposeTableau T)[j][i] = (T.getD i [])[j] := by
    have hq := getElem?_getD_transposeTableau hT_rows.sortedGE_map_length j i
    rw [List.getD_eq_getElem _ _ hjC, List.getElem?_eq_getElem hj] at hq
    have hiC : i < (transposeTableau T)[j].length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hq; cases hq
    rw [List.getElem?_eq_getElem hiC, Option.some.injEq] at hq; exact ⟨hiC, hq⟩
  rw [mem_centralizer_one_two_iff_col, hT]; constructor
  · rintro ⟨ha1, ha2, hb⟩; refine ⟨fun i hi x hx ↦ ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hj0 : j < (T.getD 0 []).length := by
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact hj
        · have hi1 : i = 1 := by omega
          subst hi1; exact hj.trans_le hlen01
      have hjC : j < (transposeTableau T).length := hlenC.symm ▸ hj0
      obtain ⟨hiC, hq⟩ := hcol_entry j i hj hjC; rw [← hq]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hiC)) with hlen1 | hlen2
      · obtain rfl : i = 0 := by omega
        rcases ha1 _ (List.getElem_mem hjC) hlen1.symm with h1 | h2
        · have : (transposeTableau T)[j][0] = 1 := by
            rw [← List.getD_eq_getElem _ 1 (by omega), h1]; rfl
          rw [this]; decide
        · have : (transposeTableau T)[j][0] = 2 := by
            rw [← List.getD_eq_getElem _ 2 (by omega), h2]; rfl
          rw [this]
      · obtain ⟨h1in, h2in⟩ := hb _ (List.getElem_mem hjC) hlen2
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem h1in
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · rw [hvk]; decide
          · exact (List.pairwise_iff_getElem.mp (hpw j hjC) 0 k hiC hk hkpos).le.trans
              (hvk ▸ by decide)
        · obtain rfl : i = 1 := by omega
          obtain ⟨m, hm1, hvm⟩ := List.getElem_of_mem h1in
          obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem h2in
          rcases lt_trichotomy k 1 with hlt | rfl | hgt
          · obtain rfl : k = 0 := by omega
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · rw [hvk] at hvm; cases hvm
            · have h0m := List.pairwise_iff_getElem.mp (hpw j hjC) 0 m (by omega) hm1 hmpos
              rw [hvk, hvm] at h0m; exact absurd h0m (by decide)
          · exact hvk.le
          · exact (List.pairwise_iff_getElem.mp (hpw j hjC) 1 k hiC hk hgt).le.trans hvk.le
    · dsimp only; rw [hrow_map 0 Nat.zero_lt_two, hrow_map 1 Nat.one_lt_two, List.length_map,
        List.length_map, ← List.map_drop]; intro hlt
      have hj0 : (T.getD 1 []).length < (transposeTableau T).length := hlenC.symm ▸ hlt
      obtain ⟨h1_col, h2_col⟩ := ha2 ⟨(transposeTableau T)[(T.getD 1 []).length],
        List.getElem_mem hj0, (hcol_sing _ hj0).mpr ⟨le_rfl, hlt⟩⟩
      have hmem_drop : ∀ a : ℕ+,
          [a] ∈ transposeTableau T → a ∈ (T.getD 0 []).drop (T.getD 1 []).length := by
        intro a ha_col; obtain ⟨j, hj, hcolj⟩ := List.getElem_of_mem ha_col
        obtain ⟨_, hj0'⟩ := (hcol_sing j hj).mp (by rw [hcolj]; rfl)
        obtain ⟨_, hq0⟩ := hcol_entry j 0 hj0' hj
        have hcolj0 : (transposeTableau T)[j][0] = a := by simp [hcolj]
        rw [hcolj0] at hq0; subst hq0; rw [List.mem_drop_iff_getElem]
        exact ⟨j - (T.getD 1 []).length, by omega, by congr 1; omega⟩
      exact ⟨List.mem_map.mpr ⟨1, hmem_drop 1 h1_col, rfl⟩,
        List.mem_map.mpr ⟨2, hmem_drop 2 h2_col, rfl⟩⟩
  · rintro ⟨hrows01, hdrop⟩; dsimp only at hdrop; rw [hrow_map 0 Nat.zero_lt_two,
      hrow_map 1 Nat.one_lt_two, List.length_map, List.length_map, ← List.map_drop] at hdrop
    have hrow0 : ∀ x ∈ T.getD 0 [], x ≤ (2 : ℕ+) := hrows01 0 Nat.zero_lt_two
    have hrow1 : ∀ y ∈ T.getD 1 [], y = (2 : ℕ+) := fun y hy ↦
      le_antisymm (hrows01 1 Nat.one_lt_two y hy) (row_succ_le_of_mem_getD hT_rows hy)
    refine ⟨?_, ?_, ?_⟩
    · intro col hcol hlen1; obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
      obtain ⟨j, hj, hcolj⟩ := List.getElem_of_mem hcol
      obtain ⟨_, hq0⟩ := hcol_entry j 0 (hlenC ▸ hj) hj
      have hcolj0 : (transposeTableau T)[j][0] = x := by simp [hcolj]
      rw [hcolj0] at hq0
      have hx_le := hrow0 x (hq0 ▸ List.getElem_mem (hlenC ▸ hj)); have hx_pos := x.pos
      rcases eq_or_lt_of_le hx_le with rfl | hlt
      · exact Or.inr rfl
      · rw [← PNat.coe_lt_coe] at hlt; have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
        exact Or.inl (congrArg (fun z ↦ [z]) (PNat.eq (by change (x : ℕ) = 1; omega)))
    · rintro ⟨col, hcol, hlen1⟩; obtain ⟨j, hj, hcolj⟩ := List.getElem_of_mem hcol
      obtain ⟨_, hj0⟩ := (hcol_sing j hj).mp (hcolj ▸ hlen1)
      obtain ⟨h1_in, h2_in⟩ := hdrop (by omega)
      have hdrop_mem : ∀ a : ℕ+, (a : ℕ) ∈ ((T.getD 0 []).drop (T.getD 1 []).length).map PNat.val →
          [a] ∈ transposeTableau T := by
        intro a ha; obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha; obtain rfl := PNat.eq hba
        obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hb; let idx := (T.getD 1 []).length + k
        have hidx0 : idx < (T.getD 0 []).length := by dsimp only [idx]; omega
        have hidxC : idx < (transposeTableau T).length := hlenC.symm ▸ hidx0
        obtain ⟨z, hcol_z⟩ := List.length_eq_one_iff.mp
          ((hcol_sing idx hidxC).mpr ⟨Nat.le_add_right _ _, hidx0⟩)
        obtain ⟨_, hq0⟩ := hcol_entry idx 0 hidx0 hidxC
        have hcolz0 : (transposeTableau T)[idx][0] = z := by simp [hcol_z]
        rw [hcolz0] at hq0; dsimp only [idx] at hq0
        rw [← hq0, ← hcol_z]; exact List.getElem_mem hidxC
      exact ⟨hdrop_mem 1 h1_in, hdrop_mem 2 h2_in⟩
    · intro col hcol hlen2; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
      have hq1 := getElem?_getD_transposeTableau hT_rows.sortedGE_map_length j 1
      rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem (by omega : 1 < _)] at hq1
      have hc1_eq2 : (transposeTableau T)[j][1] = 2 := hrow1 _ (List.mem_of_getElem? hq1.symm)
      have h01 := List.pairwise_iff_getElem.mp (hpw j hj) 0 1 (by omega) hlen2 Nat.zero_lt_one
      rw [hc1_eq2] at h01
      have hlt2 : ((transposeTableau T)[j][0] : ℕ) < 2 := h01
      have hpos0 : 0 < ((transposeTableau T)[j][0] : ℕ) := (transposeTableau T)[j][0].pos
      have hc0_eq1 : (transposeTableau T)[j][0] = 1 :=
        PNat.eq (show ((transposeTableau T)[j][0] : ℕ) = (1 : ℕ) by omega)
      exact ⟨hc0_eq1 ▸ List.getElem_mem (by omega), hc1_eq2 ▸ List.getElem_mem (by omega)⟩

/-- **Corollary (`(b)`)**: for every `n ≥ 3`, `centralizerCount n m [(1 : ℕ+), 2]` agrees for all
`m ≥ n` with a rational polynomial of degree `n - 2` and leading coefficient `1 / (n - 2)!`. -/
theorem exists_poly_centralizerCount_one_two {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : Polynomial ℚ,
      p.natDegree = n - 2 ∧ p.leadingCoeff = ((Nat.factorial (n - 2) : ℚ))⁻¹ ∧
        ∀ m : ℕ, n ≤ m → (centralizerCount n m [(1 : ℕ+), 2] : ℚ) = p.eval (m : ℚ) :=
  exists_poly_centralizerCount_of_topRows_pred [(1 : ℕ+), 2] (2 : ℕ+) (by change 2 < n; omega)
    (fun rows ↦ (rows.getD 1 []).length < (rows.getD 0 []).length →
      1 ∈ (rows.getD 0 []).drop (rows.getD 1 []).length ∧
        2 ∈ (rows.getD 0 []).drop (rows.getD 1 []).length)
    mem_centralizer_one_two_iff_top_two (by decide)

/-- **Corollary (`(c)`)**: for every `k : ℕ+` and `n > (k : ℕ)`,
`centralizerCount n m (descSeq k k)` agrees for all `m ≥ n` with a rational polynomial of degree
`n - k` and leading coefficient `1 / (n - k)!`. -/
theorem exists_poly_centralizerCount_descSeq (k : ℕ+) {n : ℕ} (hkn : (k : ℕ) < n) :
    ∃ p : Polynomial ℚ,
      p.natDegree = n - (k : ℕ) ∧ p.leadingCoeff = ((Nat.factorial (n - (k : ℕ)) : ℚ))⁻¹ ∧
        ∀ m : ℕ, n ≤ m → (centralizerCount n m (descSeq k k) : ℚ) = p.eval (m : ℚ) :=
  exists_poly_centralizerCount_of_gt (descSeq k k) k hkn (mem_centralizer_descSeq_iff k)

end PolynomialityCorollaries

/-! ### 4. Explicit binomial expansions of $c_{n, m}(1)$ for $1 \le n \le 8$ -/
section ExplicitCentralizerOne

/-- Structural sum of a list of natural numbers (exposed for kernel reduction). -/
def natSum : List ℕ → ℕ | [] => 0 | x :: xs => x + natSum xs
private lemma natSum_eq_sum : ∀ l : List ℕ, natSum l = l.sum
  | [] => rfl | x :: xs => by simp [natSum, natSum_eq_sum xs]

/-- Structural product of a list of natural numbers (exposed for kernel reduction). -/
def natProd : List ℕ → ℕ | [] => 1 | x :: xs => x * natProd xs
private lemma natProd_eq_prod : ∀ l : List ℕ, natProd l = l.prod
  | [] => rfl | x :: xs => by simp [natProd, natProd_eq_prod xs]

private theorem card_topRowsSSYT_one (μ : YoungDiagram) : Nat.card (TopRowsSSYT μ 1) = 1 := by
  let T₀ : SemistandardYoungTableau μ :=
    { entry := fun i j ↦ if (i, j) ∈ μ then i + 1 else 0
      row_weak' := fun hj h₂ ↦ by rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]
      col_strict' := fun hi h₂ ↦ by
        rw [ite_eq_left (μ.up_left_mem hi.le le_rfl h₂), ite_eq_left h₂]
        exact Nat.add_lt_add_right hi 1
      zeros' := fun hnot ↦ ite_eq_right hnot }
  have hT₀_app (i j : ℕ) : T₀ i j = if (i, j) ∈ μ then i + 1 else 0 := rfl
  let P₀ : TopRowsSSYT μ 1 :=
    ⟨T₀, ⟨fun c hc ↦ by rw [hT₀_app, ite_eq_left ((YoungDiagram.mem_cells _).mp hc)]; omega,
      fun c hc _ ↦ by rw [hT₀_app, ite_eq_left ((YoungDiagram.mem_cells _).mp hc)]⟩⟩
  refine @Nat.card_unique _ ⟨P₀⟩ ⟨fun P Q ↦ ?_⟩
  suffices huniq : ∀ R : TopRowsSSYT μ 1, R.1 = T₀ from Subtype.ext ((huniq P).trans (huniq Q).symm)
  intro R; refine SemistandardYoungTableau.ext fun i j ↦ ?_
  by_cases hij : (i, j) ∈ μ
  · rw [hT₀_app, ite_eq_left hij]; rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hc := (YoungDiagram.mem_cells _).mpr hij
      have h1 : 1 ≤ R.1 0 j := (R.2.1 (0, j) hc).1
      have h2 : R.1 0 j ≤ 1 := (R.2.1 (0, j) hc).2 Nat.zero_lt_one; omega
    · exact R.2.2 (i, j) ((YoungDiagram.mem_cells _).mpr hij) hipos
  · rw [R.1.zeros hij, T₀.zeros hij]

private theorem centralizerCount_one_eq_sum_boundedSSYT {n m : ℕ} (hm : 2 ≤ m) :
    centralizerCount n m [(1 : ℕ+)] = ∑ μ : n.Partition,
      Nat.card (TauCeti.BoundedSSYT ((m - 2) + 1) (dropRows (YoungDiagram.ofPartition μ) 1)) *
        standardCount (YoungDiagram.ofPartition μ) := by
  have h1m : ((1 : ℕ+) : ℕ) ≤ m := by change 1 ≤ m; omega
  rw [centralizerCount_eq_sum_top_bot [(1 : ℕ+)] (1 : ℕ+) h1m (fun _ ↦ True)
    (fun w ↦ (mem_centralizer_one_iff_row_lt_one w).trans ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have htop1 : topRowsCount (YoungDiagram.ofPartition μ) 1 (fun _ ↦ True) = 1 := by
    dsimp only [topRowsCount]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial), card_topRowsSSYT_one]
  have hbot : shiftedSSYTCount (YoungDiagram.ofPartition μ) 1 m =
      Nat.card (TauCeti.BoundedSSYT ((m - 2) + 1) (dropRows (YoungDiagram.ofPartition μ) 1)) := by
    dsimp only [shiftedSSYTCount]; rw [show (m - 2) + 1 = m - 1 by omega]
    exact Nat.card_congr (YoungDiagram.shiftedSSYTEquivBoundedSSYT _ 1 m)
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, htop1, one_mul, hbot, mul_comm]

/-- Fuel-indexed structural generator of partitions of `rem` with parts `≤ maxPart`. -/
def partitionsBoundedAux (fuel rem maxPart : ℕ) : List (List ℕ) :=
  match fuel, rem, maxPart with
  | 0, _, _ | _ + 1, _ + 1, 0 => [] | _ + 1, 0, _ => [[]]
  | fuel + 1, rem + 1, maxPart + 1 =>
    partitionsBoundedAux fuel (rem + 1) maxPart ++ if maxPart + 1 ≤ rem + 1 then
      (partitionsBoundedAux fuel (rem + 1 - (maxPart + 1)) (maxPart + 1)).map ((maxPart + 1) :: ·)
    else []

private lemma mem_partitionsBoundedAux_iff :
    ∀ (fuel rem maxPart : ℕ) (_hfuel : rem + maxPart < fuel) (s : List ℕ),
      s ∈ partitionsBoundedAux fuel rem maxPart ↔
        s.SortedGE ∧ (∀ x ∈ s, 1 ≤ x ∧ x ≤ maxPart) ∧ s.sum = rem
  | 0, _, _, hfuel, _ => by omega
  | _ + 1, 0, _, _, s => by
    simp only [partitionsBoundedAux, List.mem_singleton]
    refine ⟨by rintro rfl; exact ⟨List.sortedGE_nil, by simp, rfl⟩, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
    cases s with
    | nil => rfl
    | cons a _ => have := (hpos a List.mem_cons_self).1; simp at hsum; omega
  | _ + 1, _ + 1, 0, _, s => by
    simp only [partitionsBoundedAux, List.not_mem_nil, false_iff, not_and]; intro _ hbound hsum
    cases s with | nil => simp at hsum | cons a _ => have := hbound a List.mem_cons_self; omega
  | fuel + 1, rem + 1, k + 1, hfuel, s => by
    simp only [partitionsBoundedAux, List.mem_append]; constructor
    · rintro (h1 | h2)
      · obtain ⟨hsort, hbound, hsum⟩ :=
          (mem_partitionsBoundedAux_iff fuel (rem + 1) k (by omega) s).mp h1
        exact ⟨hsort, fun x hx ↦ ⟨(hbound x hx).1, (hbound x hx).2.trans (Nat.le_succ k)⟩, hsum⟩
      · split_ifs at h2 with hle
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
          obtain ⟨hsort, hbound, hsum⟩ :=
            (mem_partitionsBoundedAux_iff fuel (rem + 1 - (k + 1)) (k + 1) (by omega) t).mp ht
          refine ⟨List.sortedGE_cons.mpr ⟨fun x hx ↦ (hbound x hx).2, hsort⟩, fun x hx ↦
            (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ⟨by omega, le_rfl⟩) (hbound x),
            by simp only [List.sum_cons, hsum]; omega⟩
        · simp at h2
    · rintro ⟨hsort, hbound, hsum⟩; cases s with
      | nil => simp at hsum
      | cons a t =>
        obtain ⟨ha_ge, ha_le⟩ := hbound a List.mem_cons_self
        obtain ⟨ht_ge, ht_sort⟩ := List.sortedGE_cons.mp hsort
        rcases eq_or_lt_of_le ha_le with heq | hlt
        · right; have hle : k + 1 ≤ rem + 1 := by simp only [List.sum_cons] at hsum; omega
          rw [ite_eq_left hle, List.mem_map]
          exact ⟨t, (mem_partitionsBoundedAux_iff fuel (rem + 1 - (k + 1)) (k + 1) (by omega) t).mpr
            ⟨ht_sort, fun x hx ↦ hbound x (List.mem_cons_of_mem _ hx),
              by simp only [List.sum_cons] at hsum; omega⟩, heq ▸ rfl⟩
        · left; refine (mem_partitionsBoundedAux_iff fuel (rem + 1) k (by omega) (a :: t)).mpr
            ⟨hsort, fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ⟨ha_ge, by omega⟩)
              fun hx ↦ ⟨(hbound x (List.mem_cons_of_mem _ hx)).1, (ht_ge x hx).trans (by omega)⟩,
            hsum⟩

private lemma nodup_partitionsBoundedAux :
    ∀ (fuel rem maxPart : ℕ) (_hfuel : rem + maxPart < fuel),
      (partitionsBoundedAux fuel rem maxPart).Nodup
  | 0, _, _, hfuel => by omega
  | _ + 1, 0, _, _ | _ + 1, _ + 1, 0, _ => by simp [partitionsBoundedAux]
  | fuel + 1, rem + 1, k + 1, hfuel => by
    simp only [partitionsBoundedAux]; by_cases hle : k + 1 ≤ rem + 1
    · rw [ite_eq_left hle]
      refine List.nodup_append.mpr ⟨nodup_partitionsBoundedAux fuel (rem + 1) k (by omega),
        (nodup_partitionsBoundedAux fuel _ _ (by omega)).map fun _ _ h ↦ (List.cons.inj h).2,
        fun s hs1 t hs2 h ↦ ?_⟩
      subst h; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs2
      have := ((mem_partitionsBoundedAux_iff fuel (rem + 1) k (by omega) ((k + 1) :: u)).mp
        hs1).2.1 (k + 1) List.mem_cons_self; omega
    · rw [ite_eq_right hle, List.append_nil]; exact nodup_partitionsBoundedAux fuel _ k (by omega)

/-- All integer partitions of `n` as sorted lists of positive parts. -/
def shapesOf (n : ℕ) : List (List ℕ) := partitionsBoundedAux (2 * n + 1) n n

private lemma sum_partition_eq_sum_shapes (n : ℕ) (f : List ℕ → ℕ) :
    ∑ μ : n.Partition, f (μ.parts.sort (· ≥ ·)) = natSum ((shapesOf n).map f) := by
  let S := {s : List ℕ // s ∈ shapesOf n}
  have hmem_iff (s : List ℕ) : s ∈ shapesOf n ↔ s.SortedGE ∧ (∀ x ∈ s, 1 ≤ x) ∧ s.sum = n := by
    rw [shapesOf, mem_partitionsBoundedAux_iff _ _ _ (by omega)]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, (List.le_sum_of_mem hx).trans_eq h3⟩, h3⟩⟩
  let e : n.Partition ≃ S :=
    { toFun := fun μ ↦ ⟨μ.parts.sort (· ≥ ·), (hmem_iff _).mpr
        ⟨List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort μ.parts (· ≥ ·)),
         fun x hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx), by
           have hsum : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum = μ.parts.sum := by
             rw [Multiset.sort_eq]
           rw [Multiset.sum_coe] at hsum; exact hsum.trans μ.parts_sum⟩⟩
      invFun := fun s ↦ ⟨(s.1 : Multiset ℕ), fun {x} hx ↦ ((hmem_iff s.1).mp s.2).2.1 x
        (Multiset.mem_coe.mp hx), by simp [((hmem_iff s.1).mp s.2).2.2]⟩
      left_inv := fun μ ↦ Nat.Partition.ext (Multiset.sort_eq μ.parts (· ≥ ·))
      right_inv := fun s ↦ Subtype.ext <| List.Perm.eq_of_pairwise
        (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort (s.1 : Multiset ℕ) (· ≥ ·))
        (List.sortedGE_iff_pairwise.mp ((hmem_iff s.1).mp s.2).1)
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq (s.1 : Multiset ℕ) (· ≥ ·))) }
  change ∑ μ : n.Partition, f (e μ).1 = natSum ((shapesOf n).map f)
  rw [natSum_eq_sum, Fintype.sum_equiv e (fun μ ↦ f (e μ).1) (fun s ↦ f s.1) (fun _ ↦ rfl)]
  dsimp only [shapesOf]; rw [← List.sum_toFinset _ (nodup_partitionsBoundedAux _ n n (by omega)),
    ← Finset.sum_coe_sort (partitionsBoundedAux (2 * n + 1) n n).toFinset f]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm) _ _ fun _ ↦ rfl

/-- Product of all hook lengths of a partition shape `s`. -/
def hookProd (s : List ℕ) : ℕ :=
  natProd ((List.range s.length).map fun i ↦ natProd ((List.range (s.getD i 0)).map fun j ↦
    (s.getD i 0 - j) + (s.countP (fun r ↦ decide (j < r)) - i) - 1))
private lemma list_prod_range (m : ℕ) (g : ℕ → ℕ) :
    natProd ((List.range m).map g) = ∏ i ∈ Finset.range m, g i := by
  rw [natProd_eq_prod]; induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Finset.prod_range_succ]
private lemma standardCount_eq_factorial_div_hookProd {n : ℕ} (μ : n.Partition) :
    standardCount (YoungDiagram.ofPartition μ) =
      Nat.factorial n / hookProd (μ.parts.sort (· ≥ ·)) := by
  let D := YoungDiagram.ofPartition μ
  have hrowLen (i : ℕ) : D.rowLen i = (μ.parts.sort (· ≥ ·)).getD i 0 :=
    YoungDiagram.rowLen_ofPartition μ i
  have hcolLen (j : ℕ) : D.colLen j = (μ.parts.sort (· ≥ ·)).countP (fun r ↦ decide (j < r)) := by
    conv_lhs => rw [YoungDiagram.colLen_ofPartition, ← Multiset.sort_eq μ.parts (· ≥ ·)]
    rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  have hcol0 : D.colLen 0 ≤ (μ.parts.sort (· ≥ ·)).length := by
    rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]
  rw [TauCeti.standardCount_eq_factorial_div_prod_hookLength D, YoungDiagram.card_ofPartition]
  congr 1; rw [YoungDiagram.prod_cells_eq_prod_range D hcol0]; dsimp only [hookProd]
  rw [list_prod_range]; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [hrowLen i, list_prod_range]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < D.rowLen i := by rw [hrowLen]; exact Finset.mem_range.mp hj
  have hi' : i < D.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj')
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  rw [hrowLen i] at hj' ⊢; rw [hcolLen j] at hi' ⊢
  generalize μ.parts.sort (· ≥ ·) = s at hj' hi' ⊢; omega
private lemma mem_range'_one {a s n : ℕ} : a ∈ List.range' s n ↔ s ≤ a ∧ a < s + n := by
  rw [List.mem_range']
  exact ⟨fun ⟨_, _, heq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨a - s, by omega, by omega⟩⟩
private lemma nodup_flatMap_cons {α : Type} (L : List α) (f : α → List (List α))
    (hL : L.Nodup) (hf : ∀ x ∈ L, (f x).Nodup) : (L.flatMap fun x ↦ (f x).map (x :: ·)).Nodup :=
  List.nodup_flatMap.mpr ⟨fun x hx ↦ (hf x hx).map fun _ _ h ↦ (List.cons.inj h).2,
    hL.imp fun {a b} hne _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, hcons⟩ := List.mem_map.mp h₂
      exact hne (List.cons.inj hcons).1.symm⟩
/-- Weakly increasing rows of length `len` bounded below by `lo` and `lb`, and above by `maxVal`. -/
def nextRowsFrom (lb : List ℕ) (lo len maxVal : ℕ) : List (List ℕ) :=
  match len with
  | 0 => [[]]
  | len + 1 =>
    let start := max lo (lb.headD 0)
    (List.range' start (maxVal + 1 - start)).flatMap fun x ↦
      (nextRowsFrom lb.tail x len maxVal).map (x :: ·)
private lemma mem_nextRowsFrom_iff :
    ∀ (lb : List ℕ) (lo len maxVal : ℕ) (r : List ℕ),
      r ∈ nextRowsFrom lb lo len maxVal ↔
        r.length = len ∧ r.SortedLE ∧ (∀ x ∈ r, lo ≤ x ∧ x ≤ maxVal) ∧
          ∀ j (_hj : j < len), lb.getD j 0 ≤ r.getD j 0
  | _, _, 0, _, r => by
    simp only [nextRowsFrom, List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, List.sortedLE_nil, by simp, fun _ hj ↦ by omega⟩,
      fun ⟨_hlen, _⟩ ↦ List.eq_nil_of_length_eq_zero _hlen⟩
  | lb, lo, len + 1, maxVal, r => by
    have hhead : lb.headD 0 = lb.getD 0 0 := by cases lb <;> simp
    have htail (j : ℕ) : lb.tail.getD j 0 = lb.getD (j + 1) 0 := by cases lb <;> simp
    simp only [nextRowsFrom, List.mem_flatMap, mem_range'_one, List.mem_map]; constructor
    · rintro ⟨x, ⟨hmax, hhi⟩, xs, hxs, rfl⟩
      obtain ⟨hl, hs, hb, hlb⟩ := (mem_nextRowsFrom_iff lb.tail x len maxVal xs).mp hxs
      have hlox : lo ≤ x := (le_max_left lo (lb.headD 0)).trans hmax
      have hlb0 : lb.headD 0 ≤ x := (le_max_right lo (lb.headD 0)).trans hmax
      refine ⟨by simp [hl], List.sortedLE_cons.mpr ⟨fun y hy ↦ (hb y hy).1, hs⟩, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hlox, by omega⟩)
          fun hy ↦ ⟨hlox.trans (hb y hy).1, (hb y hy).2⟩, fun j hj ↦ ?_⟩
      cases j with
      | zero => simp only [List.getD_cons_zero]; rw [← hhead]; exact hlb0
      | succ j => simp only [List.getD_cons_succ]; rw [← htail j]; exact hlb j (by omega)
    · rintro ⟨hl, hs, hb, hlb⟩; cases r with
      | nil => simp at hl
      | cons x xs =>
        obtain ⟨hx_lo, hx_hi⟩ := hb x List.mem_cons_self
        obtain ⟨hx_le, hxs_sort⟩ := List.sortedLE_cons.mp hs
        have hlb0 : lb.headD 0 ≤ x := by
          have h0 := hlb 0 (Nat.zero_lt_succ len); simp only [List.getD_cons_zero] at h0
          rw [hhead]; exact h0
        refine ⟨x, ⟨max_le hx_lo hlb0, by omega⟩, xs,
          (mem_nextRowsFrom_iff lb.tail x len maxVal xs).mpr ⟨by simpa using hl, hxs_sort,
            fun y hy ↦ ⟨hx_le y hy, (hb y (List.mem_cons_of_mem _ hy)).2⟩, fun j hj ↦ ?_⟩, rfl⟩
        have hj' := hlb (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getD_cons_succ] at hj'; rw [htail j]; exact hj'
private lemma nodup_nextRowsFrom :
    ∀ (lb : List ℕ) (lo len maxVal : ℕ), (nextRowsFrom lb lo len maxVal).Nodup
  | _, _, 0, _ => by simp [nextRowsFrom]
  | lb, lo, len + 1, maxVal => nodup_flatMap_cons
    (List.range' (max lo (lb.headD 0)) (maxVal + 1 - max lo (lb.headD 0)))
    (fun x ↦ nextRowsFrom lb.tail x len maxVal) (@List.nodup_range' _ _ 1 (by decide))
    fun x _ ↦ nodup_nextRowsFrom lb.tail x len maxVal
private def ssytRowsAux (lb : List ℕ) : List ℕ → ℕ → List (List (List ℕ))
  | [], _ => [[]]
  | l :: ls, maxVal => (nextRowsFrom lb 0 l maxVal).flatMap fun r ↦
      (ssytRowsAux (r.map (· + 1)) ls maxVal).map (r :: ·)
/-- Zero-allocation structural sum over `start, …, start + count - 1`. -/
def sumRange (start count : ℕ) (f : ℕ → ℕ) : ℕ :=
  match count with | 0 => 0 | count + 1 => f start + sumRange (start + 1) count f
private lemma sumRange_eq_natSum (f : ℕ → ℕ) :
    ∀ (start count : ℕ), sumRange start count f = natSum ((List.range' start count).map f)
  | _, 0 => rfl | start, count + 1 => by
    simp only [sumRange, List.range'_succ, List.map_cons, natSum, sumRange_eq_natSum f _ count]
private lemma sumRange_const_one (start count : ℕ) : sumRange start count (fun _ ↦ 1) = count := by
  induction count generalizing start with | zero => rfl | succ c ih => simp [sumRange, ih]; omega
private lemma natSum_append : ∀ l₁ l₂ : List ℕ, natSum (l₁ ++ l₂) = natSum l₁ + natSum l₂
  | [], _ => by simp [natSum] | x :: xs, l₂ => by simp [natSum, natSum_append xs l₂, Nat.add_assoc]
private lemma natSum_flatMap {α : Type} (f : α → List ℕ) :
    ∀ L : List α, natSum (L.flatMap f) = natSum (L.map fun x ↦ natSum (f x))
  | [] => rfl | x :: xs => by simp [natSum, natSum_append, natSum_flatMap f xs]
/-- Zero-allocation structural sum over weakly increasing rows of length `len`. -/
def nextRowsSum (lb : List ℕ) (lo len maxVal : ℕ) (k : List ℕ → ℕ) : ℕ :=
  match len with
  | 0 => k []
  | len + 1 =>
    let start := max lo (lb.headD 0)
    sumRange start (maxVal + 1 - start) fun x ↦
      nextRowsSum lb.tail x len maxVal fun xs ↦ k (x :: xs)
private lemma nextRowsSum_eq_natSum : ∀ (lb : List ℕ) (lo len maxVal : ℕ) (k : List ℕ → ℕ),
    nextRowsSum lb lo len maxVal k = natSum ((nextRowsFrom lb lo len maxVal).map k)
  | _, _, 0, _, _ => by simp [nextRowsSum, nextRowsFrom, natSum]
  | lb, lo, len + 1, maxVal, k => by
    simp only [nextRowsSum, nextRowsFrom, List.map_flatMap, natSum_flatMap, sumRange_eq_natSum]
    congr 1; refine List.map_congr_left fun x _ ↦ ?_; rw [List.map_map, nextRowsSum_eq_natSum]; rfl
/-- Zero-allocation count of weakly increasing rows of length `len` in `[lo, maxVal]` above `lb`. -/
def countRow (lb : List ℕ) (lo len maxVal : ℕ) : ℕ :=
  match len with
  | 0 => 1 | 1 => let start := max lo (lb.headD 0); if start ≤ maxVal then maxVal + 1 - start else 0
  | len + 1 => let start := max lo (lb.headD 0)
    sumRange start (maxVal + 1 - start) fun x ↦ countRow lb.tail x len maxVal
private lemma countRow_eq_nextRowsSum : ∀ (lb : List ℕ) (lo len maxVal : ℕ),
    countRow lb lo len maxVal = nextRowsSum lb lo len maxVal (fun _ ↦ 1)
  | _, _, 0, _ => rfl
  | lb, lo, 1, maxVal => by
    simp only [countRow, nextRowsSum, sumRange_const_one]; split_ifs <;> omega
  | lb, lo, len + 2, maxVal => by
    simp only [countRow, nextRowsSum]; congr 1; funext x
    exact countRow_eq_nextRowsSum lb.tail x (len + 1) maxVal
/-- Fast structural count of SSYTs on `shape` bounded below by `lb` and above by `maxVal`. -/
def ssytCountAux (lb shape : List ℕ) (maxVal : ℕ) : ℕ :=
  match shape with
  | [] => 1 | [l] => countRow lb 0 l maxVal
  | 1 :: l' :: ls => let start := lb.headD 0
    sumRange start (maxVal + 1 - start) fun x ↦ ssytCountAux [x + 1] (l' :: ls) maxVal
  | l :: l' :: ls =>
    nextRowsSum lb 0 l maxVal fun r ↦ ssytCountAux (r.map (· + 1)) (l' :: ls) maxVal
private lemma length_ssytRowsAux (lb shape : List ℕ) (maxVal : ℕ) :
    (ssytRowsAux lb shape maxVal).length = ssytCountAux lb shape maxVal := by
  induction shape generalizing lb with
  | nil => rfl
  | cons l ls ih =>
    cases ls with
    | nil => simp only [ssytRowsAux, ssytCountAux, List.length_flatMap, List.length_map,
        countRow_eq_nextRowsSum, nextRowsSum_eq_natSum, natSum_eq_sum]; rfl
    | cons l' ls' =>
      cases l with
      | zero =>
        have hcnt : ssytCountAux lb (0 :: l' :: ls') maxVal =
            nextRowsSum lb 0 0 maxVal fun r ↦ ssytCountAux (r.map (· + 1)) (l' :: ls') maxVal := rfl
        rw [ssytRowsAux, hcnt, List.length_flatMap, nextRowsSum_eq_natSum, natSum_eq_sum]
        simp only [List.length_map]
        exact congrArg List.sum (List.map_congr_left fun r _ ↦ ih (r.map (· + 1)))
      | succ l =>
        cases l with
        | zero =>
          have hmap {α β : Type} (L : List α) (f : List α → β) :
              (L.flatMap fun x ↦ [[x]]).map f = L.map fun x ↦ f [x] := by
            induction L with | nil => rfl | cons x xs ihL => simp [ihL]
          have hcnt : ssytCountAux lb (1 :: l' :: ls') maxVal =
              sumRange (lb.headD 0) (maxVal + 1 - lb.headD 0) fun x ↦
                ssytCountAux [x + 1] (l' :: ls') maxVal := rfl
          rw [ssytRowsAux, hcnt, nextRowsFrom, Nat.zero_max, List.length_flatMap,
            sumRange_eq_natSum, natSum_eq_sum]
          simp only [nextRowsFrom, List.map_singleton, List.length_map]; rw [hmap]
          exact congrArg List.sum (List.map_congr_left fun x _ ↦ ih [x + 1])
        | succ l =>
          have hcnt : ssytCountAux lb ((l + 2) :: l' :: ls') maxVal =
              nextRowsSum lb 0 (l + 2) maxVal fun r ↦
                ssytCountAux (r.map (· + 1)) (l' :: ls') maxVal := rfl
          rw [ssytRowsAux, hcnt, List.length_flatMap, nextRowsSum_eq_natSum, natSum_eq_sum]
          simp only [List.length_map]
          exact congrArg List.sum (List.map_congr_left fun r _ ↦ ih (r.map (· + 1)))

private lemma mem_ssytRowsAux_iff :
    ∀ (lb shape : List ℕ) (maxVal : ℕ) (_hpos : ∀ x ∈ shape, 0 < x)
      (_hchain : shape.SortedGE) (rows : List (List ℕ)),
      rows ∈ ssytRowsAux lb shape maxVal ↔
        rows.IsTableauRows ∧ rows.map List.length = shape ∧
          (∀ r ∈ rows, ∀ x ∈ r, x ≤ maxVal) ∧
          ∀ r ∈ rows.head?, ∀ j (_hj : j < r.length), lb.getD j 0 ≤ r.getD j 0
  | _, [], _, _, _, rows => by
    simp only [ssytRowsAux, List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨⟨by simp, by simp, List.isChain_nil⟩, rfl, by simp, by simp⟩,
      fun ⟨_, hlen, _⟩ ↦ List.eq_nil_of_length_eq_zero (by simpa using hlen)⟩
  | lb, l :: ls, maxVal, hpos, hchain, rows => by
    simp only [ssytRowsAux, List.mem_flatMap, List.mem_map]
    obtain ⟨hl_ge_ls, hls_sort⟩ := List.sortedGE_cons.mp hchain
    have hl_pos : 0 < l := hpos l List.mem_cons_self; constructor
    · rintro ⟨r, hr, rs, hrs, rfl⟩
      obtain ⟨hr_len, hr_sort, hr_b, hr_lb⟩ := (mem_nextRowsFrom_iff lb 0 l maxVal r).mp hr
      have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (hr_len.symm ▸ hl_pos)
      obtain ⟨hrs_tab, hrs_len, hrs_b, hrs_above⟩ :=
        (mem_ssytRowsAux_iff (r.map (· + 1)) ls maxVal
          (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) hls_sort rs).mp hrs
      refine ⟨⟨by simp [hr_ne.symm, hrs_tab.nil_notMem],
        fun row hrow ↦ (List.mem_cons.mp hrow).elim (· ▸ hr_sort) (hrs_tab.sortedLE row), ?_⟩,
        by simp [hr_len, hrs_len], fun row hrow x hx ↦ (List.mem_cons.mp hrow).elim
          (fun h ↦ by subst h; exact (hr_b x hx).2) (fun h ↦ hrs_b row h x hx), fun s hs j hj ↦ by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs; subst hs
            exact hr_lb j (hr_len ▸ hj)⟩
      cases rs with
      | nil => exact List.isChain_singleton _
      | cons s rs' =>
        cases ls with
        | nil => simp at hrs_len
        | cons l' ls' =>
          simp only [List.map_cons, List.cons.injEq] at hrs_len
          refine List.isChain_cons_cons.mpr ⟨⟨by
            rw [hrs_len.1, hr_len]; exact hl_ge_ls l' List.mem_cons_self, fun j hj₁ hj₂ ↦ ?_⟩,
            hrs_tab.isChain⟩
          have h1 := hrs_above s rfl j hj₂
          rw [List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hj₁), List.getElem_map,
            List.getD_eq_getElem _ 0 hj₂] at h1; omega
    · rintro ⟨htab, hlen, hb, hlb_r⟩; cases rows with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.map_cons, List.cons.injEq] at hlen
        have hrs_tab : rs.IsTableauRows := ⟨fun h ↦ htab.nil_notMem (List.mem_cons_of_mem _ h),
          fun row hrow ↦ htab.sortedLE row (List.mem_cons_of_mem _ hrow),
          List.IsChain.tail htab.isChain⟩
        refine ⟨r, (mem_nextRowsFrom_iff lb 0 l maxVal r).mpr
            ⟨hlen.1, htab.sortedLE r List.mem_cons_self,
              fun x hx ↦ ⟨Nat.zero_le _, hb r List.mem_cons_self x hx⟩,
              fun j hj ↦ hlb_r r rfl j (hlen.1.symm ▸ hj)⟩,
          rs, (mem_ssytRowsAux_iff (r.map (· + 1)) ls maxVal
            (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) hls_sort rs).mpr
            ⟨hrs_tab, hlen.2, fun row hrow ↦ hb row (List.mem_cons_of_mem _ hrow), ?_⟩, rfl⟩
        cases rs with
        | nil => simp
        | cons s rs' =>
          obtain ⟨hab, _⟩ := List.isChain_cons_cons.mp htab.isChain
          intro s' hs' j hj
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs'; subst hs'
          have hjr : j < r.length := hj.trans_le hab.length_le
          rw [List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hjr), List.getElem_map,
            List.getD_eq_getElem _ 0 hj]; exact Nat.succ_le_of_lt (hab.getElem_lt j hjr hj)

private lemma nodup_ssytRowsAux : ∀ (lb shape : List ℕ) (maxVal : ℕ),
    (ssytRowsAux lb shape maxVal).Nodup
  | _, [], _ => by simp [ssytRowsAux]
  | lb, l :: ls, maxVal => nodup_flatMap_cons (nextRowsFrom lb 0 l maxVal)
    (fun r ↦ ssytRowsAux (r.map (· + 1)) ls maxVal) (nodup_nextRowsFrom lb 0 l maxVal)
    fun r _ ↦ nodup_ssytRowsAux (r.map (· + 1)) ls maxVal

private lemma card_boundedSSYT_eq_ssytCountAux (ν : YoungDiagram) (maxVal : ℕ) :
    Nat.card (TauCeti.BoundedSSYT (maxVal + 1) ν) = ssytCountAux [] ν.rowLens maxVal := by
  have hpos : ∀ x ∈ ν.rowLens, 0 < x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [← List.getD_eq_getElem _ 0 hi, YoungDiagram.getD_rowLens, YoungDiagram.length_rowLens] at *
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  have hsort : ν.rowLens.SortedGE := List.sortedGE_iff_pairwise.mpr <|
    List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ by
      rw [← List.getD_eq_getElem _ 0 (hij.trans hj), ← List.getD_eq_getElem _ 0 hj,
        YoungDiagram.getD_rowLens, YoungDiagram.getD_rowLens]; exact ν.rowLen_anti i j hij.le
  have hmem_iff (rows : List (List ℕ)) : rows ∈ ssytRowsAux [] ν.rowLens maxVal ↔
      rows.IsTableauRows ∧ rows.map List.length = ν.rowLens ∧ ∀ r ∈ rows, ∀ x ∈ r, x ≤ maxVal := by
    rw [mem_ssytRowsAux_iff [] ν.rowLens maxVal hpos hsort rows]
    exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, by simp⟩⟩
  let S := {rows : List (List ℕ) // rows ∈ ssytRowsAux [] ν.rowLens maxVal}
  let hequiv : TauCeti.BoundedSSYT (maxVal + 1) ν ≃ S :=
    { toFun := fun T ↦ ⟨T.1.toRows, (hmem_iff T.1.toRows).mpr
        ⟨T.1.isTableauRows_toRows, T.1.map_length_toRows, fun r hr x hx ↦ by
          obtain ⟨c, hc, rfl⟩ := T.1.mem_flatten_toRows_iff.mp (List.mem_flatten.mpr ⟨r, hr, hx⟩)
          exact Nat.lt_succ_iff.mp (T.entry_lt ((YoungDiagram.mem_cells _).mp hc))⟩⟩
      invFun := fun r ↦
        have hr := (hmem_iff r.1).mp r.2
        ⟨(SemistandardYoungTableau.rowsEquiv ν).symm ⟨r.1, hr.1, hr.2.1⟩, fun i j hij ↦ by
          have hmem := ((SemistandardYoungTableau.rowsEquiv ν).symm
            ⟨r.1, hr.1, hr.2.1⟩).mem_flatten_toRows_iff.mpr
              ⟨(i, j), (YoungDiagram.mem_cells _).mp hij, rfl⟩
          rw [SemistandardYoungTableau.toRows_rowsEquiv_symm] at hmem
          obtain ⟨row, hrow, hx⟩ := List.mem_flatten.mp hmem
          exact Nat.lt_succ_of_le (hr.2.2 row hrow _ hx)⟩
      left_inv := fun T ↦ Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
        by_cases hij : j < ν.rowLen i
        · have h1 := congrArg (fun L ↦ L.getD i []) (SemistandardYoungTableau.toRows_rowsEquiv_symm
            (μ := ν) ⟨T.1.toRows, T.1.isTableauRows_toRows, T.1.map_length_toRows⟩)
          rw [SemistandardYoungTableau.getD_toRows, SemistandardYoungTableau.getD_toRows] at h1
          have h2 := congrArg (fun l ↦ l.getD j 0) h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hij, ↓reduceDIte,
            Option.getD_some] at h2; exact h2
        · have hnot : (i, j) ∉ ν := fun h ↦ hij (YoungDiagram.mem_iff_lt_rowLen.mp h)
          rw [SemistandardYoungTableau.zeros _ hnot, T.1.zeros hnot])
      right_inv := fun r ↦ Subtype.ext (SemistandardYoungTableau.toRows_rowsEquiv_symm _) }
  rw [Nat.card_congr (hequiv.trans (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_ssytRowsAux [] ν.rowLens maxVal), length_ssytRowsAux]

private lemma rowLens_dropRows_ofPartition {n : ℕ} (μ : n.Partition) :
    (dropRows (YoungDiagram.ofPartition μ) 1).rowLens = (μ.parts.sort (· ≥ ·)).tail := by
  let D := dropRows (YoungDiagram.ofPartition μ) 1
  have hpos_tail : ∀ x ∈ (μ.parts.sort (· ≥ ·)).tail, 0 < x := fun x hx ↦
    μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_tail hx))
  have hget (i : ℕ) : D.rowLens.getD i 0 = (μ.parts.sort (· ≥ ·)).tail.getD i 0 := by
    rw [YoungDiagram.getD_rowLens, rowLen_dropRows, YoungDiagram.rowLen_ofPartition]
    cases μ.parts.sort (· ≥ ·) <;> simp
  have hlen : D.rowLens.length = (μ.parts.sort (· ≥ ·)).tail.length := by
    by_contra hne
    rcases lt_trichotomy D.rowLens.length (μ.parts.sort (· ≥ ·)).tail.length with hlt | heq | hgt
    · have hg := hget D.rowLens.length; rw [List.getD_eq_default _ _ le_rfl,
        List.getD_eq_getElem _ _ hlt] at hg; have := hpos_tail _ (List.getElem_mem hlt); omega
    · exact hne heq
    · have hg := hget (μ.parts.sort (· ≥ ·)).tail.length
      rw [YoungDiagram.getD_rowLens, List.getD_eq_default _ _ le_rfl] at hg
      rw [YoungDiagram.length_rowLens] at hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt); omega
  exact List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
    rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂]; exact hget i

private theorem centralizerCount_one_eq_sum_shapes {n m : ℕ} (hm : 2 ≤ m) :
    centralizerCount n m [(1 : ℕ+)] = natSum ((shapesOf n).map fun s ↦
      (Nat.factorial n / hookProd s) * ssytCountAux [] s.tail (m - 2)) := by
  rw [centralizerCount_one_eq_sum_boundedSSYT hm]; simp_rw [card_boundedSSYT_eq_ssytCountAux,
    rowLens_dropRows_ofPartition, standardCount_eq_factorial_div_hookProd]
  exact (sum_partition_eq_sum_shapes n fun s ↦
    ssytCountAux [] s.tail (m - 2) * (Nat.factorial n / hookProd s)).trans
    (congrArg natSum (List.map_congr_left fun _ _ ↦ Nat.mul_comm _ _))
/-- Evaluate a binomial coefficient list `∑ j, c_j * choose m (k + j)`. -/
def evalBinomList (m : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0 | c :: cs, k => c * m.choose k + evalBinomList m cs (k + 1)
private lemma evalBinomList_eq_sum (m : ℕ) : ∀ (cs : List ℕ) (k : ℕ),
    evalBinomList m cs k = ∑ j ∈ Finset.range cs.length, cs.getD j 0 * m.choose (k + j)
  | [], _ => by simp [evalBinomList]
  | c :: cs, k => by
    rw [evalBinomList, evalBinomList_eq_sum m cs (k + 1), List.length_cons,
      Finset.sum_range_succ', add_comm, Nat.add_zero]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.add_left_comm,
      Nat.add_comm]
private noncomputable def binomPoly (coeffs : List ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range coeffs.length,
    Polynomial.C ((coeffs.getD k 0 : ℚ) / (Nat.factorial k : ℚ)) * descPochhammer ℚ k
private lemma natDegree_binomPoly_le (coeffs : List ℕ) :
    (binomPoly coeffs).natDegree ≤ coeffs.length - 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  exact ((Polynomial.natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ k).le).trans
    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
private lemma eval_binomPoly_nat (coeffs : List ℕ) (m : ℕ) : (binomPoly coeffs).eval (m : ℚ) =
    ((∑ k ∈ Finset.range coeffs.length, coeffs.getD k 0 * m.choose k : ℕ) : ℚ) := by
  dsimp only [binomPoly]; rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul,
    Nat.cast_choose_eq_descPochhammer_div ℚ m k]; ring
private theorem centralizerCount_one_eq_evalBinomList {n factN : ℕ} (hn2 : 2 ≤ n)
    (hfact : factN = Nat.factorial n) (coeffs : List ℕ) (hlen : coeffs.length = n)
    (heval : ∀ i < n, natSum ((shapesOf n).map fun s ↦ (factN / hookProd s) *
      ssytCountAux [] s.tail (n + i - 2)) = evalBinomList (n + i) coeffs 0) :
    ∀ m : ℕ, n ≤ m → centralizerCount n m [(1 : ℕ+)] = evalBinomList m coeffs 0 := by
  obtain ⟨P, hP_deg, _, hP_eval⟩ := exists_poly_centralizerCount_one (by omega : 1 ≤ n)
  let Q : Polynomial ℚ := binomPoly coeffs
  have hQ_deg : Q.natDegree < n := by
    have hle : Q.natDegree ≤ coeffs.length - 1 := natDegree_binomPoly_le coeffs; omega
  have hPQ : P = Q := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q
      (f := fun i : Fin n ↦ ((n + i.1 : ℕ) : ℚ))
      (fun i j h ↦ Fin.ext (by have := Nat.cast_injective (R := ℚ) h; omega)) (fun i ↦ ?_)
      (by rw [Fintype.card_fin]; exact max_lt (by omega) hQ_deg)
    rw [← hP_eval (n + i.1) (by omega), centralizerCount_one_eq_sum_shapes (by omega),
      eval_binomPoly_nat]
    have hi := heval i.1 i.2
    rw [hfact, evalBinomList_eq_sum] at hi; simp only [Nat.zero_add] at hi; exact_mod_cast hi
  intro m hm; rw [evalBinomList_eq_sum]; simp only [Nat.zero_add]
  apply Nat.cast_injective (R := ℚ); rw [hP_eval m hm, hPQ, eval_binomPoly_nat]
/-- **Theorem (`\label{c_nm(1)}`, $n = 1$)**: $c_{1, m}(1) = 1$ for all $m \ge 1$. -/
theorem centralizerCount_one_eq_one {m : ℕ} (hm : 1 ≤ m) : centralizerCount 1 m [(1 : ℕ+)] = 1 := by
  have hconst :=
    (exists_poly_centralizerCount_eq_rank [(1 : ℕ+)] (1 : ℕ+) mem_centralizer_one_iff_row_lt_one).2
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl] at hconst
  rw [hconst m hm, ← hconst 2 (by decide), centralizerCount_one_two_singleton_one]
/-- **Theorem (`\label{c_nm(1)}`, $n = 2$)**: $c_{2, m}(1) = \binom{m}{1}$ for all $m \ge 2$. -/
theorem centralizerCount_two_eq {m : ℕ} (hm : 2 ≤ m) :
    centralizerCount 2 m [(1 : ℕ+)] = m.choose 1 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 2) (by decide) rfl [0, 1] rfl (fun i hi ↦
    of_decide_eq_true (by match i with | 0 | 1 => decide)) m hm]; simp [evalBinomList]
/-- **Theorem (`\label{c_nm(1)}`, $n = 3$)**:
$c_{3, m}(1) = \binom{m}{1} + \binom{m}{2}$ for all $m \ge 3$. -/
theorem centralizerCount_three_eq {m : ℕ} (hm : 3 ≤ m) :
    centralizerCount 3 m [(1 : ℕ+)] = m.choose 1 + m.choose 2 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 3) (by decide) rfl [0, 1, 1] rfl (fun i hi ↦
    of_decide_eq_true (by match i with | 0 | 1 | 2 => decide)) m hm]; simp [evalBinomList]
/-- **Theorem (`\label{c_nm(1)}`, $n = 4$)**:
$c_{4, m}(1) = \binom{m}{1} + 4\binom{m}{2} + \binom{m}{3}$ for all $m \ge 4$. -/
theorem centralizerCount_four_eq {m : ℕ} (hm : 4 ≤ m) :
    centralizerCount 4 m [(1 : ℕ+)] = m.choose 1 + 4 * m.choose 2 + m.choose 3 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 4) (by decide) rfl [0, 1, 4, 1] rfl
    (fun i hi ↦ of_decide_eq_true (by match i with | 0 | 1 | 2 | 3 => decide)) m hm]
  simp [evalBinomList, add_assoc]
/-- **Theorem (`\label{c_nm(1)}`, $n = 5$)**:
$c_{5, m}(1) = \binom{m}{1} + 8\binom{m}{2} + 13\binom{m}{3} + \binom{m}{4}$ ($m \ge 5$). -/
theorem centralizerCount_five_eq {m : ℕ} (hm : 5 ≤ m) : centralizerCount 5 m [(1 : ℕ+)] =
    m.choose 1 + 8 * m.choose 2 + 13 * m.choose 3 + m.choose 4 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 5) (by decide) rfl [0, 1, 8, 13, 1] rfl
    (fun i hi ↦ of_decide_eq_true (by match i with | 0 | 1 | 2 | 3 | 4 => decide)) m hm]
  simp [evalBinomList, add_assoc]
/-- **Theorem (`\label{c_nm(1)}`, $n = 6$)**: $c_{6, m}(1) = \binom{m}{1} + 18\binom{m}{2} +
48\binom{m}{3} + 41\binom{m}{4} + \binom{m}{5}$ ($m \ge 6$). -/
theorem centralizerCount_six_eq {m : ℕ} (hm : 6 ≤ m) : centralizerCount 6 m [(1 : ℕ+)] =
    m.choose 1 + 18 * m.choose 2 + 48 * m.choose 3 + 41 * m.choose 4 + m.choose 5 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 6) (by decide) rfl [0, 1, 18, 48, 41, 1] rfl
    (fun i hi ↦ of_decide_eq_true (by match i with | 0 | 1 | 2 | 3 | 4 | 5 => decide)) m hm]
  simp [evalBinomList, add_assoc]
/-- **Theorem (`\label{c_nm(1)}`, $n = 7$)**: $c_{7, m}(1) = \binom{m}{1} + 33\binom{m}{2} +
178\binom{m}{3} + 262\binom{m}{4} + 131\binom{m}{5} + \binom{m}{6}$ ($m \ge 7$). -/
theorem centralizerCount_seven_eq {m : ℕ} (hm : 7 ≤ m) :
    centralizerCount 7 m [(1 : ℕ+)] = m.choose 1 + 33 * m.choose 2 + 178 * m.choose 3 +
      262 * m.choose 4 + 131 * m.choose 5 + m.choose 6 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 7) (by decide) rfl [0, 1, 33, 178, 262, 131, 1]
    rfl (fun i hi ↦ of_decide_eq_true (by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide)) m hm]
  simp [evalBinomList, add_assoc]
private def shapes8Data : List (ℕ × List ℕ) :=
  (shapesOf 8).map fun s ↦ (40320 / hookProd s, s.tail)
private def eval8P (L : List (ℕ × List ℕ)) (i : ℕ) : ℕ :=
  natSum (L.map fun p ↦ p.1 * ssytCountAux [] p.2 (8 + i - 2))
private def evalShapes8 (i : ℕ) : ℕ := eval8P shapes8Data i
private def rhsShapes8 (i : ℕ) : ℕ := evalBinomList (8 + i) [0, 1, 68, 549, 1480, 1405, 428, 1] 0
private lemma evalShapes8_split (i : ℕ) : evalShapes8 i =
    eval8P (shapes8Data.take 3) i + (eval8P ((shapes8Data.drop 3).take 4) i +
      (eval8P ((shapes8Data.drop 7).take 5) i + eval8P (shapes8Data.drop 12) i)) := by
  simp only [evalShapes8, eval8P, ← natSum_append, ← List.map_append]; congr 2
private lemma evalShapes8_0 : evalShapes8 0 = rhsShapes8 0 := by decide
private lemma evalShapes8_1 : evalShapes8 1 = rhsShapes8 1 := by decide
private lemma evalShapes8_2 : evalShapes8 2 = rhsShapes8 2 := by decide
private lemma evalShapes8_3 : evalShapes8 3 = rhsShapes8 3 := by decide
private lemma evalShapes8_4 : evalShapes8 4 = rhsShapes8 4 := by decide
private lemma evalShapes8_5 : evalShapes8 5 = rhsShapes8 5 := by decide
private lemma evalShapes8_6a : eval8P (shapes8Data.take 3) 6 = 314028 := by decide
private lemma evalShapes8_6b : eval8P ((shapes8Data.drop 3).take 4) 6 = 1996995 := by decide
private lemma evalShapes8_6c : eval8P ((shapes8Data.drop 7).take 5) 6 = 2960503 := by decide
private lemma evalShapes8_6d : eval8P (shapes8Data.drop 12) 6 = 517518 := by decide
private lemma evalShapes8_6 : evalShapes8 6 = rhsShapes8 6 := by
  rw [evalShapes8_split, evalShapes8_6a, evalShapes8_6b, evalShapes8_6c, evalShapes8_6d]; decide
private lemma evalShapes8_7a : eval8P (shapes8Data.take 3) 7 = 524953 := by decide
private lemma evalShapes8_7b : eval8P ((shapes8Data.drop 3).take 4) 7 = 3156244 := by decide
private lemma evalShapes8_7c : eval8P ((shapes8Data.drop 7).take 5) 7 = 4279093 := by decide
private lemma evalShapes8_7d : eval8P (shapes8Data.drop 12) 7 = 684650 := by decide
private lemma evalShapes8_7 : evalShapes8 7 = rhsShapes8 7 := by
  rw [evalShapes8_split, evalShapes8_7a, evalShapes8_7b, evalShapes8_7c, evalShapes8_7d]; decide
/-- **Theorem (`\label{c_nm(1)}`, $n = 8$)**:
$c_{8, m}(1) = \binom{m}{1} + 68\binom{m}{2} + 549\binom{m}{3} + 1480\binom{m}{4} +
1405\binom{m}{5} + 428\binom{m}{6} + \binom{m}{7}$ ($m \ge 8$). -/
theorem centralizerCount_eight_eq {m : ℕ} (hm : 8 ≤ m) :
    centralizerCount 8 m [(1 : ℕ+)] = m.choose 1 + 68 * m.choose 2 + 549 * m.choose 3 +
      1480 * m.choose 4 + 1405 * m.choose 5 + 428 * m.choose 6 + m.choose 7 := by
  rw [centralizerCount_one_eq_evalBinomList (n := 8) (by decide) rfl
    [0, 1, 68, 549, 1480, 1405, 428, 1] rfl (fun i hi ↦ by
      change evalShapes8 i = rhsShapes8 i; match i with
      | 0 => exact evalShapes8_0 | 1 => exact evalShapes8_1 | 2 => exact evalShapes8_2
      | 3 => exact evalShapes8_3 | 4 => exact evalShapes8_4 | 5 => exact evalShapes8_5
      | 6 => exact evalShapes8_6 | 7 => exact evalShapes8_7) m hm]
  simp [evalBinomList, add_assoc]
end ExplicitCentralizerOne
/-! ### 5. Concrete non-vacuity witnesses -/
section Witnesses
/-- Concrete witness for Theorem `\label{c_nm(1)}`: $c_{5, 5}(1) = 220$ and
$c_{8, 8}(1) = 226928$. -/
theorem centralizerCount_five_five_and_eight_eight_witness :
    centralizerCount 5 5 [(1 : ℕ+)] = 220 ∧ centralizerCount 8 8 [(1 : ℕ+)] = 226928 := by
  rw [centralizerCount_five_eq le_rfl, centralizerCount_eight_eq le_rfl]; decide
/-- Non-vacuity witness for Corollary `(b)`: for $n = 3$, `centralizerCount 3 m [1, 2]` is
eventually a degree-$1$ polynomial with leading coefficient $1 / 1! = 1$. -/
theorem exists_poly_centralizerCount_one_two_three_witness :
    ∃ p : Polynomial ℚ, p.natDegree = 1 ∧ p.leadingCoeff = 1 ∧
      ∀ m : ℕ, 3 ≤ m → (centralizerCount 3 m [(1 : ℕ+), 2] : ℚ) = p.eval (m : ℚ) := by
  obtain ⟨p, hdeg, hlc, heval⟩ := exists_poly_centralizerCount_one_two (n := 3) (by decide)
  exact ⟨p, hdeg, by simpa using hlc, heval⟩
end Witnesses
end Papers.arxiv_2410_20460
