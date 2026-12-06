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

import PaperLib.Combinatorics.Plactic.PPartition
public import PaperLib.Combinatorics.Plactic.TableauEquiv
public import PaperLib.Combinatorics.Young.KonanBijection

/-!
# Young Diagram Row Truncation and Shifted SSYT Decomposition

Helper definitions and equivalences for splitting semistandard Young tableaux along the first
`r` rows using `YoungDiagram.dropRows` (`TopRowsSSYT`, `ssytSplitEquiv`, and
`card_topRowsSSYT_ofPartition_ones`), supporting the polynomiality proof in
`Papers.arxiv_2410_20460.Polynomiality` (Section 5 of `arXiv:2410.20460v1`, lines 1103--1149).

## Main declarations
* `dropRows`, `rowLen_dropRows`, `mem_dropRows`, `card_add_sum_rowLen_dropRows`,
  `card_dropRows_lt_of_ne_ones`
* `TopRowsSSYT`, `splitTopSSYT`, `splitBotSSYT`, `mergeSplitSSYT`, `ssytSplitEquiv`,
  `card_topRowsSSYT_ofPartition_ones`

## References
* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).
-/

public section

namespace Papers.arxiv_2410_20460

open TauCeti

section DiagramRowSplit

/-- Removing the top `r` rows of a Young diagram `μ`, shifting row indices down by `r`. -/
@[expose] def dropRows (μ : YoungDiagram) (r : ℕ) : YoungDiagram :=
  YoungDiagram.dropRows r μ

@[simp, grind =] theorem rowLen_dropRows (μ : YoungDiagram) (r i : ℕ) :
    (dropRows μ r).rowLen i = μ.rowLen (i + r) := by
  rw [dropRows, YoungDiagram.rowLen_dropRows, Nat.add_comm]

@[simp, grind =] theorem mem_dropRows {μ : YoungDiagram} {r i j : ℕ} :
    (i, j) ∈ YoungDiagram.dropRows r μ ↔ (i + r, j) ∈ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_dropRows, Nat.add_comm]

/-- The cells of `μ` partition into the top `r` rows and `YoungDiagram.dropRows r μ`. -/
theorem card_add_sum_rowLen_dropRows (μ : YoungDiagram) (r : ℕ) :
    (∑ i ∈ Finset.range r, μ.rowLen i) + (YoungDiagram.dropRows r μ).card = μ.card := by
  let k := max (μ.colLen 0) r
  have hk_bot : (YoungDiagram.dropRows r μ).colLen 0 ≤ k - r := by
    rw [YoungDiagram.colLen_zero_dropRows]; exact Nat.sub_le_sub_right (le_max_left _ _) r
  have hcard_top : μ.card = ∑ i ∈ Finset.range k, μ.rowLen i := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
    exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hnot ↦
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp (Finset.mem_range.not.mp hnot))
  have hcard_bot :
      (YoungDiagram.dropRows r μ).card = ∑ i ∈ Finset.range (k - r), μ.rowLen (r + i) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.dropRows r μ) le_rfl,
      Finset.sum_subset (Finset.range_mono hk_bot) fun i _ hnot ↦
        YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp (Finset.mem_range.not.mp hnot))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [YoungDiagram.rowLen_dropRows]
  rw [hcard_top, hcard_bot, ← Finset.sum_range_add, Nat.add_sub_of_le (le_max_right _ _)]

/-- For any partition `μ ≠ (1^n)` of `n` and any `1 ≤ r < n`, dropping `r` rows leaves strictly
fewer than `n - r` cells. -/
theorem card_dropRows_lt_of_ne_ones {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {μ : n.Partition} (hne : μ ≠ TauCeti.Nat.Partition.ones n) :
    (YoungDiagram.dropRows r (YoungDiagram.ofPartition μ)).card < n - r := by
  set D := YoungDiagram.ofPartition μ
  have htot := card_add_sum_rowLen_dropRows D r; rw [YoungDiagram.card_ofPartition] at htot
  rcases Nat.eq_zero_or_pos (D.rowLen (r - 1)) with hr0 | hrpos
  · have hbot0 : (YoungDiagram.dropRows r D).card = 0 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.dropRows r D) le_rfl]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [YoungDiagram.rowLen_dropRows]
        have hle := D.rowLen_anti (r - 1) (r + i) (by omega); omega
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
@[expose] def TopRowsSSYT (μ : YoungDiagram) (r : ℕ) : Type :=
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
@[expose] def splitTopSSYT (μ : YoungDiagram) (r : ℕ) (P : SemistandardYoungTableau μ)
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

/-- Bottom rows `≥ r` of a semistandard Young tableau `P` on `YoungDiagram.dropRows r μ`. -/
@[expose] def splitBotSSYT (μ : YoungDiagram) (r : ℕ) (P : SemistandardYoungTableau μ) :
    SemistandardYoungTableau (YoungDiagram.dropRows r μ) where
  entry i j := if (i + r, j) ∈ μ then P (i + r) j else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    have h₂' : (i + r, j₂) ∈ μ := mem_dropRows.mp h₂
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂'), ite_eq_left h₂']; exact P.row_weak hj h₂'
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₂' : (i₂ + r, j) ∈ μ := mem_dropRows.mp h₂
    rw [ite_eq_left (μ.up_left_mem (Nat.add_le_add_right hi.le r) le_rfl h₂'), ite_eq_left h₂']
    exact P.col_strict (Nat.add_lt_add_right hi r) h₂'
  zeros' hnot := ite_eq_right fun h ↦ hnot (mem_dropRows.mpr h)

/-- Glue a top-`r` filling and a shifted tableau on `YoungDiagram.dropRows r μ` back into shape
`μ`. -/
@[expose] def mergeSplitSSYT (μ : YoungDiagram) (r : ℕ) (P' : TopRowsSSYT μ r)
    (P'' : SemistandardYoungTableau (YoungDiagram.dropRows r μ))
    (hBot : ∀ c ∈ (YoungDiagram.dropRows r μ).cells, r < P'' c.1 c.2) :
    SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then if i < r then P'.1 i j else P'' (i - r) j else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]; by_cases hir : i < r
    · simp [hir, P'.1.row_weak hj h₂]
    · have h₂' : (i - r, j₂) ∈ YoungDiagram.dropRows r μ := by
        rw [mem_dropRows, Nat.sub_add_cancel (Nat.not_lt.mp hir)]; exact h₂
      simp [hir, P''.row_weak hj h₂']
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
    by_cases hi₂ : i₂ < r
    · simp [hi.trans hi₂, hi₂, P'.1.col_strict hi h₂]
    · have h₂' : (i₂ - r, j) ∈ YoungDiagram.dropRows r μ := by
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
    (P'' : SemistandardYoungTableau (YoungDiagram.dropRows r μ))
    (hBot : ∀ c ∈ (YoungDiagram.dropRows r μ).cells, r < P'' c.1 c.2) :
    (mergeSplitSSYT μ r P' P'' hBot).toRows.take r = P'.1.toRows.take r := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_take, SemistandardYoungTableau.getElem_toRows, List.ofFn_inj]; funext j
  change (if (i, j.1) ∈ μ then if i < r then P'.1 i j.1 else P'' (i - r) j.1 else 0) = P'.1 i j.1
  rw [ite_eq_left (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt),
    ite_eq_left (lt_min_iff.mp (by simpa using hi₁)).1]

/-- Splitting a semistandard Young tableau of shape `μ` with entries in `{1, …, m}` whose top `r`
rows have entries `≤ r` (and satisfy a top-`r`-row predicate `Ψ`) into a top-`r` filling and a
shifted semistandard Young tableau on `YoungDiagram.dropRows r μ` with entries in `{r + 1, …, m}`.
-/
@[expose] def ssytSplitEquiv (μ : YoungDiagram) {r m : ℕ} (_hrm : r ≤ m)
    (Ψ : List (List ℕ) → Prop) :
    {P : SemistandardYoungTableau μ //
      (∀ c ∈ μ.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
      (∀ c ∈ μ.cells, c.1 < r → P c.1 c.2 ≤ r) ∧ Ψ (P.toRows.take r)} ≃
      {P' : TopRowsSSYT μ r // Ψ (P'.1.toRows.take r)} ×
        {P'' : SemistandardYoungTableau (YoungDiagram.dropRows r μ) //
          ∀ c ∈ (YoungDiagram.dropRows r μ).cells, r < P'' c.1 c.2 ∧ P'' c.1 c.2 ≤ m} where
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
        · have hc'' : (c.1 - r, c.2) ∈ YoungDiagram.dropRows r μ := by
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

end Papers.arxiv_2410_20460
