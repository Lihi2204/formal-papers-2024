module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.PermAvoidance

import Mathlib.Data.Finset.Sort

/-!
# Bijection Between Two-Row Set-Valued Tableaux and 321-Avoiding Permutations

This module formalizes the column-reading bijection $\alpha$ and the
Catalan enumeration from Section 2 of `arXiv:2410.04860`:
1. Top-row and bottom-row entry extractors `topBoxEntries`, `botBoxRemainingEntries`,
   `topRowEntryFinset`, and the column-reading word `alphaWord`.
2. Internal column-decomposition model, inverse reconstruction, and explicit equivalence
   `alphaEquiv` (`alphaMap`) between `TwoRowRectFixedTotal n` and $321$-avoiding permutations
   of `Fin (n - 1)` for $n \ge 2$.
3. Right-to-left minima correspondence `topRowEntries_eq_rightToLeftMinValues_alphaEquiv`,
   inner-valley and inner-peak fiber counts, Catalan identity
   `card_unrestricted_twoRowRect_eq_catalan`, and worked examples (`example3Tableau`,
   `example4Tableau`).

## Main declarations

- `Papers.arxiv_2410_04860.topBoxEntries`,
  `Papers.arxiv_2410_04860.botBoxRemainingEntries`,
  `Papers.arxiv_2410_04860.topRowEntryFinset`, `Papers.arxiv_2410_04860.alphaWord`,
  `Papers.arxiv_2410_04860.alphaEquiv`, `Papers.arxiv_2410_04860.alphaMap`.
- `Papers.arxiv_2410_04860.topRowEntries_eq_rightToLeftMinValues_alphaEquiv`,
  `Papers.arxiv_2410_04860.card_innerValleys_alphaEquiv`,
  `Papers.arxiv_2410_04860.card_setValuedSYT_twoRowRect_eq_card_innerValleys`,
  `Papers.arxiv_2410_04860.card_setValuedSYT_twoRowRect_eq_card_innerPeaks`,
  `Papers.arxiv_2410_04860.card_twoRowRectFixedTotal_eq_catalan`,
  `Papers.arxiv_2410_04860.card_unrestricted_twoRowRect_eq_catalan`.
- `Papers.arxiv_2410_04860.example3Tableau`, `Papers.arxiv_2410_04860.example4Tableau`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 2, lines 205–271).

## Formalization Notes

None in this module (refinement errata are treated in `PermRefinements.lean`).
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order TauCeti

/-! ### Explicit construction of the map $\alpha$ -/

lemma card_cells_twoRowRect_add {b k n : ℕ} (hbk : 2 * b + k = n) :
    Fintype.card ↥(twoRowRect b).cells + k = n := by
  rw [SetValuedSYT.card_cells_eq, card_twoRowRect, hbk]

private def boxFin {b k n : ℕ} (hbk : 2 * b + k = n) (x : ℕ) (hx : x < n) :
    Fin (Fintype.card ↥(twoRowRect b).cells + k) :=
  (finCongr (card_cells_twoRowRect_add hbk)).symm ⟨x, hx⟩

@[simp] private lemma boxFin_val {b k n : ℕ} (hbk : 2 * b + k = n) (x : ℕ) (hx : x < n) :
    (boxFin hbk x hx).val = x := rfl

private lemma eq_boxFin {b k n : ℕ} (hbk : 2 * b + k = n)
    (z : Fin (Fintype.card ↥(twoRowRect b).cells + k)) (hz : z.val < n) :
    boxFin hbk z.val hz = z := Fin.ext rfl

private def rectCell (b r j : ℕ) (hr : r = 0 ∨ r = 1) (hj : j < b) : ↥(twoRowRect b).cells :=
  ⟨(r, j), (mem_twoRow_iff le_rfl).mpr (hr.elim (fun h ↦ Or.inl ⟨h, hj⟩) (fun h ↦ Or.inr ⟨h, hj⟩))⟩

/-- Entries below `n - 1` in top-row box `(0, j)` of `T : TwoRowRectFixedTotal n` ($n \ge 2$). -/
def topBoxEntries {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun x : Fin (n - 1) ↦
    boxFin T.two_mul_numCols_add_extraCount x.val (by omega) ∈
      T.2 (rectCell T.numCols 0 j.val (Or.inl rfl) j.isLt)

@[simp] theorem mem_topBoxEntries {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) (x : Fin (n - 1)) :
    x ∈ topBoxEntries hn T j ↔
      (finCongr (card_cells_twoRowRect_add T.two_mul_numCols_add_extraCount)).symm
        ⟨x.val, by omega⟩ ∈
      T.2 ⟨(0, j.val), (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, j.isLt⟩)⟩ := by
  simp [topBoxEntries, boxFin, rectCell]

/-- Entries below `n - 1` in bottom-row box `(1, j)` of `T : TwoRowRectFixedTotal n` ($n \ge 2$).
-/
def botBoxRemainingEntries {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun x : Fin (n - 1) ↦
    boxFin T.two_mul_numCols_add_extraCount x.val (by omega) ∈
      T.2 (rectCell T.numCols 1 j.val (Or.inr rfl) j.isLt)

@[simp] theorem mem_botBoxRemainingEntries {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) (x : Fin (n - 1)) :
    x ∈ botBoxRemainingEntries hn T j ↔
      (finCongr (card_cells_twoRowRect_add T.two_mul_numCols_add_extraCount)).symm
        ⟨x.val, by omega⟩ ∈
      T.2 ⟨(1, j.val), (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨rfl, j.isLt⟩)⟩ := by
  simp [botBoxRemainingEntries, boxFin, rectCell]

/-- All top-row entries of `T : TwoRowRectFixedTotal n` ($n \ge 2$) as a finset in `Fin (n - 1)`.
-/
def topRowEntryFinset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) : Finset (Fin (n - 1)) :=
  Finset.univ.biUnion (topBoxEntries hn T)

theorem topRowEntryFinset_def {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    topRowEntryFinset hn T = Finset.univ.biUnion (topBoxEntries hn T) := (rfl)

@[simp, grind =] theorem mem_topRowEntryFinset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (x : Fin (n - 1)) :
    x ∈ topRowEntryFinset hn T ↔ ∃ j : Fin T.numCols, x ∈ topBoxEntries hn T j := by
  simp [topRowEntryFinset]

private lemma last_entry_mem_bottom_right {n : ℕ} (hn : 1 ≤ n) (T : TwoRowRectFixedTotal n) :
    boxFin T.two_mul_numCols_add_extraCount (n - 1) (by omega) ∈
      T.2 (rectCell T.numCols 1 (T.numCols - 1) (Or.inr rfl)
        (by have := T.one_le_numCols; omega)) := by
  set xMax := boxFin T.two_mul_numCols_add_extraCount (n - 1) (by omega)
  set cMax := rectCell T.numCols 1 (T.numCols - 1) (Or.inr rfl) (by have := T.one_le_numCols; omega)
  obtain ⟨c, hc_mem⟩ := T.2.mem_exists xMax
  rcases eq_or_ne c cMax with rfl | hne
  · exact hc_mem
  · have hlt_c : c < cMax := SetValuedSYT.cell_lt_iff_ne_and_le.mpr <| by
      have h1 : 1 ≤ T.numCols := T.one_le_numCols
      have hnum : T.numCols = T.1.b := rfl
      rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨hne, by dsimp [cMax, rectCell]; omega, by dsimp [cMax, rectCell]; omega⟩
    obtain ⟨y, hy⟩ := T.2.nonempty_apply cMax
    have hxy := Fin.lt_def.mp (T.2.lt_of_mem_of_lt hc_mem hy hlt_c)
    have hc' : Fintype.card ↥(twoRowRect T.numCols).cells + T.extraCount = n :=
      card_cells_twoRowRect_add T.two_mul_numCols_add_extraCount
    have hy_lt : y.val < Fintype.card ↥(twoRowRect T.numCols).cells + T.extraCount := y.isLt
    have hxMax : xMax.val = n - 1 := rfl
    omega

private lemma mem_cell_sub_one_of_ne_bottom_right {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) {c : ↥(twoRowRect T.numCols).cells}
    (hne_cell : c ≠ rectCell T.numCols 1 (T.numCols - 1) (Or.inr rfl)
      (by have := T.one_le_numCols; omega)) :
    ∃ x : Fin (n - 1), boxFin T.two_mul_numCols_add_extraCount x.val (by omega) ∈ T.2 c := by
  obtain ⟨x, hx⟩ := T.2.nonempty_apply c
  have hne : x ≠ boxFin T.two_mul_numCols_add_extraCount (n - 1) (by omega) := fun heq ↦
    Finset.disjoint_left.mp (T.2.pairwise_disjoint hne_cell) hx
      (heq ▸ last_entry_mem_bottom_right (by omega) T)
  have hc' : Fintype.card ↥(twoRowRect T.numCols).cells + T.extraCount = n :=
    card_cells_twoRowRect_add T.two_mul_numCols_add_extraCount
  have hx_isLt : x.val < Fintype.card ↥(twoRowRect T.numCols).cells + T.extraCount := x.isLt
  have hx_lt : x.val < n - 1 := by
    have hv : x.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
  exact ⟨⟨x.val, hx_lt⟩, by rwa [eq_boxFin]⟩

lemma topBoxEntries_nonempty {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) : (topBoxEntries hn T j).Nonempty := by
  obtain ⟨x, hx⟩ := mem_cell_sub_one_of_ne_bottom_right hn T
    (c := rectCell T.numCols 0 j.val (Or.inl rfl) j.isLt)
    (fun h ↦ by cases congrArg (fun u ↦ u.1.1) h)
  exact ⟨x, by simpa only [topBoxEntries, Finset.mem_filter, Finset.mem_univ, true_and] using hx⟩

/-- Column $j$ word of $\alpha(T)$: all except the largest element of top box `(0, j)` in
increasing order, then the remaining entries of bottom box `(1, j)` in increasing order, then the
largest element of top box `(0, j)`. -/
def alphaColumnWord {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n)
    (j : Fin T.numCols) : List (Fin (n - 1)) :=
  let A := topBoxEntries hn T j
  let M := A.max' (topBoxEntries_nonempty hn T j)
  (A.erase M).sort (· ≤ ·) ++ (botBoxRemainingEntries hn T j).sort (· ≤ ·) ++ [M]

/-- Full one-line word of $\alpha(T)$ obtained by concatenating `alphaColumnWord` over all columns
$0, \dots, b - 1$. -/
def alphaWord {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) : List (Fin (n - 1)) :=
  (List.finRange T.numCols).flatMap (alphaColumnWord hn T)

theorem alphaWord_def {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    alphaWord hn T = (List.finRange T.numCols).flatMap (alphaColumnWord hn T) := (rfl)

/-! ### Internal column-decomposition model -/

private structure ColDecomp (N : ℕ) where
  b : ℕ
  hb : 1 ≤ b
  top : Fin b → Finset (Fin N)
  bot : Fin b → Finset (Fin N)
  top_nonempty : ∀ j : Fin b, (top j).Nonempty
  bot_nonempty : ∀ j : Fin b, j.val + 1 < b → (bot j).Nonempty
  disjoint_top_bot : ∀ j₁ j₂ : Fin b, Disjoint (top j₁) (bot j₂)
  mem_top_or_bot : ∀ x : Fin N, (∃ j : Fin b, x ∈ top j) ∨ (∃ j : Fin b, x ∈ bot j)
  top_lt : ∀ ⦃j₁ j₂ : Fin b⦄, j₁ < j₂ → ∀ x ∈ top j₁, ∀ y ∈ top j₂, x < y
  bot_lt : ∀ ⦃j₁ j₂ : Fin b⦄, j₁ < j₂ → ∀ x ∈ bot j₁, ∀ y ∈ bot j₂, x < y
  max_top_lt_bot : ∀ j : Fin b, ∀ x ∈ top j, ∀ y ∈ bot j, x < y

private lemma ColDecomp.disjoint_top {N : ℕ} (D : ColDecomp N) ⦃j₁ j₂ : Fin D.b⦄
    (hne : j₁ ≠ j₂) : Disjoint (D.top j₁) (D.top j₂) :=
  Finset.disjoint_left.mpr fun x h1 h2 ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (D.top_lt h x h1 x h2).false) (fun h ↦ (D.top_lt h x h2 x h1).false)

private lemma ColDecomp.disjoint_bot {N : ℕ} (D : ColDecomp N) ⦃j₁ j₂ : Fin D.b⦄
    (hne : j₁ ≠ j₂) : Disjoint (D.bot j₁) (D.bot j₂) :=
  Finset.disjoint_left.mpr fun x h1 h2 ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (D.bot_lt h x h1 x h2).false) (fun h ↦ (D.bot_lt h x h2 x h1).false)

private lemma ColDecomp.ext {N : ℕ} {D₁ D₂ : ColDecomp N} (hb : D₁.b = D₂.b)
    (htop : ∀ j : Fin D₁.b, D₁.top j = D₂.top (finCongr hb j))
    (hbot : ∀ j : Fin D₁.b, D₁.bot j = D₂.bot (finCongr hb j)) : D₁ = D₂ := by
  cases D₁ with | mk b1 _ top1 bot1 _ _ _ _ _ _ _ =>
    cases D₂ with | mk b2 _ top2 bot2 _ _ _ _ _ _ _ =>
      dsimp only at hb htop hbot; subst hb
      have h1 : top1 = top2 := funext htop; have h2 : bot1 = bot2 := funext hbot
      subst h1 h2; rfl

private def decompOfTableau {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    ColDecomp (n - 1) where
  b := T.numCols; hb := T.one_le_numCols
  top := topBoxEntries hn T; bot := botBoxRemainingEntries hn T
  top_nonempty := topBoxEntries_nonempty hn T
  bot_nonempty j hj := by
    obtain ⟨x, hx⟩ := mem_cell_sub_one_of_ne_bottom_right hn T
      (c := rectCell T.numCols 1 j.val (Or.inr rfl) j.isLt)
      fun h ↦ by have := congrArg (fun u ↦ u.1.2) h; dsimp [rectCell] at this; omega
    exact ⟨x, by simpa only [botBoxRemainingEntries, Finset.mem_filter, Finset.mem_univ, true_and]
      using hx⟩
  disjoint_top_bot _ _ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rw [topBoxEntries, Finset.mem_filter] at hx1
    rw [botBoxRemainingEntries, Finset.mem_filter] at hx2
    exact Finset.disjoint_left.mp (T.2.pairwise_disjoint fun h ↦
      by cases congrArg (fun u ↦ u.1.1) h) hx1.2 hx2.2
  mem_top_or_bot x := by
    obtain ⟨c, hc_mem⟩ := T.2.mem_exists (boxFin T.two_mul_numCols_add_extraCount x.val (by omega))
    rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨hr, hj⟩ | ⟨hr, hj⟩
    · refine Or.inl ⟨⟨c.1.2, hj⟩, (mem_topBoxEntries hn T ⟨c.1.2, hj⟩ x).mpr ?_⟩
      change boxFin T.two_mul_numCols_add_extraCount x.val (by omega) ∈ T.2 _
      rwa [show (⟨(0, c.1.2), (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, hj⟩)⟩ :
        ↥(twoRowRect T.numCols).cells) = c from Subtype.ext (Prod.ext hr.symm rfl)]
    · refine Or.inr ⟨⟨c.1.2, hj⟩, (mem_botBoxRemainingEntries hn T ⟨c.1.2, hj⟩ x).mpr ?_⟩
      change boxFin T.two_mul_numCols_add_extraCount x.val (by omega) ∈ T.2 _
      rwa [show (⟨(1, c.1.2), (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨rfl, hj⟩)⟩ :
        ↥(twoRowRect T.numCols).cells) = c from Subtype.ext (Prod.ext hr.symm rfl)]
  top_lt _ _ hlt _ hx _ hy := by
    rw [topBoxEntries, Finset.mem_filter] at hx hy
    have hxy := T.2.lt_of_mem_of_lt hx.2 hy.2 (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
      ⟨fun h ↦ hlt.ne (Fin.ext (congrArg (fun u ↦ u.1.2) h)), le_rfl, hlt.le⟩)
    exact Fin.lt_def.mpr (by simpa [boxFin_val] using Fin.lt_def.mp hxy)
  bot_lt _ _ hlt _ hx _ hy := by
    rw [botBoxRemainingEntries, Finset.mem_filter] at hx hy
    have hxy := T.2.lt_of_mem_of_lt hx.2 hy.2 (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
      ⟨fun h ↦ hlt.ne (Fin.ext (congrArg (fun u ↦ u.1.2) h)), le_rfl, hlt.le⟩)
    exact Fin.lt_def.mpr (by simpa [boxFin_val] using Fin.lt_def.mp hxy)
  max_top_lt_bot _ _ hx _ hy := by
    rw [topBoxEntries, Finset.mem_filter] at hx
    rw [botBoxRemainingEntries, Finset.mem_filter] at hy
    have hxy := T.2.lt_of_mem_of_lt hx.2 hy.2 (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
      ⟨fun h ↦ (by cases congrArg (fun u ↦ u.1.1) h), Nat.zero_le 1, le_rfl⟩)
    exact Fin.lt_def.mpr (by simpa [boxFin_val] using Fin.lt_def.mp hxy)

private lemma card_lt_sub_one_fin (b : ℕ) :
    (Finset.univ.filter fun j : Fin b ↦ j.val + 1 < b).card = b - 1 := by
  have himg : (Finset.univ.filter fun j : Fin b ↦ j.val + 1 < b).image Fin.val =
      Finset.range (b - 1) := by
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun ha ↦ ⟨⟨a, by omega⟩, by dsimp; omega, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma two_mul_b_le_succ {N : ℕ} (D : ColDecomp N) : 2 * D.b ≤ N + 1 := by
  have htop := Finset.card_biUnion (s := Finset.univ) (t := D.top) fun _ _ _ _ h ↦ D.disjoint_top h
  have hbot := Finset.card_biUnion (s := Finset.univ) (t := D.bot) fun _ _ _ _ h ↦ D.disjoint_bot h
  have hdisj : Disjoint (Finset.univ.biUnion D.top) (Finset.univ.biUnion D.bot) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_biUnion.mp hx1 with ⟨j₁, -, h1⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨j₂, -, h2⟩
      exact Finset.disjoint_left.mp (D.disjoint_top_bot j₁ j₂) h1 h2
  have hunion : Finset.univ.biUnion D.top ∪ Finset.univ.biUnion D.bot = Finset.univ := by
    ext x; simp [D.mem_top_or_bot x]
  have hsum : (∑ j : Fin D.b, (D.top j).card) + (∑ j : Fin D.b, (D.bot j).card) = N := by
    rw [← htop, ← hbot, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fin]
  have h1 : D.b ≤ ∑ j : Fin D.b, (D.top j).card := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.b)))
      fun j _ ↦ Nat.succ_le_of_lt (D.top_nonempty j).card_pos
    simpa using hle
  let s := Finset.univ.filter fun j : Fin D.b ↦ j.val + 1 < D.b
  have h2 : D.b - 1 ≤ ∑ j : Fin D.b, (D.bot j).card :=
    calc D.b - 1 = ∑ _j ∈ s, 1 := by simp [s, card_lt_sub_one_fin]
      _ ≤ ∑ j ∈ s, (D.bot j).card := Finset.sum_le_sum fun j hj ↦
          Nat.succ_le_of_lt (D.bot_nonempty j (Finset.mem_filter.mp hj).2).card_pos
      _ ≤ ∑ j : Fin D.b, (D.bot j).card := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have := D.hb; omega

private lemma two_mul_b_add_sub {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1)) :
    2 * D.b + (n - 2 * D.b) = n := by have := two_mul_b_le_succ D; omega

private def cellSetOfDecomp (n : ℕ) (D : ColDecomp (n - 1)) (c : ↥(twoRowRect D.b).cells) :
    Finset (Fin (Fintype.card ↥(twoRowRect D.b).cells + (n - 2 * D.b))) :=
  Finset.univ.filter fun z ↦ ∃ hj : c.1.2 < D.b,
    if c.1.1 = 0 then ∃ x ∈ D.top ⟨c.1.2, hj⟩, x.val = z.val
    else (¬ (c.1.2 + 1 < D.b) ∧ z.val = n - 1) ∨ ∃ x ∈ D.bot ⟨c.1.2, hj⟩, x.val = z.val

private lemma mem_cellSetOfDecomp_iff (n : ℕ) (D : ColDecomp (n - 1))
    (c : ↥(twoRowRect D.b).cells)
    (z : Fin (Fintype.card ↥(twoRowRect D.b).cells + (n - 2 * D.b))) :
    z ∈ cellSetOfDecomp n D c ↔ ∃ hj : c.1.2 < D.b,
      if c.1.1 = 0 then ∃ x ∈ D.top ⟨c.1.2, hj⟩, x.val = z.val
      else (¬ (c.1.2 + 1 < D.b) ∧ z.val = n - 1) ∨ ∃ x ∈ D.bot ⟨c.1.2, hj⟩, x.val = z.val := by
  simp [cellSetOfDecomp]

private lemma nonempty_cellSetOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1))
    (c : ↥(twoRowRect D.b).cells) : (cellSetOfDecomp n D c).Nonempty := by
  have hc := card_cells_twoRowRect_add (two_mul_b_add_sub hn D)
  rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨hr, hj⟩ | ⟨hr, hj⟩
  · obtain ⟨x, hx⟩ := D.top_nonempty ⟨c.1.2, hj⟩
    exact ⟨⟨x.val, by omega⟩, (mem_cellSetOfDecomp_iff n D c _).mpr
      ⟨hj, by simp only [hr, ↓reduceIte]; exact ⟨x, hx, rfl⟩⟩⟩
  · by_cases hlt : c.1.2 + 1 < D.b
    · obtain ⟨x, hx⟩ := D.bot_nonempty ⟨c.1.2, hj⟩ hlt
      exact ⟨⟨x.val, by omega⟩, (mem_cellSetOfDecomp_iff n D c _).mpr
        ⟨hj, by simp only [hr, Nat.one_ne_zero, ↓reduceIte]; exact Or.inr ⟨x, hx, rfl⟩⟩⟩
    · exact ⟨⟨n - 1, by omega⟩, (mem_cellSetOfDecomp_iff n D c _).mpr
        ⟨hj, by simp only [hr, Nat.one_ne_zero, ↓reduceIte]; exact Or.inl ⟨hlt, by simp⟩⟩⟩

private lemma disjoint_cellSetOfDecomp (n : ℕ) (D : ColDecomp (n - 1))
    ⦃c₁ c₂ : ↥(twoRowRect D.b).cells⦄ (hne : c₁ ≠ c₂) :
    Disjoint (cellSetOfDecomp n D c₁) (cellSetOfDecomp n D c₂) := by
  refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rw [mem_cellSetOfDecomp_iff] at hz1 hz2; rcases hz1 with ⟨hj1, h1⟩; rcases hz2 with ⟨hj2, h2⟩
  rcases (mem_twoRow_iff le_rfl).mp c₁.2 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;>
    rcases (mem_twoRow_iff le_rfl).mp c₂.2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
    simp only [hr1, hr2, Nat.one_ne_zero, ↓reduceIte] at h1 h2
  · rcases h1 with ⟨x₁, hx1, hv1⟩; rcases h2 with ⟨x₂, hx2, hv2⟩
    rcases Fin.ext (hv1.trans hv2.symm) with rfl
    exact Finset.disjoint_left.mp (D.disjoint_top fun h ↦
      hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) (congrArg Fin.val h)))) hx1 hx2
  · rcases h1 with ⟨x₁, hx1, hv1⟩; rcases h2 with ⟨_, hv2⟩ | ⟨x₂, hx2, hv2⟩
    · exact x₁.isLt.ne (hv1.trans hv2)
    · rcases Fin.ext (hv1.trans hv2.symm) with rfl
      exact Finset.disjoint_left.mp (D.disjoint_top_bot _ _) hx1 hx2
  · rcases h2 with ⟨x₂, hx2, hv2⟩; rcases h1 with ⟨_, hv1⟩ | ⟨x₁, hx1, hv1⟩
    · exact x₂.isLt.ne (hv2.trans hv1)
    · rcases Fin.ext (hv1.trans hv2.symm) with rfl
      exact Finset.disjoint_left.mp (D.disjoint_top_bot _ _) hx2 hx1
  · have hj_ne : (⟨c₁.1.2, hj1⟩ : Fin D.b) ≠ ⟨c₂.1.2, hj2⟩ := fun h ↦
      hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) (congrArg Fin.val h)))
    rcases h1 with ⟨_, hv1⟩ | ⟨x₁, hx1, hv1⟩ <;> rcases h2 with ⟨_, hv2⟩ | ⟨x₂, hx2, hv2⟩
    · exact hj_ne (Fin.ext (by dsimp; omega))
    · exact x₂.isLt.ne (hv2.trans hv1)
    · exact x₁.isLt.ne (hv1.trans hv2)
    · rcases Fin.ext (hv1.trans hv2.symm) with rfl
      exact Finset.disjoint_left.mp (D.disjoint_bot hj_ne) hx1 hx2

private lemma mem_exists_cellSetOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1))
    (z : Fin (Fintype.card ↥(twoRowRect D.b).cells + (n - 2 * D.b))) :
    ∃ c : ↥(twoRowRect D.b).cells, z ∈ cellSetOfDecomp n D c := by
  have hc := card_cells_twoRowRect_add (two_mul_b_add_sub hn D)
  rcases lt_or_eq_of_le (show z.val ≤ n - 1 by omega) with hlt | heq
  · rcases D.mem_top_or_bot ⟨z.val, hlt⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨rectCell D.b 0 j.val (Or.inl rfl) j.isLt, (mem_cellSetOfDecomp_iff n D _ z).mpr
        ⟨j.isLt, by simp only [rectCell, ↓reduceIte]; exact ⟨⟨z.val, hlt⟩, hj, rfl⟩⟩⟩
    · exact ⟨rectCell D.b 1 j.val (Or.inr rfl) j.isLt, (mem_cellSetOfDecomp_iff n D _ z).mpr
        ⟨j.isLt, by
          simp only [rectCell, Nat.one_ne_zero, ↓reduceIte]
          exact Or.inr ⟨⟨z.val, hlt⟩, hj, rfl⟩⟩⟩
  · have hb := D.hb
    exact ⟨rectCell D.b 1 (D.b - 1) (Or.inr rfl) (by omega), (mem_cellSetOfDecomp_iff n D _ z).mpr
      ⟨by dsimp [rectCell]; omega, by
        simp only [rectCell, Nat.one_ne_zero, ↓reduceIte]
        exact Or.inl ⟨by omega, heq⟩⟩⟩

private lemma max_lt_min_cellSetOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1))
    ⦃c₁ c₂ : ↥(twoRowRect D.b).cells⦄ (hlt : c₁ < c₂) :
    (cellSetOfDecomp n D c₁).max' (nonempty_cellSetOfDecomp hn D c₁) <
      (cellSetOfDecomp n D c₂).min' (nonempty_cellSetOfDecomp hn D c₂) := by
  refine (Finset.max'_lt_iff _ _).mpr fun z₁ hz1 ↦ (Finset.lt_min'_iff _ _).mpr fun z₂ hz2 ↦ ?_
  rw [mem_cellSetOfDecomp_iff] at hz1 hz2; rcases hz1 with ⟨hj1, h1⟩; rcases hz2 with ⟨hj2, h2⟩
  rcases SetValuedSYT.cell_lt_iff_ne_and_le.mp hlt with ⟨hne, _, hj_le⟩
  refine Fin.lt_def.mpr ?_
  rcases (mem_twoRow_iff le_rfl).mp c₁.2 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;>
    rcases (mem_twoRow_iff le_rfl).mp c₂.2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
    simp only [hr1, hr2, Nat.one_ne_zero, ↓reduceIte] at h1 h2
  · have hj_lt : (⟨c₁.1.2, hj1⟩ : Fin D.b) < ⟨c₂.1.2, hj2⟩ := lt_of_le_of_ne hj_le fun h ↦
      hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) (congrArg Fin.val h)))
    rcases h1 with ⟨x₁, hx1, hv1⟩; rcases h2 with ⟨x₂, hx2, hv2⟩
    simpa [hv1, hv2] using Fin.lt_def.mp (D.top_lt hj_lt x₁ hx1 x₂ hx2)
  · rcases h1 with ⟨x₁, hx1, hv1⟩; rcases h2 with ⟨_, hv2⟩ | ⟨x₂, hx2, hv2⟩
    · rw [← hv1, hv2]; exact x₁.isLt
    · rcases eq_or_lt_of_le (show (⟨c₁.1.2, hj1⟩ : Fin D.b) ≤ ⟨c₂.1.2, hj2⟩ from hj_le)
        with hjEq | hj_lt
      · rw [hjEq] at hx1; simpa [hv1, hv2] using Fin.lt_def.mp (D.max_top_lt_bot _ x₁ hx1 x₂ hx2)
      · obtain ⟨xm, hxm⟩ := D.top_nonempty ⟨c₂.1.2, hj2⟩
        have := (D.top_lt hj_lt x₁ hx1 xm hxm).trans (D.max_top_lt_bot _ xm hxm x₂ hx2)
        simpa [hv1, hv2] using Fin.lt_def.mp this
  · omega
  · have hj_lt : (⟨c₁.1.2, hj1⟩ : Fin D.b) < ⟨c₂.1.2, hj2⟩ := lt_of_le_of_ne hj_le fun h ↦
      hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) (congrArg Fin.val h)))
    have hlt1 : c₁.1.2 + 1 < D.b := by have := Fin.lt_def.mp hj_lt; dsimp at this; omega
    rcases h1 with ⟨hn1, _⟩ | ⟨x₁, hx1, hv1⟩
    · exact absurd hlt1 hn1
    · rcases h2 with ⟨_, hv2⟩ | ⟨x₂, hx2, hv2⟩
      · rw [← hv1, hv2]; exact x₁.isLt
      · simpa [hv1, hv2] using Fin.lt_def.mp (D.bot_lt hj_lt x₁ hx1 x₂ hx2)

private def tableauOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1)) :
    TwoRowRectFixedTotal n :=
  ⟨⟨D.b, n - 2 * D.b, D.hb, two_mul_b_add_sub hn D⟩,
    { toFun := cellSetOfDecomp n D
      nonempty_apply := nonempty_cellSetOfDecomp hn D
      pairwise_disjoint := disjoint_cellSetOfDecomp n D
      mem_exists := mem_exists_cellSetOfDecomp hn D
      max_lt_min := max_lt_min_cellSetOfDecomp hn D }⟩

private lemma decompOfTableau_tableauOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1)) :
    decompOfTableau hn (tableauOfDecomp hn D) = D := by
  refine ColDecomp.ext rfl (fun j ↦ Finset.ext fun x ↦ ?_) (fun j ↦ Finset.ext fun x ↦ ?_)
  · refine (mem_topBoxEntries hn (tableauOfDecomp hn D) ⟨j.val, j.isLt⟩ x).trans <|
      (mem_cellSetOfDecomp_iff n D (rectCell D.b 0 j.val (Or.inl rfl) j.isLt) _).trans ?_
    simp only [rectCell, ↓reduceIte, finCongr_symm, finCongr_apply, Fin.val_cast]
    exact ⟨by rintro ⟨_, y, hy, hEq⟩; exact Fin.ext hEq ▸ hy, fun hx ↦ ⟨j.isLt, x, hx, rfl⟩⟩
  · refine (mem_botBoxRemainingEntries hn (tableauOfDecomp hn D) ⟨j.val, j.isLt⟩ x).trans <|
      (mem_cellSetOfDecomp_iff n D (rectCell D.b 1 j.val (Or.inr rfl) j.isLt) _).trans ?_
    simp only [rectCell, Nat.one_ne_zero, ↓reduceIte, finCongr_symm, finCongr_apply, Fin.val_cast]
    exact ⟨by rintro ⟨_, ⟨_, hl⟩ | ⟨y, hy, hEq⟩⟩; exacts [absurd hl x.isLt.ne, Fin.ext hEq ▸ hy],
      fun hx ↦ ⟨j.isLt, Or.inr ⟨x, hx, rfl⟩⟩⟩

private lemma tableauOfDecomp_decompOfTableau {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    tableauOfDecomp hn (decompOfTableau hn T) = T := by
  rcases T with ⟨⟨b, k, hb, hbk⟩, S⟩
  obtain rfl : k = n - 2 * b := by omega
  let T₀ : TwoRowRectFixedTotal n := ⟨⟨b, n - 2 * b, hb, hbk⟩, S⟩
  have hc := card_cells_twoRowRect_add hbk
  have hlast := last_entry_mem_bottom_right (by omega) T₀
  have hS : ({ toFun := cellSetOfDecomp n (decompOfTableau hn T₀)
               nonempty_apply := nonempty_cellSetOfDecomp hn (decompOfTableau hn T₀)
               pairwise_disjoint := disjoint_cellSetOfDecomp n (decompOfTableau hn T₀)
               mem_exists := mem_exists_cellSetOfDecomp hn (decompOfTableau hn T₀)
               max_lt_min := max_lt_min_cellSetOfDecomp hn (decompOfTableau hn T₀) } :
      SetValuedSYT (twoRowRect b) (n - 2 * b)) = S := by
    refine SetValuedLinearExtension.ext fun c ↦ Finset.ext fun z ↦
      (mem_cellSetOfDecomp_iff n (decompOfTableau hn T₀) c z).trans ?_
    have hz_lt : z.val < n := by have := z.isLt; omega
    rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨hr, hj⟩ | ⟨hr, hj⟩
    · simp only [hr, ↓reduceIte]
      have hc0 : (⟨(0, (⟨c.1.2, hj⟩ : Fin b).val),
          (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, hj⟩)⟩ : ↥(twoRowRect b).cells) = c :=
        Subtype.ext (Prod.ext hr.symm rfl)
      refine ⟨fun ⟨_, x, hx, hxz⟩ ↦ ?_, fun hz ↦ ?_⟩
      · have hx' := (mem_topBoxEntries hn T₀ ⟨c.1.2, hj⟩ x).mp hx
        change (finCongr hc).symm ⟨x.val, _⟩ ∈ S _ at hx'
        rwa [show (finCongr hc).symm ⟨x.val, by omega⟩ = z from Fin.ext hxz, hc0] at hx'
      · have hne : z.val ≠ n - 1 := fun hv ↦ Finset.disjoint_left.mp (S.pairwise_disjoint fun h ↦
          by have := congrArg (fun u ↦ u.1.1) h
             dsimp only [rectCell] at this
             rw [hr] at this
             omega) hz
          ((Fin.ext hv : z = boxFin hbk (n - 1) (by omega)) ▸ hlast)
        refine ⟨hj, ⟨z.val, by omega⟩, (mem_topBoxEntries hn T₀ ⟨c.1.2, hj⟩ _).mpr ?_, rfl⟩
        change (finCongr hc).symm ⟨z.val, _⟩ ∈ S _
        rw [show ((finCongr hc).symm ⟨z.val, by omega⟩ :
            Fin (Fintype.card ↥(twoRowRect b).cells + (n - 2 * b))) = z from Fin.ext rfl, hc0]
        exact hz
    · simp only [hr, Nat.one_ne_zero, ↓reduceIte]
      have hc1 : (⟨(1, (⟨c.1.2, hj⟩ : Fin b).val),
          (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨rfl, hj⟩)⟩ : ↥(twoRowRect b).cells) = c :=
        Subtype.ext (Prod.ext hr.symm rfl)
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨_, ⟨hnlt, hzv⟩ | ⟨x, hx, hxz⟩⟩
        · have hdb : (decompOfTableau hn T₀).b = b := rfl
          have hnum : T₀.numCols = b := rfl
          have hj_eq : c.1.2 = b - 1 := by omega
          have hc_eq : rectCell T₀.numCols 1 (T₀.numCols - 1) (Or.inr rfl)
              (by omega) = c :=
            Subtype.ext (Prod.ext hr.symm (by dsimp [rectCell]; omega))
          change z ∈ S c
          rw [show z = boxFin hbk (n - 1) (by omega) from Fin.ext hzv]
          convert hlast
          exact hc_eq.symm
        · have hx' := (mem_botBoxRemainingEntries hn T₀ ⟨c.1.2, hj⟩ x).mp hx
          change (finCongr hc).symm ⟨x.val, _⟩ ∈ S _ at hx'
          rwa [show (finCongr hc).symm ⟨x.val, by omega⟩ = z from Fin.ext hxz, hc1] at hx'
      · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hz_lt) with hltz | heqz
        · refine ⟨hj, Or.inr ⟨⟨z.val, hltz⟩,
            (mem_botBoxRemainingEntries hn T₀ ⟨c.1.2, hj⟩ _).mpr ?_, rfl⟩⟩
          change (finCongr hc).symm ⟨z.val, _⟩ ∈ S _
          rw [show ((finCongr hc).symm ⟨z.val, by omega⟩ :
              Fin (Fintype.card ↥(twoRowRect b).cells + (n - 2 * b))) = z from Fin.ext rfl, hc1]
          exact hz
        · refine ⟨hj, Or.inl ⟨fun hlt1 ↦ ?_, heqz⟩⟩
          exact Finset.disjoint_left.mp (S.pairwise_disjoint fun h ↦ by
            have := congrArg (fun u ↦ u.1.2) h
            have hnum : T₀.numCols = b := rfl
            dsimp [decompOfTableau, T₀, rectCell] at hlt1 this
            omega)
            hz ((Fin.ext heqz : z = boxFin hbk (n - 1) (by omega)) ▸ hlast)
  exact Sigma.ext rfl (heq_of_eq hS)

private def decompEquivTableau {n : ℕ} (hn : 2 ≤ n) :
    TwoRowRectFixedTotal n ≃ ColDecomp (n - 1) where
  toFun := decompOfTableau hn; invFun := tableauOfDecomp hn
  left_inv := tableauOfDecomp_decompOfTableau hn; right_inv := decompOfTableau_tableauOfDecomp hn

/-! ### Forward word map `permOfDecomp` and its properties -/

private def colBlock {N : ℕ} (D : ColDecomp N) (j : Fin D.b) : List (Fin N) :=
  let M := (D.top j).max' (D.top_nonempty j)
  ((D.top j).erase M).sort (· ≤ ·) ++ (D.bot j).sort (· ≤ ·) ++ [M]

private def wordOfDecomp {N : ℕ} (D : ColDecomp N) : List (Fin N) :=
  (List.finRange D.b).flatMap (colBlock D)

private lemma mem_colBlock_iff {N : ℕ} (D : ColDecomp N) (j : Fin D.b) (x : Fin N) :
    x ∈ colBlock D j ↔ x ∈ D.top j ∨ x ∈ D.bot j := by
  simp only [colBlock, List.mem_append, Finset.mem_sort, Finset.mem_erase, List.mem_singleton]
  exact ⟨by rintro ((⟨_, hx⟩ | hx) | rfl); exacts [Or.inl hx, Or.inr hx,
      Or.inl (Finset.max'_mem _ _)],
    fun h ↦ h.elim (fun hx ↦ if hEq : x = (D.top j).max' (D.top_nonempty j)
      then Or.inr hEq else Or.inl (Or.inl ⟨hEq, hx⟩)) (fun hx ↦ Or.inl (Or.inr hx))⟩

private lemma nodup_wordOfDecomp {N : ℕ} (D : ColDecomp N) : (wordOfDecomp D).Nodup := by
  rw [wordOfDecomp, List.nodup_flatMap]
  refine ⟨fun j _ ↦ ?_, (List.nodup_finRange D.b).imp fun {j₁ j₂} hne x hx1 hx2 ↦ ?_⟩
  · set M := (D.top j).max' (D.top_nonempty j)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨Finset.sort_nodup _ _,
      Finset.sort_nodup _ _, fun x hx1 y hx2 hEq ↦ ?_⟩, List.nodup_singleton M,
      fun x hx y hM hEq ↦ ?_⟩
    · subst hEq; rw [Finset.mem_sort, Finset.mem_erase] at hx1; rw [Finset.mem_sort] at hx2
      exact Finset.disjoint_left.mp (D.disjoint_top_bot j j) hx1.2 hx2
    · subst hEq; rw [List.mem_singleton.mp hM] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact ((Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hx1)).1) rfl
      · exact Finset.disjoint_left.mp (D.disjoint_top_bot j j) (Finset.max'_mem _ _)
          ((Finset.mem_sort (· ≤ ·)).mp hx2)
  · rcases (mem_colBlock_iff D j₁ x).mp hx1 with h1 | h1 <;>
      rcases (mem_colBlock_iff D j₂ x).mp hx2 with h2 | h2
    · exact Finset.disjoint_left.mp (D.disjoint_top hne) h1 h2
    · exact Finset.disjoint_left.mp (D.disjoint_top_bot j₁ j₂) h1 h2
    · exact Finset.disjoint_left.mp (D.disjoint_top_bot j₂ j₁) h2 h1
    · exact Finset.disjoint_left.mp (D.disjoint_bot hne) h1 h2

private lemma length_wordOfDecomp {N : ℕ} (D : ColDecomp N) : (wordOfDecomp D).length = N := by
  have hmem : ∀ x : Fin N, x ∈ wordOfDecomp D := fun x ↦ List.mem_flatMap.mpr <|
    (D.mem_top_or_bot x).elim
      (fun ⟨j, hj⟩ ↦ ⟨j, List.mem_finRange j, (mem_colBlock_iff D j x).mpr (Or.inl hj)⟩)
      (fun ⟨j, hj⟩ ↦ ⟨j, List.mem_finRange j, (mem_colBlock_iff D j x).mpr (Or.inr hj)⟩)
  simpa using ((List.perm_ext_iff_of_nodup (nodup_wordOfDecomp D) (List.nodup_finRange N)).mpr
    fun x ↦ ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ hmem x⟩).length_eq

private def isTopElem {N : ℕ} (D : ColDecomp N) (x : Fin N) : Prop := ∃ j : Fin D.b, x ∈ D.top j

private lemma not_isTopElem_iff {N : ℕ} (D : ColDecomp N) (x : Fin N) :
    ¬ isTopElem D x ↔ ∃ j : Fin D.b, x ∈ D.bot j :=
  ⟨fun hn ↦ (D.mem_top_or_bot x).resolve_left hn,
    fun ⟨j₂, hj2⟩ ⟨j₁, hj1⟩ ↦ Finset.disjoint_left.mp (D.disjoint_top_bot j₁ j₂) hj1 hj2⟩

private def AlphaRel {N : ℕ} (D : ColDecomp N) (x y : Fin N) : Prop :=
  (isTopElem D x → x < y) ∧ (¬ isTopElem D x → ¬ isTopElem D y → x < y)

private lemma pairwise_flatMap_of_pairwise {α β : Type*} {R : β → β → Prop} {xs : List α}
    {f : α → List β} (h1 : ∀ a ∈ xs, (f a).Pairwise R)
    (h2 : xs.Pairwise fun a₁ a₂ ↦ ∀ x ∈ f a₁, ∀ y ∈ f a₂, R x y) :
    (xs.flatMap f).Pairwise R := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rcases List.pairwise_cons.mp h2 with ⟨hhead, htail⟩
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨h1 a (List.mem_cons_self ..), ih (fun b hb ↦ h1 b (List.mem_cons_of_mem _ hb)) htail,
      fun x hx y hy ↦ ?_⟩
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩; exact hhead b hb x hx y hyb

private lemma pairwise_wordOfDecomp {N : ℕ} (D : ColDecomp N) :
    (wordOfDecomp D).Pairwise (AlphaRel D) := by
  refine pairwise_flatMap_of_pairwise (fun j _ ↦ ?_) ?_
  · set M := (D.top j).max' (D.top_nonempty j)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨
      ((D.top j).erase M).sortedLT_sort.pairwise.imp fun h ↦ ⟨fun _ ↦ h, fun _ _ ↦ h⟩,
      (D.bot j).sortedLT_sort.pairwise.imp fun h ↦ ⟨fun _ ↦ h, fun _ _ ↦ h⟩,
      fun x hx y hy ↦ ?_⟩, List.pairwise_singleton _ M, fun x hx y hy ↦ ?_⟩
    · rw [Finset.mem_sort, Finset.mem_erase] at hx; rw [Finset.mem_sort] at hy
      exact ⟨fun _ ↦ D.max_top_lt_bot j x hx.2 y hy, fun _ _ ↦ D.max_top_lt_bot j x hx.2 y hy⟩
    · rw [List.mem_singleton.mp hy]
      rcases List.mem_append.mp hx with hxA | hxB
      · rw [Finset.mem_sort, Finset.mem_erase] at hxA
        have hlt : x < M := lt_of_le_of_ne (Finset.le_max' _ x hxA.2) hxA.1
        exact ⟨fun _ ↦ hlt, fun _ _ ↦ hlt⟩
      · rw [Finset.mem_sort] at hxB
        exact ⟨fun h ↦ absurd h ((not_isTopElem_iff D x).mpr ⟨j, hxB⟩),
          fun _ hnM ↦ absurd ⟨j, Finset.max'_mem _ _⟩ hnM⟩
  · have hlt_finRange : (List.finRange D.b).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i k _ _ hik ↦ by simpa [List.getElem_finRange] using hik
    refine hlt_finRange.imp fun {j₁ j₂} hj x hx y hy ↦ ?_
    rcases (mem_colBlock_iff D j₁ x).mp hx with hxT | hxB
    · have hxy : x < y := by
        rcases (mem_colBlock_iff D j₂ y).mp hy with hyT | hyB
        · exact D.top_lt hj x hxT y hyT
        · obtain ⟨xm, hxm⟩ := D.top_nonempty j₂
          exact (D.top_lt hj x hxT xm hxm).trans (D.max_top_lt_bot j₂ xm hxm y hyB)
      exact ⟨fun _ ↦ hxy, fun _ _ ↦ hxy⟩
    · refine ⟨fun h ↦ absurd h ((not_isTopElem_iff D x).mpr ⟨j₁, hxB⟩), fun _ hny ↦ ?_⟩
      rcases (mem_colBlock_iff D j₂ y).mp hy with hyT | hyB
      · exact absurd ⟨j₂, hyT⟩ hny
      · exact D.bot_lt hj x hxB y hyB

private noncomputable def permOfDecomp {N : ℕ} (D : ColDecomp N) : Equiv.Perm (Fin N) :=
  let L := wordOfDecomp D
  have hlen : L.length = N := length_wordOfDecomp D
  Equiv.ofBijective (fun i : Fin N ↦ L[i.val]'(by omega))
    (Finite.injective_iff_bijective.mp fun _ _ hij ↦
      Fin.ext (((nodup_wordOfDecomp D).getElem_inj_iff).mp hij))

private lemma permOfDecomp_apply {N : ℕ} (D : ColDecomp N) (i : Fin N) :
    permOfDecomp D i = (wordOfDecomp D)[i.val]'(by rw [length_wordOfDecomp]; exact i.isLt) := by
  simp [permOfDecomp]

private lemma ofFn_permOfDecomp {N : ℕ} (D : ColDecomp N) :
    List.ofFn (permOfDecomp D) = wordOfDecomp D :=
  List.ext_getElem (by simp [length_wordOfDecomp]) fun _ _ _ ↦ by simp [permOfDecomp_apply]

private lemma getElem?_mid {α : Type*} (l₁ l₂ : List α) (a : α) :
    (l₁ ++ a :: l₂)[l₁.length]? = some a := by simp

private lemma isRightToLeftMin_permOfDecomp_iff {N : ℕ} (D : ColDecomp N) (p : Fin N) :
    IsRightToLeftMin (permOfDecomp D) p ↔ isTopElem D (permOfDecomp D p) := by
  have hpw := List.pairwise_iff_getElem.mp (pairwise_wordOfDecomp D)
  have hlen := length_wordOfDecomp D
  refine ⟨fun hmin ↦ ?_, fun htop ↦ (isRightToLeftMin_def _ _).mpr fun q hpq ↦
    (hpw p.val q.val (by omega) (by omega) (Fin.lt_def.mp hpq)).1 htop⟩
  by_contra hntop; obtain ⟨j, hj⟩ := (not_isTopElem_iff D _).mp hntop
  set x := permOfDecomp D p; let M := (D.top j).max' (D.top_nonempty j)
  obtain ⟨as, bs, hab⟩ := List.append_of_mem (List.mem_finRange j)
  obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hj)
  set pre1 := as.flatMap (colBlock D) ++ ((D.top j).erase M).sort (· ≤ ·) ++ u₁
  set pre2 := pre1 ++ (x :: u₂)
  have hW1 : wordOfDecomp D = pre1 ++ x :: (u₂ ++ M :: bs.flatMap (colBlock D)) := by
    rw [wordOfDecomp, hab, List.flatMap_append, List.flatMap_cons]; dsimp [colBlock]
    rw [show (D.bot j).sort (· ≤ ·) = u₁ ++ x :: u₂ from hu]; simp [pre1, M, List.append_assoc]
  have hW2 : wordOfDecomp D = pre2 ++ M :: bs.flatMap (colBlock D) := by
    rw [hW1]; simp [pre2, List.append_assoc]
  obtain ⟨hlt1, hv1⟩ := List.getElem?_eq_some_iff.mp (hW1 ▸ getElem?_mid _ _ x)
  obtain ⟨hlt2, hv2⟩ := List.getElem?_eq_some_iff.mp (hW2 ▸ getElem?_mid _ _ M)
  have hp1 : permOfDecomp D ⟨pre1.length, by omega⟩ = x := by rw [permOfDecomp_apply]; exact hv1
  have hp_eq : p = ⟨pre1.length, by omega⟩ := (permOfDecomp D).injective hp1.symm
  have hq : permOfDecomp D ⟨pre2.length, by omega⟩ = M := by rw [permOfDecomp_apply]; exact hv2
  have hlt_pq : p < ⟨pre2.length, by omega⟩ := by
    change p.val < pre2.length
    rw [congrArg Fin.val hp_eq]; simp only [pre2, List.length_append, List.length_cons]; omega
  have hlt := (isRightToLeftMin_def _ _).mp hmin ⟨pre2.length, by omega⟩ hlt_pq; rw [hq] at hlt
  exact lt_asymm hlt (D.max_top_lt_bot j M (Finset.max'_mem _ _) x hj)

private lemma rightToLeftMinValues_permOfDecomp {N : ℕ} (D : ColDecomp N) :
    rightToLeftMinValues (permOfDecomp D) = Finset.univ.biUnion D.top := by
  ext x; rw [mem_rightToLeftMinValues, isRightToLeftMin_permOfDecomp_iff, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]; simp [isTopElem]

private lemma is321Avoiding_permOfDecomp {N : ℕ} (D : ColDecomp N) :
    Is321Avoiding (permOfDecomp D) := by
  rw [is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions]
  have hpw := List.pairwise_iff_getElem.mp (pairwise_wordOfDecomp D)
  have hlen := length_wordOfDecomp D
  intro p hp q hq hpq
  have hnp : ¬ isTopElem D (permOfDecomp D p) := by
    rw [← isRightToLeftMin_permOfDecomp_iff]; simpa [mem_rightToLeftMinPositions] using hp
  have hnq : ¬ isTopElem D (permOfDecomp D q) := by
    rw [← isRightToLeftMin_permOfDecomp_iff]; simpa [mem_rightToLeftMinPositions] using hq
  exact (hpw p.val q.val (by omega) (by omega) hpq).2 hnp hnq

private lemma eq_of_pairwise_lt_ext {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr hm).eq_of_pairwise
    (fun _ _ _ _ hlt hgt ↦ absurd hlt (not_lt_of_gt hgt)) h1 h2

private def topMax {N : ℕ} (D : ColDecomp N) (j : Fin D.b) : Fin N :=
  (D.top j).max' (D.top_nonempty j)

private def prefixLen {N : ℕ} (D : ColDecomp N) (j : Fin D.b) : ℕ :=
  (((List.finRange D.b).take j.val).flatMap (colBlock D)).length

private lemma wordOfDecomp_split {N : ℕ} (D : ColDecomp N) (j : Fin D.b) :
    wordOfDecomp D = ((List.finRange D.b).take j.val).flatMap (colBlock D) ++ colBlock D j ++
      ((List.finRange D.b).drop (j.val + 1)).flatMap (colBlock D) := by
  have hfr : List.finRange D.b =
      (List.finRange D.b).take j.val ++ j :: (List.finRange D.b).drop (j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange D.b)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp)]; simp
  conv_lhs => rw [wordOfDecomp, hfr]
  simp [List.append_assoc]

private lemma length_colBlock_pos {N : ℕ} (D : ColDecomp N) (j : Fin D.b) :
    1 ≤ (colBlock D j).length := by simp [colBlock]; omega

private lemma prefixLen_add_length_le {N : ℕ} (D : ColDecomp N) (j : Fin D.b) :
    prefixLen D j + (colBlock D j).length ≤ N := by
  have h := congrArg List.length (wordOfDecomp_split D j)
  rw [length_wordOfDecomp] at h; simp only [List.length_append] at h; dsimp [prefixLen]; omega

private def endPos {N : ℕ} (D : ColDecomp N) (j : Fin D.b) : Fin N :=
  ⟨prefixLen D j + (colBlock D j).length - 1, by
    have := length_colBlock_pos D j; have := prefixLen_add_length_le D j; omega⟩

private lemma permOfDecomp_endPos {N : ℕ} (D : ColDecomp N) (j : Fin D.b) :
    permOfDecomp D (endPos D j) = topMax D j := by
  set init := ((D.top j).erase (topMax D j)).sort (· ≤ ·) ++ (D.bot j).sort (· ≤ ·)
  have hcb : colBlock D j = init ++ [topMax D j] := rfl
  have hW : wordOfDecomp D =
      (((List.finRange D.b).take j.val).flatMap (colBlock D) ++ init) ++
        topMax D j :: ((List.finRange D.b).drop (j.val + 1)).flatMap (colBlock D) := by
    rw [wordOfDecomp_split D j, hcb]; simp [List.append_assoc]
  have hidx : (((List.finRange D.b).take j.val).flatMap (colBlock D) ++ init).length =
      (endPos D j).val := by
    have hlen : (colBlock D j).length = init.length + 1 := by simp [hcb]
    simp only [List.length_append]; dsimp [endPos, prefixLen]; omega
  obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp
    (hW ▸ hidx ▸ getElem?_mid _ _ (topMax D j) : (wordOfDecomp D)[(endPos D j).val]? = _)
  rw [permOfDecomp_apply]; exact hval

private lemma prefixLen_add_le_prefixLen {N : ℕ} (D : ColDecomp N) {j₁ j₂ : Fin D.b}
    (hlt : j₁ < j₂) : prefixLen D j₁ + (colBlock D j₁).length ≤ prefixLen D j₂ := by
  have hj : j₁.val + 1 + (j₂.val - (j₁.val + 1)) = j₂.val := by
    have := Fin.lt_def.mp hlt; omega
  have htake : (List.finRange D.b).take j₂.val = (List.finRange D.b).take j₁.val ++ [j₁] ++
      ((List.finRange D.b).drop (j₁.val + 1)).take (j₂.val - (j₁.val + 1)) := by
    rw [← hj, List.take_add, List.take_add_one, List.getElem?_eq_getElem (by simp),
      List.getElem_finRange]
    simp [List.append_assoc]
  dsimp [prefixLen]; rw [htake]; simp

private lemma strictMono_endPos {N : ℕ} (D : ColDecomp N) : StrictMono (endPos D) := fun j₁ j₂ h ↦
  Fin.lt_def.mpr (by have := prefixLen_add_le_prefixLen D h; have := length_colBlock_pos D j₁
                     have := length_colBlock_pos D j₂; dsimp only [endPos]; omega)

private lemma mem_colBlock_iff_endPos {N : ℕ} (D : ColDecomp N) (j : Fin D.b) (x : Fin N) :
    x ∈ colBlock D j ↔ (permOfDecomp D).symm x ≤ endPos D j ∧
      ∀ i : Fin D.b, i < j → endPos D i < (permOfDecomp D).symm x := by
  have hbounds : ∀ (k : Fin D.b) {y : Fin N}, y ∈ colBlock D k →
      prefixLen D k ≤ ((permOfDecomp D).symm y).val ∧
        ((permOfDecomp D).symm y).val ≤ (endPos D k).val := fun k y hy ↦ by
    obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem hy
    set pre := ((List.finRange D.b).take k.val).flatMap (colBlock D) ++ u₁
    have hW : wordOfDecomp D = pre ++ y ::
        (u₂ ++ ((List.finRange D.b).drop (k.val + 1)).flatMap (colBlock D)) := by
      rw [wordOfDecomp_split D k, hu]; simp [pre, List.append_assoc]
    obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp (hW ▸ getElem?_mid _ _ y)
    have hltN : pre.length < N := Nat.lt_of_lt_of_eq hlt (length_wordOfDecomp D)
    have hp : permOfDecomp D ⟨pre.length, hltN⟩ = y := by rw [permOfDecomp_apply]; exact hval
    have hinv : (permOfDecomp D).symm y = ⟨pre.length, hltN⟩ :=
      (Equiv.symm_apply_eq (permOfDecomp D)).mpr hp.symm
    have hlen : (colBlock D k).length = u₁.length + 1 + u₂.length := by simp [hu]; omega
    rw [hinv]; simp only [pre, List.length_append]; dsimp [prefixLen, endPos]; omega
  refine ⟨fun hx ↦ ⟨Fin.le_def.mpr (hbounds j hx).2, fun i hij ↦ Fin.lt_def.mpr ?_⟩,
    fun ⟨hle, hgt⟩ ↦ ?_⟩
  · have := prefixLen_add_le_prefixLen D hij; have := length_colBlock_pos D i
    have := (hbounds j hx).1; dsimp [endPos]; omega
  · obtain ⟨k, -, hxk⟩ := List.mem_flatMap.mp <| (D.mem_top_or_bot x).elim
      (fun ⟨k, hk⟩ ↦ List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        (mem_colBlock_iff D k x).mpr (Or.inl hk)⟩)
      (fun ⟨k, hk⟩ ↦ List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        (mem_colBlock_iff D k x).mpr (Or.inr hk)⟩)
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact absurd (hgt k hkj) (not_lt_of_ge (Fin.le_def.mpr (hbounds k hxk).2))
    · exact hxk
    · have := prefixLen_add_le_prefixLen D hjk; have := length_colBlock_pos D j
      have := (hbounds k hxk).1; have hle_v : ((permOfDecomp D).symm x).val ≤
        prefixLen D j + (colBlock D j).length - 1 := Fin.le_def.mp hle
      omega

private lemma endPos_last {N : ℕ} (hN : 1 ≤ N) (D : ColDecomp N) :
    endPos D ⟨D.b - 1, by have := D.hb; omega⟩ = ⟨N - 1, by omega⟩ := by
  let jLast : Fin D.b := ⟨D.b - 1, by have := D.hb; omega⟩
  have hdrop : (List.finRange D.b).drop (jLast.val + 1) = [] := by
    have : jLast.val + 1 = (List.finRange D.b).length := by simp [jLast]; have := D.hb; omega
    rw [this, List.drop_length]
  have hlen := congrArg List.length (wordOfDecomp_split D jLast)
  rw [length_wordOfDecomp, hdrop] at hlen; simp only [List.flatMap_nil, List.append_nil,
    List.length_append] at hlen
  change N = prefixLen D jLast + (colBlock D jLast).length at hlen
  dsimp only [jLast] at hlen; ext; dsimp [endPos]; omega

private lemma mem_innerValleys_permOfDecomp_iff {N : ℕ} (D : ColDecomp N) (q : Fin N) :
    q ∈ innerValleys (permOfDecomp D) ↔
      ∃ j : Fin D.b, j.val + 1 < D.b ∧ q = endPos D j := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt q.isLt)
  rw [mem_innerValleys, (is321Avoiding_permOfDecomp D).isInnerValley_iff]
  constructor
  · rintro ⟨h0, h1, hq_min, hprev_nmin⟩
    obtain ⟨j, hj_bot⟩ := (not_isTopElem_iff D _).mp
      (mt (isRightToLeftMin_permOfDecomp_iff D _).mpr hprev_nmin)
    set y := permOfDecomp D ⟨q.val - 1, by omega⟩
    obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hj_bot)
    set pre := ((List.finRange D.b).take j.val).flatMap (colBlock D) ++
      ((D.top j).erase (topMax D j)).sort (· ≤ ·) ++ u₁
    have hW : wordOfDecomp D = pre ++ y ::
        (u₂ ++ topMax D j :: ((List.finRange D.b).drop (j.val + 1)).flatMap (colBlock D)) := by
      rw [wordOfDecomp_split D j]; dsimp [colBlock, topMax]; rw [hu]
      simp [pre, topMax, List.append_assoc]
    obtain ⟨hlt_pre, hval_pre⟩ := List.getElem?_eq_some_iff.mp (hW ▸ getElem?_mid _ _ y)
    have hltN : pre.length < N := Nat.lt_of_lt_of_eq hlt_pre (length_wordOfDecomp D)
    have hp_eq : (⟨pre.length, hltN⟩ : Fin N) = ⟨q.val - 1, by omega⟩ :=
      (permOfDecomp D).injective (by rw [permOfDecomp_apply]; exact hval_pre)
    have hpre_len : pre.length = q.val - 1 := congrArg Fin.val hp_eq
    cases u₂ with
    | cons z u₂' =>
      have hW' : wordOfDecomp D = (pre ++ [y]) ++ z ::
          (u₂' ++ topMax D j :: ((List.finRange D.b).drop (j.val + 1)).flatMap (colBlock D)) := by
        rw [hW]; simp [List.append_assoc]
      have hlen_z : (pre ++ [y]).length = q.val := by simp [hpre_len]; omega
      obtain ⟨_, hval_z⟩ := List.getElem?_eq_some_iff.mp
        (hW' ▸ hlen_z ▸ getElem?_mid _ _ z : (wordOfDecomp D)[q.val]? = _)
      have hz_bot : z ∈ D.bot j := (Finset.mem_sort (· ≤ ·)).mp
        (hu ▸ List.mem_append_right _ (List.mem_cons_of_mem y (List.mem_cons_self ..)))
      exact absurd ((show permOfDecomp D q = z by rw [permOfDecomp_apply]; exact hval_z) ▸
        (isRightToLeftMin_permOfDecomp_iff D q).mp hq_min) ((not_isTopElem_iff D z).mpr ⟨j, hz_bot⟩)
    | nil =>
      have hcb_len : (colBlock D j).length =
          (((D.top j).erase (topMax D j)).sort (· ≤ ·)).length + u₁.length + 2 := by
        dsimp [colBlock, topMax]; rw [hu]; simp; omega
      have hq_end : q = endPos D j := by
        ext; simp only [pre, List.length_append] at hpre_len; dsimp [endPos, prefixLen]; omega
      refine ⟨j, by_contra fun hnlt ↦ ?_, hq_end⟩
      have hj_eq : j = ⟨D.b - 1, by have := D.hb; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, endPos_last hN D] at hq_end
      have := congrArg Fin.val hq_end; dsimp at this; omega
  · rintro ⟨j, hj, rfl⟩
    have hb_ne : ((D.bot j).sort (· ≤ ·)) ≠ [] := fun h ↦ by
      obtain ⟨x, hx⟩ := D.bot_nonempty j hj; simpa [h] using (Finset.mem_sort (· ≤ ·)).mpr hx
    set u₁ := ((D.bot j).sort (· ≤ ·)).dropLast; set y := ((D.bot j).sort (· ≤ ·)).getLast hb_ne
    have hu : (D.bot j).sort (· ≤ ·) = u₁ ++ [y] := (List.dropLast_append_getLast hb_ne).symm
    set pre := ((List.finRange D.b).take j.val).flatMap (colBlock D) ++
      ((D.top j).erase (topMax D j)).sort (· ≤ ·) ++ u₁
    have hW : wordOfDecomp D = pre ++ y :: topMax D j ::
        ((List.finRange D.b).drop (j.val + 1)).flatMap (colBlock D) := by
      rw [wordOfDecomp_split D j]; dsimp [colBlock, topMax]; rw [hu]
      simp [pre, topMax, List.append_assoc]
    have hcb_len : (colBlock D j).length =
        (((D.top j).erase (topMax D j)).sort (· ≤ ·)).length + u₁.length + 2 := by
      dsimp [colBlock, topMax]; rw [hu]; simp; omega
    have hpre_eq : pre.length + 1 = (endPos D j).val := by
      simp only [pre, List.length_append]; dsimp [endPos, prefixLen]; omega
    have hlt_last : endPos D j < endPos D ⟨D.b - 1, by have := D.hb; omega⟩ :=
      strictMono_endPos D (Fin.mk_lt_mk.mpr (by omega))
    rw [endPos_last hN D] at hlt_last
    obtain ⟨_, hval_y⟩ := List.getElem?_eq_some_iff.mp (hW ▸
      (show pre.length = (endPos D j).val - 1 by omega) ▸ getElem?_mid _ _ y :
      (wordOfDecomp D)[(endPos D j).val - 1]? = _)
    refine ⟨by omega, by have := Fin.lt_def.mp hlt_last; dsimp at this; omega, ?_, ?_⟩
    · rw [isRightToLeftMin_permOfDecomp_iff, permOfDecomp_endPos]; exact ⟨j, Finset.max'_mem _ _⟩
    · rw [isRightToLeftMin_permOfDecomp_iff,
        show permOfDecomp D ⟨(endPos D j).val - 1, _⟩ = y by rw [permOfDecomp_apply]; exact hval_y]
      exact (not_isTopElem_iff D y).mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hb_ne)⟩

private lemma card_innerValleys_permOfDecomp {N : ℕ} (D : ColDecomp N) :
    (innerValleys (permOfDecomp D)).card = D.b - 1 := by
  have himg : innerValleys (permOfDecomp D) =
      (Finset.univ.filter fun j : Fin D.b ↦ j.val + 1 < D.b).image (endPos D) := by
    ext q; rw [mem_innerValleys_permOfDecomp_iff]; simp [eq_comm]
  rw [himg, Finset.card_image_of_injective _ (strictMono_endPos D).injective, card_lt_sub_one_fin]

private lemma permOfDecomp_injective {N : ℕ} : Function.Injective (permOfDecomp (N := N)) := by
  intro D₁ D₂ hEq
  obtain ⟨x₀, _⟩ := D₁.top_nonempty ⟨0, D₁.hb⟩
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt x₀.isLt)
  have hins : ∀ D : ColDecomp N,
      insert ⟨N - 1, by omega⟩ (innerValleys (permOfDecomp D)) = Finset.univ.image (endPos D) := by
    intro D; ext q
    simp only [Finset.mem_insert, mem_innerValleys_permOfDecomp_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rintro (rfl | ⟨j, _, rfl⟩)
      · exact ⟨⟨D.b - 1, by have := D.hb; omega⟩, endPos_last hN D⟩
      · exact ⟨j, rfl⟩
    · by_cases hlt : j.val + 1 < D.b
      · exact Or.inr ⟨j, hlt, hj.symm⟩
      · have hj_eq : j = ⟨D.b - 1, by have := D.hb; omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hj, hj_eq, endPos_last hN D]; exact Or.inl rfl
  have himg_eq : Finset.univ.image (endPos D₁) = Finset.univ.image (endPos D₂) := by
    rw [← hins D₁, ← hins D₂, hEq]
  have hb : D₁.b = D₂.b := by
    have hc1 := Finset.card_image_of_injective Finset.univ (strictMono_endPos D₁).injective
    have hc2 := Finset.card_image_of_injective Finset.univ (strictMono_endPos D₂).injective
    rw [himg_eq, hc2, Finset.card_univ, Fintype.card_fin] at hc1; simpa using hc1.symm
  have hend : ∀ j : Fin D₁.b, endPos D₁ j = endPos D₂ (finCongr hb j) := by
    have hpw (D : ColDecomp N) : ((List.finRange D.b).map (endPos D)).Pairwise (· < ·) :=
      List.pairwise_map.mpr ((List.pairwise_iff_getElem.mpr fun i k _ _ hik ↦ Fin.lt_def.mpr
        (by simpa [List.getElem_finRange] using hik)).imp fun hlt ↦ strictMono_endPos D hlt)
    have hlist := eq_of_pairwise_lt_ext (hpw D₁) (hpw D₂)
      fun q ↦ by simpa using iff_of_eq (congrArg (q ∈ ·) himg_eq)
    intro j; have hg := congrArg (·[j.val]?) hlist
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp [← hb]),
      Option.some.injEq] at hg
    simp only [List.getElem_map, List.getElem_finRange] at hg
    exact hg.trans (congrArg (endPos D₂) (Fin.ext rfl))
  have hcb : ∀ j : Fin D₁.b, ∀ x : Fin N, x ∈ colBlock D₁ j ↔ x ∈ colBlock D₂ (finCongr hb j) :=
    fun j x ↦ by
      rw [mem_colBlock_iff_endPos D₁ j x, mem_colBlock_iff_endPos D₂ (finCongr hb j) x, hEq, hend j]
      refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have h1 := h ((finCongr hb).symm i) (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hi))
        rwa [hend, Equiv.apply_symm_apply] at h1
      · simpa [hend] using h (finCongr hb i) (Fin.lt_def.mpr (Fin.lt_def.mp hi))
  have htop_elem : ∀ x : Fin N, isTopElem D₁ x ↔ isTopElem D₂ x := fun x ↦ by
    have hrtl := congrArg (x ∈ ·) ((rightToLeftMinValues_permOfDecomp D₁).symm.trans
      (hEq ▸ rightToLeftMinValues_permOfDecomp D₂))
    simpa only [isTopElem, Finset.mem_biUnion, Finset.mem_univ, true_and] using iff_of_eq hrtl
  refine ColDecomp.ext hb (fun j ↦ Finset.ext fun x ↦ ?_) (fun j ↦ Finset.ext fun x ↦ ?_)
  · refine ⟨fun hx ↦ ((mem_colBlock_iff D₂ _ x).mp ((hcb j x).mp ((mem_colBlock_iff D₁ j x).mpr
      (Or.inl hx)))).resolve_right fun h ↦
      ((not_isTopElem_iff D₂ x).mpr ⟨_, h⟩) ((htop_elem x).mp ⟨j, hx⟩),
    fun hx ↦ ((mem_colBlock_iff D₁ j x).mp ((hcb j x).mpr ((mem_colBlock_iff D₂ _ x).mpr
      (Or.inl hx)))).resolve_right fun h ↦
      ((not_isTopElem_iff D₁ x).mpr ⟨j, h⟩) ((htop_elem x).mpr ⟨_, hx⟩)⟩
  · refine ⟨fun hx ↦ ((mem_colBlock_iff D₂ _ x).mp ((hcb j x).mp ((mem_colBlock_iff D₁ j x).mpr
      (Or.inr hx)))).resolve_left fun h ↦
      ((not_isTopElem_iff D₁ x).mpr ⟨j, hx⟩) ((htop_elem x).mpr ⟨_, h⟩),
    fun hx ↦ ((mem_colBlock_iff D₁ j x).mp ((hcb j x).mpr ((mem_colBlock_iff D₂ _ x).mpr
      (Or.inr hx)))).resolve_left fun h ↦
      ((not_isTopElem_iff D₂ x).mpr ⟨_, hx⟩) ((htop_elem x).mp ⟨j, h⟩)⟩

/-! ### Inverse reconstruction `decompOfPerm` and Theorem 5 -/

private def colEndSet {N : ℕ} (hN : 1 ≤ N) (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) :
    Finset (Fin N) :=
  insert ⟨N - 1, by omega⟩ (innerValleys π.1)

private lemma one_le_card_colEndSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) : 1 ≤ (colEndSet hN π).card :=
  Nat.succ_le_of_lt (Finset.insert_nonempty _ _).card_pos

private lemma isRightToLeftMin_of_mem_colEndSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) {q : Fin N} (hq : q ∈ colEndSet hN π) :
    IsRightToLeftMin π.1 q :=
  (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ isRightToLeftMin_last hN π.1)
    fun hval ↦ ((π.2.isInnerValley_iff q).mp ((mem_innerValleys π.1 q).mp hval)).2.2.1

private noncomputable def colEndIso {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) :
    Fin (colEndSet hN π).card ≃o ↥(colEndSet hN π) :=
  (colEndSet hN π).orderIsoOfFin rfl

private lemma colEndIso_last {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) :
    (colEndIso hN π ⟨(colEndSet hN π).card - 1,
      by have := one_le_card_colEndSet hN π; omega⟩).1 = ⟨N - 1, by omega⟩ := by
  let jMax : Fin (colEndSet hN π).card :=
    ⟨(colEndSet hN π).card - 1, by have := one_le_card_colEndSet hN π; omega⟩
  let qMax : ↥(colEndSet hN π) := ⟨⟨N - 1, by omega⟩, Finset.mem_insert_self ..⟩
  exact congrArg Subtype.val <| le_antisymm
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt (colEndIso hN π jMax).1.isLt))
    (by simpa using (colEndIso hN π).monotone (Fin.le_def.mpr
      (Nat.le_sub_one_of_lt ((colEndIso hN π).symm qMax).isLt) : _ ≤ jMax))

private noncomputable def colPosSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π})
    (j : Fin (colEndSet hN π).card) : Finset (Fin N) :=
  Finset.univ.filter fun q ↦ q ≤ (colEndIso hN π j).1 ∧ ∀ i < j, (colEndIso hN π i).1 < q

private lemma lt_of_mem_colPosSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) {j₁ j₂ : Fin (colEndSet hN π).card}
    (hj : j₁ < j₂) {q₁ q₂ : Fin N} (hq₁ : q₁ ∈ colPosSet hN π j₁)
    (hq₂ : q₂ ∈ colPosSet hN π j₂) : q₁ < q₂ :=
  lt_of_le_of_lt (Finset.mem_filter.mp hq₁).2.1 ((Finset.mem_filter.mp hq₂).2.2 j₁ hj)

private lemma exists_mem_colPosSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) (q : Fin N) :
    ∃ j : Fin (colEndSet hN π).card, q ∈ colPosSet hN π j := by
  let S := Finset.univ.filter fun j : Fin (colEndSet hN π).card ↦ q ≤ (colEndIso hN π j).1
  have hS : S.Nonempty := ⟨⟨(colEndSet hN π).card - 1,
    by have := one_le_card_colEndSet hN π; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [colEndIso_last hN π]; exact Fin.le_def.mpr (Nat.le_sub_one_of_lt q.isLt)⟩⟩
  refine ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun i hi ↦ not_le.mp fun hle ↦
      lt_irrefl _ (lt_of_lt_of_le hi (Finset.min'_le S i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)))⟩⟩

private lemma rtl_lt_nrtl_colPosSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) {j : Fin (colEndSet hN π).card}
    {q₁ q₂ : Fin N} (hq₁ : q₁ ∈ colPosSet hN π j) (hq₂ : q₂ ∈ colPosSet hN π j)
    (hmin₁ : IsRightToLeftMin π.1 q₁) (hnmin₂ : ¬ IsRightToLeftMin π.1 q₂)
    (hne : q₁ ≠ (colEndIso hN π j).1) : q₁ < q₂ := by
  by_contra hnlt
  have hlt21 : q₂ < q₁ := lt_of_le_of_ne (not_lt.mp hnlt) fun h ↦ hnmin₂ (h ▸ hmin₁)
  have hlt1p : q₁ < (colEndIso hN π j).1 := lt_of_le_of_ne (Finset.mem_filter.mp hq₁).2.1 hne
  let R := Finset.univ.filter fun r : Fin N ↦ q₂ < r ∧ IsRightToLeftMin π.1 r
  have hR : R.Nonempty := ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt21, hmin₁⟩⟩
  set r := R.min' hR; obtain ⟨hr_gt, hr_min⟩ := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
  have hr_lt_p : r < (colEndIso hN π j).1 := lt_of_le_of_lt
    (Finset.min'_le R q₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt21, hmin₁⟩)) hlt1p
  have hr0 : 0 < r.val := Nat.zero_lt_of_lt (Fin.lt_def.mp hr_gt)
  have hr1 : r.val + 1 < N := by
    have := Fin.lt_def.mp hr_lt_p; have := (colEndIso hN π j).1.isLt; omega
  have hnprev : ¬ IsRightToLeftMin π.1 ⟨r.val - 1, by omega⟩ := fun hpmin ↦ by
    rcases eq_or_lt_of_le (show q₂.val ≤ r.val - 1 by have := Fin.lt_def.mp hr_gt; omega)
      with heq | hgt
    · exact hnmin₂ ((Fin.ext heq : q₂ = ⟨r.val - 1, by omega⟩) ▸ hpmin)
    · exact absurd (Finset.min'_le R ⟨r.val - 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hgt, hpmin⟩))
        (by simp [Fin.le_def]; omega)
  have hr_mem : r ∈ colEndSet hN π := Finset.mem_insert_of_mem
    ((mem_innerValleys π.1 r).mpr ((π.2.isInnerValley_iff r).mpr ⟨hr0, hr1, hr_min, hnprev⟩))
  let i := (colEndIso hN π).symm ⟨r, hr_mem⟩
  have hij : i < j := (colEndIso hN π).lt_iff_lt.mp (Subtype.coe_lt_coe.mp
    (show ((colEndIso hN π i : ↥(colEndSet hN π)) : Fin N) < (colEndIso hN π j).1 by
      simpa [i] using hr_lt_p))
  exact lt_asymm hr_gt (by simpa [i] using (Finset.mem_filter.mp hq₂).2.2 i hij)

private lemma apply_rtl_lt_nrtl_colPosSet {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) {j : Fin (colEndSet hN π).card}
    {q₁ q₂ : Fin N} (hq₁ : q₁ ∈ colPosSet hN π j) (hq₂ : q₂ ∈ colPosSet hN π j)
    (hmin₁ : IsRightToLeftMin π.1 q₁) (hnmin₂ : ¬ IsRightToLeftMin π.1 q₂) :
    π.1 q₁ < π.1 q₂ := by
  set p := (colEndIso hN π j).1
  have hp_min := isRightToLeftMin_of_mem_colEndSet hN π (colEndIso hN π j).2
  have hp_lt : π.1 p < π.1 q₂ := by
    by_contra hnlt
    have hlt2p : π.1 q₂ < π.1 p :=
      lt_of_le_of_ne (not_lt.mp hnlt) fun h ↦ hnmin₂ (π.1.injective h ▸ hp_min)
    refine hnmin₂ ((isRightToLeftMin_def _ _).mpr fun k hqk ↦ ?_)
    rcases lt_trichotomy k p with hkp | rfl | hpk
    · have hk_pos : k ∈ colPosSet hN π j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp.le,
        fun i hi ↦ ((Finset.mem_filter.mp hq₂).2.2 i hi).trans hqk⟩
      have hnmin_k : ¬ IsRightToLeftMin π.1 k := fun hmin_k ↦
        lt_asymm hqk (rtl_lt_nrtl_colPosSet hN π hk_pos hq₂ hmin_k hnmin₂ hkp.ne)
      exact (is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions π.1).mp π.2
        (by simpa [mem_rightToLeftMinPositions] using hnmin₂)
        (by simpa [mem_rightToLeftMinPositions] using hnmin_k) hqk
    · exact hlt2p
    · exact hlt2p.trans ((isRightToLeftMin_def _ _).mp hp_min k hpk)
  exact (eq_or_lt_of_le (Finset.mem_filter.mp hq₁).2.1).elim (fun h ↦ h ▸ hp_lt)
    fun hqp ↦ ((isRightToLeftMin_def _ _).mp hmin₁ p hqp).trans hp_lt

private noncomputable def decompOfPerm {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) : ColDecomp N where
  b := (colEndSet hN π).card
  hb := one_le_card_colEndSet hN π
  top j := ((colPosSet hN π j).filter (IsRightToLeftMin π.1)).map π.1.toEmbedding
  bot j := ((colPosSet hN π j).filter fun q ↦ ¬ IsRightToLeftMin π.1 q).map π.1.toEmbedding
  top_nonempty j := ⟨π.1 (colEndIso hN π j).1, Finset.mem_map_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ hij ↦ (colEndIso hN π).strictMono hij⟩,
      isRightToLeftMin_of_mem_colEndSet hN π (colEndIso hN π j).2⟩)⟩
  bot_nonempty j hj := by
    have hp_lt : (colEndIso hN π j).1 < ⟨N - 1, by omega⟩ := by
      rw [← colEndIso_last hN π]; exact (colEndIso hN π).strictMono (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨h0, _, _, hnprev⟩ := (π.2.isInnerValley_iff _).mp ((mem_innerValleys π.1 _).mp
      ((Finset.mem_insert.mp (colEndIso hN π j).2).resolve_left hp_lt.ne))
    let qPrev : Fin N := ⟨(colEndIso hN π j).1.val - 1, by omega⟩
    refine ⟨π.1 qPrev, Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp [qPrev]; omega), fun i hi ↦ lt_of_le_of_ne
        (Fin.le_def.mpr (by have := Fin.lt_def.mp ((colEndIso hN π).strictMono hi)
                            dsimp [qPrev]; omega))
        fun hEq ↦ hnprev (show IsRightToLeftMin π.1 qPrev from
          hEq ▸ isRightToLeftMin_of_mem_colEndSet hN π (colEndIso hN π i).2)⟩, hnprev⟩)⟩
  disjoint_top_bot j₁ j₂ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rcases Finset.mem_map.mp hx1 with ⟨q₁, hq1, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨q₂, hq2, hEq⟩
    exact (Finset.mem_filter.mp hq2).2 ((π.1.injective hEq.symm) ▸ (Finset.mem_filter.mp hq1).2)
  mem_top_or_bot x := by
    obtain ⟨j, hj⟩ := exists_mem_colPosSet hN π (π.1.symm x)
    by_cases hmin : IsRightToLeftMin π.1 (π.1.symm x)
    · exact Or.inl ⟨j, Finset.mem_map.mpr
        ⟨π.1.symm x, Finset.mem_filter.mpr ⟨hj, hmin⟩, Equiv.apply_symm_apply _ _⟩⟩
    · exact Or.inr ⟨j, Finset.mem_map.mpr
        ⟨π.1.symm x, Finset.mem_filter.mpr ⟨hj, hmin⟩, Equiv.apply_symm_apply _ _⟩⟩
  top_lt _ _ hlt _ hx _ hy := by
    rcases Finset.mem_map.mp hx with ⟨q₁, hq1, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q₂, hq2, rfl⟩
    exact (isRightToLeftMin_def _ _).mp (Finset.mem_filter.mp hq1).2 q₂
      (lt_of_mem_colPosSet hN π hlt (Finset.mem_filter.mp hq1).1 (Finset.mem_filter.mp hq2).1)
  bot_lt _ _ hlt _ hx _ hy := by
    rcases Finset.mem_map.mp hx with ⟨q₁, hq1, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q₂, hq2, rfl⟩
    exact (is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions π.1).mp π.2
      (by simpa [mem_rightToLeftMinPositions] using (Finset.mem_filter.mp hq1).2)
      (by simpa [mem_rightToLeftMinPositions] using (Finset.mem_filter.mp hq2).2)
      (lt_of_mem_colPosSet hN π hlt (Finset.mem_filter.mp hq1).1 (Finset.mem_filter.mp hq2).1)
  max_top_lt_bot _ _ hx _ hy := by
    rcases Finset.mem_map.mp hx with ⟨q₁, hq1, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q₂, hq2, rfl⟩
    exact apply_rtl_lt_nrtl_colPosSet hN π (Finset.mem_filter.mp hq1).1 (Finset.mem_filter.mp hq2).1
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2

private lemma sort_map_of_strictMonoOn {N : ℕ} {f : Fin N ↪ Fin N} {s : Finset (Fin N)}
    (hf : StrictMonoOn f (s : Set (Fin N))) :
    (s.map f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  refine eq_of_pairwise_lt_ext (s.map f).sortedLT_sort.pairwise ?_ fun x ↦ by simp
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  exact fun a b ha hb hab ↦ hf ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha))
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb))
    (List.pairwise_iff_getElem.mp s.sortedLT_sort.pairwise a b ha hb hab)

private lemma permOfDecomp_decompOfPerm {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) :
    permOfDecomp (decompOfPerm hN π) = π.1 := by
  have hcol : ∀ j : Fin (colEndSet hN π).card,
      colBlock (decompOfPerm hN π) j = ((colPosSet hN π j).sort (· ≤ ·)).map π.1 := fun j ↦ by
    set p := (colEndIso hN π j).1
    have hp_pos : p ∈ (colPosSet hN π j).filter (IsRightToLeftMin π.1) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
          fun _ hij ↦ (colEndIso hN π).strictMono hij⟩,
        isRightToLeftMin_of_mem_colEndSet hN π (colEndIso hN π j).2⟩
    have hmax : ((decompOfPerm hN π).top j).max' ((decompOfPerm hN π).top_nonempty j) =
        π.1 p := by
      refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
        (Finset.le_max' ((decompOfPerm hN π).top j) (π.1 p)
          (Finset.mem_map_of_mem π.1.toEmbedding hp_pos))
      rcases Finset.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact (eq_or_lt_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1).elim
        (fun h ↦ h ▸ le_rfl) fun hqp ↦ ((isRightToLeftMin_def _ _).mp
          (Finset.mem_filter.mp hq).2 p hqp).le
    set s₁ := ((colPosSet hN π j).filter (IsRightToLeftMin π.1)).erase p
    set s₂ := (colPosSet hN π j).filter fun q ↦ ¬ IsRightToLeftMin π.1 q
    have herase : ((decompOfPerm hN π).top j).erase (π.1 p) = s₁.map π.1.toEmbedding := by
      ext x; simp only [decompOfPerm, s₁, Finset.mem_erase, Finset.mem_map, Finset.mem_filter,
        Equiv.coe_toEmbedding]
      refine ⟨?_, ?_⟩
      · rintro ⟨hne, q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨q, ⟨fun h ↦ hne (congrArg π.1 h), hq1, hq2⟩, rfl⟩
      · rintro ⟨q, ⟨hne, hq1, hq2⟩, rfl⟩
        exact ⟨fun h ↦ hne (π.1.injective h), q, ⟨hq1, hq2⟩, rfl⟩
    have hs1 : (s₁.map π.1.toEmbedding).sort (· ≤ ·) = (s₁.sort (· ≤ ·)).map π.1 :=
      sort_map_of_strictMonoOn fun _ hq1 q₂ _ hlt ↦
        (isRightToLeftMin_def _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hq1).2).2 q₂ hlt
    have hs2 : ((decompOfPerm hN π).bot j).sort (· ≤ ·) = (s₂.sort (· ≤ ·)).map π.1 :=
      sort_map_of_strictMonoOn fun _ hq1 _ hq2 hlt ↦
        (is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions π.1).mp π.2
          (by simpa [mem_rightToLeftMinPositions] using (Finset.mem_filter.mp hq1).2)
          (by simpa [mem_rightToLeftMinPositions] using (Finset.mem_filter.mp hq2).2) hlt
    have hpos : s₁.sort (· ≤ ·) ++ s₂.sort (· ≤ ·) ++ [p] = (colPosSet hN π j).sort (· ≤ ·) := by
      refine eq_of_pairwise_lt_ext ?_ (colPosSet hN π j).sortedLT_sort.pairwise fun q ↦ ?_
      · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨s₁.sortedLT_sort.pairwise,
          s₂.sortedLT_sort.pairwise, fun q₁ hq1 q₂ hq2 ↦ ?_⟩, List.pairwise_singleton _ p,
          fun q hq _ hp' ↦ ?_⟩
        · obtain ⟨hne, hq1'⟩ := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hq1)
          have hq2' := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hq2)
          exact rtl_lt_nrtl_colPosSet hN π (Finset.mem_filter.mp hq1').1 hq2'.1
            (Finset.mem_filter.mp hq1').2 hq2'.2 hne
        · rw [List.mem_singleton.mp hp']
          rcases List.mem_append.mp hq with hq1 | hq2
          · obtain ⟨hne, hq1'⟩ := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hq1)
            exact lt_of_le_of_ne (Finset.mem_filter.mp (Finset.mem_filter.mp hq1').1).2.1 hne
          · have hq2' := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hq2)
            exact lt_of_le_of_ne (Finset.mem_filter.mp hq2'.1).2.1
              fun hEq ↦ hq2'.2 (hEq ▸ (Finset.mem_filter.mp hp_pos).2)
      · simp only [List.mem_append, Finset.mem_sort, Finset.mem_erase, Finset.mem_filter,
          List.mem_singleton, s₁, s₂]
        refine ⟨?_, fun hq ↦ ?_⟩
        · rintro ((⟨_, hq, _⟩ | ⟨hq, _⟩) | rfl) <;>
            first | exact hq | exact (Finset.mem_filter.mp hp_pos).1
        · by_cases hmin : IsRightToLeftMin π.1 q
          · exact (if hEq : q = p then Or.inr hEq else Or.inl (Or.inl ⟨hEq, hq, hmin⟩))
          · exact Or.inl (Or.inr ⟨hq, hmin⟩)
    dsimp only [colBlock]; rw [hmax, herase, hs1, hs2, ← hpos]; simp [List.map_append]
  have hflat : (List.finRange (colEndSet hN π).card).flatMap
      (fun j ↦ (colPosSet hN π j).sort (· ≤ ·)) = List.finRange N :=
    eq_of_pairwise_lt_ext (pairwise_flatMap_of_pairwise
      (fun j _ ↦ (colPosSet hN π j).sortedLT_sort.pairwise)
      ((List.pairwise_iff_getElem.mpr fun i k _ _ hik ↦ Fin.lt_def.mpr
        (by simpa [List.getElem_finRange] using hik)).imp fun hj _ hx _ hy ↦
        lt_of_mem_colPosSet hN π hj ((Finset.mem_sort (· ≤ ·)).mp hx)
          ((Finset.mem_sort (· ≤ ·)).mp hy)))
      (List.pairwise_iff_getElem.mpr fun i k _ _ hik ↦ Fin.lt_def.mpr
        (by simpa [List.getElem_finRange] using hik))
      fun q ↦ ⟨fun _ ↦ List.mem_finRange q, fun _ ↦ List.mem_flatMap.mpr
        (let ⟨j, hj⟩ := exists_mem_colPosSet hN π q; ⟨j, List.mem_finRange j,
          (Finset.mem_sort (· ≤ ·)).mpr hj⟩)⟩
  have hmap_flat : ∀ (xs : List (Fin (colEndSet hN π).card)),
      xs.flatMap (fun j ↦ ((colPosSet hN π j).sort (· ≤ ·)).map π.1) =
        (xs.flatMap fun j ↦ (colPosSet hN π j).sort (· ≤ ·)).map π.1 := fun xs ↦ by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  have hword : List.ofFn (permOfDecomp (decompOfPerm hN π)) = List.ofFn π.1 :=
    calc List.ofFn (permOfDecomp (decompOfPerm hN π))
        = (List.finRange (decompOfPerm hN π).b).flatMap (colBlock (decompOfPerm hN π)) := by
            rw [ofFn_permOfDecomp, wordOfDecomp]
      _ = (List.finRange (decompOfPerm hN π).b).flatMap
            fun j ↦ ((colPosSet hN π ⟨j.val, j.isLt⟩).sort (· ≤ ·)).map π.1 :=
          List.flatMap_congr fun j _ ↦ hcol ⟨j.val, j.isLt⟩
      _ = (List.finRange (colEndSet hN π).card).flatMap
            fun j ↦ ((colPosSet hN π j).sort (· ≤ ·)).map π.1 := rfl
      _ = List.ofFn π.1 := by rw [hmap_flat, hflat, ← List.ofFn_eq_map]
  ext i; exact congrArg Fin.val (Option.some.inj (by simpa using congrArg (·[i.val]?) hword))

private noncomputable def permEquivDecomp {N : ℕ} (hN : 1 ≤ N) :
    ColDecomp N ≃ {π : Equiv.Perm (Fin N) // Is321Avoiding π} where
  toFun D := ⟨permOfDecomp D, is321Avoiding_permOfDecomp D⟩
  invFun := decompOfPerm hN
  left_inv D := permOfDecomp_injective
    (permOfDecomp_decompOfPerm hN ⟨permOfDecomp D, is321Avoiding_permOfDecomp D⟩)
  right_inv π := Subtype.ext (permOfDecomp_decompOfPerm hN π)

/-- Explicit column-reading bijection $\alpha$ from `TwoRowRectFixedTotal n` onto the subtype of
$321$-avoiding permutations of `Fin (n - 1)` for all $n \ge 2$. -/
noncomputable def alphaEquiv (n : ℕ) (hn : 2 ≤ n) :
    TwoRowRectFixedTotal n ≃ {π : Equiv.Perm (Fin (n - 1)) // Is321Avoiding π} :=
  (decompEquivTableau hn).trans (permEquivDecomp (by omega))

/-- Underlying $321$-avoiding permutation $\alpha(T)$ of `T : TwoRowRectFixedTotal n`. -/
noncomputable def alphaMap {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    Equiv.Perm (Fin (n - 1)) :=
  (alphaEquiv n hn T).1

theorem alphaMap_def {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    alphaMap hn T = (alphaEquiv n hn T).1 := (rfl)

@[simp] theorem is321Avoiding_alphaMap {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    Is321Avoiding (alphaMap hn T) := (alphaEquiv n hn T).2

private lemma alphaEquiv_coe {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (alphaEquiv n hn T).1 = permOfDecomp (decompOfTableau hn T) := rfl

/-- The one-line word of `alphaMap hn T` equals `alphaWord hn T`. -/
@[simp] theorem ofFn_alphaMap {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    List.ofFn (alphaMap hn T) = alphaWord hn T := by
  rw [alphaMap_def, alphaEquiv_coe, ofFn_permOfDecomp]; rfl

/-- The top-row entries of $T$ coincide with the right-to-left minimum values of $\alpha(T)$. -/
theorem topRowEntries_eq_rightToLeftMinValues_alphaEquiv {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    rightToLeftMinValues (alphaEquiv n hn T).1 = topRowEntryFinset hn T := by
  rw [alphaEquiv_coe, rightToLeftMinValues_permOfDecomp]; rfl

/-- Entry `0` always lies in `topRowEntryFinset hn T` for $n \ge 2$. -/
theorem zero_mem_topRowEntryFinset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (⟨0, by omega⟩ : Fin (n - 1)) ∈ topRowEntryFinset hn T := by
  rw [← topRowEntries_eq_rightToLeftMinValues_alphaEquiv]
  exact zero_mem_rightToLeftMinValues (by omega) _

/-- If $T$ has $b$ columns, then $\alpha(T)$ has $b - 1$ inner valleys. -/
@[simp] theorem card_innerValleys_alphaEquiv {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (innerValleys (alphaEquiv n hn T).1).card = T.numCols - 1 := by
  rw [alphaEquiv_coe, card_innerValleys_permOfDecomp]; rfl

/-- Fiber cardinality by column count: for $1 \le b$ and $2b + k = n$, `#SYT^{+k}(2 × b)` equals
the number of $321$-avoiding permutations of `Fin (n - 1)` with $b - 1$ inner valleys. -/
theorem card_setValuedSYT_twoRowRect_eq_card_innerValleys {b k n : ℕ} (hb : 1 ≤ b)
    (hbk : 2 * b + k = n) :
    Fintype.card (SetValuedSYT (twoRowRect b) k) =
      (Finset.univ.filter fun π : {π : Equiv.Perm (Fin (n - 1)) // Is321Avoiding π} ↦
        (innerValleys π.1).card = b - 1).card := by
  have hn : 2 ≤ n := by omega
  let eCol : SetValuedSYT (twoRowRect b) k ≃ {T : TwoRowRectFixedTotal n // T.numCols = b} :=
    { toFun := fun S ↦ ⟨⟨⟨b, k, hb, hbk⟩, S⟩, rfl⟩
      invFun := fun T ↦ by
        rcases T with ⟨⟨⟨b', k', hb', hbk'⟩, S⟩, hEq⟩
        change b' = b at hEq; subst hEq
        have hkEq : k' = k := by omega
        exact hkEq ▸ S
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨b', k', hb', hbk'⟩, S⟩, hEq⟩ ↦ by
        change b' = b at hEq; subst hEq
        have hkEq : k' = k := by omega
        subst hkEq; rfl }
  have hfib : {T : TwoRowRectFixedTotal n // T.numCols = b} ≃
      {π : {π : Equiv.Perm (Fin (n - 1)) // Is321Avoiding π} //
        (innerValleys π.1).card = b - 1} :=
    (alphaEquiv n hn).subtypeEquiv fun T ↦ by
      rw [card_innerValleys_alphaEquiv]; have := T.one_le_numCols; omega
  rw [Fintype.card_congr (eCol.trans hfib), Fintype.card_subtype]

/-- Equidistributed inner-peak form: for $1 \le b$ and $2b + k = n$, `#SYT^{+k}(2 × b)` equals
the number of $321$-avoiding permutations of `Fin (n - 1)` with $b - 1$ inner peaks. -/
theorem card_setValuedSYT_twoRowRect_eq_card_innerPeaks {b k n : ℕ} (hb : 1 ≤ b)
    (hbk : 2 * b + k = n) :
    Fintype.card (SetValuedSYT (twoRowRect b) k) =
      (Finset.univ.filter fun π : {π : Equiv.Perm (Fin (n - 1)) // Is321Avoiding π} ↦
        (innerPeaks π.1).card = b - 1).card := by
  rw [card_setValuedSYT_twoRowRect_eq_card_innerValleys hb hbk, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr ((revCompAvoids321Equiv (n - 1)).subtypeEquiv fun π ↦ by
    simp [card_innerPeaks_revCompPerm])


/-! ### Catalan enumeration and worked tableau examples -/

/-- Catalan identity for two-row rectangular set-valued standard Young tableaux ($n \ge 2$). -/
theorem card_twoRowRectFixedTotal_eq_catalan {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (TwoRowRectFixedTotal n) = catalan (n - 1) := by
  rw [Fintype.card_congr (alphaEquiv n hn), card_is321Avoiding_eq_catalan]

/-- Unrestricted sum form $\sum_{2b + k = n} \#\mathrm{SYT}^{+k}(2 \times b) = \mathrm{Cat}(n - 1)$
for $n \ge 2$. -/
theorem card_unrestricted_twoRowRect_eq_catalan {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card
        (Σ p : TwoRowRectUnrestrictedIndex n, SetValuedSYT (twoRowRect p.b) p.k) =
      catalan (n - 1) := by
  rw [← Fintype.card_congr (TwoRowRectFixedTotal.equivUnrestricted (by omega)),
    card_twoRowRectFixedTotal_eq_catalan hn]


private lemma sort_eq_of_pairwise_lt {N : ℕ} {s : Finset (Fin N)} {l : List (Fin N)}
    (hl : l.Pairwise (· < ·)) (hm : ∀ x, x ∈ s ↔ x ∈ l) : s.sort (· ≤ ·) = l :=
  eq_of_pairwise_lt_ext s.sortedLT_sort.pairwise hl fun x ↦ (Finset.mem_sort (· ≤ ·)).trans (hm x)

private lemma colBlock_eq {N : ℕ} (D : ColDecomp N) (j : Fin D.b)
    (lT lB : List (Fin N)) (M : Fin N)
    (hM : M ∈ D.top j ∧ ∀ x ∈ D.top j, x ≤ M)
    (hT : lT.Pairwise (· < ·) ∧ ∀ x, x ∈ (D.top j).erase M ↔ x ∈ lT)
    (hB : lB.Pairwise (· < ·) ∧ ∀ x, x ∈ D.bot j ↔ x ∈ lB) :
    colBlock D j = lT ++ lB ++ [M] := by
  have hmax : (D.top j).max' (D.top_nonempty j) = M := (Finset.max'_eq_iff _ _ M).mpr hM
  simp only [colBlock, hmax, sort_eq_of_pairwise_lt hT.1 hT.2,
    sort_eq_of_pairwise_lt hB.1 hB.2]

private lemma wordOfDecomp_tableauOfDecomp {n : ℕ} (hn : 2 ≤ n) (D : ColDecomp (n - 1)) :
    List.ofFn (alphaMap hn (tableauOfDecomp hn D)) = wordOfDecomp D := by
  rw [ofFn_alphaMap]; change wordOfDecomp (decompOfTableau hn (tableauOfDecomp hn D)) = _
  rw [decompOfTableau_tableauOfDecomp]

private lemma wordOfDecomp_four {N : ℕ} (D : ColDecomp N) (hb : D.b = 4) :
    wordOfDecomp D = colBlock D ⟨0, by omega⟩ ++ colBlock D ⟨1, by omega⟩ ++
      colBlock D ⟨2, by omega⟩ ++ colBlock D ⟨3, by omega⟩ := by
  have hfr : List.finRange D.b =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] :=
    List.ext_getElem (by simp [hb]) fun i hi _ ↦ by
      simp only [List.length_finRange, hb] at hi
      rcases i with _ | _ | _ | _ | i <;> first | (simp [List.getElem_finRange]; done) | omega
  simp only [wordOfDecomp, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

private def example3Decomp : ColDecomp 13 where
  b := 4
  hb := by decide
  top := ![{0, 1}, {2, 3, 5}, {6}, {9}]
  bot := ![{4, 7}, {8}, {10, 11}, {12}]
  top_nonempty := by decide
  bot_nonempty := by decide
  disjoint_top_bot := by decide
  mem_top_or_bot := by decide
  top_lt := by decide
  bot_lt := by decide
  max_top_lt_bot := by decide

/-- Worked $2 \times 4$ set-valued tableau with $n = 14$ total entries. -/
def example3Tableau : TwoRowRectFixedTotal 14 := tableauOfDecomp (by decide) example3Decomp

theorem ofFn_alphaMap_example3Tableau :
    List.ofFn (alphaMap (by decide) example3Tableau) =
      [0, 4, 7, 1, 2, 3, 8, 5, 10, 11, 6, 12, 9] := by
  have h0 : colBlock example3Decomp ⟨0, by decide⟩ = [0, 4, 7, 1] :=
    colBlock_eq example3Decomp ⟨0, by decide⟩ [0] [4, 7] 1
      (by decide) (by decide) (by decide)
  have h1 : colBlock example3Decomp ⟨1, by decide⟩ = [2, 3, 8, 5] :=
    colBlock_eq example3Decomp ⟨1, by decide⟩ [2, 3] [8] 5
      (by decide) (by decide) (by decide)
  have h2 : colBlock example3Decomp ⟨2, by decide⟩ = [10, 11, 6] :=
    colBlock_eq example3Decomp ⟨2, by decide⟩ [] [10, 11] 6
      (by decide) (by decide) (by decide)
  have h3 : colBlock example3Decomp ⟨3, by decide⟩ = [12, 9] :=
    colBlock_eq example3Decomp ⟨3, by decide⟩ [] [12] 9
      (by decide) (by decide) (by decide)
  rw [example3Tableau, wordOfDecomp_tableauOfDecomp, wordOfDecomp_four _ rfl, h0, h1, h2, h3]
  rfl

private def example4Decomp : ColDecomp 11 where
  b := 4
  hb := by decide
  top := ![{0}, {1, 3}, {5}, {8}]
  bot := ![{2, 4}, {6, 7}, {9, 10}, ∅]
  top_nonempty := by decide
  bot_nonempty := by decide
  disjoint_top_bot := by decide
  mem_top_or_bot := by decide
  top_lt := by decide
  bot_lt := by decide
  max_top_lt_bot := by decide

/-- Worked $2 \times 4$ set-valued tableau obtained as $\alpha^{-1}$ of `example2Perm`. -/
def example4Tableau : TwoRowRectFixedTotal 12 := tableauOfDecomp (by decide) example4Decomp

theorem alphaEquiv_symm_example2Perm :
    (alphaEquiv 12 (by decide)).symm ⟨example2Perm, is321Avoiding_example2Perm.1⟩ =
      example4Tableau := by
  refine (Equiv.symm_apply_eq (alphaEquiv 12 (by decide))).mpr (Subtype.ext ?_)
  have h0 : colBlock example4Decomp ⟨0, by decide⟩ = [2, 4, 0] :=
    colBlock_eq example4Decomp ⟨0, by decide⟩ [] [2, 4] 0
      (by decide) (by decide) (by decide)
  have h1 : colBlock example4Decomp ⟨1, by decide⟩ = [1, 6, 7, 3] :=
    colBlock_eq example4Decomp ⟨1, by decide⟩ [1] [6, 7] 3
      (by decide) (by decide) (by decide)
  have h2 : colBlock example4Decomp ⟨2, by decide⟩ = [9, 10, 5] :=
    colBlock_eq example4Decomp ⟨2, by decide⟩ [] [9, 10] 5
      (by decide) (by decide) (by decide)
  have h3 : colBlock example4Decomp ⟨3, by decide⟩ = [8] :=
    colBlock_eq example4Decomp ⟨3, by decide⟩ [] [] 8
      (by decide) (by decide) (by decide)
  have hword : List.ofFn (alphaMap (by decide) example4Tableau) = List.ofFn example2Perm := by
    rw [example4Tableau, wordOfDecomp_tableauOfDecomp, wordOfDecomp_four _ rfl, h0, h1, h2, h3]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, example2Perm_apply]
    decide
  ext i
  have hg := congrArg (·[i.val]?) hword.symm
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, alphaMap_def] at hg
  exact congrArg Fin.val hg

end Papers.arxiv_2410_04860
