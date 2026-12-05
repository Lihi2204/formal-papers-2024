module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18058.ColoringsThreeColumns

/-!
# Long-Tail $\alpha$-Colorings (Construction 4.8 and Lemma 4.9)

Formalizes Construction 4.8 and Lemma 4.9 (`longTailsColoring`, `lemma_long_tails`,
`mem_attainableShapes_of_long_tails`, `longTails_literal_bound_impossible`) of `arXiv:2412.18058v1`
(`main.tex:1019-1071`) under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.longTailsColoring`: Construction 4.8
  ($n - \lambda_1 + \lambda_2 \le \alpha_2$).
- `Papers.arxiv_2412_18058.lemma_long_tails`: Lemma 4.9.
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_long_tails`: attainability of $\lambda \in
  \mathcal{B}_\alpha$ in the long-tail regime via Lemma 4.2.
- `Papers.arxiv_2412_18058.longTails_literal_bound_impossible`: disproof of the literal sign
  typo $n + \lambda_1 - \lambda_2 \le \alpha_2$ in `main.tex:1021`.

## Formalization notes

In `main.tex:1021`, the threshold inequality is printed as
$\alpha_2 \ge n + \lambda_1 - \lambda_2$, whereas the accompanying parenthetical explanation
"(in other words, the tail of $\lambda$ has length at least $\alpha_1$)" and `main.tex:847` state
$\lambda_1 - \lambda_2 \ge \alpha_1 = n - \alpha_2$, i.e., $n - \lambda_1 + \lambda_2 \le \alpha_2$.
`longTailsColoring` uses the intended condition $n - \lambda_1 + \lambda_2 \le \alpha_2$, and
`longTails_literal_bound_impossible` proves that the literal inequality
$n + \lambda_1 - \lambda_2 \le \alpha_2$ never holds for any two-part partition $\alpha \vdash n$.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

private abbrev cell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩
private abbrev cCol (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorColCells μ (colorFiber μ col c) j
private abbrev cUnsl (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorUnslashedCells μ (colorFiber μ col c) j
private abbrev predCell (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (u : ↥μ.cells) :
    ↥μ.cells := (colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u
private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private theorem cell_ext {μ : YoungDiagram} {r₁ j₁ r₂ j₂ : ℕ}
    {h₁ : r₁ < μ.colLen j₁} {h₂ : r₂ < μ.colLen j₂} (hr : r₁ = r₂) (hj : j₁ = j₂) :
    cell r₁ j₁ h₁ = cell r₂ j₂ h₂ := Subtype.ext (Prod.ext hr hj)
private theorem predCell_eq_of_color {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {u : ↥μ.cells} (hc : col u = c) :
    predCell μ col u = (colorCellCycle μ (colorFiber μ col c))⁻¹ u := by rw [predCell, hc]
private theorem predCell_color {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (u : ↥μ.cells) :
    col (predCell μ col u) = col u :=
  mem_colorFiber.mp (colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr rfl))
private theorem colLen_pos_of_lt_rowLen_zero {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 0) :
    0 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
private theorem two_le_colLen_of_lt_rowLen_one {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 1) :
    2 ≤ μ.colLen j :=
  Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
private theorem colLen_eq_one_of_ge_rowLen_one {μ : YoungDiagram} {k : ℕ}
    (hk1 : μ.rowLen 1 ≤ k) (hk0 : k < μ.rowLen 0) : μ.colLen k = 1 := by
  have := colLen_pos_of_lt_rowLen_zero hk0
  have : ¬ 1 < μ.colLen k := fun h ↦
    not_lt_of_ge hk1 (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h))
  omega
private theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [← colSum_rowLen_zero, colSum_def]
  calc μ.rowLen 0 = ∑ _k ∈ Finset.range (μ.rowLen 0), 1 := by simp
    _ ≤ ∑ k ∈ Finset.range (μ.rowLen 0), μ.colLen k :=
        Finset.sum_le_sum fun k hk ↦ colLen_pos_of_lt_rowLen_zero (Finset.mem_range.mp hk)
private theorem sum_range_split (g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.range a, g k) + ∑ k ∈ Finset.Ico a b, g k = ∑ k ∈ Finset.range b, g k := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
    show Finset.range a ∪ Finset.Ico a b = Finset.range b by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega]
private theorem parts_sort_two_facts {n a₁ a₂ : ℕ} {α : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) : a₂ ≤ a₁ ∧ a₁ + a₂ = n ∧ 0 < a₁ ∧ 0 < a₂ := by
  have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw
  have hsum : a₁ + a₂ = n := by
    have hs : (α.parts.sort (· ≥ ·)).sum = n := by
      rw [← Multiset.sum_coe, α.parts.sort_eq (· ≥ ·), α.parts_sum]
    rw [hα] at hs; simpa using hs
  exact ⟨by simpa using (List.pairwise_cons.mp hpw).1 a₂ (by simp), hsum,
    α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hα])),
    α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hα]))⟩

private def longTailsColorFn (μ : YoungDiagram) (a₂ : ℕ) (r j : ℕ) : BoxColor :=
  let l₂ := μ.rowLen 1
  if j < l₂ then if j + 1 = l₂ ∧ r + 1 = μ.colLen j then .blue else .red
  else if (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * (a₂ + 1 - colSum μ l₂) then .red else .blue

/-- Construction 4.8: explicit $\alpha$-coloring of
$T_\lambda^\uparrow$ in the long-tail regime $n - \lambda_1 + \lambda_2 \le \alpha_2$. -/
noncomputable def longTailsColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hge : n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1 ≤ a₂) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  classical
  have _ := ha₂; set μ := YoungDiagram.ofPartition lam
  obtain ⟨ha21, hsum, _, _⟩ := parts_sort_two_facts hα
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  set l₂ := μ.rowLen 1
  have hl₂_le : l₂ ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hCl₂ : colSum μ l₂ = n - μ.rowLen 0 + l₂ := by rw [← hcard]; exact colSum_rowLen_one μ
  have hCl₂_ge4 : 4 ≤ colSum μ l₂ := by
    have hle := Finset.sum_le_sum_of_subset (f := μ.colLen) (Finset.range_mono hrow₁)
    have h0 := two_le_colLen_of_lt_rowLen_one (by omega : 0 < l₂)
    have h1 := two_le_colLen_of_lt_rowLen_one (by omega : 1 < l₂)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle; change _ ≤ colSum μ l₂ at hle; omega
  have hCl₂_le : colSum μ l₂ ≤ a₂ := hCl₂ ▸ hge
  set tailRed := a₂ + 1 - colSum μ l₂
  have hrow0_le : μ.rowLen 0 ≤ n := hcard ▸ rowLen_zero_le_card μ
  have htail_len : 2 * tailRed + 2 ≤ μ.rowLen 0 - l₂ := by omega
  have hcl_last : 2 ≤ μ.colLen (l₂ - 1) := two_le_colLen_of_lt_rowLen_one (by omega)
  let f := longTailsColorFn μ a₂; let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have hf_lt : ∀ {j r : ℕ}, j + 1 < l₂ → f r j = .red := fun {j _} hj ↦ by
    simp only [f, longTailsColorFn]; rw [ite_t (by omega), ite_f (by omega)]
  have hf_l2m1_lt : ∀ {r : ℕ}, r + 1 < μ.colLen (l₂ - 1) → f r (l₂ - 1) = .red := fun {r} hr ↦ by
    simp only [f, longTailsColorFn]; rw [ite_t (by omega), ite_f (by omega)]
  have hf_l2m1_bot : f (μ.colLen (l₂ - 1) - 1) (l₂ - 1) = .blue := by
    simp only [f, longTailsColorFn]; rw [ite_t (by omega), ite_t (by omega)]
  have hf_tail : ∀ {j r : ℕ}, l₂ ≤ j →
      f r j = if (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed then .red else .blue := fun {j _} hj ↦ by
    simp only [f, longTailsColorFn]; rw [ite_f (by omega)]
  have hRed_card : (colorFiber μ col .red).card = a₂ := by
    rw [card_colorFiber_eq_sum, ← sum_range_split
      (fun j ↦ ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card) hl₂_le]
    have hleft : ∑ j ∈ Finset.range l₂,
        ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = colSum μ l₂ - 1 := by
      have hsp : l₂ = (l₂ - 1) + 1 := by omega
      conv_lhs => rw [hsp, Finset.sum_range_succ]
      conv_rhs => rw [hsp, colSum_succ]
      have h1 : ∑ j ∈ Finset.range (l₂ - 1),
          ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = colSum μ (l₂ - 1) := by
        rw [colSum_def]; exact Finset.sum_congr rfl fun j hj ↦ by
          simp [hf_lt (show j + 1 < l₂ by have := Finset.mem_range.mp hj; omega)]
      have h2 : ((Finset.range (μ.colLen (l₂ - 1))).filter (fun r ↦ f r (l₂ - 1) = .red)).card =
          μ.colLen (l₂ - 1) - 1 := by
        have heq : (Finset.range (μ.colLen (l₂ - 1))).filter (fun r ↦ f r (l₂ - 1) = .red) =
            Finset.range (μ.colLen (l₂ - 1) - 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨fun ⟨hr, hfr⟩ ↦ ?_, fun hr ↦ ⟨by omega, hf_l2m1_lt (by omega)⟩⟩
          by_contra hge'; have hre : r = μ.colLen (l₂ - 1) - 1 := by omega
          rw [hre, hf_l2m1_bot] at hfr; exact BoxColor.noConfusion hfr
        rw [heq, Finset.card_range]
      rw [h1, h2]; omega
    have hright : ∑ j ∈ Finset.Ico l₂ (μ.rowLen 0),
        ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = tailRed := by
      have hterm : ∀ j ∈ Finset.Ico l₂ (μ.rowLen 0),
          ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card =
            if (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed then 1 else 0 := fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        rw [colLen_eq_one_of_ge_rowLen_one hj1 hj2, Finset.range_one]
        simp only [Finset.filter_singleton, hf_tail hj1]
        by_cases h : (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
      calc ((Finset.Ico l₂ (μ.rowLen 0)).filter
              (fun j ↦ (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed)).card
          = (Finset.range tailRed).card := by
            refine Finset.card_bij (fun j _ ↦ (j - l₂) / 2) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
              omega
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; omega
            · intro k hk; simp only [Finset.mem_range] at hk
              exact ⟨l₂ + 2 * k + 1, by simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
                by omega⟩
        _ = tailRed := Finset.card_range tailRed
    rw [hleft, hright]; omega
  have hcol_lt : ∀ k, k + 1 < l₂ → ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .red :=
    fun _ hk _ _ ↦ hf_lt hk
  have hcol_tail : ∀ j, l₂ ≤ j → ∀ (r : ℕ) (hr : r < μ.colLen j),
      col (cell r j hr) = if (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed then .red else .blue :=
    fun _ hj _ _ ↦ hf_tail hj
  have hcol_l2m1_lt : ∀ (r : ℕ) (hr : r + 1 < μ.colLen (l₂ - 1)),
      col (cell r (l₂ - 1) (by omega)) = .red := fun _ hr ↦ hf_l2m1_lt hr
  have hcol_l2m1_bot : col (cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega)) = .blue := hf_l2m1_bot
  have hR_ne_l2m1 : cCol μ col .red (l₂ - 1) ≠ [] :=
    colorColCells_ne_nil_of_cell (by omega) (hcol_l2m1_lt 0 (by omega))
  have hB_ne_l2m1 : cCol μ col .blue (l₂ - 1) ≠ [] :=
    colorColCells_ne_nil_of_cell (by omega) hcol_l2m1_bot
  have hB_left : ∀ k < l₂ - 1, cCol μ col .blue k = [] := fun k hk ↦
    colorColCells_eq_nil_iff.mpr fun r hr ↦ by rw [hcol_lt k (by omega) r hr]; decide
  have hB_cCol_l2m1 : cCol μ col .blue (l₂ - 1) =
      [cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega)] :=
    colorColCells_eq_singleton (by omega) hcol_l2m1_bot fun r' hr' hc' ↦ by
      by_contra hne; rw [hcol_l2m1_lt r' (by omega)] at hc'; exact BoxColor.noConfusion hc'
  have hB_nosl : ∀ k, ¬ IsSlashedCol μ (colorFiber μ col .blue) k := fun k hsl ↦ by
    obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
    rcases (by omega : k < l₂ - 1 ∨ k = l₂ - 1 ∨ (l₂ ≤ k ∧ k < μ.rowLen 0) ∨ μ.rowLen 0 ≤ k) with
        hlt | rfl | ⟨hk1, hk2⟩ | hge0
    · change 2 ≤ (cCol μ col .blue k).length at h2; rw [hB_left k hlt] at h2; simp at h2
    · change 2 ≤ (cCol μ col .blue (l₂ - 1)).length at h2; rw [hB_cCol_l2m1] at h2; simp at h2
    · have hle : (colorColCells μ (colorFiber μ col .blue) k).length ≤ μ.colLen k := by
        rw [colorColCells_def]; exact (List.length_filter_le _ _).trans (by simp)
      rw [colLen_eq_one_of_ge_rowLen_one hk1 hk2] at hle; omega
    · rw [colorColCells_eq_nil_of_le hge0] at h2; simp at h2
  have htail_cell : ∀ (j : ℕ) (_hj1 : l₂ ≤ j) (hj2 : j < μ.rowLen 0) (c : BoxColor),
      (col (cell 0 j (colLen_pos_of_lt_rowLen_zero hj2)) = c →
        cCol μ col c j = [cell 0 j (colLen_pos_of_lt_rowLen_zero hj2)]) ∧
      (col (cell 0 j (colLen_pos_of_lt_rowLen_zero hj2)) ≠ c → cCol μ col c j = []) := by
    intro j hj1 hj2 c; have h1 := colLen_eq_one_of_ge_rowLen_one hj1 hj2
    exact ⟨fun hc ↦ colorColCells_eq_singleton (colLen_pos_of_lt_rowLen_zero hj2) hc
        fun r' hr' _ ↦ by omega,
      fun hne ↦ colorColCells_eq_nil_iff.mpr fun r hr ↦ by
        have hce : (⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ : ↥μ.cells) =
            cell 0 j (colLen_pos_of_lt_rowLen_zero hj2) := cell_ext (h₁ := hr) (by omega) rfl
        rw [hce]; exact hne⟩
  have hB_last_col : col (cell 0 (μ.rowLen 0 - 1) (colLen_pos_of_lt_rowLen_zero (by omega))) =
      .blue := by rw [hcol_tail _ (by omega), ite_f (by omega)]
  have hB_pred_l2m1 : predCell μ col (cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega)) =
      cell 0 (μ.rowLen 0 - 1) (colLen_pos_of_lt_rowLen_zero (by omega)) := by
    have htour : colorTour μ (colorFiber μ col .blue) ≠ [] := fun h ↦
      List.not_mem_nil (h ▸ mem_colorTour.mpr (mem_colorFiber.mpr hcol_l2m1_bot))
    have htop : (cCol μ col .blue (l₂ - 1))[0]'(by rw [hB_cCol_l2m1]; simp) =
        cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega) := by simp [hB_cCol_l2m1]
    have hlast_ne : cCol μ col .blue (μ.rowLen 0 - 1) ≠ [] :=
      colorColCells_ne_nil_of_cell (colLen_pos_of_lt_rowLen_zero (by omega)) hB_last_col
    have hlast_eq := (htail_cell (μ.rowLen 0 - 1) (by omega) (by omega) .blue).1 hB_last_col
    rw [predCell_eq_of_color hcol_l2m1_bot, ← htop,
      colorCellCycle_inv_top_first hB_ne_l2m1 hB_left htour,
      getLast_colorTour_of_no_slashed hlast_ne
        (fun k hk ↦ colorColCells_eq_nil_of_le (by omega)) hB_nosl htour]
    have hU : cUnsl μ col .blue (μ.rowLen 0 - 1) = cCol μ col .blue (μ.rowLen 0 - 1) := by
      rw [cUnsl, colorUnslashedCells_def, ite_f (hB_nosl _)]
    simp [hU, hlast_eq]
  have hR_cCol_l2m1 : cCol μ col .red (l₂ - 1) =
      (List.finRange (μ.colLen (l₂ - 1) - 1)).map fun r ↦ cell r.val (l₂ - 1) (by omega) := by
    rw [cCol, colorColCells_def]
    have hfr : (List.finRange (μ.colLen (l₂ - 1))).map (fun r ↦ cell r.val (l₂ - 1) r.isLt) =
        ((List.finRange (μ.colLen (l₂ - 1) - 1)).map fun r ↦ cell r.val (l₂ - 1) (by omega)) ++
          [cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega)] := by
      refine List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_
      simp only [List.length_map, List.length_finRange] at hk₁
      by_cases hlt : k < μ.colLen (l₂ - 1) - 1
      · rw [List.getElem_append_left (by simp [hlt])]; simp [cell]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange,
          show k - (μ.colLen (l₂ - 1) - 1) = 0 by omega, List.getElem_singleton, List.getElem_map,
          List.getElem_finRange, Fin.val_cast]
        exact cell_ext (by omega) rfl
    rw [hfr, List.filter_append, List.filter_eq_self.mpr fun u hu ↦ by
        rw [List.mem_map] at hu; obtain ⟨r, _, rfl⟩ := hu
        simp [hcol_l2m1_lt r.val (by omega)],
      List.filter_singleton]; simp [hcol_l2m1_bot]
  have hR_snd_lt_last : ∀ u : ↥μ.cells, col u = .red → u.1.2 < μ.rowLen 0 - 1 := fun u hc ↦ by
    have hj : u.1.2 < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp (show (u.1.1, u.1.2) ∈ μ from u.2)).trans_le
        (μ.rowLen_anti 0 u.1.1 (Nat.zero_le _))
    by_contra hge; have heq : u.1.2 = μ.rowLen 0 - 1 := by omega
    have hr : u.1.1 < μ.colLen (μ.rowLen 0 - 1) := by
      have h2 : (u.1.1, u.1.2) ∈ μ := u.2; rw [heq] at h2
      exact YoungDiagram.mem_iff_lt_colLen.mp h2
    have h1 := colLen_eq_one_of_ge_rowLen_one (by omega) (by omega : μ.rowLen 0 - 1 < μ.rowLen 0)
    have hfst : u.1.1 = 0 := by omega
    have hu_eq : u = cell 0 (μ.rowLen 0 - 1) (colLen_pos_of_lt_rowLen_zero (by omega)) :=
      Subtype.ext (Prod.ext hfst heq)
    rw [hu_eq, hB_last_col] at hc; exact BoxColor.noConfusion hc
  have hR_sl0 : IsSlashedCol μ (colorFiber μ col .red) 0 := isSlashedCol_iff.mpr
    ⟨by rw [length_colorColCells_mono (hcol_lt 0 (by omega))]
        exact two_le_colLen_of_lt_rowLen_one (by omega), l₂ - 1, by omega, hR_ne_l2m1⟩
  have hR_top : ∀ j, j + 1 < l₂ → (∃ j' < j, cCol μ col .red j' ≠ []) ∨
      ((∀ k < j, cCol μ col .red k = []) ∧ IsSlashedCol μ (colorFiber μ col .red) j) := by
    intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact Or.inr ⟨fun k hk ↦ by omega, hR_sl0⟩
    · have hj1p : 0 < μ.colLen (j - 1) := colLen_pos_of_lt_rowLen_zero (by omega)
      exact Or.inl ⟨j - 1, by omega,
        colorColCells_ne_nil_of_cell hj1p (hcol_lt (j - 1) (by omega) 0 hj1p)⟩
  have hpred_l2m1_0 : (predCell μ col (cell 0 (l₂ - 1) (by omega))).1.2 = l₂ - 2 ∧
      colTerminalCell μ col .red (l₂ - 2) = some (predCell μ col (cell 0 (l₂ - 1) (by omega))) := by
    have hl2p : 0 < μ.colLen (l₂ - 2) := colLen_pos_of_lt_rowLen_zero (by omega)
    have hprev : cCol μ col .red (l₂ - 2) ≠ [] :=
      colorColCells_ne_nil_of_cell hl2p (hcol_lt (l₂ - 2) (by omega) 0 hl2p)
    have hterm := colTerminalCell_eq_some hprev
    have hinv := colorCellCycle_inv_top_of_prev_terminal (by omega : l₂ - 2 < l₂ - 1) hprev
      hR_ne_l2m1 (fun k hk₁ hk₂ ↦ by omega) hterm
    rw [getElem_zero_colorColCells_of_first (by omega) (hcol_l2m1_lt 0 (by omega))
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hR_ne_l2m1] at hinv
    have hp : predCell μ col (cell 0 (l₂ - 1) (by omega)) = _ :=
      (predCell_eq_of_color (hcol_l2m1_lt 0 (by omega))).trans hinv
    exact ⟨by rw [hp]; exact snd_of_mem_colorUnslashedCells (List.getElem_mem _),
      by rw [hp]; exact hterm⟩
  have hpred_l2m1_unsl : ∀ (r m : ℕ) (hm : (cUnsl μ col .red (l₂ - 1)).length = m)
      (hmle : m ≤ μ.colLen (l₂ - 1) - 1) (hr0 : 0 < r) (hrm : r < m),
      predCell μ col (cell r (l₂ - 1) (by omega)) =
        cell (spiralPredIndex m r) (l₂ - 1) ((spiralPredIndex_lt hr0 hrm).trans_le (by omega)) :=
    fun r m hm hmle hr0 hrm ↦ by
      rw [predCell_eq_of_color (hcol_l2m1_lt r (by omega))]
      exact pred_prefix_unslashed_pos hm (by omega) (fun k hk ↦ by
        have hkl : k < (cCol μ col .red (l₂ - 1)).length := by
          have hlen : (cUnsl μ col .red (l₂ - 1)).length ≤ (cCol μ col .red (l₂ - 1)).length := by
            rw [cUnsl, colorUnslashedCells_def]; split_ifs <;> simp
          exact lt_of_lt_of_le hk hlen
        have h1 : (cUnsl μ col .red (l₂ - 1))[k]'hk = (cCol μ col .red (l₂ - 1))[k]'hkl := by
          simp only [cUnsl, colorUnslashedCells_def]; split_ifs
          · exact List.getElem_dropLast _
          · rfl
        rw [h1]; simp [hR_cCol_l2m1]) hr0 hrm
  have hpred_l2_0 : predCell μ col (cell 0 l₂ (colLen_pos_of_lt_rowLen_zero (by omega))) =
      cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega) := by
    have hl2p : 0 < μ.colLen l₂ := colLen_pos_of_lt_rowLen_zero (by omega)
    have hc : col (cell 0 l₂ hl2p) = .blue := by rw [hcol_tail l₂ le_rfl]; simp
    have hne2 : cCol μ col .blue l₂ ≠ [] := colorColCells_ne_nil_of_cell hl2p hc
    have hinv := colorCellCycle_inv_top_of_prev (by omega : l₂ - 1 < l₂) hB_ne_l2m1 hne2
      (fun k hk₁ hk₂ ↦ by omega)
    rw [getElem_zero_colorColCells_of_first hl2p hc (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne2]
      at hinv
    have hU : cUnsl μ col .blue (l₂ - 1) = cCol μ col .blue (l₂ - 1) := by
      rw [cUnsl, colorUnslashedCells_def, ite_f (hB_nosl _)]
    rw [predCell_eq_of_color hc, hinv]; simp [hU, hB_cCol_l2m1]
  have hpred_l2p1_0 :
      (predCell μ col (cell 0 (l₂ + 1) (colLen_pos_of_lt_rowLen_zero (by omega)))).1.2 = l₂ - 1 ∧
      (predCell μ col (cell 0 (l₂ + 1) (colLen_pos_of_lt_rowLen_zero (by omega)))).1.1 <
        μ.colLen (l₂ - 1) - 1 := by
    have hl21p : 0 < μ.colLen (l₂ + 1) := colLen_pos_of_lt_rowLen_zero (by omega)
    have hc : col (cell 0 (l₂ + 1) hl21p) = .red := by
      rw [hcol_tail (l₂ + 1) (by omega), ite_t (by omega)]
    have hne2 : cCol μ col .red (l₂ + 1) ≠ [] := colorColCells_ne_nil_of_cell hl21p hc
    have hemp : cCol μ col .red l₂ = [] := (htail_cell l₂ le_rfl (by omega) .red).2
      (by rw [hcol_tail l₂ le_rfl]; simp)
    dsimp only [cCol] at hemp
    have hinv := colorCellCycle_inv_top_of_prev (by omega : l₂ - 1 < l₂ + 1) hR_ne_l2m1 hne2
      (fun k hk₁ hk₂ ↦ (show k = l₂ by omega) ▸ hemp)
    rw [getElem_zero_colorColCells_of_first hl21p hc (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne2]
      at hinv
    have hp := (predCell_eq_of_color hc).trans hinv; rw [hp]
    have hdiv : (cUnsl μ col .red (l₂ - 1)).length / 2 < (cUnsl μ col .red (l₂ - 1)).length :=
      Nat.div_lt_self (List.length_pos_iff.mpr (mt colorUnslashedCells_eq_nil_iff.mp hR_ne_l2m1))
        (by decide)
    let x := (cUnsl μ col .red (l₂ - 1))[(cUnsl μ col .red (l₂ - 1)).length / 2]'hdiv
    have hm : x ∈ cUnsl μ col .red (l₂ - 1) := List.getElem_mem hdiv
    dsimp only [cUnsl] at hm; rw [colorUnslashedCells_def] at hm
    have hmemC : x ∈ cCol μ col .red (l₂ - 1) := by
      split_ifs at hm; exacts [List.dropLast_subset _ hm, hm]
    rw [hR_cCol_l2m1, List.mem_map] at hmemC; obtain ⟨r, _, hr⟩ := hmemC
    exact ⟨snd_of_mem_colorUnslashedCells (List.getElem_mem hdiv),
      show x.1.1 < μ.colLen (l₂ - 1) - 1 by rw [← hr]; exact r.isLt⟩
  have hpred_tail_step : ∀ (j : ℕ) (hj1 : l₂ + 2 ≤ j) (hj2 : j < μ.rowLen 0),
      (predCell μ col (cell 0 j (colLen_pos_of_lt_rowLen_zero hj2))).1.2 =
        if j - l₂ ≤ 2 * tailRed then j - 2 else j - 1 := by
    intro j hj1 hj2
    have hjp : 0 < μ.colLen j := colLen_pos_of_lt_rowLen_zero hj2
    have hj2p : 0 < μ.colLen (j - 2) := colLen_pos_of_lt_rowLen_zero (by omega)
    have hj1p : 0 < μ.colLen (j - 1) := colLen_pos_of_lt_rowLen_zero (by omega)
    by_cases hle2 : j - l₂ ≤ 2 * tailRed
    · rw [ite_t hle2]
      have hsame : col (cell 0 (j - 2) hj2p) = col (cell 0 j hjp) := by
        rw [hcol_tail (j - 2) (by omega), hcol_tail j (by omega)]
        by_cases hodd : (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed
        · rw [ite_t hodd, ite_t (by omega)]
        · rw [ite_f hodd, ite_f (by omega)]
      have hdiff : col (cell 0 (j - 1) hj1p) ≠ col (cell 0 j hjp) := by
        rw [hcol_tail (j - 1) (by omega), hcol_tail j (by omega)]
        by_cases hodd : (j - l₂) % 2 = 1 ∧ j - l₂ < 2 * tailRed
        · rw [ite_t hodd, ite_f (by omega)]; decide
        · rw [ite_f hodd, ite_t (by omega)]; decide
      set c := col (cell 0 j hjp)
      have hne1 : cCol μ col c (j - 2) ≠ [] := colorColCells_ne_nil_of_cell hj2p hsame
      have hne2 : cCol μ col c j ≠ [] := colorColCells_ne_nil_of_cell hjp rfl
      have hinv := colorCellCycle_inv_top_of_prev (by omega : j - 2 < j) hne1 hne2
        (fun k hk₁ hk₂ ↦ by
          have hk : k = j - 1 := by omega
          subst hk; exact (htail_cell (j - 1) (by omega) (by omega) c).2 hdiff)
      rw [getElem_zero_colorColCells_of_first hjp rfl (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne2]
        at hinv
      rw [predCell_eq_of_color (c := c) rfl, hinv]
      exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
    · rw [ite_f hle2]
      have hc1 : col (cell 0 (j - 1) hj1p) = .blue := by
        rw [hcol_tail (j - 1) (by omega), ite_f (by omega)]
      have hc2 : col (cell 0 j hjp) = .blue := by
        rw [hcol_tail j (by omega), ite_f (by omega)]
      have hne1 : cCol μ col .blue (j - 1) ≠ [] := colorColCells_ne_nil_of_cell hj1p hc1
      have hne2 : cCol μ col .blue j ≠ [] := colorColCells_ne_nil_of_cell hjp hc2
      have hinv := colorCellCycle_inv_top_of_prev (by omega : j - 1 < j) hne1 hne2
        (fun k hk₁ hk₂ ↦ by omega)
      rw [getElem_zero_colorColCells_of_first hjp hc2 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne2]
        at hinv
      rw [predCell_eq_of_color hc2, hinv]
      exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
  refine AlphaColoring.ofBoxColor hBox hα col hRed_card (row_strict_of_adj fun i j hi ↦ ?_)
    (col_strict_of_adj fun i j hi ↦ ?_)
  · have hi2 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hi
    have hi1 : i < μ.colLen j := lt_of_lt_of_le hi2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))
    have hj_lt0 : j + 1 < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp hi).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))
    rcases (by omega : j + 2 < l₂ ∨ j + 2 = l₂ ∨ j + 1 = l₂ ∨ l₂ ≤ j) with
        hlt | heq2 | heq1 | hge_t
    · exact mono_adj_row_strict (hcol_lt j (by omega)) (hcol_lt (j + 1) (by omega))
        (hR_top j (by omega)) hi
    · have hj1 : j + 1 = l₂ - 1 := by omega
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · refine mono_top_first_lt_of_term hi1 (hcol_lt 0 (by omega)) (fun k hk ↦ by omega)
            hR_sl0 ?_
          have hce : (⟨(0, 0 + 1), hi⟩ : ↥μ.cells) = cell 0 (l₂ - 1) (by omega) :=
            Subtype.ext (Prod.ext rfl hj1)
          rw [hce]; convert hpred_l2m1_0.2 using 2; omega
        · exact colorPermutedTableau_lt_of_pred_snd_lt <| by
            change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 0 (j + 1) hi2)).1.2
            have hj1p : 0 < μ.colLen (j - 1) := colLen_pos_of_lt_rowLen_zero (by omega)
            have hprev : cCol μ col .red (j - 1) ≠ [] :=
              colorColCells_ne_nil_of_cell hj1p (hcol_lt (j - 1) (by omega) 0 hj1p)
            have hce : cell 0 (j + 1) hi2 = cell 0 (l₂ - 1) (by omega) := cell_ext rfl hj1
            have hp1 := (pred_top_of_prev (by omega : j - 1 < j) hi1
              (hcol_lt j (by omega) 0 hi1) hprev (fun _ _ _ ↦ by omega)).1
            rw [predCell_eq_of_color (hcol_lt j (by omega) 0 hi1), hp1, hce, hpred_l2m1_0.1]
            omega
      · by_cases hbot : i + 1 < μ.colLen j
        · set m1 := (cUnsl μ col .red j).length
          have hm1_eq := length_colorUnslashedCells_mono (hcol_lt j (by omega))
          have hm1le : m1 ≤ μ.colLen j := by dsimp only [m1]; rw [hm1_eq]; split_ifs <;> omega
          have hp1 := pred_mono_unslashed_pos (hcol_lt j (by omega)) rfl hm1le hipos
            (by rw [hm1_eq]; split_ifs <;> omega)
          have hge2 : l₂ - 1 ≤ (predCell μ col (cell i (j + 1) hi2)).1.2 := by
            have hi2' : i < μ.colLen (l₂ - 1) := by rw [← hj1]; exact hi2
            rw [cell_ext (h₁ := hi2) (h₂ := hi2') rfl hj1]
            rcases (by omega : i + 1 = μ.colLen (l₂ - 1) ∨ i + 1 < μ.colLen (l₂ - 1)) with
              hbot2 | hlt2
            · have hce : cell i (l₂ - 1) hi2' = cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega) :=
                cell_ext (by omega) rfl
              rw [hce, hB_pred_l2m1]; dsimp [cell]; omega
            · by_cases hsl2 : i + 2 = μ.colLen (l₂ - 1) ∧
                  IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1)
              · have hlast :
                    cell i (l₂ - 1) hi2' = (cCol μ col .red (l₂ - 1)).getLast hR_ne_l2m1 := by
                  rw [List.getLast_eq_getElem hR_ne_l2m1]; simp only [hR_cCol_l2m1, List.length_map,
                    List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
                  exact cell_ext (by omega) rfl
                exact le_of_lt <| by
                  rw [predCell_eq_of_color (hcol_l2m1_lt i hlt2), hlast]
                  exact snd_lt_colorCellCycle_inv_slashed hsl2.2
              · set m2 := (cUnsl μ col .red (l₂ - 1)).length
                have hm2_eq : m2 = if IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1) then
                    μ.colLen (l₂ - 1) - 2 else μ.colLen (l₂ - 1) - 1 := by
                  dsimp only [m2]; rw [cUnsl, colorUnslashedCells_def]
                  split_ifs <;> simp [hR_cCol_l2m1]; omega
                have him2 : i < m2 := by
                  rw [hm2_eq]; by_cases h : IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1)
                  · have : i + 2 ≠ μ.colLen (l₂ - 1) := fun heq ↦ hsl2 ⟨heq, h⟩
                    rw [ite_t h]; omega
                  · rw [ite_f h]; omega
                have hm2le : m2 ≤ μ.colLen (l₂ - 1) - 1 := by rw [hm2_eq]; split_ifs <;> omega
                rw [hpred_l2m1_unsl i m2 rfl hm2le hipos him2]
          exact colorPermutedTableau_lt_of_pred_snd_lt <| by
            change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2
            have h1 : (predCell μ col (cell i j hi1)).1.2 = j := by
              rw [predCell_eq_of_color (hcol_lt j (by omega) i hi1), hp1]
            omega
        · have hi2' : i < μ.colLen (l₂ - 1) := by rw [← hj1]; exact hi2
          have hle_j : μ.colLen (l₂ - 1) ≤ μ.colLen j := by
            rw [← hj1]; exact μ.colLen_anti j (j + 1) (Nat.le_succ j)
          have h1_lt : (predCell μ col (cell i j hi1)).1.2 < μ.rowLen 0 - 1 :=
            hR_snd_lt_last _ (by rw [predCell_color (col := col)]; exact hcol_lt j (by omega) i hi1)
          have h2_eq : (predCell μ col (cell i (j + 1) hi2)).1.2 = μ.rowLen 0 - 1 := by
            have hce : cell i (j + 1) hi2 = cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega) :=
              cell_ext (by omega) hj1
            rw [hce, hB_pred_l2m1]
          exact colorPermutedTableau_lt_of_pred_snd_lt (by
            change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2
            omega)
    · have h1_eq := colLen_eq_one_of_ge_rowLen_one (by omega) hj_lt0
      have hi_eq : i = 0 := by omega
      subst hi_eq
      exact colorPermutedTableau_lt_of_pred_snd_lt <| by
        change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 0 (j + 1) hi2)).1.2
        have hc1 : cell 0 j hi1 = cell 0 (l₂ - 1) (by omega) := cell_ext rfl (by omega)
        have hc2 : cell 0 (j + 1) hi2 = cell 0 l₂ (colLen_pos_of_lt_rowLen_zero (by omega)) :=
          cell_ext rfl heq1
        rw [hc1, hc2, hpred_l2m1_0.1, hpred_l2_0]; dsimp only [cell]; omega
    · have h1_eq := colLen_eq_one_of_ge_rowLen_one (by omega) hj_lt0
      have hi_eq : i = 0 := by omega
      subst hi_eq
      rcases (by omega : j = l₂ ∨ j = l₂ + 1 ∨ l₂ + 2 ≤ j) with rfl | rfl | hj2
      · exact colorPermutedTableau_lt_of_pred_same_col_lt _
          (by change
                (predCell μ col (cell 0 l₂ hi1)).1.2 = (predCell μ col (cell 0 (l₂ + 1) hi2)).1.2
              rw [hpred_l2_0, hpred_l2p1_0.1])
          (by change
                (predCell μ col (cell 0 (l₂ + 1) hi2)).1.1 < (predCell μ col (cell 0 l₂ hi1)).1.1
              rw [hpred_l2_0]; exact hpred_l2p1_0.2)
      · exact colorPermutedTableau_lt_of_pred_snd_lt <| by
          change (predCell μ col (cell 0 (l₂ + 1) hi1)).1.2 <
            (predCell μ col (cell 0 (l₂ + 2) hi2)).1.2
          rw [hpred_l2p1_0.1, hpred_tail_step (l₂ + 2) le_rfl hj_lt0]; split_ifs <;> omega
      · exact colorPermutedTableau_lt_of_pred_snd_lt <| by
          change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 0 (j + 1) hi2)).1.2
          rw [hpred_tail_step j hj2 (by omega), hpred_tail_step (j + 1) (by omega) hj_lt0]
          split_ifs <;> omega
  · have hi2 : i + 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hi
    have hi1 : i < μ.colLen j := by omega
    have hj_lt0 : j < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp hi).trans_le (μ.rowLen_anti 0 (i + 1) (Nat.zero_le _))
    rcases (by omega : j + 1 < l₂ ∨ j = l₂ - 1 ∨ l₂ ≤ j) with hlt | rfl | hge_t
    · exact mono_col_strict (hcol_lt j hlt) (hR_top j hlt) hi
    · by_cases hbot : i + 2 = μ.colLen (l₂ - 1)
      · have h1_lt : (predCell μ col (cell i (l₂ - 1) hi1)).1.2 < μ.rowLen 0 - 1 :=
          hR_snd_lt_last _ (by rw [predCell_color (col := col)]; exact hcol_l2m1_lt i (by omega))
        have hce : cell (i + 1) (l₂ - 1) hi2 =
            cell (μ.colLen (l₂ - 1) - 1) (l₂ - 1) (by omega) := cell_ext (by omega) rfl
        exact colorPermutedTableau_lt_of_pred_snd_lt <| by
          change (predCell μ col (cell i (l₂ - 1) hi1)).1.2 <
            (predCell μ col (cell (i + 1) (l₂ - 1) hi2)).1.2
          rw [hce, hB_pred_l2m1]; dsimp only [cell]; omega
      · set m := (cUnsl μ col .red (l₂ - 1)).length
        have hm_eq : m = if IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1) then
            μ.colLen (l₂ - 1) - 2 else μ.colLen (l₂ - 1) - 1 := by
          dsimp only [m]; rw [cUnsl, colorUnslashedCells_def]
          split_ifs <;> simp [hR_cCol_l2m1]; omega
        have hmle : m ≤ μ.colLen (l₂ - 1) - 1 := by rw [hm_eq]; split_ifs <;> omega
        by_cases hsl_bot : i + 3 = μ.colLen (l₂ - 1) ∧
            IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1)
        · have hlast :
              cell (i + 1) (l₂ - 1) hi2 = (cCol μ col .red (l₂ - 1)).getLast hR_ne_l2m1 := by
            rw [List.getLast_eq_getElem hR_ne_l2m1]; simp only [hR_cCol_l2m1, List.length_map,
              List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
            exact cell_ext (by omega) rfl
          have hgt : l₂ - 1 < (predCell μ col (cell (i + 1) (l₂ - 1) hi2)).1.2 := by
            rw [predCell_eq_of_color (hcol_l2m1_lt (i + 1) (by omega)), hlast]
            exact snd_lt_colorCellCycle_inv_slashed hsl_bot.2
          have hle : (predCell μ col (cell i (l₂ - 1) hi1)).1.2 ≤ l₂ - 1 := by
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · rw [hpred_l2m1_0.1]; omega
            · rw [hpred_l2m1_unsl i m rfl hmle hipos (by rw [hm_eq]; split_ifs <;> omega)]
          exact colorPermutedTableau_lt_of_pred_snd_lt (lt_of_le_of_lt hle hgt)
        · have hrm2 : i + 1 < m := by
            rw [hm_eq]; by_cases h : IsSlashedCol μ (colorFiber μ col .red) (l₂ - 1)
            · have : i + 3 ≠ μ.colLen (l₂ - 1) := fun heq ↦ hsl_bot ⟨heq, h⟩; rw [ite_t h]; omega
            · rw [ite_f h]; omega
          have hp2 := hpred_l2m1_unsl (i + 1) m rfl hmle (Nat.succ_pos i) hrm2
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact colorPermutedTableau_lt_of_pred_snd_lt <| by
              change (predCell μ col (cell 0 (l₂ - 1) hi1)).1.2 <
                (predCell μ col (cell 1 (l₂ - 1) hi2)).1.2
              rw [hpred_l2m1_0.1, hp2]; dsimp only [cell]; omega
          · have hp1 := hpred_l2m1_unsl i m rfl hmle hipos (by omega)
            exact colorPermutedTableau_lt_of_pred_same_col_lt _
              (by change (predCell μ col (cell i (l₂ - 1) hi1)).1.2 =
                    (predCell μ col (cell (i + 1) (l₂ - 1) hi2)).1.2; rw [hp1, hp2])
              (by change (predCell μ col (cell (i + 1) (l₂ - 1) hi2)).1.1 <
                    (predCell μ col (cell i (l₂ - 1) hi1)).1.1
                  rw [hp1, hp2]; dsimp only [cell]
                  exact spiralPredIndex_anti (Nat.lt_succ_self i) hrm2)
    · have := colLen_eq_one_of_ge_rowLen_one hge_t hj_lt0; omega

/-- Lemma 4.9: Construction 4.8 yields an $\alpha$-coloring of
$T_\lambda^\uparrow$. -/
theorem lemma_long_tails {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hge : n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1 ≤ a₂) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨longTailsColoring hα hBox ha₂ hrow₀ hrow₁ hge⟩

/-- Corollary of Lemma 4.9: shapes in the regime of Construction 4.8 are attainable for $\alpha$. -/
theorem mem_attainableShapes_of_long_tails {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hge : n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1 ≤ a₂) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_of_alphaColoring (isAdmissible_colSuperstandard _)
    (lemma_long_tails hα hBox ha₂ hrow₀ hrow₁ hge)

/-- Disproof of the literal sign typo $n + \lambda_1 - \lambda_2 \le \alpha_2$ in `main.tex:1021`
(`arXiv:2412.18058v1`): since $\lambda_2 \le \lambda_1$ and $\alpha_2 < n$, the literal inequality
never holds. -/
theorem longTails_literal_bound_impossible {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) :
    ¬ (n + (YoungDiagram.ofPartition lam).rowLen 0 -
      (YoungDiagram.ofPartition lam).rowLen 1 ≤ a₂) := by
  obtain ⟨_, hsum, hpos₁, _⟩ := parts_sort_two_facts hα
  have hle : (YoungDiagram.ofPartition lam).rowLen 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0 :=
    (YoungDiagram.ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1)
  omega

end Papers.arxiv_2412_18058
