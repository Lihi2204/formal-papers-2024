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

public import Papers.arxiv_2412_18058.SpiralColoring

import Papers.arxiv_2412_18058.BoundingBox

/-!
# Two-Column and Three-Row $\alpha$-Colorings (Constructions 4.10 and 4.12(1a))

Formalizes Construction 4.10, Lemma 4.11, and Construction 4.12(1a) / Lemma 4.13(1a) of
`arXiv:2412.18058v1` (`main.tex:1073-1163, 1272-1287`) under standard Lean axioms inside
`namespace Papers.arxiv_2412_18058`. Construction 4.12(1b)--(2b) and the full Lemma 4.13 are
formalized in `Papers.arxiv_2412_18058.ColoringsTwoColumnsColoring`.

## Main declarations

- `Papers.arxiv_2412_18058.alphaThreeColThreeTableau`,
  `Papers.arxiv_2412_18058.isAdmissible_alphaThreeColThreeTableau`,
  `Papers.arxiv_2412_18058.alphaThreeColThreeColoring`,
  `Papers.arxiv_2412_18058.lemma_alpha2_colambda1_3`,
  `Papers.arxiv_2412_18058.mem_attainableShapes_of_alpha2_colambda1_3`: Construction 4.10 and
  Lemma 4.11.
- `Papers.arxiv_2412_18058.twoColEqualOddPerm`,
  `Papers.arxiv_2412_18058.twoColEqualOddPerm_mem_conjClass`,
  `Papers.arxiv_2412_18058.rskShape_twoColEqualOddPerm`,
  `Papers.arxiv_2412_18058.mem_attainableShapes_of_twoCol_case1a`: Construction 4.12(1a) and
  Lemma 4.13(1a).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Shared Young diagram, column-tour, and full-blue block helpers -/

private abbrev cell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩
private abbrev predCell {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (u : ↥μ.cells) :
    ↥μ.cells := (colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u
private theorem predCell_eq {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    {u : ↥μ.cells} (hc : col u = c) :
    predCell col u = (colorCellCycle μ (colorFiber μ col c))⁻¹ u := by rw [predCell, hc]
private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private theorem sort_two_props {n a₁ a₂ : ℕ} {α : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) :
    a₂ ≤ a₁ ∧ a₁ + a₂ = n ∧ 0 < a₁ ∧ 0 < a₂ := by
  have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw
  have hs := α.sum_sort_parts; rw [hα] at hs
  exact ⟨by simpa using (List.pairwise_cons.mp hpw).1 a₂ (by simp), by simpa using hs,
    α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hα])),
    α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hα]))⟩
private theorem card_eq_sum_colLen (μ : YoungDiagram) :
    μ.card = ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j := by
  rw [← YoungDiagram.card_transpose μ, YoungDiagram.card_eq_sum_range_rowLen μ.transpose le_rfl,
    YoungDiagram.colLen_transpose]
  exact Finset.sum_congr rfl fun j _ ↦ YoungDiagram.rowLen_transpose μ j
private theorem card_two_col {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2) :
    μ.card = μ.colLen 0 + μ.colLen 1 := by
  rw [card_eq_sum_colLen μ, hrow₀, Finset.sum_range_succ, Finset.sum_range_one]
private theorem colReverse_apply_val {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (c : ↥μ.cells) : (colReverse Q.toTableau c).val =
      (Q ⟨(μ.colLen c.1.2 - 1 - c.1.1, c.1.2), colReverse_mem c⟩).val := by
  rw [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
private theorem pred_fst_lt {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {u v : ↥μ.cells} (hsnd : u.1.2 = v.1.2) (hfst : v.1.1 < u.1.1) :
    colReverse Q.toTableau u < colReverse Q.toTableau v := by
  rcases u with ⟨⟨_, _⟩, h₁⟩; rcases v with ⟨⟨_, _⟩, _⟩; subst hsnd; exact colReverse_col_anti Q
    hfst h₁
private theorem row_strict_of_adj {μ : YoungDiagram} {t : YoungTableau μ}
    (hadj : ∀ ⦃i j : ℕ⦄ (h : (i, j + 1) ∈ μ),
      t ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) h⟩ < t ⟨(i, j + 1), h⟩) :
    ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ μ),
      t ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hc⟩ < t ⟨(i, j₂), hc⟩ := by
  intro i j₁ j₂ hj hc; induction j₂ with
  | zero => omega
  | succ k ih =>
    rcases (by omega : j₁ = k ∨ j₁ < k) with rfl | hlt
    · exact hadj hc
    · exact (ih hlt (μ.up_left_mem le_rfl (Nat.le_succ k) hc)).trans (hadj hc)
private theorem col_strict_of_adj {μ : YoungDiagram} {t : YoungTableau μ}
    (hadj : ∀ ⦃i j : ℕ⦄ (h : (i + 1, j) ∈ μ),
      t ⟨(i, j), μ.up_left_mem (Nat.le_succ i) le_rfl h⟩ < t ⟨(i + 1, j), h⟩) :
    ∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ μ),
      t ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hc⟩ < t ⟨(i₂, j), hc⟩ := by
  intro i₁ i₂ j hi hc; induction i₂ with
  | zero => omega
  | succ k ih =>
    rcases (by omega : i₁ = k ∨ i₁ < k) with rfl | hlt
    · exact hadj hc
    · exact (ih hlt (μ.up_left_mem (Nat.le_succ k) le_rfl hc)).trans (hadj hc)
private theorem pred_of_tour_infix {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    {L : List ↥μ.cells} (hL : colorTour μ (colorFiber μ col c) = L) {u v : ↥μ.cells}
    (hv : col v = c) (hex : ∃ pre suf, L = pre ++ u :: v :: suf) : predCell col v = u := by
  rw [predCell_eq col hv, colorCellCycle_def, hL]; obtain ⟨pre, suf, rfl⟩ := hex
  set w := pre ++ u :: v :: suf; have hk : pre.length + 1 < w.length := by simp [w]
  have hstep := List.formPerm_apply_lt_getElem w (hL ▸ nodup_colorTour μ _) pre.length hk
  rw [show w[pre.length]'(Nat.lt_of_succ_lt hk) = u by simp [w],
    show w[pre.length + 1]'hk = v by simp [w]] at hstep
  exact w.formPerm.symm_apply_eq.mpr hstep.symm
private theorem pred_of_tour_cons {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    {u : ↥μ.cells} {rest : List ↥μ.cells} (hu : col u = c)
    (hL : colorTour μ (colorFiber μ col c) = u :: rest) :
    predCell col u = (u :: rest).getLast (List.cons_ne_nil u rest) := by
  rw [predCell_eq col hu, colorCellCycle_def, hL]
  exact (u :: rest).formPerm.symm_apply_eq.mpr (List.formPerm_apply_getLast u rest).symm
private theorem cCol_eq {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ)
    {L : List ↥μ.cells} (hpw : L.Pairwise (fun a b ↦ a.1.1 < b.1.1))
    (hm : ∀ u : ↥μ.cells, u ∈ L ↔ col u = c ∧ u.1.2 = j) :
    colorColCells μ (colorFiber μ col c) j = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (pairwise_fst_lt_colorColCells μ _ j) hpw
    ((List.perm_ext_iff_of_nodup (nodup_colorColCells μ _ j)
      (hpw.imp fun h heq ↦ absurd (heq ▸ h) (lt_irrefl _))).mpr
      fun u ↦ by rw [mem_colorColCells, mem_colorFiber, hm])
private theorem cCol_full_eq {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    colorColCells μ S j = (List.finRange (μ.colLen j)).map fun r ↦ cell r.val j r.isLt := by
  rw [colorColCells_def, List.filter_eq_self]; intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; simpa using hfull r.val r.isLt
private theorem len_cUnsl_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    (colorUnslashedCells μ S j).length =
      if IsSlashedCol μ S j then μ.colLen j - 1 else μ.colLen j := by
  rw [colorUnslashedCells_def]; split_ifs <;> simp [cCol_full_eq hfull]
private theorem get_cUnsl_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j r : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hr : r < (colorUnslashedCells μ S j).length) :
    (colorUnslashedCells μ S j)[r]'hr = cell r j (by
      have := len_cUnsl_full hfull; split_ifs at this <;> omega) := by
  have hlen : (colorUnslashedCells μ S j).length ≤ μ.colLen j := by
    rw [len_cUnsl_full hfull]; split_ifs <;> omega
  simp only [colorUnslashedCells_def]; split_ifs
  · rw [List.getElem_dropLast]; simp [cCol_full_eq hfull]
  · simp [cCol_full_eq hfull]
private theorem last_cCol_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hne : colorColCells μ S j ≠ []) :
    (colorColCells μ S j).getLast hne = cell (μ.colLen j - 1) j (by omega) := by
  rw [List.getLast_eq_getElem]; simp [cCol_full_eq hfull]
private theorem blue_pred_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < (colorUnslashedCells μ S j).length) :
    (colorCellCycle μ S)⁻¹ (cell i j (by
        have := len_cUnsl_full hfull; split_ifs at this <;> omega)) =
      cell (spiralPredIndex (colorUnslashedCells μ S j).length i) j (by
        have hlt := spiralPredIndex_lt hi0 hi
        have := len_cUnsl_full hfull; split_ifs at this <;> omega) := by
  have h1 := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hi0 hi
  rwa [get_cUnsl_full hfull hi, get_cUnsl_full hfull (spiralPredIndex_lt hi0 hi)] at h1
private theorem blue_pred_ge_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < μ.colLen j) : j ≤ ((colorCellCycle μ S)⁻¹ (cell i j hi)).1.2 := by
  by_cases hsl : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
  · rcases hsl with ⟨hsl, rfl⟩; have hlt := snd_lt_colorCellCycle_inv_slashed hsl
    rw [last_cCol_full hfull (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt; exact hlt.le
  · have hiU : i < (colorUnslashedCells μ S j).length := by
      rw [len_cUnsl_full hfull]; split_ifs with hs
      · have : i ≠ μ.colLen j - 1 := fun h ↦ hsl ⟨hs, h⟩; omega
      · exact hi
    rw [blue_pred_pos hfull hi0 hiU]
private theorem blue_pred_top_lt {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hprev : ∃ k < j, colorColCells μ S k ≠ []) :
    ((colorCellCycle μ S)⁻¹ (cell 0 j hpos)).1.2 < j := by
  classical
  let prevSet := (Finset.range j).filter (colorColCells μ S · ≠ []); obtain ⟨k, hkj, hnek⟩ := hprev
  have hkmem : k ∈ prevSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, hnek⟩
  let j₁ := prevSet.max' ⟨k, hkmem⟩; have hj₁mem := Finset.max'_mem prevSet ⟨k, hkmem⟩
  have hj₁lt : j₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp hj₁mem).1
  have hne_j : colorColCells μ S j ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [cCol_full_eq hfull] at this; omega
  have hinv := colorCellCycle_inv_top_of_prev hj₁lt (Finset.mem_filter.mp hj₁mem).2
    hne_j fun m hm₁ hm₂ ↦ by
      by_contra hnem; exact absurd (Finset.le_max' prevSet m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₂, hnem⟩)) (by omega)
  have h0eq : (colorColCells μ S j)[0]'(List.length_pos_iff.mpr hne_j) = cell 0 j hpos := by
    simp [cCol_full_eq hfull]
  rw [h0eq] at hinv
  rw [hinv, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]; exact hj₁lt
private theorem blueBlock_col_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL j : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hfull : ∀ k, jL ≤ k → k < μ.rowLen 0 → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hprev0 : ∃ k < jL, colorColCells μ S k ≠ [])
    (hjL : jL ≤ j) (hjR : j < μ.rowLen 0) {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen j) :
    colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₁ j (hi₁₂.trans hi₂))) <
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₂ j hi₂)) := by
  have hfj := hfull j hjL hjR
  have hm₁ := colorCellCycle_inv_mem_iff (μ := μ) (S := S) |>.mpr (hfj _ (hi₁₂.trans hi₂))
  have hm₂ := colorCellCycle_inv_mem_iff (μ := μ) (S := S) |>.mpr (hfj _ hi₂)
  rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁pos
  · obtain ⟨k, hkj, hnek⟩ := hprev0
    exact hQ _ hm₁ _ hm₂ ((blue_pred_top_lt hfj (by omega) ⟨k, hkj.trans_le hjL, hnek⟩).trans_le
      (blue_pred_ge_pos hfj hi₁₂ hi₂))
  · by_cases hi₂bot : IsSlashedCol μ S j ∧ i₂ = μ.colLen j - 1
    · rcases hi₂bot with ⟨hsl, rfl⟩
      have hp₁ := blue_pred_pos hfj hi₁pos (by rw [len_cUnsl_full hfj, ite_t hsl]; exact hi₁₂)
      have hlt := snd_lt_colorCellCycle_inv_slashed hsl
      rw [last_cCol_full hfj (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt
      exact hQ _ hm₁ _ hm₂ (by rw [hp₁]; exact hlt)
    · have hi₂U : i₂ < (colorUnslashedCells μ S j).length := by
        rw [len_cUnsl_full hfj]; split_ifs with hs
        · have : i₂ ≠ μ.colLen j - 1 := fun h ↦ hi₂bot ⟨hs, h⟩; omega
        · exact hi₂
      have hp₁ := blue_pred_pos hfj hi₁pos (hi₁₂.trans hi₂U)
      have hp₂ := blue_pred_pos hfj (hi₁pos.trans hi₁₂) hi₂U
      refine pred_fst_lt Q (by rw [hp₁, hp₂]) ?_; rw [hp₁, hp₂]
      exact spiralPredIndex_anti hi₁₂ hi₂U
private theorem blueBlock_row_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL j i : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hfull : ∀ k, jL ≤ k → k < μ.rowLen 0 → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hprev0 : ∃ k < jL, colorColCells μ S k ≠ [])
    (hjL : jL ≤ j) (hjR : j + 1 < μ.rowLen 0) (hi : i < μ.colLen (j + 1)) :
    colReverse Q.toTableau
        ((colorCellCycle μ S)⁻¹ (cell i j (hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j)))))
      < colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i (j + 1) hi)) := by
  have hfj := hfull j hjL (by omega); have hfj1 := hfull (j + 1) (by omega) hjR
  have hij : i < μ.colLen j := hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j))
  have hm₁ := colorCellCycle_inv_mem_iff (μ := μ) (S := S) |>.mpr (hfj _ hij)
  have hm₂ := colorCellCycle_inv_mem_iff (μ := μ) (S := S) |>.mpr (hfj1 _ hi)
  have hne_j : colorColCells μ S j ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [cCol_full_eq hfj] at this; omega
  have hne_j1 : colorColCells μ S (j + 1) ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [cCol_full_eq hfj1] at this; omega
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have htop1 :=
      colorCellCycle_inv_top_of_prev (Nat.lt_succ_self j) hne_j hne_j1 (fun _ _ _ ↦ by omega)
    have h0eq : (colorColCells μ S (j + 1))[0]'(List.length_pos_iff.mpr hne_j1) =
        cell 0 (j + 1) hi := by simp [cCol_full_eq hfj1]
    rw [h0eq] at htop1
    obtain ⟨k, hkj, hnek⟩ := hprev0; refine hQ _ hm₁ _ hm₂ ?_
    rw [htop1, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
    exact blue_pred_top_lt hfj hij ⟨k, hkj.trans_le hjL, hnek⟩
  · by_cases hbot : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
    · rcases hbot with ⟨hsl_j, hibot⟩
      have hcol_eq : μ.colLen (j + 1) = μ.colLen j := by
        have := μ.colLen_anti j (j + 1) (Nat.le_succ j); omega
      by_cases hsl_j1 : IsSlashedCol μ S (j + 1)
      · have hinv_j :=
          (colorCellCycle_inv_slashed hsl_j).1 (Nat.lt_succ_self j) hsl_j1 (fun _ _ _ ↦ by omega)
        rw [last_cCol_full hfj (by omega) hne_j, last_cCol_full hfj1 (by omega) hne_j1] at hinv_j
        have hlt_j1 := snd_lt_colorCellCycle_inv_slashed hsl_j1
        rw [last_cCol_full hfj1 (by omega) hne_j1] at hlt_j1
        have hcj : cell i j hij = cell (μ.colLen j - 1) j (by omega) :=
          Subtype.ext (Prod.ext hibot rfl)
        have hibot1 : i = μ.colLen (j + 1) - 1 := by omega
        have hcj1 : cell i (j + 1) hi = cell (μ.colLen (j + 1) - 1) (j + 1) (by omega) :=
          Subtype.ext (Prod.ext hibot1 rfl)
        refine hQ _ hm₁ _ hm₂ ?_; rw [hcj, hinv_j, hcj1]; exact hlt_j1
      · have hnoR : ∀ k > j + 1, colorColCells μ S k = [] := fun k hk ↦ by
          by_contra hne; exact hsl_j1 (isSlashedCol_iff.mpr
            ⟨by simp [cCol_full_eq hfj1]; omega, k, hk, hne⟩)
        have hinv_j := (colorCellCycle_inv_slashed hsl_j).2 hne_j1 hnoR fun k hk hsk ↦ by
          rcases (by omega : k = j + 1 ∨ j + 1 < k) with rfl | hgt
          · exact hsl_j1 hsk
          · exact colorColCells_ne_nil_of_slashed hsk (hnoR k hgt)
        have hlenU1 : (colorUnslashedCells μ S (j + 1)).length = μ.colLen (j + 1) := by
          rw [len_cUnsl_full hfj1, ite_f hsl_j1]
        have hdiv : (colorUnslashedCells μ S (j + 1)).length / 2 <
            (colorUnslashedCells μ S (j + 1)).length :=
          Nat.div_lt_self (by rw [hlenU1]; omega) Nat.one_lt_two
        rw [last_cCol_full hfj (by omega) hne_j, get_cUnsl_full hfj1 hdiv] at hinv_j
        have hp1 := blue_pred_pos hfj1 hipos (by rw [hlenU1]; exact hi)
        have hsp0 : spiralPredIndex (colorUnslashedCells μ S (j + 1)).length i = 0 := by
          rw [hlenU1, spiralPredIndex_apply]; split_ifs <;> omega
        have hcj : cell i j hij = cell (μ.colLen j - 1) j (by omega) :=
          Subtype.ext (Prod.ext hibot rfl)
        refine pred_fst_lt Q (by rw [hcj, hinv_j, hp1]) ?_
        rw [hcj, hinv_j, hp1]; dsimp only; rw [hsp0, hlenU1]; omega
    · have hiU : i < (colorUnslashedCells μ S j).length := by
        rw [len_cUnsl_full hfj]; split_ifs with hs
        · have : i ≠ μ.colLen j - 1 := fun h ↦ hbot ⟨hs, h⟩; omega
        · exact hij
      exact hQ _ hm₁ _ hm₂ (by
        rw [blue_pred_pos hfj hipos hiU]; exact blue_pred_ge_pos hfj1 hipos hi)
private theorem tour_three_01_unslashed {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {u₀ u₁ u₂ : ↥μ.cells} (hr2 : 2 ≤ μ.rowLen 0)
    (h0 : colorColCells μ S 0 = [u₀]) (h1 : colorColCells μ S 1 = [u₁, u₂])
    (h2 : ∀ j ≥ 2, colorColCells μ S j = []) : colorTour μ S = [u₀, u₁, u₂] := by
  have hnosl : ∀ j, ¬ IsSlashedCol μ S j := fun j hsl ↦ by
    obtain ⟨hl, j', hj', hne⟩ := isSlashedCol_iff.mp hsl
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · simp [h0] at hl
    · exact hne (h2 j' hj')
    · rw [h2 j hj2] at hl; simp at hl
  have hsl_nil : colorSlashedCells μ S = [] := by
    rw [colorSlashedCells_def]; exact List.filterMap_eq_nil_iff.mpr fun j _ ↦ by simp [hnosl j]
  have hU0 : colSpiral (colorUnslashedCells μ S 0) = [u₀] := by
    rw [colorUnslashedCells_def, ite_f (hnosl 0), h0]; simp [colSpiral_def]
  have hU1 : colSpiral (colorUnslashedCells μ S 1) = [u₁, u₂] := by
    rw [colorUnslashedCells_def, ite_f (hnosl 1), h1]; simp [colSpiral_def]
  have hrange : List.range (μ.rowLen 0) = [0, 1] ++ (List.range (μ.rowLen 0)).drop 2 := by
    conv_lhs => rw [← List.take_append_drop 2 (List.range (μ.rowLen 0)), List.take_range,
      Nat.min_eq_left hr2]
    rfl
  have hdrop : ((List.range (μ.rowLen 0)).drop 2).flatMap
      (fun j ↦ colSpiral (colorUnslashedCells μ S j)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
      obtain ⟨k, _, rfl⟩ := List.getElem_of_mem hj
      rw [List.getElem_drop, List.getElem_range, colorUnslashedCells_def, ite_f (hnosl (2 + k)),
        h2 (2 + k) (by omega), colSpiral_nil]
  rw [colorTour_def, hrange, List.flatMap_append, hdrop, hsl_nil]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_nil]
  rw [hU0, hU1]; rfl

/-! ### Construction 4.10 and Lemma 4.11 -/

private theorem colLen_one_bounds {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3) :
    1 ≤ (YoungDiagram.ofPartition lam).colLen 1 ∧ (YoungDiagram.ofPartition lam).colLen 1 ≤ 3 := by
  set μ := YoungDiagram.ofPartition lam; obtain ⟨hle, hsum, _⟩ := sort_two_props hα
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  refine ⟨?_, hcol0 ▸ μ.colLen_anti 0 1 (Nat.zero_le 1)⟩; by_contra hlt
  have hr0 : μ.rowLen 0 ≤ 1 := by
    by_contra hr1; have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 0)); omega
  have hsum_le : μ.card ≤ 3 := by
    rw [card_eq_sum_colLen μ]
    rcases (by omega : μ.rowLen 0 = 0 ∨ μ.rowLen 0 = 1) with h0 | h1
    · simp [h0]
    · simp [h1, hcol0]
  omega

/-- Admissible tableau $Q$ of Construction 4.10: $T_\lambda$
when $\lambda'_2 \le 2$ and `colSuperstandardSwapTwoThree` when $\lambda'_2 = 3$. -/
noncomputable def alphaThreeColThreeTableau {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (_hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (_hBox : lam ∈ boundingBox α) (_ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3) :
    StandardYoungTableau (YoungDiagram.ofPartition lam) :=
  if hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 3 then
    colSuperstandardSwapTwoThree (YoungDiagram.ofPartition lam) hcol0 (by omega)
  else StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)

/-- The tableau `alphaThreeColThreeTableau` of Construction 4.10 is admissible. -/
theorem isAdmissible_alphaThreeColThreeTableau {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3) :
    IsAdmissible (alphaThreeColThreeTableau hα hBox ha₂ hcol0) := by
  dsimp only [alphaThreeColThreeTableau]; split_ifs with hcol1
  · exact isAdmissible_colSuperstandardSwapTwoThree _ hcol0 (by omega)
  · exact isAdmissible_colSuperstandard _

private noncomputable def alphaThreeColThreeCase1 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 1)
    (hne411 : lam.parts ≠ (([4, 1, 1] : List ℕ) : Multiset ℕ)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  set μ := YoungDiagram.ofPartition lam
  have hcol0' : μ.colLen 0 = 3 := hcol0; have hcol1' : μ.colLen 1 = 1 := hcol1
  have hcolj : ∀ j ≥ 1, j < μ.rowLen 0 → μ.colLen j = 1 := fun j hj1 hjL ↦ by
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hjL)
    have := hcol1' ▸ μ.colLen_anti 1 j hj1; omega
  have hr5 : 5 ≤ μ.rowLen 0 := by
    obtain ⟨hle, hsum, _⟩ := sort_two_props hα
    have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
    have hcard_eq : μ.card = 3 + (μ.rowLen 0 - 1) := by
      have hr1 : 1 ≤ μ.rowLen 0 := Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0)))
      obtain ⟨m, hm⟩ : ∃ m, μ.rowLen 0 = m + 1 := ⟨μ.rowLen 0 - 1, by omega⟩
      rw [card_eq_sum_colLen μ, hm, Finset.sum_range_succ']; simp only [hcol0']
      rw [Finset.sum_congr rfl fun k hk ↦ hcolj (k + 1) (by omega)
        (by rw [hm]; have := Finset.mem_range.mp hk; omega)]; simp; omega
    by_contra hlt; have hr4 : μ.rowLen 0 = 4 := by omega
    have hrl : ∀ r, (r = 1 ∨ r = 2) → μ.rowLen r = 1 := fun r hr ↦ by
      have hrc : r < μ.colLen 0 := by omega
      have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hrc)
      have hn : ¬ (r, 1) ∈ μ := fun h ↦ by
        have hlt1 := YoungDiagram.mem_iff_lt_colLen.mp h
        have hle1 : μ.colLen 1 ≤ 1 := hcol1'.le
        have hle_r : r < 1 := hlt1.trans_le hle1
        omega
      have hn' := mt YoungDiagram.mem_iff_lt_rowLen.mpr hn
      omega
    have hrowLens : μ.rowLens = [4, 1, 1] := List.ext_getElem
      (by rw [YoungDiagram.length_rowLens, hcol0']; rfl) fun i hi _ ↦ by
        have hi3 : i < 3 := by rw [YoungDiagram.length_rowLens, hcol0'] at hi; exact hi
        have hget := (List.getD_eq_getElem _ 0 hi).symm.trans (YoungDiagram.getD_rowLens μ i)
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hget.trans hr4
        · exact hget.trans (hrl 1 (Or.inl rfl))
        · exact hget.trans (hrl 2 (Or.inr rfl))
    exact hne411 (by rw [← lam.parts.sort_eq (· ≥ ·),
      ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, hrowLens])
  let u00 : ↥μ.cells := cell 0 0 (by omega); let u10 : ↥μ.cells := cell 1 0 (by omega)
  let u20 : ↥μ.cells := cell 2 0 (by omega); let u01 : ↥μ.cells := cell 0 1 (by omega)
  let u02 : ↥μ.cells := cell 0 2 (by rw [hcolj 2 (by omega) (by omega)]; exact Nat.one_pos)
  let u03 : ↥μ.cells := cell 0 3 (by rw [hcolj 3 (by omega) (by omega)]; exact Nat.one_pos)
  let col : ↥μ.cells → BoxColor :=
    fun u ↦ if u.1 = (1, 0) ∨ u.1 = (0, 1) ∨ u.1 = (0, 3) then .red else .blue
  let Q := StandardYoungTableau.colSuperstandard μ
  have hRed : (colorFiber μ col .red).card = a₂ := by
    have hfib : colorFiber μ col .red = {u10, u01, u03} := by
      ext u; simp only [mem_colorFiber, Finset.mem_insert, Finset.mem_singleton, col,
        Subtype.ext_iff]; split_ifs with h <;> simp [h, u10, u01, u03]
    rw [hfib, ha₂, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u10, u01, u03]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u01, u03]), Finset.card_singleton]
  have hcol_r : ∀ u : ↥μ.cells, col u = .red ↔ u = u10 ∨ u = u01 ∨ u = u03 := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u10, u01, u03]; split_ifs with h <;> simp [h]
  have hcol_b : ∀ u : ↥μ.cells, col u = .blue ↔ ¬ (u = u10 ∨ u = u01 ∨ u = u03) := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u10, u01, u03]; split_ifs with h <;> simp [h]
  have hcr : ∀ j, colorColCells μ (colorFiber μ col .red) j =
      if j = 0 then [u10] else if j = 1 then [u01] else if j = 3 then [u03] else [] := fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 3 ∨ (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3)) with
      rfl | rfl | rfl | ⟨h0, h1, h3⟩
    · simp only [↓reduceIte]
      exact cCol_eq col .red 0 (List.pairwise_singleton _ _) fun u ↦ by
        simp only [List.mem_singleton, hcol_r]
        exact ⟨fun h ↦ ⟨Or.inl h, h ▸ rfl⟩, fun ⟨h, hc⟩ ↦
          h.elim id (by rintro (rfl | rfl) <;> simp [u01, u03] at hc)⟩
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact cCol_eq col .red 1 (List.pairwise_singleton _ _) fun u ↦ by
        simp only [List.mem_singleton, hcol_r]
        exact ⟨fun h ↦ ⟨Or.inr (Or.inl h), h ▸ rfl⟩, fun ⟨h, hc⟩ ↦ by
          rcases h with rfl | rfl | rfl <;> [simp [u10] at hc; rfl; simp [u03] at hc]⟩
    · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact cCol_eq col .red 3 (List.pairwise_singleton _ _) fun u ↦ by
        simp only [List.mem_singleton, hcol_r]
        exact ⟨fun h ↦ ⟨Or.inr (Or.inr h), h ▸ rfl⟩, fun ⟨h, hc⟩ ↦ by
          rcases h with rfl | rfl | rfl <;> [simp [u10] at hc; simp [u01] at hc; rfl]⟩
    · rw [ite_f h0, ite_f h1, ite_f h3]
      exact cCol_eq col .red j .nil fun u ↦ by
        simp only [List.not_mem_nil, false_iff, not_and, hcol_r]
        rintro (rfl | rfl | rfl) hc
        · exact h0 (by simpa [u10] using hc.symm)
        · exact h1 (by simpa [u01] using hc.symm)
        · exact h3 (by simpa [u03] using hc.symm)
  have htr : colorTour μ (colorFiber μ col .red) = [u10, u01, u03] := by
    have hnosl : ∀ j, ¬ IsSlashedCol μ (colorFiber μ col .red) j := fun j hsl ↦ by
      obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl; rw [hcr j] at h2; split_ifs at h2 <;> simp at h2
    have hsl_nil : colorSlashedCells μ (colorFiber μ col .red) = [] := by
      rw [colorSlashedCells_def]; exact List.filterMap_eq_nil_iff.mpr fun j _ ↦ by simp [hnosl j]
    have hU : ∀ j, colSpiral (colorUnslashedCells μ (colorFiber μ col .red) j) =
        colorColCells μ (colorFiber μ col .red) j := fun j ↦ by
      rw [colorUnslashedCells_def, ite_f (hnosl j), hcr j]; split_ifs <;> simp [colSpiral_def]
    have hrange : List.range (μ.rowLen 0) = [0, 1, 2, 3] ++ (List.range (μ.rowLen 0)).drop 4 := by
      conv_lhs => rw [← List.take_append_drop 4 (List.range (μ.rowLen 0)), List.take_range,
        Nat.min_eq_left (by omega)]
      rfl
    have hdrop : ((List.range (μ.rowLen 0)).drop 4).flatMap
        (fun j ↦ colSpiral (colorUnslashedCells μ (colorFiber μ col .red) j)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
        obtain ⟨k, _, rfl⟩ := List.getElem_of_mem hj
        rw [List.getElem_drop, List.getElem_range, hU, hcr, ite_f (by omega), ite_f (by omega),
          ite_f (by omega)]
    rw [colorTour_def, hrange, List.flatMap_append, hdrop, hsl_nil]; simp [hU, hcr]
  have hp_u10 : predCell col u10 = u03 := pred_of_tour_cons col (by simp [col, u10]) htr
  have hp_u01 : predCell col u01 = u10 :=
    pred_of_tour_infix col htr (by simp [col, u01]) ⟨[], [u03], rfl⟩
  have hp_u03 : predCell col u03 = u01 :=
    pred_of_tour_infix col htr (by simp [col, u03]) ⟨[u10], [], rfl⟩
  have hb0 : colorColCells μ (colorFiber μ col .blue) 0 = [u00, u20] :=
    cCol_eq col .blue 0 (by simp [u00, u20]) fun u ↦ by
      simp only [List.mem_pair, hcol_b]
      refine ⟨fun h ↦ ?_, fun ⟨h, hc⟩ ↦ ?_⟩
      · rcases h with rfl | rfl <;> simp [Subtype.ext_iff, u00, u20, u10, u01, u03]
      · rcases u with ⟨⟨r, c⟩, hu⟩
        have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
        dsimp only at hc; subst hc; rw [hcol0'] at huc
        simp [Subtype.ext_iff, u00, u20, u10, u01, u03] at h ⊢; omega
  have hb1 : colorColCells μ (colorFiber μ col .blue) 1 = [] :=
    cCol_eq col .blue 1 .nil fun u ↦ by
      simp only [List.not_mem_nil, false_iff, not_and, hcol_b]
      intro h hc; rcases u with ⟨⟨r, c⟩, hu⟩
      have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
      dsimp only at hc; subst hc; rw [hcol1'] at huc
      simp [Subtype.ext_iff, u10, u01, u03] at h; omega
  have hb3 : colorColCells μ (colorFiber μ col .blue) 3 = [] :=
    cCol_eq col .blue 3 .nil fun u ↦ by
      simp only [List.not_mem_nil, false_iff, not_and, hcol_b]
      intro h hc; rcases u with ⟨⟨r, c⟩, hu⟩
      have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
      have h3c := hcolj 3 (by omega) (by omega)
      dsimp only at hc; subst hc; rw [h3c] at huc
      simp [Subtype.ext_iff, u10, u01, u03] at h; omega
  have hbg : ∀ {j : ℕ} (hj2 : 2 ≤ j) (hj3 : j ≠ 3) (hjL : j < μ.rowLen 0),
      colorColCells μ (colorFiber μ col .blue) j =
        [cell 0 j (by rw [hcolj j (by omega) hjL]; exact Nat.one_pos)] := fun {j} hj2 hj3 hjL ↦
    cCol_eq col .blue j (List.pairwise_singleton _ _) fun u ↦ by
      rcases u with ⟨⟨r, c⟩, hu⟩; have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
      have hjc := hcolj j (by omega) hjL
      simp only [List.mem_singleton, Subtype.ext_iff, Prod.ext_iff, col]
      refine ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨hcol, hc⟩ ↦ ?_⟩
      · subst hr hc; rw [ite_f (by simp; omega)]; exact ⟨rfl, rfl⟩
      · subst hc; exact ⟨by omega, rfl⟩
  have hb2 := hbg le_rfl (by omega) (by omega : 2 < μ.rowLen 0)
  have hsl0 : IsSlashedCol μ (colorFiber μ col .blue) 0 :=
    isSlashedCol_iff.mpr ⟨by simp [hb0], 2, by omega, by simp [hb2]⟩
  have hnosl : ∀ j ≥ 1, ¬ IsSlashedCol μ (colorFiber μ col .blue) j := fun j hj hsl ↦ by
    obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
    have hle : (colorColCells μ (colorFiber μ col .blue) j).length ≤ μ.colLen j := by
      rw [colorColCells_def]
      exact (List.length_filter_le _ _).trans (by simp only [List.length_map, List.length_finRange,
        le_rfl])
    by_cases hjL : j < μ.rowLen 0
    · have := hcolj j hj hjL; omega
    · rw [colorColCells_eq_nil_of_le (not_lt.mp hjL)] at h2; simp at h2
  have hp_u00 : predCell col u00 = u20 := by
    rw [predCell_eq col (show col u00 = .blue by simp [col, u00])]
    simpa [hb0] using colorCellCycle_inv_top_first_of_slashed hsl0 (fun _ _ ↦ by omega)
      (fun _ _ ↦ by omega)
  have hp_u20 : predCell col u20 = cell 0 (μ.rowLen 0 - 1)
      (by rw [hcolj (μ.rowLen 0 - 1) (by omega) (by omega)]; exact Nat.one_pos) := by
    rw [predCell_eq col (show col u20 = .blue by simp [col, u20])]
    have hlast_ne : μ.rowLen 0 - 1 ≠ 3 := by omega
    have hne_last : colorColCells μ (colorFiber μ col .blue) (μ.rowLen 0 - 1) ≠ [] := by
      rw [hbg (by omega) hlast_ne (by omega)]; simp
    have hinv := (colorCellCycle_inv_slashed hsl0).2 hne_last
      (fun k hk ↦ colorColCells_eq_nil_of_le (by omega)) hnosl
    have hU : colorUnslashedCells μ (colorFiber μ col .blue) (μ.rowLen 0 - 1) =
        [cell 0 (μ.rowLen 0 - 1)
          (by rw [hcolj (μ.rowLen 0 - 1) (by omega) (by omega)]; exact Nat.one_pos)] := by
      rw [colorUnslashedCells_def, ite_f (hnosl _ (by omega)), hbg (by omega) hlast_ne (by omega)]
    simpa [hb0, hU] using hinv
  have hp_step_b : ∀ {j₁ j₂ : ℕ} (hj₁ : 0 < μ.colLen j₁) (hj₂ : 0 < μ.colLen j₂) (hj : j₁ < j₂)
      (h1 : colorColCells μ (colorFiber μ col .blue) j₁ = [cell 0 j₁ hj₁])
      (h2 : colorColCells μ (colorFiber μ col .blue) j₂ = [cell 0 j₂ hj₂])
      (hm : ∀ k, j₁ < k → k < j₂ → colorColCells μ (colorFiber μ col .blue) k = []),
      predCell col (cell 0 j₂ hj₂) = cell 0 j₁ hj₁ := fun {j₁ j₂} hj₁ hj₂ hj h1 h2 hm ↦ by
    rw [predCell_eq col (mem_colorFiber.mp (mem_colorColCells.mp (by rw [h2]; simp)).1)]
    have hinv := colorCellCycle_inv_top_of_prev hj (by rw [h1]; simp) (by rw [h2]; simp) hm
    have hUj₁ : colorUnslashedCells μ (colorFiber μ col .blue) j₁ = [cell 0 j₁ hj₁] := by
      rcases Nat.eq_zero_or_pos j₁ with rfl | hj1p
      · rw [colorUnslashedCells_def, ite_t hsl0, hb0]; exact absurd h1 (by simp [hb0])
      · rw [colorUnslashedCells_def, ite_f (hnosl _ hj1p), h1]
    simpa [h2, hUj₁] using hinv
  have hp_u02 : predCell col u02 = u00 := by
    rw [predCell_eq col (show col u02 = .blue by simp [col, u02])]
    have hinv := colorCellCycle_inv_top_of_prev (μ := μ) (S := colorFiber μ col .blue)
      (j₁ := 0) (j₂ := 2) (by omega) (by simp [hb0]) (by simp [hb2])
      (fun j _ _ ↦ by rw [show j = 1 by omega, hb1])
    have hU0 : colorUnslashedCells μ (colorFiber μ col .blue) 0 = [u00] := by
      rw [colorUnslashedCells_def, ite_t hsl0, hb0]; rfl
    have h0eq : (colorColCells μ (colorFiber μ col .blue) 2)[0]'(by simp [hb2]) = u02 := by
      simp [hb2, u02]
    rw [h0eq] at hinv; simpa [hU0] using hinv
  have h04 : 0 < μ.colLen 4 := by rw [hcolj 4 (by omega) (by omega)]; exact Nat.one_pos
  have hp_u04 : predCell col (cell 0 4 h04) = u02 :=
    hp_step_b (by rw [hcolj 2 (by omega) (by omega)]; exact Nat.one_pos) h04 (by omega) hb2
      (hbg (by omega) (by omega) (by omega)) (fun k _ _ ↦ by rw [show k = 3 by omega, hb3])
  have hQ_tail : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0) (hj0 : 0 < μ.colLen j),
      (colReverse Q.toTableau (cell 0 j hj0)).val = j + 2 := fun j hj1 hjL hj0 ↦ by
    rw [colReverse_apply_val, StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
      YoungDiagram.readingIndex_def]
    have hsum_j : ∑ k ∈ Finset.range j, μ.transpose.rowLen k = 3 + (j - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj1), YoungDiagram.rowLen_transpose,
        hcol0']
      have hsub : ∑ k ∈ (Finset.range j).erase 0, μ.transpose.rowLen k = j - 1 := by
        calc ∑ k ∈ (Finset.range j).erase 0, μ.transpose.rowLen k
            = ∑ _k ∈ (Finset.range j).erase 0, 1 := Finset.sum_congr rfl fun k hk ↦ by
                rw [YoungDiagram.rowLen_transpose]
                exact hcolj k (Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)
                  ((Finset.mem_range.mp (Finset.mem_erase.mp hk).2).trans hjL)
          _ = j - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hj1)]
      rw [hsub]
    simp only [hcolj j hj1 hjL, Nat.sub_self, hsum_j]; omega
  have hQ0 : ∀ (r : ℕ) (hr : r < 3), (colReverse Q.toTableau (cell r 0 (by omega))).val = 2 - r :=
    fun r hr ↦ by
      rw [colReverse_apply_val, StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
        YoungDiagram.readingIndex_zero]; dsimp only; rw [hcol0']
  exact AlphaColoring.ofBoxColor hBox hα col hRed
    (row_strict_of_adj fun i j hc ↦ by
      have hjL : j + 1 < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      have hi0 : i = 0 := by
        have hlt_col : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hc1 := hcolj (j + 1) (by omega) hjL
        omega
      subst hi0
      have hj0 : 0 < μ.colLen j :=
        YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.le_succ j) hc)
      have hj1 : 0 < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
      simp only [colorPermutedTableau_apply, Fin.lt_def]
      change (colReverse Q.toTableau (predCell col (cell 0 j hj0))).val <
        (colReverse Q.toTableau (predCell col (cell 0 (j + 1) hj1))).val
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | rfl | hj4
      · rw [show cell 0 0 hj0 = u00 from rfl, show cell 0 1 hj1 = u01 from rfl, hp_u00, hp_u01,
          hQ0 2 (by omega), hQ0 1 (by omega)]; decide
      · rw [show cell 0 1 hj0 = u01 from rfl, show cell 0 2 hj1 = u02 from rfl, hp_u01, hp_u02,
          hQ0 1 (by omega), hQ0 0 (by omega)]; decide
      · rw [show cell 0 2 hj0 = u02 from rfl, show cell 0 3 hj1 = u03 from rfl, hp_u02, hp_u03,
          hQ0 0 (by omega), hQ_tail 1 le_rfl (by omega) (by omega)]; decide
      · rw [show cell 0 3 hj0 = u03 from rfl, hp_u03, show cell 0 4 hj1 = cell 0 4 h04 from rfl,
          hp_u04, hQ_tail 1 le_rfl (by omega) (by omega), hQ_tail 2 (by omega) (by omega) _]; decide
      · have h2j : 2 ≤ j := by omega
        have h3j : j + 1 ≠ 3 := by omega
        have h4j : j ≠ 3 := by omega
        have hjL_j : j < μ.rowLen 0 := by omega
        rw [hp_step_b hj0 hj1 (Nat.lt_succ_self j) (hbg h2j h4j hjL_j)
          (hbg (by omega) h3j hjL) (fun _ _ _ ↦ by omega)]
        by_cases hj4eq : j = 4
        · subst hj4eq; rw [show cell 0 4 hj0 = cell 0 4 h04 from rfl, hp_u04,
            hQ_tail 2 (by omega) (by omega) _, hQ_tail 4 (by omega) (by omega) _]; decide
        · have hjm1 : 0 < μ.colLen (j - 1) :=
            YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
          have h2jm1 : 2 ≤ j - 1 := by omega
          have h3jm1 : j - 1 ≠ 3 := by omega
          have hjL_jm1 : j - 1 < μ.rowLen 0 := by omega
          rw [hp_step_b hjm1 hj0 (by omega : j - 1 < j) (hbg h2jm1 h3jm1 hjL_jm1)
            (hbg h2j h4j hjL_j) (fun _ _ _ ↦ by omega),
            hQ_tail (j - 1) (by omega) hjL_jm1 _, hQ_tail j (by omega) hjL_j _]; omega)
    (col_strict_of_adj fun i j hc ↦ by
      have hltL : j < μ.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
        (μ.rowLen_anti 0 (i + 1) (by omega))
      have hj0 : j = 0 := by
        by_contra hne
        have hjc := hcolj j (Nat.pos_of_ne_zero hne) hltL
        have hltc : i + 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
        omega
      subst hj0; have hi3 : i + 1 < 3 := hcol0' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
      simp only [colorPermutedTableau_apply, Fin.lt_def]
      change (colReverse Q.toTableau (predCell col (cell i 0 (by omega)))).val <
        (colReverse Q.toTableau (predCell col (cell (i + 1) 0 (by omega)))).val
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [show cell 0 0 (by omega) = u00 from rfl, show cell 1 0 (by omega) = u10 from rfl,
          hp_u00, hp_u10, hQ0 2 (by omega), hQ_tail 3 (by omega) (by omega) _]; decide
      · rw [show cell 1 0 (by omega) = u10 from rfl, show cell 2 0 (by omega) = u20 from rfl,
          hp_u10, hp_u20, hQ_tail 3 (by omega) (by omega) _,
          hQ_tail (μ.rowLen 0 - 1) (by omega) (by omega) _]; omega)

private noncomputable def alphaThreeColThreeCase2 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 2) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  set μ := YoungDiagram.ofPartition lam
  have hcol0' : μ.colLen 0 = 3 := hcol0; have hcol1' : μ.colLen 1 = 2 := hcol1
  have hr3 : 3 ≤ μ.rowLen 0 := by
    obtain ⟨hle, hsum, _⟩ := sort_two_props hα
    have hcard : μ.card = n := YoungDiagram.card_ofPartition lam; by_contra hlt
    have hle5 : μ.card ≤ 5 := by
      rw [card_eq_sum_colLen μ]
      rcases (by omega : μ.rowLen 0 = 0 ∨ μ.rowLen 0 = 1 ∨ μ.rowLen 0 = 2) with h | h | h <;>
        simp [h, hcol0', hcol1', Finset.sum_range_succ]
    omega
  have h02 : 0 < μ.colLen 2 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hr3)
  let u00 : ↥μ.cells := cell 0 0 (by omega); let u10 : ↥μ.cells := cell 1 0 (by omega)
  let u20 : ↥μ.cells := cell 2 0 (by omega); let u01 : ↥μ.cells := cell 0 1 (by omega)
  let u11 : ↥μ.cells := cell 1 1 (by omega); let u02 : ↥μ.cells := cell 0 2 h02
  let col : ↥μ.cells → BoxColor :=
    fun u ↦ if u.1 = (1, 0) ∨ u.1 = (0, 1) ∨ u.1 = (1, 1) then .red else .blue
  let Q := StandardYoungTableau.colSuperstandard μ
  have hRed : (colorFiber μ col .red).card = a₂ := by
    have hfib : colorFiber μ col .red = {u10, u01, u11} := by
      ext u; simp only [mem_colorFiber, Finset.mem_insert, Finset.mem_singleton, col,
        Subtype.ext_iff]; split_ifs with h <;> simp [h, u10, u01, u11]
    rw [hfib, ha₂, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u10, u01, u11]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u01, u11]), Finset.card_singleton]
  have hcol_r : ∀ u : ↥μ.cells, col u = .red ↔ u = u10 ∨ u = u01 ∨ u = u11 := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u10, u01, u11]; split_ifs with h <;> simp [h]
  have hcol_b : ∀ u : ↥μ.cells, col u = .blue ↔ ¬ (u = u10 ∨ u = u01 ∨ u = u11) := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u10, u01, u11]; split_ifs with h <;> simp [h]
  have htr : colorTour μ (colorFiber μ col .red) = [u10, u01, u11] :=
    tour_three_01_unslashed (by omega)
      (cCol_eq col .red 0 (List.pairwise_singleton _ _) fun u ↦ by
        simp only [List.mem_singleton, hcol_r]
        exact ⟨fun h ↦ ⟨Or.inl h, h ▸ rfl⟩, fun ⟨h, hc⟩ ↦
          h.elim id (by rintro (rfl | rfl) <;> simp [u01, u11] at hc)⟩)
      (cCol_eq col .red 1 (by simp [u01, u11]) fun u ↦ by
        simp only [List.mem_pair, hcol_r]
        exact ⟨fun h ↦ ⟨by rcases h with rfl | rfl <;> simp, by rcases h with rfl | rfl <;> rfl⟩,
          fun ⟨h, hc⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all [u10, u01, u11]⟩)
      fun j hj2 ↦ cCol_eq col .red j .nil fun u ↦ by
        simp only [List.not_mem_nil, false_iff, not_and, hcol_r]
        rintro (rfl | rfl | rfl) hc <;> simp [u10, u01, u11] at hc <;> omega
  have hp_u10 : predCell col u10 = u11 := pred_of_tour_cons col (by simp [col, u10]) htr
  have hp_u01 : predCell col u01 = u10 :=
    pred_of_tour_infix col htr (by simp [col, u01]) ⟨[], [u11], rfl⟩
  have hp_u11 : predCell col u11 = u01 :=
    pred_of_tour_infix col htr (by simp [col, u11]) ⟨[u10], [], rfl⟩
  have hb0 : colorColCells μ (colorFiber μ col .blue) 0 = [u00, u20] :=
    cCol_eq col .blue 0 (by simp [u00, u20]) fun u ↦ by
      simp only [List.mem_pair, hcol_b]
      refine ⟨fun h ↦ ?_, fun ⟨h, hc⟩ ↦ ?_⟩
      · rcases h with rfl | rfl <;> simp [Subtype.ext_iff, u00, u20, u10, u01, u11]
      · rcases u with ⟨⟨r, c⟩, hu⟩
        have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
        dsimp only at hc; subst hc; rw [hcol0'] at huc
        simp [Subtype.ext_iff, u00, u20, u10, u01, u11] at h ⊢; omega
  have hb1 : colorColCells μ (colorFiber μ col .blue) 1 = [] :=
    cCol_eq col .blue 1 .nil fun u ↦ by
      simp only [List.not_mem_nil, false_iff, not_and, hcol_b]
      intro h hc; rcases u with ⟨⟨r, c⟩, hu⟩
      have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
      dsimp only at hc; subst hc; rw [hcol1'] at huc
      simp [Subtype.ext_iff, u10, u01, u11] at h; omega
  have hfull : ∀ k, 2 ≤ k → k < μ.rowLen 0 →
      ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ colorFiber μ col .blue :=
    fun k hk _ r hr ↦ mem_colorFiber.mpr (by dsimp [col]; rw [ite_f (by simp; omega)])
  have hne2 : colorColCells μ (colorFiber μ col .blue) 2 ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [cCol_full_eq (hfull 2 le_rfl hr3)] at this; omega
  have hsl0 : IsSlashedCol μ (colorFiber μ col .blue) 0 :=
    isSlashedCol_iff.mpr ⟨by simp [hb0], 2, by omega, hne2⟩
  have hp_u00 : predCell col u00 = u20 := by
    rw [predCell_eq col (show col u00 = .blue by simp [col, u00])]
    simpa [hb0] using colorCellCycle_inv_top_first_of_slashed hsl0 (fun _ _ ↦ by omega)
      (fun _ _ ↦ by omega)
  have hp_u20_snd : 2 ≤ (predCell col u20).1.2 := by
    have hc : col u20 = .blue := by simp [col, u20]
    rw [predCell_eq col hc]
    have hlt := snd_lt_colorCellCycle_inv_slashed hsl0
    have hlast : (colorColCells μ (colorFiber μ col .blue) 0).getLast
        (colorColCells_ne_nil_of_slashed hsl0) = u20 := by simp [hb0]
    rw [hlast] at hlt
    have hne1 : ((colorCellCycle μ (colorFiber μ col .blue))⁻¹ u20).1.2 ≠ 1 := fun h1 ↦ by
      have hm := mem_colorColCells.mpr ⟨colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr hc), h1⟩
      rw [hb1] at hm; simp at hm
    have hu20_0 : u20.1.2 = 0 := rfl; omega
  have hp_u02 : predCell col u02 = u00 := by
    rw [predCell_eq col (show col u02 = .blue by simp [col, u02])]
    have hinv := colorCellCycle_inv_top_of_prev (μ := μ) (S := colorFiber μ col .blue)
      (j₁ := 0) (j₂ := 2) (by omega) (by simp [hb0]) hne2
      (fun j _ _ ↦ by rw [show j = 1 by omega, hb1])
    have hU0 : colorUnslashedCells μ (colorFiber μ col .blue) 0 = [u00] := by
      rw [colorUnslashedCells_def, ite_t hsl0, hb0]; rfl
    have h0eq : (colorColCells μ (colorFiber μ col .blue) 2)[0]'(List.length_pos_iff.mpr hne2) =
        u02 := by simp [cCol_full_eq (hfull 2 le_rfl hr3), u02]
    rw [h0eq] at hinv; simpa [hU0] using hinv
  have hQ_snd : ∀ u v : ↥μ.cells, u.1.2 < v.1.2 →
      colReverse Q.toTableau u < colReverse Q.toTableau v :=
    fun _ _ h ↦ colReverse_colSuperstandard_lt_of_snd_lt h
  have hprev0 : ∃ k < 2, colorColCells μ (colorFiber μ col .blue) k ≠ [] :=
    ⟨0, by omega, by simp [hb0]⟩
  exact AlphaColoring.ofBoxColor hBox hα col hRed
    (row_strict_of_adj fun i j hc ↦ by
      have hjL : j + 1 < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · have hi2 : i < 2 := hcol1' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i 0 (by omega))) <
          colReverse Q.toTableau (predCell col (cell i 1 (by omega)))
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [show cell 0 0 _ = u00 from rfl, show cell 0 1 _ = u01 from rfl, hp_u00, hp_u01]
          exact colReverse_col_anti Q (by omega) u20.2
        · rw [show cell 1 0 _ = u10 from rfl, show cell 1 1 _ = u11 from rfl, hp_u10, hp_u11]
          exact pred_fst_lt Q rfl (by simp [u01, u11])
      · have hi2 : i < μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hi_lt2 : i < 2 := hi2.trans_le (hcol1' ▸ μ.colLen_anti 1 2 (by omega))
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i 1 (by omega))) <
          colReverse Q.toTableau (predCell col (cell i 2 hi2))
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [show cell 0 1 _ = u01 from rfl, show cell 0 2 _ = u02 from rfl, hp_u01, hp_u02]
          exact colReverse_col_anti Q (by omega) u10.2
        · have hge2 : 2 ≤ (predCell col (cell 1 2 hi2)).1.2 := by
            rw [predCell_eq col (mem_colorFiber.mp (hfull 2 le_rfl hr3 1 hi2))]
            exact blue_pred_ge_pos (hfull 2 le_rfl hr3) (by omega) hi2
          rw [show cell 1 1 _ = u11 from rfl, hp_u11]; exact hQ_snd _ _ (by dsimp only [u01]; omega)
      · have hi_j : i < μ.colLen j :=
          YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.le_succ j) hc)
        have hi_j1 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i j hi_j)) <
          colReverse Q.toTableau (predCell col (cell i (j + 1) hi_j1))
        rw [predCell_eq col (mem_colorFiber.mp (hfull j hj2 (by omega) i hi_j)),
          predCell_eq col (mem_colorFiber.mp (hfull (j + 1) (by omega) hjL i hi_j1))]
        exact blueBlock_row_strict Q (fun _ _ _ _ h ↦ hQ_snd _ _ h) hfull hprev0 hj2 hjL hi_j1)
    (col_strict_of_adj fun i j hc ↦ by
      have hjL : j < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 (i + 1) (by omega))
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · have hi3 : i + 1 < 3 := hcol0' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i 0 (by omega))) <
          colReverse Q.toTableau (predCell col (cell (i + 1) 0 (by omega)))
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [show cell 0 0 _ = u00 from rfl, show cell 1 0 _ = u10 from rfl, hp_u00, hp_u10]
          exact hQ_snd u20 u11 (by simp [u20, u11])
        · rw [show cell 1 0 _ = u10 from rfl, show cell 2 0 _ = u20 from rfl, hp_u10]
          exact hQ_snd _ _ (by dsimp only [u11]; omega)
      · have hi2 : i + 1 < 2 := hcol1' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        have hi0 : i = 0 := by omega
        subst hi0; simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col u01) < colReverse Q.toTableau (predCell col u11)
        rw [hp_u01, hp_u11]; exact hQ_snd u10 u01 (by simp [u10, u01])
      · have hi_j1 : i + 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hi_j : i < μ.colLen j := Nat.lt_of_succ_lt hi_j1
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i j hi_j)) <
          colReverse Q.toTableau (predCell col (cell (i + 1) j hi_j1))
        rw [predCell_eq col (mem_colorFiber.mp (hfull j hj2 hjL i hi_j)),
          predCell_eq col (mem_colorFiber.mp (hfull j hj2 hjL (i + 1) hi_j1))]
        exact blueBlock_col_strict Q (fun _ _ _ _ h ↦ hQ_snd _ _ h) hfull hprev0 hj2 hjL
          (by omega) hi_j1)

private noncomputable def alphaThreeColThreeCase3 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 3) :
    AlphaColoring α lam
      (colSuperstandardSwapTwoThree (YoungDiagram.ofPartition lam) hcol0 (by omega)) := by
  set μ := YoungDiagram.ofPartition lam
  have hcol0' : μ.colLen 0 = 3 := hcol0; have hcol1' : μ.colLen 1 = 3 := hcol1
  have hr2 : 2 ≤ μ.rowLen 0 := Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 1)))
  let Q := colSuperstandardSwapTwoThree μ hcol0 (by omega)
  let u00 : ↥μ.cells := cell 0 0 (by omega); let u10 : ↥μ.cells := cell 1 0 (by omega)
  let u20 : ↥μ.cells := cell 2 0 (by omega); let u01 : ↥μ.cells := cell 0 1 (by omega)
  let u11 : ↥μ.cells := cell 1 1 (by omega); let u21 : ↥μ.cells := cell 2 1 (by omega)
  let col : ↥μ.cells → BoxColor :=
    fun u ↦ if u.1 = (0, 0) ∨ u.1 = (2, 0) ∨ u.1 = (1, 1) then .red else .blue
  have hRed : (colorFiber μ col .red).card = a₂ := by
    have hfib : colorFiber μ col .red = {u00, u20, u11} := by
      ext u; simp only [mem_colorFiber, Finset.mem_insert, Finset.mem_singleton, col,
        Subtype.ext_iff]; split_ifs with h <;> simp [h, u00, u20, u11]
    rw [hfib, ha₂, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u00, u20, u11]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, u20, u11]), Finset.card_singleton]
  have hcol_r : ∀ u : ↥μ.cells, col u = .red ↔ u = u00 ∨ u = u20 ∨ u = u11 := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u00, u20, u11]; split_ifs with h <;> simp [h]
  have hcol_b : ∀ u : ↥μ.cells, col u = .blue ↔ ¬ (u = u00 ∨ u = u20 ∨ u = u11) := fun u ↦ by
    dsimp only [col]; simp only [Subtype.ext_iff, u00, u20, u11]; split_ifs with h <;> simp [h]
  have hcol_red : ∀ j, colorColCells μ (colorFiber μ col .red) j =
      if j = 0 then [u00, u20] else if j = 1 then [u11] else [] := fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · simp only [↓reduceIte]
      exact cCol_eq col .red 0 (by simp [u00, u20]) fun u ↦ by
        simp only [List.mem_pair, hcol_r]
        exact ⟨fun h ↦ ⟨by rcases h with rfl | rfl <;> simp, by rcases h with rfl | rfl <;> rfl⟩,
          fun ⟨h, hc⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all [u00, u20, u11]⟩
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact cCol_eq col .red 1 (List.pairwise_singleton _ _) fun u ↦ by
        simp only [List.mem_singleton, hcol_r]
        exact ⟨fun h ↦ ⟨Or.inr (Or.inr h), h ▸ rfl⟩, fun ⟨h, hc⟩ ↦
          h.elim (fun h' ↦ by simp [h', u00] at hc) fun h' ↦
            h'.elim (fun h'' ↦ by simp [h'', u20] at hc) id⟩
    · rw [ite_f (by omega), ite_f (by omega)]
      exact cCol_eq col .red j .nil fun u ↦ by
        simp only [List.not_mem_nil, false_iff, not_and, hcol_r]
        rintro (rfl | rfl | rfl) hc <;> simp [u00, u20, u11] at hc <;> omega
  have htour_red : colorTour μ (colorFiber μ col .red) = [u00, u11, u20] := by
    have hsl0 : IsSlashedCol μ (colorFiber μ col .red) 0 :=
      isSlashedCol_iff.mpr ⟨by simp [hcol_red], 1, by omega, by simp [hcol_red]⟩
    have hnosl : ∀ j ≥ 1, ¬ IsSlashedCol μ (colorFiber μ col .red) j := fun j hj hsl ↦ by
      obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
      rw [hcol_red j, ite_f (by omega)] at h2; split_ifs at h2 <;> simp at h2
    have hsl_list : colorSlashedCells μ (colorFiber μ col .red) = [u20] := by
      rw [colorSlashedCells_def]
      have hdrop : ((List.range (μ.rowLen 0)).drop 1).filterMap (fun j ↦
          if IsSlashedCol μ (colorFiber μ col .red) j then
            (colorColCells μ (colorFiber μ col .red) j).getLast? else none) = [] :=
        List.filterMap_eq_nil_iff.mpr fun j hj ↦ by
          obtain ⟨k, _, rfl⟩ := List.getElem_of_mem hj; simp [hnosl (1 + k) (by omega)]
      have hr : List.range (μ.rowLen 0) = [0] ++ (List.range (μ.rowLen 0)).drop 1 := by
        conv_lhs => rw [← List.take_append_drop 1 (List.range (μ.rowLen 0)), List.take_range,
          Nat.min_eq_left (by omega)]
        rfl
      rw [hr, List.singleton_append, List.filterMap_cons, hdrop]; simp [hsl0, hcol_red]
    have hU0 : colSpiral (colorUnslashedCells μ (colorFiber μ col .red) 0) = [u00] := by
      rw [colorUnslashedCells_def, ite_t hsl0, hcol_red]; simp [colSpiral_def]
    have hU1 : colSpiral (colorUnslashedCells μ (colorFiber μ col .red) 1) = [u11] := by
      rw [colorUnslashedCells_def, ite_f (hnosl 1 le_rfl), hcol_red]; simp [colSpiral_def]
    have hrange2 : List.range (μ.rowLen 0) = [0, 1] ++ (List.range (μ.rowLen 0)).drop 2 := by
      conv_lhs => rw [← List.take_append_drop 2 (List.range (μ.rowLen 0)), List.take_range,
        Nat.min_eq_left (by omega)]
      rfl
    have hdrop : ((List.range (μ.rowLen 0)).drop 2).flatMap
        (fun j ↦ colSpiral (colorUnslashedCells μ (colorFiber μ col .red) j)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
        obtain ⟨k, _, rfl⟩ := List.getElem_of_mem hj
        rw [List.getElem_drop, List.getElem_range, colorUnslashedCells_def,
          ite_f (hnosl (2 + k) (by omega)), hcol_red]; simp [show 2 + k ≠ 0 ∧ 2 + k ≠ 1 by omega]
    rw [colorTour_def, hrange2, List.flatMap_append, hdrop, hsl_list]; simp [hU0, hU1]
  have hp_u00 : predCell col u00 = u20 := pred_of_tour_cons col (by simp [col, u00]) htour_red
  have hp_u11 : predCell col u11 = u00 :=
    pred_of_tour_infix col htour_red (by simp [col, u11]) ⟨[], [u20], rfl⟩
  have hp_u20 : predCell col u20 = u11 :=
    pred_of_tour_infix col htour_red (by simp [col, u20]) ⟨[u00], [], rfl⟩
  have hb0 : colorColCells μ (colorFiber μ col .blue) 0 = [u10] :=
    cCol_eq col .blue 0 (List.pairwise_singleton _ _) fun u ↦ by
      simp only [List.mem_singleton, hcol_b]
      refine ⟨fun h ↦ ?_, fun ⟨h, hc⟩ ↦ ?_⟩
      · subst h; simp [Subtype.ext_iff, u00, u10, u20, u11]
      · rcases u with ⟨⟨r, c⟩, hu⟩
        have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
        dsimp only at hc; subst hc; rw [hcol0'] at huc
        simp [Subtype.ext_iff, u00, u10, u20, u11] at h ⊢; omega
  have hb1 : colorColCells μ (colorFiber μ col .blue) 1 = [u01, u21] :=
    cCol_eq col .blue 1 (by simp [u01, u21]) fun u ↦ by
      simp only [List.mem_pair, hcol_b]
      refine ⟨fun h ↦ ?_, fun ⟨h, hc⟩ ↦ ?_⟩
      · rcases h with rfl | rfl <;> simp [Subtype.ext_iff, u00, u20, u11, u01, u21]
      · rcases u with ⟨⟨r, c⟩, hu⟩
        have huc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hu
        dsimp only at hc; subst hc; rw [hcol1'] at huc
        simp [Subtype.ext_iff, u00, u20, u11, u01, u21] at h ⊢; omega
  have hQ0 : ∀ (r : ℕ) (hr : r < 3), (colReverse Q.toTableau (cell r 0 (by omega))).val =
      if r = 0 then 3 else if r = 1 then 1 else 0 := fun r hr ↦ by
    rw [colReverse_apply_val]; simp only [Q, colSuperstandardSwapTwoThree_apply_val, Prod.mk.injEq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [hcol0']
  have hQ1 : ∀ (r : ℕ) (hr : r < 3), (colReverse Q.toTableau (cell r 1 (by omega))).val =
      if r = 0 then 5 else if r = 1 then 4 else 2 := fun r hr ↦ by
    rw [colReverse_apply_val]; simp only [Q, colSuperstandardSwapTwoThree_apply_val, Prod.mk.injEq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp [hcol1', StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
        YoungDiagram.readingIndex_def, YoungDiagram.rowLen_transpose, hcol0']
  have hQ_ge6 : ∀ v : ↥μ.cells, 2 ≤ v.1.2 → 6 ≤ (colReverse Q.toTableau v).val := fun v hv ↦ by
    rw [colReverse_apply_val, colSuperstandardSwapTwoThree_apply_val, ite_f (by simp; omega),
      ite_f (by simp; omega), StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
      YoungDiagram.readingIndex_def]
    dsimp only
    have hsum := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hv) (f :=
      μ.transpose.rowLen)
    rw [Finset.sum_range_succ, Finset.sum_range_one, YoungDiagram.rowLen_transpose,
      YoungDiagram.rowLen_transpose, hcol0', hcol1'] at hsum; omega
  have hQ_blue : ∀ u ∈ colorFiber μ col .blue, ∀ v ∈ colorFiber μ col .blue, u.1.2 < v.1.2 →
      colReverse Q.toTableau u < colReverse Q.toTableau v := fun u hu v hv huv ↦ by
    by_cases hv2 : 2 ≤ v.1.2
    · rcases (by omega : u.1.2 = 0 ∨ u.1.2 = 1 ∨ 2 ≤ u.1.2) with hu0 | hu1 | hu2
      · have hu_eq : u = u10 := by
          have := mem_colorColCells.mpr ⟨hu, hu0⟩; rw [hb0] at this; simpa using this
        rw [Fin.lt_def, hu_eq, show (colReverse Q.toTableau u10).val = 1 from hQ0 1 (by omega)]
        exact lt_of_lt_of_le (by omega) (hQ_ge6 v hv2)
      · have hu_eq : u = u01 ∨ u = u21 := by
          have := mem_colorColCells.mpr ⟨hu, hu1⟩; rw [hb1] at this; simpa using this
        rcases hu_eq with rfl | rfl <;> rw [Fin.lt_def]
        · rw [show (colReverse Q.toTableau u01).val = 5 from hQ1 0 (by omega)]
          exact lt_of_lt_of_le (by omega) (hQ_ge6 v hv2)
        · rw [show (colReverse Q.toTableau u21).val = 2 from hQ1 2 (by omega)]
          exact lt_of_lt_of_le (by omega) (hQ_ge6 v hv2)
      · rw [Fin.lt_def, colReverse_apply_val, colReverse_apply_val]
        simp only [Q, colSuperstandardSwapTwoThree_apply_val, Prod.mk.injEq]
        rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]
        exact colSuperstandard_lt_of_snd_lt huv
    · have hu_eq : u = u10 := by
        have := mem_colorColCells.mpr ⟨hu, (by omega : u.1.2 =
          0)⟩; rw [hb0] at this; simpa using this
      have hv_eq : v = u01 ∨ v = u21 := by
        have := mem_colorColCells.mpr ⟨hv, (by omega : v.1.2 =
          1)⟩; rw [hb1] at this; simpa using this
      rcases hv_eq with rfl | rfl <;>
        rw [Fin.lt_def, hu_eq, show (colReverse Q.toTableau u10).val = 1 from hQ0 1 (by omega)]
      · rw [show (colReverse Q.toTableau u01).val = 5 from hQ1 0 (by omega)]; decide
      · rw [show (colReverse Q.toTableau u21).val = 2 from hQ1 2 (by omega)]; decide
  have hnosl0 : ¬ IsSlashedCol μ (colorFiber μ col .blue) 0 := fun h ↦ by
    obtain ⟨h2, -⟩ := isSlashedCol_iff.mp h; simp [hb0] at h2
  have hU0 : colorUnslashedCells μ (colorFiber μ col .blue) 0 = [u10] := by
    rw [colorUnslashedCells_def, ite_f hnosl0, hb0]
  have hp_u01 : predCell col u01 = u10 := by
    rw [predCell_eq col (show col u01 = .blue by simp [col, u01])]
    have hinv := colorCellCycle_inv_top_of_prev (j₁ := 0) (j₂ := 1) (by omega)
      (by rw [hb0]; simp) (by rw [hb1]; simp) (fun _ _ _ ↦ by omega)
    have h0eq : (colorColCells μ (colorFiber μ col .blue) 1)[0]'(by rw [hb1]; simp) = u01 := by
      simp [hb1]
    rw [h0eq] at hinv; simpa [hU0] using hinv
  have hfull_blue : ∀ (hr3 : 3 ≤ μ.rowLen 0) k, 2 ≤ k → k < μ.rowLen 0 →
      ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ colorFiber μ col .blue :=
    fun _ k hk _ r hr ↦ mem_colorFiber.mpr (by dsimp [col]; rw [ite_f (by simp; omega)])
  have hp_u10 : predCell col u10 = u21 := by
    by_cases hr3 : 3 ≤ μ.rowLen 0
    · rw [predCell_eq col (show col u10 = .blue by simp [col, u10])]
      have hne2 : colorColCells μ (colorFiber μ col .blue) 2 ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [cCol_full_eq (hfull_blue hr3 2 le_rfl hr3)] at this
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hr3); omega
      have hsl1 : IsSlashedCol μ (colorFiber μ col .blue) 1 :=
        isSlashedCol_iff.mpr ⟨by simp [hb1], 2, by omega, hne2⟩
      have htour_ne : colorTour μ (colorFiber μ col .blue) ≠ [] := fun h ↦ by
        have hm : u10 ∈ colorTour μ (colorFiber μ col .blue) :=
          mem_colorTour.mpr (mem_colorFiber.mpr (by simp [col, u10]))
        rw [h] at hm; simp at hm
      have htop := colorCellCycle_inv_top_first (by rw [hb0]; simp) (fun _ _ ↦ by omega) htour_ne
      have hlast := getLast_colorTour_of_first_slashed hsl1
        (fun k hk ↦ by rw [show k = 0 by omega]; exact hnosl0) htour_ne
      simpa [hb0, hb1] using htop.trans hlast
    · exact pred_of_tour_cons col (by simp [col, u10])
        (tour_three_01_unslashed hr2 hb0 hb1 fun j hj2 ↦ colorColCells_eq_nil_of_le (by omega))
  have hp_u21_ge5 : 5 ≤ (colReverse Q.toTableau (predCell col u21)).val := by
    by_cases hr3 : 3 ≤ μ.rowLen 0
    · have hne2 : colorColCells μ (colorFiber μ col .blue) 2 ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [cCol_full_eq (hfull_blue hr3 2 le_rfl hr3)] at this
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hr3); omega
      have hsl1 : IsSlashedCol μ (colorFiber μ col .blue) 1 :=
        isSlashedCol_iff.mpr ⟨by simp [hb1], 2, by omega, hne2⟩
      have hge2 : 2 ≤ (predCell col u21).1.2 := by
        rw [predCell_eq col (show col u21 = .blue by simp [col, u21])]
        have hlt := snd_lt_colorCellCycle_inv_slashed hsl1
        have hlast : (colorColCells μ (colorFiber μ col .blue) 1).getLast
            (colorColCells_ne_nil_of_slashed hsl1) = u21 := by simp [hb1]
        rw [hlast] at hlt; exact hlt
      exact le_trans (by decide) (hQ_ge6 _ hge2)
    · have htour_b := tour_three_01_unslashed hr2 hb0 hb1
        fun j hj2 ↦ colorColCells_eq_nil_of_le (by omega)
      rw [pred_of_tour_infix col htour_b (by simp [col, u21]) ⟨[u10], [], rfl⟩,
        show (colReverse Q.toTableau u01).val = 5 from hQ1 0 (by omega)]
  have hprev0 : ∃ k < 2, colorColCells μ (colorFiber μ col .blue) k ≠ [] :=
    ⟨0, by omega, by simp [hb0]⟩
  exact AlphaColoring.ofBoxColor hBox hα col hRed
    (row_strict_of_adj fun i j hc ↦ by
      have hjL : j + 1 < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · have hi3 : i < 3 := hcol1' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply, Fin.lt_def]
        change (colReverse Q.toTableau (predCell col (cell i 0 (by omega)))).val <
          (colReverse Q.toTableau (predCell col (cell i 1 (by omega)))).val
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [show cell 0 0 _ = u00 from rfl, show cell 0 1 _ = u01 from rfl, hp_u00, hp_u01,
            hQ0 2 (by omega), hQ0 1 (by omega)]; decide
        · rw [show cell 1 0 _ = u10 from rfl, show cell 1 1 _ = u11 from rfl, hp_u10, hp_u11,
            hQ1 2 (by omega), hQ0 0 (by omega)]; decide
        · rw [show cell 2 0 _ = u20 from rfl, show cell 2 1 _ = u21 from rfl, hp_u20,
            hQ1 1 (by omega)]
          exact lt_of_lt_of_le (by decide : 4 < 5) hp_u21_ge5
      · have hr3 : 3 ≤ μ.rowLen 0 := by omega
        have hi2 : i < μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hi3 : i < 3 := hi2.trans_le (hcol1' ▸ μ.colLen_anti 1 2 (by omega))
        have h02 : 0 < μ.colLen 2 := by omega
        have hne2 : colorColCells μ (colorFiber μ col .blue) 2 ≠ [] := fun h ↦ by
          have := congrArg List.length h; simp [cCol_full_eq (hfull_blue hr3 2 le_rfl hr3)] at this
          omega
        have hsl1 : IsSlashedCol μ (colorFiber μ col .blue) 1 :=
          isSlashedCol_iff.mpr ⟨by simp [hb1], 2, by omega, hne2⟩
        have hU1 : colorUnslashedCells μ (colorFiber μ col .blue) 1 = [u01] := by
          rw [colorUnslashedCells_def, ite_t hsl1, hb1]; rfl
        have hp_02 : predCell col (cell 0 2 h02) = u01 := by
          rw [predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 2 le_rfl hr3 0 h02))]
          have hinv := colorCellCycle_inv_top_of_prev (j₁ := 1) (j₂ := 2) (by omega)
            (by rw [hb1]; simp) hne2 (fun _ _ _ ↦ by omega)
          simp only [cCol_full_eq (hfull_blue hr3 2 le_rfl hr3), List.getElem_map,
            List.getElem_finRange] at hinv
          simpa [hU1] using hinv
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i 1 (by omega))) <
          colReverse Q.toTableau (predCell col (cell i 2 hi2))
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [show cell 0 1 _ = u01 from rfl, hp_u01, hp_02, Fin.lt_def,
            hQ0 1 (by omega), hQ1 0 (by omega)]; decide
        · have hge2 : 2 ≤ (predCell col (cell 1 2 hi2)).1.2 := by
            rw [predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 2 le_rfl hr3 1 hi2))]
            exact blue_pred_ge_pos (hfull_blue hr3 2 le_rfl hr3) (by omega) hi2
          rw [show cell 1 1 _ = u11 from rfl, hp_u11, Fin.lt_def, hQ0 0 (by omega)]
          exact lt_of_lt_of_le (by decide : 3 < 6) (hQ_ge6 _ hge2)
        · have hcol2_eq : μ.colLen 2 = 3 := by have := μ.colLen_anti 1 2 (by omega); omega
          have hlast1 : (colorColCells μ (colorFiber μ col .blue) 1).getLast
              (colorColCells_ne_nil_of_slashed hsl1) = u21 := by simp [hb1]
          have hcb2 := mem_colorFiber.mp (hfull_blue hr3 2 le_rfl hr3 2 hi2)
          rw [show cell 2 1 _ = u21 from rfl,
            predCell_eq col (show col u21 = .blue by simp [col, u21]), predCell_eq col hcb2]
          by_cases hsl2 : IsSlashedCol μ (colorFiber μ col .blue) 2
          · have hinv1 :=
              (colorCellCycle_inv_slashed hsl1).1 (by omega : 1 < 2) hsl2 (fun _ _ _ ↦ by omega)
            rw [hlast1, last_cCol_full (hfull_blue hr3 2 le_rfl hr3) h02 hne2] at hinv1
            have hlt2 := snd_lt_colorCellCycle_inv_slashed hsl2
            rw [last_cCol_full (hfull_blue hr3 2 le_rfl hr3) h02 hne2] at hlt2
            have h22 : cell (μ.colLen 2 - 1) 2 (by omega) = cell 2 2 hi2 :=
              Subtype.ext (Prod.ext (by simp only [hcol2_eq]) rfl)
            rw [h22] at hinv1 hlt2
            refine hQ_blue _ (colorCellCycle_inv_mem_iff.mpr
                (mem_colorFiber.mpr (show col u21 = .blue by simp [col, u21])))
              _ (colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr hcb2)) ?_
            rw [show u21 = cell 2 1 (by omega) from rfl] at hinv1 ⊢; rw [hinv1]; exact hlt2
          · have hnoR : ∀ k > 2, colorColCells μ (colorFiber μ col .blue) k = [] := fun k hk ↦ by
              by_contra hne; exact hsl2 (isSlashedCol_iff.mpr
                ⟨by simp [cCol_full_eq (hfull_blue hr3 2 le_rfl hr3), hcol2_eq], k, hk, hne⟩)
            have hinv1 := (colorCellCycle_inv_slashed hsl1).2 hne2 hnoR fun k hk hsk ↦ by
              rcases (by omega : k = 2 ∨ 2 < k) with rfl | hgt
              · exact hsl2 hsk
              · exact colorColCells_ne_nil_of_slashed hsk (hnoR k hgt)
            have hlenU2 : (colorUnslashedCells μ (colorFiber μ col .blue) 2).length = 3 := by
              rw [len_cUnsl_full (hfull_blue hr3 2 le_rfl hr3), ite_f hsl2, hcol2_eq]
            have hdiv : (colorUnslashedCells μ (colorFiber μ col .blue) 2).length / 2 <
                (colorUnslashedCells μ (colorFiber μ col .blue) 2).length := by rw [hlenU2]; decide
            rw [hlast1, get_cUnsl_full (hfull_blue hr3 2 le_rfl hr3) hdiv] at hinv1
            have hp22 := blue_pred_pos (hfull_blue hr3 2 le_rfl hr3) (by omega : 0 < 2) (by omega)
            have hlt_row : spiralPredIndex
                (colorUnslashedCells μ (colorFiber μ col .blue) 2).length 2 <
                (colorUnslashedCells μ (colorFiber μ col .blue) 2).length / 2 := by
              rw [hlenU2, spiralPredIndex_apply]; decide
            rw [show u21 =
              cell 2 1 (by omega) from rfl, hinv1, hp22]; exact pred_fst_lt Q rfl hlt_row
      · have hr3 : 3 ≤ μ.rowLen 0 := by omega
        have hi_j : i < μ.colLen j :=
          YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.le_succ j) hc)
        have hi_j1 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i j hi_j)) <
          colReverse Q.toTableau (predCell col (cell i (j + 1) hi_j1))
        rw [predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 j hj2 (by omega) i hi_j)),
          predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 (j + 1) (by omega) hjL i hi_j1))]
        exact blueBlock_row_strict Q hQ_blue (hfull_blue hr3) hprev0 hj2 hjL hi_j1)
    (col_strict_of_adj fun i j hc ↦ by
      have hjL : j < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 (i + 1) (by omega))
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · have hi3 : i + 1 < 3 := hcol0' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply, Fin.lt_def]
        change (colReverse Q.toTableau (predCell col (cell i 0 (by omega)))).val <
          (colReverse Q.toTableau (predCell col (cell (i + 1) 0 (by omega)))).val
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [show cell 0 0 _ = u00 from rfl, show cell 1 0 _ = u10 from rfl, hp_u00, hp_u10,
            hQ0 2 (by omega), hQ1 2 (by omega)]; decide
        · rw [show cell 1 0 _ = u10 from rfl, show cell 2 0 _ = u20 from rfl, hp_u10, hp_u20,
            hQ1 2 (by omega), hQ1 1 (by omega)]; decide
      · have hi3 : i + 1 < 3 := hcol1' ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
        simp only [colorPermutedTableau_apply, Fin.lt_def]
        change (colReverse Q.toTableau (predCell col (cell i 1 (by omega)))).val <
          (colReverse Q.toTableau (predCell col (cell (i + 1) 1 (by omega)))).val
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [show cell 0 1 _ = u01 from rfl, show cell 1 1 _ = u11 from rfl, hp_u01, hp_u11,
            hQ0 1 (by omega), hQ0 0 (by omega)]; decide
        · rw [show cell 1 1 _ = u11 from rfl, show cell 2 1 _ = u21 from rfl, hp_u11,
            hQ0 0 (by omega)]
          exact lt_of_lt_of_le (by decide : 3 < 5) hp_u21_ge5
      · have hr3 : 3 ≤ μ.rowLen 0 := by omega
        have hi_j1 : i + 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hi_j : i < μ.colLen j := Nat.lt_of_succ_lt hi_j1
        simp only [colorPermutedTableau_apply]
        change colReverse Q.toTableau (predCell col (cell i j hi_j)) <
          colReverse Q.toTableau (predCell col (cell (i + 1) j hi_j1))
        rw [predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 j hj2 hjL i hi_j)),
          predCell_eq col (mem_colorFiber.mp (hfull_blue hr3 j hj2 hjL (i + 1) hi_j1))]
        exact blueBlock_col_strict Q hQ_blue (hfull_blue hr3) hprev0 hj2 hjL (by omega) hi_j1)

/-- Explicit $\alpha$-coloring of Construction 4.10 when
$\alpha_2 = 3$, $\lambda'_1 = 3$, and $\lambda \neq (4, 1, 1)$. -/
noncomputable def alphaThreeColThreeColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hne411 : lam.parts ≠ (([4, 1, 1] : List ℕ) : Multiset ℕ)) :
    AlphaColoring α lam (alphaThreeColThreeTableau hα hBox ha₂ hcol0) := by
  dsimp only [alphaThreeColThreeTableau]; split_ifs with hcol1
  · exact alphaThreeColThreeCase3 hα hBox ha₂ hcol0 hcol1
  · have hbnd := colLen_one_bounds hα ha₂ hcol0
    by_cases h1 : (YoungDiagram.ofPartition lam).colLen 1 = 1
    · exact alphaThreeColThreeCase1 hα hBox ha₂ hcol0 h1 hne411
    · exact alphaThreeColThreeCase2 hα hBox ha₂ hcol0 (by omega)

/-- Lemma 4.11: Construction 4.10 produces an $\alpha$-coloring
of `alphaThreeColThreeTableau` when $\alpha_2 = 3$, $\lambda'_1 = 3$, and $\lambda \neq (4, 1, 1)$.
-/
theorem lemma_alpha2_colambda1_3 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hne411 : lam.parts ≠ (([4, 1, 1] : List ℕ) : Multiset ℕ)) :
    Nonempty (AlphaColoring α lam (alphaThreeColThreeTableau hα hBox ha₂ hcol0)) :=
  ⟨alphaThreeColThreeColoring hα hBox ha₂ hcol0 hne411⟩

/-- Every shape $\lambda \in \mathcal{B}_\alpha \setminus \{(4, 1, 1)\}$ with $\alpha_2 = 3$ and
$\lambda'_1 = 3$ belongs to $\mathcal{S}_\alpha$ (`attainableShapes α`). -/
theorem mem_attainableShapes_of_alpha2_colambda1_3 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 3)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hne411 : lam.parts ≠ (([4, 1, 1] : List ℕ) : Multiset ℕ)) :
    lam ∈ attainableShapes α :=
  (isAdmissible_alphaThreeColThreeTableau hα hBox ha₂ hcol0).mem_attainableShapes_of_alphaColoring
    (lemma_alpha2_colambda1_3 hα hBox ha₂ hcol0 hne411)

/-! ### Construction 4.12(1a) and Lemma 4.13(1a): $\alpha = (m, m)$ ($m$ odd) -/

private def twoColFunNat (n k : ℕ) : ℕ :=
  let m := n / 2
  if k < m - 1 then n - 2 - k else if k = m - 1 then 0 else if k = m then n - 1 else n - k

private def twoColInvNat (n k : ℕ) : ℕ :=
  let m := n / 2
  if k = 0 then m - 1 else if k = n - 1 then m else if m ≤ k then n - 2 - k else n - k

private theorem twoColFunNat_lt {n k : ℕ} (h4 : 4 ≤ n) (hk : k < n) : twoColFunNat n k < n := by
  dsimp only [twoColFunNat]; split_ifs <;> omega

private theorem twoColInvNat_lt {n k : ℕ} (h4 : 4 ≤ n) (hk : k < n) : twoColInvNat n k < n := by
  dsimp only [twoColInvNat]; split_ifs <;> omega

private theorem twoColFunNat_inv {n k : ℕ} (hev : n % 2 = 0) (h4 : 4 ≤ n) (hk : k < n) :
    twoColInvNat n (twoColFunNat n k) = k := by
  dsimp only [twoColFunNat, twoColInvNat]
  split_ifs <;> omega

private theorem twoColInvNat_fun {n k : ℕ} (hev : n % 2 = 0) (h4 : 4 ≤ n) (hk : k < n) :
    twoColFunNat n (twoColInvNat n k) = k := by
  dsimp only [twoColFunNat, twoColInvNat]
  split_ifs <;> omega

/-- Explicit permutation $\sigma = [n-1, n-2, \ldots, n/2+1, 1, n, n/2, \ldots, 2]$ (in `0`-indexed
coordinates) of Construction 4.12(1a) for `n` even with `4 ≤ n`. -/
def twoColEqualOddPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : n % 2 = 0 ∧ 4 ≤ n then
    { toFun := fun i ↦ ⟨twoColFunNat n i.val, twoColFunNat_lt h.2 i.isLt⟩
      invFun := fun j ↦ ⟨twoColInvNat n j.val, twoColInvNat_lt h.2 j.isLt⟩
      left_inv := fun i ↦ Fin.ext (twoColFunNat_inv h.1 h.2 i.isLt)
      right_inv := fun j ↦ Fin.ext (twoColInvNat_fun h.1 h.2 j.isLt) }
  else 1

private theorem twoColEqualOddPerm_apply {n : ℕ} (hev : n % 2 = 0) (hn4 : 4 ≤ n) (i : Fin n) :
    (twoColEqualOddPerm n i).val = twoColFunNat n i.val := by
  have h : n % 2 = 0 ∧ 4 ≤ n := ⟨hev, hn4⟩
  simp [twoColEqualOddPerm, h]

/-- In Construction 4.12(1a), when $\alpha = (m, m)$ with $m \ge 3$ odd,
`twoColEqualOddPerm (2 * m)` lies in `conjClass α`. -/
theorem twoColEqualOddPerm_mem_conjClass {n a₁ a₂ : ℕ} {α : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (heq : a₁ = a₂) (hodd : Odd a₂) (ha₂ : 3 ≤ a₂) :
    twoColEqualOddPerm n ∈ conjClass α := by
  obtain ⟨_, hsum, _⟩ := sort_two_props hα
  set m := a₂; have hn_eq : n = 2 * m := by omega
  have hm3 : 3 ≤ m := ha₂; have hn6 : 6 ≤ n := by omega
  have hev : n % 2 = 0 := by omega
  obtain ⟨t, ht⟩ := hodd; have hm_eq : n / 2 = m := by omega
  let σ := twoColEqualOddPerm n
  have hσ : ∀ x : Fin n, (σ x).val = if x.val < m - 1 then n - 2 - x.val
      else if x.val = m - 1 then 0 else if x.val = m then n - 1 else n - x.val := fun x ↦ by
    rw [show σ = twoColEqualOddPerm n from rfl, twoColEqualOddPerm_apply hev (by omega),
      twoColFunNat, hm_eq]
  have hpar : ∀ x : Fin n, (σ x).val % 2 = x.val % 2 := fun x ↦ by
    rw [hσ x]; split_ifs <;> omega
  have hpow_par : ∀ (k : ℕ) (x : Fin n), ((σ ^ k) x).val % 2 = x.val % 2 := fun k ↦ by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hpar, ih]
  have heven_orb : ∀ k : ℕ, 2 * k ≤ m - 1 → ((σ ^ (2 * k)) ⟨0, by omega⟩).val = 2 * k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : 2 * k ≤ m - 1 := by omega
      have h1 : ((σ ^ (2 * k + 1)) ⟨0, by omega⟩).val = n - 2 - 2 * k := by
        rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih hk1, ite_t (by omega)]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hσ, h1,
        ite_f (by omega), ite_f (by omega), ite_f (by omega)]; omega
  have hodd_orb : ∀ k : ℕ, 2 * k + 1 ≤ m - 2 → ((σ ^ (2 * k)) ⟨1, by omega⟩).val = 2 * k + 1 := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : 2 * k + 1 ≤ m - 2 := by omega
      have h1 : ((σ ^ (2 * k + 1)) ⟨1, by omega⟩).val = n - 2 - (2 * k + 1) := by
        rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih hk1, ite_t (by omega)]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hσ, h1,
        ite_f (by omega), ite_f (by omega), ite_f (by omega)]; omega
  have hreach0 : ∀ x : Fin n, x.val % 2 = 0 → σ.SameCycle ⟨0, by omega⟩ x := fun x hx ↦ by
    by_cases hlt : x.val ≤ m - 1
    · obtain ⟨k, hk⟩ : ∃ k, x.val = 2 * k := ⟨x.val / 2, by omega⟩
      refine ⟨(2 * k : ℕ), Fin.ext ?_⟩; rw [zpow_natCast, heven_orb k (by omega), hk]
    · obtain ⟨k, hk⟩ : ∃ k, n - 2 - x.val = 2 * k := ⟨(n - 2 - x.val) / 2, by omega⟩
      have hk_le : 2 * k ≤ m - 1 := by have := x.isLt; omega
      refine ⟨(2 * k + 1 : ℕ), Fin.ext ?_⟩
      rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hσ, heven_orb k hk_le, ite_t (by omega)]
      omega
  have hreach1 : ∀ x : Fin n, x.val % 2 = 1 → σ.SameCycle ⟨1, by omega⟩ x := fun x hx ↦ by
    have ht_pos : 1 ≤ t := by omega
    by_cases hlt : x.val ≤ m - 2
    · obtain ⟨k, hk⟩ : ∃ k, x.val = 2 * k + 1 := ⟨x.val / 2, by omega⟩
      refine ⟨(2 * k : ℕ), Fin.ext ?_⟩; rw [zpow_natCast, hodd_orb k (by omega), hk]
    · by_cases hxm : x.val = m
      · refine ⟨(2 * (t - 1) + 1 : ℕ), Fin.ext ?_⟩
        rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hσ, hodd_orb (t - 1) (by omega),
          ite_t (by omega)]; omega
      · by_cases hxn : x.val = n - 1
        · have hm_step : ((σ ^ (2 * (t - 1) + 1)) ⟨1, by omega⟩).val = m := by
            rw [pow_succ', Equiv.Perm.mul_apply, hσ, hodd_orb (t - 1) (by omega), ite_t (by omega)]
            omega
          refine ⟨(2 * (t - 1) + 2 : ℕ), Fin.ext ?_⟩
          rw [zpow_natCast, show 2 * (t - 1) + 2 = (2 * (t - 1) + 1) + 1 by omega, pow_succ',
            Equiv.Perm.mul_apply, hσ, hm_step, ite_f (by omega), ite_f (by omega), ite_t rfl]
          omega
        · obtain ⟨k, hk⟩ : ∃ k, n - 2 - x.val = 2 * k + 1 := ⟨(n - 2 - x.val) / 2, by omega⟩
          have hk_le : 2 * k + 1 ≤ m - 2 := by have := x.isLt; omega
          refine ⟨(2 * k + 1 : ℕ), Fin.ext ?_⟩
          rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hσ, hodd_orb k hk_le,
            ite_t (by omega)]; omega
  have hsame : ∀ x y : Fin n, σ.SameCycle x y ↔ (x.val % 2 == 0) = (y.val % 2 == 0) := fun x y ↦ by
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_pos.mpr
        (orderOf_pos σ)).ne')
      have hpow : (σ ^ z) x = (σ ^ k) x := by
        calc (σ ^ z) x = (σ ^ (z % (orderOf σ : ℤ))) x := (zpow_mod_orderOf σ z ▸ rfl)
          _ = (σ ^ k) x := by rw [hk, zpow_natCast]
      rw [← hz, hpow, hpow_par]
    · rcases (by omega : x.val % 2 = 0 ∨ x.val % 2 = 1) with hx0 | hx1
      · have hy0 : y.val % 2 = 0 := by
          have hb : (y.val % 2 == 0) = true := by simpa [hx0] using h.symm
          exact of_decide_eq_true hb
        exact (hreach0 x hx0).symm.trans (hreach0 y hy0)
      · have hy1 : y.val % 2 = 1 := by
          have hb : (y.val % 2 == 0) = false := by
            have hxf : (x.val % 2 == 0) = false := decide_eq_false (by omega)
            rw [hxf] at h; exact h.symm
          have hne : y.val % 2 ≠ 0 := of_decide_eq_false hb
          omega
        exact (hreach1 x hx1).symm.trans (hreach1 y hy1)
  have himg : (Finset.univ.image fun x : Fin n ↦ x.val % 2 == 0) = {true, false} := by
    ext b; cases b <;> simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Bool.false_eq_true, true_or, iff_true, or_true]
    · exact ⟨⟨1, by omega⟩, by simp⟩
    · exact ⟨⟨0, by omega⟩, by simp⟩
  have hcnt : ∀ b : Bool, (Finset.univ.filter fun x : Fin n ↦ (x.val % 2 == 0) = b).card = m :=
    fun b ↦ by
      rw [← Fintype.card_fin m]
      refine Finset.card_bij (fun (x : Fin n) _ ↦ ⟨x.val / 2, by have := x.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hx₁ hx₂ heq
        cases b <;> simp at hx₁ hx₂ <;> exact Fin.ext (by omega)
      · cases b
        · refine ⟨⟨2 * y.val + 1, by omega⟩, by simp, Fin.ext ?_⟩
          change (2 * y.val + 1) / 2 = y.val; omega
        · refine ⟨⟨2 * y.val, by omega⟩, by simp, Fin.ext ?_⟩
          change (2 * y.val) / 2 = y.val; omega
  rw [mem_conjClass_iff, ← α.parts.sort_eq (· ≥ ·), hα, heq]
  have hfull : σ.fullCycleType = ({m, m} : Multiset ℕ) := by
    rw [Equiv.Perm.fullCycleType_eq_map_card_filter σ (fun x : Fin n ↦ x.val % 2 == 0) hsame]
    have h1 : Multiset.map
        (fun c ↦ (Finset.univ.filter fun x : Fin n ↦ (x.val % 2 == 0) = c).card)
        (Finset.univ.image fun x : Fin n ↦ x.val % 2 == 0).val = {m, m} := by
      rw [himg, show ({true, false} : Finset Bool).val = true ::ₘ false ::ₘ 0 by decide]
      simp [hcnt, Multiset.insert_eq_cons]
    convert h1
  exact hfull.trans rfl

/-- In Construction 4.12(1a), when $\alpha = (m, m)$ with $m \ge 3$ odd and $\lambda$ is the
two-column partition $(2^2, 1^{n-4})$, `rskShape (twoColEqualOddPerm n) = lam`. -/
theorem rskShape_twoColEqualOddPerm {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (heq : a₁ = a₂) (_hodd : Odd a₂) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hcol₁ : (YoungDiagram.ofPartition lam).colLen 1 = 2) :
    rskShape (twoColEqualOddPerm n) = lam := by
  obtain ⟨_, hsum, _⟩ := sort_two_props hα
  set m := a₂; have hn_eq : n = 2 * m := by omega
  have hm3 : 3 ≤ m := ha₂; have hn6 : 6 ≤ n := by omega
  have hev : n % 2 = 0 := by omega
  have hm_eq : n / 2 = m := by omega
  let σ := twoColEqualOddPerm n
  have hσ : ∀ x : Fin n, (σ x).val = if x.val < m - 1 then n - 2 - x.val
      else if x.val = m - 1 then 0 else if x.val = m then n - 1 else n - x.val := fun x ↦ by
    rw [show σ = twoColEqualOddPerm n from rfl, twoColEqualOddPerm_apply hev (by omega),
      twoColFunNat, hm_eq]
  have hasc_le : List.maxIncUnion 1 (List.ofFn σ) ≤ 2 := by
    rw [maxIncUnion_le_iff]
    rintro S ⟨C, hC, rfl⟩
    let p : Fin n → Fin 2 := fun i ↦ if i.val < m then 0 else 1
    let e : Fin (List.ofFn σ).length ≃ Fin n := finCongr (List.length_ofFn (f := σ))
    have hstep : ∀ x y : Fin (List.ofFn σ).length, x ∈ C 0 → y ∈ C 0 → x < y →
        p (e x) ≠ p (e y) := fun x y hx hy hxy hp ↦ by
      have hval : (σ (e x)).val < (σ (e y)).val := by
        have h1 := (hC 0) hx hy hxy
        rwa [Fin.lt_def, Fin.getElem_fin, List.getElem_ofFn, Fin.getElem_fin,
          List.getElem_ofFn] at h1
      have hlt : (e x).val < (e y).val := hxy
      rw [hσ (e x), hσ (e y)] at hval; dsimp only [p] at hp; split_ifs at hp hval <;> omega
    have hinj : ∀ x ∈ C 0, ∀ y ∈ C 0, p (e x) = p (e y) → x = y := fun x hx y hy hp ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hstep x y hx hy hlt hp
      · exact hstep y x hy hx hlt hp.symm
    have hU : (Finset.univ : Finset (Fin 1)).biUnion C = C 0 := by ext x; simp
    rw [hU]
    exact (Finset.card_le_card_of_injOn (fun x ↦ p (e x)) (fun _ _ ↦ Finset.mem_univ _)
      hinj).trans (by simp)
  have hasc_ge : 2 ≤ List.maxIncUnion 1 (List.ofFn σ) := by
    let emb : Fin 2 ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i ↦ if i = 0 then ⟨0, by omega⟩ else ⟨m, by omega⟩)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def])
    refine le_maxIncUnion_one_iff_exists_strictMono.mpr ⟨emb, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · change (σ ⟨0, by omega⟩).val < (σ ⟨m, by omega⟩).val
      rw [hσ ⟨0, by omega⟩, hσ ⟨m, by omega⟩]; dsimp only; split_ifs <;> omega
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have hasc_eq : List.maxIncUnion 1 (List.ofFn σ) = 2 := le_antisymm hasc_le hasc_ge
  have hdesc_ge : n - 2 ≤ List.maxDecUnion 1 (List.ofFn σ) := by
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ≠ m - 1 ∧ i.val ≠ m
    have hcard : S.card = n - 2 := by
      have hsub : ({⟨m - 1, by omega⟩, ⟨m, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hcomp : S = Finset.univ \ {⟨m - 1, by omega⟩, ⟨m, by omega⟩} := by
        ext x; simp [S, Fin.ext_iff, and_comm]
      rw [hcomp, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    rw [← hcard]
    refine le_maxDecUnion_one_iff_exists_strictAnti.mpr
      ⟨(S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _), fun i j hij ↦ ?_⟩
    set u := ((S.orderIsoOfFin rfl) i).1; set v := ((S.orderIsoOfFin rfl) j).1
    have hu := (Finset.mem_filter.mp ((S.orderIsoOfFin rfl) i).2).2
    have hv := (Finset.mem_filter.mp ((S.orderIsoOfFin rfl) j).2).2
    have huv : u.val < v.val := (S.orderIsoOfFin rfl).strictMono hij
    change (σ v).val < (σ u).val; rw [hσ u, hσ v]; split_ifs <;> omega
  have hdesc_lt : List.maxDecUnion 1 (List.ofFn σ) < n - 1 := by
    by_contra hge; push Not at hge
    obtain ⟨f, hf⟩ := le_maxDecUnion_one_iff_exists_strictAnti.mp hge
    let T := Finset.univ.image f
    have hT : T.card = n - 1 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT]; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
    have hmem : ∀ x : Fin n, x ≠ z → x ∈ T := fun x hxz ↦ by
      by_contra hxT
      have : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩
      rw [hz, Finset.mem_singleton] at this; exact hxz this
    have hpairs : ∀ u v : Fin n, u ∈ T → v ∈ T → u.val < v.val → (σ v).val < (σ u).val :=
      fun u v hu hv huv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact hf (f.lt_iff_lt.mp huv)
    have hlt_of : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), u ≠ z.val → v ≠ z.val → u < v →
        twoColFunNat n v < twoColFunNat n u := fun u v hu hv huz hvz huv ↦ by
      have h1 := hpairs ⟨u, hu⟩ ⟨v, hv⟩ (hmem ⟨u, hu⟩ (fun h ↦ huz (congrArg Fin.val h)))
        (hmem ⟨v, hv⟩ (fun h ↦ hvz (congrArg Fin.val h))) huv
      rwa [show σ = twoColEqualOddPerm n from rfl, twoColEqualOddPerm_apply hev (by omega),
        twoColEqualOddPerm_apply hev (by omega)] at h1
    by_cases hzm : z.val = m - 1
    · have hlt := hlt_of 0 m (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only [twoColFunNat] at hlt; rw [hm_eq] at hlt; split_ifs at hlt <;> omega
    · by_cases hzm' : z.val = m
      · have hlt := hlt_of (m - 1) (n - 1) (by omega) (by omega) (by omega) (by omega)
          (by omega)
        dsimp only [twoColFunNat] at hlt; rw [hm_eq] at hlt; split_ifs at hlt <;> omega
      · have hlt := hlt_of (m - 1) m (by omega) (by omega) (Ne.symm hzm) (Ne.symm hzm') (by omega)
        dsimp only [twoColFunNat] at hlt; rw [hm_eq] at hlt; split_ifs at hlt <;> omega
  have hdesc_eq : List.maxDecUnion 1 (List.ofFn σ) = n - 2 := by omega
  set μ := YoungDiagram.ofPartition (rskShape σ)
  have hrow0_σ : μ.rowLen 0 = 2 := by
    change (YoungDiagram.ofPartition (rskShape σ)).rowLen 0 = 2
    rw [rskShape_apply, ← maxIncUnion_one_eq_rowLen_zero_rsk, hasc_eq]
  have hcol0_σ : μ.colLen 0 = n - 2 := by
    change (YoungDiagram.ofPartition (rskShape σ)).colLen 0 = n - 2
    rw [rskShape_apply, ← maxDecUnion_one_eq_colLen_zero_rsk, hdesc_eq]
  have hcol1_σ : μ.colLen 1 = 2 := by
    have hcard := card_two_col hrow0_σ
    change μ.card = _ at hcard; rw [YoungDiagram.card_ofPartition] at hcard; omega
  have hcol0_lam : (YoungDiagram.ofPartition lam).colLen 0 = n - 2 := by
    have hcard := card_two_col hrow₀
    rw [YoungDiagram.card_ofPartition] at hcard; omega
  have hcol_ge2 : ∀ (ν : YoungDiagram) (_hr2 : ν.rowLen 0 = 2) (j : ℕ), 2 ≤ j → ν.colLen j = 0 :=
    fun ν hr2 j hj ↦ by
      by_contra hpos
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (Nat.pos_of_ne_zero hpos)); omega
  refine YoungDiagram.ofPartition_injective (SetLike.ext fun ⟨i, j⟩ ↦ ?_)
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
  · rw [hcol0_σ, hcol0_lam]
  · rw [hcol1_σ, hcol₁]
  · rw [hcol_ge2 μ hrow0_σ j hj2, hcol_ge2 (YoungDiagram.ofPartition lam) hrow₀ j hj2]

/-- Lemma 4.13(1a): when $\alpha = (m, m)$ with $m \ge 3$ odd and $\lambda = (2^2, 1^{n-4})$,
`lam ∈ attainableShapes α`. -/
theorem mem_attainableShapes_of_twoCol_case1a {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (heq : a₁ = a₂) (hodd : Odd a₂) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hcol₁ : (YoungDiagram.ofPartition lam).colLen 1 = 2) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_iff.mpr ⟨twoColEqualOddPerm n,
    mem_conjClass_iff.mp (twoColEqualOddPerm_mem_conjClass hα heq hodd ha₂),
    rskShape_twoColEqualOddPerm hα heq hodd ha₂ hrow₀ hcol₁⟩

end Papers.arxiv_2412_18058
