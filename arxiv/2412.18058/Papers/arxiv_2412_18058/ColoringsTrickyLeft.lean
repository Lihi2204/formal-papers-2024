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
# Tricky Left $\alpha$-Colorings (Construction 4.6 and Lemma 4.7)

Formalizes Construction 4.6 and Lemma 4.7 of `arXiv:2412.18058v1` (`main.tex:907-1017`) under
standard Lean
axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.trickyLeftColoring`: Construction 4.6 ($\alpha_2 \ge 3$,
  $\lambda_1 \ge 3$, $\lambda_2 \ge 2$, $\alpha_2 \le \lambda'_1$, excluding
  $\alpha_2 = \lambda'_1 = 3$).
- `Papers.arxiv_2412_18058.lemma_tricky_left`: Lemma 4.7.
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_tricky_left`: attainability of
  $\lambda \in \mathcal{B}_\alpha$ in the Construction 4.6 regime via Lemma 4.2.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Private cell, terminal-color, and column-0 spiral helpers -/

private abbrev cell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩
private abbrev cCol (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorColCells μ (colorFiber μ col c) j
private abbrev cUnsl (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorUnslashedCells μ (colorFiber μ col c) j
private abbrev predCell (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (u : ↥μ.cells) :
    ↥μ.cells := (colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u
private noncomputable abbrev cpt (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (u : ↥μ.cells) :
    ℕ := colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col u

private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private theorem cell_ext {μ : YoungDiagram} {r₁ j₁ r₂ j₂ : ℕ}
    {h₁ : r₁ < μ.colLen j₁} {h₂ : r₂ < μ.colLen j₂} (hr : r₁ = r₂) (hj : j₁ = j₂) :
    cell r₁ j₁ h₁ = cell r₂ j₂ h₂ := Subtype.ext (Prod.ext hr hj)
private theorem cell_ext_row {μ : YoungDiagram} {r₁ r₂ j : ℕ}
    {h₁ : r₁ < μ.colLen j} (hr : r₁ = r₂) (h₂ : r₂ < μ.colLen j) :
    cell r₁ j h₁ = cell r₂ j h₂ := Subtype.ext (Prod.ext hr rfl)
private theorem cell_mk_self {μ : YoungDiagram} {r j : ℕ} (h : (r, j) ∈ μ) :
    (⟨(r, j), h⟩ : ↥μ.cells) = cell r j (YoungDiagram.mem_iff_lt_colLen.mp h) := rfl
private theorem cell_ne_of_fst_ne {μ : YoungDiagram} {r₁ r₂ j : ℕ}
    {h₁ : r₁ < μ.colLen j} {h₂ : r₂ < μ.colLen j} (hne : r₁ ≠ r₂) :
    cell r₁ j h₁ ≠ cell r₂ j h₂ := fun h ↦ hne (congrArg (fun u : ↥μ.cells ↦ u.1.1) h)
private theorem predCell_eq_of_color {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {u : ↥μ.cells} (hc : col u = c) :
    predCell μ col u = (colorCellCycle μ (colorFiber μ col c))⁻¹ u := by rw [predCell, hc]
private theorem cpt_lt_of_snd_lt {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {u v : ↥μ.cells}
    (h : (predCell μ col u).1.2 < (predCell μ col v).1.2) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col u <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col v :=
  colorPermutedTableau_lt_of_pred_snd_lt h
private theorem cpt_lt_of_same_col {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {u v : ↥μ.cells}
    (hsnd : (predCell μ col u).1.2 = (predCell μ col v).1.2)
    (hfst : (predCell μ col v).1.1 < (predCell μ col u).1.1) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col u <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col v :=
  colorPermutedTableau_lt_of_pred_same_col_lt _ hsnd hfst
private theorem colLen_pos_of_lt_rowLen_zero {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 0) :
    0 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
private theorem two_le_colLen_of_lt_rowLen_one {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 1) :
    2 ≤ μ.colLen j :=
  Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
private theorem sum_range_split (g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.range a, g k) + ∑ k ∈ Finset.Ico a b, g k = ∑ k ∈ Finset.range b, g k := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega

private def baseCol0Fn (μ : YoungDiagram) (nB₀ nR₀ : ℕ) (outside : BoxColor)
    (u : ↥μ.cells) : BoxColor :=
  if u.1.2 = 0 then spiralColor nB₀ nR₀ outside u.1.1
  else if u.1 = (0, 1) then .red else .blue

private def trickyLeftTermColor (μ : YoungDiagram) (nB₀ nR₀ : ℕ) (outside : BoxColor) :
    BoxColor :=
  spiralLowerTerminalColor μ (baseCol0Fn μ nB₀ nR₀ outside) 0

private def trickyLeftColorFn (μ : YoungDiagram) (a₂ : ℕ) (r j : ℕ) : BoxColor :=
  let c₀ := μ.colLen 0; let c₁ := μ.colLen 1
  if j ≥ 2 then .blue
  else if a₂ < c₀ then
    let out₀ := if c₁ = 2 then BoxColor.blue else BoxColor.red
    let tCol := trickyLeftTermColor μ (c₀ - (a₂ - 1)) (a₂ - 1) out₀
    if j = 0 then spiralColor (c₀ - (a₂ - 1)) (a₂ - 1) out₀ r
    else if r = 0 then tCol else if r = 1 then tCol.opp else .blue
  else
    let out₀ := if c₁ ≤ 3 then BoxColor.blue else BoxColor.red
    let tCol := trickyLeftTermColor μ 2 (c₀ - 2) out₀
    if j = 0 then spiralColor 2 (c₀ - 2) out₀ r
    else if c₁ ≤ 3 then if r = 0 ∨ r = c₁ - 1 then .red else .blue
    else if r = 0 then tCol else if r = 1 then tCol.opp else if r + 2 = c₁ then .red else .blue

private theorem cCol_eq_pair {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j r₁ r₂ : ℕ} (h1 : r₁ < μ.colLen j) (h2 : r₂ < μ.colLen j) (hlt : r₁ < r₂)
    (hc1 : col (cell r₁ j h1) = c) (hc2 : col (cell r₂ j h2) = c)
    (honly : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = c → r = r₁ ∨ r = r₂) :
    cCol μ col c j = [cell r₁ j h1, cell r₂ j h2] := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ absurd (a.trans b) (lt_irrefl _))
    (pairwise_fst_lt_colorColCells μ (colorFiber μ col c) j) (List.pairwise_pair.mpr hlt)
    ((List.perm_ext_iff_of_nodup (nodup_colorColCells μ _ j)
      (List.nodup_cons.mpr ⟨by simp [cell_ne_of_fst_ne hlt.ne], List.nodup_singleton _⟩)).mpr
      fun u ↦ ?_)
  rw [mem_colorColCells, mem_colorFiber, List.mem_cons, List.mem_singleton]
  refine ⟨fun ⟨hc, hj⟩ ↦ ?_, fun h ↦ h.elim (· ▸ ⟨hc1, rfl⟩) (· ▸ ⟨hc2, rfl⟩)⟩
  have hru : u.1.1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp (hj ▸ u.2)
  have hu_eq : cell u.1.1 j hru = u := Subtype.ext (Prod.ext rfl hj.symm)
  rcases honly u.1.1 hru ((congrArg col hu_eq).trans hc) with hr | hr
  · exact Or.inl (Subtype.ext (Prod.ext hr hj))
  · exact Or.inr (Subtype.ext (Prod.ext hr hj))

private theorem spiralColor_one_eq_opp {nB nR : ℕ} {outside : BoxColor}
    (hB : 2 ≤ nB) (hR : 2 ≤ nR) : spiralColor nB nR outside 1 = outside.opp := by
  have hOut : 2 ≤ outside.choose nB nR := by cases outside <;> simp <;> omega
  have hIn : 1 ≤ outside.choose nR nB := by cases outside <;> simp <;> omega
  rw [spiralColor_step hOut hIn 1, ite_f (by omega)]
  have hIn2 : 2 ≤ outside.opp.choose (outside.choose (nB - 2) nB)
      (outside.choose nR (nR - 2)) := by cases outside <;> simp <;> omega
  by_cases h0 : outside.opp.choose (outside.choose nR (nR - 2))
      (outside.choose (nB - 2) nB) = 0
  · exact spiralColor_zero_inside (by omega) h0 0
  · exact spiralColor_top hIn2 (Nat.pos_of_ne_zero h0)

private theorem trickyLeft_red_card {μ : YoungDiagram} (f : ℕ → ℕ → BoxColor)
    {nB₀ nR₀ k₁ : ℕ} {outside : BoxColor} (hr0 : 2 ≤ μ.rowLen 0) (hn : nB₀ + nR₀ = μ.colLen 0)
    (hf0 : ∀ (r : ℕ), r < μ.colLen 0 → f r 0 = spiralColor nB₀ nR₀ outside r)
    (hf1 : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = k₁)
    (hf2 : ∀ j ≥ 2, ∀ (r : ℕ), r < μ.colLen j → f r j = .blue) :
    (colorFiber μ (fun u ↦ f u.1.1 u.1.2) .red).card = nR₀ + k₁ := by
  rw [card_colorFiber_eq_sum, ← sum_range_split
    (fun j ↦ ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card) hr0,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ((Finset.range (μ.colLen 0)).filter (fun r ↦ f r 0 = .red)).card = nR₀ := by
    rw [show (Finset.range (μ.colLen 0)).filter (fun r ↦ f r 0 = .red) =
        (Finset.range (nB₀ + nR₀)).filter (fun r ↦ spiralColor nB₀ nR₀ outside r = .red) from
      Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hr, h⟩ ↦ ⟨by omega, by rwa [← hf0 r hr]⟩,
          fun ⟨hr, h⟩ ↦ ⟨by omega, (hf0 r (by omega)).trans h⟩⟩,
      count_spiralColor, BoxColor.choose_red]
  have h2 : ∑ j ∈ Finset.Ico 2 (μ.rowLen 0),
      ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r hr
      rw [hf2 j (Finset.mem_Ico.mp hj).1 r (Finset.mem_range.mp hr)]; decide
  rw [h0, hf1, h2, add_zero]

private structure Col0Facts (μ : YoungDiagram) (col : ↥μ.cells → BoxColor)
    (outside : BoxColor) (h4 : 4 ≤ μ.colLen 0) : Prop where
  c0_eq : col (cell 0 0 (by omega)) = outside
  c1_eq : col (cell 1 0 (by omega)) = outside.opp
  cm2_eq : col (cell (μ.colLen 0 - 2) 0 (by omega)) = outside.opp
  cm1_eq : col (cell (μ.colLen 0 - 1) 0 (by omega)) = outside
  slashed : ∀ c, cCol μ col c 0 ≠ [] ∧ IsSlashedCol μ (colorFiber μ col c) 0
  pred0 : predCell μ col (cell 0 0 (by omega)) = cell (μ.colLen 0 - 1) 0 (by omega)
  pred1 : predCell μ col (cell 1 0 (by omega)) = cell (μ.colLen 0 - 2) 0 (by omega)
  pred_lt2_snd : ∀ (r : ℕ) (_hr : r < μ.colLen 0 - 2),
    (predCell μ col (cell r 0 (by omega))).1.2 = 0
  term_bounds : ∀ c u, colTerminalCell μ col c 0 = some u → u.1.2 = 0 ∧ u.1.1 < μ.colLen 0 - 2
  col_strict : ∀ {i₁ i₂ : ℕ} (_hi₁₂ : i₁ < i₂) (_hi₂ : i₂ + 2 < μ.colLen 0),
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
      (cell i₁ 0 (by omega)) <
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
      (cell i₂ 0 (by omega))

private theorem spiral_col0_facts {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {nB₀ nR₀ : ℕ} {outside : BoxColor} (h4 : 4 ≤ μ.colLen 0)
    (hn : nB₀ + nR₀ = μ.colLen 0) (hB : 2 ≤ nB₀) (hR : 2 ≤ nR₀)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB₀ nR₀ outside r)
    (hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ []) (hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ []) :
    Col0Facts μ col outside h4 := by
  have hOut2 : 2 ≤ outside.choose nB₀ nR₀ := by cases outside <;> simp <;> omega
  have hIn2 : 2 ≤ outside.choose nR₀ nB₀ := by cases outside <;> simp <;> omega
  have hc0 : col (cell 0 0 (by omega)) = outside :=
    (hcol0 0 (by omega)).trans (spiralColor_top hOut2 (by omega))
  have hc1 : col (cell 1 0 (by omega)) = outside.opp :=
    (hcol0 1 (by omega)).trans (spiralColor_one_eq_opp hB hR)
  have hc2 : col (cell (μ.colLen 0 - 2) 0 (by omega)) = outside.opp := by
    rw [hcol0 _ (by omega), show μ.colLen 0 - 2 = nB₀ + nR₀ - 2 by omega]
    exact spiralColor_second_from_bottom (by omega) (by omega)
  have hc3 : col (cell (μ.colLen 0 - 1) 0 (by omega)) = outside := by
    rw [hcol0 _ (by omega), show μ.colLen 0 - 1 = nB₀ + nR₀ - 1 by omega]
    exact spiralColor_bottom (by omega)
  have hcard2 : ∀ c, 2 ≤ (cCol μ col c 0).length := fun c ↦ by
    have hp : ∀ {r₁ r₂ : ℕ} (h1 : r₁ < μ.colLen 0) (h2 : r₂ < μ.colLen 0), r₁ ≠ r₂ →
        col (cell r₁ 0 h1) = c → col (cell r₂ 0 h2) = c → 2 ≤ (cCol μ col c 0).length :=
      fun h1 h2 hne ha hb ↦ by
        obtain ⟨k₁, hk₁, hg₁⟩ := List.getElem_of_mem
          (mem_colorColCells.mpr ⟨mem_colorFiber.mpr ha, rfl⟩ : cell _ 0 h1 ∈ cCol μ col c 0)
        obtain ⟨k₂, hk₂, hg₂⟩ := List.getElem_of_mem
          (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hb, rfl⟩ : cell _ 0 h2 ∈ cCol μ col c 0)
        have hkne : k₁ ≠ k₂ := fun h ↦
          cell_ne_of_fst_ne hne (hg₁.symm.trans (by subst h; exact hg₂))
        dsimp only [cCol] at hk₁ hk₂ ⊢; omega
    rcases (by cases outside <;> cases c <;> simp : c = outside ∨ c = outside.opp) with hce | hce
    · exact hp (by omega) (by omega) (by omega) (hc0.trans hce.symm) (hc3.trans hce.symm)
    · exact hp (by omega) (by omega) (by omega) (hc1.trans hce.symm) (hc2.trans hce.symm)
  have hsl : ∀ c, cCol μ col c 0 ≠ [] ∧ IsSlashedCol μ (colorFiber μ col c) 0 := fun c ↦
    ⟨fun h ↦ by have := hcard2 c; simp [cCol, h] at this,
     isSlashedCol_iff.mpr ⟨hcard2 c, by cases c <;> [exact hB_gt; exact hR_gt]⟩⟩
  have hlast_out : (cCol μ col outside 0).getLast (hsl outside).1 =
      cell (μ.colLen 0 - 1) 0 (by omega) :=
    getLast_colorColCells_of_last (by omega) hc3 (fun _ _ _ ↦ by omega) (hsl outside).1
  have hlast_opp : (cCol μ col outside.opp 0).getLast (hsl outside.opp).1 =
      cell (μ.colLen 0 - 2) 0 (by omega) :=
    getLast_colorColCells_of_last (by omega) hc2 (fun r' hr' _ ↦ by
      obtain rfl : r' = μ.colLen 0 - 1 := by omega
      exact fun heq ↦ (BoxColor.opp_ne_self outside).symm (hc3.symm.trans heq))
      (hsl outside.opp).1
  refine ⟨hc0, hc1, hc2, hc3, hsl, ?_, ?_, fun r hr ↦ ?_, fun c u hu ↦ ?_, fun hi₁₂ hi₂ ↦ ?_⟩
  · have htop := getElem_zero_colorColCells_of_first (by omega) hc0
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (hsl outside).1
    have hinv := colorCellCycle_inv_top_first_of_slashed (hsl outside).2 (fun _ hk ↦ by omega)
      (fun _ hk ↦ by omega)
    rw [htop, hlast_out] at hinv; exact (predCell_eq_of_color hc0).trans hinv
  · have htop := getElem_zero_colorColCells_of_first (by omega) hc1 (fun r' hr' ↦ by
      obtain rfl : r' = 0 := by omega
      exact fun heq ↦ (BoxColor.opp_ne_self outside).symm (hc0.symm.trans heq))
      (hsl outside.opp).1
    have hinv := colorCellCycle_inv_top_first_of_slashed (hsl outside.opp).2 (fun _ hk ↦ by omega)
      (fun _ hk ↦ by omega)
    rw [htop, hlast_opp] at hinv; exact (predCell_eq_of_color hc1).trans hinv
  · set c := col (cell r 0 (by omega))
    have hne_last : cell r 0 (by omega) ≠ (cCol μ col c 0).getLast (hsl c).1 := by
      rcases (by cases outside <;> cases c <;> simp : c = outside ∨ c = outside.opp) with
          hce | hce
      · rw [show c = outside from hce, hlast_out]; exact cell_ne_of_fst_ne (by omega)
      · rw [show c = outside.opp from hce, hlast_opp]; exact cell_ne_of_fst_ne (by omega)
    have hmemU : cell r 0 (by omega) ∈ cUnsl μ col c 0 := by
      dsimp only [cUnsl]; rw [colorUnslashedCells_def, ite_t (hsl c).2]
      have hmemC : cell r 0 (by omega) ∈ cCol μ col c 0 :=
        mem_colorColCells.mpr ⟨mem_colorFiber.mpr rfl, rfl⟩
      rw [← List.dropLast_append_getLast (hsl c).1, List.mem_append, List.mem_singleton] at hmemC
      dsimp only [cCol] at hmemC ⊢
      exact hmemC.resolve_right hne_last
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemU
    rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
    · have htop_eq : (cCol μ col c 0)[0]'(List.length_pos_iff.mpr (hsl c).1) =
          cell r 0 (by omega) := by
        rw [← hget]; simp only [cUnsl, colorUnslashedCells_def, ite_t (hsl c).2]
        exact (List.getElem_dropLast _).symm
      have hinv := colorCellCycle_inv_top_first_of_slashed (hsl c).2 (fun _ hk ↦ by omega)
        (fun _ hk ↦ by omega)
      rw [htop_eq] at hinv; rw [predCell_eq_of_color (c := c) rfl, hinv]
      exact (mem_colorColCells.mp (List.getLast_mem (hsl c).1)).2
    · rw [predCell_eq_of_color (c := c) rfl, ← hget,
        colorCellCycle_inv_unslashed_pos hidx_pos hidx]
      exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
  · obtain ⟨hc_u, hj_u⟩ := colTerminalCell_mem_and_snd hu
    rw [colTerminalCell_def, List.getElem?_eq_some_iff] at hu; obtain ⟨hlt, rfl⟩ := hu
    set U := cUnsl μ col c 0; set C := cCol μ col c 0
    have hCeq : C = U ++ [C.getLast (hsl c).1] := by
      dsimp only [U, C, cUnsl]; rw [colorUnslashedCells_def, ite_t (hsl c).2]
      exact (List.dropLast_append_getLast (hsl c).1).symm
    have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col c) 0
    change C.Pairwise (fun a b ↦ a.1.1 < b.1.1) at hpw; rw [hCeq, List.pairwise_append] at hpw
    have hlt_last := hpw.2.2 _ (List.getElem_mem hlt) _ (List.mem_singleton.mpr rfl)
    refine ⟨hj_u, ?_⟩
    have hlast_eq : ∀ {c' : BoxColor} (_ : c = c') (hne' : cCol μ col c' 0 ≠ []),
        ((cCol μ col c 0).getLast (hsl c).1).1.1 = ((cCol μ col c' 0).getLast hne').1.1 := by
      rintro c' rfl _; rfl
    rcases (by cases outside <;> cases c <;> simp : c = outside ∨ c = outside.opp) with hce | hce
    · rw [hlast_eq hce (hsl outside).1, hlast_out] at hlt_last
      have hlt_row : (U[U.length / 2]'hlt).1.1 < μ.colLen 0 - 1 := hlt_last
      have hne_c2 : U[U.length / 2].1.1 ≠ μ.colLen 0 - 2 := fun heq ↦ by
        have hce' : U[U.length / 2] = cell (μ.colLen 0 - 2) 0 (by omega) :=
          Subtype.ext (Prod.ext heq hj_u)
        have hc_out : col (U[U.length / 2]'hlt) = outside := hc_u.trans hce
        exact (BoxColor.opp_ne_self outside).symm (hc_out.symm.trans (hce' ▸ hc2))
      change (U[U.length / 2]'hlt).1.1 < μ.colLen 0 - 2; omega
    · rw [hlast_eq hce (hsl outside.opp).1, hlast_opp] at hlt_last; exact hlt_last
  · exact colorPermutedTableau_col_strict_spiral (StandardYoungTableau.colSuperstandard μ) col 0
      nB₀ nR₀ outside hn hB hR hcol0 (fun _ hk ↦ by omega) (fun _ hk ↦ by omega) hB_gt hR_gt
      hi₁₂ hi₂

private theorem col0_term_eq_base {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {nB₀ nR₀ : ℕ} {outside : BoxColor} (h4 : 4 ≤ μ.colLen 0)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (hn : nB₀ + nR₀ = μ.colLen 0) (hB : 2 ≤ nB₀) (hR : 2 ≤ nR₀)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB₀ nR₀ outside r)
    (hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ []) (hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ []) :
    (∀ c, colTerminalCell μ col c 0 = colTerminalCell μ (baseCol0Fn μ nB₀ nR₀ outside) c 0 ∧
      (colTerminalCell μ col c 0).isSome) ∧
    spiralLowerTerminalColor μ col 0 = trickyLeftTermColor μ nB₀ nR₀ outside := by
  let colB := baseCol0Fn μ nB₀ nR₀ outside
  have hcolB0 : ∀ (r : ℕ) (hr : r < μ.colLen 0),
      colB (cell r 0 hr) = spiralColor nB₀ nR₀ outside r :=
    fun r hr ↦ by simp [colB, baseCol0Fn]
  have h01 := two_le_colLen_of_lt_rowLen_one (by omega : 1 < μ.rowLen 1)
  have h02 := colLen_pos_of_lt_rowLen_zero (by omega : 2 < μ.rowLen 0)
  have hF := (spiral_col0_facts h4 hn hB hR hcol0 hB_gt hR_gt).slashed
  have hFB := (spiral_col0_facts h4 hn hB hR hcolB0
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (by simp [colB, baseCol0Fn])⟩
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := 0) (j := 1) (by omega)
      (by simp [colB, baseCol0Fn])⟩).slashed
  have hc_eq : ∀ c, cCol μ col c 0 = cCol μ colB c 0 := fun c ↦ by
    rw [cCol, colorColCells_def, cCol, colorColCells_def]
    exact List.filter_congr fun u hu ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
      simp only [mem_colorFiber, hcol0 r.val r.isLt, hcolB0 r.val r.isLt]
  have hterm : ∀ c, colTerminalCell μ col c 0 = colTerminalCell μ colB c 0 := fun c ↦ by
    have hU : cUnsl μ col c 0 = cUnsl μ colB c 0 := by
      dsimp only [cUnsl]; rw [colorUnslashedCells_def, colorUnslashedCells_def,
        ite_t (hF c).2, ite_t (hFB c).2]; dsimp only [cCol] at hc_eq; rw [hc_eq c]
    rw [colTerminalCell_def, colTerminalCell_def]; dsimp only [cUnsl] at hU; rw [hU]
  refine ⟨fun c ↦ ⟨hterm c, by rw [colTerminalCell_eq_some (hF c).1]; rfl⟩, ?_⟩
  rw [trickyLeftTermColor, spiralLowerTerminalColor_def, spiralLowerTerminalColor_def,
    hterm .red, hterm .blue]

private theorem trickyLeftTermColor_eq_red_of_five_le {μ : YoungDiagram}
    (h5 : 5 ≤ μ.colLen 0) (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1) :
    trickyLeftTermColor μ 2 (μ.colLen 0 - 2) .red = .red := by
  set c₀ := μ.colLen 0; let colB := baseCol0Fn μ 2 (c₀ - 2) .red
  have hcolB0 : ∀ (r : ℕ) (hr : r < c₀), colB (cell r 0 hr) = spiralColor 2 (c₀ - 2) .red r :=
    fun r hr ↦ by simp [colB, baseCol0Fn]
  have h01 := two_le_colLen_of_lt_rowLen_one (by omega : 1 < μ.rowLen 1)
  have h02 := colLen_pos_of_lt_rowLen_zero (by omega : 2 < μ.rowLen 0)
  have hF := spiral_col0_facts (by omega) (by omega) le_rfl (by omega) hcolB0
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (by simp [colB, baseCol0Fn])⟩
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := 0) (j := 1) (by omega)
      (by simp [colB, baseCol0Fn])⟩
  have hmid : ∀ (r : ℕ), 2 ≤ r → (hr : r < c₀ - 2) → colB (cell r 0 (by omega)) = .red :=
    fun r hr2 hr ↦ by
      rw [hcolB0 r (by omega), spiralColor_step (by simp; omega) (by simp), ite_f (by omega)]
      simp only [BoxColor.choose_red, BoxColor.opp_red]
      rw [spiralColor_step (by simp) (by simp; omega), ite_f (by omega)]
      simp only [BoxColor.choose_blue, BoxColor.opp_blue]
      refine spiralColor_zero_inside (by simp; omega) (by simp) (r - 1 - 1)
  have hB_eq : cCol μ colB .blue 0 = [cell 1 0 (by omega), cell (c₀ - 2) 0 (by omega)] :=
    cCol_eq_pair (by omega) (by omega) (by omega) (hF.c1_eq.trans BoxColor.opp_red)
      (hF.cm2_eq.trans BoxColor.opp_red) fun r hr hc ↦ by
      by_contra hne
      rcases (by omega : r = 0 ∨ (2 ≤ r ∧ r < c₀ - 2) ∨ r = c₀ - 1) with rfl | ⟨hr2, hrm⟩ | rfl
      · rw [cell_ext rfl rfl (h₂ := by omega), hF.c0_eq] at hc; exact BoxColor.noConfusion hc
      · rw [cell_ext rfl rfl (h₂ := by omega), hmid r hr2 hrm] at hc; exact BoxColor.noConfusion hc
      · rw [cell_ext rfl rfl (h₂ := by omega), hF.cm1_eq] at hc; exact BoxColor.noConfusion hc
  have hB_term : colTerminalCell μ colB .blue 0 = some (cell 1 0 (by omega)) := by
    have hU : cUnsl μ colB .blue 0 = [cell 1 0 (by omega)] := by
      dsimp only [cUnsl, cCol] at hB_eq ⊢
      rw [colorUnslashedCells_def, ite_t (hF.slashed .blue).2, hB_eq]; rfl
    rw [colTerminalCell_def]; dsimp only [cUnsl] at hU; rw [hU]
    simp only [List.length_singleton, Nat.reduceDiv, List.getElem?_cons_zero]
  have hR_card : (cCol μ colB .red 0).length = c₀ - 2 := by
    rw [← List.toFinset_card_of_nodup (nodup_colorColCells μ _ 0),
      ← show ((Finset.range (2 + (c₀ - 2))).filter
          (fun r ↦ spiralColor 2 (c₀ - 2) .red r = .red)).card = c₀ - 2 from by
        rw [count_spiralColor, BoxColor.choose_red]]
    refine Finset.card_bij (fun u _ ↦ u.1.1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
      (fun r hr ↦ ?_)
    · obtain ⟨hc, hj⟩ := mem_colorColCells.mp (List.mem_toFinset.mp hu)
      have hr : u.1.1 < c₀ := YoungDiagram.mem_iff_lt_colLen.mp (hj ▸ u.2)
      rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, ?_⟩
      rw [← hcolB0 u.1.1 hr]
      have hu_eq : cell u.1.1 0 hr = u := Subtype.ext (Prod.ext rfl hj.symm)
      exact (congrArg colB hu_eq).trans (mem_colorFiber.mp hc)
    · exact Subtype.ext (Prod.ext heq ((mem_colorColCells.mp (List.mem_toFinset.mp hu₁)).2.trans
        (mem_colorColCells.mp (List.mem_toFinset.mp hu₂)).2.symm))
    · simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨cell r 0 (by omega), List.mem_toFinset.mpr (mem_colorColCells.mpr
        ⟨mem_colorFiber.mpr ((hcolB0 r (by omega)).trans hr.2), rfl⟩), rfl⟩
  have hUR_eq : cUnsl μ colB .red 0 = (cCol μ colB .red 0).dropLast := by
    rw [cUnsl, colorUnslashedCells_def, ite_t (hF.slashed .red).2]
  have hUR_len : (cUnsl μ colB .red 0).length = c₀ - 3 := by
    rw [hUR_eq, List.length_dropLast]; omega
  have hUR_lt : (cUnsl μ colB .red 0).length / 2 < (cUnsl μ colB .red 0).length :=
    Nat.div_lt_self (by omega) (by decide)
  have hR_term : colTerminalCell μ colB .red 0 =
      some ((cUnsl μ colB .red 0)[(cUnsl μ colB .red 0).length / 2]'hUR_lt) :=
    colTerminalCell_eq_some (hF.slashed .red).1
  set idx := (cUnsl μ colB .red 0).length / 2
  have hpw := List.pairwise_iff_getElem.mp
    ((pairwise_fst_lt_colorColCells μ (colorFiber μ colB .red) 0).sublist (List.dropLast_sublist _))
    0 idx (by rw [← hUR_eq]; omega) (by rw [← hUR_eq]; exact hUR_lt) (by omega)
  have huR_pos : 0 < ((cUnsl μ colB .red 0)[idx]'hUR_lt).1.1 := by
    simp_rw [hUR_eq]; exact lt_of_le_of_lt (Nat.zero_le _) hpw
  have huR_ne1 : ((cUnsl μ colB .red 0)[idx]'hUR_lt).1.1 ≠ 1 := fun heq ↦ by
    have hm := mem_colorColCells.mp (List.dropLast_subset _
      (by rw [← hUR_eq]; exact List.getElem_mem hUR_lt))
    have hce : (cUnsl μ colB .red 0)[idx]'hUR_lt = cell 1 0 (by omega) :=
      Subtype.ext (Prod.ext heq hm.2)
    have hcr : colB ((cUnsl μ colB .red 0)[idx]'hUR_lt) = .red := mem_colorFiber.mp hm.1
    rw [hce, hF.c1_eq, BoxColor.opp_red] at hcr; exact BoxColor.noConfusion hcr
  have hR' : colTerminalCell μ (baseCol0Fn μ 2 (c₀ - 2) .red) .red 0 = _ := hR_term
  have hB' : colTerminalCell μ (baseCol0Fn μ 2 (c₀ - 2) .red) .blue 0 = _ := hB_term
  rw [trickyLeftTermColor, spiralLowerTerminalColor_def, hR', hB']
  split_ifs with hlt
  · simp only [Option.elim_some] at hlt
    have hlt' : ((cUnsl μ colB .red 0)[idx]'hUR_lt).1.1 < 1 := hlt
    omega
  · rfl

private theorem snd_ge2_of_slashed0_not_slashed1 {μ : YoungDiagram} {S : Finset ↥μ.cells}
    (hsl0 : IsSlashedCol μ S 0) (hnosl1 : ¬ IsSlashedCol μ S 1) (hne2 : colorColCells μ S 2 ≠ []) :
    2 ≤ ((colorCellCycle μ S)⁻¹ ((colorColCells μ S 0).getLast
      (colorColCells_ne_nil_of_slashed hsl0))).1.2 := by
  classical
  by_cases hex : ∃ k ≥ 2, IsSlashedCol μ S k
  · obtain ⟨hk2, hslk⟩ := Nat.find_spec hex
    have hmid : ∀ m, 0 < m → m < Nat.find hex → ¬ IsSlashedCol μ S m := fun m hm0 hmlt hslm ↦ by
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · exact hnosl1 hslm
      · exact Nat.find_min hex hmlt ⟨hm2, hslm⟩
    rw [(colorCellCycle_inv_slashed hsl0).1 (by omega : 0 < Nat.find hex) hslk hmid,
      (mem_colorColCells.mp (List.getLast_mem _)).2]; exact hk2
  · push Not at hex
    have hnosl : ∀ k > 0, ¬ IsSlashedCol μ S k := fun k hk hslk ↦ by
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · exact hnosl1 hslk
      · exact hex k hk2 hslk
    let active := (Finset.range (μ.rowLen 0)).filter (colorColCells μ S · ≠ [])
    have h2mem : 2 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by_contra fun h ↦ hne2 (colorColCells_eq_nil_of_le (not_lt.mp h))), hne2⟩
    let j_last := active.max' ⟨2, h2mem⟩
    have hj_last := Finset.mem_filter.mp (Finset.max'_mem active ⟨2, h2mem⟩)
    have hlast : ∀ k > j_last, colorColCells μ S k = [] := fun k hk ↦ by_contra fun hnek ↦
      not_lt_of_ge (Finset.le_max' active k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by_contra fun h ↦ hnek (colorColCells_eq_nil_of_le (not_lt.mp h))), hnek⟩)) hk
    rw [(colorCellCycle_inv_slashed hsl0).2 hj_last.2 hlast hnosl,
      snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
    exact Finset.le_max' active 2 h2mem

private theorem red_pred_last0_eq {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    (hsl0 : IsSlashedCol μ (colorFiber μ col .red) 0)
    (hne1 : cCol μ col .red 1 ≠ []) (hgt1 : ∀ k > 1, cCol μ col .red k = []) :
    predCell μ col ((cCol μ col .red 0).getLast (colorColCells_ne_nil_of_slashed hsl0)) =
      (cCol μ col .red 1)[(cCol μ col .red 1).length / 2]'(Nat.div_lt_self
        (List.length_pos_iff.mpr hne1) (by decide)) := by
  have hc : col ((cCol μ col .red 0).getLast (colorColCells_ne_nil_of_slashed hsl0)) = .red :=
    mem_colorFiber.mp (mem_colorColCells.mp (List.getLast_mem _)).1
  have hnosl : ∀ k > 0, ¬ IsSlashedCol μ (colorFiber μ col .red) k := fun k hk hslk ↦ by
    obtain ⟨_, j', hj', hnej'⟩ := isSlashedCol_iff.mp hslk; exact hnej' (hgt1 j' (by omega))
  have hU1 : cUnsl μ col .red 1 = cCol μ col .red 1 := by
    rw [cUnsl, colorUnslashedCells_def, ite_f (hnosl 1 Nat.one_pos)]
  have hinv := (colorCellCycle_inv_slashed hsl0).2 hne1 hgt1 hnosl
  rw [predCell_eq_of_color hc, hinv]
  simp only [show colorUnslashedCells μ (colorFiber μ col .red) 1 = cCol μ col .red 1 from hU1]

private theorem trickyLeft_top_match {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {nB₀ nR₀ : ℕ} {outside tCol : BoxColor} (h4 : 4 ≤ μ.colLen 0) (hc1 : 2 ≤ μ.colLen 1)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (hn : nB₀ + nR₀ = μ.colLen 0) (hB : 2 ≤ nB₀) (hR : 2 ≤ nR₀)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB₀ nR₀ outside r)
    (hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ []) (hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ [])
    (ht : tCol = spiralLowerTerminalColor μ col 0)
    (h01 : col (cell 0 1 (by omega)) = tCol) (h11 : col (cell 1 1 (by omega)) = tCol.opp) :
    (predCell μ col (cell 0 1 (by omega))).1.2 = 0 ∧
    (predCell μ col (cell 1 1 (by omega))).1.2 = 0 ∧
    (colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 0 1 (by omega)) <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 1 1 (by omega))) ∧
    (colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 0 0 (by omega)) <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 0 1 (by omega))) ∧
    (colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 1 0 (by omega)) <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 1 1 (by omega))) := by
  have hF := spiral_col0_facts h4 hn hB hR hcol0 hB_gt hR_gt
  have hB0 := col0_term_eq_base h4 hrow₀ hrow₁ hn hB hR hcol0 hB_gt hR_gt
  have hterm : ∀ c, ∃ u, colTerminalCell μ col c 0 = some u ∧ u.1.2 = 0 ∧ u.1.1 < μ.colLen 0 - 2 :=
    fun c ↦ by obtain ⟨u, hu⟩ :=
      Option.isSome_iff_exists.mp (hB0.1 c).2; exact ⟨u, hu, hF.term_bounds c u hu⟩
  obtain ⟨uB, huB, _, _⟩ := hterm .blue; obtain ⟨uR, huR, _, _⟩ := hterm .red
  obtain ⟨uLo, huLo, hjLo, hrLo⟩ := hterm tCol; obtain ⟨uHi, huHi, hjHi, hrHi⟩ := hterm tCol.opp
  have hp01 : predCell μ col (cell 0 1 (by omega)) = uLo := by
    have hpt := (pred_top_of_prev Nat.zero_lt_one (by omega) h01 (hF.slashed tCol).1
      (fun _ _ _ ↦ by omega)).2
    rw [huLo, Option.some.injEq] at hpt; exact (predCell_eq_of_color h01).trans hpt.symm
  have hp11 : predCell μ col (cell 1 1 (by omega)) = uHi := by
    have hne1 := colorColCells_ne_nil_of_cell (by omega) h11
    have htop := getElem_zero_colorColCells_of_first (by omega) h11 (fun r' hr' ↦ by
      obtain rfl : r' = 0 := by omega
      exact fun heq ↦ (BoxColor.opp_ne_self tCol).symm (h01.symm.trans heq)) hne1
    have hinv := colorCellCycle_inv_top_of_prev_terminal Nat.zero_lt_one
      (hF.slashed tCol.opp).1 hne1 (fun _ _ _ ↦ by omega) huHi
    rw [htop] at hinv; exact (predCell_eq_of_color h11).trans hinv
  have h01_lt_11 : colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
      (cell 0 1 (by omega)) <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (cell 1 1 (by omega)) := by
    rw [colorPermutedTableau_apply, colorPermutedTableau_apply]
    change colReverse (StandardYoungTableau.colSuperstandard μ).toTableau (predCell μ col _) <
      colReverse (StandardYoungTableau.colSuperstandard μ).toTableau (predCell μ col _)
    rw [hp01, hp11]
    exact colReverse_terminal_lt_of_spiralLowerTerminalColor _ col 0 huB huR (ht ▸ huLo)
      (ht ▸ huHi)
  exact ⟨by rw [hp01, hjLo], by rw [hp11, hjHi], h01_lt_11,
    cpt_lt_of_same_col (by rw [hF.pred0, hp01, hjLo])
      (by rw [hF.pred0, hp01]; dsimp only [cell]; omega),
    cpt_lt_of_same_col (by rw [hF.pred1, hp11, hjHi])
      (by rw [hF.pred1, hp11]; dsimp only [cell]; omega)⟩

private theorem tail_mono_and_col2_top {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    (hrow₀ : 3 ≤ μ.rowLen 0)
    (hcol_tail : ∀ j ≥ 2, ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = .blue)
    (hB0 : cCol μ col .blue 0 ≠ []) :
    (∀ j ≥ 2, ∀ ⦃i : ℕ⦄ (h : (i + 1, j) ∈ μ),
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j), μ.up_left_mem (Nat.le_succ i) le_rfl h⟩ <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i + 1, j), h⟩) ∧
    (∀ j ≥ 2, ∀ ⦃i : ℕ⦄ (h : (i, j + 1) ∈ μ),
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) h⟩ <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j + 1), h⟩) ∧
    (∀ ⦃i : ℕ⦄, 0 < i → ∀ (hi : i < μ.colLen 2), 2 ≤ (predCell μ col (cell i 2 hi)).1.2) ∧
    (cCol μ col .blue 1 ≠ [] →
      (predCell μ col (cell 0 2 (colLen_pos_of_lt_rowLen_zero hrow₀))).1.2 = 1) := by
  refine ⟨fun j hj i hi ↦ mono_col_strict (hcol_tail j hj) (Or.inl ⟨0, by omega, hB0⟩) hi,
    fun j hj i hi ↦ mono_adj_row_strict (hcol_tail j hj) (hcol_tail (j + 1) (by omega))
      (Or.inl ⟨0, by omega, hB0⟩) hi,
    fun i hipos hi ↦ by
      rw [predCell_eq_of_color (hcol_tail 2 le_rfl i hi)]
      exact pred_mono_pos_snd_ge (hcol_tail 2 le_rfl) hipos hi,
    fun hne1 ↦ by
      have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
      rw [predCell_eq_of_color (hcol_tail 2 le_rfl 0 h02)]
      exact (pred_top_of_prev (by omega : 1 < 2) h02 (hcol_tail 2 le_rfl 0 h02) hne1
        (fun _ _ _ ↦ by omega)).1⟩

private theorem col1_blue_ge2_helper {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {tCol : BoxColor} {badR : ℕ} (hc1 : 3 ≤ μ.colLen 1) (hrow₀ : 3 ≤ μ.rowLen 0)
    (h01 : col (cell 0 1 (by omega)) = tCol) (h11 : col (cell 1 1 (by omega)) = tCol.opp)
    (hbotB : col (cell (μ.colLen 1 - 1) 1 (by omega)) = .blue)
    (hblue_lt : ∀ (r : ℕ), 2 ≤ r → (hr : r < μ.colLen 1 - 1) → r ≠ badR →
      col (cell r 1 (by omega)) = .blue)
    (hcol_2_0 : col (cell 0 2 (colLen_pos_of_lt_rowLen_zero hrow₀)) = .blue) :
    (cCol μ col .blue 1 ≠ [] ∧ (cCol μ col .blue 1).getLast
        (colorColCells_ne_nil_of_cell (by omega) hbotB) = cell (μ.colLen 1 - 1) 1 (by omega) ∧
      IsSlashedCol μ (colorFiber μ col .blue) 1) ∧
    (2 ≤ (predCell μ col (cell (μ.colLen 1 - 1) 1 (by omega))).1.2) ∧
    (∀ (r : ℕ) (_hr2 : 2 ≤ r) (hr : r < μ.colLen 1 - 1), r ≠ badR →
      predCell μ col (cell r 1 (by omega)) ∈ cUnsl μ col .blue 1 ∧
      (predCell μ col (cell r 1 (by omega))).1.2 = 1 ∧
      (predCell μ col (cell r 1 (by omega))).1.1 < μ.colLen 1 - 1) ∧
    (∀ (r₁ r₂ : ℕ) (_hr₁ : 2 ≤ r₁) (_hr₁₂ : r₁ < r₂) (hr₂ : r₂ < μ.colLen 1 - 1),
      r₁ ≠ badR → r₂ ≠ badR →
      cpt μ col (cell r₁ 1 (by omega)) < cpt μ col (cell r₂ 1 (by omega))) := by
  set c₁ := μ.colLen 1
  have hB1_ne := colorColCells_ne_nil_of_cell (by omega : c₁ - 1 < c₁) hbotB
  have hB1_last : (cCol μ col .blue 1).getLast hB1_ne = cell (c₁ - 1) 1 (by omega) :=
    getLast_colorColCells_of_last (by omega) hbotB (fun _ _ _ ↦ by omega) hB1_ne
  let rB := if tCol = .blue then 0 else 1
  have hrB2 : rB < 2 := by dsimp only [rB]; split_ifs <;> omega
  have hcol_rB : col (cell rB 1 (by omega)) = .blue := by
    dsimp only [rB]; split_ifs with htc
    · rw [h01, htc]
    · rw [h11, (by decide : ∀ x : BoxColor, x ≠ .blue → x = .red) tCol htc, BoxColor.opp_red]
  have hB1_sl : IsSlashedCol μ (colorFiber μ col .blue) 1 := by
    refine isSlashedCol_iff.mpr ⟨?_, 2, by omega,
      colorColCells_ne_nil_of_cell (colLen_pos_of_lt_rowLen_zero hrow₀) hcol_2_0⟩
    obtain ⟨k₁, hk₁, hg₁⟩ := List.getElem_of_mem
      (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcol_rB, rfl⟩ :
        cell rB 1 (by omega) ∈ cCol μ col .blue 1)
    obtain ⟨k₂, hk₂, hg₂⟩ := List.getElem_of_mem
      (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbotB, rfl⟩ :
        cell (c₁ - 1) 1 (by omega) ∈ cCol μ col .blue 1)
    have hne_row : rB ≠ c₁ - 1 := by dsimp only [rB]; split_ifs <;> omega
    have hne : k₁ ≠ k₂ := fun h ↦
      cell_ne_of_fst_ne hne_row (hg₁.symm.trans (by subst h; exact hg₂))
    omega
  have htop_B : (cCol μ col .blue 1)[0]'(List.length_pos_iff.mpr hB1_ne) =
      cell rB 1 (by omega) := by
    refine getElem_zero_colorColCells_of_first (by omega) hcol_rB (fun r' hr' ↦ ?_) hB1_ne
    obtain rfl : r' = 0 := by omega
    have hrB1 : rB = 1 := by omega
    have htR : tCol = .red :=
      (by decide : ∀ x : BoxColor, x ≠ .blue → x = .red) tCol fun hb ↦ by
        dsimp only [rB] at hrB1; rw [ite_t hb] at hrB1; omega
    exact fun heq ↦ BoxColor.noConfusion (htR ▸ h01.symm.trans heq)
  have hCeq : cCol μ col .blue 1 = cUnsl μ col .blue 1 ++ [cell (c₁ - 1) 1 (by omega)] := by
    dsimp only [cUnsl]; rw [colorUnslashedCells_def, ite_t hB1_sl, ← hB1_last]
    exact (List.dropLast_append_getLast hB1_ne).symm
  have hidx_mem : ∀ (r : ℕ) (_hr2 : 2 ≤ r) (hr : r < c₁ - 1) (hbad : r ≠ badR),
      ∃ (idx : ℕ) (hidx : idx < (cUnsl μ col .blue 1).length) (hidx_pos : 0 < idx),
        (cUnsl μ col .blue 1)[idx]'hidx = cell r 1 (by omega) ∧
        predCell μ col (cell r 1 (by omega)) =
          (cUnsl μ col .blue 1)[spiralPredIndex (cUnsl μ col .blue 1).length idx]'(
            spiralPredIndex_lt hidx_pos hidx) := fun r hr2 hr hbad ↦ by
    have hmemU : cell r 1 (by omega) ∈ cUnsl μ col .blue 1 := by
      have hmC : cell r 1 (by omega) ∈ cCol μ col .blue 1 :=
        mem_colorColCells.mpr ⟨mem_colorFiber.mpr (hblue_lt r hr2 hr hbad), rfl⟩
      rw [hCeq, List.mem_append, List.mem_singleton] at hmC
      exact hmC.resolve_right (cell_ne_of_fst_ne (by omega))
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemU
    have hidx_pos : 0 < idx := by
      by_contra h0; obtain rfl : idx = 0 := by omega
      have h0U : (cUnsl μ col .blue 1)[0]'hidx =
          (cCol μ col .blue 1)[0]'(List.length_pos_iff.mpr hB1_ne) := by
        simp only [cUnsl, colorUnslashedCells_def, ite_t hB1_sl]; exact List.getElem_dropLast _
      rw [h0U, htop_B] at hget
      have hr_eq : rB = r := congrArg (fun u : ↥μ.cells ↦ u.1.1) hget
      omega
    refine ⟨idx, hidx, hidx_pos, hget, ?_⟩
    rw [predCell_eq_of_color (hblue_lt r hr2 hr hbad), ← hget]
    exact colorCellCycle_inv_unslashed_pos hidx_pos hidx
  have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col .blue) 1
  change (cCol μ col .blue 1).Pairwise (fun a b ↦ a.1.1 < b.1.1) at hpw
  have hpwU : (cUnsl μ col .blue 1).Pairwise (fun a b ↦ a.1.1 < b.1.1) :=
    hpw.sublist (by rw [hCeq]; exact List.sublist_append_left _ _)
  refine ⟨⟨hB1_ne, hB1_last, hB1_sl⟩, ?_, fun r hr2 hr hbad ↦ ?_,
      fun r₁ r₂ hr₁ hr₁₂ hr₂ hb1 hb2 ↦ ?_⟩
  · rw [predCell_eq_of_color hbotB, ← hB1_last]; exact snd_lt_colorCellCycle_inv_slashed hB1_sl
  · obtain ⟨idx, hidx, hidx_pos, _, hp⟩ := hidx_mem r hr2 hr hbad
    have hm := List.getElem_mem (spiralPredIndex_lt hidx_pos hidx)
    have hpw_cp := hpw; rw [hCeq, List.pairwise_append] at hpw_cp
    rw [hp]; exact ⟨hm, snd_of_mem_colorUnslashedCells hm,
      hpw_cp.2.2 _ hm _ (List.mem_singleton.mpr rfl)⟩
  · obtain ⟨i₁, hi₁, hp1_pos, hg₁, hp1⟩ := hidx_mem r₁ hr₁ (by omega) hb1
    obtain ⟨i₂, hi₂, _, hg₂, hp2⟩ := hidx_mem r₂ (by omega) hr₂ hb2
    have hi₁₂ : i₁ < i₂ := by
      by_contra hle; rcases (by omega : i₂ = i₁ ∨ i₂ < i₁) with rfl | hlt
      · have hr_eq : r₁ = r₂ := congrArg (fun u : ↥μ.cells ↦ u.1.1) (hg₁.symm.trans hg₂)
        omega
      · have hlt_fst : r₂ < r₁ := by
          simpa [hg₂, hg₁] using List.pairwise_iff_getElem.mp hpwU i₂ i₁ hi₂ hi₁ hlt
        exact absurd hlt_fst (by omega)
    have hsp := spiralPredIndex_anti hi₁₂ hi₂
    have hlt_fst := List.pairwise_iff_getElem.mp hpwU
      (spiralPredIndex (cUnsl μ col .blue 1).length i₂)
      (spiralPredIndex (cUnsl μ col .blue 1).length i₁)
      (spiralPredIndex_lt (by omega) hi₂) (spiralPredIndex_lt hp1_pos hi₁) hsp
    refine cpt_lt_of_same_col ?_ (by rw [hp1, hp2]; exact hlt_fst)
    rw [hp1, hp2, snd_of_mem_colorUnslashedCells (List.getElem_mem _),
      snd_of_mem_colorUnslashedCells (List.getElem_mem _)]

private theorem col1_red_pair_pred {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {r₁ r₂ : ℕ} (hr1 : r₁ < μ.colLen 1) (hr2 : r₂ < μ.colLen 1) (_h12 : r₁ < r₂)
    (hR1 : cCol μ col .red 1 = [cell r₁ 1 hr1, cell r₂ 1 hr2])
    (hcol2 : col (cell r₂ 1 hr2) = .red)
    (hgt1 : ∀ k > 1, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) ≠ .red) :
    predCell μ col (cell r₂ 1 hr2) = cell r₁ 1 hr1 := by
  have hnosl : ¬ IsSlashedCol μ (colorFiber μ col .red) 1 := fun hsl ↦ by
    obtain ⟨_, j', hj', hnej'⟩ := isSlashedCol_iff.mp hsl
    exact hnej' (colorColCells_eq_nil_iff.mpr fun r hr ↦ hgt1 j' hj' r hr)
  have hU : cUnsl μ col .red 1 = [cell r₁ 1 hr1, cell r₂ 1 hr2] := by
    rw [cUnsl, colorUnslashedCells_def, ite_f hnosl]; dsimp only [cCol] at hR1; rw [hR1]
  have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := colorFiber μ col .red) (j := 1)
    (i := 1) Nat.one_pos (by dsimp only [cUnsl] at hU; rw [hU]; simp)
  have hget1 : (colorUnslashedCells μ (colorFiber μ col .red) 1)[1]'(by
      dsimp only [cUnsl] at hU; rw [hU]; simp) = cell r₂ 1 hr2 := by
    dsimp only [cUnsl] at hU; simp [hU]
  rw [hget1] at hinv; rw [predCell_eq_of_color hcol2, hinv]
  dsimp only [cUnsl] at hU; simp [hU, spiralPredIndex_apply]

/-! ### Cases (1a), (1b), (2a), (2b) of Construction 4.6 (`constr:tricky left`) -/

private def ValidTrickyLeftCol (μ : YoungDiagram) (a₂ : ℕ) (col : ↥μ.cells → BoxColor) : Prop :=
  (colorFiber μ col .red).card = a₂ ∧
  (∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ μ),
    cpt μ col ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hc⟩ < cpt μ col ⟨(i, j₂), hc⟩) ∧
  (∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ μ),
    cpt μ col ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hc⟩ < cpt μ col ⟨(i₂, j), hc⟩)

private theorem col0_strict_of_facts {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {outside : BoxColor} {h4 : 4 ≤ μ.colLen 0} (hF : Col0Facts μ col outside h4)
    {i : ℕ} (hi2 : i + 1 < μ.colLen 0)
    (hcm2 : (predCell μ col (cell (μ.colLen 0 - 3) 0 (by omega))).1.2 <
      (predCell μ col (cell (μ.colLen 0 - 2) 0 (by omega))).1.2)
    (hcm1 : cpt μ col (cell (μ.colLen 0 - 2) 0 (by omega)) <
      cpt μ col (cell (μ.colLen 0 - 1) 0 (by omega))) :
    cpt μ col (cell i 0 (by omega)) < cpt μ col (cell (i + 1) 0 hi2) := by
  rcases (by omega : i + 3 < μ.colLen 0 ∨ i = μ.colLen 0 - 3 ∨
      i = μ.colLen 0 - 2) with hlt2 | rfl | rfl
  · exact hF.col_strict (Nat.lt_succ_self i) hlt2
  · refine cpt_lt_of_snd_lt ?_
    change (predCell μ col (cell (μ.colLen 0 - 3) 0 (by omega))).1.2 <
      (predCell μ col (cell (μ.colLen 0 - 3 + 1) 0 (by omega))).1.2
    rwa [cell_ext_row (r₁ := μ.colLen 0 - 3 + 1) (r₂ := μ.colLen 0 - 2) (by omega) (by omega)]
  · change cpt μ col (cell (μ.colLen 0 - 2) 0 (by omega)) <
      cpt μ col (cell (μ.colLen 0 - 2 + 1) 0 (by omega))
    rwa [cell_ext_row (r₁ := μ.colLen 0 - 2 + 1) (r₂ := μ.colLen 0 - 1) (by omega) (by omega)]

private theorem trickyLeftCase1a (μ : YoungDiagram) (a₂ : ℕ) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (hlt : a₂ < μ.colLen 0) (hc1 : μ.colLen 1 = 2) :
    ValidTrickyLeftCol μ a₂ (fun u ↦ trickyLeftColorFn μ a₂ u.1.1 u.1.2) := by
  classical
  have hc0_4 : 4 ≤ μ.colLen 0 := by omega
  have h12_le : μ.colLen 2 ≤ μ.colLen 1 := μ.colLen_anti 1 2 (by omega)
  set nB₀ := μ.colLen 0 - (a₂ - 1); set nR₀ := a₂ - 1
  set tCol := trickyLeftTermColor μ nB₀ nR₀ .blue
  let f := trickyLeftColorFn μ a₂; let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have hcol_0 : ∀ r < μ.colLen 0, f r 0 = spiralColor nB₀ nR₀ .blue r := fun r _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_t hlt, ite_t hc1, ite_t rfl]
  have hcol_1_0 : col (cell 0 1 (by omega)) = tCol := by
    dsimp only [col, f, trickyLeftColorFn, tCol, nB₀, nR₀]
    rw [ite_f (by omega), ite_t hlt, ite_t hc1, ite_f (by omega), ite_t rfl]
  have hcol_1_1 : col (cell 1 1 (by omega)) = tCol.opp := by
    dsimp only [col, f, trickyLeftColorFn, tCol, nB₀, nR₀]
    rw [ite_f (by omega), ite_t hlt, ite_t hc1, ite_f (by omega), ite_f (by omega), ite_t rfl]
  have hcol_tail : ∀ j ≥ 2, ∀ r < μ.colLen j, f r j = .blue := fun j hj _ _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_t hj]
  have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
  let rR := if tCol = .red then 0 else 1; let rB := if tCol = .blue then 0 else 1
  have hRB_sum : rR + rB = 1 := (by decide : ∀ x : BoxColor,
    (if x = .red then 0 else 1) + (if x = .blue then 0 else 1) = 1) tCol
  have hcol_rR : col (cell rR 1 (by omega)) = .red := by
    dsimp only [rR]; split_ifs with h
    · rw [hcol_1_0, h]
    · rw [hcol_1_1, (by decide : ∀ x : BoxColor, x ≠ .red → x = .blue) tCol h, BoxColor.opp_blue]
  have hcol_rB : col (cell rB 1 (by omega)) = .blue := by
    dsimp only [rB]; split_ifs with h
    · rw [hcol_1_0, h]
    · rw [hcol_1_1, (by decide : ∀ x : BoxColor, x ≠ .blue → x = .red) tCol h, BoxColor.opp_red]
  have hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ [] :=
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := rR) (j := 1) (by omega) hcol_rR⟩
  have hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ [] :=
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (hcol_tail 2 le_rfl 0 h02)⟩
  have hF := spiral_col0_facts (col := col) (nB₀ := nB₀) (nR₀ := nR₀) hc0_4 (by omega)
    (by omega) (by omega) hcol_0 hB_gt hR_gt
  have hB0 := col0_term_eq_base (col := col) (nB₀ := nB₀) (nR₀ := nR₀) hc0_4 hrow₀ hrow₁
    (by omega) (by omega) (by omega) hcol_0 hB_gt hR_gt
  have hM := trickyLeft_top_match (col := col) (nB₀ := nB₀) (nR₀ := nR₀) hc0_4 (by omega)
    hrow₀ hrow₁ (by omega) (by omega) (by omega) hcol_0 hB_gt hR_gt hB0.2.symm hcol_1_0 hcol_1_1
  have hT := tail_mono_and_col2_top hrow₀ hcol_tail (hF.slashed .blue).1
  have h1_card : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = 1 := by
    rw [hc1, show (Finset.range 2).filter (fun r ↦ f r 1 = .red) = {rR} from Finset.ext fun r ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hr, hfr⟩ ↦ by_contra fun hne ↦
          BoxColor.noConfusion ((hfr.symm.trans (congrArg col (cell_ext (r₁ := r) (r₂ := rB)
            (h₁ := by omega) (h₂ := by omega) (by omega) rfl))).trans hcol_rB),
        fun h ↦ h ▸ ⟨by omega, hcol_rR⟩⟩, Finset.card_singleton]
  have hR1_eq : cCol μ col .red 1 = [cell rR 1 (by omega)] :=
    colorColCells_eq_singleton (by omega) hcol_rR fun r' hr' hc' ↦ by_contra fun hne ↦
      BoxColor.noConfusion (hc'.symm.trans (by rw [cell_mk_self,
        cell_ext_row (r₁ := r') (r₂ := rB) (by omega) (by omega), hcol_rB]))
  have hB1_eq : cCol μ col .blue 1 = [cell rB 1 (by omega)] :=
    colorColCells_eq_singleton (by omega) hcol_rB fun r' hr' hc' ↦ by_contra fun hne ↦
      BoxColor.noConfusion (hc'.symm.trans (by rw [cell_mk_self,
        cell_ext_row (r₁ := r') (r₂ := rR) (by omega) (by omega), hcol_rR]))
  have hR_last0 : predCell μ col (cell (μ.colLen 0 - 2) 0 (by omega)) = cell rR 1 (by omega) := by
    have hl : (cCol μ col .red 0).getLast (hF.slashed .red).1 =
        cell (μ.colLen 0 - 2) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) (hF.cm2_eq.trans BoxColor.opp_blue)
        (fun r' hr' _ ↦ by obtain rfl : r' = μ.colLen 0 - 1 := (by omega); rw [hF.cm1_eq]; decide)
        (hF.slashed .red).1
    have hred := red_pred_last0_eq (hF.slashed .red).2 (by rw [hR1_eq]; simp) fun k hk ↦
      colorColCells_eq_nil_iff.mpr fun r hr ↦ by
        rw [show col _ = f r k from rfl, hcol_tail k hk r hr]; decide
    rw [hl] at hred
    simp only [hR1_eq, List.length_singleton, Nat.reduceDiv, List.getElem_cons_zero] at hred
    exact hred
  have hB_last0_snd : 2 ≤ (predCell μ col (cell (μ.colLen 0 - 1) 0 (by omega))).1.2 := by
    have hl : (cCol μ col .blue 0).getLast (hF.slashed .blue).1 =
        cell (μ.colLen 0 - 1) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) hF.cm1_eq (fun _ _ _ ↦ by omega)
        (hF.slashed .blue).1
    have hnosl1 : ¬ IsSlashedCol μ (colorFiber μ col .blue) 1 := fun hsl ↦ by
      obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
      dsimp only [cCol] at hB1_eq; rw [hB1_eq] at h2; simp at h2
    have hge := snd_ge2_of_slashed0_not_slashed1 (hF.slashed .blue).2 hnosl1
      (colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (hcol_tail 2 le_rfl 0 h02))
    rw [predCell_eq_of_color hF.cm1_eq, ← hl]; exact hge
  refine ⟨(trickyLeft_red_card f (by omega) (by omega) hcol_0 h1_card hcol_tail).trans (by omega),
    row_strict_of_adj fun i j hi ↦ ?_, col_strict_of_adj fun i j hi ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · have hi1 : i < 2 := hc1 ▸ YoungDiagram.mem_iff_lt_colLen.mp hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rw [cell_mk_self, cell_mk_self]
      · exact hM.2.2.2.1
      · exact hM.2.2.2.2
    · have hi2 : i < μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp hi
      have hic1 : i < 2 := hi2.trans_le (hc1 ▸ h12_le)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rw [cell_mk_self, cell_mk_self]
      · refine cpt_lt_of_snd_lt ?_
        rw [hM.1, hT.2.2.2 (by rw [hB1_eq]; simp)]; omega
      · refine cpt_lt_of_snd_lt ?_
        rw [hM.2.1]; exact lt_of_lt_of_le Nat.zero_lt_two (hT.2.2.1 Nat.one_pos hi2)
    · exact hT.2.1 j hj2 hi
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · exact col0_strict_of_facts hF (YoungDiagram.mem_iff_lt_colLen.mp hi)
        (by rw [hF.pred_lt2_snd (μ.colLen 0 - 3) (by omega), hR_last0]; exact Nat.zero_lt_one)
        (cpt_lt_of_snd_lt (by rw [hR_last0]; exact lt_of_lt_of_le Nat.one_lt_two hB_last0_snd))
    · have hi2 : i + 1 < 2 := hc1 ▸ YoungDiagram.mem_iff_lt_colLen.mp hi
      obtain rfl : i = 0 := by omega
      rw [cell_mk_self, cell_mk_self]; exact hM.2.2.1
    · exact hT.1 j hj2 hi

private theorem trickyLeftRedOutBuilder (μ : YoungDiagram) (a₂ : ℕ)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (h4 : 4 ≤ μ.colLen 0) (hc1 : 3 ≤ μ.colLen 1)
    (f : ℕ → ℕ → BoxColor) {nB₀ nR₀ k₁ badR lastR : ℕ} {tCol : BoxColor}
    (hn : nB₀ + nR₀ = μ.colLen 0) (hB : 2 ≤ nB₀) (hR : 2 ≤ nR₀) (hsum : nR₀ + k₁ = a₂)
    (hbad2 : 2 ≤ badR)
    (ht : tCol = trickyLeftTermColor μ nB₀ nR₀ .red)
    (hf0 : ∀ r < μ.colLen 0, f r 0 = spiralColor nB₀ nR₀ .red r)
    (hf1 : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = k₁)
    (hf2 : ∀ j ≥ 2, ∀ r < μ.colLen j, f r j = .blue)
    (h01 : f 0 1 = tCol) (h11 : f 1 1 = tCol.opp)
    (hbotB : f (μ.colLen 1 - 1) 1 = .blue)
    (hblue_lt : ∀ r, 2 ≤ r → r < μ.colLen 1 - 1 → r ≠ badR → f r 1 = .blue)
    (hrR : ∃ r < 2, f r 1 = .red) (hlastR_lt : lastR < μ.colLen 1 - 1)
    (hp_lastR : predCell μ (fun u ↦ f u.1.1 u.1.2) (cell (μ.colLen 0 - 1) 0 (by omega)) =
      cell lastR 1 (by omega))
    (hcol1_extra : ∀ ⦃i : ℕ⦄ (hi : i + 1 < μ.colLen 1), 2 ≤ i + 1 → (i = badR ∨ i + 1 = badR) →
      cpt μ (fun u ↦ f u.1.1 u.1.2) (cell i 1 (by omega)) <
        cpt μ (fun u ↦ f u.1.1 u.1.2) (cell (i + 1) 1 hi))
    (hrow01_extra : ∀ ⦃i : ℕ⦄ (hi1 : i < μ.colLen 1) (hi0 : i < μ.colLen 0), i = badR →
      cpt μ (fun u ↦ f u.1.1 u.1.2) (cell i 0 hi0) <
        cpt μ (fun u ↦ f u.1.1 u.1.2) (cell i 1 hi1))
    (hrow12_extra : ∀ ⦃i : ℕ⦄ (hi2 : i < μ.colLen 2) (hi1 : i < μ.colLen 1), i = badR →
      cpt μ (fun u ↦ f u.1.1 u.1.2) (cell i 1 hi1) <
        cpt μ (fun u ↦ f u.1.1 u.1.2) (cell i 2 hi2)) :
    ValidTrickyLeftCol μ a₂ (fun u ↦ f u.1.1 u.1.2) := by
  classical
  have h01_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have h12_le : μ.colLen 2 ≤ μ.colLen 1 := μ.colLen_anti 1 2 (by omega)
  let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
  have hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ [] := by
    obtain ⟨rR, hrR2, hfrR⟩ := hrR
    exact ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := rR) (j := 1) (by omega) hfrR⟩
  have hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ [] :=
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (hf2 2 le_rfl 0 h02)⟩
  have hF := spiral_col0_facts (col := col) (nB₀ := nB₀) (nR₀ := nR₀) h4 hn hB hR hf0 hB_gt hR_gt
  have hB0 := col0_term_eq_base (col := col) (nB₀ := nB₀) (nR₀ := nR₀) h4 hrow₀ hrow₁ hn hB hR
    hf0 hB_gt hR_gt
  have hM := trickyLeft_top_match (col := col) (nB₀ := nB₀) (nR₀ := nR₀) h4 (by omega) hrow₀ hrow₁
    hn hB hR hf0 hB_gt hR_gt (ht.trans hB0.2.symm) h01 h11
  have hT := tail_mono_and_col2_top hrow₀ hf2 (hF.slashed .blue).1
  have hC1 := col1_blue_ge2_helper (col := col) (badR := badR) hc1 hrow₀ h01 h11 hbotB
    hblue_lt (hf2 2 le_rfl 0 h02)
  have hB_last0 : predCell μ col (cell (μ.colLen 0 - 2) 0 (by omega)) =
      cell (μ.colLen 1 - 1) 1 (by omega) := by
    have hl : (cCol μ col .blue 0).getLast (hF.slashed .blue).1 =
        cell (μ.colLen 0 - 2) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) (hF.cm2_eq.trans BoxColor.opp_red)
        (fun r' hr' _ ↦ by obtain rfl : r' = μ.colLen 0 - 1 := (by omega); rw [hF.cm1_eq]; decide)
        (hF.slashed .blue).1
    have hinv := (colorCellCycle_inv_slashed (hF.slashed .blue).2).1 Nat.zero_lt_one hC1.1.2.2
      (fun _ _ _ ↦ by omega)
    rw [predCell_eq_of_color (hF.cm2_eq.trans BoxColor.opp_red), ← hl, hinv, hC1.1.2.1]
  refine ⟨(trickyLeft_red_card f (by omega) hn hf0 hf1 hf2).trans hsum,
    row_strict_of_adj fun i j hi ↦ ?_, col_strict_of_adj fun i j hi ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · have hi1 : i < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hi
      have hi0 : i < μ.colLen 0 := hi1.trans_le h01_le
      change cpt μ col (cell i 0 hi0) < cpt μ col (cell i 1 hi1)
      by_cases hbad : i = badR
      · exact hrow01_extra hi1 hi0 hbad
      · rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < μ.colLen 0 - 2) ∨
            i = μ.colLen 0 - 2 ∨ i = μ.colLen 0 - 1) with rfl | rfl | ⟨hi2, hilt⟩ | rfl | rfl
        · exact hM.2.2.2.1
        · exact hM.2.2.2.2
        · refine cpt_lt_of_snd_lt ?_
          have h0' := hF.pred_lt2_snd i hilt
          rcases (by omega : i < μ.colLen 1 - 1 ∨ i = μ.colLen 1 - 1) with hlt1 | rfl
          · rw [(hC1.2.2.1 i hi2 hlt1 hbad).2.1]; omega
          · rw [cell_ext_row (r₁ := μ.colLen 1 - 1) (r₂ := μ.colLen 1 - 1) rfl (by omega)]
            have h2' := hC1.2.1; omega
        · rcases (by omega : μ.colLen 0 - 2 < μ.colLen 1 - 1 ∨
              μ.colLen 0 - 2 = μ.colLen 1 - 1) with hlt1 | hbot1
          · have h1 := hC1.2.2.1 (μ.colLen 0 - 2) (by omega) hlt1 hbad
            exact cpt_lt_of_same_col (by rw [hB_last0, h1.2.1]) (by rw [hB_last0]; exact h1.2.2)
          · refine cpt_lt_of_snd_lt ?_
            rw [hB_last0, cell_ext_row hbot1 (by omega)]
            exact lt_of_lt_of_le Nat.one_lt_two hC1.2.1
        · have hbot1 : μ.colLen 0 - 1 = μ.colLen 1 - 1 := by omega
          refine cpt_lt_of_snd_lt ?_
          rw [hp_lastR, cell_ext_row hbot1 (by omega)]
          exact lt_of_lt_of_le Nat.one_lt_two hC1.2.1
    · have hi2 : i < μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp hi
      have hic1 : i < μ.colLen 1 := hi2.trans_le h12_le
      change cpt μ col (cell i 1 hic1) < cpt μ col (cell i 2 hi2)
      by_cases hbad : i = badR
      · exact hrow12_extra hi2 hic1 hbad
      · rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < μ.colLen 1 - 1) ∨
            i = μ.colLen 1 - 1) with rfl | rfl | ⟨hi2', hlt1⟩ | rfl
        · refine cpt_lt_of_snd_lt (by rw [hM.1, hT.2.2.2 hC1.1.1]; exact Nat.zero_lt_one)
        · refine cpt_lt_of_snd_lt ?_
          rw [hM.2.1]; exact lt_of_lt_of_le Nat.zero_lt_two (hT.2.2.1 Nat.one_pos hi2)
        · refine cpt_lt_of_snd_lt ?_
          rw [(hC1.2.2.1 i hi2' hlt1 hbad).2.1]
          exact lt_of_lt_of_le Nat.one_lt_two (hT.2.2.1 (by omega) hi2)
        · clear hi
          exact bot_adj_mono_lt (j := 1) hic1 hi2 (by omega)
            (show (μ.colLen 1 - 1) + 1 = μ.colLen 2 from by omega)
            (hf2 2 le_rfl) hbotB hC1.1.2.1 (Or.inl hC1.1.2.2)
    · exact hT.2.1 j hj2 hi
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · exact col0_strict_of_facts hF (YoungDiagram.mem_iff_lt_colLen.mp hi)
        (by rw [hF.pred_lt2_snd (μ.colLen 0 - 3) (by omega), hB_last0]; exact Nat.zero_lt_one)
        (cpt_lt_of_same_col (by rw [hB_last0, hp_lastR])
          (by rw [hB_last0, hp_lastR]; dsimp only [cell]; omega))
    · have hi2 : i + 1 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hi
      change cpt μ col (cell i 1 (by omega)) < cpt μ col (cell (i + 1) 1 hi2)
      by_cases hbad : i = badR ∨ i + 1 = badR
      · exact hcol1_extra hi2 (by omega) hbad
      · rcases (by omega : i = 0 ∨ (i = 1 ∧ 3 = μ.colLen 1) ∨ (i = 1 ∧ 4 ≤ μ.colLen 1) ∨
            (2 ≤ i ∧ i + 2 < μ.colLen 1) ∨ (2 ≤ i ∧ i + 2 = μ.colLen 1)) with
            rfl | ⟨rfl, h3⟩ | ⟨rfl, h4'⟩ | ⟨hi2', hlt1⟩ | ⟨hi2', hbot⟩
        · exact hM.2.2.1
        · refine cpt_lt_of_snd_lt ?_
          rw [hM.2.1, cell_ext_row (r₁ := 1 + 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega)]
          exact lt_of_lt_of_le Nat.zero_lt_two hC1.2.1
        · refine cpt_lt_of_snd_lt ?_
          rw [hM.2.1, (hC1.2.2.1 2 le_rfl (by omega) (by omega)).2.1]; exact Nat.zero_lt_one
        · exact hC1.2.2.2 i (i + 1) hi2' (Nat.lt_succ_self i) (by omega) (by omega) (by omega)
        · refine cpt_lt_of_snd_lt ?_
          rw [(hC1.2.2.1 i hi2' (by omega) (by omega)).2.1,
            cell_ext_row (r₁ := i + 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega)]
          exact lt_of_lt_of_le Nat.one_lt_two hC1.2.1
    · exact hT.1 j hj2 hi

private theorem trickyLeftCase1b (μ : YoungDiagram) (a₂ : ℕ) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (hlt : a₂ < μ.colLen 0) (hc1 : 3 ≤ μ.colLen 1) :
    ValidTrickyLeftCol μ a₂ (fun u ↦ trickyLeftColorFn μ a₂ u.1.1 u.1.2) := by
  classical
  have hc0_4 : 4 ≤ μ.colLen 0 := by omega
  set nB₀ := μ.colLen 0 - (a₂ - 1); set nR₀ := a₂ - 1
  set tCol := trickyLeftTermColor μ nB₀ nR₀ .red
  let f := trickyLeftColorFn μ a₂; let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have hne2 : μ.colLen 1 ≠ 2 := by omega
  have h0 : ∀ r < μ.colLen 0, f r 0 = spiralColor nB₀ nR₀ .red r := fun r _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_t hlt, ite_f hne2, ite_t rfl]
  have h01 : f 0 1 = tCol := by
    dsimp only [f, trickyLeftColorFn, tCol, nB₀, nR₀]
    rw [ite_f (by omega), ite_t hlt, ite_f hne2, ite_f (by omega), ite_t rfl]
  have h11 : f 1 1 = tCol.opp := by
    dsimp only [f, trickyLeftColorFn, tCol, nB₀, nR₀]
    rw [ite_f (by omega), ite_t hlt, ite_f hne2, ite_f (by omega), ite_f (by omega), ite_t rfl]
  have hge2 : ∀ r, 2 ≤ r → r < μ.colLen 1 → f r 1 = .blue := fun r hr2 _ ↦ by
    dsimp only [f, trickyLeftColorFn]
    rw [ite_f (by omega), ite_t hlt, ite_f hne2, ite_f (by omega), ite_f (by omega),
      ite_f (by omega)]
  have h2 : ∀ j ≥ 2, ∀ r < μ.colLen j, f r j = .blue := fun j hj _ _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_t hj]
  let rR := if tCol = .red then 0 else 1
  have hrR2 : rR < 2 := by dsimp only [rR]; split_ifs <;> omega
  have hfrR : f rR 1 = .red := by
    dsimp only [rR]; split_ifs with h
    · rw [h01, h]
    · rw [h11, (by decide : ∀ x : BoxColor, x ≠ .red → x = .blue) tCol h, BoxColor.opp_blue]
  have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
  have hF := spiral_col0_facts (col := col) (nB₀ := nB₀) (nR₀ := nR₀) hc0_4 (by omega)
    (by omega) (by omega) h0
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (h2 2 le_rfl 0 h02)⟩
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := rR) (j := 1) (by omega) hfrR⟩
  have hr_eq : ∀ r < 2, f r 1 = .red → r = rR := fun r hr2 hfr ↦ by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only [rR]; rw [ite_t (h01.symm.trans hfr)]
    · have htc : tCol ≠ .red := fun h ↦
        BoxColor.noConfusion (hfr.symm.trans (by rw [h11, h, BoxColor.opp_red]))
      dsimp only [rR]; rw [ite_f htc]
  have h1_card : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = 1 := by
    rw [show (Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red) = {rR} from
      Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun ⟨hr, hfr⟩ ↦ by_contra fun hne ↦ by
            rcases (by omega : r < 2 ∨ 2 ≤ r) with hr2 | hr2
            · exact hne (hr_eq r hr2 hfr)
            · rw [hge2 r hr2 hr] at hfr; exact BoxColor.noConfusion hfr,
          fun h ↦ h ▸ ⟨by omega, hfrR⟩⟩, Finset.card_singleton]
  have hR1_eq : cCol μ col .red 1 = [cell rR 1 (by omega)] :=
    colorColCells_eq_singleton (by omega) hfrR fun r' hr' hc' ↦ by_contra fun hne ↦ by
      rcases (by omega : r' < 2 ∨ 2 ≤ r') with hr2 | hr2
      · exact hne (hr_eq r' hr2 hc')
      · rw [show col (cell r' 1 hr') = f r' 1 from rfl, hge2 r' hr2 hr'] at hc'
        exact BoxColor.noConfusion hc'
  have hp_lastR : predCell μ col (cell (μ.colLen 0 - 1) 0 (by omega)) = cell rR 1 (by omega) := by
    have hl : (cCol μ col .red 0).getLast (hF.slashed .red).1 =
        cell (μ.colLen 0 - 1) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) hF.cm1_eq (fun _ _ _ ↦ by omega) (hF.slashed .red).1
    have hred := red_pred_last0_eq (hF.slashed .red).2 (by rw [hR1_eq]; simp) fun k hk ↦
      colorColCells_eq_nil_iff.mpr fun r hr ↦
        (by rw [show col _ = f r k from rfl, h2 k hk r hr]; decide)
    rw [hl] at hred
    simp only [hR1_eq, List.length_singleton, Nat.reduceDiv, List.getElem_cons_zero] at hred
    exact hred
  exact trickyLeftRedOutBuilder μ a₂ hrow₀ hrow₁ hc0_4 hc1 f (badR := μ.colLen 1) (lastR := rR)
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl h0 h1_card h2 h01 h11
    (hge2 (μ.colLen 1 - 1) (by omega) (by omega)) (fun r hr2 hr _ ↦ hge2 r hr2 (by omega))
    ⟨rR, hrR2, hfrR⟩ (by omega) hp_lastR (fun i hi _ hbad ↦ absurd hbad (by omega))
    (fun i _ _ hbad ↦ absurd hbad (by omega)) (fun i _ _ hbad ↦ absurd hbad (by omega))

private theorem trickyLeftCase2a (μ : YoungDiagram) (a₂ : ℕ) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (heq : μ.colLen 0 = a₂) (hne33 : ¬ (a₂ = 3 ∧ μ.colLen 0 = 3))
    (hc1 : μ.colLen 1 ≤ 3) :
    ValidTrickyLeftCol μ a₂ (fun u ↦ trickyLeftColorFn μ a₂ u.1.1 u.1.2) := by
  classical
  have hc1_2 : 2 ≤ μ.colLen 1 := two_le_colLen_of_lt_rowLen_one (by omega)
  have hc0_4 : 4 ≤ μ.colLen 0 := by omega
  have h12_le : μ.colLen 2 ≤ μ.colLen 1 := μ.colLen_anti 1 2 (by omega)
  let f := trickyLeftColorFn μ a₂; let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have hcol_0 : ∀ r < μ.colLen 0, f r 0 = spiralColor 2 (μ.colLen 0 - 2) .blue r := fun r _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_f (by omega), ite_t hc1, ite_t rfl]
  have hcol_1 : ∀ (r : ℕ) (hr : r < μ.colLen 1), col (cell r 1 (by omega)) =
      if r = 0 ∨ r = μ.colLen 1 - 1 then .red else .blue := fun r hr ↦ by
    dsimp only [col, f, trickyLeftColorFn]
    rw [ite_f (by omega), ite_f (by omega), ite_t hc1, ite_f (by omega), ite_t hc1]
  have hcol_tail : ∀ j ≥ 2, ∀ r < μ.colLen j, f r j = .blue := fun j hj _ _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_t hj]
  have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
  have hcol_1_0 : col (cell 0 1 (by omega)) = .red := by rw [hcol_1 0 (by omega)]; simp
  have hcol_1_bot : col (cell (μ.colLen 1 - 1) 1 (by omega)) = .red := by
    rw [hcol_1 (μ.colLen 1 - 1) (by omega)]; simp
  have hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ [] :=
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := 0) (j := 1) (by omega) hcol_1_0⟩
  have hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ [] :=
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (hcol_tail 2 le_rfl 0 h02)⟩
  have hF := spiral_col0_facts (col := col) (nB₀ := 2) (nR₀ := μ.colLen 0 - 2) hc0_4 (by omega)
    le_rfl (by omega) hcol_0 hB_gt hR_gt
  have hB0 := col0_term_eq_base (col := col) (nB₀ := 2) (nR₀ := μ.colLen 0 - 2) hc0_4 hrow₀ hrow₁
    (by omega) le_rfl (by omega) hcol_0 hB_gt hR_gt
  have hT := tail_mono_and_col2_top hrow₀ hcol_tail (hF.slashed .blue).1
  have hB0_eq : cCol μ col .blue 0 = [cell 0 0 (by omega), cell (μ.colLen 0 - 1) 0 (by omega)] := by
    have hmid : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hr : r < μ.colLen 0 - 1),
        col (cell r 0 (by omega)) = .red := fun r hr1 hr ↦ by
      rw [show col (cell r 0 (by omega)) = f r 0 from rfl, hcol_0 r (by omega),
        spiralColor_step (by simp) (by simp; omega), ite_f (by omega)]
      simp only [BoxColor.choose_blue, BoxColor.opp_blue]
      refine spiralColor_zero_inside (by simp; omega) (by simp) (r - 1)
    exact cCol_eq_pair (by omega) (by omega) (by omega) hF.c0_eq hF.cm1_eq fun r hr hc ↦ by
      by_contra hne
      rw [cell_ext_row (r₁ := r) (r₂ := r) rfl (by omega), hmid r (by omega) (by omega)] at hc
      exact BoxColor.noConfusion hc
  have huB : colTerminalCell μ col .blue 0 = some (cell 0 0 (by omega)) := by
    have hU : cUnsl μ col .blue 0 = [cell 0 0 (by omega)] := by
      dsimp only [cUnsl, cCol] at hB0_eq ⊢
      rw [colorUnslashedCells_def, ite_t (hF.slashed .blue).2, hB0_eq]; rfl
    rw [colTerminalCell_def]; dsimp only [cUnsl] at hU; rw [hU]
    simp only [List.length_singleton, Nat.reduceDiv, List.getElem?_cons_zero]
  have h1_card : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = 2 := by
    rw [show (Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red) = {0, μ.colLen 1 - 1} from
      Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hr, hfr⟩ ↦ by
            have h1 := hcol_1 r hr; dsimp only [col] at h1; rw [hfr] at h1
            split_ifs at h1 with h01; exact h01,
          by rintro (rfl | rfl); exacts [⟨by omega, hcol_1_0⟩, ⟨by omega, hcol_1_bot⟩]⟩,
      Finset.card_pair (by omega)]
  have hR1_eq : cCol μ col .red 1 = [cell 0 1 (by omega), cell (μ.colLen 1 - 1) 1 (by omega)] :=
    cCol_eq_pair (by omega) (by omega) (by omega) hcol_1_0 hcol_1_bot fun r hr hc ↦ by
      rw [hcol_1 r hr] at hc; split_ifs at hc with h01; exact h01
  have hp_1_0 : (predCell μ col (cell 0 1 (by omega))).1.2 = 0 ∧
      0 < (predCell μ col (cell 0 1 (by omega))).1.1 ∧
      (predCell μ col (cell 0 1 (by omega))).1.1 < μ.colLen 0 - 2 := by
    obtain ⟨uR, huR⟩ := Option.isSome_iff_exists.mp (hB0.1 .red).2
    obtain ⟨hjR, hrR⟩ := hF.term_bounds .red uR huR
    have hpt := (pred_top_of_prev Nat.zero_lt_one (by omega) hcol_1_0 (hF.slashed .red).1
      (fun _ _ _ ↦ by omega)).2
    rw [huR, Option.some.injEq] at hpt
    have hp : predCell μ col (cell 0 1 (by omega)) = uR :=
      (predCell_eq_of_color hcol_1_0).trans hpt.symm
    have hpos : 0 < uR.1.1 := by
      by_contra h0; obtain ⟨hcR, _⟩ := colTerminalCell_mem_and_snd huR
      have hce : uR = cell 0 0 (by omega) := Subtype.ext (Prod.ext (by omega : uR.1.1 = 0) hjR)
      rw [hce, hF.c0_eq] at hcR; exact BoxColor.noConfusion hcR
    rw [hp]; exact ⟨hjR, hpos, hrR⟩
  have hp_1_bot : predCell μ col (cell (μ.colLen 1 - 1) 1 (by omega)) = cell 0 1 (by omega) :=
    col1_red_pair_pred (by omega) (by omega) (by omega) hR1_eq hcol_1_bot
      fun k hk r hr ↦ by rw [show col _ = f r k from rfl, hcol_tail k hk r hr]; decide
  have hR_last0 : predCell μ col (cell (μ.colLen 0 - 2) 0 (by omega)) =
      cell (μ.colLen 1 - 1) 1 (by omega) := by
    have hl : (cCol μ col .red 0).getLast (hF.slashed .red).1 =
        cell (μ.colLen 0 - 2) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) (hF.cm2_eq.trans BoxColor.opp_blue)
        (fun r' hr' _ ↦ by
          obtain rfl : r' = μ.colLen 0 - 1 := by omega
          rw [hF.cm1_eq]; decide)
        (hF.slashed .red).1
    have hred := red_pred_last0_eq (hF.slashed .red).2 (by rw [hR1_eq]; simp) fun k hk ↦
      colorColCells_eq_nil_iff.mpr fun r hr ↦ by
        rw [show col _ = f r k from rfl, hcol_tail k hk r hr]; decide
    rw [hl] at hred
    simp only [hR1_eq, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv,
      List.getElem_cons_succ, List.getElem_cons_zero] at hred
    exact hred
  have hB1_cases : (μ.colLen 1 = 2 ∧ cCol μ col .blue 1 = []) ∨
      (μ.colLen 1 = 3 ∧ cCol μ col .blue 1 = [cell 1 1 (by omega)]) := by
    rcases (by omega : μ.colLen 1 = 2 ∨ μ.colLen 1 = 3) with hc1_val | hc1_val
    · refine Or.inl ⟨hc1_val, colorColCells_eq_nil_iff.mpr fun r hr ↦ ?_⟩
      rw [hcol_1 r hr, ite_t (by omega)]; decide
    · refine Or.inr ⟨hc1_val, colorColCells_eq_singleton (by omega)
        (by rw [hcol_1 1 (by omega)]; simp [hc1_val]) fun r' hr' hc' ↦ by_contra fun hne ↦ by
          rw [hcol_1 r' hr', ite_t (by omega)] at hc'; exact BoxColor.noConfusion hc'⟩
  have hB_last0_snd : 2 ≤ (predCell μ col (cell (μ.colLen 0 - 1) 0 (by omega))).1.2 := by
    have hl : (cCol μ col .blue 0).getLast (hF.slashed .blue).1 =
        cell (μ.colLen 0 - 1) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) hF.cm1_eq (fun _ _ _ ↦ by omega)
        (hF.slashed .blue).1
    have hnosl1 : ¬ IsSlashedCol μ (colorFiber μ col .blue) 1 := fun hsl ↦ by
      obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
      dsimp only [cCol] at hB1_cases
      rcases hB1_cases with ⟨_, hnil⟩ | ⟨_, hsing⟩
      · rw [hnil] at h2; simp at h2
      · rw [hsing] at h2; simp at h2
    have hge := snd_ge2_of_slashed0_not_slashed1 (hF.slashed .blue).2 hnosl1
      (colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (hcol_tail 2 le_rfl 0 h02))
    rw [predCell_eq_of_color hF.cm1_eq, ← hl]; exact hge
  have hp_1_1_c3 : μ.colLen 1 = 3 →
      predCell μ col (cell 1 1 (by omega)) = cell 0 0 (by omega) := fun hv ↦ by
    have hcb : col (cell 1 1 (by omega)) = .blue := by rw [hcol_1 1 (by omega)]; simp [hv]
    have hne1 : cCol μ col .blue 1 ≠ [] := by
      rcases hB1_cases with ⟨h2, _⟩ | ⟨_, hs⟩
      · omega
      · rw [hs]; simp
    have htop : (cCol μ col .blue 1)[0]'(List.length_pos_iff.mpr hne1) = cell 1 1 (by omega) :=
      getElem_zero_colorColCells_of_first (by omega) hcb (fun r' hr' ↦ by
        obtain rfl : r' = 0 := by omega
        rw [hcol_1_0]; decide) hne1
    have hinv := colorCellCycle_inv_top_of_prev_terminal Nat.zero_lt_one (hF.slashed .blue).1 hne1
      (fun _ _ _ ↦ by omega) huB
    rw [htop] at hinv; exact (predCell_eq_of_color hcb).trans hinv
  refine ⟨(trickyLeft_red_card f (by omega) (by omega) hcol_0 h1_card hcol_tail).trans (by omega),
    row_strict_of_adj fun i j hi ↦ ?_, col_strict_of_adj fun i j hi ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · have hi1 : i < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hi
      change cpt μ col (cell i 0 (by omega)) < cpt μ col (cell i 1 hi1)
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact cpt_lt_of_same_col (by rw [hF.pred0, hp_1_0.1])
          (by rw [hF.pred0]; dsimp only [cell]; exact lt_trans hp_1_0.2.2 (by omega))
      · rcases hB1_cases with ⟨hc1_val, _⟩ | ⟨hc1_val, _⟩
        · refine cpt_lt_of_snd_lt ?_
          rw [hF.pred1, cell_ext_row (r₁ := 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega),
            hp_1_bot]; exact Nat.zero_lt_one
        · exact cpt_lt_of_same_col (by rw [hF.pred1, hp_1_1_c3 hc1_val])
            (by rw [hF.pred1, hp_1_1_c3 hc1_val]; dsimp only [cell]; omega)
      · have hc1_val : μ.colLen 1 = 3 := by omega
        rcases (by omega : 4 = μ.colLen 0 ∨ 5 ≤ μ.colLen 0) with hc0_4eq | hc0_5
        · exact cpt_lt_of_same_col
            (by rw [cell_ext_row (j := 0) (r₁ := 2) (r₂ := μ.colLen 0 - 2) (by omega) (by omega),
                cell_ext_row (j := 1) (r₁ := 2) (r₂ := μ.colLen 1 - 1) (by omega) (by omega),
                hR_last0, hp_1_bot])
            (by rw [cell_ext_row (j := 0) (r₁ := 2) (r₂ := μ.colLen 0 - 2) (by omega) (by omega),
                cell_ext_row (j := 1) (r₁ := 2) (r₂ := μ.colLen 1 - 1) (by omega) (by omega),
                hR_last0, hp_1_bot]; dsimp only [cell]; omega)
        · refine cpt_lt_of_snd_lt ?_
          rw [hF.pred_lt2_snd 2 (by omega),
            cell_ext_row (r₁ := 2) (r₂ := μ.colLen 1 - 1) (by omega) (by omega), hp_1_bot]
          exact Nat.zero_lt_one
    · have hi2 : i < μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp hi
      have hic1 : i < μ.colLen 1 := hi2.trans_le h12_le
      change cpt μ col (cell i 1 hic1) < cpt μ col (cell i 2 hi2)
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rcases hB1_cases with ⟨_, hnil⟩ | ⟨_, hsing⟩
        · have hp02 : predCell μ col (cell 0 2 hi2) = cell 0 0 (by omega) := by
            have hne2 := colorColCells_ne_nil_of_cell (r := 0) (j := 2) hi2
              (show col (cell 0 2 hi2) = .blue from hcol_tail 2 le_rfl 0 hi2)
            have hinv := colorCellCycle_inv_top_of_prev_terminal (by omega : 0 < 2)
              (hF.slashed .blue).1 hne2 (fun k hk1 hk2 ↦ (show k = 1 by omega) ▸ hnil) huB
            rw [getElem_zero_colorColCells_of_first hi2 (hcol_tail 2 le_rfl 0 hi2)
              (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne2] at hinv
            exact (predCell_eq_of_color (hcol_tail 2 le_rfl 0 hi2)).trans hinv
          exact cpt_lt_of_same_col (by rw [hp_1_0.1, hp02]) (by rw [hp02]; exact hp_1_0.2.1)
        · refine cpt_lt_of_snd_lt ?_
          rw [hp_1_0.1, hT.2.2.2 (by rw [hsing]; simp)]; exact Nat.zero_lt_one
      · refine cpt_lt_of_snd_lt ?_
        have h12 := hT.2.2.1 Nat.one_pos hi2
        rcases hB1_cases with ⟨hc1_val, _⟩ | ⟨hc1_val, _⟩
        · rw [cell_ext_row (r₁ := 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega), hp_1_bot]
          exact lt_of_lt_of_le Nat.one_lt_two h12
        · rw [hp_1_1_c3 hc1_val]; exact lt_of_lt_of_le Nat.zero_lt_two h12
      · have hc1_val : μ.colLen 1 = 3 := by omega
        refine cpt_lt_of_snd_lt ?_
        rw [cell_ext_row (r₁ := 2) (r₂ := μ.colLen 1 - 1) (by omega) (by omega), hp_1_bot]
        exact lt_of_lt_of_le Nat.one_lt_two (hT.2.2.1 (by omega) hi2)
    · exact hT.2.1 j hj2 hi
  · rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · exact col0_strict_of_facts hF (YoungDiagram.mem_iff_lt_colLen.mp hi)
        (by rw [hF.pred_lt2_snd (μ.colLen 0 - 3) (by omega), hR_last0]; exact Nat.zero_lt_one)
        (cpt_lt_of_snd_lt (by rw [hR_last0]; exact lt_of_lt_of_le Nat.one_lt_two hB_last0_snd))
    · have hi2 : i + 1 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hi
      change cpt μ col (cell i 1 (by omega)) < cpt μ col (cell (i + 1) 1 hi2)
      rcases hB1_cases with ⟨hc1_val, _⟩ | ⟨hc1_val, _⟩
      · obtain rfl : i = 0 := by omega
        refine cpt_lt_of_snd_lt ?_
        rw [hp_1_0.1, cell_ext_row (r₁ := 0 + 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega),
          hp_1_bot]; exact Nat.zero_lt_one
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact cpt_lt_of_same_col (by rw [hp_1_0.1, hp_1_1_c3 hc1_val])
            (by rw [hp_1_1_c3 hc1_val]; exact hp_1_0.2.1)
        · refine cpt_lt_of_snd_lt ?_
          rw [hp_1_1_c3 hc1_val,
            cell_ext_row (r₁ := 1 + 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega), hp_1_bot]
          exact Nat.zero_lt_one
    · exact hT.1 j hj2 hi

private theorem col1_bot3_lt_bot2_2b {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {tCol : BoxColor} {rR : ℕ} (hc1 : 5 ≤ μ.colLen 1) (hrow₀ : 3 ≤ μ.rowLen 0)
    (hrow₁ : 2 ≤ μ.rowLen 1) (ht : tCol = trickyLeftTermColor μ 2 (μ.colLen 0 - 2) .red)
    (h01 : col (cell 0 1 (by omega)) = tCol) (h11 : col (cell 1 1 (by omega)) = tCol.opp)
    (hrR2 : rR < 2) (hcol_rR : col (cell rR 1 (by omega)) = .red)
    (hcol_red2 : col (cell (μ.colLen 1 - 2) 1 (by omega)) = .red)
    (hcol_bot3 : col (cell (μ.colLen 1 - 3) 1 (by omega)) = .blue)
    (hp_red2 : predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega)) = cell rR 1 (by omega))
    (hB1_ne : cCol μ col .blue 1 ≠ [])
    (hB1_last : (cCol μ col .blue 1).getLast hB1_ne = cell (μ.colLen 1 - 1) 1 (by omega))
    (hB1_sl : IsSlashedCol μ (colorFiber μ col .blue) 1) :
    cpt μ col (cell (μ.colLen 1 - 3) 1 (by omega)) <
      cpt μ col (cell (μ.colLen 1 - 2) 1 (by omega)) := by
  set c₁ := μ.colLen 1
  have hc0_5 : 5 ≤ μ.colLen 0 := by have := μ.colLen_anti 0 1 (Nat.zero_le 1); omega
  have htR : tCol = .red := ht.trans (trickyLeftTermColor_eq_red_of_five_le hc0_5 hrow₀ hrow₁)
  have h11B : col (cell 1 1 (by omega)) = .blue := by rw [h11, htR, BoxColor.opp_red]
  have hrR0 : rR = 0 := by
    by_contra hne
    rw [cell_ext_row (r₁ := rR) (r₂ := 1) (by omega) (by omega), h11B] at hcol_rR
    exact BoxColor.noConfusion hcol_rR
  have h01R : col (cell 0 1 (by omega)) = .red := by rw [h01, htR]
  set U := cUnsl μ col .blue 1
  have hUeq : U = (cCol μ col .blue 1).dropLast := by
    dsimp only [U, cUnsl]; rw [colorUnslashedCells_def, ite_t hB1_sl]
  have hCeq : cCol μ col .blue 1 = U ++ [cell (c₁ - 1) 1 (by omega)] := by
    rw [hUeq, ← hB1_last]; exact (List.dropLast_append_getLast hB1_ne).symm
  have hU1 : cell 1 1 (by omega) ∈ U := by
    have hmC : cell 1 1 (by omega) ∈ cCol μ col .blue 1 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr h11B, rfl⟩
    rw [hCeq, List.mem_append, List.mem_singleton] at hmC
    exact hmC.resolve_right (cell_ne_of_fst_ne (by omega))
  have hUbot : cell (c₁ - 3) 1 (by omega) ∈ U := by
    have hmC : cell (c₁ - 3) 1 (by omega) ∈ cCol μ col .blue 1 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcol_bot3, rfl⟩
    rw [hCeq, List.mem_append, List.mem_singleton] at hmC
    exact hmC.resolve_right (cell_ne_of_fst_ne (by omega))
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hUbot
  have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col .blue) 1
  change (cCol μ col .blue 1).Pairwise (fun a b ↦ a.1.1 < b.1.1) at hpw
  have hpwU : U.Pairwise (fun a b ↦ a.1.1 < b.1.1) :=
    hpw.sublist (by rw [hCeq]; exact List.sublist_append_left _ _)
  have hU2 : 2 ≤ U.length := by
    obtain ⟨k₁, _, hg₁⟩ := List.getElem_of_mem hU1
    have hne_row : 1 ≠ c₁ - 3 := by have : 5 ≤ c₁ := hc1; omega
    have hne : k₁ ≠ idx := fun h ↦
      cell_ne_of_fst_ne hne_row (hg₁.symm.trans (by subst h; exact hget))
    omega
  have hlast_idx : idx = U.length - 1 := by
    by_contra hne
    have hlt_fst := List.pairwise_iff_getElem.mp hpwU idx (U.length - 1) hidx (by omega) (by omega)
    have hmem_last : U[U.length - 1]'(by omega) ∈ cCol μ col .blue 1 := by
      rw [hCeq]; exact List.mem_append_left _ (List.getElem_mem (by omega))
    have hm_last := mem_colorColCells.mp hmem_last
    have hpw_cp := hpw; rw [hCeq, List.pairwise_append] at hpw_cp
    have hlt_last := hpw_cp.2.2 _ (List.getElem_mem (by omega : U.length - 1 < U.length)) _
      (List.mem_singleton.mpr rfl)
    have hne_c2 : (U[U.length - 1]'(by omega)).1.1 ≠ c₁ - 2 := fun heq ↦ by
      have hce : U[U.length - 1]'(by omega) = cell (c₁ - 2) 1 (by omega) :=
        Subtype.ext (Prod.ext heq hm_last.2)
      have hcb : col (U[U.length - 1]'(by omega)) = .blue := mem_colorFiber.mp hm_last.1
      rw [hce, hcol_red2] at hcb; exact BoxColor.noConfusion hcb
    rw [hget] at hlt_fst; dsimp [cell] at hlt_fst hlt_last; omega
  have hsp0 : spiralPredIndex (cUnsl μ col .blue 1).length idx = 0 := by
    change spiralPredIndex U.length idx =
      0; rw [hlast_idx, spiralPredIndex_apply]; split_ifs <;> omega
  have hp_bot3 : predCell μ col (cell (c₁ - 3) 1 (by omega)) = cell 1 1 (by omega) := by
    have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := colorFiber μ col .blue)
      (j := 1) (i := idx) (by omega) hidx
    rw [hget] at hinv; rw [predCell_eq_of_color hcol_bot3, hinv]
    have hget0 : ∀ (k : ℕ) (hk : k < U.length), k = 0 → U[k]'hk = U[0]'(by omega) :=
      fun k hk h ↦ by subst h; rfl
    have h0_eq : U[0]'(by omega) = (cCol μ col .blue 1)[0]'(List.length_pos_iff.mpr hB1_ne) := by
      simp only [hUeq, List.getElem_dropLast]
    rw [hget0 _ _ hsp0, h0_eq]
    exact getElem_zero_colorColCells_of_first (by omega) h11B
      (fun r' hr' ↦ by obtain rfl : r' = 0 := (by omega); rw [cell_mk_self, h01R]; decide) hB1_ne
  exact cpt_lt_of_same_col (by rw [hp_bot3, hp_red2])
    (by rw [hp_bot3, hp_red2]; dsimp only [cell]; omega)

private theorem trickyLeftCase2b (μ : YoungDiagram) (a₂ : ℕ) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (heq : μ.colLen 0 = a₂) (hne33 : ¬ (a₂ = 3 ∧ μ.colLen 0 = 3))
    (hc1 : 4 ≤ μ.colLen 1) :
    ValidTrickyLeftCol μ a₂ (fun u ↦ trickyLeftColorFn μ a₂ u.1.1 u.1.2) := by
  classical
  have hc0_4 : 4 ≤ μ.colLen 0 := by omega
  set tCol := trickyLeftTermColor μ 2 (μ.colLen 0 - 2) .red
  let f := trickyLeftColorFn μ a₂; let col : ↥μ.cells → BoxColor := fun u ↦ f u.1.1 u.1.2
  have hnc1 : ¬ μ.colLen 1 ≤ 3 := by omega
  have h0 : ∀ r < μ.colLen 0, f r 0 = spiralColor 2 (μ.colLen 0 - 2) .red r := fun r _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_f (by omega), ite_f hnc1,
      ite_t rfl]
  have h01 : f 0 1 = tCol := by
    dsimp only [f, trickyLeftColorFn, tCol]
    rw [ite_f (by omega), ite_f (by omega), ite_f hnc1, ite_f (by omega), ite_f hnc1, ite_t rfl]
  have h11 : f 1 1 = tCol.opp := by
    dsimp only [f, trickyLeftColorFn, tCol]
    rw [ite_f (by omega), ite_f (by omega), ite_f hnc1, ite_f (by omega), ite_f hnc1,
      ite_f (by omega), ite_t rfl]
  have hred2 : f (μ.colLen 1 - 2) 1 = .red := by
    dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_f (by omega),
      ite_f hnc1, ite_f (by omega), ite_f hnc1, ite_f (by omega), ite_f (by omega),
        ite_t (by omega)]
  have hotherB : ∀ r, 2 ≤ r → r < μ.colLen 1 → r ≠ μ.colLen 1 - 2 → f r 1 = .blue :=
    fun r hr2 _ hne ↦ by
      dsimp only [f, trickyLeftColorFn]; rw [ite_f (by omega), ite_f (by omega),
        ite_f hnc1, ite_f (by omega), ite_f hnc1, ite_f (by omega), ite_f (by omega),
          ite_f (by omega)]
  have h2 : ∀ j ≥ 2, ∀ r < μ.colLen j, f r j = .blue := fun j hj _ _ ↦ by
    dsimp only [f, trickyLeftColorFn]; rw [ite_t hj]
  let rR := if tCol = .red then 0 else 1
  have hrR2 : rR < 2 := by dsimp only [rR]; split_ifs <;> omega
  have hfrR : f rR 1 = .red := by
    dsimp only [rR]; split_ifs with h
    · rw [h01, h]
    · rw [h11, (by decide : ∀ x : BoxColor, x ≠ .red → x = .blue) tCol h, BoxColor.opp_blue]
  have h02 := colLen_pos_of_lt_rowLen_zero hrow₀
  have hR_gt : ∃ j' > 0, cCol μ col .red j' ≠ [] :=
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell (r := rR) (j := 1) (by omega) hfrR⟩
  have hB_gt : ∃ j' > 0, cCol μ col .blue j' ≠ [] :=
    ⟨2, by omega, colorColCells_ne_nil_of_cell (r := 0) (j := 2) h02 (h2 2 le_rfl 0 h02)⟩
  have hF := spiral_col0_facts (col := col) (nB₀ := 2) (nR₀ := μ.colLen 0 - 2) hc0_4 (by omega)
    le_rfl (by omega) h0 hB_gt hR_gt
  have hB0 := col0_term_eq_base (col := col) (nB₀ := 2) (nR₀ := μ.colLen 0 - 2) hc0_4 hrow₀ hrow₁
    (by omega) le_rfl (by omega) h0 hB_gt hR_gt
  have hM := trickyLeft_top_match (col := col) (nB₀ := 2) (nR₀ := μ.colLen 0 - 2) hc0_4 (by omega)
    hrow₀ hrow₁ (by omega) le_rfl (by omega) h0 hB_gt hR_gt hB0.2.symm h01 h11
  have hT := tail_mono_and_col2_top hrow₀ h2 (hF.slashed .blue).1
  have hC1 := col1_blue_ge2_helper (col := col) (badR := μ.colLen 1 - 2) (by omega) hrow₀ h01 h11
    (hotherB (μ.colLen 1 - 1) (by omega) (by omega) (by omega))
    (fun r hr2 hr hne ↦ hotherB r hr2 (by omega) hne) (h2 2 le_rfl 0 h02)
  have hr_eq : ∀ r < 2, f r 1 = .red → r = rR := fun r hr2 hfr ↦ by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only [rR]; rw [ite_t (h01.symm.trans hfr)]
    · have htc : tCol ≠ .red := fun h ↦
        BoxColor.noConfusion (hfr.symm.trans (by rw [h11, h, BoxColor.opp_red]))
      dsimp only [rR]; rw [ite_f htc]
  have h1_card : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red)).card = 2 := by
    rw [show (Finset.range (μ.colLen 1)).filter (fun r ↦ f r 1 = .red) = {rR, μ.colLen 1 - 2} from
      Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hr, hfr⟩ ↦ by_contra fun hne ↦ by
            rcases (by omega : r < 2 ∨ 2 ≤ r) with hr2 | hr2
            · exact hne (Or.inl (hr_eq r hr2 hfr))
            · rw [hotherB r hr2 hr (fun h ↦ hne (Or.inr h))] at hfr; exact BoxColor.noConfusion hfr,
          by rintro (rfl | rfl); exacts [⟨by omega, hfrR⟩, ⟨by omega, hred2⟩]⟩,
      Finset.card_pair (by omega)]
  have hR1_eq : cCol μ col .red 1 =
      [cell rR 1 (by omega), cell (μ.colLen 1 - 2) 1 (by omega)] :=
    cCol_eq_pair (by omega) (by omega) (by omega) hfrR hred2 fun r hr hc ↦ by
      by_contra hne
      rcases (by omega : r < 2 ∨ 2 ≤ r) with hr2 | hr2
      · exact hne (Or.inl (hr_eq r hr2 hc))
      · rw [show col (cell r 1 hr) = f r 1 from rfl,
          hotherB r hr2 hr (fun h ↦ hne (Or.inr h))] at hc; exact BoxColor.noConfusion hc
  have hp_1_red2 : predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega)) =
      cell rR 1 (by omega) :=
    col1_red_pair_pred (by omega) (by omega) (by omega) hR1_eq hred2
      fun k hk r hr ↦ by rw [show col _ = f r k from rfl, h2 k hk r hr]; decide
  have hB_last0 : predCell μ col (cell (μ.colLen 0 - 2) 0 (by omega)) =
      cell (μ.colLen 1 - 1) 1 (by omega) := by
    have hl : (cCol μ col .blue 0).getLast (hF.slashed .blue).1 =
        cell (μ.colLen 0 - 2) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) (hF.cm2_eq.trans BoxColor.opp_red)
        (fun r' hr' _ ↦ by
          obtain rfl : r' = μ.colLen 0 - 1 := by omega
          rw [hF.cm1_eq]; decide)
        (hF.slashed .blue).1
    have hinv := (colorCellCycle_inv_slashed (hF.slashed .blue).2).1 Nat.zero_lt_one hC1.1.2.2
      (fun _ _ _ ↦ by omega)
    rw [predCell_eq_of_color (hF.cm2_eq.trans BoxColor.opp_red), ← hl, hinv, hC1.1.2.1]
  have hR_last0 : predCell μ col (cell (μ.colLen 0 - 1) 0 (by omega)) =
      cell (μ.colLen 1 - 2) 1 (by omega) := by
    have hl : (cCol μ col .red 0).getLast (hF.slashed .red).1 =
        cell (μ.colLen 0 - 1) 0 (by omega) :=
      getLast_colorColCells_of_last (by omega) hF.cm1_eq (fun _ _ _ ↦ by omega) (hF.slashed .red).1
    have hred := red_pred_last0_eq (hF.slashed .red).2 (by rw [hR1_eq]; simp) fun k hk ↦
      colorColCells_eq_nil_iff.mpr fun r hr ↦
        (by rw [show col _ = f r k from rfl, h2 k hk r hr]; decide)
    rw [hl] at hred
    simp only [hR1_eq, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv,
      List.getElem_cons_succ, List.getElem_cons_zero] at hred
    exact hred
  refine trickyLeftRedOutBuilder μ a₂ hrow₀ hrow₁ hc0_4 (by omega) f
    (badR := μ.colLen 1 - 2) (lastR := μ.colLen 1 - 2) (by omega) le_rfl (by omega) (by omega)
    (by omega) rfl h0 h1_card h2 h01 h11 (hotherB (μ.colLen 1 - 1) (by omega) (by omega) (by omega))
    (fun r hr2 hr hne ↦ hotherB r hr2 (by omega) hne) ⟨rR, hrR2, hfrR⟩ (by omega) hR_last0
    (fun i hi _ hbad ↦ ?_) (fun i hi1 hi0 hbad ↦ ?_) (fun i hi2 hi1 hbad ↦ ?_)
  · rcases hbad with rfl | hbot2
    · refine cpt_lt_of_snd_lt ?_
      change (predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega))).1.2 <
        (predCell μ col (cell (μ.colLen 1 - 2 + 1) 1 (by omega))).1.2
      rw [cell_ext_row (r₁ := μ.colLen 1 - 2 + 1) (r₂ := μ.colLen 1 - 1) (by omega) (by omega),
        hp_1_red2]
      exact lt_of_lt_of_le Nat.one_lt_two hC1.2.1
    · rcases (by omega : μ.colLen 1 = 4 ∨ 5 ≤ μ.colLen 1) with hc4 | hc5
      · rw [cell_ext_row (r₁ := i) (r₂ := 1) (by omega) (by omega),
          cell_ext_row (r₁ := i + 1) (r₂ := μ.colLen 1 - 2) (by omega) (by omega)]
        refine cpt_lt_of_snd_lt ?_
        change (predCell μ col (cell 1 1 (by omega))).1.2 <
          (predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega))).1.2
        rw [hM.2.1, hp_1_red2]; exact Nat.zero_lt_one
      · rw [cell_ext_row (r₁ := i) (r₂ := μ.colLen 1 - 3) (by omega) (by omega),
          cell_ext_row (r₁ := i + 1) (r₂ := μ.colLen 1 - 2) (by omega) (by omega)]
        exact col1_bot3_lt_bot2_2b hc5 hrow₀ hrow₁ rfl h01 h11 hrR2 hfrR hred2
          (hotherB (μ.colLen 1 - 3) (by omega) (by omega) (by omega)) hp_1_red2 hC1.1.1 hC1.1.2.1
          hC1.1.2.2
  · subst hbad
    have h01_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (Nat.zero_le 1)
    rcases (by omega : μ.colLen 1 - 2 < μ.colLen 0 - 2 ∨
        μ.colLen 1 - 2 = μ.colLen 0 - 2) with hilt | heq0
    · refine cpt_lt_of_snd_lt ?_
      change (predCell μ col (cell (μ.colLen 1 - 2) 0 (by omega))).1.2 <
        (predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega))).1.2
      rw [hF.pred_lt2_snd (μ.colLen 1 - 2) hilt, hp_1_red2]; exact Nat.zero_lt_one
    · change cpt μ col (cell (μ.colLen 1 - 2) 0 (by omega)) <
        cpt μ col (cell (μ.colLen 1 - 2) 1 (by omega))
      exact cpt_lt_of_same_col
        (by rw [cell_ext_row (j := 0) (r₁ := μ.colLen 1 - 2) (r₂ := μ.colLen 0 - 2) heq0
          (by omega), hB_last0, hp_1_red2])
        (by rw [cell_ext_row (j := 0) (r₁ := μ.colLen 1 - 2) (r₂ := μ.colLen 0 - 2) heq0
          (by omega), hB_last0, hp_1_red2]; dsimp only [cell]; omega)
  · subst hbad
    refine cpt_lt_of_snd_lt ?_
    change (predCell μ col (cell (μ.colLen 1 - 2) 1 (by omega))).1.2 <
      (predCell μ col (cell (μ.colLen 1 - 2) 2 (by omega))).1.2
    rw [hp_1_red2]; exact lt_of_lt_of_le Nat.one_lt_two (hT.2.2.1 (by omega) hi2)

/-- Construction 4.6: explicit $\alpha$-coloring of
$T_\lambda^\uparrow$ when $\alpha_2 \ge 3$, $\lambda$ has at least three columns and is not a
hook, $\alpha_2 \le \lambda'_1$, and $(\alpha_2, \lambda'_1) \neq (3, 3)$. -/
noncomputable def trickyLeftColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hle : a₂ ≤ (YoungDiagram.ofPartition lam).colLen 0)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let μ := YoungDiagram.ofPartition lam
  let col : ↥μ.cells → BoxColor := fun u ↦ trickyLeftColorFn μ a₂ u.1.1 u.1.2
  have hv : ValidTrickyLeftCol μ a₂ col := by
    have hc1_2 : 2 ≤ μ.colLen 1 := by
      dsimp only [μ]; exact two_le_colLen_of_lt_rowLen_one (by omega)
    by_cases hlt : a₂ < μ.colLen 0
    · by_cases hc1 : μ.colLen 1 = 2
      · exact trickyLeftCase1a μ a₂ ha₂ hrow₀ hrow₁ hlt hc1
      · exact trickyLeftCase1b μ a₂ ha₂ hrow₀ hrow₁ hlt (by omega)
    · have heq : μ.colLen 0 = a₂ := by dsimp only [μ] at hlt ⊢; omega
      by_cases hc1 : μ.colLen 1 ≤ 3
      · exact trickyLeftCase2a μ a₂ ha₂ hrow₀ hrow₁ heq hne33 hc1
      · exact trickyLeftCase2b μ a₂ ha₂ hrow₀ hrow₁ heq hne33 (by omega)
  AlphaColoring.ofBoxColor hBox hα col hv.1 hv.2.1 hv.2.2

/-- Lemma 4.7: Construction 4.6 yields an $\alpha$-coloring of
$T_\lambda^\uparrow$. -/
theorem lemma_tricky_left {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hle : a₂ ≤ (YoungDiagram.ofPartition lam).colLen 0)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3)) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨trickyLeftColoring hα hBox ha₂ hrow₀ hrow₁ hle hne33⟩

/-- Corollary of Lemma 4.7: shapes in the regime of Construction 4.6 are attainable for $\alpha$. -/
theorem mem_attainableShapes_of_tricky_left {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hle : a₂ ≤ (YoungDiagram.ofPartition lam).colLen 0)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3)) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_of_alphaColoring (isAdmissible_colSuperstandard _)
    (lemma_tricky_left hα hBox ha₂ hrow₀ hrow₁ hle hne33)

end Papers.arxiv_2412_18058
