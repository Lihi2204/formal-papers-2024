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

public import Papers.arxiv_2412_18058.AlphaColoring

/-!
# Spiral Colorings, Terminal Boxes, and Column Standardness

Formalizes Definition 4.3 (`spiralColor`, `upsideDownSpiralColor`, `colTerminalCell`,
`spiralLowerTerminalColor`) and spiral column standardness (`arXiv:2412.18058v1`,
`main.tex:785-819, 1171`) under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Spiral colorings of a column (`def:spiral coloring`) -/
private theorem choose_add_swap (c : BoxColor) (a b : ℕ) :
    c.choose a b + c.choose b a = a + b := by cases c <;> simp [Nat.add_comm]
private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private def scAux (a b : ℕ) (o : BoxColor) (r : ℕ) : BoxColor :=
  if a = 0 then o.opp else if b = 0 then o
  else if a = 1 then if r + 1 = a + b then o else o.opp
  else if r = 0 ∨ r + 1 = a + b then o else scAux b (a - 2) o.opp (r - 1)
termination_by a + b decreasing_by omega
/-- Spiral coloring of a column of height `nBlue + nRed`. -/
def spiralColor (nBlue nRed : ℕ) (outside : BoxColor) (r : ℕ) : BoxColor :=
  scAux (outside.choose nBlue nRed) (outside.choose nRed nBlue) outside r
private theorem scAux_0o (m o r) : scAux 0 m o r = o.opp := by rw [scAux]; simp
private theorem scAux_0i {m} (h : m ≠ 0) (o r) : scAux m 0 o r = o := by rw [scAux]; simp [h]
private theorem scAux_1o {m} (h : m ≠ 0) (o r) : scAux 1 m o r = if r = m then o else o.opp := by
  rw [scAux]; simp [h, Nat.add_comm 1 m]
private theorem scAux_step {a b} (ha : 2 ≤ a) (hb : 1 ≤ b) (o r) :
    scAux a b o r = if r = 0 ∨ r + 1 = a + b then o else scAux b (a - 2) o.opp (r - 1) := by
  rw [scAux]; simp [show a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 by omega]
/-- When the outside color has count `0`, `spiralColor` returns `outside.opp`. -/
theorem spiralColor_zero_outside {nBlue nRed : ℕ} {outside : BoxColor}
    (h : outside.choose nBlue nRed = 0) (r : ℕ) :
    spiralColor nBlue nRed outside r = outside.opp := by rw [spiralColor, h, scAux_0o]
/-- When inside has count `0` and outside is nonempty, `spiralColor` returns `outside`. -/
theorem spiralColor_zero_inside {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 1 ≤ outside.choose nBlue nRed) (hIn : outside.choose nRed nBlue = 0) (r : ℕ) :
    spiralColor nBlue nRed outside r = outside := by
  rw [spiralColor, hIn]; exact scAux_0i (by omega) _ _
/-- When outside has count `1` and inside is nonempty, only `nBlue + nRed - 1` gets `outside`. -/
theorem spiralColor_one_outside {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : outside.choose nBlue nRed = 1) (hIn : 1 ≤ outside.choose nRed nBlue) (r : ℕ) :
    spiralColor nBlue nRed outside r = if r = outside.choose nRed nBlue then outside else
      outside.opp := by rw [spiralColor, hOut]; exact scAux_1o (by omega) _ _
/-- Recursive step of `spiralColor` when outside count `≥ 2` and inside count `≥ 1`. -/
theorem spiralColor_step {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 2 ≤ outside.choose nBlue nRed) (hIn : 1 ≤ outside.choose nRed nBlue) (r : ℕ) :
    spiralColor nBlue nRed outside r = if r = 0 ∨ r + 1 = nBlue + nRed then outside else
      spiralColor (outside.choose (nBlue - 2) nBlue)
        (outside.choose nRed (nRed - 2)) outside.opp (r - 1) := by
  rw [spiralColor, scAux_step hOut hIn, choose_add_swap, spiralColor]; cases outside <;> simp
private theorem scAux_bot {a b} (ha : 1 ≤ a) (o : BoxColor) : scAux a b o (a + b - 1) = o := by
  rcases Nat.eq_zero_or_pos b with rfl | hb; · exact scAux_0i (by omega) _ _
  rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | h2; · rw [scAux_1o (by omega), ite_t (by omega)]
  · rw [scAux_step h2 hb, ite_t (Or.inr (by omega))]
/-- Bottom position `nBlue + nRed - 1` gets `outside` whenever `outside` has count `≥ 1`. -/
@[simp] theorem spiralColor_bottom {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 1 ≤ outside.choose nBlue nRed) :
    spiralColor nBlue nRed outside (nBlue + nRed - 1) = outside := by
  rw [spiralColor, ← choose_add_swap outside nBlue nRed]; exact scAux_bot hOut outside
/-- Top position `0` gets `outside` when outside count `≥ 2` and inside count `≥ 1`. -/
@[simp] theorem spiralColor_top {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 2 ≤ outside.choose nBlue nRed) (hIn : 1 ≤ outside.choose nRed nBlue) :
    spiralColor nBlue nRed outside 0 = outside := by
  rw [spiralColor_step hOut hIn, ite_t (Or.inl rfl)]
private theorem scAux_bot2 {a b} (ha : 1 ≤ a) (hb : 1 ≤ b) (o : BoxColor) :
    scAux a b o (a + b - 2) = o.opp := by
  rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | h2; · rw [scAux_1o (by omega), ite_f (by omega)]
  rw [scAux_step h2 hb, ite_f (by omega)]
  simpa [show b + (a - 2) - 1 = a + b - 2 - 1 by omega] using scAux_bot (b := a - 2) hb o.opp
/-- Second-from-bottom `nBlue + nRed - 2` gets `outside.opp` when both colors are nonempty. -/
@[simp] theorem spiralColor_second_from_bottom {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 1 ≤ outside.choose nBlue nRed) (hIn : 1 ≤ outside.choose nRed nBlue) :
    spiralColor nBlue nRed outside (nBlue + nRed - 2) = outside.opp := by
  rw [spiralColor, ← choose_add_swap outside nBlue nRed]; exact scAux_bot2 hOut hIn outside
private def sPos (a b : ℕ) (o c : BoxColor) := (List.range (a + b)).filter (scAux a b o · = c)
private theorem sp_0i {m} (h : m ≠ 0) (o c : BoxColor) :
    sPos m 0 o c = if c = o then List.range m else [] := by
  rw [sPos, Nat.add_zero]; simp only [scAux_0i h]; cases o <;> cases c <;> simp
private theorem sp_1o {m} (h : m ≠ 0) (o c : BoxColor) :
    sPos 1 m o c = if c = o then [m] else List.range m := by
  rw [sPos, Nat.add_comm 1 m, List.range_succ, List.filter_append, List.filter_singleton,
    List.filter_congr (q := fun _ ↦ o.opp = c) fun _ hr ↦ by rw [scAux_1o h,
      ite_f (List.mem_range.mp hr).ne], show scAux 1 m o m = o by rw [scAux_1o h, ite_t rfl]]
  cases o <;> cases c <;> simp
private theorem sp_step {a b} (ha : 2 ≤ a) (hb : 1 ≤ b) (o c : BoxColor) :
    sPos a b o c = (if c = o then [0] else []) ++ (sPos b (a - 2) o.opp c).map (· + 1) ++
      (if c = o then [a + b - 1] else []) := by
  set m := a + b - 2
  have hm : ((List.range m).map Nat.succ).filter (scAux a b o · = c) =
      (sPos b (a - 2) o.opp c).map (· + 1) := by
    rw [List.filter_map, sPos, show b + (a - 2) = m by omega]; congr 1
    exact List.filter_congr fun k hk ↦ by
      have := List.mem_range.mp hk; dsimp only [Function.comp_def, Nat.succ_eq_add_one]
      rw [scAux_step ha hb, ite_f (by omega), Nat.add_sub_cancel]
  rw [sPos, show a + b = m + 1 + 1 by omega, List.range_succ, List.range_succ_eq_map,
    List.filter_append, List.filter_cons, hm, List.filter_singleton,
    show scAux a b o 0 = o by rw [scAux_step ha hb]; simp, show scAux a b o (m + 1) = o by
      rw [show m + 1 = a + b - 1 by omega]; exact scAux_bot (by omega) o]
  cases o <;> cases c <;> simp [m, show a + b - 2 + 1 = a + b - 1 by omega]
private theorem sp_len (a b : ℕ) (o c : BoxColor) :
    (sPos a b o c).length = if c = o then a else b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [sPos, Nat.zero_add, scAux_0o]; cases o <;> cases c <;> simp
  rcases Nat.eq_zero_or_pos b with rfl | hb; · rw [sp_0i (by omega)]; split_ifs <;> simp
  rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | h2; · rw [sp_1o (by omega)]; split_ifs <;> simp
  rw [sp_step h2 hb, List.length_append, List.length_append, List.length_map, sp_len b (a - 2)]
  cases o <;> cases c <;> simp <;> omega
termination_by a + b decreasing_by omega
private theorem spLen_out {a b : ℕ} {o} : (sPos a b o o).length = a := by rw [sp_len, ite_t rfl]
private theorem spLen_in {a b o} : (sPos a b o o.opp).length = b := by cases o <;> simp [sp_len]
private theorem spLen_opp {a b o} : (sPos a b o.opp o).length = b := by cases o <;> simp [sp_len]
/-- Exact count of cells of color `c` in `spiralColor nBlue nRed outside` on `0 .. m - 1`. -/
theorem count_spiralColor (nBlue nRed : ℕ) (outside c : BoxColor) :
    ((Finset.range (nBlue + nRed)).filter
      (fun r ↦ spiralColor nBlue nRed outside r = c)).card = c.choose nBlue nRed := by
  set L := sPos (outside.choose nBlue nRed) (outside.choose nRed nBlue) outside c
  rw [show (Finset.range (nBlue + nRed)).filter (fun r ↦ spiralColor nBlue nRed outside r = c) =
      L.toFinset from Finset.ext fun r ↦ by
        rw [Finset.mem_filter, Finset.mem_range]; simp [L, sPos, spiralColor, choose_add_swap],
    List.toFinset_card_of_nodup (l := L) (List.nodup_range.filter _), sp_len]
  cases outside <;> cases c <;> simp
/-- Vertically reflected spiral coloring of a column of height `nBlue + nRed`. -/
def upsideDownSpiralColor (nBlue nRed : ℕ) (outside : BoxColor) (r : ℕ) : BoxColor :=
  spiralColor nBlue nRed outside (nBlue + nRed - 1 - r)
/-- Defining equation for `upsideDownSpiralColor`. -/
@[simp, grind =] theorem upsideDownSpiralColor_apply (nBlue nRed : ℕ) (outside : BoxColor)
    (r : ℕ) : upsideDownSpiralColor nBlue nRed outside r =
      spiralColor nBlue nRed outside (nBlue + nRed - 1 - r) := by rfl
/-- Exact count of cells of color `c` in `upsideDownSpiralColor`. -/
theorem count_upsideDownSpiralColor (nBlue nRed : ℕ) (outside c : BoxColor) :
    ((Finset.range (nBlue + nRed)).filter
      (fun r ↦ upsideDownSpiralColor nBlue nRed outside r = c)).card = c.choose nBlue nRed := by
  rw [← count_spiralColor nBlue nRed outside c]
  refine Finset.card_bij (fun r _ ↦ nBlue + nRed - 1 - r) (fun r hr ↦ ?_)
    (fun r₁ hr₁ r₂ hr₂ _ ↦ ?_) (fun r hr ↦ ⟨nBlue + nRed - 1 - r, ?_, ?_⟩) <;>
    simp_all [Finset.mem_filter, Finset.mem_range] <;> try omega
  exact ⟨by omega, by rw [show nBlue + nRed - 1 - (nBlue + nRed - 1 - r) = r by omega]; exact hr.2⟩
/-- Top position `0` of `upsideDownSpiralColor` gets `outside` when `outside` has count `≥ 1`. -/
theorem upsideDownSpiralColor_top {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 1 ≤ outside.choose nBlue nRed) : upsideDownSpiralColor nBlue nRed outside 0 =
      outside := by rw [upsideDownSpiralColor_apply, Nat.sub_zero, spiralColor_bottom hOut]
/-- Second-from-top `1` of `upsideDownSpiralColor` gets `outside.opp` when both are nonempty. -/
theorem upsideDownSpiralColor_second_from_top {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 1 ≤ outside.choose nBlue nRed) (hIn : 1 ≤ outside.choose nRed nBlue) :
    upsideDownSpiralColor nBlue nRed outside 1 = outside.opp := by
  rw [upsideDownSpiralColor_apply, show nBlue + nRed - 1 - 1 = nBlue + nRed - 2 by omega,
    spiralColor_second_from_bottom hOut hIn]
/-- Bottom position `nBlue + nRed - 1` of `upsideDownSpiralColor` gets `outside`. -/
theorem upsideDownSpiralColor_bottom {nBlue nRed : ℕ} {outside : BoxColor}
    (hOut : 2 ≤ outside.choose nBlue nRed) (hIn : 1 ≤ outside.choose nRed nBlue) :
    upsideDownSpiralColor nBlue nRed outside (nBlue + nRed - 1) = outside := by
  rw [upsideDownSpiralColor_apply, Nat.sub_self, spiralColor_top hOut hIn]

/-! ### Terminal boxes and general `colorPermutedTableau` helpers -/
/-- Terminal cell of color `c` in column `j`. -/
def colTerminalCell (μ : YoungDiagram) {ι : Type*} [DecidableEq ι] (col : ↥μ.cells → ι)
    (c : ι) (j : ℕ) : Option ↥μ.cells := (colorUnslashedCells μ (colorFiber μ col c) j)[
  (colorUnslashedCells μ (colorFiber μ col c) j).length / 2]?
/-- Defining equation for `colTerminalCell`. -/
theorem colTerminalCell_def (μ : YoungDiagram) {ι : Type*} [DecidableEq ι] (col : ↥μ.cells → ι)
    (c : ι) (j : ℕ) : colTerminalCell μ col c j = (colorUnslashedCells μ (colorFiber μ col c) j)[
      (colorUnslashedCells μ (colorFiber μ col c) j).length / 2]? := by rfl
/-- `colTerminalCell μ col c j = none` iff column `j` contains no cells of color `c`. -/
@[simp, grind =] theorem colTerminalCell_eq_none_iff {μ : YoungDiagram} {ι : Type*}
    [DecidableEq ι] {col : ↥μ.cells → ι} {c : ι} {j : ℕ} :
    colTerminalCell μ col c j = none ↔ colorColCells μ (colorFiber μ col c) j = [] := by
  rw [colTerminalCell_def, List.getElem?_eq_none_iff, ← colorUnslashedCells_eq_nil_iff]
  exact ⟨fun h ↦ by_contra fun hne ↦ absurd h (not_le.mpr (Nat.div_lt_self
    (List.length_pos_iff.mpr hne) Nat.one_lt_two)), fun h ↦ by simp [h]⟩
/-- Explicit `some` value of `colTerminalCell` when column `j` has a cell of color `c`. -/
theorem colTerminalCell_eq_some {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    {col : ↥μ.cells → ι} {c : ι} {j : ℕ} (hne : colorColCells μ (colorFiber μ col c) j ≠ []) :
    colTerminalCell μ col c j = some ((colorUnslashedCells μ (colorFiber μ col c) j)[
      (colorUnslashedCells μ (colorFiber μ col c) j).length / 2]'(Nat.div_lt_self
        (List.length_pos_iff.mpr (mt colorUnslashedCells_eq_nil_iff.mp hne)) Nat.one_lt_two)) := by
  rw [colTerminalCell_def, List.getElem?_eq_getElem]
private theorem mem_cCol_of_mem_cUnsl {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {c : ↥μ.cells} (hc : c ∈ colorUnslashedCells μ S j) : c ∈ colorColCells μ S j := by
  rw [colorUnslashedCells_def] at hc; split_ifs at hc; exacts [List.dropLast_subset _ hc, hc]
/-- Every cell returned by `colTerminalCell` has color `c` and column index `j`. -/
theorem colTerminalCell_mem_and_snd {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    {col : ↥μ.cells → ι} {c : ι} {j : ℕ} {u : ↥μ.cells}
    (hu : colTerminalCell μ col c j = some u) : col u = c ∧ u.1.2 = j := by
  rw [colTerminalCell_def, List.getElem?_eq_some_iff] at hu; rcases hu with ⟨hlt, rfl⟩
  have hm := List.getElem_mem hlt; exact ⟨mem_colorFiber.mp
    (mem_colorColCells.mp (mem_cCol_of_mem_cUnsl hm)).1, snd_of_mem_colorUnslashedCells hm⟩
/-- Predecessor of column `j₂`'s top cell across consecutive columns `j₁ < j₂` of color `c`. -/
theorem colorCellCycle_inv_top_of_prev_terminal {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    {col : ↥μ.cells → ι} {c : ι} {j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂)
    (hne₁ : colorColCells μ (colorFiber μ col c) j₁ ≠ [])
    (hne₂ : colorColCells μ (colorFiber μ col c) j₂ ≠ [])
    (hemp : ∀ j, j₁ < j → j < j₂ → colorColCells μ (colorFiber μ col c) j = [])
    {u : ↥μ.cells} (hu : colTerminalCell μ col c j₁ = some u) :
    (colorCellCycle μ (colorFiber μ col c))⁻¹
      ((colorColCells μ (colorFiber μ col c) j₂)[0]'(List.length_pos_iff.mpr hne₂)) = u := by
  rw [colTerminalCell_eq_some hne₁, Option.some.injEq] at hu
  exact hu ▸ colorCellCycle_inv_top_of_prev hj₁₂ hne₁ hne₂ hemp
/-- Returns whichever of `.blue`/`.red` has its terminal cell strictly lower in column `j`. -/
def spiralLowerTerminalColor (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (j : ℕ) : BoxColor :=
  if (colTerminalCell μ col .red j).elim 0 (·.1.1) <
      (colTerminalCell μ col .blue j).elim 0 (·.1.1) then .blue else .red
/-- Defining equation for `spiralLowerTerminalColor`. -/
theorem spiralLowerTerminalColor_def (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (j : ℕ) :
    spiralLowerTerminalColor μ col j = if (colTerminalCell μ col .red j).elim 0 (·.1.1) <
      (colTerminalCell μ col .blue j).elim 0 (·.1.1) then .blue else .red := by rfl
private theorem colRev_lt_snd {μ : YoungDiagram} (Q : StandardYoungTableau μ) {u v : ↥μ.cells}
    (hsnd : u.1.2 = v.1.2) (hfst : v.1.1 < u.1.1) :
    colReverse Q.toTableau u < colReverse Q.toTableau v := by
  rcases u with ⟨⟨_, _⟩, h₁⟩; rcases v with ⟨⟨_, _⟩, _⟩; subst hsnd; exact colReverse_col_anti Q
    hfst h₁
/-- When both colors have a terminal cell in column `j`, `spiralLowerTerminalColor`'s terminal
cell has strictly smaller entry in `Q^↑` than its opposite color's terminal cell. -/
theorem colReverse_terminal_lt_of_spiralLowerTerminalColor {μ : YoungDiagram}
    (Q : StandardYoungTableau μ) (col : ↥μ.cells → BoxColor) (j : ℕ) {uB uR : ↥μ.cells}
    (hB : colTerminalCell μ col .blue j = some uB) (hR : colTerminalCell μ col .red j = some uR)
    {uLo uHi : ↥μ.cells}
    (hLo : colTerminalCell μ col (spiralLowerTerminalColor μ col j) j = some uLo)
    (hHi : colTerminalCell μ col (spiralLowerTerminalColor μ col j).opp j = some uHi) :
    colReverse Q.toTableau uLo < colReverse Q.toTableau uHi := by
  obtain ⟨hcB, hjB⟩ := colTerminalCell_mem_and_snd hB
  obtain ⟨hcR, hjR⟩ := colTerminalCell_mem_and_snd hR
  refine colRev_lt_snd Q ((colTerminalCell_mem_and_snd hLo).2.trans
    (colTerminalCell_mem_and_snd hHi).2.symm) ?_
  have hne : uB.1.1 ≠ uR.1.1 := fun h ↦
    BoxColor.noConfusion (hcB ▸ (Subtype.ext (Prod.ext h (hjB.trans hjR.symm)) : uB = uR) ▸ hcR)
  by_cases hlt : uR.1.1 < uB.1.1 <;> simp only [spiralLowerTerminalColor_def, hR, hB,
    Option.elim_some, hlt, ↓reduceIte, BoxColor.opp_blue, BoxColor.opp_red,
    Option.some.injEq] at hLo hHi <;> rw [← hLo, ← hHi] <;> omega
/-- In `colReverse (colSuperstandard μ).toTableau`, column `j₁` is `<` column `j₂ > j₁`. -/
theorem colReverse_colSuperstandard_lt_of_snd_lt {μ : YoungDiagram} {u v : ↥μ.cells}
    (h : u.1.2 < v.1.2) : colReverse (StandardYoungTableau.colSuperstandard μ).toTableau u <
      colReverse (StandardYoungTableau.colSuperstandard μ).toTableau v := by
  simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
  exact colSuperstandard_lt_of_snd_lt h
/-- In `colorPermutedTableau (colSuperstandard μ).toTableau col`, earlier-column predecessors yield
strictly smaller entries. -/
theorem colorPermutedTableau_lt_of_pred_snd_lt {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    {col : ↥μ.cells → ι} {u v : ↥μ.cells}
    (h : ((colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u).1.2 <
      ((colorCellCycle μ (colorFiber μ col (col v)))⁻¹ v).1.2) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col u <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col v := by
  rw [colorPermutedTableau_apply, colorPermutedTableau_apply]
  exact colReverse_colSuperstandard_lt_of_snd_lt h
/-- Same-column predecessors with smaller row index for `v` yield smaller entry for `u`. -/
theorem colorPermutedTableau_lt_of_pred_same_col_lt {μ : YoungDiagram}
    (Q : StandardYoungTableau μ) {ι : Type*} [DecidableEq ι] {col : ↥μ.cells → ι}
    {u v : ↥μ.cells}
    (hsnd : ((colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u).1.2 =
      ((colorCellCycle μ (colorFiber μ col (col v)))⁻¹ v).1.2)
    (hfst : ((colorCellCycle μ (colorFiber μ col (col v)))⁻¹ v).1.1 <
      ((colorCellCycle μ (colorFiber μ col (col u)))⁻¹ u).1.1) :
    colorPermutedTableau Q.toTableau col u < colorPermutedTableau Q.toTableau col v := by
  rw [colorPermutedTableau_apply, colorPermutedTableau_apply]; exact colRev_lt_snd Q hsnd hfst
/-- When `j` is the leftmost nonempty and leftmost slashed column of `S`, `(colorCellCycle μ S)⁻¹`
maps the top cell of `S` in column `j` to the slashed bottom cell of `S` in column `j`. -/
theorem colorCellCycle_inv_top_first_of_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {j : ℕ} (hsl : IsSlashedCol μ S j) (hfirst_col : ∀ k < j, colorColCells μ S k = [])
    (hfirst_sl : ∀ k < j, ¬ IsSlashedCol μ S k) : (colorCellCycle μ S)⁻¹
      ((colorColCells μ S j)[0]'(List.length_pos_iff.mpr (colorColCells_ne_nil_of_slashed hsl))) =
      (colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl) := by
  have hne := colorColCells_ne_nil_of_slashed hsl
  have htour : colorTour μ S ≠ [] := fun h ↦ List.not_mem_nil (h ▸ mem_colorTour.mpr
    (mem_colorColCells.mp (List.getElem_mem (List.length_pos_iff.mpr hne))).1)
  exact (colorCellCycle_inv_top_first hne hfirst_col htour).trans
    (getLast_colorTour_of_first_slashed hsl hfirst_sl htour)

/-! ### Spiral column predecessor analysis and standardness theorems -/
private abbrev cell {μ : YoungDiagram} (r j : ℕ) (h : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr h⟩
private abbrev cCol (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorColCells μ (colorFiber μ col c) j
private abbrev cUnsl (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ) :=
  colorUnslashedCells μ (colorFiber μ col c) j
private theorem fst_get_map {μ : YoungDiagram} {C : List ↥μ.cells} {L : List ℕ}
    (h : C.map (·.1.1) = L) {k : ℕ} (hk : k < C.length) :
    C[k].1.1 = L[k]'(by rw [← h, List.length_map]; exact hk) := by subst h; simp
private theorem sp0 {p : ℕ} (hp : 2 ≤ p) : spiralPredIndex (p - 1) 0 = p - 1 := by
  simp only [spiralPredIndex_apply]; split_ifs <;> omega
private theorem sp_succ_self {p : ℕ} (hp : 1 ≤ p) : spiralPredIndex (p + 1) p = 0 := by
  simp only [spiralPredIndex_apply]; split_ifs <;> omega
private theorem sp_pred_lt {p i : ℕ} (hp : 2 ≤ p) (hi : i < p - 1) :
    spiralPredIndex (p - 1) i < p := by simp only [spiralPredIndex_apply]; split_ifs <;> omega
private theorem sp_cons_succ {p i : ℕ} (hp : 2 ≤ p) (hi : i < p - 1) :
    spiralPredIndex (p + 1) (i + 1) = spiralPredIndex (p - 1) i + 1 := by
  simp only [spiralPredIndex_apply, show i + 1 < (p + 1 + 1) / 2 ↔ i < (p - 1 + 1) / 2 by omega]
  split_ifs <;> omega
private theorem getElem?_cons_pos {α : Type*} (x : α) (L : List α) {k : ℕ} (hk : 0 < k) :
    (x :: L)[k]? = L[k - 1]? := by cases k with | zero => omega | succ _ => rfl
private theorem getElem?_rev_map {n i : ℕ} (P : List ℕ) (f : ℕ → ℕ) (hi : i < P.length)
    (h : P[i]? = some n) : ((P.map f).reverse)[P.length - 1 - i]? = some (f n) := by
  rw [List.getElem?_reverse (by rw [List.length_map]; omega), List.length_map,
    show P.length - 1 - (P.length - 1 - i) = i by omega, List.getElem?_map, h]; rfl
private theorem sp_rev {p i : ℕ} (hi : i < p - 1) :
    spiralPredIndex p (p - 1 - i) = p - 1 - spiralPredIndex (p - 1) i := by
  simp only [spiralPredIndex_apply, show p - 1 + 1 = p by omega]
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]; split_ifs <;> omega
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    split_ifs <;> omega
private theorem sp_step_out {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (o : BoxColor) :
    sPos a b o o = 0 :: (sPos b (a - 2) o.opp o).map (· + 1) ++ [a + b - 1] := by
  rw [sp_step ha hb, ite_t rfl, ite_t rfl, List.singleton_append]
private theorem sp_step_in {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (o : BoxColor) :
    sPos a b o o.opp = (sPos b (a - 2) o.opp o.opp).map (· + 1) := by
  rw [sp_step ha hb, ite_f (BoxColor.opp_ne_self o), ite_f (BoxColor.opp_ne_self o)]; simp
private theorem sp_last_in {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (o : BoxColor) :
    (sPos a b o o.opp)[b - 1]? = some (a + b - 2) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
  · rw [sp_1o (by omega), ite_f (BoxColor.opp_ne_self _), List.getElem?_range (by omega)]
    simp [Nat.add_comm]
  · rw [sp_step_in (by omega) hb, sp_0i (by omega), ite_t rfl, List.getElem?_map,
      List.getElem?_range (by omega)]; simp; omega
  · rw [sp_step_in (by omega) hb, List.getElem?_map]
    rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
    · rw [sp_1o (by omega), ite_t rfl]; simp; omega
    · rw [sp_step_out hb2 (by omega), BoxColor.opp_opp,
        List.getElem?_append_right (by simp [spLen_in]; omega),
        show (0 :: (sPos (a - 2) (b - 2) o o.opp).map (· + 1)).length = b - 1 by
          simp [spLen_in]; omega, Nat.sub_self]; simp; omega
private def spVal (a b r : ℕ) : ℕ :=
  if a ≤ 1 then spiralPredIndex (b - 1) r
  else if a = 2 then if r = 0 then b + 1 else 1 + spiralPredIndex (b - 1) (r - 1)
  else if r = 0 then a + b - 1 else if r + 3 = a + b then 0 else 1 + spVal b (a - 2) (r - 1)
termination_by a + b decreasing_by omega
private theorem spVal_lt (a b r : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r + 2 < a + b) :
    spVal a b r < a + b := by
  rw [spVal]; split_ifs <;> try omega
  · have := sp_pred_lt (i := r) (by omega : 2 ≤ b) (by omega); omega
  · have := sp_pred_lt (by omega : 2 ≤ b) (by omega : r - 1 < b - 1); omega
  · have := spVal_lt b (a - 2) (r - 1) (by omega) (by omega) (by omega); omega
termination_by a + b decreasing_by omega
private theorem spVal_anti (a b r₁ r₂ : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h₁₂ : r₁ < r₂)
    (hr₂ : r₂ + 2 < a + b) : spVal a b r₂ < spVal a b r₁ := by
  rw [spVal]; conv_rhs => rw [spVal]
  split_ifs <;> try omega
  · exact spiralPredIndex_anti h₁₂ (by omega)
  · have := sp_pred_lt (by omega : 2 ≤ b) (by omega : r₂ - 1 < b - 1); omega
  · exact Nat.add_lt_add_left (spiralPredIndex_anti (by omega) (by omega)) 1
  · have := spVal_lt b (a - 2) (r₂ - 1) (by omega) (by omega) (by omega); omega
  · exact Nat.add_lt_add_left (spVal_anti b (a - 2) (r₁ - 1) (r₂ - 1) (by omega) (by omega)
      (by omega) (by omega)) 1
termination_by a + b decreasing_by omega
private theorem sp_pred (a b r : ℕ) (o c : BoxColor) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r + 2 < a + b)
    (hc_eq : scAux a b o r = c) :
    ∃ i < (sPos a b o c).length - 1, (sPos a b o c)[i]? = some r ∧
      (i = 0 → r = 0 ∨ (c = o.opp ∧ r = 1)) ∧
      (sPos a b o c)[spiralPredIndex ((sPos a b o c).length - 1) i]? = some (spVal a b r) := by
  rcases (by omega : a = 1 ∨ (2 ≤ a ∧ r = 0) ∨ (a = 2 ∧ 0 < r) ∨ (3 ≤ a ∧ 0 < r)) with
    rfl | ⟨hO2, rfl⟩ | ⟨rfl, hr0⟩ | ⟨hO3, hr0⟩
  · rw [show c = o.opp by rw [← hc_eq, scAux_1o (by omega), ite_f (by omega)],
      sp_1o (by omega), ite_f (BoxColor.opp_ne_self _), spVal, ite_t (by omega)]
    exact ⟨r, by simp; omega, List.getElem?_range (by omega), Or.inl, by
      rw [List.length_range, List.getElem?_range (sp_pred_lt (by omega) (by omega))]⟩
  · rw [show c = o by rw [← hc_eq, scAux_step hO2 hb, ite_t (Or.inl rfl)]]
    refine ⟨0, by rw [spLen_out]; omega, by rw [sp_step_out hO2 hb]; rfl, fun _ ↦ Or.inl rfl, ?_⟩
    rw [spLen_out, sp0 hO2, sp_step_out hO2 hb, List.getElem?_append_right
      (by simp [spLen_opp]; omega), show spVal a b 0 = a + b - 1 by rw [spVal]; split_ifs <;> omega]
    simp [spLen_opp, show a - 1 - (a - 2 + 1) = 0 by omega]
  · rw [show c = o.opp by rw [← hc_eq, scAux_step (by omega) hb, ite_f (by omega),
        scAux_0i (by omega)], spVal, ite_f (by omega), ite_t rfl, ite_f (by omega),
      sp_step_in (by omega) hb, sp_0i (by omega), ite_t rfl]
    have hsp := sp_pred_lt (by omega : 2 ≤ b) (by omega : r - 1 < b - 1)
    refine ⟨r - 1, by simp; omega, ?_, fun _ ↦ Or.inr ⟨rfl, by omega⟩, ?_⟩
    · rw [List.getElem?_map, List.getElem?_range (by omega)]; simp; omega
    · rw [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range hsp]
      simp [Nat.add_comm 1]
  · have hO2 : 2 ≤ a := by omega
    rw [spVal, ite_f (by omega), ite_f (by omega : a ≠ 2), ite_f (by omega)]
    by_cases hrtop : r + 3 = a + b
    · have hc : c = o := by
        rw [← hc_eq, scAux_step hO2 hb, ite_f (by omega), show r - 1 = b + (a - 2) - 2 by omega]
        simpa [BoxColor.opp_opp] using scAux_bot2 hb (by omega : 1 ≤ a - 2) o.opp
      have hl := sp_last_in hb (by omega : 1 ≤ a - 2) o.opp; rw [BoxColor.opp_opp] at hl
      rw [hc]; refine ⟨a - 2, by rw [spLen_out]; omega, ?_, fun _ ↦ by omega, ?_⟩
      · rw [sp_step_out hO2 hb, List.getElem?_append_left (by simp [spLen_opp]),
          getElem?_cons_pos _ _ (by omega), List.getElem?_map, hl]; simp; omega
      · rw [spLen_out, show a - 1 = (a - 2) + 1 by omega, sp_succ_self (by omega),
          sp_step_out hO2 hb]; simp [ite_t hrtop]
    · obtain ⟨i', hi', hget', hi0', hpred'⟩ := sp_pred b (a - 2) (r - 1) o.opp c hb (by omega)
        (by omega) (by rw [← hc_eq, scAux_step hO2 hb, ite_f (by omega)])
      rw [ite_f hrtop]
      rcases (by cases o <;> cases c <;> simp : c = o ∨ c = o.opp) with hco | hco <;>
        rw [hco] at hi' hget' hi0' hpred' ⊢
      · have hL : (sPos b (a - 2) o.opp o).length = a - 2 := spLen_opp
        have hsp := sp_pred_lt (by omega) hi'
        refine ⟨i' + 1, by simp [spLen_out]; omega, ?_, fun _ ↦ by omega, ?_⟩
        · rw [sp_step_out hO2 hb, List.getElem?_append_left (by simp; omega),
            List.getElem?_cons_succ, List.getElem?_map, hget']; simp; omega
        · rw [spLen_out, show a - 1 = (sPos b (a - 2) o.opp o).length + 1 by omega,
            sp_cons_succ (by omega) hi', sp_step_out hO2 hb,
            List.getElem?_append_left (by rw [List.length_cons, List.length_map]; omega),
            List.getElem?_cons_succ, List.getElem?_map, hpred']; simp [Nat.add_comm 1]
      · rw [spLen_out] at hi' hpred'
        refine ⟨i', by rw [spLen_in]; exact hi', ?_, fun h ↦ (hi0' h).elim
            (fun _ ↦ Or.inr ⟨rfl, by omega⟩) fun ⟨he, _⟩ ↦ absurd he (BoxColor.opp_ne_self _).symm,
          ?_⟩
        · rw [sp_step_in hO2 hb, List.getElem?_map, hget']; simp; omega
        · rw [spLen_in, sp_step_in hO2 hb, List.getElem?_map, hpred']; simp [Nat.add_comm 1]
termination_by a + b decreasing_by omega
private theorem map_fst_cCol {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (c : BoxColor)
    (j : ℕ) (f : ℕ → BoxColor) (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = f r) :
    (cCol μ col c j).map (·.1.1) = (List.range (μ.colLen j)).filter (fun r ↦ f r = c) := by
  rw [cCol, colorColCells_def, List.filter_map, List.map_map, show List.range (μ.colLen j) =
    (List.finRange (μ.colLen j)).map Fin.val from List.ext_getElem (by simp) fun i _ _ ↦ by simp,
    List.filter_map]
  exact congrArg (List.map Fin.val) (List.filter_congr fun r _ ↦ by simp [hf r.val r.isLt])
private theorem getElem_eq_of_some {α : Type*} {L : List α} {i : ℕ} {x : α} (hi : i < L.length)
    (h : L[i]? = some x) : L[i] = x := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h
private theorem pred_of_unsl {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j r x : ℕ} (i : ℕ) {L : List ℕ} (hU : (cUnsl μ col c j).map (·.1.1) = L)
    (hr : r < μ.colLen j) (hi0 : 0 < i) (hi : i < L.length) (hri : L[i]? = some r)
    (hx : L[spiralPredIndex L.length i]? = some x) :
    ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell r j hr)).1 = (x, j) := by
  set U := cUnsl μ col c j; have hlenU : U.length = L.length := by rw [← hU, List.length_map]
  have hiU : i < U.length := by omega
  have hinv := colorCellCycle_inv_unslashed_pos hi0 hiU; have hsp := spiralPredIndex_lt hi0 hiU
  rw [show U[i]'hiU = cell r j hr from Subtype.ext (Prod.ext ((fst_get_map hU hiU).trans
    (getElem_eq_of_some hi hri)) (snd_of_mem_colorUnslashedCells (List.getElem_mem hiU)))] at hinv
  refine Prod.ext ?_ (hinv ▸ snd_of_mem_colorUnslashedCells (List.getElem_mem hsp))
  rw [hinv, fst_get_map hU hsp, getElem_eq_of_some (hlenU ▸ hsp) (hlenU ▸ hx)]
private theorem pred_of_sl {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j r x : ℕ} (i : ℕ) {L : List ℕ} (hL : (cCol μ col c j).map (·.1.1) = L)
    (hsl : IsSlashedCol μ (colorFiber μ col c) j) (hleft : i = 0 → ∀ k < j, cCol μ col c k = [])
    (hr : r < μ.colLen j) (hi : i < L.length - 1) (hri : L[i]? = some r)
    (hx : L[spiralPredIndex (L.length - 1) i]? = some x) :
    ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell r j hr)).1 = (x, j) := by
  by_cases hi0 : i = 0
  · subst hi0; set C := cCol μ col c j; have hne := colorColCells_ne_nil_of_slashed hsl
    have hCpos : 0 < C.length := List.length_pos_iff.mpr hne
    have hlenC : C.length = L.length := by rw [← hL, List.length_map]
    have hinv := colorCellCycle_inv_top_first_of_slashed hsl (hleft rfl) fun k hk hslk ↦
      colorColCells_ne_nil_of_slashed hslk (hleft rfl k hk)
    rw [show C[0]'hCpos = cell r j hr from Subtype.ext (Prod.ext ((fst_get_map hL hCpos).trans
      (getElem_eq_of_some (by omega) hri)) (mem_colorColCells.mp (List.getElem_mem _)).2)] at hinv
    refine Prod.ext ?_ (hinv ▸ (mem_colorColCells.mp (List.getLast_mem hne)).2)
    rw [hinv, List.getLast_eq_getElem hne, fst_get_map hL (Nat.sub_lt hCpos Nat.one_pos)]
    exact getElem_eq_of_some (by omega) (by rwa [hlenC, ← sp0 (by omega)])
  · have hU : (cUnsl μ col c j).map (·.1.1) = L.dropLast := by
      rw [cUnsl, colorUnslashedCells_def, ite_t hsl, List.map_dropLast, hL]
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0; have hsp := spiralPredIndex_lt hi_pos hi
    exact pred_of_unsl i hU hr hi_pos (by simp; omega)
      (by rwa [List.dropLast_eq_take, List.getElem?_take_of_lt hi])
      (by rwa [List.length_dropLast, List.dropLast_eq_take, List.getElem?_take_of_lt hsp])
private theorem pred_sPos_sl {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {j a b r r' : ℕ}
    {o c : BoxColor} (f : ℕ → ℕ) (hL : (cCol μ col c j).map (·.1.1) = (sPos a b o c).map f)
    (hsl : IsSlashedCol μ (colorFiber μ col c) j)
    (hleft : (r' = 0 ∨ c = o.opp ∧ r' = 1) → ∀ k < j, cCol μ col c k = [])
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr' : r' + 2 < a + b) (hc : scAux a b o r' = c)
    (hr : r < μ.colLen j) (hfr : f r' = r) :
    ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell r j hr)).1 = (f (spVal a b r'), j) := by
  obtain ⟨i, hi, hget, hi0, hsp⟩ := sp_pred a b r' o c ha hb hr' hc
  exact pred_of_sl i hL hsl (fun h0 ↦ hleft (hi0 h0)) hr (by simpa)
    (by rw [List.getElem?_map, hget]; simp [hfr])
    (by rw [List.length_map, List.getElem?_map, hsp]; rfl)
private theorem col_strict_anti {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j : ℕ) (g : ℕ → ℕ) {i₁ i₂ : ℕ} (hi₁ : i₁ < μ.colLen j)
    (hi₂ : i₂ < μ.colLen j) (hp : ∀ (r : ℕ) (hr : r < μ.colLen j), r = i₁ ∨ r = i₂ →
      ((colorCellCycle μ (colorFiber μ col (col (cell r j hr))))⁻¹ (cell r j hr)).1 = (g r, j))
    (hanti : g i₂ < g i₁) : colorPermutedTableau Q.toTableau col (cell i₁ j hi₁) <
      colorPermutedTableau Q.toTableau col (cell i₂ j hi₂) := by
  have h1 := hp i₁ hi₁ (Or.inl rfl); have h2 := hp i₂ hi₂ (Or.inr rfl)
  exact colorPermutedTableau_lt_of_pred_same_col_lt Q (by rw [h1, h2]) (by rw [h1, h2]; exact hanti)
private theorem col_strict_spiral_aux {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j nBlue nRed : ℕ) (outside : BoxColor)
    (hn : nBlue + nRed = μ.colLen j) (hB : 2 ≤ nBlue) (hR : 2 ≤ nRed)
    (hcol : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = spiralColor nBlue nRed outside r)
    (hB_right : ∃ j' > j, cCol μ col .blue j' ≠ []) (hR_right : ∃ j' > j, cCol μ col .red j' ≠ [])
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ + 2 < μ.colLen j)
    (hleft : i₁ ≤ 1 → (∀ k < j, cCol μ col .blue k = []) ∧ (∀ k < j, cCol μ col .red k = [])) :
    colorPermutedTableau Q.toTableau col (cell i₁ j (by omega)) <
      colorPermutedTableau Q.toTableau col (cell i₂ j (by omega)) := by
  set a := outside.choose nBlue nRed; set b := outside.choose nRed nBlue
  have hOut2 : 2 ≤ a := by cases outside <;> simp [a] <;> omega
  have hIn2 : 2 ≤ b := by cases outside <;> simp [b] <;> omega
  have hsum : a + b = μ.colLen j := by rw [← hn]; exact choose_add_swap outside nBlue nRed
  refine col_strict_anti Q col j (spVal a b) (by omega) (by omega) (fun r hr hmem ↦ ?_)
    (spVal_anti a b i₁ i₂ (by omega) (by omega) hi₁₂ (by omega))
  set c := scAux a b outside r; rw [hcol r hr, show spiralColor nBlue nRed outside r = c from rfl]
  have hL : (cCol μ col c j).map (·.1.1) = (sPos a b outside c).map id := by
    rw [List.map_id, map_fst_cCol col c j (spiralColor nBlue nRed outside) hcol, sPos, hsum]; rfl
  have hsl : IsSlashedCol μ (colorFiber μ col c) j := isSlashedCol_iff.mpr
    ⟨by rw [← List.length_map (·.1.1), hL, List.length_map, sp_len]; cases c <;> cases outside <;>
        simp <;> omega, by cases c <;> [exact hB_right; exact hR_right]⟩
  exact pred_sPos_sl id hL hsl (fun h0 k hk ↦ by
    obtain ⟨hBl, hRl⟩ := hleft (by
      rcases hmem with rfl | rfl <;> rcases h0 with _ | ⟨_, _⟩ <;> omega)
    cases c <;> [exact hBl k hk; exact hRl k hk]) (by omega) (by omega)
    (by rcases hmem with rfl | rfl <;> omega) rfl hr rfl
/-- Column strictness in `colorPermutedTableau` for interior rows `2 ≤ i₁ < i₂ < μ.colLen j - 2`
of a `spiralColor`-colored column when both colors appear after `j`. -/
theorem colorPermutedTableau_col_strict_spiral_mid {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j nBlue nRed : ℕ) (outside : BoxColor)
    (hn : nBlue + nRed = μ.colLen j) (hB : 2 ≤ nBlue) (hR : 2 ≤ nRed)
    (hcol : ∀ (r : ℕ) (hr : r < μ.colLen j),
      col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = spiralColor nBlue nRed outside r)
    (hB_right : ∃ j' > j, colorColCells μ (colorFiber μ col .blue) j' ≠ [])
    (hR_right : ∃ j' > j, colorColCells μ (colorFiber μ col .red) j' ≠ [])
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₁₂ : i₁ < i₂) (hi₂ : i₂ + 2 < μ.colLen j) :
    colorPermutedTableau Q.toTableau col ⟨(i₁, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ <
      colorPermutedTableau Q.toTableau col
        ⟨(i₂, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ :=
  col_strict_spiral_aux Q col j nBlue nRed outside hn hB hR hcol hB_right hR_right hi₁₂ hi₂
    fun h ↦ by omega
/-- Non-slashed column strictness in `colorPermutedTableau` for `0 ≤ i₁ < i₂ < μ.colLen j - 2`
of a `spiralColor`-colored column when neither color precedes `j` and both follow `j`. -/
theorem colorPermutedTableau_col_strict_spiral {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j nBlue nRed : ℕ) (outside : BoxColor)
    (hn : nBlue + nRed = μ.colLen j) (hB : 2 ≤ nBlue) (hR : 2 ≤ nRed)
    (hcol : ∀ (r : ℕ) (hr : r < μ.colLen j),
      col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = spiralColor nBlue nRed outside r)
    (hB_left : ∀ k < j, colorColCells μ (colorFiber μ col .blue) k = [])
    (hR_left : ∀ k < j, colorColCells μ (colorFiber μ col .red) k = [])
    (hB_right : ∃ j' > j, colorColCells μ (colorFiber μ col .blue) j' ≠ [])
    (hR_right : ∃ j' > j, colorColCells μ (colorFiber μ col .red) j' ≠ [])
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ + 2 < μ.colLen j) :
    colorPermutedTableau Q.toTableau col ⟨(i₁, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ <
      colorPermutedTableau Q.toTableau col
        ⟨(i₂, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ :=
  col_strict_spiral_aux Q col j nBlue nRed outside hn hB hR hcol hB_right hR_right hi₁₂ hi₂
    fun _ ↦ ⟨hB_left, hR_left⟩
/-- Column strictness in `colorPermutedTableau` for rows `1 ≤ i₁ < i₂ < μ.colLen j - 1` of a
mixing column (`constr:nice`). -/
theorem colorPermutedTableau_col_strict_mixing {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j nBlue nRed : ℕ) (outside : BoxColor)
    (hn : nBlue + nRed + 1 = μ.colLen j) (hOut : 1 ≤ outside.choose nBlue nRed)
    (hcol0 : ∀ h0 : 0 < μ.colLen j,
      col ⟨(0, j), YoungDiagram.mem_iff_lt_colLen.mpr h0⟩ = outside.opp)
    (hcol : ∀ (r : ℕ) (_hr : 1 ≤ r) (hr' : r < μ.colLen j), col
      ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr'⟩ = spiralColor nBlue nRed outside (r - 1))
    (hOut_left : ∀ k < j, colorColCells μ (colorFiber μ col outside) k = [])
    (hOut_right : ∃ j' > j, colorColCells μ (colorFiber μ col outside) j' ≠ [])
    (hIn_right : ∀ j' > j, colorColCells μ (colorFiber μ col outside.opp) j' = [])
    {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₁₂ : i₁ < i₂) (hi₂ : i₂ + 1 < μ.colLen j) :
    colorPermutedTableau Q.toTableau col ⟨(i₁, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ <
      colorPermutedTableau Q.toTableau col
        ⟨(i₂, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := by
  set a := outside.choose nBlue nRed; set b := outside.choose nRed nBlue
  have hn' : a + b + 1 = μ.colLen j := by rw [choose_add_swap]; exact hn
  have hL_split : ∀ c, (cCol μ col c j).map (·.1.1) =
      (if c = outside.opp then [0] else []) ++ (sPos a b outside c).map (· + 1) := fun c ↦ by
    rw [map_fst_cCol col c j (fun r ↦ if r = 0 then outside.opp else scAux a b outside (r - 1))
      fun r hr ↦ by cases r with | zero => simp [hcol0 hr] | succ r => exact hcol _ (by omega) hr,
      show μ.colLen j = a + b + 1 by omega, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    by_cases h : c = outside.opp <;> simp [h, Ne.symm, sPos, Function.comp_def]
  have hL_out : (cCol μ col outside j).map (·.1.1) = (sPos a b outside outside).map (· + 1) := by
    rw [hL_split, ite_f (BoxColor.opp_ne_self outside).symm, List.nil_append]
  have hU_in : (cUnsl μ col outside.opp j).map (·.1.1) =
      0 :: (sPos a b outside outside.opp).map (· + 1) := by
    rw [cUnsl, colorUnslashedCells_def, ite_f fun h ↦ by
      obtain ⟨_, j', hj', hne⟩ := isSlashedCol_iff.mp h; exact hne (hIn_right j' hj'), hL_split]
    simp
  have hbnd : ∀ {r}, r = i₁ ∨ r = i₂ → 1 ≤ r ∧ r + 1 < μ.colLen j := fun h ↦ by
    rcases h with rfl | rfl <;> omega
  rcases Nat.eq_zero_or_pos b with hb0 | hI1
  · have ha2 : 2 ≤ a := by omega
    rw [hb0, sp_0i (by omega) outside outside, ite_t rfl] at hL_out
    have hsl := isSlashedCol_iff.mpr
      ⟨by rw [← List.length_map (·.1.1), hL_out, List.length_map, List.length_range]; exact ha2,
        hOut_right⟩
    refine col_strict_anti Q col j (fun r ↦ 1 + spiralPredIndex (a - 1) (r - 1))
      (by omega) (by omega) (fun r hr hmem ↦ ?_)
      (Nat.add_lt_add_left (spiralPredIndex_anti (by omega) (by omega)) 1)
    obtain ⟨hr1, hr2⟩ := hbnd hmem; have hsp := sp_pred_lt ha2 (by omega : r - 1 < a - 1)
    rw [hcol r hr1 hr, show spiralColor nBlue nRed outside (r - 1) = outside from by
        rw [spiralColor, show outside.choose nRed nBlue = 0 from hb0, scAux_0i (by omega)]]
    exact pred_of_sl (r - 1) hL_out hsl (fun _ ↦ hOut_left) hr (by simp; omega)
      (by rw [List.getElem?_map, List.getElem?_range (by omega)]; simp; omega) (by
        rw [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range hsp]
        simp [Nat.add_comm 1])
  · let g : ℕ → ℕ := fun r ↦ if r + 2 = μ.colLen j then 0 else 1 + spVal a b (r - 1)
    refine col_strict_anti Q col j g (by omega) (by omega) (fun r hr hmem ↦ ?_) (by
      dsimp only [g]; split_ifs <;> try omega
      have := spVal_anti a b (i₁ - 1) (i₂ - 1) hOut hI1 (by omega) (by omega); omega)
    obtain ⟨hr1, hr2⟩ := hbnd hmem; by_cases hr_bot : r + 2 = μ.colLen j
    · rw [hcol r hr1 hr, show spiralColor nBlue nRed outside (r - 1) = outside.opp from by
        simpa [spiralColor, show a + b - 2 = r - 1 by omega] using scAux_bot2 hOut hI1 outside]
      simpa [g, hr_bot] using pred_of_unsl b hU_in hr hI1 (by simp [spLen_in])
        (by rw [getElem?_cons_pos _ _ hI1, List.getElem?_map, sp_last_in hOut hI1 outside]
            simp; omega)
        (by rw [List.length_cons, List.length_map, spLen_in, sp_succ_self hI1]; rfl)
    · rcases (by cases h : scAux a b outside (r - 1) <;> cases outside <;> simp_all :
        scAux a b outside (r - 1) = outside ∨ scAux a b outside (r - 1) = outside.opp) with
        hc_out | hc_opp
      · have ha2 : 2 ≤ a := by
          by_contra hlt; rw [show a = 1 by omega, scAux_1o (by omega), ite_f (by omega)] at hc_out
          exact BoxColor.opp_ne_self _ hc_out
        have hsl := isSlashedCol_iff.mpr
          ⟨by rw [← List.length_map (·.1.1), hL_out, List.length_map, spLen_out]; exact ha2,
            hOut_right⟩
        rw [hcol r hr1 hr, show spiralColor nBlue nRed outside (r - 1) = outside from hc_out,
          pred_sPos_sl (· + 1) hL_out hsl (fun _ ↦ hOut_left) hOut hI1 (by omega) hc_out hr
            (by omega)]; simp [g, hr_bot, Nat.add_comm 1]
      · obtain ⟨i, hi, hget, _, hsp⟩ := sp_pred a b (r - 1) outside outside.opp hOut hI1
          (by omega) hc_opp
        rw [hcol r hr1 hr, show spiralColor nBlue nRed outside (r - 1) = outside.opp from hc_opp]
        simpa [g, hr_bot, Nat.add_comm 1] using pred_of_unsl (i + 1) hU_in hr (Nat.succ_pos i)
          (by simp [spLen_in] at hi ⊢; omega)
          (by rw [List.getElem?_cons_succ, List.getElem?_map, hget]; simp; omega)
          (by rw [List.length_cons, List.length_map,
                sp_cons_succ (by rw [spLen_in] at hi ⊢; omega) hi,
                List.getElem?_cons_succ, List.getElem?_map, hsp]; rfl)
/-- Column strictness in `colorPermutedTableau` for rows `2 ≤ i₁ < i₂ < μ.colLen j` of an
unslashed column colored with `upsideDownSpiralColor` (Construction 4.12(2a)). -/
theorem colorPermutedTableau_col_strict_upsideDownSpiral {μ : YoungDiagram}
    (Q : StandardYoungTableau μ) (col : ↥μ.cells → BoxColor) (j nBlue nRed : ℕ)
    (outside : BoxColor) (hn : nBlue + nRed = μ.colLen j) (hB : 1 ≤ nBlue) (hR : 1 ≤ nRed)
    (hcol : ∀ (r : ℕ) (hr : r < μ.colLen j), col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ =
      upsideDownSpiralColor nBlue nRed outside r)
    (hB_right : ∀ j' > j, colorColCells μ (colorFiber μ col .blue) j' = [])
    (hR_right : ∀ j' > j, colorColCells μ (colorFiber μ col .red) j' = [])
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen j) :
    colorPermutedTableau Q.toTableau col ⟨(i₁, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ <
      colorPermutedTableau Q.toTableau col
        ⟨(i₂, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := by
  set a := outside.choose nBlue nRed; set b := outside.choose nRed nBlue
  have hn' : a + b = μ.colLen j := by rw [choose_add_swap]; exact hn
  have hOut : 1 ≤ a := by cases outside <;> simp [a] <;> omega
  have hIn : 1 ≤ b := by cases outside <;> simp [b] <;> omega
  have hcol' : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) =
      scAux a b outside (μ.colLen j - 1 - r) :=
    fun r hr ↦ by rw [hcol r hr, upsideDownSpiralColor_apply, spiralColor, hn]
  have hnosl : ∀ c, ¬ IsSlashedCol μ (colorFiber μ col c) j := fun c h ↦ by
    obtain ⟨_, j', hj', hne⟩ := isSlashedCol_iff.mp h
    cases c <;> [exact hne (hB_right j' hj'); exact hne (hR_right j' hj')]
  have hU_eq : ∀ c, (cUnsl μ col c j).map (·.1.1) =
      ((sPos a b outside c).map (μ.colLen j - 1 - ·)).reverse := fun c ↦ by
    rw [cUnsl, colorUnslashedCells_def, ite_f (hnosl c), map_fst_cCol col c j _ hcol',
      show List.range (μ.colLen j) = ((List.range (a + b)).map (μ.colLen j - 1 - ·)).reverse from
        List.ext_getElem (by simp [hn']) fun k hk _ ↦ by
          simp only [List.length_range] at hk; simp; omega,
      List.filter_reverse, List.filter_map]; congr 2; rw [sPos]
    exact List.filter_congr fun k hk ↦ by
      have := List.mem_range.mp hk; dsimp only [Function.comp_def]
      rw [show μ.colLen j - 1 - (μ.colLen j - 1 - k) = k by omega]
  refine col_strict_anti Q col j (fun r ↦ μ.colLen j - 1 - spVal a b (μ.colLen j - 1 - r))
    (by omega) (by omega) (fun r hr hmem ↦ ?_) (by
      have := spVal_lt a b (μ.colLen j - 1 - i₂) hOut hIn (by omega)
      have := spVal_anti a b (μ.colLen j - 1 - i₂) (μ.colLen j - 1 - i₁) hOut hIn
        (by omega) (by omega); omega)
  have hr2 : 2 ≤ r := by rcases hmem with rfl | rfl <;> omega
  set r' := μ.colLen j - 1 - r; set c := scAux a b outside r'; rw [hcol' r hr]
  obtain ⟨i, hi, hget, _, hsp⟩ := sp_pred a b r' outside c hOut hIn (by omega) rfl
  have hP : 2 ≤ (sPos a b outside c).length := by omega
  exact pred_of_unsl ((sPos a b outside c).length - 1 - i) (hU_eq c) hr (by omega)
    (by simp only [List.length_reverse, List.length_map]; omega)
    (by rw [getElem?_rev_map _ _ (by omega) hget]; simp [r']; omega)
    (by rw [List.length_reverse, List.length_map, sp_rev hi]
        exact getElem?_rev_map _ _ (sp_pred_lt hP hi) hsp)

end Papers.arxiv_2412_18058
