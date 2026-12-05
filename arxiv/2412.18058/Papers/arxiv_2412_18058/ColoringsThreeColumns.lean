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

/-!
# Three-Column $\alpha$-Colorings: Shared Helpers and Nice Regime (Construction 4.4)

Formalizes shared three-column arrow-tour helpers and Construction 4.4 / Lemma 4.5
(`niceColoring`, `lemma_nice`, `mem_attainableShapes_of_nice`) of `arXiv:2412.18058v1`
(`main.tex:864-905`) under standard Lean axioms
inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.colSum`: prefix sum of column lengths of a Young diagram.
- `Papers.arxiv_2412_18058.mono_col_strict`,
  `Papers.arxiv_2412_18058.mono_adj_row_strict`: column and adjacent-row strictness for
  monochromatic columns in `colorPermutedTableau`.
- `Papers.arxiv_2412_18058.niceColoring`: Construction 4.4 ($\lambda'_1 < \alpha_2 <
  n - \lambda_1 + \lambda_2$).
- `Papers.arxiv_2412_18058.lemma_nice`: Lemma 4.5.
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_nice`: attainability of $\lambda \in
  \mathcal{B}_\alpha$ in the intermediate three-column regime via Lemma 4.2.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Shared helpers for three-column $\alpha$-colorings -/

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
private theorem cell_ne_of_fst_ne {μ : YoungDiagram} {r₁ r₂ j : ℕ}
    {h₁ : r₁ < μ.colLen j} {h₂ : r₂ < μ.colLen j} (hne : r₁ ≠ r₂) :
    cell r₁ j h₁ ≠ cell r₂ j h₂ := fun h ↦ hne (congrArg (fun u : ↥μ.cells ↦ u.1.1) h)

/-- Row strictness of a `YoungTableau μ` from adjacent horizontal inequalities `(i,j) < (i,j+1)`. -/
theorem row_strict_of_adj {μ : YoungDiagram} {t : YoungTableau μ}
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

/-- Column strictness of `t : YoungTableau μ` from adjacent `(i, j) < (i + 1, j)`. -/
theorem col_strict_of_adj {μ : YoungDiagram} {t : YoungTableau μ}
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

/-- Sum of the first `j` column lengths of a Young diagram `μ`. -/
@[expose] def colSum (μ : YoungDiagram) (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, μ.colLen k
/-- Defining equation for `colSum`. -/
theorem colSum_def (μ : YoungDiagram) (j : ℕ) :
    colSum μ j = ∑ k ∈ Finset.range j, μ.colLen k := by rfl
/-- `colSum μ 0 = 0`. -/
@[simp, grind =] theorem colSum_zero (μ : YoungDiagram) : colSum μ 0 = 0 := by simp [colSum]
/-- Recurrence `colSum μ (j + 1) = colSum μ j + μ.colLen j`. -/
theorem colSum_succ (μ : YoungDiagram) (j : ℕ) :
    colSum μ (j + 1) = colSum μ j + μ.colLen j := by simp [colSum, Finset.sum_range_succ]
/-- Monotonicity of `colSum μ` in the column bound `j`. -/
theorem colSum_mono (μ : YoungDiagram) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    colSum μ j₁ ≤ colSum μ j₂ := Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- `colSum μ (μ.rowLen 0) = μ.card`. -/
theorem colSum_rowLen_zero (μ : YoungDiagram) : colSum μ (μ.rowLen 0) = μ.card := by
  have hlist : ((List.range (μ.rowLen 0)).map μ.colLen).sum = colSum μ (μ.rowLen 0) := by
    rw [colSum]; generalize μ.rowLen 0 = m
    induction m with | zero => simp | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hlen : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
    rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
  rw [← hlist, hlen, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]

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
  rw [← colSum_rowLen_zero, colSum]
  exact (by simp : μ.rowLen 0 = ∑ _k ∈ Finset.range (μ.rowLen 0), 1).trans_le
    (Finset.sum_le_sum fun k hk ↦ colLen_pos_of_lt_rowLen_zero (Finset.mem_range.mp hk))
private theorem sum_range_split (g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.range a, g k) + ∑ k ∈ Finset.Ico a b, g k = ∑ k ∈ Finset.range b, g k := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega

/-- `colSum μ (μ.rowLen 1) = μ.card - μ.rowLen 0 + μ.rowLen 1`. -/
theorem colSum_rowLen_one (μ : YoungDiagram) :
    colSum μ (μ.rowLen 1) = μ.card - μ.rowLen 0 + μ.rowLen 1 := by
  have hr10 := μ.rowLen_anti 0 1 (Nat.zero_le 1); have hr0c := rowLen_zero_le_card μ
  have hsplit := sum_range_split μ.colLen hr10
  have htail : ∑ k ∈ Finset.Ico (μ.rowLen 1) (μ.rowLen 0), μ.colLen k = μ.rowLen 0 - μ.rowLen 1 :=
    (Finset.sum_congr rfl fun k hk ↦ colLen_eq_one_of_ge_rowLen_one
      (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).trans (by simp)
  change colSum μ (μ.rowLen 1) + _ = colSum μ (μ.rowLen 0) at hsplit
  rw [colSum_rowLen_zero, htail] at hsplit; omega

/-- Column-by-column cardinality formula for `colorFiber μ (fun u ↦ f u.1.1 u.1.2) c`. -/
theorem card_colorFiber_eq_sum (μ : YoungDiagram) (f : ℕ → ℕ → BoxColor) (c : BoxColor) :
    (colorFiber μ (fun u ↦ f u.1.1 u.1.2) c).card = ∑ j ∈ Finset.range (μ.rowLen 0),
      ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = c)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u : ↥μ.cells ↦ u.1.2)
    (t := Finset.range (μ.rowLen 0)) fun u _ ↦ Finset.mem_range.mpr
      ((YoungDiagram.mem_iff_lt_rowLen.mp (show (u.1.1, u.1.2) ∈ μ from u.2)).trans_le
        (μ.rowLen_anti 0 u.1.1 (Nat.zero_le _)))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.card_bij (fun u _ ↦ u.1.1)
    (fun u hu ↦ by simp only [Finset.mem_filter, mem_colorFiber, Finset.mem_range] at hu ⊢
                   exact ⟨YoungDiagram.mem_iff_lt_colLen.mp (hu.2 ▸ u.2), hu.2 ▸ hu.1⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      simp only [Finset.mem_filter] at hu₁ hu₂
      exact Subtype.ext (Prod.ext heq (hu₁.2.trans hu₂.2.symm)))
    (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨cell r j hr.1, by simp [hr.2], rfl⟩)

private theorem eq_cell_of_snd {μ : YoungDiagram} {u : ↥μ.cells} {j : ℕ} (hj : u.1.2 = j) :
    ∃ hr : u.1.1 < μ.colLen j, cell u.1.1 j hr = u :=
  ⟨YoungDiagram.mem_iff_lt_colLen.mp (hj ▸ u.2), Subtype.ext (Prod.ext rfl hj.symm)⟩

/-- `colorColCells μ (colorFiber μ col c) j = []` iff no cell in column `j` has color `c`. -/
theorem colorColCells_eq_nil_iff {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j : ℕ} : colorColCells μ (colorFiber μ col c) j = [] ↔
      ∀ (r : ℕ) (hr : r < μ.colLen j),
        col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ ≠ c := by
  refine ⟨fun h r hr hcol ↦ ?_, fun h ↦ List.eq_nil_iff_forall_not_mem.mpr fun u hu ↦ ?_⟩
  · have hm : cell r j hr ∈ cCol μ col c j := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcol, rfl⟩
    rw [cCol] at hm; rw [h] at hm; exact List.not_mem_nil hm
  · obtain ⟨hcol, hj⟩ := mem_colorColCells.mp hu; obtain ⟨hr, hu_eq⟩ := eq_cell_of_snd hj
    exact h u.1.1 hr ((congrArg col hu_eq).trans (mem_colorFiber.mp hcol))

/-- A cell `(r, j)` of color `c` witnesses `colorColCells μ (colorFiber μ col c) j ≠ []`. -/
theorem colorColCells_ne_nil_of_cell {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {r j : ℕ} (hr : r < μ.colLen j)
    (hcol : col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c) :
    colorColCells μ (colorFiber μ col c) j ≠ [] := fun h ↦ colorColCells_eq_nil_iff.mp h r hr hcol

/-- Singleton characterization of `colorColCells μ (colorFiber μ col c) j`. -/
theorem colorColCells_eq_singleton {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {r j : ℕ} (hr : r < μ.colLen j)
    (hcol : col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (huniq : ∀ (r' : ℕ) (hr' : r' < μ.colLen j),
      col ⟨(r', j), YoungDiagram.mem_iff_lt_colLen.mpr hr'⟩ = c → r' = r) :
    colorColCells μ (colorFiber μ col c) j =
      [⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩] := by
  have hnd : (cCol μ col c j).Nodup := nodup_colorColCells μ (colorFiber μ col c) j
  have hmem : ∀ u, u ∈ cCol μ col c j ↔ u = cell r j hr := fun u ↦ by
    rw [mem_colorColCells, mem_colorFiber]
    exact ⟨fun ⟨hc, hj⟩ ↦ let ⟨hru, hu_eq⟩ := eq_cell_of_snd hj
        Subtype.ext (Prod.ext (huniq u.1.1 hru ((congrArg col hu_eq).trans hc)) hj),
      fun h ↦ h ▸ ⟨hcol, rfl⟩⟩
  cases hL : cCol μ col c j with
  | nil => exact absurd hL (colorColCells_ne_nil_of_cell hr hcol)
  | cons x xs =>
    have hx := (hmem x).mp (by rw [hL]; simp)
    cases xs with
    | nil => rw [← cCol, hL, hx]
    | cons y _ =>
      have hy := (hmem y).mp (by rw [hL]; simp)
      rw [hL, hx, hy, List.nodup_cons] at hnd; exact absurd (by simp) hnd.1

private theorem cCol_mono {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ}
    (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = c) :
    cCol μ col c j = (List.finRange (μ.colLen j)).map fun r ↦ cell r.val j r.isLt := by
  rw [cCol, colorColCells_def, List.filter_eq_self]; intro u hu
  rw [List.mem_map] at hu; obtain ⟨r, _, rfl⟩ := hu; simp [hmono r.val r.isLt]

/-- Length of `colorColCells μ (colorFiber μ col c) j` when column `j` is monochromatic `c`. -/
theorem length_colorColCells_mono {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j : ℕ} (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j),
      col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c) :
    (colorColCells μ (colorFiber μ col c) j).length = μ.colLen j := by
  rw [show colorColCells μ (colorFiber μ col c) j = cCol μ col c j from rfl, cCol_mono hmono]; simp

private theorem getElem_cCol_mono {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j r : ℕ} (hmono : ∀ (k : ℕ) (hk : k < μ.colLen j), col (cell k j hk) = c)
    (hr : r < μ.colLen j) (h' : r < (cCol μ col c j).length) :
    (cCol μ col c j)[r]'h' = cell r j hr := by simp [cCol_mono hmono]

/-- Top cell `(cCol μ col c j)[0]` when `r` is the topmost row of color `c` in column `j`. -/
theorem getElem_zero_colorColCells_of_first {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j r : ℕ} (hr : r < μ.colLen j)
    (hcol : col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (hfirst : ∀ (r' : ℕ) (hr' : r' < r),
      col ⟨(r', j), YoungDiagram.mem_iff_lt_colLen.mpr (hr'.trans hr)⟩ ≠ c)
    (hne : colorColCells μ (colorFiber μ col c) j ≠ []) :
    (colorColCells μ (colorFiber μ col c) j)[0]'(List.length_pos_iff.mpr hne) =
      ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
    (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcol, rfl⟩ : cell r j hr ∈ cCol μ col c j)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hget
  · have hpos := List.length_pos_iff.mpr hne
    have hpw := List.pairwise_iff_getElem.mp
      (pairwise_fst_lt_colorColCells μ (colorFiber μ col c) j) 0 k hpos hk hkpos
    rw [hget] at hpw; have hm0 := mem_colorColCells.mp (List.getElem_mem hpos)
    obtain ⟨_, hu0⟩ := eq_cell_of_snd hm0.2
    exact absurd ((congrArg col hu0).trans (mem_colorFiber.mp hm0.1)) (hfirst _ hpw)

/-- Bottom cell `(cCol μ col c j).getLast _` when `r` is bottommost of color `c` in `j`. -/
theorem getLast_colorColCells_of_last {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j r : ℕ} (hr : r < μ.colLen j)
    (hcol : col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (hlast : ∀ (r' : ℕ) (hr' : r' < μ.colLen j), r < r' →
      col ⟨(r', j), YoungDiagram.mem_iff_lt_colLen.mpr hr'⟩ ≠ c)
    (hne : colorColCells μ (colorFiber μ col c) j ≠ []) :
    (colorColCells μ (colorFiber μ col c) j).getLast hne =
      ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
    (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcol, rfl⟩ : cell r j hr ∈ cCol μ col c j)
  have hk' : k < (cCol μ col c j).length := hk
  rcases (by omega : k = (cCol μ col c j).length - 1 ∨ k < (cCol μ col c j).length - 1) with
    rfl | hlt_k
  · rw [List.getLast_eq_getElem hne]; exact hget
  · have hpw := List.pairwise_iff_getElem.mp
      (pairwise_fst_lt_colorColCells μ (colorFiber μ col c) j) k ((cCol μ col c j).length - 1) hk'
      (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) hlt_k
    rw [hget, ← List.getLast_eq_getElem hne] at hpw
    have hmemL := mem_colorColCells.mp (List.getLast_mem hne)
    obtain ⟨hlt_c, huL⟩ := eq_cell_of_snd hmemL.2
    exact absurd ((congrArg col huL).trans (mem_colorFiber.mp hmemL.1)) (hlast _ hlt_c hpw)

private theorem predCell_eq_of_color {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {u : ↥μ.cells} (hc : col u = c) :
    predCell μ col u = (colorCellCycle μ (colorFiber μ col c))⁻¹ u := by rw [predCell, hc]
private theorem predCell_color {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (u : ↥μ.cells) :
    col (predCell μ col u) = col u :=
  mem_colorFiber.mp (colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr rfl))

/-- Last cell of `colorTour μ S` when no column of `S` is slashed. -/
theorem getLast_colorTour_of_no_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {j_last : ℕ} (hne_last : colorColCells μ S j_last ≠ [])
    (hlast : ∀ k > j_last, colorColCells μ S k = []) (hnosl : ∀ k, ¬ IsSlashedCol μ S k)
    (htour : colorTour μ S ≠ []) :
    (colorTour μ S).getLast htour =
      (colorUnslashedCells μ S j_last)[(colorUnslashedCells μ S j_last).length / 2]'(
        Nat.div_lt_self (List.length_pos_iff.mpr
          (mt colorUnslashedCells_eq_nil_iff.mp hne_last)) (by decide)) := by
  have hsl_nil : colorSlashedCells μ S = [] := by
    rw [colorSlashedCells_def, List.filterMap_eq_nil_iff]; intro k _; simp [hnosl k]
  have hj_lt : j_last < μ.rowLen 0 :=
    by_contra fun h ↦ hne_last (colorColCells_eq_nil_of_le (not_lt.mp h))
  have hU_ne := mt colorUnslashedCells_eq_nil_iff.mp hne_last
  have hsp_ne : colSpiral (colorUnslashedCells μ S j_last) ≠ [] := fun h ↦
    hU_ne (List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h))
  have hrest : ((List.range (μ.rowLen 0)).drop (j_last + 1)).flatMap
      (fun k ↦ colSpiral (colorUnslashedCells μ S k)) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro k hk; obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hk
    rw [List.getElem_drop, List.getElem_range,
      colorUnslashedCells_eq_nil_iff.mpr (hlast _ (by omega)), colSpiral_nil]
  have htour_eq : colorTour μ S =
      ((List.range j_last).flatMap fun k ↦ colSpiral (colorUnslashedCells μ S k)) ++
        colSpiral (colorUnslashedCells μ S j_last) := by
    rw [colorTour_def, hsl_nil, List.reverse_nil, List.append_nil]
    conv_lhs => rw [← List.take_append_drop j_last (List.range (μ.rowLen 0)),
      show (List.range (μ.rowLen 0)).take j_last = List.range j_last by simp [hj_lt.le],
      List.drop_eq_getElem_cons (by simp [hj_lt]), List.getElem_range]
    simp [List.flatMap_append, hrest]
  rw [show (colorTour μ S).getLast htour = (colSpiral (colorUnslashedCells μ S j_last)).getLast
    hsp_ne by simp only [htour_eq, List.getLast_append_of_ne_nil _ hsp_ne],
    List.getLast_eq_getElem hsp_ne]
  have hpos := List.length_pos_iff.mpr hU_ne
  simp only [colSpiral_def, List.getElem_ofFn, List.length_ofFn]; congr 1; split_ifs <;> omega

/-- When columns `< j` of `S` are empty, `j` is not slashed, and some column `> j` is nonempty,
`(colorTour μ S).getLast _` lies in a column `> j`. -/
theorem snd_lt_getLast_colorTour_of_left_empty_not_slashed {μ : YoungDiagram}
    {S : Finset ↥μ.cells} {j : ℕ} (hleft : ∀ k < j, colorColCells μ S k = [])
    (hnosl : ¬ IsSlashedCol μ S j) (hright : ∃ j' > j, colorColCells μ S j' ≠ [])
    (htour : colorTour μ S ≠ []) : j < ((colorTour μ S).getLast htour).1.2 := by
  classical
  by_cases hex : ∃ k > j, IsSlashedCol μ S k
  · obtain ⟨hjk, hslk⟩ := Nat.find_spec hex
    have hfirst : ∀ t < Nat.find hex, ¬ IsSlashedCol μ S t := fun t ht hslt ↦ by
      rcases lt_trichotomy t j with hlt | rfl | hgt
      · exact colorColCells_ne_nil_of_slashed hslt (hleft t hlt)
      · exact hnosl hslt
      · exact Nat.find_min hex ht ⟨hgt, hslt⟩
    rw [getLast_colorTour_of_first_slashed hslk hfirst htour,
      (mem_colorColCells.mp (List.getLast_mem _)).2]; exact hjk
  · push Not at hex
    have hall : ∀ k, ¬ IsSlashedCol μ S k := fun k hslk ↦ by
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · exact colorColCells_ne_nil_of_slashed hslk (hleft k hlt)
      · exact hnosl hslk
      · exact hex k hgt hslk
    let active := (Finset.range (μ.rowLen 0)).filter (colorColCells μ S · ≠ [])
    obtain ⟨j', hj', hne_j'⟩ := hright
    have hj'_mem : j' ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by_contra fun hge ↦ hne_j' (colorColCells_eq_nil_of_le (not_lt.mp hge))), hne_j'⟩
    have hlast : ∀ k > active.max' ⟨j', hj'_mem⟩, colorColCells μ S k = [] := fun k hk ↦ by_contra
      fun hnek ↦ not_lt_of_ge (Finset.le_max' active k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by_contra fun hge ↦ hnek (colorColCells_eq_nil_of_le (not_lt.mp hge))), hnek⟩)) hk
    rw [getLast_colorTour_of_no_slashed (Finset.mem_filter.mp (Finset.max'_mem active _)).2
      hlast hall htour, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
    exact hj'.trans_le (Finset.le_max' active j' hj'_mem)

/-- Predecessor of `(0, j₂)` of color `c` across consecutive nonempty columns `j₁ < j₂`. -/
theorem pred_top_of_prev {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (h0 : 0 < μ.colLen j₂)
    (hc0 : col ⟨(0, j₂), YoungDiagram.mem_iff_lt_colLen.mpr h0⟩ = c)
    (hprev : colorColCells μ (colorFiber μ col c) j₁ ≠ [])
    (hgap : ∀ k, j₁ < k → k < j₂ → colorColCells μ (colorFiber μ col c) k = []) :
    ((colorCellCycle μ (colorFiber μ col c))⁻¹
        ⟨(0, j₂), YoungDiagram.mem_iff_lt_colLen.mpr h0⟩).1.2 = j₁ ∧
      colTerminalCell μ col c j₁ = some ((colorCellCycle μ (colorFiber μ col c))⁻¹
        ⟨(0, j₂), YoungDiagram.mem_iff_lt_colLen.mpr h0⟩) := by
  have hne := colorColCells_ne_nil_of_cell h0 hc0; have hterm := colTerminalCell_eq_some hprev
  have hinv := colorCellCycle_inv_top_of_prev_terminal hj hprev hne hgap hterm
  rw [getElem_zero_colorColCells_of_first h0 hc0 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne]
    at hinv
  exact ⟨by rw [hinv]; exact snd_of_mem_colorUnslashedCells (List.getElem_mem _), hinv ▸ hterm⟩

/-- Length of `colorUnslashedCells μ (colorFiber μ col c) j` on a monochromatic column `j`. -/
theorem length_colorUnslashedCells_mono {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} (hmono : ∀ (k : ℕ) (hk : k < μ.colLen j),
      col ⟨(k, j), YoungDiagram.mem_iff_lt_colLen.mpr hk⟩ = c) :
    (colorUnslashedCells μ (colorFiber μ col c) j).length =
      if IsSlashedCol μ (colorFiber μ col c) j then μ.colLen j - 1 else μ.colLen j := by
  rw [colorUnslashedCells_def]; split_ifs <;> simp [length_colorColCells_mono hmono]

/-- Predecessor of `(r, j)` when `colorUnslashedCells μ (colorFiber μ col c) j` is a prefix of
column `j` of length `m` and `0 < r < m`. -/
theorem pred_prefix_unslashed_pos {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j r m : ℕ}
    (hm : (colorUnslashedCells μ (colorFiber μ col c) j).length = m) (hmle : m ≤ μ.colLen j)
    (hget : ∀ (k : ℕ) (hk : k < (colorUnslashedCells μ (colorFiber μ col c) j).length),
      (colorUnslashedCells μ (colorFiber μ col c) j)[k]'hk =
        ⟨(k, j), YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le (hm ▸ hk) hmle)⟩)
    (hr0 : 0 < r) (hrm : r < m) :
    (colorCellCycle μ (colorFiber μ col c))⁻¹
        ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le hrm hmle)⟩ =
      ⟨(spiralPredIndex m r, j), YoungDiagram.mem_iff_lt_colLen.mpr
        ((spiralPredIndex_lt hr0 hrm).trans_le hmle)⟩ := by
  have hrm' : r < (cUnsl μ col c j).length := hm ▸ hrm
  have hinv := colorCellCycle_inv_unslashed_pos hr0 hrm'
  rw [hget r hrm', hget _ (spiralPredIndex_lt hr0 hrm')] at hinv
  rw [hinv]; exact Subtype.ext (Prod.ext (by simp [hm]) rfl)

/-- Predecessor of `(r, j)` (`0 < r < m`) in a monochromatic column `j`. -/
theorem pred_mono_unslashed_pos {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j r m : ℕ} (hmono : ∀ (k : ℕ) (hk : k < μ.colLen j),
      col ⟨(k, j), YoungDiagram.mem_iff_lt_colLen.mpr hk⟩ = c)
    (hm : (colorUnslashedCells μ (colorFiber μ col c) j).length = m) (hmle : m ≤ μ.colLen j)
    (hr0 : 0 < r) (hrm : r < m) :
    (colorCellCycle μ (colorFiber μ col c))⁻¹
        ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le hrm hmle)⟩ =
      ⟨(spiralPredIndex m r, j), YoungDiagram.mem_iff_lt_colLen.mpr
        ((spiralPredIndex_lt hr0 hrm).trans_le hmle)⟩ :=
  pred_prefix_unslashed_pos hm hmle (fun k hk ↦ by
    have hkl : k < (cCol μ col c j).length := by
      rw [show (cCol μ col c j).length = (colorColCells μ (colorFiber μ col c) j).length from rfl,
        length_colorColCells_mono hmono]; exact lt_of_lt_of_le (hm ▸ hk) hmle
    exact (by simp only [cUnsl, colorUnslashedCells_def]; split_ifs
              · exact List.getElem_dropLast _
              · rfl : (cUnsl μ col c j)[k]'hk = (cCol μ col c j)[k]'hkl).trans
      (getElem_cCol_mono hmono (lt_of_lt_of_le (hm ▸ hk) hmle) hkl)) hr0 hrm

private theorem mono_cUnsl_lt {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j i : ℕ} (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = c)
    (hi : i < μ.colLen j) (hnot : ¬ (i + 1 = μ.colLen j ∧ IsSlashedCol μ (colorFiber μ col c) j)) :
    (cUnsl μ col c j).length ≤ μ.colLen j ∧ i < (cUnsl μ col c j).length := by
  have heq := length_colorUnslashedCells_mono hmono
  refine ⟨by dsimp only [cUnsl]; rw [heq]; split_ifs <;> omega, ?_⟩
  dsimp only [cUnsl]; rw [heq]; by_cases h : IsSlashedCol μ (colorFiber μ col c) j
  · rw [ite_t h]; have : i + 1 ≠ μ.colLen j := fun he ↦ hnot ⟨he, h⟩; omega
  · rw [ite_f h]; omega

/-- For `0 < i < μ.colLen j` in a monochromatic column `j`, `predCell` has column `≥ j`. -/
theorem pred_mono_pos_snd_ge {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j i : ℕ} (hmono : ∀ (k : ℕ) (hk : k < μ.colLen j),
      col ⟨(k, j), YoungDiagram.mem_iff_lt_colLen.mpr hk⟩ = c)
    (hipos : 0 < i) (hi : i < μ.colLen j) :
    j ≤ ((colorCellCycle μ (colorFiber μ col c))⁻¹
      ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi⟩).1.2 := by
  by_cases hsl : i + 1 = μ.colLen j ∧ IsSlashedCol μ (colorFiber μ col c) j
  · have hne := colorColCells_ne_nil_of_cell hi (hmono i hi)
    have hcell : cell i j hi = (cCol μ col c j).getLast hne :=
      (getLast_colorColCells_of_last hi (hmono i hi) (fun _ _ _ ↦ by omega) hne).symm
    exact le_of_lt <| by
      change j < ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell i j hi)).1.2
      rw [hcell]; exact snd_lt_colorCellCycle_inv_slashed hsl.2
  · obtain ⟨hmle, him⟩ := mono_cUnsl_lt hmono hi hsl
    rw [pred_mono_unslashed_pos hmono rfl hmle hipos him]

/-- When `j` is the leftmost slashed column of color `c` and monochromatic `c`, `(0, j)` has
smaller entry in `tabOf μ col` than any cell `v` whose predecessor is `colTerminalCell μ col c j`.
-/
theorem mono_top_first_lt_of_term {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} {v : ↥μ.cells} (h0 : 0 < μ.colLen j)
    (hmono : ∀ (k : ℕ) (hk : k < μ.colLen j),
      col ⟨(k, j), YoungDiagram.mem_iff_lt_colLen.mpr hk⟩ = c)
    (hleft : ∀ k < j, colorColCells μ (colorFiber μ col c) k = [])
    (hsl : IsSlashedCol μ (colorFiber μ col c) j)
    (hterm : colTerminalCell μ col c j =
      some ((colorCellCycle μ (colorFiber μ col (col v)))⁻¹ v)) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        ⟨(0, j), YoungDiagram.mem_iff_lt_colLen.mpr h0⟩ <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col v := by
  have hne := colorColCells_ne_nil_of_slashed hsl
  have htop := getElem_zero_colorColCells_of_first h0 (hmono 0 h0)
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hne
  have hbot := getLast_colorColCells_of_last (by omega : μ.colLen j - 1 < μ.colLen j)
    (hmono _ (by omega)) (fun _ _ _ ↦ by omega) hne
  have hp1 := colorCellCycle_inv_top_first_of_slashed hsl hleft fun k hk hslk ↦
    colorColCells_ne_nil_of_slashed hslk (hleft k hk)
  rw [htop, hbot] at hp1
  have hUlen : (cUnsl μ col c j).length = μ.colLen j - 1 := by
    dsimp only [cUnsl]; rw [length_colorUnslashedCells_mono hmono, ite_t hsl]
  have h2 : 2 ≤ μ.colLen j := by
    have := (isSlashedCol_iff.mp hsl).1; rw [length_colorColCells_mono hmono] at this; exact this
  have hlt : (cUnsl μ col c j).length / 2 < (cUnsl μ col c j).length :=
    Nat.div_lt_self (by omega) (by decide)
  rw [colTerminalCell_eq_some hne, Option.some.injEq] at hterm
  have hget : predCell μ col v = cell ((cUnsl μ col c j).length / 2) j (by omega) := by
    rw [predCell, ← hterm]
    have hkl : (cUnsl μ col c j).length / 2 < (cCol μ col c j).length := by
      dsimp only [cCol]; rw [length_colorColCells_mono hmono]; omega
    exact (by simp only [cUnsl, colorUnslashedCells_def, ite_t hsl]; exact List.getElem_dropLast _ :
      (cUnsl μ col c j)[(cUnsl μ col c j).length / 2]'hlt = _).trans
      (getElem_cCol_mono hmono (by omega) hkl)
  refine colorPermutedTableau_lt_of_pred_same_col_lt _
    (by change (predCell μ col (cell 0 j h0)).1.2 = (predCell μ col v).1.2
        rw [predCell_eq_of_color (hmono 0 h0), hp1, hget])
    (by change (predCell μ col v).1.1 < (predCell μ col (cell 0 j h0)).1.1
        rw [predCell_eq_of_color (hmono 0 h0), hp1, hget]; dsimp only; omega)

private theorem exists_prev_nonempty_col {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} (hex : ∃ j' < j, cCol μ col c j' ≠ []) :
    ∃ j₁ < j, cCol μ col c j₁ ≠ [] ∧ ∀ k, j₁ < k → k < j → cCol μ col c k = [] := by
  classical
  let S := (Finset.range j).filter (fun k ↦ cCol μ col c k ≠ [])
  obtain ⟨j', hj', hne'⟩ := hex
  have hj'm : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hne'⟩
  refine ⟨S.max' ⟨j', hj'm⟩, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S _)).1,
    (Finset.mem_filter.mp (Finset.max'_mem S _)).2, fun k hk₁ hk₂ ↦ by_contra fun hnek ↦
      not_lt_of_ge (Finset.le_max' S k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk₂, hnek⟩)) hk₁⟩

private theorem mono_bot_pred_snd_gt {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j : ℕ} (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = c)
    (hsl : IsSlashedCol μ (colorFiber μ col c) j) (hj0 : 0 < μ.colLen j) :
    j < (predCell μ col (cell (μ.colLen j - 1) j (by omega))).1.2 := by
  have hne := colorColCells_ne_nil_of_slashed hsl
  rw [predCell_eq_of_color (hmono _ (by omega))]
  change j < ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell (μ.colLen j - 1) j (by omega))).1.2
  rw [← show (cCol μ col c j).getLast hne = cell (μ.colLen j - 1) j (by omega) from
    getLast_colorColCells_of_last (by omega) (hmono _ (by omega)) (fun _ _ _ ↦ by omega) hne]
  exact snd_lt_colorCellCycle_inv_slashed hsl

private theorem pred_mono_top_first_slashed {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} (h0 : 0 < μ.colLen j)
    (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j), col (cell r j hr) = c)
    (hleft : ∀ k < j, cCol μ col c k = []) (hsl : IsSlashedCol μ (colorFiber μ col c) j) :
    predCell μ col (cell 0 j h0) = cell (μ.colLen j - 1) j (by omega) := by
  have hne := colorColCells_ne_nil_of_slashed hsl
  have hinv := colorCellCycle_inv_top_first_of_slashed hsl hleft fun k hk hslk ↦
    colorColCells_ne_nil_of_slashed hslk (hleft k hk)
  rw [getElem_zero_colorColCells_of_first h0 (hmono 0 h0) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    hne, getLast_colorColCells_of_last (by omega : μ.colLen j - 1 < μ.colLen j)
    (hmono _ (by omega)) (fun _ _ _ ↦ by omega) hne] at hinv
  exact (predCell_eq_of_color (hmono 0 h0)).trans hinv

private theorem pred_mono_first_prev_snd {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} (h0 : 0 < μ.colLen j) (hc0 : col (cell 0 j h0) = c)
    (hex : ∃ j' < j, cCol μ col c j' ≠ []) : (predCell μ col (cell 0 j h0)).1.2 < j := by
  obtain ⟨j₁, hj₁, hprev, hgap⟩ := exists_prev_nonempty_col hex
  rw [predCell_eq_of_color hc0, (pred_top_of_prev hj₁ h0 hc0 hprev hgap).1]; exact hj₁

/-- Bottom adjacent row strictness `(i, j) < (i, j + 1)` when `(i, j + 1)` is the bottom cell of
monochromatic column `j + 1` and `(i, j)` is the bottom cell of color `c` in column `j`. -/
theorem bot_adj_mono_lt {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j i : ℕ} (hi1 : i < μ.colLen j) (hi2 : i < μ.colLen (j + 1)) (hipos : 0 < i)
    (heq : i + 1 = μ.colLen (j + 1))
    (hmono2 : ∀ (r : ℕ) (hr : r < μ.colLen (j + 1)),
      col ⟨(r, j + 1), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (hc1 : col ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi1⟩ = c)
    (hlast1 : (colorColCells μ (colorFiber μ col c) j).getLast
        (colorColCells_ne_nil_of_cell hi1 hc1) =
      ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi1⟩)
    (hcase : IsSlashedCol μ (colorFiber μ col c) j ∨
      ((∀ k < j, colorColCells μ (colorFiber μ col c) k = []) ∧
        (colorColCells μ (colorFiber μ col c) j).length = 1)) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi1⟩ <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        ⟨(i, j + 1), YoungDiagram.mem_iff_lt_colLen.mpr hi2⟩ := by
  have hne1 := colorColCells_ne_nil_of_cell hi1 hc1
  have hne2 := colorColCells_ne_nil_of_cell hi2 (hmono2 i hi2)
  have htop1 : (cCol μ col c j).length = 1 →
      (cCol μ col c j)[0]'(List.length_pos_iff.mpr hne1) = cell i j hi1 := fun hlen ↦ by
    rw [← show (cCol μ col c j).getLast hne1 = cell i j hi1 from hlast1,
      List.getLast_eq_getElem hne1]; simp_rw [show (cCol μ col c j).length - 1 = 0 by omega]
  have htour : colorTour μ (colorFiber μ col c) ≠ [] := fun h ↦
    List.not_mem_nil (h ▸ mem_colorTour.mpr (mem_colorFiber.mpr hc1))
  by_cases hright : ∃ k > j + 1, cCol μ col c k ≠ []
  · have hsl2 := isSlashedCol_iff.mpr
      ⟨by change 2 ≤ (cCol μ col c (j + 1)).length; rw [length_colorColCells_mono hmono2]; omega,
        hright⟩
    have hp1_snd : (predCell μ col (cell i j hi1)).1.2 = j + 1 := by
      rw [predCell_eq_of_color hc1]
      change ((colorCellCycle μ (colorFiber μ col c))⁻¹ (cell i j hi1)).1.2 = j + 1
      rcases hcase with hsl1 | ⟨hleft, hlen1⟩
      · rw [← show (cCol μ col c j).getLast (colorColCells_ne_nil_of_slashed hsl1) = cell i j hi1
            from hlast1, (colorCellCycle_inv_slashed hsl1).1 (Nat.lt_succ_self j) hsl2
          (fun _ _ _ ↦ by omega), (mem_colorColCells.mp (List.getLast_mem _)).2]
      · have hfirst_sl : ∀ k < j + 1, ¬ IsSlashedCol μ (colorFiber μ col c) k := fun k hk hslk ↦ by
          rcases (by omega : k < j ∨ k = j) with hlt | rfl
          · exact colorColCells_ne_nil_of_slashed hslk (hleft k hlt)
          · have h2 := (isSlashedCol_iff.mp hslk).1; rw [hlen1] at h2; omega
        rw [← htop1 hlen1, colorCellCycle_inv_top_first hne1 hleft htour,
          getLast_colorTour_of_first_slashed hsl2 hfirst_sl htour,
          (mem_colorColCells.mp (List.getLast_mem _)).2]
    refine colorPermutedTableau_lt_of_pred_snd_lt <| by
      change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2
      have hce : cell i (j + 1) hi2 = cell (μ.colLen (j + 1) - 1) (j + 1) (by omega) :=
        cell_ext (by omega) rfl
      rw [hp1_snd, hce]; exact mono_bot_pred_snd_gt hmono2 hsl2 (by omega)
  · push Not at hright
    have hnosl_gt : ∀ k > j, ¬ IsSlashedCol μ (colorFiber μ col c) k := fun k hk hslk ↦ by
      obtain ⟨_, k', hk', hnek'⟩ := isSlashedCol_iff.mp hslk
      rcases (by omega : k = j + 1 ∨ k > j + 1) with rfl | hgt
      · exact hnek' (hright k' hk')
      · exact colorColCells_ne_nil_of_slashed hslk (hright k hgt)
    have hnosl2 := hnosl_gt (j + 1) (Nat.lt_succ_self j)
    have hU2 : cUnsl μ col c (j + 1) = cCol μ col c (j + 1) := by
      rw [cUnsl, colorUnslashedCells_def, ite_f hnosl2]
    have hlen2 := length_colorColCells_mono hmono2
    have hdiv2 : (cCol μ col c (j + 1)).length / 2 < (cCol μ col c (j + 1)).length :=
      Nat.div_lt_self (by rw [hlen2]; omega) (by decide)
    have hmid2 : (cCol μ col c (j + 1))[(cCol μ col c (j + 1)).length / 2]'hdiv2 =
        cell (μ.colLen (j + 1) / 2) (j + 1) (Nat.div_lt_self (by omega) (by decide)) := by
      rw [getElem_cCol_mono hmono2 (by rw [← hlen2]; exact hdiv2) hdiv2]
      exact cell_ext (by rw [hlen2]) rfl
    have hp1 : predCell μ col (cell i j hi1) =
        cell (μ.colLen (j + 1) / 2) (j + 1) (Nat.div_lt_self (by omega) (by decide)) := by
      rw [predCell_eq_of_color hc1]
      change (colorCellCycle μ (colorFiber μ col c))⁻¹ (cell i j hi1) = _
      rcases hcase with hsl1 | ⟨hleft, hlen1⟩
      · rw [← show (cCol μ col c j).getLast (colorColCells_ne_nil_of_slashed hsl1) = cell i j hi1
            from hlast1, (colorCellCycle_inv_slashed hsl1).2 hne2 hright hnosl_gt]
        simp only [hU2]; exact hmid2
      · have hall : ∀ k, ¬ IsSlashedCol μ (colorFiber μ col c) k := fun k hslk ↦ by
          rcases lt_trichotomy k j with hlt | rfl | hgt
          · exact colorColCells_ne_nil_of_slashed hslk (hleft k hlt)
          · have h2 := (isSlashedCol_iff.mp hslk).1; rw [hlen1] at h2; omega
          · exact hnosl_gt k hgt hslk
        rw [← htop1 hlen1, colorCellCycle_inv_top_first hne1 hleft htour,
          getLast_colorTour_of_no_slashed hne2 hright hall htour]; simp only [hU2]; exact hmid2
    have hm2 : (cUnsl μ col c (j + 1)).length = μ.colLen (j + 1) := by
      dsimp only [cUnsl]; rw [length_colorUnslashedCells_mono hmono2, ite_f hnosl2]
    have hp2 := pred_mono_unslashed_pos hmono2 hm2 le_rfl hipos hi2
    refine colorPermutedTableau_lt_of_pred_same_col_lt _
      (by change (predCell μ col (cell i j hi1)).1.2 = (predCell μ col (cell i (j + 1) hi2)).1.2
          rw [hp1, predCell_eq_of_color (hmono2 i hi2), hp2])
      (by change (predCell μ col (cell i (j + 1) hi2)).1.1 < (predCell μ col (cell i j hi1)).1.1
          rw [hp1, predCell_eq_of_color (hmono2 i hi2), hp2]; dsimp only
          rw [spiralPredIndex_apply]; split_ifs <;> omega)

/-- Column strictness in `tabOf μ col` for any monochromatic column `j`. -/
theorem mono_col_strict {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ}
    (hmono : ∀ (r : ℕ) (hr : r < μ.colLen j),
      col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (htop : (∃ j' < j, colorColCells μ (colorFiber μ col c) j' ≠ []) ∨
      ((∀ k < j, colorColCells μ (colorFiber μ col c) k = []) ∧
        IsSlashedCol μ (colorFiber μ col c) j)) :
    ∀ ⦃i : ℕ⦄ (h : (i + 1, j) ∈ μ),
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j), μ.up_left_mem (Nat.le_succ i) le_rfl h⟩ <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i + 1, j), h⟩ := by
  intro i hi; have hi' := YoungDiagram.mem_iff_lt_colLen.mp hi; have hi0 : i < μ.colLen j := by
    omega
  by_cases hsl_bot : i + 2 = μ.colLen j ∧ IsSlashedCol μ (colorFiber μ col c) j
  · have hgt : j < (predCell μ col (cell (i + 1) j hi')).1.2 := by
      have hce : cell (i + 1) j hi' = cell (μ.colLen j - 1) j (by omega) := cell_ext (by omega) rfl
      rw [hce]; exact mono_bot_pred_snd_gt hmono hsl_bot.2 (by omega)
    have hle : (predCell μ col (cell i j hi0)).1.2 ≤ j := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rcases htop with hex | ⟨hleft, hsl⟩
        · exact le_of_lt (pred_mono_first_prev_snd hi0 (hmono 0 hi0) hex)
        · rw [pred_mono_top_first_slashed hi0 hmono hleft hsl]
      · obtain ⟨hmle, him⟩ := mono_cUnsl_lt hmono hi0 (by omega)
        rw [predCell_eq_of_color (hmono i hi0), pred_mono_unslashed_pos hmono rfl hmle hipos him]
    exact colorPermutedTableau_lt_of_pred_snd_lt (lt_of_le_of_lt hle hgt)
  · obtain ⟨hmle, hrm2⟩ := mono_cUnsl_lt hmono hi' hsl_bot
    have hp2 := pred_mono_unslashed_pos hmono rfl hmle (Nat.succ_pos i) hrm2
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rcases htop with hex | ⟨hleft, hsl⟩
      · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
        change (predCell μ col (cell 0 j hi0)).1.2 < (predCell μ col (cell 1 j hi')).1.2
        rw [predCell_eq_of_color (hmono 1 hi'), hp2]
        exact pred_mono_first_prev_snd hi0 (hmono 0 hi0) hex
      · have hp1 := pred_mono_top_first_slashed hi0 hmono hleft hsl
        have hmeq : (cUnsl μ col c j).length = μ.colLen j - 1 := by
          dsimp only [cUnsl]; rw [length_colorUnslashedCells_mono hmono, ite_t hsl]
        exact colorPermutedTableau_lt_of_pred_same_col_lt _
          (by change (predCell μ col (cell 0 j hi0)).1.2 = (predCell μ col (cell 1 j hi')).1.2
              rw [hp1, predCell_eq_of_color (hmono 1 hi'), hp2])
          (by change (predCell μ col (cell 1 j hi')).1.1 < (predCell μ col (cell 0 j hi0)).1.1
              rw [hp1, predCell_eq_of_color (hmono 1 hi'), hp2]
              exact (spiralPredIndex_lt Nat.one_pos hrm2).trans_eq hmeq)
    · have hp1 := pred_mono_unslashed_pos hmono rfl hmle hipos (Nat.lt_of_succ_lt hrm2)
      exact colorPermutedTableau_lt_of_pred_same_col_lt _
        (by change (predCell μ col (cell i j hi0)).1.2 = (predCell μ col (cell (i + 1) j hi')).1.2
            rw [predCell_eq_of_color (hmono i hi0), predCell_eq_of_color (hmono (i + 1) hi'),
              hp1, hp2])
        (by change (predCell μ col (cell (i + 1) j hi')).1.1 < (predCell μ col (cell i j hi0)).1.1
            rw [predCell_eq_of_color (hmono i hi0), predCell_eq_of_color (hmono (i + 1) hi'),
              hp1, hp2]
            exact spiralPredIndex_anti (Nat.lt_succ_self i) hrm2)

/-- Adjacent horizontal row strictness `(i, j) < (i, j + 1)` when columns `j` and `j + 1` are
both monochromatic `c`. -/
theorem mono_adj_row_strict {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j : ℕ}
    (hmono1 : ∀ (r : ℕ) (hr : r < μ.colLen j),
      col ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (hmono2 : ∀ (r : ℕ) (hr : r < μ.colLen (j + 1)),
      col ⟨(r, j + 1), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩ = c)
    (htop : (∃ j' < j, colorColCells μ (colorFiber μ col c) j' ≠ []) ∨
      ((∀ k < j, colorColCells μ (colorFiber μ col c) k = []) ∧
        IsSlashedCol μ (colorFiber μ col c) j)) :
    ∀ ⦃i : ℕ⦄ (h : (i, j + 1) ∈ μ),
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) h⟩ <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          ⟨(i, j + 1), h⟩ := by
  intro i hi; have hi2 := YoungDiagram.mem_iff_lt_colLen.mp hi
  have hi1 : i < μ.colLen j := lt_of_lt_of_le hi2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))
  have hne1 := colorColCells_ne_nil_of_cell hi1 (hmono1 i hi1)
  have hne2 := colorColCells_ne_nil_of_cell hi2 (hmono2 i hi2)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have hp2 := pred_top_of_prev (Nat.lt_succ_self j) hi2 (hmono2 0 hi2) hne1 (fun _ _ _ ↦ by omega)
    rcases htop with hex | ⟨hleft, hsl⟩
    · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
      change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 0 (j + 1) hi2)).1.2
      rw [predCell_eq_of_color (hmono2 0 hi2), hp2.1]
      exact pred_mono_first_prev_snd hi1 (hmono1 0 hi1) hex
    · exact mono_top_first_lt_of_term hi1 hmono1 hleft hsl
        (by simpa [predCell, hmono2 0 hi2] using hp2.2)
  · by_cases hbot : i + 1 < μ.colLen j
    · obtain ⟨hm1le, hrm⟩ := mono_cUnsl_lt hmono1 hi1 (by omega)
      have hp1 := pred_mono_unslashed_pos hmono1 rfl hm1le hipos hrm
      have hge2 := pred_mono_pos_snd_ge hmono2 hipos hi2
      refine colorPermutedTableau_lt_of_pred_snd_lt ?_
      change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2
      rw [predCell_eq_of_color (hmono1 i hi1), hp1, predCell_eq_of_color (hmono2 i hi2)]
      change j < _; omega
    · have hle_j := μ.colLen_anti j (j + 1) (Nat.le_succ j)
      have hsl1 : IsSlashedCol μ (colorFiber μ col c) j := isSlashedCol_iff.mpr
        ⟨by change 2 ≤ (cCol μ col c j).length
            rw [length_colorColCells_mono hmono1]; omega, j + 1, Nat.lt_succ_self j, hne2⟩
      exact bot_adj_mono_lt hi1 hi2 hipos (by omega) hmono2 (hmono1 i hi1)
        (getLast_colorColCells_of_last hi1 (hmono1 i hi1) (fun r' _ _ ↦ by omega) hne1)
        (Or.inl hsl1)

/-! ### Construction 4.4 and Lemma 4.5 (`constr:nice`, `lemma:nice`) -/

private theorem exists_nice_col {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hlo : (YoungDiagram.ofPartition lam).colLen 0 < a₂)
    (hhi : a₂ < n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1) :
    ∃ j₀, 1 ≤ j₀ ∧ j₀ < (YoungDiagram.ofPartition lam).rowLen 1 ∧
      j₀ + 1 < (YoungDiagram.ofPartition lam).rowLen 0 ∧
      colSum (YoungDiagram.ofPartition lam) j₀ ≤ a₂ ∧
      a₂ < colSum (YoungDiagram.ofPartition lam) (j₀ + 1) := by
  set μ := YoungDiagram.ofPartition lam; obtain ⟨ha21, hsum, _, _⟩ := parts_sort_two_facts hα
  have hcard := YoungDiagram.card_ofPartition lam
  have hC1 : colSum μ 1 < a₂ := by simpa [colSum, Finset.range_one] using hlo
  have hCr1 : a₂ < colSum μ (μ.rowLen 1) := by rw [colSum_rowLen_one, hcard]; exact hhi
  have hr1_pos : 1 < μ.rowLen 1 := by
    by_contra hle; push Not at hle; have := (colSum_mono μ hle).trans_lt hC1; omega
  let S := (Finset.range (μ.rowLen 1)).filter (fun j ↦ colSum μ j ≤ a₂)
  have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_pos, le_of_lt hC1⟩
  let j₀ := S.max' ⟨1, h1mem⟩; have hj₀_mem := Finset.max'_mem S ⟨1, h1mem⟩
  have hj₀_lt : j₀ < μ.rowLen 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
  have hj₀_le : colSum μ j₀ ≤ a₂ := (Finset.mem_filter.mp hj₀_mem).2
  refine ⟨j₀, Finset.le_max' S 1 h1mem, hj₀_lt, ?_, hj₀_le, ?_⟩
  · have hr10 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    by_contra hge; have heq : j₀ + 1 = μ.rowLen 0 := by omega
    have hCn : colSum μ (j₀ + 1) = n := by rw [heq, colSum_rowLen_zero, hcard]
    have hcl_ge : a₁ ≤ μ.colLen j₀ := by rw [colSum_succ] at hCn; omega
    have hsum_le := Finset.sum_le_sum_of_subset (f := μ.colLen) (s := {0, 1, j₀})
      (t := Finset.range (μ.rowLen 0)) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> omega
    rw [← colSum_def, colSum_rowLen_zero, hcard] at hsum_le
    have h0 := μ.colLen_anti 0 j₀ (Nat.zero_le _); have h1 := μ.colLen_anti 1 j₀ (by omega)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton] at hsum_le; omega
  · by_contra hle; push Not at hle
    rcases (by omega : j₀ + 1 = μ.rowLen 1 ∨ j₀ + 1 < μ.rowLen 1) with heq | hlt
    · rw [heq] at hle; omega
    · exact absurd (Finset.le_max' S (j₀ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩)) (by omega)

private def niceColorFn (μ : YoungDiagram) (j₀ a₂ : ℕ) (r j : ℕ) : BoxColor :=
  if j < j₀ then .red else if j > j₀ then .blue else if a₂ = colSum μ j₀ then .blue
  else if r = 0 then .red
  else spiralColor (μ.colLen j₀ - (a₂ - colSum μ j₀)) (a₂ - colSum μ j₀ - 1) .blue (r - 1)

private theorem nice_mixing_preds {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {j₀ : ℕ}
    (hj₀_ge1 : 1 ≤ j₀) (hcl_j₀ : 2 ≤ μ.colLen j₀)
    (hcol_j0_0 : col (cell 0 j₀ (by omega)) = .red)
    (hcol_j0_bot : col (cell (μ.colLen j₀ - 1) j₀ (by omega)) = .blue)
    (hB_left : ∀ k < j₀, cCol μ col .blue k = []) (hR_right : ∀ k > j₀, cCol μ col .red k = [])
    (hR_prev : cCol μ col .red (j₀ - 1) ≠ []) (hB_succ : cCol μ col .blue (j₀ + 1) ≠ []) :
    ((predCell μ col (cell 0 j₀ (by omega))).1.2 = j₀ - 1 ∧
      colTerminalCell μ col .red (j₀ - 1) = some (predCell μ col (cell 0 j₀ (by omega)))) ∧
    (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hr2 : r + 1 < μ.colLen j₀),
      (predCell μ col (cell r j₀ (by omega))).1.2 = j₀) ∧
    (j₀ < (predCell μ col (cell (μ.colLen j₀ - 1) j₀ (by omega))).1.2) := by
  have hR_ne := colorColCells_ne_nil_of_cell (by omega) hcol_j0_0
  have hB_ne := colorColCells_ne_nil_of_cell (by omega) hcol_j0_bot
  have hlast_B : (cCol μ col .blue j₀).getLast hB_ne = cell (μ.colLen j₀ - 1) j₀ (by omega) :=
    getLast_colorColCells_of_last (by omega : μ.colLen j₀ - 1 < μ.colLen j₀)
      hcol_j0_bot (fun _ _ _ ↦ by omega) hB_ne
  have hp0 := pred_top_of_prev (by omega : j₀ - 1 < j₀) (by omega) hcol_j0_0 hR_prev
    (fun _ _ _ ↦ by omega)
  refine ⟨⟨(predCell_eq_of_color hcol_j0_0).symm ▸ hp0.1,
      (predCell_eq_of_color hcol_j0_0).symm ▸ hp0.2⟩, fun r hr1 hr2 ↦ ?_, ?_⟩
  · have hrlt : r < μ.colLen j₀ := by omega
    rcases (by cases h : col (cell r j₀ hrlt) <;> simp :
        col (cell r j₀ hrlt) = .red ∨ col (cell r j₀ hrlt) = .blue) with hcR | hcB
    · have hR_nosl : ¬ IsSlashedCol μ (colorFiber μ col .red) j₀ := fun h ↦
        let ⟨_, k, hk, hne⟩ := isSlashedCol_iff.mp h; hne (hR_right k hk)
      have hU : cUnsl μ col .red j₀ = cCol μ col .red j₀ := by
        rw [cUnsl, colorUnslashedCells_def, ite_f hR_nosl]
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem
        (by rw [hU]; exact mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcR, rfl⟩ :
          cell r j₀ hrlt ∈ cUnsl μ col .red j₀)
      have hidx_pos : 0 < idx := by
        by_contra h0; obtain rfl : idx = 0 := by omega
        have h0_eq : (cUnsl μ col .red j₀)[0]'(by rw [hU]; exact List.length_pos_iff.mpr hR_ne) =
            cell 0 j₀ (by omega) := by
          simp only [hU]; exact getElem_zero_colorColCells_of_first (by omega) hcol_j0_0
            (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hR_ne
        exact cell_ne_of_fst_ne (by omega) (hget.symm.trans h0_eq)
      rw [predCell_eq_of_color hcR, ← hget, colorCellCycle_inv_unslashed_pos hidx_pos hidx]
      exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
    · have hne_c : cell r j₀ hrlt ≠ cell (μ.colLen j₀ - 1) j₀ (by omega) :=
        cell_ne_of_fst_ne (by omega)
      have hr_mem : cell r j₀ hrlt ∈ cCol μ col .blue j₀ :=
        mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcB, rfl⟩
      have hlen2 : 2 ≤ (cCol μ col .blue j₀).length := by
        obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hr_mem
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem (mem_colorColCells.mpr
          ⟨mem_colorFiber.mpr hcol_j0_bot, rfl⟩ :
          cell (μ.colLen j₀ - 1) j₀ (by omega) ∈ cCol μ col .blue j₀)
        have : k₁ ≠ k₂ := fun h ↦ hne_c (hget₁.symm.trans (by subst h; exact hget₂))
        dsimp only [cCol] at hk₁ hk₂ ⊢; omega
      have hslB := isSlashedCol_iff.mpr ⟨hlen2, j₀ + 1, Nat.lt_succ_self j₀, hB_succ⟩
      have hmemU : cell r j₀ hrlt ∈ cUnsl μ col .blue j₀ := by
        dsimp only [cUnsl]; rw [colorUnslashedCells_def, ite_t hslB]; dsimp only [cCol] at *
        rw [← List.dropLast_append_getLast hB_ne, List.mem_append, List.mem_singleton, hlast_B]
          at hr_mem
        exact hr_mem.resolve_right hne_c
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemU
      rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
      · have htop_eq : (cCol μ col .blue j₀)[0]'(List.length_pos_iff.mpr hB_ne) =
            cell r j₀ hrlt := by
          rw [← hget]; simp only [cUnsl, colorUnslashedCells_def, ite_t hslB]
          exact (List.getElem_dropLast _).symm
        have hinv := colorCellCycle_inv_top_first_of_slashed hslB hB_left fun k hk hslk ↦
          colorColCells_ne_nil_of_slashed hslk (hB_left k hk)
        rw [htop_eq, hlast_B] at hinv; rw [predCell_eq_of_color hcB, hinv]
      · rw [predCell_eq_of_color hcB, ← hget, colorCellCycle_inv_unslashed_pos hidx_pos hidx]
        exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
  · by_cases hslB : IsSlashedCol μ (colorFiber μ col .blue) j₀
    · rw [predCell_eq_of_color hcol_j0_bot, ← hlast_B]; exact snd_lt_colorCellCycle_inv_slashed hslB
    · have hlen1 : (cCol μ col .blue j₀).length = 1 := by
        have hpos := List.length_pos_iff.mpr hB_ne; by_contra hne1
        dsimp only [cCol] at hne1
        exact hslB (isSlashedCol_iff.mpr ⟨by omega, j₀ + 1, Nat.lt_succ_self j₀, hB_succ⟩)
      have htop_eq : (cCol μ col .blue j₀)[0]'(List.length_pos_iff.mpr hB_ne) =
          cell (μ.colLen j₀ - 1) j₀ (by omega) := by
        rw [← hlast_B, List.getLast_eq_getElem hB_ne]; congr 1
        dsimp only [cCol] at hlen1 ⊢; omega
      have htour : colorTour μ (colorFiber μ col .blue) ≠ [] := fun h ↦
        List.not_mem_nil (h ▸ mem_colorTour.mpr (mem_colorFiber.mpr hcol_j0_bot))
      rw [predCell_eq_of_color hcol_j0_bot, ← htop_eq,
        colorCellCycle_inv_top_first hB_ne hB_left htour]
      exact snd_lt_getLast_colorTour_of_left_empty_not_slashed hB_left hslB
        ⟨j₀ + 1, Nat.lt_succ_self j₀, hB_succ⟩ htour

private theorem nice_prefix_top_ok {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (hj₀_lt0 : j₀ < μ.rowLen 0) (hrow₁ : 2 ≤ μ.rowLen 1)
    (hcol_lt : ∀ k < j₀, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .red)
    (hnext : ∃ k > 0, cCol μ col .red k ≠ []) :
    ∀ j < j₀, (∃ j' < j, cCol μ col .red j' ≠ []) ∨
      ((∀ k < j, cCol μ col .red k = []) ∧ IsSlashedCol μ (colorFiber μ col .red) j) := fun j hj ↦
  match j, hj with
  | 0, _ => Or.inr ⟨fun k hk ↦ by omega, isSlashedCol_iff.mpr
      ⟨by rw [length_colorColCells_mono (hcol_lt 0 hj₀)]
          exact two_le_colLen_of_lt_rowLen_one (by omega), hnext⟩⟩
  | k + 1, hlt =>
    have hp := colLen_pos_of_lt_rowLen_zero (by omega : k < μ.rowLen 0)
    Or.inl ⟨k, Nat.lt_succ_self k, colorColCells_ne_nil_of_cell hp (hcol_lt k (by omega) 0 hp)⟩

private theorem nice_red_card {μ : YoungDiagram} {j₀ a₂ : ℕ}
    (hj₀_lt0 : j₀ + 1 < μ.rowLen 0) (hCle : colSum μ j₀ ≤ a₂)
    (hClt' : a₂ < colSum μ j₀ + μ.colLen j₀) :
    (colorFiber μ (fun u ↦ niceColorFn μ j₀ a₂ u.1.1 u.1.2) .red).card = a₂ := by
  let f := niceColorFn μ j₀ a₂
  rw [card_colorFiber_eq_sum, ← sum_range_split
    (fun j ↦ ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card) hj₀_lt0.le,
    Finset.sum_range_succ]
  have hleft : ∑ j ∈ Finset.range j₀,
      ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = colSum μ j₀ := by
    rw [colSum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [f, niceColorFn,
      Finset.mem_range.mp hj]
  have hright : ∑ j ∈ Finset.Ico (j₀ + 1) (μ.rowLen 0),
      ((Finset.range (μ.colLen j)).filter (fun r ↦ f r j = .red)).card = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hgt : j₀ < j := (Finset.mem_Ico.mp hj).1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _
      simp [f, niceColorFn, not_lt.mpr hgt.le, hgt]
  have hmid : ((Finset.range (μ.colLen j₀)).filter (fun r ↦ f r j₀ = .red)).card =
      a₂ - colSum μ j₀ := by
    by_cases heq : a₂ = colSum μ j₀
    · simp [show ∀ r, f r j₀ = .blue from fun r ↦ by simp [f, niceColorFn, heq], heq]
    · set nB := μ.colLen j₀ - (a₂ - colSum μ j₀); set nR := a₂ - colSum μ j₀ - 1
      have hcard_sp :=
        count_spiralColor nB nR .blue .red; simp only [BoxColor.choose_red] at hcard_sp
      have h0in : 0 ∈ (Finset.range (μ.colLen j₀)).filter (fun r ↦ f r j₀ = .red) := by
        simp [f, niceColorFn, heq]; omega
      rw [← Finset.card_erase_add_one h0in]
      have hbij : (((Finset.range (μ.colLen j₀)).filter (fun r ↦ f r j₀ = .red)).erase 0).card =
          ((Finset.range (nB + nR)).filter (fun k ↦ spiralColor nB nR .blue k = .red)).card :=
        Finset.card_bij (fun r _ ↦ r - 1)
          (fun r hr ↦ by simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hr ⊢
                         exact ⟨by omega, by simpa [f, niceColorFn, lt_irrefl, heq, hr.1] using
                           hr.2.2⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_erase] at hr₁ hr₂; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            refine ⟨k + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩, Nat.add_sub_cancel k 1⟩
            simpa only [f, niceColorFn, lt_irrefl, ↓reduceIte, heq, show k + 1 ≠ 0 by omega,
              Nat.add_sub_cancel] using hk.2)
      rw [hbij, hcard_sp]; omega
  rw [hleft, hright, hmid]; omega

private noncomputable def niceColoringEq {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    {j₀ : ℕ} (hj₀_ge1 : 1 ≤ j₀) (hj₀_lt1 : j₀ < (YoungDiagram.ofPartition lam).rowLen 1)
    (hj₀_lt0 : j₀ + 1 < (YoungDiagram.ofPartition lam).rowLen 0)
    (hlo : (YoungDiagram.ofPartition lam).colLen 0 < a₂)
    (hCle : colSum (YoungDiagram.ofPartition lam) j₀ ≤ a₂)
    (hClt : a₂ < colSum (YoungDiagram.ofPartition lam) (j₀ + 1))
    (hmix : a₂ = colSum (YoungDiagram.ofPartition lam) j₀) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  classical
  set μ := YoungDiagram.ofPartition lam
  let col : ↥μ.cells → BoxColor := fun u ↦ niceColorFn μ j₀ a₂ u.1.1 u.1.2
  have hcol_lt : ∀ k < j₀, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .red :=
    fun _ hk _ _ ↦ by simp [col, niceColorFn, hk]
  have hcol_ge : ∀ k ≥ j₀, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .blue :=
    fun k hk r _ ↦ by rcases hk.eq_or_lt with rfl | hgt
                      · simp [col, niceColorFn, hmix]
                      · simp [col, niceColorFn, not_lt.mpr hgt.le, hgt]
  have hj₀_ge2 : 2 ≤ j₀ := by
    by_contra hlt; have heq1 : j₀ = 1 := by omega
    rw [heq1, colSum_def, Finset.range_one] at hmix; simp at hmix; omega
  have h1p := colLen_pos_of_lt_rowLen_zero (by omega : 1 < μ.rowLen 0)
  have hR_top := nice_prefix_top_ok hj₀_ge1 (by omega) hrow₁ hcol_lt
    ⟨1, Nat.one_pos, colorColCells_ne_nil_of_cell h1p (hcol_lt 1 (by omega) 0 h1p)⟩
  have hj01p := colLen_pos_of_lt_rowLen_zero hj₀_lt0
  have hB_top : ∀ j, j₀ ≤ j → j < μ.rowLen 0 → (∃ j' < j, cCol μ col .blue j' ≠ []) ∨
      ((∀ k < j, cCol μ col .blue k = []) ∧ IsSlashedCol μ (colorFiber μ col .blue) j) := by
    intro j hge _; rcases hge.eq_or_lt with rfl | hgt
    · refine Or.inr ⟨fun k hk ↦ colorColCells_eq_nil_iff.mpr fun r hr ↦ by
          rw [hcol_lt k hk r hr]; decide, isSlashedCol_iff.mpr ⟨?_, j₀ + 1, Nat.lt_succ_self j₀,
            colorColCells_ne_nil_of_cell hj01p (hcol_ge (j₀ + 1) (Nat.le_succ j₀) 0 hj01p)⟩⟩
      rw [length_colorColCells_mono (hcol_ge j₀ le_rfl)]
      exact two_le_colLen_of_lt_rowLen_one hj₀_lt1
    · have hp := colLen_pos_of_lt_rowLen_zero (by omega : j - 1 < μ.rowLen 0)
      exact Or.inl ⟨j - 1, by omega, colorColCells_ne_nil_of_cell hp (hcol_ge _ (by omega) 0 hp)⟩
  refine AlphaColoring.ofBoxColor hBox hα col (nice_red_card hj₀_lt0 hCle (colSum_succ μ j₀ ▸ hClt))
    (row_strict_of_adj fun i j hi ↦ ?_) (col_strict_of_adj fun i j hi ↦ ?_)
  · have hi2 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hi
    have hi1 : i < μ.colLen j := lt_of_lt_of_le hi2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))
    have hj_lt0 : j + 1 < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp hi).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))
    rcases (by omega : j + 1 < j₀ ∨ j + 1 = j₀ ∨ j₀ ≤ j) with hlt | heq | hge
    · exact mono_adj_row_strict (hcol_lt j (by omega)) (hcol_lt _ hlt) (hR_top j (by omega)) hi
    · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
      have hlt1 : (predCell μ col (cell i j hi1)).1.2 < j₀ := by_contra fun hge1 ↦ by
        have h1R := (predCell_color (col := col) (cell i j hi1)).trans (hcol_lt j (by omega) i hi1)
        exact BoxColor.noConfusion (h1R.symm.trans (hcol_ge _ (not_lt.mp hge1) _
          (YoungDiagram.mem_iff_lt_colLen.mp (predCell μ col (cell i j hi1)).2)))
      have hge2 : j₀ ≤ (predCell μ col (cell i (j + 1) hi2)).1.2 := by_contra fun hlt2 ↦ by
        have h2B := (predCell_color (col := col) (cell i (j + 1) hi2)).trans
          (hcol_ge (j + 1) (by omega) i hi2)
        exact BoxColor.noConfusion (h2B.symm.trans (hcol_lt _ (not_le.mp hlt2) _
          (YoungDiagram.mem_iff_lt_colLen.mp (predCell μ col (cell i (j + 1) hi2)).2)))
      change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2; omega
    · exact mono_adj_row_strict (hcol_ge j hge) (hcol_ge (j + 1) (by omega))
        (hB_top j hge (by omega)) hi
  · have hj_lt0 : j < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp hi).trans_le (μ.rowLen_anti 0 (i + 1) (Nat.zero_le _))
    by_cases hlt : j < j₀
    · exact mono_col_strict (hcol_lt j hlt) (hR_top j hlt) hi
    · exact mono_col_strict (hcol_ge j (by omega)) (hB_top j (by omega) hj_lt0) hi

private noncomputable def niceColoringMix {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    {j₀ : ℕ} (hj₀_ge1 : 1 ≤ j₀) (hj₀_lt1 : j₀ < (YoungDiagram.ofPartition lam).rowLen 1)
    (hj₀_lt0 : j₀ + 1 < (YoungDiagram.ofPartition lam).rowLen 0)
    (hCle : colSum (YoungDiagram.ofPartition lam) j₀ ≤ a₂)
    (hClt : a₂ < colSum (YoungDiagram.ofPartition lam) (j₀ + 1))
    (hmix : a₂ ≠ colSum (YoungDiagram.ofPartition lam) j₀) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  classical
  set μ := YoungDiagram.ofPartition lam; set nB := μ.colLen j₀ - (a₂ - colSum μ j₀)
  set nR := a₂ - colSum μ j₀ - 1; have hcl_j₀ := two_le_colLen_of_lt_rowLen_one hj₀_lt1
  have hClt' : a₂ < colSum μ j₀ + μ.colLen j₀ := colSum_succ μ j₀ ▸ hClt
  have hsum_j₀ : nB + nR + 1 = μ.colLen j₀ := by omega
  have hnB : 1 ≤ nB := by omega
  let col : ↥μ.cells → BoxColor := fun u ↦ niceColorFn μ j₀ a₂ u.1.1 u.1.2
  have hcol_lt : ∀ k < j₀, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .red :=
    fun _ hk _ _ ↦ by simp [col, niceColorFn, hk]
  have hcol_gt : ∀ k > j₀, ∀ (r : ℕ) (hr : r < μ.colLen k), col (cell r k hr) = .blue :=
    fun _ hk _ _ ↦ by simp [col, niceColorFn, not_lt.mpr hk.le, hk]
  have hcol_j0_0 : col (cell 0 j₀ (by omega)) = .red := by simp [col, niceColorFn, hmix]
  have hcol_j0_pos : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hr : r < μ.colLen j₀),
      col (cell r j₀ hr) = spiralColor nB nR .blue (r - 1) := fun r _ hr ↦ by
    simp only [col, niceColorFn, lt_irrefl, ↓reduceIte, hmix, show r ≠ 0 by omega]; rfl
  have hcol_j0_bot : col (cell (μ.colLen j₀ - 1) j₀ (by omega)) = .blue := by
    rw [hcol_j0_pos (μ.colLen j₀ - 1) (by omega) (by omega),
      show μ.colLen j₀ - 1 - 1 = nB + nR - 1 by omega]
    exact spiralColor_bottom (by simpa using hnB)
  have hB_left : ∀ k < j₀, cCol μ col .blue k = [] := fun k hk ↦
    colorColCells_eq_nil_iff.mpr fun r hr ↦ by rw [hcol_lt k hk r hr]; decide
  have hR_right : ∀ k > j₀, cCol μ col .red k = [] := fun k hk ↦
    colorColCells_eq_nil_iff.mpr fun r hr ↦ by rw [hcol_gt k hk r hr]; decide
  have hB_ne_j0 := colorColCells_ne_nil_of_cell (by omega) hcol_j0_bot
  have hj₀_lt0_0 := colLen_pos_of_lt_rowLen_zero (by omega : j₀ - 1 < μ.rowLen 0)
  have hj01p := colLen_pos_of_lt_rowLen_zero hj₀_lt0
  have hR_prev := colorColCells_ne_nil_of_cell hj₀_lt0_0 (hcol_lt (j₀ - 1) (by omega) 0 hj₀_lt0_0)
  have hB_ne_succ :=
    colorColCells_ne_nil_of_cell hj01p (hcol_gt (j₀ + 1) (Nat.lt_succ_self j₀) 0 hj01p)
  have hR_top := nice_prefix_top_ok hj₀_ge1 (by omega) hrow₁ hcol_lt
    ⟨j₀, by omega, colorColCells_ne_nil_of_cell (by omega) hcol_j0_0⟩
  have hB_top : ∀ j > j₀, ∃ j' < j, cCol μ col .blue j' ≠ [] := fun j hgt ↦ ⟨j₀, hgt, hB_ne_j0⟩
  obtain ⟨hp_j0_0, hp_j0_mid, hp_j0_bot_gt⟩ := nice_mixing_preds hj₀_ge1 hcl_j₀ hcol_j0_0
    hcol_j0_bot hB_left hR_right hR_prev hB_ne_succ
  refine AlphaColoring.ofBoxColor hBox hα col (nice_red_card hj₀_lt0 hCle hClt')
    (row_strict_of_adj fun i j hi ↦ ?_) (col_strict_of_adj fun i j hi ↦ ?_)
  · rcases (by omega : j + 1 < j₀ ∨ j + 1 = j₀ ∨ j = j₀ ∨ j₀ < j) with hlt | heq | heq | hgt
    · exact mono_adj_row_strict (hcol_lt j (by omega)) (hcol_lt _ hlt) (hR_top j (by omega)) hi
    · have hj_eq : j = j₀ - 1 := by omega
      have hi2 : i < μ.colLen j₀ := YoungDiagram.mem_iff_lt_colLen.mp (heq ▸ hi)
      have hi1 : i < μ.colLen (j₀ - 1) :=
        lt_of_lt_of_le hi2 (μ.colLen_anti (j₀ - 1) j₀ (Nat.sub_le j₀ 1))
      rw [show (⟨(i, j), (YoungDiagram.ofPartition lam).up_left_mem le_rfl (Nat.le_succ j) hi⟩ :
            ↥(YoungDiagram.ofPartition lam).cells) = cell i (j₀ - 1) hi1 from
          Subtype.ext (Prod.ext rfl hj_eq),
        show (⟨(i, j + 1), hi⟩ : ↥(YoungDiagram.ofPartition lam).cells) = cell i j₀ hi2 from
          Subtype.ext (Prod.ext rfl heq)]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rcases (by omega : j₀ = 1 ∨ 1 < j₀) with heq1 | _
        · have hsl0 : IsSlashedCol μ (colorFiber μ col .red) (j₀ - 1) := by
            have := ((hR_top 0 (by omega)).resolve_left (by simp)).2
            rwa [show (0 : ℕ) = j₀ - 1 by omega] at this
          refine mono_top_first_lt_of_term hi1 (hcol_lt _ (by omega)) (fun k hk ↦ by omega) hsl0
            (by rw [← hp_j0_0.2])
        · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
          have hp0 := colLen_pos_of_lt_rowLen_zero (by omega : j₀ - 2 < μ.rowLen 0)
          have hprev := colorColCells_ne_nil_of_cell hp0 (hcol_lt (j₀ - 2) (by omega) 0 hp0)
          change (predCell μ col (cell 0 (j₀ - 1) hi1)).1.2 < (predCell μ col (cell 0 j₀ hi2)).1.2
          rw [predCell_eq_of_color (hcol_lt _ (by omega) 0 hi1),
            (pred_top_of_prev (by omega : j₀ - 2 < j₀ - 1) hi1
              (hcol_lt _ (by omega) 0 hi1) hprev (fun _ _ _ ↦ by omega)).1, hp_j0_0.1]; omega
      · by_cases hbot : i + 1 < μ.colLen (j₀ - 1)
        · obtain ⟨hm1le, hrm1⟩ := mono_cUnsl_lt (hcol_lt (j₀ - 1) (by omega)) hi1 (by omega)
          have hp1 := pred_mono_unslashed_pos (hcol_lt (j₀ - 1) (by omega)) rfl hm1le hipos hrm1
          have hge2 : j₀ ≤ (predCell μ col (cell i j₀ hi2)).1.2 := by
            rcases (by omega : i + 1 < μ.colLen j₀ ∨ i = μ.colLen j₀ - 1) with hmid | hbot2
            · rw [hp_j0_mid i hipos hmid]
            · rw [cell_ext (h₂ := by omega) hbot2 rfl]; exact le_of_lt hp_j0_bot_gt
          exact colorPermutedTableau_lt_of_pred_snd_lt <| by
            change (predCell μ col (cell i (j₀ - 1) hi1)).1.2 < (predCell μ col (cell i j₀ hi2)).1.2
            rw [predCell_eq_of_color (hcol_lt (j₀ - 1) (by omega) i hi1), hp1]
            change j₀ - 1 < _; omega
        · have hle_col := μ.colLen_anti (j₀ - 1) j₀ (Nat.sub_le j₀ 1)
          have h1_le : (predCell μ col (cell i (j₀ - 1) hi1)).1.2 ≤ j₀ := by_contra fun hgt1 ↦ by
            have h1R := (predCell_color (col := col) (cell i (j₀ - 1) hi1)).trans
              (hcol_lt (j₀ - 1) (by omega) i hi1)
            exact BoxColor.noConfusion (h1R.symm.trans (hcol_gt _ (not_le.mp hgt1) _
              (YoungDiagram.mem_iff_lt_colLen.mp (predCell μ col (cell i (j₀ - 1) hi1)).2)))
          exact colorPermutedTableau_lt_of_pred_snd_lt (lt_of_le_of_lt h1_le
            (by have hce : cell i j₀ hi2 = cell (μ.colLen j₀ - 1) j₀ (by omega) :=
                  cell_ext (by omega) rfl
                rw [hce]; exact hp_j0_bot_gt))
    · subst heq; have hi2 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hi
      have hi1 : i < μ.colLen j := lt_of_lt_of_le hi2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact colorPermutedTableau_lt_of_pred_snd_lt <| by
          change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 0 (j + 1) hi2)).1.2
          rw [hp_j0_0.1, predCell_eq_of_color (hcol_gt (j + 1) (Nat.lt_succ_self j) 0 hi2),
            (pred_top_of_prev (Nat.lt_succ_self j) hi2 (hcol_gt (j + 1) (Nat.lt_succ_self j) 0 hi2)
              hB_ne_j0 (fun _ _ _ ↦ by omega)).1]; omega
      · by_cases hbot : i + 1 < μ.colLen j
        · have hge2 := pred_mono_pos_snd_ge (hcol_gt (j + 1) (Nat.lt_succ_self j)) hipos hi2
          refine colorPermutedTableau_lt_of_pred_snd_lt ?_
          change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell i (j + 1) hi2)).1.2
          rw [hp_j0_mid i hipos hbot,
            predCell_eq_of_color (hcol_gt (j + 1) (Nat.lt_succ_self j) i hi2)]
          exact lt_of_lt_of_le (Nat.lt_succ_self j) hge2
        · have hle_col := μ.colLen_anti j (j + 1) (Nat.le_succ j)
          have hce : cell i j hi1 = cell (μ.colLen j - 1) j (by omega) := cell_ext (by omega) rfl
          have hc1 : col (cell i j hi1) = .blue := by rw [hce]; exact hcol_j0_bot
          refine bot_adj_mono_lt hi1 hi2 hipos (by omega) (hcol_gt (j + 1) (Nat.lt_succ_self j))
            hc1 (getLast_colorColCells_of_last hi1 hc1 (fun r' _ _ ↦ by omega) _) ?_
          by_cases hslB : IsSlashedCol μ (colorFiber μ col .blue) j
          · exact Or.inl hslB
          · refine Or.inr ⟨hB_left, ?_⟩
            cases hL : cCol μ col .blue j with
            | nil => exact absurd hL hB_ne_j0
            | cons _ xs => cases xs with
              | nil => change (cCol μ col .blue j).length = 1; rw [hL]; rfl
              | cons _ _ =>
                exact absurd (isSlashedCol_iff.mpr ⟨by change 2 ≤ (cCol μ col .blue j).length
                                                       rw [hL]; simp,
                  j + 1, Nat.lt_succ_self j, hB_ne_succ⟩) hslB
    · exact mono_adj_row_strict (hcol_gt j hgt) (hcol_gt _ (by omega)) (Or.inl (hB_top j hgt)) hi
  · have hi2 : i + 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hi
    have hi1 : i < μ.colLen j := by omega
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · exact mono_col_strict (hcol_lt j hlt) (hR_top j hlt) hi
    · rcases (by omega : i + 2 = μ.colLen j ∨ i = 0 ∨ (1 ≤ i ∧ i + 2 < μ.colLen j)) with
          hbot | rfl | ⟨hi_ge1, hmid⟩
      · have hle : (predCell μ col (cell i j hi1)).1.2 ≤ j := by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [hp_j0_0.1]; omega
          · rw [hp_j0_mid i hipos (by omega)]
        exact colorPermutedTableau_lt_of_pred_snd_lt <| by
          change (predCell μ col (cell i j hi1)).1.2 < (predCell μ col (cell (i + 1) j hi2)).1.2
          have hce : cell (i + 1) j hi2 = cell (μ.colLen j - 1) j (by omega) :=
            cell_ext (by omega) rfl
          rw [hce]; exact lt_of_le_of_lt hle hp_j0_bot_gt
      · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
        change (predCell μ col (cell 0 j hi1)).1.2 < (predCell μ col (cell 1 j hi2)).1.2
        rw [hp_j0_0.1]
        rcases (by omega : 2 = μ.colLen j ∨ 2 < μ.colLen j) with h2 | hlt2
        · have hce : cell 1 j hi2 = cell (μ.colLen j - 1) j (by omega) := cell_ext (by omega) rfl
          rw [hce]; exact Nat.lt_trans (by omega) hp_j0_bot_gt
        · rw [hp_j0_mid 1 le_rfl hlt2]; omega
      · exact colorPermutedTableau_col_strict_mixing _ col j nB nR .blue hsum_j₀
          (by simpa using hnB) (fun _ ↦ by simpa using hcol_j0_0) hcol_j0_pos hB_left
          ⟨j + 1, Nat.lt_succ_self j, hB_ne_succ⟩ (by simpa using hR_right) hi_ge1
          (Nat.lt_succ_self i) hmid
    · exact mono_col_strict (hcol_gt j hgt) (Or.inl (hB_top j hgt)) hi

/-- Construction 4.4: explicit $\alpha$-coloring of $T_\lambda^\uparrow$
in the intermediate regime $\lambda'_1 < \alpha_2 < n - \lambda_1 + \lambda_2$. -/
noncomputable def niceColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hlo : (YoungDiagram.ofPartition lam).colLen 0 < a₂)
    (hhi : a₂ < n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  classical
  have _ := ha₂; have hex := exists_nice_col hα hrow₀ hlo hhi
  obtain ⟨hj₀_ge1, hj₀_lt1, hj₀_lt0, hCle, hClt⟩ := Classical.choose_spec hex
  by_cases hmix : a₂ = colSum (YoungDiagram.ofPartition lam) (Classical.choose hex)
  · exact niceColoringEq hα hBox hrow₁ hj₀_ge1 hj₀_lt1 hj₀_lt0 hlo hCle hClt hmix
  · exact niceColoringMix hα hBox hrow₁ hj₀_ge1 hj₀_lt1 hj₀_lt0 hCle hClt hmix

/-- Lemma 4.5: Construction 4.4 yields an $\alpha$-coloring of
$T_\lambda^\uparrow$. -/
theorem lemma_nice {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hlo : (YoungDiagram.ofPartition lam).colLen 0 < a₂)
    (hhi : a₂ < n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨niceColoring hα hBox ha₂ hrow₀ hrow₁ hlo hhi⟩

/-- Corollary of Lemma 4.5: shapes in the regime of Construction 4.4 are attainable for $\alpha$. -/
theorem mem_attainableShapes_of_nice {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : 3 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hrow₁ : 2 ≤ (YoungDiagram.ofPartition lam).rowLen 1)
    (hlo : (YoungDiagram.ofPartition lam).colLen 0 < a₂)
    (hhi : a₂ < n - (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_of_alphaColoring (isAdmissible_colSuperstandard _)
    (lemma_nice hα hBox ha₂ hrow₀ hrow₁ hlo hhi)

end Papers.arxiv_2412_18058
