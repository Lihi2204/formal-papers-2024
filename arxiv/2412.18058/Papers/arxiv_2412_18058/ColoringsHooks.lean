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
# Hook $\alpha$-Colorings for Two-Cycle Decompositions

Formalizes Construction 4.14 (`constr:hooks`) and Lemma 4.15 (`lemma:hook`) of
`arXiv:2412.18058v1` under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`:
every hook shape $\lambda \in \mathcal{B}_\alpha$ for a two-part cycle type
$\alpha = (\alpha_1, \alpha_2)$ with $\alpha_2 \ge 3$ (excluding the table exceptions
$\alpha = (n/2, n/2)$ with $\lambda = (n-2, 1, 1)$ or $4 \mid n$ and $\lambda = (3, 1^{n-3})$,
and the case $\alpha_2 = \lambda'_1 = 3$ handled separately) admits an $\alpha$-coloring of
$T_\lambda^\uparrow$ and therefore belongs to $\mathcal{S}_\alpha$.

## Main declarations

- `Papers.arxiv_2412_18058.hookColoring`: explicit $\alpha$-coloring of
  `StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)` for hook shapes
  (Construction 4.14).
- `Papers.arxiv_2412_18058.lemma_hook`: nonemptiness of the hook $\alpha$-coloring (Lemma 4.15).
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_hook`: attainability `lam ∈ attainableShapes α`
  for hook shapes via Lemma 4.2.

## Source correspondence

Formalizes Section 4.4 (`main.tex:1324-1436`) of `arXiv:2412.18058v1`:

- `\label{constr:hooks}` (`main.tex:1324-1402`): `hookColoring`.
- `\label{lemma:hook}` (`main.tex:1404-1436`): `lemma_hook`, `mem_attainableShapes_of_hook`.

## Formalization Notes

None (note: `main.tex:1328` prints the divisibility condition as $n \mid 4$, whereas
`main.tex:186, 1420, 1596` confirm the intended condition is $4 \mid n$).
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Hook geometry and two-part arithmetic -/

private abbrev hCell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩

private abbrev hPred (μ : YoungDiagram) (col : ↥μ.cells → BoxColor) (c : BoxColor)
    (u : ↥μ.cells) : ↥μ.cells :=
  (colorCellCycle μ (colorFiber μ col c))⁻¹ u

private theorem twoPart_stats {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂) :
    a₁ + a₂ = n ∧ a₂ ≤ a₁ ∧
      (YoungDiagram.ofPartition lam).colLen 0 ≤ n - 2 ∧
      (YoungDiagram.ofPartition lam).rowLen 0 ≤ n - 2 := by
  have hparts : α.parts = ({a₁, a₂} : Multiset ℕ) := by
    have := α.parts.sort_eq (· ≥ ·); rw [hα] at this; exact this.symm
  have hsum : a₁ + a₂ = n := by
    have := α.parts_sum; rw [hparts] at this; simpa using this
  have hle : a₂ ≤ a₁ := by
    have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw
    exact (List.pairwise_cons.mp hpw).1 a₂ (List.mem_singleton.mpr rfl)
  have hcard : α.parts.card = 2 := by rw [hparts]; rfl
  have hnot1 : (1 : ℕ) ∉ α.parts := by rw [hparts]; simp; omega
  have hnot2 : (2 : ℕ) ∉ α.parts := by rw [hparts]; simp; omega
  have hc1 : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr hnot1
  have hc2 : α.parts.count 2 = 0 := Multiset.count_eq_zero.mpr hnot2
  obtain ⟨hR, hC⟩ := mem_boundingBox_iff.mp hBox
  simp only [boundingRowBound_apply, boundingColBound_apply, hcard, hc1, hc2, hnot1,
    ↓reduceIte, add_zero] at hR hC
  exact ⟨hsum, hle, hR, hC⟩

private theorem hook_colLen_of_pos {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0) : μ.colLen j = 1 := by
  have h0 : (0, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hjL
  have h1 : (1, j) ∉ μ := fun h ↦ by
    have := YoungDiagram.mem_iff_lt_rowLen.mp h; omega
  have hgt : 0 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp h0
  have hle : ¬ (1 < μ.colLen j) := fun h ↦ h1 (YoungDiagram.mem_iff_lt_colLen.mpr h)
  omega

private theorem hook_row_zero_of_col_pos {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {i j : ℕ} (hj : 1 ≤ j) (hmem : (i, j) ∈ μ) : i = 0 := by
  by_contra hi
  have h1 : (1, j) ∈ μ := μ.up_left_mem (by omega) le_rfl hmem
  have := YoungDiagram.mem_iff_lt_rowLen.mp h1; omega

private theorem hook_col_zero_of_row_pos {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {i j : ℕ} (hi : 1 ≤ i) (hmem : (i, j) ∈ μ) : j = 0 := by
  by_contra hj
  exact absurd (hook_row_zero_of_col_pos hrow₁ (by omega) hmem) (by omega)

private theorem hook_colLen_add_rowLen {n : ℕ} {lam : n.Partition}
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1) :
    (YoungDiagram.ofPartition lam).colLen 0 + (YoungDiagram.ofPartition lam).rowLen 0 = n + 1 ∧
      1 ≤ (YoungDiagram.ofPartition lam).rowLen 0 := by
  set μ := YoungDiagram.ofPartition lam
  have hL1 : 1 ≤ μ.rowLen 0 := by
    have := μ.rowLen_anti 0 1 (Nat.zero_le 1); omega
  have hcard : μ.card = ((List.range (μ.rowLen 0)).map μ.colLen).sum := by
    have hlen : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
      rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
      exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
    rw [hlen, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]
  have hsum : ((List.range (μ.rowLen 0)).map μ.colLen).sum = μ.colLen 0 + (μ.rowLen 0 - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, μ.rowLen 0 = m + 1 := ⟨μ.rowLen 0 - 1, by omega⟩
    rw [hm, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hones : ((List.range m).map (μ.colLen ∘ Nat.succ)).sum = m := by
      rw [List.map_congr_left (g := fun _ ↦ 1) fun k hk ↦ by
        simp only [Function.comp_def]
        exact hook_colLen_of_pos hrow₁ (by omega) (by rw [hm]; have := List.mem_range.mp hk; omega)]
      simp
    rw [hones]; omega
  have hμcard : μ.card = n := YoungDiagram.card_ofPartition lam
  omega

private noncomputable def ofBoxColor_hook {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hBox : lam ∈ boundingBox α) (hα : α.parts.sort (· ≥ ·) = [a₁, a₂])
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (col : ↥(YoungDiagram.ofPartition lam).cells → BoxColor)
    (hRed : (colorFiber (YoungDiagram.ofPartition lam) col .red).card = a₂)
    (hrow : ∀ j : ℕ, (hj : j + 1 < (YoungDiagram.ofPartition lam).rowLen 0) →
      colorPermutedTableau
          (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau col
          ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ <
        colorPermutedTableau
          (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau col
          ⟨(0, j + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩)
    (hcol : ∀ ⦃i₁ i₂ : ℕ⦄ (hi : i₁ < i₂) (hi₂ : i₂ < (YoungDiagram.ofPartition lam).colLen 0),
      colorPermutedTableau
          (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau col
          ⟨(i₁, 0), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ <
        colorPermutedTableau
          (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)).toTableau col
          ⟨(i₂, 0), YoungDiagram.mem_iff_lt_colLen.mpr hi₂⟩) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  AlphaColoring.ofBoxColor hBox hα col hRed
    (fun i j₁ j₂ hj hc ↦ by
      have hi0 : i = 0 := hook_row_zero_of_col_pos hrow₁ (by omega) hc
      subst hi0
      have hj₂ : j₂ < (YoungDiagram.ofPartition lam).rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp hc
      induction j₂ with
      | zero => omega
      | succ j₂ ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (ih hlt (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)) (by omega)).trans
            (hrow j₂ hj₂)
        · exact hrow j₁ hj₂)
    (fun i₁ i₂ j hi hc ↦ by
      have hj0 : j = 0 := hook_col_zero_of_row_pos hrow₁ (by omega) hc
      subst hj0
      exact hcol hi (YoungDiagram.mem_iff_lt_colLen.mp hc))

private def hookBoxColor {μ : YoungDiagram} (fCol fTail : ℕ → BoxColor) (u : ↥μ.cells) : BoxColor :=
  if u.1.2 = 0 then fCol u.1.1 else fTail (u.1.2 - 1)

private theorem hookBoxColor_col0 {μ : YoungDiagram} (fCol fTail : ℕ → BoxColor)
    {r : ℕ} (hr : (r, 0) ∈ μ) : hookBoxColor fCol fTail ⟨(r, 0), hr⟩ = fCol r := by
  simp [hookBoxColor]

private theorem card_colorFiber_hookBoxColor {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    (fCol fTail : ℕ → BoxColor) (c : BoxColor) :
    (colorFiber μ (hookBoxColor fCol fTail) c).card =
      ((Finset.range (μ.colLen 0)).filter (fun r ↦ fCol r = c)).card +
      ((Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = c)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := colorFiber μ (hookBoxColor fCol fTail) c) (p := fun u : ↥μ.cells ↦ u.1.2 = 0)
  rw [← hsplit]; congr 1
  · refine Finset.card_bij (fun u _ ↦ u.1.1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun r hr ↦ ?_)
    · simp only [Finset.mem_filter, mem_colorFiber, Finset.mem_range] at hu ⊢
      refine ⟨YoungDiagram.mem_iff_lt_colLen.mp (hu.2 ▸ u.2), ?_⟩
      simpa [hookBoxColor, hu.2] using hu.1
    · simp only [Finset.mem_filter] at hu₁ hu₂
      exact Subtype.ext (Prod.ext h (hu₁.2.trans hu₂.2.symm))
    · simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨hCell r 0 hr.1, ?_, rfl⟩
      simp [mem_colorFiber, hookBoxColor, hr.2]
  · refine Finset.card_bij (fun u _ ↦ u.1.2 - 1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, mem_colorFiber, Finset.mem_range] at hu ⊢
      have hpos : 1 ≤ u.1.2 := Nat.pos_of_ne_zero hu.2
      have hi0 : u.1.1 = 0 := hook_row_zero_of_col_pos hrow₁ hpos u.2
      have hjL : u.1.2 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp (hi0 ▸ u.2)
      exact ⟨by omega, by simpa [hookBoxColor, hu.2] using hu.1⟩
    · simp only [Finset.mem_filter] at hu₁ hu₂
      have hp₁ : 1 ≤ u₁.1.2 := Nat.pos_of_ne_zero hu₁.2
      have hp₂ : 1 ≤ u₂.1.2 := Nat.pos_of_ne_zero hu₂.2
      have hi₁ := hook_row_zero_of_col_pos hrow₁ hp₁ u₁.2
      have hi₂ := hook_row_zero_of_col_pos hrow₁ hp₂ u₂.2
      exact Subtype.ext (Prod.ext (hi₁.trans hi₂.symm) (by omega))
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hmem : (0, k + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      refine ⟨⟨(0, k + 1), hmem⟩, ?_, by simp⟩
      simp [mem_colorFiber, hookBoxColor, hk.2]

/-! ### Hook arrow-tour predecessor lemmas -/

private theorem map_fst_colorColCells {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (c : BoxColor)
    (j : ℕ) (f : ℕ → BoxColor) (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), col (hCell r j hr) = f r) :
    (colorColCells μ (colorFiber μ col c) j).map (·.1.1) =
      (List.range (μ.colLen j)).filter (fun r ↦ f r = c) := by
  rw [colorColCells_def, List.filter_map, List.map_map,
    show List.range (μ.colLen j) = (List.finRange (μ.colLen j)).map Fin.val from
      List.ext_getElem (by simp) fun i _ _ ↦ by simp, List.filter_map]
  exact congrArg (List.map Fin.val) (List.filter_congr fun r _ ↦ by
    simp [mem_colorFiber, hf r.val r.isLt])

private theorem colorColCells_eq_of_map_fst {μ : YoungDiagram} {col : ↥μ.cells → BoxColor}
    {c : BoxColor} {j : ℕ} {L : List ↥μ.cells} (hL : ∀ u ∈ L, u.1.2 = j)
    (hmap : (colorColCells μ (colorFiber μ col c) j).map (·.1.1) = L.map (·.1.1)) :
    colorColCells μ (colorFiber μ col c) j = L := by
  have hlen : (colorColCells μ (colorFiber μ col c) j).length = L.length := by
    have := congrArg List.length hmap; simpa using this
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hfst : ((colorColCells μ (colorFiber μ col c) j)[i]'hi₁).1.1 = (L[i]'hi₂).1.1 := by
    have := congrArg (fun l : List ℕ ↦ l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at this
    exact this
  have hsnd₁ : ((colorColCells μ (colorFiber μ col c) j)[i]'hi₁).1.2 = j :=
    (mem_colorColCells.mp (List.getElem_mem hi₁)).2
  have hsnd₂ : (L[i]'hi₂).1.2 = j := hL _ (List.getElem_mem hi₂)
  exact Subtype.ext (Prod.ext hfst (hsnd₁.trans hsnd₂.symm))

private theorem hook_cCol_tail_eq_singleton {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0)
    (hc : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c) :
    colorColCells μ (colorFiber μ col c) j =
      [⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩] := by
  have hlen : μ.colLen j = 1 := hook_colLen_of_pos hrow₁ hj1 hjL
  refine colorColCells_eq_of_map_fst (by simp) ?_
  rw [map_fst_colorColCells col c j (fun _ ↦ c) fun r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0; exact hc, hlen]
  simp

private theorem hook_cCol_tail_eq_nil {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0)
    (hc : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ ≠ c) :
    colorColCells μ (colorFiber μ col c) j = [] := by
  have hlen : μ.colLen j = 1 := hook_colLen_of_pos hrow₁ hj1 hjL
  refine colorColCells_eq_of_map_fst (by simp) ?_
  rw [map_fst_colorColCells col c j (fun _ ↦ c.opp) fun r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0
    cases h : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ <;> cases c <;> simp_all, hlen]
  simp [BoxColor.opp_ne_self]

private theorem hook_not_slashed_pos {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {S : Finset ↥μ.cells} {j : ℕ} (hj1 : 1 ≤ j) : ¬ IsSlashedCol μ S j := by
  intro hsl
  obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
  have hle : (colorColCells μ S j).length ≤ μ.colLen j := by
    rw [colorColCells_def]
    exact (List.length_filter_le _ _).trans (by simp)
  by_cases hjL : j < μ.rowLen 0
  · have := hook_colLen_of_pos hrow₁ hj1 hjL; omega
  · have := colorColCells_eq_nil_of_le (S := S) (not_lt.mp hjL); simp [this] at h2

private theorem hook_cUnsl_tail_eq_singleton {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0)
    (hc : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c) :
    colorUnslashedCells μ (colorFiber μ col c) j =
      [⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩] := by
  rw [colorUnslashedCells_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hook_not_slashed_pos hrow₁ hj1),
    hook_cCol_tail_eq_singleton hrow₁ hj1 hjL hc]

private theorem hook_pred_tail_of_prev_tail {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂)
    (hj₂ : j₂ < μ.rowLen 0)
    (hc₁ : col ⟨(0, j₁), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = c)
    (hc₂ : col ⟨(0, j₂), YoungDiagram.mem_iff_lt_rowLen.mpr hj₂⟩ = c)
    (hmid : ∀ k, j₁ < k → (hk : k < j₂) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ ≠ c) :
    hPred μ col c ⟨(0, j₂), YoungDiagram.mem_iff_lt_rowLen.mpr hj₂⟩ =
      ⟨(0, j₁), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ := by
  have h1 := hook_cCol_tail_eq_singleton hrow₁ hj₁ (by omega) hc₁
  have h2 := hook_cCol_tail_eq_singleton hrow₁ (by omega) hj₂ hc₂
  have hu1 := hook_cUnsl_tail_eq_singleton hrow₁ hj₁ (by omega) hc₁
  have hne₁ : colorColCells μ (colorFiber μ col c) j₁ ≠ [] := by rw [h1]; simp
  have hne₂ : colorColCells μ (colorFiber μ col c) j₂ ≠ [] := by rw [h2]; simp
  have hemp : ∀ k, j₁ < k → k < j₂ → colorColCells μ (colorFiber μ col c) k = [] :=
    fun k hk₁ hk₂ ↦ hook_cCol_tail_eq_nil hrow₁ (by omega) (by omega) (hmid k hk₁ hk₂)
  have hinv := colorCellCycle_inv_top_of_prev hj₁₂ hne₁ hne₂ hemp
  have hlhs : (colorColCells μ (colorFiber μ col c) j₂)[0]'(List.length_pos_iff.mpr hne₂) =
      ⟨(0, j₂), YoungDiagram.mem_iff_lt_rowLen.mpr hj₂⟩ := by simp [h2]
  have hrhs : (colorUnslashedCells μ (colorFiber μ col c) j₁)[
      (colorUnslashedCells μ (colorFiber μ col c) j₁).length / 2]'(Nat.div_lt_self
      (List.length_pos_iff.mpr (mt colorUnslashedCells_eq_nil_iff.mp hne₁)) (by decide)) =
      ⟨(0, j₁), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ := by simp [hu1]
  simpa only [hPred, hlhs, hrhs] using hinv

private theorem hook_pred_tail_of_first {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0)
    (hc : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c)
    (h0 : colorColCells μ (colorFiber μ col c) 0 ≠ [])
    (hmid : ∀ k, 0 < k → (hk : k < j) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ ≠ c)
    {u : ↥μ.cells} (hu : colTerminalCell μ col c 0 = some u) :
    hPred μ col c ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = u := by
  have hj := hook_cCol_tail_eq_singleton hrow₁ hj1 hjL hc
  have hnej : colorColCells μ (colorFiber μ col c) j ≠ [] := by rw [hj]; simp
  have hinv := colorCellCycle_inv_top_of_prev_terminal (by omega : 0 < j) h0 hnej
    (fun k hk₁ hk₂ ↦ hook_cCol_tail_eq_nil hrow₁ (by omega) (by omega) (hmid k hk₁ hk₂)) hu
  have hlhs : (colorColCells μ (colorFiber μ col c) j)[0]'(List.length_pos_iff.mpr hnej) =
      ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by simp [hj]
  simpa only [hPred, hlhs] using hinv

private theorem hook_pred_tail_snd_lt {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < μ.rowLen 0)
    (hc : col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c)
    (h0 : colorColCells μ (colorFiber μ col c) 0 ≠ []) :
    (hPred μ col c ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩).1.2 < j ∧
      (∀ (hj2 : 2 ≤ j), col ⟨(0, j - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ ≠ c →
        (hPred μ col c ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩).1.2 < j - 1) := by
  let S := (Finset.range j).filter (fun k ↦ colorColCells μ (colorFiber μ col c) k ≠ [])
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩
  let j₁ := S.max' ⟨0, h0S⟩
  have hj₁S := Finset.max'_mem S ⟨0, h0S⟩
  have hj₁lt : j₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp hj₁S).1
  have hne₁ : colorColCells μ (colorFiber μ col c) j₁ ≠ [] := (Finset.mem_filter.mp hj₁S).2
  have hj_eq := hook_cCol_tail_eq_singleton hrow₁ hj1 hjL hc
  have hnej : colorColCells μ (colorFiber μ col c) j ≠ [] := by rw [hj_eq]; simp
  have hemp : ∀ k, j₁ < k → k < j → colorColCells μ (colorFiber μ col c) k = [] :=
    fun k hk₁ hk₂ ↦ by
    by_contra hnek
    exact not_lt_of_ge (Finset.le_max' S k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₂, hnek⟩)) hk₁
  have hinv := colorCellCycle_inv_top_of_prev hj₁lt hne₁ hnej hemp
  have hlhs : (colorColCells μ (colorFiber μ col c) j)[0]'(List.length_pos_iff.mpr hnej) =
      ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by simp [hj_eq]
  have hsnd : (hPred μ col c ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩).1.2 = j₁ := by
    rw [hPred, ← hlhs, hinv]; exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
  refine ⟨hsnd ▸ hj₁lt, fun hj2 hne_prev ↦ ?_⟩
  rw [hsnd]
  have hne_eq : j₁ ≠ j - 1 := fun heq ↦
    hne₁ (heq ▸ hook_cCol_tail_eq_nil hrow₁ (by omega) (by omega) hne_prev)
  omega

private theorem hook_row_strict_tail_step {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor}
    (hB0 : colorColCells μ (colorFiber μ col .blue) 0 ≠ [])
    (hR0 : colorColCells μ (colorFiber μ col .red) 0 ≠ [])
    {j : ℕ} (hj2 : 2 ≤ j) (hjL : j + 1 < μ.rowLen 0)
    (halt : col ⟨(0, j + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ ≠
        col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ →
      col ⟨(0, j - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ =
        col ⟨(0, j + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        ⟨(0, j + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by
  set c₁ := col ⟨(0, j), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩
  set c₂ := col ⟨(0, j + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩
  have hc₁0 : colorColCells μ (colorFiber μ col c₁) 0 ≠ [] := by cases c₁ <;> assumption
  refine colorPermutedTableau_lt_of_pred_snd_lt ?_
  by_cases heq : c₂ = c₁
  · have hlt := (hook_pred_tail_snd_lt hrow₁ (by omega) (by omega) rfl hc₁0).1
    have hp := hook_pred_tail_of_prev_tail hrow₁ (by omega) (Nat.lt_succ_self j) hjL
      (heq.symm) rfl (fun k hk₁ hk₂ ↦ by omega)
    change (hPred μ col c₁ _).1.2 < (hPred μ col c₂ _).1.2
    rw [hp]; exact hlt
  · have hprev : col ⟨(0, j - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = c₂ := halt heq
    have hlt := (hook_pred_tail_snd_lt hrow₁ (by omega) (by omega) rfl hc₁0).2 hj2
      (by rw [hprev]; exact heq)
    have hp := hook_pred_tail_of_prev_tail hrow₁ (by omega) (by omega : j - 1 < j + 1) hjL
      hprev rfl (fun k hk₁ hk₂ ↦ by
        have hk : k = j := by omega
        subst hk; exact Ne.symm heq)
    change (hPred μ col c₁ _).1.2 < (hPred μ col c₂ _).1.2
    rw [hp]; exact hlt

private theorem hook_pred_slashed_zero {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor}
    (h2 : 2 ≤ (colorColCells μ (colorFiber μ col c) 0).length)
    {j_last : ℕ} (hj1 : 1 ≤ j_last) (hjL : j_last < μ.rowLen 0)
    (hc : col ⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c)
    (hlast : ∀ k, j_last < k → (hk : k < μ.rowLen 0) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr hk⟩ ≠ c) :
    hPred μ col c ((colorColCells μ (colorFiber μ col c) 0).getLast
      (by intro h; simp [h] at h2)) =
      ⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by
  have hjl := hook_cCol_tail_eq_singleton hrow₁ hj1 hjL hc
  have hnejl : colorColCells μ (colorFiber μ col c) j_last ≠ [] := by rw [hjl]; simp
  have hujl := hook_cUnsl_tail_eq_singleton hrow₁ hj1 hjL hc
  have hsl : IsSlashedCol μ (colorFiber μ col c) 0 :=
    isSlashedCol_iff.mpr ⟨h2, j_last, by omega, hnejl⟩
  have hlast' : ∀ k > j_last, colorColCells μ (colorFiber μ col c) k = [] := fun k hk ↦ by
    by_cases hkL : k < μ.rowLen 0
    · exact hook_cCol_tail_eq_nil hrow₁ (by omega) hkL (hlast k hk hkL)
    · exact colorColCells_eq_nil_of_le (not_lt.mp hkL)
  have hnosl : ∀ k > 0, ¬ IsSlashedCol μ (colorFiber μ col c) k := fun k hk ↦
    hook_not_slashed_pos hrow₁ (by omega)
  have hinv := (colorCellCycle_inv_slashed hsl).2 hnejl hlast' hnosl
  have hrhs : (colorUnslashedCells μ (colorFiber μ col c) j_last)[
      (colorUnslashedCells μ (colorFiber μ col c) j_last).length / 2]'(Nat.div_lt_self
      (List.length_pos_iff.mpr (mt colorUnslashedCells_eq_nil_iff.mp hnejl)) (by decide)) =
      ⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by simp [hujl]
  simpa only [hPred, hrhs] using hinv

private theorem hook_pred_singleton_zero {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {c : BoxColor} {u : ↥μ.cells}
    (h0 : colorColCells μ (colorFiber μ col c) 0 = [u])
    {j_last : ℕ} (hj1 : 1 ≤ j_last) (hjL : j_last < μ.rowLen 0)
    (hc : col ⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ = c)
    (hlast : ∀ k, j_last < k → (hk : k < μ.rowLen 0) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr hk⟩ ≠ c) :
    hPred μ col c u = ⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩ := by
  have hne0 : colorColCells μ (colorFiber μ col c) 0 ≠ [] := by rw [h0]; simp
  have hu_mem : u ∈ colorColCells μ (colorFiber μ col c) 0 := by rw [h0]; simp
  have htour_ne : colorTour μ (colorFiber μ col c) ≠ [] := by
    intro h
    have hmem : u ∈ colorTour μ (colorFiber μ col c) :=
      mem_colorTour.mpr (mem_colorColCells.mp hu_mem).1
    simp [h] at hmem
  have hinv := colorCellCycle_inv_top_first hne0 (fun k hk ↦ by omega) htour_ne
  have hlhs : (colorColCells μ (colorFiber μ col c) 0)[0]'(List.length_pos_iff.mpr hne0) = u := by
    simp [h0]
  rw [hPred, ← hlhs, hinv]
  have hnosl : ∀ j, ¬ IsSlashedCol μ (colorFiber μ col c) j := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · intro hsl; obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl; simp [h0] at h2
    · exact hook_not_slashed_pos hrow₁ hj
  have hS_nil : colorSlashedCells μ (colorFiber μ col c) = [] := by
    rw [colorSlashedCells_def]
    exact List.filterMap_eq_nil_iff.mpr fun j _ ↦ by
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h (hnosl j)]
  have htour_eq : colorTour μ (colorFiber μ col c) =
      ((List.range j_last).flatMap fun j ↦
        colSpiral (colorUnslashedCells μ (colorFiber μ col c) j)) ++
      [⟨(0, j_last), YoungDiagram.mem_iff_lt_rowLen.mpr hjL⟩] := by
    rw [colorTour_def, hS_nil, List.reverse_nil, List.append_nil]
    have hsplit : List.range (μ.rowLen 0) =
        List.range j_last ++ [j_last] ++ (List.range (μ.rowLen 0)).drop (j_last + 1) := by
      have h1 : (List.range (μ.rowLen 0)).take j_last = List.range j_last := by
        simp [Nat.min_eq_left hjL.le]
      have h2 : (List.range (μ.rowLen 0)).drop j_last =
          j_last :: (List.range (μ.rowLen 0)).drop (j_last + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjL]), List.getElem_range]
      conv_lhs => rw [← List.take_append_drop j_last (List.range (μ.rowLen 0)), h1, h2]
      simp [List.append_assoc]
    have hsuf : ((List.range (μ.rowLen 0)).drop (j_last + 1)).flatMap
        (fun j ↦ colSpiral (colorUnslashedCells μ (colorFiber μ col c) j)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
        have hki : j_last < j_last + 1 + i := by omega
        have hkL : j_last + 1 + i < μ.rowLen 0 := by simp at hi; omega
        have hnil := hook_cCol_tail_eq_nil hrow₁ (by omega) hkL (hlast _ hki hkL)
        simp [colorUnslashedCells_eq_nil_iff.mpr hnil]
    rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hsuf,
      List.append_nil, hook_cUnsl_tail_eq_singleton hrow₁ hj1 hjL hc]
    simp [colSpiral_def]
  simp [htour_eq]

private theorem hook_col_strict_spiral_full {μ : YoungDiagram} (hrow₁ : μ.rowLen 1 = 1)
    {col : ↥μ.cells → BoxColor} {nB nR : ℕ} {o : BoxColor}
    (hn : nB + nR = μ.colLen 0) (hB : 2 ≤ nB) (hR : 2 ≤ nR)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (hCell r 0 hr) = spiralColor nB nR o r)
    {j_in j_out : ℕ} (hjin1 : 1 ≤ j_in) (hjin_lt : j_in < j_out) (hjoutL : j_out < μ.rowLen 0)
    (hcin : col ⟨(0, j_in), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = o.opp)
    (hlast_in : ∀ k, j_in < k → (hk : k < μ.rowLen 0) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr hk⟩ ≠ o.opp)
    (hcout : col ⟨(0, j_out), YoungDiagram.mem_iff_lt_rowLen.mpr hjoutL⟩ = o)
    (hlast_out : ∀ k, j_out < k → (hk : k < μ.rowLen 0) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr hk⟩ ≠ o)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen 0) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (hCell i₁ 0 (by omega)) <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
        (hCell i₂ 0 hi₂) := by
  have hOut2 : 2 ≤ o.choose nB nR := by cases o <;> simp <;> omega
  have hIn2 : 2 ≤ o.choose nR nB := by cases o <;> simp <;> omega
  have hne_in : colorColCells μ (colorFiber μ col o.opp) j_in ≠ [] := by
    rw [hook_cCol_tail_eq_singleton hrow₁ hjin1 (by omega) hcin]; simp
  have hne_out : colorColCells μ (colorFiber μ col o) j_out ≠ [] := by
    rw [hook_cCol_tail_eq_singleton hrow₁ (by omega) hjoutL hcout]; simp
  have hB_right : ∃ j' > 0, colorColCells μ (colorFiber μ col .blue) j' ≠ [] := by
    cases o
    · exact ⟨j_out, by omega, hne_out⟩
    · exact ⟨j_in, by omega, by simpa using hne_in⟩
  have hR_right : ∃ j' > 0, colorColCells μ (colorFiber μ col .red) j' ≠ [] := by
    cases o
    · exact ⟨j_in, by omega, by simpa using hne_in⟩
    · exact ⟨j_out, by omega, hne_out⟩
  have hlen0 : ∀ c : BoxColor, (colorColCells μ (colorFiber μ col c) 0).length = c.choose nB nR :=
    fun c ↦ by
      have hmap := map_fst_colorColCells col c 0 (spiralColor nB nR o) hcol0
      rw [← List.length_map (·.1.1), hmap, ← hn]
      have hfin := count_spiralColor nB nR o c
      rw [show (Finset.range (nB + nR)).filter (fun r ↦ spiralColor nB nR o r = c) =
          ((List.range (nB + nR)).filter (fun r ↦ spiralColor nB nR o r = c)).toFinset from
        Finset.ext fun r ↦ by simp] at hfin
      rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hfin
  have hbot : col (hCell (μ.colLen 0 - 1) 0 (by omega)) = o := by
    rw [hcol0, ← hn]; exact spiralColor_bottom (by omega)
  have hbot2 : col (hCell (μ.colLen 0 - 2) 0 (by omega)) = o.opp := by
    rw [hcol0, ← hn]; exact spiralColor_second_from_bottom (by omega) (by omega)
  have hne0_out : colorColCells μ (colorFiber μ col o) 0 ≠ [] := by
    intro h; have := hlen0 o; simp [h] at this; omega
  have hne0_in : colorColCells μ (colorFiber μ col o.opp) 0 ≠ [] := by
    intro h; have := hlen0 o.opp; simp [h] at this; cases o <;> simp at this <;> omega
  have hlast0_out : (colorColCells μ (colorFiber μ col o) 0).getLast hne0_out =
      hCell (μ.colLen 0 - 1) 0 (by omega) := by
    have hmem : hCell (μ.colLen 0 - 1) 0 (by omega) ∈ colorColCells μ (colorFiber μ col o) 0 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot, rfl⟩
    have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col o) 0
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    have hlen_pos : 0 < (colorColCells μ (colorFiber μ col o) 0).length :=
      List.length_pos_iff.mpr hne0_out
    rw [List.getLast_eq_getElem hne0_out]
    by_contra hne_last
    have hklt : k < (colorColCells μ (colorFiber μ col o) 0).length - 1 := by
      have : k ≠ (colorColCells μ (colorFiber μ col o) 0).length - 1 :=
        fun he ↦ hne_last (by subst he; exact heq)
      omega
    have hlt := (List.pairwise_iff_getElem.mp hpw) k
      ((colorColCells μ (colorFiber μ col o) 0).length - 1) hk (by omega) hklt
    rw [heq] at hlt
    set w := (colorColCells μ (colorFiber μ col o) 0)[
      (colorColCells μ (colorFiber μ col o) 0).length - 1]'(by omega)
    have hw_snd : w.1.2 = 0 := (mem_colorColCells.mp (List.getElem_mem _)).2
    have hltH : w.1.1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (hw_snd ▸ w.2)
    change μ.colLen 0 - 1 < w.1.1 at hlt
    omega
  have hlast0_in : (colorColCells μ (colorFiber μ col o.opp) 0).getLast hne0_in =
      hCell (μ.colLen 0 - 2) 0 (by omega) := by
    have hmem : hCell (μ.colLen 0 - 2) 0 (by omega) ∈
        colorColCells μ (colorFiber μ col o.opp) 0 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot2, rfl⟩
    have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col o.opp) 0
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    have hlen_pos : 0 < (colorColCells μ (colorFiber μ col o.opp) 0).length :=
      List.length_pos_iff.mpr hne0_in
    rw [List.getLast_eq_getElem hne0_in]
    by_contra hne_last
    have hklt : k < (colorColCells μ (colorFiber μ col o.opp) 0).length - 1 := by
      have : k ≠ (colorColCells μ (colorFiber μ col o.opp) 0).length - 1 :=
        fun he ↦ hne_last (by subst he; exact heq)
      omega
    have hlt := (List.pairwise_iff_getElem.mp hpw) k
      ((colorColCells μ (colorFiber μ col o.opp) 0).length - 1) hk (by omega) hklt
    rw [heq] at hlt
    set w := (colorColCells μ (colorFiber μ col o.opp) 0)[
      (colorColCells μ (colorFiber μ col o.opp) 0).length - 1]'(by omega)
    have hw_snd : w.1.2 = 0 := (mem_colorColCells.mp (List.getElem_mem _)).2
    have hw_col : col w = o.opp := mem_colorFiber.mp (mem_colorColCells.mp (List.getElem_mem _)).1
    have hw_lt : w.1.1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (hw_snd ▸ w.2)
    change μ.colLen 0 - 2 < w.1.1 at hlt
    have hw_fst : w.1.1 = μ.colLen 0 - 1 := by omega
    have hw_eq : w = hCell (μ.colLen 0 - 1) 0 (by omega) := Subtype.ext (Prod.ext hw_fst hw_snd)
    rw [hw_eq, hbot] at hw_col
    exact BoxColor.opp_ne_self o hw_col.symm
  have hpred_bot : hPred μ col o (hCell (μ.colLen 0 - 1) 0 (by omega)) =
      ⟨(0, j_out), YoungDiagram.mem_iff_lt_rowLen.mpr hjoutL⟩ := by
    rw [← hlast0_out]
    exact hook_pred_slashed_zero hrow₁ (by rw [hlen0]; exact hOut2) (by omega) hjoutL
      hcout hlast_out
  have hpred_bot2 : hPred μ col o.opp (hCell (μ.colLen 0 - 2) 0 (by omega)) =
      ⟨(0, j_in), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ := by
    rw [← hlast0_in]
    exact hook_pred_slashed_zero hrow₁
      (by rw [hlen0]; cases o <;> simp at hIn2 ⊢ <;> omega) hjin1 (by omega) hcin hlast_in
  have hpred_mid_snd : ∀ (r : ℕ) (hr : r + 2 < μ.colLen 0),
      (hPred μ col (col (hCell r 0 (by omega))) (hCell r 0 (by omega))).1.2 = 0 := fun r hr ↦ by
    set c := col (hCell r 0 (by omega))
    have hc2 : 2 ≤ (colorColCells μ (colorFiber μ col c) 0).length := by
      rw [hlen0]; cases c <;> simp <;> omega
    have hsl : IsSlashedCol μ (colorFiber μ col c) 0 :=
      isSlashedCol_iff.mpr ⟨hc2, by cases c <;> [exact hB_right; exact hR_right]⟩
    have hmem_col : hCell r 0 (by omega) ∈ colorColCells μ (colorFiber μ col c) 0 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr rfl, rfl⟩
    have hne_last : hCell r 0 (by omega) ≠
        (colorColCells μ (colorFiber μ col c) 0).getLast (colorColCells_ne_nil_of_slashed hsl) := by
      intro heq
      have hfst := congrArg (fun x : ↥μ.cells ↦ x.1.1) heq
      have hcases : c = o ∨ c = o.opp := by cases c <;> cases o <;> simp
      rcases hcases with hco | hcopp
      · have hle : (colorColCells μ (colorFiber μ col c) 0).getLast
            (colorColCells_ne_nil_of_slashed hsl) = hCell (μ.colLen 0 - 1) 0 (by omega) := by
          simp only [hco]; exact hlast0_out
        rw [hle] at hfst; simp only at hfst; omega
      · have hle : (colorColCells μ (colorFiber μ col c) 0).getLast
            (colorColCells_ne_nil_of_slashed hsl) = hCell (μ.colLen 0 - 2) 0 (by omega) := by
          simp only [hcopp]; exact hlast0_in
        rw [hle] at hfst; simp only at hfst; omega
    have hmem_unsl : hCell r 0 (by omega) ∈ colorUnslashedCells μ (colorFiber μ col c) 0 := by
      rw [colorUnslashedCells_def, ite_eq_left_iff.mpr fun hn ↦ absurd hsl hn]
      rw [← List.dropLast_append_getLast (colorColCells_ne_nil_of_slashed hsl),
        List.mem_append, List.mem_singleton] at hmem_col
      exact hmem_col.resolve_right hne_last
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_unsl
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have htop : (colorColCells μ (colorFiber μ col c) 0)[0]'(List.length_pos_iff.mpr
          (colorColCells_ne_nil_of_slashed hsl)) = hCell r 0 (by omega) := by
        rw [← hget]
        have hU : colorUnslashedCells μ (colorFiber μ col c) 0 =
            (colorColCells μ (colorFiber μ col c) 0).dropLast := by
          rw [colorUnslashedCells_def, ite_eq_left_iff.mpr fun hn ↦ absurd hsl hn]
        simp only [hU, List.getElem_dropLast]
      rw [hPred, ← htop, colorCellCycle_inv_top_first_of_slashed hsl
        (fun t ht ↦ by omega) (fun t ht ↦ by omega)]
      exact (mem_colorColCells.mp (List.getLast_mem _)).2
    · rw [hPred, ← hget, colorCellCycle_inv_unslashed_pos hkpos hk]
      exact snd_of_mem_colorUnslashedCells (List.getElem_mem _)
  by_cases hi₂_mid : i₂ + 2 < μ.colLen 0
  · exact colorPermutedTableau_col_strict_spiral (StandardYoungTableau.colSuperstandard μ)
      col 0 nB nR o hn hB hR hcol0 (fun _ hk ↦ by omega) (fun _ hk ↦ by omega)
      hB_right hR_right hi₁₂ hi₂_mid
  · refine colorPermutedTableau_lt_of_pred_snd_lt ?_
    change (hPred μ col (col (hCell i₁ 0 (by omega))) (hCell i₁ 0 (by omega))).1.2 <
      (hPred μ col (col (hCell i₂ 0 hi₂)) (hCell i₂ 0 hi₂)).1.2
    rcases (by omega : i₂ = μ.colLen 0 - 2 ∨ i₂ = μ.colLen 0 - 1) with rfl | rfl
    · have h1 := hpred_mid_snd i₁ (by omega)
      have h2 : (hPred μ col (col (hCell (μ.colLen 0 - 2) 0 hi₂))
          (hCell (μ.colLen 0 - 2) 0 hi₂)).1.2 = j_in := by
        simp only [hbot2, hpred_bot2]
      rw [h1, h2]; omega
    · have h2 : (hPred μ col (col (hCell (μ.colLen 0 - 1) 0 hi₂))
          (hCell (μ.colLen 0 - 1) 0 hi₂)).1.2 = j_out := by
        simp only [hbot, hpred_bot]
      by_cases hi₁_mid : i₁ + 2 < μ.colLen 0
      · rw [hpred_mid_snd i₁ hi₁_mid, h2]; omega
      · have hi₁_eq : i₁ = μ.colLen 0 - 2 := by omega
        subst hi₁_eq
        have h1 : (hPred μ col (col (hCell (μ.colLen 0 - 2) 0 (by omega)))
            (hCell (μ.colLen 0 - 2) 0 (by omega))).1.2 = j_in := by
          simp only [hbot2, hpred_bot2]
        rw [h1, h2]; exact hjin_lt

/-! ### Spiral terminal-row computation and comparison -/

private def spiralPos (nB nR : ℕ) (o c : BoxColor) : List ℕ :=
  (List.range (nB + nR)).filter (fun r ↦ spiralColor nB nR o r = c)

private theorem length_spiralPos (nB nR : ℕ) (o c : BoxColor) :
    (spiralPos nB nR o c).length = c.choose nB nR := by
  have hfin := count_spiralColor nB nR o c
  have hnd : (spiralPos nB nR o c).Nodup := List.nodup_range.filter _
  rw [show (Finset.range (nB + nR)).filter (fun r ↦ spiralColor nB nR o r = c) =
      (spiralPos nB nR o c).toFinset from Finset.ext fun r ↦ by simp [spiralPos],
    List.toFinset_card_of_nodup hnd] at hfin
  exact hfin

private theorem spiralPos_step {nB nR : ℕ} {o : BoxColor}
    (hOut : 2 ≤ o.choose nB nR) (hIn : 1 ≤ o.choose nR nB) (c : BoxColor) :
    spiralPos nB nR o c =
      (if c = o then [0] else []) ++
      (spiralPos (o.choose (nB - 2) nB) (o.choose nR (nR - 2)) o.opp c).map (· + 1) ++
      (if c = o then [nB + nR - 1] else []) := by
  set nB' := o.choose (nB - 2) nB
  set nR' := o.choose nR (nR - 2)
  have hsum : nB' + nR' = nB + nR - 2 := by cases o <;> simp [nB', nR'] at hOut hIn ⊢ <;> omega
  have hmid : ((List.range (nB + nR - 2)).map Nat.succ).filter
      (fun r ↦ spiralColor nB nR o r = c) = (spiralPos nB' nR' o.opp c).map (· + 1) := by
    rw [List.filter_map, spiralPos, hsum]; congr 1
    exact List.filter_congr fun k hk ↦ by
      have hkr := List.mem_range.mp hk
      dsimp only [Function.comp_def, Nat.succ_eq_add_one]
      rw [spiralColor_step hOut hIn,
        ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]
  rw [spiralPos, show nB + nR = (nB + nR - 2) + 1 + 1 by cases o <;> simp at hOut hIn <;> omega,
    List.range_succ, List.range_succ_eq_map, List.filter_append, List.filter_cons, hmid,
    List.filter_singleton,
    show spiralColor nB nR o 0 = o from spiralColor_top hOut hIn,
    show spiralColor nB nR o ((nB + nR - 2) + 1) = o from by
      rw [show (nB + nR - 2) + 1 = nB + nR - 1 by cases o <;> simp at hOut hIn <;> omega]
      exact spiralColor_bottom (by omega)]
  cases o <;> cases c <;> simp

private theorem spiralPos_two_out {nB nR : ℕ} {o : BoxColor}
    (hOut : o.choose nB nR = 2) (hIn : 1 ≤ o.choose nR nB) :
    spiralPos nB nR o o = [0, nB + nR - 1] ∧
      spiralPos nB nR o o.opp = (List.range (o.choose nR nB)).map (· + 1) := by
  have hstepO := spiralPos_step (by omega : 2 ≤ o.choose nB nR) hIn o
  have hstepI := spiralPos_step (by omega : 2 ≤ o.choose nB nR) hIn o.opp
  set nB' := o.choose (nB - 2) nB
  set nR' := o.choose nR (nR - 2)
  have hzero : o.opp.choose nR' nB' = 0 := by cases o <;> simp [nB', nR'] at hOut ⊢ <;> omega
  have hsum : nB' + nR' = o.choose nR nB := by cases o <;> simp [nB', nR'] at hOut ⊢ <;> omega
  have hmidO : spiralPos nB' nR' o.opp o = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [length_spiralPos]
    cases o <;> simp [nB', nR'] at hOut ⊢ <;> omega
  have hmidI : spiralPos nB' nR' o.opp o.opp = List.range (o.choose nR nB) := by
    rw [spiralPos, hsum]
    have hconst : ∀ r, spiralColor nB' nR' o.opp r = o.opp := fun r ↦ by
      refine spiralColor_zero_inside ?_ hzero r
      cases o <;> simp [nB', nR'] at hIn ⊢ <;> omega
    simp [hconst]
  rw [hmidO] at hstepO; rw [hmidI] at hstepI
  simp only [↓reduceIte, BoxColor.opp_ne_self, List.map_nil, List.append_nil, List.nil_append,
    List.singleton_append] at hstepO hstepI
  exact ⟨hstepO, hstepI⟩

private theorem spiralPos_one_in {nB nR : ℕ} {o : BoxColor}
    (hOut : 1 ≤ o.choose nB nR) (hIn : o.choose nR nB = 1) :
    spiralPos nB nR o o.opp = [o.choose nB nR - 1] ∧
      spiralPos nB nR o o = List.range (o.choose nB nR - 1) ++ [o.choose nB nR] := by
  have hsum : nB + nR = o.choose nB nR + 1 := by cases o <;> simp at hIn ⊢ <;> omega
  have hbot2 : spiralColor nB nR o (o.choose nB nR - 1) = o.opp := by
    rw [show o.choose nB nR - 1 = nB + nR - 2 by omega]
    exact spiralColor_second_from_bottom hOut (by omega)
  have hmem : o.choose nB nR - 1 ∈ spiralPos nB nR o o.opp := by
    rw [spiralPos, List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [hbot2]⟩
  have hlen1 : (spiralPos nB nR o o.opp).length = 1 := by
    rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega
  have hI : spiralPos nB nR o o.opp = [o.choose nB nR - 1] := by
    rcases hL : spiralPos nB nR o o.opp with _ | ⟨x, xs⟩
    · simp [hL] at hlen1
    · rw [hL, List.length_cons] at hlen1
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs; rw [hL, List.mem_singleton] at hmem; rw [hmem]
  have hne : ∀ r, r < nB + nR → r ≠ o.choose nB nR - 1 → spiralColor nB nR o r = o :=
    fun r hr hne ↦ by
    by_contra hc
    have hcopp : spiralColor nB nR o r = o.opp := by
      cases h : spiralColor nB nR o r <;> cases o <;> simp_all
    have hm : r ∈ spiralPos nB nR o o.opp := by
      rw [spiralPos, List.mem_filter, List.mem_range]; exact ⟨hr, by simp [hcopp]⟩
    rw [hI, List.mem_singleton] at hm; exact hne hm
  refine ⟨hI, ?_⟩
  rw [spiralPos, hsum, List.range_succ, List.filter_append, List.filter_singleton,
    show spiralColor nB nR o (o.choose nB nR) = o from hne _ (by omega) (by omega)]
  simp only [decide_true, Bool.cond_true]
  congr 1
  rw [show o.choose nB nR = (o.choose nB nR - 1) + 1 by omega, List.range_succ,
    List.filter_append, List.filter_singleton, hbot2]
  simp only [BoxColor.opp_ne_self, decide_false, Bool.cond_false, List.append_nil]
  exact List.filter_eq_self.mpr fun r hr ↦ by
    have := List.mem_range.mp hr
    simp [hne r (by omega) (by omega)]

private theorem spiralTerminalRow_three_out {nB nR : ℕ} {o : BoxColor}
    (hOut : o.choose nB nR = 3) (hIn : 2 ≤ o.choose nR nB) :
    (spiralPos nB nR o o.opp)[(o.choose nR nB - 1) / 2]'(by
        rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega) <
      (spiralPos nB nR o o)[(o.choose nB nR - 1) / 2]'(by rw [length_spiralPos]; omega) := by
  set nB' := o.choose (nB - 2) nB
  set nR' := o.choose nR (nR - 2)
  have hOut' : 1 ≤ o.opp.choose nB' nR' := by cases o <;> simp [nB', nR'] at hIn ⊢ <;> omega
  have hIn' : o.opp.choose nR' nB' = 1 := by cases o <;> simp [nB', nR'] at hOut ⊢ <;> omega
  have hb' : o.opp.choose nB' nR' = o.choose nR nB := by cases o <;> simp [nB', nR']
  obtain ⟨h1in, h1out⟩ := spiralPos_one_in hOut' hIn'
  rw [BoxColor.opp_opp, hb'] at h1in; rw [hb'] at h1out
  have hstepO := spiralPos_step (by omega : 2 ≤ o.choose nB nR) (by omega) o
  have hstepI := spiralPos_step (by omega : 2 ≤ o.choose nB nR) (by omega) o.opp
  simp only [↓reduceIte, BoxColor.opp_ne_self, List.nil_append, List.append_nil,
    List.singleton_append] at hstepO hstepI
  change spiralPos nB nR o o = 0 :: (spiralPos nB' nR' o.opp o).map (· + 1) ++ [nB + nR - 1]
    at hstepO
  change spiralPos nB nR o o.opp = (spiralPos nB' nR' o.opp o.opp).map (· + 1) at hstepI
  rw [h1in] at hstepO; rw [h1out] at hstepI
  have hLHS : (spiralPos nB nR o o.opp)[(o.choose nR nB - 1) / 2]'(by
      rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega) =
      (o.choose nR nB - 1) / 2 + 1 := by
    have hidx : (o.choose nR nB - 1) / 2 < o.choose nR nB - 1 := by omega
    simp only [hstepI, List.map_append, List.map_singleton]
    rw [List.getElem_append_left (by simp [hidx])]; simp
  have hRHS : (spiralPos nB nR o o)[(o.choose nB nR - 1) / 2]'(by rw [length_spiralPos]; omega) =
      o.choose nR nB := by
    simp [hstepO, hOut]; omega
  rw [hLHS, hRHS]; omega

private theorem spiralTerminalRow_step {nB nR : ℕ} {o : BoxColor}
    (hOut : 4 ≤ o.choose nB nR) (hIn : 2 ≤ o.choose nR nB) :
    (spiralPos nB nR o o)[(o.choose nB nR - 1) / 2]'(by rw [length_spiralPos]; omega) =
      (spiralPos (o.choose (nB - 2) nB) (o.choose nR (nR - 2)) o.opp o)[
        (o.choose nB nR - 3) / 2]'(by
          rw [length_spiralPos]; cases o <;> simp at hOut ⊢ <;> omega) + 1 ∧
    (spiralPos nB nR o o.opp)[(o.choose nR nB - 1) / 2]'(by
        rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega) =
      (spiralPos (o.choose (nB - 2) nB) (o.choose nR (nR - 2)) o.opp o.opp)[
        (o.choose nR nB - 1) / 2]'(by
          rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega) + 1 := by
  have hstepO := spiralPos_step (by omega : 2 ≤ o.choose nB nR) (by omega) o
  have hstepI := spiralPos_step (by omega : 2 ≤ o.choose nB nR) (by omega) o.opp
  simp only [↓reduceIte, BoxColor.opp_ne_self, List.nil_append, List.append_nil,
    List.singleton_append] at hstepO hstepI
  refine ⟨?_, ?_⟩
  · have hlen : (spiralPos (o.choose (nB - 2) nB) (o.choose nR (nR - 2)) o.opp o).length =
        o.choose nB nR - 2 := by
      rw [length_spiralPos]; cases o <;> simp
    have hk : (o.choose nB nR - 1) / 2 = (o.choose nB nR - 3) / 2 + 1 := by omega
    simp only [hstepO, hk]
    rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_cons_succ, List.getElem_map]
  · simp only [hstepI, List.getElem_map]

private theorem spiralTerminalRow_lt_of_case (nB nR : ℕ) (o : BoxColor)
    (hOut : 2 ≤ o.choose nB nR) (hIn : 2 ≤ o.choose nR nB)
    (hcase : (o.choose nB nR % 2 = 0 ∧ o.choose nB nR ≤ o.choose nR nB) ∨
      (o.choose nR nB % 2 = 1 ∧ o.choose nR nB < o.choose nB nR)) :
    (spiralPos nB nR o o)[(o.choose nB nR - 1) / 2]'(by rw [length_spiralPos]; omega) <
      (spiralPos nB nR o o.opp)[(o.choose nR nB - 1) / 2]'(by
        rw [length_spiralPos]; cases o <;> simp at hIn ⊢ <;> omega) := by
  by_cases h2 : o.choose nB nR = 2
  · obtain ⟨hO, hI⟩ := spiralPos_two_out h2 (by omega)
    simp [hO, hI, h2]
  · have h4 : 4 ≤ o.choose nB nR := by omega
    obtain ⟨hO1, hI1⟩ := spiralTerminalRow_step h4 hIn
    rw [hO1, hI1]
    set nB' := o.choose (nB - 2) nB
    set nR' := o.choose nR (nR - 2)
    have hOut' : o.opp.choose nB' nR' = o.choose nR nB := by cases o <;> simp [nB', nR']
    have hIn' : o.opp.choose nR' nB' = o.choose nB nR - 2 := by cases o <;> simp [nB', nR']
    by_cases hb3 : o.choose nR nB = 3
    · have h3 := spiralTerminalRow_three_out (o := o.opp) (nB := nB') (nR := nR')
        (by omega) (by omega)
      simp only [BoxColor.opp_opp, hOut', hIn'] at h3
      have hidx : (o.choose nB nR - 2 - 1) / 2 = (o.choose nB nR - 3) / 2 := by omega
      simp only [hidx] at h3
      exact Nat.add_lt_add_right h3 1
    · have hb4 : 4 ≤ o.choose nR nB := by omega
      obtain ⟨hO2, hI2⟩ := spiralTerminalRow_step (o := o.opp) (nB := nB') (nR := nR')
        (by omega) (by omega)
      simp only [BoxColor.opp_opp, hOut', hIn'] at hO2 hI2
      have hB2 : o.opp.choose (nB' - 2) nB' = nB - 2 := by cases o <;> simp [nB']
      have hR2 : o.opp.choose nR' (nR' - 2) = nR - 2 := by cases o <;> simp [nR']
      have hidx1 : (o.choose nB nR - 2 - 1) / 2 = (o.choose nB nR - 3) / 2 := by omega
      have hidx2 : (o.choose nR nB - 3) / 2 = (o.choose (nR - 2) (nB - 2) - 1) / 2 := by
        cases o <;> simp <;> omega
      have hidx3 : (o.choose nB nR - 3) / 2 = (o.choose (nB - 2) (nR - 2) - 1) / 2 := by
        cases o <;> simp <;> omega
      have hih := spiralTerminalRow_lt_of_case (nB - 2) (nR - 2) o
        (by cases o <;> simp at h4 ⊢ <;> omega)
        (by cases o <;> simp at hb4 ⊢ <;> omega)
        (by cases o <;> simp at h4 hb4 hcase ⊢ <;> omega)
      have hLHS : (spiralPos nB' nR' o.opp o)[(o.choose nB nR - 3) / 2]'(by
          rw [length_spiralPos]; cases o <;> simp [nB', nR'] at h4 ⊢ <;> omega) =
          (spiralPos (nB - 2) (nR - 2) o o)[(o.choose (nB - 2) (nR - 2) - 1) / 2]'(by
            rw [length_spiralPos]; cases o <;> simp at h4 ⊢ <;> omega) + 1 := by
        convert hI2 using 1; simp [hB2, hR2, hidx1, hidx3]
      have hRHS : (spiralPos nB' nR' o.opp o.opp)[(o.choose nR nB - 1) / 2]'(by
          rw [length_spiralPos]; cases o <;> simp [nB', nR'] at hb4 ⊢ <;> omega) =
          (spiralPos (nB - 2) (nR - 2) o o.opp)[(o.choose (nR - 2) (nB - 2) - 1) / 2]'(by
            rw [length_spiralPos]; cases o <;> simp at hb4 ⊢ <;> omega) + 1 := by
        convert hO2 using 1; simp [hB2, hR2, hidx2]
      rw [hLHS, hRHS]; omega
termination_by nB + nR
decreasing_by
  have : 4 ≤ nB + nR := by cases o <;> simp at h4 hb4 <;> omega
  omega

private theorem colTerminalCell_spiral {μ : YoungDiagram}
    {col : ↥μ.cells → BoxColor} {nB nR : ℕ} {o : BoxColor}
    (hn : nB + nR = μ.colLen 0) (hB : 2 ≤ nB) (hR : 2 ≤ nR)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (hCell r 0 hr) = spiralColor nB nR o r)
    (hright : ∀ c : BoxColor, ∃ j' > 0, colorColCells μ (colorFiber μ col c) j' ≠ [])
    (c : BoxColor) :
    ∃ u : ↥μ.cells, colTerminalCell μ col c 0 = some u ∧ u.1.2 = 0 ∧
      u.1.1 = (spiralPos nB nR o c)[(c.choose nB nR - 1) / 2]'(by
        rw [length_spiralPos]; cases c <;> simp <;> omega) ∧
      u.1.1 < μ.colLen 0 - 1 := by
  have hmap : (colorColCells μ (colorFiber μ col c) 0).map (·.1.1) = spiralPos nB nR o c := by
    rw [map_fst_colorColCells col c 0 (spiralColor nB nR o) hcol0, spiralPos, hn]
  have hlen : (colorColCells μ (colorFiber μ col c) 0).length = c.choose nB nR := by
    rw [← List.length_map (·.1.1), hmap, length_spiralPos]
  have hc2 : 2 ≤ c.choose nB nR := by cases c <;> simp <;> omega
  have hsl : IsSlashedCol μ (colorFiber μ col c) 0 :=
    isSlashedCol_iff.mpr ⟨by omega, hright c⟩
  have hne : colorColCells μ (colorFiber μ col c) 0 ≠ [] := colorColCells_ne_nil_of_slashed hsl
  have hU_eq : colorUnslashedCells μ (colorFiber μ col c) 0 =
      (colorColCells μ (colorFiber μ col c) 0).dropLast := by
    rw [colorUnslashedCells_def, ite_eq_left_iff.mpr fun h ↦ absurd hsl h]
  have hUlen : (colorUnslashedCells μ (colorFiber μ col c) 0).length = c.choose nB nR - 1 := by
    rw [hU_eq, List.length_dropLast, hlen]
  let idx := (colorUnslashedCells μ (colorFiber μ col c) 0).length / 2
  have hidx_lt : idx < (colorUnslashedCells μ (colorFiber μ col c) 0).length :=
    Nat.div_lt_self (by omega) (by decide)
  have hget_drop : ((colorUnslashedCells μ (colorFiber μ col c) 0)[idx]'hidx_lt).1.1 =
      ((colorColCells μ (colorFiber μ col c) 0)[idx]'(by omega)).1.1 := by
    simp only [hU_eq, List.getElem_dropLast]
  refine ⟨(colorUnslashedCells μ (colorFiber μ col c) 0)[idx]'hidx_lt, colTerminalCell_eq_some hne,
    snd_of_mem_colorUnslashedCells (List.getElem_mem hidx_lt), ?_, ?_⟩
  · rw [hget_drop]
    have hidx' : idx = (c.choose nB nR - 1) / 2 := by simp [idx, hUlen]
    have hm := congrArg (fun l : List ℕ ↦ l[idx]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [length_spiralPos]; omega)] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    simpa only [hidx'] using hm
  · have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col c) 0
    have hidx_last : idx < (colorColCells μ (colorFiber μ col c) 0).length - 1 := by omega
    have hlt_last := (List.pairwise_iff_getElem.mp hpw) idx
      ((colorColCells μ (colorFiber μ col c) 0).length - 1) (by omega) (by omega) hidx_last
    set w := (colorColCells μ (colorFiber μ col c) 0)[
      (colorColCells μ (colorFiber μ col c) 0).length - 1]'(by omega)
    have hw_snd : w.1.2 = 0 := (mem_colorColCells.mp (List.getElem_mem _)).2
    have hlast_lt : w.1.1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (hw_snd ▸ w.2)
    rw [hget_drop]; omega

private theorem pred_top_spiral_col0 {μ : YoungDiagram}
    {col : ↥μ.cells → BoxColor} {nB nR : ℕ} {o : BoxColor}
    (hn : nB + nR = μ.colLen 0) (hB : 2 ≤ nB) (hR : 2 ≤ nR)
    (hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (hCell r 0 hr) = spiralColor nB nR o r)
    (hright : ∃ j' > 0, colorColCells μ (colorFiber μ col o) j' ≠ []) :
    (hPred μ col o (hCell 0 0 (by omega))).1 = (μ.colLen 0 - 1, 0) := by
  have hOut2 : 2 ≤ o.choose nB nR := by cases o <;> simp <;> omega
  have hIn1 : 1 ≤ o.choose nR nB := by cases o <;> simp <;> omega
  have hc00 : col (hCell 0 0 (by omega)) = o := by
    rw [hcol0]; exact spiralColor_top hOut2 hIn1
  have hbot : col (hCell (μ.colLen 0 - 1) 0 (by omega)) = o := by
    rw [hcol0, ← hn]; exact spiralColor_bottom (by omega)
  have hlen : (colorColCells μ (colorFiber μ col o) 0).length = o.choose nB nR := by
    rw [← List.length_map (·.1.1), map_fst_colorColCells col o 0 (spiralColor nB nR o) hcol0,
      ← hn, ← spiralPos, length_spiralPos]
  have hsl : IsSlashedCol μ (colorFiber μ col o) 0 :=
    isSlashedCol_iff.mpr ⟨by omega, hright⟩
  have hne := colorColCells_ne_nil_of_slashed hsl
  have htop : (colorColCells μ (colorFiber μ col o) 0)[0]'(List.length_pos_iff.mpr hne) =
      hCell 0 0 (by omega) := by
    have hmem : hCell 0 0 (by omega) ∈ colorColCells μ (colorFiber μ col o) 0 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc00, rfl⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact heq
    · have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col o) 0
      have hlt := (List.pairwise_iff_getElem.mp hpw) 0 k (by omega) hk hkpos
      rw [heq] at hlt; simp at hlt
  have hinv := colorCellCycle_inv_top_first_of_slashed hsl
    (fun k hk ↦ by omega) (fun k hk ↦ by omega)
  rw [hPred, ← htop, hinv]
  set w := (colorColCells μ (colorFiber μ col o) 0).getLast hne
  have hw_snd : w.1.2 = 0 := (mem_colorColCells.mp (List.getLast_mem hne)).2
  have hw_lt : w.1.1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (hw_snd ▸ w.2)
  have hw_ge : μ.colLen 0 - 1 ≤ w.1.1 := by
    have hmem : hCell (μ.colLen 0 - 1) 0 (by omega) ∈ colorColCells μ (colorFiber μ col o) 0 :=
      mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot, rfl⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    have hlast_eq : w = (colorColCells μ (colorFiber μ col o) 0)[
        (colorColCells μ (colorFiber μ col o) 0).length - 1]'(by omega) :=
      List.getLast_eq_getElem hne
    rw [hlast_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heqk
    · have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col o) 0
      have hcmp := (List.pairwise_iff_getElem.mp hpw) k _ hk (by omega) hlt
      rw [heq] at hcmp; simp only at hcmp; omega
    · have hfst := congrArg (fun x : ↥μ.cells ↦ x.1.1) heq
      simp only at hfst
      have hidx : (colorColCells μ (colorFiber μ col o) 0)[k]'hk =
          (colorColCells μ (colorFiber μ col o) 0)[
            (colorColCells μ (colorFiber μ col o) 0).length - 1]'(by omega) := by
        congr 1
      rw [← hidx, hfst]
  exact Prod.ext (by omega) hw_snd

/-! ### Alternating-tail counts and the three hook coloring cases -/

private theorem card_filter_even_lt {M r : ℕ} (h : 2 * r ≤ M + 1) :
    ((Finset.range M).filter (fun k ↦ k % 2 = 0 ∧ k < 2 * r)).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_bij (fun k _ ↦ k / 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun i hi ↦ ⟨2 * i, ?_, by omega⟩)
  · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_filter] at hk₁ hk₂; omega
  · simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_range]; omega

private theorem card_filter_odd_lt {M r : ℕ} (h : 2 * r ≤ M) :
    ((Finset.range M).filter (fun k ↦ k % 2 = 1 ∧ k < 2 * r)).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_bij (fun k _ ↦ k / 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun i hi ↦ ⟨2 * i + 1, ?_, by omega⟩)
  · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_filter] at hk₁ hk₂; omega
  · simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_range]; omega

private def hookTailColor (startCol : BoxColor) (rTail k : ℕ) : BoxColor :=
  match startCol with
  | .red => if k % 2 = 0 ∧ k < 2 * rTail then .red else .blue
  | .blue => if k % 2 = 1 ∧ k < 2 * rTail then .red else .blue

/-- Case 1 of Construction 4.14: hook with `colLen 0 = 3`. -/
private noncomputable def hookColoringCase1 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hH3 : (YoungDiagram.ofPartition lam).colLen 0 = 3)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_row : ¬ (a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let μ := YoungDiagram.ofPartition lam
  let fCol : ℕ → BoxColor := fun r ↦ if r = 1 then .red else .blue
  let fTail : ℕ → BoxColor := hookTailColor .red (a₂ - 1)
  let col : ↥μ.cells → BoxColor := hookBoxColor fCol fTail
  have hstats := twoPart_stats hα hBox ha₂
  have hHL := hook_colLen_add_rowLen hrow₁
  have hH3' : μ.colLen 0 = 3 := hH3
  have hrow₁' : μ.rowLen 1 = 1 := hrow₁
  have hHL' : μ.colLen 0 + μ.rowLen 0 = n + 1 := hHL.1
  have ha₂4 : 4 ≤ a₂ := by
    have : a₂ ≠ 3 := fun heq ↦ hne33 ⟨heq, hH3⟩
    omega
  have hlt_a : a₂ < a₁ := by
    have : a₁ ≠ a₂ := fun heq ↦ hne_row ⟨heq, hH3⟩
    omega
  have h2a₂ : 2 * a₂ - 1 ≤ μ.rowLen 0 := by omega
  have hRed : (colorFiber μ col .red).card = a₂ := by
    rw [card_colorFiber_hookBoxColor hrow₁' fCol fTail .red, hH3']
    have h1 : ((Finset.range 3).filter (fun r ↦ fCol r = .red)).card = 1 := by decide
    have h2 : ((Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = .red)).card = a₂ - 1 := by
      have heq : (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = .red) =
          (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ k % 2 = 0 ∧ k < 2 * (a₂ - 1)) := by
        ext k; simp [fTail, hookTailColor]
      rw [heq]; exact card_filter_even_lt (by omega)
    rw [h1, h2]; omega
  have hcCol0_B : colorColCells μ (colorFiber μ col .blue) 0 =
      [hCell 0 0 (by omega), hCell 2 0 (by omega)] := by
    refine colorColCells_eq_of_map_fst (by simp) ?_
    simp only [List.map_cons, List.map_nil, hCell]
    rw [map_fst_colorColCells col .blue 0 fCol (fun r hr ↦ hookBoxColor_col0 fCol fTail _), hH3']
    decide
  have hcCol0_R : colorColCells μ (colorFiber μ col .red) 0 = [hCell 1 0 (by omega)] := by
    refine colorColCells_eq_of_map_fst (by simp) ?_
    simp only [List.map_cons, List.map_nil, hCell]
    rw [map_fst_colorColCells col .red 0 fCol (fun r hr ↦ hookBoxColor_col0 fCol fTail _), hH3']
    decide
  have hB0 : colorColCells μ (colorFiber μ col .blue) 0 ≠ [] := by rw [hcCol0_B]; simp
  have hR0 : colorColCells μ (colorFiber μ col .red) 0 ≠ [] := by rw [hcCol0_R]; simp
  have hc01 : col ⟨(0, 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = .red := by
    simp [col, hookBoxColor, fTail, hookTailColor]; omega
  have hc02 : col ⟨(0, 2), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = .blue := by
    simp [col, hookBoxColor, fTail, hookTailColor]
  have hc_lastR : col ⟨(0, 2 * a₂ - 3), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = .red := by
    simp only [col, hookBoxColor, show 2 * a₂ - 3 ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor]
    rw [ite_eq_left_iff]; intro h; exfalso; apply h; omega
  have hc_lastB : col ⟨(0, μ.rowLen 0 - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ =
      .blue := by
    simp only [col, hookBoxColor, show μ.rowLen 0 - 1 ≠ 0 by omega, ↓reduceIte, fTail,
      hookTailColor]
    rw [ite_eq_right_iff]; intro ⟨heven, hlt⟩; omega
  have hslB : IsSlashedCol μ (colorFiber μ col .blue) 0 := isSlashedCol_iff.mpr
    ⟨by rw [hcCol0_B]; simp, μ.rowLen 0 - 1, by omega, by
      rw [hook_cCol_tail_eq_singleton hrow₁' (by omega) (by omega) hc_lastB]; simp⟩
  have htermB : colTerminalCell μ col .blue 0 = some (hCell 0 0 (by omega)) := by
    rw [colTerminalCell_eq_some hB0]
    have hU : colorUnslashedCells μ (colorFiber μ col .blue) 0 = [hCell 0 0 (by omega)] := by
      rw [colorUnslashedCells_def, ite_eq_left_iff.mpr fun h ↦ absurd hslB h, hcCol0_B]; rfl
    simp [hU]
  have htermR : colTerminalCell μ col .red 0 = some (hCell 1 0 (by omega)) := by
    rw [colTerminalCell_eq_some hR0]
    have hnoslR : ¬ IsSlashedCol μ (colorFiber μ col .red) 0 := by
      intro hsl; obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl; simp [hcCol0_R] at h2
    have hU : colorUnslashedCells μ (colorFiber μ col .red) 0 = [hCell 1 0 (by omega)] := by
      rw [colorUnslashedCells_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnoslR, hcCol0_R]
    simp [hU]
  have hpred00 : hPred μ col .blue (hCell 0 0 (by omega)) = hCell 2 0 (by omega) := by
    have hinv := colorCellCycle_inv_top_first_of_slashed hslB
      (fun k hk ↦ by omega) (fun k hk ↦ by omega)
    simpa [hPred, hcCol0_B] using hinv
  have hpred10 : hPred μ col .red (hCell 1 0 (by omega)) =
      ⟨(0, 2 * a₂ - 3), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ :=
    hook_pred_singleton_zero hrow₁' hcCol0_R (by omega) (by omega) hc_lastR (fun k hk₁ hk₂ ↦ by
      simp only [col, hookBoxColor, show k ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor]
      rw [ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by omega]; decide)
  have hpred20 : hPred μ col .blue (hCell 2 0 (by omega)) =
      ⟨(0, μ.rowLen 0 - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ := by
    have hinv := hook_pred_slashed_zero hrow₁' (by rw [hcCol0_B]; simp) (by omega) (by omega)
      hc_lastB (fun k hk₁ hk₂ ↦ by omega)
    simpa [hcCol0_B] using hinv
  ofBoxColor_hook hBox hα hrow₁ col hRed
    (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · have hpred01 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc01 hR0
          (fun k hk₁ hk₂ ↦ by omega) htermR
        refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
        · change (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.2 =
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.2
          rw [show col (hCell 0 0 (by omega)) = .blue by simp [col, hookBoxColor, fCol],
            hc01, hpred00, hpred01]
        · change (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.1 <
            (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.1
          rw [show col (hCell 0 0 (by omega)) = .blue by simp [col, hookBoxColor, fCol],
            hc01, hpred00, hpred01]; simp
      · have hpred01 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc01 hR0
          (fun k hk₁ hk₂ ↦ by omega) htermR
        have hpred02 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc02 hB0
          (fun k hk₁ hk₂ ↦ by
            have hk : k = 1 := by omega
            subst hk; rw [hc01]; decide) htermB
        refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
        · change (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.2 =
            (hPred μ col (col ⟨(0, 2), _⟩) ⟨(0, 2), _⟩).1.2
          rw [hc01, hc02, hpred01, hpred02]
        · change (hPred μ col (col ⟨(0, 2), _⟩) ⟨(0, 2), _⟩).1.1 <
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.1
          rw [hc01, hc02, hpred01, hpred02]; simp
      · refine hook_row_strict_tail_step hrow₁' hB0 hR0 hj2 hj fun hne ↦ ?_
        simp only [col, hookBoxColor, show j + 1 ≠ 0 by omega, show j ≠ 0 by omega,
          show j - 1 ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor] at hne ⊢
        split_ifs at hne ⊢ <;> first | rfl | exact absurd rfl hne | omega)
    (fun i₁ i₂ hi₁₂ hi₂ ↦ by
      have hi₂' : i₂ < μ.colLen 0 := hi₂
      refine colorPermutedTableau_lt_of_pred_snd_lt ?_
      change (hPred μ col (col (hCell i₁ 0 (by omega))) (hCell i₁ 0 (by omega))).1.2 <
        (hPred μ col (col (hCell i₂ 0 hi₂')) (hCell i₂ 0 hi₂')).1.2
      have h0 : col (hCell 0 0 (by omega)) = .blue := by simp [col, hookBoxColor, fCol]
      have h1 : col (hCell 1 0 (by omega)) = .red := by simp [col, hookBoxColor, fCol]
      have h2 : col (hCell 2 0 (by omega)) = .blue := by simp [col, hookBoxColor, fCol]
      rcases (by omega : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 0 ∧ i₂ = 2) ∨ (i₁ = 1 ∧ i₂ = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h0, h1, hpred00, hpred10]; simp; omega
      · rw [h0, h2, hpred00, hpred20]; simp; omega
      · rw [h1, h2, hpred10, hpred20]; simp; omega)

/-- Case 2 of Construction 4.14: hook with `rowLen 0 = 3`. -/
private noncomputable def hookColoringCase2 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hL3 : (YoungDiagram.ofPartition lam).rowLen 0 = 3)
    (hne_col : ¬ (4 ∣ n ∧ a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).rowLen 0 = 3)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let μ := YoungDiagram.ofPartition lam
  let o : BoxColor := if a₂ % 2 = 1 then .red else .blue
  let fCol : ℕ → BoxColor := spiralColor (a₁ - 1) (a₂ - 1) o
  let fTail : ℕ → BoxColor := fun k ↦ if k = 0 then o.opp else o
  let col : ↥μ.cells → BoxColor := hookBoxColor fCol fTail
  have hstats := twoPart_stats hα hBox ha₂
  have hHL := hook_colLen_add_rowLen hrow₁
  have hL3' : μ.rowLen 0 = 3 := hL3
  have hrow₁' : μ.rowLen 1 = 1 := hrow₁
  have hH_eq : (a₁ - 1) + (a₂ - 1) = μ.colLen 0 := by dsimp only [μ]; omega
  have hcase : (o.choose (a₁ - 1) (a₂ - 1) % 2 = 0 ∧
      o.choose (a₁ - 1) (a₂ - 1) ≤ o.choose (a₂ - 1) (a₁ - 1)) ∨
    (o.choose (a₂ - 1) (a₁ - 1) % 2 = 1 ∧
      o.choose (a₂ - 1) (a₁ - 1) < o.choose (a₁ - 1) (a₂ - 1)) := by
    by_cases hodd : a₂ % 2 = 1
    · left; simp only [o, hodd, ↓reduceIte, BoxColor.choose_red]; omega
    · right
      have hne_eq : a₁ ≠ a₂ := fun heq ↦ hne_col ⟨⟨a₂ / 2, by omega⟩, heq, hL3⟩
      simp only [o, hodd, ↓reduceIte, BoxColor.choose_blue]; omega
  have hRed : (colorFiber μ col .red).card = a₂ := by
    rw [card_colorFiber_hookBoxColor hrow₁' fCol fTail .red, hL3', ← hH_eq]
    have h1 : ((Finset.range ((a₁ - 1) + (a₂ - 1))).filter (fun r ↦ fCol r = .red)).card =
        a₂ - 1 := by simpa [fCol] using count_spiralColor (a₁ - 1) (a₂ - 1) o .red
    have h2 : ((Finset.range (3 - 1)).filter (fun k ↦ fTail k = .red)).card = 1 := by
      cases ho : o <;> simp only [fTail, ho, BoxColor.opp_blue, BoxColor.opp_red] <;> decide
    rw [h1, h2]; omega
  have hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (hCell r 0 hr) = fCol r := fun r hr ↦
    hookBoxColor_col0 fCol fTail _
  have hc01 : col ⟨(0, 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = o.opp := by
    simp [col, hookBoxColor, fTail]
  have hc02 : col ⟨(0, 2), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = o := by
    simp [col, hookBoxColor, fTail]
  have hright : ∀ c : BoxColor, ∃ j' > 0, colorColCells μ (colorFiber μ col c) j' ≠ [] :=
    fun c ↦ by
    rcases (by cases c <;> cases o <;> simp : c = o ∨ c = o.opp) with rfl | rfl
    · exact ⟨2, by omega, by
        rw [hook_cCol_tail_eq_singleton hrow₁' (by omega) (by omega) hc02]; simp⟩
    · exact ⟨1, by omega, by
        rw [hook_cCol_tail_eq_singleton hrow₁' (by omega) (by omega) hc01]; simp⟩
  ofBoxColor_hook hBox hα hrow₁ col hRed
    (fun j hj ↦ by
      obtain ⟨uO, htermO, hO_snd, hO_fst, _⟩ :=
        colTerminalCell_spiral hH_eq (by omega) (by omega) hcol0 hright o
      obtain ⟨uI, htermI, hI_snd, hI_fst, hI_lt⟩ :=
        colTerminalCell_spiral hH_eq (by omega) (by omega) hcol0 hright o.opp
      have hterm_lt : uO.1.1 < uI.1.1 := by
        rw [hO_fst, hI_fst]
        have h := spiralTerminalRow_lt_of_case (a₁ - 1) (a₂ - 1) o
          (by cases o <;> simp <;> omega) (by cases o <;> simp <;> omega) hcase
        cases ho : o
        · simp only [ho, BoxColor.opp_blue, BoxColor.choose_blue, BoxColor.choose_red] at h ⊢
          exact h
        · simp only [ho, BoxColor.opp_red, BoxColor.choose_blue, BoxColor.choose_red] at h ⊢
          exact h
      have hne0 : ∀ c : BoxColor, colorColCells μ (colorFiber μ col c) 0 ≠ [] := fun c h ↦ by
        have ht := colTerminalCell_eq_none_iff.mpr h
        rcases (by cases c <;> cases o <;> simp : c = o ∨ c = o.opp) with rfl | rfl
        · simp [htermO] at ht
        · simp [htermI] at ht
      have hc00 : col (hCell 0 0 (by omega)) = o := by
        rw [hcol0]; exact spiralColor_top (by cases o <;> simp <;> omega)
          (by cases o <;> simp <;> omega)
      have hpred00 := pred_top_spiral_col0 hH_eq (by omega) (by omega) hcol0 (hright o)
      have hpred01 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc01 (hne0 o.opp)
        (fun k hk₁ hk₂ ↦ by omega) htermI
      have hpred02 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc02 (hne0 o)
        (fun k hk₁ hk₂ ↦ by
          have hk : k = 1 := by omega
          subst hk; rw [hc01]; exact BoxColor.opp_ne_self o) htermO
      have hj' : j + 1 < μ.rowLen 0 := hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
        · change (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.2 =
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.2
          rw [hc00, hc01, hpred01, hI_snd]; exact congrArg Prod.snd hpred00
        · change (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.1 <
            (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.1
          rw [hc00, hc01, hpred01, congrArg Prod.fst hpred00]; exact hI_lt
      · refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
        · change (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.2 =
            (hPred μ col (col ⟨(0, 2), _⟩) ⟨(0, 2), _⟩).1.2
          rw [hc01, hc02, hpred01, hpred02, hI_snd, hO_snd]
        · change (hPred μ col (col ⟨(0, 2), _⟩) ⟨(0, 2), _⟩).1.1 <
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.1
          rw [hc01, hc02, hpred01, hpred02]; exact hterm_lt)
    (fun i₁ i₂ hi₁₂ hi₂ ↦
      hook_col_strict_spiral_full hrow₁' hH_eq (by omega) (by omega) hcol0
        (j_in := 1) (j_out := 2) (by omega) (by omega) (by omega) hc01
        (fun k hk₁ hk₂ ↦ by
          have hk : k = 2 := by omega
          subst hk; rw [hc02]; exact (BoxColor.opp_ne_self o).symm)
        hc02 (fun k hk₁ hk₂ ↦ by omega) hi₁₂ hi₂)

/-- Case 3 of Construction 4.14: hook with `4 ≤ colLen 0` and `4 ≤ rowLen 0`. -/
private noncomputable def hookColoringCase3 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hH4 : 4 ≤ (YoungDiagram.ofPartition lam).colLen 0)
    (hL4 : 4 ≤ (YoungDiagram.ofPartition lam).rowLen 0) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let μ := YoungDiagram.ofPartition lam
  let nR₁ := min (μ.colLen 0 - 2) (a₂ - 1)
  let nB₁ := μ.colLen 0 - nR₁
  let rTail := a₂ - nR₁
  have hstats := twoPart_stats hα hBox ha₂
  have hHL := hook_colLen_add_rowLen hrow₁
  have hH4' : 4 ≤ μ.colLen 0 := hH4
  have hL4' : 4 ≤ μ.rowLen 0 := hL4
  have hrow₁' : μ.rowLen 1 = 1 := hrow₁
  have hHL' : μ.colLen 0 + μ.rowLen 0 = n + 1 := hHL.1
  have hnR₁_ge : 2 ≤ nR₁ := by dsimp only [nR₁]; omega
  have hnB₁_ge : 2 ≤ nB₁ := by dsimp only [nB₁, nR₁]; omega
  have hcol_sum : nB₁ + nR₁ = μ.colLen 0 := by dsimp only [nB₁, nR₁]; omega
  have hrTail_ge : 1 ≤ rTail := by dsimp only [rTail, nR₁]; omega
  have h2rTail : 2 * rTail ≤ μ.rowLen 0 - 1 := by dsimp only [rTail, nR₁]; omega
  let startCol : BoxColor :=
    if (spiralPos nB₁ nR₁ .blue .red)[(nR₁ - 1) / 2]'(by rw [length_spiralPos]; simp; omega) <
        (spiralPos nB₁ nR₁ .blue .blue)[(nB₁ - 1) / 2]'(by rw [length_spiralPos]; simp; omega)
    then .blue else .red
  have hstart_blue_rTail : startCol = .blue → rTail = 1 := fun hsb ↦ by
    by_cases hmin : μ.colLen 0 - 2 ≤ a₂ - 1
    · exfalso
      have hnB₂ : nB₁ = 2 := by dsimp only [nB₁, nR₁]; omega
      have hlt := spiralTerminalRow_lt_of_case nB₁ nR₁ .blue (by simp [hnB₂]) (by simp; omega)
        (Or.inl ⟨by simp [hnB₂], by simp [hnB₂]; omega⟩)
      simp only [BoxColor.choose_blue, BoxColor.opp_blue] at hlt
      have hnot : ¬ ((spiralPos nB₁ nR₁ .blue .red)[(nR₁ - 1) / 2]'(by
            rw [length_spiralPos]; simp; omega) <
          (spiralPos nB₁ nR₁ .blue .blue)[(nB₁ - 1) / 2]'(by
            rw [length_spiralPos]; simp; omega)) := by omega
      simp only [startCol, hnot, ↓reduceIte] at hsb
      exact BoxColor.noConfusion hsb
    · dsimp only [rTail, nR₁]; omega
  let fCol : ℕ → BoxColor := spiralColor nB₁ nR₁ .blue
  let fTail : ℕ → BoxColor := hookTailColor startCol rTail
  let col : ↥μ.cells → BoxColor := hookBoxColor fCol fTail
  have hRed : (colorFiber μ col .red).card = a₂ := by
    rw [card_colorFiber_hookBoxColor hrow₁' fCol fTail .red, ← hcol_sum]
    have h1 : ((Finset.range (nB₁ + nR₁)).filter (fun r ↦ fCol r = .red)).card = nR₁ := by
      simpa [fCol] using count_spiralColor nB₁ nR₁ .blue .red
    have h2 : ((Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = .red)).card = rTail := by
      cases hs : startCol
      · have hr1 := hstart_blue_rTail hs
        have heq : (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = .red) =
            (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ k % 2 = 1 ∧ k < 2 * rTail) := by
          ext k; simp [fTail, hookTailColor, hs]
        rw [heq]; exact card_filter_odd_lt (by omega)
      · have heq : (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ fTail k = .red) =
            (Finset.range (μ.rowLen 0 - 1)).filter (fun k ↦ k % 2 = 0 ∧ k < 2 * rTail) := by
          ext k; simp [fTail, hookTailColor, hs]
        rw [heq]; exact card_filter_even_lt (by omega)
    rw [h1, h2]; dsimp only [rTail, nR₁]; omega
  have hcol0 : ∀ (r : ℕ) (hr : r < μ.colLen 0), col (hCell r 0 hr) = fCol r := fun r hr ↦
    hookBoxColor_col0 fCol fTail _
  have hc01 : col ⟨(0, 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = startCol := by
    cases hs : startCol
    · simp [col, hookBoxColor, fTail, hookTailColor, hs]
    · simp [col, hookBoxColor, fTail, hookTailColor, hs]; omega
  have hc02 : col ⟨(0, 2), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = startCol.opp := by
    cases hs : startCol
    · have hr1 := hstart_blue_rTail hs
      simp [col, hookBoxColor, fTail, hookTailColor, hs, hr1]
    · simp [col, hookBoxColor, fTail, hookTailColor, hs]
  have hc_lastB : col ⟨(0, μ.rowLen 0 - 1), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ =
      .blue := by
    cases hs : startCol
    · have hr1 := hstart_blue_rTail hs
      simp only [col, hookBoxColor, show μ.rowLen 0 - 1 ≠ 0 by omega, ↓reduceIte, fTail,
        hookTailColor, hs]
      rw [ite_eq_right_iff]; intro ⟨_, hlt⟩; omega
    · simp only [col, hookBoxColor, show μ.rowLen 0 - 1 ≠ 0 by omega, ↓reduceIte, fTail,
        hookTailColor, hs]
      rw [ite_eq_right_iff]; intro ⟨heven, hlt⟩; omega
  let j_lastR : ℕ := startCol.choose 2 (2 * rTail - 1)
  have hj_lastR_bounds : 1 ≤ j_lastR ∧ j_lastR < μ.rowLen 0 - 1 := by
    cases hs : startCol
    · simp only [j_lastR, hs, BoxColor.choose_blue]; omega
    · simp only [j_lastR, hs, BoxColor.choose_red]; omega
  have hc_lastR : col ⟨(0, j_lastR), YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩ = .red := by
    cases hs : startCol
    · have hr1 := hstart_blue_rTail hs
      simp [col, hookBoxColor, fTail, hookTailColor, j_lastR, hs, hr1]
    · simp only [col, hookBoxColor, j_lastR, hs, BoxColor.choose_red,
        show 2 * rTail - 1 ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor]
      rw [ite_eq_left_iff]; intro h; exfalso; apply h; omega
  have hlastR : ∀ k, j_lastR < k → (hk : k < μ.rowLen 0) →
      col ⟨(0, k), YoungDiagram.mem_iff_lt_rowLen.mpr hk⟩ ≠ .red := fun k hk₁ hk₂ ↦ by
    cases hs : startCol
    · have hr1 := hstart_blue_rTail hs
      simp only [j_lastR, hs, BoxColor.choose_blue] at hk₁
      simp only [col, hookBoxColor, show k ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor, hs]
      rw [ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by omega]; decide
    · simp only [j_lastR, hs, BoxColor.choose_red] at hk₁
      simp only [col, hookBoxColor, show k ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor, hs]
      rw [ite_eq_right_iff.mpr fun ⟨heven, hlt⟩ ↦ by omega]; decide
  have hright : ∀ c : BoxColor, ∃ j' > 0, colorColCells μ (colorFiber μ col c) j' ≠ [] := fun c ↦ by
    cases c
    · exact ⟨μ.rowLen 0 - 1, by omega, by
        rw [hook_cCol_tail_eq_singleton hrow₁' (by omega) (by omega) hc_lastB]; simp⟩
    · exact ⟨j_lastR, by omega, by
        rw [hook_cCol_tail_eq_singleton hrow₁' (by omega) (by omega) hc_lastR]; simp⟩
  ofBoxColor_hook hBox hα hrow₁ col hRed
    (fun j hj ↦ by
      obtain ⟨uB, htermB, hB_snd, hB_fst, hB_lt⟩ :=
        colTerminalCell_spiral hcol_sum hnB₁_ge hnR₁_ge hcol0 hright .blue
      obtain ⟨uR, htermR, hR_snd, hR_fst, hR_lt⟩ :=
        colTerminalCell_spiral hcol_sum hnB₁_ge hnR₁_ge hcol0 hright .red
      have hstart_eq : startCol = spiralLowerTerminalColor μ col 0 := by
        simp only [spiralLowerTerminalColor_def, htermR, htermB, Option.elim_some, hR_fst, hB_fst,
          BoxColor.choose_blue, BoxColor.choose_red]
        rfl
      have hne0 : ∀ c : BoxColor, colorColCells μ (colorFiber μ col c) 0 ≠ [] := fun c h ↦ by
        have ht := colTerminalCell_eq_none_iff.mpr h
        cases c
        · simp [htermB] at ht
        · simp [htermR] at ht
      have hc00 : col (hCell 0 0 (by omega)) = .blue := by
        rw [hcol0]; exact spiralColor_top (by simp; omega) (by simp; omega)
      have hpred00 := pred_top_spiral_col0 hcol_sum hnB₁_ge hnR₁_ge hcol0 (hright .blue)
      obtain ⟨uLo, htermLo, hLo_snd, hLo_lt⟩ :
          ∃ uLo : ↥μ.cells, colTerminalCell μ col startCol 0 = some uLo ∧
            uLo.1.2 = 0 ∧ uLo.1.1 < μ.colLen 0 - 1 := by
        cases hs : startCol
        · exact ⟨uB, htermB, hB_snd, hB_lt⟩
        · exact ⟨uR, htermR, hR_snd, hR_lt⟩
      obtain ⟨uHi, htermHi⟩ :
          ∃ uHi : ↥μ.cells, colTerminalCell μ col startCol.opp 0 = some uHi := by
        cases hs : startCol
        · exact ⟨uR, by simpa using htermR⟩
        · exact ⟨uB, by simpa using htermB⟩
      have hpred01 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc01 (hne0 startCol)
        (fun k hk₁ hk₂ ↦ by omega) htermLo
      have hpred02 := hook_pred_tail_of_first hrow₁' (by omega) (by omega) hc02 (hne0 startCol.opp)
        (fun k hk₁ hk₂ ↦ by
          have hk : k = 1 := by omega
          subst hk; rw [hc01]; exact (BoxColor.opp_ne_self startCol).symm) htermHi
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
        · change (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.2 =
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.2
          rw [hc00, hc01, hpred01, hLo_snd]; exact congrArg Prod.snd hpred00
        · change (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩).1.1 <
            (hPred μ col (col (hCell 0 0 (by omega))) (hCell 0 0 (by omega))).1.1
          rw [hc00, hc01, hpred01, congrArg Prod.fst hpred00]; exact hLo_lt
      · rw [colorPermutedTableau_apply, colorPermutedTableau_apply]
        change colReverse (StandardYoungTableau.colSuperstandard μ).toTableau
            (hPred μ col (col ⟨(0, 1), _⟩) ⟨(0, 1), _⟩) <
          colReverse (StandardYoungTableau.colSuperstandard μ).toTableau
            (hPred μ col (col ⟨(0, 2), _⟩) ⟨(0, 2), _⟩)
        rw [hc01, hc02, hpred01, hpred02]
        exact colReverse_terminal_lt_of_spiralLowerTerminalColor
          (StandardYoungTableau.colSuperstandard μ) col 0 htermB htermR
          (hstart_eq ▸ htermLo) (hstart_eq ▸ htermHi)
      · refine hook_row_strict_tail_step hrow₁' (hne0 .blue) (hne0 .red) hj2 hj fun hne ↦ ?_
        cases hs : startCol
        · have hr1 := hstart_blue_rTail hs
          simp only [col, hookBoxColor, show j + 1 ≠ 0 by omega, show j ≠ 0 by omega,
            show j - 1 ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor, hs] at hne ⊢
          split_ifs at hne ⊢ <;> first | rfl | exact absurd rfl hne | omega
        · simp only [col, hookBoxColor, show j + 1 ≠ 0 by omega, show j ≠ 0 by omega,
            show j - 1 ≠ 0 by omega, ↓reduceIte, fTail, hookTailColor, hs] at hne ⊢
          split_ifs at hne ⊢ <;> first | rfl | exact absurd rfl hne | omega)
    (fun i₁ i₂ hi₁₂ hi₂ ↦
      hook_col_strict_spiral_full hrow₁' hcol_sum hnB₁_ge hnR₁_ge hcol0
        (j_in := j_lastR) (j_out := μ.rowLen 0 - 1) hj_lastR_bounds.1 hj_lastR_bounds.2 (by omega)
        (by simpa using hc_lastR) (fun k hk₁ hk₂ ↦ by simpa using hlastR k hk₁ hk₂)
        hc_lastB (fun k hk₁ hk₂ ↦ by omega) hi₁₂ hi₂)

/-! ### Public declarations: Construction 4.14 and Lemma 4.15 -/

/-- Explicit $\alpha$-coloring of `StandardYoungTableau.colSuperstandard` for a hook shape
`lam ∈ boundingBox α` with `3 ≤ a₂` outside the excluded table cases and the `(a₂, λ'₁) = (3, 3)`
case (Construction 4.14). -/
noncomputable def hookColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_row : ¬ (a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_col : ¬ (4 ∣ n ∧ a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).rowLen 0 = 3)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  if hH3 : (YoungDiagram.ofPartition lam).colLen 0 = 3 then
    hookColoringCase1 hα hBox ha₂ hrow₁ hH3 hne33 hne_row
  else if hL3 : (YoungDiagram.ofPartition lam).rowLen 0 = 3 then
    hookColoringCase2 hα hBox ha₂ hrow₁ hL3 hne_col
  else
    have hstats := twoPart_stats hα hBox ha₂
    have hHL := hook_colLen_add_rowLen hrow₁
    hookColoringCase3 hα hBox ha₂ hrow₁ (by omega) (by omega)

/-- Lemma 4.15: Construction 4.14 produces a valid $\alpha$-coloring of
$T_\lambda^\uparrow$ for every non-excluded hook shape $\lambda \in \mathcal{B}_\alpha$ with
$\alpha_2 \ge 3$. -/
theorem lemma_hook {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_row : ¬ (a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_col : ¬ (4 ∣ n ∧ a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).rowLen 0 = 3)) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨hookColoring hα hBox ha₂ hrow₁ hne33 hne_row hne_col⟩

/-- Every non-excluded hook shape $\lambda \in \mathcal{B}_\alpha$ with $\alpha_2 \ge 3$ belongs to
$\mathcal{S}_\alpha$ (`attainableShapes α`), combining Lemma 4.2 and Lemma 4.15. -/
theorem mem_attainableShapes_of_hook {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_row : ¬ (a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne_col : ¬ (4 ∣ n ∧ a₁ = a₂ ∧ (YoungDiagram.ofPartition lam).rowLen 0 = 3)) :
    lam ∈ attainableShapes α :=
  (isAdmissible_colSuperstandard _).mem_attainableShapes_of_alphaColoring
    (lemma_hook hα hBox ha₂ hrow₁ hne33 hne_row hne_col)

end Papers.arxiv_2412_18058
