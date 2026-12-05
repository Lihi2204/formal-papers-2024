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

public import Papers.arxiv_2412_18058.ColoringsTwoColumns

/-!
# Two-Column $\alpha$-Colorings (Construction 4.12(1b)--(2b) and Lemma 4.13)

Formalizes Construction 4.12(1b)--(2b) and Lemma 4.13 (`\label{constr:2-column shapes}`,
`main.tex:1140-1322`) of `arXiv:2412.18058v1` under standard Lean
axioms inside `namespace Papers.arxiv_2412_18058`, combined with Case (1a) from
`Papers.arxiv_2412_18058.ColoringsTwoColumns`.

## Main declarations

- `Papers.arxiv_2412_18058.twoColColoring`: explicit $\alpha$-coloring in cases (1b)--(2b).
- `Papers.arxiv_2412_18058.lemma_two_column_shapes`: Lemma 4.13 in cases (1b)--(2b).
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_two_column_shapes`: $\lambda \in
  \mathcal{S}_\alpha$ from Construction 4.12(1b)--(2b).
- `Papers.arxiv_2412_18058.mem_attainableShapes_of_two_columns`: combined Lemma 4.13.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Shared two-column, terminal, and spiral-column helpers -/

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

private theorem twoCol_bounds {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3)) :
    a₂ ≤ a₁ ∧ a₁ + a₂ = n ∧ 6 ≤ n ∧ 2 ≤ (YoungDiagram.ofPartition lam).colLen 1 ∧
      (YoungDiagram.ofPartition lam).colLen 1 ≤ (YoungDiagram.ofPartition lam).colLen 0 ∧
      (YoungDiagram.ofPartition lam).colLen 0 + (YoungDiagram.ofPartition lam).colLen 1 = n ∧
      4 ≤ (YoungDiagram.ofPartition lam).colLen 0 := by
  set μ := YoungDiagram.ofPartition lam
  have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw
  have hs := α.sum_sort_parts; rw [hα] at hs
  have hle : a₂ ≤ a₁ := by simpa using (List.pairwise_cons.mp hpw).1 a₂ (by simp)
  have hsum : a₁ + a₂ = n := by simpa using hs
  have hge3 : ∀ x ∈ α.parts, 3 ≤ x := fun x hx ↦ by
    have hm := (Multiset.mem_sort (· ≥ ·)).mpr hx; rw [hα] at hm
    rcases List.mem_cons.mp hm with rfl | hm' <;> [omega; simp_all]
  have hcard_parts : α.parts.card = 2 := by have := congrArg List.length hα; simpa using this
  have hbox0 : μ.colLen 0 ≤ n - 2 := by
    have hbb := (mem_boundingBox_iff.mp hBox).1
    rw [boundingRowBound_apply, hcard_parts, Multiset.count_eq_zero.mpr fun h ↦ by
      have := hge3 2 h; omega, ite_f fun h ↦ by have := hge3 1 h; omega] at hbb; omega
  have hcard_lam : μ.colLen 0 + μ.colLen 1 = n := by
    rw [← YoungDiagram.card_ofPartition lam, ← YoungDiagram.card_transpose μ,
      YoungDiagram.card_eq_sum_range_rowLen μ.transpose le_rfl, YoungDiagram.colLen_transpose,
      Finset.sum_congr rfl fun j _ ↦ YoungDiagram.rowLen_transpose μ j, hrow₀,
      Finset.sum_range_succ, Finset.sum_range_one]
  have h10 := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have hc0_4 : 4 ≤ μ.colLen 0 := by by_contra hlt; exact hne33 ⟨by omega, by omega⟩
  exact ⟨hle, hsum, by omega, by omega, h10, hcard_lam, hc0_4⟩

private theorem pred_fst_lt {μ : YoungDiagram} (Q : StandardYoungTableau μ) {u v : ↥μ.cells}
    (hsnd : u.1.2 = v.1.2) (hfst : v.1.1 < u.1.1) :
    colReverse Q.toTableau u < colReverse Q.toTableau v := by
  rcases u with ⟨⟨_, _⟩, h₁⟩; subst hsnd; exact colReverse_col_anti Q hfst h₁

private theorem colRev_pred_lt {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) {u v : ↥μ.cells}
    (hsnd : (predCell col u).1.2 = (predCell col v).1.2)
    (hfst : (predCell col v).1.1 < (predCell col u).1.1) :
    colorPermutedTableau Q.toTableau col u < colorPermutedTableau Q.toTableau col v :=
  colorPermutedTableau_lt_of_pred_same_col_lt Q hsnd hfst

private theorem colRev_pred_snd_lt {μ : YoungDiagram} (col : ↥μ.cells → BoxColor)
    {u v : ↥μ.cells} (h : (predCell col u).1.2 < (predCell col v).1.2) :
    colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col u <
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col v :=
  colorPermutedTableau_lt_of_pred_snd_lt h

private def TwoColValid {n : ℕ} (lam : n.Partition) (a₂ : ℕ)
    (col : ↥(YoungDiagram.ofPartition lam).cells → BoxColor) : Prop :=
  let μ := YoungDiagram.ofPartition lam
  let P := colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
  (colorFiber μ col .red).card = a₂ ∧
    (∀ i (hi : i < μ.colLen 1),
      P (cell i 0 (hi.trans_le (μ.colLen_anti 0 1 (Nat.zero_le 1)))) < P (cell i 1 hi)) ∧
    (∀ i (hi : i + 1 < μ.colLen 0), P (cell i 0 (Nat.lt_of_succ_lt hi)) < P (cell (i + 1) 0 hi)) ∧
    (∀ i (hi : i + 1 < μ.colLen 1), P (cell i 1 (Nat.lt_of_succ_lt hi)) < P (cell (i + 1) 1 hi))

private noncomputable def twoColColoringOf {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (col : ↥(YoungDiagram.ofPartition lam).cells → BoxColor) (hvalid : TwoColValid lam a₂ col) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let μ := YoungDiagram.ofPartition lam; have hrow₀' : μ.rowLen 0 = 2 := hrow₀
  AlphaColoring.ofBoxColor hBox hα col hvalid.1
    (fun i j₁ j₂ hj hc ↦ by
      have hjL : j₂ < μ.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      have hj0 : j₁ = 0 ∧ j₂ = 1 := by omega
      rcases hj0 with ⟨rfl, rfl⟩; exact hvalid.2.1 i (YoungDiagram.mem_iff_lt_colLen.mp hc))
    (fun i₁ i₂ j hi hc ↦ by
      have hadj : ∀ ⦃k : ℕ⦄ (hk : (k + 1, j) ∈ μ),
          colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
            ⟨(k, j), μ.up_left_mem (Nat.le_succ k) le_rfl hk⟩ <
          colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
            ⟨(k + 1, j), hk⟩ := fun k hk ↦ by
        have hjL : j < μ.rowLen 0 :=
          (YoungDiagram.mem_iff_lt_rowLen.mp hk).trans_le (μ.rowLen_anti 0 (k + 1) (Nat.zero_le _))
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        exacts [hvalid.2.2.1 k (YoungDiagram.mem_iff_lt_colLen.mp hk),
          hvalid.2.2.2 k (YoungDiagram.mem_iff_lt_colLen.mp hk)]
      induction i₂ with
      | zero => omega
      | succ k ih =>
        rcases (by omega : i₁ = k ∨ i₁ < k) with rfl | hlt
        exacts [hadj hc, (ih hlt (μ.up_left_mem (Nat.le_succ k) le_rfl hc)).trans (hadj hc)])

private theorem cCol_eq {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (c : BoxColor) (j : ℕ)
    {L : List ↥μ.cells} (hpw : L.Pairwise (fun a b ↦ a.1.1 < b.1.1))
    (hm : ∀ u : ↥μ.cells, u ∈ L ↔ col u = c ∧ u.1.2 = j) :
    colorColCells μ (colorFiber μ col c) j = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (pairwise_fst_lt_colorColCells μ _ j) hpw
    ((List.perm_ext_iff_of_nodup (nodup_colorColCells μ _ j)
      (hpw.imp fun h heq ↦ absurd (heq ▸ h) (lt_irrefl _))).mpr
      fun u ↦ by rw [mem_colorColCells, mem_colorFiber, hm])

private theorem length_cCol_eq {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (j : ℕ)
    (f : ℕ → BoxColor) (hcol : ∀ r (hr : r < μ.colLen j), col (cell r j hr) = f r)
    (c : BoxColor) : (colorColCells μ (colorFiber μ col c) j).length =
      ((Finset.range (μ.colLen j)).filter (fun r ↦ f r = c)).card := by
  rw [← List.toFinset_card_of_nodup (nodup_colorColCells μ (colorFiber μ col c) j)]
  refine Finset.card_bij (fun u _ ↦ u.1.1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    fun r hr ↦ ?_
  · obtain ⟨hcu, hj⟩ := mem_colorColCells.mp (List.mem_toFinset.mp hu)
    have hlt := hj ▸ YoungDiagram.mem_iff_lt_colLen.mp u.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by
      rw [← hcol u.1.1 hlt, show cell u.1.1 j hlt = u from Subtype.ext (Prod.ext rfl hj.symm)]
      exact mem_colorFiber.mp hcu⟩
  · exact Subtype.ext (Prod.ext heq ((mem_colorColCells.mp (List.mem_toFinset.mp hu₁)).2.trans
      (mem_colorColCells.mp (List.mem_toFinset.mp hu₂)).2.symm))
  · obtain ⟨hr', hfr⟩ := Finset.mem_filter.mp hr; have hlt := Finset.mem_range.mp hr'
    exact ⟨cell r j hlt, List.mem_toFinset.mpr
      (mem_colorColCells.mpr ⟨mem_colorFiber.mpr (by rw [hcol r hlt, hfr]), rfl⟩), rfl⟩

private theorem redCard_twoCol {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (f₀ f₁ : ℕ → BoxColor)
    (h0 : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = f₀ r)
    (h1 : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) = f₁ r) {r₀ r₁ : ℕ}
    (hc0 : ((Finset.range (μ.colLen 0)).filter (fun r ↦ f₀ r = .red)).card = r₀)
    (hc1 : ((Finset.range (μ.colLen 1)).filter (fun r ↦ f₁ r = .red)).card = r₁) :
    (colorFiber μ col .red).card = r₀ + r₁ := by
  have hsplit : colorFiber μ col .red = (colorFiber μ col .red).filter (·.1.2 = 0) ∪
      (colorFiber μ col .red).filter (·.1.2 = 1) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, mem_colorFiber]
    have h2 : u.1.2 < 2 := hrow₀ ▸ (YoungDiagram.mem_iff_lt_rowLen.mp u.2).trans_le
      (μ.rowLen_anti 0 u.1.1 (Nat.zero_le _))
    rcases (by omega : u.1.2 = 0 ∨ u.1.2 = 1) with h | h <;> simp [h]
  have hcard : ∀ (j : ℕ) (fj : ℕ → BoxColor)
      (hj : ∀ r (hr : r < μ.colLen j), col (cell r j hr) = fj r) {rj : ℕ}
      (hcj : ((Finset.range (μ.colLen j)).filter (fun r ↦ fj r = .red)).card = rj),
      ((colorFiber μ col .red).filter (·.1.2 = j)).card = rj := fun j fj hj rj hcj ↦ by
    rw [← hcj, ← length_cCol_eq col j fj hj .red,
      ← List.toFinset_card_of_nodup (nodup_colorColCells μ (colorFiber μ col .red) j)]
    congr 1; ext u; simp [Finset.mem_filter, mem_colorColCells, mem_colorFiber]
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun u h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega),
    hcard 0 f₀ h0 hc0, hcard 1 f₁ h1 hc1]

private theorem mem_cCol_lt {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ} {v : ↥μ.cells}
    (hv : v ∈ colorColCells μ S j) : v.1.1 < μ.colLen j := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp v.2; rwa [(mem_colorColCells.mp hv).2] at h

private theorem term_lt_colLen {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} {c : BoxColor}
    {j : ℕ} {u : ↥μ.cells} (hu : colTerminalCell μ col c j = some u) : u.1.1 < μ.colLen j := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp u.2; rwa [(colTerminalCell_mem_and_snd hu).2] at h

private theorem cCol_fst_ne {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (c : BoxColor)
    (r j : ℕ) (hr : r < μ.colLen j) (hne : col (cell r j hr) ≠ c)
    {v : ↥μ.cells} (hv : v ∈ colorColCells μ (colorFiber μ col c) j) : v.1.1 ≠ r := fun heq ↦ by
  obtain ⟨hvS, hvj⟩ := mem_colorColCells.mp hv
  exact hne ((show cell r j hr = v from Subtype.ext (Prod.ext heq.symm hvj.symm)) ▸
    mem_colorFiber.mp hvS)

private theorem cCol_le_sub_two {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (c : BoxColor)
    (j : ℕ) (hj : 1 < μ.colLen j) (hne : col (cell (μ.colLen j - 1) j (by omega)) ≠ c)
    {v : ↥μ.cells} (hv : v ∈ colorColCells μ (colorFiber μ col c) j) :
    v.1.1 ≤ μ.colLen j - 2 := by
  have := mem_cCol_lt hv; have := cCol_fst_ne c (μ.colLen j - 1) j (by omega) hne hv; omega

private theorem cCol_ge_one {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (c : BoxColor)
    (j : ℕ) (hj : 0 < μ.colLen j) (hne : col (cell 0 j hj) ≠ c)
    {v : ↥μ.cells} (hv : v ∈ colorColCells μ (colorFiber μ col c) j) : 1 ≤ v.1.1 :=
  Nat.pos_of_ne_zero (cCol_fst_ne c 0 j hj hne hv)

private theorem term_fst_ne {μ : YoungDiagram} {col : ↥μ.cells → BoxColor} (c : BoxColor)
    (r j : ℕ) (hr : r < μ.colLen j) (hne : col (cell r j hr) ≠ c)
    {u : ↥μ.cells} (hu : colTerminalCell μ col c j = some u) : u.1.1 ≠ r := fun heq ↦ by
  obtain ⟨hcu, huj⟩ := colTerminalCell_mem_and_snd hu
  exact hne ((show cell r j hr = u from Subtype.ext (Prod.ext heq.symm huj.symm)) ▸ hcu)

private theorem twoCol_col_ge2_nil {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (c : BoxColor) : ∀ j' > 1,
    colorColCells μ (colorFiber μ col c) j' = [] := fun _ _ ↦ colorColCells_eq_nil_of_le (by omega)

private theorem not_slashed1 {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (c : BoxColor) : ¬ IsSlashedCol μ (colorFiber μ col c) 1 :=
  fun h ↦ let ⟨_, j', hj', hne⟩ := isSlashedCol_iff.mp h
  hne (twoCol_col_ge2_nil hrow₀ col c j' hj')

private theorem twoCol_col1_ne_nil {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    {r : ℕ} (hr : r < μ.colLen 1) (hc : col (cell r 1 hr) = c) :
    colorColCells μ (colorFiber μ col c) 1 ≠ [] := fun h ↦ by
  have hm := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc, rfl⟩; rw [h] at hm; simp at hm

private theorem exists_terminal {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) (c : BoxColor)
    (j : ℕ) (hne : colorColCells μ (colorFiber μ col c) j ≠ []) :
    ∃ u, colTerminalCell μ col c j = some u :=
  Option.isSome_iff_exists.mp (by rwa [← Option.ne_none_iff_isSome, ne_eq,
    colTerminalCell_eq_none_iff])

private theorem twoCol_slashed0 {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ < μ.colLen 0)
    (hc₁ : col (cell r₁ 0 (h12.trans hr₂)) = c) (hc₂ : col (cell r₂ 0 hr₂) = c)
    (hne1 : colorColCells μ (colorFiber μ col c) 1 ≠ []) :
    IsSlashedCol μ (colorFiber μ col c) 0 := by
  refine isSlashedCol_iff.mpr ⟨?_, 1, Nat.one_pos, hne1⟩
  have hm₁ := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc₁, rfl⟩
  have hm₂ := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc₂, rfl⟩
  rcases hC : colorColCells μ (colorFiber μ col c) 0 with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rw [hC] at hm₁; simp at hm₁
  · rw [hC, List.mem_singleton] at hm₁ hm₂
    have h := hm₁.trans hm₂.symm; simp only [Subtype.ext_iff, Prod.ext_iff] at h; omega
  · simp

private theorem getLast_cCol_eq {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ} {u : ↥μ.cells}
    (hu : u ∈ colorColCells μ S j) (hmax : ∀ v ∈ colorColCells μ S j, v.1.1 ≤ u.1.1)
    (hne : colorColCells μ S j ≠ []) : (colorColCells μ S j).getLast hne = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu
  have hpw := List.pairwise_iff_getElem.mp (pairwise_fst_lt_colorColCells μ S j)
  have hlen : (colorColCells μ S j).length - 1 < (colorColCells μ S j).length :=
    Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
  have hkeq : k = (colorColCells μ S j).length - 1 := by
    by_contra hne_k; have hlt := hpw k ((colorColCells μ S j).length - 1) hk hlen (by omega)
    have := hmax _ (List.getElem_mem hlen); rw [hget] at hlt; omega
  subst hkeq; rw [List.getLast_eq_getElem]; exact hget

private theorem getElem_zero_cCol_eq {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {u : ↥μ.cells} (hu : u ∈ colorColCells μ S j)
    (hmin : ∀ v ∈ colorColCells μ S j, u.1.1 ≤ v.1.1) (hne : colorColCells μ S j ≠ []) :
    (colorColCells μ S j)[0]'(List.length_pos_iff.mpr hne) = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu
  have hpw := List.pairwise_iff_getElem.mp (pairwise_fst_lt_colorColCells μ S j)
  have hpos : 0 < (colorColCells μ S j).length := List.length_pos_iff.mpr hne
  have hkz : k = 0 := by
    by_contra hne_k; have hlt := hpw 0 k hpos hk (Nat.pos_of_ne_zero hne_k)
    have := hmin _ (List.getElem_mem hpos); rw [hget] at hlt; omega
  subst hkz; exact hget

private theorem colTerminalCell_unslashed {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (c : BoxColor)
    (hne : colorColCells μ (colorFiber μ col c) 1 ≠ []) :
    colTerminalCell μ col c 1 = some ((colorColCells μ (colorFiber μ col c) 1)[
      (colorColCells μ (colorFiber μ col c) 1).length / 2]'(
        Nat.div_lt_self (List.length_pos_iff.mpr hne) Nat.one_lt_two)) := by
  rw [colTerminalCell_def, colorUnslashedCells_def, ite_f (not_slashed1 hrow₀ col c),
    List.getElem?_eq_getElem]

private theorem twoCol_pred_slashed0 {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) {c : BoxColor} (hsl0 : IsSlashedCol μ (colorFiber μ col c) 0)
    (hne1 : colorColCells μ (colorFiber μ col c) 1 ≠ []) {u v : ↥μ.cells}
    (hu : u = (colorColCells μ (colorFiber μ col c) 0).getLast
      (colorColCells_ne_nil_of_slashed hsl0)) (hv : colTerminalCell μ col c 1 = some v) :
    predCell col u = v := by
  have hcu : col u = c :=
    hu ▸ mem_colorFiber.mp (mem_colorColCells.mp (List.getLast_mem _)).1
  have hinv := (colorCellCycle_inv_slashed hsl0).2 hne1 (twoCol_col_ge2_nil hrow₀ col c)
    fun _ _ hsl ↦ let ⟨_, j', hj', hne⟩ := isSlashedCol_iff.mp hsl
      hne (twoCol_col_ge2_nil hrow₀ col c j' (by omega))
  rw [colTerminalCell_eq_some hne1, Option.some.injEq] at hv; rw [predCell_eq col hcu, hu, hinv, hv]

private theorem twoCol_pred_top0 {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    (hsl0 : IsSlashedCol μ (colorFiber μ col c) 0) {u : ↥μ.cells}
    (hu : u = (colorColCells μ (colorFiber μ col c) 0)[0]'(List.length_pos_iff.mpr
      (colorColCells_ne_nil_of_slashed hsl0))) :
    predCell col u = (colorColCells μ (colorFiber μ col c) 0).getLast
      (colorColCells_ne_nil_of_slashed hsl0) := by
  rw [predCell_eq col (hu ▸ mem_colorFiber.mp (mem_colorColCells.mp (List.getElem_mem _)).1), hu]
  exact colorCellCycle_inv_top_first_of_slashed hsl0 (fun _ hk ↦ by omega) (fun _ hk ↦ by omega)

private theorem twoCol_pred_top1 {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    (hne0 : colorColCells μ (colorFiber μ col c) 0 ≠ [])
    (hne1 : colorColCells μ (colorFiber μ col c) 1 ≠ []) {u v : ↥μ.cells}
    (hu : u = (colorColCells μ (colorFiber μ col c) 1)[0]'(List.length_pos_iff.mpr hne1))
    (hv : colTerminalCell μ col c 0 = some v) : predCell col u = v := by
  rw [predCell_eq col (hu ▸ mem_colorFiber.mp (mem_colorColCells.mp (List.getElem_mem _)).1), hu]
  exact colorCellCycle_inv_top_of_prev_terminal Nat.zero_lt_one hne0 hne1 (fun _ _ _ ↦ by omega) hv

private theorem twoCol_pred_col1_pos {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) {c : BoxColor} {i : ℕ} (hi0 : 0 < i)
    (hi : i < (colorColCells μ (colorFiber μ col c) 1).length) :
    (predCell col ((colorColCells μ (colorFiber μ col c) 1)[i]'hi)).1.2 = 1 ∧
      predCell col ((colorColCells μ (colorFiber μ col c) 1)[i]'hi) =
        (colorColCells μ (colorFiber μ col c) 1)[
          spiralPredIndex (colorColCells μ (colorFiber μ col c) 1).length i]'
          (spiralPredIndex_lt hi0 hi) := by
  have hU : colorUnslashedCells μ (colorFiber μ col c) 1 =
      colorColCells μ (colorFiber μ col c) 1 := by
    rw [colorUnslashedCells_def, ite_f (not_slashed1 hrow₀ col c)]
  have hcu : col ((colorColCells μ (colorFiber μ col c) 1)[i]'hi) = c :=
    mem_colorFiber.mp (mem_colorColCells.mp (List.getElem_mem hi)).1
  have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := colorFiber μ col c) (j := 1)
    hi0 (by rwa [hU])
  simp only [hU] at hinv; have hsp := spiralPredIndex_lt hi0 hi
  exact ⟨by rw [predCell_eq col hcu, hinv]; exact (mem_colorColCells.mp (List.getElem_mem hsp)).2,
    by rw [predCell_eq col hcu, hinv]⟩

private theorem term0_lt_last {μ : YoungDiagram} (col : ↥μ.cells → BoxColor) {c : BoxColor}
    (hsl : IsSlashedCol μ (colorFiber μ col c) 0) {u : ↥μ.cells}
    (hu : colTerminalCell μ col c 0 = some u) :
    u.1.1 < ((colorColCells μ (colorFiber μ col c) 0).getLast
      (colorColCells_ne_nil_of_slashed hsl)).1.1 := by
  have hU : u ∈ colorUnslashedCells μ (colorFiber μ col c) 0 := by
    rw [colTerminalCell_eq_some (colorColCells_ne_nil_of_slashed hsl), Option.some.injEq] at hu
    exact hu ▸ List.getElem_mem _
  rw [colorUnslashedCells_def, ite_t hsl] at hU
  have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col c) 0
  rw [← List.dropLast_append_getLast (colorColCells_ne_nil_of_slashed hsl)] at hpw
  exact (List.pairwise_append.mp hpw).2.2 u hU _ (List.mem_singleton.mpr rfl)

private theorem fst_hi_lt_lo {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (col : ↥μ.cells → BoxColor) (j : ℕ) {uB uR uLo uHi : ↥μ.cells}
    (hB : colTerminalCell μ col .blue j = some uB) (hR : colTerminalCell μ col .red j = some uR)
    (hLo : colTerminalCell μ col (spiralLowerTerminalColor μ col j) j = some uLo)
    (hHi : colTerminalCell μ col (spiralLowerTerminalColor μ col j).opp j = some uHi) :
    uHi.1.1 < uLo.1.1 := by
  have hrev := colReverse_terminal_lt_of_spiralLowerTerminalColor Q col j hB hR hLo hHi
  by_contra hge; push Not at hge
  have hmemLo := colTerminalCell_mem_and_snd hLo; have hmemHi := colTerminalCell_mem_and_snd hHi
  rcases hge.eq_or_lt with heq | hgt
  · rw [show uLo = uHi from Subtype.ext (Prod.ext heq (hmemLo.2.trans hmemHi.2.symm))] at hrev
    exact lt_irrefl _ hrev
  · exact lt_irrefl _ (hrev.trans (pred_fst_lt Q (hmemHi.2.trans hmemLo.2.symm) hgt))

private theorem pairwise_fst_ge2_of_ne1 {μ : YoungDiagram} {L : List ↥μ.cells}
    (hpw : L.Pairwise (·.1.1 < ·.1.1)) (h0 : ∃ h0 : 0 < L.length, (L[0]'h0).1.1 = 0)
    (h1 : ∀ h1 : 1 < L.length, (L[1]'h1).1.1 ≠ 1) {k : ℕ} (hk0 : 1 ≤ k) (hk : k < L.length) :
    2 ≤ (L[k]'hk).1.1 := by
  have hpw' := List.pairwise_iff_getElem.mp hpw
  have h01 := hpw' 0 1 h0.1 (by omega) Nat.zero_lt_one
  have h1k : (L[1]'(by omega)).1.1 ≤ (L[k]'hk).1.1 := by
    rcases hk0.eq_or_lt with rfl | hlt; exacts [le_rfl, (hpw' 1 k (by omega) hk hlt).le]
  have := h0.2; have := h1 (by omega); omega

private theorem spiralColor_one_of_two (nB nR : ℕ) (o : BoxColor) (hB : 2 ≤ nB) (hR : 2 ≤ nR) :
    spiralColor nB nR o 1 = o.opp := by
  have hOut : 2 ≤ o.choose nB nR := by cases o <;> simp <;> omega
  have hIn : 1 ≤ o.choose nR nB := by cases o <;> simp <;> omega
  rw [spiralColor_step hOut hIn, ite_f (by omega), Nat.sub_self]
  cases o <;> simp only [BoxColor.choose_blue, BoxColor.choose_red, BoxColor.opp_blue,
    BoxColor.opp_red]
  · rcases (by omega : nB = 2 ∨ 3 ≤ nB) with rfl | h3
    · exact spiralColor_zero_inside (by simp; omega) (by simp) 0
    · exact spiralColor_top (by simp; omega) (by simp; omega)
  · rcases (by omega : nR = 2 ∨ 3 ≤ nR) with rfl | h3
    · exact spiralColor_zero_inside (by simp; omega) (by simp) 0
    · exact spiralColor_top (by simp; omega) (by simp; omega)

private theorem spiralLT_congr {μ : YoungDiagram} (col col' : ↥μ.cells → BoxColor) (j : ℕ)
    (hcol : ∀ r (hr : r < μ.colLen j), col (cell r j hr) = col' (cell r j hr))
    (hsl : ∀ c, IsSlashedCol μ (colorFiber μ col c) j ↔
      IsSlashedCol μ (colorFiber μ col' c) j) :
    spiralLowerTerminalColor μ col j = spiralLowerTerminalColor μ col' j := by
  have hU : ∀ c, colorUnslashedCells μ (colorFiber μ col c) j =
      colorUnslashedCells μ (colorFiber μ col' c) j := fun c ↦ by
    have hc : colorColCells μ (colorFiber μ col c) j =
        colorColCells μ (colorFiber μ col' c) j := by
      rw [colorColCells_def, colorColCells_def]
      exact List.filter_congr fun u hu ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; simp [mem_colorFiber, hcol k.1 k.isLt]
    rw [colorUnslashedCells_def, colorUnslashedCells_def, hc]
    by_cases h : IsSlashedCol μ (colorFiber μ col c) j <;>
      [rw [ite_t h, ite_t ((hsl c).mp h)]; rw [ite_f h, ite_f (mt (hsl c).mpr h)]]
  simp only [spiralLowerTerminalColor_def, colTerminalCell_def, hU]

private theorem twoCol_spiral0_bundle {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) {nB nR : ℕ} (o : BoxColor) (hc0 : 4 ≤ μ.colLen 0)
    (hsum : nB + nR = μ.colLen 0) (hB : 2 ≤ nB) (hR : 2 ≤ nR)
    (hcol0 : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB nR o r)
    (hneB1 : colorColCells μ (colorFiber μ col .blue) 1 ≠ [])
    (hneR1 : colorColCells μ (colorFiber μ col .red) 1 ≠ [])
    {uO uOp : ↥μ.cells} (hTO : colTerminalCell μ col o 1 = some uO)
    (hTOp : colTerminalCell μ col o.opp 1 = some uOp) :
    (IsSlashedCol μ (colorFiber μ col o) 0 ∧ IsSlashedCol μ (colorFiber μ col o.opp) 0) ∧
    (∀ (ho : IsSlashedCol μ (colorFiber μ col o) 0)
        (hop : IsSlashedCol μ (colorFiber μ col o.opp) 0),
      (colorColCells μ (colorFiber μ col o) 0).getLast (colorColCells_ne_nil_of_slashed ho) =
        cell (μ.colLen 0 - 1) 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o.opp) 0).getLast (colorColCells_ne_nil_of_slashed hop) =
        cell (μ.colLen 0 - 2) 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o) 0)[0]'
        (List.length_pos_iff.mpr (colorColCells_ne_nil_of_slashed ho)) = cell 0 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o.opp) 0)[0]'
        (List.length_pos_iff.mpr (colorColCells_ne_nil_of_slashed hop)) = cell 1 0 (by omega)) ∧
    predCell col (cell 0 0 (by omega)) = cell (μ.colLen 0 - 1) 0 (by omega) ∧
    predCell col (cell 1 0 (by omega)) = cell (μ.colLen 0 - 2) 0 (by omega) ∧
    predCell col (cell (μ.colLen 0 - 1) 0 (by omega)) = uO ∧
    predCell col (cell (μ.colLen 0 - 2) 0 (by omega)) = uOp ∧
    (∀ {i : ℕ} (hi : i + 2 < μ.colLen 0), (predCell col (cell i 0 (by omega))).1.2 = 0) ∧
    (∀ i (hi : i + 1 < μ.colLen 0), i < μ.colLen 0 - 2 →
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          (cell i 0 (Nat.lt_of_succ_lt hi)) <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          (cell (i + 1) 0 hi)) := by
  have hOut : 2 ≤ o.choose nB nR := by cases o <;> simp <;> omega
  have hIn : 2 ≤ o.choose nR nB := by cases o <;> simp <;> omega
  have htop : col (cell 0 0 (by omega)) = o := by rw [hcol0]; exact spiralColor_top hOut (by omega)
  have htop2 : col (cell 1 0 (by omega)) = o.opp := by
    rw [hcol0]; exact spiralColor_one_of_two nB nR o hB hR
  have hbot : col (cell (μ.colLen 0 - 1) 0 (by omega)) = o := by
    rw [hcol0, ← hsum]; exact spiralColor_bottom (by omega)
  have hbot2 : col (cell (μ.colLen 0 - 2) 0 (by omega)) = o.opp := by
    rw [hcol0, ← hsum]; exact spiralColor_second_from_bottom (by omega) (by omega)
  have hne_o1 : colorColCells μ (colorFiber μ col o) 1 ≠ [] := by cases o <;> assumption
  have hne_op1 : colorColCells μ (colorFiber μ col o.opp) 1 ≠ [] := by
    cases o <;> simp only [BoxColor.opp_blue, BoxColor.opp_red] <;> assumption
  have hsl_o := twoCol_slashed0 col (by omega) (by omega) htop hbot hne_o1
  have hsl_op := twoCol_slashed0 col (by omega) (by omega) htop2 hbot2 hne_op1
  have hfacts : ∀ (ho : IsSlashedCol μ (colorFiber μ col o) 0)
      (hop : IsSlashedCol μ (colorFiber μ col o.opp) 0),
      (colorColCells μ (colorFiber μ col o) 0).getLast (colorColCells_ne_nil_of_slashed ho) =
        cell (μ.colLen 0 - 1) 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o.opp) 0).getLast (colorColCells_ne_nil_of_slashed hop) =
        cell (μ.colLen 0 - 2) 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o) 0)[0]'
        (List.length_pos_iff.mpr (colorColCells_ne_nil_of_slashed ho)) = cell 0 0 (by omega) ∧
      (colorColCells μ (colorFiber μ col o.opp) 0)[0]'
        (List.length_pos_iff.mpr (colorColCells_ne_nil_of_slashed hop)) = cell 1 0 (by omega) :=
    fun ho hop ↦ ⟨getLast_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot, rfl⟩)
      (fun v hv ↦ Nat.le_sub_one_of_lt (mem_cCol_lt hv)) (colorColCells_ne_nil_of_slashed ho),
    getLast_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot2, rfl⟩)
      (fun v hv ↦ cCol_le_sub_two o.opp 0 (by omega)
        (by rw [hbot]; exact (BoxColor.opp_ne_self o).symm) hv)
      (colorColCells_ne_nil_of_slashed hop),
    getElem_zero_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr htop, rfl⟩)
      (fun _ _ ↦ Nat.zero_le _) (colorColCells_ne_nil_of_slashed ho),
    getElem_zero_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr htop2, rfl⟩)
      (fun v hv ↦ cCol_ge_one o.opp 0 (by omega)
        (by rw [htop]; exact (BoxColor.opp_ne_self o).symm) hv)
      (colorColCells_ne_nil_of_slashed hop)⟩
  have hp_bot1 := twoCol_pred_slashed0 hrow₀ col hsl_o hne_o1 (hfacts hsl_o hsl_op).1.symm hTO
  have hp_bot2 := twoCol_pred_slashed0 hrow₀ col hsl_op hne_op1 (hfacts hsl_o hsl_op).2.1.symm hTOp
  have hp_top0 := (twoCol_pred_top0 col hsl_o (hfacts hsl_o hsl_op).2.2.1.symm).trans
    (hfacts hsl_o hsl_op).1
  have hp_top1 := (twoCol_pred_top0 col hsl_op (hfacts hsl_o hsl_op).2.2.2.symm).trans
    (hfacts hsl_o hsl_op).2.1
  have hpred0 : ∀ {i : ℕ} (hi : i + 2 < μ.colLen 0), (predCell col (cell i 0 (by omega))).1.2 = 0 :=
    fun {i} hi ↦ by
      generalize hc_eq : col (cell i 0 (by omega)) = c
      have hslc : IsSlashedCol μ (colorFiber μ col c) 0 := by
        rcases (by cases c <;> cases o <;> simp : c = o ∨ c = o.opp) with rfl | rfl <;> assumption
      have hlast_ge : μ.colLen 0 - 2 ≤ ((colorColCells μ (colorFiber μ col c) 0).getLast
          (colorColCells_ne_nil_of_slashed hslc)).1.1 := by
        rcases (by cases c <;> cases o <;> simp : c = o ∨ c = o.opp) with rfl | rfl
        · rw [(hfacts hslc hsl_op).1]; dsimp only; omega
        · rw [(hfacts hsl_o hslc).2.1]
      have hU_sub : colorUnslashedCells μ (colorFiber μ col c) 0 ⊆
          colorColCells μ (colorFiber μ col c) 0 := by
        rw [colorUnslashedCells_def, ite_t hslc]; exact List.dropLast_subset _
      have hU_mem : cell i 0 (by omega) ∈ colorUnslashedCells μ (colorFiber μ col c) 0 := by
        rw [colorUnslashedCells_def, ite_t hslc]
        have hmem := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc_eq, rfl⟩
        rw [← List.dropLast_append_getLast (colorColCells_ne_nil_of_slashed hslc),
          List.mem_append, List.mem_singleton] at hmem
        refine hmem.resolve_right fun heq ↦ ?_
        have hi_eq : ((colorColCells μ (colorFiber μ col c) 0).getLast
            (colorColCells_ne_nil_of_slashed hslc)).1.1 = i := by rw [← heq]
        omega
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hU_mem
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hU0 : (colorUnslashedCells μ (colorFiber μ col c) 0)[0]'hk =
            (colorColCells μ (colorFiber μ col c) 0)[0]'(List.length_pos_iff.mpr
              (colorColCells_ne_nil_of_slashed hslc)) := by
          simp only [colorUnslashedCells_def, ite_t hslc, List.getElem_dropLast]
        rw [← hget, hU0, twoCol_pred_top0 col hslc rfl]
        exact (mem_colorColCells.mp (List.getLast_mem _)).2
      · have hk_mem := mem_colorColCells.mp (hU_sub (List.getElem_mem hk))
        rw [← hget, predCell_eq col (mem_colorFiber.mp hk_mem.1),
          colorCellCycle_inv_unslashed_pos hkpos hk]
        exact snd_of_mem_colorUnslashedCells (List.getElem_mem (spiralPredIndex_lt hkpos hk))
  refine ⟨⟨hsl_o, hsl_op⟩, hfacts, hp_top0, hp_top1, hp_bot1, hp_bot2, hpred0, fun i hi hilt ↦ ?_⟩
  rcases (by omega : i + 1 + 2 < μ.colLen 0 ∨ i = μ.colLen 0 - 3) with hlt | rfl
  · exact colorPermutedTableau_col_strict_spiral
      (StandardYoungTableau.colSuperstandard μ) col 0 nB nR o hsum hB hR
      (fun r hr ↦ hcol0 r hr) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      ⟨1, Nat.one_pos, hneB1⟩ ⟨1, Nat.one_pos, hneR1⟩ (Nat.lt_succ_self i) hlt
  · have h1 := hpred0 (i := μ.colLen 0 - 3) (by omega)
    have h2 : (predCell col (cell (μ.colLen 0 - 3 + 1) 0 hi)).1.2 = 1 := by
      rw [show cell (μ.colLen 0 - 3 + 1) 0 hi = cell (μ.colLen 0 - 2) 0 (by omega) from
        Subtype.ext (Prod.ext (by dsimp; omega) rfl), hp_bot2]
      exact (colTerminalCell_mem_and_snd hTOp).2
    exact colRev_pred_snd_lt col (by rw [h1, h2]; exact Nat.zero_lt_one)

private theorem twoCol_cCol1_singleton {μ : YoungDiagram} (col : ↥μ.cells → BoxColor)
    (c : BoxColor) {r₀ : ℕ} (hr₀ : r₀ < μ.colLen 1) (hc : col (cell r₀ 1 hr₀) = c)
    (hne : ∀ r (hr : r < μ.colLen 1), r ≠ r₀ → col (cell r 1 hr) ≠ c) :
    colorColCells μ (colorFiber μ col c) 1 = [cell r₀ 1 hr₀] :=
  cCol_eq col c 1 (List.pairwise_singleton _ _) fun ⟨⟨r, k⟩, hu⟩ ↦ by
    have huc := YoungDiagram.mem_iff_lt_colLen.mp hu
    simp only [List.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨hr, hk⟩ ↦ ⟨by subst hr hk; exact hc, hk⟩, fun ⟨hcu, hk⟩ ↦ ?_⟩
    subst hk; by_cases hrr : r = r₀
    · exact ⟨hrr, rfl⟩
    · exact absurd hcu (hne r huc hrr)

private theorem twoCol_col1_oneRed {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (hc1 : 3 ≤ μ.colLen 1) {rR : ℕ} (hrR : rR < 2)
    (hred : col (cell rR 1 (by omega)) = .red)
    (hblue : ∀ r (hr : r < μ.colLen 1), r ≠ rR → col (cell r 1 hr) = .blue) :
    let rowIdx : ℕ → ℕ := fun k ↦ if rR = 0 then k + 1 else if k = 0 then 0 else k + 1
    (colorColCells μ (colorFiber μ col .red) 1 = [cell rR 1 (by omega)]) ∧
    (colTerminalCell μ col .red 1 = some (cell rR 1 (by omega))) ∧
    (colorColCells μ (colorFiber μ col .blue) 1 =
      (List.finRange (μ.colLen 1 - 1)).map fun k ↦ cell (rowIdx k.val) 1 (by
        dsimp only [rowIdx]; have := k.isLt; split_ifs <;> omega)) ∧
    (colTerminalCell μ col .blue 1 = some (cell ((μ.colLen 1 - 1) / 2 + 1) 1 (by omega))) ∧
    (∀ {r : ℕ} (hr2 : 2 ≤ r) (hr : r < μ.colLen 1),
      (predCell col (cell r 1 hr)).1.2 = 1 ∧
      predCell col (cell r 1 hr) = cell (rowIdx (spiralPredIndex (μ.colLen 1 - 1) (r - 1))) 1 (by
        have := spiralPredIndex_lt (by omega : 0 < r - 1) (by omega : r - 1 < μ.colLen 1 - 1)
        dsimp only [rowIdx]; split_ifs <;> omega)) ∧
    (∀ {i₁ i₂ : ℕ}, 2 ≤ i₁ → ∀ (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen 1),
      colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          (cell i₁ 1 (hi₁₂.trans hi₂)) <
        colorPermutedTableau (StandardYoungTableau.colSuperstandard μ).toTableau col
          (cell i₂ 1 hi₂)) := by
  intro rowIdx
  have hrow_lt : ∀ k < μ.colLen 1 - 1, rowIdx k < μ.colLen 1 := fun k hk ↦ by
    dsimp only [rowIdx]; split_ifs <;> omega
  have hrow_mono : ∀ ⦃a b : ℕ⦄, a < b → rowIdx a < rowIdx b := fun a b hab ↦ by
    dsimp only [rowIdx]; split_ifs <;> omega
  have hR_list := twoCol_cCol1_singleton col .red (by omega) hred
    fun r hr hrr ↦ by rw [hblue r hr hrr]; decide
  have hB_list : colorColCells μ (colorFiber μ col .blue) 1 =
      (List.finRange (μ.colLen 1 - 1)).map fun k ↦ cell (rowIdx k.val) 1 (hrow_lt k.val k.isLt) :=
    cCol_eq col .blue 1 (List.pairwise_map.mpr
        ((List.pairwise_lt_finRange _).imp fun h ↦ hrow_mono h)) fun u ↦ by
      rcases u with ⟨⟨r, c⟩, hu⟩; have huc := YoungDiagram.mem_iff_lt_colLen.mp hu
      simp only [List.mem_map, List.mem_finRange, true_and, Subtype.ext_iff, Prod.ext_iff]
      refine ⟨?_, fun ⟨hcu, hc⟩ ↦ ?_⟩
      · rintro ⟨k, rfl, rfl⟩
        exact ⟨hblue (rowIdx k.1) (hrow_lt k.1 k.isLt) (by
          dsimp only [rowIdx]; split_ifs <;> omega), rfl⟩
      · subst hc; have hne : r ≠ rR := fun heq ↦ by
          subst heq
          rw [show (⟨(r, 1), hu⟩ : ↥μ.cells) = cell r 1 huc from rfl, hred] at hcu; cases hcu
        refine ⟨⟨if rR = 0 then r - 1 else if r = 0 then 0 else r - 1, by split_ifs <;> omega⟩,
          ⟨?_, rfl⟩⟩; dsimp only [rowIdx]; split_ifs <;> omega
  have hTB : colTerminalCell μ col .blue 1 =
      some (cell ((μ.colLen 1 - 1) / 2 + 1) 1 (by omega)) := by
    have hneB : colorColCells μ (colorFiber μ col .blue) 1 ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp [hB_list] at this; omega
    rw [colTerminalCell_unslashed hrow₀ col .blue hneB]
    simp only [hB_list, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
    exact congrArg some (Subtype.ext (Prod.ext (by
      have : 1 ≤ (μ.colLen 1 - 1) / 2 := by omega
      dsimp only [rowIdx]; split_ifs <;> omega) rfl))
  have hpred : ∀ {r : ℕ} (hr2 : 2 ≤ r) (hr : r < μ.colLen 1), (predCell col (cell r 1 hr)).1.2 = 1 ∧
      predCell col (cell r 1 hr) = cell (rowIdx (spiralPredIndex (μ.colLen 1 - 1) (r - 1))) 1
        (hrow_lt _ (spiralPredIndex_lt (by omega : 0 < r - 1) (by omega))) := fun {r} hr2 hr ↦ by
    have hlenB : (colorColCells μ (colorFiber μ col .blue) 1).length = μ.colLen 1 - 1 := by
      simp [hB_list]
    have hidx : (colorColCells μ (colorFiber μ col .blue) 1)[r - 1]'(by omega) = cell r 1 hr := by
      simp only [hB_list, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      exact Subtype.ext (Prod.ext (by dsimp only [rowIdx]; split_ifs <;> omega) rfl)
    have hp := twoCol_pred_col1_pos hrow₀ col (c := .blue) (by omega : 0 < r - 1) (by omega)
    rw [hidx] at hp; refine ⟨hp.1, hp.2.trans ?_⟩
    simp only [hB_list, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
  refine ⟨hR_list, ?_, hB_list, hTB, hpred, fun {i₁ i₂} hi₁ hi₁₂ hi₂ ↦ ?_⟩
  · rw [colTerminalCell_unslashed hrow₀ col .red (by simp [hR_list])]; simp [hR_list]
  · refine colRev_pred_lt _ col (by rw [(hpred hi₁ (by omega)).1, (hpred (by omega) hi₂).1]) ?_
    rw [(hpred hi₁ (by omega)).2, (hpred (by omega) hi₂).2]
    exact hrow_mono (spiralPredIndex_anti (by omega : i₁ - 1 < i₂ - 1)
      (by omega : i₂ - 1 < μ.colLen 1 - 1))

/-! ### Terminal-box row ordering for `spiralColor` (used in Case 1b) -/

private theorem spiralColor_eq_self_iff : ∀ (N a b r : ℕ) (o : BoxColor), a + b ≤ N →
    (spiralColor (o.choose a b) (o.choose b a) o r = o ↔ spiralColor a b .blue r = .blue)
  | 0, a, b, _, o, hN => by
    have ha : a = 0 := by omega
    subst ha; rw [spiralColor_zero_outside (by cases o <;> simp),
      spiralColor_zero_outside (by simp)]; simp [BoxColor.opp_ne_self]
  | N + 1, a, b, r, o, hN => by
    by_cases ha0 : a = 0
    · subst ha0; rw [spiralColor_zero_outside (by cases o <;> simp),
        spiralColor_zero_outside (by simp)]; simp [BoxColor.opp_ne_self]
    · by_cases hb0 : b = 0
      · subst hb0; rw [spiralColor_zero_inside (by cases o <;> simp <;> omega)
          (by cases o <;> simp), spiralColor_zero_inside (by simp; omega) (by simp)]; simp
      · by_cases ha1 : a = 1
        · subst ha1; rw [spiralColor_one_outside (by cases o <;> simp)
            (by cases o <;> simp <;> omega), spiralColor_one_outside (by simp) (by simp; omega)]
          cases o <;> simp
        · cases o
          · simp only [BoxColor.choose_blue]
          · rw [BoxColor.choose_red, BoxColor.choose_red]
            conv_lhs => rw [spiralColor_step (by simp; omega) (by simp; omega)]
            conv_rhs => rw [spiralColor_step (by simp; omega) (by simp; omega)]
            rw [show b + a = a + b by omega]
            by_cases hr : r = 0 ∨ r + 1 = a + b
            · simp [hr]
            · rw [ite_f hr, ite_f hr, BoxColor.choose_red, BoxColor.choose_red,
                BoxColor.choose_blue, BoxColor.choose_blue, BoxColor.opp_red, BoxColor.opp_blue]
              have ih := spiralColor_eq_self_iff N b (a - 2) (r - 1) .red (by omega)
              simp only [BoxColor.choose_red] at ih
              have hsw : ∀ x : BoxColor, (x = .red ↔ x ≠ .blue) ∧ (x = .blue ↔ x ≠ .red) :=
                fun x ↦ by cases x <;> decide
              rw [(hsw _).1, (hsw _).2]; exact not_congr ih.symm

private def scList (a b : ℕ) (c : BoxColor) : List ℕ :=
  (List.range (a + b)).filter (fun r ↦ spiralColor a b .blue r = c)

private theorem scList_length (a b : ℕ) (c : BoxColor) :
    (scList a b c).length = c.choose a b := by
  rw [scList, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← count_spiralColor a b .blue c]; congr 1; ext r; simp

private theorem scList_step_two {a b : ℕ} (c : BoxColor) (ha : 3 ≤ a) (hb : 2 ≤ b) :
    scList a b c = (if c = .blue then [0] else [1]) ++ (scList (a - 2) (b - 2) c).map (· + 2) ++
      (if c = .blue then [a + b - 1] else [a + b - 2]) := by
  have hrange : List.range (a + b) =
      [0, 1] ++ (List.range (a + b - 4)).map (· + 2) ++ [a + b - 2, a + b - 1] := by
    rw [show a + b = (a + b - 2) + 1 + 1 by omega, List.range_succ, List.range_succ,
      show a + b - 2 = (a + b - 4) + 2 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.add_assoc, List.append_assoc]
  have hsp_mid : ∀ r, r < a + b - 4 →
      spiralColor a b .blue (r + 2) = spiralColor (a - 2) (b - 2) .blue r := fun r hr ↦ by
    rw [spiralColor_step (by simp; omega) (by simp; omega), ite_f (by omega),
      show r + 2 - 1 = r + 1 by omega, BoxColor.choose_blue, BoxColor.choose_blue,
      spiralColor_step (by simp; omega) (by simp; omega), ite_f (by omega),
      BoxColor.opp_blue, BoxColor.opp_red, BoxColor.choose_red, BoxColor.choose_red]; simp
  have hmap : ((List.range (a + b - 4)).map (· + 2)).filter
      (fun r ↦ spiralColor a b .blue r = c) = (scList (a - 2) (b - 2) c).map (· + 2) := by
    rw [List.filter_map, scList, show a - 2 + (b - 2) = a + b - 4 by omega]; congr 1
    exact List.filter_congr fun r hr ↦ by
      simp only [Function.comp_def, hsp_mid r (List.mem_range.mp hr)]
  have h1 := (spiralColor_one_of_two a b .blue (by omega) hb).trans BoxColor.opp_blue
  rw [scList, hrange, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
    List.filter_nil, List.filter_cons, List.filter_cons, List.filter_nil, hmap,
    spiralColor_top (by simp; omega) (by simp; omega), h1,
    spiralColor_second_from_bottom (by simp; omega) (by simp; omega),
    spiralColor_bottom (by simp; omega)]; cases c <;> simp

private theorem scList_blue_odd_le : ∀ (N a b : ℕ), a + b ≤ N → Odd a → 1 ≤ a → a ≤ b →
    (scList a b .blue)[(a - 1) / 2]? = some b
  | 0, _, _, _, _, h1, _ => by omega
  | N + 1, a, b, hN, hodd, h1, hle => by
    by_cases ha1 : a = 1
    · rw [ha1, scList, show 1 + b = b + 1 by omega, List.range_succ, List.filter_append,
        List.filter_singleton, spiralColor_one_outside (by simp) (by simp; omega),
        BoxColor.choose_blue, ite_t rfl, List.filter_eq_nil_iff.mpr fun r hr ↦ by
          rw [spiralColor_one_outside (by simp) (by simp; omega), BoxColor.choose_blue,
            ite_f (List.mem_range.mp hr).ne]; simp, List.nil_append]; rfl
    · obtain ⟨k, _⟩ := hodd
      have ih :=
        scList_blue_odd_le N (a - 2) (b - 2) (by omega) ⟨k - 1, by omega⟩ (by omega) (by omega)
      rw [scList_step_two .blue (by omega) (by omega), ite_t rfl, List.singleton_append,
        List.getElem?_append_left (by simp [scList_length]; omega),
        show (a - 1) / 2 = (a - 2 - 1) / 2 + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_map, ih]; simp; omega

private theorem scList_red_lt_of_odd_le : ∀ (N a b i : ℕ), a + b ≤ N → Odd a → 1 ≤ a → a ≤ b →
    i + (a - 1) / 2 < b → ∃ x < b, (scList a b .red)[i]? = some x
  | 0, _, _, _, _, _, h1, _, _ => by omega
  | N + 1, a, b, i, hN, hodd, h1, hle, hi => by
    by_cases ha1 : a = 1
    · have hs : scList a b .red = List.range b := by
        rw [ha1, scList, show 1 + b = b + 1 by omega, List.range_succ, List.filter_append,
          List.filter_singleton, spiralColor_one_outside (by simp) (by simp; omega),
          BoxColor.choose_blue, ite_t rfl, show decide (BoxColor.blue = .red) = false by decide]
        simp only [Bool.cond_false, List.append_nil]
        exact List.filter_eq_self.mpr fun r hr' ↦ by
          rw [spiralColor_one_outside (by simp) (by simp; omega), BoxColor.choose_blue,
            ite_f (List.mem_range.mp hr').ne, BoxColor.opp_blue]; decide
      rw [ha1] at hi; rw [hs, List.getElem?_range (by omega)]; exact ⟨i, by omega, rfl⟩
    · obtain ⟨k, _⟩ := hodd
      rw [scList_step_two .red (by omega) (by omega), ite_f (by decide), List.singleton_append]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact ⟨1, by omega, rfl⟩
      · obtain ⟨x, hx, hget⟩ := scList_red_lt_of_odd_le N (a - 2) (b - 2) (i - 1) (by omega)
          ⟨k - 1, by omega⟩ (by omega) (by omega) (by omega)
        rw [List.getElem?_append_left (by simp [scList_length]; omega),
          show i = (i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_map, hget]
        exact ⟨x + 2, by omega, rfl⟩

private theorem scList_red_even_lt : ∀ (N a b : ℕ), a + b ≤ N → Even b → 2 ≤ b → b < a →
    (scList a b .red)[(b - 1) / 2]? = some (b - 1)
  | 0, _, _, _, _, hb2, _ => by omega
  | N + 1, a, b, hN, hev, hb2, hlt => by
    rw [scList_step_two .red (by omega) hb2, ite_f (by decide), List.singleton_append]
    by_cases hb2eq : b = 2
    · rw [hb2eq]; rfl
    · obtain ⟨k, _⟩ := hev
      have ih :=
        scList_red_even_lt N (a - 2) (b - 2) (by omega) ⟨k - 1, by omega⟩ (by omega) (by omega)
      rw [List.getElem?_append_left (by simp [scList_length]; omega),
        show (b - 1) / 2 = (b - 2 - 1) / 2 + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_map, ih]; simp; omega

private theorem scList_blue_ge_of_even_lt : ∀ (N a b i : ℕ), a + b ≤ N → Even b → b < a →
    b / 2 ≤ i → i + b / 2 < a → ∃ x ≥ b, (scList a b .blue)[i]? = some x
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | N + 1, a, b, i, hN, hev, hlt, hi1, hi2 => by
    by_cases hb0 : b = 0
    · have hs : scList a b .blue = List.range a := by
        rw [scList, hb0, Nat.add_zero, List.filter_eq_self.mpr fun r _ ↦ by
          simpa using spiralColor_zero_inside (by simp; omega) (by simp) r]
      rw [hs, List.getElem?_range (by omega)]; exact ⟨i, by omega, rfl⟩
    · obtain ⟨k, _⟩ := hev
      obtain ⟨x, hx, hget⟩ := scList_blue_ge_of_even_lt N (a - 2) (b - 2) (i - 1) (by omega)
        ⟨k - 1, by omega⟩ (by omega) (by omega) (by omega)
      rw [scList_step_two .blue (by omega) (by omega), ite_t rfl, List.singleton_append,
        List.getElem?_append_left (by simp [scList_length]; omega),
        show i = (i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_map, hget]
      exact ⟨x + 2, by omega, rfl⟩

private theorem terminal_fst_spiral0 {μ : YoungDiagram} (col : ↥μ.cells → BoxColor)
    {nB nR : ℕ} (o c : BoxColor) (hsum : nB + nR = μ.colLen 0) (hc : 2 ≤ c.choose nB nR)
    (hcol0 : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB nR o r)
    (hsl : IsSlashedCol μ (colorFiber μ col c) 0) {u : ↥μ.cells}
    (hu : colTerminalCell μ col c 0 = some u) :
    (scList (o.choose nB nR) (o.choose nR nB) (if c = o then .blue else .red))[
      (c.choose nB nR - 1) / 2]? = some u.1.1 := by
  have hsum' : o.choose nB nR + o.choose nR nB = μ.colLen 0 := by
    rw [← hsum]; cases o <;> simp [Nat.add_comm]
  have hmap : (colorColCells μ (colorFiber μ col c) 0).map (·.1.1) =
      scList (o.choose nB nR) (o.choose nR nB) (if c = o then .blue else .red) := by
    rw [colorColCells_def, List.filter_map, List.map_map, scList, hsum',
      show List.range (μ.colLen 0) = (List.finRange (μ.colLen 0)).map Fin.val from
        List.ext_getElem (by simp) fun i _ _ ↦ by simp, List.filter_map]
    refine congrArg (List.map Fin.val) (List.filter_congr fun r _ ↦ ?_)
    have heq := spiralColor_eq_self_iff (o.choose nB nR + o.choose nR nB)
      (o.choose nB nR) (o.choose nR nB) r.val o le_rfl
    have hch : o.choose (o.choose nB nR) (o.choose nR nB) = nB ∧
        o.choose (o.choose nR nB) (o.choose nB nR) = nR := by cases o <;> simp
    rw [hch.1, hch.2] at heq
    simp only [Function.comp_def, decide_eq_decide, mem_colorFiber, hcol0 r.val r.isLt]
    split_ifs with hco
    · subst hco; exact heq
    · have hc_opp : c = o.opp := by cases c <;> cases o <;> simp_all
      subst hc_opp
      have hsw : ∀ x : BoxColor, (x = o.opp ↔ x ≠ o) ∧ (x = .red ↔ x ≠ .blue) := fun x ↦ by
        cases x <;> cases o <;> simp
      rw [(hsw _).1, (hsw _).2]; exact not_congr heq
  have hU : (colorUnslashedCells μ (colorFiber μ col c) 0).map (·.1.1) =
      (scList (o.choose nB nR) (o.choose nR nB) (if c = o then .blue else .red)).dropLast := by
    rw [colorUnslashedCells_def, ite_t hsl, List.map_dropLast, hmap]
  have hlenU : (colorUnslashedCells μ (colorFiber μ col c) 0).length = c.choose nB nR - 1 := by
    rw [← List.length_map (·.1.1), hU, List.length_dropLast, scList_length]
    cases c <;> cases o <;> simp
  have hlen_sc : (scList (o.choose nB nR) (o.choose nR nB)
      (if c = o then .blue else .red)).length = c.choose nB nR := by
    rw [scList_length]; cases c <;> cases o <;> simp
  rw [colTerminalCell_def, hlenU] at hu
  have htake : (scList (o.choose nB nR) (o.choose nR nB) (if c = o then .blue else .red))[
      (c.choose nB nR - 1) / 2]? =
      ((scList (o.choose nB nR) (o.choose nR nB) (if c = o then .blue else .red)).dropLast)[
        (c.choose nB nR - 1) / 2]? := by
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
  rw [htake, ← hU, List.getElem?_map, hu]; rfl

/-! ### Construction 4.12(1b): $\lambda'_2 = 2$ and not $(\alpha_1 = \alpha_2 \text{ odd})$ -/

private theorem twoColCase1b_valid {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hcol₁ : (YoungDiagram.ofPartition lam).colLen 1 = 2) (hne1a : ¬ (a₁ = a₂ ∧ Odd a₂)) :
    let o : BoxColor := if Even a₂ then .red else .blue
    TwoColValid lam a₂ fun u ↦
      if u.1.2 = 0 then spiralColor (a₁ - 1) (a₂ - 1) o u.1.1
      else if u.1.1 = 0 then o else o.opp := by
  set μ := YoungDiagram.ofPartition lam
  obtain ⟨hle, hsum, _, _, _, hcard_lam, hc0_4⟩ := twoCol_bounds hα hBox ha₂ hrow₀ hne33
  have hc0_4' : 4 ≤ μ.colLen 0 := hc0_4; have hcard_lam' : μ.colLen 0 + μ.colLen 1 = n := hcard_lam
  let o : BoxColor := if Even a₂ then .red else .blue
  let nB : ℕ := a₁ - 1; let nR : ℕ := a₂ - 1; have hsum0 : nB + nR = μ.colLen 0 := by omega
  let col : ↥μ.cells → BoxColor := fun u ↦
    if u.1.2 = 0 then spiralColor nB nR o u.1.1 else if u.1.1 = 0 then o else o.opp
  let Q := StandardYoungTableau.colSuperstandard μ
  have h0_eq : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB nR o r :=
    fun r hr ↦ by simp [col]
  have h1_eq : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) = if r = 0 then o else o.opp :=
    fun r hr ↦ by simp [col]
  have hRed : (colorFiber μ col .red).card = a₂ := by
    have hcnt1 : ((Finset.range (μ.colLen 1)).filter
        (fun r ↦ (if r = 0 then o else o.opp) = .red)).card = 1 := by
      rw [hcol₁, show Finset.range 2 = {0, 1} by ext k; simp; omega]
      by_cases hev : Even a₂ <;> [simp only [o, ite_t hev, BoxColor.opp_red];
        simp only [o, ite_f hev, BoxColor.opp_blue]] <;> decide
    rw [redCard_twoCol hrow₀ col _ _ h0_eq h1_eq (r₀ := a₂ - 1) (r₁ := 1)
      (by rw [← hsum0, count_spiralColor]; simp [nR]) hcnt1]; omega
  have h1_out : col (cell 0 1 (by omega)) = o := by simp [col]
  have h1_in : col (cell 1 1 (by omega)) = o.opp := by simp [col]
  have hne_o1 := twoCol_col1_ne_nil col (by omega) h1_out
  have hne_op1 := twoCol_col1_ne_nil col (by omega) h1_in
  have hneB1 : colorColCells μ (colorFiber μ col .blue) 1 ≠ [] := by
    by_cases hev : Even a₂ <;> [simpa [o, hev] using hne_op1; simpa [o, hev] using hne_o1]
  have hneR1 : colorColCells μ (colorFiber μ col .red) 1 ≠ [] := by
    by_cases hev : Even a₂ <;> [simpa [o, hev] using hne_o1; simpa [o, hev] using hne_op1]
  have hcol1_o := twoCol_cCol1_singleton col o (by omega) h1_out fun r hr hne ↦ by
    rw [hcol₁] at hr; rw [h1_eq r (by omega), ite_f hne]; exact BoxColor.opp_ne_self o
  have hcol1_op := twoCol_cCol1_singleton col o.opp (by omega) h1_in fun r hr hne ↦ by
    rw [hcol₁] at hr; rw [h1_eq r (by omega), ite_t (by omega)]
    exact (BoxColor.opp_ne_self o).symm
  have hTo : colTerminalCell μ col o 1 = some (cell 0 1 (by omega)) := by
    rw [colTerminalCell_unslashed hrow₀ col o hne_o1]; simp [hcol1_o]
  have hTop : colTerminalCell μ col o.opp 1 = some (cell 1 1 (by omega)) := by
    rw [colTerminalCell_unslashed hrow₀ col o.opp hne_op1]; simp [hcol1_op]
  obtain ⟨⟨hsl_o, hsl_op⟩, hfacts, hp_top0, hp_top1, hp_bot1, hp_bot2, _, hcol0_strict⟩ :=
    twoCol_spiral0_bundle hrow₀ col o hc0_4' hsum0 (by omega) (by omega) h0_eq hneB1 hneR1 hTo hTop
  obtain ⟨uo, huo⟩ := exists_terminal col o 0 (colorColCells_ne_nil_of_slashed hsl_o)
  obtain ⟨uop, huop⟩ := exists_terminal col o.opp 0 (colorColCells_ne_nil_of_slashed hsl_op)
  have huo_mem := colTerminalCell_mem_and_snd huo
  have huop_mem := colTerminalCell_mem_and_snd huop
  have hp_01 := twoCol_pred_top1 col (colorColCells_ne_nil_of_slashed hsl_o) hne_o1
    (u := cell 0 1 (by omega)) (by simp [hcol1_o]) huo
  have hp_11 := twoCol_pred_top1 col (colorColCells_ne_nil_of_slashed hsl_op) hne_op1
    (u := cell 1 1 (by omega)) (by simp [hcol1_op]) huop
  have hterm_lt : uop.1.1 < uo.1.1 := by
    by_cases hev : Even a₂
    · have ho_red : o = .red := ite_t hev; obtain ⟨k, hk⟩ := hev
      have h1 := terminal_fst_spiral0 col o o hsum0 (by simp [ho_red, nR]; omega) h0_eq hsl_o huo
      have h2 := terminal_fst_spiral0 col o o.opp hsum0 (by simp [ho_red, nB]; omega) h0_eq
        hsl_op huop
      simp only [ho_red, BoxColor.choose_red, BoxColor.choose_blue, ↓reduceIte, BoxColor.opp_red,
        show BoxColor.blue ≠ BoxColor.red by decide] at h1 h2
      rw [scList_blue_odd_le (nR + nB) nR nB le_rfl ⟨k - 1, by omega⟩ (by simp [nR]; omega)
        (by simp [nR, nB]; omega), Option.some.injEq] at h1
      obtain ⟨x, hx, h2'⟩ := scList_red_lt_of_odd_le (nR + nB) nR nB ((nB - 1) / 2) le_rfl
        ⟨k - 1, by omega⟩ (by simp [nR]; omega) (by simp [nR, nB]; omega) (by simp [nR, nB]; omega)
      rw [h2] at h2'; cases h2'; rw [← h1]; exact hx
    · have ho_blue : o = .blue := ite_f hev
      have hodd_a₂ : Odd a₂ := Nat.not_even_iff_odd.mp hev
      have hne_eq : a₂ < a₁ := hle.lt_of_ne fun heq ↦ hne1a ⟨heq.symm, hodd_a₂⟩
      obtain ⟨k, hk⟩ := hodd_a₂
      have h2 := terminal_fst_spiral0 col o o.opp hsum0 (by simp [ho_blue, nR]; omega) h0_eq
        hsl_op huop
      have h1 := terminal_fst_spiral0 col o o hsum0 (by simp [ho_blue, nB]; omega) h0_eq hsl_o huo
      simp only [ho_blue, BoxColor.choose_blue, BoxColor.choose_red, ↓reduceIte, BoxColor.opp_blue,
        show BoxColor.red ≠ BoxColor.blue by decide] at h1 h2
      rw [scList_red_even_lt (nB + nR) nB nR le_rfl ⟨k, by omega⟩ (by simp [nR]; omega)
        (by simp [nB, nR]; omega), Option.some.injEq] at h2
      obtain ⟨x, hx, h1'⟩ := scList_blue_ge_of_even_lt (nB + nR) nB nR ((nB - 1) / 2) le_rfl
        ⟨k, by omega⟩ (by simp [nB, nR]; omega) (by simp [nB, nR]; omega)
        (by simp [nB, nR]; omega)
      rw [h1] at h1'; cases h1'; rw [← h2]; omega
  have huo_lt : uo.1.1 < μ.colLen 0 - 1 := by
    simpa [(hfacts hsl_o hsl_op).1] using term0_lt_last col hsl_o huo
  have huop_lt : uop.1.1 < μ.colLen 0 - 2 := by
    simpa [(hfacts hsl_o hsl_op).2.1] using term0_lt_last col hsl_op huop
  refine ⟨hRed, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i < μ.colLen 1 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact colRev_pred_lt Q col (by rw [hp_top0, hp_01]; exact huo_mem.2.symm)
        (by rw [hp_top0, hp_01]; exact huo_lt)
    · exact colRev_pred_lt Q col (by rw [hp_top1, hp_11]; exact huop_mem.2.symm)
        (by rw [hp_top1, hp_11]; exact huop_lt)
  · have hi' : i + 1 < μ.colLen 0 := hi
    rcases (by omega : i < μ.colLen 0 - 2 ∨ i = μ.colLen 0 - 2) with hilt | rfl
    · exact hcol0_strict i hi hilt
    · rw [show cell (μ.colLen 0 - 2 + 1) 0 hi = cell (μ.colLen 0 - 1) 0 (by omega) from
        Subtype.ext (Prod.ext (by dsimp; omega) rfl)]
      exact colRev_pred_lt Q col (by rw [hp_bot2, hp_bot1]) (by rw [hp_bot2, hp_bot1]; dsimp; omega)
  · have hi' : i + 1 < μ.colLen 1 := hi; have hi0 : i = 0 := by omega
    subst hi0
    exact colRev_pred_lt Q col (by rw [hp_01, hp_11]; exact huo_mem.2.trans huop_mem.2.symm)
      (by rw [hp_01, hp_11]; exact hterm_lt)

/-! ### Construction 4.12(2a): $3 \le \lambda'_2 = \lambda'_1$ -/

private theorem twoCol2a_col0_red_lt_blue {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (o : BoxColor) {nB : ℕ} (hc0 : 4 ≤ μ.colLen 0)
    (hsum0 : nB + 2 = μ.colLen 0) (h5_of_blue : o = .blue → 5 ≤ μ.colLen 0)
    (h0_eq : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB 2 o r)
    (hneB1 : colorColCells μ (colorFiber μ col .blue) 1 ≠ [])
    (hneR1 : colorColCells μ (colorFiber μ col .red) 1 ≠ [])
    {uB0 uR0 : ↥μ.cells} (huB0 : colTerminalCell μ col .blue 0 = some uB0)
    (huR0 : colTerminalCell μ col .red 0 = some uR0) : uR0.1.1 < uB0.1.1 := by
  have hne_o1 : colorColCells μ (colorFiber μ col o) 1 ≠ [] := by cases o <;> assumption
  have hne_op1 : colorColCells μ (colorFiber μ col o.opp) 1 ≠ [] := by
    cases o <;> simp only [BoxColor.opp_blue, BoxColor.opp_red] <;> assumption
  obtain ⟨uO, huO⟩ := exists_terminal col o 1 hne_o1
  obtain ⟨uOp, huOp⟩ := exists_terminal col o.opp 1 hne_op1
  obtain ⟨⟨hsl_o, hsl_op⟩, hfacts, _⟩ :=
    twoCol_spiral0_bundle hrow₀ col o hc0 hsum0 (by omega) le_rfl h0_eq hneB1 hneR1 huO huOp
  have hsl_B : IsSlashedCol μ (colorFiber μ col .blue) 0 := by
    cases ho : o <;> [exact ho ▸ hsl_o; exact (show o.opp = .blue by simp [ho]) ▸ hsl_op]
  have hsl_R : IsSlashedCol μ (colorFiber μ col .red) 0 := by
    cases ho : o <;> [exact (show o.opp = .red by simp [ho]) ▸ hsl_op; exact ho ▸ hsl_o]
  have hcardR : (colorColCells μ (colorFiber μ col .red) 0).length = 2 := by
    rw [length_cCol_eq col 0 _ h0_eq .red, ← hsum0, count_spiralColor]; simp
  have hUR_len : (colorUnslashedCells μ (colorFiber μ col .red) 0).length = 1 := by
    rw [colorUnslashedCells_def, ite_t hsl_R, List.length_dropLast, hcardR]
  have huR_opt : (colorUnslashedCells μ (colorFiber μ col .red) 0)[0]? = some uR0 := by
    rw [colTerminalCell_def, hUR_len] at huR0; exact huR0
  cases ho : o
  · have h5 : 5 ≤ μ.colLen 0 := h5_of_blue ho
    have huR_eq : uR0 = cell 1 0 (by omega) := Option.some.inj (huR_opt.symm.trans (by
      rw [colorUnslashedCells_def, ite_t hsl_R, List.getElem?_eq_getElem (by
        rw [List.length_dropLast, hcardR]; omega), List.getElem_dropLast]
      exact congrArg some (by simpa [ho] using (hfacts hsl_o hsl_op).2.2.2)))
    have hUB_len : (colorUnslashedCells μ (colorFiber μ col .blue) 0).length = μ.colLen 0 - 3 := by
      rw [colorUnslashedCells_def, ite_t hsl_B, List.length_dropLast,
        length_cCol_eq col 0 _ h0_eq .blue, ← hsum0, count_spiralColor]; simp
    have hpw : (colorUnslashedCells μ (colorFiber μ col .blue) 0).Pairwise (·.1.1 < ·.1.1) := by
      rw [colorUnslashedCells_def, ite_t hsl_B]
      exact (pairwise_fst_lt_colorColCells μ _ 0).sublist (List.dropLast_sublist _)
    have h0_opt : (colorUnslashedCells μ (colorFiber μ col .blue) 0)[0]? =
        some (cell 0 0 (by omega)) := by
      rw [colorUnslashedCells_def, ite_t hsl_B, List.getElem?_eq_getElem (by
        rw [List.length_dropLast, length_cCol_eq col 0 _ h0_eq .blue, ← hsum0,
          count_spiralColor]; simp; omega), List.getElem_dropLast]
      exact congrArg some (by simpa [ho] using (hfacts hsl_o hsl_op).2.2.1)
    rw [List.getElem?_eq_getElem (by rw [hUB_len]; omega), Option.some.injEq] at h0_opt
    have h0_cell : ((colorUnslashedCells μ (colorFiber μ col .blue) 0)[0]'(by
        rw [hUB_len]; omega)).1.1 = 0 := by rw [h0_opt]
    have hsub : colorUnslashedCells μ (colorFiber μ col .blue) 0 ⊆
        colorColCells μ (colorFiber μ col .blue) 0 := by
      rw [colorUnslashedCells_def, ite_t hsl_B]; exact List.dropLast_subset _
    have h1_ne : ∀ h1 : 1 < (colorUnslashedCells μ (colorFiber μ col .blue) 0).length,
        ((colorUnslashedCells μ (colorFiber μ col .blue) 0)[1]'h1).1.1 ≠ 1 := fun h1 ↦ by
      have hne : col (cell 1 0 (by omega)) ≠ .blue := by
        rw [h0_eq, ho, spiralColor_one_of_two nB 2 .blue (by omega) le_rfl]
        exact BoxColor.opp_ne_self .blue
      exact cCol_fst_ne .blue 1 0 (by omega) hne (hsub (List.getElem_mem h1))
    have huB_eq := colTerminalCell_eq_some (colorColCells_ne_nil_of_slashed hsl_B)
    rw [huB0, Option.some.injEq] at huB_eq
    have hge2 := pairwise_fst_ge2_of_ne1 hpw ⟨by omega, h0_cell⟩ h1_ne (by omega : 1 ≤
      (colorUnslashedCells μ (colorFiber μ col .blue) 0).length / 2) (by omega)
    rw [← huB_eq] at hge2; rw [huR_eq]; dsimp only; omega
  · have huR_eq : uR0 = cell 0 0 (by omega) := Option.some.inj (huR_opt.symm.trans (by
      rw [colorUnslashedCells_def, ite_t hsl_R, List.getElem?_eq_getElem (by
        rw [List.length_dropLast, hcardR]; omega), List.getElem_dropLast]
      exact congrArg some (by simpa [ho] using (hfacts hsl_o hsl_op).2.2.1)))
    have hne0 := term_fst_ne .blue 0 0 (by omega)
      (by rw [h0_eq, ho, spiralColor_top (by simp) (by simp; omega)]; decide) huB0
    rw [huR_eq]; exact Nat.pos_of_ne_zero hne0

private theorem twoColCase2a_44 {μ : YoungDiagram} (hrow₀ : μ.rowLen 0 = 2)
    (col : ↥μ.cells → BoxColor) (hc1 : μ.colLen 1 = 4)
    (h1_eq : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) = upsideDownSpiralColor 2 2 .blue r) :
    spiralLowerTerminalColor μ col 1 = .blue := by
  have hc : ∀ r (hr : r < 4), upsideDownSpiralColor 2 2 .blue r =
      if r = 0 ∨ r = 3 then .blue else .red := fun r hr ↦ by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · exact upsideDownSpiralColor_top (by simp)
    · exact (upsideDownSpiralColor_second_from_top (nBlue := 2) (nRed := 2) (outside := .blue)
        (by simp only [BoxColor.choose_blue]; decide)
        (by simp only [BoxColor.choose_blue]; decide)).trans BoxColor.opp_blue
    · rw [upsideDownSpiralColor_apply, show 2 + 2 - 1 - 2 = 1 by rfl]
      exact (spiralColor_one_of_two 2 2 .blue le_rfl le_rfl).trans BoxColor.opp_blue
    · exact upsideDownSpiralColor_bottom (by simp) (by simp)
  have hmk : ∀ (c : BoxColor) (r₁ r₂ : ℕ) (h12 : r₁ < r₂) (hr₂ : r₂ < 4),
      (∀ r (hr : r < 4), col (cell r 1 (by omega)) = c ↔ r = r₁ ∨ r = r₂) →
      colorColCells μ (colorFiber μ col c) 1 = [cell r₁ 1 (by omega), cell r₂ 1 (by omega)] :=
    fun c r₁ r₂ h12 hr₂ hiff ↦ cCol_eq col c 1 (by simp [h12]) fun ⟨⟨r, k⟩, hu⟩ ↦ by
      have huc := YoungDiagram.mem_iff_lt_colLen.mp hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, Prod.ext_iff]
      refine ⟨?_, fun ⟨hcu, hk⟩ ↦ ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨(hiff _ (by omega)).mpr (by omega), rfl⟩
      · subst hk; rw [hc1] at huc
        rcases (hiff r (by omega)).mp hcu with rfl | rfl <;>
          [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  have hB := hmk .blue 0 3 (by decide) (by decide) fun r hr ↦ by
    rw [h1_eq, hc r hr]; split_ifs with h <;> simp [h]
  have hR := hmk .red 1 2 (by decide) (by decide) fun r hr ↦ by
    rw [h1_eq, hc r hr]; split_ifs <;> simp <;> omega
  have hTB : colTerminalCell μ col .blue 1 = some (cell 3 1 (by omega)) := by
    rw [colTerminalCell_unslashed hrow₀ col .blue (by simp [hB])]; simp [hB]
  have hTR : colTerminalCell μ col .red 1 = some (cell 2 1 (by omega)) := by
    rw [colTerminalCell_unslashed hrow₀ col .red (by simp [hR])]; simp [hR]
  simp [spiralLowerTerminalColor_def, hTB, hTR]

private theorem twoColCase2a_valid {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 1 = 4))
    (hcol₁ : 3 ≤ (YoungDiagram.ofPartition lam).colLen 1)
    (heq_col : (YoungDiagram.ofPartition lam).colLen 0 = (YoungDiagram.ofPartition lam).colLen 1) :
    let μ := YoungDiagram.ofPartition lam; let nR₁ : ℕ := a₂ - 2; let nB₁ : ℕ := μ.colLen 1 - nR₁
    let col1Aux : ↥μ.cells → BoxColor := fun u ↦
      if u.1.2 = 1 then upsideDownSpiralColor nB₁ nR₁ .blue u.1.1 else .blue
    let o : BoxColor := (spiralLowerTerminalColor μ col1Aux 1).opp
    TwoColValid lam a₂ fun u ↦
      if u.1.2 = 0 then spiralColor (μ.colLen 0 - 2) 2 o u.1.1
      else upsideDownSpiralColor nB₁ nR₁ .blue u.1.1 := by
  set μ := YoungDiagram.ofPartition lam
  obtain ⟨hle, hsum, _, _, _, hcard_lam, hc0_4⟩ := twoCol_bounds hα hBox ha₂ hrow₀ hne33
  have hc0_4' : 4 ≤ μ.colLen 0 := hc0_4; have heq_col' : μ.colLen 0 = μ.colLen 1 := heq_col
  have hcard_lam' : μ.colLen 0 + μ.colLen 1 = n := hcard_lam
  have ha₂_le : a₂ ≤ μ.colLen 1 := by omega
  let nR₁ : ℕ := a₂ - 2; let nB₁ : ℕ := μ.colLen 1 - nR₁; let nB₀ : ℕ := μ.colLen 0 - 2
  have hsum1 : nB₁ + nR₁ = μ.colLen 1 := by omega
  have hsum0 : nB₀ + 2 = μ.colLen 0 := by omega
  let col1Aux : ↥μ.cells → BoxColor := fun u ↦
    if u.1.2 = 1 then upsideDownSpiralColor nB₁ nR₁ .blue u.1.1 else .blue
  let o : BoxColor := (spiralLowerTerminalColor μ col1Aux 1).opp
  let col : ↥μ.cells → BoxColor := fun u ↦
    if u.1.2 = 0 then spiralColor (μ.colLen 0 - 2) 2 o u.1.1
    else upsideDownSpiralColor nB₁ nR₁ .blue u.1.1
  let Q := StandardYoungTableau.colSuperstandard μ
  have h0_eq : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB₀ 2 o r :=
    fun r hr ↦ by simp [col, nB₀]
  have h1_eq : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) =
      upsideDownSpiralColor nB₁ nR₁ .blue r := fun r hr ↦ by simp [col]
  have hRed : (colorFiber μ col .red).card = a₂ := by
    rw [redCard_twoCol hrow₀ col _ _ h0_eq h1_eq (r₀ := 2) (r₁ := a₂ - 2)
      (by rw [← hsum0, count_spiralColor]; simp)
      (by rw [← hsum1, count_upsideDownSpiralColor]; simp [nR₁])]; omega
  have h01_blue : col (cell 0 1 (by omega)) = .blue := by
    rw [h1_eq]; exact upsideDownSpiralColor_top (by simp only [BoxColor.choose_blue]; omega)
  have h11_red : col (cell 1 1 (by omega)) = .red := by
    rw [h1_eq]
    exact (upsideDownSpiralColor_second_from_top (nBlue := nB₁) (nRed := nR₁) (outside := .blue)
      (by simp only [BoxColor.choose_blue]; omega)
      (by simp only [BoxColor.choose_blue]; omega)).trans BoxColor.opp_blue
  have hbot1_blue : col (cell (μ.colLen 1 - 1) 1 (by omega)) = .blue := by
    rw [h1_eq, ← hsum1]
    exact upsideDownSpiralColor_bottom (nBlue := nB₁) (nRed := nR₁) (outside := .blue)
      (by simp only [BoxColor.choose_blue]; omega) (by simp only [BoxColor.choose_blue]; omega)
  have hneB1 := twoCol_col1_ne_nil col (by omega) h01_blue
  have hneR1 := twoCol_col1_ne_nil col (by omega) h11_red
  have hlo_eq : spiralLowerTerminalColor μ col 1 = spiralLowerTerminalColor μ col1Aux 1 :=
    spiralLT_congr col col1Aux 1 (fun r hr ↦ by simp [col, col1Aux])
      fun c ↦ ⟨fun h ↦ absurd h (not_slashed1 hrow₀ col c),
        fun h ↦ absurd h (not_slashed1 hrow₀ col1Aux c)⟩
  obtain ⟨uB1, huB1⟩ := exists_terminal col .blue 1 hneB1
  obtain ⟨uR1, huR1⟩ := exists_terminal col .red 1 hneR1
  obtain ⟨uLo1, huLo1⟩ := exists_terminal col (spiralLowerTerminalColor μ col 1) 1
    (by cases spiralLowerTerminalColor μ col 1 <;> assumption)
  obtain ⟨uHi1, huHi1⟩ := exists_terminal col (spiralLowerTerminalColor μ col 1).opp 1
    (by cases (spiralLowerTerminalColor μ col 1).opp <;> assumption)
  have huLo1_eq : colTerminalCell μ col o.opp 1 = some uLo1 := by
    simpa [o, BoxColor.opp_opp, hlo_eq] using huLo1
  have huHi1_eq : colTerminalCell μ col o 1 = some uHi1 := by simpa [o, hlo_eq] using huHi1
  obtain ⟨⟨hsl_o, hsl_op⟩, hfacts, hp_top0, hp_top1, hp_bot1, hp_bot2, hpred0_lt, hcol0_strict⟩ :=
    twoCol_spiral0_bundle hrow₀ col o hc0_4' hsum0 (by omega) le_rfl h0_eq hneB1 hneR1
      huHi1_eq huLo1_eq
  have hneB0 : colorColCells μ (colorFiber μ col .blue) 0 ≠ [] := by
    cases ho : o <;> [exact ho ▸ colorColCells_ne_nil_of_slashed hsl_o;
      exact (show o.opp = .blue by simp [ho]) ▸ colorColCells_ne_nil_of_slashed hsl_op]
  have hneR0 : colorColCells μ (colorFiber μ col .red) 0 ≠ [] := by
    cases ho : o <;> [exact (show o.opp = .red by simp [ho]) ▸ colorColCells_ne_nil_of_slashed
      hsl_op; exact ho ▸ colorColCells_ne_nil_of_slashed hsl_o]
  obtain ⟨uB0, huB0⟩ := exists_terminal col .blue 0 hneB0
  obtain ⟨uR0, huR0⟩ := exists_terminal col .red 0 hneR0
  have hc0_B1 : (colorColCells μ (colorFiber μ col .blue) 1)[0]'(List.length_pos_iff.mpr hneB1) =
      cell 0 1 (by omega) :=
    getElem_zero_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr h01_blue, rfl⟩)
      (fun _ _ ↦ Nat.zero_le _) hneB1
  have hc0_R1 : (colorColCells μ (colorFiber μ col .red) 1)[0]'(List.length_pos_iff.mpr hneR1) =
      cell 1 1 (by omega) :=
    getElem_zero_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr h11_red, rfl⟩)
      (fun v hv ↦ cCol_ge_one .red 1 (by omega) (by rw [h01_blue]; decide) hv) hneR1
  have hp_01 := twoCol_pred_top1 col hneB0 hneB1 hc0_B1.symm huB0
  have hp_11 := twoCol_pred_top1 col hneR0 hneR1 hc0_R1.symm huR0
  have huB0_mem := colTerminalCell_mem_and_snd huB0
  have huR0_mem := colTerminalCell_mem_and_snd huR0
  have hlenB1 : (colorColCells μ (colorFiber μ col .blue) 1).length = nB₁ := by
    rw [length_cCol_eq col 1 _ h1_eq .blue, ← hsum1, count_upsideDownSpiralColor]; simp [nB₁]
  have hlenR1 : (colorColCells μ (colorFiber μ col .red) 1).length = nR₁ := by
    rw [length_cCol_eq col 1 _ h1_eq .red, ← hsum1, count_upsideDownSpiralColor]; simp [nR₁]
  have huB0_lt : uB0.1.1 < μ.colLen 0 - 1 := by
    cases ho : o
    · have ht := term0_lt_last col (ho ▸ hsl_o) huB0
      have hlast : ((colorColCells μ (colorFiber μ col .blue) 0).getLast
          (colorColCells_ne_nil_of_slashed (ho ▸ hsl_o))).1.1 = μ.colLen 0 - 1 := by
        simpa [ho] using congrArg (·.1.1) (hfacts hsl_o hsl_op).1
      omega
    · have hlt := term_lt_colLen huB0
      have hne := term_fst_ne .blue (μ.colLen 0 - 1) 0 (by omega) (by
        rw [h0_eq, ← hsum0, ho, spiralColor_bottom (nBlue := nB₀) (nRed := 2) (outside := .red)
          (by simp)]; decide) huB0; omega
  have huR_lt_B : uR0.1.1 < uB0.1.1 := twoCol2a_col0_red_lt_blue hrow₀ col o hc0_4' hsum0
    (fun ho ↦ by
      by_contra hlt; have hc14 : μ.colLen 1 = 4 := by omega
      have ha : a₁ = 4 ∧ a₂ = 4 := by by_contra hne; exact hne53 ⟨by omega, by omega, hc14⟩
      have h1' : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) = upsideDownSpiralColor 2 2 .blue r :=
        fun r hr ↦ by rw [h1_eq r hr, show nB₁ = 2 by omega, show nR₁ = 2 by omega]
      have ho_red : o = .red := by simp [o, ← hlo_eq, twoColCase2a_44 hrow₀ col hc14 h1']
      rw [ho] at ho_red; cases ho_red) h0_eq hneB1 hneR1 huB0 huR0
  have hcol1_pred_snd : ∀ r (hr : 2 ≤ r) (hr' : r < μ.colLen 1),
      (predCell col (cell r 1 hr')).1.2 = 1 := fun r hr hr' ↦ by
    have hchk : ∀ c : BoxColor, (∀ h, ((colorColCells μ (colorFiber μ col c) 1)[0]'h).1.1 ≤ 1) →
        col (cell r 1 hr') = c → (predCell col (cell r 1 hr')).1.2 = 1 := fun c h0 hc ↦ by
      obtain ⟨k, hk, hget⟩ :=
        List.getElem_of_mem (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hc, rfl⟩)
      have hk0 : 0 < k := by
        by_contra h; have hkz : k = 0 := by omega
        subst hkz; have := h0 hk; have := congrArg (·.1.1) hget; dsimp only at *; omega
      rw [← hget]; exact (twoCol_pred_col1_pos hrow₀ col hk0 hk).1
    rcases hcol : col (cell r 1 hr') with _ | _
    · exact hchk .blue (fun h ↦ by rw [hc0_B1]; exact Nat.zero_le 1) hcol
    · exact hchk .red (fun h ↦ by rw [hc0_R1]) hcol
  have huB1_ge2 : 2 ≤ uB1.1.1 := by
    have hpw := pairwise_fst_lt_colorColCells μ (colorFiber μ col .blue) 1
    have h0_val : ((colorColCells μ (colorFiber μ col .blue) 1)[0]'(by omega)).1.1 = 0 := by
      rw [hc0_B1]
    have h1_ne : ∀ h1 : 1 < (colorColCells μ (colorFiber μ col .blue) 1).length,
        ((colorColCells μ (colorFiber μ col .blue) 1)[1]'h1).1.1 ≠ 1 := fun h1 ↦
      cCol_fst_ne .blue 1 1 (by omega) (by rw [h11_red]; decide) (List.getElem_mem h1)
    have huB_eq := colTerminalCell_unslashed hrow₀ col .blue hneB1
    rw [huB1, Option.some.injEq] at huB_eq
    rw [huB_eq]
    exact pairwise_fst_ge2_of_ne1 hpw ⟨by omega, h0_val⟩ h1_ne
      (by omega : 1 ≤ (colorColCells μ (colorFiber μ col .blue) 1).length / 2) (by omega)
  have huHi1_ge1 : 1 ≤ uHi1.1.1 := by
    cases hc : (spiralLowerTerminalColor μ col 1).opp
    · rw [show uHi1 = uB1 from Option.some.inj (by rw [hc] at huHi1; exact huHi1.symm.trans huB1)]
      omega
    · have hne0 := term_fst_ne .red 0 1 (by omega) (by rw [h01_blue]; decide) huR1
      rw [show uHi1 = uR1 from Option.some.inj (by rw [hc] at huHi1; exact huHi1.symm.trans huR1)]
      exact Nat.pos_of_ne_zero hne0
  have huLo1_ge2 : 2 ≤ uLo1.1.1 := by
    cases hc : spiralLowerTerminalColor μ col 1
    · rw [show uLo1 = uB1 from Option.some.inj (by rw [hc] at huLo1; exact huLo1.symm.trans huB1)]
      exact huB1_ge2
    · have hlt := fst_hi_lt_lo Q col 1 huB1 huR1 huLo1 huHi1
      have huHi_B : uHi1 = uB1 := by
        have h1 : (spiralLowerTerminalColor μ col 1).opp = .blue := by simp [hc]
        rw [h1] at huHi1; exact Option.some.inj (huHi1.symm.trans huB1)
      rw [huHi_B] at hlt; omega
  have hp_bot1_col1 : predCell col (cell (μ.colLen 1 - 1) 1 (by omega)) = cell 0 1 (by omega) := by
    have hlast : (colorColCells μ (colorFiber μ col .blue) 1)[nB₁ - 1]'(by omega) =
        cell (μ.colLen 1 - 1) 1 (by omega) := by
      have heq := getLast_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hbot1_blue, rfl⟩)
        (fun v hv ↦ Nat.le_sub_one_of_lt (mem_cCol_lt hv)) hneB1
      rw [← heq, List.getLast_eq_getElem]; congr 1; rw [hlenB1]
    rw [← hlast, (twoCol_pred_col1_pos hrow₀ col (by omega) (by omega)).2]
    have hsp : spiralPredIndex (colorColCells μ (colorFiber μ col .blue) 1).length (nB₁ - 1) =
        0 := by rw [hlenB1, spiralPredIndex_apply]; split_ifs <;> omega
    simp only [hsp]; exact hc0_B1
  have hrow_penult :
      colReverse Q.toTableau (predCell col (cell (μ.colLen 0 - 2) 0 (by omega))) <
        colReverse Q.toTableau (predCell col (cell (μ.colLen 1 - 2) 1 (by omega))) := by
    rw [hp_bot2]
    by_cases hnR1 : nR₁ = 1
    · have h5 : 5 ≤ μ.colLen 1 := by by_contra hlt; exact hne53 ⟨by omega, by omega, by omega⟩
      have hblue_1 : ∀ r (hr : r < μ.colLen 1), r ≠ 1 → col (cell r 1 hr) = .blue :=
        fun r hr hne1 ↦ by
        by_contra hnot
        have hcr : col (cell r 1 hr) = .red := by cases h : col (cell r 1 hr) <;> simp_all
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by rw [hlenR1, hnR1])
        have h1 := mem_colorColCells.mpr ⟨mem_colorFiber.mpr h11_red, rfl⟩
        have h2 := mem_colorColCells.mpr ⟨mem_colorFiber.mpr hcr, rfl⟩
        rw [hx, List.mem_singleton] at h1 h2; exact hne1 (congrArg (·.1.1) (h2.trans h1.symm))
      obtain ⟨_, hTR, _, hTB, hpred1, _⟩ := twoCol_col1_oneRed hrow₀ col hcol₁ (by decide)
        h11_red hblue_1
      have hp1 := (hpred1 (by omega : 2 ≤ μ.colLen 1 - 2) (by omega)).2
      have hsp1 : spiralPredIndex (μ.colLen 1 - 1) (μ.colLen 1 - 2 - 1) = 1 := by
        rw [spiralPredIndex_apply]; split_ifs <;> omega
      have hp1' : predCell col (cell (μ.colLen 1 - 2) 1 (by omega)) = cell 2 1 (by omega) :=
        hp1.trans (Subtype.ext (Prod.ext (by dsimp only; rw [hsp1]; rfl) rfl))
      have hlo_blue : spiralLowerTerminalColor μ col 1 = .blue := by
        simp only [spiralLowerTerminalColor_def, hTR, hTB, Option.elim_some]
        split_ifs with hlt <;> [rfl; omega]
      have huLo_eq : uLo1 = cell ((μ.colLen 1 - 1) / 2 + 1) 1 (by omega) := by
        rw [hlo_blue, hTB] at huLo1; exact Option.some.inj huLo1.symm
      rw [hp1', huLo_eq]; exact pred_fst_lt Q rfl (by dsimp only; omega)
    · have hpen_red : col (cell (μ.colLen 1 - 2) 1 (by omega)) = .red := by
        rw [h1_eq, upsideDownSpiralColor_apply, show nB₁ + nR₁ - 1 - (μ.colLen 1 - 2) = 1 by omega]
        exact (spiralColor_one_of_two nB₁ nR₁ .blue (by omega) (by omega)).trans BoxColor.opp_blue
      have hlastR : (colorColCells μ (colorFiber μ col .red) 1)[nR₁ - 1]'(by omega) =
          cell (μ.colLen 1 - 2) 1 (by omega) := by
        have heq := getLast_cCol_eq (mem_colorColCells.mpr ⟨mem_colorFiber.mpr hpen_red, rfl⟩)
          (fun v hv ↦ cCol_le_sub_two .red 1 (by omega) (by rw [hbot1_blue]; decide) hv) hneR1
        rw [← heq, List.getLast_eq_getElem]; congr 1; rw [hlenR1]
      rw [← hlastR, (twoCol_pred_col1_pos hrow₀ col (by omega) (by omega)).2]
      have hsp : spiralPredIndex (colorColCells μ (colorFiber μ col .red) 1).length (nR₁ - 1) =
          0 := by rw [hlenR1, spiralPredIndex_apply]; split_ifs <;> omega
      simp only [hsp, hc0_R1]
      exact pred_fst_lt Q (colTerminalCell_mem_and_snd huLo1).2 (by dsimp only; omega)
  refine ⟨hRed, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i < μ.colLen 0 := (hi : i < μ.colLen 1).trans_le (heq_col ▸ le_rfl)
    rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i + 2 < μ.colLen 0) ∨
        i = μ.colLen 0 - 2 ∨ i = μ.colLen 0 - 1) with rfl | rfl | ⟨hi2, hi_lt⟩ | rfl | rfl
    · exact colRev_pred_lt Q col (by rw [hp_top0, hp_01]; exact huB0_mem.2.symm)
        (by rw [hp_top0, hp_01]; exact huB0_lt)
    · have huR0_lt := term_lt_colLen huR0
      exact colRev_pred_lt Q col (by rw [hp_top1, hp_11]; exact huR0_mem.2.symm)
        (by rw [hp_top1, hp_11]; dsimp only; omega)
    · exact colRev_pred_snd_lt col
        (by rw [hpred0_lt hi_lt, hcol1_pred_snd i hi2 hi]; exact Nat.zero_lt_one)
    · rw [colorPermutedTableau_apply, colorPermutedTableau_apply,
        show cell (μ.colLen 0 - 2) 1 hi = cell (μ.colLen 1 - 2) 1 (by omega) from
          Subtype.ext (Prod.ext (by dsimp; omega) rfl)]
      exact hrow_penult
    · have hce : cell (μ.colLen 0 - 1) 1 hi = cell (μ.colLen 1 - 1) 1 (by omega) :=
        Subtype.ext (Prod.ext (by dsimp; omega) rfl)
      exact colRev_pred_lt Q col
        (by rw [hce, hp_bot1, hp_bot1_col1]; exact (colTerminalCell_mem_and_snd huHi1).2)
        (by rw [hce, hp_bot1, hp_bot1_col1]; exact huHi1_ge1)
  · have hi' : i + 1 < μ.colLen 0 := hi
    rcases (by omega : i < μ.colLen 0 - 2 ∨ i = μ.colLen 0 - 2) with hilt | rfl
    · exact hcol0_strict i hi hilt
    · rw [show cell (μ.colLen 0 - 2 + 1) 0 hi = cell (μ.colLen 0 - 1) 0 (by omega) from
        Subtype.ext (Prod.ext (by dsimp; omega) rfl), colorPermutedTableau_apply,
        colorPermutedTableau_apply]
      change colReverse Q.toTableau (predCell col (cell (μ.colLen 0 - 2) 0 _)) <
        colReverse Q.toTableau (predCell col (cell (μ.colLen 0 - 1) 0 _))
      rw [hp_bot2, hp_bot1]
      exact colReverse_terminal_lt_of_spiralLowerTerminalColor Q col 1 huB1 huR1 huLo1 huHi1
  · have hi' : i + 1 < μ.colLen 1 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · exact colRev_pred_lt Q col (by rw [hp_01, hp_11]; exact huB0_mem.2.trans huR0_mem.2.symm)
        (by rw [hp_01, hp_11]; exact huR_lt_B)
    · exact colRev_pred_snd_lt col
        (by rw [hp_11, hcol1_pred_snd 2 le_rfl hi, huR0_mem.2]; exact Nat.zero_lt_one)
    · exact colorPermutedTableau_col_strict_upsideDownSpiral Q col 1 nB₁ nR₁ .blue hsum1
        (by omega) (by omega) (fun r hr ↦ h1_eq r hr) (twoCol_col_ge2_nil hrow₀ col .blue)
        (twoCol_col_ge2_nil hrow₀ col .red) hi2 (Nat.lt_succ_self i) hi

/-! ### Construction 4.12(2b): $3 \le \lambda'_2 < \lambda'_1$ -/

private theorem twoColCase2b_valid {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hcol₁ : 3 ≤ (YoungDiagram.ofPartition lam).colLen 1)
    (hlt_col : (YoungDiagram.ofPartition lam).colLen 1 < (YoungDiagram.ofPartition lam).colLen 0) :
    let μ := YoungDiagram.ofPartition lam; let nR₀ : ℕ := a₂ - 1; let nB₀ : ℕ := μ.colLen 0 - nR₀
    let col0Aux : ↥μ.cells → BoxColor := fun u ↦
      if u.1.2 = 0 then spiralColor nB₀ nR₀ .red u.1.1 else if u.1.1 = 0 then .red else .blue
    let lo : BoxColor := spiralLowerTerminalColor μ col0Aux 0
    TwoColValid lam a₂ fun u ↦
      if u.1.2 = 0 then spiralColor nB₀ nR₀ .red u.1.1
      else if u.1.1 = 0 then lo else if u.1.1 = 1 then lo.opp else .blue := by
  set μ := YoungDiagram.ofPartition lam
  obtain ⟨hle, hsum, _, _, _, hcard_lam, hc0_4⟩ := twoCol_bounds hα hBox ha₂ hrow₀ hne33
  have hc0_4' : 4 ≤ μ.colLen 0 := hc0_4; have hlt_col' : μ.colLen 1 < μ.colLen 0 := hlt_col
  have hcard_lam' : μ.colLen 0 + μ.colLen 1 = n := hcard_lam
  have ha₂_lt : a₂ < μ.colLen 0 := by omega
  let nR₀ : ℕ := a₂ - 1; let nB₀ : ℕ := μ.colLen 0 - nR₀
  have hsum0 : nB₀ + nR₀ = μ.colLen 0 := by omega
  let col0Aux : ↥μ.cells → BoxColor := fun u ↦
    if u.1.2 = 0 then spiralColor nB₀ nR₀ .red u.1.1 else if u.1.1 = 0 then .red else .blue
  let lo : BoxColor := spiralLowerTerminalColor μ col0Aux 0
  let col : ↥μ.cells → BoxColor := fun u ↦
    if u.1.2 = 0 then spiralColor nB₀ nR₀ .red u.1.1
    else if u.1.1 = 0 then lo else if u.1.1 = 1 then lo.opp else .blue
  let Q := StandardYoungTableau.colSuperstandard μ
  have h0_eq : ∀ r (hr : r < μ.colLen 0), col (cell r 0 hr) = spiralColor nB₀ nR₀ .red r :=
    fun r hr ↦ by simp [col]
  have h1_eq : ∀ r (hr : r < μ.colLen 1), col (cell r 1 hr) =
      if r = 0 then lo else if r = 1 then lo.opp else .blue := fun r hr ↦ by simp [col]
  let rRed : ℕ := if lo = .red then 0 else 1; let rBlue : ℕ := if lo = .blue then 0 else 1
  have hrRed_lt2 : rRed < 2 := by dsimp [rRed]; split_ifs <;> omega
  have hrBlue_lt2 : rBlue < 2 := by dsimp [rBlue]; split_ifs <;> omega
  have h1_red : col (cell rRed 1 (by omega)) = .red := by
    rw [h1_eq]; cases h : lo <;> simp [rRed, h]
  have h1_blue_all : ∀ r (hr : r < μ.colLen 1), r ≠ rRed → col (cell r 1 hr) = .blue := by
    intro r hr hne; rw [h1_eq]
    cases hlo : lo <;> simp only [rRed, hlo, BoxColor.opp_blue, BoxColor.opp_red] at hne ⊢
    · simp only [show (BoxColor.blue = .red) ↔ False by decide, ↓reduceIte] at hne
      split_ifs <;> rfl
    · simp only [↓reduceIte] at hne; split_ifs <;> first | rfl | omega
  have h1_blue : col (cell rBlue 1 (by omega)) = .blue :=
    h1_blue_all rBlue (by omega) (by dsimp [rRed, rBlue]; cases lo <;> simp)
  have hRed : (colorFiber μ col .red).card = a₂ := by
    have hc1 : ((Finset.range (μ.colLen 1)).filter
        (fun r ↦ (if r = 0 then lo else if r = 1 then lo.opp else .blue) = .red)).card = 1 := by
      rw [show (Finset.range (μ.colLen 1)).filter
          (fun r ↦ (if r = 0 then lo else if r = 1 then lo.opp else .blue) = .red) = {rRed} by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, rRed]
        cases lo <;> split_ifs <;> simp_all <;> omega, Finset.card_singleton]
    rw [redCard_twoCol hrow₀ col _ _ h0_eq h1_eq (r₀ := a₂ - 1) (r₁ := 1)
      (by rw [← hsum0, count_spiralColor]; simp [nR₀]) hc1]; omega
  have hneB1 := twoCol_col1_ne_nil col (by omega) h1_blue
  have hneR1 := twoCol_col1_ne_nil col (by omega) h1_red
  obtain ⟨_, hTR, _, hTB, hpred1, hcol1_ge2_strict⟩ :=
    twoCol_col1_oneRed hrow₀ col hcol₁ hrRed_lt2 h1_red h1_blue_all
  let uB1 : ↥μ.cells := cell ((μ.colLen 1 - 1) / 2 + 1) 1 (by omega)
  rw [← BoxColor.opp_red] at hTB
  obtain ⟨⟨hsl_R0, hsl_B0'⟩, hfacts, hp_top0, hp_top1, hp_bot1, hp_bot2, hpred0_lt, hcol0_strict⟩ :=
    twoCol_spiral0_bundle hrow₀ col .red hc0_4' hsum0 (by omega) (by omega) h0_eq hneB1 hneR1
      hTR hTB
  have hsl_B0 : IsSlashedCol μ (colorFiber μ col .blue) 0 := by simpa using hsl_B0'
  have hlo_eq : spiralLowerTerminalColor μ col 0 = lo := by
    refine spiralLT_congr col col0Aux 0 (fun r hr ↦ by simp [col, col0Aux]) fun c ↦ ?_
    have hneB1a :=
      twoCol_col1_ne_nil col0Aux (r := 1) (c := .blue) (by omega) (by simp [col0Aux])
    have hneR1a :=
      twoCol_col1_ne_nil col0Aux (r := 0) (c := .red) (by omega) (by simp [col0Aux])
    cases c
    · refine ⟨fun _ ↦ twoCol_slashed0 col0Aux (r₁ := 1) (r₂ := μ.colLen 0 - 2) (by omega)
        (by omega) ?_ ?_ hneB1a, fun _ ↦ hsl_B0⟩
      · simp only [col0Aux, ↓reduceIte]
        exact (spiralColor_one_of_two nB₀ nR₀ .red (by omega) (by omega)).trans BoxColor.opp_red
      · have hb := spiralColor_second_from_bottom (nBlue := nB₀) (nRed := nR₀) (outside := .red)
          (by simp; omega) (by simp; omega)
        rw [hsum0] at hb; simp only [col0Aux]; exact hb.trans BoxColor.opp_red
    · refine ⟨fun _ ↦ twoCol_slashed0 col0Aux (r₁ := 0) (r₂ := μ.colLen 0 - 1) (by omega)
        (by omega) ?_ ?_ hneR1a, fun _ ↦ hsl_R0⟩
      · simp only [col0Aux, ↓reduceIte]; exact spiralColor_top (by simp; omega) (by simp; omega)
      · have hb := spiralColor_bottom (nBlue := nB₀) (nRed := nR₀) (outside := .red)
          (by simp; omega)
        rw [hsum0] at hb; simp only [col0Aux]; exact hb
  have hneR0 := colorColCells_ne_nil_of_slashed hsl_R0
  have hneB0 := colorColCells_ne_nil_of_slashed hsl_B0
  obtain ⟨uR0, huR0⟩ := exists_terminal col .red 0 hneR0
  obtain ⟨uB0, huB0⟩ := exists_terminal col .blue 0 hneB0
  obtain ⟨uLo0, huLo0⟩ := exists_terminal col (spiralLowerTerminalColor μ col 0) 0
    (by cases spiralLowerTerminalColor μ col 0 <;> assumption)
  obtain ⟨uHi0, huHi0⟩ := exists_terminal col (spiralLowerTerminalColor μ col 0).opp 0
    (by cases (spiralLowerTerminalColor μ col 0).opp <;> assumption)
  have huLo0_eq : colTerminalCell μ col lo 0 = some uLo0 := by simpa [hlo_eq] using huLo0
  have huHi0_eq : colTerminalCell μ col lo.opp 0 = some uHi0 := by simpa [hlo_eq] using huHi0
  have h01_lo : col (cell 0 1 (by omega)) = lo := by simp [col]
  have h11_lop : col (cell 1 1 (by omega)) = lo.opp := by simp [col]
  have hne_lo1 : colorColCells μ (colorFiber μ col lo) 1 ≠ [] := by cases lo <;> assumption
  have hne_lop1 : colorColCells μ (colorFiber μ col lo.opp) 1 ≠ [] := by
    cases lo <;> simp only [BoxColor.opp_blue, BoxColor.opp_red] <;> assumption
  have hc0_lo1 : (colorColCells μ (colorFiber μ col lo) 1)[0]'(List.length_pos_iff.mpr hne_lo1) =
      cell 0 1 (by omega) :=
    getElem_zero_cCol_eq (j := 1) (mem_colorColCells.mpr ⟨mem_colorFiber.mpr h01_lo, rfl⟩)
      (fun _ _ ↦ Nat.zero_le _) hne_lo1
  have hc0_lop1 : (colorColCells μ (colorFiber μ col lo.opp) 1)[0]'
      (List.length_pos_iff.mpr hne_lop1) = cell 1 1 (by omega) :=
    getElem_zero_cCol_eq (j := 1) (mem_colorColCells.mpr ⟨mem_colorFiber.mpr h11_lop, rfl⟩)
      (fun v hv ↦ cCol_ge_one lo.opp 1 (by omega)
        (by rw [h01_lo]; exact (BoxColor.opp_ne_self lo).symm) hv) hne_lop1
  have hp_01 := twoCol_pred_top1 col (by cases lo <;> assumption) hne_lo1 hc0_lo1.symm huLo0_eq
  have hp_11 := twoCol_pred_top1 col
    (by cases lo <;> simp only [BoxColor.opp_blue, BoxColor.opp_red] <;> assumption)
    hne_lop1 hc0_lop1.symm huHi0_eq
  have huLo0_mem := colTerminalCell_mem_and_snd huLo0_eq
  have huHi0_mem := colTerminalCell_mem_and_snd huHi0_eq
  have huLo0_lt1 : uLo0.1.1 < μ.colLen 0 - 1 := by
    cases hlo : lo
    · have ht := term0_lt_last col hsl_B0 (by simpa [hlo] using huLo0_eq)
      have hlast : ((colorColCells μ (colorFiber μ col .blue) 0).getLast
          (colorColCells_ne_nil_of_slashed hsl_B0)).1.1 = μ.colLen 0 - 2 := by
        simpa [BoxColor.opp_red] using congrArg (·.1.1) (hfacts hsl_R0 hsl_B0').2.1
      omega
    · simpa [(hfacts hsl_R0 hsl_B0').1] using
        term0_lt_last col hsl_R0 (by simpa [hlo] using huLo0_eq)
  have huHi0_lt2 : uHi0.1.1 < μ.colLen 0 - 2 := by
    have hlt_row := fst_hi_lt_lo Q col 0 huB0 huR0 huLo0 huHi0; omega
  have hcol1_bot : predCell col (cell (μ.colLen 1 - 1) 1 (by omega)) =
      cell rBlue 1 (by omega) := by
    have hsp : spiralPredIndex (μ.colLen 1 - 1) (μ.colLen 1 - 1 - 1) = 0 := by
      rw [spiralPredIndex_apply]; split_ifs <;> omega
    refine (hpred1 (by omega : 2 ≤ μ.colLen 1 - 1) (by omega)).2.trans
      (Subtype.ext (Prod.ext ?_ rfl))
    dsimp only; rw [hsp]; rcases (match lo with | .blue => Or.inl rfl | .red => Or.inr rfl :
      lo = .blue ∨ lo = .red) with hlo | hlo <;> simp [rRed, rBlue, hlo]
  refine ⟨hRed, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i < μ.colLen 1 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i + 2 < μ.colLen 0) ∨ i = μ.colLen 0 - 2) with
      rfl | rfl | ⟨hi2, hi_lt⟩ | rfl
    · exact colRev_pred_lt Q col (by rw [hp_top0, hp_01]; exact huLo0_mem.2.symm)
        (by rw [hp_top0, hp_01]; exact huLo0_lt1)
    · exact colRev_pred_lt Q col (by rw [hp_top1, hp_11]; exact huHi0_mem.2.symm)
        (by rw [hp_top1, hp_11]; exact huHi0_lt2)
    · exact colRev_pred_snd_lt col
        (by rw [hpred0_lt hi_lt, (hpred1 hi2 hi).1]; exact Nat.zero_lt_one)
    · have hce : cell (μ.colLen 0 - 2) 1 hi = cell (μ.colLen 1 - 1) 1 (by omega) :=
        Subtype.ext (Prod.ext (by dsimp; omega) rfl)
      exact colRev_pred_lt Q col (by rw [hce, hp_bot2, hcol1_bot])
        (by rw [hce, hp_bot2, hcol1_bot]; dsimp only [uB1, rBlue]; split_ifs <;> omega)
  · have hi' : i + 1 < μ.colLen 0 := hi
    rcases (by omega : i < μ.colLen 0 - 2 ∨ i = μ.colLen 0 - 2) with hilt | rfl
    · exact hcol0_strict i hi hilt
    · have hce : cell (μ.colLen 0 - 2 + 1) 0 hi = cell (μ.colLen 0 - 1) 0 (by omega) :=
        Subtype.ext (Prod.ext (by dsimp; omega) rfl)
      exact colRev_pred_lt Q col (by rw [hce, hp_bot2, hp_bot1])
        (by rw [hce, hp_bot2, hp_bot1]; dsimp only [uB1, rRed]; split_ifs <;> omega)
  · have hi' : i + 1 < μ.colLen 1 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · rw [colorPermutedTableau_apply, colorPermutedTableau_apply]
      change colReverse Q.toTableau (predCell col (cell 0 1 _)) <
        colReverse Q.toTableau (predCell col (cell 1 1 _))
      rw [hp_01, hp_11]
      simpa [hlo_eq] using colReverse_terminal_lt_of_spiralLowerTerminalColor Q col 0 huB0 huR0
        huLo0 huHi0
    · exact colRev_pred_snd_lt col
        (by rw [hp_11, (hpred1 le_rfl hi).1, huHi0_mem.2]; exact Nat.zero_lt_one)
    · exact hcol1_ge2_strict hi2 (Nat.lt_succ_self i) hi

/-! ### Public Construction 4.12 and Lemma 4.13 API -/

/-- Explicit $\alpha$-coloring of $T_\lambda^\uparrow$ in Construction 4.12(1b)--(2b). -/
noncomputable def twoColColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 1 = 4))
    (hne1a : ¬ ((YoungDiagram.ofPartition lam).colLen 1 = 2 ∧ a₁ = a₂ ∧ Odd a₂)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) :=
  let h := twoCol_bounds hα hBox ha₂ hrow₀ hne33
  if hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 2 then
    twoColColoringOf hα hBox hrow₀ _
      (twoColCase1b_valid hα hBox ha₂ hrow₀ hne33 hcol1 fun h1 ↦ hne1a ⟨hcol1, h1⟩)
  else if heq : (YoungDiagram.ofPartition lam).colLen 0 =
      (YoungDiagram.ofPartition lam).colLen 1 then
    twoColColoringOf hα hBox hrow₀ _
      (twoColCase2a_valid hα hBox ha₂ hrow₀ hne33 hne53 (by have := h.2.2.2.1; omega) heq)
  else
    twoColColoringOf hα hBox hrow₀ _
      (twoColCase2b_valid hα hBox ha₂ hrow₀ hne33 (by have := h.2.2.2.1; omega)
        (by have := h.2.2.2.2.1; omega))

/-- Lemma 4.13, cases (1b)--(2b): Construction 4.12 produces an
$\alpha$-coloring of $T_\lambda^\uparrow$ when $\alpha_2 \ge 3$ and $\lambda$ has two columns,
excluding $(\alpha_2, \lambda'_1) = (3, 3)$, $(\alpha, \lambda) = ((5, 3), (2^4))$, and case (1a).
-/
theorem lemma_two_column_shapes {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 1 = 4))
    (hne1a : ¬ ((YoungDiagram.ofPartition lam).colLen 1 = 2 ∧ a₁ = a₂ ∧ Odd a₂)) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨twoColColoring hα hBox ha₂ hrow₀ hne33 hne53 hne1a⟩

/-- Every two-column shape $\lambda \in \mathcal{B}_\alpha$ covered by Construction 4.12(1b)--(2b)
belongs to $\mathcal{S}_\alpha$ (`attainableShapes α`). -/
theorem mem_attainableShapes_of_two_column_shapes {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 1 = 4))
    (hne1a : ¬ ((YoungDiagram.ofPartition lam).colLen 1 = 2 ∧ a₁ = a₂ ∧ Odd a₂)) :
    lam ∈ attainableShapes α :=
  (isAdmissible_colSuperstandard _).mem_attainableShapes_of_alphaColoring
    (lemma_two_column_shapes hα hBox ha₂ hrow₀ hne33 hne53 hne1a)

/-- Combined Lemma 4.13: every two-column shape
$\lambda \in \mathcal{B}_\alpha$ with $\alpha_2 \ge 3$, excluding $(\alpha_2, \lambda'_1) = (3, 3)$
and $(\alpha, \lambda) = ((5, 3), (2^4))$, belongs to $\mathcal{S}_\alpha$. -/
theorem mem_attainableShapes_of_two_columns {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hne33 : ¬ (a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 0 = 3))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧ (YoungDiagram.ofPartition lam).colLen 1 = 4)) :
    lam ∈ attainableShapes α := by
  by_cases h1a : (YoungDiagram.ofPartition lam).colLen 1 = 2 ∧ a₁ = a₂ ∧ Odd a₂
  · exact mem_attainableShapes_of_twoCol_case1a hα h1a.2.1 h1a.2.2 ha₂ hrow₀ h1a.1
  · exact mem_attainableShapes_of_two_column_shapes hα hBox ha₂ hrow₀ hne33 hne53 h1a

end Papers.arxiv_2412_18058
