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
# Small-Cycle $\alpha$-Colorings ($\alpha_2 = 1$)

Formalizes Construction 4.18 and Lemma 4.19 of `arXiv:2412.18058v1` under standard Lean axioms
inside `namespace Papers.arxiv_2412_18058`:

- Case $\alpha_2 = 1$ (`constr:1`, `lemma:1`): `alphaOneColoring`, `lemma_one`, and
  `mem_attainableShapes_of_alpha_one`, covering every
  $\lambda \in \mathcal{B}_\alpha \setminus \{(n/2, n/2)\}$.
  (Case $\alpha_2 = 2$ is formalized in `ColoringsAlphaTwo.lean`.)

## Source correspondence

Formalizes `main.tex:1520-1573` of `arXiv:2412.18058v1`:

- `\label{constr:1}` (`main.tex:1520-1551`): `alphaOneColoring`.
- `\label{lemma:1}` (`main.tex:1553-1573`): `lemma_one`, `mem_attainableShapes_of_alpha_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Private helpers for small red fibers and canonical blue blocks -/

private abbrev cell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩

private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private theorem row_strict_of_succ {μ : YoungDiagram} (t : YoungTableau μ)
    (h : ∀ ⦃i j : ℕ⦄ (hc : (i, j + 1) ∈ μ),
      t ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩ < t ⟨(i, j + 1), hc⟩) :
    ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ μ),
      t ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hc⟩ < t ⟨(i, j₂), hc⟩ := by
  intro i j₁ j₂ hj hc
  induction j₂ with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact (ih hj' (μ.up_left_mem le_rfl (Nat.le_succ j₂) hc)).trans (h hc)
    · exact h hc

private theorem col_strict_of_succ {μ : YoungDiagram} (t : YoungTableau μ)
    (h : ∀ ⦃i j : ℕ⦄ (hc : (i + 1, j) ∈ μ),
      t ⟨(i, j), μ.up_left_mem (Nat.le_succ i) le_rfl hc⟩ < t ⟨(i + 1, j), hc⟩) :
    ∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ μ),
      t ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hc⟩ < t ⟨(i₂, j), hc⟩ := by
  intro i₁ i₂ j hi hc
  induction i₂ with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ i₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact (ih hi' (μ.up_left_mem (Nat.le_succ i₂) le_rfl hc)).trans (h hc)
    · exact h hc

private theorem two_part_facts {n a₁ a₂ : ℕ} {α : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) :
    α.parts = ↑([a₁, a₂] : List ℕ) ∧ α.parts.card = 2 ∧ a₁ + a₂ = n ∧ a₂ ≤ a₁ := by
  have hparts : α.parts = ↑([a₁, a₂] : List ℕ) := by rw [← α.parts.sort_eq (· ≥ ·), hα]
  have hcard : α.parts.card = 2 := by simp [hparts]
  have hsum : a₁ + a₂ = n := by have := α.parts_sum; rw [hparts] at this; simpa using this
  have hle : a₂ ≤ a₁ := by
    have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw; simpa using hpw
  exact ⟨hparts, hcard, hsum, hle⟩

private theorem parts_eq_of_rowLens {n : ℕ} {lam : n.Partition} {l : List ℕ}
    (h : (YoungDiagram.ofPartition lam).rowLens = l) : lam.parts = (l : Multiset ℕ) := by
  rw [← lam.parts.sort_eq (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, h]

private theorem sum_colLen_eq_card (μ : YoungDiagram) :
    ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j = μ.card := by
  have h : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
    rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
  have hsum : ((List.range (μ.rowLen 0)).map μ.colLen).sum = μ.card := by
    rw [h, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]
  rw [← hsum]
  induction μ.rowLen 0 with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem colorCellCycle_inv_singleton {μ : YoungDiagram} (u : ↥μ.cells) :
    (colorCellCycle μ {u})⁻¹ u = u := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by simp : (colorTour μ {u}).length = 1)
  have hxu : u = x := by
    have hm : u ∈ colorTour μ {u} := mem_colorTour.mpr (Finset.mem_singleton_self u)
    rwa [hx, List.mem_singleton] at hm
  subst hxu; simp [colorCellCycle_def, hx]

private theorem colorCellCycle_inv_pair {μ : YoungDiagram} {u v : ↥μ.cells} (huv : u ≠ v) :
    (colorCellCycle μ {u, v})⁻¹ u = v ∧ (colorCellCycle μ {u, v})⁻¹ v = u := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (by simp [Finset.card_pair huv] :
    (colorTour μ {u, v}).length = 2)
  have hnd := nodup_colorTour μ {u, v}; rw [hab] at hnd
  have hab_ne : a ≠ b := by simpa using hnd
  have hmem_a : a ∈ ({u, v} : Finset ↥μ.cells) := mem_colorTour.mp (hab ▸ by simp)
  have hmem_b : b ∈ ({u, v} : Finset ↥μ.cells) := mem_colorTour.mp (hab ▸ by simp)
  have hperm : colorCellCycle μ {u, v} = Equiv.swap a b := by
    rw [colorCellCycle_def, hab, List.formPerm_cons_cons, List.formPerm_singleton, mul_one]
  rw [hperm, Equiv.Perm.inv_def, Equiv.symm_swap]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_b
  rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl <;>
    first | exact absurd rfl hab_ne | simp

private theorem colorColCells_eq_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    colorColCells μ S j = (List.finRange (μ.colLen j)).map fun r ↦ cell r.val j r.isLt := by
  rw [colorColCells_def, List.filter_eq_self]
  intro c hc; rw [List.mem_map] at hc; obtain ⟨r, _, rfl⟩ := hc; simpa using hfull r.val r.isLt

private theorem length_colorColCells_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    (colorColCells μ S j).length = μ.colLen j := by
  rw [colorColCells_eq_full hfull, List.length_map, List.length_finRange]

private theorem getElem_colorColCells_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j r : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hr : r < μ.colLen j) :
    (colorColCells μ S j)[r]'(by rw [length_colorColCells_full hfull]; exact hr) = cell r j hr := by
  simp [colorColCells_eq_full hfull]

private theorem getLast_colorColCells_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hne : colorColCells μ S j ≠ []) :
    (colorColCells μ S j).getLast hne = cell (μ.colLen j - 1) j (by omega) := by
  rw [List.getLast_eq_getElem]
  have hlen := length_colorColCells_full hfull
  simpa [hlen] using getElem_colorColCells_full hfull (by omega : μ.colLen j - 1 < μ.colLen j)

private theorem length_colorUnslashedCells_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    (colorUnslashedCells μ S j).length =
      if IsSlashedCol μ S j then μ.colLen j - 1 else μ.colLen j := by
  rw [colorUnslashedCells_def]; split_ifs
  · rw [List.length_dropLast, length_colorColCells_full hfull]
  · rw [length_colorColCells_full hfull]

private theorem getElem_colorUnslashedCells_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j r : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hr : r < (colorUnslashedCells μ S j).length) :
    (colorUnslashedCells μ S j)[r]'hr =
      cell r j (by have hlen :=
        length_colorUnslashedCells_full hfull; split_ifs at hlen <;> omega) := by
  have hlen := length_colorColCells_full hfull
  have h1 : (colorUnslashedCells μ S j)[r]'hr =
      (colorColCells μ S j)[r]'(by
        rw [colorUnslashedCells_def] at hr; split_ifs at hr
        · rw [List.length_dropLast] at hr; omega
        · exact hr) := by
    simp only [colorUnslashedCells_def]; split_ifs
    · exact List.getElem_dropLast _
    · rfl
  rw [h1]; exact getElem_colorColCells_full hfull _

private theorem colorColCells_ne_nil_of_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j) :
    colorColCells μ S j ≠ [] := fun h ↦ by
  have := congrArg List.length h; rw [length_colorColCells_full hfull,
    List.length_nil] at this; omega

private theorem pred_fst_lt_of_same_col {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {u v : ↥μ.cells} (hsnd : u.1.2 = v.1.2) (hfst : v.1.1 < u.1.1) :
    colReverse Q.toTableau u < colReverse Q.toTableau v := by
  rcases u with ⟨⟨_, _⟩, h₁⟩; rcases v with ⟨⟨_, _⟩, _⟩; subst hsnd; exact colReverse_col_anti Q
    hfst h₁

private theorem blue_pred_of_full_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < (colorUnslashedCells μ S j).length) :
    (colorCellCycle μ S)⁻¹ (cell i j (by
        have hlen := length_colorUnslashedCells_full hfull; split_ifs at hlen <;> omega)) =
      cell (spiralPredIndex (colorUnslashedCells μ S j).length i) j (by
        have hlt := spiralPredIndex_lt hi0 hi
        have hlen := length_colorUnslashedCells_full hfull; split_ifs at hlen <;> omega) := by
  have h1 := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hi0 hi
  rw [getElem_colorUnslashedCells_full hfull hi,
    getElem_colorUnslashedCells_full hfull (spiralPredIndex_lt hi0 hi)] at h1
  exact h1

private theorem blue_pred_col_ge_of_full_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < μ.colLen j) :
    j ≤ ((colorCellCycle μ S)⁻¹ (cell i j hi)).1.2 := by
  by_cases hsl : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
  · rcases hsl with ⟨hsl, rfl⟩
    have hlt := snd_lt_colorCellCycle_inv_slashed hsl
    rw [getLast_colorColCells_full hfull (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt
    exact hlt.le
  · have hiU : i < (colorUnslashedCells μ S j).length := by
      rw [length_colorUnslashedCells_full hfull]
      by_cases hs : IsSlashedCol μ S j
      · rw [ite_t hs]; have : i ≠ μ.colLen j - 1 := fun h ↦ hsl ⟨hs, h⟩; omega
      · rw [ite_f hs]; exact hi
    rw [blue_pred_of_full_pos hfull hi0 hiU]

private theorem blue_pred_top_snd_lt_of_prev {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfull : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hprev : ∃ k < j, colorColCells μ S k ≠ []) :
    ((colorCellCycle μ S)⁻¹ (cell 0 j hpos)).1.2 < j := by
  classical
  let prevSet := (Finset.range j).filter (colorColCells μ S · ≠ [])
  obtain ⟨k, hkj, hnek⟩ := hprev
  have hkmem : k ∈ prevSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, hnek⟩
  let j₁ := prevSet.max' ⟨k, hkmem⟩
  have hj₁mem := Finset.max'_mem prevSet ⟨k, hkmem⟩
  have hj₁lt : j₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp hj₁mem).1
  have hemp : ∀ m, j₁ < m → m < j → colorColCells μ S m = [] := fun m hm₁ hm₂ ↦ by
    by_contra hnem
    have hle := Finset.le_max' prevSet m
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₂, hnem⟩); omega
  have hinv := colorCellCycle_inv_top_of_prev hj₁lt (Finset.mem_filter.mp hj₁mem).2
    (colorColCells_ne_nil_of_full hfull hpos) hemp
  rw [getElem_colorColCells_full hfull hpos] at hinv
  rw [hinv, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]; exact hj₁lt

private theorem blue_last_slashed_lt_next_col {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {j : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hsl_j : IsSlashedCol μ S j) (hcol_eq : μ.colLen (j + 1) = μ.colLen j)
    (hfj1 : ∀ r (hr : r < μ.colLen (j + 1)), cell r (j + 1) hr ∈ S)
    (hipos : 0 < μ.colLen j - 1) (hi1 : μ.colLen j - 1 < μ.colLen (j + 1))
    {c₀ : ↥μ.cells} (hc₀S : c₀ ∈ S)
    (hc₀ : c₀ = (colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl_j)) :
    colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ c₀) <
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell (μ.colLen j - 1) (j + 1) hi1)) := by
  have hm₁ : (colorCellCycle μ S)⁻¹ c₀ ∈ S := colorCellCycle_inv_mem_iff.mpr hc₀S
  have hm₂ : (colorCellCycle μ S)⁻¹ (cell (μ.colLen j - 1) (j + 1) hi1) ∈ S :=
    colorCellCycle_inv_mem_iff.mpr (hfj1 _ _)
  have hne_j1 := colorColCells_ne_nil_of_full hfj1 (by omega)
  by_cases hsl_j1 : IsSlashedCol μ S (j + 1)
  · have hinv_j := (colorCellCycle_inv_slashed hsl_j).1 (Nat.lt_succ_self j) hsl_j1
      (fun _ hk₁ hk₂ ↦ by omega)
    rw [getLast_colorColCells_full hfj1 (by omega) hne_j1] at hinv_j
    have hlt_j1 := snd_lt_colorCellCycle_inv_slashed hsl_j1
    rw [getLast_colorColCells_full hfj1 (by omega) hne_j1] at hlt_j1
    have hcell_j1 : cell (μ.colLen j - 1) (j + 1) hi1 =
        cell (μ.colLen (j + 1) - 1) (j + 1) (by omega) :=
      Subtype.ext (Prod.ext (show μ.colLen j - 1 = μ.colLen (j + 1) - 1 by omega) rfl)
    refine hQ _ hm₁ _ hm₂ ?_
    rw [hc₀, hinv_j, hcell_j1]; exact hlt_j1
  · have hnoR : ∀ k > j + 1, colorColCells μ S k = [] := fun k hk ↦ by
      by_contra hne
      exact hsl_j1 (isSlashedCol_iff.mpr
        ⟨by rw [length_colorColCells_full hfj1]; omega, k, hk, hne⟩)
    have hnoSl : ∀ k > j, ¬ IsSlashedCol μ S k := fun k hk hsk ↦ by
      rcases (by omega : k = j + 1 ∨ j + 1 < k) with rfl | hgt
      · exact hsl_j1 hsk
      · exact colorColCells_ne_nil_of_slashed hsk (hnoR k hgt)
    have hinv_j := (colorCellCycle_inv_slashed hsl_j).2 hne_j1 hnoR hnoSl
    rw [getElem_colorUnslashedCells_full hfj1] at hinv_j
    have hlenU1 : (colorUnslashedCells μ S (j + 1)).length = μ.colLen (j + 1) := by
      rw [length_colorUnslashedCells_full hfj1, ite_f hsl_j1]
    have hp1 := blue_pred_of_full_pos hfj1 hipos (by rw [hlenU1]; exact hi1)
    have hsp0 : spiralPredIndex (colorUnslashedCells μ S (j + 1)).length (μ.colLen j - 1) = 0 := by
      rw [hlenU1, spiralPredIndex_apply]; split_ifs <;> omega
    refine pred_fst_lt_of_same_col Q (by rw [hc₀, hinv_j, hp1]) ?_
    rw [hc₀, hinv_j, hp1]; dsimp only; rw [hsp0, hlenU1]; omega

private theorem blueBlock_col_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL jR j : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hfull : ∀ k, jL ≤ k → k ≤ jR → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hleft : (∃ k < jL, colorColCells μ S k ≠ []) ∨
      ((∀ k < jL, colorColCells μ S k = []) ∧ (IsSlashedCol μ S jL ∨ μ.colLen jL ≤ 2)))
    (hjL : jL ≤ j) (hjR : j ≤ jR) {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen j) :
    colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₁ j (hi₁₂.trans hi₂))) <
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₂ j hi₂)) := by
  have hfj := hfull j hjL hjR
  have hm₁ : (colorCellCycle μ S)⁻¹ (cell i₁ j (hi₁₂.trans hi₂)) ∈ S :=
    colorCellCycle_inv_mem_iff.mpr (hfj _ _)
  have hm₂ : (colorCellCycle μ S)⁻¹ (cell i₂ j hi₂) ∈ S :=
    colorCellCycle_inv_mem_iff.mpr (hfj _ _)
  rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁pos
  · by_cases hprev : ∃ k < j, colorColCells μ S k ≠ []
    · exact hQ _ hm₁ _ hm₂ ((blue_pred_top_snd_lt_of_prev hfj (by omega) hprev).trans_le
        (blue_pred_col_ge_of_full_pos hfj hi₁₂ hi₂))
    · have hjeq : j = jL := by
        by_contra hne
        exact hprev ⟨jL, by omega, colorColCells_ne_nil_of_full (hfull jL le_rfl (by omega))
          ((Nat.zero_lt_of_lt hi₂).trans_le (μ.colLen_anti jL j (by omega)))⟩
      subst j
      have hfirst : ∀ k < jL, colorColCells μ S k = [] := fun k hk ↦ by
        by_contra hne; exact hprev ⟨k, hk, hne⟩
      rcases hleft with hprev' | ⟨_, hsl_or⟩
      · exact absurd hprev' hprev
      · rcases hsl_or with hsl | hle2
        · have hneL := colorColCells_ne_nil_of_slashed hsl
          have htop := colorCellCycle_inv_top_first_of_slashed hsl hfirst fun k hk hs ↦
            colorColCells_ne_nil_of_slashed hs (hfirst k hk)
          rw [getElem_colorColCells_full hfj (by omega),
            getLast_colorColCells_full hfj (by omega) hneL] at htop
          by_cases hi2bot : i₂ = μ.colLen jL - 1
          · subst hi2bot
            have hlt := snd_lt_colorCellCycle_inv_slashed hsl
            rw [getLast_colorColCells_full hfj (by omega) hneL] at hlt
            exact hQ _ hm₁ _ hm₂ (by rw [htop]; exact hlt)
          · have hi2U : i₂ < (colorUnslashedCells μ S jL).length := by
              rw [length_colorUnslashedCells_full hfj, ite_t hsl]; omega
            have hp2 := blue_pred_of_full_pos hfj hi₁₂ hi2U
            have hlenU : (colorUnslashedCells μ S jL).length = μ.colLen jL - 1 := by
              rw [length_colorUnslashedCells_full hfj, ite_t hsl]
            refine pred_fst_lt_of_same_col Q (by rw [htop, hp2]) ?_
            rw [htop, hp2]
            change spiralPredIndex (colorUnslashedCells μ S jL).length i₂ < μ.colLen jL - 1
            rw [← hlenU]; exact spiralPredIndex_lt hi₁₂ hi2U
        · have hcol2 : μ.colLen jL = 2 := by omega
          have hi2eq : i₂ = 1 := by omega
          subst hi2eq
          by_cases hsl : IsSlashedCol μ S jL
          · have hneL := colorColCells_ne_nil_of_slashed hsl
            have htop := colorCellCycle_inv_top_first_of_slashed hsl hfirst fun k hk hs ↦
              colorColCells_ne_nil_of_slashed hs (hfirst k hk)
            rw [getElem_colorColCells_full hfj (by omega),
              getLast_colorColCells_full hfj (by omega) hneL] at htop
            have hlt := snd_lt_colorCellCycle_inv_slashed hsl
            rw [getLast_colorColCells_full hfj (by omega) hneL] at hlt
            exact hQ _ hm₁ _ hm₂ (by rw [htop]; simpa [hcol2] using hlt)
          · have hnoR : ∀ k > jL, colorColCells μ S k = [] := fun k hk ↦ by
              by_contra hne
              exact hsl (isSlashedCol_iff.mpr
                ⟨by rw [length_colorColCells_full hfj]; omega, k, hk, hne⟩)
            have hSeq : S = {cell 0 jL (by omega), cell 1 jL (by omega)} := by
              ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun hc ↦ ?_, ?_⟩
              · have hc_col : c ∈ colorColCells μ S c.1.2 := mem_colorColCells.mpr ⟨hc, rfl⟩
                have hcj : c.1.2 = jL := by
                  rcases lt_trichotomy c.1.2 jL with h | h | h
                  · rw [hfirst _ h] at hc_col; simp at hc_col
                  · exact h
                  · rw [hnoR _ h] at hc_col; simp at hc_col
                have hcr : c.1.1 < 2 := by
                  have hlt := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
                  rw [hcj, hcol2] at hlt; exact hlt
                rcases (by omega : c.1.1 = 0 ∨ c.1.1 = 1) with hr | hr
                · exact Or.inl (Subtype.ext (Prod.ext hr hcj))
                · exact Or.inr (Subtype.ext (Prod.ext hr hcj))
              · rintro (rfl | rfl)
                · exact hfj 0 (by omega)
                · exact hfj 1 (by omega)
            have hne01 : cell 0 jL (by rw [hcol2]; omega) ≠ cell 1 jL (by rw [hcol2]; omega) := by
              intro h; have := congrArg (fun c : ↥μ.cells ↦ c.1.1) h
              have : (0 : ℕ) = 1 := this; omega
            obtain ⟨hp0, hp1⟩ := colorCellCycle_inv_pair hne01
            rw [hSeq]
            exact pred_fst_lt_of_same_col Q (by rw [hp0, hp1]) (by rw [hp0, hp1]; omega)
  · by_cases hi2bot : IsSlashedCol μ S j ∧ i₂ = μ.colLen j - 1
    · rcases hi2bot with ⟨hsl, rfl⟩
      have hi1U : i₁ < (colorUnslashedCells μ S j).length := by
        rw [length_colorUnslashedCells_full hfj, ite_t hsl]; omega
      have hp1 := blue_pred_of_full_pos hfj hi₁pos hi1U
      have hlt := snd_lt_colorCellCycle_inv_slashed hsl
      rw [getLast_colorColCells_full hfj (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt
      exact hQ _ hm₁ _ hm₂ (by rw [hp1]; exact hlt)
    · have hi2U : i₂ < (colorUnslashedCells μ S j).length := by
        rw [length_colorUnslashedCells_full hfj]
        by_cases hs : IsSlashedCol μ S j
        · rw [ite_t hs]; have : i₂ ≠ μ.colLen j - 1 := fun heq ↦ hi2bot ⟨hs, heq⟩; omega
        · rw [ite_f hs]; exact hi₂
      have hp1 := blue_pred_of_full_pos hfj hi₁pos (hi₁₂.trans hi2U)
      have hp2 := blue_pred_of_full_pos hfj (hi₁pos.trans hi₁₂) hi2U
      exact pred_fst_lt_of_same_col Q (by rw [hp1, hp2])
        (by rw [hp1, hp2]; exact spiralPredIndex_anti hi₁₂ hi2U)

private theorem blueBlock_row_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL jR j i : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hfull : ∀ k, jL ≤ k → k ≤ jR → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hleft : (∃ k < jL, colorColCells μ S k ≠ []) ∨
      ((∀ k < jL, colorColCells μ S k = []) ∧ 2 ≤ μ.colLen jL))
    (hjL : jL ≤ j) (hjR : j + 1 ≤ jR) (hi : i < μ.colLen (j + 1)) :
    colReverse Q.toTableau
        ((colorCellCycle μ S)⁻¹ (cell i j (hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j)))))
      < colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i (j + 1) hi)) := by
  have hfj := hfull j hjL (by omega)
  have hfj1 := hfull (j + 1) (by omega) hjR
  have hij : i < μ.colLen j := hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j))
  have hm₁ : (colorCellCycle μ S)⁻¹ (cell i j hij) ∈ S := colorCellCycle_inv_mem_iff.mpr (hfj _ _)
  have hm₂ : (colorCellCycle μ S)⁻¹ (cell i (j + 1) hi) ∈ S :=
    colorCellCycle_inv_mem_iff.mpr (hfj1 _ _)
  have hne_j := colorColCells_ne_nil_of_full hfj (by omega)
  have hne_j1 := colorColCells_ne_nil_of_full hfj1 (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have htop1 := colorCellCycle_inv_top_of_prev (Nat.lt_succ_self j) hne_j hne_j1
      (fun _ hk₁ hk₂ ↦ by omega)
    rw [getElem_colorColCells_full hfj1 hi] at htop1
    by_cases hprev : ∃ k < j, colorColCells μ S k ≠ []
    · refine hQ _ hm₁ _ hm₂ ?_
      rw [htop1, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
      exact blue_pred_top_snd_lt_of_prev hfj hij hprev
    · have hjeq : j = jL := by
        by_contra hne
        exact hprev ⟨jL, by omega, colorColCells_ne_nil_of_full (hfull jL le_rfl (by omega))
          (hij.trans_le (μ.colLen_anti jL j (by omega)))⟩
      subst j
      rcases hleft with hprev' | ⟨hfirst, h2L⟩
      · exact absurd hprev' hprev
      · have hsl : IsSlashedCol μ S jL := isSlashedCol_iff.mpr
          ⟨by rw [length_colorColCells_full hfj]; exact h2L, jL + 1, Nat.lt_succ_self jL, hne_j1⟩
        have htop0 := colorCellCycle_inv_top_first_of_slashed hsl hfirst fun k hk hs ↦
          colorColCells_ne_nil_of_slashed hs (hfirst k hk)
        rw [getElem_colorColCells_full hfj hij, getLast_colorColCells_full hfj hij hne_j] at htop0
        rw [getElem_colorUnslashedCells_full hfj] at htop1
        have hidx_lt : (colorUnslashedCells μ S jL).length / 2 < μ.colLen jL - 1 := by
          rw [length_colorUnslashedCells_full hfj, ite_t hsl]; omega
        exact pred_fst_lt_of_same_col Q (by rw [htop0, htop1]) (by rw [htop0, htop1]; exact hidx_lt)
  · by_cases hbot : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
    · rcases hbot with ⟨hsl_j, rfl⟩
      have hcol_eq : μ.colLen (j + 1) = μ.colLen j := by
        have := μ.colLen_anti j (j + 1) (Nat.le_succ j); omega
      exact blue_last_slashed_lt_next_col Q hQ hsl_j hcol_eq hfj1 hipos hi (hfj _ _)
        (getLast_colorColCells_full hfj (by omega) hne_j).symm
    · have hiU : i < (colorUnslashedCells μ S j).length := by
        rw [length_colorUnslashedCells_full hfj]
        by_cases hs : IsSlashedCol μ S j
        · rw [ite_t hs]; have : i ≠ μ.colLen j - 1 := fun heq ↦ hbot ⟨hs, heq⟩; omega
        · rw [ite_f hs]; exact hij
      have hp0 := blue_pred_of_full_pos hfj hipos hiU
      have hge1 := blue_pred_col_ge_of_full_pos hfj1 hipos hi
      exact hQ _ hm₁ _ hm₂ (by rw [hp0]; dsimp only; omega)

/-! ### Construction 4.18 and Lemma 4.19 (`\label{constr:1}`, `\label{lemma:1}`: $\alpha_2 = 1$) -/

private theorem colZero_singleton_blue_map {μ : YoungDiagram} {r₀ : ℕ} (hr₀ : r₀ < μ.colLen 0) :
    (colorColCells μ ({cell r₀ 0 hr₀}ᶜ) 0).map (·.1.1) =
      (List.range (μ.colLen 0)).filter (· ≠ r₀) := by
  rw [colorColCells_def, List.filter_map, List.map_map,
    show List.range (μ.colLen 0) = (List.finRange (μ.colLen 0)).map Fin.val from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map]
  exact congrArg (List.map Fin.val) (List.filter_congr fun r _ ↦ by
    simp [Subtype.ext_iff, Prod.ext_iff])

private theorem range_filter_ne_eq {m r₀ : ℕ} (hr₀ : r₀ < m) :
    (List.range m).filter (· ≠ r₀) =
      List.range r₀ ++ (List.range (m - 1 - r₀)).map (· + (r₀ + 1)) := by
  have hsplit : List.range m =
      List.range r₀ ++ [r₀] ++ (List.range (m - 1 - r₀)).map (· + (r₀ + 1)) := by
    rw [show m = r₀ + 1 + (m - 1 - r₀) by omega, List.range_add, List.range_succ,
      List.append_assoc]
    simp [Nat.add_comm]
  rw [hsplit, List.filter_append, List.filter_append]
  have h1 : (List.range r₀).filter (· ≠ r₀) = List.range r₀ :=
    List.filter_eq_self.mpr fun x hx ↦ by simp [Nat.ne_of_lt (List.mem_range.mp hx)]
  have h2 : ([r₀] : List ℕ).filter (· ≠ r₀) = [] := by simp
  have h3 : ((List.range (m - 1 - r₀)).map (· + (r₀ + 1))).filter (· ≠ r₀) =
      (List.range (m - 1 - r₀)).map (· + (r₀ + 1)) :=
    List.filter_eq_self.mpr fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; simp only [decide_eq_true_eq]; omega
  rw [h1, h2, h3, List.append_nil]

private theorem getElem_range_filter_ne {m r₀ i : ℕ} (hr₀ : r₀ < m)
    (hi : i < ((List.range m).filter (· ≠ r₀)).length) :
    ((List.range m).filter (· ≠ r₀))[i]'hi = if i < r₀ then i else i + 1 := by
  have hopt : ((List.range m).filter (· ≠ r₀))[i]? =
      (List.range r₀ ++ (List.range (m - 1 - r₀)).map (· + (r₀ + 1)))[i]? :=
    congrArg (·[i]?) (range_filter_ne_eq hr₀)
  have hi2 : i < (List.range r₀ ++ (List.range (m - 1 - r₀)).map (· + (r₀ + 1))).length := by
    rw [← range_filter_ne_eq hr₀]; exact hi
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, Option.some.injEq] at hopt
  rw [hopt]; split_ifs with h
  · rw [List.getElem_append_left (by simp only [List.length_range]; exact h), List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
    simp only [List.length_range]; omega

private noncomputable def alphaOneColoring_h1 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 1) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  set μ := YoungDiagram.ofPartition lam
  obtain ⟨hparts, hcard, hsum, hle⟩ := two_part_facts hα
  have hrow0 : μ.rowLen 0 = n := by
    have hlens : μ.rowLens = [μ.rowLen 0] := by
      refine List.ext_getElem (by simp [hcol0]) fun i hi₁ _ ↦ ?_
      have hi0 : i = 0 := by simp [hcol0] at hi₁; omega
      subst hi0; simp
    have hsc := YoungDiagram.sum_rowLens_eq_card μ
    rw [hlens, List.sum_singleton, YoungDiagram.card_ofPartition] at hsc; exact hsc
  have hbd := (mem_boundingBox_iff.mp hBox).2
  have hn2 : n = 2 := by
    rw [boundingColBound_apply, hcard, hparts, ha₂] at hbd
    have hcnt : (↑([a₁, 1] : List ℕ) : Multiset ℕ).count 1 = if a₁ = 1 then 2 else 1 := by
      by_cases ha1 : a₁ = 1 <;> simp [Multiset.coe_count, ha1]
    rw [hcnt] at hbd
    change μ.rowLen 0 ≤ n - 2 + if a₁ = 1 then 2 else 1 at hbd
    split_ifs at hbd with ha1 <;> omega
  have h01 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  let u₀ : ↥μ.cells := ⟨(0, 1), h01⟩
  refine AlphaColoring.ofRedCells hBox hα {u₀} (by simp [ha₂]) ?_ ?_
  · intro i j₁ j₂ hj hc
    have hi0 : i = 0 := by
      have := YoungDiagram.mem_iff_lt_colLen.mp (show (i, j₂) ∈ μ from hc)
      have := μ.colLen_anti 0 j₂ (Nat.zero_le _); omega
    have hj2lt : j₂ < 2 := by
      have := YoungDiagram.mem_iff_lt_rowLen.mp (show (i, j₂) ∈ μ from hc)
      have := μ.rowLen_anti 0 i (Nat.zero_le _); omega
    subst hi0
    have hj1 : j₁ = 0 := by omega
    have hj2 : j₂ = 1 := by omega
    subst hj1 hj2
    have h00 : ((0, 0) : ℕ × ℕ) ∈ μ := μ.up_left_mem le_rfl (by omega) hc
    have hB : ({u₀}ᶜ : Finset ↥μ.cells) = {⟨(0, 0), h00⟩} := by
      ext c; simp only [Finset.mem_compl, Finset.mem_singleton]
      have hci : c.1.1 = 0 := by
        have := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        have := μ.colLen_anti 0 c.1.2 (Nat.zero_le _); omega
      have hcj : c.1.2 < 2 := by
        have := YoungDiagram.mem_iff_lt_rowLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        have := μ.rowLen_anti 0 c.1.1 (Nat.zero_le _); omega
      refine ⟨fun hne ↦ Subtype.ext (Prod.ext hci (by
        change c.1.2 = 0; by_contra h0
        exact hne (Subtype.ext (Prod.ext hci (by change c.1.2 = 1; omega))))),
        by rintro rfl h; have := congrArg (fun x : ↥μ.cells ↦ x.1.2) h; simp [u₀] at this⟩
    refine colorPermutedTableau_lt_of_pred_snd_lt ?_
    have hc0 : redCellsColor {u₀} ⟨(0, 0), h00⟩ = .blue := by
      simp [redCellsColor_apply, u₀, Subtype.ext_iff]
    have hc1 : redCellsColor {u₀} ⟨(0, 1), hc⟩ = .red := by simp [redCellsColor_apply, u₀]
    rw [hc0, hc1, colorFiber_redCellsColor_blue, colorFiber_redCellsColor_red, hB,
      colorCellCycle_inv_singleton, colorCellCycle_inv_singleton]
    change 0 < (u₀ : ↥μ.cells).1.2; simp [u₀]
  · intro i₁ i₂ j hi hc
    have := YoungDiagram.mem_iff_lt_colLen.mp (show (i₂, j) ∈ μ from hc)
    have := μ.colLen_anti 0 j (Nat.zero_le _); omega

private noncomputable def alphaOneColoring_h2 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hne_half : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ))
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 2) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  set μ := YoungDiagram.ofPartition lam
  have hlens : μ.rowLens = [μ.rowLen 0, μ.rowLen 1] := by
    refine List.ext_getElem (by simp [hcol0]) fun i hi₁ _ ↦ ?_
    have hi2 : i < 2 := by simp [hcol0] at hi₁; omega
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      exact (List.getD_eq_getElem _ 0 hi₁).symm.trans (YoungDiagram.getD_rowLens μ _)
  have hsum_rows : μ.rowLen 0 + μ.rowLen 1 = n := by
    have hsc := YoungDiagram.sum_rowLens_eq_card μ
    rw [hlens, YoungDiagram.card_ofPartition] at hsc; simpa using hsc
  have hrow1_pos : 0 < μ.rowLen 1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hrow_lt : μ.rowLen 1 < μ.rowLen 0 := by
    have hle := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    by_contra hge
    have hhalf : μ.rowLen 0 = n / 2 ∧ μ.rowLen 1 = n / 2 := by omega
    rw [hhalf.1, hhalf.2] at hlens; exact hne_half (parts_eq_of_rowLens hlens)
  set w := μ.rowLen 0
  have hw2 : 2 ≤ w := by omega
  have hu0_mem : (0, w - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  let u₀ : ↥μ.cells := ⟨(0, w - 1), hu0_mem⟩
  have hcol_last : μ.colLen (w - 1) = 1 := by
    have := YoungDiagram.mem_iff_lt_colLen.mp hu0_mem
    have := mt YoungDiagram.mem_iff_lt_colLen.mpr
      (show ¬ (1, w - 1) ∈ μ by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
    omega
  set S : Finset ↥μ.cells := {u₀}ᶜ
  have hfull : ∀ k, 0 ≤ k → k ≤ w - 2 → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S := by
    intro k _ hk r hr
    simp only [S, Finset.mem_compl, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, u₀]
    intro h; omega
  have hright : ∀ k > w - 2, colorColCells μ S k = [] := fun k hk ↦ by
    rcases (by omega : k = w - 1 ∨ w ≤ k) with rfl | hge
    · rw [List.eq_nil_iff_forall_not_mem]; intro c hc
      obtain ⟨hcS, hck⟩ := mem_colorColCells.mp hc
      have hcr : c.1.1 = 0 := by
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        rw [hck, hcol_last] at hlt; omega
      simp [S, Subtype.ext (Prod.ext hcr hck : c.1 = u₀.1)] at hcS
    · exact colorColCells_eq_nil_of_le hge
  have hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 →
      colReverse (StandardYoungTableau.colSuperstandard μ).toTableau u <
        colReverse (StandardYoungTableau.colSuperstandard μ).toTableau v :=
    fun _ _ _ _ h ↦ colReverse_colSuperstandard_lt_of_snd_lt h
  have hblue_snd_le : ∀ u ∈ S, ((colorCellCycle μ S)⁻¹ u).1.2 ≤ w - 2 := fun u hu ↦ by
    have hm : (colorCellCycle μ S)⁻¹ u ∈ S := colorCellCycle_inv_mem_iff.mpr hu
    by_contra hgt; push Not at hgt
    have hc := mem_colorColCells.mpr ⟨hm, rfl⟩; rw [hright _ hgt] at hc; simp at hc
  have hcol_blue : ∀ {c : ↥μ.cells}, c ∈ S → redCellsColor {u₀} c = .blue := fun {c} hc ↦ by
    simp [redCellsColor_apply, show c ∉ ({u₀} : Finset ↥μ.cells) by simpa [S] using hc]
  refine AlphaColoring.ofRedCells hBox hα {u₀} (by simp [ha₂]) ?_ ?_
  · refine row_strict_of_succ _ fun i j hc ↦ ?_
    have hjlt : j + 1 < w :=
      (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
    have hc_l : (i, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) hc
    by_cases hjlast : j + 1 = w - 1
    · have hi0 : i = 0 := by
        have := YoungDiagram.mem_iff_lt_colLen.mp hc; rw [hjlast, hcol_last] at this; omega
      subst hi0
      have hcu0 : (⟨(0, j + 1), hc⟩ : ↥μ.cells) = u₀ := Subtype.ext (Prod.ext rfl hjlast)
      have hblue_l := hfull j (Nat.zero_le _) (by omega) 0 (YoungDiagram.mem_iff_lt_colLen.mp hc_l)
      have hcol_r : redCellsColor {u₀} ⟨(0, j + 1), hc⟩ = .red := by
        rw [hcu0]; simp [redCellsColor_apply]
      refine colorPermutedTableau_lt_of_pred_snd_lt ?_
      rw [hcol_blue hblue_l, hcol_r, colorFiber_redCellsColor_blue, colorFiber_redCellsColor_red,
        hcu0, colorCellCycle_inv_singleton]
      exact (hblue_snd_le _ hblue_l).trans_lt (by dsimp [u₀]; omega)
    · have hjR : j + 1 ≤ w - 2 := by omega
      have hcb_l := hcol_blue (hfull j (Nat.zero_le _) (by omega) i
        (YoungDiagram.mem_iff_lt_colLen.mp hc_l))
      have hcb_r := hcol_blue (hfull (j + 1) (Nat.zero_le _) hjR i
        (YoungDiagram.mem_iff_lt_colLen.mp hc))
      rw [colorPermutedTableau_apply, colorPermutedTableau_apply, hcb_l, hcb_r,
        colorFiber_redCellsColor_blue]
      exact blueBlock_row_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
        (Or.inr ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by omega⟩) (Nat.zero_le _) hjR
        (YoungDiagram.mem_iff_lt_colLen.mp hc)
  · intro i₁ i₂ j hi hc
    have hjR : j ≤ w - 2 := by
      have hjlt : j < w :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i₂ (Nat.zero_le _))
      by_contra hgt
      have := YoungDiagram.mem_iff_lt_colLen.mp hc
      rw [show j = w - 1 by omega, hcol_last] at this; omega
    have hc₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hc
    have hcb₁ := hcol_blue (hfull j (Nat.zero_le _) hjR i₁ (YoungDiagram.mem_iff_lt_colLen.mp hc₁))
    have hcb₂ := hcol_blue (hfull j (Nat.zero_le _) hjR i₂ (YoungDiagram.mem_iff_lt_colLen.mp hc))
    rw [colorPermutedTableau_apply, colorPermutedTableau_apply, hcb₁, hcb₂,
      colorFiber_redCellsColor_blue]
    exact blueBlock_col_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
      (Or.inr ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), Or.inr (by omega)⟩)
      (Nat.zero_le _) hjR hi (YoungDiagram.mem_iff_lt_colLen.mp hc)

private noncomputable def alphaOneColoring_h3 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hcol0 : 3 ≤ (YoungDiagram.ofPartition lam).colLen 0) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  set μ := YoungDiagram.ofPartition lam
  set h := μ.colLen 0
  set w := μ.rowLen 0
  set r₀ := (h - 1) / 2
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hr₀_lt : r₀ < h - 1 := by omega
  let u₀ : ↥μ.cells := cell r₀ 0 (by omega)
  set S : Finset ↥μ.cells := {u₀}ᶜ
  have hcol0_map : (colorColCells μ S 0).map (·.1.1) = (List.range h).filter (· ≠ r₀) :=
    colZero_singleton_blue_map (by omega)
  have hcol0_len : (colorColCells μ S 0).length = h - 1 := by
    have := congrArg List.length hcol0_map
    rw [List.length_map, range_filter_ne_eq (by omega)] at this; simp at this; omega
  have hcol0_get : ∀ i (hi : i < (colorColCells μ S 0).length),
      (colorColCells μ S 0)[i]'hi =
        cell (if i < r₀ then i else i + 1) 0 (by split_ifs <;> omega) := by
    intro i hi
    have hfst : ((colorColCells μ S 0)[i]'hi).1.1 = if i < r₀ then i else i + 1 := by
      have h1 : ((colorColCells μ S 0).map (·.1.1))[i]'(by simp [hi]) =
          ((colorColCells μ S 0)[i]'hi).1.1 := by simp
      rw [← h1]
      simpa [hcol0_map] using getElem_range_filter_ne (m := h) (r₀ := r₀) (i := i) (by omega)
        (by rw [← hcol0_map, List.length_map]; exact hi)
    exact Subtype.ext (Prod.ext hfst (mem_colorColCells.mp (List.getElem_mem hi)).2)
  have hcol0_ne : colorColCells μ S 0 ≠ [] := fun hn ↦ by
    have := congrArg List.length hn; simp [hcol0_len] at this; omega
  have hcol0_last : (colorColCells μ S 0).getLast hcol0_ne = cell (h - 1) 0 (by omega) := by
    rw [List.getLast_eq_getElem, hcol0_get]
    exact Subtype.ext (Prod.ext (by dsimp only; split_ifs <;> omega) rfl)
  by_cases hw1 : w = 1
  · obtain ⟨hparts, hcard, hsum, hle⟩ := two_part_facts hα
    have hhn : h = n := by
      have hs := sum_colLen_eq_card μ
      change ∑ j ∈ Finset.range w, μ.colLen j = μ.card at hs
      rw [hw1, Finset.sum_range_one, YoungDiagram.card_ofPartition] at hs; exact hs
    have hbd := (mem_boundingBox_iff.mp hBox).1
    rw [boundingRowBound_apply, hcard, hparts, ha₂] at hbd
    have h1mem : (1 : ℕ) ∈ (↑([a₁, 1] : List ℕ) : Multiset ℕ) := by simp
    have hcnt2 : (↑([a₁, 1] : List ℕ) : Multiset ℕ).count 2 = if a₁ = 2 then 1 else 0 := by
      by_cases ha1 : a₁ = 2 <;> simp [Multiset.coe_count, ha1]
    have hh3 : μ.colLen 0 = 3 := by
      rw [ite_t h1mem, hcnt2] at hbd
      change h ≤ n - 2 + (if a₁ = 2 then 1 else 0) + 1 at hbd
      split_ifs at hbd <;> omega
    have hr0_1 : r₀ = 1 := by dsimp [r₀, h]; omega
    have hSeq : S = {cell 0 0 (by omega), cell 2 0 (by omega)} := by
      ext c; simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have hcj : c.1.2 = 0 := by
        have := YoungDiagram.mem_iff_lt_rowLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        have := μ.rowLen_anti 0 c.1.1 (Nat.zero_le _); omega
      have hcr : c.1.1 < 3 := by
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        rw [hcj, hh3] at hlt; exact hlt
      refine ⟨fun hne ↦ ?_, ?_⟩
      · have hne1 : c.1.1 ≠ 1 := fun h1 ↦ hne (Subtype.ext (Prod.ext (h1.trans hr0_1.symm) hcj))
        rcases (by omega : c.1.1 = 0 ∨ c.1.1 = 2) with hr | hr
        · exact Or.inl (Subtype.ext (Prod.ext hr hcj))
        · exact Or.inr (Subtype.ext (Prod.ext hr hcj))
      · rintro (rfl | rfl) heq
        · have := congrArg (fun x : ↥μ.cells ↦ x.1.1) heq
          change (0 : ℕ) = r₀ at this; omega
        · have := congrArg (fun x : ↥μ.cells ↦ x.1.1) heq
          change (2 : ℕ) = r₀ at this; omega
    have hne02 : cell 0 0 (by rw [hh3]; omega) ≠ cell 2 0 (by rw [hh3]; omega) := by
      intro heq; have := congrArg (fun x : ↥μ.cells ↦ x.1.1) heq
      have : (0 : ℕ) = 2 := this; omega
    obtain ⟨hp0, hp2⟩ := colorCellCycle_inv_pair hne02
    have hpred : ∀ r (hr : r < 3),
        ((colorCellCycle μ (colorFiber μ (redCellsColor {u₀})
          (redCellsColor {u₀} (cell r 0 (by omega)))))⁻¹ (cell r 0 (by omega))).1 =
          (2 - r, 0) := by
      intro r hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · have hcol : redCellsColor {u₀} (cell 0 0 (by omega)) = .blue := by
          simp [redCellsColor_apply, u₀, Subtype.ext_iff, hr0_1]
        rw [hcol, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl, hSeq, hp0]
      · have hceq : cell 1 0 (by omega) = u₀ := Subtype.ext (Prod.ext hr0_1.symm rfl)
        have hcol : redCellsColor {u₀} (cell 1 0 (by omega)) = .red := by
          rw [hceq]; simp [redCellsColor_apply]
        rw [hcol, colorFiber_redCellsColor_red, hceq, colorCellCycle_inv_singleton]
        change (u₀ : ↥μ.cells).1 = (2 - 1, 0); simp [u₀, hr0_1]
      · have hcol : redCellsColor {u₀} (cell 2 0 (by omega)) = .blue := by
          simp [redCellsColor_apply, u₀, Subtype.ext_iff, hr0_1]
        rw [hcol, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl, hSeq, hp2]
    refine AlphaColoring.ofRedCells hBox hα {u₀} (by simp [ha₂]) ?_ ?_
    · intro i j₁ j₂ hj hc
      have := YoungDiagram.mem_iff_lt_rowLen.mp (show (i, j₂) ∈ μ from hc)
      have := μ.rowLen_anti 0 i (Nat.zero_le _); omega
    · intro i₁ i₂ j hi hc
      have hj0 : j = 0 := by
        have := YoungDiagram.mem_iff_lt_rowLen.mp (show (i₂, j) ∈ μ from hc)
        have := μ.rowLen_anti 0 i₂ (Nat.zero_le _); omega
      subst hj0
      have hi₂ : i₂ < 3 := by
        have := YoungDiagram.mem_iff_lt_colLen.mp (show (i₂, 0) ∈ μ from hc); omega
      have h1 := hpred i₁ (hi.trans hi₂); have h2 := hpred i₂ hi₂
      exact colorPermutedTableau_lt_of_pred_same_col_lt _ (by rw [h1, h2]) (by rw [h1, h2]; omega)
  · have hw2 : 2 ≤ w := by
      have : 0 < w :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    have hfull : ∀ k, 1 ≤ k → k ≤ w - 1 → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S := by
      intro k hk _ r hr
      simp only [S, Finset.mem_compl, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, u₀]
      intro heq; omega
    have hne1 : colorColCells μ S 1 ≠ [] := colorColCells_ne_nil_of_full
      (hfull 1 le_rfl (by omega)) (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
    have hsl0 : IsSlashedCol μ S 0 := isSlashedCol_iff.mpr ⟨by omega, 1, Nat.zero_lt_one, hne1⟩
    have hU0_len : (colorUnslashedCells μ S 0).length = h - 2 := by
      rw [colorUnslashedCells_def, ite_t hsl0, List.length_dropLast, hcol0_len]; omega
    have hU0_get : ∀ i (hi : i < (colorUnslashedCells μ S 0).length),
        (colorUnslashedCells μ S 0)[i]'hi =
          cell (if i < r₀ then i else i + 1) 0 (by split_ifs <;> omega) := fun i hi ↦ by
      have h1 : (colorUnslashedCells μ S 0)[i]'hi =
          (colorColCells μ S 0)[i]'(by rw [hcol0_len]; omega) := by
        simp only [colorUnslashedCells_def, ite_t hsl0]; exact List.getElem_dropLast _
      rw [h1]; exact hcol0_get i _
    let predRow : ℕ → ℕ := fun r ↦
      if r < r₀ then h - 1 - r else if r = r₀ then r₀ else h - 2 - r
    have hpred0 : ∀ r (hr : r < h - 1),
        ((colorCellCycle μ (colorFiber μ (redCellsColor {u₀})
          (redCellsColor {u₀} (cell r 0 (by omega)))))⁻¹ (cell r 0 (by omega))).1 =
          (predRow r, 0) := by
      intro r hr
      rcases lt_trichotomy r r₀ with hlt | rfl | hgt
      · have hcol : redCellsColor {u₀} (cell r 0 (by omega)) = .blue := by
          simp [redCellsColor_apply, u₀, Subtype.ext_iff]; omega
        rw [hcol, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · have htop := colorCellCycle_inv_top_first_of_slashed hsl0
            (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
          have hC0 : (colorColCells μ S 0)[0]'(by rw [hcol0_len]; omega) = cell 0 0 (by omega) := by
            rw [hcol0_get 0 (by omega)]; exact Subtype.ext (Prod.ext (ite_t (by omega)) rfl)
          rw [hC0, hcol0_last] at htop; rw [htop]; simp [predRow, hlt]
        · have hiU : r < (colorUnslashedCells μ S 0).length := by omega
          have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hrpos hiU
          have hUlt : (colorUnslashedCells μ S 0)[r]'hiU = cell r 0 (by omega) := by
            rw [hU0_get r hiU]; exact Subtype.ext (Prod.ext (ite_t hlt) rfl)
          rw [hUlt, hU0_get _ (spiralPredIndex_lt hrpos hiU)] at hinv
          rw [hinv]; simp only [predRow, ite_t hlt, hU0_len, spiralPredIndex_apply, Prod.mk.injEq,
            and_true]; split_ifs <;> omega
      · have hceq : cell r₀ 0 (by omega) = u₀ := rfl
        have hcol : redCellsColor {u₀} (cell r₀ 0 (by omega)) = .red := by
          rw [hceq]; simp [redCellsColor_apply]
        rw [hcol, colorFiber_redCellsColor_red, hceq, colorCellCycle_inv_singleton]
        simp [u₀, predRow]
      · have hcol : redCellsColor {u₀} (cell r 0 (by omega)) = .blue := by
          simp [redCellsColor_apply, u₀, Subtype.ext_iff]; omega
        rw [hcol, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]
        have hi_pos : 0 < r - 1 := by omega
        have hiU : r - 1 < (colorUnslashedCells μ S 0).length := by omega
        have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hi_pos hiU
        have hUge : (colorUnslashedCells μ S 0)[r - 1]'hiU =
            cell (r - 1 + 1) 0 (by change r - 1 + 1 < h; omega) := by
          rw [hU0_get (r - 1) hiU]; exact Subtype.ext (Prod.ext (ite_f (by omega)) rfl)
        rw [hUge, hU0_get _ (spiralPredIndex_lt hi_pos hiU)] at hinv
        have hce : (cell (r - 1 + 1) 0 (by change r - 1 + 1 < h; omega) : ↥μ.cells) =
            cell r 0 (by change r < h; omega) :=
          Subtype.ext (Prod.ext (by change r - 1 + 1 = r; omega) rfl)
        rw [hce] at hinv; rw [hinv]
        simp only [predRow, ite_f (by omega : ¬ r < r₀), ite_f (by omega : r ≠ r₀),
          hU0_len, spiralPredIndex_apply, Prod.mk.injEq, and_true]; split_ifs <;> omega
    have hpredRow_anti : ∀ r₁ r₂, r₁ < r₂ → r₂ < h - 1 → predRow r₂ < predRow r₁ :=
      fun r₁ r₂ h₁₂ hr₂ ↦ by dsimp only [predRow]; split_ifs <;> omega
    have hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 →
        colReverse (StandardYoungTableau.colSuperstandard μ).toTableau u <
          colReverse (StandardYoungTableau.colSuperstandard μ).toTableau v :=
      fun _ _ _ _ hlt ↦ colReverse_colSuperstandard_lt_of_snd_lt hlt
    have hcol_blue : ∀ {c : ↥μ.cells}, c ∈ S → redCellsColor {u₀} c = .blue := fun {c} hc ↦ by
      simp [redCellsColor_apply, show c ∉ ({u₀} : Finset ↥μ.cells) by simpa [S] using hc]
    refine AlphaColoring.ofRedCells hBox hα {u₀} (by simp [ha₂]) ?_ ?_
    · refine row_strict_of_succ _ fun i j hc ↦ ?_
      have hjlt : j + 1 < w :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))
      have hi1 : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp hc
      have hi0 : i < μ.colLen j := hi1.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j))
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Nat.zero_add] at hi1
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have htop1 := colorCellCycle_inv_top_of_prev Nat.zero_lt_one hcol0_ne hne1
            (fun _ hk₁ hk₂ ↦ by omega)
          have hhalf0 : (colorUnslashedCells μ S 0).length / 2 <
              (colorUnslashedCells μ S 0).length := Nat.div_lt_self (by omega) (by decide)
          rw [getElem_colorColCells_full (hfull 1 le_rfl (by omega)) hi1, hU0_get _ hhalf0] at htop1
          have hp0 := hpred0 0 (by omega)
          have hcb1 := hcol_blue (hfull 1 le_rfl (by omega) 0 hi1)
          refine colorPermutedTableau_lt_of_pred_same_col_lt _ ?_ ?_
          · rw [hp0, hcb1, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl, htop1]
          · rw [hp0, hcb1, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl, htop1]
            dsimp only [predRow]; split_ifs <;> omega
        · by_cases hibot : i = h - 1
          · have hcol1_eq : μ.colLen 1 = h := by
              have := μ.colLen_anti 0 1 (Nat.zero_le 1); change μ.colLen 1 ≤ h at this; omega
            have hc0S : cell i 0 hi0 ∈ S := by
              simp only [S, Finset.mem_compl, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff,
                u₀]; simp; omega
            have hcb1 := hcol_blue (hfull 1 le_rfl (by omega) i hi1)
            rw [colorPermutedTableau_apply, colorPermutedTableau_apply, hcol_blue hc0S, hcb1,
              colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]
            have hcell0 : cell i 0 hi0 = (colorColCells μ S 0).getLast hcol0_ne := by
              rw [hcol0_last]; exact Subtype.ext (Prod.ext hibot rfl)
            have hcell1 : (⟨(i, 0 + 1), hc⟩ : ↥μ.cells) = cell (h - 1) 1 (by omega) :=
              Subtype.ext (Prod.ext hibot rfl)
            rw [hcell1]
            have hipos_b : 0 < μ.colLen 0 - 1 := by change 0 < h - 1; omega
            have hi1_b : μ.colLen 0 - 1 < μ.colLen (0 + 1) := by
              change h - 1 < μ.colLen 1; omega
            have hlast_eq : (⟨(i, 0), μ.up_left_mem le_rfl (Nat.le_succ 0) hc⟩ : ↥μ.cells) =
                cell i 0 hi0 := rfl
            have hres := blue_last_slashed_lt_next_col (StandardYoungTableau.colSuperstandard μ) hQ
              hsl0 hcol1_eq (hfull 1 le_rfl (by omega)) hipos_b hi1_b hc0S hcell0
            simpa only [Nat.zero_add, show μ.colLen 0 - 1 = h - 1 from rfl] using hres
          · have hp0 := hpred0 i (by omega)
            have hcb1 := hcol_blue (hfull 1 le_rfl (by omega) i hi1)
            have hge1 := blue_pred_col_ge_of_full_pos (hfull 1 le_rfl (by omega)) hipos hi1
            refine colorPermutedTableau_lt_of_pred_snd_lt ?_
            rw [hp0, hcb1, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]; exact hge1
      · have hcb_l := hcol_blue (hfull j hjpos (by omega) i hi0)
        have hcb_r := hcol_blue (hfull (j + 1) (by omega) (by omega) i hi1)
        rw [colorPermutedTableau_apply, colorPermutedTableau_apply, hcb_l, hcb_r,
          colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]
        exact blueBlock_row_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
          (Or.inl ⟨0, Nat.zero_lt_one, hcol0_ne⟩) hjpos (by omega) hi1
    · intro i₁ i₂ j hi hc
      have hjlt : j < w :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 i₂ (Nat.zero_le _))
      have hi₂ : i₂ < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · by_cases hi2bot : i₂ = h - 1
        · have hp1 := hpred0 i₁ (by omega)
          have hcb2 := hcol_blue (show cell i₂ 0 hi₂ ∈ S by
            simp only [S, Finset.mem_compl, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, u₀]
            simp; omega)
          have hlt2 := snd_lt_colorCellCycle_inv_slashed hsl0
          rw [hcol0_last] at hlt2
          have hcell2 : (⟨(i₂, 0), hc⟩ : ↥μ.cells) = cell (h - 1) 0 (by omega) :=
            Subtype.ext (Prod.ext hi2bot rfl)
          refine colorPermutedTableau_lt_of_pred_snd_lt ?_
          rw [hp1, hcb2, colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl, hcell2]
          exact hlt2
        · have hp1 := hpred0 i₁ (by omega); have hp2 := hpred0 i₂ (by omega)
          exact colorPermutedTableau_lt_of_pred_same_col_lt _ (by rw [hp1, hp2])
            (by rw [hp1, hp2]; exact hpredRow_anti i₁ i₂ hi (by omega))
      · have hcb₁ := hcol_blue (hfull j hjpos (by omega) i₁ (hi.trans hi₂))
        have hcb₂ := hcol_blue (hfull j hjpos (by omega) i₂ hi₂)
        rw [colorPermutedTableau_apply, colorPermutedTableau_apply, hcb₁, hcb₂,
          colorFiber_redCellsColor_blue, show {u₀}ᶜ = S from rfl]
        exact blueBlock_col_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
          (Or.inl ⟨0, Nat.zero_lt_one, hcol0_ne⟩) hjpos (by omega) hi hi₂

/-- Construction 4.18: an $\alpha$-coloring of $T_\lambda^\uparrow$ when
$\alpha_2 = 1$ and $\lambda \neq (n/2, n/2)$. -/
noncomputable def alphaOneColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hne_half : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    AlphaColoring α lam (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)) := by
  by_cases h1 : (YoungDiagram.ofPartition lam).colLen 0 = 1
  · exact alphaOneColoring_h1 hα hBox ha₂ h1
  · by_cases h2 : (YoungDiagram.ofPartition lam).colLen 0 = 2
    · exact alphaOneColoring_h2 hα hBox ha₂ hne_half h2
    · have hpos : 0 < (YoungDiagram.ofPartition lam).colLen 0 := by
        obtain ⟨_, _, hsum, _⟩ := two_part_facts hα
        by_contra h0
        have hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 0 := by omega
        have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by
          by_contra hr; have := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hr)); omega
        have hcard := sum_colLen_eq_card (YoungDiagram.ofPartition lam)
        rw [hrow0, Finset.sum_range_zero, YoungDiagram.card_ofPartition] at hcard; omega
      exact alphaOneColoring_h3 hα hBox ha₂ (by omega)

/-- Lemma 4.19: when $\alpha_2 = 1$ and $\lambda \in \mathcal{B}_\alpha$ with
$\lambda \neq (n/2, n/2)$, $T_\lambda^\uparrow$ admits an $\alpha$-coloring. -/
theorem lemma_one {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hne_half : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    Nonempty (AlphaColoring α lam
      (StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam))) :=
  ⟨alphaOneColoring hα hBox ha₂ hne_half⟩

/-- Corollary of Lemma 4.19 via Lemma 4.2: when $\alpha_2 = 1$, every
$\lambda \in \mathcal{B}_\alpha \setminus \{(n/2, n/2)\}$ belongs to $\mathcal{S}_\alpha$. -/
theorem mem_attainableShapes_of_alpha_one {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 1)
    (hne_half : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_of_alphaColoring
    (isAdmissible_colSuperstandard (YoungDiagram.ofPartition lam))
    (lemma_one hα hBox ha₂ hne_half)

end Papers.arxiv_2412_18058
