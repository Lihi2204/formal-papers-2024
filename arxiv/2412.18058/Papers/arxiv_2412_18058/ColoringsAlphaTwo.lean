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
# Small-Cycle $\alpha$-Colorings ($\alpha_2 = 2$)

Formalizes Construction 4.16 and Lemma 4.17 of `arXiv:2412.18058v1` (`main.tex:1438-1518`) under
standard Lean axioms inside `namespace Papers.arxiv_2412_18058`:
`not_three_one_mem_boundingBox_of_alpha_two`, `parts_ne_three_one_of_mem_boundingBox`,
`alphaTwoTableau`, `isAdmissible_alphaTwoTableau`, `alphaTwoColoring`, `lemma_two`, and
`mem_attainableShapes_of_alpha_two`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Private cell, partition, and canonical blue-block helpers -/

private def cell {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) : ↥μ.cells :=
  ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩
@[simp] private theorem cell_val {μ : YoungDiagram} (r j : ℕ) (hr : r < μ.colLen j) :
    (cell r j hr).1 = (r, j) := rfl
private theorem cell_congr {μ : YoungDiagram} {r₁ r₂ j₁ j₂ : ℕ} (hr : r₁ = r₂) (hj : j₁ = j₂)
    {h₁ : r₁ < μ.colLen j₁} {h₂ : r₂ < μ.colLen j₂} : cell r₁ j₁ h₁ = cell r₂ j₂ h₂ := by
  subst hr hj; rfl
private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private theorem dite_t {α : Type*} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    dite P a b = a h := by split_ifs; rfl
private theorem dite_f {α : Type*} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    dite P a b = b h := by split_ifs; rfl
private theorem mem_pair_l {α : Type*} [DecidableEq α] (a b : α) :
    a ∈ ({a, b} : Finset α) := Finset.mem_insert_self a {b}
private theorem mem_pair_r {α : Type*} [DecidableEq α] (a b : α) :
    b ∈ ({a, b} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
private theorem cpt_red {μ : YoungDiagram} (Q : StandardYoungTableau μ) {R : Finset ↥μ.cells}
    {c : ↥μ.cells} (hc : c ∈ R) :
    colorPermutedTableau Q.toTableau (redCellsColor R) c =
      colReverse Q.toTableau ((colorCellCycle μ R)⁻¹ c) := by
  rw [colorPermutedTableau_apply, redCellsColor_apply, ite_t hc, colorFiber_redCellsColor_red]
private theorem cpt_blue {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {R S : Finset ↥μ.cells} (hS : S = Rᶜ) {c : ↥μ.cells} (hc : c ∈ S) :
    colorPermutedTableau Q.toTableau (redCellsColor R) c =
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ c) := by
  subst hS; rw [colorPermutedTableau_apply, redCellsColor_apply, ite_f (Finset.mem_compl.mp hc),
    colorFiber_redCellsColor_blue]
private theorem not_mem_pair {μ : YoungDiagram} {r₁ j₁ r₂ j₂ : ℕ}
    {h₁ : r₁ < μ.colLen j₁} {h₂ : r₂ < μ.colLen j₂} {r j : ℕ} {h : r < μ.colLen j}
    (hn1 : r ≠ r₁ ∨ j ≠ j₁) (hn2 : r ≠ r₂ ∨ j ≠ j₂) :
    cell r j h ∈ ({cell r₁ j₁ h₁, cell r₂ j₂ h₂} : Finset ↥μ.cells)ᶜ := by
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, cell_val,
    Prod.ext_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hn1.elim (· rfl) (· rfl);
    exact hn2.elim (· rfl) (· rfl)]
private theorem of_mem_pair_compl {μ : YoungDiagram} {r₁ j₁ r₂ j₂ : ℕ}
    {h₁ : r₁ < μ.colLen j₁} {h₂ : r₂ < μ.colLen j₂} {c : ↥μ.cells}
    (hc : c ∈ ({cell r₁ j₁ h₁, cell r₂ j₂ h₂} : Finset ↥μ.cells)ᶜ) :
    (c.1.1 ≠ r₁ ∨ c.1.2 ≠ j₁) ∧ (c.1.1 ≠ r₂ ∨ c.1.2 ≠ j₂) := by
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, cell_val,
    Prod.ext_iff, not_or] at hc
  exact ⟨not_and_or.mp hc.1, not_and_or.mp hc.2⟩
private theorem cCol_eq_of_pw {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {L : List ↥μ.cells} (hpw : L.Pairwise (fun a b ↦ a.1.1 < b.1.1))
    (hmem : ∀ c, c ∈ L ↔ c ∈ S ∧ c.1.2 = j) : colorColCells μ S j = L := by
  have hirr : ∀ a b : ↥μ.cells, a.1.1 < b.1.1 → a ≠ b :=
    fun a b h hab ↦ absurd (hab ▸ h) (lt_irrefl _)
  have hnd : L.Nodup := List.pairwise_iff_forall_sublist.mpr fun {a b} hs ↦
    hirr a b (List.pairwise_iff_forall_sublist.mp hpw hs)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (pairwise_fst_lt_colorColCells μ S j) hpw
    ((List.perm_ext_iff_of_nodup (nodup_colorColCells μ S j) hnd).mpr
      fun c ↦ mem_colorColCells.trans (hmem c).symm)
private theorem cCol_nil {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hdisj : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∉ S) : colorColCells μ S j = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro ⟨⟨r, j'⟩, hc⟩ hcm
  obtain ⟨hcS, rfl⟩ :=
    mem_colorColCells.mp hcm; exact hdisj r (YoungDiagram.mem_iff_lt_colLen.mp hc) hcS
private theorem cCol_singleton {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (a : ↥μ.cells) (haS : a ∈ S) (haj : a.1.2 = j)
    (honly : ∀ c ∈ S, c.1.2 = j → c = a) : colorColCells μ S j = [a] := by
  refine cCol_eq_of_pw (List.pairwise_singleton _ _) fun c ↦ ?_
  simp only [List.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨haS, haj⟩, fun ⟨hcS, hcj⟩ ↦ honly c hcS hcj⟩
private theorem cCol_pair {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {a b : ↥μ.cells} (hab : a.1.1 < b.1.1) (haS : a ∈ S) (hbS : b ∈ S)
    (haj : a.1.2 = j) (hbj : b.1.2 = j)
    (honly : ∀ c ∈ S, c.1.2 = j → c = a ∨ c = b) : colorColCells μ S j = [a, b] := by
  refine cCol_eq_of_pw (List.pairwise_pair.mpr hab) fun c ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨by rintro (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩, fun ⟨hcS, hcj⟩ ↦ honly c hcS hcj⟩
private theorem compl_pair_eq {μ : YoungDiagram} {R : Finset ↥μ.cells}
    {a b : ↥μ.cells} (ha : a ∉ R) (hb : b ∉ R)
    (honly : ∀ c : ↥μ.cells, c ∉ R → c = a ∨ c = b) : Rᶜ = {a, b} := by
  ext c; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨honly c, by rintro (rfl | rfl) <;> assumption⟩
private theorem one_le_snd_inv_of_col0_nil {μ : YoungDiagram} {S : Finset ↥μ.cells}
    (h0 : colorColCells μ S 0 = []) {c : ↥μ.cells} (hc : c ∈ S) :
    1 ≤ ((colorCellCycle μ S)⁻¹ c).1.2 := by
  by_contra hlt
  have hmem := mem_colorColCells.mpr ⟨colorCellCycle_inv_mem_iff.mpr hc,
    (by omega : ((colorCellCycle μ S)⁻¹ c).1.2 = 0)⟩
  rw [h0] at hmem; simp at hmem
private theorem row_strict_of_succ {μ : YoungDiagram} (t : YoungTableau μ)
    (h : ∀ ⦃i j : ℕ⦄ (hc : (i, j + 1) ∈ μ),
      t ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩ < t ⟨(i, j + 1), hc⟩) :
    ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ μ),
      t ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hc⟩ < t ⟨(i, j₂), hc⟩ := by
  intro i j₁ j₂ hj hc; induction j₂ with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact (ih hj' (μ.up_left_mem le_rfl (Nat.le_succ j₂) hc)).trans (h hc)
    · exact h hc
private noncomputable def mkAlphaColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam) {Q : StandardYoungTableau μ}
    (hBox : lam ∈ boundingBox α) (hα : α.parts.sort (· ≥ ·) = [a₁, a₂])
    (R : Finset ↥μ.cells) (hcard : R.card = a₂)
    (hrow : ∀ i j (hi0 : i < μ.colLen j) (hi1 : i < μ.colLen (j + 1)) (_ : j + 1 < μ.rowLen 0),
      colorPermutedTableau Q.toTableau (redCellsColor R) (cell i j hi0) <
        colorPermutedTableau Q.toTableau (redCellsColor R) (cell i (j + 1) hi1))
    (hcol : ∀ i₁ i₂ j (_ : i₁ < i₂) (hi₁ : i₁ < μ.colLen j) (hi₂ : i₂ < μ.colLen j)
      (_ : j < μ.rowLen 0),
      colorPermutedTableau Q.toTableau (redCellsColor R) (cell i₁ j hi₁) <
        colorPermutedTableau Q.toTableau (redCellsColor R) (cell i₂ j hi₂)) :
    AlphaColoring α lam (hμ ▸ Q) := by
  subst hμ
  exact AlphaColoring.ofRedCells hBox hα R hcard
    (row_strict_of_succ _ fun i j hc ↦ hrow i j
      (YoungDiagram.mem_iff_lt_colLen.mp
        ((YoungDiagram.ofPartition lam).up_left_mem le_rfl (Nat.le_succ j) hc))
      (YoungDiagram.mem_iff_lt_colLen.mp hc)
      ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
        ((YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le _))))
    fun i₁ i₂ j hi hc ↦ hcol i₁ i₂ j hi
      (YoungDiagram.mem_iff_lt_colLen.mp
        ((YoungDiagram.ofPartition lam).up_left_mem hi.le le_rfl hc))
      (YoungDiagram.mem_iff_lt_colLen.mp hc)
      ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
        ((YoungDiagram.ofPartition lam).rowLen_anti 0 i₂ (Nat.zero_le _)))
private theorem two_part_facts {n a₁ a₂ : ℕ} {α : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) :
    α.parts = ↑([a₁, a₂] : List ℕ) ∧ α.parts.card = 2 ∧ a₁ + a₂ = n ∧ a₂ ≤ a₁ := by
  have hp : α.parts = ↑([a₁, a₂] : List ℕ) := by rw [← α.parts.sort_eq (· ≥ ·), hα]
  have hs : a₁ + a₂ = n := by have := α.parts_sum; rw [hp] at this; simpa using this
  have hle : a₂ ≤ a₁ := by
    have hpw := α.parts.pairwise_sort (· ≥ ·); rw [hα] at hpw; simpa using hpw
  exact ⟨hp, by simp [hp], hs, hle⟩
private theorem boundingColBound_le_of_alpha_two {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2) :
    (YoungDiagram.ofPartition lam).rowLen 0 ≤ n - 2 := by
  obtain ⟨hparts, hcard, _, _⟩ := two_part_facts hα
  have hbd := (mem_boundingBox_iff.mp hBox).2
  rw [boundingColBound_apply, hcard, hparts, ha₂] at hbd
  have hcnt1 : (↑([a₁, 2] : List ℕ) : Multiset ℕ).count 1 = 0 := by
    rw [Multiset.coe_count, List.count_eq_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rw [hcnt1, add_zero] at hbd; exact hbd
private theorem sum_colLen_eq_card (μ : YoungDiagram) :
    ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j = μ.card := by
  have h : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
    rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
  have hs : ((List.range (μ.rowLen 0)).map μ.colLen).sum = μ.card := by
    rw [h, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]
  rw [← hs]; induction μ.rowLen 0 with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
private theorem parts_eq_of_rowLens {n : ℕ} {lam : n.Partition} {l : List ℕ}
    (h : (YoungDiagram.ofPartition lam).rowLens = l) : lam.parts = (l : Multiset ℕ) := by
  rw [← lam.parts.sort_eq (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, h]
private theorem rowLens_of_two_parts (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 2) :
    μ.rowLens = [μ.rowLen 0, μ.rowLen 1] := by
  refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol0]; rfl) fun i hi₁ _ ↦ ?_
  have hi2 : i < 2 := by rw [YoungDiagram.length_rowLens, hcol0] at hi₁; exact hi₁
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    exact (List.getD_eq_getElem _ 0 hi₁).symm.trans (YoungDiagram.getD_rowLens _ _)
private theorem rowLens_of_three_parts (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3) :
    μ.rowLens = [μ.rowLen 0, μ.rowLen 1, μ.rowLen 2] := by
  refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol0]; rfl) fun i hi₁ _ ↦ ?_
  have hi3 : i < 3 := by rw [YoungDiagram.length_rowLens, hcol0] at hi₁; exact hi₁
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    exact (List.getD_eq_getElem _ 0 hi₁).symm.trans (YoungDiagram.getD_rowLens _ _)
private theorem colorCellCycle_inv_pair {μ : YoungDiagram} {u v : ↥μ.cells} (huv : u ≠ v) :
    (colorCellCycle μ {u, v})⁻¹ u = v ∧ (colorCellCycle μ {u, v})⁻¹ v = u := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (by simp [Finset.card_pair huv] :
    (colorTour μ {u, v}).length = 2)
  have hnd := nodup_colorTour μ {u, v}; rw [hab] at hnd; have hab_ne : a ≠ b := by simpa using hnd
  have ha : a ∈ ({u, v} : Finset ↥μ.cells) := mem_colorTour.mp (hab ▸ by simp)
  have hb : b ∈ ({u, v} : Finset ↥μ.cells) := mem_colorTour.mp (hab ▸ by simp)
  rw [colorCellCycle_def, hab, List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
    Equiv.Perm.inv_def, Equiv.symm_swap]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab_ne | simp
private theorem colSpiral_singleton {α : Type*} (a : α) : colSpiral [a] = [a] := by
  rw [colSpiral_def]; simp [List.ofFn_succ, List.ofFn_zero]
private theorem colSpiral_pair {α : Type*} (a b : α) : colSpiral [a, b] = [a, b] := by
  rw [colSpiral_def]; simp [List.ofFn_succ, List.ofFn_zero]
private theorem cCol_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    colorColCells μ S j = (List.finRange (μ.colLen j)).map fun r ↦ cell r.val j r.isLt := by
  refine cCol_eq_of_pw (List.pairwise_map.mpr
      ((List.pairwise_lt_finRange (μ.colLen j)).imp fun h ↦ Fin.lt_def.mp h))
    fun ⟨⟨r, j'⟩, hc⟩ ↦ ?_
  simp only [List.mem_map, List.mem_finRange, cell, Subtype.ext_iff, Prod.ext_iff]
  exact ⟨by rintro ⟨k, _, rfl, rfl⟩; exact ⟨hf k.val k.isLt, rfl⟩,
    fun ⟨hcS, hjj⟩ ↦ ⟨⟨r, hjj ▸ YoungDiagram.mem_iff_lt_colLen.mp hc⟩,
      trivial, rfl, hjj.symm⟩⟩
private theorem len_cCol_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    (colorColCells μ S j).length = μ.colLen j := by
  rw [cCol_full hf, List.length_map, List.length_finRange]
private theorem get_cCol_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j r : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hr : r < μ.colLen j) :
    (colorColCells μ S j)[r]'(by rw [len_cCol_full hf]; exact hr) = cell r j hr := by
  simp [cCol_full hf]
private theorem last_cCol_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hne : colorColCells μ S j ≠ []) :
    (colorColCells μ S j).getLast hne = cell (μ.colLen j - 1) j (by omega) := by
  rw [List.getLast_eq_getElem]
  simpa [len_cCol_full hf] using get_cCol_full hf (by omega : μ.colLen j - 1 < μ.colLen j)
private theorem len_cUnsl_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) :
    (colorUnslashedCells μ S j).length =
      if IsSlashedCol μ S j then μ.colLen j - 1 else μ.colLen j := by
  rw [colorUnslashedCells_def]; split_ifs
  · rw [List.length_dropLast, len_cCol_full hf]
  · rw [len_cCol_full hf]
private theorem get_cUnsl_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j r : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hr : r < (colorUnslashedCells μ S j).length) :
    (colorUnslashedCells μ S j)[r]'hr =
      cell r j (by have hlen := len_cUnsl_full hf; split_ifs at hlen <;> omega) := by
  have h1 : (colorUnslashedCells μ S j)[r]'hr = (colorColCells μ S j)[r]'(by
      rw [len_cCol_full hf]; have := len_cUnsl_full hf; split_ifs at this <;> omega) := by
    simp only [colorUnslashedCells_def]; split_ifs; exacts [List.getElem_dropLast _, rfl]
  rw [h1]; exact get_cCol_full hf _
private theorem cCol_ne_nil_full {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j) :
    colorColCells μ S j ≠ [] := fun h ↦ by
  have := congrArg List.length h; rw [len_cCol_full hf, List.length_nil] at this; omega
private theorem isSlashedCol_of_full2 {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hfj : ∀ r (hr : r < μ.colLen j), cell r j hr ∈ S) (h2 : μ.colLen j = 2)
    (hj1 : j + 1 < μ.rowLen 0)
    (hfj1 : ∀ r (hr : r < μ.colLen (j + 1)), cell r (j + 1) hr ∈ S) : IsSlashedCol μ S j :=
  isSlashedCol_iff.mpr ⟨by rw [len_cCol_full hfj, h2], j + 1, Nat.lt_succ_self j,
    cCol_ne_nil_full hfj1 (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr hj1))⟩
private theorem pred_fst_lt {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {u v : ↥μ.cells} (hsnd : u.1.2 = v.1.2) (hfst : v.1.1 < u.1.1) :
    colReverse Q.toTableau u < colReverse Q.toTableau v := by
  rcases u with ⟨⟨_, _⟩, h₁⟩; rcases v with ⟨⟨_, _⟩, _⟩; subst hsnd; exact colReverse_col_anti Q
    hfst h₁
private theorem blue_pred_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < (colorUnslashedCells μ S j).length) :
    (colorCellCycle μ S)⁻¹ (cell i j (by
        have hlen := len_cUnsl_full hf; split_ifs at hlen <;> omega)) =
      cell (spiralPredIndex (colorUnslashedCells μ S j).length i) j (by
        have hlt := spiralPredIndex_lt hi0 hi
        have hlen := len_cUnsl_full hf; split_ifs at hlen <;> omega) := by
  have h1 := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hi0 hi
  rwa [get_cUnsl_full hf hi, get_cUnsl_full hf (spiralPredIndex_lt hi0 hi)] at h1
private theorem blue_pred_ge_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S)
    (hi0 : 0 < i) (hi : i < μ.colLen j) : j ≤ ((colorCellCycle μ S)⁻¹ (cell i j hi)).1.2 := by
  by_cases hsl : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
  · rcases hsl with ⟨hsl, rfl⟩
    have hlt := snd_lt_colorCellCycle_inv_slashed hsl
    rw [last_cCol_full hf (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt; exact hlt.le
  · have hiU : i < (colorUnslashedCells μ S j).length := by
      rw [len_cUnsl_full hf]; by_cases hs : IsSlashedCol μ S j
      · rw [ite_t hs]; have : i ≠ μ.colLen j - 1 := fun h ↦ hsl ⟨hs, h⟩; omega
      · rw [ite_f hs]; exact hi
    rw [blue_pred_pos hf hi0 hiU]; simp
private theorem blue_pred_top_lt {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hf : ∀ (r : ℕ) (hr : r < μ.colLen j), cell r j hr ∈ S) (hpos : 0 < μ.colLen j)
    (hprev : ∃ k < j, colorColCells μ S k ≠ []) :
    ((colorCellCycle μ S)⁻¹ (cell 0 j hpos)).1.2 < j := by
  classical
  let prevSet := (Finset.range j).filter (colorColCells μ S · ≠ [])
  obtain ⟨k, hkj, hnek⟩ := hprev
  have hkmem : k ∈ prevSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, hnek⟩
  let j₁ := prevSet.max' ⟨k, hkmem⟩; have hj₁mem := Finset.max'_mem prevSet ⟨k, hkmem⟩
  have hj₁lt : j₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp hj₁mem).1
  have hinv := colorCellCycle_inv_top_of_prev hj₁lt (Finset.mem_filter.mp hj₁mem).2
    (cCol_ne_nil_full hf hpos) fun m hm₁ hm₂ ↦ by
      by_contra hnem; have := Finset.le_max' prevSet m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₂, hnem⟩); omega
  rw [get_cCol_full hf hpos] at hinv
  rw [hinv, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]; exact hj₁lt
private theorem blue_last_slashed_lt_next {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {j : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hsl_j : IsSlashedCol μ S j) (hcol_eq : μ.colLen (j + 1) = μ.colLen j)
    (hfj1 : ∀ r (hr : r < μ.colLen (j + 1)), cell r (j + 1) hr ∈ S)
    (hipos : 0 < μ.colLen j - 1) (hi1 : μ.colLen j - 1 < μ.colLen (j + 1))
    {c₀ : ↥μ.cells} (hc₀S : c₀ ∈ S)
    (hc₀ : c₀ = (colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl_j)) :
    colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ c₀) <
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell (μ.colLen j - 1) (j + 1) hi1)) := by
  have hm₁ := colorCellCycle_inv_mem_iff.mpr hc₀S
  have hm₂ := colorCellCycle_inv_mem_iff.mpr (hfj1 (μ.colLen j - 1) hi1)
  have hne_j1 := cCol_ne_nil_full hfj1 (by omega)
  by_cases hsl_j1 : IsSlashedCol μ S (j + 1)
  · have hinv_j := (colorCellCycle_inv_slashed hsl_j).1 (Nat.lt_succ_self j) hsl_j1
      (fun _ _ _ ↦ by omega)
    rw [last_cCol_full hfj1 (by omega) hne_j1] at hinv_j
    have hlt_j1 := snd_lt_colorCellCycle_inv_slashed hsl_j1
    rw [last_cCol_full hfj1 (by omega) hne_j1] at hlt_j1
    have hcell_j1 : cell (μ.colLen j - 1) (j + 1) hi1 =
        cell (μ.colLen (j + 1) - 1) (j + 1) (by omega) := cell_congr (by omega) rfl
    refine hQ _ hm₁ _ hm₂ ?_; rw [hc₀, hinv_j, hcell_j1]; exact hlt_j1
  · have hnoR : ∀ k > j + 1, colorColCells μ S k = [] := fun k hk ↦ by
      by_contra hne
      exact hsl_j1 (isSlashedCol_iff.mpr ⟨by rw [len_cCol_full hfj1]; omega, k, hk, hne⟩)
    have hnoSl : ∀ k > j, ¬ IsSlashedCol μ S k := fun k hk hsk ↦ by
      rcases (by omega : k = j + 1 ∨ j + 1 < k) with rfl | hgt
      · exact hsl_j1 hsk
      · exact colorColCells_ne_nil_of_slashed hsk (hnoR k hgt)
    have hinv_j := (colorCellCycle_inv_slashed hsl_j).2 hne_j1 hnoR hnoSl
    rw [get_cUnsl_full hfj1] at hinv_j
    have hlenU1 : (colorUnslashedCells μ S (j + 1)).length = μ.colLen (j + 1) := by
      rw [len_cUnsl_full hfj1, ite_f hsl_j1]
    have hp1 := blue_pred_pos hfj1 hipos (by rw [hlenU1]; exact hi1)
    have hsp0 : spiralPredIndex (colorUnslashedCells μ S (j + 1)).length (μ.colLen j - 1) = 0 := by
      rw [hlenU1, spiralPredIndex_apply]; split_ifs <;> omega
    refine pred_fst_lt Q (by rw [hc₀, hinv_j, hp1]; rfl) ?_
    rw [hc₀, hinv_j, hp1, cell_val, cell_val, hsp0, hlenU1]; omega
private theorem blueBlock_col_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL jR j : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hf : ∀ k, jL ≤ k → k ≤ jR → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hprev : ∃ k < j, colorColCells μ S k ≠ [])
    (hjL : jL ≤ j) (hjR : j ≤ jR) {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < μ.colLen j) :
    colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₁ j (hi₁₂.trans hi₂))) <
      colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i₂ j hi₂)) := by
  have hfj := hf j hjL hjR
  have hm₁ := colorCellCycle_inv_mem_iff.mpr (hfj i₁ (hi₁₂.trans hi₂))
  have hm₂ := colorCellCycle_inv_mem_iff.mpr (hfj i₂ hi₂)
  rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁pos
  · exact hQ _ hm₁ _ hm₂ ((blue_pred_top_lt hfj (by omega) hprev).trans_le
      (blue_pred_ge_pos hfj hi₁₂ hi₂))
  · by_cases hi₂bot : IsSlashedCol μ S j ∧ i₂ = μ.colLen j - 1
    · rcases hi₂bot with ⟨hsl, rfl⟩
      have hp₁ := blue_pred_pos hfj hi₁pos (by rw [len_cUnsl_full hfj, ite_t hsl]; omega)
      have hlt := snd_lt_colorCellCycle_inv_slashed hsl
      rw [last_cCol_full hfj (by omega) (colorColCells_ne_nil_of_slashed hsl)] at hlt
      exact hQ _ hm₁ _ hm₂ (by rw [hp₁]; exact hlt)
    · have hi₂U : i₂ < (colorUnslashedCells μ S j).length := by
        rw [len_cUnsl_full hfj]; by_cases hs : IsSlashedCol μ S j
        · rw [ite_t hs]; have : i₂ ≠ μ.colLen j - 1 := fun h ↦ hi₂bot ⟨hs, h⟩; omega
        · rw [ite_f hs]; exact hi₂
      have hp₁ := blue_pred_pos hfj hi₁pos (hi₁₂.trans hi₂U)
      have hp₂ := blue_pred_pos hfj (hi₁pos.trans hi₁₂) hi₂U
      refine pred_fst_lt Q (by rw [hp₁, hp₂]; rfl) ?_; rw [hp₁, hp₂]
      exact spiralPredIndex_anti hi₁₂ hi₂U
private theorem blueBlock_row_strict {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    {S : Finset ↥μ.cells} {jL jR j i : ℕ}
    (hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 → colReverse Q.toTableau u < colReverse Q.toTableau v)
    (hf : ∀ k, jL ≤ k → k ≤ jR → ∀ (r : ℕ) (hr : r < μ.colLen k), cell r k hr ∈ S)
    (hprev : ∃ k < j, colorColCells μ S k ≠ [])
    (hjL : jL ≤ j) (hjR : j + 1 ≤ jR) (hi : i < μ.colLen (j + 1)) :
    colReverse Q.toTableau
        ((colorCellCycle μ S)⁻¹ (cell i j (hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j)))))
      < colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i (j + 1) hi)) := by
  have hfj := hf j hjL (by omega); have hfj1 := hf (j + 1) (by omega) hjR
  have hij : i < μ.colLen j := hi.trans_le (μ.colLen_anti j (j + 1) (Nat.le_succ j))
  have hm₁ := colorCellCycle_inv_mem_iff.mpr (hfj i hij)
  have hm₂ := colorCellCycle_inv_mem_iff.mpr (hfj1 i hi)
  have hne_j := cCol_ne_nil_full hfj (by omega); have hne_j1 := cCol_ne_nil_full hfj1 (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have htop1 := colorCellCycle_inv_top_of_prev (Nat.lt_succ_self j) hne_j hne_j1
      (fun _ _ _ ↦ by omega)
    rw [get_cCol_full hfj1 hi] at htop1
    refine hQ _ hm₁ _ hm₂ ?_
    rw [htop1, snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
    exact blue_pred_top_lt hfj hij hprev
  · by_cases hbot : IsSlashedCol μ S j ∧ i = μ.colLen j - 1
    · rcases hbot with ⟨hsl_j, rfl⟩
      have hcol_eq : μ.colLen (j + 1) = μ.colLen j := by
        have := μ.colLen_anti j (j + 1) (Nat.le_succ j); omega
      exact blue_last_slashed_lt_next Q hQ hsl_j hcol_eq hfj1 hipos hi (hfj _ _)
        (last_cCol_full hfj (by omega) hne_j).symm
    · have hiU : i < (colorUnslashedCells μ S j).length := by
        rw [len_cUnsl_full hfj]; by_cases hs : IsSlashedCol μ S j
        · rw [ite_t hs]; have : i ≠ μ.colLen j - 1 := fun heq ↦ hbot ⟨hs, heq⟩; omega
        · rw [ite_f hs]; exact hij
      exact hQ _ hm₁ _ hm₂
        (by rw [blue_pred_pos hfj hipos hiU]; exact blue_pred_ge_pos hfj1 hipos hi)

/-! ### Exclusion of $(3, 1)$ from $\mathcal{B}_\alpha$ and Construction 4.16 / Lemma 4.17 -/

/-- When $\alpha = (\alpha_1, \alpha_2)$ has $\alpha_2 = 2$, any partition of $4$ with parts
`[3, 1]` does not lie in `boundingBox α` (because `boundingColBound α = n - 2 = 2 < 3`). -/
theorem not_three_one_mem_boundingBox_of_alpha_two {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (ha₂ : a₂ = 2)
    (hlam : lam.parts = (([3, 1] : List ℕ) : Multiset ℕ)) :
    lam ∉ boundingBox α := by
  intro hBox
  have hn4 : n = 4 := by have := lam.parts_sum; rw [hlam] at this; simpa using this.symm
  have hbd := boundingColBound_le_of_alpha_two hα hBox ha₂
  have hsort : lam.parts.sort (· ≥ ·) = [3, 1] := by
    rw [hlam]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      ((↑([3, 1] : List ℕ) : Multiset ℕ).pairwise_sort (· ≥ ·)) (by decide)
      (Multiset.coe_eq_coe.mp ((↑([3, 1] : List ℕ) : Multiset ℕ).sort_eq _))
  have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 3 := by
    rw [YoungDiagram.rowLen_ofPartition, hsort]; rfl
  omega

/-- Consequently, every `lam ∈ boundingBox α` with `α₂ = 2` satisfies `lam.parts ≠ [3, 1]`. -/
theorem parts_ne_three_one_of_mem_boundingBox {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2) :
    lam.parts ≠ (([3, 1] : List ℕ) : Multiset ℕ) := fun hlam ↦
  not_three_one_mem_boundingBox_of_alpha_two hα ha₂ hlam hBox

/-- Base admissible tableau $Q$ for Construction 4.16 ($\alpha_2 = 2$):
`colSuperstandardSwapTwoThree` when $\lambda'_1 = 3$ and $\lambda'_2 \ge 2$, and
`colSuperstandard` otherwise. -/
noncomputable def alphaTwoTableau {n : ℕ} (lam : n.Partition) :
    StandardYoungTableau (YoungDiagram.ofPartition lam) :=
  if h : (YoungDiagram.ofPartition lam).colLen 0 = 3 ∧
      2 ≤ (YoungDiagram.ofPartition lam).colLen 1 then
    colSuperstandardSwapTwoThree (YoungDiagram.ofPartition lam) h.1 h.2
  else StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)

/-- The base tableau `alphaTwoTableau lam` is always admissible (`IsAdmissible`). -/
theorem isAdmissible_alphaTwoTableau {n : ℕ} (lam : n.Partition) :
    IsAdmissible (alphaTwoTableau lam) := by
  unfold alphaTwoTableau; split_ifs with h
  · exact isAdmissible_colSuperstandardSwapTwoThree _ h.1 h.2
  · exact isAdmissible_colSuperstandard _

private noncomputable def alphaTwoColoring_h2 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam)
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hcol0 : μ.colLen 0 = 2) :
    AlphaColoring α lam (hμ ▸ StandardYoungTableau.colSuperstandard μ) := by
  obtain ⟨_, _, hsum, hle⟩ := two_part_facts hα
  have hlens := rowLens_of_two_parts μ hcol0
  have hcard : μ.card = n := hμ ▸ YoungDiagram.card_ofPartition lam
  have hsum_rows : μ.rowLen 0 + μ.rowLen 1 = n := by
    have hsc := YoungDiagram.sum_rowLens_eq_card μ
    rw [hlens, List.sum_cons, List.sum_singleton, hcard] at hsc
    exact hsc
  have hbd := boundingColBound_le_of_alpha_two hα hBox ha₂; rw [← hμ] at hbd
  have hw1 : 2 ≤ μ.rowLen 1 := by omega
  have hw2 : 2 ≤ μ.rowLen 0 := by have := μ.rowLen_anti 0 1 (Nat.zero_le 1); omega
  have hcol1 : μ.colLen 1 = 2 := by
    have := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 1)); omega
  let u₀ : ↥μ.cells := cell 0 0 (by omega); let u₁ : ↥μ.cells := cell 1 0 (by omega)
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg (·.1.1) h; simp [u₀, u₁] at this
  let R : Finset ↥μ.cells := {u₀, u₁}; set S : Finset ↥μ.cells := Rᶜ; have hS : S = Rᶜ := rfl
  have hfull : ∀ k, 1 ≤ k → k ≤ μ.rowLen 0 - 1 → ∀ (r : ℕ) (hr : r < μ.colLen k),
      cell r k hr ∈ S := fun k hk _ r hr ↦ not_mem_pair (Or.inr (by omega)) (Or.inr (by omega))
  have hcol0_nil : colorColCells μ S 0 = [] := cCol_nil fun r hr hSm ↦ by
    obtain ⟨h0, h1⟩ := of_mem_pair_compl hSm; simp only [cell_val] at h0 h1; omega
  have hne1 : colorColCells μ S 1 ≠ [] := cCol_ne_nil_full (hfull 1 le_rfl (by omega)) (by omega)
  have hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 →
      colReverse (StandardYoungTableau.colSuperstandard μ).toTableau u <
        colReverse (StandardYoungTableau.colSuperstandard μ).toTableau v :=
    fun _ _ _ _ h ↦ colReverse_colSuperstandard_lt_of_snd_lt h
  obtain ⟨hp0, hp1⟩ := colorCellCycle_inv_pair hu01
  have hpred0 : ∀ i (hi : i < 2), ((colorCellCycle μ R)⁻¹ (cell i 0 (by omega))).1 = (1 - i, 0) :=
    fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      [exact congrArg Subtype.val hp0; exact congrArg Subtype.val hp1]
  have hcR : ∀ {r} (hr : r < μ.colLen 0), cell r 0 hr ∈ R := fun {r} hr ↦ by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      [exact mem_pair_l u₀ u₁; exact mem_pair_r u₀ u₁]
  refine mkAlphaColoring μ hμ hBox hα R (by rw [Finset.card_pair hu01, ha₂]) ?_ ?_
  · intro i j hi0 hi1 hjlt
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · rw [cpt_red _ (hcR hi0), cpt_blue _ hS (hfull 1 le_rfl (by omega) i hi1)]
      exact colReverse_colSuperstandard_lt_of_snd_lt
        (by rw [hpred0 i (by omega)]
            exact one_le_snd_inv_of_col0_nil hcol0_nil (hfull 1 le_rfl (by omega) i hi1))
    · have hsl1 : IsSlashedCol μ S 1 :=
        isSlashedCol_of_full2 (hfull 1 le_rfl (by omega)) hcol1 hjlt (hfull 2 (by omega) (by omega))
      have hne2 := cCol_ne_nil_full (hfull 2 (by omega) (by omega))
        (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hjlt))
      have hcol2_le : μ.colLen 2 ≤ 2 := by have := μ.colLen_anti 1 2 (by decide); omega
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · have htop1 := colorCellCycle_inv_top_first_of_slashed hsl1
          (fun k hk ↦ by rw [show k = 0 by omega]; exact hcol0_nil)
          (fun k hk hs ↦ by rw [show k = 0 by omega] at hs
                            exact colorColCells_ne_nil_of_slashed hs hcol0_nil)
        rw [get_cCol_full (hfull 1 le_rfl (by omega)) (by omega),
          last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1] at htop1
        have htop2 := colorCellCycle_inv_top_of_prev (show 1 < 2 by decide) hne1 hne2
          (fun _ _ _ ↦ by omega)
        have hlenU1 : (colorUnslashedCells μ S 1).length = 1 := by
          rw [len_cUnsl_full (hfull 1 le_rfl (by omega)), ite_t hsl1, hcol1]
        rw [get_cCol_full (hfull 2 (by omega) (by omega)) hi1,
          get_cUnsl_full (hfull 1 le_rfl (by omega))] at htop2
        rw [cpt_blue _ hS (hfull 1 le_rfl (by omega) 0 hi0),
          cpt_blue _ hS (hfull 2 (by omega) (by omega) 0 hi1), htop1, htop2]
        refine pred_fst_lt _ (by simp) (by simp [hlenU1]; omega)
      · have hlt2 : 1 < μ.colLen 2 := hi1
        have hcol2_eq : μ.colLen (1 + 1) = μ.colLen 1 := by
          change μ.colLen 2 = μ.colLen 1; omega
        rw [cpt_blue _ hS (hfull 1 le_rfl (by omega) 1 hi0),
          cpt_blue _ hS (hfull 2 (by omega) (by omega) 1 hi1)]
        have hlast1 : cell 1 1 hi0 =
            (colorColCells μ S 1).getLast (colorColCells_ne_nil_of_slashed hsl1) := by
          rw [last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1]
          exact cell_congr (by omega) rfl
        simpa only [show μ.colLen 1 - 1 = 1 by omega] using blue_last_slashed_lt_next
          (StandardYoungTableau.colSuperstandard μ) hQ hsl1 hcol2_eq
          (hfull 2 (by omega) (by omega)) (by omega) (by omega) (hfull 1 le_rfl (by omega) 1 hi0)
          hlast1
    · rw [cpt_blue _ hS (hfull j (by omega) (by omega) i hi0),
        cpt_blue _ hS (hfull (j + 1) (by omega) (by omega) i hi1)]
      exact blueBlock_row_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
        ⟨1, by omega, hne1⟩ (by omega) (by omega) hi1
  · intro i₁ i₂ j hi hi₁ hi₂ hjlt
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
    · rw [cpt_red _ (hcR hi₁), cpt_red _ (hcR hi₂)]
      exact pred_fst_lt _ (by rw [hpred0 i₁ (by omega), hpred0 i₂ (by omega)])
        (by rw [hpred0 i₁ (by omega), hpred0 i₂ (by omega)]; dsimp only; omega)
    · obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ i₂ = 1 := by omega
      by_cases hw2_eq : μ.rowLen 0 = 2
      · have hSeq : S = {cell 0 1 (by omega), cell 1 1 (by omega)} := by
          refine compl_pair_eq
            (fun h ↦ by simp only [R, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
              Prod.ext_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩ <;> simp [u₀, u₁] at h')
            (fun h ↦ by simp only [R, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
              Prod.ext_iff] at h; rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [u₀, u₁] at h')
            fun ⟨⟨cr, cj⟩, hc⟩ hcR ↦ ?_
          have hcj := YoungDiagram.mem_iff_lt_rowLen.mp hc
          have hcr := YoungDiagram.mem_iff_lt_colLen.mp hc
          have := μ.rowLen_anti 0 cr (Nat.zero_le _); have := μ.colLen_anti 0 cj (Nat.zero_le _)
          have hcj1 : cj = 1 := by
            by_contra hc1; obtain rfl : cj = 0 := by omega
            rcases (by omega : cr = 0 ∨ cr = 1) with rfl | rfl
            · exact hcR (mem_pair_l u₀ u₁)
            · exact hcR (mem_pair_r u₀ u₁)
          subst hcj1; rcases (by omega : cr = 0 ∨ cr = 1) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hne01 : (cell 0 1 (by omega) : ↥μ.cells) ≠ cell 1 1 (by omega) := fun h ↦ by
          have := congrArg (·.1.1) h; simp at this
        obtain ⟨hp0', hp1'⟩ := colorCellCycle_inv_pair hne01
        rw [cpt_blue _ hS (hfull 1 le_rfl (by omega) 0 hi₁),
          cpt_blue _ hS (hfull 1 le_rfl (by omega) 1 hi₂), hSeq, hp0', hp1']
        exact pred_fst_lt _ rfl (by simp)
      · have hsl1 : IsSlashedCol μ S 1 := isSlashedCol_of_full2 (hfull 1 le_rfl (by omega))
          hcol1 (by omega) (hfull 2 (by omega) (by omega))
        have htop1 := colorCellCycle_inv_top_first_of_slashed hsl1
          (fun k hk ↦ by rw [show k = 0 by omega]; exact hcol0_nil)
          (fun k hk hs ↦ by rw [show k = 0 by omega] at hs
                            exact colorColCells_ne_nil_of_slashed hs hcol0_nil)
        rw [get_cCol_full (hfull 1 le_rfl (by omega)) (by omega),
          last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1] at htop1
        have hlt1 := snd_lt_colorCellCycle_inv_slashed hsl1
        rw [last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1] at hlt1
        rw [cpt_blue _ hS (hfull 1 le_rfl (by omega) 0 hi₁),
          cpt_blue _ hS (hfull 1 le_rfl (by omega) 1 hi₂), htop1,
          cell_congr (show 1 = μ.colLen 1 - 1 by omega) rfl (h₂ := by omega)]
        exact colReverse_colSuperstandard_lt_of_snd_lt (by simpa [hcol1] using hlt1)
    · rw [cpt_blue _ hS (hfull j (by omega) (by omega) i₁ hi₁),
        cpt_blue _ hS (hfull j (by omega) (by omega) i₂ hi₂)]
      exact blueBlock_col_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
        ⟨1, by omega, hne1⟩ (by omega) (by omega) hi hi₂

private noncomputable def alphaTwoColoring_h4 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam)
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (h : ℕ) (hcol0 : μ.colLen 0 = h) (hh4 : 4 ≤ h) :
    AlphaColoring α lam (hμ ▸ StandardYoungTableau.colSuperstandard μ) := by
  set r₁ := h / 2 - 1; set r₂ := h / 2
  have hrp : r₁ + 1 = r₂ ∧ r₂ + 1 ≤ h ∧ 1 ≤ r₁ ∧ (h - 3 + 1) / 2 = r₁ := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd h <;> omega
  let u₁ : ↥μ.cells := cell r₁ 0 (by omega); let u₂ : ↥μ.cells := cell r₂ 0 (by omega)
  have hu12 : u₁ ≠ u₂ := fun hc ↦ by have := congrArg (·.1.1) hc; simp [u₁, u₂] at this; omega
  let R : Finset ↥μ.cells := {u₁, u₂}; set S : Finset ↥μ.cells := Rᶜ; have hS : S = Rᶜ := rfl
  let L₀ : List ↥μ.cells :=
    (List.finRange r₁).map (fun i ↦ cell i.val 0 (by have := i.isLt; omega)) ++
    (List.finRange (h - 2 - r₁)).map
      (fun i ↦ cell (i.val + (r₁ + 2)) 0 (by have := i.isLt; omega))
  have hcol0_eq : colorColCells μ S 0 = L₀ := by
    refine cCol_eq_of_pw (List.pairwise_append.mpr
      ⟨List.pairwise_map.mpr ((List.pairwise_lt_finRange r₁).imp fun h ↦ Fin.lt_def.mp h),
       List.pairwise_map.mpr ((List.pairwise_lt_finRange (h - 2 - r₁)).imp fun h ↦ by
         have := Fin.lt_def.mp h; simp; omega),
       fun a ha b hb ↦ by
         rw [List.mem_map] at ha hb; obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb
         have := x.isLt; simp; omega⟩) fun c ↦ ?_
    simp only [L₀, List.mem_append, List.mem_map, List.mem_finRange]
    refine ⟨?_, fun ⟨hcS, hc0⟩ ↦ ?_⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;>
        exact ⟨not_mem_pair (Or.inl (by have := i.isLt; omega))
          (Or.inl (by have := i.isLt; omega)), rfl⟩
    · obtain ⟨h1, h2⟩ := of_mem_pair_compl hcS
      have hlt : c.1.1 < h := by
        have := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
        rwa [hc0, hcol0] at this
      rcases (by omega : c.1.1 < r₁ ∨ r₂ < c.1.1) with hr | hr
      · exact Or.inl ⟨⟨c.1.1, hr⟩, trivial, Subtype.ext (Prod.ext rfl hc0.symm)⟩
      · exact Or.inr ⟨⟨c.1.1 - (r₁ + 2), by omega⟩, trivial,
          Subtype.ext (Prod.ext (by simp only [cell_val]; omega) hc0.symm)⟩
  have hcol0_len : (colorColCells μ S 0).length = h - 2 := by rw [hcol0_eq]; simp [L₀]; omega
  have hcol0_get : ∀ i (hi : i < (colorColCells μ S 0).length), (colorColCells μ S 0)[i]'hi =
      cell (if i < r₁ then i else i + 2) 0 (by split_ifs <;> omega) := fun i hi ↦ by
    have hi2 : i < L₀.length := by simp [L₀]; omega
    have hfst : ((colorColCells μ S 0)[i]'hi).1.1 = if i < r₁ then i else i + 2 := by
      have hopt := congrArg (·[i]?) hcol0_eq
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, Option.some.injEq] at hopt
      rw [hopt]; split_ifs with hlt
      · rw [List.getElem_append_left (by
            simp only [List.length_map, List.length_finRange]; exact hlt),
          List.getElem_map, List.getElem_finRange]; rfl
      · rw [List.getElem_append_right (by
            simp only [List.length_map, List.length_finRange]; omega),
          List.getElem_map, List.getElem_finRange]
        simp only [cell_val, Fin.val_cast, List.length_map, List.length_finRange]; omega
    exact Subtype.ext (Prod.ext hfst (mem_colorColCells.mp (List.getElem_mem hi)).2)
  have hcol0_ne : colorColCells μ S 0 ≠ [] := fun hn ↦ by
    have := congrArg List.length hn; simp [hcol0_len] at this; omega
  have hcol0_last : (colorColCells μ S 0).getLast hcol0_ne = cell (h - 1) 0 (by omega) := by
    rw [List.getLast_eq_getElem, hcol0_get]
    exact Subtype.ext (Prod.ext (by simp only [cell_val]; rw [hcol0_len]; split_ifs <;> omega) rfl)
  obtain ⟨hp_u1, hp_u2⟩ := colorCellCycle_inv_pair hu12
  by_cases hw1 : μ.rowLen 0 = 1
  · obtain ⟨hparts, hcard, hsum, hle⟩ := two_part_facts hα
    have hhn : h = n := by
      have hs := sum_colLen_eq_card μ
      rw [hw1, Finset.sum_range_one, hcol0, hμ, YoungDiagram.card_ofPartition] at hs; exact hs
    have hbd := (mem_boundingBox_iff.mp hBox).1
    rw [boundingRowBound_apply, hcard, hparts, ha₂, ← hμ, hcol0] at hbd
    have h1nmem : (1 : ℕ) ∉ (↑([a₁, 2] : List ℕ) : Multiset ℕ) := by
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hcnt2 : (↑([a₁, 2] : List ℕ) : Multiset ℕ).count 2 = if a₁ = 2 then 2 else 1 := by
      by_cases ha1 : a₁ = 2 <;> simp [Multiset.coe_count, ha1]
    have hh4_eq : h = 4 := by rw [ite_f h1nmem, hcnt2] at hbd; split_ifs at hbd <;> omega
    have hr1_1 : r₁ = 1 := by dsimp [r₁]; omega
    have hr2_2 : r₂ = 2 := by dsimp [r₂]; omega
    have hSeq : S = {cell 0 0 (by omega), cell 3 0 (by omega)} := by
      refine compl_pair_eq
        (fun hc ↦ by simp only [R, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.ext_iff] at hc; rcases hc with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [u₁, u₂, hr1_1,
            hr2_2] at h')
        (fun hc ↦ by simp only [R, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.ext_iff] at hc; rcases hc with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [u₁, u₂, hr1_1,
            hr2_2] at h')
        fun ⟨⟨cr, cj⟩, hc⟩ hcR ↦ ?_
      have hcj := YoungDiagram.mem_iff_lt_rowLen.mp hc; have hcr :=
        YoungDiagram.mem_iff_lt_colLen.mp hc
      have := μ.rowLen_anti 0 cr (Nat.zero_le _)
      obtain rfl : cj = 0 := by omega
      rcases (by omega : cr = 0 ∨ cr = 1 ∨ cr = 2 ∨ cr = 3) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (show (⟨(1, 0), hc⟩ : ↥μ.cells) ∈ R by
          rw [show (⟨(1, 0), hc⟩ : ↥μ.cells) = u₁ from Subtype.ext (Prod.ext hr1_1.symm rfl)]
          exact mem_pair_l u₁ u₂) hcR
      · exact absurd (show (⟨(2, 0), hc⟩ : ↥μ.cells) ∈ R by
          rw [show (⟨(2, 0), hc⟩ : ↥μ.cells) = u₂ from Subtype.ext (Prod.ext hr2_2.symm rfl)]
          exact mem_pair_r u₁ u₂) hcR
      · exact Or.inr rfl
    have hne03 : (cell 0 0 (by omega) : ↥μ.cells) ≠ cell 3 0 (by omega) := fun hc ↦ by
      have := congrArg (·.1.1) hc; simp at this
    obtain ⟨hp0, hp3⟩ := colorCellCycle_inv_pair hne03
    have hpred : ∀ r (hr : r < 4),
        ((colorCellCycle μ (colorFiber μ (redCellsColor R)
          (redCellsColor R (cell r 0 (by omega)))))⁻¹ (cell r 0 (by omega))).1 = (3 - r, 0) := by
      intro r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · have h0B : cell 0 0 (by omega) ∈ S := not_mem_pair (Or.inl (by omega)) (Or.inl (by omega))
        rw [redCellsColor_apply, ite_f (Finset.mem_compl.mp h0B), colorFiber_redCellsColor_blue,
          ← hS, hSeq, hp0]; rfl
      · have hceq : cell 1 0 (by omega) = u₁ := cell_congr hr1_1.symm rfl
        rw [redCellsColor_apply, ite_t (by rw [hceq]; exact mem_pair_l u₁ u₂),
          colorFiber_redCellsColor_red, hceq, hp_u1]; simp [u₂, hr2_2]
      · have hceq : cell 2 0 (by omega) = u₂ := cell_congr hr2_2.symm rfl
        rw [redCellsColor_apply, ite_t (by rw [hceq]; exact mem_pair_r u₁ u₂),
          colorFiber_redCellsColor_red, hceq, hp_u2]; simp [u₁, hr1_1]
      · have h3B : cell 3 0 (by omega) ∈ S := not_mem_pair (Or.inl (by omega)) (Or.inl (by omega))
        rw [redCellsColor_apply, ite_f (Finset.mem_compl.mp h3B), colorFiber_redCellsColor_blue,
          ← hS, hSeq, hp3]; rfl
    refine mkAlphaColoring μ hμ hBox hα R (by rw [Finset.card_pair hu12, ha₂]) ?_ ?_
    · intro i j hi0 hi1 hjlt; omega
    · intro i₁ i₂ j hi hi₁ hi₂ hjlt; obtain rfl : j = 0 := by omega
      have h1 := hpred i₁ (by omega); have h2 := hpred i₂ (by omega)
      exact colorPermutedTableau_lt_of_pred_same_col_lt _ (by rw [h1, h2]) (by rw [h1, h2]; omega)
  · have hw2 : 2 ≤ μ.rowLen 0 := by
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
      omega
    have hfull : ∀ k, 1 ≤ k → k ≤ μ.rowLen 0 - 1 → ∀ (r : ℕ) (hr : r < μ.colLen k),
        cell r k hr ∈ S := fun k hk _ r hr ↦ not_mem_pair (Or.inr (by omega)) (Or.inr (by omega))
    have hne1 : colorColCells μ S 1 ≠ [] := cCol_ne_nil_full (hfull 1 le_rfl (by omega))
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
    have hsl0 : IsSlashedCol μ S 0 := isSlashedCol_iff.mpr ⟨by omega, 1, Nat.zero_lt_one, hne1⟩
    have hU0_len : (colorUnslashedCells μ S 0).length = h - 3 := by
      rw [colorUnslashedCells_def, ite_t hsl0, List.length_dropLast, hcol0_len]; omega
    have hU0_get : ∀ i (hi : i < (colorUnslashedCells μ S 0).length),
        (colorUnslashedCells μ S 0)[i]'hi =
          cell (if i < r₁ then i else i + 2) 0 (by split_ifs <;> omega) := fun i hi ↦ by
      have h1 : (colorUnslashedCells μ S 0)[i]'hi =
          (colorColCells μ S 0)[i]'(by rw [hcol0_len]; omega) := by
        simp only [colorUnslashedCells_def, ite_t hsl0]; exact List.getElem_dropLast _
      rw [h1, hcol0_get]
    let predRow : ℕ → ℕ := fun r ↦
      if r < r₁ then h - 1 - r else if r = r₁ then r₂ else if r = r₂ then r₁ else h - 2 - r
    have hpred0 : ∀ r (hr : r < h - 1),
        ((colorCellCycle μ (colorFiber μ (redCellsColor R)
          (redCellsColor R (cell r 0 (by omega)))))⁻¹ (cell r 0 (by omega))).1 =
          (predRow r, 0) := fun r hr ↦ by
      rcases (by omega : r < r₁ ∨ r = r₁ ∨ r = r₂ ∨ r₂ < r) with hlt | rfl | rfl | hgt
      · have hcB : cell r 0 (by omega) ∈ S := not_mem_pair (Or.inl (by omega)) (Or.inl (by omega))
        rw [redCellsColor_apply, ite_f (Finset.mem_compl.mp hcB), colorFiber_redCellsColor_blue,
          ← hS]
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · have htour_ne : colorTour μ S ≠ [] := fun ht ↦ by
            have := mem_colorTour.mpr hcB; rw [ht] at this; simp at this
          have htop := colorCellCycle_inv_top_first hcol0_ne
            (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) htour_ne
          have hC0 : (colorColCells μ S 0)[0]'(by rw [hcol0_len]; omega) = cell 0 0 (by omega) := by
            rw [hcol0_get 0 (by omega)]; exact cell_congr (ite_t (by omega)) rfl
          have hlast := getLast_colorTour_of_first_slashed hsl0
            (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) htour_ne
          rw [hC0] at htop; rw [htop, hlast, hcol0_last]; simp [predRow, hlt]
        · have hiU : r < (colorUnslashedCells μ S 0).length := by omega
          have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hrpos hiU
          have hUlt : (colorUnslashedCells μ S 0)[r]'hiU = cell r 0 (by omega) := by
            rw [hU0_get r hiU]; exact cell_congr (ite_t hlt) rfl
          rw [hUlt, hU0_get _ (spiralPredIndex_lt hrpos hiU)] at hinv; rw [hinv]
          simp only [predRow, ite_t hlt, hU0_len, spiralPredIndex_apply, hrp.2.2.2, cell_val,
            Prod.mk.injEq, and_true]
          split_ifs <;> omega
      · rw [redCellsColor_apply, ite_t (mem_pair_l u₁ u₂), colorFiber_redCellsColor_red,
          show cell r₁ 0 (by omega) = u₁ from rfl, hp_u1]
        simp [u₂, predRow]
      · rw [redCellsColor_apply, ite_t (mem_pair_r u₁ u₂), colorFiber_redCellsColor_red,
          show cell r₂ 0 (by omega) = u₂ from rfl, hp_u2]
        simp only [u₁, predRow, cell_val, Prod.mk.injEq, and_true]
        split_ifs <;> omega
      · have hcB : cell r 0 (by omega) ∈ S := not_mem_pair (Or.inl (by omega)) (Or.inl (by omega))
        rw [redCellsColor_apply, ite_f (Finset.mem_compl.mp hcB), colorFiber_redCellsColor_blue,
          ← hS]
        have hi_pos : 0 < r - 2 := by omega
        have hiU : r - 2 < (colorUnslashedCells μ S 0).length := by omega
        have hinv := colorCellCycle_inv_unslashed_pos (μ := μ) (S := S) hi_pos hiU
        have hUge : (colorUnslashedCells μ S 0)[r - 2]'hiU = cell r 0 (by omega) := by
          rw [hU0_get (r - 2) hiU]
          exact cell_congr (by rw [ite_f (by omega)]; omega) rfl
        rw [hUge, hU0_get _ (spiralPredIndex_lt hi_pos hiU)] at hinv; rw [hinv]
        simp only [predRow, ite_f (by omega : ¬ r < r₁), ite_f (by omega : r ≠ r₁),
          ite_f (by omega : r ≠ r₂), hU0_len, spiralPredIndex_apply, hrp.2.2.2, cell_val,
          Prod.mk.injEq, and_true]
        split_ifs <;> omega
    have hpredRow_anti : ∀ a b, a < b → b < h - 1 → predRow b < predRow a := fun a b h₁₂ hb ↦ by
      dsimp only [predRow]; split_ifs <;> omega
    have hQ : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 →
        colReverse (StandardYoungTableau.colSuperstandard μ).toTableau u <
          colReverse (StandardYoungTableau.colSuperstandard μ).toTableau v :=
      fun _ _ _ _ hlt ↦ colReverse_colSuperstandard_lt_of_snd_lt hlt
    have hcB : ∀ {r} (hr : r < μ.colLen 0), r ≠ r₁ → r ≠ r₂ → cell r 0 hr ∈ S :=
      fun hr h1 h2 ↦ not_mem_pair (Or.inl h1) (Or.inl h2)
    have hinv0_blue : ∀ {r} (hr : r < μ.colLen 0) (h1 : r ≠ r₁) (h2 : r ≠ r₂) (hlt : r < h - 1),
        ((colorCellCycle μ S)⁻¹ (cell r 0 hr)).1 = (predRow r, 0) := fun {r} hr h1 h2 hlt ↦ by
      simpa [redCellsColor_apply, Finset.mem_compl.mp (hcB hr h1 h2), colorFiber_redCellsColor_blue]
        using hpred0 r hlt
    refine mkAlphaColoring μ hμ hBox hα R (by rw [Finset.card_pair hu12, ha₂]) ?_ ?_
    · intro i j hi0 hi1 hjlt
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have htop1 := colorCellCycle_inv_top_of_prev Nat.zero_lt_one hcol0_ne hne1
            (fun _ hk₁ hk₂ ↦ by omega)
          have hhalf0 : (colorUnslashedCells μ S 0).length / 2 <
              (colorUnslashedCells μ S 0).length := Nat.div_lt_self (by omega) (by decide)
          rw [get_cCol_full (hfull 1 le_rfl (by omega)) hi1, hU0_get _ hhalf0] at htop1
          rw [cpt_blue _ hS (hcB hi0 (by omega) (by omega)),
            cpt_blue _ hS (hfull 1 le_rfl (by omega) 0 hi1)]
          have hp0' := hinv0_blue hi0 (by omega) (by omega) (by omega)
          refine pred_fst_lt _ (by rw [hp0', htop1]; rfl) ?_
          rw [hp0', htop1]; simp only [predRow, ite_t (by omega : 0 < r₁), cell_val, hU0_len]
          obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd h <;> split_ifs <;> omega
        · by_cases hibot : i = h - 1
          · have hcol1_eq : μ.colLen (0 + 1) = μ.colLen 0 := by
              have hmem : (i, 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi1
              have := YoungDiagram.mem_iff_lt_colLen.mp hmem
              change μ.colLen 1 = μ.colLen 0
              have := μ.colLen_anti 0 1 (Nat.zero_le 1); omega
            have hc0S := hcB hi0 (by omega) (by omega)
            have hc0_eq : cell i 0 hi0 = cell (h - 1) 0 (by omega) := cell_congr hibot rfl
            rw [cpt_blue _ hS hc0S, cpt_blue _ hS (hfull 1 le_rfl (by omega) i hi1)]
            refine (blue_last_slashed_lt_next (StandardYoungTableau.colSuperstandard μ) hQ hsl0
              hcol1_eq (hfull 1 le_rfl (by omega)) (by omega) (by omega) hc0S
              (by rw [hcol0_last]; exact hc0_eq)).trans_eq ?_
            exact congrArg (fun x ↦ colReverse _ ((colorCellCycle μ S)⁻¹ x))
              (cell_congr (by omega) rfl)
          · by_cases hi_r1 : i = r₁
            · rw [cpt_red _ (by rw [cell_congr hi_r1 rfl]; exact mem_pair_l u₁ u₂),
                cpt_blue _ hS (hfull 1 le_rfl (by omega) i hi1)]
              refine colReverse_colSuperstandard_lt_of_snd_lt ?_
              rw [show cell i 0 hi0 = u₁ from cell_congr hi_r1 rfl, hp_u1]
              exact blue_pred_ge_pos (hfull 1 le_rfl (by omega)) hipos hi1
            · by_cases hi_r2 : i = r₂
              · rw [cpt_red _ (by rw [cell_congr hi_r2 rfl]; exact mem_pair_r u₁ u₂),
                  cpt_blue _ hS (hfull 1 le_rfl (by omega) i hi1)]
                refine colReverse_colSuperstandard_lt_of_snd_lt ?_
                rw [show cell i 0 hi0 = u₂ from cell_congr hi_r2 rfl, hp_u2]
                exact blue_pred_ge_pos (hfull 1 le_rfl (by omega)) hipos hi1
              · have hciB := hcB hi0 hi_r1 hi_r2
                rw [cpt_blue _ hS hciB, cpt_blue _ hS (hfull 1 le_rfl (by omega) i hi1)]
                refine colReverse_colSuperstandard_lt_of_snd_lt ?_
                rw [hinv0_blue hi0 hi_r1 hi_r2 (by omega)]
                exact blue_pred_ge_pos (hfull 1 le_rfl (by omega)) hipos hi1
      · rw [cpt_blue _ hS (hfull j hjpos (by omega) i hi0),
          cpt_blue _ hS (hfull (j + 1) (by omega) (by omega) i hi1)]
        exact blueBlock_row_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
          ⟨0, hjpos, hcol0_ne⟩ hjpos (by omega) hi1
    · intro i₁ i₂ j hi hi₁ hi₂ hjlt
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · by_cases hi2bot : i₂ = h - 1
        · have hlt2 := snd_lt_colorCellCycle_inv_slashed hsl0; rw [hcol0_last] at hlt2
          have hci2B := hcB hi₂ (by omega) (by omega)
          by_cases hi1_r1 : i₁ = r₁
          · rw [cpt_red _ (by rw [cell_congr hi1_r1 rfl]; exact mem_pair_l u₁ u₂),
              cpt_blue _ hS hci2B]
            refine colReverse_colSuperstandard_lt_of_snd_lt ?_
            rw [show cell i₁ 0 hi₁ = u₁ from cell_congr hi1_r1 rfl, hp_u1, cell_congr hi2bot rfl]
            exact hlt2
          · by_cases hi1_r2 : i₁ = r₂
            · rw [cpt_red _ (by rw [cell_congr hi1_r2 rfl]; exact mem_pair_r u₁ u₂),
                cpt_blue _ hS hci2B]
              refine colReverse_colSuperstandard_lt_of_snd_lt ?_
              rw [show cell i₁ 0 hi₁ = u₂ from cell_congr hi1_r2 rfl, hp_u2, cell_congr hi2bot rfl]
              exact hlt2
            · have hci1B := hcB hi₁ hi1_r1 hi1_r2
              rw [cpt_blue _ hS hci1B, cpt_blue _ hS hci2B]
              refine colReverse_colSuperstandard_lt_of_snd_lt ?_
              rw [hinv0_blue hi₁ hi1_r1 hi1_r2 (by omega), cell_congr hi2bot rfl]
              exact hlt2
        · refine colorPermutedTableau_lt_of_pred_same_col_lt _
            (by rw [hpred0 i₁ (by omega), hpred0 i₂ (by omega)])
            (by rw [hpred0 i₁ (by omega), hpred0 i₂ (by omega)]
                exact hpredRow_anti i₁ i₂ hi (by omega))
      · rw [cpt_blue _ hS (hfull j hjpos (by omega) i₁ hi₁),
          cpt_blue _ hS (hfull j hjpos (by omega) i₂ hi₂)]
        exact blueBlock_col_strict (StandardYoungTableau.colSuperstandard μ) hQ hfull
          ⟨0, hjpos, hcol0_ne⟩ hjpos (by omega) hi hi₂

private noncomputable def alphaTwoColoring_h3_col1 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam)
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ))
    (hcol0 : μ.colLen 0 = 3) (hcol1 : μ.colLen 1 = 1) :
    AlphaColoring α lam (hμ ▸ StandardYoungTableau.colSuperstandard μ) := by
  have hlens := rowLens_of_three_parts μ hcol0
  have hrow1_lt : μ.rowLen 1 = 1 := by
    have hlt2 : ¬ (1, 1) ∈ μ := fun h ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp h; omega
    have hle : μ.rowLen 1 ≤ 1 := by
      by_contra hgt; exact hlt2 (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hpos : 0 < μ.rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    omega
  have hrow2_lt : μ.rowLen 2 = 1 := by
    have := μ.rowLen_anti 1 2 (by decide)
    have hpos : 0 < μ.rowLen 2 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    omega
  have hw3 : 3 ≤ μ.rowLen 0 := by
    obtain ⟨_, _, _, _⟩ := two_part_facts hα; by_contra hlt
    have hw2 : μ.rowLen 0 = 2 := by
      have := (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := 0) (j := 1)).mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 1)); omega
    rw [hw2, hrow1_lt, hrow2_lt] at hlens; exact hne211 (parts_eq_of_rowLens (hμ ▸ hlens))
  let u₀ : ↥μ.cells := cell 1 0 (by omega); let u₁ : ↥μ.cells := cell 0 1 (by omega)
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg (·.1.2) h; simp [u₀, u₁] at this
  let R : Finset ↥μ.cells := {u₀, u₁}; set S : Finset ↥μ.cells := Rᶜ; have hS : S = Rᶜ := rfl
  have hcol_k : ∀ k, 2 ≤ k → k < μ.rowLen 0 → μ.colLen k = 1 := fun k hk hkw ↦ by
    have hge := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hkw)
    have hle := μ.colLen_anti 1 k (by omega); omega
  have hcol0_eq : colorColCells μ S 0 = [cell 0 0 (by omega), cell 2 0 (by omega)] := by
    refine cCol_pair Nat.zero_lt_two (not_mem_pair (Or.inl (by decide)) (Or.inr (by decide)))
      (not_mem_pair (Or.inl (by decide)) (Or.inr (by decide))) rfl rfl
      fun ⟨⟨cr, cj⟩, hc⟩ hcS hcj ↦ ?_
    obtain ⟨h0, h1⟩ := of_mem_pair_compl hcS; dsimp only at h0 h1
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp hc; dsimp only at hcj; subst hcj
    rcases (by omega : cr = 0 ∨ cr = 2) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcol1_eq : colorColCells μ S 1 = [] := cCol_nil fun r hr hSm ↦ by
    obtain ⟨_, h1⟩ := of_mem_pair_compl hSm; simp only [cell_val] at h1; omega
  have hfull : ∀ k, 2 ≤ k → k ≤ μ.rowLen 0 - 1 → ∀ (r : ℕ) (hr : r < μ.colLen k),
      cell r k hr ∈ S := fun k hk _ r hr ↦ not_mem_pair (Or.inr (by omega)) (Or.inr (by omega))
  have hright : ∀ k > μ.rowLen 0 - 1, colorColCells μ S k = [] :=
    fun k hk ↦ colorColCells_eq_nil_of_le (by omega)
  have hne2 : colorColCells μ S 2 ≠ [] := cCol_ne_nil_full (hfull 2 le_rfl (by omega))
    (by rw [hcol_k 2 le_rfl (by omega)]; omega)
  have hsl0 : IsSlashedCol μ S 0 := isSlashedCol_iff.mpr ⟨by simp [hcol0_eq], 2, by omega, hne2⟩
  have hU0_eq : colorUnslashedCells μ S 0 = [cell 0 0 (by omega)] := by
    simp [colorUnslashedCells_def, hsl0, hcol0_eq]
  have h2_pred : (colorCellCycle μ S)⁻¹ (cell 0 2 (by rw [hcol_k 2 le_rfl hw3]; omega)) =
      cell 0 0 (by omega) := by
    have hinv := colorCellCycle_inv_top_of_prev (show 0 < 2 by decide) (by simp [hcol0_eq]) hne2
      (fun k hk₁ hk₂ ↦ by rw [show k = 1 by omega]; exact hcol1_eq)
    rw [get_cCol_full (hfull 2 le_rfl (by omega)) (by rw [hcol_k 2 le_rfl hw3]; omega)] at hinv
    simpa [hU0_eq] using hinv
  have htour_head : ∀ j (hj3 : 3 ≤ j) (hjw : j < μ.rowLen 0),
      (colorCellCycle μ S)⁻¹ (cell 0 j (by rw [hcol_k j (by omega) hjw]; omega)) =
        cell 0 (j - 1) (by rw [hcol_k (j - 1) (by omega) (by omega)]; omega) := fun j hj3 hjw ↦ by
    have hnej := cCol_ne_nil_full (hfull j (by omega) (by omega))
      (by rw [hcol_k j (by omega) hjw]; omega)
    have hjprev := cCol_ne_nil_full (hfull (j - 1) (by omega) (by omega))
      (by rw [hcol_k (j - 1) (by omega) (by omega)]; omega)
    have hinv := colorCellCycle_inv_top_of_prev (show j - 1 < j by omega) hjprev hnej
      (fun _ _ _ ↦ by omega)
    have hnoSl : ¬ IsSlashedCol μ S (j - 1) := fun h ↦ by
      obtain ⟨h2, _⟩ := isSlashedCol_iff.mp h
      rw [len_cCol_full (hfull (j - 1) (by omega) (by omega)),
        hcol_k (j - 1) (by omega) (by omega)] at h2; omega
    have hU_prev : (colorUnslashedCells μ S (j - 1)).length = 1 := by
      rw [len_cUnsl_full (hfull (j - 1) (by omega) (by omega)), ite_f hnoSl,
        hcol_k (j - 1) (by omega) (by omega)]
    rw [get_cCol_full (hfull j (by omega) (by omega)) (by rw [hcol_k j (by omega) hjw]; omega),
      get_cUnsl_full (hfull (j - 1) (by omega) (by omega))] at hinv
    simpa [hU_prev] using hinv
  have h20_pred : (colorCellCycle μ S)⁻¹ (cell 2 0 (by omega)) =
      cell 0 (μ.rowLen 0 - 1) (by rw [hcol_k (μ.rowLen 0 - 1) (by omega) (by omega)]; omega) := by
    have hnoSl : ∀ k > 0, ¬ IsSlashedCol μ S k := fun k hk hs ↦ by
      rcases (by omega : k = 1 ∨ (2 ≤ k ∧ k < μ.rowLen 0) ∨ μ.rowLen 0 ≤ k) with
        rfl | ⟨hk2, hkw⟩ | hge
      · exact colorColCells_ne_nil_of_slashed hs hcol1_eq
      · obtain ⟨h2, _⟩ := isSlashedCol_iff.mp hs
        rw [len_cCol_full (hfull k hk2 (by omega)), hcol_k k hk2 hkw] at h2; omega
      · exact colorColCells_ne_nil_of_slashed hs (colorColCells_eq_nil_of_le hge)
    have hnew := cCol_ne_nil_full (hfull (μ.rowLen 0 - 1) (by omega) (by omega))
      (by rw [hcol_k (μ.rowLen 0 - 1) (by omega) (by omega)]; omega)
    have hinv := (colorCellCycle_inv_slashed hsl0).2 hnew hright hnoSl
    have hUlen : (colorUnslashedCells μ S (μ.rowLen 0 - 1)).length = 1 := by
      rw [len_cUnsl_full (hfull (μ.rowLen 0 - 1) (by omega) (by omega)),
        ite_f (hnoSl (μ.rowLen 0 - 1) (by omega)), hcol_k (μ.rowLen 0 - 1) (by omega) (by omega)]
    rw [get_cUnsl_full (hfull (μ.rowLen 0 - 1) (by omega) (by omega))] at hinv
    simpa [hcol0_eq, hUlen] using hinv
  have h00_pred : (colorCellCycle μ S)⁻¹ (cell 0 0 (by omega)) = cell 2 0 (by omega) := by
    simpa [hcol0_eq] using colorCellCycle_inv_top_first_of_slashed hsl0
      (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
  obtain ⟨hpu0, hpu1⟩ := colorCellCycle_inv_pair hu01
  have hc00B : cell 0 0 (by omega) ∈ S := not_mem_pair (Or.inl (by decide)) (Or.inr (by decide))
  have hc20B : cell 2 0 (by omega) ∈ S := not_mem_pair (Or.inl (by decide)) (Or.inr (by decide))
  refine mkAlphaColoring μ hμ hBox hα R (by rw [Finset.card_pair hu01, ha₂]) ?_ ?_
  · intro i j hi0 hi1 hjlt
    obtain rfl : i = 0 := by
      rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
      · simp only [Nat.zero_add] at hi1; omega
      · have := hcol_k (j + 1) (by omega) hjlt; omega
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3
    · rw [cpt_blue _ hS hc00B, cpt_red _ (mem_pair_r u₀ u₁), h00_pred, hpu1]
      exact pred_fst_lt _ rfl (by simp only [u₀, cell_val]; omega)
    · rw [cpt_red _ (mem_pair_r u₀ u₁),
        cpt_blue _ hS (hfull 2 le_rfl (by omega) 0 hi1), hpu1, h2_pred]
      exact pred_fst_lt _ rfl (by simp only [u₀, cell_val]; omega)
    · rw [cpt_blue _ hS (hfull 2 le_rfl (by omega) 0 hi0),
        cpt_blue _ hS (hfull 3 (by omega) (by omega) 0 hi1), h2_pred,
        htour_head 3 (by omega) hjlt]
      exact colReverse_colSuperstandard_lt_of_snd_lt (by simp)
    · rw [cpt_blue _ hS (hfull j (by omega) (by omega) 0 hi0),
        cpt_blue _ hS (hfull (j + 1) (by omega) (by omega) 0 hi1),
        htour_head j hj3 (by omega), htour_head (j + 1) (by omega) hjlt]
      exact colReverse_colSuperstandard_lt_of_snd_lt (by simp; omega)
  · intro i₁ i₂ j hi hi₁ hi₂ hjlt
    obtain rfl : j = 0 := by
      by_contra hjpos
      rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
      · omega
      · have := hcol_k j hj2 hjlt; omega
    rcases (by omega : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 0 ∧ i₂ = 2) ∨ (i₁ = 1 ∧ i₂ = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cpt_blue _ hS hc00B, cpt_red _ (mem_pair_l u₀ u₁), h00_pred, hpu0]
      exact colReverse_colSuperstandard_lt_of_snd_lt (by simp only [u₁, cell_val]; omega)
    · rw [cpt_blue _ hS hc00B, cpt_blue _ hS hc20B, h00_pred, h20_pred]
      exact colReverse_colSuperstandard_lt_of_snd_lt (by simp; omega)
    · rw [cpt_red _ (mem_pair_l u₀ u₁), cpt_blue _ hS hc20B, hpu0, h20_pred]
      exact colReverse_colSuperstandard_lt_of_snd_lt (by simp only [u₁, cell_val]; omega)

private theorem colReverse_swap23_val {μ : YoungDiagram} (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) (c : ↥μ.cells) :
    (colReverse (colSuperstandardSwapTwoThree μ hcol0 hcol1).toTableau c).val =
      if (colReverseCellsEquiv μ c).1 = (2, 0) then 3
      else if (colReverseCellsEquiv μ c).1 = (0, 1) then 2
      else (StandardYoungTableau.colSuperstandard μ (colReverseCellsEquiv μ c)).val := by
  rw [colReverse_apply, StandardYoungTableau.toTableau_apply,
    colSuperstandardSwapTwoThree_apply_val]

private noncomputable def alphaTwoColoring_h3_col2 {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam)
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ))
    (hcol0 : μ.colLen 0 = 3) (hcol1 : 2 ≤ μ.colLen 1) :
    AlphaColoring α lam (hμ ▸ colSuperstandardSwapTwoThree μ hcol0 hcol1) := by
  set Q := colSuperstandardSwapTwoThree μ hcol0 hcol1
  have hlens := rowLens_of_three_parts μ hcol0
  have hw2 : 2 ≤ μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := 0) (j := 1)).mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hcol1_le : μ.colLen 1 ≤ 3 := by have := μ.colLen_anti 0 1 (Nat.zero_le 1); omega
  let u₀ : ↥μ.cells := cell 0 0 (by omega); let u₂ : ↥μ.cells := cell 2 0 (by omega)
  have hu02 : u₀ ≠ u₂ := fun h ↦ by have := congrArg (·.1.1) h; simp [u₀, u₂] at this
  let R : Finset ↥μ.cells := {u₀, u₂}; set S : Finset ↥μ.cells := Rᶜ; have hS : S = Rᶜ := rfl
  have hcol0_only1 : ∀ {r j} (hm : (r, j) ∈ μ), (⟨(r, j), hm⟩ : ↥μ.cells) ∈ S → j = 0 → r = 1 :=
    fun {r j} hm hS_m hj0 ↦ by
      subst hj0; obtain ⟨h0, h2⟩ := of_mem_pair_compl hS_m
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hm; dsimp only at h0 h2; omega
  have hcol0_eq : colorColCells μ S 0 = [cell 1 0 (by omega)] :=
    cCol_singleton (cell 1 0 (by omega)) (not_mem_pair (Or.inl (by decide)) (Or.inl (by decide)))
      rfl fun ⟨⟨cr, cj⟩, hc⟩ hcS hcj ↦ by
        obtain rfl : cj = 0 := hcj
        obtain rfl : cr = 1 := hcol0_only1 hc hcS rfl; rfl
  have hcol0_ne : colorColCells μ S 0 ≠ [] := by simp [hcol0_eq]
  have hnosl0 : ¬ IsSlashedCol μ S 0 := fun h ↦ by
    obtain ⟨h2, _⟩ := isSlashedCol_iff.mp h; simp [hcol0_eq] at h2
  have hU0_eq : colorUnslashedCells μ S 0 = [cell 1 0 (by omega)] := by
    simp [colorUnslashedCells_def, hnosl0, hcol0_eq]
  have hfull : ∀ k, 1 ≤ k → k ≤ μ.rowLen 0 - 1 → ∀ (r : ℕ) (hr : r < μ.colLen k),
      cell r k hr ∈ S := fun k hk _ r hr ↦ not_mem_pair (Or.inr (by omega)) (Or.inr (by omega))
  have h01 : ((0, 1) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have h01_val : (StandardYoungTableau.colSuperstandard μ ⟨(0, 1), h01⟩).val = 3 := by
    rw [StandardYoungTableau.colSuperstandard_apply_val]
    simp [YoungDiagram.readingIndex_one_zero, YoungDiagram.rowLen_transpose, hcol0]
  have hQ_gt3 : ∀ {r j} (hm : (r, j) ∈ μ), 1 ≤ j → (r, j) ≠ (μ.colLen 1 - 1, 1) →
      3 < (colReverse Q.toTableau ⟨(r, j), hm⟩).val ∧
        (colReverse Q.toTableau ⟨(r, j), hm⟩).val =
          (StandardYoungTableau.colSuperstandard μ (colReverseCellsEquiv μ ⟨(r, j), hm⟩)).val :=
    fun {r j} hm hj1 hne_top1 ↦ by
      rw [colReverse_swap23_val]
      set cu := colReverseCellsEquiv μ ⟨(r, j), hm⟩
      have hcu_f : cu.1 = (μ.colLen j - 1 - r, j) :=
        congrArg Subtype.val (colReverseCellsEquiv_apply μ ⟨(r, j), hm⟩)
      have hnot20 : cu.1 ≠ (2, 0) := fun h ↦ by
        have h2 := congrArg Prod.snd (hcu_f.symm.trans h); simp at h2; omega
      have hnot01 : cu.1 ≠ (0, 1) := fun h ↦ hne_top1 <| by
        have hp := hcu_f.symm.trans h; have hj_eq : j = 1 := congrArg Prod.snd hp
        have hlt1 := YoungDiagram.mem_iff_lt_colLen.mp hm; rw [hj_eq] at hlt1
        have h1 := congrArg Prod.fst hp; simp [hj_eq] at h1
        exact Prod.ext (by omega) hj_eq
      rw [ite_f hnot20, ite_f hnot01]; refine ⟨?_, rfl⟩
      rcases (by rw [hcu_f]; omega : cu.1.2 = 1 ∨ 2 ≤ cu.1.2) with hc1 | hc2
      · have hcu_r : 0 < cu.1.1 := by by_contra h0; exact hnot01 (Prod.ext (by omega) hc1)
        have hlt2 := Fin.lt_def.mp ((StandardYoungTableau.colSuperstandard μ).col_strict hcu_r
          (show (cu.1.1, 1) ∈ μ by rw [← hc1]; exact cu.2))
        have hcu_eq : cu = ⟨(cu.1.1, 1), by rw [← hc1]; exact cu.2⟩ :=
          Subtype.ext (Prod.ext rfl hc1)
        rw [show StandardYoungTableau.colSuperstandard μ ⟨(0, 1), _⟩ =
          StandardYoungTableau.colSuperstandard μ ⟨(0, 1), h01⟩ from rfl, ← hcu_eq] at hlt2
        omega
      · have hlt2 := Fin.lt_def.mp (colSuperstandard_lt_of_snd_lt
          (c₁ := ⟨(0, 1), h01⟩) (c₂ := cu) (by simp; omega))
        omega
  have hQ_col0_rev : (colReverse Q.toTableau (cell 0 0 (by omega))).val = 3 ∧
      (colReverse Q.toTableau (cell 1 0 (by omega))).val = 1 ∧
      (colReverse Q.toTableau (cell 2 0 (by omega))).val = 0 := by
    have hr0 : (colReverseCellsEquiv μ (cell 0 0 (by omega))).1 = (2, 0) :=
      by rw [colReverseCellsEquiv_apply]; simp [hcol0]
    have hr1 : (colReverseCellsEquiv μ (cell 1 0 (by omega))).1 = (1, 0) :=
      by rw [colReverseCellsEquiv_apply]; simp [hcol0]
    have hr2 : (colReverseCellsEquiv μ (cell 2 0 (by omega))).1 = (0, 0) :=
      by rw [colReverseCellsEquiv_apply]; simp [hcol0]
    refine ⟨by rw [colReverse_swap23_val, hr0]; simp, ?_, ?_⟩
    · rw [colReverse_swap23_val, ite_f (by rw [hr1]; decide), ite_f (by rw [hr1]; decide),
        StandardYoungTableau.colSuperstandard_apply_val, hr1]; simp [YoungDiagram.readingIndex_zero]
    · rw [colReverse_swap23_val, ite_f (by rw [hr2]; decide), ite_f (by rw [hr2]; decide),
        StandardYoungTableau.colSuperstandard_apply_val, hr2]; simp [YoungDiagram.readingIndex_zero]
  have hcol1_top_rev : (colReverse Q.toTableau (cell (μ.colLen 1 - 1) 1 (by omega))).val = 2 := by
    have hrev : (colReverseCellsEquiv μ (cell (μ.colLen 1 - 1) 1 (by omega))).1 = (0, 1) := by
      rw [colReverseCellsEquiv_apply]; exact Prod.ext (Nat.sub_self _) rfl
    rw [colReverse_swap23_val, ite_f (by rw [hrev]; decide), ite_t hrev]
  have hQ_snd : ∀ u ∈ S, ∀ v ∈ S, u.1.2 < v.1.2 →
      colReverse Q.toTableau u < colReverse Q.toTableau v := fun ⟨⟨ur, uj⟩, hu⟩ huS
      ⟨⟨vr, vj⟩, hv⟩ hvS huv ↦ by
    change uj < vj at huv; rw [Fin.lt_def]
    by_cases hvtop : (vr, vj) = (μ.colLen 1 - 1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvtop
      obtain rfl : uj = 0 := by omega
      obtain rfl := hcol0_only1 hu huS rfl
      exact (by rw [hQ_col0_rev.2.1, hcol1_top_rev]; decide :
        (colReverse Q.toTableau (cell 1 0 (by omega))).val <
          (colReverse Q.toTableau (cell (μ.colLen 1 - 1) 1 (by omega))).val)
    · obtain ⟨hv_gt, hv_eq⟩ := hQ_gt3 hv (by omega) hvtop
      rcases Nat.eq_zero_or_pos uj with rfl | huj
      · obtain rfl := hcol0_only1 hu huS rfl
        have hu1 : (colReverse Q.toTableau ⟨(1, 0), hu⟩).val = 1 := hQ_col0_rev.2.1
        omega
      · by_cases hutop : (ur, uj) = (μ.colLen 1 - 1, 1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hutop
          have hu2 : (colReverse Q.toTableau ⟨(μ.colLen 1 - 1, 1), hu⟩).val = 2 := hcol1_top_rev
          omega
        · obtain ⟨_, hu_eq⟩ := hQ_gt3 hu huj hutop
          rw [hu_eq, hv_eq, ← Fin.lt_def]
          exact colSuperstandard_lt_of_snd_lt (by simp [huv])
  have hne1 : colorColCells μ S 1 ≠ [] := cCol_ne_nil_full (hfull 1 le_rfl (by omega)) (by omega)
  have htour_ne : colorTour μ S ≠ [] := fun ht ↦ by
    have := mem_colorTour.mpr (hfull 1 le_rfl (by omega) 0 (by omega))
    rw [ht] at this; simp at this
  have hnotSl1_col1 : ¬ IsSlashedCol μ S 1 → μ.rowLen 0 = 2 ∧ μ.colLen 1 = 2 := by
    intro hnsl1
    have hw2_only : μ.rowLen 0 = 2 := by
      by_contra hgt
      exact hnsl1 (isSlashedCol_iff.mpr
        ⟨by rw [len_cCol_full (hfull 1 le_rfl (by omega))]; exact hcol1,
          2, by omega, cCol_ne_nil_full (hfull 2 (by omega) (by omega))
            (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))⟩)
    have hcol1_2 : μ.colLen 1 = 2 := by
      by_contra h3
      have hcol1_3 : μ.colLen 1 = 3 := by omega
      have hr1 : μ.rowLen 1 = 2 := by
        have := μ.rowLen_anti 0 1 (Nat.zero_le 1)
        have := (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := 1) (j := 1)).mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 1)); omega
      have hr2 : μ.rowLen 2 = 2 := by
        have := μ.rowLen_anti 1 2 (by decide)
        have := (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := 2) (j := 1)).mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 1)); omega
      rw [hw2_only, hr1, hr2] at hlens; exact hne222 (parts_eq_of_rowLens (hμ ▸ hlens))
    exact ⟨hw2_only, hcol1_2⟩
  have hcol1_last_val :
      (colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell 1 0 (by omega)))).val = 2 := by
    have hfirst_pred : (colorCellCycle μ S)⁻¹ (cell 1 0 (by omega)) =
        (colorTour μ S).getLast htour_ne := by
      simpa [hcol0_eq] using colorCellCycle_inv_top_first hcol0_ne
        (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) htour_ne
    by_cases hsl1 : IsSlashedCol μ S 1
    · have hlast1 := getLast_colorTour_of_first_slashed hsl1
        (fun k hk hs ↦ by rcases (by omega : k = 0) with rfl; exact hnosl0 hs) htour_ne
      rw [hfirst_pred, hlast1, last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1]
      exact hcol1_top_rev
    · obtain ⟨hw2_only, hcol1_2⟩ := hnotSl1_col1 hsl1
      have hnoSl_all : colorSlashedCells μ S = [] := by
        rw [colorSlashedCells_def, List.filterMap_eq_nil_iff]; intro j hj
        have hjw : j = 0 ∨ j = 1 := by rw [List.mem_range] at hj; omega
        rcases hjw with rfl | rfl <;> simp [hnosl0, hsl1]
      have hU1 : colorUnslashedCells μ S 1 = [cell 0 1 (by omega), cell 1 1 (by omega)] := by
        rw [colorUnslashedCells_def, ite_f hsl1]
        refine cCol_pair Nat.zero_lt_one (hfull 1 le_rfl (by omega) 0 (by omega))
          (hfull 1 le_rfl (by omega) 1 (by omega)) rfl rfl fun ⟨⟨cr, cj⟩, hc⟩ _ hcj ↦ ?_
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp hc; dsimp only at hcj; subst hcj
        rcases (by omega : cr = 0 ∨ cr = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have htour_eq : colorTour μ S =
          [cell 1 0 (by omega), cell 0 1 (by omega), cell 1 1 (by omega)] := by
        rw [colorTour_def, show (List.range (μ.rowLen 0)).flatMap (fun j ↦
            colSpiral (colorUnslashedCells μ S j)) = colSpiral [cell 1 0 (by omega)] ++
            colSpiral [cell 0 1 (by omega), cell 1 1 (by omega)] by
          rw [hw2_only, List.range_succ, List.range_one, List.flatMap_append,
            List.flatMap_singleton, List.flatMap_singleton, hU0_eq, hU1],
          colSpiral_singleton, colSpiral_pair, hnoSl_all]; rfl
      rw [hfirst_pred, show (colorTour μ S).getLast htour_ne = cell 1 1 (by omega) by
        simp only [htour_eq, List.getLast_cons_cons, List.getLast_singleton],
        cell_congr (show 1 = μ.colLen 1 - 1 by omega) rfl]
      exact hcol1_top_rev
  have hcol1_0_rev : (colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell 0 1 (by omega)))).val =
      1 := by
    have h := colorCellCycle_inv_top_of_prev Nat.zero_lt_one hcol0_ne hne1
      (fun _ hk₁ hk₂ ↦ by omega)
    rw [get_cCol_full (hfull 1 le_rfl (by omega)) (by omega)] at h
    rw [show (colorCellCycle μ S)⁻¹ (cell 0 1 (by omega)) = cell 1 0 (by omega) by
      simpa [hU0_eq] using h]
    exact hQ_col0_rev.2.1
  have hcol1_pos_rev : ∀ i (hipos : 0 < i) (hi : i < μ.colLen 1),
      3 < (colReverse Q.toTableau ((colorCellCycle μ S)⁻¹ (cell i 1 hi))).val := fun i hipos hi ↦ by
    by_cases hsl : IsSlashedCol μ S 1 ∧ i = μ.colLen 1 - 1
    · rcases hsl with ⟨hsl1, rfl⟩
      have hlt := snd_lt_colorCellCycle_inv_slashed hsl1
      rw [last_cCol_full (hfull 1 le_rfl (by omega)) (by omega) hne1] at hlt
      have hsnd1 : 1 ≤ ((colorCellCycle μ S)⁻¹ (cell (μ.colLen 1 - 1) 1 hi)).1.2 := hlt.le
      exact (hQ_gt3 _ hsnd1 (fun h ↦ absurd (Prod.mk.inj h).2 hlt.ne')).1
    · have hiU : i < (colorUnslashedCells μ S 1).length := by
        rw [len_cUnsl_full (hfull 1 le_rfl (by omega))]; by_cases hs : IsSlashedCol μ S 1
        · rw [ite_t hs]; have : i ≠ μ.colLen 1 - 1 := fun heq ↦ hsl ⟨hs, heq⟩; omega
        · rw [ite_f hs]; exact hi
      have hbp := blue_pred_pos (hfull 1 le_rfl (by omega)) hipos hiU; rw [hbp]
      have hsp0 : spiralPredIndex (colorUnslashedCells μ S 1).length i ≠ μ.colLen 1 - 1 := by
        by_cases hs : IsSlashedCol μ S 1
        · have hlenU : (colorUnslashedCells μ S 1).length = μ.colLen 1 - 1 := by
            rw [len_cUnsl_full (hfull 1 le_rfl (by omega)), ite_t hs]
          have hlt := spiralPredIndex_lt hipos hiU; rw [hlenU] at hlt ⊢; omega
        · have hcol1_2 : μ.colLen 1 = 2 := (hnotSl1_col1 hs).2
          have hlenU : (colorUnslashedCells μ S 1).length = 2 := by
            rw [len_cUnsl_full (hfull 1 le_rfl (by omega)), ite_f hs, hcol1_2]
          rw [hlenU, spiralPredIndex_apply, hcol1_2]
          split_ifs <;> omega
      exact (hQ_gt3 _ le_rfl (fun h ↦ hsp0 (congrArg Prod.fst h))).1
  obtain ⟨hpu0, hpu2⟩ := colorCellCycle_inv_pair hu02
  have hc10B : cell 1 0 (by omega) ∈ S := not_mem_pair (Or.inl (by decide)) (Or.inl (by decide))
  refine mkAlphaColoring μ hμ hBox hα R (by rw [Finset.card_pair hu02, ha₂]) ?_ ?_
  · intro i j hi0 hi1 hjlt
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [cpt_red _ (mem_pair_l u₀ u₂),
          cpt_blue _ hS (hfull 1 le_rfl (by omega) 0 hi1), hpu0, Fin.lt_def,
          hQ_col0_rev.2.2, cell_congr rfl rfl (h₂ := by omega), hcol1_0_rev]
        decide
      · rw [cpt_blue _ hS hc10B, cpt_blue _ hS (hfull 1 le_rfl (by omega) 1 hi1),
          Fin.lt_def, hcol1_last_val]
        exact (by omega : 2 < 3).trans
          (hcol1_pos_rev 1 Nat.zero_lt_one (by simp only [Nat.zero_add] at hi1; exact hi1))
      · rw [cpt_red _ (mem_pair_r u₀ u₂),
          cpt_blue _ hS (hfull 1 le_rfl (by omega) 2 hi1), hpu2, Fin.lt_def, hQ_col0_rev.1]
        exact hcol1_pos_rev 2 (by decide) (by simp only [Nat.zero_add] at hi1; exact hi1)
    · rw [cpt_blue _ hS (hfull j hjpos (by omega) i hi0),
        cpt_blue _ hS (hfull (j + 1) (by omega) (by omega) i hi1)]
      exact blueBlock_row_strict Q hQ_snd hfull ⟨0, hjpos, hcol0_ne⟩ hjpos (by omega) hi1
  · intro i₁ i₂ j hi hi₁ hi₂ hjlt
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rcases (by omega : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 0 ∧ i₂ = 2) ∨ (i₁ = 1 ∧ i₂ = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [cpt_red _ (mem_pair_l u₀ u₂), cpt_blue _ hS hc10B,
          hpu0, Fin.lt_def, hQ_col0_rev.2.2, hcol1_last_val]; decide
      · rw [cpt_red _ (mem_pair_l u₀ u₂), cpt_red _ (mem_pair_r u₀ u₂),
          hpu0, hpu2, Fin.lt_def, hQ_col0_rev.2.2, hQ_col0_rev.1]; decide
      · rw [cpt_blue _ hS hc10B, cpt_red _ (mem_pair_r u₀ u₂),
          hpu2, Fin.lt_def, hcol1_last_val, hQ_col0_rev.1]; decide
    · rw [cpt_blue _ hS (hfull j hjpos (by omega) i₁ hi₁),
        cpt_blue _ hS (hfull j hjpos (by omega) i₂ hi₂)]
      exact blueBlock_col_strict Q hQ_snd hfull ⟨0, hjpos, hcol0_ne⟩ hjpos (by omega) hi hi₂

private noncomputable def alphaTwoColoring_aux {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (μ : YoungDiagram) (hμ : μ = YoungDiagram.ofPartition lam)
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ))
    (hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ)) :
    AlphaColoring α lam (hμ ▸
      if h : μ.colLen 0 = 3 ∧ 2 ≤ μ.colLen 1 then
        colSuperstandardSwapTwoThree μ h.1 h.2
      else StandardYoungTableau.colSuperstandard μ) := by
  have hcard_eq : μ.card = n := hμ ▸ YoungDiagram.card_ofPartition lam
  by_cases h3 : μ.colLen 0 = 3 ∧ 2 ≤ μ.colLen 1
  · rw [dite_t h3]; exact alphaTwoColoring_h3_col2 μ hμ hα hBox ha₂ hne222 h3.1 h3.2
  · rw [dite_f h3]
    by_cases hcol03 : μ.colLen 0 = 3
    · have hcol1 : μ.colLen 1 = 1 := by
        obtain ⟨_, _, hsum, hle⟩ := two_part_facts hα
        have hlen3 := rowLens_of_three_parts μ hcol03
        have hsum_rows : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 = n := by
          have hsc := YoungDiagram.sum_rowLens_eq_card μ
          rw [hlen3, List.sum_cons, List.sum_cons, List.sum_singleton, hcard_eq] at hsc
          rw [← Nat.add_assoc] at hsc; exact hsc
        have hpos1 : 0 < μ.colLen 1 := by
          by_contra h0
          have h1lt : μ.rowLen 0 ≤ 1 := by
            by_contra hr; exact h0 (YoungDiagram.mem_iff_lt_colLen.mp
              (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
          have := μ.rowLen_anti 0 1 (Nat.zero_le 1); have := μ.rowLen_anti 0 2 (Nat.zero_le 2)
          omega
        omega
      exact alphaTwoColoring_h3_col1 μ hμ hα hBox ha₂ hne211 hcol03 hcol1
    · have hne1 : μ.colLen 0 ≠ 1 := by
        intro hcol0; obtain ⟨_, _, hsum, hle⟩ := two_part_facts hα
        have hlens : μ.rowLens = [μ.rowLen 0] := by
          refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol0]; rfl) fun i hi _ ↦ ?_
          have hi0 : i = 0 := by rw [YoungDiagram.length_rowLens, hcol0] at hi; omega
          subst hi0; exact (List.getD_eq_getElem _ 0 hi).symm.trans (YoungDiagram.getD_rowLens _ _)
        have hsc := YoungDiagram.sum_rowLens_eq_card μ
        rw [hlens, List.sum_singleton, hcard_eq] at hsc
        have hbd := boundingColBound_le_of_alpha_two hα hBox ha₂; rw [← hμ] at hbd
        omega
      by_cases h2 : μ.colLen 0 = 2
      · exact alphaTwoColoring_h2 μ hμ hα hBox ha₂ h2
      · have hpos : 0 < μ.colLen 0 := by
          obtain ⟨_, _, hsum, _⟩ := two_part_facts hα; by_contra h0
          have hcol0 : μ.colLen 0 = 0 := by omega
          have hrow0 : μ.rowLen 0 = 0 := by
            by_contra hr; exact absurd (YoungDiagram.mem_iff_lt_colLen.mp
              (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hr))) (by omega)
          have hcard := sum_colLen_eq_card μ
          rw [hrow0, Finset.sum_range_zero, hcard_eq] at hcard; omega
        exact alphaTwoColoring_h4 μ hμ hα hBox ha₂ (μ.colLen 0) rfl (by omega)

/-- Construction 4.16: an $\alpha$-coloring of `alphaTwoTableau lam` when
$\alpha_2 = 2$ and $\lambda \in \mathcal{B}_\alpha \setminus \{(2, 1, 1), (2, 2, 2)\}$
(note $(3, 1) \notin \mathcal{B}_\alpha$ by `not_three_one_mem_boundingBox_of_alpha_two`). -/
noncomputable def alphaTwoColoring {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ))
    (hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ)) :
    AlphaColoring α lam (alphaTwoTableau lam) :=
  alphaTwoColoring_aux (YoungDiagram.ofPartition lam) rfl hα hBox ha₂ hne211 hne222

/-- Lemma 4.17: when $\alpha_2 = 2$ and
$\lambda \in \mathcal{B}_\alpha \setminus \{(2, 1, 1), (2, 2, 2)\}$, `alphaTwoTableau lam` admits
an $\alpha$-coloring. -/
theorem lemma_two {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ))
    (hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ)) :
    Nonempty (AlphaColoring α lam (alphaTwoTableau lam)) :=
  ⟨alphaTwoColoring hα hBox ha₂ hne211 hne222⟩

/-- Corollary of Lemma 4.17 via Lemma 4.2: when $\alpha_2 = 2$, every
$\lambda \in \mathcal{B}_\alpha \setminus \{(2, 1, 1), (2, 2, 2)\}$ belongs to
$\mathcal{S}_\alpha$. -/
theorem mem_attainableShapes_of_alpha_two {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : a₂ = 2)
    (hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ))
    (hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ)) :
    lam ∈ attainableShapes α :=
  mem_attainableShapes_of_alphaColoring (isAdmissible_alphaTwoTableau lam)
    (lemma_two hα hBox ha₂ hne211 hne222)

end Papers.arxiv_2412_18058
