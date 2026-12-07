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

public import Papers.arxiv_2410_04860.TableauTriple

/-!
# Worked Example of a Set-Valued Standard Young Tableau and Its Comajor Index

This module formalizes the $3 \times 4$ set-valued standard Young tableau example
`example1Tableau` ($\mathrm{SYT}^{+4}(3 \times 4)$, lines 114–177 of
`arXiv:2410.04860`), verifies its `SetValuedSYT.tripleEquiv` components (extra entries,
subshape chain $\lambda_1 \le \lambda_2 = \lambda_3 \le \lambda_4$, corner coordinates, and
base SYT $T^*$), computes its exact descent set, and proves $\mathrm{comaj}^{+4}(T) = 39 \ne 38$.

## Main declarations

- `Papers.arxiv_2410_04860.example1Shape`, `Papers.arxiv_2410_04860.example1Tableau`.
- `Papers.arxiv_2410_04860.extraEntries_example1Tableau`,
  `Papers.arxiv_2410_04860.card_subshapes_tripleEquiv_example1Tableau`,
  `Papers.arxiv_2410_04860.subshapes_tripleEquiv_example1Tableau_zero`,
  `Papers.arxiv_2410_04860.subshapes_tripleEquiv_example1Tableau_one`,
  `Papers.arxiv_2410_04860.subshapes_tripleEquiv_example1Tableau_two`,
  `Papers.arxiv_2410_04860.subshapes_tripleEquiv_example1Tableau_three`,
  `Papers.arxiv_2410_04860.corners_tripleEquiv_example1Tableau`,
  `Papers.arxiv_2410_04860.base_tripleEquiv_example1Tableau_val`.
- `Papers.arxiv_2410_04860.mem_descentSet_example1Tableau_iff`,
  `Papers.arxiv_2410_04860.comaj_example1Tableau_eq`,
  `Papers.arxiv_2410_04860.comaj_example1Tableau_ne_38`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`,
Section 1, lines 114–177).

## Formalization Notes

In `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`, line 176),
for $T \in \mathrm{SYT}^{+4}(3 \times 4)$ with $D^{+4}(T) = \{5, 6, 9, 10, 12, 15\}$ (1-indexed;
`{4, 5, 8, 9, 11, 14}` 0-indexed), the paper states $\mathrm{comaj}^{+4}(T) = 38$, whereas
$(16 - 5) + (16 - 6) + (16 - 9) + (16 - 10) + (16 - 12) + (16 - 15) = 11 + 10 + 7 + 6 + 4 + 1 =
39$ (`comaj_example1Tableau_eq`, `comaj_example1Tableau_ne_38`).
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Shape $3 \times 4$ and worked tableau $T \in \mathrm{SYT}^{+4}(3 \times 4)$ -/

/-- The rectangular $3 \times 4$ Young diagram `(4, 4, 4)`. -/
def example1Shape : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![4, 4, 4] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

/-- Definitional characterization of `example1Shape`. -/
theorem example1Shape_def :
    example1Shape =
      YoungDiagram.ofRowLensFin ![4, 4, 4] (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all) :=
  (rfl)

@[simp]
theorem rowLen_example1Shape (i : Fin 3) : example1Shape.rowLen i = 4 := by
  rw [example1Shape_def, YoungDiagram.rowLen_ofRowLensFin]
  fin_cases i <;> rfl

@[simp]
theorem rowLen_example1Shape_ge {i : ℕ} (hi : 3 ≤ i) : example1Shape.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![4, 4, 4] _ hi

@[simp, grind =]
theorem mem_example1Shape_iff {c : ℕ × ℕ} :
    c ∈ example1Shape ↔ c.1 < 3 ∧ c.2 < 4 := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨i, j⟩
  rcases lt_or_ge i 3 with hi | hi
  · have hrow : example1Shape.rowLen i = example1Shape.rowLen (⟨i, hi⟩ : Fin 3) := rfl
    rw [hrow, rowLen_example1Shape]
    exact ⟨fun hj ↦ ⟨hi, hj⟩, fun ⟨_, hj⟩ ↦ hj⟩
  · rw [rowLen_example1Shape_ge hi]
    exact ⟨fun hj ↦ absurd hj (Nat.not_lt_zero _), fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt_of_ge hi)⟩

@[simp]
theorem card_example1Shape : example1Shape.card = 12 := by
  rw [example1Shape_def, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]
  rfl

lemma card_cells_example1Shape_add_four : Fintype.card ↥example1Shape.cells + 4 = 16 := by
  rw [SetValuedSYT.card_cells_eq, card_example1Shape]

private def ex1CellSets : Fin 3 → Fin 4 → Finset (Fin 16)
  | 0 => ![{0}, {1}, {6}, {7}]
  | 1 => ![{2}, {3, 4}, {10}, {12}]
  | 2 => ![{5, 8, 9}, {11}, {13, 14}, {15}]

private lemma ex1CellSets_nonempty : ∀ p : Fin 3 × Fin 4, (ex1CellSets p.1 p.2).Nonempty := by
  decide

private lemma ex1CellSets_disjoint :
    ∀ p q : Fin 3 × Fin 4, p ≠ q → Disjoint (ex1CellSets p.1 p.2) (ex1CellSets q.1 q.2) := by
  decide

private lemma ex1CellSets_mem_exists :
    ∀ x : Fin 16, ∃ p : Fin 3 × Fin 4, x ∈ ex1CellSets p.1 p.2 := by
  decide

private lemma ex1CellSets_max_lt_min :
    ∀ p q : Fin 3 × Fin 4, p ≤ q → p ≠ q →
      ∀ x ∈ ex1CellSets p.1 p.2, ∀ y ∈ ex1CellSets q.1 q.2, x < y := by
  decide

private def ex1CellOfTable : Fin 16 → Fin 3 × Fin 4 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 1), (2, 0), (0, 2), (0, 3),
    (2, 0), (2, 0), (1, 2), (2, 1), (1, 3), (2, 2), (2, 2), (2, 3)]

private lemma ex1CellOfTable_mem :
    ∀ x : Fin 16, x ∈ ex1CellSets (ex1CellOfTable x).1 (ex1CellOfTable x).2 := by
  decide

private def ex1MinTable : Fin 3 → Fin 4 → Fin 16
  | 0 => ![0, 1, 6, 7]
  | 1 => ![2, 3, 10, 12]
  | 2 => ![5, 11, 13, 15]

private lemma ex1MinTable_isMin :
    ∀ p : Fin 3 × Fin 4,
      ex1MinTable p.1 p.2 ∈ ex1CellSets p.1 p.2 ∧
        ∀ x ∈ ex1CellSets p.1 p.2, ex1MinTable p.1 p.2 ≤ x := by
  decide

/-- The set-valued standard Young tableau $T \in \mathrm{SYT}^{+4}(3 \times 4)$ from Example 2,
0-indexed over `Fin 16`. -/
def example1Tableau : SetValuedSYT example1Shape 4 where
  toFun c :=
    let p : Fin 3 × Fin 4 :=
      (⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩, ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩)
    (ex1CellSets p.1 p.2).map (finCongr card_cells_example1Shape_add_four.symm).toEmbedding
  nonempty_apply c := (ex1CellSets_nonempty _).map
  pairwise_disjoint c d hcd := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨x₂, hx₂', heq⟩
    have hxeq : x₁ = x₂ := (finCongr card_cells_example1Shape_add_four.symm).injective heq.symm
    have hne :
        ((⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩) : Fin 3 × Fin 4) ≠
        (⟨d.1.1, (mem_example1Shape_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_example1Shape_iff.mp d.2).2⟩) := fun heq_p ↦
      hcd (Subtype.ext (Prod.ext (congrArg Fin.val (congrArg Prod.fst heq_p))
        (congrArg Fin.val (congrArg Prod.snd heq_p))))
    exact Finset.disjoint_left.mp (ex1CellSets_disjoint _ _ hne) hx₁' (hxeq ▸ hx₂')
  mem_exists x := by
    obtain ⟨p, hp⟩ := ex1CellSets_mem_exists (finCongr card_cells_example1Shape_add_four x)
    refine ⟨⟨(p.1.val, p.2.val), mem_example1Shape_iff.mpr ⟨p.1.isLt, p.2.isLt⟩⟩,
      Finset.mem_map.mpr ⟨finCongr card_cells_example1Shape_add_four x, hp, by simp⟩⟩
  max_lt_min c d hcd := by
    refine (Finset.max'_lt_iff _ _).mpr fun x hx ↦ (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    have hlt_p :
        ((⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩) : Fin 3 × Fin 4) ≤
        (⟨d.1.1, (mem_example1Shape_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_example1Shape_iff.mp d.2).2⟩) :=
      ⟨Fin.le_def.mpr hcd.le.1, Fin.le_def.mpr hcd.le.2⟩
    have hne_p :
        ((⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩) : Fin 3 × Fin 4) ≠
        (⟨d.1.1, (mem_example1Shape_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_example1Shape_iff.mp d.2).2⟩) := fun heq ↦
      hcd.ne (Subtype.ext (Prod.ext (congrArg Fin.val (congrArg Prod.fst heq))
        (congrArg Fin.val (congrArg Prod.snd heq))))
    exact Fin.lt_def.mpr (Fin.lt_def.mp (ex1CellSets_max_lt_min _ _ hlt_p hne_p x' hx' y' hy'))

private lemma example1Tableau_apply_eq (c : ↥example1Shape.cells) :
    example1Tableau c =
      (ex1CellSets ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
        ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩).map
        (finCongr card_cells_example1Shape_add_four.symm).toEmbedding :=
  (rfl)

/-- Explicit cell entry sets of `example1Tableau` (mapped to `Fin 16`). -/
theorem example1Tableau_cell_map (i : Fin 3) (j : Fin 4) :
    (example1Tableau
      ⟨(i.val, j.val), mem_example1Shape_iff.mpr ⟨i.isLt, j.isLt⟩⟩).map
        (finCongr card_cells_example1Shape_add_four).toEmbedding =
      (![![{0}, {1}, {6}, {7}],
         ![{2}, {3, 4}, {10}, {12}],
         ![{5, 8, 9}, {11}, {13, 14}, {15}]] : Fin 3 → Fin 4 → Finset (Fin 16)) i j := by
  have hex : ex1CellSets i j =
      (![![{0}, {1}, {6}, {7}],
         ![{2}, {3, 4}, {10}, {12}],
         ![{5, 8, 9}, {11}, {13, 14}, {15}]] : Fin 3 → Fin 4 → Finset (Fin 16)) i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hex, example1Tableau_apply_eq]
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨finCongr card_cells_example1Shape_add_four.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma cellOf_example1Tableau (x : Fin (Fintype.card ↥example1Shape.cells + 4)) :
    (example1Tableau.cellOf x).1 =
      let p := ex1CellOfTable (finCongr card_cells_example1Shape_add_four x)
      (p.1.val, p.2.val) := by
  let x' := finCongr card_cells_example1Shape_add_four x
  let p := ex1CellOfTable x'
  let c : ↥example1Shape.cells :=
    ⟨(p.1.val, p.2.val), mem_example1Shape_iff.mpr ⟨p.1.isLt, p.2.isLt⟩⟩
  have hx : x ∈ example1Tableau c := by
    rw [example1Tableau_apply_eq, Finset.mem_map]
    exact ⟨x', ex1CellOfTable_mem x', by simp [x']⟩
  exact congrArg Subtype.val (SetValuedLinearExtension.mem_iff_cellOf_eq.mp hx)

private lemma minEntry_example1Tableau_val (c : ↥example1Shape.cells) :
    (example1Tableau.minEntry c).val =
      (ex1MinTable ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
        ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩).val := by
  let p : Fin 3 × Fin 4 :=
    (⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩, ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩)
  have hm := ex1MinTable_isMin p
  let y : Fin (Fintype.card ↥example1Shape.cells + 4) :=
    finCongr card_cells_example1Shape_add_four.symm (ex1MinTable p.1 p.2)
  have hy_mem : y ∈ example1Tableau c := by
    rw [example1Tableau_apply_eq, Finset.mem_map]
    exact ⟨ex1MinTable p.1 p.2, hm.1, rfl⟩
  have hle : example1Tableau.minEntry c ≤ y := example1Tableau.minEntry_le_of_mem hy_mem
  have hge : y ≤ example1Tableau.minEntry c := by
    have hmem := example1Tableau.minEntry_mem c
    rw [example1Tableau_apply_eq, Finset.mem_map] at hmem
    rcases hmem with ⟨z, hz, hzy⟩
    rw [← hzy]
    exact Fin.le_def.mpr (Fin.le_def.mp (hm.2 z hz))
  exact congrArg Fin.val (le_antisymm hle hge)

private lemma ex1MinTable_ne_iff (x' : Fin 16) :
    x'.val ≠ (ex1MinTable (ex1CellOfTable x').1 (ex1CellOfTable x').2).val ↔
      x'.val = 4 ∨ x'.val = 8 ∨ x'.val = 9 ∨ x'.val = 14 := by
  fin_cases x' <;> decide

private lemma mem_extraEntries_example1Tableau_iff
    (x : Fin (Fintype.card ↥example1Shape.cells + 4)) :
    x ∈ example1Tableau.extraEntries ↔ x.val = 4 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 14 := by
  rw [SetValuedLinearExtension.mem_extraEntries_iff, ne_eq, Fin.ext_iff,
    minEntry_example1Tableau_val]
  have hc := cellOf_example1Tableau x
  have hc1 : (example1Tableau.cellOf x).1.1 =
      (ex1CellOfTable (finCongr card_cells_example1Shape_add_four x)).1.val :=
    congrArg Prod.fst hc
  have hc2 : (example1Tableau.cellOf x).1.2 =
      (ex1CellOfTable (finCongr card_cells_example1Shape_add_four x)).2.val :=
    congrArg Prod.snd hc
  let x' := finCongr card_cells_example1Shape_add_four x
  have hfin1 : (⟨(example1Tableau.cellOf x).1.1,
      (mem_example1Shape_iff.mp (example1Tableau.cellOf x).2).1⟩ : Fin 3) =
      (ex1CellOfTable x').1 := Fin.ext hc1
  have hfin2 : (⟨(example1Tableau.cellOf x).1.2,
      (mem_example1Shape_iff.mp (example1Tableau.cellOf x).2).2⟩ : Fin 4) =
      (ex1CellOfTable x').2 := Fin.ext hc2
  rw [hfin1, hfin2]
  exact ex1MinTable_ne_iff x'

/-- The extra entries of `example1Tableau` (0-indexed) are `{4, 8, 9, 14}` (i.e., 1-indexed
`{5, 9, 10, 15}`). -/
theorem extraEntries_example1Tableau :
    example1Tableau.extraEntries.map (finCongr card_cells_example1Shape_add_four).toEmbedding =
      ({4, 8, 9, 14} : Finset (Fin 16)) := by
  ext y
  rw [Finset.mem_map]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have h := (mem_extraEntries_example1Tableau_iff x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    exact h
  · refine ⟨finCongr card_cells_example1Shape_add_four.symm y,
      (mem_extraEntries_example1Tableau_iff _).mpr ?_, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
    exact hy

/-! ### Verification of `SetValuedSYT.tripleEquiv` on `example1Tableau` -/

private def ex1ExtraEmb : Fin 4 ↪o Fin (Fintype.card ↥example1Shape.cells + 4) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ finCongr card_cells_example1Shape_add_four.symm (![4, 8, 9, 14] i))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all)

private lemma orderEmbOfFin_extraEntries_example1Tableau (i : Fin 4) :
    (example1Tableau.extraEntries.orderEmbOfFin example1Tableau.card_extraEntries i).val =
      (![4, 8, 9, 14] i : Fin 16).val := by
  have huniq : ex1ExtraEmb =
      example1Tableau.extraEntries.orderEmbOfFin example1Tableau.card_extraEntries := by
    refine Finset.orderEmbOfFin_unique' example1Tableau.card_extraEntries fun j ↦ ?_
    rw [mem_extraEntries_example1Tableau_iff]
    fin_cases j <;> simp [ex1ExtraEmb]
  rw [← huniq]
  rfl

/-- The subshape sizes under `SetValuedSYT.tripleEquiv` are `4, 7, 7, 11`. -/
theorem card_subshapes_tripleEquiv_example1Tableau (i : Fin 4) :
    ((SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes i).card =
      ![4, 7, 7, 11] i := by
  rw [SetValuedSYT.card_subshapes_tripleEquiv, SetValuedLinearExtension.thresholds_tripleEquiv,
    orderEmbOfFin_extraEntries_example1Tableau]
  fin_cases i <;> decide

/-- The corner cells $(u_1, u_2, u_3, u_4)$ under `SetValuedSYT.tripleEquiv` are
`(1, 1), (2, 0), (2, 0), (2, 2)` (matrix positions `(2, 2), (3, 1), (3, 1), (3, 3)`). -/
theorem corners_tripleEquiv_example1Tableau (i : Fin 4) :
    (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).corners i =
      ![(1, 1), (2, 0), (2, 0), (2, 2)] i := by
  rw [SetValuedSYT.corners_tripleEquiv, SetValuedLinearExtension.cells_tripleEquiv,
    cellOf_example1Tableau]
  have hv : (example1Tableau.extraEntries.orderEmbOfFin example1Tableau.card_extraEntries i).val =
      (![4, 8, 9, 14] i : Fin 16).val :=
    orderEmbOfFin_extraEntries_example1Tableau i
  have hfin : finCongr card_cells_example1Shape_add_four
      (example1Tableau.extraEntries.orderEmbOfFin example1Tableau.card_extraEntries i) =
      ![4, 8, 9, 14] i := Fin.ext hv
  change (let p := ex1CellOfTable _; (p.1.val, p.2.val)) = _
  rw [hfin]
  fin_cases i <;> decide

private def ex1BaseTable : Fin 3 → Fin 4 → Fin 12
  | 0 => ![0, 1, 5, 6]
  | 1 => ![2, 3, 7, 9]
  | 2 => ![4, 8, 10, 11]

private lemma ex1BaseTable_eq_matrix (r : Fin 3) (k : Fin 4) :
    ex1BaseTable r k =
      (![![0, 1, 5, 6], ![2, 3, 7, 9], ![4, 8, 10, 11]] : Fin 3 → Fin 4 → Fin 12) r k := by
  fin_cases r <;> fin_cases k <;> rfl

private lemma ex1MinTable_eq_add_filter (r : Fin 3) (k : Fin 4) :
    (ex1MinTable r k).val = (ex1BaseTable r k).val +
      (Finset.univ.filter fun i : Fin 4 ↦
        (![4, 8, 9, 14] i : Fin 16).val ≤ (ex1MinTable r k).val).card := by
  fin_cases r <;> fin_cases k <;> decide

/-- The base standard Young tableau $T^*$ under `SetValuedSYT.tripleEquiv` matches lines
158–163 of the paper (`0`-indexed: row 0 `0, 1, 5, 6`, row 1 `2, 3, 7, 9`, row 2
`4, 8, 10, 11`). -/
theorem base_tripleEquiv_example1Tableau_val (c : ↥example1Shape.cells) :
    ((SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).base c).val =
      ((![![0, 1, 5, 6], ![2, 3, 7, 9], ![4, 8, 10, 11]] : Fin 3 → Fin 4 → Fin 12)
        ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
        ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩).val := by
  let hcard := SetValuedSYT.card_cells_eq example1Shape
  let X := SetValuedLinearExtension.tripleEquiv hcard 4 example1Tableau
  have hS : (SetValuedLinearExtension.tripleEquiv hcard 4).symm X = example1Tableau :=
    (SetValuedLinearExtension.tripleEquiv hcard 4).left_inv example1Tableau
  have hmin := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X c
  rw [hS] at hmin
  have hbase_eq : ((SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).base c).val =
      (X.linExt.symm c).val :=
    congrArg Fin.val (SetValuedSYT.base_tripleEquiv_apply example1Tableau c)
  rw [hbase_eq]
  have hlt_iff : ∀ i : Fin 4,
      (X.linExt.symm c).val < X.thresholds i ↔
        example1Tableau.minEntry c <
          example1Tableau.extraEntries.orderEmbOfFin example1Tableau.card_extraEntries i :=
    fun i ↦ SetValuedLinearExtension.linExt_symm_lt_thresholds_tripleEquiv_iff hcard
      example1Tableau c i
  have hcard_eq : (Finset.univ.filter fun i : Fin 4 ↦ X.thresholds i ≤ (X.linExt.symm c).val).card =
      (Finset.univ.filter fun i : Fin 4 ↦
        (![4, 8, 9, 14] i : Fin 16).val ≤
          (ex1MinTable ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
            ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩).val).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Nat.not_lt, hlt_iff i, Fin.lt_def, minEntry_example1Tableau_val,
      orderEmbOfFin_extraEntries_example1Tableau, Nat.not_lt]
  rw [hcard_eq, minEntry_example1Tableau_val] at hmin
  have hex_base := ex1BaseTable_eq_matrix ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
    ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩
  have hbase := ex1MinTable_eq_add_filter ⟨c.1.1, (mem_example1Shape_iff.mp c.2).1⟩
    ⟨c.1.2, (mem_example1Shape_iff.mp c.2).2⟩
  rw [← hex_base]
  omega

private lemma subshape_example1_eq_of_lt {t : ℕ} (f : Fin 3 → ℕ)
    (hf : Antitone f) (hf4 : ∀ r : Fin 3, f r ≤ 4)
    (hiff : ∀ (r : Fin 3) (k : Fin 4), (ex1BaseTable r k).val < t ↔ k.val < f r) :
    initialSubshape (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).base t =
      YoungDiagram.ofRowLensFin f hf := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  conv_rhs => rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_or_ge i 3 with hi | hi
  · have hrow : (YoungDiagram.ofRowLensFin f hf).rowLen i =
        (YoungDiagram.ofRowLensFin f hf).rowLen (⟨i, hi⟩ : Fin 3) := rfl
    rw [hrow, YoungDiagram.rowLen_ofRowLensFin]
    refine ⟨fun hmem ↦ ?_, fun hj ↦ ?_⟩
    · have hc := initialSubshape_le _ t hmem
      have hj4 : j < 4 := (mem_example1Shape_iff.mp hc).2
      have hlt := (mem_initialSubshape _ t hc).mp hmem
      rw [base_tripleEquiv_example1Tableau_val, ← ex1BaseTable_eq_matrix] at hlt
      exact (hiff ⟨i, hi⟩ ⟨j, hj4⟩).mp hlt
    · have hj4 : j < 4 := lt_of_lt_of_le hj (hf4 ⟨i, hi⟩)
      have hc : (i, j) ∈ example1Shape := mem_example1Shape_iff.mpr ⟨hi, hj4⟩
      refine (mem_initialSubshape _ t hc).mpr ?_
      rw [base_tripleEquiv_example1Tableau_val, ← ex1BaseTable_eq_matrix]
      exact (hiff ⟨i, hi⟩ ⟨j, hj4⟩).mpr hj
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf hi]
    refine ⟨fun hmem ↦ ?_, fun hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    have hc := initialSubshape_le _ t hmem
    exact absurd (mem_example1Shape_iff.mp hc).1 (not_lt_of_ge hi)

/-- Subshape $\lambda_1 = (2, 2)$ under `SetValuedSYT.tripleEquiv`. -/
theorem subshapes_tripleEquiv_example1Tableau_zero :
    (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes 0 =
      twoRow 2 2 le_rfl := by
  rw [(SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes_compat 0,
    card_subshapes_tripleEquiv_example1Tableau 0]
  have hf220 : Antitone (![2, 2, 0] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h1 := subshape_example1_eq_of_lt (t := 4) ![2, 2, 0] hf220
    (fun r ↦ by fin_cases r <;> decide)
    (fun r k ↦ by fin_cases r <;> fin_cases k <;> decide)
  refine h1.trans ?_
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_twoRow_iff le_rfl,
    YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_or_ge i 3 with hi | hi
  · have hrow : (YoungDiagram.ofRowLensFin ![2, 2, 0] hf220).rowLen i =
        (YoungDiagram.ofRowLensFin ![2, 2, 0] hf220).rowLen (⟨i, hi⟩ : Fin 3) := rfl
    rw [hrow, YoungDiagram.rowLen_ofRowLensFin]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![2, 2, 0] hf220 hi]
    constructor
    · intro hj; omega
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega

/-- Subshape $\lambda_2 = (4, 2, 1)$ under `SetValuedSYT.tripleEquiv`. -/
theorem subshapes_tripleEquiv_example1Tableau_one :
    (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes 1 =
      YoungDiagram.ofRowLensFin ![4, 2, 1]
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) := by
  rw [(SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes_compat 1,
    card_subshapes_tripleEquiv_example1Tableau 1]
  exact subshape_example1_eq_of_lt (t := 7) ![4, 2, 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r k ↦ by fin_cases r <;> fin_cases k <;> decide)

/-- Subshape $\lambda_3 = \lambda_2 = (4, 2, 1)$ under `SetValuedSYT.tripleEquiv`. -/
theorem subshapes_tripleEquiv_example1Tableau_two :
    (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes 2 =
      YoungDiagram.ofRowLensFin ![4, 2, 1]
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) := by
  rw [(SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes_compat 2,
    card_subshapes_tripleEquiv_example1Tableau 2]
  exact subshape_example1_eq_of_lt (t := 7) ![4, 2, 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r k ↦ by fin_cases r <;> fin_cases k <;> decide)

/-- Subshape $\lambda_4 = (4, 4, 3)$ under `SetValuedSYT.tripleEquiv`. -/
theorem subshapes_tripleEquiv_example1Tableau_three :
    (SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes 3 =
      YoungDiagram.ofRowLensFin ![4, 4, 3]
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) := by
  rw [(SetValuedSYT.tripleEquiv example1Shape 4 example1Tableau).subshapes_compat 3,
    card_subshapes_tripleEquiv_example1Tableau 3]
  exact subshape_example1_eq_of_lt (t := 11) ![4, 4, 3]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r k ↦ by fin_cases r <;> fin_cases k <;> decide)

/-! ### Descent set and comajor index (Section 1 erratum) -/

private lemma rowMajorLabeling_example1Shape_val (c : ↥example1Shape.cells) :
    (rowMajorLabeling example1Shape c).val = 4 * c.1.1 + c.1.2 := by
  rw [rowMajorLabeling_apply_val, YoungDiagram.readingIndex_def]
  have hi : c.1.1 < 3 := (mem_example1Shape_iff.mp c.2).1
  rcases (show c.1.1 = 0 ∨ c.1.1 = 1 ∨ c.1.1 = 2 by omega) with h | h | h <;> rw [h]
  · simp
  · rw [Finset.sum_range_one, show example1Shape.rowLen 0 = 4 from rowLen_example1Shape 0]
  · rw [Finset.sum_range_succ, Finset.sum_range_one,
      show example1Shape.rowLen 0 = 4 from rowLen_example1Shape 0,
      show example1Shape.rowLen 1 = 4 from rowLen_example1Shape 1]

private lemma ex1_step_descent_iff (k : Fin 16) :
    (∃ hk : k.val + 1 < 16,
      ¬(k.val = 4 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 14) ∧
      ¬(k.val + 1 = 4 ∨ k.val + 1 = 8 ∨ k.val + 1 = 9 ∨ k.val + 1 = 14) ∧
      4 * (ex1CellOfTable ⟨k.val + 1, hk⟩).1.val + (ex1CellOfTable ⟨k.val + 1, hk⟩).2.val <
        4 * (ex1CellOfTable k).1.val + (ex1CellOfTable k).2.val) ↔
      (k.val = 5 ∨ k.val = 11) := by
  fin_cases k <;> decide

/-- Exact descent set of `example1Tableau`: 0-indexed `{4, 5, 8, 9, 11, 14}` (i.e., 1-indexed
`{5, 6, 9, 10, 12, 15}`). -/
theorem mem_descentSet_example1Tableau_iff
    (j : Fin (Fintype.card ↥example1Shape.cells + 4)) :
    j ∈ SetValuedSYT.descentSet example1Tableau ↔
      j.val = 4 ∨ j.val = 5 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 11 ∨ j.val = 14 := by
  rw [SetValuedSYT.mem_descentSet_iff, mem_extraEntries_example1Tableau_iff]
  simp only [mem_extraEntries_example1Tableau_iff, Fin.lt_def, rowMajorLabeling_example1Shape_val,
    cellOf_example1Tableau]
  have hstep :
      (∃ h : j.val + 1 < Fintype.card ↥example1Shape.cells + 4,
        ¬(j.val = 4 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 14) ∧
        ¬(j.val + 1 = 4 ∨ j.val + 1 = 8 ∨ j.val + 1 = 9 ∨ j.val + 1 = 14) ∧
        4 * (ex1CellOfTable (finCongr card_cells_example1Shape_add_four ⟨j.val + 1, h⟩)).1.val +
          (ex1CellOfTable (finCongr card_cells_example1Shape_add_four ⟨j.val + 1, h⟩)).2.val <
        4 * (ex1CellOfTable (finCongr card_cells_example1Shape_add_four j)).1.val +
          (ex1CellOfTable (finCongr card_cells_example1Shape_add_four j)).2.val) ↔
      (j.val = 5 ∨ j.val = 11) := by
    have heq := ex1_step_descent_iff (finCongr card_cells_example1Shape_add_four j)
    have hjv : (finCongr card_cells_example1Shape_add_four j).val = j.val := rfl
    rw [hjv] at heq
    refine Iff.trans ?_ heq
    constructor
    · rintro ⟨h, h1, h2, hlt⟩
      refine ⟨by have := card_cells_example1Shape_add_four; omega, h1, h2, ?_⟩
      simpa [finCongr_apply] using hlt
    · rintro ⟨hk, h1, h2, hlt⟩
      refine ⟨by have := card_cells_example1Shape_add_four; omega, h1, h2, ?_⟩
      simpa [finCongr_apply] using hlt
  rw [hstep]
  omega

/-- Exact comajor index of `example1Tableau`:
$\mathrm{comaj}^{+4}(T) = 11 + 10 + 7 + 6 + 4 + 1 = 39$. -/
theorem comaj_example1Tableau_eq :
    SetValuedSYT.comaj example1Tableau = 39 := by
  rw [SetValuedSYT.comaj_def, SetValuedLinearExtension.comaj_def, ← SetValuedSYT.descentSet_def]
  have hsum :
      (∑ j ∈ SetValuedSYT.descentSet example1Tableau,
        (Fintype.card ↥example1Shape.cells + 4 - 1 - j.val)) =
      ∑ j ∈ ({4, 5, 8, 9, 11, 14} : Finset (Fin 16)), (15 - j.val) := by
    refine Finset.sum_bij (fun j _ ↦ finCongr card_cells_example1Shape_add_four j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, finCongr_apply, Fin.val_cast]
      exact (mem_descentSet_example1Tableau_iff j).mp hj
    · intro _ _ _ _ heq
      exact (finCongr card_cells_example1Shape_add_four).injective heq
    · intro y hy
      refine ⟨finCongr card_cells_example1Shape_add_four.symm y,
        (mem_descentSet_example1Tableau_iff _).mpr ?_, by simp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
      exact hy
    · intro j _
      simp only [card_cells_example1Shape_add_four, finCongr_apply, Fin.val_cast]
  rw [hsum]
  decide

/-- Erratum witness for line 176 of `arXiv:2410.04860`: $\mathrm{comaj}^{+4}(T) = 39 \ne 38$. -/
theorem comaj_example1Tableau_ne_38 :
    SetValuedSYT.comaj example1Tableau ≠ 38 := by
  rw [comaj_example1Tableau_eq]
  decide

end Papers.arxiv_2410_04860
