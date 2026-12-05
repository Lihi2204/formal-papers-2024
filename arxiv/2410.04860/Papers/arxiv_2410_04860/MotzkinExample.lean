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

public import Papers.arxiv_2410_04860.MotzkinPaths

/-!
# Worked Examples of the Bijection $\beta$ on $2 \times 3$ Set-Valued Tableaux (Figure 2)

This module formalizes Figure 2 (`\label{fig:motzkin}`, lines 369–435) of `arXiv:2410.04860`:
1. `Papers.arxiv_2410_04860.motzkinEx1Tableau`: the $2 \times 3$ set-valued tableau with top row
   `{0, 1}, {3}, {4}` and bottom row `{2}, {5}, {6}` in `SetValuedSYT (twoRowRect 3) 1`, mapped by
   `betaEquiv 3 1` to `[.U, .u, .D, .U, .U, .D, .D]` (`toList_betaEquiv_motzkinEx1Tableau`).
2. `Papers.arxiv_2410_04860.motzkinEx2Tableau`: the $2 \times 3$ set-valued tableau with top row
   `{0}, {3}, {4, 6}` and bottom row `{1, 2}, {5}, {7, 8}` in `SetValuedSYT (twoRowRect 3) 3`,
   mapped by `betaEquiv 3 3` to `[.U, .D, .d, .U, .U, .D, .u, .D, .d]`
   (`toList_betaEquiv_motzkinEx2Tableau`).

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
Section 4, lines 369–435).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Generic $2 \times 3$ set-valued tableau builder and $\beta$-image verification -/

/-- Cell membership in the $2 \times 3$ rectangle `twoRowRect 3`. -/
theorem mem_twoRowRect3_iff {c : ℕ × ℕ} :
    c ∈ twoRowRect 3 ↔ c.1 < 2 ∧ c.2 < 3 := by
  rw [mem_twoRow_iff le_rfl]
  rcases c with ⟨i, j⟩
  omega

/-- Total label count `6 + k` for a $2 \times 3$ set-valued tableau with `k` extra entries. -/
theorem card_cells_twoRowRect3_add (k : ℕ) :
    Fintype.card ↥(twoRowRect 3).cells + k = 6 + k := by
  rw [SetValuedSYT.card_cells_eq, card_twoRowRect]

private def mkTwoRowRect3SYT (k : ℕ) (sets : Fin 2 → Fin 3 → Finset (Fin (6 + k)))
    (hne : ∀ p : Fin 2 × Fin 3, (sets p.1 p.2).Nonempty)
    (hdisj : ∀ p q : Fin 2 × Fin 3, p ≠ q → Disjoint (sets p.1 p.2) (sets q.1 q.2))
    (hmem : ∀ x : Fin (6 + k), ∃ p : Fin 2 × Fin 3, x ∈ sets p.1 p.2)
    (hlt : ∀ p q : Fin 2 × Fin 3, p ≤ q → p ≠ q →
      ∀ x ∈ sets p.1 p.2, ∀ y ∈ sets q.1 q.2, x < y) :
    SetValuedSYT (twoRowRect 3) k where
  toFun c :=
    let p : Fin 2 × Fin 3 :=
      (⟨c.1.1, (mem_twoRowRect3_iff.mp c.2).1⟩, ⟨c.1.2, (mem_twoRowRect3_iff.mp c.2).2⟩)
    (sets p.1 p.2).map (finCongr (card_cells_twoRowRect3_add k).symm).toEmbedding
  nonempty_apply c := (hne _).map
  pairwise_disjoint c d hcd := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨x₂, hx₂', heq⟩
    have hxeq : x₁ = x₂ := (finCongr (card_cells_twoRowRect3_add k).symm).injective heq.symm
    have hne_p :
        ((⟨c.1.1, (mem_twoRowRect3_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_twoRowRect3_iff.mp c.2).2⟩) : Fin 2 × Fin 3) ≠
        (⟨d.1.1, (mem_twoRowRect3_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_twoRowRect3_iff.mp d.2).2⟩) := fun heq_p ↦
      hcd (Subtype.ext (Prod.ext (congrArg Fin.val (congrArg Prod.fst heq_p))
        (congrArg Fin.val (congrArg Prod.snd heq_p))))
    exact Finset.disjoint_left.mp (hdisj _ _ hne_p) hx₁' (hxeq ▸ hx₂')
  mem_exists x := by
    obtain ⟨p, hp⟩ := hmem (finCongr (card_cells_twoRowRect3_add k) x)
    refine ⟨⟨(p.1.val, p.2.val), mem_twoRowRect3_iff.mpr ⟨p.1.isLt, p.2.isLt⟩⟩,
      Finset.mem_map.mpr ⟨finCongr (card_cells_twoRowRect3_add k) x, hp, by simp⟩⟩
  max_lt_min c d hcd := by
    refine (Finset.max'_lt_iff _ _).mpr fun x hx ↦ (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    have hlt_p :
        ((⟨c.1.1, (mem_twoRowRect3_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_twoRowRect3_iff.mp c.2).2⟩) : Fin 2 × Fin 3) ≤
        (⟨d.1.1, (mem_twoRowRect3_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_twoRowRect3_iff.mp d.2).2⟩) :=
      ⟨Fin.le_def.mpr hcd.le.1, Fin.le_def.mpr hcd.le.2⟩
    have hne_p :
        ((⟨c.1.1, (mem_twoRowRect3_iff.mp c.2).1⟩,
          ⟨c.1.2, (mem_twoRowRect3_iff.mp c.2).2⟩) : Fin 2 × Fin 3) ≠
        (⟨d.1.1, (mem_twoRowRect3_iff.mp d.2).1⟩,
          ⟨d.1.2, (mem_twoRowRect3_iff.mp d.2).2⟩) := fun heq ↦
      hcd.ne (Subtype.ext (Prod.ext (congrArg Fin.val (congrArg Prod.fst heq))
        (congrArg Fin.val (congrArg Prod.snd heq))))
    exact Fin.lt_def.mpr (Fin.lt_def.mp (hlt _ _ hlt_p hne_p x' hx' y' hy'))

private lemma mkTwoRowRect3SYT_cell_map (k : ℕ) (sets : Fin 2 → Fin 3 → Finset (Fin (6 + k)))
    (hne hdisj hmem hlt) (i : Fin 2) (j : Fin 3) :
    (mkTwoRowRect3SYT k sets hne hdisj hmem hlt
      ⟨(i.val, j.val), mem_twoRowRect3_iff.mpr ⟨i.isLt, j.isLt⟩⟩).map
        (finCongr (card_cells_twoRowRect3_add k)).toEmbedding = sets i j := by
  change ((sets i j).map (finCongr (card_cells_twoRowRect3_add k).symm).toEmbedding).map
    (finCongr (card_cells_twoRowRect3_add k)).toEmbedding = sets i j
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨finCongr (card_cells_twoRowRect3_add k).symm x, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma toList_betaEquiv_mkTwoRowRect3SYT (k : ℕ)
    (sets : Fin 2 → Fin 3 → Finset (Fin (6 + k)))
    (hne hdisj hmem hlt)
    (cellTable : Fin (6 + k) → Fin 2 × Fin 3)
    (hcell : ∀ x : Fin (6 + k), x ∈ sets (cellTable x).1 (cellTable x).2)
    (minTable : Fin 2 → Fin 3 → Fin (6 + k))
    (hmin : ∀ p : Fin 2 × Fin 3,
      minTable p.1 p.2 ∈ sets p.1 p.2 ∧ ∀ x ∈ sets p.1 p.2, minTable p.1 p.2 ≤ x)
    (expected : Fin (6 + k) → BicoloredStep)
    (hexp : ∀ i : Fin (6 + k),
      (if (cellTable i).1.val = 0
        then if i = minTable (cellTable i).1 (cellTable i).2 then BicoloredStep.U else .u
        else if i = minTable (cellTable i).1 (cellTable i).2 then .D else .d) = expected i) :
    (betaEquiv 3 k (mkTwoRowRect3SYT k sets hne hdisj hmem hlt)).1.toList =
      List.ofFn expected := by
  let S := mkTwoRowRect3SYT k sets hne hdisj hmem hlt
  have hlen : 2 * 3 + k = 6 + k := by omega
  refine List.ext_getElem (by rw [(betaEquiv 3 k S).1.length_eq, List.length_ofFn, hlen])
    fun i hi _ ↦ ?_
  have hi' : i < 2 * 3 + k := by rw [(betaEquiv 3 k S).1.length_eq] at hi; exact hi
  have hget := getElem_betaEquiv 3 k S ⟨i, hi'⟩
  dsimp only at hget
  rw [hget]
  let hcard : 2 * 3 + k = Fintype.card ↥(twoRowRect 3).cells + k := by
    rw [SetValuedSYT.card_cells_eq, card_twoRowRect]
  let x : Fin (Fintype.card ↥(twoRowRect 3).cells + k) := finCongr hcard ⟨i, hi'⟩
  let x' : Fin (6 + k) := finCongr (card_cells_twoRowRect3_add k) x
  have hx'_val : x'.val = i := rfl
  let p := cellTable x'
  let c : ↥(twoRowRect 3).cells :=
    ⟨(p.1.val, p.2.val), mem_twoRowRect3_iff.mpr ⟨p.1.isLt, p.2.isLt⟩⟩
  have hxc : x ∈ S c := by
    change x ∈ (sets p.1 p.2).map (finCongr (card_cells_twoRowRect3_add k).symm).toEmbedding
    rw [Finset.mem_map]
    exact ⟨x', hcell x', by simp [x']⟩
  have hcellOf : S.cellOf x = c := SetValuedLinearExtension.mem_iff_cellOf_eq.mp hxc
  have hm := hmin p
  let y : Fin (Fintype.card ↥(twoRowRect 3).cells + k) :=
    finCongr (card_cells_twoRowRect3_add k).symm (minTable p.1 p.2)
  have hy_mem : y ∈ S c := by
    change y ∈ (sets p.1 p.2).map (finCongr (card_cells_twoRowRect3_add k).symm).toEmbedding
    rw [Finset.mem_map]
    exact ⟨minTable p.1 p.2, hm.1, rfl⟩
  have hmin_eq : S.minEntry c = y := by
    refine le_antisymm (S.minEntry_le_of_mem hy_mem) ?_
    have hmem_min := S.minEntry_mem c
    change S.minEntry c ∈
      (sets p.1 p.2).map (finCongr (card_cells_twoRowRect3_add k).symm).toEmbedding at hmem_min
    rw [Finset.mem_map] at hmem_min
    rcases hmem_min with ⟨z, hz, hzy⟩
    rw [← hzy]
    exact Fin.le_def.mpr (Fin.le_def.mp (hm.2 z hz))
  have hrow : (S.cellOf x).1.1 = (cellTable x').1.val := by rw [hcellOf]
  have hmin_iff : x = S.minEntry (S.cellOf x) ↔ x' = minTable p.1 p.2 := by
    rw [hcellOf, hmin_eq]
    exact ⟨fun h ↦ by
      have h' := congrArg (finCongr (card_cells_twoRowRect3_add k)) h
      simpa [x', y] using h',
      fun h ↦ by
        have h' := congrArg (finCongr (card_cells_twoRowRect3_add k)).symm h
        simpa [x', y] using h'⟩
  have heq_ite : (if (S.cellOf x).1.1 = 0
      then if x = S.minEntry (S.cellOf x) then BicoloredStep.U else .u
      else if x = S.minEntry (S.cellOf x) then .D else .d) = expected x' := by
    rw [hrow]; simp only [hmin_iff]; exact hexp x'
  rw [heq_ite, List.getElem_ofFn]
  congr 1

/-! ### Left example of Figure 2: `1,2 & 4 & 5 \\ 3 & 6 & 7` -/

private def motzEx1Sets : Fin 2 → Fin 3 → Finset (Fin 7)
  | 0 => ![{0, 1}, {3}, {4}]
  | 1 => ![{2}, {5}, {6}]

private def motzEx1CellOf : Fin 7 → Fin 2 × Fin 3 :=
  ![(0, 0), (0, 0), (1, 0), (0, 1), (0, 2), (1, 1), (1, 2)]

private def motzEx1Min : Fin 2 → Fin 3 → Fin 7
  | 0 => ![0, 3, 4]
  | 1 => ![2, 5, 6]

private def motzEx1Expected : Fin 7 → BicoloredStep :=
  ![.U, .u, .D, .U, .U, .D, .D]

/-- Left $2 \times 3$ set-valued standard Young tableau from Figure 2,
0-indexed over `Fin 7`. -/
def motzkinEx1Tableau : SetValuedSYT (twoRowRect 3) 1 :=
  mkTwoRowRect3SYT 1 motzEx1Sets (by decide) (by decide) (by decide) (by decide)

/-- Explicit cell entry sets of `motzkinEx1Tableau` (mapped to `Fin 7`). -/
theorem motzkinEx1Tableau_cell_map (i : Fin 2) (j : Fin 3) :
    (motzkinEx1Tableau
      ⟨(i.val, j.val), mem_twoRowRect3_iff.mpr ⟨i.isLt, j.isLt⟩⟩).map
        (finCongr (card_cells_twoRowRect3_add 1)).toEmbedding =
      (![![{0, 1}, {3}, {4}], ![{2}, {5}, {6}]] : Fin 2 → Fin 3 → Finset (Fin 7)) i j := by
  rw [motzkinEx1Tableau, mkTwoRowRect3SYT_cell_map]
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact Motzkin path image `U u D U U D D` of `motzkinEx1Tableau` under `betaEquiv 3 1`
(Figure 2, left). -/
theorem toList_betaEquiv_motzkinEx1Tableau :
    (betaEquiv 3 1 motzkinEx1Tableau).1.toList = [.U, .u, .D, .U, .U, .D, .D] := by
  have h := toList_betaEquiv_mkTwoRowRect3SYT 1 motzEx1Sets (by decide) (by decide) (by decide)
    (by decide) motzEx1CellOf (by decide) motzEx1Min (by decide) motzEx1Expected (by decide)
  exact h.trans (by decide)

/-! ### Right example of Figure 2: `1 & 4 & 5,7 \\ 2,3 & 6 & 8,9` -/

private def motzEx2Sets : Fin 2 → Fin 3 → Finset (Fin 9)
  | 0 => ![{0}, {3}, {4, 6}]
  | 1 => ![{1, 2}, {5}, {7, 8}]

private def motzEx2CellOf : Fin 9 → Fin 2 × Fin 3 :=
  ![(0, 0), (1, 0), (1, 0), (0, 1), (0, 2), (1, 1), (0, 2), (1, 2), (1, 2)]

private def motzEx2Min : Fin 2 → Fin 3 → Fin 9
  | 0 => ![0, 3, 4]
  | 1 => ![1, 5, 7]

private def motzEx2Expected : Fin 9 → BicoloredStep :=
  ![.U, .D, .d, .U, .U, .D, .u, .D, .d]

/-- Right $2 \times 3$ set-valued standard Young tableau from Figure 2,
0-indexed over `Fin 9`. -/
def motzkinEx2Tableau : SetValuedSYT (twoRowRect 3) 3 :=
  mkTwoRowRect3SYT 3 motzEx2Sets (by decide) (by decide) (by decide) (by decide)

/-- Explicit cell entry sets of `motzkinEx2Tableau` (mapped to `Fin 9`). -/
theorem motzkinEx2Tableau_cell_map (i : Fin 2) (j : Fin 3) :
    (motzkinEx2Tableau
      ⟨(i.val, j.val), mem_twoRowRect3_iff.mpr ⟨i.isLt, j.isLt⟩⟩).map
        (finCongr (card_cells_twoRowRect3_add 3)).toEmbedding =
      (![![{0}, {3}, {4, 6}], ![{1, 2}, {5}, {7, 8}]] :
        Fin 2 → Fin 3 → Finset (Fin 9)) i j := by
  rw [motzkinEx2Tableau, mkTwoRowRect3SYT_cell_map]
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact Motzkin path image `U D d U U D u D d` of `motzkinEx2Tableau` under `betaEquiv 3 3`
(Figure 2, right). -/
theorem toList_betaEquiv_motzkinEx2Tableau :
    (betaEquiv 3 3 motzkinEx2Tableau).1.toList = [.U, .D, .d, .U, .U, .D, .u, .D, .d] := by
  have h := toList_betaEquiv_mkTwoRowRect3SYT 3 motzEx2Sets (by decide) (by decide) (by decide)
    (by decide) motzEx2CellOf (by decide) motzEx2Min (by decide) motzEx2Expected (by decide)
  exact h.trans (by decide)

end Papers.arxiv_2410_04860
