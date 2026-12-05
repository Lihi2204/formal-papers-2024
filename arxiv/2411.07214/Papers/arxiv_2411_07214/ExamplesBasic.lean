module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.WalksAndDiameter

/-!
# Worked Examples from Sections 3 and 5 (Examples 3.1, 3.2, 5.1, and 5.2)

Formalizes the finite worked hypergraph examples in Sections 3 and 5 of R. Vishnupriya and
R. Rajkumar, "New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), using
`Fin 6` for `{1, ..., 6}` (`0 ↦ 1, ..., 5 ↦ 6`) and `Fin 13` for `{1, ..., 13}`
(`0 ↦ 1, ..., 12 ↦ 13`):

1. **Example 3.1 (`Part1.tex:139--155`, Fig. `F12.pdf`)**: `ex31Hypergraph`, its unified index
   enumeration `ex31Parts` (`eIndex = 14`), exact entrywise evaluation `ex31_unifiedMatrix_apply`
   of $\mathbf{U}(H)$, and the source erratum theorem `ex31_erratum_A1_asymmetry` witnessing that
   `A₁` omits `(14, 4)` and `(13, 5)` (`(13, 3)` and `(12, 4)` in 0-based `Fin 14`).
2. **Example 3.2 (`Part1.tex:162--169`, Fig. `F10.pdf`)**: `ex32Hypergraph` (obtained by removing
   the loop `{1}`), looplessness, `eIndex = 14`, and exact adjacency / multiplicity classification
   of `assocGraph ex32Hypergraph` into its four components (`ex32_partAdjMult_apply` and
   `ex32_assocGraph_adj_iff`).
3. **Example 5.1 (`Part1.tex:295--303`)**: explicit `ExactWalk`, `IsExactPath`, and `IsExactCycle`
   witnesses `ex51Walk`, `ex51Path`, and `ex51Cycle` on `ex31Hypergraph`.
4. **Example 5.2 (`Part1.tex:345--352, 362`, Fig. `F14.pdf`)**: `ex52Hypergraph` on `Fin 13`,
   simplicity, `ex52_isExactlyConnected`, and exact distances `ed_H(1, 6) = 3`, `ed_H(6, 13) = 1`,
   `ed_H(1, 13) = 5` violating the triangle inequality (`3 + 1 < 5`).

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`):
  - Section 3: Example 3.1 (`lines 139--155`) and Example 3.2 (`lines 162--169`)
  - Section 5: Example 5.1 (`lines 295--303`) and Example 5.2 (`lines 345--352, 362`)

## Formalization Notes

- **Example 3.1 (`Part1.tex:154`)**: the displayed index set `A₁` includes `(4, 14)` and `(5, 13)`
  while omitting their symmetric partners `(14, 4)` and `(13, 5)`, even though
  `U(H)_{S₁₄, S₄} = 1` and `U(H)_{S₁₃, S₅} = 1` (`ex31_erratum_A1_asymmetry`).
-/

public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Examples3And5

private lemma subset_pair_cases {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (hab : a ≠ b) (hSne : S.Nonempty) (hSsub : S ⊂ ({a, b} : Finset α)) :
    S = {a} ∨ S = {b} := by
  have hc : #S < 2 := (Finset.card_lt_card hSsub).trans_eq (Finset.card_pair hab)
  have hpos : 0 < #S := Finset.card_pos.mpr hSne
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show #S = 1 by omega)
  have hx := Finset.mem_insert.mp (hSsub.subset (Finset.mem_singleton_self x))
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (congrArg (fun y : α ↦ ({y} : Finset α)) (Finset.mem_singleton.mp hx))

private lemma subset_triple_cases {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hSne : S.Nonempty) (hSsub : S ⊂ ({a, b, c} : Finset α)) :
    S = {a} ∨ S = {b} ∨ S = {c} ∨ S = {a, b} ∨ S = {a, c} ∨ S = {b, c} := by
  have hmem : ∀ x ∈ S, x = a ∨ x = b ∨ x = c := fun x hx ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hSsub.subset hx
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
  · exfalso
    refine hSsub.not_subset fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · right; right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ ha⟩
  · right; right; right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · right; left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hb⟩
  · right; right; left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hc⟩
  · exfalso; obtain ⟨x, hx⟩ := hSne; rcases hmem x hx with rfl | rfl | rfl <;> contradiction

/-! ### 1. Example 3.1 (`Part1.tex:139--155`, Fig. `F12.pdf`) -/

/-- Hyperedges of Example 3.1 (`Part1.tex:139--155`, Fig. `F12.pdf`) on `Fin 6`
(`0 ↦ 1, ..., 5 ↦ 6`): `{1}` (mult. 1), `{1,2,3}` (mult. 2), `{1,2,4}`, `{3,4}`, `{5,6}`,
`{4,5,6}`. -/
@[expose] def ex31Edges : Fin 7 → Finset (Fin 6)
  | 0 => {0}
  | 1 => {0, 1, 2}
  | 2 => {0, 1, 2}
  | 3 => {0, 1, 3}
  | 4 => {2, 3}
  | 5 => {4, 5}
  | 6 => {3, 4, 5}

/-- The 6-vertex, 7-edge (6 distinct edges) multi-hypergraph `H` of Example 3.1
(`Part1.tex:139--155`). -/
@[expose] def ex31Hypergraph : MultiHypergraph (Fin 6) (Fin 7) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex31Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

/-- Exact enumeration `S₁, ..., S₁₄` of `I(H)` in the order listed in Example 3.1
(`Part1.tex:146`), 0-indexed as `0..13`. -/
@[expose] def ex31Parts : Fin 14 → Finset (Fin 6)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {3} | 4 => {4} | 5 => {5}
  | 6 => {0, 1} | 7 => {0, 2} | 8 => {0, 3} | 9 => {1, 2}
  | 10 => {1, 3} | 11 => {3, 4} | 12 => {3, 5} | 13 => {4, 5}

lemma ex31Parts_injective : Function.Injective ex31Parts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

lemma mem_unifiedIndex_ex31_iff {S : Finset (Fin 6)} :
    S ∈ unifiedIndex ex31Hypergraph ↔ ∃ i : Fin 14, S = ex31Parts i := by
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩)
    · fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · fin_cases e <;> dsimp [ex31Hypergraph, ex31Edges] at hSsub
      · exfalso
        have hlt : #S < 1 := by simpa using Finset.card_lt_card hSsub
        have hpos : 0 < #S := Finset.card_pos.mpr hSne
        omega
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨9, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨9, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨10, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
        · exact ⟨13, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨1, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨2, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨3, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨4, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨5, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨1, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨1, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨3, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨1, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨3, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨6, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨6, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨6, Finset.mem_univ _, by decide, by decide⟩

/-- The `e`-index of `ex31Hypergraph` is `14` (`Part1.tex:146`). -/
theorem ex31_eIndex : eIndex ex31Hypergraph = 14 := by
  classical
  rw [eIndex_def, show unifiedIndex ex31Hypergraph = Finset.univ.image ex31Parts by
    ext S; rw [mem_unifiedIndex_ex31_iff, Finset.mem_image]; simp [eq_comm],
    Finset.card_image_of_injective _ ex31Parts_injective, Finset.card_fin]

/-- Canonical element `S_{i+1}` of `unifiedIndex ex31Hypergraph` (`i : Fin 14`). -/
def ex31Idx (i : Fin 14) : unifiedIndex ex31Hypergraph :=
  ⟨ex31Parts i, mem_unifiedIndex_ex31_iff.mpr ⟨i, rfl⟩⟩

@[simp] lemma coe_ex31Idx (i : Fin 14) : (ex31Idx i : Finset (Fin 6)) = ex31Parts i := by rfl

/-- The literal index list `A₁` displayed in Example 3.1 (`Part1.tex:154`), shifted 1..14 -> 0..13.
-/
@[expose] def ex31A1Literal : List (Fin 14 × Fin 14) :=
  [(0, 0), (0, 10), (10, 0), (1, 8), (8, 1), (2, 3), (3, 2), (3, 6), (6, 3),
   (3, 13), (4, 5), (5, 4), (4, 12), (5, 11), (11, 5)]

/-- The multiplicity-2 index list `A₂` displayed in Example 3.1 (`Part1.tex:154`), shifted 0..13.
-/
@[expose] def ex31A2Literal : List (Fin 14 × Fin 14) :=
  [(0, 9), (9, 0), (1, 7), (7, 1), (2, 6), (6, 2)]

private lemma ex31_edgeMult_decide (S : Finset (Fin 6)) :
    edgeMult ex31Hypergraph S =
      #(Finset.univ.filter fun e : Fin 7 ↦ ex31Edges e = S) := by
  rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]; rfl

private def ex31ActualNat (i j : Fin 14) : ℕ :=
  if i = j then
    if #(ex31Parts i) = 1 then
      #(Finset.univ.filter fun e : Fin 7 ↦ ex31Edges e = ex31Parts i)
    else 0
  else if Disjoint (ex31Parts i) (ex31Parts j) then
    #(Finset.univ.filter fun e : Fin 7 ↦ ex31Edges e = ex31Parts i ∪ ex31Parts j)
  else 0

private def ex31ExpectedNat (i j : Fin 14) : ℕ :=
  if (i, j) ∈ ex31A2Literal then 2
  else if (i, j) ∈ ex31A1Literal ∨ (i, j) = (13, 3) ∨ (i, j) = (12, 4) then 1
  else 0

private lemma ex31ActualNat_eq (i j : Fin 14) :
    ex31ActualNat i j = ex31ExpectedNat i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact evaluation of every entry `(ex31Idx i, ex31Idx j)` of `unifiedMatrix ℝ ex31Hypergraph`:
equals `2` on `A₂`, `1` on `A₁ ∪ {(13, 3), (12, 4)}`, and `0` elsewhere (`Part1.tex:147--155`). -/
theorem ex31_unifiedMatrix_apply (i j : Fin 14) :
    unifiedMatrix ℝ ex31Hypergraph (ex31Idx i) (ex31Idx j) =
      if (i, j) ∈ ex31A2Literal then 2
      else if (i, j) ∈ ex31A1Literal ∨ (i, j) = (13, 3) ∨ (i, j) = (12, 4) then 1
      else 0 := by
  classical
  have hnat : unifiedMatrix ℝ ex31Hypergraph (ex31Idx i) (ex31Idx j) =
      ((ex31ActualNat i j : ℕ) : ℝ) := by
    rw [unifiedMatrix_apply,
      Subsingleton.elim (Classical.decEq (unifiedIndex ex31Hypergraph)) inferInstance,
      Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance,
      Subsingleton.elim (Classical.dec (Disjoint (ex31Idx i).1 (ex31Idx j).1)) inferInstance]
    have hinj : (ex31Idx i = ex31Idx j) ↔ (i = j) :=
      ⟨fun h ↦ ex31Parts_injective (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
    simp only [ex31ActualNat, hinj, coe_ex31Idx, ex31_edgeMult_decide]
    split_ifs <;> simp
  rw [hnat, ex31ActualNat_eq]
  simp only [ex31ExpectedNat]
  split_ifs <;> norm_num

/-- **Example 3.1 Erratum (`Part1.tex:154`)**: the displayed set `A₁` lists `(4, 14)` and
`(5, 13)` (0-based `(3, 13)` and `(4, 12)`) while omitting their symmetric partners `(14, 4)` and
`(13, 5)` (`(13, 3)` and `(12, 4)`), whereas `U(H)_{S₁₄, S₄} = 1` and `U(H)_{S₁₃, S₅} = 1`. -/
theorem ex31_erratum_A1_asymmetry :
    (3, 13) ∈ ex31A1Literal ∧ (13, 3) ∉ ex31A1Literal ∧
      (4, 12) ∈ ex31A1Literal ∧ (12, 4) ∉ ex31A1Literal ∧
      unifiedMatrix ℝ ex31Hypergraph (ex31Idx 13) (ex31Idx 3) = 1 ∧
      unifiedMatrix ℝ ex31Hypergraph (ex31Idx 12) (ex31Idx 4) = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h1 : ((13 : Fin 14), (3 : Fin 14)) ∉ ex31A2Literal := by decide
    have h2 : ((13 : Fin 14), (3 : Fin 14)) ∈ ex31A1Literal ∨
        ((13 : Fin 14), (3 : Fin 14)) = (13, 3) ∨
        ((13 : Fin 14), (3 : Fin 14)) = (12, 4) := by decide
    rw [ex31_unifiedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    exact ite_eq_left_iff.mpr fun h ↦ (h h2).elim
  · have h1 : ((12 : Fin 14), (4 : Fin 14)) ∉ ex31A2Literal := by decide
    have h2 : ((12 : Fin 14), (4 : Fin 14)) ∈ ex31A1Literal ∨
        ((12 : Fin 14), (4 : Fin 14)) = (13, 3) ∨
        ((12 : Fin 14), (4 : Fin 14)) = (12, 4) := by decide
    rw [ex31_unifiedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    exact ite_eq_left_iff.mpr fun h ↦ (h h2).elim

/-! ### 2. Example 3.2 (`Part1.tex:162--169`, Fig. `F10.pdf`) -/

/-- Hyperedges of Example 3.2 (`Part1.tex:162--169`, Fig. `F10.pdf`): `ex31Hypergraph` with the
loop `{1}` (`{0}`) removed. -/
@[expose] def ex32Edges : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 2}
  | 2 => {0, 1, 3}
  | 3 => {2, 3}
  | 4 => {4, 5}
  | 5 => {3, 4, 5}

/-- The loopless hypergraph `H'` of Example 3.2 (`Part1.tex:162--169`). -/
@[expose] def ex32Hypergraph : MultiHypergraph (Fin 6) (Fin 6) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex32Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

theorem ex32_isLoopless : IsLoopless ex32Hypergraph := fun e _ ↦ by
  fin_cases e <;> decide

theorem mem_unifiedIndex_ex32_iff {S : Finset (Fin 6)} :
    S ∈ unifiedIndex ex32Hypergraph ↔ ∃ i : Fin 14, S = ex31Parts i := by
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩)
    · fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · fin_cases e <;> dsimp [ex32Hypergraph, ex32Edges] at hSsub
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨9, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨9, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨10, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
        · exact ⟨13, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨1, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨2, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨3, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨4, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨5, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩

theorem ex32_eIndex : eIndex ex32Hypergraph = 14 := by
  classical
  rw [eIndex_def, show unifiedIndex ex32Hypergraph = Finset.univ.image ex31Parts by
    ext S; rw [mem_unifiedIndex_ex32_iff, Finset.mem_image]; simp [eq_comm],
    Finset.card_image_of_injective _ ex31Parts_injective, Finset.card_fin]

/-- Canonical element `S_{i+1}` of `unifiedIndex ex32Hypergraph` (`i : Fin 14`). -/
def ex32Idx (i : Fin 14) : unifiedIndex ex32Hypergraph :=
  ⟨ex31Parts i, mem_unifiedIndex_ex32_iff.mpr ⟨i, rfl⟩⟩

private lemma ex32_edgeMult_decide (S : Finset (Fin 6)) :
    edgeMult ex32Hypergraph S =
      #(Finset.univ.filter fun e : Fin 6 ↦ ex32Edges e = S) := by
  rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]; rfl

/-- Exact associated-graph edge and multiplicity table for Example 3.2 (`F10.pdf`,
`Part1.tex:162--169`): partitions `I(H')` into the four components `{S₁, S₁₀, S₁₁}`,
`{S₂, S₈, S₉}`, `{S₃, S₄, S₇, S₁₄}`, and `{S₅, S₆, S₁₂, S₁₃}` (`P₄`). -/
theorem ex32_assocGraph_adj_iff (i j : Fin 14) :
    (assocGraph ex32Hypergraph).Adj (ex32Idx i) (ex32Idx j) ↔
      (i, j) ∈ ex31A2Literal ∨ (i, j) ∈ (ex31A1Literal.erase (0, 0)) ∨
        (i, j) = (13, 3) ∨ (i, j) = (12, 4) := by
  classical
  rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance]
  change (ex31Parts i ∈ unifiedIndex ex32Hypergraph ∧
    ex31Parts j ∈ unifiedIndex ex32Hypergraph ∧
    Disjoint (ex31Parts i) (ex31Parts j) ∧
    1 ≤ edgeMult ex32Hypergraph (ex31Parts i ∪ ex31Parts j)) ↔ _
  simp only [mem_unifiedIndex_ex32_iff.mpr ⟨i, rfl⟩, mem_unifiedIndex_ex32_iff.mpr ⟨j, rfl⟩,
    true_and, ex32_edgeMult_decide]
  fin_cases i <;> fin_cases j <;> decide

private def ex32ActualNat (i j : Fin 14) : ℕ :=
  if i = j then
    if #(ex31Parts i) = 1 then
      #(Finset.univ.filter fun e : Fin 6 ↦ ex32Edges e = ex31Parts i)
    else 0
  else if Disjoint (ex31Parts i) (ex31Parts j) then
    #(Finset.univ.filter fun e : Fin 6 ↦ ex32Edges e = ex31Parts i ∪ ex31Parts j)
  else 0

private def ex32ExpectedNat (i j : Fin 14) : ℕ :=
  if (i, j) ∈ ex31A2Literal then 2
  else if (i, j) ∈ ex31A1Literal.erase (0, 0) ∨ (i, j) = (13, 3) ∨ (i, j) = (12, 4) then 1
  else 0

private lemma ex32ActualNat_eq (i j : Fin 14) :
    ex32ActualNat i j = ex32ExpectedNat i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact edge-multiplicity table for Example 3.2 (`F10.pdf`, `Part1.tex:162--169`):
`unifiedMatrix ℕ ex32Hypergraph (ex32Idx i) (ex32Idx j)` equals `2` on `A₂`, `1` on
`(A₁ \ {(0, 0)}) ∪ {(13, 3), (12, 4)}`, and `0` elsewhere. -/
theorem ex32_partAdjMult_apply (i j : Fin 14) :
    unifiedMatrix ℕ ex32Hypergraph (ex32Idx i) (ex32Idx j) =
      if (i, j) ∈ ex31A2Literal then 2
      else if (i, j) ∈ ex31A1Literal.erase (0, 0) ∨ (i, j) = (13, 3) ∨ (i, j) = (12, 4) then 1
      else 0 := by
  classical
  have hinj : (ex32Idx i = ex32Idx j) ↔ (i = j) :=
    ⟨fun h ↦ ex31Parts_injective (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
  have hcoe : ∀ k : Fin 14, (ex32Idx k : Finset (Fin 6)) = ex31Parts k := fun _ ↦ rfl
  have hact : unifiedMatrix ℕ ex32Hypergraph (ex32Idx i) (ex32Idx j) = ex32ActualNat i j := by
    rw [unifiedMatrix_apply,
      Subsingleton.elim (Classical.decEq (unifiedIndex ex32Hypergraph)) inferInstance,
      Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance,
      Subsingleton.elim (Classical.dec (Disjoint (ex32Idx i).1 (ex32Idx j).1)) inferInstance]
    simp only [ex32ActualNat, hinj, hcoe, ex32_edgeMult_decide]
    split_ifs <;> simp
  rw [hact, ex32ActualNat_eq]
  rfl

/-! ### 3. Example 5.1 (`Part1.tex:295--303`) -/

/-- **Example 5.1(i)**: exact walk `{3}, {4}, {1,2}, {4}, {5,6}` of length `4` on `ex31Hypergraph`.
-/
def ex51Walk : ExactWalk ex31Hypergraph (ex31Idx 2) (ex31Idx 13) :=
  ExactWalk.consOfUnion (S₁ := ex31Idx 3) 4 (Finset.mem_univ _) (by decide) (by decide)
    (ExactWalk.consOfUnion (S₁ := ex31Idx 6) 3 (Finset.mem_univ _) (by decide) (by decide)
      (ExactWalk.consOfUnion (S₁ := ex31Idx 3) 3 (Finset.mem_univ _) (by decide) (by decide)
        (ExactWalk.consOfUnion (S₁ := ex31Idx 13) 6 (Finset.mem_univ _) (by decide) (by decide)
          .nil)))

/-- **Example 5.1(ii)**: exact path `{3}, {1,2}, {4}, {5,6}` of length `3` on `ex31Hypergraph`. -/
def ex51Path : ExactWalk ex31Hypergraph (ex31Idx 2) (ex31Idx 13) :=
  ExactWalk.consOfUnion (S₁ := ex31Idx 6) 1 (Finset.mem_univ _) (by decide) (by decide)
    (ExactWalk.consOfUnion (S₁ := ex31Idx 3) 3 (Finset.mem_univ _) (by decide) (by decide)
      (ExactWalk.consOfUnion (S₁ := ex31Idx 13) 6 (Finset.mem_univ _) (by decide) (by decide)
        .nil))

/-- **Example 5.1(iii)**: exact cycle `{1,2}, {3}, {4}, {1,2}` of length `3` on `ex31Hypergraph`.
-/
def ex51Cycle : ExactWalk ex31Hypergraph (ex31Idx 6) (ex31Idx 6) :=
  ExactWalk.consOfUnion (S₁ := ex31Idx 2) 1 (Finset.mem_univ _) (by decide) (by decide)
    (ExactWalk.consOfUnion (S₁ := ex31Idx 3) 4 (Finset.mem_univ _) (by decide) (by decide)
      (ExactWalk.consOfUnion (S₁ := ex31Idx 6) 3 (Finset.mem_univ _) (by decide) (by decide)
        .nil))

private lemma list_nodup_map_ex31Idx {l : List (Fin 14)} (hl : l.Nodup) :
    (l.map ex31Idx).Nodup :=
  hl.map fun _ _ heq ↦ ex31Parts_injective (congrArg Subtype.val heq)

theorem ex51_examples :
    ex51Walk.length = 4 ∧
      (ex51Path.length = 3 ∧ ex51Path.IsExactPath) ∧
      (ex51Cycle.length = 3 ∧ ex51Cycle.IsExactCycle) := by
  refine ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · rw [ExactWalk.isExactPath_def]
    change ([2, 6, 3, 13].map ex31Idx).Nodup
    exact list_nodup_map_ex31Idx (by decide)
  · rw [ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail]
    refine ⟨by decide, ?_⟩
    change ([2, 3, 6].map ex31Idx).Nodup
    exact list_nodup_map_ex31Idx (by decide)

/-! ### 4. Example 5.2 (`Part1.tex:345--352, 362`, Fig. `F14.pdf`) -/

/-- The 11 hyperedges of Example 5.2 (`Part1.tex:345--352`, Fig. `F14.pdf`) on `Fin 13`
(`0 ↦ 1, ..., 12 ↦ 13`). -/
@[expose] def ex52Edges : Fin 11 → Finset (Fin 13)
  | 0 => {0, 1, 2}
  | 1 => {2, 3}
  | 2 => {3, 4, 5}
  | 3 => {0, 6}
  | 4 => {1, 7}
  | 5 => {4, 10}
  | 6 => {5, 12}
  | 7 => {6, 7, 8}
  | 8 => {7, 8, 9, 10}
  | 9 => {9, 10, 11}
  | 10 => {11, 12}

/-- The 13-vertex simple hypergraph `H` of Example 5.2 (`Part1.tex:345--352`). -/
@[expose] def ex52Hypergraph : MultiHypergraph (Fin 13) (Fin 11) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex52Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

theorem ex52_isSimple : IsSimple ex52Hypergraph :=
  ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)⟩

private def ex52Root (v : Fin 13) : Finset (Fin 13) :=
  match v with
  | 0 => {0} | 1 => {1, 2} | 2 => {1, 2} | 3 => {3, 4} | 4 => {3, 4} | 5 => {5}
  | 6 => {6} | 7 => {7, 8} | 8 => {7, 8} | 9 => {9, 10} | 10 => {9, 10}
  | 11 => {11} | 12 => {12}

private lemma ex52Root_mem_unifiedIndex (v : Fin 13) :
    ex52Root v ∈ unifiedIndex ex52Hypergraph := by
  fin_cases v <;> rw [mem_unifiedIndex_iff]
  · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
  · exact Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inl ⟨5, Finset.mem_univ _, rfl⟩
  · exact Or.inl ⟨6, Finset.mem_univ _, rfl⟩
  · exact Or.inr ⟨7, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨7, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨8, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inr ⟨8, Finset.mem_univ _, by decide, by decide⟩
  · exact Or.inl ⟨11, Finset.mem_univ _, rfl⟩
  · exact Or.inl ⟨12, Finset.mem_univ _, rfl⟩

private def ex52TreeVerts : Fin 9 → Finset (Fin 13)
  | 0 => {0} | 1 => {1, 2} | 2 => {6} | 3 => {7, 8} | 4 => {9, 10}
  | 5 => {11} | 6 => {12} | 7 => {5} | 8 => {3, 4}

private def ex52BlockIdx : Fin 13 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 8 | 4 => 8 | 5 => 7 | 6 => 2
  | 7 => 3 | 8 => 3 | 9 => 4 | 10 => 4 | 11 => 5 | 12 => 6

private lemma ex52TreeVerts_mem (k : Fin 9) : ex52TreeVerts k ∈ unifiedIndex ex52Hypergraph := by
  fin_cases k
  · exact ex52Root_mem_unifiedIndex 0
  · exact ex52Root_mem_unifiedIndex 1
  · exact ex52Root_mem_unifiedIndex 6
  · exact ex52Root_mem_unifiedIndex 7
  · exact ex52Root_mem_unifiedIndex 9
  · exact ex52Root_mem_unifiedIndex 11
  · exact ex52Root_mem_unifiedIndex 12
  · exact ex52Root_mem_unifiedIndex 5
  · exact ex52Root_mem_unifiedIndex 3

private lemma ex52_adj_of_edge (e : Fin 11) {A B : unifiedIndex ex52Hypergraph}
    (hd : Disjoint A.1 B.1) (hu : A.1 ∪ B.1 = ex52Edges e) :
    (assocGraph ex52Hypergraph).Adj A B :=
  assocGraph_adj_of_step (e := e) (Finset.mem_univ _) hd (by
    rw [Subsingleton.elim (Classical.decEq (Fin 13)) inferInstance]; exact hu)

private lemma ex52_step1_pair {a b : Fin 13} (e : Fin 11) (A B : Finset (Fin 13))
    (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) (hu : A ∪ B = ex52Edges e)
    (hA : A ∈ unifiedIndex ex52Hypergraph) (hB : B ∈ unifiedIndex ex52Hypergraph) :
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      a ∈ S.1 ∧ b ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) ∧
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      b ∈ S.1 ∧ a ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) := by
  let SA : unifiedIndex ex52Hypergraph := ⟨A, hA⟩
  let SB : unifiedIndex ex52Hypergraph := ⟨B, hB⟩
  have hne : SA ≠ SB := fun h ↦ by
    have hAB : A = B := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd ha (hAB ▸ ha)
  let w : ExactWalk ex52Hypergraph SA SB :=
    ExactWalk.consOfUnion e (show e ∈ ex52Hypergraph.edges from Finset.mem_univ _) hd
      (show A ∪ B = ex52Hypergraph.inc e from hu) .nil
  have hwlen : 1 ≤ w.length := by dsimp [w]; decide
  have hwpath : w.IsExactPath := by
    rw [ExactWalk.isExactPath_def]
    change ([SA, SB] : List (unifiedIndex ex52Hypergraph)).Nodup
    exact List.nodup_cons.mpr ⟨fun h ↦ hne (List.mem_singleton.mp h), List.nodup_singleton _⟩
  exact ⟨⟨SA, SB, w, ha, hb, hwlen, hwpath⟩,
    ⟨SB, SA, w.reverse, hb, ha, by rwa [ExactWalk.length_reverse],
      ExactWalk.isExactPath_reverse_iff.mpr hwpath⟩⟩

private lemma ex52_same_block_cases {u v : Fin 13} (huv : u ≠ v)
    (hEq : ex52TreeVerts (ex52BlockIdx u) = ex52TreeVerts (ex52BlockIdx v)) :
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 9) := by
  fin_cases u <;> fin_cases v <;> first
    | exact absurd rfl huv
    | exact absurd hEq (by decide)
    | decide

private lemma ex52_tree_reach (k : Fin 9) :
    (assocGraph ex52Hypergraph).Reachable
      ⟨ex52TreeVerts 0, ex52TreeVerts_mem 0⟩ ⟨ex52TreeVerts k, ex52TreeVerts_mem k⟩ := by
  let T : Fin 9 → unifiedIndex ex52Hypergraph := fun i ↦ ⟨ex52TreeVerts i, ex52TreeVerts_mem i⟩
  have h01 : (assocGraph ex52Hypergraph).Adj (T 0) (T 1) :=
    ex52_adj_of_edge 0 (by decide) (by decide)
  have h02 : (assocGraph ex52Hypergraph).Adj (T 0) (T 2) :=
    ex52_adj_of_edge 3 (by decide) (by decide)
  have h23 : (assocGraph ex52Hypergraph).Adj (T 2) (T 3) :=
    ex52_adj_of_edge 7 (by decide) (by decide)
  have h34 : (assocGraph ex52Hypergraph).Adj (T 3) (T 4) :=
    ex52_adj_of_edge 8 (by decide) (by decide)
  have h45 : (assocGraph ex52Hypergraph).Adj (T 4) (T 5) :=
    ex52_adj_of_edge 9 (by decide) (by decide)
  have h56 : (assocGraph ex52Hypergraph).Adj (T 5) (T 6) :=
    ex52_adj_of_edge 10 (by decide) (by decide)
  have h67 : (assocGraph ex52Hypergraph).Adj (T 6) (T 7) :=
    ex52_adj_of_edge 6 (by decide) (by decide)
  have h78 : (assocGraph ex52Hypergraph).Adj (T 7) (T 8) :=
    ex52_adj_of_edge 2 (by decide) (by decide)
  fin_cases k
  · exact .rfl
  · exact h01.reachable
  · exact h02.reachable
  · exact h02.reachable.trans h23.reachable
  · exact (h02.reachable.trans h23.reachable).trans h34.reachable
  · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable
  · exact (((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable).trans
      h56.reachable
  · exact ((((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable).trans
      h56.reachable).trans h67.reachable
  · exact (((((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable).trans
      h56.reachable).trans h67.reachable).trans h78.reachable

private lemma ex52TreeVerts_mem_block (x : Fin 13) :
    x ∈ ex52TreeVerts (ex52BlockIdx x) := by
  fin_cases x <;> decide

private lemma ex52_pair12 :
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (1 : Fin 13) ∈ S.1 ∧ (2 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) ∧
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (2 : Fin 13) ∈ S.1 ∧ (1 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) :=
  ex52_step1_pair 0 {1} {0, 2} (by decide) (by decide) (by decide) (by decide)
    (singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _))
    (mem_unifiedIndex_iff.mpr (Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩))

private lemma ex52_pair34 :
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (3 : Fin 13) ∈ S.1 ∧ (4 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) ∧
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (4 : Fin 13) ∈ S.1 ∧ (3 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) :=
  ex52_step1_pair 2 {3} {4, 5} (by decide) (by decide) (by decide) (by decide)
    (singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _))
    (mem_unifiedIndex_iff.mpr (Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩))

private lemma ex52_pair78 :
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (7 : Fin 13) ∈ S.1 ∧ (8 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) ∧
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (8 : Fin 13) ∈ S.1 ∧ (7 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) :=
  ex52_step1_pair 7 {7} {6, 8} (by decide) (by decide) (by decide) (by decide)
    (singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _))
    (mem_unifiedIndex_iff.mpr (Or.inr ⟨7, Finset.mem_univ _, by decide, by decide⟩))

private lemma ex52_pair910 :
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (9 : Fin 13) ∈ S.1 ∧ (10 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) ∧
    (∃ (S S' : unifiedIndex ex52Hypergraph) (w : ExactWalk ex52Hypergraph S S'),
      (10 : Fin 13) ∈ S.1 ∧ (9 : Fin 13) ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath) :=
  ex52_step1_pair 8 {9} {7, 8, 10} (by decide) (by decide) (by decide) (by decide)
    (singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _))
    (mem_unifiedIndex_iff.mpr (Or.inr ⟨8, Finset.mem_univ _, by decide, by decide⟩))

/-- **Example 5.2 (`Part1.tex:345--352`)**: `ex52Hypergraph` is exactly connected. -/
theorem ex52_isExactlyConnected : IsExactlyConnected ex52Hypergraph := by
  intro u _ v _ huv
  let T : Fin 9 → unifiedIndex ex52Hypergraph := fun k ↦ ⟨ex52TreeVerts k, ex52TreeVerts_mem k⟩
  by_cases hTne : T (ex52BlockIdx u) = T (ex52BlockIdx v)
  · have hEq : ex52TreeVerts (ex52BlockIdx u) = ex52TreeVerts (ex52BlockIdx v) :=
      congrArg Subtype.val hTne
    rcases ex52_same_block_cases huv hEq with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ex52_pair12.1
    · exact ex52_pair12.2
    · exact ex52_pair34.1
    · exact ex52_pair34.2
    · exact ex52_pair78.1
    · exact ex52_pair78.2
    · exact ex52_pair910.1
    · exact ex52_pair910.2
  · have hr : (assocGraph ex52Hypergraph).Reachable (T (ex52BlockIdx u)) (T (ex52BlockIdx v)) :=
      (ex52_tree_reach (ex52BlockIdx u)).symm.trans (ex52_tree_reach (ex52BlockIdx v))
    let w := (assocWalkToExactWalk hr.some).bypass
    exact ⟨T (ex52BlockIdx u), T (ex52BlockIdx v), w, ex52TreeVerts_mem_block u,
      ex52TreeVerts_mem_block v, (ExactWalk.bypass_isExactPath _).one_le_length_iff_ne.mpr hTne,
      ExactWalk.bypass_isExactPath _⟩

private def ex52Pot0 (S : Finset (Fin 13)) : ℕ :=
  if S = {0} ∨ S = {0, 1} ∨ S = {0, 2} then 0
  else if S = {1} ∨ S = {2} ∨ S = {6} ∨ S = {1, 2} then 1
  else if S = {3} ∨ S = {7} ∨ S = {7, 8} then 2
  else if S = {4, 5} ∨ S = {6, 8} ∨ S = {9, 10} ∨ S = {8, 9, 10} then 3
  else if S = {11} then 4
  else if S = {12} then 5
  else if S = {5} then 6
  else if S = {3, 4} then 7
  else 99

private lemma ex52_quad_step {a b c d : Fin 13}
    {A : Finset (Fin 13)} (hsub : A ⊆ {a, b, c, d}) (hAne : A.Nonempty)
    (hd : ({a, b, c, d} \ A).Nonempty) :
    A = {a} ∨ A = {b} ∨ A = {c} ∨ A = {d} ∨ A = {a, b} ∨ A = {a, c} ∨ A = {a, d} ∨
      A = {b, c} ∨ A = {b, d} ∨ A = {c, d} ∨ A = {a, b, c} ∨ A = {a, b, d} ∨
      A = {a, c, d} ∨ A = {b, c, d} := by
  have hmem : ∀ x ∈ A, x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hsub hx
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA' : c ∈ A <;>
    by_cases hdA : d ∈ A
  · exfalso; obtain ⟨y, hy⟩ := hd; rw [Finset.mem_sdiff] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy.1 with rfl | rfl | rfl | rfl <;> exact hy.2 (by assumption)
  · have heq : A = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a, b, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a, b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {a} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ haA⟩
    tauto
  · have heq : A = {b, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {b, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {b} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hbA⟩
    tauto
  · have heq : A = {c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    tauto
  · have heq : A = {c} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hcA'⟩
    tauto
  · have heq : A = {d} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hdA⟩
    tauto
  · exfalso; obtain ⟨x, hx⟩ := hAne; rcases hmem x hx with rfl | rfl | rfl | rfl <;> contradiction

private lemma ex52Pot0_step (e : Fin 11) {A B : Finset (Fin 13)}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hun : A ∪ B = ex52Edges e) :
    ex52Pot0 B ≤ ex52Pot0 A + 1 := by
  have hAsub : A ⊂ ex52Edges e := Finset.ssubset_iff_subset_ne.mpr
    ⟨hun ▸ Finset.subset_union_left, fun heq ↦ by
      obtain ⟨y, hy⟩ := hBne
      exact Finset.disjoint_left.mp hdisj (heq ▸ hun ▸ Finset.subset_union_right hy) hy⟩
  have hBeq : B = ex52Edges e \ A := by rw [← hun, Finset.union_sdiff_cancel_left hdisj]
  subst hBeq
  fin_cases e <;> dsimp [ex52Edges] at hAsub ⊢
  · rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide
  · rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide
  · rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases ex52_quad_step hAsub.subset hAne (Finset.sdiff_nonempty.mpr hAsub.not_subset) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases subset_pair_cases (by decide) hAne hAsub with rfl | rfl <;> decide

private lemma ex52Pot0_walk_le {S S' : unifiedIndex ex52Hypergraph}
    (w : ExactWalk ex52Hypergraph S S') : ex52Pot0 S'.1 ≤ ex52Pot0 S.1 + w.length := by
  induction w with
  | nil => simp
  | @cons S₀ S₁ _ e he hd hu rest ih =>
    rw [Subsingleton.elim (Classical.decEq (Fin 13)) inferInstance] at hu
    have hstep := ex52Pot0_step e (nonempty_of_mem_unifiedIndex S₀.2)
      (nonempty_of_mem_unifiedIndex S₁.2) hd hu
    rw [ExactWalk.length_cons]
    omega

private lemma ex52_mem_unifiedIndex_zero {S : Finset (Fin 13)}
    (hS : S ∈ unifiedIndex ex52Hypergraph) (h0 : (0 : Fin 13) ∈ S) :
    ex52Pot0 S = 0 := by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩
  · have : v = 0 := (Finset.mem_singleton.mp h0).symm; subst this; decide
  · fin_cases e <;> dsimp [ex52Hypergraph, ex52Edges] at hSsub
    · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert h0; decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
        first | decide | (exfalso; revert h0; decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)
    · exfalso; exact absurd (hSsub.subset h0) (by decide)

private lemma ex52_mem_unifiedIndex_five {S : Finset (Fin 13)}
    (hS : S ∈ unifiedIndex ex52Hypergraph) (h5 : (5 : Fin 13) ∈ S) :
    3 ≤ ex52Pot0 S := by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩
  · have : v = 5 := (Finset.mem_singleton.mp h5).symm; subst this; decide
  · fin_cases e <;> dsimp [ex52Hypergraph, ex52Edges] at hSsub
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert h5; decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;> decide
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)
    · exfalso; exact absurd (hSsub.subset h5) (by decide)

private lemma ex52_mem_unifiedIndex_twelve {S : Finset (Fin 13)}
    (hS : S ∈ unifiedIndex ex52Hypergraph) (h12 : (12 : Fin 13) ∈ S) :
    5 ≤ ex52Pot0 S := by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩
  · have : v = 12 := (Finset.mem_singleton.mp h12).symm; subst this; decide
  · fin_cases e <;> dsimp [ex52Hypergraph, ex52Edges] at hSsub
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;> decide
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · exfalso; exact absurd (hSsub.subset h12) (by decide)
    · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
        first | decide | (exfalso; revert h12; decide)

/-- **Example 5.2 (`Part1.tex:362`, Fig. `F14.pdf`)**: exact distances `ed_H(1, 6) = 3`,
`ed_H(6, 13) = 1`, `ed_H(1, 13) = 5` (0-indexed `0, 5, 12`) and failure of the triangle
inequality `3 + 1 < 5`. -/
theorem ex52_exactDist_values :
    exactDist ex52Hypergraph 0 5 = 3 ∧
      exactDist ex52Hypergraph 5 12 = 1 ∧
      exactDist ex52Hypergraph 0 12 = 5 ∧
      exactDist ex52Hypergraph 0 5 + exactDist ex52Hypergraph 5 12 <
        exactDist ex52Hypergraph 0 12 := by
  let S0 : unifiedIndex ex52Hypergraph := ⟨{0}, ex52Root_mem_unifiedIndex 0⟩
  let S01 : unifiedIndex ex52Hypergraph :=
    ⟨{0, 1}, mem_unifiedIndex_iff.mpr (Or.inr ⟨0, Finset.mem_univ _, by decide, by decide⟩)⟩
  let S2 : unifiedIndex ex52Hypergraph :=
    ⟨{2}, singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _)⟩
  let S3 : unifiedIndex ex52Hypergraph :=
    ⟨{3}, singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ _)⟩
  let S45 : unifiedIndex ex52Hypergraph :=
    ⟨{4, 5}, mem_unifiedIndex_iff.mpr (Or.inr ⟨2, Finset.mem_univ _, by decide, by decide⟩)⟩
  let S5 : unifiedIndex ex52Hypergraph := ex52Root_mem_unifiedIndex 5 |> (⟨{5}, ·⟩)
  let S6 : unifiedIndex ex52Hypergraph := ⟨{6}, ex52Root_mem_unifiedIndex 6⟩
  let S78 : unifiedIndex ex52Hypergraph := ⟨{7, 8}, ex52Root_mem_unifiedIndex 7⟩
  let S910 : unifiedIndex ex52Hypergraph := ⟨{9, 10}, ex52Root_mem_unifiedIndex 9⟩
  let S11 : unifiedIndex ex52Hypergraph := ⟨{11}, ex52Root_mem_unifiedIndex 11⟩
  let S12' : unifiedIndex ex52Hypergraph := ⟨{12}, ex52Root_mem_unifiedIndex 12⟩
  have h05_le : exactDist ex52Hypergraph 0 5 ≤ 3 := by
    let w : ExactWalk ex52Hypergraph S01 S45 :=
      ExactWalk.consOfUnion (S₁ := S2) 0 (Finset.mem_univ _) (by decide) (by decide)
        (ExactWalk.consOfUnion (S₁ := S3) 1 (Finset.mem_univ _) (by decide) (by decide)
          (ExactWalk.consOfUnion (S₁ := S45) 2 (Finset.mem_univ _) (by decide) (by decide) .nil))
    exact exactDist_le_of_exactWalk (by decide) (fun h ↦ by
      have := congrArg Subtype.val h; revert this; decide) w (by decide) (by decide)
  have h512_le : exactDist ex52Hypergraph 5 12 ≤ 1 := by
    let w : ExactWalk ex52Hypergraph S5 S12' :=
      ExactWalk.consOfUnion (S₁ := S12') 6 (Finset.mem_univ _) (by decide) (by decide) .nil
    exact exactDist_le_of_exactWalk (by decide) (fun h ↦ by
      have := congrArg Subtype.val h; revert this; decide) w (by decide) (by decide)
  have h012_le : exactDist ex52Hypergraph 0 12 ≤ 5 := by
    let w : ExactWalk ex52Hypergraph S0 S12' :=
      ExactWalk.consOfUnion (S₁ := S6) 3 (Finset.mem_univ _) (by decide) (by decide)
        (ExactWalk.consOfUnion (S₁ := S78) 7 (Finset.mem_univ _) (by decide) (by decide)
          (ExactWalk.consOfUnion (S₁ := S910) 8 (Finset.mem_univ _) (by decide) (by decide)
            (ExactWalk.consOfUnion (S₁ := S11) 9 (Finset.mem_univ _) (by decide) (by decide)
              (ExactWalk.consOfUnion (S₁ := S12') 10 (Finset.mem_univ _) (by decide) (by decide)
                .nil))))
    exact exactDist_le_of_exactWalk (by decide) (fun h ↦ by
      have := congrArg Subtype.val h; revert this; decide) w (by decide) (by decide)
  have h05_ge : (3 : ℕ∞) ≤ exactDist ex52Hypergraph 0 5 := by
    rw [exactDist_of_ne ex52Hypergraph (by decide)]
    refine le_iInf fun A ↦ le_iInf fun B ↦ le_iInf fun w ↦ le_iInf fun h0A ↦
      le_iInf fun h5B ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ Nat.cast_le.mpr ?_
    have hp := ex52Pot0_walk_le w
    rw [ex52_mem_unifiedIndex_zero A.2 h0A, zero_add] at hp
    exact (ex52_mem_unifiedIndex_five B.2 h5B).trans hp
  have h512_ge : (1 : ℕ∞) ≤ exactDist ex52Hypergraph 5 12 :=
    one_le_exactDist_of_ne ex52Hypergraph (by decide)
  have h012_ge : (5 : ℕ∞) ≤ exactDist ex52Hypergraph 0 12 := by
    rw [exactDist_of_ne ex52Hypergraph (by decide)]
    refine le_iInf fun A ↦ le_iInf fun B ↦ le_iInf fun w ↦ le_iInf fun h0A ↦
      le_iInf fun h12B ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ Nat.cast_le.mpr ?_
    have hp := ex52Pot0_walk_le w
    rw [ex52_mem_unifiedIndex_zero A.2 h0A, zero_add] at hp
    exact (ex52_mem_unifiedIndex_twelve B.2 h12B).trans hp
  have h05 : exactDist ex52Hypergraph 0 5 = 3 := le_antisymm h05_le h05_ge
  have h512 : exactDist ex52Hypergraph 5 12 = 1 := le_antisymm h512_le h512_ge
  have h012 : exactDist ex52Hypergraph 0 12 = 5 := le_antisymm h012_le h012_ge
  exact ⟨h05, h512, h012, by rw [h05, h512, h012]; decide⟩

end Examples3And5

end Papers.arxiv_2411_07214
