module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruce E. Sagan and Alexander N. Wilson, "Centralizers in the plactic monoid", arXiv:2410.20460
(2024-10-27), https://arxiv.org/abs/2410.20460. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Plactic.Basic
public import PaperLib.Combinatorics.Plactic.TableauEquiv
public import Mathlib.Data.PNat.Basic

/-!
# Plactic Centralizers and Necessary Conditions

This module formalizes the centralizer of a word in the plactic monoid over positive integers,
its finite alphabet-bounded counting function and RSK partition-fiber decomposition, and the
necessary conditions on the insertion tableau of a centralizing word via row-multiplicity
dominance and bumping-trace tracking.

## Main declarations

- **Centralizers**: `centralizer`, `centralizer_def`, `mem_centralizer_iff`,
  `mem_centralizer_iff_insertionTableau_eq`, `nil_mem_centralizer`, `self_mem_centralizer`,
  `mem_centralizer_comm`, `mem_centralizer_of_knuthEquiv`, `centralizer_eq_of_knuthEquiv`,
  `centralizer_nil`, `append_mem_centralizer`.
- **Bounded counts & RSK decomposition**: `centralizerCount`, `centralizerCount_def`,
  `finite_pnatWords_length_le`, `finite_centralizer_length_le`, `centralizerCount_zero`,
  `centralizerCount_eq_zero_of_zero_of_pos`, `centralizerCount_eq_of_centralizer_eq`,
  `pnatWordEquivIcc`, `centralizerCount_eq_sum_partition_of_iff`,
  `centralizerCount_eq_sum_partition_of_rows_iff`, `centralizerCount_eq_sum_partition`,
  `knuthEquiv_rowReadingWord_toRows_iff_exists_mem_centralizer`.
- **Row multiplicities, dominance, and runs**: `rowMultiplicity`, `WeakCompDominates`,
  `weakCompDominates_refl`, `weakCompDominates_trans`, `weakCompDominates_antisymm`, `descSeq`,
  `row_succ_le_of_mem_getD`.
- **Necessary conditions**: `rowMultiplicity_dominates_append_cons`,
  `rowMultiplicity_eq_of_mem_centralizer`, `rowMultiplicity_prefix_eq_of_mem_centralizer`,
  `rowInsertTrace_ne_of_mem_centralizer`, `le_of_mem_row_of_sublist_descSeq`,
  `le_of_mem_row_zero_of_mem_centralizer`.
- **Witnesses**: `three_two_one_mem_centralizer_two_one`, `three_one_notMem_centralizer_two_one`,
  `centralizerCount_one_two_singleton_one`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).

## Source correspondence

Source file: `main.tex` (`arXiv:2410.20460v1`)

- Section 1: `centralizer`, `mem_centralizer_iff_insertionTableau_eq`,
  `centralizerCount`, `centralizerCount_zero`, `centralizerCount_eq_zero_of_zero_of_pos`.
- Section 2 (single-letter dominance lemma): `rowMultiplicity`, `WeakCompDominates`,
  `rowMultiplicity_dominates_append_cons`.
- Corollary 2.2: `rowMultiplicity_eq_of_mem_centralizer`,
  `rowInsertTrace_ne_of_mem_centralizer`.
- Lemma 2.3: `descSeq`, `le_of_mem_row_of_sublist_descSeq`,
  `le_of_mem_row_zero_of_mem_centralizer`.
- Eq. (2): `centralizerCount_eq_sum_partition`,
  `centralizerCount_eq_sum_partition_of_iff`, `centralizerCount_eq_sum_partition_of_rows_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic

/-! ### Centralizers in the plactic monoid -/

section Centralizer

/-- The **centralizer** of a positive-integer word `u : List ℕ+` in the plactic monoid:
all words `w : List ℕ+` such that `u ++ w` and `w ++ u` are Knuth-equivalent. -/
@[expose] def centralizer (u : List ℕ+) : Set (List ℕ+) := {w | KnuthEquiv (u ++ w) (w ++ u)}

/-- Unfolds `centralizer`. -/
theorem centralizer_def (u : List ℕ+) : centralizer u = {w | KnuthEquiv (u ++ w) (w ++ u)} := rfl

@[simp, grind =]
theorem mem_centralizer_iff {u w : List ℕ+} :
    w ∈ centralizer u ↔ KnuthEquiv (u ++ w) (w ++ u) := Iff.rfl

/-- A word `w` lies in `centralizer u` iff `u ++ w` and `w ++ u` have equal insertion tableaux. -/
theorem mem_centralizer_iff_insertionTableau_eq {u w : List ℕ+} :
    w ∈ centralizer u ↔ insertionTableau (u ++ w) = insertionTableau (w ++ u) :=
  knuthEquiv_iff_insertionTableau_eq

/-- The empty word belongs to the centralizer of every word. -/
theorem nil_mem_centralizer (u : List ℕ+) : [] ∈ centralizer u := by simp

/-- Every word belongs to its own centralizer. -/
theorem self_mem_centralizer (u : List ℕ+) : u ∈ centralizer u := knuthEquiv_refl (u ++ u)

/-- Membership in the plactic centralizer is symmetric in the two words. -/
theorem mem_centralizer_comm {u w : List ℕ+} : w ∈ centralizer u ↔ u ∈ centralizer w :=
  ⟨knuthEquiv_symm, knuthEquiv_symm⟩

/-- The plactic centralizer is a union of Knuth equivalence classes. -/
theorem mem_centralizer_of_knuthEquiv {u w w' : List ℕ+} (h : KnuthEquiv w w') :
    w ∈ centralizer u ↔ w' ∈ centralizer u :=
  ⟨fun hw ↦ knuthEquiv_trans ((knuthEquiv_symm h).append_left u)
      (knuthEquiv_trans hw (h.append_right u)),
    fun hw' ↦ knuthEquiv_trans (h.append_left u)
      (knuthEquiv_trans hw' ((knuthEquiv_symm h).append_right u))⟩

/-- Knuth-equivalent words have identical centralizers. -/
theorem centralizer_eq_of_knuthEquiv {u u' : List ℕ+} (h : KnuthEquiv u u') :
    centralizer u = centralizer u' :=
  Set.ext fun _ ↦ by
    rw [mem_centralizer_comm, mem_centralizer_of_knuthEquiv h, mem_centralizer_comm]

@[simp]
theorem centralizer_nil : centralizer ([] : List ℕ+) = Set.univ := Set.ext fun _ ↦ by simp

/-- The centralizer of `u` is closed under word concatenation. -/
theorem append_mem_centralizer {u w₁ w₂ : List ℕ+} (h₁ : w₁ ∈ centralizer u)
    (h₂ : w₂ ∈ centralizer u) : w₁ ++ w₂ ∈ centralizer u := by
  rw [mem_centralizer_iff, ← List.append_assoc]
  refine knuthEquiv_trans (h₁.append_right w₂) ?_
  rw [List.append_assoc, List.append_assoc]; exact h₂.append_left w₁

end Centralizer

/-! ### Bounded centralizer counts and RSK fiber decomposition -/

section CentralizerCount

/-- The number of words `w : List ℕ+` of length `n` with all letters at most `m` belonging to
`centralizer u`. -/
@[expose] noncomputable def centralizerCount (n m : ℕ) (u : List ℕ+) : ℕ :=
  Nat.card {w : List ℕ+ // w ∈ centralizer u ∧ w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m}

/-- Unfolds `centralizerCount`. -/
theorem centralizerCount_def (n m : ℕ) (u : List ℕ+) :
    centralizerCount n m u =
      Nat.card {w : List ℕ+ // w ∈ centralizer u ∧ w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m} := rfl

/-- Positive-integer words of fixed length `n` with entries at most `m` form a finite type. -/
theorem finite_pnatWords_length_le (n m : ℕ) :
    Finite {w : List ℕ+ // w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m} :=
  Finite.of_injective (β := Fin n → Fin (m + 1))
    (fun w i ↦ ⟨(w.1[i.1]'(w.2.1.symm ▸ i.2) : ℕ),
      Nat.lt_succ_of_le (w.2.2 _ (List.getElem_mem _))⟩) fun w₁ w₂ h ↦
    Subtype.ext <| List.ext_getElem (w₁.2.1.trans w₂.2.1.symm) fun i hi₁ _ ↦
      PNat.eq (congrArg Fin.val (congrFun h ⟨i, w₁.2.1 ▸ hi₁⟩))

/-- Length-`n` words in `centralizer u` with entries at most `m` form a finite type. -/
theorem finite_centralizer_length_le (n m : ℕ) (u : List ℕ+) :
    Finite {w : List ℕ+ // w ∈ centralizer u ∧ w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m} :=
  have := finite_pnatWords_length_le n m
  Finite.of_injective
    (fun w ↦ (⟨w.1, w.2.2⟩ : {w : List ℕ+ // w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- There is exactly one length-`0` word (the empty word) in `centralizer u`. -/
@[simp]
theorem centralizerCount_zero (m : ℕ) (u : List ℕ+) : centralizerCount 0 m u = 1 :=
  @Nat.card_unique _ ⟨⟨[], nil_mem_centralizer u, rfl, by simp⟩⟩
    ⟨fun a b ↦ Subtype.ext ((List.eq_nil_of_length_eq_zero a.2.2.1).trans
      (List.eq_nil_of_length_eq_zero b.2.2.1).symm)⟩

/-- No nonempty positive-integer word has all entries at most `0`. -/
theorem centralizerCount_eq_zero_of_zero_of_pos {n : ℕ} (hn : 0 < n) (u : List ℕ+) :
    centralizerCount n 0 u = 0 :=
  Nat.card_eq_zero.mpr <| Or.inl ⟨fun w ↦ by
    have h0 : 0 < w.1.length := w.2.2.1.symm ▸ hn
    have hpos := (w.1[0]'h0).pos
    have hle := w.2.2.2 _ (List.getElem_mem h0)
    omega⟩

/-- Words with identical centralizers have identical bounded centralizer counts. -/
theorem centralizerCount_eq_of_centralizer_eq {u v : List ℕ+} (h : centralizer u = centralizer v)
    (n m : ℕ) : centralizerCount n m u = centralizerCount n m v := by
  rw [centralizerCount_def, centralizerCount_def, h]

/-- Canonical bijection between length-`n` words in `ℕ+` bounded above by `m` and length-`n` words
in `ℕ` with letters in `{1, …, m}`. -/
@[expose] def pnatWordEquivIcc (n m : ℕ) :
    {w : List ℕ+ // w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m} ≃
      {w : List ℕ // w.length = n ∧ ∀ x ∈ w, 1 ≤ x ∧ x ≤ m} where
  toFun w := ⟨w.1.map PNat.val, by simp [w.2.1], fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact ⟨x.pos, w.2.2 x hx⟩⟩
  invFun w := ⟨w.1.map Nat.toPNat', by simp [w.2.1], fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [PNat.toPNat'_coe (w.2.2 y hy).1]; exact (w.2.2 y hy).2⟩
  left_inv w := Subtype.ext <| by simp [List.map_map, Function.comp_def, PNat.coe_toPNat']
  right_inv w := Subtype.ext <| List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    simp only [List.getElem_map]; exact PNat.toPNat'_coe (w.2.2 w.1[i] (List.getElem_mem hi₂)).1

@[simp]
theorem pnatWordEquivIcc_apply_coe (n m : ℕ)
    (w : {w : List ℕ+ // w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m}) :
    (pnatWordEquivIcc n m w : List ℕ) = w.1.map PNat.val := rfl

@[simp]
theorem map_val_pnatWordEquivIcc_symm (n m : ℕ)
    (w : {w : List ℕ // w.length = n ∧ ∀ x ∈ w, 1 ≤ x ∧ x ≤ m}) :
    ((pnatWordEquivIcc n m).symm w).1.map PNat.val = w.1 :=
  congrArg Subtype.val ((pnatWordEquivIcc n m).apply_symm_apply w)

/-- **RSK partition-fiber decomposition** for `centralizerCount` under any tableau predicate `Φ`
matching membership in `centralizer u` via `wordRSKLengthEquiv`. -/
theorem centralizerCount_eq_sum_partition_of_iff (n m : ℕ) (u : List ℕ+)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop)
    (hΦ : ∀ (w : List ℕ+) (hw : w.length = n), (∀ x ∈ w, (x : ℕ) ≤ m) →
      (w ∈ centralizer u ↔
        Φ (wordRSKLengthEquiv n ⟨w.map PNat.val, by simp [hw]⟩).1
          (wordRSKLengthEquiv n ⟨w.map PNat.val, by simp [hw]⟩).2.1)) :
    centralizerCount n m u =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) := by
  have hequiv :
      {w : List ℕ+ // w ∈ centralizer u ∧ w.length = n ∧ ∀ x ∈ w, (x : ℕ) ≤ m} ≃
        {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧
          Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} :=
    { toFun := fun w ↦
        ⟨w.1.map PNat.val, by simp [w.2.2.1],
          (pnatWordEquivIcc n m ⟨w.1, w.2.2⟩).2.2, (hΦ w.1 w.2.2.1 w.2.2.2).mp w.2.1⟩
      invFun := fun v ↦
        let w := (pnatWordEquivIcc n m).symm ⟨v.1, v.2.1, v.2.2.1⟩
        have hsub : (⟨w.1.map PNat.val, by simp [w.2.1]⟩ : {l : List ℕ // l.length = n}) =
            ⟨v.1, v.2.1⟩ := Subtype.ext (map_val_pnatWordEquivIcc_symm n m ⟨v.1, v.2.1, v.2.2.1⟩)
        ⟨w.1, (hΦ w.1 w.2.1 w.2.2).mpr (by rw [hsub]; exact v.2.2.2), w.2.1, w.2.2⟩
      left_inv := fun w ↦ Subtype.ext <| by
        change ((pnatWordEquivIcc n m).symm (pnatWordEquivIcc n m ⟨w.1, w.2.2⟩)).1 = w.1
        rw [(pnatWordEquivIcc n m).symm_apply_apply]
      right_inv := fun v ↦ Subtype.ext (by simp) }
  rw [centralizerCount_def, Nat.card_congr hequiv, card_words_Icc_of_tableau_pred n m Φ]

/-- Row-list version of `centralizerCount_eq_sum_partition_of_iff`, matching `w ∈
centralizer u` against `Φ μ P` whenever `P.toRows = (insertionTableau w).map (List.map PNat.val)`.
-/
theorem centralizerCount_eq_sum_partition_of_rows_iff (n m : ℕ) (u : List ℕ+)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop)
    (hΦ : ∀ (w : List ℕ+), w.length = n → (∀ x ∈ w, (x : ℕ) ≤ m) →
      ∀ (μ : n.Partition) (P : SemistandardYoungTableau (YoungDiagram.ofPartition μ)),
        P.toRows = (insertionTableau w).map (List.map PNat.val) → (w ∈ centralizer u ↔ Φ μ P)) :
    centralizerCount n m u =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) :=
  centralizerCount_eq_sum_partition_of_iff n m u Φ fun w hw hm ↦ hΦ w hw hm _ _ <| by
    rw [toRows_wordRSKLengthEquiv_snd_fst, ← insertionTableau_def]
    exact insertionTableau_map_of_strictMono (f := PNat.val) (fun _ _ h ↦ h) w

private theorem knuthEquiv_comm_of_knuthEquiv {α : Type*} [LinearOrder α] {u v v' : List α}
    (hv : KnuthEquiv v v') : KnuthEquiv (u ++ v) (v ++ u) ↔ KnuthEquiv (u ++ v') (v' ++ u) :=
  ⟨fun h ↦ knuthEquiv_trans ((knuthEquiv_symm hv).append_left u)
      (knuthEquiv_trans h (hv.append_right u)),
    fun h ↦ knuthEquiv_trans (hv.append_left u)
      (knuthEquiv_trans h ((knuthEquiv_symm hv).append_right u))⟩

/-- A semistandard Young tableau `P` with positive entries has a row reading word commuting with
`u.map PNat.val` modulo Knuth equivalence iff `P.toRows` is the insertion tableau (mapped to `ℕ`)
of some word `w ∈ centralizer u`. -/
theorem knuthEquiv_rowReadingWord_toRows_iff_exists_mem_centralizer {μ : YoungDiagram}
    {P : SemistandardYoungTableau μ} (hpos : ∀ c ∈ μ.cells, 1 ≤ P c.1 c.2) (u : List ℕ+) :
    KnuthEquiv (u.map PNat.val ++ rowReadingWord P.toRows)
        (rowReadingWord P.toRows ++ u.map PNat.val) ↔
      ∃ w : List ℕ+, w ∈ centralizer u ∧
        (insertionTableau w).map (List.map PNat.val) = P.toRows := by
  have hmono : StrictMono PNat.val := fun _ _ h ↦ h
  constructor
  · intro hcomm
    have hpos_rw : ∀ x ∈ rowReadingWord P.toRows, 0 < x := fun x hx ↦
      (P.forall_mem_flatten_toRows_iff.mpr hpos) x
        ((rowReadingWord_perm_flatten P.toRows).subset hx)
    let w : List ℕ+ := (rowReadingWord P.toRows).map Nat.toPNat'
    have hw_map : w.map PNat.val = rowReadingWord P.toRows :=
      List.ext_getElem (by simp [w]) fun i _ hi₂ ↦ by
        simp only [w, List.getElem_map]; exact PNat.toPNat'_coe (hpos_rw _ (List.getElem_mem hi₂))
    refine ⟨w, ?_, ?_⟩
    · rw [mem_centralizer_iff, ← knuthEquiv_map_iff_of_strictMono hmono,
        List.map_append, List.map_append, hw_map]; exact hcomm
    · rw [← insertionTableau_map_of_strictMono hmono, hw_map,
        insertionTableau_rowReadingWord P.isTableauRows_toRows]
  · rintro ⟨w, hw, hrows⟩
    have hread : KnuthEquiv (w.map PNat.val) (rowReadingWord P.toRows) :=
      ((insertionTableau_map_of_strictMono hmono w).trans hrows) ▸
        knuthEquiv_rowReadingWord_insertionTableau (w.map PNat.val)
    rw [← knuthEquiv_comm_of_knuthEquiv hread, ← List.map_append, ← List.map_append,
      knuthEquiv_map_iff_of_strictMono hmono]; exact hw

/-- **Unconditional RSK partition-fiber decomposition** of `centralizerCount n m u`: for every
`n, m : ℕ` and `u : List ℕ+`, `centralizerCount n m u` equals the sum over `μ : n.Partition` of
the number of semistandard Young tableaux of shape `μ` with entries in `{1, …, m}` whose row
reading word commutes with `u.map PNat.val` modulo Knuth equivalence, weighted by
`standardCount (YoungDiagram.ofPartition μ)`. -/
theorem centralizerCount_eq_sum_partition (n m : ℕ) (u : List ℕ+) :
    centralizerCount n m u =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
            KnuthEquiv (u.map PNat.val ++ rowReadingWord P.toRows)
              (rowReadingWord P.toRows ++ u.map PNat.val)} *
          standardCount (YoungDiagram.ofPartition μ) := by
  have hmono : StrictMono PNat.val := fun _ _ h ↦ h
  refine centralizerCount_eq_sum_partition_of_rows_iff n m u
    (fun _ P ↦ KnuthEquiv (u.map PNat.val ++ rowReadingWord P.toRows)
      (rowReadingWord P.toRows ++ u.map PNat.val)) fun w _ _ _ P hP ↦ ?_
  have hread : KnuthEquiv (w.map PNat.val) (rowReadingWord P.toRows) :=
    ((insertionTableau_map_of_strictMono hmono w).trans hP.symm) ▸
      knuthEquiv_rowReadingWord_insertionTableau (w.map PNat.val)
  rw [mem_centralizer_iff, ← knuthEquiv_map_iff_of_strictMono hmono, List.map_append,
    List.map_append]
  exact knuthEquiv_comm_of_knuthEquiv hread

end CentralizerCount

/-! ### Row multiplicities, dominance order, and decreasing consecutive runs -/

section RowMultiplicityAndRuns

/-- The **row-multiplicity weak composition** of a letter `a : ℕ+` in a row-list tableau
`T : List (List ℕ+)`, mapping each `0`-indexed row `i` to the multiplicity of `a` in row `i`. -/
@[expose] def rowMultiplicity (a : ℕ+) (T : List (List ℕ+)) (i : ℕ) : ℕ := (T.getD i []).count a

/-- Unfolds `rowMultiplicity`. -/
theorem rowMultiplicity_def (a : ℕ+) (T : List (List ℕ+)) (i : ℕ) :
    rowMultiplicity a T i = (T.getD i []).count a := rfl

@[simp]
theorem rowMultiplicity_nil (a : ℕ+) (i : ℕ) : rowMultiplicity a [] i = 0 := by
  simp [rowMultiplicity]

/-- **Dominance order** on weak compositions `α, β : ℕ → ℕ`: every initial partial sum of `α` is
bounded above by the corresponding partial sum of `β`. -/
@[expose] def WeakCompDominates (α β : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, α i ≤ ∑ i ∈ Finset.range k, β i

/-- Unfolds `WeakCompDominates`. -/
theorem weakCompDominates_def (α β : ℕ → ℕ) :
    WeakCompDominates α β ↔ ∀ k, ∑ i ∈ Finset.range k, α i ≤ ∑ i ∈ Finset.range k, β i := Iff.rfl

@[simp, grind =]
theorem weakCompDominates_iff (α β : ℕ → ℕ) :
    WeakCompDominates α β ↔ ∀ k, ∑ i ∈ Finset.range k, α i ≤ ∑ i ∈ Finset.range k, β i := Iff.rfl

/-- Dominance order on weak compositions is reflexive. -/
@[refl]
theorem weakCompDominates_refl (α : ℕ → ℕ) : WeakCompDominates α α := fun _ ↦ le_rfl

/-- Dominance order on weak compositions is transitive. -/
@[trans]
theorem weakCompDominates_trans {α β γ : ℕ → ℕ} (h₁ : WeakCompDominates α β)
    (h₂ : WeakCompDominates β γ) : WeakCompDominates α γ := fun k ↦ (h₁ k).trans (h₂ k)

/-- Transitivity instance for `WeakCompDominates` supporting `calc` chains. -/
instance instTransWeakCompDominates :
    Trans WeakCompDominates WeakCompDominates WeakCompDominates :=
  ⟨fun h₁ h₂ ↦ weakCompDominates_trans h₁ h₂⟩

/-- Dominance order on weak compositions is antisymmetric. -/
theorem weakCompDominates_antisymm {α β : ℕ → ℕ} (h₁ : WeakCompDominates α β)
    (h₂ : WeakCompDominates β α) : α = β := funext fun i ↦ by
  have hsucc := le_antisymm (h₁ (i + 1)) (h₂ (i + 1))
  have hcur := le_antisymm (h₁ i) (h₂ i)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hcur] at hsucc; omega

/-- The consecutive decreasing sequence `m, m - 1, …, m - k + 1` of length `k` over `ℕ+` (clamped
below at `1` when `k > (m : ℕ)`). -/
@[expose] def descSeq (m : ℕ+) (k : ℕ) : List ℕ+ :=
  (List.range k).map fun j ↦ Nat.toPNat' ((m : ℕ) - j)

/-- Unfolds `descSeq`. -/
theorem descSeq_def (m : ℕ+) (k : ℕ) :
    descSeq m k = (List.range k).map fun j ↦ Nat.toPNat' ((m : ℕ) - j) := rfl

@[simp, grind =]
theorem length_descSeq (m : ℕ+) (k : ℕ) : (descSeq m k).length = k := by simp [descSeq]

@[simp]
theorem descSeq_zero (m : ℕ+) : descSeq m 0 = [] := rfl

@[simp]
theorem descSeq_one (m : ℕ+) : descSeq m 1 = [m] := by simp [descSeq, PNat.coe_toPNat']

/-- For `k ≤ (m : ℕ)` and `j < k`, the `j`-th entry of `descSeq m k` is `m - j`. -/
theorem getElem_descSeq (m : ℕ+) {k j : ℕ} (hk : k ≤ (m : ℕ)) (hj : j < (descSeq m k).length) :
    (descSeq m k)[j] = Nat.toPNat ((m : ℕ) - j) (by rw [length_descSeq] at hj; omega) := by
  have hj' : j < k := by simpa using hj
  refine PNat.eq ?_; simp only [descSeq, List.getElem_map, List.getElem_range]
  exact PNat.toPNat'_coe (by omega)

/-- Recursive step of `descSeq`: for `k + 1 ≤ (m : ℕ)`, `descSeq m (k + 1)` appends
`m - k` to `descSeq m k`. -/
theorem descSeq_succ (m : ℕ+) {k : ℕ} (hk : k + 1 ≤ (m : ℕ)) :
    descSeq m (k + 1) = descSeq m k ++ [Nat.toPNat ((m : ℕ) - k) (by omega)] := by
  rw [descSeq_def, descSeq_def, List.range_succ, List.map_append, List.map_singleton]
  congr 2; exact PNat.eq (PNat.toPNat'_coe (by omega))

/-- In any semistandard row-list tableau `T : List (List ℕ+)` over positive integers, every entry
in `0`-indexed row `i` is at least `i + 1`. -/
theorem row_succ_le_of_mem_getD {T : List (List ℕ+)} (hT : T.IsTableauRows) {i : ℕ} {x : ℕ+}
    (hx : x ∈ T.getD i []) : i + 1 ≤ (x : ℕ) := by
  induction i generalizing x with
  | zero => exact x.pos
  | succ i ih =>
    have hi1 : i + 1 < T.length := by
      by_contra hge; rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hx; simp at hx
    have hi0 := Nat.lt_of_succ_lt hi1
    obtain ⟨j, hj1, rfl⟩ := List.getElem_of_mem (List.getD_eq_getElem T [] hi1 ▸ hx)
    have habove :=
      (List.pairwise_iff_getElem.mp hT.isChain.pairwise) i (i + 1) hi0 hi1 (Nat.lt_succ_self i)
    have hj0 := hj1.trans_le habove.length_le
    exact Nat.succ_le_of_lt
      ((ih (by rw [List.getD_eq_getElem _ _ hi0]; exact List.getElem_mem hj0)).trans_lt
        (habove.getElem_lt j hj0 hj1))

end RowMultiplicityAndRuns

/-! ### Necessary conditions for centralizers -/

section NecessaryConditions

private theorem rowMultiplicity_eq_linOrder_count (b : ℕ+) (T : List (List ℕ+)) (i : ℕ) :
    rowMultiplicity b T i =
      @List.count ℕ+ (@instBEqOfDecidableEq ℕ+ LinearOrder.toDecidableEq) b (T.getD i []) :=
  congrArg (fun d ↦ @List.count ℕ+ (@instBEqOfDecidableEq ℕ+ d) b (T.getD i []))
    (Subsingleton.elim _ _)

/-- **Row-multiplicity dominance under single-letter insertion**: for distinct `a ≠ b` in `ℕ+` and
any word `w : List ℕ+`, appending `a` weakly decreases `rowMultiplicity b` in dominance order,
whereas prepending `a` weakly increases it. -/
theorem rowMultiplicity_dominates_append_cons {a b : ℕ+} (hab : a ≠ b) (w : List ℕ+) :
    WeakCompDominates (rowMultiplicity b (insertionTableau (w ++ [a])))
        (rowMultiplicity b (insertionTableau w)) ∧
      WeakCompDominates (rowMultiplicity b (insertionTableau w))
        (rowMultiplicity b (insertionTableau (a :: w))) :=
  ⟨fun k ↦ by
    simp_rw [rowMultiplicity_eq_linOrder_count]
    exact sum_count_insertionTableau_append_singleton_le hab w k,
  fun k ↦ by
    simp_rw [rowMultiplicity_eq_linOrder_count]
    exact sum_count_insertionTableau_cons_ge a b w k⟩

/-- If `w ∈ centralizer u` and `b ∉ u`, then `rowMultiplicity b` agrees on
`insertionTableau (w ++ u)`, `insertionTableau (u ++ w)`, and `insertionTableau w`. -/
theorem rowMultiplicity_eq_of_mem_centralizer {u w : List ℕ+} (hw : w ∈ centralizer u)
    {b : ℕ+} (hb : b ∉ u) :
    rowMultiplicity b (insertionTableau (w ++ u)) = rowMultiplicity b (insertionTableau w) ∧
      rowMultiplicity b (insertionTableau (u ++ w)) = rowMultiplicity b (insertionTableau w) := by
  have htab := mem_centralizer_iff_insertionTableau_eq.mp hw
  have heq : rowMultiplicity b (insertionTableau (w ++ u)) =
      rowMultiplicity b (insertionTableau w) :=
    weakCompDominates_antisymm
      (fun k ↦ by simp_rw [rowMultiplicity_eq_linOrder_count]
                  exact sum_count_insertionTableau_append_right_le hb w k)
      (fun k ↦ by simp_rw [rowMultiplicity_eq_linOrder_count]
                  exact htab ▸ sum_count_insertionTableau_append_left_ge u w b k)
  exact ⟨heq, htab ▸ heq⟩

/-- If `w ∈ centralizer u`, `b ∉ u`, and `u = u₁ ++ u₂`, then after inserting the prefix `u₁` into
`insertionTableau w`, `rowMultiplicity b` is still unchanged. -/
theorem rowMultiplicity_prefix_eq_of_mem_centralizer {u u₁ u₂ w : List ℕ+}
    (hw : w ∈ centralizer u) (hu : u = u₁ ++ u₂) {b : ℕ+} (hb : b ∉ u) :
    rowMultiplicity b (insertionTableau (w ++ u₁)) = rowMultiplicity b (insertionTableau w) := by
  have hb₁ : b ∉ u₁ := fun h ↦ hb (hu ▸ List.mem_append_left u₂ h)
  have hb₂ : b ∉ u₂ := fun h ↦ hb (hu ▸ List.mem_append_right u₁ h)
  refine weakCompDominates_antisymm
    (fun k ↦ by simp_rw [rowMultiplicity_eq_linOrder_count]
                exact sum_count_insertionTableau_append_right_le hb₁ w k)
    (fun k ↦ by rw [← (rowMultiplicity_eq_of_mem_centralizer hw hb).1]
                simp_rw [rowMultiplicity_eq_linOrder_count]
                simpa only [List.append_assoc, ← hu] using
                  sum_count_insertionTableau_append_right_le hb₂ (w ++ u₁) k)

/-- **No-bumping condition**: if `w ∈ centralizer u`, `b ∉ u`, and `u = u₁ ++ [a] ++ u₂`, then `b`
is never bumped out of any row `i` during the row insertion of `a` into
`insertionTableau (w ++ u₁)`. -/
theorem rowInsertTrace_ne_of_mem_centralizer {u u₁ u₂ w : List ℕ+} {a b : ℕ+}
    (hw : w ∈ centralizer u) (hu : u = u₁ ++ [a] ++ u₂) (hb : b ∉ u) (i : ℕ) :
    rowInsertTrace a (insertionTableau (w ++ u₁)) (i + 1) ≠ some b := by
  intro htrace
  have hdrop := (sum_count_rowInsert_lt_of_rowInsertTrace_succ htrace).2
  have h1 := rowMultiplicity_prefix_eq_of_mem_centralizer hw
    (show u = u₁ ++ ([a] ++ u₂) by simpa [List.append_assoc] using hu) hb
  have h2 := rowMultiplicity_prefix_eq_of_mem_centralizer hw hu hb
  have hsum :
      ∑ r ∈ Finset.range (i + 1), rowMultiplicity b (rowInsert a (insertionTableau (w ++ u₁))) r =
        ∑ r ∈ Finset.range (i + 1), rowMultiplicity b (insertionTableau (w ++ u₁)) r :=
    Finset.sum_congr rfl fun r _ ↦ by
      have hr := congrFun (h2.trans h1.symm) r
      rwa [← List.append_assoc, insertionTableau_append_singleton] at hr
  simp_rw [rowMultiplicity_eq_linOrder_count] at hsum; omega

private theorem mem_rowBump_fst_self {α : Type*} [LinearOrder α] (x : α) (row : List α) :
    x ∈ (rowBump x row).1 := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : x < y
    · simp [rowBump_cons_of_lt row h]
    · simp [rowBump_cons_of_le row (not_lt.mp h), ih]

private theorem mem_getD_rowInsert_of_rowInsertTrace {α : Type*} [LinearOrder α]
    {x z : α} {T : List (List α)} {i : ℕ} (h : rowInsertTrace x T i = some z) :
    z ∈ (rowInsert x T).getD i [] := by
  induction T generalizing x i with
  | nil => cases i <;> simp_all
  | cons row rows ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj (rowInsertTrace_zero x (row :: rows) ▸ h)
      cases hb : (rowBump x row).2 <;>
        simp [rowInsert_cons_of_eq_none, rowInsert_cons_of_eq_some, hb, mem_rowBump_fst_self]
    | succ _ =>
      cases hb : (rowBump x row).2 with
      | none => simp [rowInsertTrace_succ_cons_of_eq_none rows hb] at h
      | some _ =>
        rw [rowInsertTrace_succ_cons_of_eq_some rows hb] at h
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_succ]; exact ih h

private theorem mem_getD_rowInsert_of_mem_of_trace_ne {α : Type*} [LinearOrder α]
    {x a : α} {T : List (List α)} {i : ℕ} (ha : a ∈ T.getD i [])
    (hne : rowInsertTrace x T (i + 1) ≠ some a) : a ∈ (rowInsert x T).getD i [] := by
  induction T generalizing x i with
  | nil => simp at ha
  | cons row rows ih =>
    cases i with
    | zero =>
      have ha1 : a ∈ (rowBump x row).1 := by
        rcases List.mem_append.mp ((rowBump_perm x row).mem_iff.mpr (List.mem_cons_of_mem x ha))
          with h1 | h2
        · exact h1
        · cases hb : (rowBump x row).2 with
          | none => simp [hb] at h2
          | some _ =>
            simp only [hb, Option.toList_some, List.mem_singleton] at h2; subst h2
            exact absurd (by rw [rowInsertTrace_succ_cons_of_eq_some rows hb, rowInsertTrace_zero])
              hne
      cases hb : (rowBump x row).2 <;>
        simp [rowInsert_cons_of_eq_none, rowInsert_cons_of_eq_some, hb, ha1]
    | succ _ =>
      cases hb : (rowBump x row).2 with
      | none => rwa [rowInsert_cons_of_eq_none rows hb, List.getD_cons_succ]
      | some _ =>
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_succ]
        exact ih ha (by rwa [rowInsertTrace_succ_cons_of_eq_some rows hb] at hne)

private theorem sublist_append_singleton_cases {α : Type*} {l₁ l₂ : List α} {z x : α}
    (h : List.Sublist (l₁ ++ [z]) (l₂ ++ [x])) :
    List.Sublist (l₁ ++ [z]) l₂ ∨ (z = x ∧ List.Sublist l₁ l₂) := by
  have hrev : List.Sublist (z :: l₁.reverse) (x :: l₂.reverse) := by
    simpa [List.reverse_append] using List.reverse_sublist.mpr h
  cases hrev with
  | cons _ h' => exact Or.inl (by simpa [List.reverse_append] using List.reverse_sublist.mpr h')
  | cons_cons _ h' => exact Or.inr ⟨rfl, List.reverse_sublist.mp h'⟩

private theorem rowInsertTrace_succ_toPNat'_of_mem {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {x : ℕ+} {i a : ℕ} (ha : 0 < a) (htr : rowInsertTrace x T i = some (Nat.toPNat' a))
    (hmem : Nat.toPNat' (a + 1) ∈ T.getD i []) :
    rowInsertTrace x T (i + 1) = some (Nat.toPNat' (a + 1)) := by
  refine rowInsertTrace_succ_eq_some_of_mem hT htr hmem ?_ fun c _ hc ↦ ?_
  · rw [← PNat.coe_lt_coe, PNat.toPNat'_coe ha, PNat.toPNat'_coe (Nat.succ_pos a)]
    exact Nat.lt_succ_self a
  · rw [← PNat.coe_lt_coe, PNat.toPNat'_coe ha] at hc
    rw [← PNat.coe_le_coe, PNat.toPNat'_coe (Nat.succ_pos a)]; exact Nat.succ_le_of_lt hc

private def TrackedChain (w v : List ℕ+) (m : ℕ+) {t : ℕ} (ht : 1 ≤ t) (r : Fin t → ℕ) : Prop :=
  (∀ (j : ℕ) (hj : j + 1 < t), r ⟨j + 1, hj⟩ < r ⟨j, by omega⟩) ∧
  (∀ j : Fin t, Nat.toPNat' ((m : ℕ) - j.1) ∈ (insertionTableau (w ++ v)).getD (r j) []) ∧
  (∀ i ≤ r ⟨0, by omega⟩,
    ∃ v₁ a v₂, v = v₁ ++ [a] ++ v₂ ∧ rowInsertTrace a (insertionTableau (w ++ v₁)) i = some m)

private theorem advance_tracked_chain {w v : List ℕ+} {m x : ℕ+} {s : ℕ}
    (hs1 : 1 ≤ s) (hsm : s ≤ (m : ℕ)) {r : Fin s → ℕ} (h : TrackedChain w v m hs1 r) :
    let T := insertionTableau (w ++ v)
    let r' : Fin s → ℕ := fun j ↦
      if rowInsertTrace x T (r j + 1) = some (Nat.toPNat' ((m : ℕ) - j.1)) then r j + 1 else r j
    (∀ j, r j ≤ r' j) ∧ TrackedChain w (v ++ [x]) m hs1 r' := by
  intro T r'; obtain ⟨hdec, hmem, htrace⟩ := h
  have hT := isTableauRows_insertionTableau (w ++ v)
  have hstep_tab : insertionTableau (w ++ (v ++ [x])) = rowInsert x T := by
    rw [← List.append_assoc, insertionTableau_append_singleton]
  have hle : ∀ j, r j ≤ r' j := fun j ↦ by dsimp only [r']; split_ifs <;> omega
  refine ⟨hle, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j < s := by omega
    have hlt_prev := hdec j hj
    by_cases hbump1 :
        rowInsertTrace x T (r ⟨j + 1, hj⟩ + 1) = some (Nat.toPNat' ((m : ℕ) - (j + 1)))
    · have hr'1 : r' ⟨j + 1, hj⟩ = r ⟨j + 1, hj⟩ + 1 := by simp only [r', hbump1, ↓reduceIte]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt_prev) with hstrict | heq
      · exact hr'1 ▸ hstrict.trans_le (hle ⟨j, hj0⟩)
      · have hsucc : (m : ℕ) - (j + 1) + 1 = (m : ℕ) - j := by omega
        have hbump0 : rowInsertTrace x T (r ⟨j, hj0⟩ + 1) = some (Nat.toPNat' ((m : ℕ) - j)) :=
          hsucc ▸ rowInsertTrace_succ_toPNat'_of_mem hT (by omega) (heq ▸ hbump1)
            (hsucc ▸ hmem ⟨j, hj0⟩)
        have hr'0 : r' ⟨j, hj0⟩ = r ⟨j, hj0⟩ + 1 := by simp only [r', hbump0, ↓reduceIte]
        omega
    · exact (show r' ⟨j + 1, hj⟩ = r ⟨j + 1, hj⟩ by simp only [r', hbump1, ↓reduceIte]) ▸
        hlt_prev.trans_le (hle ⟨j, hj0⟩)
  · intro j; rw [hstep_tab]
    by_cases hbump : rowInsertTrace x T (r j + 1) = some (Nat.toPNat' ((m : ℕ) - j.1))
    · rw [show r' j = r j + 1 by simp only [r', hbump, ↓reduceIte]]
      exact mem_getD_rowInsert_of_rowInsertTrace hbump
    · rw [show r' j = r j by simp only [r', hbump, ↓reduceIte]]
      exact mem_getD_rowInsert_of_mem_of_trace_ne (hmem j) hbump
  · intro i hi
    by_cases hi_old : i ≤ r ⟨0, by omega⟩
    · obtain ⟨v₁, a, v₂, hv_eq, htr⟩ := htrace i hi_old
      exact ⟨v₁, a, v₂ ++ [x], by simp [hv_eq, List.append_assoc], htr⟩
    · have hbump0 :
          rowInsertTrace x T (r ⟨0, by omega⟩ + 1) = some (Nat.toPNat' ((m : ℕ) - 0)) := by
        by_contra hnb
        have hr'0 : r' ⟨0, by omega⟩ = r ⟨0, by omega⟩ := by simp only [r', hnb, ↓reduceIte]
        omega
      have hr'0 : r' ⟨0, by omega⟩ = r ⟨0, by omega⟩ + 1 := by simp only [r', hbump0, ↓reduceIte]
      exact ⟨v, x, [], by simp,
        (show i = r ⟨0, by omega⟩ + 1 by omega) ▸
          hbump0.trans (congrArg some (by simp [PNat.coe_toPNat']))⟩

private theorem exists_tracked_chain_of_sublist_descSeq (w v : List ℕ+) (m : ℕ+) :
    ∀ {t : ℕ} (ht : 1 ≤ t) (_htm : t ≤ (m : ℕ)), List.Sublist (descSeq m t) v →
      ∃ r : Fin t → ℕ, TrackedChain w v m ht r := by
  induction v using List.reverseRecOn with
  | nil =>
    intro t ht _ hsub; have hlen := hsub.length_le; rw [length_descSeq, List.length_nil] at hlen
    omega
  | append_singleton v x ih =>
    intro t ht htm hsub
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [descSeq_succ m htm] at hsub
    rcases sublist_append_singleton_cases hsub with hprev | ⟨hx_eq, hsub_t'⟩
    · obtain ⟨r, hr⟩ := ih ht htm (descSeq_succ m htm ▸ hprev)
      exact ⟨_, (advance_tracked_chain ht htm hr (x := x)).2⟩
    · have hx_val : x = Nat.toPNat' ((m : ℕ) - t') :=
        hx_eq.symm.trans (PNat.eq (PNat.toPNat'_coe (n := (m : ℕ) - t') (by omega)).symm)
      rcases Nat.eq_zero_or_pos t' with rfl | ht'_pos
      · have hxm : x = m := by simpa [PNat.coe_toPNat'] using hx_val
        refine ⟨fun _ ↦ 0, fun _ hj ↦ by omega, fun j ↦ ?_, fun i hi ↦ ?_⟩
        · rw [show (m : ℕ) - j.1 = m by omega, PNat.coe_toPNat', ← hxm, ← List.append_assoc,
            insertionTableau_append_singleton]
          exact mem_getD_rowInsert_of_rowInsertTrace (rowInsertTrace_zero x _)
        · refine ⟨v, x, [], by simp, ?_⟩
          rw [show i = 0 by dsimp at hi; omega, rowInsertTrace_zero, hxm]
      · obtain ⟨r, hr⟩ := ih ht'_pos (by omega) hsub_t'
        have hadv := advance_tracked_chain ht'_pos (by omega) hr (x := x)
        let T := insertionTableau (w ++ v)
        let rAdv : Fin t' → ℕ := fun j ↦
          if rowInsertTrace x T (r j + 1) = some (Nat.toPNat' ((m : ℕ) - j.1))
          then r j + 1 else r j
        obtain ⟨hle_adv, hdec_adv, hmem_adv, htrace_adv⟩ := hadv
        have hlast_pos : 0 < rAdv ⟨t' - 1, by omega⟩ := by
          rcases Nat.eq_zero_or_pos (r ⟨t' - 1, by omega⟩) with hr0 | hrpos
          · have hsucc : (m : ℕ) - t' + 1 = (m : ℕ) - (t' - 1) := by omega
            have hbump_last : rowInsertTrace x T (r ⟨t' - 1, by omega⟩ + 1) =
                some (Nat.toPNat' ((m : ℕ) - (t' - 1))) := by
              rw [hr0, ← hsucc]
              exact rowInsertTrace_succ_toPNat'_of_mem (isTableauRows_insertionTableau (w ++ v))
                (by omega) (hx_val ▸ rowInsertTrace_zero x T)
                (hsucc ▸ hr0 ▸ hr.2.1 ⟨t' - 1, by omega⟩)
            have hval : rAdv ⟨t' - 1, by omega⟩ = r ⟨t' - 1, by omega⟩ + 1 := by
              simp only [rAdv, hbump_last, ↓reduceIte]
            omega
          · exact hrpos.trans_le (hle_adv ⟨t' - 1, by omega⟩)
        let r' : Fin (t' + 1) → ℕ := fun j ↦ if hj : j.1 < t' then rAdv ⟨j.1, hj⟩ else 0
        refine ⟨r', ?_, ?_, fun i hi ↦ ?_⟩
        · intro j hj
          by_cases hj' : j + 1 < t'
          · simpa [r', hj', Nat.lt_of_succ_lt hj'] using hdec_adv j hj'
          · have hjeq : j = t' - 1 := by omega
            simp only [r', hj', ↓reduceDIte, show j < t' by omega]; simpa [hjeq] using hlast_pos
        · intro j
          by_cases hj : j.1 < t'
          · simpa [r', hj] using hmem_adv ⟨j.1, hj⟩
          · rw [show r' j = 0 by simp [r', hj], show j.1 = t' by omega, ← hx_val,
              ← List.append_assoc, insertionTableau_append_singleton]
            exact mem_getD_rowInsert_of_rowInsertTrace (rowInsertTrace_zero x _)
        · rw [show r' ⟨0, by omega⟩ = rAdv ⟨0, ht'_pos⟩ by simp [r', ht'_pos]] at hi
          exact htrace_adv i hi

private theorem sub_le_of_strictAnti_fin {k : ℕ} {r : Fin k → ℕ}
    (hdec : ∀ (j : ℕ) (hj : j + 1 < k), r ⟨j + 1, hj⟩ < r ⟨j, by omega⟩) :
    ∀ (j : ℕ) (hj : j < k), j ≤ r ⟨k - 1 - j, by omega⟩ := by
  intro j; induction j with
  | zero => intro _; exact Nat.zero_le _
  | succ j ih =>
    intro hj; have hprev := ih (Nat.lt_of_succ_lt hj)
    have hstep' : r ⟨k - 1 - j, by omega⟩ < r ⟨k - 1 - (j + 1), by omega⟩ := by
      convert hdec (k - 1 - (j + 1)) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    omega

/-- **Row-maximum bound from a decreasing consecutive subsequence**: if `w ∈ centralizer u`, every
entry of `u` is at most `m`, and `u` contains the decreasing consecutive subsequence
`descSeq m k` (`m, m - 1, …, m - k + 1`, with `k ≤ (m : ℕ)`), then every entry in the first `k`
rows (`0 ≤ i < k`) of `insertionTableau w` is at most `m`. -/
theorem le_of_mem_row_of_sublist_descSeq {u w : List ℕ+} {m : ℕ+} {k : ℕ}
    (hk : k ≤ (m : ℕ)) (hw : w ∈ centralizer u) (hmax : ∀ x ∈ u, x ≤ m)
    (hsub : List.Sublist (descSeq m k) u) :
    ∀ i < k, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m := by
  intro i hi x hx
  obtain ⟨r, hdec, _, htrace⟩ := exists_tracked_chain_of_sublist_descSeq w u m (by omega) hk hsub
  have hr0 : k - 1 ≤ r ⟨0, by omega⟩ := by
    have h := sub_le_of_strictAnti_fin hdec (k - 1) (by omega)
    have h0 : r ⟨k - 1 - (k - 1), by omega⟩ = r ⟨0, by omega⟩ :=
      congrArg r (Fin.ext (by dsimp; omega))
    omega
  obtain ⟨u₁, a, u₂, hu, hm_trace⟩ := htrace i (by omega)
  by_contra hxm
  have hx_notMem : x ∉ u := fun hxu ↦ not_le.mpr (not_le.mp hxm) (hmax x hxu)
  have hmult := congrFun (rowMultiplicity_prefix_eq_of_mem_centralizer hw
    (show u = u₁ ++ ([a] ++ u₂) by simpa [List.append_assoc] using hu) hx_notMem) i
  have hx_in : x ∈ (insertionTableau (w ++ u₁)).getD i [] := by
    rw [← List.count_pos_iff] at hx ⊢; rw [rowMultiplicity_def, rowMultiplicity_def] at hmult; omega
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (show (rowBump m
    ((insertionTableau (w ++ u₁)).getD i [])).2 ≠ none by
    rw [ne_eq, rowBump_snd_eq_none_iff]; exact fun hall ↦ absurd (hall x hx_in) hxm)
  exact rowInsertTrace_ne_of_mem_centralizer hw hu
    (fun hbu ↦ not_le.mpr (lt_of_rowBump_snd_eq_some hb) (hmax b hbu)) i
    (by rw [rowInsertTrace_succ, hm_trace, Option.bind_some, hb])

/-- **First-row maximum bound**: if `w ∈ centralizer u` and `m` is a maximum element occurring in
`u`, then every entry in row `0` of `insertionTableau w` is at most `m`. -/
theorem le_of_mem_row_zero_of_mem_centralizer {u w : List ℕ+} {m : ℕ+} (hw : w ∈ centralizer u)
    (hmax : ∀ x ∈ u, x ≤ m) (hm : m ∈ u) : ∀ x ∈ (insertionTableau w).getD 0 [], x ≤ m :=
  le_of_mem_row_of_sublist_descSeq m.pos hw hmax
    (by simpa using List.singleton_sublist.mpr hm) 0 Nat.zero_lt_one

end NecessaryConditions

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private theorem descSeq_two_two : descSeq (2 : ℕ+) 2 = [2, 1] := by
  rw [descSeq_succ (2 : ℕ+) (k := 1) (by decide), descSeq_one]; rfl

/-- Positive witness: `[3, 2, 1]` lies in `centralizer [2, 1]`, with insertion tableau
`[[1], [2], [3]]` satisfying the first-two-row bound `≤ 2` and showing sharpness at row `2`. -/
theorem three_two_one_mem_centralizer_two_one :
    ([3, 2, 1] : List ℕ+) ∈ centralizer [2, 1] ∧
      (∀ i < 2, ∀ x ∈ (insertionTableau ([3, 2, 1] : List ℕ+)).getD i [], x ≤ (2 : ℕ+)) ∧
      (3 : ℕ+) ∈ (insertionTableau ([3, 2, 1] : List ℕ+)).getD 2 [] := by
  have h12 : (1 : ℕ+) < 2 := by decide
  have h23 : (2 : ℕ+) < 3 := by decide
  have hmem : ([3, 2, 1] : List ℕ+) ∈ centralizer [2, 1] :=
    knuthEquiv_trans (knuthEquiv_bac_bca [] [2, 1] h12 h23.le) <|
    knuthEquiv_trans (knuthEquiv_acb_cab [2, 3] [] le_rfl h12) <|
    knuthEquiv_trans (knuthEquiv_acb_cab [] [1, 1] le_rfl h23) <|
      knuthEquiv_symm (knuthEquiv_bac_bca [3] [1] h12 le_rfl)
  have htab : insertionTableau ([3, 2, 1] : List ℕ+) = [[1], [2], [3]] := by
    rw [show ([3, 2, 1] : List ℕ+) = ([3] ++ [2]) ++ [1] from rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (3 : ℕ+)) (by simp [h23]),
      rowBump_cons_of_lt [] h23, rowInsert_nil,
      rowInsert_cons_of_eq_some [[(3 : ℕ+)]] (y := (2 : ℕ+)) (by simp [h12]),
      rowBump_cons_of_lt [] h12, rowInsert_cons_of_eq_some [] (y := (3 : ℕ+)) (by simp [h23]),
      rowBump_cons_of_lt [] h23, rowInsert_nil]
  exact ⟨hmem, le_of_mem_row_of_sublist_descSeq (m := (2 : ℕ+)) (k := 2) (by decide) hmem
    (by decide) (by rw [descSeq_two_two]), by rw [htab]; simp⟩

/-- Negative witness: `[3, 1]` does not lie in `centralizer [2, 1]`, deduced from the row-maximum
necessary condition since row `1` of `insertionTableau [3, 1] = [[1], [3]]` contains `3 > 2`. -/
theorem three_one_notMem_centralizer_two_one : ([3, 1] : List ℕ+) ∉ centralizer [2, 1] := by
  intro hmem; have h13 : (1 : ℕ+) < 3 := by decide
  have htab : insertionTableau ([3, 1] : List ℕ+) = [[1], [3]] := by
    rw [show ([3, 1] : List ℕ+) = [3] ++ [1] from rfl, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := (3 : ℕ+)) (by simp [h13]),
      rowBump_cons_of_lt [] h13, rowInsert_nil]
  exact absurd (le_of_mem_row_of_sublist_descSeq (m := (2 : ℕ+)) (k := 2) (by decide) hmem
    (by decide) (by rw [descSeq_two_two]) 1 (by decide) (3 : ℕ+) (by rw [htab]; simp)) (by decide)

/-- Concrete enumeration witness: `centralizerCount 1 2 [1] = 1`, since `[1]` is the unique
length-`1` word over `{1, 2}` commuting with `[1]`. -/
theorem centralizerCount_one_two_singleton_one : centralizerCount 1 2 [(1 : ℕ+)] = 1 :=
  @Nat.card_unique _ ⟨⟨[(1 : ℕ+)], self_mem_centralizer [(1 : ℕ+)], rfl, by decide⟩⟩
    ⟨fun ⟨_, h₁, hl₁, _⟩ ⟨_, h₂, hl₂, _⟩ ↦ by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl₁
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl₂
      have ha : (a : ℕ) ≤ 1 :=
        le_of_mem_row_zero_of_mem_centralizer h₁ (by decide) List.mem_cons_self a (by simp)
      have hb : (b : ℕ) ≤ 1 :=
        le_of_mem_row_zero_of_mem_centralizer h₂ (by decide) List.mem_cons_self b (by simp)
      have := a.pos; have := b.pos
      exact Subtype.ext (congrArg (fun x ↦ [x]) (PNat.eq (by omega)))⟩

end Witnesses

end Papers.arxiv_2410_20460
