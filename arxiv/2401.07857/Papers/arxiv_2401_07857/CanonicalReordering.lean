module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.Swaps

/-!
# Canonical Reordering of Moves in $C^*_{\mathbb{Z},3}$-Realizing Sequences

Formalization of the Subsection 8.2 canonical move-order procedure from Borobia and Canogar
(`arXiv:2401.07857v1`):
1. Swapping two consecutive valid type 3 moves (`StateMove.isValid_swap_type3_type3`).
2. Crossing characterization `IsCrossTupleType3ForJoin` and swapping a valid type 1 move with a
   subsequent valid type 3 move acting within a single pre-join tuple
   (`StateMove.isValid_swap_type1_type3_of_not_cross`,
   `StateMove.isValid_swap_type1_type3_of_sameTuple`, and `exampleSwapType1Type3CrossFail`).
3. Canonical `{T_1, T_3}` stage predicate `ValidCanonicalJoinType3Seq` and the canonical move
   order theorems `IsCStarZ3Realizable.exists_canonical_seq` and
   `IsCStarZ3RealizableList.exists_canonical_seq`: every $C^*_{\mathbb{Z},3}$-realizable state
   can be reached by grouped `type2` moves `(a_0, ..., a_{n-1})` at the beginning, followed by
   stages `(type1 d :: t3s)` where every move in `t3s` is a cross-tuple `type3` move linking the
   two tuples joined by `type1 d`.

## Main declarations

* `Papers.arxiv_2401_07857.StateMove.isValid_swap_type3_type3`
* `Papers.arxiv_2401_07857.IsCrossTupleType3ForJoin`,
  `Papers.arxiv_2401_07857.sameTuple_apply_type1_iff_sameTuple_or_cross`,
  `Papers.arxiv_2401_07857.StateMove.isValid_swap_type1_type3_of_not_cross`,
  `Papers.arxiv_2401_07857.StateMove.isValid_swap_type1_type3_of_sameTuple`,
  `Papers.arxiv_2401_07857.exampleSwapType1Type3CrossFail`
* `Papers.arxiv_2401_07857.ValidCanonicalJoinType3Seq`,
  `Papers.arxiv_2401_07857.ValidCanonicalJoinType3Seq.validMoveSeq1To3`,
  `Papers.arxiv_2401_07857.exists_pre_type3_canonicalJoinType3Seq`,
  `Papers.arxiv_2401_07857.not_isValid_type3_of_sizes_le_one`,
  `Papers.arxiv_2401_07857.ValidCanonicalJoinType3Seq.exists_of_sizes_le_one`,
  `Papers.arxiv_2401_07857.IsCStarZ3Realizable.exists_canonical_seq`,
  `Papers.arxiv_2401_07857.IsCStarZ3RealizableList.exists_canonical_seq`

## Source correspondence

* Subsection 8.2:
  `StateMove.isValid_swap_type3_type3`, `IsCrossTupleType3ForJoin`,
  `StateMove.isValid_swap_type1_type3_of_not_cross`, `ValidCanonicalJoinType3Seq`,
  `IsCStarZ3Realizable.exists_canonical_seq`, `IsCStarZ3RealizableList.exists_canonical_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Swapping Two Consecutive Valid Type 3 Moves -/

namespace StateMove

private theorem isDominantPos_apply_type3_self {a b : ℕ} {Φ : IntTupleState}
    (hab : (type3 a b).IsValid Φ) : ((type3 a b).apply Φ).IsDominantPos a := by
  rcases hab with ⟨hne, hst, ha_dom, hb0⟩
  rw [IntTupleState.isDominantPos_iff]
  refine ⟨by simpa using hst.left_lt, fun x hx ↦ ?_⟩
  have hx0 : Φ.SameTuple a x := (sameTuple_apply_of_not_isType1 (by simp) Φ a x).mp hx
  rw [entry_apply_type3 hst.left_lt hst.right_lt hne,
    entry_apply_type3 hst.left_lt hst.right_lt hne]
  simp only [↓reduceIte]
  have ha_nn := ha_dom.nonneg
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte]; rw [abs_of_nonneg (by omega)]
  · by_cases hxb : x = b
    · subst hxb; simp only [hxa, ↓reduceIte]
      have := ha_dom.abs_le hst
      rw [abs_of_nonpos hb0] at this; rw [abs_of_neg (by omega)]; omega
    · simp only [hxa, hxb, ↓reduceIte]; have := ha_dom.abs_le hx0; omega

/-- **Subsection 8.2:** Any two consecutive valid `type3` moves can be swapped while keeping both
moves valid and preserving the final state. -/
theorem isValid_swap_type3_type3 {a b i j : ℕ} {Φ₁ : IntTupleState}
    (hab : (type3 a b).IsValid Φ₁) (hij : (type3 i j).IsValid ((type3 a b).apply Φ₁)) :
    (type3 i j).IsValid Φ₁ ∧ (type3 a b).IsValid ((type3 i j).apply Φ₁) ∧
      (type3 a b).apply ((type3 i j).apply Φ₁) = (type3 i j).apply ((type3 a b).apply Φ₁) := by
  have hcomm := apply_comm_of_not_both_isType1 hab.isAdmissible hij.isAdmissible (by simp)
  rcases isValid_type3_iff.mp hab with ⟨hne_ab, hst_ab, ha_dom, hb0⟩
  rcases isValid_type3_iff.mp hij with ⟨hne_ij, hst_ij', hi_dom', hj0'⟩
  have hst_ij : Φ₁.SameTuple i j := (sameTuple_apply_of_not_isType1 (by simp) Φ₁ i j).mp hst_ij'
  have hi_dom : Φ₁.IsDominantPos i :=
    isDominantPos_of_isValid hab hi_dom'
  by_cases hst_ai : Φ₁.SameTuple a i
  · have hia : i = a := by
      by_contra hne_ia
      have h1 := hi_dom'.abs_le ((sameTuple_apply_of_not_isType1 (by simp) Φ₁ i a).mpr hst_ai.symm)
      rw [entry_apply_type3 hst_ab.left_lt hst_ab.right_lt hne_ab,
        entry_apply_type3 hst_ab.left_lt hst_ab.right_lt hne_ab] at h1
      simp only [↓reduceIte, hne_ia] at h1
      have ha_nn := ha_dom.nonneg
      have hle_a : Φ₁.entry a + 1 ≤ |Φ₁.entry a + 1| := le_abs_self _
      have hle_i := ha_dom.le hst_ai
      by_cases hib : i = b <;> simp only [hib, ↓reduceIte] at h1 <;> omega
    rcases hia with rfl
    by_cases hjb : j = b
    · rcases hjb with rfl; exact ⟨hab, hij, hcomm⟩
    · have hj0 : Φ₁.entry j ≤ 0 := by
        rw [entry_apply_type3 hst_ab.left_lt hst_ab.right_lt hne_ab] at hj0'
        simpa [hne_ij.symm, hjb] using hj0'
      have h3ij : (type3 i j).IsValid Φ₁ :=
        isValid_type3_iff.mpr ⟨hne_ij, hst_ij, ha_dom, hj0⟩
      have hb0' : ((type3 i j).apply Φ₁).entry b ≤ 0 := by
        rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hne_ij]
        simp [hne_ab.symm, Ne.symm hjb, hb0]
      refine ⟨h3ij, isValid_type3_iff.mpr ⟨hne_ab,
        (sameTuple_apply_of_not_isType1 (by simp) Φ₁ i b).mpr hst_ab,
        isDominantPos_apply_type3_self h3ij, hb0'⟩, hcomm⟩
  · have hai : a ≠ i := fun h ↦ hst_ai (h ▸ IntTupleState.sameTuple_self_iff.mpr hst_ab.left_lt)
    have hbi : b ≠ i := fun h ↦ hst_ai (hst_ab.trans (h ▸ IntTupleState.sameTuple_self_iff.mpr
      hst_ab.right_lt))
    have haj : a ≠ j := fun h ↦ hst_ai (h ▸ hst_ij.symm)
    have hbj : b ≠ j := fun h ↦ hst_ai (hst_ab.trans (h ▸ hst_ij.symm))
    have hj0 : Φ₁.entry j ≤ 0 := by
      rw [entry_apply_type3 hst_ab.left_lt hst_ab.right_lt hne_ab] at hj0'
      simpa [haj.symm, hbj.symm] using hj0'
    have h3ij : (type3 i j).IsValid Φ₁ := ⟨hne_ij, hst_ij, hi_dom, hj0⟩
    have hb0' : ((type3 i j).apply Φ₁).entry b ≤ 0 := by
      rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hne_ij]
      simp [hbi, hbj, hb0]
    have ha_dom' : ((type3 i j).apply Φ₁).IsDominantPos a := by
      rw [IntTupleState.isDominantPos_iff]
      refine ⟨by simpa using hst_ab.left_lt, fun x hx ↦ ?_⟩
      have hx0 : Φ₁.SameTuple a x := (sameTuple_apply_of_not_isType1 (by simp) Φ₁ a x).mp hx
      have hxi : x ≠ i := fun h ↦ hst_ai (h ▸ hx0)
      have hxj : x ≠ j := fun h ↦ hst_ai (hx0.trans (h ▸ hst_ij.symm))
      rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hne_ij,
        entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hne_ij]
      simpa [hai, haj, hxi, hxj] using ha_dom.abs_le hx0
    exact ⟨h3ij, ⟨hne_ab, (sameTuple_apply_of_not_isType1 (by simp) Φ₁ a b).mpr hst_ab,
      ha_dom', hb0'⟩, hcomm⟩

end StateMove

/-! ### 2. Crossing Type 3 Moves and Swapping Valid Type 1 with Valid Type 3 -/

/-- Predicate asserting that `m` is a `type3 i j` move whose two positions `i, j` lie in bounds
and belong to the two consecutive component tuples `d` and `d + 1` of `Φ` merged by `type1 d`. -/
@[expose] def IsCrossTupleType3ForJoin (Φ : IntTupleState) (d : ℕ) : StateMove → Prop
  | StateMove.type3 i j => i < Φ.totalLen ∧ j < Φ.totalLen ∧
    ((Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨ (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d))
  | _ => False

theorem isCrossTupleType3ForJoin_def (Φ : IntTupleState) (d : ℕ) (m : StateMove) :
    IsCrossTupleType3ForJoin Φ d m ↔
      match m with
      | StateMove.type3 i j => i < Φ.totalLen ∧ j < Φ.totalLen ∧
        ((Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨ (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d))
      | _ => False := by rfl

@[simp, grind =] theorem isCrossTupleType3ForJoin_type3_iff (Φ : IntTupleState) (d i j : ℕ) :
    IsCrossTupleType3ForJoin Φ d (StateMove.type3 i j) ↔
      i < Φ.totalLen ∧ j < Φ.totalLen ∧
        ((Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨
          (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d)) := by rfl

theorem isCrossTupleType3ForJoin_iff (Φ : IntTupleState) (d : ℕ) (m : StateMove) :
    IsCrossTupleType3ForJoin Φ d m ↔
      ∃ i j, m = StateMove.type3 i j ∧ i < Φ.totalLen ∧ j < Φ.totalLen ∧
        ((Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨
          (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d)) := by
  cases m with
  | type3 i j => simp
  | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ =>
    simp [IsCrossTupleType3ForJoin]

/-- Decidability of `IsCrossTupleType3ForJoin`. -/
instance instDecidableIsCrossTupleType3ForJoin (Φ : IntTupleState) (d : ℕ) :
    (m : StateMove) → Decidable (IsCrossTupleType3ForJoin Φ d m)
  | StateMove.type3 i j => decidable_of_iff
      (i < Φ.totalLen ∧ j < Φ.totalLen ∧
        ((Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨
          (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d)))
      (isCrossTupleType3ForJoin_type3_iff Φ d i j).symm
  | StateMove.type1 _ | StateMove.type2 _ | StateMove.type4 _ _ |
    StateMove.type5 _ _ | StateMove.type6 _ _ => isFalse id

theorem IsCrossTupleType3ForJoin.isType3 {Φ : IntTupleState} {d : ℕ} {m : StateMove}
    (h : IsCrossTupleType3ForJoin Φ d m) : m.isType3 := by
  cases m with
  | type3 _ _ => trivial
  | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd h id

theorem isCrossTupleType3ForJoin_of_sizes_eq {Φ₁ Φ₂ : IntTupleState}
    (hs : Φ₁.sizes = Φ₂.sizes) (d : ℕ) (m : StateMove) :
    IsCrossTupleType3ForJoin Φ₁ d m ↔ IsCrossTupleType3ForJoin Φ₂ d m := by
  have htot : Φ₁.totalLen = Φ₂.totalLen := by
    rw [← IntTupleState.sizes_sum, ← IntTupleState.sizes_sum, hs]
  cases m with
  | type3 i j =>
    simp only [isCrossTupleType3ForJoin_type3_iff, htot,
      IntTupleState.tupleIdx_eq_of_sizes_eq hs]
  | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => simp [IsCrossTupleType3ForJoin]

/-- Two positions lie in the same tuple after `type1 d` iff they already lay in the same tuple or
`type3 i j` crosses between the two tuples joined by `type1 d`. -/
theorem sameTuple_apply_type1_iff_sameTuple_or_cross {d i j : ℕ} {Φ₁ : IntTupleState}
    (hd : (StateMove.type1 d).IsValid Φ₁) :
    ((StateMove.type1 d).apply Φ₁).SameTuple i j ↔
      Φ₁.SameTuple i j ∨ IsCrossTupleType3ForJoin Φ₁ d (StateMove.type3 i j) := by
  rw [StateMove.sameTuple_apply_type1_iff hd.isAdmissible, isCrossTupleType3ForJoin_type3_iff]
  refine ⟨fun ⟨hi, hj, h⟩ ↦ ?_, ?_⟩
  · rcases h with hst | hc
    · exact Or.inl hst
    · exact Or.inr ⟨hi, hj, hc⟩
  · rintro (hst | ⟨hi, hj, hc⟩)
    · exact ⟨hst.left_lt, hst.right_lt, Or.inl hst⟩
    · exact ⟨hi, hj, Or.inr hc⟩

namespace StateMove

/-- **Subsection 8.2 (`type1`/`type3` swap, non-crossing form):** If `type1 d` is valid on `Φ₁`,
`type3 i j` is valid on `(type1 d).apply Φ₁`, and `type3 i j` does not cross between the two tuples
joined by `type1 d`, then swapping keeps both moves valid and yields the same state. -/
theorem isValid_swap_type1_type3_of_not_cross {d i j : ℕ} {Φ₁ : IntTupleState}
    (h1 : (type1 d).IsValid Φ₁) (h3 : (type3 i j).IsValid ((type1 d).apply Φ₁))
    (hnot : ¬ IsCrossTupleType3ForJoin Φ₁ d (type3 i j)) :
    (type3 i j).IsValid Φ₁ ∧ (type1 d).IsValid ((type3 i j).apply Φ₁) ∧
      (type1 d).apply ((type3 i j).apply Φ₁) = (type3 i j).apply ((type1 d).apply Φ₁) := by
  have hcomm := apply_comm_of_not_both_isType1 h1.isAdmissible h3.isAdmissible (by simp)
  rcases h3 with ⟨hij, hst', hi_dom', hj0'⟩
  have hst : Φ₁.SameTuple i j :=
    ((sameTuple_apply_type1_iff_sameTuple_or_cross h1).mp hst').resolve_right hnot
  have hi_dom : Φ₁.IsDominantPos i := isDominantPos_of_isValid h1 hi_dom'
  have hj0 : Φ₁.entry j ≤ 0 := by simpa using hj0'
  refine ⟨⟨hij, hst, hi_dom, hj0⟩, ?_, hcomm⟩
  rw [isValid_type1_iff, numTuples_apply_of_not_isType1 (by simp)]; exact h1

/-- **Subsection 8.2 (`type1`/`type3` swap, same-tuple form):** If `type1 d` is valid on `Φ₁`,
`type3 i j` is valid on `(type1 d).apply Φ₁`, and `Φ₁.SameTuple i j`, then swapping keeps both
moves valid and yields the same state. -/
theorem isValid_swap_type1_type3_of_sameTuple {d i j : ℕ} {Φ₁ : IntTupleState}
    (h1 : (type1 d).IsValid Φ₁) (h3 : (type3 i j).IsValid ((type1 d).apply Φ₁))
    (hst : Φ₁.SameTuple i j) :
    (type3 i j).IsValid Φ₁ ∧ (type1 d).IsValid ((type3 i j).apply Φ₁) ∧
      (type1 d).apply ((type3 i j).apply Φ₁) = (type3 i j).apply ((type1 d).apply Φ₁) := by
  refine isValid_swap_type1_type3_of_not_cross h1 h3 fun hcross ↦ ?_
  rw [isCrossTupleType3ForJoin_type3_iff] at hcross
  have heq := hst.tupleIdx_eq
  rcases hcross.2.2 with ⟨hdi, hdj⟩ | ⟨hdi, hdj⟩ <;> omega

end StateMove

/-- Sharpness benchmark for the crossing condition in `isValid_swap_type1_type3_of_not_cross`:
on `((0), (0))`, `type1 0` followed by `type3 0 1` is valid (`IsCrossTupleType3ForJoin` holds),
whereas `type3 0 1` is invalid before `type1 0`. -/
theorem exampleSwapType1Type3CrossFail :
    let Φ : IntTupleState := ⟨[[0], [0]]⟩
    (StateMove.type1 0).IsValid Φ ∧
    (StateMove.type3 0 1).IsValid ((StateMove.type1 0).apply Φ) ∧
    IsCrossTupleType3ForJoin Φ 0 (StateMove.type3 0 1) ∧
    (StateMove.type3 0 1).IsInvalid Φ := by decide

/-! ### 3. Canonical `{T_1, T_3}` Reordering and Canonical Move Order Theorems -/

/-- Canonical stage-ordered sequence of moves of types 1 and 3 from `Φ` to `Ψ`: a sequence of
stages `(type1 d :: t3s)` in which every move in `t3s` is a valid cross-tuple `type3` move
linking the two tuples joined by `type1 d` at that stage. -/
inductive ValidCanonicalJoinType3Seq : IntTupleState → List StateMove → IntTupleState → Prop where
  | nil (Φ : IntTupleState) : ValidCanonicalJoinType3Seq Φ [] Φ
  | stage {Φ Ψ : IntTupleState} (d : ℕ) (t3s rest : List StateMove)
      (hd : (StateMove.type1 d).IsValid Φ)
      (ht3_cross : ∀ m ∈ t3s, IsCrossTupleType3ForJoin Φ d m)
      (ht3_val : ValidMoveSeq1To3 ((StateMove.type1 d).apply Φ) t3s
        (applyMoves t3s ((StateMove.type1 d).apply Φ)))
      (hrest : ValidCanonicalJoinType3Seq (applyMoves t3s ((StateMove.type1 d).apply Φ)) rest Ψ) :
      ValidCanonicalJoinType3Seq Φ ((StateMove.type1 d :: t3s) ++ rest) Ψ

/-- Every canonical stage-ordered `{T_1, T_3}` sequence is a valid move sequence of types 1–3. -/
theorem ValidCanonicalJoinType3Seq.validMoveSeq1To3 {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidCanonicalJoinType3Seq Φ ms Ψ) : ValidMoveSeq1To3 Φ ms Ψ := by
  induction h with
  | nil Φ => simp
  | @stage Φ Ψ d t3s rest hd _ ht3_val _ ih =>
    rw [List.cons_append, validMoveSeq1To3_cons, validMoveSeq1To3_append, ht3_val.applyMoves_eq]
    exact ⟨trivial, hd, ht3_val, ih⟩

/-- Every move in a canonical stage-ordered `{T_1, T_3}` sequence is of type 1 or type 3. -/
theorem ValidCanonicalJoinType3Seq.mem_isType1_or_isType3 {Φ Ψ : IntTupleState}
    {ms : List StateMove} (h : ValidCanonicalJoinType3Seq Φ ms Ψ) :
    ∀ m ∈ ms, m.isType1 ∨ m.isType3 := by
  induction h with
  | nil Φ => simp
  | @stage Φ Ψ d t3s rest _ ht3_cross _ _ ih =>
    intro m hm
    rw [List.cons_append, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hm | hm
    · exact Or.inl trivial
    · exact Or.inr (ht3_cross m hm).isType3
    · exact ih m hm

theorem ValidCanonicalJoinType3Seq.applyMoves_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidCanonicalJoinType3Seq Φ ms Ψ) : applyMoves ms Φ = Ψ :=
  h.validMoveSeq1To3.applyMoves_eq

private theorem push_type3_past_list {a b : ℕ} :
    ∀ {l : List StateMove} {Ξ Ξ₁ : IntTupleState},
      (∀ m ∈ l, m.isType3) → (StateMove.type3 a b).IsValid Ξ →
      ValidMoveSeq1To3 ((StateMove.type3 a b).apply Ξ) l Ξ₁ →
      ∃ Ξ', ValidMoveSeq1To3 Ξ l Ξ' ∧ (StateMove.type3 a b).IsValid Ξ' ∧
        (StateMove.type3 a b).apply Ξ' = Ξ₁
  | [], Ξ, Ξ₁, _, h3, hval => by
    rw [validMoveSeq1To3_nil] at hval; exact ⟨Ξ, by simp, h3, hval⟩
  | M :: l, Ξ, Ξ₁, hl, h3, hval => by
    have hM3 : M.isType3 := hl M List.mem_cons_self
    cases M with
    | type3 i j =>
      rw [validMoveSeq1To3_cons] at hval; rcases hval with ⟨_, hMV, htail⟩
      obtain ⟨hMV0, h3', hcomm⟩ := StateMove.isValid_swap_type3_type3 h3 hMV
      obtain ⟨Ξ', hl0, h3_end, heq_end⟩ := push_type3_past_list
        (fun m hm ↦ hl m (List.mem_cons_of_mem _ hm)) h3' (hcomm ▸ htail)
      exact ⟨Ξ', by rw [validMoveSeq1To3_cons]; exact ⟨trivial, hMV0, hl0⟩, h3_end, heq_end⟩
    | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM3 id

private theorem partition_type3_seq (Φ : IntTupleState) (d : ℕ) :
    ∀ {Ξ Θ : IntTupleState} {t3s : List StateMove},
      (∀ m ∈ t3s, m.isType3) → ValidMoveSeq1To3 Ξ t3s Θ →
      ∃ l₁ l₂ : List StateMove,
        ValidMoveSeq1To3 Ξ (l₁ ++ l₂) Θ ∧
        (∀ m ∈ l₁, m.isType3 ∧ ¬ IsCrossTupleType3ForJoin Φ d m) ∧
        (∀ m ∈ l₂, IsCrossTupleType3ForJoin Φ d m)
  | Ξ, Θ, [], _, hval => ⟨[], [], hval, by simp, by simp⟩
  | Ξ, Θ, M :: t3s, ht3, hval => by
    have hM3 : M.isType3 := ht3 M List.mem_cons_self
    cases M with
    | type3 a b =>
      rw [validMoveSeq1To3_cons] at hval; rcases hval with ⟨_, hMV, htail⟩
      obtain ⟨l₁, l₂, hpart, hl₁, hl₂⟩ := partition_type3_seq Φ d
        (fun m hm ↦ ht3 m (List.mem_cons_of_mem _ hm)) htail
      by_cases hcross : IsCrossTupleType3ForJoin Φ d (StateMove.type3 a b)
      · rw [validMoveSeq1To3_append] at hpart
        obtain ⟨Ξ', hl₁_val, h3_mid, hcomm⟩ := push_type3_past_list
          (fun m hm ↦ (hl₁ m hm).1) hMV hpart.1
        refine ⟨l₁, StateMove.type3 a b :: l₂, ?_, hl₁, ?_⟩
        · rw [validMoveSeq1To3_append, hl₁_val.applyMoves_eq, validMoveSeq1To3_cons]
          exact ⟨hl₁_val, trivial, h3_mid, hcomm.symm ▸ hpart.2⟩
        · intro m hm; rcases List.mem_cons.mp hm with rfl | hm
          · exact hcross
          · exact hl₂ m hm
      · refine ⟨StateMove.type3 a b :: l₁, l₂, ?_, ?_, hl₂⟩
        · rw [List.cons_append, validMoveSeq1To3_cons]; exact ⟨trivial, hMV, hpart⟩
        · intro m hm; rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨trivial, hcross⟩
          · exact hl₁ m hm
    | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM3 id

private theorem swap_internal_type3_left_of_type1 :
    ∀ {l : List StateMove} {Φ Ξ : IntTupleState} {d : ℕ},
      (StateMove.type1 d).IsValid Φ →
      (∀ m ∈ l, m.isType3 ∧ ¬ IsCrossTupleType3ForJoin Φ d m) →
      ValidMoveSeq1To3 ((StateMove.type1 d).apply Φ) l Ξ →
      ∃ Φ' : IntTupleState,
        Φ'.sizes = Φ.sizes ∧ ValidMoveSeq1To3 Φ l Φ' ∧
        (StateMove.type1 d).IsValid Φ' ∧ (StateMove.type1 d).apply Φ' = Ξ
  | [], Φ, Ξ, d, hd, _, hval => by
    rw [validMoveSeq1To3_nil] at hval; subst hval; exact ⟨Φ, rfl, by simp, hd, rfl⟩
  | M :: l, Φ, Ξ, d, hd, hl, hval => by
    obtain ⟨hM3, hnot⟩ := hl M List.mem_cons_self
    cases M with
    | type3 i j =>
      rw [validMoveSeq1To3_cons] at hval; rcases hval with ⟨_, h3, htail⟩
      obtain ⟨h3_Φ, hd', hcomm⟩ := StateMove.isValid_swap_type1_type3_of_not_cross hd h3 hnot
      have hsz1 : ((StateMove.type3 i j).apply Φ).sizes = Φ.sizes :=
        StateMove.sizes_apply_of_not_isType1 (by simp) Φ
      have hl' : ∀ m ∈ l,
          m.isType3 ∧ ¬ IsCrossTupleType3ForJoin ((StateMove.type3 i j).apply Φ) d m :=
        fun m hm ↦ ⟨(hl m (List.mem_cons_of_mem _ hm)).1, fun hcr ↦
          (hl m (List.mem_cons_of_mem _ hm)).2
            ((isCrossTupleType3ForJoin_of_sizes_eq hsz1 d m).mp hcr)⟩
      obtain ⟨Φ', hsz', hl_val, hd_end, heq_end⟩ :=
        swap_internal_type3_left_of_type1 hd' hl' (hcomm ▸ htail)
      exact ⟨Φ', hsz'.trans hsz1, by rw [validMoveSeq1To3_cons]; exact ⟨trivial, h3_Φ, hl_val⟩,
        hd_end, heq_end⟩
    | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM3 id

/-- **Subsection 8.2 (general `{T_1, T_3}` reordering):** Every valid move sequence of types 1 and
3 decomposes into a valid prefix of `type3` moves followed by a canonical stage-ordered
`ValidCanonicalJoinType3Seq`. -/
theorem exists_pre_type3_canonicalJoinType3Seq :
    ∀ {ms : List StateMove} {Φ Ψ : IntTupleState},
      ValidMoveSeq1To3 Φ ms Ψ → (∀ m ∈ ms, m.isType1 ∨ m.isType3) →
      ∃ pre_t3s canon_rest : List StateMove,
        (∀ m ∈ pre_t3s, m.isType3) ∧
        ValidMoveSeq1To3 Φ pre_t3s (applyMoves pre_t3s Φ) ∧
        ValidCanonicalJoinType3Seq (applyMoves pre_t3s Φ) canon_rest Ψ
  | [], Φ, Ψ, hval, _ => by
    rw [validMoveSeq1To3_nil] at hval; subst hval
    exact ⟨[], [], by simp, by simp, ValidCanonicalJoinType3Seq.nil Φ⟩
  | M :: ms, Φ, Ψ, hval, htypes => by
    rw [validMoveSeq1To3_cons] at hval; rcases hval with ⟨_, hMV, htail⟩
    obtain ⟨pre_t3s, canon_rest, ht3, hpre, hcanon⟩ := exists_pre_type3_canonicalJoinType3Seq
      htail (fun m hm ↦ htypes m (List.mem_cons_of_mem _ hm))
    have hM := htypes M List.mem_cons_self
    cases M with
    | type3 i j =>
      refine ⟨StateMove.type3 i j :: pre_t3s, canon_rest, ?_, ?_, hcanon⟩
      · intro m hm; rcases List.mem_cons.mp hm with rfl | hm
        · trivial
        · exact ht3 m hm
      · rw [applyMoves_cons, validMoveSeq1To3_cons]; exact ⟨trivial, hMV, hpre⟩
    | type1 d =>
      obtain ⟨l₁, l₂, hl₁₂, hl₁, hl₂⟩ := partition_type3_seq Φ d ht3 hpre
      rw [validMoveSeq1To3_append] at hl₁₂
      obtain ⟨Φ', hsz', hl₁_val, hd', hd'_eq⟩ :=
        swap_internal_type3_left_of_type1 hMV hl₁ hl₁₂.1
      have hl₂_val : ValidMoveSeq1To3 ((StateMove.type1 d).apply Φ') l₂
          (applyMoves pre_t3s ((StateMove.type1 d).apply Φ)) := by
        rw [hd'_eq]; exact hl₁₂.2
      have heq_mid := hl₂_val.applyMoves_eq
      have hl₂_cross : ∀ m ∈ l₂, IsCrossTupleType3ForJoin Φ' d m := fun m hm ↦
        (isCrossTupleType3ForJoin_of_sizes_eq hsz' d m).mpr (hl₂ m hm)
      have hstage : ValidCanonicalJoinType3Seq Φ' ((StateMove.type1 d :: l₂) ++ canon_rest) Ψ :=
        ValidCanonicalJoinType3Seq.stage d l₂ canon_rest hd' hl₂_cross
          (by rw [heq_mid]; exact hl₂_val) (by rwa [heq_mid])
      refine ⟨l₁, (StateMove.type1 d :: l₂) ++ canon_rest,
        fun m hm ↦ (hl₁ m hm).1, ?_, ?_⟩
      · rwa [hl₁_val.applyMoves_eq]
      · rwa [hl₁_val.applyMoves_eq]
    | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => simp at hM

/-- On any state whose component tuples all have length at most `1`, no `type3` move is valid. -/
theorem not_isValid_type3_of_sizes_le_one {Φ : IntTupleState}
    (hsz : ∀ s ∈ Φ.sizes, s ≤ 1) (i j : ℕ) : ¬ (StateMove.type3 i j).IsValid Φ := by
  rintro ⟨hij, hst, _, _⟩
  have hi := hst.left_lt; have hj := hst.right_lt
  have hbi := IntTupleState.tupleIdx_bounds hi
  have hbj := IntTupleState.tupleIdx_bounds hj
  have hoi := IntTupleState.tupleOffset_lt hi
  have hoj := IntTupleState.tupleOffset_lt hj
  have hle_i : (Φ.tuples[Φ.tupleIdx i]'(IntTupleState.tupleIdx_lt_length hi)).length ≤ 1 :=
    hsz _ (by rw [IntTupleState.sizes_def]; exact List.mem_map_of_mem (List.getElem_mem _))
  rw [← hst.tupleIdx_eq] at hbj
  simp only [← hst.tupleIdx_eq] at hoj
  omega

/-- Any valid move sequence of types 1 and 3 starting from a state whose tuples all have length at
most `1` can be reordered into a `ValidCanonicalJoinType3Seq`. -/
theorem ValidCanonicalJoinType3Seq.exists_of_sizes_le_one {Φ Ψ : IntTupleState}
    {ms : List StateMove} (hsz : ∀ s ∈ Φ.sizes, s ≤ 1) (hms : ValidMoveSeq1To3 Φ ms Ψ)
    (htypes : ∀ m ∈ ms, m.isType1 ∨ m.isType3) :
    ∃ ms', ValidCanonicalJoinType3Seq Φ ms' Ψ := by
  obtain ⟨pre_t3s, canon_rest, ht3, hpre, hcanon⟩ :=
    exists_pre_type3_canonicalJoinType3Seq hms htypes
  cases pre_t3s with
  | nil => exact ⟨canon_rest, by simpa using hcanon⟩
  | cons M _ =>
    have hM3 := ht3 M List.mem_cons_self
    cases M with
    | type3 i j =>
      rw [validMoveSeq1To3_cons] at hpre
      exact absurd hpre.2.1 (not_isValid_type3_of_sizes_le_one hsz i j)
    | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM3 id

/-- **Subsection 8.2 (, canonical move order, tuple version):**
Every $C^*_{\mathbb{Z},3}$-realizable $n$-tuple `v` is realized from `initialState n` by a grouped
sequence `ms₂` of `a k` copies of `type2 k` reaching `((a_0), ..., (a_{n-1}))`, followed by a
canonical stage-ordered `{T_1, T_3}` sequence `ms₁₃` (`ValidCanonicalJoinType3Seq`). -/
theorem IsCStarZ3Realizable.exists_canonical_seq {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ3Realizable v) :
    ∃ (a : Fin n → ℕ) (ms₁₃ : List StateMove),
      let ms₂ := (List.finRange n).flatMap fun k ↦ List.replicate (a k) (StateMove.type2 k.1)
      let Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
      ValidMoveSeq1To3 (initialState n) ms₂ Θ ∧
      ValidCanonicalJoinType3Seq Θ ms₁₃ (singleTupleState (List.ofFn v)) ∧
      ValidMoveSeq1To3 (initialState n) (ms₂ ++ ms₁₃) (singleTupleState (List.ofFn v)) ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) := by
  obtain ⟨a, ms₁₃₀, hseq₂, hseq₁₃₀, _, h₂, h₁₃₀⟩ := h.exists_grouped_type2_prefix
  let Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
  have hΘ_sz : ∀ s ∈ Θ.sizes, s ≤ 1 := by
    intro s hs; simp only [Θ, IntTupleState.sizes_mk, List.mem_map] at hs
    rcases hs with ⟨t, ⟨x, _, rfl⟩, rfl⟩; simp
  obtain ⟨ms₁₃, hcanon⟩ :=
    ValidCanonicalJoinType3Seq.exists_of_sizes_le_one hΘ_sz hseq₁₃₀ h₁₃₀
  refine ⟨a, ms₁₃, hseq₂, hcanon, ?_, h₂, hcanon.mem_isType1_or_isType3⟩
  rw [validMoveSeq1To3_append, hseq₂.applyMoves_eq]
  exact ⟨hseq₂, hcanon.validMoveSeq1To3⟩

/-- **Subsection 8.2 (, canonical move order, list version):**
Every $C^*_{\mathbb{Z},3}$-realizable list `l` is realized from `initialState l.length` by a grouped
sequence `ms₂` of `a k` copies of `type2 k` reaching `((a_0), ..., (a_{l.length-1}))`, followed by a
canonical stage-ordered `{T_1, T_3}` sequence `ms₁₃`. -/
theorem IsCStarZ3RealizableList.exists_canonical_seq {l : List ℤ}
    (h : IsCStarZ3RealizableList l) :
    ∃ (a : Fin l.length → ℕ) (ms₁₃ : List StateMove),
      let ms₂ := (List.finRange l.length).flatMap fun k ↦
        List.replicate (a k) (StateMove.type2 k.1)
      let Θ : IntTupleState := ⟨(List.ofFn a).map fun x : ℕ ↦ [(x : ℤ)]⟩
      ValidMoveSeq1To3 (initialState l.length) ms₂ Θ ∧
      ValidCanonicalJoinType3Seq Θ ms₁₃ (singleTupleState l) ∧
      ValidMoveSeq1To3 (initialState l.length) (ms₂ ++ ms₁₃) (singleTupleState l) ∧
      (∀ M ∈ ms₂, M.isType2) ∧
      (∀ M ∈ ms₁₃, M.isType1 ∨ M.isType3) := by
  let v : Fin l.length → ℤ := fun i ↦ l[i]
  have hv_list : List.ofFn v = l := List.ofFn_getElem
  have hv : IsCStarZ3Realizable v := by rw [isCStarZ3Realizable_def, hv_list]; exact h
  obtain ⟨a, ms₁₃, hseq₂, hcanon, hfull, h₂, h₁₃⟩ := hv.exists_canonical_seq
  rw [hv_list] at hcanon hfull
  exact ⟨a, ms₁₃, hseq₂, hcanon, hfull, h₂, h₁₃⟩

end Papers.arxiv_2401_07857
