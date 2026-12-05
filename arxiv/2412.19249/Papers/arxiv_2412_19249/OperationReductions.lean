module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19249.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Filter Operation Shorthand, Failure Bounds, and Claim `claim:reductions`

This module formalizes Section 4.1 notation (`main.tex:536-547`), failure union bounds along
insertion/deletion sequences (`main.tex:623`), and Claim `claim:reductions` (`main.tex:524-531`)
of Agarwala and Even (`arXiv:2412.19249`):

- Ascending-order insertion/deletion sequences (`seqInsert`, `seqInsertDelete`), filter states
  `M(F, r, +S)` (`DynamicFilter.stateInsert`) and `M(F, r, +S, -T)`
  (`DynamicFilter.stateInsertDelete`), and yes-sets `Y(F, r, M)` (`DynamicFilter.yesSet`).
- Closure of `IsUNSeq` and `IsNoDupUNSeq` under nonempty prefixes, appending queries, and appending
  deletions, plus the union bound on failure probability.
- Claim `claim:reductions`: mutual reductions between potential duplicate-insertions and potential
  deletions-of-nonelements (`reduceDupInsertToDelNonelem` and `reduceDelNonelemToDupInsert`).

## Main definitions

* `Papers.arxiv_2412_19249.insertOps`, `Papers.arxiv_2412_19249.deleteOps`,
  `Papers.arxiv_2412_19249.seqInsert`, `Papers.arxiv_2412_19249.seqInsertDelete`:
  canonical ascending-order insertion and deletion sequences.
* `Papers.arxiv_2412_19249.DynamicFilter.stateInsert`,
  `Papers.arxiv_2412_19249.DynamicFilter.stateInsertDelete`,
  `Papers.arxiv_2412_19249.DynamicFilter.yesSet`: Section 4.1 shorthand.
* `Papers.arxiv_2412_19249.DynamicFilter.reduceDupInsertToDelNonelem`,
  `Papers.arxiv_2412_19249.DynamicFilter.reduceDelNonelemToDupInsert`: filter reductions of
  Claim `claim:reductions`.

## Main results

* `Papers.arxiv_2412_19249.DynamicFilter.unifProb_stateInsert_eq_none_le`,
  `Papers.arxiv_2412_19249.DynamicFilter.unifProb_stateInsertDelete_eq_none_le`: union bounds on
  failure probability.
* `Papers.arxiv_2412_19249.reduceDupInsertToDelNonelem_isDynamicFilter`,
  `Papers.arxiv_2412_19249.reduceDelNonelemToDupInsert_isDynamicFilter`: Claim `claim:reductions`.
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-! ### Section 4.1 Notation: `+S`, `+S, -T`, and `Y(F, r, M)` -/

/-- Ascending-order insertion operations for a dataset `S ⊆ [u]`. -/
@[expose] def insertOps {u : ℕ} (S : Finset (Fin u)) : List (Op u) :=
  (S.sort (· ≤ ·)).map Op.insert

/-- Ascending-order deletion operations for a dataset `T ⊆ [u]`. -/
@[expose] def deleteOps {u : ℕ} (T : Finset (Fin u)) : List (Op u) :=
  (T.sort (· ≤ ·)).map Op.delete

/-- Operation sequence `init, +S` inserting elements of `S` in ascending order (`main.tex:540`). -/
@[expose] def seqInsert {u : ℕ} (S : Finset (Fin u)) : List (Op u) :=
  .init :: insertOps S

/-- Operation sequence `init, +S, -T` (`main.tex:541`). -/
@[expose] def seqInsertDelete {u : ℕ} (S T : Finset (Fin u)) : List (Op u) :=
  .init :: (insertOps S ++ deleteOps T)

/-- State `M(F, r, +S)` after initializing `F` and inserting `S` in ascending order
(`main.tex:540`). -/
@[expose] def DynamicFilter.stateInsert {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (S : Finset (Fin u)) : Option (BitString F.space) :=
  F.stateAfter r (seqInsert S)

/-- State `M(F, r, +S, -T)` after initializing `F`, inserting `S`, and deleting `T`
(`main.tex:541`). -/
@[expose] def DynamicFilter.stateInsertDelete {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (S T : Finset (Fin u)) : Option (BitString F.space) :=
  F.stateAfter r (seqInsertDelete S T)

/-- The "yes"-set `Y(F, r, M)` of elements answered `true` by `A_query(r, M, x)`
(`main.tex:544`). -/
@[expose] def DynamicFilter.yesSet {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) : Set (Fin u) :=
  {x | (F.query r M x).2 = true}

/-- Membership characterization for `DynamicFilter.yesSet`. -/
theorem DynamicFilter.mem_yesSet_iff {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u) :
    x ∈ F.yesSet r M ↔ (F.query r M x).2 = true := Iff.rfl

/-- `M(F, r, +S, -T)` is obtained by running `-T` from `M(F, r, +S)`. -/
theorem DynamicFilter.stateInsertDelete_eq_stateAfterFrom {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (S T : Finset (Fin u)) :
    F.stateInsertDelete r S T = F.stateAfterFrom r (F.stateInsert r S) (deleteOps T) := by
  simp only [stateInsertDelete, stateInsert, seqInsertDelete, seqInsert, stateAfter_cons_init,
    stateAfterFrom_append]

/-- Executing a list of insertions adds all listed elements to the dataset. -/
theorem datasetAfterFrom_map_insert {u : ℕ} (S : Finset (Fin u)) (l : List (Fin u)) :
    datasetAfterFrom S (l.map Op.insert) = S ∪ l.toFinset := by
  induction l generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, datasetAfterFrom_cons, stepDataset_insert, ih, List.toFinset_cons]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Executing a list of deletions removes all listed elements from the dataset. -/
theorem datasetAfterFrom_map_delete {u : ℕ} (S : Finset (Fin u)) (l : List (Fin u)) :
    datasetAfterFrom S (l.map Op.delete) = S \ l.toFinset := by
  induction l generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, datasetAfterFrom_cons, stepDataset_delete, ih, List.toFinset_cons]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
    tauto

/-- Executing `deleteOps T` removes `T` from the dataset. -/
theorem datasetAfterFrom_deleteOps {u : ℕ} (S T : Finset (Fin u)) :
    datasetAfterFrom S (deleteOps T) = S \ T := by
  rw [deleteOps, datasetAfterFrom_map_delete]
  ext x
  simp

/-- The dataset after `seqInsert S` is `S`. -/
theorem datasetAfter_seqInsert {u : ℕ} (S : Finset (Fin u)) :
    datasetAfter (seqInsert S) = S := by
  rw [seqInsert, datasetAfter_cons_init, datasetAfter_eq_datasetAfterFrom, insertOps,
    datasetAfterFrom_map_insert, Finset.empty_union]
  ext x
  simp

/-- The dataset after `seqInsertDelete S T` is `S \ T`. -/
theorem datasetAfter_seqInsertDelete {u : ℕ} (S T : Finset (Fin u)) :
    datasetAfter (seqInsertDelete S T) = S \ T := by
  rw [seqInsertDelete, datasetAfter_cons_init, datasetAfter_eq_datasetAfterFrom,
    datasetAfterFrom_append, insertOps, datasetAfterFrom_map_insert, Finset.empty_union,
    datasetAfterFrom_deleteOps]
  ext x
  simp

/-- Appending a `query` preserves `IsUNSeq`. -/
theorem isUNSeq_append_query {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) (x : Fin u) :
    IsUNSeq u n (ops ++ [.query x]) where
  head_init := by
    cases ops with
    | nil => exact absurd h.head_init (by simp)
    | cons o rest => simpa using h.head_init
  card_le t := by
    by_cases ht : t ≤ ops.length
    · rw [List.take_append_of_le_length ht]
      exact h.card_le t
    · have hlen : (ops ++ [Op.query x]).length ≤ t := by simp; omega
      rw [List.take_of_length_le hlen, datasetAfter_append, datasetAfterFrom_cons,
        stepDataset_query, datasetAfterFrom_nil]
      exact h.datasetAfter_card_le

/-- Appending a `query` preserves `IsNoDupUNSeq`. -/
theorem isNoDupUNSeq_append_query {u n : ℕ} {ops : List (Op u)} (h : IsNoDupUNSeq u n ops)
    (x : Fin u) : IsNoDupUNSeq u n (ops ++ [.query x]) where
  toIsUNSeq := isUNSeq_append_query h.toIsUNSeq x
  no_dup_insert t hdup := by
    rw [isDuplicateInsertion_iff] at hdup
    rcases hdup with ⟨y, hop, hy⟩
    by_cases ht : t < ops.length
    · rw [List.getElem?_append_left ht] at hop
      rw [datasetBefore_eq_datasetAfter_take, List.take_append_of_le_length ht.le] at hy
      exact h.no_dup_insert t ((isDuplicateInsertion_iff _ _).mpr ⟨y, hop, hy⟩)
    · rw [List.getElem?_append_right (by omega)] at hop
      cases hdiff : t - ops.length with
      | zero => rw [hdiff] at hop; simp at hop
      | succ k => rw [hdiff] at hop; simp at hop

/-- Appending deletions `deleteOps T` preserves `IsUNSeq`. -/
theorem isUNSeq_append_deleteOps {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops)
    (T : Finset (Fin u)) : IsUNSeq u n (ops ++ deleteOps T) where
  head_init := by
    cases ops with
    | nil => exact absurd h.head_init (by simp)
    | cons o rest => simpa using h.head_init
  card_le t := by
    by_cases ht : t ≤ ops.length
    · rw [List.take_append_of_le_length ht]
      exact h.card_le t
    · rw [List.take_append, List.take_of_length_le (by omega), datasetAfter_append, deleteOps,
        ← List.map_take, datasetAfterFrom_map_delete]
      exact (Finset.card_le_card Finset.sdiff_subset).trans h.datasetAfter_card_le

/-- Appending deletions `deleteOps T` preserves `IsNoDupUNSeq`. -/
theorem isNoDupUNSeq_append_deleteOps {u n : ℕ} {ops : List (Op u)} (h : IsNoDupUNSeq u n ops)
    (T : Finset (Fin u)) : IsNoDupUNSeq u n (ops ++ deleteOps T) where
  toIsUNSeq := isUNSeq_append_deleteOps h.toIsUNSeq T
  no_dup_insert t hdup := by
    rw [isDuplicateInsertion_iff] at hdup
    rcases hdup with ⟨y, hop, hy⟩
    by_cases ht : t < ops.length
    · rw [List.getElem?_append_left ht] at hop
      rw [datasetBefore_eq_datasetAfter_take, List.take_append_of_le_length ht.le] at hy
      exact h.no_dup_insert t ((isDuplicateInsertion_iff _ _).mpr ⟨y, hop, hy⟩)
    · rw [List.getElem?_append_right (by omega), deleteOps, List.getElem?_map] at hop
      cases hget : (T.sort (· ≤ ·))[t - ops.length]? with
      | none => rw [hget] at hop; simp at hop
      | some z => rw [hget] at hop; simp at hop

/-- `seqInsert S` is a no-duplicate-insertion `(u, n)`-sequence whenever `#S ≤ n`. -/
theorem isNoDupUNSeq_seqInsert {u n : ℕ} {S : Finset (Fin u)} (hS : S.card ≤ n) :
    IsNoDupUNSeq u n (seqInsert S) where
  head_init := rfl
  card_le t := by
    cases t with
    | zero => simp
    | succ k =>
      rw [seqInsert, List.take_succ_cons, datasetAfter_cons_init, insertOps, ← List.map_take,
        datasetAfter_eq_datasetAfterFrom, datasetAfterFrom_map_insert, Finset.empty_union]
      have hsub : ((S.sort (· ≤ ·)).take k).toFinset ⊆ S := by
        intro x hx
        rw [List.mem_toFinset] at hx
        exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
      exact (Finset.card_le_card hsub).trans hS
  no_dup_insert t hdup := by
    rw [isDuplicateInsertion_iff] at hdup
    rcases hdup with ⟨x, hop, hx⟩
    cases t with
    | zero => simp [seqInsert] at hop
    | succ k =>
      simp only [seqInsert, insertOps, List.getElem?_cons_succ, List.getElem?_map] at hop
      cases hget : (S.sort (· ≤ ·))[k]? with
      | none => rw [hget] at hop; simp at hop
      | some y =>
        rw [hget] at hop
        simp only [Option.map_some, Option.some.injEq, Op.insert.injEq] at hop
        subst hop
        rw [datasetBefore_eq_datasetAfter_take, seqInsert, insertOps, List.take_succ_cons,
          datasetAfter_cons_init, ← List.map_take, datasetAfter_eq_datasetAfterFrom,
          datasetAfterFrom_map_insert, Finset.empty_union, List.mem_toFinset] at hx
        have hnodup : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
        have hklt : k < (S.sort (· ≤ ·)).length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hget
          exact nomatch hget
        have hget_eq : (S.sort (· ≤ ·))[k] = y :=
          Option.some.inj (by rwa [← List.getElem?_eq_getElem hklt])
        obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hx
        have hilt : i < k := by
          have := List.length_take_le k (S.sort (· ≤ ·))
          omega
        have hlt_len : i < (S.sort (· ≤ ·)).length := lt_trans hilt hklt
        rw [List.getElem_take] at hiy
        have hik : i = k := (List.Nodup.getElem_inj_iff hnodup).mp (hiy.trans hget_eq.symm)
        omega

/-- `seqInsertDelete S T` is a no-duplicate-insertion `(u, n)`-sequence whenever `#S ≤ n`. -/
theorem isNoDupUNSeq_seqInsertDelete {u n : ℕ} {S T : Finset (Fin u)} (hS : S.card ≤ n) :
    IsNoDupUNSeq u n (seqInsertDelete S T) := by
  have heq : seqInsertDelete S T = seqInsert S ++ deleteOps T := rfl
  rw [heq]
  exact isNoDupUNSeq_append_deleteOps (isNoDupUNSeq_seqInsert hS) T

/-- Prefix closure of `IsUNSeq` on nonempty prefixes. -/
theorem IsUNSeq.take_succ {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) (k : ℕ) :
    IsUNSeq u n (ops.take (k + 1)) where
  head_init := by
    cases ops with
    | nil => exact absurd h.head_init (by simp)
    | cons o rest => simpa using h.head_init
  card_le t := by
    rw [List.take_take]
    exact h.card_le (min t (k + 1))

/-- Prefix closure of `IsNoDupUNSeq` on nonempty prefixes. -/
theorem IsNoDupUNSeq.take_succ {u n : ℕ} {ops : List (Op u)} (h : IsNoDupUNSeq u n ops) (k : ℕ) :
    IsNoDupUNSeq u n (ops.take (k + 1)) where
  toIsUNSeq := h.toIsUNSeq.take_succ k
  no_dup_insert t hdup := by
    rw [isDuplicateInsertion_iff] at hdup
    rcases hdup with ⟨x, hop, hx⟩
    by_cases ht : t < k + 1
    · rw [List.getElem?_take_of_lt ht] at hop
      rw [datasetBefore_eq_datasetAfter_take, List.take_take, Nat.min_eq_left ht.le] at hx
      exact h.no_dup_insert t ((isDuplicateInsertion_iff _ _).mpr ⟨x, hop, hx⟩)
    · have hlen : (ops.take (k + 1)).length ≤ t :=
        (List.length_take_le (k + 1) ops).trans (by omega)
      rw [List.getElem?_eq_none hlen] at hop
      exact nomatch hop

/-- If `fail` is reached at `stateInsert`, then `stateInsertDelete` is `none`. -/
theorem DynamicFilter.stateInsertDelete_eq_none_of_stateInsert_eq_none {u n : ℕ}
    {F : DynamicFilter u} {pFail epsPos : ℝ}
    (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    {S : Finset (Fin u)} (T : Finset (Fin u)) (hS : S.card ≤ n) (r : BitString F.randLen)
    (hnone : F.stateInsert r S = none) :
    F.stateInsertDelete r S T = none := by
  have hops : IsNoDupUNSeq u n (seqInsertDelete S T) := isNoDupUNSeq_seqInsertDelete hS
  set ops := seqInsertDelete S T
  have hlenS : (seqInsert S).length = S.card + 1 := by
    simp [seqInsert, insertOps, Finset.length_sort]
  have hlenT : (deleteOps T).length = T.card := by
    simp [deleteOps, Finset.length_sort]
  have htakeS : ops.take (S.card + 1) = seqInsert S := by
    change (seqInsert S ++ deleteOps T).take (S.card + 1) = seqInsert S
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have haux : ∀ k ≤ T.card, F.stateAfter r (ops.take (S.card + 1 + k)) = none := by
    intro k hk
    induction k with
    | zero => simpa only [Nat.add_zero, htakeS, DynamicFilter.stateInsert] using hnone
    | succ j ih =>
      have hget : ops[S.card + 1 + j]? = (deleteOps T)[j]? := by
        change (seqInsert S ++ deleteOps T)[S.card + 1 + j]? = (deleteOps T)[j]?
        rw [List.getElem?_append_right (by omega), hlenS, Nat.add_sub_cancel_left]
      cases hdel : (T.sort (· ≤ ·))[j]? with
      | none =>
        have hlt : j < (T.sort (· ≤ ·)).length := by
          simpa [Finset.length_sort] using (by omega : j < T.card)
        rw [List.getElem?_eq_getElem hlt] at hdel
        exact nomatch hdel
      | some z =>
        have hop : ops[S.card + 1 + j]? = some (.delete z) := by
          rw [hget, deleteOps, List.getElem?_map, hdel]; rfl
        have hstep := hF.fail_sink ops hops (S.card + 1 + j) (.delete z) hop (by simp) r
        exact hstep (ih (by omega))
  have hfull : ops.take (S.card + 1 + T.card) = ops := by
    refine List.take_of_length_le ?_
    change (seqInsert S ++ deleteOps T).length ≤ S.card + 1 + T.card
    rw [List.length_append, hlenS, hlenT]
  have := haux T.card le_rfl
  rwa [hfull] at this

/-- Union bound on failure probability along an `init`-started sequence of insertions and
deletions (`main.tex:623`). -/
theorem DynamicFilter.unifProb_stateAfter_eq_none_le {u : ℕ} {F : DynamicFilter u}
    {SeqClass : List (Op u) → Prop} {pFail epsPos : ℝ}
    (hF : F.IsValidOnSeqClass SeqClass pFail epsPos)
    {ops : List (Op u)} (hops : SeqClass ops) (hhead : ops[0]? = some .init)
    (hupd : ∀ t, 1 ≤ t → t < ops.length →
      (∃ x, ops[t]? = some (.insert x)) ∨ (∃ x, ops[t]? = some (.delete x))) :
    unifProb (fun r ↦ F.stateAfter r ops = none) ≤ ((ops.length - 1 : ℕ) : ℝ) * pFail := by
  have hlen_pos : 1 ≤ ops.length := by
    cases ops with
    | nil => simp at hhead
    | cons _ _ => simp
  have hind : ∀ k, k ≤ ops.length - 1 →
      unifProb (fun r ↦ F.stateAfter r (ops.take (k + 1)) = none) ≤ (k : ℝ) * pFail := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have h0 : ∀ r, F.stateAfter r (ops.take 1) ≠ none :=
        hF.init_ne_fail ops hops 0 hhead
      have hzero : unifProb (fun r ↦ F.stateAfter r (ops.take 1) = none) = 0 := by
        rw [unifProb_eq_zero_iff]
        exact h0
      linarith
    | succ j ih =>
      have hj1 : 1 ≤ j + 1 := by omega
      have hjlt : j + 1 < ops.length := by omega
      have hprev := ih (by omega)
      have hsplit : unifProb (fun r ↦ F.stateAfter r (ops.take (j + 2)) = none) ≤
          unifProb (fun r ↦ F.stateAfter r (ops.take (j + 1)) = none) +
            unifProb (fun r ↦ F.stateAfter r (ops.take (j + 2)) = none ∧
              F.stateAfter r (ops.take (j + 1)) ≠ none) := by
        calc unifProb (fun r ↦ F.stateAfter r (ops.take (j + 2)) = none)
            ≤ unifProb (fun r ↦ F.stateAfter r (ops.take (j + 1)) = none ∨
                (F.stateAfter r (ops.take (j + 2)) = none ∧
                  F.stateAfter r (ops.take (j + 1)) ≠ none)) := by
              refine unifProb_mono fun r hr ↦ ?_
              by_cases h1 : F.stateAfter r (ops.take (j + 1)) = none
              · exact Or.inl h1
              · exact Or.inr ⟨hr, h1⟩
          _ ≤ _ := unifProb_or_le _ _
      have hstep_le : unifProb (fun r ↦ F.stateAfter r (ops.take (j + 2)) = none ∧
            F.stateAfter r (ops.take (j + 1)) ≠ none) ≤ pFail := by
        have hcond : unifProb (fun r ↦ F.stateAt r ops (j + 1) = none ∧
              F.stateBefore r ops (j + 1) ≠ none) ≤
            pFail * unifProb (fun r ↦ F.stateBefore r ops (j + 1) ≠ none) := by
          rcases hupd (j + 1) hj1 hjlt with ⟨x, hx⟩ | ⟨x, hx⟩
          · exact (condProb_le_iff _ _ _).mp (hF.insert_fail_le ops hops (j + 1) x hx)
          · exact (condProb_le_iff _ _ _).mp (hF.delete_fail_le ops hops (j + 1) x hx)
        have hle1 : unifProb (fun r ↦ F.stateBefore r ops (j + 1) ≠ none) ≤ 1 :=
          unifProb_le_one _
        have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
        change unifProb (fun r ↦ F.stateAt r ops (j + 1) = none ∧
            F.stateBefore r ops (j + 1) ≠ none) ≤ pFail
        nlinarith
      push_cast
      linarith
  have hfinal := hind (ops.length - 1) le_rfl
  have htake : ops.take (ops.length - 1 + 1) = ops := by
    rw [Nat.sub_add_cancel hlen_pos, List.take_length]
  rwa [htake] at hfinal

/-- Failure probability bound after `init, +S`: `Pr[M(F, r, +S) = fail] ≤ #S * pFail`. -/
theorem DynamicFilter.unifProb_stateInsert_eq_none_le {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    {S : Finset (Fin u)} (hS : S.card ≤ n) :
    unifProb (fun r ↦ F.stateInsert r S = none) ≤ (S.card : ℝ) * pFail := by
  have hops := isNoDupUNSeq_seqInsert hS
  have hlen : (seqInsert S).length = S.card + 1 := by
    simp [seqInsert, insertOps, Finset.length_sort]
  have h := F.unifProb_stateAfter_eq_none_le hF hops rfl (by
    intro t ht1 htlt
    cases t with
    | zero => omega
    | succ k =>
      left
      have hk : k < (S.sort (· ≤ ·)).length := by
        simp only [seqInsert, insertOps, List.length_cons, List.length_map] at htlt
        omega
      refine ⟨(S.sort (· ≤ ·))[k], ?_⟩
      simp [seqInsert, insertOps, List.getElem?_eq_getElem hk])
  rw [hlen, Nat.add_sub_cancel] at h
  exact h

/-- Failure probability bound after `init, +S, -T`:
`Pr[M(F, r, +S, -T) = fail] ≤ (#S + #T) * pFail`. -/
theorem DynamicFilter.unifProb_stateInsertDelete_eq_none_le {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    {S T : Finset (Fin u)} (hS : S.card ≤ n) :
    unifProb (fun r ↦ F.stateInsertDelete r S T = none) ≤
      ((S.card + T.card : ℕ) : ℝ) * pFail := by
  have hops := isNoDupUNSeq_seqInsertDelete (T := T) hS
  have hlen : (seqInsertDelete S T).length = S.card + T.card + 1 := by
    simp [seqInsertDelete, insertOps, deleteOps, Finset.length_sort, Nat.add_assoc]
  have h := F.unifProb_stateAfter_eq_none_le hF hops rfl (by
    intro t ht1 htlt
    cases t with
    | zero => omega
    | succ k =>
      have hk : k < (insertOps S ++ deleteOps T).length := by
        simp only [seqInsertDelete, List.length_cons] at htlt
        omega
      by_cases hks : k < (insertOps S).length
      · left
        have hk' : k < (S.sort (· ≤ ·)).length := by simpa [insertOps] using hks
        refine ⟨(S.sort (· ≤ ·))[k], ?_⟩
        rw [seqInsertDelete, List.getElem?_cons_succ, List.getElem?_append_left hks, insertOps,
          List.getElem?_map, List.getElem?_eq_getElem hk']
        rfl
      · right
        have hkt : k - (insertOps S).length < (T.sort (· ≤ ·)).length := by
          rw [List.length_append] at hk
          simp only [deleteOps, List.length_map] at hk
          omega
        refine ⟨(T.sort (· ≤ ·))[k - (insertOps S).length], ?_⟩
        rw [seqInsertDelete, List.getElem?_cons_succ,
          List.getElem?_append_right (by omega : (insertOps S).length ≤ k), deleteOps,
          List.getElem?_map, List.getElem?_eq_getElem hkt]
        rfl)
  rw [hlen, Nat.add_sub_cancel] at h
  exact h

/-! ### Claim `claim:reductions`: Duplicate-Insertions ↔ Deletions-of-Nonelements
(`main.tex:524-531`) -/

/-- Expand each `insert x` into `[delete x, insert x]` (`main.tex:528`). -/
@[expose] def expandInsOp {u : ℕ} : Op u → List (Op u)
  | .insert x => [.delete x, .insert x]
  | op => [op]

/-- Expand an operation sequence by preceding every insertion with a deletion of the same key. -/
@[expose] def expandIns {u : ℕ} (ops : List (Op u)) : List (Op u) :=
  ops.flatMap expandInsOp

/-- Expand each `delete x` into `[insert x, delete x]` (`main.tex:530`). -/
@[expose] def expandDelOp {u : ℕ} : Op u → List (Op u)
  | .delete x => [.insert x, .delete x]
  | op => [op]

/-- Expand an operation sequence by preceding every deletion with an insertion of the same key. -/
@[expose] def expandDel {u : ℕ} (ops : List (Op u)) : List (Op u) :=
  ops.flatMap expandDelOp

/-- Filter transformation reducing duplicate insertions to deletions of nonelements
(`main.tex:528`): each `insert x` runs `del x` followed by `ins x`. -/
def DynamicFilter.reduceDupInsertToDelNonelem {u : ℕ} (F : DynamicFilter u) :
    DynamicFilter u where
  randLen := F.randLen
  space := F.space
  init := F.init
  ins r M x := F.ins r (F.del r M x) x
  del := F.del
  query := F.query

/-- Filter transformation reducing deletions of nonelements to duplicate insertions
(`main.tex:530`): each `delete x` runs `ins x` followed by `del x`. -/
def DynamicFilter.reduceDelNonelemToDupInsert {u : ℕ} (F : DynamicFilter u) :
    DynamicFilter u where
  randLen := F.randLen
  space := F.space
  init := F.init
  ins := F.ins
  del r M x := F.del r (F.ins r M x) x
  query := F.query

/-- `reduceDupInsertToDelNonelem` preserves filter space. -/
@[simp] theorem DynamicFilter.reduceDupInsertToDelNonelem_space {u : ℕ} (F : DynamicFilter u) :
    F.reduceDupInsertToDelNonelem.space = F.space := by
  unfold reduceDupInsertToDelNonelem; rfl

/-- `reduceDelNonelemToDupInsert` preserves filter space. -/
@[simp] theorem DynamicFilter.reduceDelNonelemToDupInsert_space {u : ℕ} (F : DynamicFilter u) :
    F.reduceDelNonelemToDupInsert.space = F.space := by
  unfold reduceDelNonelemToDupInsert; rfl

private theorem insert_erase_eq_insert {u : ℕ} (S : Finset (Fin u)) (x : Fin u) :
    insert x (S.erase x) = insert x S := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases h : y = x <;> simp [h]

private theorem erase_insert_eq_erase' {u : ℕ} (S : Finset (Fin u)) (x : Fin u) :
    (insert x S).erase x = S.erase x := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_insert]
  by_cases h : y = x <;> simp [h]

private theorem datasetAfterFrom_expandIns {u : ℕ} (S : Finset (Fin u)) (ops : List (Op u)) :
    datasetAfterFrom S (expandIns ops) = datasetAfterFrom S ops := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | init => simpa [expandIns, expandInsOp] using ih ∅
    | insert x =>
      simpa only [expandIns, List.flatMap_cons, expandInsOp, List.cons_append, List.nil_append,
        datasetAfterFrom_cons, stepDataset_delete, stepDataset_insert, insert_erase_eq_insert]
        using ih (insert x S)
    | delete x => simpa [expandIns, expandInsOp] using ih (S.erase x)
    | query x => simpa [expandIns, expandInsOp] using ih S

private theorem datasetAfterFrom_expandDel {u : ℕ} (S : Finset (Fin u)) (ops : List (Op u)) :
    datasetAfterFrom S (expandDel ops) = datasetAfterFrom S ops := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | init => simpa [expandDel, expandDelOp] using ih ∅
    | insert x => simpa [expandDel, expandDelOp] using ih (insert x S)
    | delete x =>
      simpa only [expandDel, List.flatMap_cons, expandDelOp, List.cons_append, List.nil_append,
        datasetAfterFrom_cons, stepDataset_insert, stepDataset_delete, erase_insert_eq_erase']
        using ih (S.erase x)
    | query x => simpa [expandDel, expandDelOp] using ih S

private theorem stateAfterFrom_reduceDup {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (ops : List (Op u)) :
    F.reduceDupInsertToDelNonelem.stateAfterFrom r M ops =
      F.stateAfterFrom r M (expandIns ops) := by
  induction ops generalizing M with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | init => exact ih (F.init r)
    | insert x => exact ih (F.ins r (F.del r M x) x)
    | delete x => exact ih (F.del r M x)
    | query x => exact ih (F.query r M x).1

private theorem stateAfterFrom_reduceDel {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (ops : List (Op u)) :
    F.reduceDelNonelemToDupInsert.stateAfterFrom r M ops =
      F.stateAfterFrom r M (expandDel ops) := by
  induction ops generalizing M with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | init => exact ih (F.init r)
    | insert x => exact ih (F.ins r M x)
    | delete x => exact ih (F.del r (F.ins r M x) x)
    | query x => exact ih (F.query r M x).1

private theorem list_split_at_getElem? {α : Type*} {l : List α} {t : ℕ} {a : α}
    (h : l[t]? = some a) :
    l = l.take t ++ [a] ++ l.drop (t + 1) := by
  have ht : t < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h
    exact nomatch h
  have ha : l[t] = a := Option.some.inj (by rwa [← List.getElem?_eq_getElem ht])
  rw [← ha, List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]

private theorem expandIns_take_dichotomy {u : ℕ} (ops : List (Op u)) (k : ℕ) :
    (∃ j, (expandIns ops).take k = expandIns (ops.take j)) ∨
    (∃ j x, ops[j]? = some (.insert x) ∧
      (expandIns ops).take k = expandIns (ops.take j) ++ [.delete x]) := by
  induction ops generalizing k with
  | nil => left; exact ⟨0, by simp [expandIns]⟩
  | cons op rest ih =>
    cases k with
    | zero => left; exact ⟨0, by simp [expandIns]⟩
    | succ k' =>
      cases op with
      | init =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, x, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandIns, expandInsOp] using hj
        · right; refine ⟨j + 1, x, by simpa using hop, ?_⟩
          simpa [expandIns, expandInsOp] using hj
      | delete x =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandIns, expandInsOp] using hj
        · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
          simpa [expandIns, expandInsOp] using hj
      | query x =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandIns, expandInsOp] using hj
        · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
          simpa [expandIns, expandInsOp] using hj
      | insert x =>
        cases k' with
        | zero =>
          right
          exact ⟨0, x, rfl, by simp [expandIns, expandInsOp]⟩
        | succ k'' =>
          rcases ih k'' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
          · left; refine ⟨j + 1, ?_⟩; simpa [expandIns, expandInsOp] using hj
          · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
            simpa [expandIns, expandInsOp] using hj

private theorem expandIns_getElem?_insert {u : ℕ} (ops : List (Op u)) (k : ℕ) (x : Fin u)
    (h : (expandIns ops)[k]? = some (.insert x)) :
    ∃ j, (expandIns ops).take k = expandIns (ops.take j) ++ [.delete x] := by
  induction ops generalizing k with
  | nil => simp [expandIns] at h
  | cons op rest ih =>
    cases op with
    | init =>
      cases k with
      | zero => simp [expandIns, expandInsOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandIns, expandInsOp] using h)
        exact ⟨j + 1, by simpa [expandIns, expandInsOp] using hj⟩
    | delete y =>
      cases k with
      | zero => simp [expandIns, expandInsOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandIns, expandInsOp] using h)
        exact ⟨j + 1, by simpa [expandIns, expandInsOp] using hj⟩
    | query y =>
      cases k with
      | zero => simp [expandIns, expandInsOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandIns, expandInsOp] using h)
        exact ⟨j + 1, by simpa [expandIns, expandInsOp] using hj⟩
    | insert y =>
      cases k with
      | zero => simp [expandIns, expandInsOp] at h
      | succ k' =>
        cases k' with
        | zero =>
          simp only [expandIns, List.flatMap_cons, expandInsOp, List.cons_append,
            List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Op.insert.injEq] at h
          subst h
          exact ⟨0, by simp [expandIns, expandInsOp]⟩
        | succ k'' =>
          obtain ⟨j, hj⟩ := ih k'' (by simpa [expandIns, expandInsOp] using h)
          exact ⟨j + 1, by simpa [expandIns, expandInsOp] using hj⟩

/-- Expanding insertions turns any `(u, n)`-sequence into a no-duplicate-insertion
`(u, n)`-sequence (`claim:reductions`, direction 1, `main.tex:528`). -/
theorem isNoDupUNSeq_expandIns {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) :
    IsNoDupUNSeq u n (expandIns ops) where
  head_init := by
    cases ops with
    | nil => exact absurd h.head_init (by simp)
    | cons o rest =>
      have ho : o = .init := Option.some.inj h.head_init
      subst ho
      rfl
  card_le k := by
    rcases expandIns_take_dichotomy ops k with ⟨j, hj⟩ | ⟨j, x, _, hj⟩
    · rw [hj, datasetAfter_eq_datasetAfterFrom, datasetAfterFrom_expandIns]
      exact h.card_le j
    · rw [hj, datasetAfter_append, datasetAfterFrom_cons, stepDataset_delete,
        datasetAfterFrom_nil, datasetAfter_eq_datasetAfterFrom, datasetAfterFrom_expandIns]
      exact Finset.card_erase_le.trans (h.card_le j)
  no_dup_insert k hdup := by
    rw [isDuplicateInsertion_iff] at hdup
    rcases hdup with ⟨x, hop, hx⟩
    obtain ⟨j, hj⟩ := expandIns_getElem?_insert ops k x hop
    rw [datasetBefore_eq_datasetAfter_take, hj, datasetAfter_append, datasetAfterFrom_cons,
      stepDataset_delete, datasetAfterFrom_nil] at hx
    exact Finset.notMem_erase x _ hx

private theorem expandDel_take_dichotomy {u : ℕ} (ops : List (Op u)) (k : ℕ) :
    (∃ j, (expandDel ops).take k = expandDel (ops.take j)) ∨
    (∃ j x, ops[j]? = some (.delete x) ∧
      (expandDel ops).take k = expandDel (ops.take j) ++ [.insert x]) := by
  induction ops generalizing k with
  | nil => left; exact ⟨0, by simp [expandDel]⟩
  | cons op rest ih =>
    cases k with
    | zero => left; exact ⟨0, by simp [expandDel]⟩
    | succ k' =>
      cases op with
      | init =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, x, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandDel, expandDelOp] using hj
        · right; refine ⟨j + 1, x, by simpa using hop, ?_⟩
          simpa [expandDel, expandDelOp] using hj
      | insert x =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandDel, expandDelOp] using hj
        · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
          simpa [expandDel, expandDelOp] using hj
      | query x =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
        · left; refine ⟨j + 1, ?_⟩; simpa [expandDel, expandDelOp] using hj
        · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
          simpa [expandDel, expandDelOp] using hj
      | delete x =>
        cases k' with
        | zero =>
          right
          exact ⟨0, x, rfl, by simp [expandDel, expandDelOp]⟩
        | succ k'' =>
          rcases ih k'' with ⟨j, hj⟩ | ⟨j, y, hop, hj⟩
          · left; refine ⟨j + 1, ?_⟩; simpa [expandDel, expandDelOp] using hj
          · right; refine ⟨j + 1, y, by simpa using hop, ?_⟩
            simpa [expandDel, expandDelOp] using hj

private theorem expandDel_getElem?_delete {u : ℕ} (ops : List (Op u)) (k : ℕ) (x : Fin u)
    (h : (expandDel ops)[k]? = some (.delete x)) :
    ∃ j, (expandDel ops).take k = expandDel (ops.take j) ++ [.insert x] := by
  induction ops generalizing k with
  | nil => simp [expandDel] at h
  | cons op rest ih =>
    cases op with
    | init =>
      cases k with
      | zero => simp [expandDel, expandDelOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandDel, expandDelOp] using h)
        exact ⟨j + 1, by simpa [expandDel, expandDelOp] using hj⟩
    | insert y =>
      cases k with
      | zero => simp [expandDel, expandDelOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandDel, expandDelOp] using h)
        exact ⟨j + 1, by simpa [expandDel, expandDelOp] using hj⟩
    | query y =>
      cases k with
      | zero => simp [expandDel, expandDelOp] at h
      | succ k' =>
        obtain ⟨j, hj⟩ := ih k' (by simpa [expandDel, expandDelOp] using h)
        exact ⟨j + 1, by simpa [expandDel, expandDelOp] using hj⟩
    | delete y =>
      cases k with
      | zero => simp [expandDel, expandDelOp] at h
      | succ k' =>
        cases k' with
        | zero =>
          simp only [expandDel, List.flatMap_cons, expandDelOp, List.cons_append,
            List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Op.delete.injEq] at h
          subst h
          exact ⟨0, by simp [expandDel, expandDelOp]⟩
        | succ k'' =>
          obtain ⟨j, hj⟩ := ih k'' (by simpa [expandDel, expandDelOp] using h)
          exact ⟨j + 1, by simpa [expandDel, expandDelOp] using hj⟩

/-- Expanding deletions turns any `(u, n)`-sequence into a no-deletion-of-nonelement
`(u, n + 1)`-sequence (`claim:reductions`, direction 2, `main.tex:530` & Footnote 5). -/
theorem isNoDelNonelemUNSeq_expandDel {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) :
    IsNoDelNonelemUNSeq u (n + 1) (expandDel ops) where
  head_init := by
    cases ops with
    | nil => exact absurd h.head_init (by simp)
    | cons o rest =>
      have ho : o = .init := Option.some.inj h.head_init
      subst ho
      rfl
  card_le k := by
    rcases expandDel_take_dichotomy ops k with ⟨j, hj⟩ | ⟨j, x, _, hj⟩
    · rw [hj, datasetAfter_eq_datasetAfterFrom, datasetAfterFrom_expandDel]
      exact (h.card_le j).trans (Nat.le_succ n)
    · rw [hj, datasetAfter_append, datasetAfterFrom_cons, stepDataset_insert,
        datasetAfterFrom_nil, datasetAfter_eq_datasetAfterFrom, datasetAfterFrom_expandDel]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (h.card_le j) 1)
  no_del_nonelem k hdel := by
    rw [isDeletionOfNonelement_iff] at hdel
    rcases hdel with ⟨x, hop, hx⟩
    obtain ⟨j, hj⟩ := expandDel_getElem?_delete ops k x hop
    rw [datasetBefore_eq_datasetAfter_take, hj, datasetAfter_append, datasetAfterFrom_cons,
      stepDataset_insert, datasetAfterFrom_nil] at hx
    exact hx (Finset.mem_insert_self x _)

/-- Claim `claim:reductions`, direction 1 (`main.tex:524-528`): any dynamic filter supporting
deletions of nonelements (`IsNoDupUNSeq u n`) reduces to a dynamic filter supporting all
`(u, n)`-sequences (including duplicate insertions), with failure probability at most `2 * pFail`,
identical `epsPos`, and identical space. -/
theorem reduceDupInsertToDelNonelem_isDynamicFilter {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos) :
    F.reduceDupInsertToDelNonelem.IsDynamicFilter n (2 * pFail) epsPos := by
  rw [DynamicFilter.isDynamicFilter_iff]
  have hst : ∀ r ops, F.reduceDupInsertToDelNonelem.stateAfter r ops =
      F.stateAfter r (expandIns ops) := fun r ops ↦ stateAfterFrom_reduceDup F r none ops
  have hpos_split : ∀ {ops : List (Op u)} {t : ℕ} {op : Op u}, ops[t]? = some op →
      let p := (expandIns (ops.take t)).length
      expandIns ops = expandIns (ops.take t) ++ expandInsOp op ++ expandIns (ops.drop (t + 1)) ∧
      (expandIns ops).take p = expandIns (ops.take t) := by
    intro ops t op hop
    have hsp := list_split_at_getElem? hop
    have hex : expandIns ops =
        expandIns (ops.take t) ++ expandInsOp op ++ expandIns (ops.drop (t + 1)) := by
      conv_lhs => rw [hsp]
      simp [expandIns, List.flatMap_append]
    refine ⟨hex, ?_⟩
    rw [hex, List.append_assoc, List.take_left]
  refine ⟨by linarith [hF.pFail_nonneg], hF.epsPos_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- init_ne_fail
    intro ops hops t hop r
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget : (expandIns ops)[p]? = some .init := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
    exact hF.init_ne_fail (expandIns ops) (isNoDupUNSeq_expandIns hops) p hget r
  · -- fail_sink
    intro ops hops t op hop hne r hprev
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
    cases op with
    | init => exact absurd rfl hne
    | insert x =>
      have hget1 : (expandIns ops)[p]? = some (.delete x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hget2 : (expandIns ops)[p + 1]? = some (.insert x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right (by omega),
          show p + 1 - p = 1 by omega]; rfl
      have hmid : F.stateAt r (expandIns ops) p = none :=
        hF.fail_sink (expandIns ops) hex_hops p (.delete x) hget1 (by simp) r hprev
      have hfin : F.stateAt r (expandIns ops) (p + 1) = none :=
        hF.fail_sink (expandIns ops) hex_hops (p + 1) (.insert x) hget2 (by simp) r hmid
      have htake2 : (expandIns ops).take (p + 2) = expandIns (ops.take (t + 1)) := by
        rw [List.take_add_one, hget2, Option.toList_some, List.take_add_one, hget1,
          Option.toList_some, htake, List.take_add_one, hop, Option.toList_some]
        simp [expandIns, List.flatMap_append, expandInsOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake2]
      exact hfin
    | delete x =>
      have hget : (expandIns ops)[p]? = some (.delete x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
        rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
          Option.toList_some]
        simp [expandIns, List.flatMap_append, expandInsOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
      exact hF.fail_sink (expandIns ops) hex_hops p (.delete x) hget (by simp) r hprev
    | query x =>
      have hget : (expandIns ops)[p]? = some (.query x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
        rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
          Option.toList_some]
        simp [expandIns, List.flatMap_append, expandInsOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
      exact hF.fail_sink (expandIns ops) hex_hops p (.query x) hget (by simp) r hprev
  · -- insert_fail_le
    intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget1 : (expandIns ops)[p]? = some (.delete x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hget2 : (expandIns ops)[p + 1]? = some (.insert x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right (by omega),
        show p + 1 - p = 1 by omega]; rfl
    have htake2 : (expandIns ops).take (p + 2) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget2, Option.toList_some, List.take_add_one, hget1,
        Option.toList_some, htake, List.take_add_one, hop, Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    have h1 := (condProb_le_iff _ _ _).mp (hF.delete_fail_le (expandIns ops) hex_hops p x hget1)
    have h2 := (condProb_le_iff _ _ _).mp
      (hF.insert_fail_le (expandIns ops) hex_hops (p + 1) x hget2)
    have hmid_le : unifProb (fun r ↦ F.stateBefore r (expandIns ops) (p + 1) ≠ none) ≤
        unifProb (fun r ↦ F.stateBefore r (expandIns ops) p ≠ none) := by
      refine unifProb_mono fun r hr hprev ↦ hr ?_
      exact hF.fail_sink (expandIns ops) hex_hops p (.delete x) hget1 (by simp) r hprev
    have hsplit : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateAt r ops t = none ∧
          F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) ≤
        unifProb (fun r ↦ F.stateAt r (expandIns ops) p = none ∧
          F.stateBefore r (expandIns ops) p ≠ none) +
        unifProb (fun r ↦ F.stateAt r (expandIns ops) (p + 1) = none ∧
          F.stateBefore r (expandIns ops) (p + 1) ≠ none) := by
      calc unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateAt r ops t = none ∧
              F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none)
          ≤ unifProb (fun r ↦
              (F.stateAt r (expandIns ops) p = none ∧ F.stateBefore r (expandIns ops) p ≠ none) ∨
              (F.stateAt r (expandIns ops) (p + 1) = none ∧
                F.stateBefore r (expandIns ops) (p + 1) ≠ none)) := by
            refine unifProb_mono fun r ⟨hfin, hprev⟩ ↦ ?_
            rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake2] at hfin
            rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
            by_cases hmid : F.stateAt r (expandIns ops) p = none
            · exact Or.inl ⟨hmid, hprev⟩
            · exact Or.inr ⟨hfin, hmid⟩
        _ ≤ _ := unifProb_or_le _ _
    have hprev_eq : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandIns ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    rw [hprev_eq]
    have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
    nlinarith
  · -- delete_fail_le
    intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget : (expandIns ops)[p]? = some (.delete x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    have h1 := (condProb_le_iff _ _ _).mp (hF.delete_fail_le (expandIns ops) hex_hops p x hget)
    have hL : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateAt r ops t = none ∧
          F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateAt r (expandIns ops) p = none ∧
          F.stateBefore r (expandIns ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateAt_eq_stateAfter_take, DynamicFilter.stateBefore_eq_stateAfter_take,
        hst, hst, ← htake1, ← htake]; rfl
    have hR : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandIns ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    rw [hL, hR]
    have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
    have hprob_nn : 0 ≤ unifProb (fun r ↦ F.stateBefore r (expandIns ops) p ≠ none) :=
      unifProb_nonneg _
    nlinarith
  · -- query_no_fail
    intro ops hops t x hop r hprev
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget : (expandIns ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
    rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
    exact hF.query_no_fail (expandIns ops) hex_hops p x hget r hprev
  · -- completeness
    intro ops hops t x hop r hcond
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget : (expandIns ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    have hds : datasetAt (expandIns ops) p = datasetAt ops t := by
      rw [datasetAt_eq_datasetAfter_take, htake1, datasetAfter_eq_datasetAfterFrom,
        datasetAfterFrom_expandIns]; rfl
    have hst_eq : F.reduceDupInsertToDelNonelem.stateBefore r ops t =
        F.stateBefore r (expandIns ops) p := by
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    change (F.query r (F.reduceDupInsertToDelNonelem.stateBefore r ops t) x).2 = true
    rw [hst_eq]
    refine hF.completeness (expandIns ops) hex_hops p x hget r ?_
    rw [hds, ← hst_eq]
    exact hcond
  · -- soundness
    intro ops hops t x hop hx
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDupUNSeq_expandIns hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandIns (ops.take t)).length
    have hget : (expandIns ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandIns ops).take (p + 1) = expandIns (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandIns, List.flatMap_append, expandInsOp]
    have hds : datasetAt (expandIns ops) p = datasetAt ops t := by
      rw [datasetAt_eq_datasetAfter_take, htake1, datasetAfter_eq_datasetAfterFrom,
        datasetAfterFrom_expandIns]; rfl
    have hst_eq : ∀ r, F.reduceDupInsertToDelNonelem.stateBefore r ops t =
        F.stateBefore r (expandIns ops) p := fun r ↦ by
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    have hsnd := (condProb_le_iff _ _ _).mp
      (hF.soundness (expandIns ops) hex_hops p x hget (by rwa [hds]))
    have hL : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.queryAnsAt r ops t x = true ∧
          F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.queryAnsAt r (expandIns ops) p x = true ∧
          F.stateBefore r (expandIns ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      change ((F.query r (F.reduceDupInsertToDelNonelem.stateBefore r ops t) x).2 = true ∧ _) ↔ _
      rw [hst_eq r]; rfl
    have hR : unifProb (fun r ↦ F.reduceDupInsertToDelNonelem.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandIns ops) p ≠ none) :=
      unifProb_congr fun r ↦ by rw [hst_eq r]; rfl
    rw [hL, hR]
    exact hsnd

/-- Claim `claim:reductions`, direction 2 (`main.tex:524-531` & Footnote 5): any dynamic filter
supporting duplicate insertions at capacity `n + 1` (`IsNoDelNonelemUNSeq u (n + 1)`) reduces to a
dynamic filter supporting all `(u, n)`-sequences (including deletions of nonelements), with failure
probability at most `2 * pFail`, identical `epsPos`, and identical space. -/
theorem reduceDelNonelemToDupInsert_isDynamicFilter {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDelNonelemUNSeq u (n + 1)) pFail epsPos) :
    F.reduceDelNonelemToDupInsert.IsDynamicFilter n (2 * pFail) epsPos := by
  rw [DynamicFilter.isDynamicFilter_iff]
  have hst : ∀ r ops, F.reduceDelNonelemToDupInsert.stateAfter r ops =
      F.stateAfter r (expandDel ops) := fun r ops ↦ stateAfterFrom_reduceDel F r none ops
  have hpos_split : ∀ {ops : List (Op u)} {t : ℕ} {op : Op u}, ops[t]? = some op →
      let p := (expandDel (ops.take t)).length
      expandDel ops = expandDel (ops.take t) ++ expandDelOp op ++ expandDel (ops.drop (t + 1)) ∧
      (expandDel ops).take p = expandDel (ops.take t) := by
    intro ops t op hop
    have hsp := list_split_at_getElem? hop
    have hex : expandDel ops =
        expandDel (ops.take t) ++ expandDelOp op ++ expandDel (ops.drop (t + 1)) := by
      conv_lhs => rw [hsp]
      simp [expandDel, List.flatMap_append]
    refine ⟨hex, ?_⟩
    rw [hex, List.append_assoc, List.take_left]
  refine ⟨by linarith [hF.pFail_nonneg], hF.epsPos_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- init_ne_fail
    intro ops hops t hop r
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget : (expandDel ops)[p]? = some .init := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
    exact hF.init_ne_fail (expandDel ops) (isNoDelNonelemUNSeq_expandDel hops) p hget r
  · -- fail_sink
    intro ops hops t op hop hne r hprev
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
    cases op with
    | init => exact absurd rfl hne
    | insert x =>
      have hget : (expandDel ops)[p]? = some (.insert x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
        rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
          Option.toList_some]
        simp [expandDel, List.flatMap_append, expandDelOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
      exact hF.fail_sink (expandDel ops) hex_hops p (.insert x) hget (by simp) r hprev
    | delete x =>
      have hget1 : (expandDel ops)[p]? = some (.insert x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hget2 : (expandDel ops)[p + 1]? = some (.delete x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right (by omega),
          show p + 1 - p = 1 by omega]; rfl
      have hmid : F.stateAt r (expandDel ops) p = none :=
        hF.fail_sink (expandDel ops) hex_hops p (.insert x) hget1 (by simp) r hprev
      have hfin : F.stateAt r (expandDel ops) (p + 1) = none :=
        hF.fail_sink (expandDel ops) hex_hops (p + 1) (.delete x) hget2 (by simp) r hmid
      have htake2 : (expandDel ops).take (p + 2) = expandDel (ops.take (t + 1)) := by
        rw [List.take_add_one, hget2, Option.toList_some, List.take_add_one, hget1,
          Option.toList_some, htake, List.take_add_one, hop, Option.toList_some]
        simp [expandDel, List.flatMap_append, expandDelOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake2]
      exact hfin
    | query x =>
      have hget : (expandDel ops)[p]? = some (.query x) := by
        rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
        rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
          Option.toList_some]
        simp [expandDel, List.flatMap_append, expandDelOp]
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
      exact hF.fail_sink (expandDel ops) hex_hops p (.query x) hget (by simp) r hprev
  · -- insert_fail_le
    intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget : (expandDel ops)[p]? = some (.insert x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    have h1 := (condProb_le_iff _ _ _).mp (hF.insert_fail_le (expandDel ops) hex_hops p x hget)
    have hL : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateAt r ops t = none ∧
          F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateAt r (expandDel ops) p = none ∧
          F.stateBefore r (expandDel ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateAt_eq_stateAfter_take, DynamicFilter.stateBefore_eq_stateAfter_take,
        hst, hst, ← htake1, ← htake]; rfl
    have hR : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandDel ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    rw [hL, hR]
    have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
    have hprob_nn : 0 ≤ unifProb (fun r ↦ F.stateBefore r (expandDel ops) p ≠ none) :=
      unifProb_nonneg _
    nlinarith
  · -- delete_fail_le
    intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget1 : (expandDel ops)[p]? = some (.insert x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hget2 : (expandDel ops)[p + 1]? = some (.delete x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right (by omega),
        show p + 1 - p = 1 by omega]; rfl
    have htake2 : (expandDel ops).take (p + 2) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget2, Option.toList_some, List.take_add_one, hget1,
        Option.toList_some, htake, List.take_add_one, hop, Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    have h1 := (condProb_le_iff _ _ _).mp (hF.insert_fail_le (expandDel ops) hex_hops p x hget1)
    have h2 := (condProb_le_iff _ _ _).mp
      (hF.delete_fail_le (expandDel ops) hex_hops (p + 1) x hget2)
    have hmid_le : unifProb (fun r ↦ F.stateBefore r (expandDel ops) (p + 1) ≠ none) ≤
        unifProb (fun r ↦ F.stateBefore r (expandDel ops) p ≠ none) := by
      refine unifProb_mono fun r hr hprev ↦ hr ?_
      exact hF.fail_sink (expandDel ops) hex_hops p (.insert x) hget1 (by simp) r hprev
    have hsplit : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateAt r ops t = none ∧
          F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) ≤
        unifProb (fun r ↦ F.stateAt r (expandDel ops) p = none ∧
          F.stateBefore r (expandDel ops) p ≠ none) +
        unifProb (fun r ↦ F.stateAt r (expandDel ops) (p + 1) = none ∧
          F.stateBefore r (expandDel ops) (p + 1) ≠ none) := by
      calc unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateAt r ops t = none ∧
              F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none)
          ≤ unifProb (fun r ↦
              (F.stateAt r (expandDel ops) p = none ∧ F.stateBefore r (expandDel ops) p ≠ none) ∨
              (F.stateAt r (expandDel ops) (p + 1) = none ∧
                F.stateBefore r (expandDel ops) (p + 1) ≠ none)) := by
            refine unifProb_mono fun r ⟨hfin, hprev⟩ ↦ ?_
            rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake2] at hfin
            rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
            by_cases hmid : F.stateAt r (expandDel ops) p = none
            · exact Or.inl ⟨hmid, hprev⟩
            · exact Or.inr ⟨hfin, hmid⟩
        _ ≤ _ := unifProb_or_le _ _
    have hprev_eq : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandDel ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    rw [hprev_eq]
    have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
    nlinarith
  · -- query_no_fail
    intro ops hops t x hop r hprev
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget : (expandDel ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    rw [DynamicFilter.stateAt_eq_stateAfter_take, hst, ← htake1]
    rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake] at hprev
    exact hF.query_no_fail (expandDel ops) hex_hops p x hget r hprev
  · -- completeness
    intro ops hops t x hop r hcond
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget : (expandDel ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    have hds : datasetAt (expandDel ops) p = datasetAt ops t := by
      rw [datasetAt_eq_datasetAfter_take, htake1, datasetAfter_eq_datasetAfterFrom,
        datasetAfterFrom_expandDel]; rfl
    have hst_eq : F.reduceDelNonelemToDupInsert.stateBefore r ops t =
        F.stateBefore r (expandDel ops) p := by
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    change (F.query r (F.reduceDelNonelemToDupInsert.stateBefore r ops t) x).2 = true
    rw [hst_eq]
    refine hF.completeness (expandDel ops) hex_hops p x hget r ?_
    rw [hds, ← hst_eq]
    exact hcond
  · -- soundness
    intro ops hops t x hop hx
    refine (condProb_le_iff _ _ _).mpr ?_
    have hex_hops := isNoDelNonelemUNSeq_expandDel hops
    obtain ⟨hex, htake⟩ := hpos_split hop
    set p := (expandDel (ops.take t)).length
    have hget : (expandDel ops)[p]? = some (.query x) := by
      rw [hex, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have htake1 : (expandDel ops).take (p + 1) = expandDel (ops.take (t + 1)) := by
      rw [List.take_add_one, hget, Option.toList_some, htake, List.take_add_one, hop,
        Option.toList_some]
      simp [expandDel, List.flatMap_append, expandDelOp]
    have hds : datasetAt (expandDel ops) p = datasetAt ops t := by
      rw [datasetAt_eq_datasetAfter_take, htake1, datasetAfter_eq_datasetAfterFrom,
        datasetAfterFrom_expandDel]; rfl
    have hst_eq : ∀ r, F.reduceDelNonelemToDupInsert.stateBefore r ops t =
        F.stateBefore r (expandDel ops) p := fun r ↦ by
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst, ← htake]; rfl
    have hsnd := (condProb_le_iff _ _ _).mp
      (hF.soundness (expandDel ops) hex_hops p x hget (by rwa [hds]))
    have hL : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.queryAnsAt r ops t x = true ∧
          F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.queryAnsAt r (expandDel ops) p x = true ∧
          F.stateBefore r (expandDel ops) p ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      change ((F.query r (F.reduceDelNonelemToDupInsert.stateBefore r ops t) x).2 = true ∧ _) ↔ _
      rw [hst_eq r]; rfl
    have hR : unifProb (fun r ↦ F.reduceDelNonelemToDupInsert.stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (expandDel ops) p ≠ none) :=
      unifProb_congr fun r ↦ by rw [hst_eq r]; rfl
    rw [hL, hR]
    exact hsnd

end Papers.arxiv_2412_19249
