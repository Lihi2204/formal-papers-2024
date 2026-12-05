module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-!
# Tree Representation Vectors and Occurrence Indices

This module formalizes Definition 1 and the occurrence-index
invariants of Chauve, Colijn, and Zhang, *A Vector Representation for Phylogenetic Trees*
(`arXiv:2405.07110v1`):

1. **Occurrence indices and indicator**: `firstIdx`, `secondIdx`, and `occAt v j ∈ {1, 2}`
   distinguishing the first (`1`) and second (`2`) occurrences of each taxon in a vector `v`.
2. **Tree representation vectors (`Definition 1`)**: `IsTreeRepresentation n v` and the bundled
   type `TreeRepresentation n`, capturing length-`2n` vectors over `{1, ..., n}` in which each
   taxon occurs twice, `v₁ = 1`, the first occurrence of `i > 1` precedes the second occurrence
   of `i - 1`, and the second occurrence of `i > 1` follows the second occurrence of `i - 1`.
3. **Position bounds**: strict monotonicity `secondIdx_mono`, the lower bound
   `two_mul_le_secondIdx` (`2k ≤ secondIdx v.1 k`, i.e. `p_k ≥ 2k + 1` in 1-based indexing), and
   `secondIdx_last` (`secondIdx v.1 n = 2n - 1`).

## Main declarations

- `firstIdx`, `secondIdx`, `occAt`: 0-based first/second occurrence indices and occurrence type.
- `IsTreeRepresentation`, `TreeRepresentation`: tree representation predicate and bundled type.
- `TreeRepresentation.secondIdx_mono`, `TreeRepresentation.two_mul_le_secondIdx`,
  `TreeRepresentation.secondIdx_last`: occurrence-position bounds.

## Source correspondence

- `results.tex`:
  - `\label{def:representation}`: `IsTreeRepresentation`, `TreeRepresentation`.
  - Decoding Algorithm step 1: `occAt`.
  - `\label{prop:HOP_properties}`(3) bound `p_k ≥ 2k + 1`:
    `TreeRepresentation.two_mul_le_secondIdx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 1. Occurrence Indices and Occurrence Indicator -/

section OccurrenceIndices

/-- First (0-based) index of `x` in `v`, returning `v.length` if `x ∉ v`. -/
def firstIdx (v : List ℕ) (x : ℕ) : ℕ :=
  v.idxOf x

/-- Second (0-based) index of `x` in `v`, returning `v.length` if `x` occurs fewer than twice. -/
def secondIdx (v : List ℕ) (x : ℕ) : ℕ :=
  let i := firstIdx v x
  i + 1 + (v.drop (i + 1)).idxOf x

/-- Occurrence indicator `o(j) ∈ {1, 2}` (`1` for first occurrence, `2` for second occurrence, `0`
otherwise) at 0-based position `j` of `v`. -/
def occAt (v : List ℕ) (j : ℕ) : ℕ :=
  match v[j]? with
  | none => 0
  | some x =>
    if firstIdx v x = j then 1
    else if secondIdx v x = j then 2
    else 0

theorem firstIdx_def (v : List ℕ) (x : ℕ) : firstIdx v x = v.idxOf x := rfl

theorem secondIdx_def (v : List ℕ) (x : ℕ) :
    secondIdx v x = let i := firstIdx v x; i + 1 + (v.drop (i + 1)).idxOf x := rfl

theorem occAt_def (v : List ℕ) (j : ℕ) :
    occAt v j = match v[j]? with
      | none => 0
      | some x => if firstIdx v x = j then 1 else if secondIdx v x = j then 2 else 0 := rfl

theorem firstIdx_lt_length {v : List ℕ} {x : ℕ} (hx : x ∈ v) : firstIdx v x < v.length :=
  List.idxOf_lt_length_of_mem hx

theorem getElem_firstIdx {v : List ℕ} {x : ℕ} (hx : x ∈ v) :
    v[firstIdx v x]'(firstIdx_lt_length hx) = x :=
  List.getElem_idxOf (firstIdx_lt_length hx)

theorem firstIdx_le_of_getElem {v : List ℕ} {j : ℕ} (hj : j < v.length) :
    firstIdx v v[j] ≤ j := by
  induction v generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp [firstIdx]
    | succ k =>
      simp only [List.getElem_cons_succ, firstIdx, List.idxOf_cons]
      split_ifs
      · omega
      · have hih := ih (by simp at hj; omega)
        dsimp [firstIdx] at hih
        omega

theorem two_le_count_of_getElem_eq {l : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < l.length)
    (heq : l[i] = l[j]) : 2 ≤ l.count l[j] := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < t.length := by simp at hj; omega
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
        simp only [List.count_cons, heq, beq_self_eq_true, ↓reduceIte]
        have hmem : t[j']'hj' ∈ t := List.getElem_mem hj'
        have hpos := List.count_pos_iff.mpr hmem
        omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at heq ⊢
        rw [List.count_cons]
        have hih := ih (by omega) hj' heq
        omega

theorem three_le_count_of_getElem_eq {l : List ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k < l.length) (heq1 : l[i] = l[k]) (heq2 : l[j] = l[k]) :
    3 ≤ l.count l[k] := by
  induction l generalizing i j k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq1 heq2 ⊢
          simp only [List.count_cons, heq1, beq_self_eq_true, ↓reduceIte]
          have h2 := two_le_count_of_getElem_eq (by omega) (by simp at hk; omega) heq2
          omega
        | succ i' =>
          simp only [List.getElem_cons_succ] at heq1 heq2 ⊢
          rw [List.count_cons]
          have hih := ih (by omega) (by omega) (by simp at hk; omega) heq1 heq2
          omega

theorem secondIdx_lt_length_of_two_le_count {v : List ℕ} {x : ℕ} (hc : 2 ≤ v.count x) :
    secondIdx v x < v.length := by
  have hx : x ∈ v := List.count_pos_iff.mp (by omega)
  have h1 : firstIdx v x < v.length := firstIdx_lt_length hx
  have hsplit : v = v.take (firstIdx v x + 1) ++ v.drop (firstIdx v x + 1) :=
    (List.take_append_drop _ _).symm
  have hcount_take : (v.take (firstIdx v x + 1)).count x = 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some, List.count_append,
      getElem_firstIdx hx, List.count_singleton_self]
    have hnotmem : x ∉ v.take (firstIdx v x) := fun hmem ↦ by
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, hk, hkeq⟩ := hmem
      simp only [List.length_take, Nat.lt_min] at hk
      rw [List.getElem_take] at hkeq
      have hle : firstIdx v x ≤ k := by
        rw [← hkeq]
        exact firstIdx_le_of_getElem hk.2
      omega
    rw [List.count_eq_zero.mpr hnotmem]
  have hcount_drop : 1 ≤ (v.drop (firstIdx v x + 1)).count x := by
    have hsum : v.count x =
        (v.take (firstIdx v x + 1)).count x + (v.drop (firstIdx v x + 1)).count x := by
      conv_lhs => rw [hsplit, List.count_append]
    omega
  have hx_drop : x ∈ v.drop (firstIdx v x + 1) := List.count_pos_iff.mp (by omega)
  have hidx_drop : (v.drop (firstIdx v x + 1)).idxOf x < (v.drop (firstIdx v x + 1)).length :=
    List.idxOf_lt_length_of_mem hx_drop
  rw [List.length_drop] at hidx_drop
  dsimp only [secondIdx]
  omega

theorem getElem_secondIdx {v : List ℕ} {x : ℕ} (hc : 2 ≤ v.count x) :
    v[secondIdx v x]'(secondIdx_lt_length_of_two_le_count hc) = x := by
  have h2 : secondIdx v x < v.length := secondIdx_lt_length_of_two_le_count hc
  have hidx_drop : (v.drop (firstIdx v x + 1)).idxOf x < (v.drop (firstIdx v x + 1)).length := by
    rw [List.length_drop]
    dsimp only [secondIdx] at h2
    omega
  have hget := List.getElem_idxOf hidx_drop
  rw [List.getElem_drop] at hget
  exact hget

theorem firstIdx_lt_secondIdx (v : List ℕ) (x : ℕ) : firstIdx v x < secondIdx v x := by
  dsimp only [secondIdx]
  omega

theorem occAt_firstIdx {v : List ℕ} {x : ℕ} (hx : x ∈ v) :
    occAt v (firstIdx v x) = 1 := by
  have h1 := firstIdx_lt_length hx
  dsimp only [occAt]
  rw [List.getElem?_eq_getElem h1]
  simp [getElem_firstIdx hx]

theorem occAt_secondIdx {v : List ℕ} {x : ℕ} (hc : 2 ≤ v.count x) :
    occAt v (secondIdx v x) = 2 := by
  have h2 := secondIdx_lt_length_of_two_le_count hc
  have hne : firstIdx v x ≠ secondIdx v x := Nat.ne_of_lt (firstIdx_lt_secondIdx v x)
  dsimp only [occAt]
  rw [List.getElem?_eq_getElem h2]
  simp [getElem_secondIdx hc, hne]

theorem firstIdx_append_of_not_mem {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∉ l₁) :
    firstIdx (l₁ ++ l₂) x = l₁.length + firstIdx l₂ x := by
  simp [firstIdx, List.idxOf_append, hx, Nat.add_comm]

theorem firstIdx_append_of_mem {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∈ l₁) :
    firstIdx (l₁ ++ l₂) x = firstIdx l₁ x := by
  simp [firstIdx, List.idxOf_append, hx]

theorem secondIdx_append_of_not_mem {l₁ l₂ : List ℕ} {x : ℕ} (hx : x ∉ l₁) :
    secondIdx (l₁ ++ l₂) x = l₁.length + secondIdx l₂ x := by
  dsimp only [secondIdx]
  rw [firstIdx_append_of_not_mem hx]
  have hdrop : (l₁ ++ l₂).drop (l₁.length + firstIdx l₂ x + 1) =
      l₂.drop (firstIdx l₂ x + 1) := by
    rw [List.drop_append]
    have hnil : l₁.drop (l₁.length + firstIdx l₂ x + 1) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hnil, List.nil_append]
    congr 1
    omega
  rw [hdrop]
  omega

theorem secondIdx_append_of_count_eq_one {l₁ l₂ : List ℕ} {x : ℕ} (hc : l₁.count x = 1) :
    secondIdx (l₁ ++ l₂) x = l₁.length + firstIdx l₂ x := by
  have hx1 : x ∈ l₁ := List.count_pos_iff.mp (by omega)
  have hf1 : firstIdx l₁ x < l₁.length := firstIdx_lt_length hx1
  dsimp only [secondIdx]
  rw [firstIdx_append_of_mem hx1]
  have hdrop : (l₁ ++ l₂).drop (firstIdx l₁ x + 1) = l₁.drop (firstIdx l₁ x + 1) ++ l₂ :=
    List.drop_append_of_le_length (by omega)
  have hnot_drop : x ∉ l₁.drop (firstIdx l₁ x + 1) := by
    intro hmem
    have hsplit : l₁ = l₁.take (firstIdx l₁ x + 1) ++ l₁.drop (firstIdx l₁ x + 1) :=
      (List.take_append_drop _ _).symm
    have hcnt_take : 1 ≤ (l₁.take (firstIdx l₁ x + 1)).count x := by
      have hmem_take : x ∈ l₁.take (firstIdx l₁ x + 1) := by
        rw [List.mem_iff_getElem]
        exact ⟨firstIdx l₁ x, by simp; omega, by simp [getElem_firstIdx hx1]⟩
      exact List.count_pos_iff.mpr hmem_take
    have hcnt_drop : 1 ≤ (l₁.drop (firstIdx l₁ x + 1)).count x := List.count_pos_iff.mpr hmem
    have hsum : l₁.count x =
        (l₁.take (firstIdx l₁ x + 1)).count x + (l₁.drop (firstIdx l₁ x + 1)).count x := by
      conv_lhs => rw [hsplit, List.count_append]
    omega
  rw [hdrop, List.idxOf_append, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_drop),
    List.length_drop]
  dsimp only [firstIdx] at hf1 ⊢
  omega

theorem occAt_eq_one_or_two {v : List ℕ} (hcount : ∀ x ∈ v, v.count x = 2)
    {j : ℕ} (hj : j < v.length) :
    occAt v j = 1 ∨ occAt v j = 2 := by
  have hx : v[j] ∈ v := List.getElem_mem hj
  have hc : v.count v[j] = 2 := hcount v[j] hx
  by_cases h1 : firstIdx v v[j] = j
  · left
    rw [← h1]
    exact occAt_firstIdx hx
  · right
    have hle1 : firstIdx v v[j] < j :=
      Nat.lt_of_le_of_ne (firstIdx_le_of_getElem hj) h1
    have h2lt : secondIdx v v[j] < v.length :=
      secondIdx_lt_length_of_two_le_count (by omega)
    have hle2 : secondIdx v v[j] ≤ j := by
      have hdrop_mem : v[j] ∈ v.drop (firstIdx v v[j] + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j - (firstIdx v v[j] + 1), ?_, ?_⟩
        · rw [List.length_drop]; omega
        · rw [List.getElem_drop]
          congr 1; omega
      have hidx_le : (v.drop (firstIdx v v[j] + 1)).idxOf v[j] ≤ j - (firstIdx v v[j] + 1) := by
        have hpos : j - (firstIdx v v[j] + 1) < (v.drop (firstIdx v v[j] + 1)).length := by
          rw [List.length_drop]; omega
        have heq : (v.drop (firstIdx v v[j] + 1))[j - (firstIdx v v[j] + 1)] = v[j] := by
          rw [List.getElem_drop]; congr 1; omega
        have hle' := firstIdx_le_of_getElem hpos
        rw [firstIdx_def, heq] at hle'
        exact hle'
      dsimp only [secondIdx]
      omega
    have heq2 : secondIdx v v[j] = j := by
      by_contra hne2
      have hlt2 : secondIdx v v[j] < j := Nat.lt_of_le_of_ne hle2 hne2
      have hthree := three_le_count_of_getElem_eq
        (i := firstIdx v v[j]) (j := secondIdx v v[j]) (k := j)
        (firstIdx_lt_secondIdx v v[j]) hlt2 hj
        (getElem_firstIdx hx) (getElem_secondIdx (by omega))
      omega
    rw [← heq2]
    exact occAt_secondIdx (by omega)

end OccurrenceIndices

/-! ### 2. Tree Representation Vectors (Definition 1) -/

section TreeRepresentationDef

/-- Predicate characterizing valid vector representations `v` of rooted phylogenetic trees on
`X = {1, ..., n}` (`Definition 1` of `arXiv:2405.07110v1`):
1. `v` has length `2 * n` and every `i ∈ {1, ..., n}` appears twice in `v`;
2. `v[0]? = some 1` (`v₁ = 1`);
3. for every `2 ≤ i ≤ n`, the first occurrence of `i` precedes the second occurrence of `i - 1`;
4. for every `2 ≤ i ≤ n`, the second occurrence of `i` follows the second occurrence of `i - 1`. -/
def IsTreeRepresentation (n : ℕ) (v : List ℕ) : Prop :=
  v.length = 2 * n ∧
  (∀ i, 1 ≤ i → i ≤ n → v.count i = 2) ∧
  v[0]? = some 1 ∧
  (∀ i, 2 ≤ i → i ≤ n → firstIdx v i < secondIdx v (i - 1)) ∧
  (∀ i, 2 ≤ i → i ≤ n → secondIdx v (i - 1) < secondIdx v i)

theorem isTreeRepresentation_def (n : ℕ) (v : List ℕ) :
    IsTreeRepresentation n v ↔
      v.length = 2 * n ∧
      (∀ i, 1 ≤ i → i ≤ n → v.count i = 2) ∧
      v[0]? = some 1 ∧
      (∀ i, 2 ≤ i → i ≤ n → firstIdx v i < secondIdx v (i - 1)) ∧
      (∀ i, 2 ≤ i → i ≤ n → secondIdx v (i - 1) < secondIdx v i) :=
  Iff.rfl

/-- The type of valid tree representation vectors on `n` taxa `{1, ..., n}`. -/
def TreeRepresentation (n : ℕ) : Type :=
  {v : List ℕ // IsTreeRepresentation n v}

namespace TreeRepresentation

instance instDecidableEq (n : ℕ) : DecidableEq (TreeRepresentation n) :=
  inferInstanceAs (DecidableEq {v : List ℕ // IsTreeRepresentation n v})

@[ext]
theorem ext {n : ℕ} {u v : TreeRepresentation n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

theorem length_eq {n : ℕ} (v : TreeRepresentation n) : v.1.length = 2 * n := v.2.1

theorem count_eq_two {n : ℕ} (v : TreeRepresentation n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    v.1.count i = 2 := v.2.2.1 i hi1 hin

theorem head?_eq_some_one {n : ℕ} (v : TreeRepresentation n) : v.1[0]? = some 1 := v.2.2.2.1

theorem firstIdx_lt_secondIdx_pred {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n) :
    firstIdx v.1 i < secondIdx v.1 (i - 1) := v.2.2.2.2.1 i hi2 hin

theorem secondIdx_pred_lt_secondIdx {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n) :
    secondIdx v.1 (i - 1) < secondIdx v.1 i := v.2.2.2.2.2 i hi2 hin

theorem pos_of_nonempty {n : ℕ} (v : TreeRepresentation n) : 1 ≤ n := by
  have hlen := v.length_eq
  have h0 := v.head?_eq_some_one
  cases n with
  | zero =>
    have hnil : v.1 = [] := List.length_eq_zero_iff.mp hlen
    rw [hnil] at h0
    simp at h0
  | succ m => omega

private theorem filter_in_range_split (m : ℕ) (l : List ℕ) :
    (l.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ m + 1))).length =
      (l.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ m))).length +
      (l.filter (fun x ↦ decide (x = m + 1))).length := by
  induction l with
  | nil => rfl
  | cons a t iht =>
    simp only [List.filter_cons, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at iht ⊢
    split_ifs <;> simp only [List.length_cons, iht] <;> omega

private theorem filter_in_range_length_ge (k : ℕ) (l : List ℕ)
    (hc : ∀ i, 1 ≤ i → i ≤ k → 2 ≤ l.count i) :
    2 * k ≤ (l.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ k))).length := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [filter_in_range_split]
    have hih := ih (fun i hi1 him ↦ hc i hi1 (by omega))
    have hcnt_eq : (l.filter (fun x ↦ decide (x = m + 1))).length = l.count (m + 1) := by
      rw [List.count_eq_length_filter]
      congr 1
    have hm1 := hc (m + 1) (by omega) le_rfl
    omega

private theorem filter_in_range_length (n : ℕ) (l : List ℕ)
    (hc : ∀ i, 1 ≤ i → i ≤ n → l.count i = 2) :
    (l.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ n))).length = 2 * n := by
  induction n with
  | zero =>
    induction l with
    | nil => rfl
    | cons a t iht =>
      rw [List.filter_cons]
      simp only [decide_eq_true_eq]
      split_ifs
      · omega
      · exact iht (fun i hi1 hi0 ↦ absurd (Nat.le_trans hi1 hi0) (by omega))
  | succ m ih =>
    rw [filter_in_range_split, ih (fun i hi1 him ↦ hc i hi1 (by omega))]
    have hcnt_eq : (l.filter (fun x ↦ decide (x = m + 1))).length = l.count (m + 1) := by
      rw [List.count_eq_length_filter]
      congr 1
    rw [hcnt_eq, hc (m + 1) (by omega) le_rfl]
    omega

theorem mem_iff {n : ℕ} (v : TreeRepresentation n) {x : ℕ} :
    x ∈ v.1 ↔ 1 ≤ x ∧ x ≤ n := by
  constructor
  · intro hx
    have hflen := filter_in_range_length n v.1 (fun i hi1 hin ↦ v.count_eq_two hi1 hin)
    rw [← v.length_eq] at hflen
    have hfeq : v.1.filter (fun y ↦ decide (1 ≤ y ∧ y ≤ n)) = v.1 :=
      List.Sublist.eq_of_length List.filter_sublist hflen
    rw [← hfeq, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  · rintro ⟨hx1, hxn⟩
    exact List.count_pos_iff.mp (by rw [v.count_eq_two hx1 hxn]; omega)

theorem count_eq_two_of_mem {n : ℕ} (v : TreeRepresentation n) {x : ℕ} (hx : x ∈ v.1) :
    v.1.count x = 2 := by
  obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp hx
  exact v.count_eq_two hx1 hxn

theorem perm_double_range {n : ℕ} (v : TreeRepresentation n) :
    v.1.Perm (List.range' 1 n ++ List.range' 1 n) := by
  rw [List.perm_iff_count]
  intro a
  rw [List.count_append]
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · have hmem : a ∈ List.range' 1 n := by rw [List.mem_range'_1]; omega
    rw [v.count_eq_two ha.1 ha.2, List.count_eq_one_of_mem List.nodup_range' hmem]
  · have hnotv : a ∉ v.1 := fun h ↦ ha ((v.mem_iff).mp h)
    have hnotr : a ∉ List.range' 1 n := fun h ↦ by
      rw [List.mem_range'_1] at h; omega
    rw [List.count_eq_zero.mpr hnotv, List.count_eq_zero.mpr hnotr]

theorem secondIdx_mono {n : ℕ} (v : TreeRepresentation n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    secondIdx v.1 i < secondIdx v.1 j := by
  induction j, hij using Nat.le_induction with
  | base =>
    simpa using v.secondIdx_pred_lt_secondIdx (by omega) hjn
  | succ m hm ih =>
    have hlt := ih (by omega)
    have hstep := v.secondIdx_pred_lt_secondIdx (i := m + 1) (by omega) hjn
    simp only [Nat.add_sub_cancel] at hstep
    exact Nat.lt_trans hlt hstep

theorem secondIdx_ge {n : ℕ} (v : TreeRepresentation n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    2 * i - 1 ≤ secondIdx v.1 i := by
  let pref := v.1.take (secondIdx v.1 i + 1)
  have hsi_lt : secondIdx v.1 i < v.1.length :=
    secondIdx_lt_length_of_two_le_count (by rw [v.count_eq_two hi1 hin])
  have hpref_len : pref.length = secondIdx v.1 i + 1 := by
    simp [pref, Nat.min_eq_left (Nat.succ_le_of_lt hsi_lt)]
  have hcnt_le : ∀ j, 1 ≤ j → j ≤ i → 2 ≤ pref.count j := by
    intro j hj1 hji
    have hcj : 2 ≤ v.1.count j := by rw [v.count_eq_two hj1 (by omega)]
    have hsj_le : secondIdx v.1 j ≤ secondIdx v.1 i := by
      by_cases heq : j = i
      · subst heq; exact le_rfl
      · exact Nat.le_of_lt (v.secondIdx_mono hj1 (by omega) hin)
    have hfj_lt : firstIdx v.1 j < secondIdx v.1 j := firstIdx_lt_secondIdx v.1 j
    have hs_lt : secondIdx v.1 j < pref.length := by omega
    have hget_s : pref[secondIdx v.1 j] = j := by
      rw [List.getElem_take]
      exact getElem_secondIdx hcj
    have hget_f : pref[firstIdx v.1 j]'(by omega) = j := by
      rw [List.getElem_take]
      exact getElem_firstIdx ((v.mem_iff).mpr ⟨hj1, by omega⟩)
    rw [← hget_s]
    exact two_le_count_of_getElem_eq hfj_lt hs_lt (hget_f.trans hget_s.symm)
  have hge := filter_in_range_length_ge i pref hcnt_le
  have hfle : (pref.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ i))).length ≤ pref.length :=
    List.Sublist.length_le List.filter_sublist
  omega

/-- For `1 ≤ k ≤ n - 1`, the 0-based index of the second occurrence of `k` is at least `2 * k`
(i.e. `p_k ≥ 2k + 1` in 1-based indexing, `results.tex` line 213). -/
theorem two_mul_le_secondIdx {n : ℕ} (v : TreeRepresentation n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    2 * k ≤ secondIdx v.1 k := by
  let pref := v.1.take (secondIdx v.1 k + 1)
  have hsk_lt : secondIdx v.1 k < v.1.length :=
    secondIdx_lt_length_of_two_le_count (by rw [v.count_eq_two hk1 (by omega)])
  have hpref_len : pref.length = secondIdx v.1 k + 1 := by
    simp [pref, Nat.min_eq_left (Nat.succ_le_of_lt hsk_lt)]
  have hfk1 : firstIdx v.1 (k + 1) < secondIdx v.1 k := by
    simpa using v.firstIdx_lt_secondIdx_pred (i := k + 1) (by omega) hkn
  have hcnt_le : ∀ j, 1 ≤ j → j ≤ k → 2 ≤ pref.count j := by
    intro j hj1 hjk
    have hcj : 2 ≤ v.1.count j := by rw [v.count_eq_two hj1 (by omega)]
    have hsj_le : secondIdx v.1 j ≤ secondIdx v.1 k := by
      by_cases heq : j = k
      · subst heq; exact le_rfl
      · exact Nat.le_of_lt (v.secondIdx_mono hj1 (by omega) (by omega))
    have hfj_lt : firstIdx v.1 j < secondIdx v.1 j := firstIdx_lt_secondIdx v.1 j
    have hs_lt : secondIdx v.1 j < pref.length := by omega
    have hget_s : pref[secondIdx v.1 j] = j := by
      rw [List.getElem_take]
      exact getElem_secondIdx hcj
    have hget_f : pref[firstIdx v.1 j]'(by omega) = j := by
      rw [List.getElem_take]
      exact getElem_firstIdx ((v.mem_iff).mpr ⟨hj1, by omega⟩)
    rw [← hget_s]
    exact two_le_count_of_getElem_eq hfj_lt hs_lt (hget_f.trans hget_s.symm)
  have hge := filter_in_range_length_ge k pref hcnt_le
  have hmem_k1 : k + 1 ∈ pref.filter (fun x ↦ decide (x = k + 1)) := by
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨firstIdx v.1 (k + 1), by omega, ?_⟩
    rw [List.getElem_take]
    exact getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hkn⟩)
  have hpos_k1 : 1 ≤ (pref.filter (fun x ↦ decide (x = k + 1))).length :=
    List.length_pos_of_mem hmem_k1
  have hsplit := filter_in_range_split k pref
  have hsub : (pref.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ k + 1))).length ≤ pref.length :=
    List.Sublist.length_le List.filter_sublist
  omega

theorem secondIdx_last {n : ℕ} (v : TreeRepresentation n) :
    secondIdx v.1 n = 2 * n - 1 := by
  have hn := v.pos_of_nonempty
  have hge := v.secondIdx_ge (by omega) le_rfl
  have hlt := secondIdx_lt_length_of_two_le_count (by rw [v.count_eq_two (by omega) le_rfl])
  rw [v.length_eq] at hlt
  omega

theorem getElem_zero {n : ℕ} (v : TreeRepresentation n) :
    v.1[0]'(by rw [v.length_eq]; have := v.pos_of_nonempty; omega) = 1 := by
  have h0 := v.head?_eq_some_one
  have hlen : 0 < v.1.length := by rw [v.length_eq]; have := v.pos_of_nonempty; omega
  rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at h0
  exact h0

theorem firstIdx_one {n : ℕ} (v : TreeRepresentation n) : firstIdx v.1 1 = 0 := by
  have hlen : 0 < v.1.length := by rw [v.length_eq]; have := v.pos_of_nonempty; omega
  have hle := firstIdx_le_of_getElem hlen
  rw [v.getElem_zero] at hle
  omega

theorem firstIdx_lt_length' {n : ℕ} (v : TreeRepresentation n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    firstIdx v.1 i < 2 * n := by
  rw [← v.length_eq]
  exact firstIdx_lt_length ((v.mem_iff).mpr ⟨hi1, hin⟩)

theorem secondIdx_lt_length' {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    secondIdx v.1 i < 2 * n := by
  rw [← v.length_eq]
  exact secondIdx_lt_length_of_two_le_count (by rw [v.count_eq_two hi1 hin])

theorem eq_firstIdx_or_eq_secondIdx {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj : j < 2 * n) :
    let hj' : j < v.1.length := by rw [v.length_eq]; exact hj
    j = firstIdx v.1 v.1[j] ∨ j = secondIdx v.1 v.1[j] := by
  intro hj'
  have hocc := occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx) hj'
  dsimp only [occAt] at hocc
  rw [List.getElem?_eq_getElem hj'] at hocc
  dsimp only at hocc
  split_ifs at hocc with hf hs <;> simp at hocc <;> omega

theorem firstIdx_ne_secondIdx {n : ℕ} (v : TreeRepresentation n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    firstIdx v.1 i ≠ secondIdx v.1 j := by
  intro heq
  have h1 := occAt_firstIdx ((v.mem_iff).mpr ⟨hi1, hin⟩)
  have h2 := occAt_secondIdx (v := v.1) (x := j) (by rw [v.count_eq_two hj1 hjn])
  rw [heq, h2] at h1
  omega

end TreeRepresentation

end TreeRepresentationDef

end Papers.arxiv_2405_07110
