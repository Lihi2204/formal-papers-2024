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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeRepresentation

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The HOP Tree Rearrangement Operator

This module formalizes Section 3.2 of Chauve, Colijn, and Zhang,
*A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), under standard Lean
axioms:

1. **HOP rearrangement operator (`Definition 3` and Remark)**: `hopMove v j k` removes `v[j]`
   and inserts it immediately before 0-based position `k`; `IsValidHop v j k` requires `1 ≤ j`,
   `occAt v j = 1` (first occurrence of `v[j] > 1`), and `1 ≤ k ≤ secondIdx v (v[j] - 1)`.
   Trivial moves `(j, j)` and `(j, j + 1)` act as the identity (`hopMove_self`, `hopMove_succ`),
   and valid HOPs preserve `IsTreeRepresentation n` (`isTreeRepresentation_hopMove`).
2. **HOP space graph**: symmetric adjacency `HopAdj` and simple
   graph `hopGraph n : SimpleGraph (TreeRepresentation n)`.
3. **HOP as a special SPR (`\label{prop:HOP_properties}`(1))**: decoding `decodeTree` inverting
   `PhylogeneticTree.encodeVec`, subtree-prune-and-regraft relation `IsSPR`, theorem
   `hop_is_spr`, and verification of the concrete `Figure 2` example `1321254345 → 1213254345`.
4. **Connectivity (`\label{prop:HOP_properties}`(2))**: caterpillar vector `caterpillarRep`,
   reduction of every `v : TreeRepresentation n` in at most `n - 1` HOP steps, and
   `hopGraph_connected`.
5. **Neighborhood characterization and quadratic bounds (`\label{prop:HOP_properties}`(3))**:
exact neighborhood move set `validHopMoveSet` /
   `canonicalHopMoveSet` accounting for duplicate adjacent-swap pairs `(j, j + 2)` and
   `(j + 1, j)`, exact cardinality `hopNeighborhood_card_eq`, and quadratic bounds
   `(n - 2) ^ 2 ≤ (hopNeighborhood v).card ≤ (2 * n - 2) ^ 2`.

## Main declarations

- `hopMove`, `IsValidHop`, `isTreeRepresentation_hopMove`, `TreeRepresentation.hop`.
- `HopAdj`, `hopGraph`.
- `IsSPR`, `decodeTree`, `encodeVec_decodeTree`, `hop_is_spr`.
- `caterpillarRep`, `hopGraph_connected`.
- `validHopMoveSet`, `canonicalHopMoveSet`, `hopNeighborhood`, `hopNeighborhood_card_eq`,
  `hopNeighborhood_card_lower`, `hopNeighborhood_card_upper`.

## Source correspondence

- `results.tex` (`\label{ssec:HOP}`, lines 152–241):
  - `Definition 3` & Remark: `hopMove`, `IsValidHop`, `hopMove_self`, `hopMove_succ`.
  - `\label{prop:HOP_properties}`(1): `IsSPR`, `hop_is_spr`.
  - `\label{prop:HOP_properties}`(2): `caterpillarRep`, `hopGraph_connected`.
  - `\label{prop:HOP_properties}`(3) & `\label{eq:HOP_ngb}`: `validHopMoveSet`,
    `hopNeighborhood_card_eq`, `hopNeighborhood_card_lower`, `hopNeighborhood_card_upper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 1. The HOP Rearrangement Operator (Definition 3) -/

section HopDefinition

/-- Target insertion index in `v.eraseIdx j` when moving `v[j]` before original position `k`. -/
def hopTargetPos (j k : ℕ) : ℕ :=
  if k ≤ j then k else k - 1

/-- The HOP move `(j, k)` (0-based indices) removes `v[j]` and inserts it immediately before
original position `k` (`Definition 3`, `results.tex` line 180). -/
def hopMove (v : List ℕ) (j k : ℕ) : List ℕ :=
  let pos := hopTargetPos j k
  let w := v.eraseIdx j
  w.take pos ++ v[j]?.toList ++ w.drop pos

theorem hopMove_eq_of_lt {v : List ℕ} {j k : ℕ} (hj : j < v.length) :
    hopMove v j k =
      (v.eraseIdx j).take (hopTargetPos j k) ++ [v[j]] ++
        (v.eraseIdx j).drop (hopTargetPos j k) := by
  dsimp only [hopMove]; rw [List.getElem?_eq_getElem hj, Option.toList_some]

/-- Validity predicate for a HOP move `(j, k)` on `v`: `j` is a first-occurrence index with
`1 ≤ j < v.length`, and `1 ≤ k ≤ secondIdx v (v[j] - 1)` (`Definition 3`). -/
def IsValidHop (v : List ℕ) (j k : ℕ) : Prop :=
  1 ≤ j ∧ j < v.length ∧ occAt v j = 1 ∧ 1 ≤ k ∧ k ≤ secondIdx v (v.getD j 0 - 1)

theorem isValidHop_iff {v : List ℕ} {j k : ℕ} :
    IsValidHop v j k ↔
      ∃ (hj : j < v.length), 1 ≤ j ∧ occAt v j = 1 ∧ 1 ≤ k ∧ k ≤ secondIdx v (v[j] - 1) := by
  constructor
  · rintro ⟨hj1, hj, hocc, hk1, hk2⟩; refine ⟨hj, hj1, hocc, hk1, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hk2
  · rintro ⟨hj, hj1, hocc, hk1, hk2⟩; refine ⟨hj1, hj, hocc, hk1, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hk2

@[simp]
theorem hopMove_length (v : List ℕ) (j k : ℕ) : (hopMove v j k).length = v.length := by
  by_cases hj : j < v.length
  · rw [hopMove_eq_of_lt hj]; simp [List.length_eraseIdx_of_lt hj]; omega
  · dsimp only [hopMove]
    rw [List.getElem?_eq_none (by omega), Option.toList_none,
      List.eraseIdx_of_length_le (by omega)]; simp

theorem hopMove_perm (v : List ℕ) (j k : ℕ) : (hopMove v j k).Perm v := by
  by_cases hj : j < v.length
  · rw [hopMove_eq_of_lt hj, List.perm_iff_count]; intro a
    set pos := hopTargetPos j k; set w := v.eraseIdx j
    have hw_split : w = w.take pos ++ w.drop pos := (List.take_append_drop pos w).symm
    have hv_split : v = v.take j ++ v[j] :: v.drop (j + 1) := by
      have h1 := (List.take_append_drop j v).symm; rwa [List.drop_eq_getElem_cons hj] at h1
    simp only [List.count_append, List.count_singleton]
    have hcnt_w : w.count a = (w.take pos).count a + (w.drop pos).count a := by
      conv_lhs => rw [hw_split, List.count_append]
    have hcnt_v : v.count a =
        (v.take j).count a + (if v[j] == a then 1 else 0) + (v.drop (j + 1)).count a := by
      conv_lhs => rw [hv_split, List.count_append, List.count_cons]
      omega
    have hcnt_w2 : w.count a = (v.take j).count a + (v.drop (j + 1)).count a := by
      rw [show w = v.take j ++ v.drop (j + 1) from List.eraseIdx_eq_take_drop_succ v j,
        List.count_append]
    omega
  · dsimp only [hopMove]
    rw [List.getElem?_eq_none (by omega), Option.toList_none,
      List.eraseIdx_of_length_le (by omega)]; simp

theorem hopMove_self (v : List ℕ) (j : ℕ) : hopMove v j j = v := by
  by_cases hj : j < v.length
  · have hpos : hopTargetPos j j = j := ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)
    rw [hopMove_eq_of_lt hj, hpos, List.eraseIdx_eq_take_drop_succ]
    have hlen : (v.take j).length = j := by simp; omega
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen,
      Nat.sub_self, List.drop_zero, List.append_assoc, List.singleton_append,
      ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  · dsimp only [hopMove]
    rw [List.getElem?_eq_none (by omega), Option.toList_none,
      List.eraseIdx_of_length_le (by omega)]; simp

theorem hopMove_succ (v : List ℕ) (j : ℕ) : hopMove v j (j + 1) = v := by
  have hpos : hopTargetPos j (j + 1) = hopTargetPos j j := by
    dsimp only [hopTargetPos]; split_ifs <;> omega
  have heq : hopMove v j (j + 1) = hopMove v j j := by dsimp only [hopMove]; rw [hpos]
  rw [heq, hopMove_self]

theorem hopMove_swap_eq (v : List ℕ) {j : ℕ} (hj : j + 1 < v.length) :
    hopMove v j (j + 2) = hopMove v (j + 1) j := by
  have hj0 : j < v.length := by omega
  rw [hopMove_eq_of_lt hj0, hopMove_eq_of_lt hj]
  have hp1 : hopTargetPos j (j + 2) = j + 1 := by
    dsimp only [hopTargetPos]; rw [ite_eq_right_iff.mpr (by omega)]; omega
  have hp2 : hopTargetPos (j + 1) j = j := ite_eq_left_iff.mpr (by omega)
  have hlen : (v.take j).length = j := by simp; omega
  have hlen1 : (v.take (j + 1)).length = j + 1 := by simp; omega
  have h1 : (v.eraseIdx j).take (j + 1) = v.take j ++ [v[j + 1]] := by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append, hlen, List.take_of_length_le (by omega),
      show j + 1 - j = 1 by omega, List.drop_eq_getElem_cons hj, List.take_succ_cons,
      List.take_zero]
  have h2 : (v.eraseIdx j).drop (j + 1) = v.drop (j + 2) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.drop_append, hlen, List.drop_of_length_le (by omega),
      List.nil_append, List.drop_drop]; congr 1; omega
  have h3 : (v.eraseIdx (j + 1)).take j = v.take j := by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by simp; omega),
      List.take_take, Nat.min_eq_left (by omega)]
  have h4 : (v.eraseIdx (j + 1)).drop j = [v[j]] ++ v.drop (j + 2) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.drop_append, hlen1, show j - (j + 1) = 0 by omega,
      List.drop_zero, List.take_add_one, List.getElem?_eq_getElem hj0, Option.toList_some,
      List.drop_append, hlen, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self,
      List.drop_zero]
  rw [hp1, hp2, h1, h2, h3, h4]; simp

theorem eraseIdx_insert_eraseIdx (w : List ℕ) (x : ℕ) {pos : ℕ} (hpos : pos ≤ w.length) :
    (w.take pos ++ [x] ++ w.drop pos).eraseIdx pos = w := by
  have hlen : (w.take pos).length = pos := by simp [hpos]
  rw [List.eraseIdx_eq_take_drop_succ, List.append_assoc, List.take_append_of_le_length (by omega),
    List.take_take, Nat.min_self, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, hlen, show pos + 1 - pos = 1 by omega, List.singleton_append,
    List.drop_succ_cons, List.drop_zero, List.take_append_drop]

theorem eraseIdx_insert_getElem_self (w : List ℕ) (x : ℕ) {pos : ℕ} (hpos : pos ≤ w.length) :
    (w.take pos ++ [x] ++ w.drop pos)[pos]'(by simp [hpos]) = x := by
  have hle : (w.take pos).length ≤ pos := by rw [List.length_take]; exact Nat.min_le_left _ _
  rw [List.getElem_of_eq (List.append_assoc (w.take pos) [x] (w.drop pos)),
    List.getElem_append_right hle]
  simp [List.length_take, Nat.min_eq_left hpos]

theorem eraseIdx_insert_getElem_ne (w : List ℕ) (x : ℕ) {pos m : ℕ} (hpos : pos ≤ w.length)
    (hm : m < w.length + 1) (hne : m ≠ pos) :
    (w.take pos ++ [x] ++ w.drop pos)[m]'(by simp [hpos]; omega) =
      w[if m < pos then m else m - 1]'(by split_ifs <;> omega) := by
  have hlen : (w.take pos).length = pos := by simp [hpos]
  rw [List.getElem_of_eq (List.append_assoc (w.take pos) [x] (w.drop pos))]
  by_cases hlt : m < pos
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    congr 1; exact (ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)).symm
  · rw [List.getElem_append_right (by omega)]
    have hidx : m - (w.take pos).length = (m - pos - 1) + 1 := by omega
    simp only [hidx, List.singleton_append, List.getElem_cons_succ, List.getElem_drop]
    congr 1; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]; omega

theorem hopMove_inv_of_le {v : List ℕ} {j k : ℕ} (hj : j < v.length) (hk : k ≤ j) :
    hopMove (hopMove v j k) k (j + 1) = v := by
  have hk_len : k < (hopMove v j k).length := by rw [hopMove_length]; omega
  rw [hopMove_eq_of_lt hk_len]
  have hp1 : hopTargetPos j k = k := ite_eq_left_iff.mpr (fun h ↦ absurd hk h)
  have hp2 : hopTargetPos k (j + 1) = j := by
    dsimp only [hopTargetPos]; rw [ite_eq_right_iff.mpr (by omega)]; omega
  set w := v.eraseIdx j
  have hpos_le : k ≤ w.length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have hmove1 : hopMove v j k = w.take k ++ [v[j]] ++ w.drop k := by rw [hopMove_eq_of_lt hj, hp1]
  have hgetk : (hopMove v j k)[k]'hk_len = v[j] := by
    rw [List.getElem_of_eq hmove1]; exact eraseIdx_insert_getElem_self w v[j] hpos_le
  have herase : (hopMove v j k).eraseIdx k = w := by
    rw [hmove1]; exact eraseIdx_insert_eraseIdx w v[j] hpos_le
  have hlen : (v.take j).length = j := by simp; omega
  have htake : w.take j = v.take j := by
    dsimp only [w]; rw [List.eraseIdx_eq_take_drop_succ,
      List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
  have hdrop : w.drop j = v.drop (j + 1) := by
    dsimp only [w]; rw [List.eraseIdx_eq_take_drop_succ, List.drop_append, hlen,
      List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  rw [hp2, herase, hgetk, htake, hdrop, List.append_assoc, List.singleton_append,
    ← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem hopMove_inv_of_lt {v : List ℕ} {j k : ℕ} (hjk : j < k) (hk : k ≤ v.length) :
    hopMove (hopMove v j k) (k - 1) j = v := by
  have hj : j < v.length := by omega
  have hk1_len : k - 1 < (hopMove v j k).length := by rw [hopMove_length]; omega
  rw [hopMove_eq_of_lt hk1_len]
  have hp1 : hopTargetPos j k = k - 1 := ite_eq_right_iff.mpr (by omega)
  have hp2 : hopTargetPos (k - 1) j = j := ite_eq_left_iff.mpr (by omega)
  set w := v.eraseIdx j
  have hpos_le : k - 1 ≤ w.length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have hmove1 : hopMove v j k = w.take (k - 1) ++ [v[j]] ++ w.drop (k - 1) := by
    rw [hopMove_eq_of_lt hj, hp1]
  have hgetk : (hopMove v j k)[k - 1]'hk1_len = v[j] := by
    rw [List.getElem_of_eq hmove1]; exact eraseIdx_insert_getElem_self w v[j] hpos_le
  have herase : (hopMove v j k).eraseIdx (k - 1) = w := by
    rw [hmove1]; exact eraseIdx_insert_eraseIdx w v[j] hpos_le
  have hlen : (v.take j).length = j := by simp; omega
  have htake : w.take j = v.take j := by
    dsimp only [w]; rw [List.eraseIdx_eq_take_drop_succ,
      List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
  have hdrop : w.drop j = v.drop (j + 1) := by
    dsimp only [w]; rw [List.eraseIdx_eq_take_drop_succ, List.drop_append, hlen,
      List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  rw [hp2, herase, hgetk, htake, hdrop, List.append_assoc, List.singleton_append,
    ← List.drop_eq_getElem_cons hj, List.take_append_drop]

/-- Index shift map induced by moving element `j` to target index `pos`. -/
def shiftIdx (j pos m : ℕ) : ℕ :=
  if pos ≤ j then if pos ≤ m ∧ m < j then m + 1 else m
  else if j < m ∧ m ≤ pos then m - 1 else m

/-- Inverse index shift map sending indices `m ≠ pos` in `hopMove` back to indices in `v`. -/
def unshiftIdx (j pos m : ℕ) : ℕ :=
  if pos ≤ j then if pos < m ∧ m ≤ j then m - 1 else m
  else if j ≤ m ∧ m < pos then m + 1 else m

theorem shiftIdx_strictMono {j pos m₁ m₂ : ℕ} (hm₁ : m₁ ≠ j) (hm₂ : m₂ ≠ j) (hlt : m₁ < m₂) :
    shiftIdx j pos m₁ < shiftIdx j pos m₂ := by dsimp only [shiftIdx]; split_ifs <;> omega

theorem unshiftIdx_shiftIdx {j pos a : ℕ} (ha : a ≠ j) :
    unshiftIdx j pos (shiftIdx j pos a) = a := by
  dsimp only [shiftIdx, unshiftIdx]; split_ifs <;> omega

theorem shiftIdx_unshiftIdx {j pos m : ℕ} (hm : m ≠ pos) :
    shiftIdx j pos (unshiftIdx j pos m) = m := by
  dsimp only [shiftIdx, unshiftIdx]; split_ifs <;> omega

theorem getElem_hopMove_pos {v : List ℕ} {j k : ℕ} (hj : j < v.length) (hk : k ≤ v.length) :
    let pos := hopTargetPos j k
    have hpos : pos < (hopMove v j k).length := by
      rw [hopMove_length]; dsimp only [pos, hopTargetPos]; split_ifs <;> omega
    (hopMove v j k)[pos]'hpos = v[j] := by
  intro pos hpos
  have hpos_le : pos ≤ (v.eraseIdx j).length := by
    rw [List.length_eraseIdx_of_lt hj]; dsimp only [pos, hopTargetPos]; split_ifs <;> omega
  rw [List.getElem_of_eq (hopMove_eq_of_lt hj)]
  exact eraseIdx_insert_getElem_self (v.eraseIdx j) v[j] hpos_le

theorem getElem_hopMove_ne {v : List ℕ} {j k m : ℕ} (hj : j < v.length) (hk : k ≤ v.length)
    (hm : m < v.length) (hne : m ≠ hopTargetPos j k) :
    have hm' : m < (hopMove v j k).length := by rw [hopMove_length]; exact hm
    have hu : unshiftIdx j (hopTargetPos j k) m < v.length := by
      dsimp only [unshiftIdx, hopTargetPos]; split_ifs <;> omega
    (hopMove v j k)[m]'hm' = v[unshiftIdx j (hopTargetPos j k) m]'hu := by
  intro hm' hu
  have hwlen : (v.eraseIdx j).length = v.length - 1 := List.length_eraseIdx_of_lt hj
  have hpos_le : hopTargetPos j k ≤ (v.eraseIdx j).length := by
    dsimp only [hopTargetPos]; split_ifs <;> omega
  rw [List.getElem_of_eq (hopMove_eq_of_lt hj),
    eraseIdx_insert_getElem_ne (v.eraseIdx j) v[j] hpos_le (by omega) hne, List.getElem_eraseIdx]
  split_ifs <;> congr 1 <;> dsimp only [unshiftIdx, hopTargetPos] at * <;> split_ifs at * <;> omega

theorem firstIdx_eq_and_secondIdx_eq_of_getElem {u : List ℕ} {y i₁ i₂ : ℕ}
    (hc : u.count y = 2) (h12 : i₁ < i₂) (hi₂ : i₂ < u.length)
    (hget1 : u[i₁] = y) (hget2 : u[i₂] = y) :
    firstIdx u y = i₁ ∧ secondIdx u y = i₂ := by
  have hy : y ∈ u := List.count_pos_iff.mp (by omega)
  have hf_lt : firstIdx u y < u.length := firstIdx_lt_length hy
  have hf_get : u[firstIdx u y] = y := getElem_firstIdx hy
  have hf_le : firstIdx u y ≤ i₁ := by
    have := firstIdx_le_of_getElem (by omega : i₁ < u.length); rwa [hget1] at this
  have hf_eq : firstIdx u y = i₁ := by
    by_contra hne
    have h3 := three_le_count_of_getElem_eq (by omega : firstIdx u y < i₁) h12 hi₂
      (hf_get.trans hget2.symm) (hget1.trans hget2.symm)
    rw [hget2] at h3; omega
  have hs_lt : secondIdx u y < u.length := secondIdx_lt_length_of_two_le_count (by omega)
  have hs_get : u[secondIdx u y] = y := getElem_secondIdx (by omega)
  have hf_lt_s : i₁ < secondIdx u y := hf_eq ▸ firstIdx_lt_secondIdx u y
  refine ⟨hf_eq, ?_⟩; by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h3 := three_le_count_of_getElem_eq hf_lt_s hlt hi₂
      (hget1.trans hget2.symm) (hs_get.trans hget2.symm); rw [hget2] at h3; omega
  · have h3 := three_le_count_of_getElem_eq h12 hgt hs_lt
      (hget1.trans hs_get.symm) (hget2.trans hs_get.symm); rw [hs_get] at h3; omega

theorem isTreeRepresentation_hopMove {n : ℕ} (v : TreeRepresentation n) {j k : ℕ}
    (h : IsValidHop v.1 j k) :
    IsTreeRepresentation n (hopMove v.1 j k) := by
  obtain ⟨hj, hj1, hocc, hk1, hk2⟩ := isValidHop_iff.mp h
  set x := v.1[j]
  obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
  have hfj : firstIdx v.1 x = j := by
    dsimp only [occAt_def] at hocc; rw [List.getElem?_eq_getElem hj] at hocc
    dsimp only at hocc; split_ifs at hocc with hf hs <;> simp at hocc; exact hf
  have hx2 : 2 ≤ x := by
    by_contra hlt; have hx_eq : x = 1 := by omega
    have hf1 := v.firstIdx_one; rw [← hx_eq, hfj] at hf1; omega
  have hsx1_lt : secondIdx v.1 (x - 1) < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' (by omega) (by omega)
  have hk_lt : k < v.1.length := Nat.lt_of_le_of_lt hk2 hsx1_lt
  have hj_lt_sx1 : j < secondIdx v.1 (x - 1) := by
    rw [← hfj]; exact v.firstIdx_lt_secondIdx_pred hx2 hxn
  have hsx1_lt_sx : secondIdx v.1 (x - 1) < secondIdx v.1 x := by
    simpa using v.secondIdx_pred_lt_secondIdx hx2 hxn
  have hsx_lt : secondIdx v.1 x < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' hx1 hxn
  set u := hopMove v.1 j k; set pos := hopTargetPos j k
  have hpos_lt_sx1 : pos ≤ secondIdx v.1 (x - 1) := by
    dsimp only [pos, hopTargetPos]; split_ifs <;> omega
  have hpos_lt_sx : pos < secondIdx v.1 x := Nat.lt_of_le_of_lt hpos_lt_sx1 hsx1_lt_sx
  have hulen : u.length = 2 * n := by rw [hopMove_length, v.length_eq]
  have hucount : ∀ i, 1 ≤ i → i ≤ n → u.count i = 2 := fun i hi1 hin ↦ by
    rw [(hopMove_perm v.1 j k).count_eq, v.count_eq_two hi1 hin]
  have hu0 : u[0]? = some 1 := by
    rw [List.getElem?_eq_getElem (by omega : 0 < u.length),
      getElem_hopMove_ne hj (by omega) (by omega)
        (by dsimp only [hopTargetPos]; split_ifs <;> omega)]
    have hu0_eq : unshiftIdx j (hopTargetPos j k) 0 = 0 := by
      dsimp only [unshiftIdx, hopTargetPos]; split_ifs <;> omega
    congr 1; simp only [hu0_eq]; exact v.getElem_zero
  have hx_idx : firstIdx u x = pos ∧ secondIdx u x = secondIdx v.1 x := by
    refine firstIdx_eq_and_secondIdx_eq_of_getElem (hucount x hx1 hxn) hpos_lt_sx
      (by rw [hopMove_length]; exact hsx_lt) (getElem_hopMove_pos hj (by omega)) ?_
    rw [getElem_hopMove_ne hj (by omega) hsx_lt (Nat.ne_of_gt hpos_lt_sx)]
    have hush : unshiftIdx j (hopTargetPos j k) (secondIdx v.1 x) = secondIdx v.1 x := by
      dsimp only [unshiftIdx, hopTargetPos]; split_ifs <;> omega
    simp only [hush]; exact getElem_secondIdx (by rw [v.count_eq_two hx1 hxn])
  have hy_idx : ∀ y, 1 ≤ y → y ≤ n → y ≠ x →
      firstIdx u y = shiftIdx j pos (firstIdx v.1 y) ∧
      secondIdx u y = shiftIdx j pos (secondIdx v.1 y) := by
    intro y hy1 hyn hyx
    have hfy_ne_j : firstIdx v.1 y ≠ j := fun heq ↦ by
      have hg := getElem_firstIdx ((v.mem_iff).mpr ⟨hy1, hyn⟩); simp only [heq] at hg
      exact hyx hg.symm
    have hsy_ne_j : secondIdx v.1 y ≠ j := by
      rw [← hfj]; exact (v.firstIdx_ne_secondIdx hx1 hxn hy1 hyn).symm
    have hfy_lt : firstIdx v.1 y < v.1.length := by
      rw [v.length_eq]; exact v.firstIdx_lt_length' hy1 hyn
    have hsy_lt : secondIdx v.1 y < v.1.length := by
      rw [v.length_eq]; exact v.secondIdx_lt_length' hy1 hyn
    have hsy_shift_lt_v : shiftIdx j pos (secondIdx v.1 y) < v.1.length := by
      dsimp only [shiftIdx]; split_ifs <;> omega
    refine firstIdx_eq_and_secondIdx_eq_of_getElem (hucount y hy1 hyn)
      (shiftIdx_strictMono hfy_ne_j hsy_ne_j (firstIdx_lt_secondIdx v.1 y))
      (by rw [hopMove_length]; exact hsy_shift_lt_v) ?_ ?_
    · rw [getElem_hopMove_ne hj (by omega)
        (by dsimp only [shiftIdx]; split_ifs <;> omega)
        (by dsimp only [shiftIdx]; split_ifs <;> omega)]
      have h1 : v.1[unshiftIdx j (hopTargetPos j k) (shiftIdx j pos (firstIdx v.1 y))]'(by
          dsimp only [unshiftIdx, hopTargetPos, shiftIdx]; split_ifs <;> omega) =
          v.1[firstIdx v.1 y]'hfy_lt := by
        congr 1; exact unshiftIdx_shiftIdx (pos := pos) hfy_ne_j
      exact h1.trans (getElem_firstIdx ((v.mem_iff).mpr ⟨hy1, hyn⟩))
    · rw [getElem_hopMove_ne hj (by omega) hsy_shift_lt_v
        (by dsimp only [shiftIdx]; split_ifs <;> omega)]
      have h1 : v.1[unshiftIdx j (hopTargetPos j k) (shiftIdx j pos (secondIdx v.1 y))]'(by
          dsimp only [unshiftIdx, hopTargetPos, shiftIdx]; split_ifs <;> omega) =
          v.1[secondIdx v.1 y]'hsy_lt := by
        congr 1; exact unshiftIdx_shiftIdx (pos := pos) hsy_ne_j
      exact h1.trans (getElem_secondIdx (by rw [v.count_eq_two hy1 hyn]))
  refine ⟨hulen, hucount, hu0, ?_, ?_⟩
  · intro i hi2 hin
    by_cases hix : i = x
    · subst hix; rw [hx_idx.1, (hy_idx (x - 1) (by omega) (by omega) (by omega)).2]
      dsimp only [shiftIdx, pos, hopTargetPos] at hj_lt_sx1 ⊢; split_ifs <;> omega
    · rw [(hy_idx i (by omega) hin hix).1]
      have hfi_ne_j : firstIdx v.1 i ≠ j := fun heq ↦ by
        have hg := getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hin⟩); simp only [heq] at hg
        exact hix hg.symm
      have hsi1_ne_j : secondIdx v.1 (i - 1) ≠ j := by
        rw [← hfj]; exact (v.firstIdx_ne_secondIdx hx1 hxn (by omega) (by omega)).symm
      by_cases hi1x : i - 1 = x
      · have hsx_shift : shiftIdx j pos (secondIdx v.1 x) = secondIdx v.1 x := by
          dsimp only [shiftIdx]; split_ifs <;> omega
        rw [hi1x, hx_idx.2, ← hsx_shift, ← hi1x]
        exact shiftIdx_strictMono hfi_ne_j hsi1_ne_j (v.firstIdx_lt_secondIdx_pred hi2 hin)
      · rw [(hy_idx (i - 1) (by omega) (by omega) hi1x).2]
        exact shiftIdx_strictMono hfi_ne_j hsi1_ne_j (v.firstIdx_lt_secondIdx_pred hi2 hin)
  · intro i hi2 hin
    have hsi1_shift : secondIdx u (i - 1) = shiftIdx j pos (secondIdx v.1 (i - 1)) := by
      by_cases hi1x : i - 1 = x
      · rw [hi1x, hx_idx.2]; dsimp only [shiftIdx]; split_ifs <;> omega
      · exact (hy_idx (i - 1) (by omega) (by omega) hi1x).2
    have hsi_shift : secondIdx u i = shiftIdx j pos (secondIdx v.1 i) := by
      by_cases hix : i = x
      · rw [hix, hx_idx.2]; dsimp only [shiftIdx]; split_ifs <;> omega
      · exact (hy_idx i (by omega) hin hix).2
    have hsi1_ne_j : secondIdx v.1 (i - 1) ≠ j := by
      rw [← hfj]; exact (v.firstIdx_ne_secondIdx hx1 hxn (by omega) (by omega)).symm
    have hsi_ne_j : secondIdx v.1 i ≠ j := by
      rw [← hfj]; exact (v.firstIdx_ne_secondIdx hx1 hxn (by omega) hin).symm
    rw [hsi1_shift, hsi_shift]
    exact shiftIdx_strictMono hsi1_ne_j hsi_ne_j (v.secondIdx_pred_lt_secondIdx hi2 hin)

/-- Apply a valid HOP move `(j, k)` to a tree representation `v : TreeRepresentation n`. -/
def TreeRepresentation.hop {n : ℕ} (v : TreeRepresentation n) (j k : ℕ)
    (h : IsValidHop v.1 j k) : TreeRepresentation n :=
  ⟨hopMove v.1 j k, isTreeRepresentation_hopMove v h⟩

end HopDefinition

/-! ### 2. The HOP Tree Space Graph -/

section HopGraphDef

/-- Adjacency relation in the HOP tree space: `u` and `v` are distinct and `v` is obtained from
`u` by a single valid HOP rearrangement. -/
def HopAdj {n : ℕ} (u v : TreeRepresentation n) : Prop :=
  u ≠ v ∧ ∃ (j k : ℕ) (h : IsValidHop u.1 j k), u.hop j k h = v

theorem hopAdj_symm {n : ℕ} {u v : TreeRepresentation n} (h : HopAdj u v) : HopAdj v u := by
  obtain ⟨hne, j, k, hval, rfl⟩ := h
  set l := u.1; change IsValidHop l j k at hval
  obtain ⟨hj, hj1, hocc, hk1, hk2⟩ := isValidHop_iff.mp hval
  have hkj : k ≠ j := fun heq ↦ hne (TreeRepresentation.ext (by
    dsimp only [TreeRepresentation.hop]
    exact (congrArg (hopMove l j) heq).trans (hopMove_self l j) |>.symm))
  have hkj1 : k ≠ j + 1 := fun heq ↦ hne (TreeRepresentation.ext (by
    dsimp only [TreeRepresentation.hop]
    exact (congrArg (hopMove l j) heq).trans (hopMove_succ l j) |>.symm))
  set x := l[j]
  obtain ⟨hx1, hxn⟩ := (u.mem_iff).mp (List.getElem_mem hj)
  have hfj : firstIdx l x = j := by
    dsimp only [occAt_def] at hocc; rw [List.getElem?_eq_getElem hj] at hocc
    dsimp only at hocc; split_ifs at hocc with hf hs <;> simp at hocc; exact hf
  have hx2 : 2 ≤ x := by
    by_contra hlt; have hx_eq : x = 1 := by omega
    have hf1 := u.firstIdx_one; rw [← hx_eq, hfj] at hf1; omega
  have hj_lt_sx1 : j < secondIdx l (x - 1) := by
    rw [← hfj]; exact u.firstIdx_lt_secondIdx_pred hx2 hxn
  have hsx1_lt : secondIdx l (x - 1) < l.length := by
    rw [u.length_eq]; exact u.secondIdx_lt_length' (by omega) (by omega)
  have hk_lt : k < l.length := Nat.lt_of_le_of_lt hk2 hsx1_lt
  set l' := hopMove l j k; set pos := hopTargetPos j k
  have hpos_def : pos = hopTargetPos j k := rfl
  have hpos_ge1 : 1 ≤ pos := by dsimp only [pos, hopTargetPos]; split_ifs <;> omega
  have hpos_lt_l : pos < l.length := by dsimp only [pos, hopTargetPos]; split_ifs <;> omega
  have hpos_lt : pos < l'.length := by rw [hopMove_length]; exact hpos_lt_l
  have hget_pos : l'[pos]'hpos_lt = x := by
    simpa only [← hpos_def] using getElem_hopMove_pos hj (by omega : k ≤ l.length)
  have hocc_pos : occAt l' pos = 1 := by
    have hf_pos : firstIdx l' x = pos := by
      have hle := firstIdx_le_of_getElem hpos_lt; rw [hget_pos] at hle
      by_contra hne_f
      have hlt_f : firstIdx l' x < pos := Nat.lt_of_le_of_ne hle hne_f
      have hf_get := getElem_firstIdx (hget_pos ▸ List.getElem_mem hpos_lt)
      have hsx_lt_l : secondIdx l x < l.length := by
        rw [u.length_eq]; exact u.secondIdx_lt_length' hx1 hxn
      have hsx_lt' : secondIdx l x < l'.length := by rw [hopMove_length]; exact hsx_lt_l
      have hsx1_lt_sx : secondIdx l (x - 1) < secondIdx l x := by
        simpa using u.secondIdx_pred_lt_secondIdx hx2 hxn
      have hpos_lt_sx : pos < secondIdx l x := by
        dsimp only [pos, hopTargetPos]; split_ifs <;> omega
      have hsx_get : l'[secondIdx l x]'hsx_lt' = x := by
        rw [getElem_hopMove_ne hj (by omega) hsx_lt_l (Nat.ne_of_gt hpos_lt_sx)]
        have hush : unshiftIdx j (hopTargetPos j k) (secondIdx l x) = secondIdx l x := by
          rw [← hpos_def]; dsimp only [unshiftIdx]; split_ifs <;> omega
        simp only [hush]; exact getElem_secondIdx (by rw [u.count_eq_two hx1 hxn])
      have h3 := three_le_count_of_getElem_eq hlt_f hpos_lt_sx hsx_lt'
        (hf_get.trans hsx_get.symm) (hget_pos.trans hsx_get.symm)
      rw [hsx_get, (hopMove_perm l j k).count_eq, u.count_eq_two hx1 hxn] at h3; omega
    dsimp only [occAt_def]; rw [List.getElem?_eq_getElem hpos_lt]; dsimp only
    rw [hget_pos, hf_pos, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hsx1_new : secondIdx l' (x - 1) = secondIdx l (x - 1) := by
    have hsy_lt : secondIdx l (x - 1) < l'.length := by rw [hopMove_length]; exact hsx1_lt
    have hfy_ne_j : firstIdx l (x - 1) ≠ j := fun heq ↦ by
      have hg := getElem_firstIdx (v := l) (x := x - 1) ((u.mem_iff).mpr ⟨by omega, by omega⟩)
      simp only [heq] at hg; change x = x - 1 at hg; omega
    have hpos_lt_sy : pos < secondIdx l (x - 1) := by
      have hj_lt : j < secondIdx l (x - 1) := hj_lt_sx1
      have hk_le : k ≤ secondIdx l (x - 1) := hk2
      rw [hpos_def]; dsimp only [hopTargetPos]; split_ifs <;> omega
    have hsy_get : l'[secondIdx l (x - 1)]'hsy_lt = x - 1 := by
      rw [getElem_hopMove_ne hj (by omega) hsx1_lt (Nat.ne_of_gt hpos_lt_sy)]
      have hush : unshiftIdx j (hopTargetPos j k) (secondIdx l (x - 1)) =
          secondIdx l (x - 1) := by rw [← hpos_def]; dsimp only [unshiftIdx]; split_ifs <;> omega
      simp only [hush]; exact getElem_secondIdx (by rw [u.count_eq_two (by omega) (by omega)])
    have hfy_shift_lt : shiftIdx j pos (firstIdx l (x - 1)) < secondIdx l (x - 1) := by
      have := shiftIdx_strictMono hfy_ne_j (Nat.ne_of_gt hj_lt_sx1) (pos := pos)
        (firstIdx_lt_secondIdx l (x - 1))
      have hs_eq : shiftIdx j pos (secondIdx l (x - 1)) = secondIdx l (x - 1) := by
        dsimp only [shiftIdx]; split_ifs <;> omega
      rwa [hs_eq] at this
    have hfy_shift_lt_l : shiftIdx j pos (firstIdx l (x - 1)) < l.length :=
      Nat.lt_trans hfy_shift_lt hsx1_lt
    have hfy_get :
        l'[shiftIdx j pos (firstIdx l (x - 1))]'(by rw [hopMove_length]; exact hfy_shift_lt_l) =
        x - 1 := by
      rw [getElem_hopMove_ne hj (by omega) hfy_shift_lt_l
        (by dsimp only [shiftIdx]; split_ifs <;> omega)]
      have hfu : unshiftIdx j (hopTargetPos j k) (shiftIdx j pos (firstIdx l (x - 1))) =
          firstIdx l (x - 1) := by rw [← hpos_def]; exact unshiftIdx_shiftIdx hfy_ne_j
      simpa only [hfu] using
        getElem_firstIdx (v := l) (x := x - 1) ((u.mem_iff).mpr ⟨by omega, by omega⟩)
    exact (firstIdx_eq_and_secondIdx_eq_of_getElem
      (by rw [(hopMove_perm l j k).count_eq, u.count_eq_two (by omega) (by omega)])
      hfy_shift_lt hsy_lt hfy_get hsy_get).2
  refine ⟨hne.symm, pos, if k ≤ j then j + 1 else j, ?_, ?_⟩
  · change IsValidHop l' pos (if k ≤ j then j + 1 else j); rw [isValidHop_iff]
    refine ⟨hpos_lt, hpos_ge1, hocc_pos, ?_, ?_⟩
    · split_ifs <;> omega
    · rw [hget_pos, hsx1_new]; split_ifs <;> omega
  · ext1; dsimp only [TreeRepresentation.hop]
    by_cases hle : k ≤ j
    · have hpos_eq : pos = k := ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hpos_eq]; exact hopMove_inv_of_le hj hle
    · have hpos_eq : pos = k - 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), hpos_eq]
      exact hopMove_inv_of_lt (by omega) (by omega : k ≤ l.length)

/-- The HOP space graph on tree representations of `n` taxa (`Proposition 1.(2)`). -/
def hopGraph (n : ℕ) : SimpleGraph (TreeRepresentation n) where
  Adj := HopAdj
  symm := ⟨fun _ _ h ↦ hopAdj_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end HopGraphDef

theorem hopTargetPos_def (j k : ℕ) :
    hopTargetPos j k = if k ≤ j then k else k - 1 := rfl

theorem hopMove_def (v : List ℕ) (j k : ℕ) :
    hopMove v j k =
      let pos := hopTargetPos j k
      let w := v.eraseIdx j
      w.take pos ++ v[j]?.toList ++ w.drop pos := rfl

theorem TreeRepresentation.hop_def {n : ℕ} (v : TreeRepresentation n) (j k : ℕ)
    (h : IsValidHop v.1 j k) :
    v.hop j k h = ⟨hopMove v.1 j k, isTreeRepresentation_hopMove v h⟩ := rfl

theorem hopAdj_def {n : ℕ} (u v : TreeRepresentation n) :
    HopAdj u v ↔ u ≠ v ∧ ∃ (j k : ℕ) (h : IsValidHop u.1 j k), u.hop j k h = v :=
  Iff.rfl

theorem hopGraph_def (n : ℕ) :
    hopGraph n =
      { Adj := HopAdj, symm := ⟨fun _ _ h ↦ hopAdj_symm h⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

theorem shiftIdx_def (j pos m : ℕ) :
    shiftIdx j pos m =
      if pos ≤ j then if pos ≤ m ∧ m < j then m + 1 else m
      else if j < m ∧ m ≤ pos then m - 1 else m := rfl

theorem unshiftIdx_def (j pos m : ℕ) :
    unshiftIdx j pos m =
      if pos ≤ j then if pos < m ∧ m ≤ j then m - 1 else m
      else if j ≤ m ∧ m < pos then m + 1 else m := rfl

theorem occAt_eq_one_iff {v : List ℕ} {p : ℕ} (hp : p < v.length) :
    occAt v p = 1 ↔ firstIdx v (v[p]'hp) = p := by
  simp only [occAt_def, List.getElem?_eq_getElem hp]
  split_ifs with hf hs <;> simp [hf, eq_comm]

theorem occAt_eq_two_iff {n : ℕ} (v : TreeRepresentation n) {p : ℕ} (hp : p < v.1.length) :
    occAt v.1 p = 2 ↔ secondIdx v.1 (v.1[p]'hp) = p := by
  have ho := occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hp
  have hflt_s := firstIdx_lt_secondIdx v.1 (v.1[p]'hp)
  simp only [occAt_def, List.getElem?_eq_getElem hp] at ho ⊢
  split_ifs at ho ⊢ with hf hs <;>
    simp only [Nat.reduceEqDiff, false_iff, true_iff] at ho ⊢ <;> omega


theorem shiftIdx_hopTargetPos_lt {j k m l : ℕ} (hj : j < l) (_hk : k ≤ l) (hm : m < l) :
    shiftIdx j (hopTargetPos j k) m < l := by
  by_cases hkj : k ≤ j
  · simp only [hopTargetPos_def, hkj, ↓reduceIte, shiftIdx]; split_ifs <;> omega
  · simp only [hopTargetPos_def, hkj, ↓reduceIte, shiftIdx]; split_ifs <;> omega

theorem getElem_hopMove_shiftIdx {v : List ℕ} {j k m : ℕ} (hj : j < v.length) (hk : k ≤ v.length)
    (hm : m < v.length) (hmj : m ≠ j) :
    (hopMove v j k)[shiftIdx j (hopTargetPos j k) m]'(by
      rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj hk hm) = v[m]'hm := by
  have hne_pos : shiftIdx j (hopTargetPos j k) m ≠ hopTargetPos j k := by
    by_cases hkj : k ≤ j
    · simp only [hopTargetPos_def, hkj, ↓reduceIte, shiftIdx]; split_ifs <;> omega
    · simp only [hopTargetPos_def, hkj, ↓reduceIte, shiftIdx]; split_ifs <;> omega
  rw [getElem_hopMove_ne hj hk (shiftIdx_hopTargetPos_lt hj hk hm) hne_pos]
  congr 1; exact unshiftIdx_shiftIdx hmj

theorem hopTargetPos_lt_secondIdx {n : ℕ} (v : TreeRepresentation n) {j k : ℕ}
    (hval : IsValidHop v.1 j k) :
    hopTargetPos j k < secondIdx v.1 (v.1.getD j 0) := by
  obtain ⟨hj, hj1, hocc_j, hk1, hk_le⟩ := isValidHop_iff.mp hval
  have hgetd : v.1.getD j 0 = v.1[j]'hj := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgetd]
  obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
  have hfj := (occAt_eq_one_iff hj).mp hocc_j
  have hx2 : 2 ≤ v.1[j]'hj := by
    by_contra hlt; have hx1' : v.1[j]'hj = 1 := by omega
    have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
  have hsx1_lt_sx := v.secondIdx_pred_lt_secondIdx hx2 hxn
  by_cases hkj : k ≤ j <;> simp only [hopTargetPos_def, hkj, ↓reduceIte] <;> omega

theorem firstIdx_hopMove_targetPos {n : ℕ} (v : TreeRepresentation n) {j k : ℕ}
    (hval : IsValidHop v.1 j k) :
    let u := hopMove v.1 j k
    let pos := hopTargetPos j k
    have hj : j < v.1.length := (isValidHop_iff.mp hval).1
    have _hpos : pos < u.length := by
      have htp := hopTargetPos_lt_secondIdx v hval
      have hgetd : v.1.getD j 0 = v.1[j]'hj := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hgetd] at htp
      obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
      rw [hopMove_length, v.length_eq]; have := v.secondIdx_lt_length' hx1 hxn; omega
    firstIdx u (v.1[j]'hj) = pos ∧ occAt u pos = 1 := by
  obtain ⟨hj, hj1, hocc_j, hk1, hk_le⟩ := isValidHop_iff.mp hval
  intro u pos _ hpos
  obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
  have hfj := (occAt_eq_one_iff hj).mp hocc_j
  have hx2 : 2 ≤ v.1[j]'hj := by
    by_contra hlt; have hx1' : v.1[j]'hj = 1 := by omega
    have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
  have hsx_lt_v : secondIdx v.1 (v.1[j]'hj) < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' hx1 hxn
  have hk_lt_v : k < v.1.length := by
    have := v.secondIdx_lt_length' (i := v.1[j]'hj - 1) (by omega) (by omega)
    rw [v.length_eq]; omega
  have htp_lt_sx : pos < secondIdx v.1 (v.1[j]'hj) := by
    have htp := hopTargetPos_lt_secondIdx v hval
    have hgetd : v.1.getD j 0 = v.1[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rwa [hgetd] at htp
  have hget_pos : u[pos]'hpos = v.1[j]'hj :=
    getElem_hopMove_pos (v := v.1) (j := j) (k := k) hj (by omega)
  have hj_lt_sx : j < secondIdx v.1 (v.1[j]'hj) :=
    calc j = firstIdx v.1 (v.1[j]'hj) := hfj.symm
      _ < secondIdx v.1 (v.1[j]'hj) := firstIdx_lt_secondIdx v.1 (v.1[j]'hj)
  have hsh_sx : shiftIdx j (hopTargetPos j k) (secondIdx v.1 (v.1[j]'hj)) =
      secondIdx v.1 (v.1[j]'hj) := by
    have hpos_lt_sx : hopTargetPos j k < secondIdx v.1 (v.1[j]'hj) := htp_lt_sx
    dsimp only [shiftIdx_def]; split_ifs <;> omega
  have hsx_lt_u : secondIdx v.1 (v.1[j]'hj) < u.length := by rw [hopMove_length]; exact hsx_lt_v
  have hsx_get : u[secondIdx v.1 (v.1[j]'hj)]'hsx_lt_u = v.1[j]'hj := by
    have h1 : u[secondIdx v.1 (v.1[j]'hj)]'hsx_lt_u =
        u[shiftIdx j (hopTargetPos j k) (secondIdx v.1 (v.1[j]'hj))]'(by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj (by omega) hsx_lt_v) := by
      simp only [hsh_sx]
    exact h1.trans ((getElem_hopMove_shiftIdx hj (by omega) hsx_lt_v (Nat.ne_of_gt hj_lt_sx)).trans
      (getElem_secondIdx (by rw [v.count_eq_two hx1 hxn])))
  have hfst : firstIdx u (v.1[j]'hj) = pos := by
    have hle := firstIdx_le_of_getElem hpos; rw [hget_pos] at hle
    by_contra hne_f
    have hlt_f : firstIdx u (v.1[j]'hj) < pos := Nat.lt_of_le_of_ne hle hne_f
    have hf_get := getElem_firstIdx (hget_pos ▸ List.getElem_mem hpos)
    have h3 := three_le_count_of_getElem_eq hlt_f htp_lt_sx hsx_lt_u
      (hf_get.trans hsx_get.symm) (hget_pos.trans hsx_get.symm)
    rw [hsx_get, (hopMove_perm v.1 j k).count_eq, v.count_eq_two hx1 hxn] at h3; omega
  refine ⟨hfst, ?_⟩
  rw [occAt_eq_one_iff hpos, hget_pos]; exact hfst

theorem occAt_hopMove_shiftIdx {n : ℕ} (v : TreeRepresentation n) {j k m : ℕ}
    (hval : IsValidHop v.1 j k) (hm : m < v.1.length) (hmj : m ≠ j) :
    occAt (hopMove v.1 j k) (shiftIdx j (hopTargetPos j k) m) = occAt v.1 m := by
  obtain ⟨hj, hj1, hocc_j, hk1, hk_le⟩ := isValidHop_iff.mp hval
  obtain ⟨hx1_ge, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
  have hk : k ≤ v.1.length := by
    have hfj := (occAt_eq_one_iff hj).mp hocc_j
    have hx2 : 2 ≤ v.1[j] := by
      by_contra hlt; have hx1 : v.1[j] = 1 := by omega
      have := v.firstIdx_one; rw [← hx1, hfj] at this; omega
    have := v.secondIdx_lt_length' (i := v.1[j] - 1) (by omega) (by omega)
    rw [v.length_eq]; omega
  set u := hopMove v.1 j k; set sm := shiftIdx j (hopTargetPos j k) m
  have hsm_lt : sm < u.length := by
    rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj hk hm
  have hget_sm : u[sm]'hsm_lt = v.1[m]'hm := getElem_hopMove_shiftIdx hj hk hm hmj
  have hu_cnt : ∀ y ∈ u, u.count y = 2 := fun y hy ↦ by
    rw [(hopMove_perm v.1 j k).count_eq]
    exact v.count_eq_two_of_mem ((hopMove_perm v.1 j k).mem_iff.mp hy)
  set x := v.1[m]'hm
  have hx_mem : x ∈ v.1 := List.getElem_mem hm
  have hxc : 2 ≤ v.1.count x := by rw [v.count_eq_two_of_mem hx_mem]
  have hfj_eq : firstIdx v.1 (v.1[j]'hj) = j := (occAt_eq_one_iff hj).mp hocc_j
  by_cases hxj : x = v.1[j]'hj
  · let uRep : TreeRepresentation n := ⟨u, isTreeRepresentation_hopMove v hval⟩
    rcases uRep.eq_firstIdx_or_eq_secondIdx (by rw [← uRep.length_eq]; exact hsm_lt) with
      hf | hs
    · have hfst_u := (firstIdx_hopMove_targetPos v hval).1
      have hne_pos : sm ≠ hopTargetPos j k := by
        dsimp only [sm]; by_cases hkj : k ≤ j <;>
          simp only [hopTargetPos_def, hkj, ↓reduceIte, shiftIdx_def] <;> split_ifs <;> omega
      rw [hget_sm, hxj, hfst_u] at hf; exact absurd hf hne_pos
    · rcases v.eq_firstIdx_or_eq_secondIdx (by rw [← v.length_eq]; exact hm) with h1 | h2
      · have hget_m : v.1[m]'hm = v.1[j]'hj := hxj
        rw [hget_m, hfj_eq] at h1; exact absurd h1 hmj
      · have hm_occ2 : occAt v.1 m = 2 := (occAt_eq_two_iff v hm).mpr h2.symm
        rw [hm_occ2, occAt_eq_two_iff uRep hsm_lt]; exact hs.symm
  · have hf_lt : firstIdx v.1 x < v.1.length := firstIdx_lt_length hx_mem
    have hs_lt : secondIdx v.1 x < v.1.length := secondIdx_lt_length_of_two_le_count hxc
    have hfj : firstIdx v.1 x ≠ j := fun heq ↦ by
      have hg := getElem_firstIdx hx_mem; simp only [heq] at hg; exact hxj hg.symm
    have hsj : secondIdx v.1 x ≠ j := fun heq ↦ by
      have hg := getElem_secondIdx hxc; simp only [heq] at hg; exact hxj hg.symm
    have h12_shift : shiftIdx j (hopTargetPos j k) (firstIdx v.1 x) <
        shiftIdx j (hopTargetPos j k) (secondIdx v.1 x) :=
      shiftIdx_strictMono hfj hsj (firstIdx_lt_secondIdx v.1 x)
    have hidx_x : firstIdx u x = shiftIdx j (hopTargetPos j k) (firstIdx v.1 x) ∧
        secondIdx u x = shiftIdx j (hopTargetPos j k) (secondIdx v.1 x) := by
      refine firstIdx_eq_and_secondIdx_eq_of_getElem
        (hu_cnt x (by rw [← hget_sm]; exact List.getElem_mem hsm_lt))
        h12_shift (by rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj hk hs_lt) ?_ ?_
      · rw [getElem_hopMove_shiftIdx hj hk hf_lt hfj]; exact getElem_firstIdx hx_mem
      · rw [getElem_hopMove_shiftIdx hj hk hs_lt hsj]; exact getElem_secondIdx hxc
    rcases occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hm with h1 | h2
    · have hmf : m = firstIdx v.1 x := ((occAt_eq_one_iff hm).mp h1).symm
      have hsm_eq : sm = firstIdx u x := by dsimp only [sm]; rw [hmf, hidx_x.1]
      rw [hsm_eq, h1]
      exact occAt_firstIdx (v := u) (x := x) (by rw [← hget_sm]; exact List.getElem_mem hsm_lt)
    · have hms : m = secondIdx v.1 x := ((occAt_eq_two_iff v hm).mp h2).symm
      have hsm_eq : sm = secondIdx u x := by dsimp only [sm]; rw [hms, hidx_x.2]
      rw [hsm_eq, h2]
      exact occAt_secondIdx (v := u) (x := x)
        (by rw [hu_cnt x (by rw [← hget_sm]; exact List.getElem_mem hsm_lt)])

end Papers.arxiv_2405_07110
