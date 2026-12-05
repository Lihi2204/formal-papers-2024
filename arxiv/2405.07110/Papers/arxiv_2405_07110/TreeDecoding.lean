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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeRepresentation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Decoding Algorithm, Counting Formula, and Concrete Verification

This module formalizes the Decoding Algorithm, Theorem 1, the
concrete `n = 5` example (`results.tex`), and Appendix Sections 1–2 (`appendix.tex`) of Chauve,
Colijn, and Zhang, *A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`),
under standard Lean axioms:

1. **Position–node correspondence & Decoding Algorithm**: `posOfNode`, `nodeAtPos`, and
   `decode : TreeRepresentation n → PhylogeneticTree n` implementing Cases 2.1–2.4 of the
   Decoding Algorithm (`results.tex` lines 71–90).
2. **Tree Encoding validity & Bijection (`Theorem 1`)**:
   `PhylogeneticTree.encode`, `encode_decode`, `decode_encode_iso`, `encode_eq_iff_iso`, and
   `phylogeneticTreeQuotEquiv : Quotient (PhylogeneticTree.isoSetoid n) ≃ TreeRepresentation n`.
3. **Appendix counting bijection (`appendix.tex`)**: `removeLastTaxon`, `insertLastTaxon`,
   `treeRepresentationSuccEquiv`, `instFintypeTreeRepresentation`, and `card_treeRepresentation`
   proving `Fintype.card (TreeRepresentation n) = Nat.doubleFactorial (2 * n - 3)`.
4. **Concrete `n = 5` verification**: `example5_isTreeRepresentation` and `example5_edgeSet`
   verifying `[1, 3, 2, 1, 2, 5, 4, 3, 4, 5]` (`results.tex` lines 102–121).

## Source correspondence

- `preliminaries.tex`:
  `PhylogeneticTree` invariants verified for `decode`.
- `results.tex`:
  - Decoding Algorithm (Cases 2.1–2.4): `posOfNode`, `nodeAtPos`, `decode`.
  - `\label{thm:representation}`: `PhylogeneticTree.encode`, `encode_decode`,
    `decode_encode_iso`, `encode_eq_iff_iso`, `phylogeneticTreeQuotEquiv`.
  - Concrete `n = 5` example: `example5_isTreeRepresentation`, `example5_edgeSet`.
- `appendix.tex` (Appendix Sections 1–2):
  `removeLastTaxon`, `insertLastTaxon`, `treeRepresentationSuccEquiv`, `card_treeRepresentation`,
  `encode_eq_iff_iso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 1. Position–Node Bijection and Decoding Algorithm -/

section Decoding

theorem firstIdx_getElem_of_occ_one {n : ℕ} (v : TreeRepresentation n) {j : ℕ}
    (hj' : j < v.1.length) (ho : occAt v.1 j = 1) : firstIdx v.1 (v.1[j]'hj') = j := by
  have hj : j < 2 * n := by rw [← v.length_eq]; exact hj'
  have hx := (v.mem_iff).mp (List.getElem_mem hj')
  rcases v.eq_firstIdx_or_eq_secondIdx hj with hf | hs
  · exact hf.symm
  · have := occAt_secondIdx (v := v.1) (x := v.1[j]'hj') (by rw [v.count_eq_two hx.1 hx.2])
    rw [← hs] at this; omega

theorem secondIdx_getElem_of_occ_ne_one {n : ℕ} (v : TreeRepresentation n) {j : ℕ}
    (hj' : j < v.1.length) (ho : occAt v.1 j ≠ 1) : secondIdx v.1 (v.1[j]'hj') = j := by
  have hj : j < 2 * n := by rw [← v.length_eq]; exact hj'
  have hx := (v.mem_iff).mp (List.getElem_mem hj')
  rcases v.eq_firstIdx_or_eq_secondIdx hj with hf | hs
  · have := occAt_firstIdx ((v.mem_iff).mpr hx); rw [← hf] at this; omega
  · exact hs.symm

/-- Map each vertex `u : Fin (2 * n)` of a decoded tree to its 0-based position in `v`:
leaf `i < n` maps to `secondIdx v.1 (i + 1)` and non-leaf `n + x - 1` maps to `firstIdx v.1 x`. -/
def posOfNode {n : ℕ} (v : TreeRepresentation n) (u : Fin (2 * n)) : Fin (2 * n) :=
  if hu : u.val < n then ⟨secondIdx v.1 (u.val + 1), v.secondIdx_lt_length' (by omega) (by omega)⟩
  else ⟨firstIdx v.1 (u.val - n + 1), v.firstIdx_lt_length' (by omega) (by omega)⟩

theorem posOfNode_of_lt {n : ℕ} (v : TreeRepresentation n) {u : Fin (2 * n)} (hu : u.val < n) :
    (posOfNode v u).val = secondIdx v.1 (u.val + 1) := by simp [posOfNode, hu]

theorem posOfNode_of_ge {n : ℕ} (v : TreeRepresentation n) {u : Fin (2 * n)} (hu : n ≤ u.val) :
    (posOfNode v u).val = firstIdx v.1 (u.val - n + 1) := by
  dsimp [posOfNode]; rw [dite_eq_right (by omega)]

/-- Map a 0-based position `j` in `v` to the corresponding vertex in `Fin (2 * n)`:
a first occurrence (`occAt v.1 j = 1`) maps to non-leaf `n + v[j] - 1`, and a second occurrence
maps to leaf `v[j] - 1` (defaulting to root `n` when `j ≥ 2 * n`). -/
def nodeAtPos {n : ℕ} (v : TreeRepresentation n) (j : ℕ) : Fin (2 * n) :=
  have hn := v.pos_of_nonempty
  if hj : j < 2 * n then
    have hj' : j < v.1.length := by rw [v.length_eq]; exact hj
    have hx := (v.mem_iff).mp (List.getElem_mem hj')
    if occAt v.1 j = 1 then ⟨n + v.1[j]'hj' - 1, by omega⟩ else ⟨v.1[j]'hj' - 1, by omega⟩
  else ⟨n, by omega⟩

theorem nodeAtPos_of_first {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj : j < 2 * n)
    (hj' : j < v.1.length) (h1 : occAt v.1 j = 1) :
    (nodeAtPos v j).val = n + v.1[j]'hj' - 1 := by simp [nodeAtPos, hj, h1]

theorem nodeAtPos_of_second {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj : j < 2 * n)
    (hj' : j < v.1.length) (h2 : occAt v.1 j ≠ 1) :
    (nodeAtPos v j).val = v.1[j]'hj' - 1 := by simp [nodeAtPos, hj, h2]

theorem nodeAtPos_posOfNode {n : ℕ} (v : TreeRepresentation n) (u : Fin (2 * n)) :
    nodeAtPos v (posOfNode v u).val = u := by
  apply Fin.ext; by_cases hu : u.val < n
  · rw [posOfNode_of_lt v hu]
    have hj := v.secondIdx_lt_length' (by omega : 1 ≤ u.val + 1) (by omega)
    have hc : 2 ≤ v.1.count (u.val + 1) := by rw [v.count_eq_two (by omega) (by omega)]
    rw [nodeAtPos_of_second v hj (by rw [v.length_eq]; exact hj)
      (by have := occAt_secondIdx hc; omega), getElem_secondIdx hc]; omega
  · rw [posOfNode_of_ge v (by omega)]
    have hj := v.firstIdx_lt_length' (by omega : 1 ≤ u.val - n + 1) (by omega)
    have hmem : u.val - n + 1 ∈ v.1 := (v.mem_iff).mpr ⟨by omega, by omega⟩
    rw [nodeAtPos_of_first v hj (by rw [v.length_eq]; exact hj) (occAt_firstIdx hmem),
      getElem_firstIdx hmem]; omega

theorem posOfNode_nodeAtPos {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj : j < 2 * n) :
    (posOfNode v (nodeAtPos v j)).val = j := by
  have hj' : j < v.1.length := by rw [v.length_eq]; exact hj
  have hx := (v.mem_iff).mp (List.getElem_mem hj')
  rcases v.eq_firstIdx_or_eq_secondIdx hj with hf | hs
  · have hocc : occAt v.1 j = 1 := hf ▸ occAt_firstIdx ((v.mem_iff).mpr hx)
    rw [posOfNode_of_ge v (by rw [nodeAtPos_of_first v hj hj' hocc]; omega),
      nodeAtPos_of_first v hj hj' hocc,
      (by omega : n + v.1[j]'hj' - 1 - n + 1 = v.1[j]'hj')]; exact hf.symm
  · have hc : 2 ≤ v.1.count (v.1[j]'hj') := by rw [v.count_eq_two hx.1 hx.2]
    have hocc : occAt v.1 j = 2 := hs ▸ occAt_secondIdx hc
    rw [posOfNode_of_lt v (by rw [nodeAtPos_of_second v hj hj' (by omega)]; omega),
      nodeAtPos_of_second v hj hj' (by omega),
      (by omega : v.1[j]'hj' - 1 + 1 = v.1[j]'hj')]; exact hs.symm

theorem posOfNode_injective {n : ℕ} (v : TreeRepresentation n) :
    Function.Injective (posOfNode v) := fun u₁ u₂ h ↦ by
  have h' := congrArg (nodeAtPos v ∘ Fin.val) h
  dsimp only [Function.comp_apply] at h'; rwa [nodeAtPos_posOfNode, nodeAtPos_posOfNode] at h'

theorem nodeAtPos_zero {n : ℕ} (v : TreeRepresentation n) :
    nodeAtPos v 0 = ⟨n, by have := v.pos_of_nonempty; omega⟩ := by
  have hn := v.pos_of_nonempty; have h0' : 0 < v.1.length := by rw [v.length_eq]; omega
  have hocc : occAt v.1 0 = 1 := v.firstIdx_one ▸ occAt_firstIdx ((v.mem_iff).mpr ⟨le_rfl, hn⟩)
  apply Fin.ext; rw [nodeAtPos_of_first v (by omega) h0' hocc, v.getElem_zero]; simp

theorem posOfNode_root {n : ℕ} (v : TreeRepresentation n) :
    (posOfNode v ⟨n, by have := v.pos_of_nonempty; omega⟩).val = 0 := by
  rw [← nodeAtPos_zero v]; exact posOfNode_nodeAtPos v (by have := v.pos_of_nonempty; omega)

theorem posOfNode_eq_zero_iff {n : ℕ} (v : TreeRepresentation n) (u : Fin (2 * n)) :
    (posOfNode v u).val = 0 ↔ u = ⟨n, by have := v.pos_of_nonempty; omega⟩ :=
  ⟨fun h ↦ posOfNode_injective v (Fin.ext (h.trans (posOfNode_root v).symm)),
   fun h ↦ h ▸ posOfNode_root v⟩

theorem nodeAtPos_ne_root {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj1 : j + 1 < 2 * n) :
    nodeAtPos v (j + 1) ≠ ⟨n, by have := v.pos_of_nonempty; omega⟩ := fun heq ↦ by
  have h := congrArg (fun w ↦ (posOfNode v w).val) heq
  rw [posOfNode_nodeAtPos v hj1, posOfNode_root v] at h; omega

theorem nodeAtPos_ne_of_ne {n : ℕ} (v : TreeRepresentation n) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < 2 * n) (hj₂ : j₂ < 2 * n) (hne : j₁ ≠ j₂) :
    nodeAtPos v j₁ ≠ nodeAtPos v j₂ := fun heq ↦ by
  have h := congrArg (fun w ↦ (posOfNode v w).val) heq
  rw [posOfNode_nodeAtPos v hj₁, posOfNode_nodeAtPos v hj₂] at h; omega

/-- Parent assigned to `nodeAtPos v (j + 1)` by Cases 2.1–2.4 of the Decoding Algorithm
(`results.tex` lines 81–88) for `0 ≤ j < 2 * n - 1` (defaulting to `n` otherwise). -/
def decodeParentAt {n : ℕ} (v : TreeRepresentation n) (j : ℕ) : Fin (2 * n) :=
  have hn := v.pos_of_nonempty
  if hj1 : j + 1 < 2 * n then
    have hj' : j < v.1.length := by rw [v.length_eq]; omega
    have hj1' : j + 1 < v.1.length := by rw [v.length_eq]; omega
    have hvj := (v.mem_iff).mp (List.getElem_mem hj')
    have hvj1 := (v.mem_iff).mp (List.getElem_mem hj1')
    if occAt v.1 j = 1 then ⟨n + v.1[j]'hj' - 1, by omega⟩
    else if occAt v.1 (j + 1) = 1 then
      let j' := ((List.range' (j + 2) (2 * n - (j + 2))).find?
        (fun k ↦ occAt v.1 k == 2)).getD (2 * n - 1)
      have hj'lt : j' < v.1.length := by
        rw [v.length_eq]; dsimp only [j']
        cases hfind : (List.range' (j + 2) (2 * n - (j + 2))).find?
            (fun k ↦ occAt v.1 k == 2) with
        | none => simp; omega
        | some k =>
          have hmem := List.mem_of_find?_eq_some hfind; rw [List.mem_range'] at hmem; simp; omega
      have hvj' := (v.mem_iff).mp (List.getElem_mem hj'lt); ⟨n + v.1[j']'hj'lt - 1, by omega⟩
    else ⟨n + v.1[j + 1]'hj1' - 1, by omega⟩
  else ⟨n, by omega⟩

theorem decodeParentAt_case212 {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj1 : j + 1 < 2 * n)
    (hj' : j < v.1.length) (ho1 : occAt v.1 j = 1) :
    (decodeParentAt v j).val = n + v.1[j]'hj' - 1 := by simp [decodeParentAt, hj1, ho1]

theorem decodeParentAt_case24 {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj1 : j + 1 < 2 * n)
    (hj1' : j + 1 < v.1.length) (ho1 : occAt v.1 j ≠ 1) (ho2 : occAt v.1 (j + 1) ≠ 1) :
    (decodeParentAt v j).val = n + v.1[j + 1]'hj1' - 1 := by simp [decodeParentAt, hj1, ho1, ho2]

theorem decodeParentAt_case23 {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj1 : j + 1 < 2 * n)
    (hj' : j < v.1.length) (ho1 : occAt v.1 j = 2) (ho2 : occAt v.1 (j + 1) = 1) :
    (decodeParentAt v j).val = n + v.1[j]'hj' := by
  have hx := (v.mem_iff).mp (List.getElem_mem hj')
  have hj_eq := (secondIdx_getElem_of_occ_ne_one v hj' (by omega)).symm
  have hxn : v.1[j]'hj' < n := by
    by_contra hge; have heq : v.1[j]'hj' = n := by omega
    rw [heq, v.secondIdx_last] at hj_eq; omega
  generalize hk₀_def : secondIdx v.1 (v.1[j]'hj' + 1) = k₀
  have hk₀_lt : k₀ < 2 * n := hk₀_def ▸ v.secondIdx_lt_length' (by omega) (by omega)
  have hk₀_occ : occAt v.1 k₀ = 2 :=
    hk₀_def ▸ occAt_secondIdx (by rw [v.count_eq_two (by omega) (by omega)])
  have hk₀_gt : j + 1 < k₀ := by
    have hlt := v.secondIdx_pred_lt_secondIdx (i := v.1[j]'hj' + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, hk₀_def] at hlt
    have hne : j + 1 ≠ k₀ := fun heq ↦ by rw [← heq, ho2] at hk₀_occ; omega
    omega
  have hk₀_get : v.1[k₀]'(by rw [v.length_eq]; exact hk₀_lt) = v.1[j]'hj' + 1 := by
    simp only [← hk₀_def]; exact getElem_secondIdx (by rw [v.count_eq_two (by omega) (by omega)])
  have hfind : (List.range' (j + 2) (2 * n - (j + 2))).find?
      (fun k ↦ occAt v.1 k == 2) = some k₀ := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨beq_iff_eq.mpr hk₀_occ, List.range' (j + 2) (k₀ - (j + 2)),
      List.range' (k₀ + 1) (2 * n - (k₀ + 1)), ?_, ?_⟩
    · have hsp : List.range' (j + 2) (2 * n - (j + 2)) = List.range' (j + 2) (k₀ - (j + 2) + 1) ++
          List.range' (j + 2 + 1 * (k₀ - (j + 2) + 1)) (2 * n - (k₀ + 1)) := by
        rw [List.range'_append,
          (by omega : k₀ - (j + 2) + 1 + (2 * n - (k₀ + 1)) = 2 * n - (j + 2))]
      rw [hsp, List.range'_concat]
      simp only [Nat.one_mul, (by omega : j + 2 + (k₀ - (j + 2)) = k₀),
        (by omega : j + 2 + (k₀ - (j + 2) + 1) = k₀ + 1), List.append_assoc, List.singleton_append]
    · intro k hk; rw [List.mem_range'] at hk
      rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; intro hocc2
      have hk_lt' : k < v.1.length := by rw [v.length_eq]; omega
      have hy := (v.mem_iff).mp (List.getElem_mem hk_lt')
      have hk_eq := (secondIdx_getElem_of_occ_ne_one v hk_lt' (by omega)).symm
      by_cases hyx : v.1[k]'hk_lt' ≤ v.1[j]'hj'
      · by_cases heq : v.1[k]'hk_lt' = v.1[j]'hj'
        · rw [heq] at hk_eq; omega
        · have := v.secondIdx_mono hy.1 (by omega : v.1[k]'hk_lt' < v.1[j]'hj') hx.2; omega
      · by_cases heq : v.1[j]'hj' + 1 = v.1[k]'hk_lt'
        · rw [← heq] at hk_eq; omega
        · have := v.secondIdx_mono (by omega : 1 ≤ v.1[j]'hj' + 1)
            (by omega : v.1[j]'hj' + 1 < v.1[k]'hk_lt') hy.2; omega
  dsimp only [decodeParentAt]; rw [dite_eq_left hj1, ite_eq_right (by omega), ite_eq_left ho2]
  simp only [hfind, Option.getD_some, hk₀_get]; omega

theorem decodeParentAt_spec {n : ℕ} (v : TreeRepresentation n) {j : ℕ} (hj1 : j + 1 < 2 * n) :
    (posOfNode v (decodeParentAt v j)).val < j + 1 ∧ n ≤ (decodeParentAt v j).val ∧
    ∀ u : Fin (2 * n), decodeParentAt v j = u ↔ (u.val = n ∧ j = 0) ∨
      (∃ y, 2 ≤ y ∧ y ≤ n ∧ u.val = n + y - 1 ∧
        (j = firstIdx v.1 y ∨ j = secondIdx v.1 (y - 1))) := by
  have hn := v.pos_of_nonempty; have hj' : j < v.1.length := by rw [v.length_eq]; omega
  have hj1' : j + 1 < v.1.length := by rw [v.length_eq]; omega
  rcases occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx) hj' with ho1 | ho1
  · have hpv := decodeParentAt_case212 v hj1 hj' ho1
    have hx := (v.mem_iff).mp (List.getElem_mem hj')
    have hf := firstIdx_getElem_of_occ_one v hj' ho1
    refine ⟨?_, by omega, fun u ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
    · rw [posOfNode_of_ge v (by omega),
        (by omega : (decodeParentAt v j).val - n + 1 = v.1[j]'hj'), hf]; omega
    · have hval : u.val = n + v.1[j]'hj' - 1 := by rw [← heq, hpv]
      by_cases hx1 : v.1[j]'hj' = 1
      · exact Or.inl ⟨by omega, by rw [← hf, hx1, v.firstIdx_one]⟩
      · exact Or.inr ⟨v.1[j]'hj', by omega, hx.2, hval, Or.inl hf.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨y, hy2, hyn, huy, rfl | rfl⟩)
      · apply Fin.ext; rw [hpv, v.getElem_zero]; omega
      · apply Fin.ext; rw [hpv, getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hyn⟩)]; omega
      · have := occAt_secondIdx (v := v.1) (x := y - 1)
          (by rw [v.count_eq_two (by omega) (by omega)]); omega
  · rcases occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx) hj1' with ho2 | ho2
    · have hpv := decodeParentAt_case23 v hj1 hj' ho1 ho2
      have hx := (v.mem_iff).mp (List.getElem_mem hj')
      have hs := secondIdx_getElem_of_occ_ne_one v hj' (by omega)
      have hxn : v.1[j]'hj' < n := by
        by_contra hge; have heq : v.1[j]'hj' = n := by omega
        rw [heq, v.secondIdx_last] at hs; omega
      have hlt := v.firstIdx_lt_secondIdx_pred (i := v.1[j]'hj' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hlt; refine ⟨?_, by omega, fun u ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
      · rw [posOfNode_of_ge v (by omega),
          (by omega : (decodeParentAt v j).val - n + 1 = v.1[j]'hj' + 1)]; omega
      · exact Or.inr ⟨v.1[j]'hj' + 1, by omega, by omega, by rw [← heq, hpv]; omega,
          Or.inr (by simp [hs])⟩
      · rintro (⟨_, rfl⟩ | ⟨y, hy2, hyn, huy, rfl | rfl⟩)
        · have := occAt_firstIdx ((v.mem_iff).mpr ⟨le_rfl, hn⟩); rw [v.firstIdx_one] at this; omega
        · have := occAt_firstIdx ((v.mem_iff).mpr ⟨by omega, hyn⟩); omega
        · apply Fin.ext
          rw [hpv, getElem_secondIdx (by rw [v.count_eq_two (by omega) (by omega)])]; omega
    · generalize hx_def : v.1[j]'hj' = x, hz_def : v.1[j + 1]'hj1' = z
      have hpv : (decodeParentAt v j).val = n + z - 1 :=
        hz_def ▸ decodeParentAt_case24 v hj1 hj1' (by omega) (by omega)
      have hx_mem := hx_def ▸ (v.mem_iff).mp (List.getElem_mem hj')
      have hy_mem := hz_def ▸ (v.mem_iff).mp (List.getElem_mem hj1')
      have hs_raw := hz_def ▸ secondIdx_getElem_of_occ_ne_one v hj1' (by omega)
      have hsx_raw := hx_def ▸ secondIdx_getElem_of_occ_ne_one v hj' (by omega)
      have hy_gt : 2 ≤ z := by
        by_contra hle; have hy1 : z = 1 := by omega
        by_cases heq : 1 = x
        · rw [hy1, heq] at hs_raw; omega
        · have := v.secondIdx_mono le_rfl (by omega : 1 < x) hx_mem.2; rw [hy1] at hs_raw; omega
      have hprev : j = secondIdx v.1 (z - 1) := by
        have hxz : x < z := by
          by_contra hge; by_cases heq : z = x
          · rw [heq] at hs_raw; omega
          · have := v.secondIdx_mono hy_mem.1 (by omega : z < x) hx_mem.2; omega
        have hle_j : j ≤ secondIdx v.1 (z - 1) := by
          by_cases heq : x = z - 1
          · rw [← heq, hsx_raw]
          · have := v.secondIdx_mono hx_mem.1 (by omega : x < z - 1) (by omega : z - 1 ≤ n); omega
        have hlt_j1 := v.secondIdx_pred_lt_secondIdx hy_gt hy_mem.2; omega
      refine ⟨?_, by omega, fun u ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
      · rw [posOfNode_of_ge v (by omega), (by omega : (decodeParentAt v j).val - n + 1 = z)]
        have := firstIdx_lt_secondIdx v.1 z; omega
      · exact Or.inr ⟨z, hy_gt, hy_mem.2, by rw [← heq, hpv], Or.inr hprev⟩
      · rintro (⟨_, hj0⟩ | ⟨y, hy2, hyn, huy, hj_eq | hj_eq⟩)
        · have := occAt_firstIdx ((v.mem_iff).mpr ⟨le_rfl, hn⟩)
          rw [v.firstIdx_one, ← hj0] at this; omega
        · have := occAt_firstIdx ((v.mem_iff).mpr ⟨by omega, hyn⟩); rw [← hj_eq] at this; omega
        · have hyz : y = z := by
            by_contra hne; by_cases hlt : y < z
            · have := v.secondIdx_mono (by omega : 1 ≤ y - 1) (by omega : y - 1 < z - 1)
                (by omega); omega
            · have := v.secondIdx_mono (by omega : 1 ≤ z - 1) (by omega : z - 1 < y - 1)
                (by omega); omega
          apply Fin.ext; rw [hpv, ← hyz]; omega

/-- Decoded rooted binary phylogenetic tree (`Decoding Algorithm`, `results.tex` lines 71–90). -/
def decode {n : ℕ} (v : TreeRepresentation n) : PhylogeneticTree n where
  root := ⟨n, by have := v.pos_of_nonempty; omega⟩
  parent u := if (posOfNode v u).val = 0 then ⟨n, by have := v.pos_of_nonempty; omega⟩
    else decodeParentAt v ((posOfNode v u).val - 1)
  depth u := (posOfNode v u).val; root_nonleaf := le_rfl
  parent_root := by simp [posOfNode_root]
  depth_root := posOfNode_root v; depth_lt u := (posOfNode v u).isLt
  depth_parent_lt u hu := by
    have hne0 : (posOfNode v u).val ≠ 0 :=
      fun h0 ↦ hu ((posOfNode_eq_zero_iff v u).mp h0)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
    have := (decodeParentAt_spec v (j := (posOfNode v u).val - 1)
      (by have := (posOfNode v u).isLt; omega)).1
    omega
  parent_nonleaf u hu := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h fun h0 ↦ hu ((posOfNode_eq_zero_iff v u).mp h0))]
    exact (decodeParentAt_spec v (j := (posOfNode v u).val - 1)
      (by have := (posOfNode v u).isLt; omega)).2.1
  root_outdeg_one := by
    have hn := v.pos_of_nonempty; refine ⟨nodeAtPos v 1, ⟨nodeAtPos_ne_root v (by omega), ?_⟩, ?_⟩
    · have hp1 : (posOfNode v (nodeAtPos v 1)).val = 1 := posOfNode_nodeAtPos v (by omega)
      rw [ite_eq_right_iff.mpr (by omega)]; simp only [hp1, Nat.sub_self]
      exact ((decodeParentAt_spec v (j := 0) (by omega)).2.2 _).mpr (Or.inl ⟨rfl, rfl⟩)
    · intro c ⟨hcr, hpar⟩
      have hne0 : (posOfNode v c).val ≠ 0 :=
        fun h0 ↦ hcr ((posOfNode_eq_zero_iff v c).mp h0)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)] at hpar
      rcases ((decodeParentAt_spec v (j := (posOfNode v c).val - 1)
        (by have := (posOfNode v c).isLt; omega)).2.2 _).mp hpar with
        ⟨_, hj0⟩ | ⟨y, hy2, _, huy, _⟩
      · apply posOfNode_injective v; ext; rw [posOfNode_nodeAtPos v (by omega)]; omega
      · dsimp at huy; omega
  internal_outdeg_two u hu hroot := by
    have hn := v.pos_of_nonempty; set y := u.val - n + 1
    have hy2 : 2 ≤ y := by have : u.val ≠ n := fun h ↦ hroot (Fin.ext h); omega
    have hyn : y ≤ n := by omega
    have hj₁_lt := v.firstIdx_lt_secondIdx_pred hy2 hyn
    have hk_lt := v.secondIdx_pred_lt_secondIdx hy2 hyn
    have hsy_lt := v.secondIdx_lt_length' (by omega) hyn
    refine ⟨nodeAtPos v (firstIdx v.1 y + 1), nodeAtPos v (secondIdx v.1 (y - 1) + 1),
      nodeAtPos_ne_of_ne v (by omega) (by omega) (by omega),
      nodeAtPos_ne_root v (by omega), nodeAtPos_ne_root v (by omega), ?_⟩
    intro c hcr
    have hne0 : (posOfNode v c).val ≠ 0 :=
      fun h0 ↦ hcr ((posOfNode_eq_zero_iff v c).mp h0)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      (decodeParentAt_spec v (j := (posOfNode v c).val - 1)
        (by have := (posOfNode v c).isLt; omega)).2.2 u]
    refine ⟨?_, ?_⟩
    · rintro (⟨hu0, _⟩ | ⟨y', _, _, huy', hcase⟩)
      · dsimp only [y] at hy2; omega
      · have hy_eq : y' = y := by dsimp only [y]; omega
        rw [hy_eq] at hcase; rcases hcase with h1 | h2
        · left; apply posOfNode_injective v; ext; rw [posOfNode_nodeAtPos v (by omega)]; omega
        · right; apply posOfNode_injective v; ext; rw [posOfNode_nodeAtPos v (by omega)]; omega
    · rintro (rfl | rfl)
      · right; refine ⟨y, hy2, hyn, by dsimp only [y]; omega, Or.inl ?_⟩
        rw [posOfNode_nodeAtPos v (by omega), Nat.add_sub_cancel]
      · right; refine ⟨y, hy2, hyn, by dsimp only [y]; omega, Or.inr ?_⟩
        rw [posOfNode_nodeAtPos v (by omega), Nat.add_sub_cancel]

theorem decode_parent_of_ne_root {n : ℕ} (v : TreeRepresentation n) {u : Fin (2 * n)}
    (hu : u ≠ (decode v).root) :
    (decode v).parent u = decodeParentAt v ((posOfNode v u).val - 1) :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h fun h0 ↦ hu ((posOfNode_eq_zero_iff v u).mp h0))

theorem decode_root_def {n : ℕ} (v : TreeRepresentation n) :
    (decode v).root = ⟨n, by have := v.pos_of_nonempty; omega⟩ := rfl

theorem decode_parent_def {n : ℕ} (v : TreeRepresentation n) (u : Fin (2 * n)) :
    (decode v).parent u =
      if (posOfNode v u).val = 0 then ⟨n, by have := v.pos_of_nonempty; omega⟩
      else decodeParentAt v ((posOfNode v u).val - 1) := rfl

theorem decode_depth_def {n : ℕ} (v : TreeRepresentation n) (u : Fin (2 * n)) :
    (decode v).depth u = (posOfNode v u).val := rfl

end Decoding

/-! ### 2. Appendix Counting Bijection (`(2n - 3)!!`) and Concrete `n = 5` Verification -/

section CountingAndExample

/-- Index shift induced by inserting an element at 0-based position `p`. -/
private def shiftIdx (p k : ℕ) : ℕ := if p ≤ k then k + 1 else k

private theorem shiftIdx_lt_shiftIdx {p k₁ k₂ : ℕ} : shiftIdx p k₁ < shiftIdx p k₂ ↔ k₁ < k₂ := by
  dsimp only [shiftIdx]; split_ifs <;> omega

/-- Insert `n` at 0-based position `p` and append `n` at the end of `l`. -/
def insertAtAndEnd (n p : ℕ) (l : List ℕ) : List ℕ := l.take p ++ [n] ++ l.drop p ++ [n]

private theorem filter_ne_of_not_mem {n : ℕ} {l : List ℕ} (hnot : n ∉ l) :
    l.filter (fun x ↦ decide (x ≠ n)) = l :=
  List.filter_eq_self.mpr (fun _ hx ↦ decide_eq_true (fun h ↦ hnot (h ▸ hx)))

private theorem filter_ne_insertAtAndEnd {n p : ℕ} {l : List ℕ} (hnot : n ∉ l) :
    (insertAtAndEnd n p l).filter (fun x ↦ decide (x ≠ n)) = l := by
  dsimp only [insertAtAndEnd]
  simp only [List.filter_append, List.filter_cons, decide_eq_true_eq, ne_eq, not_true_eq_false,
    ↓reduceIte, List.filter_nil, List.append_nil]
  rw [filter_ne_of_not_mem (fun h ↦ hnot (List.mem_of_mem_take h)),
    filter_ne_of_not_mem (fun h ↦ hnot (List.mem_of_mem_drop h)), List.take_append_drop]

private theorem not_mem_take_of_le_firstIdx {l : List ℕ} {p i : ℕ} (hp : p ≤ firstIdx l i) :
    i ∉ l.take p := fun hmem ↦ by
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take, Nat.lt_min] at hk; rw [List.getElem_take] at hkeq
  have := firstIdx_le_of_getElem hk.2; rw [hkeq] at this; omega

private theorem secondIdx_append_of_two_le_count {l₁ l₂ : List ℕ} {x : ℕ} (hc : 2 ≤ l₁.count x) :
    secondIdx (l₁ ++ l₂) x = secondIdx l₁ x := by
  have hx : x ∈ l₁ := List.count_pos_iff.mp (by omega)
  have h2 := secondIdx_lt_length_of_two_le_count hc
  have h2' : firstIdx l₁ x + 1 + (l₁.drop (firstIdx l₁ x + 1)).idxOf x < l₁.length := h2
  dsimp only [secondIdx_def]
  rw [firstIdx_append_of_mem hx, List.drop_append_of_le_length (by omega), List.idxOf_append]
  have hx_drop : x ∈ l₁.drop (firstIdx l₁ x + 1) :=
    List.mem_iff_getElem.mpr ⟨_, by rw [List.length_drop]; omega, List.getElem_idxOf _⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_drop h)]

private theorem firstIdx_insertAtAndEnd {n p i : ℕ} {l : List ℕ} (hp : p ≤ l.length)
    (hni : i ≠ n) (hi : i ∈ l) : firstIdx (insertAtAndEnd n p l) i = shiftIdx p (firstIdx l i) := by
  dsimp only [insertAtAndEnd, shiftIdx]; rw [List.append_assoc (l.take p ++ [n])]
  have hsplit : l = l.take p ++ l.drop p := (List.take_append_drop p l).symm
  by_cases hlt : firstIdx l i < p
  · have hmem_take : i ∈ l.take p :=
      List.mem_iff_getElem.mpr ⟨firstIdx l i, by simp; omega, by simp [getElem_firstIdx hi]⟩
    have hrhs : firstIdx l i = firstIdx (l.take p) i := by
      conv_lhs => rw [hsplit, firstIdx_append_of_mem hmem_take]
    rw [List.append_assoc (l.take p), firstIdx_append_of_mem hmem_take,
      ite_eq_right_iff.mpr (by omega), hrhs]
  · have hnot_take := not_mem_take_of_le_firstIdx (by omega : p ≤ firstIdx l i)
    rw [firstIdx_append_of_not_mem (by simp [hnot_take, hni]), ite_eq_left_iff.mpr (by omega)]
    have hfi_l : firstIdx l i = p + firstIdx (l.drop p) i := by
      conv_lhs => rw [hsplit, firstIdx_append_of_not_mem hnot_take]; simp [Nat.min_eq_left hp]
    have hi_drop : i ∈ l.drop p := by
      rw [hsplit] at hi; exact (List.mem_append.mp hi).resolve_left hnot_take
    rw [firstIdx_append_of_mem hi_drop]; simp [Nat.min_eq_left hp, hfi_l]; omega

private theorem secondIdx_insertAtAndEnd {n p i : ℕ} {l : List ℕ} (hp : p ≤ l.length)
    (hni : i ≠ n) (hc : 2 ≤ l.count i) :
    secondIdx (insertAtAndEnd n p l) i = shiftIdx p (secondIdx l i) := by
  have hi : i ∈ l := List.count_pos_iff.mp (by omega)
  have hsplit : l = l.take p ++ l.drop p := (List.take_append_drop p l).symm
  have hcnt_sum : (l.take p).count i + (l.drop p).count i = l.count i := by
    conv_rhs => rw [hsplit, List.count_append]
  dsimp only [insertAtAndEnd, shiftIdx]; rw [List.append_assoc (l.take p ++ [n])]
  by_cases hlt2 : secondIdx l i < p
  · have hcnt_take : 2 ≤ (l.take p).count i := by
      have h1 : firstIdx l i < (l.take p).length := by
        have := firstIdx_lt_secondIdx l i; simp; omega
      have h2 : secondIdx l i < (l.take p).length := by simp; omega
      have hg1 : (l.take p)[firstIdx l i]'h1 = i := by simp [getElem_firstIdx hi]
      have hg2 : (l.take p)[secondIdx l i]'h2 = i := by simp [getElem_secondIdx hc]
      rw [← hg2]
      exact two_le_count_of_getElem_eq (firstIdx_lt_secondIdx l i) h2 (hg1.trans hg2.symm)
    rw [List.append_assoc (l.take p), secondIdx_append_of_two_le_count hcnt_take,
      ite_eq_right_iff.mpr (by omega)]
    conv_rhs => rw [hsplit, secondIdx_append_of_two_le_count hcnt_take]
  · rw [ite_eq_left_iff.mpr (by omega)]
    by_cases hlt1 : firstIdx l i < p
    · have hmem_take : i ∈ l.take p :=
        List.mem_iff_getElem.mpr ⟨firstIdx l i, by simp; omega, by simp [getElem_firstIdx hi]⟩
      have hcnt1 : (l.take p).count i = 1 := by
        have := List.count_pos_iff.mpr hmem_take; by_contra hne1
        have hs_take := secondIdx_lt_length_of_two_le_count (by omega : 2 ≤ (l.take p).count i)
        have hs_eq : secondIdx l i = secondIdx (l.take p) i := by
          conv_lhs => rw [hsplit, secondIdx_append_of_two_le_count (by omega)]
        simp only [List.length_take] at hs_take; omega
      have hi_drop : i ∈ l.drop p := List.count_pos_iff.mp (by omega)
      rw [List.append_assoc (l.take p), secondIdx_append_of_count_eq_one hcnt1,
        firstIdx_append_of_not_mem (by simp [hni]), firstIdx_append_of_mem hi_drop]
      have hs_l : secondIdx l i = (l.take p).length + firstIdx (l.drop p) i := by
        conv_lhs => rw [hsplit, secondIdx_append_of_count_eq_one hcnt1]
      simp [Nat.min_eq_left hp, hs_l]; omega
    · have hnot_take := not_mem_take_of_le_firstIdx (by omega : p ≤ firstIdx l i)
      have hcnt_take0 : (l.take p).count i = 0 := List.count_eq_zero.mpr hnot_take
      rw [secondIdx_append_of_not_mem (by simp [hnot_take, hni]),
        secondIdx_append_of_two_le_count (by omega)]
      have hs_l : secondIdx l i = (l.take p).length + secondIdx (l.drop p) i := by
        conv_lhs => rw [hsplit, secondIdx_append_of_not_mem hnot_take]
      simp [Nat.min_eq_left hp, hs_l]; omega

private theorem eq_insertAtAndEnd_of_treeRep {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    let v' := v.1.filter (fun x ↦ decide (x ≠ n))
    v.1 = insertAtAndEnd n (firstIdx v.1 n) v' := by
  intro v'; have hlen : v.1.length = 2 * n := v.length_eq
  have hcnt_n : v.1.count n = 2 := v.count_eq_two (by omega) le_rfl
  have hlast : secondIdx v.1 n = 2 * n - 1 := v.secondIdx_last
  have hfirst_lt : firstIdx v.1 n < 2 * n - 1 := by have := firstIdx_lt_secondIdx v.1 n; omega
  have hsplit_end : v.1 = v.1.take (2 * n - 1) ++ [n] := by
    have h1 := (List.take_append_drop (2 * n - 1) v.1).symm
    have hdrop : v.1.drop (2 * n - 1) = [n] := by
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
        (by simp [hlen]; omega : (v.1.drop (2 * n - 1)).length = 1)
      have hget : v.1[2 * n - 1]'(by omega) = n := by
        have hg := getElem_secondIdx (by omega : 2 ≤ v.1.count n); simp only [hlast] at hg; exact hg
      have hget0 : (v.1.drop (2 * n - 1))[0]'(by rw [ha]; simp) = a := by simp [ha]
      rw [List.getElem_drop] at hget0; simp only [Nat.add_zero] at hget0; rw [ha, ← hget0, hget]
    rwa [hdrop] at h1
  set pre := v.1.take (2 * n - 1); have hpre_len : pre.length = 2 * n - 1 := by simp [pre, hlen]
  have hcnt_pre : pre.count n = 1 := by
    have hsum : v.1.count n = pre.count n + [n].count n := by
      conv_lhs => rw [hsplit_end, List.count_append]
    simp at hsum; omega
  set p := firstIdx v.1 n
  have hp_pre : firstIdx pre n = p := by
    have h1 : firstIdx v.1 n = firstIdx pre n := by
      conv_lhs => rw [hsplit_end, firstIdx_append_of_mem (List.count_pos_iff.mp (by omega))]
    exact h1.symm
  have hpre_split : pre = pre.take p ++ [n] ++ pre.drop (p + 1) := by
    have h1 := (List.take_append_drop p pre).symm
    have hdrop : pre.drop p = [n] ++ pre.drop (p + 1) := by
      rw [List.singleton_append, ← List.getElem_cons_drop (h := by omega)]; congr 1
      have hg := getElem_firstIdx (List.count_pos_iff.mp (by omega) : n ∈ pre)
      simp only [hp_pre] at hg; exact hg
    rw [hdrop, ← List.append_assoc] at h1; exact h1
  have hsum_pre : pre.count n = (pre.take p).count n + 1 + (pre.drop (p + 1)).count n := by
    conv_lhs => rw [hpre_split, List.count_append, List.count_append]; simp
  have hnot_a : n ∉ pre.take p := fun h ↦ by have := List.count_pos_iff.mpr h; omega
  have hnot_b : n ∉ pre.drop (p + 1) := fun h ↦ by have := List.count_pos_iff.mpr h; omega
  have hv'_eq : v' = pre.take p ++ pre.drop (p + 1) := by
    dsimp only [v']; conv_lhs => rw [hsplit_end, hpre_split]
    simp only [List.filter_append, List.filter_cons, decide_eq_true_eq, ne_eq, not_true_eq_false,
      ↓reduceIte, List.filter_nil, List.append_nil, filter_ne_of_not_mem hnot_a,
      filter_ne_of_not_mem hnot_b]
  have hpa_len : (pre.take p).length = p := by simp [hpre_len]; omega
  dsimp only [insertAtAndEnd]
  rw [hv'_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
    ← hpre_split, ← hsplit_end]

/-- Remove the first and second occurrences of `n` from a tree representation on `{1, ..., n}`
to obtain a tree representation on `{1, ..., n - 1}` (`appendix.tex` lines 9–10). -/
def removeLastTaxon (n : ℕ) (hn : 2 ≤ n) (v : TreeRepresentation n) :
    TreeRepresentation (n - 1) :=
  ⟨v.1.filter (fun x ↦ decide (x ≠ n)), by
    set v' := v.1.filter (fun x ↦ decide (x ≠ n))
    have hdecomp := eq_insertAtAndEnd_of_treeRep hn v; dsimp only at hdecomp
    set p := firstIdx v.1 n
    have hlen' : v'.length = 2 * (n - 1) := by
      have hl := congrArg List.length hdecomp; dsimp only [insertAtAndEnd] at hl
      simp only [List.length_append, List.length_singleton, v.length_eq] at hl
      have htd : (v'.take p).length + (v'.drop p).length = v'.length := by
        rw [← List.length_append, List.take_append_drop]
      dsimp only [v'] at htd ⊢; omega
    have hp_le : p ≤ v'.length := by
      have := firstIdx_lt_secondIdx v.1 n; have := v.secondIdx_last; omega
    have hcnt' : ∀ i, 1 ≤ i → i ≤ n - 1 → v'.count i = 2 := by
      intro i hi1 hin; have hc := v.count_eq_two hi1 (by omega)
      conv_lhs at hc => rw [hdecomp]; dsimp only [insertAtAndEnd]
      simp only [List.count_append, List.count_singleton, beq_iff_eq] at hc
      rw [ite_eq_right_iff.mpr (by omega)] at hc
      have hsum : (v'.take p).count i + (v'.drop p).count i = v'.count i := by
        rw [← List.count_append, List.take_append_drop]
      dsimp only [v'] at hsum ⊢; omega
    refine ⟨hlen', hcnt', ?_, ?_, ?_⟩
    · have h0 := v.head?_eq_some_one; have h1_ne : (1 : ℕ) ≠ n := by omega
      cases hv : v.1 with
      | nil => rw [hv] at h0; simp at h0
      | cons a t =>
        rw [hv] at h0; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
        simp [v', hv, h1_ne]
    · intro i hi2 hin
      have hi_mem : i ∈ v' := List.count_pos_iff.mp (by rw [hcnt' i (by omega) hin]; omega)
      have hc2 : 2 ≤ v'.count (i - 1) := by rw [hcnt' (i - 1) (by omega) (by omega)]
      have hlt := v.firstIdx_lt_secondIdx_pred hi2 (by omega)
      conv_lhs at hlt => rw [hdecomp]
      conv_rhs at hlt => rw [hdecomp]
      rwa [firstIdx_insertAtAndEnd hp_le (by omega) hi_mem,
        secondIdx_insertAtAndEnd hp_le (by omega) hc2, shiftIdx_lt_shiftIdx] at hlt
    · intro i hi2 hin
      have hc1 : 2 ≤ v'.count (i - 1) := by rw [hcnt' (i - 1) (by omega) (by omega)]
      have hc2 : 2 ≤ v'.count i := by rw [hcnt' i (by omega) hin]
      have hlt := v.secondIdx_pred_lt_secondIdx hi2 (by omega)
      conv_lhs at hlt => rw [hdecomp]
      conv_rhs at hlt => rw [hdecomp]
      rwa [secondIdx_insertAtAndEnd hp_le (by omega) hc1,
        secondIdx_insertAtAndEnd hp_le (by omega) hc2, shiftIdx_lt_shiftIdx] at hlt⟩

/-- Insert the first occurrence of `n` after index `0` at offset `pos.val` (i.e. at 0-based
index `1 + pos.val`) and append the second occurrence of `n` at the end (`appendix.tex` lines
10–11). -/
def insertLastTaxon (n : ℕ) (hn : 2 ≤ n) (pos : Fin (2 * n - 3))
    (v : TreeRepresentation (n - 1)) : TreeRepresentation n :=
  ⟨insertAtAndEnd n (1 + pos.val) v.1, by
    set p := 1 + pos.val; have hlen_v : v.1.length = 2 * (n - 1) := v.length_eq
    have hp_le : p ≤ v.1.length := by omega
    have hnot : n ∉ v.1 := fun hmem ↦ by have := (v.mem_iff).mp hmem; omega
    have hlen : (insertAtAndEnd n p v.1).length = 2 * n := by
      dsimp only [insertAtAndEnd]; simp [hlen_v]; omega
    have hcnt : ∀ i, 1 ≤ i → i ≤ n → (insertAtAndEnd n p v.1).count i = 2 := by
      intro i hi1 hin; dsimp only [insertAtAndEnd]
      simp only [List.count_append, List.count_singleton, beq_iff_eq]
      have hsum : (v.1.take p).count i + (v.1.drop p).count i = v.1.count i := by
        rw [← List.count_append, List.take_append_drop]
      by_cases hin_eq : i = n
      · subst i; have := List.count_eq_zero.mpr hnot; simp only [↓reduceIte]; omega
      · have := v.count_eq_two hi1 (by omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hin_eq)]; omega
    have hf_n : firstIdx (insertAtAndEnd n p v.1) n = p := by
      dsimp only [insertAtAndEnd]
      rw [List.append_assoc (v.1.take p ++ [n]), List.append_assoc (v.1.take p),
        firstIdx_append_of_not_mem (fun hmem ↦ hnot (List.mem_of_mem_take hmem))]
      simp only [firstIdx_def, List.cons_append, List.idxOf_cons_self, List.length_take]; omega
    have hs_n : secondIdx (insertAtAndEnd n p v.1) n = 2 * n - 1 := by
      have hc_pre : (v.1.take p ++ [n] ++ v.1.drop p).count n = 1 := by
        simp [List.count_append, List.count_eq_zero.mpr (fun hm ↦ hnot (List.mem_of_mem_take hm)),
          List.count_eq_zero.mpr (fun hm ↦ hnot (List.mem_of_mem_drop hm))]
      dsimp only [insertAtAndEnd]; rw [secondIdx_append_of_count_eq_one hc_pre]
      simp [firstIdx_def, hlen_v]; omega
    refine ⟨hlen, hcnt, ?_, ?_, ?_⟩
    · dsimp only [insertAtAndEnd]; rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_left (by simp [hlen_v]; omega), List.getElem?_take_of_lt (by omega)]
      exact v.head?_eq_some_one
    · intro i hi2 hin; by_cases hin_eq : i = n
      · subst i; rw [hf_n, secondIdx_insertAtAndEnd hp_le (by omega)
          (by rw [v.count_eq_two (by omega) le_rfl])]
        dsimp only [shiftIdx]; rw [v.secondIdx_last]; split_ifs <;> omega
      · rw [firstIdx_insertAtAndEnd hp_le hin_eq ((v.mem_iff).mpr ⟨by omega, by omega⟩),
          secondIdx_insertAtAndEnd hp_le (by omega) (by rw [v.count_eq_two (by omega) (by omega)]),
          shiftIdx_lt_shiftIdx]; exact v.firstIdx_lt_secondIdx_pred hi2 (by omega)
    · intro i hi2 hin; by_cases hin_eq : i = n
      · subst i; rw [hs_n, secondIdx_insertAtAndEnd hp_le (by omega)
          (by rw [v.count_eq_two (by omega) le_rfl])]
        dsimp only [shiftIdx]; rw [v.secondIdx_last]; split_ifs <;> omega
      · rw [secondIdx_insertAtAndEnd hp_le (by omega)
            (by rw [v.count_eq_two (by omega) (by omega)]),
          secondIdx_insertAtAndEnd hp_le hin_eq (by rw [v.count_eq_two (by omega) (by omega)]),
          shiftIdx_lt_shiftIdx]; exact v.secondIdx_pred_lt_secondIdx hi2 (by omega)⟩

theorem one_le_firstIdx_last {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    1 ≤ firstIdx v.1 n := by
  by_contra h0; have hget := getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, le_rfl⟩)
  have h0' : firstIdx v.1 n = 0 := by omega
  simp only [h0', v.getElem_zero] at hget; omega

/-- Bijection `TreeRepresentation n ≃ Fin (2 * n - 3) × TreeRepresentation (n - 1)` for `n ≥ 2`
(`appendix.tex` lines 8–13). -/
def treeRepresentationSuccEquiv (n : ℕ) (hn : 2 ≤ n) :
    TreeRepresentation n ≃ Fin (2 * n - 3) × TreeRepresentation (n - 1) where
  toFun v := have := v.firstIdx_lt_secondIdx_pred hn le_rfl
    have := v.secondIdx_pred_lt_secondIdx hn le_rfl
    have := v.secondIdx_last; have := one_le_firstIdx_last hn v
    (⟨firstIdx v.1 n - 1, by omega⟩, removeLastTaxon n hn v)
  invFun p := insertLastTaxon n hn p.1 p.2
  left_inv v := by
    apply TreeRepresentation.ext; have hdecomp := eq_insertAtAndEnd_of_treeRep hn v
    have := one_le_firstIdx_last hn v; dsimp only [insertLastTaxon, removeLastTaxon] at hdecomp ⊢
    rw [(by omega : 1 + (firstIdx v.1 n - 1) = firstIdx v.1 n)]; exact hdecomp.symm
  right_inv p := by
    obtain ⟨pos, v⟩ := p; dsimp only
    have hnot : n ∉ v.1 := fun hmem ↦ by have := (v.mem_iff).mp hmem; omega
    have hpos_eq : firstIdx (insertLastTaxon n hn pos v).1 n - 1 = pos.val := by
      dsimp only [insertLastTaxon, insertAtAndEnd]
      rw [List.append_assoc (v.1.take (1 + pos.val) ++ [n]),
        List.append_assoc (v.1.take (1 + pos.val)),
        firstIdx_append_of_not_mem (fun hmem ↦ hnot (List.mem_of_mem_take hmem))]
      simp only [firstIdx_def, List.cons_append, List.idxOf_cons_self, List.length_take,
        v.length_eq]
      omega
    exact Prod.ext (Fin.ext hpos_eq) (TreeRepresentation.ext (filter_ne_insertAtAndEnd hnot))

/-- Finite type instance on `TreeRepresentation n` via embedding into
`Fin (2 * n) → Fin (n + 1)`. -/
noncomputable instance instFintypeTreeRepresentation (n : ℕ) : Fintype (TreeRepresentation n) :=
  Fintype.ofInjective (fun (v : TreeRepresentation n) (i : Fin (2 * n)) ↦
      (⟨v.1[i.val]'(by rw [v.length_eq]; exact i.isLt), by
        have := (v.mem_iff).mp (List.getElem_mem (by rw [v.length_eq]; exact i.isLt)); omega⟩ :
        Fin (n + 1)))
    (fun v₁ v₂ h ↦ TreeRepresentation.ext (List.ext_getElem (by rw [v₁.length_eq, v₂.length_eq])
      (fun i h1 _ ↦ by
        have hi : i < 2 * n := by rw [← v₁.length_eq]; exact h1
        simpa using congrArg (fun f ↦ (f ⟨i, hi⟩).val) h)))

/-- Counting formula (`appendix.tex` lines 12–13): the number of tree representation vectors on
`n ≥ 1` taxa is `(2n - 3)!!`. -/
theorem card_treeRepresentation (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (TreeRepresentation n) = Nat.doubleFactorial (2 * n - 3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have huniq : Unique (TreeRepresentation 1) :=
      { default := ⟨[1, 1], ⟨rfl, fun i hi1 hi2 ↦ by cases (by omega : i = 1); rfl,
          rfl, fun _ hi2 hi1 ↦ by omega, fun _ hi2 hi1 ↦ by omega⟩⟩
        uniq v := by
          apply TreeRepresentation.ext; have hl : v.1.length = 2 := v.length_eq
          have h0 : v.1[0]'(by omega) = 1 := v.getElem_zero
          have h1 : v.1[1]'(by omega) = 1 := by
            have hg := getElem_secondIdx (by rw [v.count_eq_two le_rfl le_rfl])
            simp only [v.secondIdx_last] at hg; exact hg
          match hv : v.1 with
          | [] | [_] | _ :: _ :: _ :: _ => simp [hv] at hl
          | [a, b] => simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
                      subst h0 h1; rfl }
    rw [Fintype.card_unique]; rfl
  | succ m hm ih =>
    rw [Fintype.card_congr (treeRepresentationSuccEquiv (m + 1) (by omega)), Fintype.card_prod,
      Fintype.card_fin, Nat.add_sub_cancel, ih]
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2'
    · rfl
    · rw [(by omega : 2 * (m + 1) - 3 = (2 * m - 3) + 2), Nat.doubleFactorial_add_two]

/-- Concrete `n = 5` vector `(1, 3, 2, 1̲, 2̲, 5, 4, 3̲, 4̲, 5̲)` (`results.tex` line 102) satisfies
`Definition 1`. -/
theorem example5_isTreeRepresentation :
    IsTreeRepresentation 5 [1, 3, 2, 1, 2, 5, 4, 3, 4, 5] := by
  refine ⟨rfl, fun i hi1 hi5 ↦ ?_, rfl, fun i hi2 hi5 ↦ ?_, fun i hi2 hi5 ↦ ?_⟩
  · rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl <;> decide
  · rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl <;> decide

/-- Bundled `n = 5` tree representation vector from `results.tex` line 102. -/
def example5Vec : TreeRepresentation 5 :=
  ⟨[1, 3, 2, 1, 2, 5, 4, 3, 4, 5], example5_isTreeRepresentation⟩

/-- Verification of the 9 decoded edges of `(1, 3, 2, 1̲, 2̲, 5, 4, 3̲, 4̲, 5̲)` (`results.tex`
lines 109–118; 0-based vertex indices `u.val = label - 1`). -/
theorem example5_edgeSet : (decode example5Vec).edgeSet =
    {(5, 7), (7, 6), (6, 0), (6, 1), (7, 9), (9, 8), (8, 2), (8, 3), (9, 4)} := by
  decide

end CountingAndExample

end Papers.arxiv_2405_07110
