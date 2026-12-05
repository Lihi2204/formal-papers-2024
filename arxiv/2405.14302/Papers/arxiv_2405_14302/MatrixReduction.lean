module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kerber and Florian Russold,
   "Graphcode: Learning from multiparameter persistent homology using graph neural networks",
   arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original paper copyright (c) 2024
   Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Tactic.FinCases

/-!
# `ZMod 2` Column Matrix Reduction and Batched Bifiltration Reduction

This module formalizes left-to-right column matrix reduction over `ZMod 2` and out-of-order
batched column reduction across horizontal slices under standard Lean axioms.

## Main declarations

- `colVec`, `colPivot`, `IsColReduced`, `max_colPivot_of_sum_isColReduced`,
  `linearIndependent_colVec_of_isColReduced`
- `findPivotCol`, `reduceVecStep`, `reducePrefixCols`, `reduceCols`, `reduceColTrace`,
  `isColReduced_reduceCols`, `span_prefix_colVec_reduceCols`, `span_colVec_reduceCols`,
  `reducePrefixCols_colVec_eq_reduceCols_of_mem_trace`, `isChain_colPivot_reduceColTrace`,
  `reduceColTrace_nodup`, `colVec_eq_sum_reduceColTrace_add_reduceCols`,
  `basis_colDeath_le_of_reduceCols`, `rowBirth_pivot_le_colDeath_of_reduceCols`
- `sliceMatrix`, `insertBatch`, `batchedReduced`, `isColReduced_batchedReduced`,
  `span_prefix_colVec_batchedReduced`, `span_colDeath_le_batchedReduced`,
  `basis_colDeath_le_of_batchedReduced`, `rowBirth_pivot_le_colDeath_of_batchedReduced`,
  `batchedReduced_step_decomposition`

## Source correspondence

- `arXiv:2405.14302v1`, Section 4 and Appendix B
  (`\label{app:computation}`, lines 750–837):
  - Standard `ZMod 2` column reduction and reducedness of added columns (`\label{prop:reduced}`,
    lines 750–776): `colPivot`, `IsColReduced`, `max_colPivot_of_sum_isColReduced`, `reduceCols`,
    `reduceColTrace`, `reducePrefixCols_colVec_eq_reduceCols_of_mem_trace`,
    `basis_colDeath_le_of_reduceCols`, `rowBirth_pivot_le_colDeath_of_reduceCols`.
  - Batched slice reduction and on-the-fly edge trace decomposition (lines 810–837):
    `sliceMatrix`, `insertBatch`, `batchedReduced`, `span_prefix_colVec_batchedReduced`,
    `basis_colDeath_le_of_batchedReduced`, `batchedReduced_step_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14302

/-! ### Column vectors, `ZMod 2` column pivots, and reduced matrices -/

section ColPivot

variable {m n : ℕ}

/-- The `j`-th column vector `fun i ↦ A i j` of `A : Matrix (Fin m) (Fin n) R`. -/
def colVec {R : Type*} (A : Matrix (Fin m) (Fin n) R) (j : Fin n) : Fin m → R := fun i ↦ A i j

lemma colVec_def {R : Type*} (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    colVec A j = fun i ↦ A i j := rfl

@[simp, grind =] lemma colVec_apply {R : Type*} (A : Matrix (Fin m) (Fin n) R) (j : Fin n)
    (i : Fin m) : colVec A j i = A i j := rfl

private lemma list_find?_eq_some_of_pairwise {ι : Type*} {rel : ι → ι → Prop}
    (hasym : ∀ a b, rel a b → ¬ rel b a) {l : List ι} (hl : l.Pairwise rel)
    (hmem : ∀ x, x ∈ l) (p : ι → Bool) (x : ι) :
    l.find? p = some x ↔ p x = true ∧ ∀ y, rel y x → p y = false := by
  rw [List.find?_eq_some_iff_append]; refine ⟨?_, fun ⟨hx, hlt⟩ ↦ ?_⟩
  · rintro ⟨hx, as, bs, hrev, hnone⟩; refine ⟨hx, fun y hryx ↦ ?_⟩
    have hy : y ∈ l := hmem y; rw [hrev, List.mem_append, List.mem_cons] at hy
    rcases hy with has | hyx | hbs
    · exact Bool.eq_false_iff.mpr fun ht ↦ by simpa [ht] using hnone y has
    · subst hyx; exact absurd hryx (hasym y y hryx)
    · rw [hrev] at hl
      exact absurd ((List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).1 y hbs)
        (hasym y x hryx)
  · obtain ⟨as, bs, hrev⟩ := List.append_of_mem (hmem x)
    refine ⟨hx, as, bs, hrev, fun a ha ↦ ?_⟩; rw [hrev] at hl
    simp [hlt a ((List.pairwise_append.mp hl).2.2 a ha x List.mem_cons_self)]

/-- Greatest row index `i : Fin m` with `c i ≠ 0`, or `none` if `c = 0`. -/
def colPivot (c : Fin m → ZMod 2) : Option (Fin m) :=
  (List.finRange m).reverse.find? (fun i ↦ decide (c i ≠ 0))

lemma colPivot_def (c : Fin m → ZMod 2) :
    colPivot c = (List.finRange m).reverse.find? (fun i ↦ decide (c i ≠ 0)) := rfl

/-- `colPivot c = none` if and only if `c = 0`. -/
@[simp, grind =] theorem colPivot_eq_none_iff {c : Fin m → ZMod 2} :
    colPivot c = none ↔ c = 0 := by
  rw [colPivot_def, List.find?_eq_none]
  simp only [List.mem_reverse, List.mem_finRange, decide_eq_true_eq, not_not, forall_true_left,
    funext_iff, Pi.zero_apply]

/-- `colPivot c = some p` if and only if `c p ≠ 0` and `c i = 0` for all `i > p`. -/
@[simp, grind =] theorem colPivot_eq_some_iff {c : Fin m → ZMod 2} {p : Fin m} :
    colPivot c = some p ↔ c p ≠ 0 ∧ ∀ i : Fin m, p < i → c i = 0 := by
  rw [colPivot_def, list_find?_eq_some_of_pairwise (fun _ _ ↦ lt_asymm)
    (List.pairwise_reverse.mpr (List.pairwise_lt_finRange m)) (by simp)]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not]

/-- The zero vector has no pivot. -/
@[simp] theorem colPivot_zero (m : ℕ) : colPivot (0 : Fin m → ZMod 2) = none :=
  colPivot_eq_none_iff.mpr rfl

/-- If `colPivot c = some p`, then `c p ≠ 0`. -/
theorem ne_zero_of_colPivot_eq_some {c : Fin m → ZMod 2} {p : Fin m}
    (h : colPivot c = some p) : c p ≠ 0 := (colPivot_eq_some_iff.mp h).1

/-- If `colPivot c = some p` and `p < i`, then `c i = 0`. -/
theorem eq_zero_of_gt_of_colPivot_eq_some {c : Fin m → ZMod 2} {p i : Fin m}
    (h : colPivot c = some p) (hi : p < i) : c i = 0 := (colPivot_eq_some_iff.mp h).2 i hi

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | rfl

/-- Cancellation of matching pivots over `ZMod 2`: if `c₁` and `c₂` share pivot `some p`, then
either `c₁ + c₂ = 0` or `colPivot (c₁ + c₂) = some q` for some `q < p`. -/
theorem colPivot_add_of_colPivot_eq_some {c₁ c₂ : Fin m → ZMod 2} {p : Fin m}
    (h₁ : colPivot c₁ = some p) (h₂ : colPivot c₂ = some p) :
    c₁ + c₂ = 0 ∨ ∃ q < p, colPivot (c₁ + c₂) = some q := by
  have hp1 : c₁ p = 1 := zmod_two_eq_one_of_ne_zero (ne_zero_of_colPivot_eq_some h₁)
  have hp2 : c₂ p = 1 := zmod_two_eq_one_of_ne_zero (ne_zero_of_colPivot_eq_some h₂)
  cases hcp : colPivot (c₁ + c₂) with
  | none => exact Or.inl (colPivot_eq_none_iff.mp hcp)
  | some q =>
    refine Or.inr ⟨q, ?_, rfl⟩; by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hpq
    · exact ne_zero_of_colPivot_eq_some hcp (by rw [Pi.add_apply, hp1, hp2]; decide)
    · refine ne_zero_of_colPivot_eq_some hcp ?_
      rw [Pi.add_apply, eq_zero_of_gt_of_colPivot_eq_some h₁ hpq,
        eq_zero_of_gt_of_colPivot_eq_some h₂ hpq, add_zero]

/-- Termination measure for `ZMod 2` pivot descent: `0` for `none` and `p.1 + 1` for `some p`. -/
def pivotMeasure : Option (Fin m) → ℕ | none => 0 | some p => p.1 + 1

/-- Strict decrease of `pivotMeasure` when adding two vectors with matching pivot `some p`. -/
theorem pivotMeasure_colPivot_add_lt {c₁ c₂ : Fin m → ZMod 2} {p : Fin m}
    (h₁ : colPivot c₁ = some p) (h₂ : colPivot c₂ = some p) :
    pivotMeasure (colPivot (c₁ + c₂)) < pivotMeasure (colPivot c₂) := by
  rw [h₂]; rcases colPivot_add_of_colPivot_eq_some h₁ h₂ with h0 | ⟨q, hqp, hq⟩
  · rw [h0, colPivot_zero]; exact Nat.succ_pos _
  · rw [hq]; exact Nat.succ_lt_succ hqp

/-- A matrix `R` is column-reduced if no two distinct columns have the same pivot. -/
def IsColReduced (R : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∀ j₁ j₂ : Fin n, ∀ p : Fin m,
    colPivot (colVec R j₁) = some p → colPivot (colVec R j₂) = some p → j₁ = j₂

lemma isColReduced_iff (R : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsColReduced R ↔ ∀ j₁ j₂ : Fin n, ∀ p : Fin m,
      colPivot (colVec R j₁) = some p → colPivot (colVec R j₂) = some p → j₁ = j₂ := Iff.rfl

/-- Prefix column-reducedness up to column bound `k : ℕ`. -/
def IsPrefixColReduced (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ) : Prop :=
  ∀ j₁ j₂ : Fin n, (j₁ : ℕ) < k → (j₂ : ℕ) < k → ∀ p : Fin m,
    colPivot (colVec R j₁) = some p → colPivot (colVec R j₂) = some p → j₁ = j₂

/-- In a column-reduced `ZMod 2` matrix `R`, any nonempty finite set `S` of nonzero columns has
`jstar ∈ S` whose pivot `pmax` maximizes the pivots across `S` and satisfies
`(∑ j ∈ S, colVec R j.1) pmax = 1`. -/
theorem max_colPivot_of_sum_isColReduced {R : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hR : IsColReduced R) {S : Finset {j : Fin n // colVec R j ≠ 0}} (hS : S.Nonempty) :
    ∃ jstar ∈ S, ∃ pmax : Fin m,
      colPivot (colVec R jstar.1) = some pmax ∧ (∑ j ∈ S, colVec R j.1) pmax = 1 ∧
      ∀ j ∈ S, ∃ pj ≤ pmax, colPivot (colVec R j.1) = some pj := by
  classical
  have hpiv : ∀ j : {j : Fin n // colVec R j ≠ 0}, ∃ p, colPivot (colVec R j.1) = some p :=
    fun j ↦ Option.ne_none_iff_exists'.mp (mt colPivot_eq_none_iff.mp j.2)
  let piv : {j : Fin n // colVec R j ≠ 0} → Fin m := fun j ↦ (hpiv j).choose
  have hpiv_eq : ∀ j, colPivot (colVec R j.1) = some (piv j) := fun j ↦ (hpiv j).choose_spec
  let P : Finset (Fin m) := S.image piv
  let pmax : Fin m := P.max' (hS.image piv)
  obtain ⟨jstar, hjstar_S, hjstar_piv⟩ := Finset.mem_image.mp (P.max'_mem (hS.image piv))
  have hjstar_cp : colPivot (colVec R jstar.1) = some pmax :=
    (hpiv_eq jstar).trans (congrArg some hjstar_piv)
  refine ⟨jstar, hjstar_S, pmax, hjstar_cp, ?_, fun j hj ↦
    ⟨piv j, Finset.le_max' P _ (Finset.mem_image_of_mem piv hj), hpiv_eq j⟩⟩
  rw [Finset.sum_apply, Finset.sum_eq_single jstar]
  · exact zmod_two_eq_one_of_ne_zero (ne_zero_of_colPivot_eq_some hjstar_cp)
  · intro j hjS hjne
    exact eq_zero_of_gt_of_colPivot_eq_some (hpiv_eq j)
      (lt_of_le_of_ne (Finset.le_max' P _ (Finset.mem_image_of_mem piv hjS)) fun heq ↦ hjne
        (Subtype.ext (hR j.1 jstar.1 pmax ((hpiv_eq j).trans (congrArg some heq)) hjstar_cp)))
  · exact fun hnot ↦ absurd hjstar_S hnot

/-- In any column-reduced `ZMod 2` matrix, the nonzero columns are linearly independent. -/
theorem linearIndependent_colVec_of_isColReduced {R : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hR : IsColReduced R) :
    LinearIndependent (ZMod 2) (fun j : {j : Fin n // colVec R j ≠ 0} ↦ colVec R j.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg j₀ ↦ ?_; by_contra hg0
  let S : Finset {j : Fin n // colVec R j ≠ 0} := Finset.univ.filter (fun j ↦ g j ≠ 0)
  obtain ⟨_, _, pmax, _, hsum_one, _⟩ := max_colPivot_of_sum_isColReduced hR
    (S := S) ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩⟩
  have hsum_eq : (∑ j ∈ S, colVec R j.1) = ∑ j, g j • colVec R j.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2, one_smul]
    · intro j _ hjS; have hgz : g j = 0 := by simpa [S] using hjS
      rw [hgz, zero_smul]
  rw [hsum_eq, hg, Pi.zero_apply] at hsum_one; exact zero_ne_one hsum_one

/-- Any predicate-restricted subset of nonzero columns of a column-reduced matrix `R` is linearly
independent over `ZMod 2`. -/
theorem linearIndependent_subset_colVec_of_isColReduced {R : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hR : IsColReduced R) (P : Fin n → Prop) :
    LinearIndependent (ZMod 2)
      (fun j : {j : Fin n // colVec R j ≠ 0 ∧ P j} ↦ colVec R j.1) := by
  let f : {j : Fin n // colVec R j ≠ 0 ∧ P j} → {j : Fin n // colVec R j ≠ 0} :=
    fun j ↦ ⟨j.1, j.2.1⟩
  refine (linearIndependent_colVec_of_isColReduced hR).comp f fun a b h ↦ ?_
  cases a; cases b; cases h; rfl

end ColPivot

/-! ### Left-to-right `ZMod 2` column reduction algorithm and invariants -/

section ReduceCols

variable {m n : ℕ}

/-- Finds the first column `i : Fin n` with `(i : ℕ) < k` sharing `colPivot cur`, or `none`. -/
def findPivotCol (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ)
    (cur : Fin m → ZMod 2) : Option (Fin n) :=
  match colPivot cur with
  | none => none
  | some p =>
    (List.finRange n).find? (fun i ↦ decide ((i : ℕ) < k ∧ colPivot (colVec R i) = some p))

/-- Characterization of `findPivotCol R k cur = some i`. -/
theorem findPivotCol_eq_some_iff {R : Matrix (Fin m) (Fin n) (ZMod 2)} {k : ℕ}
    {cur : Fin m → ZMod 2} {i : Fin n} :
    findPivotCol R k cur = some i ↔
      ∃ p : Fin m, colPivot cur = some p ∧ (i : ℕ) < k ∧ colPivot (colVec R i) = some p ∧
        ∀ i' : Fin n, i' < i → (i' : ℕ) < k → colPivot (colVec R i') ≠ some p := by
  unfold findPivotCol; cases colPivot cur with
  | none => simp
  | some p =>
    rw [list_find?_eq_some_of_pairwise (fun _ _ ↦ lt_asymm) (List.pairwise_lt_finRange n)
      List.mem_finRange]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and, Option.some.injEq,
      exists_eq_left', and_assoc]

/-- Characterization of `findPivotCol R k cur = none`. -/
theorem findPivotCol_eq_none_iff {R : Matrix (Fin m) (Fin n) (ZMod 2)} {k : ℕ}
    {cur : Fin m → ZMod 2} :
    findPivotCol R k cur = none ↔
      cur = 0 ∨ ∃ p : Fin m, colPivot cur = some p ∧
        ∀ i : Fin n, (i : ℕ) < k → colPivot (colVec R i) ≠ some p := by
  unfold findPivotCol; cases hcp : colPivot cur with
  | none => simp [colPivot_eq_none_iff.mp hcp]
  | some p =>
    rw [List.find?_eq_none]; simp only [List.mem_finRange, decide_eq_true_eq, not_and,
      forall_true_left]
    refine ⟨fun h ↦ Or.inr ⟨p, rfl, h⟩, fun h ↦ h.elim (fun h0 ↦ ?_) fun ⟨_, hp', h'⟩ ↦ ?_⟩
    · rw [h0, colPivot_zero] at hcp; cases hcp
    · injection hp' with hpp'; exact hpp' ▸ h'

/-- Reduces `cur` left-to-right against columns `< k` of `R`, returning the reduced vector and the
ordered trace of added column indices. -/
def reduceVecStep (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ)
    (cur : Fin m → ZMod 2) : (Fin m → ZMod 2) × List (Fin n) :=
  match h : findPivotCol R k cur with
  | none => (cur, [])
  | some i =>
    have _hlt : pivotMeasure (colPivot (colVec R i + cur)) < pivotMeasure (colPivot cur) := by
      obtain ⟨_, hcp, _, hip, _⟩ := findPivotCol_eq_some_iff.mp h
      exact pivotMeasure_colPivot_add_lt hip hcp
    let res := reduceVecStep R k (colVec R i + cur)
    (res.1, i :: res.2)
termination_by pivotMeasure (colPivot cur)

/-- Unfolding equation for `reduceVecStep` when `findPivotCol R k cur = none`. -/
theorem reduceVecStep_of_none {R : Matrix (Fin m) (Fin n) (ZMod 2)} {k : ℕ}
    {cur : Fin m → ZMod 2} (h : findPivotCol R k cur = none) :
    reduceVecStep R k cur = (cur, []) := by
  rw [reduceVecStep]; split <;> [rfl; (next _ hi => rw [h] at hi; cases hi)]

/-- Unfolding equation for `reduceVecStep` when `findPivotCol R k cur = some i`. -/
theorem reduceVecStep_of_some {R : Matrix (Fin m) (Fin n) (ZMod 2)} {k : ℕ}
    {cur : Fin m → ZMod 2} {i : Fin n} (h : findPivotCol R k cur = some i) :
    reduceVecStep R k cur =
      let res := reduceVecStep R k (colVec R i + cur)
      (res.1, i :: res.2) := by
  rw [reduceVecStep]; split
  · next hn => rw [h] at hn; cases hn
  · next _ hi => obtain rfl := Option.some.inj (hi.symm.trans h); rfl

/-- `reduceVecStep` preserves zero vectors with empty trace. -/
@[simp] theorem reduceVecStep_zero (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ) :
    reduceVecStep R k 0 = (0, []) :=
  reduceVecStep_of_none (findPivotCol_eq_none_iff.mpr (Or.inl rfl))

/-- Specification of `reduceVecStep`: trace indices lie below `k` with nonzero columns in `R` and
strictly decreasing pivots, `cur = (tr.map (colVec R)).sum + out`, and `out` is reduced `< k`. -/
theorem reduceVecStep_spec (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ) (cur : Fin m → ZMod 2) :
    let res := reduceVecStep R k cur
    (∀ i ∈ res.2, (i : ℕ) < k ∧ colVec R i ≠ 0) ∧
    (res.2.IsChain (fun i₁ i₂ ↦
      ∃ p₁ p₂, colPivot (colVec R i₁) = some p₁ ∧
        colPivot (colVec R i₂) = some p₂ ∧ p₂ < p₁)) ∧
    (∀ i₀ ∈ res.2.head?, ∃ p₀, colPivot (colVec R i₀) = some p₀ ∧ colPivot cur = some p₀) ∧
    (cur = (res.2.map (colVec R)).sum + res.1) ∧
    (res.1 = 0 ∨ ∃ p, colPivot res.1 = some p ∧
      ∀ i : Fin n, (i : ℕ) < k → colPivot (colVec R i) ≠ some p) := by
  fun_induction reduceVecStep R k cur with
  | case1 cur hc =>
    exact ⟨by simp, List.isChain_nil, by simp, by simp, findPivotCol_eq_none_iff.mp hc⟩
  | case2 cur i hfind _ res ih =>
    obtain ⟨p, hcp, hik, hip, _⟩ := findPivotCol_eq_some_iff.mp hfind
    rcases ih with ⟨ih_mem, ih_chain, ih_head, ih_sum, ih_out⟩
    have hRi_ne : colVec R i ≠ 0 := fun h0 ↦ by rw [h0, colPivot_zero] at hip; cases hip
    refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ⟨hik, hRi_ne⟩) (ih_mem x),
      List.IsChain.cons ih_chain fun i₂ hi₂ ↦ ?_, ?_, ?_, ih_out⟩
    · obtain ⟨p₂, hp₂_eq, hsum_eq⟩ := ih_head i₂ (Option.mem_def.mp hi₂)
      rcases colPivot_add_of_colPivot_eq_some hip hcp with h0 | ⟨q, hqp, hq⟩
      · rw [h0, colPivot_zero] at hsum_eq; cases hsum_eq
      · rw [hq] at hsum_eq; injection hsum_eq with hqp₂
        exact ⟨p, p₂, hip, hp₂_eq, hqp₂ ▸ hqp⟩
    · intro i₀ hi₀; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hi₀
      exact hi₀ ▸ ⟨p, hip, hcp⟩
    · simp only [List.map_cons, List.sum_cons, add_assoc]
      have hcc : colVec R i + (colVec R i + cur) = cur :=
        funext fun r ↦ (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (colVec R i r) (cur r)
      rw [← ih_sum, hcc]

/-- Support row-birth upper bound preserved by `reduceVecStep`. -/
theorem reduceVecStep_rowBirth_le {α : Type*} [Preorder α]
    (R : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ) (rowBirth : Fin m → α) (d : α)
    (hR : ∀ i : Fin n, (i : ℕ) < k → ∀ r : Fin m, colVec R i r ≠ 0 → rowBirth r ≤ d)
    (cur : Fin m → ZMod 2) (hcur : ∀ r : Fin m, cur r ≠ 0 → rowBirth r ≤ d) :
    ∀ r : Fin m, (reduceVecStep R k cur).1 r ≠ 0 → rowBirth r ≤ d := by
  fun_induction reduceVecStep R k cur with
  | case1 cur _ => exact hcur
  | case2 cur i hfind _ res ih =>
    refine ih fun r hr ↦ ?_
    obtain ⟨_, _, hik, _, _⟩ := findPivotCol_eq_some_iff.mp hfind
    rw [Pi.add_apply] at hr
    by_cases h1 : colVec R i r = 0
    · rw [h1, zero_add] at hr; exact hcur r hr
    · exact hR i hik r h1

/-- Reduces the first `k` columns of `A` from left to right, returning the intermediate matrix and
the column-addition trace map `Fin n → List (Fin n)`. -/
def reducePrefixCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ℕ → Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → List (Fin n))
  | 0 => (A, fun _ ↦ [])
  | k + 1 =>
    let prev := reducePrefixCols A k
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      let res := reduceVecStep prev.1 k (colVec prev.1 j)
      (prev.1.updateCol j res.1, fun i ↦ if i = j then res.2 else prev.2 i)
    else prev

/-- Unfolding equation for `reducePrefixCols` at `0`. -/
@[simp] theorem reducePrefixCols_zero (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    reducePrefixCols A 0 = (A, fun _ ↦ []) := rfl

/-- Unfolding equation for `reducePrefixCols` at `k + 1` when `k < n`. -/
theorem reducePrefixCols_succ_of_lt (A : Matrix (Fin m) (Fin n) (ZMod 2)) {k : ℕ}
    (hk : k < n) : reducePrefixCols A (k + 1) =
      let prev := reducePrefixCols A k
      let j : Fin n := ⟨k, hk⟩
      let res := reduceVecStep prev.1 k (colVec prev.1 j)
      (prev.1.updateCol j res.1, fun i ↦ if i = j then res.2 else prev.2 i) := by
  simp [reducePrefixCols, hk]

private lemma reducePrefixCols_succ_of_ge (A : Matrix (Fin m) (Fin n) (ZMod 2)) {k : ℕ}
    (hk : n ≤ k) : reducePrefixCols A (k + 1) = reducePrefixCols A k := by
  simp [reducePrefixCols, not_lt.mpr hk]

/-- Standard left-to-right `ZMod 2` column reduction of `A : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  (reducePrefixCols A n).1

lemma reduceCols_def (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    reduceCols A = (reducePrefixCols A n).1 := rfl

/-- Ordered list of left column indices `i < j` added to column `j` during reduction of `A`. -/
def reduceColTrace (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) : List (Fin n) :=
  (reducePrefixCols A n).2 j

lemma reduceColTrace_def (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    reduceColTrace A j = (reducePrefixCols A n).2 j := rfl

private lemma colVec_updateCol_ne {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    {j0 j : Fin n} (hj : j ≠ j0) (c : Fin m → R) : colVec (M.updateCol j0 c) j = colVec M j :=
  funext fun _ ↦ Matrix.updateCol_ne hj

private lemma colVec_updateCol_self {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (j0 : Fin n) (c : Fin m → R) : colVec (M.updateCol j0 c) j0 = c :=
  funext fun _ ↦ Matrix.updateCol_self

private lemma list_sum_mem_submodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) {l : List M} (hl : ∀ x ∈ l, x ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a l ih =>
    exact S.add_mem (hl a List.mem_cons_self) (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- Stage-`k` invariant of `reducePrefixCols`: prefix reducedness, unreduced tail preservation,
and invariance of all prefix column spans. -/
theorem reducePrefixCols_invariant (A : Matrix (Fin m) (Fin n) (ZMod 2)) (k : ℕ) :
    IsPrefixColReduced (reducePrefixCols A k).1 k ∧
    (∀ j : Fin n, k ≤ (j : ℕ) →
      colVec (reducePrefixCols A k).1 j = colVec A j ∧ (reducePrefixCols A k).2 j = []) ∧
    (∀ t : ℕ,
      Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec (reducePrefixCols A k).1 j = v} =
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec A j = v}) := by
  induction k with
  | zero =>
    exact ⟨fun _ _ h₁ _ _ _ _ ↦ absurd h₁ (Nat.not_lt_zero _), fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih_red, ih_tail, ih_span⟩
    by_cases hk : k < n
    · rw [reducePrefixCols_succ_of_lt A hk]; dsimp only
      set prev := reducePrefixCols A k
      set j0 : Fin n := ⟨k, hk⟩
      have hspec := reduceVecStep_spec prev.1 k (colVec prev.1 j0)
      dsimp only at hspec
      set res := reduceVecStep prev.1 k (colVec prev.1 j0)
      have ne_j0 : ∀ {i : Fin n}, (i : ℕ) ≠ k → i ≠ j0 := fun h heq ↦ h (congrArg Fin.val heq)
      rcases hspec with ⟨hmem, _, _, hsum, hout⟩
      have hno_match : ∀ i : Fin n, (i : ℕ) < k → ∀ p : Fin m,
          colPivot (colVec (prev.1.updateCol j0 res.1) j0) = some p →
          colPivot (colVec (prev.1.updateCol j0 res.1) i) ≠ some p := fun i hik p hp0 hpi ↦ by
        rw [colVec_updateCol_self] at hp0
        rw [colVec_updateCol_ne _ (ne_j0 (ne_of_lt hik))] at hpi
        rcases hout with h0 | ⟨p', hp', hnone⟩
        · rw [h0, colPivot_zero] at hp0; cases hp0
        · rw [hp'] at hp0; injection hp0 with hpp'; exact hnone i hik (hpp' ▸ hpi)
      refine ⟨?_, fun j hj ↦ ?_, fun t ↦ ?_⟩
      · intro j₁ j₂ hj₁ hj₂ p hp₁ hp₂
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj₁) with hj1_eq | hj1_lt <;>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj₂) with hj2_eq | hj2_lt
        · exact Fin.ext (hj1_eq.trans hj2_eq.symm)
        · have hj1 : j₁ = j0 := Fin.ext hj1_eq
          rw [hj1] at hp₁; exact absurd hp₂ (hno_match j₂ hj2_lt p hp₁)
        · have hj2 : j₂ = j0 := Fin.ext hj2_eq
          rw [hj2] at hp₂; exact absurd hp₁ (hno_match j₁ hj1_lt p hp₂)
        · rw [colVec_updateCol_ne _ (ne_j0 (ne_of_lt hj1_lt))] at hp₁
          rw [colVec_updateCol_ne _ (ne_j0 (ne_of_lt hj2_lt))] at hp₂
          exact ih_red j₁ j₂ hj1_lt hj2_lt p hp₁ hp₂
      · have hne : j ≠ j0 := ne_j0 (Nat.ne_of_gt hj)
        exact ⟨(colVec_updateCol_ne _ hne _).trans (ih_tail j (Nat.le_of_succ_le hj)).1,
          (ite_eq_right_iff.mpr fun h ↦ absurd h hne).trans (ih_tail j (Nat.le_of_succ_le hj)).2⟩
      · rw [← ih_span t]
        by_cases hkt : k < t
        · have hsum_mem : ∀ M : Matrix (Fin m) (Fin n) (ZMod 2),
              (∀ i : Fin n, (i : ℕ) < k → colVec M i = colVec prev.1 i) →
              (res.2.map (colVec prev.1)).sum ∈
                Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec M j = v} :=
            fun M hM ↦ list_sum_mem_submodule _ fun _ hx ↦ by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
              exact Submodule.subset_span ⟨i, lt_trans (hmem i hi).1 hkt, hM i (hmem i hi).1⟩
          apply le_antisymm <;> rw [Submodule.span_le] <;> rintro v ⟨j, hjt, rfl⟩ <;>
            by_cases hj : j = j0
          · rw [hj, colVec_updateCol_self, eq_sub_of_add_eq' hsum.symm]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨j0, hkt, rfl⟩)
              (hsum_mem prev.1 fun _ _ ↦ rfl)
          · rw [colVec_updateCol_ne _ hj]; exact Submodule.subset_span ⟨j, hjt, rfl⟩
          · rw [hj, hsum]
            exact Submodule.add_mem _
              (hsum_mem _ fun i hik ↦ colVec_updateCol_ne _ (ne_j0 (ne_of_lt hik)) _)
              (Submodule.subset_span ⟨j0, hkt, colVec_updateCol_self _ _ _⟩)
          · exact Submodule.subset_span ⟨j, hjt, colVec_updateCol_ne _ hj _⟩
        · congr 1; ext v; refine exists_congr fun j ↦ and_congr_right fun hjt ↦ ?_
          rw [colVec_updateCol_ne _ (ne_j0 (Nat.ne_of_lt (lt_of_lt_of_le hjt (not_lt.mp hkt))))]
    · have hk' : n ≤ k := not_lt.mp hk
      rw [reducePrefixCols_succ_of_ge A hk']
      exact ⟨fun j₁ j₂ _ _ p hp₁ hp₂ ↦ ih_red j₁ j₂ (lt_of_lt_of_le j₁.2 hk')
        (lt_of_lt_of_le j₂.2 hk') p hp₁ hp₂,
        fun j hj ↦ ih_tail j (le_trans (Nat.le_succ k) hj), ih_span⟩

/-- Every column `< k₁` stabilizes after stage `k₁` of `reducePrefixCols`. -/
theorem reducePrefixCols_stable_of_le (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ j : Fin n, (j : ℕ) < k₁ →
      colVec (reducePrefixCols A k₂).1 j = colVec (reducePrefixCols A k₁).1 j ∧
      (reducePrefixCols A k₂).2 j = (reducePrefixCols A k₁).2 j := by
  induction hk with
  | refl => exact fun _ _ ↦ ⟨rfl, rfl⟩
  | @step k hk ih =>
    intro j hj; rcases ih j hj with ⟨ih_col, ih_tr⟩
    by_cases hkn : k < n
    · rw [reducePrefixCols_succ_of_lt A hkn]; dsimp only
      have hne : j ≠ ⟨k, hkn⟩ := fun h ↦
        Nat.ne_of_lt (lt_of_lt_of_le hj (show k₁ ≤ k from hk)) (congrArg Fin.val h)
      exact ⟨(colVec_updateCol_ne _ hne _).trans ih_col,
        (ite_eq_right_iff.mpr fun h ↦ absurd h hne).trans ih_tr⟩
    · rw [reducePrefixCols_succ_of_ge A (not_lt.mp hkn)]; exact ⟨ih_col, ih_tr⟩

/-- Once `(j : ℕ) < k`, column `j` and its trace at stage `k` equal those of `reduceCols A`. -/
theorem reducePrefixCols_eq_reduceCols_of_lt (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {k : ℕ} {j : Fin n} (hjk : (j : ℕ) < k) :
    colVec (reducePrefixCols A k).1 j = colVec (reduceCols A) j ∧
    (reducePrefixCols A k).2 j = reduceColTrace A j := by
  by_cases hkn : k ≤ n
  · have hst := reducePrefixCols_stable_of_le A hkn j hjk; exact ⟨hst.1.symm, hst.2.symm⟩
  · exact reducePrefixCols_stable_of_le A (le_of_not_ge hkn) j j.2

/-- The reduced matrix `reduceCols A` is column-reduced. -/
theorem isColReduced_reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsColReduced (reduceCols A) :=
  fun j₁ j₂ p h₁ h₂ ↦ (reducePrefixCols_invariant A n).1 j₁ j₂ j₁.2 j₂.2 p h₁ h₂

/-- The nonzero columns of `reduceCols A` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_colVec_reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearIndependent (ZMod 2)
      (fun j : {j : Fin n // colVec (reduceCols A) j ≠ 0} ↦ colVec (reduceCols A) j.1) :=
  linearIndependent_colVec_of_isColReduced (isColReduced_reduceCols A)

/-- Prefix column-span invariance of `reduceCols A` for every column cutoff `t : ℕ`. -/
theorem span_prefix_colVec_reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) (t : ℕ) :
    Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec (reduceCols A) j = v} =
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec A j = v} :=
  (reducePrefixCols_invariant A n).2.2 t

/-- Full column-span invariance: `reduceCols A` and `A` have the exact same column space. -/
theorem span_colVec_reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (colVec (reduceCols A))) =
      Submodule.span (ZMod 2) (Set.range (colVec A)) := by
  have h := span_prefix_colVec_reduceCols A n
  have hrange : ∀ M : Matrix (Fin m) (Fin n) (ZMod 2),
      {v | ∃ j : Fin n, (j : ℕ) < n ∧ colVec M j = v} = Set.range (colVec M) := fun M ↦ by
    ext v; simp [Fin.is_lt]
  rwa [hrange, hrange] at h

private lemma reduceCols_at_col_eq_reduceVecStep (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin n) :
    colVec (reduceCols A) j = (reduceVecStep (reducePrefixCols A j.1).1 j.1 (colVec A j)).1 ∧
    reduceColTrace A j = (reduceVecStep (reducePrefixCols A j.1).1 j.1 (colVec A j)).2 := by
  have hst := reducePrefixCols_eq_reduceCols_of_lt A (Nat.lt_succ_self (j : ℕ))
  rw [← hst.1, ← hst.2, reducePrefixCols_succ_of_lt A j.2]; dsimp only
  have hj_tail := (reducePrefixCols_invariant A j.1).2.1 j le_rfl
  rw [Fin.eta, colVec_updateCol_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hj_tail.1]
  exact ⟨rfl, rfl⟩

/-- Any zero column of `A` remains zero under `reduceCols A` with an empty addition trace. -/
theorem reduceCols_colVec_eq_zero_of_colVec_eq_zero {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    {j : Fin n} (h0 : colVec A j = 0) :
    colVec (reduceCols A) j = 0 ∧ reduceColTrace A j = [] := by
  obtain ⟨hcol, htr⟩ := reduceCols_at_col_eq_reduceVecStep A j
  rw [h0, reduceVecStep_zero] at hcol htr; exact ⟨hcol, htr⟩

/-- Every column `i ∈ reduceColTrace A j` added during reduction of column `j` satisfies `i < j`,
`colVec (reduceCols A) i ≠ 0`, and already equals `colVec (reduceCols A) i`. -/
theorem reducePrefixCols_colVec_eq_reduceCols_of_mem_trace (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {j i : Fin n} (hi : i ∈ reduceColTrace A j) :
    i < j ∧ colVec (reduceCols A) i ≠ 0 ∧
      colVec (reducePrefixCols A j.1).1 i = colVec (reduceCols A) i := by
  obtain ⟨_, htr⟩ := reduceCols_at_col_eq_reduceVecStep A j
  rw [htr] at hi
  obtain ⟨hij, hne⟩ := (reduceVecStep_spec (reducePrefixCols A j.1).1 j.1 (colVec A j)).1 i hi
  have hstab := (reducePrefixCols_eq_reduceCols_of_lt A hij).1
  exact ⟨hij, fun h0 ↦ hne (hstab.trans h0), hstab⟩

/-- Strict pivot descent (`p₂ < p₁`) along `reduceColTrace A j`. -/
theorem isChain_colPivot_reduceColTrace (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    (reduceColTrace A j).IsChain (fun i₁ i₂ ↦
      ∃ p₁ p₂ : Fin m, colPivot (colVec (reduceCols A) i₁) = some p₁ ∧
        colPivot (colVec (reduceCols A) i₂) = some p₂ ∧ p₂ < p₁) := by
  obtain ⟨_, htr⟩ := reduceCols_at_col_eq_reduceVecStep A j
  rw [htr]
  refine (reduceVecStep_spec (reducePrefixCols A j.1).1 j.1 (colVec A j)).2.1.imp_of_mem_imp
    fun i₁ i₂ hi₁ hi₂ ⟨p₁, p₂, hp₁, hp₂, hlt⟩ ↦ ?_
  have hs₁ := (reducePrefixCols_colVec_eq_reduceCols_of_mem_trace A (htr ▸ hi₁)).2.2
  have hs₂ := (reducePrefixCols_colVec_eq_reduceCols_of_mem_trace A (htr ▸ hi₂)).2.2
  exact ⟨p₁, p₂, hs₁ ▸ hp₁, hs₂ ▸ hp₂, hlt⟩

/-- Indices in `reduceColTrace A j` are duplicate-free (`Nodup`) and exclude `j`. -/
theorem reduceColTrace_nodup (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    (reduceColTrace A j).Nodup ∧ j ∉ reduceColTrace A j := by
  have htrans : IsTrans (Fin n) (fun i₁ i₂ ↦
      ∃ p₁ p₂ : Fin m, colPivot (colVec (reduceCols A) i₁) = some p₁ ∧
        colPivot (colVec (reduceCols A) i₂) = some p₂ ∧ p₂ < p₁) :=
    ⟨fun _ _ _ ⟨p₁, _, ha, hb₁, h12⟩ ⟨_, p₃, hb₂, hc, h23⟩ ↦ by
      rw [hb₁] at hb₂; injection hb₂ with hpq; exact ⟨p₁, p₃, ha, hc, lt_trans h23 (hpq ▸ h12)⟩⟩
  refine ⟨(List.isChain_iff_pairwise.mp (isChain_colPivot_reduceColTrace A j)).imp
    fun ⟨p₁, _, ha, hb, hlt⟩ heq ↦ ?_,
    fun hmem ↦ lt_irrefl j (reducePrefixCols_colVec_eq_reduceCols_of_mem_trace A hmem).1⟩
  subst heq; rw [ha] at hb; injection hb with hp; exact lt_irrefl p₁ (hp ▸ hlt)

/-- Exact `ZMod 2` decomposition of `colVec A j` into reduced trace columns plus `reduceCols A`'s
`j`-th column. -/
theorem colVec_eq_sum_reduceColTrace_add_reduceCols (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin n) :
    colVec A j = (∑ i ∈ (reduceColTrace A j).toFinset, colVec (reduceCols A) i) +
      colVec (reduceCols A) j := by
  classical
  obtain ⟨hcol, htr⟩ := reduceCols_at_col_eq_reduceVecStep A j
  have hsum := (reduceVecStep_spec (reducePrefixCols A j.1).1 j.1 (colVec A j)).2.2.2.1
  rw [← hcol, ← htr, congrArg List.sum (List.map_congr_left fun i hi ↦
    (reducePrefixCols_colVec_eq_reduceCols_of_mem_trace A hi).2.2)] at hsum
  rw [hsum, ← List.sum_toFinset _ (reduceColTrace_nodup A j).1]

/-- Trace sum formula for `colVec A j` when `colVec (reduceCols A) j = 0`. -/
theorem colVec_eq_sum_reduceColTrace_of_eq_zero (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {j : Fin n} (h0 : colVec (reduceCols A) j = 0) :
    colVec A j = ∑ i ∈ (reduceColTrace A j).toFinset, colVec (reduceCols A) i := by
  rw [colVec_eq_sum_reduceColTrace_add_reduceCols A j, h0, add_zero]

/-- Trace sum formula for `colVec A j` when `colVec (reduceCols A) j ≠ 0`. -/
theorem colVec_eq_sum_insert_reduceColTrace_of_ne_zero (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {j : Fin n} (_hne : colVec (reduceCols A) j ≠ 0) :
    j ∉ (reduceColTrace A j).toFinset ∧
      colVec A j = ∑ i ∈ insert j (reduceColTrace A j).toFinset, colVec (reduceCols A) i := by
  classical
  have hjnot : j ∉ (reduceColTrace A j).toFinset :=
    List.mem_toFinset.not.mpr (reduceColTrace_nodup A j).2
  exact ⟨hjnot, (colVec_eq_sum_reduceColTrace_add_reduceCols A j).trans
    ((add_comm _ _).trans (Finset.sum_insert hjnot).symm)⟩

private lemma span_colDeath_le_of_prefix_span_eq {α : Type*} [Preorder α]
    {R M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hspan : ∀ c : ℕ,
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < c ∧ colVec R j = v} =
        Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < c ∧ colVec M j = v})
    (colDeath : Fin n →o α) (t : α) :
    Submodule.span (ZMod 2)
        (Set.range (fun j : {j : Fin n // colVec R j ≠ 0 ∧ colDeath j ≤ t} ↦ colVec R j.1)) =
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, colDeath j ≤ t ∧ colVec M j = v} := by
  classical
  by_cases hex : ∃ j : Fin n, colDeath j ≤ t
  · let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ colDeath j ≤ t)
    obtain ⟨j₀, hj₀⟩ := hex
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    let jmax : Fin n := S.max' hS
    have hiff : ∀ j : Fin n, colDeath j ≤ t ↔ (j : ℕ) < jmax.1 + 1 := fun j ↦
      ⟨fun hj ↦ Nat.lt_succ_of_le
          (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)),
       fun hj ↦ le_trans (colDeath.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)))
          (Finset.mem_filter.mp (S.max'_mem hS)).2⟩
    have hpref := hspan (jmax.1 + 1)
    have hset_M : {v | ∃ j : Fin n, (j : ℕ) < jmax.1 + 1 ∧ colVec M j = v} =
        {v | ∃ j : Fin n, colDeath j ≤ t ∧ colVec M j = v} := by
      ext v; exact exists_congr fun j ↦ and_congr_left fun _ ↦ (hiff j).symm
    rw [hset_M] at hpref; rw [← hpref]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, (hiff j.1).mp j.2.2, rfl⟩
    · rintro v ⟨j, hjt, rfl⟩; by_cases h0 : colVec R j = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, h0, (hiff j).mpr hjt⟩, rfl⟩
  · refine (Submodule.span_eq_bot.mpr ?_).trans (Submodule.span_eq_bot.mpr ?_).symm
    · rintro _ ⟨⟨j, _, hj⟩, rfl⟩; exact absurd ⟨j, hj⟩ hex
    · rintro _ ⟨j, hj, rfl⟩; exact absurd ⟨j, hj⟩ hex

/-- Equality between the span of nonzero columns of `reduceCols A` with `colDeath j ≤ t` and the
span of columns of `A` with `colDeath j ≤ t` for monotone `colDeath : Fin n →o α`. -/
theorem span_colDeath_le_reduceCols {α : Type*} [Preorder α]
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (colDeath : Fin n →o α) (t : α) :
    Submodule.span (ZMod 2) (Set.range
        (fun j : {j : Fin n // colVec (reduceCols A) j ≠ 0 ∧ colDeath j ≤ t} ↦
          colVec (reduceCols A) j.1)) =
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, colDeath j ≤ t ∧ colVec A j = v} :=
  span_colDeath_le_of_prefix_span_eq (span_prefix_colVec_reduceCols A) colDeath t

/-- Filtration-adapted basis of `{colVec A j | colDeath j ≤ t}` from `reduceCols A`. -/
noncomputable def basis_colDeath_le_of_reduceCols {α : Type*} [Preorder α]
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (colDeath : Fin n →o α) (t : α) :
    Module.Basis {j : Fin n // colVec (reduceCols A) j ≠ 0 ∧ colDeath j ≤ t} (ZMod 2)
      (Submodule.span (ZMod 2) {v | ∃ j : Fin n, colDeath j ≤ t ∧ colVec A j = v}) :=
  (Module.Basis.span (linearIndependent_subset_colVec_of_isColReduced
    (isColReduced_reduceCols A) (fun j ↦ colDeath j ≤ t))).map
    (LinearEquiv.ofEq _ _ (span_colDeath_le_reduceCols A colDeath t))

/-- Evaluation of `basis_colDeath_le_of_reduceCols` at column index `j`. -/
@[simp] theorem basis_colDeath_le_of_reduceCols_apply {α : Type*} [Preorder α]
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (colDeath : Fin n →o α) (t : α)
    (j : {j : Fin n // colVec (reduceCols A) j ≠ 0 ∧ colDeath j ≤ t}) :
    ((basis_colDeath_le_of_reduceCols A colDeath t j :
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, colDeath j ≤ t ∧ colVec A j = v}) :
        Fin m → ZMod 2) = colVec (reduceCols A) j.1 := by simp [basis_colDeath_le_of_reduceCols]

/-- Entry birth-death inequality propagated through `reducePrefixCols`. -/
theorem rowBirth_le_colDeath_of_reduceCols {α : Type*} [Preorder α]
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (rowBirth : Fin m → α) (colDeath : Fin n →o α)
    (hbd : ∀ r j, A r j ≠ 0 → rowBirth r ≤ colDeath j) (k : ℕ) (j : Fin n) (r : Fin m) :
    colVec (reducePrefixCols A k).1 j r ≠ 0 → rowBirth r ≤ colDeath j := by
  induction k generalizing j r with
  | zero => exact fun hr ↦ hbd r j hr
  | succ k ih =>
    intro hr; by_cases hk : k < n
    · rw [reducePrefixCols_succ_of_lt A hk] at hr; dsimp only at hr
      let j0 : Fin n := ⟨k, hk⟩; by_cases hj : j = j0
      · subst hj; rw [colVec_updateCol_self] at hr
        exact reduceVecStep_rowBirth_le (reducePrefixCols A k).1 k rowBirth (colDeath j0)
          (fun i hik r' hr' ↦ le_trans (ih i r' hr')
            (colDeath.monotone (Fin.le_def.mpr (le_of_lt hik))))
          (colVec (reducePrefixCols A k).1 j0) (fun r' hr' ↦ ih j0 r' hr') r hr
      · rw [colVec_updateCol_ne _ hj] at hr; exact ih j r hr
    · rw [reducePrefixCols_succ_of_ge A (not_lt.mp hk)] at hr; exact ih j r hr

/-- Pivot birth-death and entry birth-pivot bounds for `reduceCols A`. -/
theorem rowBirth_pivot_le_colDeath_of_reduceCols {α : Type*} [Preorder α]
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (rowBirth : Fin m →o α) (colDeath : Fin n →o α)
    (hbd : ∀ r j, A r j ≠ 0 → rowBirth r ≤ colDeath j) {j : Fin n} {p : Fin m}
    (hpiv : colPivot (colVec (reduceCols A) j) = some p) :
    rowBirth p ≤ colDeath j ∧ ∀ r : Fin m, reduceCols A r j ≠ 0 → rowBirth r ≤ rowBirth p := by
  refine ⟨rowBirth_le_colDeath_of_reduceCols A rowBirth colDeath hbd n j p
    (ne_zero_of_colPivot_eq_some hpiv), fun r hr ↦ ?_⟩
  by_contra hlt; have hpr : p < r := not_le.mp fun hrp ↦ hlt (rowBirth.monotone hrp)
  exact hr (eq_zero_of_gt_of_colPivot_eq_some (c := colVec (reduceCols A) j) hpiv hpr)

end ReduceCols

/-! ### Batched matrix reduction across horizontal slices -/

section BatchedReduction

variable {m n r : ℕ}

/-- Horizontal slice submatrix keeping columns `j` with `colLevel j ≤ ℓ` from `A`. -/
def sliceMatrix (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (ℓ : Fin (m + 1)) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if colLevel j ≤ ℓ then A i j else 0

@[simp, grind =] lemma sliceMatrix_apply (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) (i : Fin r) (j : Fin n) :
    sliceMatrix A colLevel ℓ i j = if colLevel j ≤ ℓ then A i j else 0 := rfl

@[simp] lemma sliceMatrix_colVec_of_le (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : colLevel j ≤ ℓ) :
    colVec (sliceMatrix A colLevel ℓ) j = colVec A j := by ext i; simp [h]

@[simp] lemma sliceMatrix_colVec_of_gt (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : ℓ < colLevel j) :
    colVec (sliceMatrix A colLevel ℓ) j = 0 := by ext i; simp [not_le.mpr h]

private lemma span_colVec_sliceMatrix_filter (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) (P : Fin n → Prop) :
    Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, P j ∧ colVec (sliceMatrix A colLevel ℓ) j = v} =
      Submodule.span (ZMod 2) {v | ∃ j : Fin n, colLevel j ≤ ℓ ∧ P j ∧ colVec A j = v} := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro v ⟨j, hjP, rfl⟩; by_cases hle : colLevel j ≤ ℓ
    · rw [sliceMatrix_colVec_of_le A colLevel hle]; exact Submodule.subset_span ⟨j, hle, hjP, rfl⟩
    · rw [sliceMatrix_colVec_of_gt A colLevel (not_le.mp hle)]; exact Submodule.zero_mem _
  · rintro v ⟨j, hle, hjP, rfl⟩
    exact Submodule.subset_span ⟨j, hjP, sliceMatrix_colVec_of_le A colLevel hle⟩

/-- Inserts the `ℓ`-th batch `{j | colLevel j = ℓ}` from `A` into `Rprev`, keeping columns `< ℓ`
from `Rprev` and zeroing columns `> ℓ`. -/
def insertBatch (Rprev A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    if colLevel j < ℓ then Rprev i j else if colLevel j = ℓ then A i j else 0

@[simp, grind =] lemma insertBatch_apply (Rprev A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) (i : Fin r) (j : Fin n) :
    insertBatch Rprev A colLevel ℓ i j =
      if colLevel j < ℓ then Rprev i j else if colLevel j = ℓ then A i j else 0 := rfl

@[simp] lemma insertBatch_colVec_of_lt (Rprev A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : colLevel j < ℓ) :
    colVec (insertBatch Rprev A colLevel ℓ) j = colVec Rprev j := by ext i; simp [h]

@[simp] lemma insertBatch_colVec_of_eq (Rprev A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : colLevel j = ℓ) :
    colVec (insertBatch Rprev A colLevel ℓ) j = colVec A j := by ext i; simp [h]

@[simp] lemma insertBatch_colVec_of_gt (Rprev A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : ℓ < colLevel j) :
    colVec (insertBatch Rprev A colLevel ℓ) j = 0 := by
  ext i; simp [not_lt.mpr (le_of_lt h), ne_of_gt h]

/-- Incrementally reduced matrices `R_ℓ` across horizontal slices `ℓ : Fin (m + 1)`, defined by
`R_0 = reduceCols (sliceMatrix A colLevel 0)` and
`R_{k+1} = reduceCols (insertBatch R_k A colLevel (k+1))`. -/
def batchedReduced (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) : Fin (m + 1) → Matrix (Fin r) (Fin n) (ZMod 2) :=
  Fin.induction (reduceCols (sliceMatrix A colLevel 0))
    (fun k Rprev ↦ reduceCols (insertBatch Rprev A colLevel k.succ))

/-- Base slice equation for `batchedReduced`. -/
@[simp] theorem batchedReduced_zero (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) :
    batchedReduced A colLevel 0 = reduceCols (sliceMatrix A colLevel 0) := Fin.induction_zero _ _

/-- Successor slice equation for `batchedReduced`. -/
@[simp] theorem batchedReduced_succ (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (k : Fin m) :
    batchedReduced A colLevel k.succ =
      reduceCols (insertBatch (batchedReduced A colLevel k.castSucc) A colLevel k.succ) :=
  Fin.induction_succ _ _ k

/-- Every matrix `batchedReduced A colLevel ℓ` in the batched reduction sequence is
column-reduced. -/
theorem isColReduced_batchedReduced (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) :
    IsColReduced (batchedReduced A colLevel ℓ) := by
  induction ℓ using Fin.induction with
  | zero => rw [batchedReduced_zero]; exact isColReduced_reduceCols _
  | succ k _ => rw [batchedReduced_succ]; exact isColReduced_reduceCols _

/-- Columns with vertical entrance level `> ℓ` vanish in `batchedReduced A colLevel ℓ`. -/
theorem batchedReduced_colVec_eq_zero_of_lt (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) {ℓ : Fin (m + 1)} {j : Fin n} (h : ℓ < colLevel j) :
    colVec (batchedReduced A colLevel ℓ) j = 0 := by
  induction ℓ using Fin.induction generalizing j with
  | zero =>
    rw [batchedReduced_zero]
    exact (reduceCols_colVec_eq_zero_of_colVec_eq_zero (sliceMatrix_colVec_of_gt A colLevel h)).1
  | succ k _ =>
    rw [batchedReduced_succ]
    exact (reduceCols_colVec_eq_zero_of_colVec_eq_zero
      (insertBatch_colVec_of_gt _ A colLevel h)).1

/-- Prefix column-span invariance of `batchedReduced A colLevel ℓ` relative to `sliceMatrix`. -/
theorem span_prefix_colVec_batchedReduced (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (ℓ : Fin (m + 1)) (t : ℕ) :
    Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec (batchedReduced A colLevel ℓ) j = v} =
      Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec (sliceMatrix A colLevel ℓ) j = v} := by
  induction ℓ using Fin.induction generalizing t with
  | zero => rw [batchedReduced_zero]; exact span_prefix_colVec_reduceCols _ t
  | succ k ih =>
    rw [batchedReduced_succ, span_prefix_colVec_reduceCols,
      span_colVec_sliceMatrix_filter A colLevel k.succ (fun j ↦ (j : ℕ) < t)]
    let Rk := batchedReduced A colLevel k.castSucc
    have hRk : Submodule.span (ZMod 2) {v | ∃ j : Fin n, (j : ℕ) < t ∧ colVec Rk j = v} =
        Submodule.span (ZMod 2)
          {v | ∃ j : Fin n, colLevel j ≤ k.castSucc ∧ (j : ℕ) < t ∧ colVec A j = v} :=
      (ih t).trans (span_colVec_sliceMatrix_filter A colLevel k.castSucc (fun j ↦ (j : ℕ) < t))
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro v ⟨j, hjt, rfl⟩; rcases lt_trichotomy (colLevel j) k.succ with hlt | heq | hgt
      · rw [insertBatch_colVec_of_lt _ _ _ hlt]
        have hmem : colVec Rk j ∈ Submodule.span (ZMod 2)
            {v | ∃ j' : Fin n, colLevel j' ≤ k.castSucc ∧ (j' : ℕ) < t ∧ colVec A j' = v} := by
          rw [← hRk]; exact Submodule.subset_span ⟨j, hjt, rfl⟩
        refine Submodule.span_mono ?_ hmem; rintro _ ⟨j', hle', hj't, rfl⟩
        exact ⟨j', le_trans hle' (Fin.castSucc_le_succ k), hj't, rfl⟩
      · rw [insertBatch_colVec_of_eq _ _ _ heq]
        exact Submodule.subset_span ⟨j, le_of_eq heq, hjt, rfl⟩
      · rw [insertBatch_colVec_of_gt _ _ _ hgt]; exact Submodule.zero_mem _
    · rintro v ⟨j, hle, hjt, rfl⟩; rcases lt_or_eq_of_le hle with hlt | heq
      · have hmem : colVec A j ∈ Submodule.span (ZMod 2)
            {v | ∃ j' : Fin n, (j' : ℕ) < t ∧ colVec Rk j' = v} := by
          rw [hRk]; exact Submodule.subset_span ⟨j, Fin.le_castSucc_iff.mpr hlt, hjt, rfl⟩
        refine (Submodule.span_le.mpr ?_) hmem; rintro w ⟨j', hj't, rfl⟩
        by_cases hlt' : colLevel j' < k.succ
        · exact Submodule.subset_span ⟨j', hj't, insertBatch_colVec_of_lt _ _ _ hlt'⟩
        · rw [batchedReduced_colVec_eq_zero_of_lt A colLevel
            (lt_of_lt_of_le Fin.castSucc_lt_succ (not_lt.mp hlt'))]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, hjt, insertBatch_colVec_of_eq _ _ _ heq⟩

/-- Equality between the span of nonzero columns of `batchedReduced A colLevel ℓ` with
`colDeath j ≤ t` and the span of `{colVec A j | colLevel j ≤ ℓ ∧ colDeath j ≤ t}` for monotone
`colDeath : Fin n →o α`. -/
theorem span_colDeath_le_batchedReduced {α : Type*} [Preorder α]
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (colDeath : Fin n →o α) (ℓ : Fin (m + 1)) (t : α) :
    Submodule.span (ZMod 2) (Set.range
        (fun j : {j : Fin n // colVec (batchedReduced A colLevel ℓ) j ≠ 0 ∧ colDeath j ≤ t} ↦
          colVec (batchedReduced A colLevel ℓ) j.1)) =
      Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, colLevel j ≤ ℓ ∧ colDeath j ≤ t ∧ colVec A j = v} :=
  (span_colDeath_le_of_prefix_span_eq (span_prefix_colVec_batchedReduced A colLevel ℓ)
    colDeath t).trans (span_colVec_sliceMatrix_filter A colLevel ℓ (fun j ↦ colDeath j ≤ t))

/-- Slice filtration-adapted basis of `{colVec A j | colLevel j ≤ ℓ ∧ colDeath j ≤ t}` from
`batchedReduced A colLevel ℓ`. -/
noncomputable def basis_colDeath_le_of_batchedReduced {α : Type*} [Preorder α]
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (colDeath : Fin n →o α) (ℓ : Fin (m + 1)) (t : α) :
    Module.Basis {j : Fin n // colVec (batchedReduced A colLevel ℓ) j ≠ 0 ∧ colDeath j ≤ t}
      (ZMod 2) (Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, colLevel j ≤ ℓ ∧ colDeath j ≤ t ∧ colVec A j = v}) :=
  (Module.Basis.span (linearIndependent_subset_colVec_of_isColReduced
    (isColReduced_batchedReduced A colLevel ℓ) (fun j ↦ colDeath j ≤ t))).map
    (LinearEquiv.ofEq _ _ (span_colDeath_le_batchedReduced A colLevel colDeath ℓ t))

/-- Evaluation of `basis_colDeath_le_of_batchedReduced` at column index `j`. -/
@[simp] theorem basis_colDeath_le_of_batchedReduced_apply {α : Type*} [Preorder α]
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (colDeath : Fin n →o α) (ℓ : Fin (m + 1)) (t : α)
    (j : {j : Fin n // colVec (batchedReduced A colLevel ℓ) j ≠ 0 ∧ colDeath j ≤ t}) :
    ((basis_colDeath_le_of_batchedReduced A colLevel colDeath ℓ t j :
      Submodule.span (ZMod 2)
        {v | ∃ j : Fin n, colLevel j ≤ ℓ ∧ colDeath j ≤ t ∧ colVec A j = v}) :
      Fin r → ZMod 2) = colVec (batchedReduced A colLevel ℓ) j.1 := by
  simp [basis_colDeath_le_of_batchedReduced]

private lemma rowBirth_le_colDeath_of_batchedReduced {α : Type*} [Preorder α]
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (rowBirth : Fin r → α) (colDeath : Fin n →o α)
    (hbd : ∀ i j, A i j ≠ 0 → rowBirth i ≤ colDeath j) (ℓ : Fin (m + 1)) :
    ∀ j : Fin n, ∀ i : Fin r,
      colVec (batchedReduced A colLevel ℓ) j i ≠ 0 → rowBirth i ≤ colDeath j := by
  induction ℓ using Fin.induction with
  | zero =>
    intro j i hne; rw [batchedReduced_zero] at hne
    refine rowBirth_le_colDeath_of_reduceCols _ rowBirth colDeath (fun i' j' hij ↦ ?_) n j i hne
    rw [sliceMatrix_apply] at hij; split_ifs at hij; exacts [hbd i' j' hij, absurd rfl hij]
  | succ k ih =>
    intro j i hne; rw [batchedReduced_succ] at hne
    refine rowBirth_le_colDeath_of_reduceCols _ rowBirth colDeath (fun i' j' hij ↦ ?_) n j i hne
    rw [insertBatch_apply] at hij; split_ifs at hij
    exacts [ih j' i' hij, hbd i' j' hij, absurd rfl hij]

/-- Pivot birth-death and entry birth-pivot bounds for `batchedReduced A colLevel ℓ` at every
horizontal slice `ℓ`. -/
theorem rowBirth_pivot_le_colDeath_of_batchedReduced {α : Type*} [Preorder α]
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (colLevel : Fin n → Fin (m + 1))
    (rowBirth : Fin r →o α) (colDeath : Fin n →o α)
    (hbd : ∀ i j, A i j ≠ 0 → rowBirth i ≤ colDeath j) (ℓ : Fin (m + 1)) {j : Fin n} {p : Fin r}
    (hpiv : colPivot (colVec (batchedReduced A colLevel ℓ) j) = some p) :
    rowBirth p ≤ colDeath j ∧
      ∀ i : Fin r, batchedReduced A colLevel ℓ i j ≠ 0 → rowBirth i ≤ rowBirth p := by
  refine ⟨rowBirth_le_colDeath_of_batchedReduced A colLevel rowBirth colDeath hbd ℓ j p
    (ne_zero_of_colPivot_eq_some hpiv), fun i hi ↦ ?_⟩
  by_contra hlt; have hpi : p < i := not_le.mp fun hip ↦ hlt (rowBirth.monotone hip)
  exact hi (eq_zero_of_gt_of_colPivot_eq_some (c := colVec (batchedReduced A colLevel ℓ) j) hpiv
    hpi)

/-- On-the-fly decomposition of any slice-`k.castSucc` column `j` (`colLevel j ≤ k.castSucc`) into
distinct nonzero columns of `batchedReduced A colLevel k.succ` via `reduceColTrace B_step j` for
`B_step := insertBatch (batchedReduced A colLevel k.castSucc) A colLevel k.succ`. -/
theorem batchedReduced_step_decomposition (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (colLevel : Fin n → Fin (m + 1)) (k : Fin m) {j : Fin n} (hj : colLevel j ≤ k.castSucc) :
    let B_step := insertBatch (batchedReduced A colLevel k.castSucc) A colLevel k.succ
    colVec (batchedReduced A colLevel k.castSucc) j =
      (∑ i ∈ (reduceColTrace B_step j).toFinset, colVec (batchedReduced A colLevel k.succ) i) +
        colVec (batchedReduced A colLevel k.succ) j ∧
    (∀ i ∈ reduceColTrace B_step j, i < j ∧ colVec (batchedReduced A colLevel k.succ) i ≠ 0) ∧
    (colVec (batchedReduced A colLevel k.succ) j = 0 →
      colVec (batchedReduced A colLevel k.castSucc) j =
        ∑ i ∈ (reduceColTrace B_step j).toFinset, colVec (batchedReduced A colLevel k.succ) i) ∧
    (colVec (batchedReduced A colLevel k.succ) j ≠ 0 →
      j ∉ (reduceColTrace B_step j).toFinset ∧
      colVec (batchedReduced A colLevel k.castSucc) j =
        ∑ i ∈ insert j (reduceColTrace B_step j).toFinset,
          colVec (batchedReduced A colLevel k.succ) i) := by
  classical
  dsimp only; let B_step := insertBatch (batchedReduced A colLevel k.castSucc) A colLevel k.succ
  have hBcol : colVec B_step j = colVec (batchedReduced A colLevel k.castSucc) j :=
    insertBatch_colVec_of_lt _ _ _ (lt_of_le_of_lt hj Fin.castSucc_lt_succ)
  have hsucc : batchedReduced A colLevel k.succ = reduceCols B_step :=
    batchedReduced_succ A colLevel k
  refine ⟨by rw [← hBcol, hsucc]; exact colVec_eq_sum_reduceColTrace_add_reduceCols B_step j,
    fun i hi ↦ ?_, fun h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [hsucc]; have htr := reducePrefixCols_colVec_eq_reduceCols_of_mem_trace B_step hi
    exact ⟨htr.1, htr.2.1⟩
  · rw [← hBcol, hsucc]; rw [hsucc] at h0; exact colVec_eq_sum_reduceColTrace_of_eq_zero B_step h0
  · rw [← hBcol, hsucc]; rw [hsucc] at hne
    exact colVec_eq_sum_insert_reduceColTrace_of_ne_zero B_step hne

end BatchedReduction

end Papers.arxiv_2405_14302
