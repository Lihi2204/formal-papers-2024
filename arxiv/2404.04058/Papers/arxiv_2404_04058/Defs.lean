module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Complete Non-Ambiguous Trees, Leaf Matrices, and Determinant Counting Sequences

Formalization of Sections 2 and 3 of Daniel Chen, *Alternative Proof of the Determinant of
Complete Non-Ambiguous Trees* (`arXiv:2404.04058v1`): non-ambiguous trees on rectangular grids,
rooted binary tree structure via immediate precursors, CNATs, square dimensions and vertex/leaf
counts, matrix and leaf-matrix representations, the Chen–Ohlig leaf-matrix determinant identity,
counting sequences $A_n, B_n, T_n, D_n = A_n - B_n$, values at $n = 0, 1, 2$, and a $4 \times 4$
witness.

## Main declarations

- `Papers.arxiv_2404_04058.IsNonAmbiguousTree`, `Papers.arxiv_2404_04058.NonAmbiguousTree`,
  `Papers.arxiv_2404_04058.natVertices`, `Papers.arxiv_2404_04058.natRoot`,
  `Papers.arxiv_2404_04058.natParent`, `Papers.arxiv_2404_04058.natTreeGraph`,
  `Papers.arxiv_2404_04058.isTree_natTreeGraph`, `Papers.arxiv_2404_04058.natChildren`,
  `Papers.arxiv_2404_04058.isNatLeaf`, `Papers.arxiv_2404_04058.IsCompleteNonAmbiguousTree`,
  `Papers.arxiv_2404_04058.isCompleteNonAmbiguousTree_iff_children_zero_or_two`,
  `Papers.arxiv_2404_04058.eq_of_isCompleteNonAmbiguousTree`,
  `Papers.arxiv_2404_04058.card_natLeaves`, `Papers.arxiv_2404_04058.card_natVertices_eq`.
- `Papers.arxiv_2404_04058.CNAT`, `Papers.arxiv_2404_04058.CNAT.toMatrix`,
  `Papers.arxiv_2404_04058.CNAT.leafMatrix`, `Papers.arxiv_2404_04058.CNAT.leafPerm`,
  `Papers.arxiv_2404_04058.CNAT.det_toMatrix_eq_det_leafMatrix`,
  `Papers.arxiv_2404_04058.CNAT.det_toMatrix_eq_one_or_neg_one`,
  `Papers.arxiv_2404_04058.cnatFigureOne`, `Papers.arxiv_2404_04058.cnatExampleFour`,
  `Papers.arxiv_2404_04058.cnatDetPosCount`, `Papers.arxiv_2404_04058.cnatDetNegCount`,
  `Papers.arxiv_2404_04058.cnatTotalCount`, `Papers.arxiv_2404_04058.cnatDefect`,
  `Papers.arxiv_2404_04058.two_mul_cnatDetPosCount`,
  `Papers.arxiv_2404_04058.two_mul_cnatDetNegCount`.

## Source correspondence

- Section 2, Definition `\label{def:CNAT}` (`main.tex` lines 72–85): `IsNonAmbiguousTree`,
  `natTreeGraph`, `isTree_natTreeGraph`, `IsCompleteNonAmbiguousTree`,
  `eq_of_isCompleteNonAmbiguousTree`, `card_natLeaves`, `card_natVertices_eq`.
- Section 2, Figure 1 (`output-figure0.pdf`, `main.tex` lines 87–91): `cnatFigureOne` and its
  vertex, leaf, leaf-permutation, and determinant properties.
- Section 2, Leaf Matrices and Chen–Ohlig determinant identity (`main.tex` lines 94–99):
  `CNAT.toMatrix`, `CNAT.leafMatrix`, `CNAT.leafMatrix_eq_permMatrix`,
  `CNAT.det_toMatrix_eq_det_leafMatrix`, `CNAT.det_toMatrix_eq_one_or_neg_one`.
- Section 3, `\label{sec:statement}` (`main.tex` lines 101–133): `cnatDetPosCount`,
  `cnatDetNegCount`, `cnatTotalCount`, `cnatDefect`, `two_mul_cnatDetPosCount`,
  `two_mul_cnatDetNegCount`, and exact values at $n = 0, 1, 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_04058

open scoped Matrix

/-! ### Non-ambiguous trees on rectangular grids -/

/-- A filling `G : Fin m → Fin n → Bool` of an $m \times n$ grid is a *non-ambiguous tree* if
`(0, 0)` exists and is dotted (`true`), every other dotted cell has a dotted cell above it in the
same column or to its left in the same row (but not both), and every row and column contains at
least one dotted cell. -/
def IsNonAmbiguousTree {m n : ℕ} (G : Fin m → Fin n → Bool) : Prop :=
  (∃ (hm : 0 < m) (hn : 0 < n), G ⟨0, hm⟩ ⟨0, hn⟩ = true) ∧
  (∀ i : Fin m, ∀ j : Fin n, G i j = true → (i.val, j.val) ≠ (0, 0) →
    ((∃ i' : Fin m, i' < i ∧ G i' j = true) ↔ ¬ (∃ j' : Fin n, j' < j ∧ G i j' = true))) ∧
  (∀ i : Fin m, ∃ j : Fin n, G i j = true) ∧ (∀ j : Fin n, ∃ i : Fin m, G i j = true)

theorem isNonAmbiguousTree_def {m n : ℕ} (G : Fin m → Fin n → Bool) : IsNonAmbiguousTree G =
    ((∃ (hm : 0 < m) (hn : 0 < n), G ⟨0, hm⟩ ⟨0, hn⟩ = true) ∧
    (∀ i : Fin m, ∀ j : Fin n, G i j = true → (i.val, j.val) ≠ (0, 0) →
      ((∃ i' : Fin m, i' < i ∧ G i' j = true) ↔ ¬ (∃ j' : Fin n, j' < j ∧ G i j' = true))) ∧
    (∀ i : Fin m, ∃ j : Fin n, G i j = true) ∧ (∀ j : Fin n, ∃ i : Fin m, G i j = true)) := rfl

/-- Decidability of `IsNonAmbiguousTree` on finite rectangular grids. -/
instance instDecidableIsNonAmbiguousTree {m n : ℕ} (G : Fin m → Fin n → Bool) :
    Decidable (IsNonAmbiguousTree G) :=
  decidable_of_iff ((if hm : 0 < m then if hn : 0 < n then
      G ⟨0, hm⟩ ⟨0, hn⟩ = true else False else False) ∧
    (∀ i : Fin m, ∀ j : Fin n, G i j = true → (i.val, j.val) ≠ (0, 0) →
      ((∃ i' : Fin m, i' < i ∧ G i' j = true) ↔ ¬ (∃ j' : Fin n, j' < j ∧ G i j' = true))) ∧
    (∀ i : Fin m, ∃ j : Fin n, G i j = true) ∧ (∀ j : Fin n, ∃ i : Fin m, G i j = true)) (by
    refine and_congr_left' ⟨fun h ↦ ?_, fun ⟨hm, hn, h⟩ ↦ by simp [hm, hn, h]⟩
    split_ifs at h with hm hn; exact ⟨hm, hn, h⟩)

/-- A non-ambiguous tree always has positive row count. -/
theorem IsNonAmbiguousTree.pos_left {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : 0 < m := hG.1.1

/-- A non-ambiguous tree always has positive column count. -/
theorem IsNonAmbiguousTree.pos_right {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : 0 < n := hG.1.2.1

/-- The top-left cell `(0, 0)` of a non-ambiguous tree is dotted. -/
theorem IsNonAmbiguousTree.root_mem {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : G ⟨0, hG.pos_left⟩ ⟨0, hG.pos_right⟩ = true := hG.1.2.2

/-- Non-ambiguity condition for non-root vertices of a non-ambiguous tree. -/
theorem IsNonAmbiguousTree.nonambig {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {i : Fin m} {j : Fin n} (hij : G i j = true)
    (hne : (i.val, j.val) ≠ (0, 0)) :
    (∃ i' : Fin m, i' < i ∧ G i' j = true) ↔ ¬ (∃ j' : Fin n, j' < j ∧ G i j' = true) :=
  hG.2.1 i j hij hne

/-- Every non-root vertex has a dotted precursor above it in its column or left of it in its row. -/
theorem IsNonAmbiguousTree.exists_precursor {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {i : Fin m} {j : Fin n} (hij : G i j = true)
    (hne : (i.val, j.val) ≠ (0, 0)) :
    (∃ i' : Fin m, i' < i ∧ G i' j = true) ∨ (∃ j' : Fin n, j' < j ∧ G i j' = true) :=
  if hrow : ∃ j' : Fin n, j' < j ∧ G i j' = true then Or.inr hrow
  else Or.inl ((hG.nonambig hij hne).mpr hrow)

/-- No vertex of a non-ambiguous tree has both a dotted cell above it and one to its left. -/
theorem IsNonAmbiguousTree.not_both_precursors {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {i : Fin m} {j : Fin n} (hij : G i j = true) :
    ¬ ((∃ i' : Fin m, i' < i ∧ G i' j = true) ∧ (∃ j' : Fin n, j' < j ∧ G i j' = true)) := by
  by_cases hne : (i.val, j.val) = (0, 0)
  · rintro ⟨⟨i', hi', _⟩, _⟩; have hi0 : i.val = 0 := congrArg Prod.fst hne; omega
  · exact fun ⟨hcol, hrow⟩ ↦ (hG.nonambig hij hne).mp hcol hrow

/-- Every row of a non-ambiguous tree contains at least one vertex. -/
theorem IsNonAmbiguousTree.row_nonempty {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (i : Fin m) : ∃ j : Fin n, G i j = true := hG.2.2.1 i

/-- Every column of a non-ambiguous tree contains at least one vertex. -/
theorem IsNonAmbiguousTree.col_nonempty {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (j : Fin n) : ∃ i : Fin m, G i j = true := hG.2.2.2 j

private theorem isNonAmbiguousTree_transpose {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : IsNonAmbiguousTree (fun j i ↦ G i j) := by
  refine ⟨⟨hG.pos_right, hG.pos_left, hG.root_mem⟩, fun j i hji hne ↦ ?_,
    hG.col_nonempty, hG.row_nonempty⟩
  have hiff := hG.nonambig hji (fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
  exact ⟨fun hcol hrow ↦ hiff.mp hrow hcol, fun hnot ↦ not_not.mp fun h ↦ hnot (hiff.mpr h)⟩

/-- The finite type of $m \times n$ non-ambiguous trees. -/
def NonAmbiguousTree (m n : ℕ) : Type := { G : Fin m → Fin n → Bool // IsNonAmbiguousTree G }

/-- Decidable equality on `NonAmbiguousTree m n`. -/
instance instDecidableEqNonAmbiguousTree (m n : ℕ) : DecidableEq (NonAmbiguousTree m n) :=
  inferInstanceAs (DecidableEq { G : Fin m → Fin n → Bool // IsNonAmbiguousTree G })

/-- Finite enumeration instance for `NonAmbiguousTree m n`. -/
instance instFintypeNonAmbiguousTree (m n : ℕ) : Fintype (NonAmbiguousTree m n) :=
  inferInstanceAs (Fintype { G : Fin m → Fin n → Bool // IsNonAmbiguousTree G })

/-- The underlying Boolean grid of a non-ambiguous tree. -/
def NonAmbiguousTree.grid {m n : ℕ} (T : NonAmbiguousTree m n) : Fin m → Fin n → Bool := T.1

/-- Every `NonAmbiguousTree` satisfies `IsNonAmbiguousTree`. -/
theorem NonAmbiguousTree.isNonAmbiguousTree {m n : ℕ} (T : NonAmbiguousTree m n) :
    IsNonAmbiguousTree T.grid := T.2

/-- Extensionality for `NonAmbiguousTree`: equality is determined by the underlying grid. -/
@[ext] theorem NonAmbiguousTree.ext {m n : ℕ} {T₁ T₂ : NonAmbiguousTree m n}
    (h : T₁.grid = T₂.grid) : T₁ = T₂ := Subtype.ext h

/-! ### Rooted binary tree structure, immediate precursors, and leaves -/

/-- The type of vertices (dotted cells) of a grid `G : Fin m → Fin n → Bool`. -/
abbrev natVertices {m n : ℕ} (G : Fin m → Fin n → Bool) : Type :=
  { p : Fin m × Fin n // G p.1 p.2 = true }

/-- The root vertex `(0, 0)` of a non-ambiguous tree. -/
def natRoot {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G) : natVertices G :=
  ⟨(⟨0, hG.pos_left⟩, ⟨0, hG.pos_right⟩), hG.root_mem⟩

@[simp, grind =] theorem natRoot_val_fst {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : (natRoot hG).1.1.val = 0 := rfl

@[simp, grind =] theorem natRoot_val_snd {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : (natRoot hG).1.2.val = 0 := rfl

/-- A vertex `v` differs from the root iff its coordinates `(i.val, j.val)` differ from `(0, 0)`. -/
theorem natVertices_ne_root_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    v ≠ natRoot hG ↔ (v.1.1.val, v.1.2.val) ≠ (0, 0) :=
  ⟨fun hne hc ↦ hne (Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst hc))
    (Fin.ext (congrArg Prod.snd hc)))), fun hc heq ↦ hc (by rw [heq]; simp)⟩

/-- The unique immediate precursor (parent) of a non-root vertex `v` in a non-ambiguous tree:
the lowest dotted cell strictly above `v` in the same column if one exists, otherwise the
rightmost dotted cell strictly to the left of `v` in the same row. -/
def natParent {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G)
    (v : natVertices G) (hv : v ≠ natRoot hG) : natVertices G :=
  let colAbove := Finset.univ.filter fun i' : Fin m ↦ i' < v.1.1 ∧ G i' v.1.2 = true
  if hcol : colAbove.Nonempty then
    ⟨(colAbove.max' hcol, v.1.2), (Finset.mem_filter.mp (colAbove.max'_mem hcol)).2.2⟩
  else
    let rowLeft := Finset.univ.filter fun j' : Fin n ↦ j' < v.1.2 ∧ G v.1.1 j' = true
    have hrow : rowLeft.Nonempty := by
      rcases hG.exists_precursor v.2 ((natVertices_ne_root_iff hG v).mp hv) with
        ⟨i', hi', h⟩ | ⟨j', hj', h⟩
      · exact False.elim (hcol ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', h⟩⟩)
      · exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', h⟩⟩
    ⟨(v.1.1, rowLeft.max' hrow), (Finset.mem_filter.mp (rowLeft.max'_mem hrow)).2.2⟩

/-- Every parent-child pair `(v, w)` lies either in the same column (`v.1 < w.1`) or in the same
row (`v.2 < w.2`). -/
theorem natParent_eq_cases {m n : ℕ} {G : Fin m → Fin n → Bool}
    {hG : IsNonAmbiguousTree G} {v w : natVertices G} {hw : w ≠ natRoot hG}
    (hpar : natParent hG w hw = v) :
    (v.1.1 < w.1.1 ∧ w.1.2 = v.1.2) ∨ (v.1.2 < w.1.2 ∧ w.1.1 = v.1.1) := by
  subst hpar; dsimp only [natParent]; split_ifs with hcol
  · exact Or.inl ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hcol)).2.1, rfl⟩
  · have hrow : (Finset.univ.filter fun j' : Fin n ↦ j' < w.1.2 ∧ G w.1.1 j' = true).Nonempty :=
      (hG.exists_precursor w.2 ((natVertices_ne_root_iff hG w).mp hw)).elim
        (fun ⟨i', hi', hG⟩ ↦
          False.elim (hcol ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', hG⟩⟩))
        (fun ⟨j', hj', hG⟩ ↦ ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hG⟩⟩)
    exact Or.inr ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hrow)).2.1, rfl⟩

/-- Passing to `natParent` strictly decreases the coordinate sum `i + j`. -/
theorem natParent_coordSum_lt {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) (hv : v ≠ natRoot hG) :
    (natParent hG v hv).1.1.val + (natParent hG v hv).1.2.val < v.1.1.val + v.1.2.val := by
  rcases natParent_eq_cases (hG := hG) (hw := hv) rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact Nat.add_lt_add_right h1 _
  · rw [h2]; exact Nat.add_lt_add_left h1 _

/-- No vertex equals its own `natParent`. -/
theorem natParent_ne {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) (hv : v ≠ natRoot hG) :
    natParent hG v hv ≠ v := fun heq ↦ by
  have hlt := natParent_coordSum_lt hG v hv; rw [heq] at hlt; omega

private def swapVert {m n : ℕ} {G : Fin m → Fin n → Bool} (v : natVertices G) :
    natVertices (fun j i ↦ G i j) := ⟨(v.1.2, v.1.1), v.2⟩

private lemma swapVert_ne_root {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {v : natVertices G} (hv : v ≠ natRoot hG) :
    swapVert v ≠ natRoot (isNonAmbiguousTree_transpose hG) := by
  rw [natVertices_ne_root_iff] at hv ⊢
  exact fun h ↦ hv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

private lemma natParent_transpose {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (w : natVertices G) (hw : w ≠ natRoot hG) :
    natParent (isNonAmbiguousTree_transpose hG) (swapVert w) (swapVert_ne_root hG hw) =
      swapVert (natParent hG w hw) := by
  dsimp only [natParent, swapVert]
  by_cases h1 : (Finset.univ.filter fun j' : Fin n ↦ j' < w.1.2 ∧ G w.1.1 j' = true).Nonempty <;>
    by_cases h2 : (Finset.univ.filter fun i' : Fin m ↦ i' < w.1.1 ∧ G i' w.1.2 = true).Nonempty
  · obtain ⟨j', hj'⟩ := h1; obtain ⟨i', hi'⟩ := h2
    exact False.elim (hG.not_both_precursors w.2
      ⟨⟨i', (Finset.mem_filter.mp hi').2⟩, ⟨j', (Finset.mem_filter.mp hj').2⟩⟩)
  · simp [h1, h2]
  · simp [h1, h2]
  · rcases hG.exists_precursor w.2 ((natVertices_ne_root_iff hG w).mp hw) with
      ⟨i', hi', hG⟩ | ⟨j', hj', hG⟩
    · exact False.elim (h2 ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', hG⟩⟩)
    · exact False.elim (h1 ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hG⟩⟩)

/-- Characterization of when `v` is the parent of `w` in the same column: `v.1 < w.1`, same
column, and no dotted cell lies strictly between `v.1` and `w.1` in that column. -/
theorem natParent_col_eq_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v w : natVertices G) (hw : w ≠ natRoot hG) :
    natParent hG w hw = v ∧ w.1.2 = v.1.2 ↔ v.1.1 < w.1.1 ∧ w.1.2 = v.1.2 ∧
      ∀ i'' : Fin m, v.1.1 < i'' → i'' < w.1.1 → G i'' v.1.2 = false := by
  let colAbove := Finset.univ.filter fun i' : Fin m ↦ i' < w.1.1 ∧ G i' w.1.2 = true
  constructor
  · rintro ⟨hpar, hcolEq⟩; rcases natParent_eq_cases hpar with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · refine ⟨hlt, hcolEq, fun i'' hi1 hi2 ↦ by_contra fun ht ↦ ?_⟩
      have hparVal : (natParent hG w hw).1.1 ≤ v.1.1 := by rw [hpar]
      dsimp only [natParent] at hparVal; split_ifs at hparVal with hcol
      · exact absurd ((Finset.le_max' colAbove i'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2,
          hcolEq ▸ Bool.eq_true_of_not_eq_false ht⟩)).trans hparVal) (not_le_of_gt hi1)
      · exact absurd ⟨v.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcolEq ▸ v.2⟩⟩ hcol
    · rw [hcolEq] at hlt; exact False.elim (lt_irrefl v.1.2 hlt)
  · rintro ⟨hlt, hcolEq, hgap⟩
    have hcol : colAbove.Nonempty :=
      ⟨v.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcolEq ▸ v.2⟩⟩
    refine ⟨Subtype.ext ?_, hcolEq⟩; rw [natParent, dite_eq_left_of_eq_true (eq_true hcol)]
    have hmem := Finset.mem_filter.mp (colAbove.max'_mem hcol)
    have hle := Finset.le_max' colAbove v.1.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcolEq ▸ v.2⟩)
    refine Prod.ext ?_ hcolEq
    rcases lt_or_eq_of_le hle with hgt | heq
    · have hf := hgap _ hgt hmem.2.1; have hm := hcolEq ▸ hmem.2.2; rw [hm] at hf; cases hf
    · exact heq.symm

/-- Characterization of when `v` is the parent of `w` in the same row: `v.2 < w.2`, same row,
and no dotted cell lies strictly between `v.2` and `w.2` in that row. -/
theorem natParent_row_eq_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v w : natVertices G) (hw : w ≠ natRoot hG) :
    natParent hG w hw = v ∧ w.1.1 = v.1.1 ↔ v.1.2 < w.1.2 ∧ w.1.1 = v.1.1 ∧
      ∀ j'' : Fin n, v.1.2 < j'' → j'' < w.1.2 → G v.1.1 j'' = false := by
  have hiff := natParent_col_eq_iff (isNonAmbiguousTree_transpose hG)
    (swapVert v) (swapVert w) (swapVert_ne_root hG hw)
  rw [natParent_transpose hG w hw] at hiff
  simpa [swapVert, Subtype.ext_iff, Prod.ext_iff, and_comm] using hiff

/-- The simple graph on vertices of a non-ambiguous tree obtained by connecting each non-root vertex
to its unique immediate precursor `natParent`. -/
def natTreeGraph {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G) :
    SimpleGraph (natVertices G) where
  Adj u v := (∃ hu : u ≠ natRoot hG, natParent hG u hu = v) ∨
    (∃ hv : v ≠ natRoot hG, natParent hG v hv = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨hv, heq⟩ | ⟨hv, heq⟩ <;> exact natParent_ne hG v hv heq⟩

theorem natTreeGraph_adj {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G)
    (u v : natVertices G) : (natTreeGraph hG).Adj u v ↔
      (∃ hu : u ≠ natRoot hG, natParent hG u hu = v) ∨
      (∃ hv : v ≠ natRoot hG, natParent hG v hv = u) := Iff.rfl

private theorem natTreeGraph_reachable_root_aux {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : ∀ k : ℕ, ∀ v : natVertices G,
      v.1.1.val + v.1.2.val ≤ k → (natTreeGraph hG).Reachable v (natRoot hG)
  | 0, v, hk => by
    have hr : v = natRoot hG :=
      not_ne_iff.mp fun hne ↦ (natVertices_ne_root_iff hG v).mp hne (by ext <;> omega)
    subst hr; exact SimpleGraph.Reachable.refl _
  | k + 1, v, hk => by
    by_cases hv : v = natRoot hG
    · subst hv; exact SimpleGraph.Reachable.refl _
    · have := natParent_coordSum_lt hG v hv
      exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv, rfl⟩ : (natTreeGraph hG).Adj v _)).trans
        (natTreeGraph_reachable_root_aux hG k _ (by omega))

/-- Every vertex of a non-ambiguous tree is reachable from the root in `natTreeGraph`. -/
theorem natTreeGraph_reachable_root {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    (natTreeGraph hG).Reachable v (natRoot hG) :=
  natTreeGraph_reachable_root_aux hG (v.1.1.val + v.1.2.val) v le_rfl

/-- `natTreeGraph` is connected. -/
theorem natTreeGraph_connected {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : (natTreeGraph hG).Connected :=
  have : Nonempty (natVertices G) := ⟨natRoot hG⟩
  SimpleGraph.Connected.mk fun u v ↦
    (natTreeGraph_reachable_root hG u).trans (natTreeGraph_reachable_root hG v).symm

/-- A non-ambiguous tree with `|V|` vertices has `|V| - 1` edges in `natTreeGraph`. -/
theorem ncard_edgeSet_natTreeGraph {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) :
    Nat.card (natTreeGraph hG).edgeSet + 1 = Nat.card (natVertices G) := by
  classical have : Nonempty (natVertices G) := ⟨natRoot hG⟩
  let f : { v : natVertices G // v ≠ natRoot hG } → (natTreeGraph hG).edgeSet :=
    fun v ↦ ⟨s(v.1, natParent hG v.1 v.2), Or.inl ⟨v.2, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun u v heq ↦ by
    have hsym := congrArg Subtype.val heq; rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have := natParent_coordSum_lt hG u.1 u.2; have := natParent_coordSum_lt hG v.1 v.2
      have := congrArg (fun x : natVertices G ↦ x.1.1.val + x.1.2.val) h1
      have := congrArg (fun x : natVertices G ↦ x.1.1.val + x.1.2.val) h2; omega,
    fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, natTreeGraph_adj] at he
      rcases he with ⟨hu, hpar⟩ | ⟨hv, hpar⟩
      · exact ⟨⟨u, hu⟩, Subtype.ext (by simp [f, hpar])⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by simp [f, hpar, Sym2.eq_swap])⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : natVertices G ↦ v = natRoot hG),
    Fintype.card_subtype_eq, Nat.sub_add_cancel Fintype.card_pos]

/-- The underlying graph `natTreeGraph` of any non-ambiguous tree is a tree. -/
theorem isTree_natTreeGraph {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) : (natTreeGraph hG).IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨natTreeGraph_connected hG, ncard_edgeSet_natTreeGraph hG⟩

/-- Finset of children of a vertex `v` in a non-ambiguous tree. -/
noncomputable def natChildren {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G)
    (v : natVertices G) : Finset (natVertices G) := by
  classical exact Finset.univ.filter fun w ↦ ∃ hw : w ≠ natRoot hG, natParent hG w hw = v

@[simp, grind =] theorem mem_natChildren_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v w : natVertices G) :
    w ∈ natChildren hG v ↔ ∃ hw : w ≠ natRoot hG, natParent hG w hw = v := by
  classical simp [natChildren]

/-- Every child of `v` lies either below `v` in column `v.2` or right of `v` in row `v.1`. -/
theorem mem_natChildren_cases {m n : ℕ} {G : Fin m → Fin n → Bool}
    {hG : IsNonAmbiguousTree G} {v w : natVertices G} (hw : w ∈ natChildren hG v) :
    (v.1.1 < w.1.1 ∧ w.1.2 = v.1.2) ∨ (v.1.2 < w.1.2 ∧ w.1.1 = v.1.1) :=
  natParent_eq_cases ((mem_natChildren_iff hG v w).mp hw).choose_spec

/-- A vertex `v` has a child below it in the same column iff there is some dotted cell strictly
below `v` in that column; moreover, that child is unique (the highest such dotted cell). -/
theorem existsUnique_col_child_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    (∃! w : natVertices G, w ∈ natChildren hG v ∧ w.1.2 = v.1.2) ↔
      ∃ i' : Fin m, v.1.1 < i' ∧ G i' v.1.2 = true := by
  constructor
  · rintro ⟨w, ⟨hw, hcol⟩, _⟩; obtain ⟨hwne, hpar⟩ := (mem_natChildren_iff hG v w).mp hw
    exact ⟨w.1.1, ((natParent_col_eq_iff hG v w hwne).mp ⟨hpar, hcol⟩).1, hcol ▸ w.2⟩
  · rintro ⟨i', hi', hGi'⟩
    let below := Finset.univ.filter fun k : Fin m ↦ v.1.1 < k ∧ G k v.1.2 = true
    have hbelow : below.Nonempty := ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', hGi'⟩⟩
    have hm := Finset.mem_filter.mp (below.min'_mem hbelow)
    have hwne : (⟨(below.min' hbelow, v.1.2), hm.2.2⟩ : natVertices G) ≠ natRoot hG :=
      (natVertices_ne_root_iff hG _).mpr fun hc ↦ by
        have h0 : (below.min' hbelow).val = 0 := congrArg Prod.fst hc
        have hlt : v.1.1.val < (below.min' hbelow).val := hm.2.1; omega
    have hpar : natParent hG ⟨(below.min' hbelow, v.1.2), hm.2.2⟩ hwne = v :=
      ((natParent_col_eq_iff hG v _ hwne).mpr ⟨hm.2.1, rfl, fun i'' hi1 hi2 ↦ by_contra fun ht ↦
        absurd (Finset.min'_le below i'' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi1, Bool.eq_true_of_not_eq_false ht⟩)) (not_le_of_gt hi2)⟩).1
    refine ⟨⟨(below.min' hbelow, v.1.2), hm.2.2⟩,
      ⟨(mem_natChildren_iff hG v _).mpr ⟨hwne, hpar⟩, rfl⟩, fun w' ⟨hw', hcol'⟩ ↦ ?_⟩
    obtain ⟨hwne', hpar'⟩ := (mem_natChildren_iff hG v w').mp hw'
    have hspec := (natParent_col_eq_iff hG v w' hwne').mp ⟨hpar', hcol'⟩
    have hle := Finset.min'_le below w'.1.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hcol' ▸ w'.2⟩)
    refine Subtype.ext (Prod.ext ?_ hcol')
    rcases lt_or_eq_of_le hle with hgt | heq
    · have hf := hspec.2.2 _ hm.2.1 hgt; rw [hm.2.2] at hf; cases hf
    · exact heq.symm

private lemma swapVert_mem_natChildren_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v w : natVertices G) :
    swapVert w ∈ natChildren (isNonAmbiguousTree_transpose hG) (swapVert v) ↔
      w ∈ natChildren hG v := by
  simp only [mem_natChildren_iff]
  refine ⟨fun ⟨hwT, hpar⟩ ↦ ?_, fun ⟨hw, hpar⟩ ↦ ?_⟩
  · have hw : w ≠ natRoot hG := fun h ↦ hwT (by subst h; rfl)
    rw [natParent_transpose hG w hw] at hpar
    exact ⟨hw, Subtype.ext (Prod.ext (congrArg (fun x : natVertices _ ↦ x.1.2) hpar)
      (congrArg (fun x : natVertices _ ↦ x.1.1) hpar))⟩
  · exact ⟨swapVert_ne_root hG hw, hpar ▸ natParent_transpose hG w hw⟩

/-- A vertex `v` has a child to its right in the same row iff there is some dotted cell strictly
to the right of `v` in that row; moreover, that child is unique (the leftmost such dotted cell). -/
theorem existsUnique_row_child_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    (∃! w : natVertices G, w ∈ natChildren hG v ∧ w.1.1 = v.1.1) ↔
      ∃ j' : Fin n, v.1.2 < j' ∧ G v.1.1 j' = true :=
  let e : natVertices G ≃ natVertices (fun j i ↦ G i j) :=
    ⟨swapVert, swapVert, fun _ ↦ rfl, fun _ ↦ rfl⟩
  (e.existsUnique_congr fun w ↦ Iff.and (swapVert_mem_natChildren_iff hG v w).symm Iff.rfl).trans
    (existsUnique_col_child_iff (isNonAmbiguousTree_transpose hG) (swapVert v))

private lemma card_filter_eq_ite_of_iff_existsUnique {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] {q : Prop} [Decidable q]
    (hiff : (∃! x : α, x ∈ s ∧ p x) ↔ q) (hex : (∃ x ∈ s, p x) → q) :
    (s.filter p).card = if q then 1 else 0 := by
  split_ifs with hq
  · obtain ⟨x, hx, huniq⟩ := hiff.mpr hq
    exact Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr hx, fun y hy ↦ huniq y (Finset.mem_filter.mp hy)⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ hq (hex ⟨x, Finset.mem_filter.mp hx⟩)

/-- Exact child-count formula for any vertex `v` in a non-ambiguous tree: at most one child below
in its column and at most one child to the right in its row. -/
theorem card_natChildren_eq {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    (natChildren hG v).card =
      (if ∃ i' : Fin m, v.1.1 < i' ∧ G i' v.1.2 = true then 1 else 0) +
      (if ∃ j' : Fin n, v.1.2 < j' ∧ G v.1.1 j' = true then 1 else 0) := by
  classical
  let colC := (natChildren hG v).filter fun w ↦ w.1.2 = v.1.2
  let rowC := (natChildren hG v).filter fun w ↦ w.1.1 = v.1.1
  have hpart : natChildren hG v = colC ∪ rowC := by
    ext w; simp only [colC, rowC, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hw ↦ (mem_natChildren_cases hw).elim (fun h ↦ Or.inl ⟨hw, h.2⟩)
      (fun h ↦ Or.inr ⟨hw, h.2⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint colC rowC := Finset.disjoint_left.mpr fun w hwc hwr ↦ by
    rcases mem_natChildren_cases (Finset.mem_filter.mp hwc).1 with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · rw [(Finset.mem_filter.mp hwr).2] at hlt; exact lt_irrefl _ hlt
    · rw [(Finset.mem_filter.mp hwc).2] at hlt; exact lt_irrefl _ hlt
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    card_filter_eq_ite_of_iff_existsUnique _ _ (existsUnique_col_child_iff hG v)
      fun ⟨w, hw, hcol⟩ ↦ let ⟨hwne, hpar⟩ := (mem_natChildren_iff hG v w).mp hw
        ⟨w.1.1, ((natParent_col_eq_iff hG v w hwne).mp ⟨hpar, hcol⟩).1, hcol ▸ w.2⟩,
    card_filter_eq_ite_of_iff_existsUnique _ _ (existsUnique_row_child_iff hG v)
      fun ⟨w, hw, hrow⟩ ↦ let ⟨hwne, hpar⟩ := (mem_natChildren_iff hG v w).mp hw
        ⟨w.1.2, ((natParent_row_eq_iff hG v w hwne).mp ⟨hpar, hrow⟩).1, hrow ▸ w.2⟩]

/-- Every vertex in a non-ambiguous tree has at most `2` children. -/
theorem card_natChildren_le_two {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) : (natChildren hG v).card ≤ 2 := by
  classical rw [card_natChildren_eq]; split_ifs <;> omega

/-- Handshaking sum of child counts over all vertices of a non-ambiguous tree equals `|V| - 1`. -/
theorem sum_card_natChildren {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) :
    ∑ v : natVertices G, (natChildren hG v).card + 1 = Fintype.card (natVertices G) := by
  classical have : Nonempty (natVertices G) := ⟨natRoot hG⟩
  have hdisj : (↑(Finset.univ : Finset (natVertices G)) : Set (natVertices G)).PairwiseDisjoint
      (natChildren hG) := fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne
    (((mem_natChildren_iff hG v₁ w).mp hw1).choose_spec.symm.trans
      ((mem_natChildren_iff hG v₂ w).mp hw2).choose_spec)
  have hbi : Finset.univ.biUnion (natChildren hG) = Finset.univ.erase (natRoot hG) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_natChildren_iff, and_true]
    exact ⟨fun ⟨_, hwne, _⟩ ↦ hwne, fun hwne ↦ ⟨natParent hG w hwne, hwne, rfl⟩⟩
  rw [← Finset.card_biUnion hdisj, hbi, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.sub_add_cancel Fintype.card_pos]

/-- A dotted cell `(i, j)` is a *leaf* of `G` if there is no dotted cell strictly below it in
column `j` and no dotted cell strictly to its right in row `i`. -/
def isNatLeaf {m n : ℕ} (G : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : Prop :=
  G i j = true ∧ (∀ i' : Fin m, i < i' → G i' j = false) ∧ (∀ j' : Fin n, j < j' → G i j' = false)

theorem isNatLeaf_def {m n : ℕ} (G : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    isNatLeaf G i j = (G i j = true ∧
      (∀ i' : Fin m, i < i' → G i' j = false) ∧ (∀ j' : Fin n, j < j' → G i j' = false)) := rfl

/-- Decidability of `isNatLeaf`. -/
instance instDecidableIsNatLeaf {m n : ℕ} (G : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    Decidable (isNatLeaf G i j) :=
  inferInstanceAs (Decidable (G i j = true ∧
    (∀ i' : Fin m, i < i' → G i' j = false) ∧ (∀ j' : Fin n, j < j' → G i j' = false)))

/-- A vertex of a non-ambiguous tree has `0` children iff it is a leaf. -/
theorem card_natChildren_eq_zero_iff_isNatLeaf {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) :
    (natChildren hG v).card = 0 ↔ isNatLeaf G v.1.1 v.1.2 := by
  classical rw [card_natChildren_eq, isNatLeaf]
  refine ⟨fun hc ↦ ⟨v.2, fun i' hi' ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_,
    fun j' hj' ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_⟩, fun ⟨_, hc, hr⟩ ↦ ?_⟩
  · simp [show ∃ i'' : Fin m, v.1.1 < i'' ∧ G i'' v.1.2 = true from ⟨i', hi', ht⟩] at hc
  · simp [show ∃ j'' : Fin n, v.1.2 < j'' ∧ G v.1.1 j'' = true from ⟨j', hj', ht⟩] at hc
  · have h1 : ¬ ∃ i' : Fin m, v.1.1 < i' ∧ G i' v.1.2 = true :=
      fun ⟨i', hi', _⟩ ↦ by have := hc i' hi'; simp_all
    have h2 : ¬ ∃ j' : Fin n, v.1.2 < j' ∧ G v.1.1 j' = true :=
      fun ⟨j', hj', _⟩ ↦ by have := hr j' hj'; simp_all
    simp [h1, h2]

/-! ### Complete non-ambiguous trees, leaf bijections, and vertex counts -/

/-- A non-ambiguous tree `G : Fin m → Fin n → Bool` is *complete* (a CNAT) if every vertex has
either `0` or `2` children, equivalently every vertex has a vertex below it iff it has a vertex to
its right. -/
def IsCompleteNonAmbiguousTree {m n : ℕ} (G : Fin m → Fin n → Bool) : Prop :=
  IsNonAmbiguousTree G ∧
  ∀ i : Fin m, ∀ j : Fin n, G i j = true →
    ((∃ i' : Fin m, i < i' ∧ G i' j = true) ↔ (∃ j' : Fin n, j < j' ∧ G i j' = true))

theorem isCompleteNonAmbiguousTree_def {m n : ℕ} (G : Fin m → Fin n → Bool) :
    IsCompleteNonAmbiguousTree G = (IsNonAmbiguousTree G ∧ ∀ i : Fin m, ∀ j : Fin n,
      G i j = true → ((∃ i' : Fin m, i < i' ∧ G i' j = true) ↔
        (∃ j' : Fin n, j < j' ∧ G i j' = true))) := rfl

/-- Decidability of `IsCompleteNonAmbiguousTree`. -/
instance instDecidableIsCompleteNonAmbiguousTree {m n : ℕ} (G : Fin m → Fin n → Bool) :
    Decidable (IsCompleteNonAmbiguousTree G) :=
  inferInstanceAs (Decidable (IsNonAmbiguousTree G ∧ ∀ i : Fin m, ∀ j : Fin n, G i j = true →
    ((∃ i' : Fin m, i < i' ∧ G i' j = true) ↔ (∃ j' : Fin n, j < j' ∧ G i j' = true))))

private theorem isCompleteNonAmbiguousTree_transpose {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) : IsCompleteNonAmbiguousTree (fun j i ↦ G i j) :=
  ⟨isNonAmbiguousTree_transpose hG.1, fun j i hji ↦ (hG.2 i j hji).symm⟩

/-- A non-ambiguous tree is complete iff every vertex has `0` or `2` children in `natTreeGraph`. -/
theorem isCompleteNonAmbiguousTree_iff_children_zero_or_two {m n : ℕ}
    (G : Fin m → Fin n → Bool) :
    IsCompleteNonAmbiguousTree G ↔ ∃ hG : IsNonAmbiguousTree G,
      ∀ v : natVertices G, (natChildren hG v).card = 0 ∨ (natChildren hG v).card = 2 := by
  classical constructor
  · rintro ⟨hG, hcomp⟩; refine ⟨hG, fun v ↦ ?_⟩; rw [card_natChildren_eq]
    have hiff := hcomp v.1.1 v.1.2 v.2
    by_cases h1 : ∃ i' : Fin m, v.1.1 < i' ∧ G i' v.1.2 = true
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  · rintro ⟨hG, h02⟩; refine ⟨hG, fun i j hij ↦ ?_⟩
    have hcard := h02 ⟨(i, j), hij⟩; rw [card_natChildren_eq] at hcard; dsimp only at hcard
    by_cases h1 : ∃ i' : Fin m, i < i' ∧ G i' j = true <;>
      by_cases h2 : ∃ j' : Fin n, j < j' ∧ G i j' = true <;>
      [exact iff_of_true h1 h2; simp [h1, h2] at hcard;
       simp [h1, h2] at hcard; exact iff_of_false h1 h2]

/-- Every vertex of a complete non-ambiguous tree has either `0` or `2` children. -/
theorem card_natChildren_eq_zero_or_two {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) (v : natVertices G) :
    (natChildren hG.1 v).card = 0 ∨ (natChildren hG.1 v).card = 2 :=
  (isCompleteNonAmbiguousTree_iff_children_zero_or_two G).mp hG |>.choose_spec v

/-- In a complete non-ambiguous tree, every row contains a unique leaf (its rightmost dot). -/
theorem existsUnique_isNatLeaf_row {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) (i : Fin m) : ∃! j : Fin n, isNatLeaf G i j := by
  let rowDots := Finset.univ.filter fun j : Fin n ↦ G i j = true
  have hne : rowDots.Nonempty := let ⟨j, hj⟩ := hG.1.row_nonempty i
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let jMax := rowDots.max' hne
  have hjMem := Finset.mem_filter.mp (rowDots.max'_mem hne)
  have hnoRight : ¬ ∃ j' : Fin n, jMax < j' ∧ G i j' = true := fun ⟨j', hj', hGj'⟩ ↦
    absurd (Finset.le_max' rowDots j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGj'⟩))
      (not_le_of_gt hj')
  refine ⟨jMax, ⟨hjMem.2, fun i' hi' ↦ by_contra fun ht ↦ hnoRight
      ((hG.2 i jMax hjMem.2).mp ⟨i', hi', Bool.eq_true_of_not_eq_false ht⟩),
    fun j' hj' ↦ by_contra fun ht ↦ hnoRight ⟨j', hj', Bool.eq_true_of_not_eq_false ht⟩⟩,
    fun j hjLeaf ↦ ?_⟩
  rcases lt_or_eq_of_le (Finset.le_max' rowDots j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjLeaf.1⟩)) with hlt | heq
  · have hf := hjLeaf.2.2 jMax hlt; rw [hjMem.2] at hf; cases hf
  · exact heq

/-- In a complete non-ambiguous tree, every column contains a unique leaf (its lowest dot). -/
theorem existsUnique_isNatLeaf_col {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) (j : Fin n) : ∃! i : Fin m, isNatLeaf G i j := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_isNatLeaf_row (isCompleteNonAmbiguousTree_transpose hG) j
  exact ⟨i, ⟨hi.1, hi.2.2, hi.2.1⟩, fun i' hi' ↦ huniq i' ⟨hi'.1, hi'.2.2, hi'.2.1⟩⟩

/-- If `(i, j)` is a leaf of `G`, then `j` is the maximum dotted column in row `i`. -/
theorem rowMax_eq_of_isNatLeaf {m n : ℕ} {G : Fin m → Fin n → Bool} {i : Fin m} {j : Fin n}
    (hleaf : isNatLeaf G i j) (h : (Finset.univ.filter fun k : Fin n ↦ G i k = true).Nonempty) :
    (Finset.univ.filter fun k : Fin n ↦ G i k = true).max' h = j := by
  let s := Finset.univ.filter fun k : Fin n ↦ G i k = true
  rcases lt_or_eq_of_le (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf.1⟩))
    with hlt | heq
  · have hf := hleaf.2.2 _ hlt; rw [(Finset.mem_filter.mp (s.max'_mem h)).2] at hf; cases hf
  · exact heq.symm

/-- If `(i, j)` is a leaf of `G`, then `i` is the maximum dotted row in column `j`. -/
theorem colMax_eq_of_isNatLeaf {m n : ℕ} {G : Fin m → Fin n → Bool} {i : Fin m} {j : Fin n}
    (hleaf : isNatLeaf G i j) (h : (Finset.univ.filter fun k : Fin m ↦ G k j = true).Nonempty) :
    (Finset.univ.filter fun k : Fin m ↦ G k j = true).max' h = i :=
  rowMax_eq_of_isNatLeaf (G := fun c r ↦ G r c) ⟨hleaf.1, hleaf.2.2, hleaf.2.1⟩ h

/-- The computable bijection `Fin m ≃ Fin n` sending each row `i` to the column of its unique
leaf (rightmost dot), and each column `j` to the row of its unique leaf (lowest dot). -/
def natLeafEquiv {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) : Fin m ≃ Fin n where
  toFun i := (Finset.univ.filter fun j : Fin n ↦ G i j = true).max'
    (by obtain ⟨j, hj⟩ := hG.1.row_nonempty i; exact ⟨j, by simpa using hj⟩)
  invFun j := (Finset.univ.filter fun i : Fin m ↦ G i j = true).max'
    (by obtain ⟨i, hi⟩ := hG.1.col_nonempty j; exact ⟨i, by simpa using hi⟩)
  left_inv i := by
    dsimp only; obtain ⟨j, hj, _⟩ := existsUnique_isNatLeaf_row hG i
    refine colMax_eq_of_isNatLeaf ?_ _
    rw [rowMax_eq_of_isNatLeaf hj ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩⟩]; exact hj
  right_inv j := by
    dsimp only; obtain ⟨i, hi, _⟩ := existsUnique_isNatLeaf_col hG j
    refine rowMax_eq_of_isNatLeaf ?_ _
    rw [colMax_eq_of_isNatLeaf hi ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩]; exact hi

theorem isNatLeaf_natLeafEquiv_iff {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) (i : Fin m) (j : Fin n) :
    isNatLeaf G i j ↔ natLeafEquiv hG i = j := by
  obtain ⟨j₀, hj₀, huniq⟩ := existsUnique_isNatLeaf_row hG i
  have hval : natLeafEquiv hG i = j₀ := rowMax_eq_of_isNatLeaf hj₀
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.1⟩⟩
  rw [hval]; exact ⟨fun h ↦ (huniq j h).symm, fun h ↦ h ▸ hj₀⟩

/-- Every complete non-ambiguous tree occupies a square grid (`m = n`). -/
theorem eq_of_isCompleteNonAmbiguousTree {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) : m = n := by
  simpa using Fintype.card_congr (natLeafEquiv hG)

/-- A complete non-ambiguous tree on an $m \times n$ grid has exactly `n` leaves. -/
theorem card_natLeaves {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) :
    (Finset.univ.filter fun v : natVertices G ↦ isNatLeaf G v.1.1 v.1.2).card = n := by
  have hleaf : ∀ i : Fin m, isNatLeaf G i (natLeafEquiv hG i) :=
    fun i ↦ (isNatLeaf_natLeafEquiv_iff hG i _).mpr rfl
  have hcard : (Finset.univ.filter fun v : natVertices G ↦ isNatLeaf G v.1.1 v.1.2).card =
      (Finset.univ : Finset (Fin m)).card :=
    Eq.symm (Finset.card_bij (fun i _ ↦ ⟨(i, natLeafEquiv hG i), (hleaf i).1⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf i⟩)
      (fun _ _ _ _ heq ↦ congrArg (fun v : natVertices G ↦ v.1.1) heq)
      (fun ⟨⟨i, j⟩, _⟩ hm ↦ ⟨i, Finset.mem_univ _, Subtype.ext
        (by ext <;> simp [(isNatLeaf_natLeafEquiv_iff hG i j).mp (Finset.mem_filter.mp hm).2])⟩))
  rw [hcard, Finset.card_univ, Fintype.card_fin, eq_of_isCompleteNonAmbiguousTree hG]

/-- A complete non-ambiguous tree on an $m \times n$ grid has `n - 1` internal vertices. -/
theorem card_natInternalVertices {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) :
    (Finset.univ.filter fun v : natVertices G ↦ ¬ isNatLeaf G v.1.1 v.1.2).card = n - 1 := by
  classical
  let leaves := Finset.univ.filter fun v : natVertices G ↦ isNatLeaf G v.1.1 v.1.2
  let internals := Finset.univ.filter fun v : natVertices G ↦ ¬ isNatLeaf G v.1.1 v.1.2
  have hsum := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (natVertices G))
    (fun v ↦ isNatLeaf G v.1.1 v.1.2) (fun v ↦ (natChildren hG.1 v).card)).symm
  have hleavesSum : ∑ v ∈ leaves, (natChildren hG.1 v).card = 0 := Finset.sum_eq_zero fun v hv ↦
    (card_natChildren_eq_zero_iff_isNatLeaf hG.1 v).mpr (Finset.mem_filter.mp hv).2
  have hintSum : ∑ v ∈ internals, (natChildren hG.1 v).card = 2 * internals.card :=
    (Finset.sum_congr rfl fun v hv ↦ (card_natChildren_eq_zero_or_two hG v).resolve_left
      (mt (card_natChildren_eq_zero_iff_isNatLeaf hG.1 v).mp (Finset.mem_filter.mp hv).2)).trans
      (by simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (natVertices G))) (p := fun v ↦ isNatLeaf G v.1.1 v.1.2)
  rw [Finset.card_univ] at hpart
  have hrel : n + internals.card = 2 * internals.card + 1 := by
    linarith [hsum, hleavesSum, hintSum, sum_card_natChildren hG.1,
      show leaves.card + internals.card = Fintype.card (natVertices G) from hpart,
      show leaves.card = n from card_natLeaves hG]
  have hnPos : 0 < n := hG.1.pos_right; change internals.card = n - 1; omega

/-- A complete non-ambiguous tree on an $m \times n$ grid has `2 * n - 1` vertices in total. -/
theorem card_natVertices_eq {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsCompleteNonAmbiguousTree G) : Fintype.card (natVertices G) = 2 * n - 1 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (natVertices G))) (p := fun v ↦ isNatLeaf G v.1.1 v.1.2)
  rw [Finset.card_univ, card_natLeaves hG, card_natInternalVertices hG] at hpart
  have hnPos : 0 < n := hG.1.pos_right; omega

/-! ### Square CNATs, matrix views, leaf matrices, and the determinant identity -/

/-- A complete non-ambiguous tree (CNAT) of size $n$: a complete non-ambiguous tree on an
$n \times n$ Boolean grid. -/
def CNAT (n : ℕ) : Type := { G : Fin n → Fin n → Bool // IsCompleteNonAmbiguousTree G }

/-- Decidable equality on `CNAT n`. -/
instance instDecidableEqCNAT (n : ℕ) : DecidableEq (CNAT n) :=
  inferInstanceAs (DecidableEq { G : Fin n → Fin n → Bool // IsCompleteNonAmbiguousTree G })

/-- Finite enumeration instance for `CNAT n`. -/
instance instFintypeCNAT (n : ℕ) : Fintype (CNAT n) :=
  inferInstanceAs (Fintype { G : Fin n → Fin n → Bool // IsCompleteNonAmbiguousTree G })

/-- The underlying $n \times n$ Boolean grid of a CNAT. -/
def CNAT.grid {n : ℕ} (M : CNAT n) : Fin n → Fin n → Bool := M.1

/-- Every `CNAT` satisfies `IsCompleteNonAmbiguousTree`. -/
theorem CNAT.isCompleteNonAmbiguousTree {n : ℕ} (M : CNAT n) :
    IsCompleteNonAmbiguousTree M.grid := M.2

/-- Every `CNAT` satisfies `IsNonAmbiguousTree`. -/
theorem CNAT.isNonAmbiguousTree {n : ℕ} (M : CNAT n) : IsNonAmbiguousTree M.grid := M.2.1

/-- Any `CNAT n` has positive size `0 < n`. -/
theorem CNAT.pos {n : ℕ} (M : CNAT n) : 0 < n := M.isNonAmbiguousTree.pos_left

/-- Extensionality for `CNAT n`. -/
@[ext] theorem CNAT.ext {n : ℕ} {M₁ M₂ : CNAT n} (h : M₁.grid = M₂.grid) : M₁ = M₂ :=
  Subtype.ext h

/-- There are no CNATs of size `0`. -/
instance instIsEmptyCNATZero : IsEmpty (CNAT 0) := ⟨fun M ↦ absurd M.pos (Nat.lt_irrefl 0)⟩

/-- Integer $\{0, 1\}$-matrix representation of a CNAT (dotted cells `1`, empty cells `0`). -/
def CNAT.toMatrix {n : ℕ} (M : CNAT n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if M.grid i j then 1 else 0

@[simp, grind =] theorem CNAT.toMatrix_apply {n : ℕ} (M : CNAT n) (i j : Fin n) :
    M.toMatrix i j = if M.grid i j then 1 else 0 := rfl

/-- Leaf matrix of a CNAT: `1` at leaf vertices and `0` elsewhere. -/
def CNAT.leafMatrix {n : ℕ} (M : CNAT n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if isNatLeaf M.grid i j then 1 else 0

@[simp, grind =] theorem CNAT.leafMatrix_apply {n : ℕ} (M : CNAT n) (i j : Fin n) :
    M.leafMatrix i j = if isNatLeaf M.grid i j then 1 else 0 := rfl

/-- The permutation of `Fin n` sending each row `i` to the unique column `j` of its leaf. -/
def CNAT.leafPerm {n : ℕ} (M : CNAT n) : Equiv.Perm (Fin n) :=
  natLeafEquiv M.isCompleteNonAmbiguousTree

@[simp, grind =] theorem CNAT.isNatLeaf_leafPerm_iff {n : ℕ} (M : CNAT n) (i j : Fin n) :
    isNatLeaf M.grid i j ↔ M.leafPerm i = j :=
  isNatLeaf_natLeafEquiv_iff M.isCompleteNonAmbiguousTree i j

theorem CNAT.leafPerm_symm_apply_iff {n : ℕ} (M : CNAT n) (i j : Fin n) :
    M.leafPerm.symm j = i ↔ isNatLeaf M.grid i j := by
  rw [Equiv.symm_apply_eq, eq_comm, M.isNatLeaf_leafPerm_iff]

/-- The leaf matrix of `M` equals the permutation matrix of `M.leafPerm`. -/
theorem CNAT.leafMatrix_eq_permMatrix {n : ℕ} (M : CNAT n) :
    M.leafMatrix = M.leafPerm.permMatrix ℤ := by
  ext i j; rw [CNAT.leafMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]; simp [M.isNatLeaf_leafPerm_iff, Option.mem_def, eq_comm]

/-- The determinant of the leaf matrix equals the sign of `M.leafPerm`. -/
theorem CNAT.det_leafMatrix {n : ℕ} (M : CNAT n) :
    M.leafMatrix.det = (Equiv.Perm.sign M.leafPerm : ℤ) := by
  rw [CNAT.leafMatrix_eq_permMatrix, Matrix.det_permutation]; simp

/-- Every leaf matrix has determinant `1` or `-1`. -/
theorem CNAT.det_leafMatrix_eq_one_or_neg_one {n : ℕ} (M : CNAT n) :
    M.leafMatrix.det = 1 ∨ M.leafMatrix.det = -1 := by
  rw [CNAT.det_leafMatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign M.leafPerm) with h | h <;> simp [h]

/-- The Chen–Ohlig leaf-matrix determinant theorem: the determinant of any CNAT equals the
determinant of its leaf matrix. -/
theorem CNAT.det_toMatrix_eq_det_leafMatrix {n : ℕ} (M : CNAT n) :
    M.toMatrix.det = M.leafMatrix.det := by
  let U : Matrix (Fin n) (Fin n) ℤ := M.toMatrix * M.leafMatrixᵀ
  have hleaf : ∀ k : Fin n, isNatLeaf M.grid k (M.leafPerm k) :=
    fun k ↦ (M.isNatLeaf_leafPerm_iff k _).mpr rfl
  have hU_entry : ∀ i k : Fin n, U i k = M.toMatrix i (M.leafPerm k) := fun i k ↦ by
    dsimp only [U]; rw [CNAT.leafMatrix_eq_permMatrix, Matrix.transpose_permMatrix,
      Equiv.Perm.inv_def, PEquiv.mul_toMatrix_toPEquiv]; simp
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i k hki ↦ by
      rw [hU_entry, CNAT.toMatrix_apply, (hleaf k).2.1 i hki]; simp]
    exact Finset.prod_eq_one fun k _ ↦ by rw [hU_entry, CNAT.toMatrix_apply, (hleaf k).1]; simp
  have hprod : M.toMatrix.det * M.leafMatrix.det = 1 :=
    (Matrix.det_transpose M.leafMatrix ▸ (Matrix.det_mul M.toMatrix M.leafMatrixᵀ).symm).trans
      hU_det
  rcases M.det_leafMatrix_eq_one_or_neg_one with h | h <;> · simp only [h] at hprod ⊢; omega

/-- Every CNAT has determinant `1` or `-1`. -/
theorem CNAT.det_toMatrix_eq_one_or_neg_one {n : ℕ} (M : CNAT n) :
    M.toMatrix.det = 1 ∨ M.toMatrix.det = -1 :=
  M.det_toMatrix_eq_det_leafMatrix ▸ M.det_leafMatrix_eq_one_or_neg_one

/-! ### Section 2 Figure 1 and benchmark $4 \times 4$ CNAT witness -/

/-- The $4 \times 4$ CNAT depicted in Section 2 Figure 1 (`output-figure0.pdf`), with internal
vertices `(0, 0), (0, 1), (1, 0)` and leaves `(0, 3), (1, 2), (2, 0), (3, 1)`. -/
def cnatFigureOne : CNAT 4 :=
  ⟨fun i j ↦ match i.val, j.val with
    | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 0 | 3, 1 => true | _, _ => false, by decide⟩

/-- The Section 2 Figure 1 CNAT has `7` vertices. -/
theorem cnatFigureOne_card_vertices : Fintype.card (natVertices cnatFigureOne.grid) = 7 :=
  card_natVertices_eq cnatFigureOne.isCompleteNonAmbiguousTree

/-- The Section 2 Figure 1 CNAT has `4` leaves. -/
theorem cnatFigureOne_card_leaves :
    (Finset.univ.filter fun v : natVertices cnatFigureOne.grid ↦
      isNatLeaf cnatFigureOne.grid v.1.1 v.1.2).card = 4 :=
  card_natLeaves cnatFigureOne.isCompleteNonAmbiguousTree

/-- Exact leaf positions of `cnatFigureOne`: `(0, 3), (1, 2), (2, 0), (3, 1)`. -/
theorem cnatFigureOne_isNatLeaf_iff (i j : Fin 4) :
    isNatLeaf cnatFigureOne.grid i j ↔
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> decide

/-- The leaf permutation of `cnatFigureOne` is the $4$-cycle `(0 3 1 2)`. -/
theorem cnatFigureOne_leafPerm :
    cnatFigureOne.leafPerm =
      Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 := by
  ext i; rw [← Fin.ext_iff, ← cnatFigureOne.isNatLeaf_leafPerm_iff]; fin_cases i <;> decide

/-- The determinant of `cnatFigureOne` is `-1`. -/
theorem cnatFigureOne_det : cnatFigureOne.toMatrix.det = -1 := by
  rw [cnatFigureOne.det_toMatrix_eq_det_leafMatrix, cnatFigureOne.det_leafMatrix,
    cnatFigureOne_leafPerm, map_mul, map_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; rfl

/-- Concrete $4 \times 4$ CNAT benchmark witness with `7` vertices, `4` leaves at
`(0, 3), (1, 1), (2, 2), (3, 0)`, and determinant `-1`. -/
def cnatExampleFour : CNAT 4 :=
  ⟨fun i j ↦ match i.val, j.val with
    | 0, 0 | 0, 1 | 0, 3 | 1, 1 | 2, 0 | 2, 2 | 3, 0 => true | _, _ => false, by decide⟩

/-- The benchmark $4 \times 4$ CNAT has `7` vertices. -/
theorem cnatExampleFour_card_vertices : Fintype.card (natVertices cnatExampleFour.grid) = 7 :=
  card_natVertices_eq cnatExampleFour.isCompleteNonAmbiguousTree

/-- The benchmark $4 \times 4$ CNAT has `4` leaves. -/
theorem cnatExampleFour_card_leaves :
    (Finset.univ.filter fun v : natVertices cnatExampleFour.grid ↦
      isNatLeaf cnatExampleFour.grid v.1.1 v.1.2).card = 4 :=
  card_natLeaves cnatExampleFour.isCompleteNonAmbiguousTree

/-- The leaf permutation of `cnatExampleFour` is the transposition `(0 3)`. -/
theorem cnatExampleFour_leafPerm : cnatExampleFour.leafPerm = Equiv.swap (0 : Fin 4) 3 := by
  ext i; rw [← Fin.ext_iff, ← cnatExampleFour.isNatLeaf_leafPerm_iff]; fin_cases i <;> decide

/-- The determinant of `cnatExampleFour` is `-1`. -/
theorem cnatExampleFour_det : cnatExampleFour.toMatrix.det = -1 := by
  rw [cnatExampleFour.det_toMatrix_eq_det_leafMatrix, cnatExampleFour.det_leafMatrix,
    cnatExampleFour_leafPerm, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3)]; rfl

/-! ### Determinant counting sequences $A_n, B_n, T_n, D_n$ and small-$n$ values -/

/-- Number $A_n$ of size-$n$ CNATs with determinant `1`. -/
def cnatDetPosCount (n : ℕ) : ℕ := (Finset.univ.filter fun M : CNAT n ↦ M.toMatrix.det = 1).card

/-- Number $B_n$ of size-$n$ CNATs with determinant `-1`. -/
def cnatDetNegCount (n : ℕ) : ℕ := (Finset.univ.filter fun M : CNAT n ↦ M.toMatrix.det = -1).card

/-- Total number $T_n$ of size-$n$ CNATs. -/
def cnatTotalCount (n : ℕ) : ℕ := Fintype.card (CNAT n)

/-- Determinant defect $D_n = A_n - B_n$ of size-$n$ CNATs. -/
def cnatDefect (n : ℕ) : ℤ := (cnatDetPosCount n : ℤ) - (cnatDetNegCount n : ℤ)

theorem cnatDetPosCount_def (n : ℕ) :
    cnatDetPosCount n = (Finset.univ.filter fun M : CNAT n ↦ M.toMatrix.det = 1).card := rfl

theorem cnatDetNegCount_def (n : ℕ) :
    cnatDetNegCount n = (Finset.univ.filter fun M : CNAT n ↦ M.toMatrix.det = -1).card := rfl

theorem cnatTotalCount_def (n : ℕ) : cnatTotalCount n = Fintype.card (CNAT n) := rfl

theorem cnatDefect_def (n : ℕ) : cnatDefect n = (cnatDetPosCount n : ℤ) - (cnatDetNegCount n : ℤ) :=
  rfl

@[simp, grind =] theorem cnatDetPosCount_zero : cnatDetPosCount 0 = 0 := by simp [cnatDetPosCount]
@[simp, grind =] theorem cnatDetNegCount_zero : cnatDetNegCount 0 = 0 := by simp [cnatDetNegCount]
@[simp, grind =] theorem cnatTotalCount_zero : cnatTotalCount 0 = 0 := by simp [cnatTotalCount]
@[simp, grind =] theorem cnatDefect_zero : cnatDefect 0 = 0 := by simp [cnatDefect]

/-- Since every CNAT has determinant `1` or `-1`, $A_n + B_n = T_n$. -/
theorem cnatDetPosCount_add_cnatDetNegCount (n : ℕ) :
    cnatDetPosCount n + cnatDetNegCount n = cnatTotalCount n := by
  rw [cnatDetPosCount, cnatDetNegCount, cnatTotalCount]
  have hcongr : (Finset.univ.filter fun M : CNAT n ↦ M.toMatrix.det = -1) =
      (Finset.univ.filter fun M : CNAT n ↦ ¬ M.toMatrix.det = 1) := Finset.filter_congr fun M _ ↦
    by rcases M.det_toMatrix_eq_one_or_neg_one with h | h <;> simp [h]
  rw [hcongr, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Simultaneous-equation identity $2 A_n = T_n + D_n$. -/
theorem two_mul_cnatDetPosCount (n : ℕ) :
    2 * (cnatDetPosCount n : ℤ) = (cnatTotalCount n : ℤ) + cnatDefect n := by
  have := cnatDetPosCount_add_cnatDetNegCount n; rw [cnatDefect]; omega

/-- Simultaneous-equation identity $2 B_n = T_n - D_n$. -/
theorem two_mul_cnatDetNegCount (n : ℕ) :
    2 * (cnatDetNegCount n : ℤ) = (cnatTotalCount n : ℤ) - cnatDefect n := by
  have := cnatDetPosCount_add_cnatDetNegCount n; rw [cnatDefect]; omega

/-- There is a unique CNAT of size `1`. -/
instance instUniqueCNATOne : Unique (CNAT 1) where
  default := ⟨fun _ _ ↦ true, by decide⟩
  uniq M := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact M.isNonAmbiguousTree.root_mem

@[simp, grind =] theorem cnatTotalCount_one : cnatTotalCount 1 = 1 := by
  rw [cnatTotalCount, Fintype.card_unique]

@[simp, grind =] theorem cnatDetPosCount_one : cnatDetPosCount 1 = 1 := by
  have h00 : (default : CNAT 1).grid 0 0 = true := (default : CNAT 1).isNonAmbiguousTree.root_mem
  rw [cnatDetPosCount, Finset.univ_unique, Finset.filter_singleton]; simp [h00]

@[simp, grind =] theorem cnatDetNegCount_one : cnatDetNegCount 1 = 0 := by
  have := cnatDetPosCount_add_cnatDetNegCount 1
  rw [cnatDetPosCount_one, cnatTotalCount_one] at this; omega

@[simp, grind =] theorem cnatDefect_one : cnatDefect 1 = 1 := by
  rw [cnatDefect, cnatDetPosCount_one, cnatDetNegCount_one]; rfl

/-- There is a unique CNAT of size `2`. -/
instance instUniqueCNATTwo : Unique (CNAT 2) where
  default := ⟨fun i j : Fin 2 ↦ decide (i.val + j.val ≤ 1), by decide⟩
  uniq M := by
    have h00 : M.grid 0 0 = true := M.isNonAmbiguousTree.root_mem
    have hcomp00 := M.isCompleteNonAmbiguousTree.2 0 0 h00
    have hcol01 : M.grid 1 0 = true ↔ M.grid 0 1 = true := by
      refine ⟨fun h10 ↦ ?_, fun h01 ↦ ?_⟩
      · obtain ⟨j', hj', h⟩ := hcomp00.mp ⟨1, by decide, h10⟩; fin_cases j' <;> simp_all
      · obtain ⟨i', hi', h⟩ := hcomp00.mpr ⟨1, by decide, h01⟩; fin_cases i' <;> simp_all
    have h10 : M.grid 1 0 = true := by_contra fun h10f ↦ by
      have h01f : M.grid 0 1 ≠ true := mt hcol01.mpr h10f
      obtain ⟨j, hj⟩ := M.isNonAmbiguousTree.row_nonempty 1
      fin_cases j
      · exact h10f hj
      · rcases M.isNonAmbiguousTree.exists_precursor hj (by decide) with
          ⟨i', hi', hG⟩ | ⟨j', hj', hG⟩ <;> [fin_cases i'; fin_cases j'] <;> simp_all
    have h01 : M.grid 0 1 = true := hcol01.mp h10
    have h11 : M.grid 1 1 = false := by_contra fun h11t ↦
      M.isNonAmbiguousTree.not_both_precursors (Bool.eq_true_of_not_eq_false h11t)
        ⟨⟨0, by decide, h01⟩, ⟨0, by decide, h10⟩⟩
    apply CNAT.ext; ext i j; change M.grid i j = decide (i.val + j.val ≤ 1)
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

@[simp, grind =] theorem cnatTotalCount_two : cnatTotalCount 2 = 1 := by
  rw [cnatTotalCount, Fintype.card_unique]

@[simp, grind =] theorem cnatDetNegCount_two : cnatDetNegCount 2 = 1 := by
  have hperm : (default : CNAT 2).leafPerm = Equiv.swap (0 : Fin 2) 1 := by
    ext i; rw [← Fin.ext_iff, ← (default : CNAT 2).isNatLeaf_leafPerm_iff]; fin_cases i <;> decide
  have hdet : (default : CNAT 2).toMatrix.det = -1 := by
    rw [(default : CNAT 2).det_toMatrix_eq_det_leafMatrix, (default : CNAT 2).det_leafMatrix,
      hperm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]; rfl
  rw [cnatDetNegCount, Finset.univ_unique, Finset.filter_singleton]; simp [hdet]

@[simp, grind =] theorem cnatDetPosCount_two : cnatDetPosCount 2 = 0 := by
  have := cnatDetPosCount_add_cnatDetNegCount 2
  rw [cnatDetNegCount_two, cnatTotalCount_two] at this; omega

@[simp, grind =] theorem cnatDefect_two : cnatDefect 2 = -1 := by
  rw [cnatDefect, cnatDetPosCount_two, cnatDetNegCount_two]; rfl

end Papers.arxiv_2404_04058

end
