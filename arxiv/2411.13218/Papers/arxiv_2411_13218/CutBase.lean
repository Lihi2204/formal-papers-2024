module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13218.ExplicitHelpers
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Leaf-Count Bounds and Shared 1D Cut-Point Base CADs

This module provides reusable leaf-counting lemmas for `CADTree`, the 1D cut-point base CADs
`cutM11CAD` (cut at `{-1, 1}`) and `cutM101CAD` (cut at `{-1, 0, 1}`), and small depth-1 tree
motifs shared across the unit-disk examples (`DiskExample`, `DiskHasse`) and the closed bounded
example (`ClosedBounded`) of *On Minimal and Minimum Cylindrical Algebraic Decompositions*
(`arXiv:2411.13218`).

## Main definitions

* `Papers.arxiv_2411_13218.CADTree.leafCount`: recursive leaf count of a `CADTree`.
* `Papers.arxiv_2411_13218.cutM11CAD`, `cutM101CAD`: 1D CADs cut at `{-1, 1}` and `{-1, 0, 1}`.
* `Papers.arxiv_2411_13218.fTree`, `ftfTree`, `ft3fTree`, `ft3ffTree`: depth-1 tree motifs.

## Main results

* `Papers.arxiv_2411_13218.AdaptedCAD.ncard_cells_eq_leafCount`, `CADRedRule.ncard_cells_le`:
  cell-count identities and bounds via `CADTree.leafCount`.
* `Papers.arxiv_2411_13218.mem_cutM11CAD_cells`, `mem_cutM101CAD_cells`: cell characterizations.
* `Papers.arxiv_2411_13218.not_isTreeRedRule_fTree`, `not_isTreeRedRule_ftfTree`,
  `not_isTreeRedRule_ft3fTree`, `isTreeRedRule_ft3ffTree_iff`: reduction-rule classifications for
  the depth-1 tree motifs.
* `Papers.arxiv_2411_13218.snoc1_zero`, `snoc1_one`: coordinate projection identities for
  `Fin.snoc` on `Fin 2 → ℝ` shared across the 2D and 3D examples.
-/

open Set Function

public section

namespace Papers.arxiv_2411_13218

/-! ### `CADTree.leafCount` and cardinality helpers -/

/-- Recursive number of leaves in a CAD tree. -/
def CADTree.leafCount : {n : ℕ} → CADTree n → ℕ
  | 0, .leaf _ => 1
  | _ + 1, .node u ch => ∑ j : Fin (2 * u + 1), (ch j).leafCount

/-- `leafCount` of a leaf is `1`. -/
@[simp]
theorem CADTree.leafCount_leaf (b : Bool) : (CADTree.leaf b).leafCount = 1 := by rfl

/-- `leafCount` of a node is the sum of child leaf counts. -/
@[simp]
theorem CADTree.leafCount_node {n u : ℕ} (ch : Fin (2 * u + 1) → CADTree n) :
    (CADTree.node u ch).leafCount = ∑ j : Fin (2 * u + 1), (ch j).leafCount := by rfl

/-- Every CAD tree has finitely many leaves. -/
theorem CADTree.leaves_finite {n : ℕ} (T : CADTree n) : T.leaves.Finite := by
  induction T with
  | leaf b =>
    have heq : (CADTree.leaf b).leaves = {[]} := by
      ext I
      rw [CADTree.mem_leaves_iff, mem_singleton_iff]
      cases I with
      | nil => simp [CADTree.memNodes_iff, CADTree.subtree?_nil]
      | cons _ _ => simp
    rw [heq]
    exact finite_singleton []
  | node u ch ih =>
    have heq : (CADTree.node u ch).leaves =
        ⋃ j : Fin (2 * u + 1), ((j.val + 1) :: ·) '' (ch j).leaves := by
      ext I
      simp only [CADTree.mem_leaves_iff, mem_iUnion, mem_image]
      cases I with
      | nil => simp
      | cons i r =>
        simp only [CADTree.memNodes_iff, CADTree.subtree?_node_cons, List.length_cons,
          Nat.succ.injEq]
        constructor
        · rintro ⟨hmem, hlen⟩
          split_ifs at hmem with hi
          · refine ⟨⟨i - 1, by omega⟩, r, ⟨hmem, hlen⟩, ?_⟩
            simp only [List.cons.injEq, and_true]; omega
          · simp at hmem
        · rintro ⟨j, r', ⟨hmem', hlen'⟩, heqI⟩
          rcases List.cons.inj heqI with ⟨rfl, rfl⟩
          have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ 2 * u + 1 := by omega
          simp only [hj, and_self, ↓reduceDIte]
          have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * u + 1)) = j := Fin.ext (by simp)
          rw [hfin]
          exact ⟨hmem', hlen'⟩
    rw [heq]
    exact finite_iUnion fun j ↦ (ih j).image _

/-- The cardinality of `T.leaves` equals `T.leafCount`. -/
theorem CADTree.ncard_leaves_eq_leafCount {n : ℕ} (T : CADTree n) :
    T.leaves.ncard = T.leafCount := by
  induction T with
  | leaf b =>
    have heq : (CADTree.leaf b).leaves = {[]} := by
      ext I
      rw [CADTree.mem_leaves_iff, mem_singleton_iff]
      cases I with
      | nil => simp [CADTree.memNodes_iff, CADTree.subtree?_nil]
      | cons _ _ => simp
    rw [heq, ncard_singleton, CADTree.leafCount_leaf]
  | node u ch ih =>
    have heq : (CADTree.node u ch).leaves =
        ⋃ j : Fin (2 * u + 1), ((j.val + 1) :: ·) '' (ch j).leaves := by
      ext I
      simp only [CADTree.mem_leaves_iff, mem_iUnion, mem_image]
      cases I with
      | nil => simp
      | cons i r =>
        simp only [CADTree.memNodes_iff, CADTree.subtree?_node_cons, List.length_cons,
          Nat.succ.injEq]
        constructor
        · rintro ⟨hmem, hlen⟩
          split_ifs at hmem with hi
          · refine ⟨⟨i - 1, by omega⟩, r, ⟨hmem, hlen⟩, ?_⟩
            simp only [List.cons.injEq, and_true]; omega
          · simp at hmem
        · rintro ⟨j, r', ⟨hmem', hlen'⟩, heqI⟩
          rcases List.cons.inj heqI with ⟨rfl, rfl⟩
          have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ 2 * u + 1 := by omega
          simp only [hj, and_self, ↓reduceDIte]
          have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * u + 1)) = j := Fin.ext (by simp)
          rw [hfin]
          exact ⟨hmem', hlen'⟩
    rw [heq, CADTree.leafCount_node]
    have hdisj : ∀ j₁ j₂ : Fin (2 * u + 1), j₁ ≠ j₂ →
        Disjoint (((j₁.val + 1) :: ·) '' (ch j₁).leaves)
          (((j₂.val + 1) :: ·) '' (ch j₂).leaves) := by
      intro j₁ j₂ hne
      rw [disjoint_left]
      rintro _ ⟨r₁, -, rfl⟩ ⟨r₂, -, hEq⟩
      exact hne (Fin.ext (by have := (List.cons.inj hEq).1; omega))
    have hfin : ∀ j : Fin (2 * u + 1), (((j.val + 1) :: ·) '' (ch j).leaves).Finite :=
      fun j ↦ (ch j).leaves_finite.image _
    have hsum_finset : ∀ s : Finset (Fin (2 * u + 1)),
        (⋃ j ∈ s, ((j.val + 1) :: ·) '' (ch j).leaves).ncard =
          ∑ j ∈ s, (((j.val + 1) :: ·) '' (ch j).leaves).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ihs =>
        have hunion : (⋃ j ∈ insert a s, ((j.val + 1) :: ·) '' (ch j).leaves) =
            (((a.val + 1) :: ·) '' (ch a).leaves) ∪
              (⋃ j ∈ s, ((j.val + 1) :: ·) '' (ch j).leaves) := by
          ext x; simp
        have hfin_s : (⋃ j ∈ s, ((j.val + 1) :: ·) '' (ch j).leaves).Finite :=
          s.finite_toSet.biUnion fun j _ ↦ hfin j
        have hdj : Disjoint (((a.val + 1) :: ·) '' (ch a).leaves)
            (⋃ j ∈ s, ((j.val + 1) :: ·) '' (ch j).leaves) := by
          rw [Set.disjoint_iUnion_right]
          intro j
          rw [Set.disjoint_iUnion_right]
          intro hj
          exact hdisj a j (fun hEq ↦ has (hEq ▸ hj))
        rw [hunion, Finset.sum_insert has, Set.ncard_union_eq hdj (hfin a) hfin_s, ihs]
    have hsum : (⋃ j : Fin (2 * u + 1), ((j.val + 1) :: ·) '' (ch j).leaves).ncard =
        ∑ j : Fin (2 * u + 1), (((j.val + 1) :: ·) '' (ch j).leaves).ncard := by
      simpa using hsum_finset Finset.univ
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih j]

/-- The number of cells of an adapted CAD equals the leaf count of its CAD tree. -/
theorem AdaptedCAD.ncard_cells_eq_leafCount {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    𝒞.toCAD.cells.ncard = 𝒞.tree.leafCount := by
  rw [← 𝒞.tree.ncard_leaves_eq_leafCount]
  symm
  refine Set.ncard_congr
    (fun I hI ↦ (𝒞.toCAD.cellAt I).get ((𝒞.mem_tree_leaves_iff I).1 hI))
    (fun I hI ↦ 𝒞.toCAD.cellAt_mem (Option.some_get _).symm)
    (fun I₁ I₂ hI₁ hI₂ hEq ↦ ?_)
    (fun E hE ↦ ?_)
  · exact 𝒞.toCAD.cellAt_inj (Option.some_get _).symm (hEq.symm ▸ (Option.some_get _).symm)
  · obtain ⟨I, hI, -⟩ := 𝒞.toCAD.existsUnique_cellAt hE
    refine ⟨I, (𝒞.mem_tree_leaves_iff I).2 (by simp [hI]), ?_⟩
    exact Option.some.inj ((Option.some_get _).trans hI)

/-- Applying a CAD reduction rule `Φ_A` produces a CAD with at most `(𝒞.tree.reduce A).leafCount`
cells. -/
theorem CADRedRule.ncard_cells_le {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒟 : AdaptedCAD S}
    {A : List ℕ} (h : CADRedRule 𝒞 A 𝒟) :
    𝒟.toCAD.cells.ncard ≤ (𝒞.tree.reduce A).leafCount := by
  rw [← (𝒞.tree.reduce A).ncard_leaves_eq_leafCount]
  obtain ⟨_, hcells⟩ := cadRedRule_iff.1 h
  have himg : 𝒟.toCAD.cells =
      (fun I' ↦ ⋃₀ {E | ∃ I ∈ 𝒞.tree.leaves, psiMap A I = I' ∧ 𝒞.toCAD.cellAt I = some E}) ''
        (𝒞.tree.reduce A).leaves := by
    ext E'
    rw [hcells, mem_mergedCellsOfRule, mem_image]
    exact ⟨fun ⟨I', hI', hEq⟩ ↦ ⟨I', hI', hEq.symm⟩, fun ⟨I', hI', hEq⟩ ↦ ⟨I', hI', hEq.symm⟩⟩
  rw [himg]
  exact Set.ncard_image_le (𝒞.tree.reduce A).leaves_finite

/-! ### Shared 1D cut-point base CADs `cutM11CAD` (`{-1, 1}`) and `cutM101CAD` (`{-1, 0, 1}`) -/

/-- `0`-th coordinate of `Fin.snoc q y` for `q : Fin 1 → ℝ`. -/
theorem snoc1_zero (q : Fin 1 → ℝ) (y : ℝ) : (Fin.snoc q y : Fin 2 → ℝ) 0 = q 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) y q 0

/-- `1`-st coordinate of `Fin.snoc q y` for `q : Fin 1 → ℝ`. -/
theorem snoc1_one (q : Fin 1 → ℝ) (y : ℝ) : (Fin.snoc q y : Fin 2 → ℝ) 1 = y :=
  Fin.snoc_last (α := fun _ ↦ ℝ) y q

/-- `(-∞, -1)` in `ℝ¹`. -/
def xLtM1 : Set (Fin 1 → ℝ) := {q | q 0 < -1}

/-- Membership in `xLtM1`. -/
@[simp] theorem mem_xLtM1 {q : Fin 1 → ℝ} : q ∈ xLtM1 ↔ q 0 < -1 := Iff.rfl

/-- `{-1}` in `ℝ¹`. -/
def xEqM1 : Set (Fin 1 → ℝ) := {q | q 0 = -1}

/-- Membership in `xEqM1`. -/
@[simp] theorem mem_xEqM1 {q : Fin 1 → ℝ} : q ∈ xEqM1 ↔ q 0 = -1 := Iff.rfl

/-- `(-1, 1)` in `ℝ¹`. -/
def xOpenM11 : Set (Fin 1 → ℝ) := {q | -1 < q 0 ∧ q 0 < 1}

/-- Membership in `xOpenM11`. -/
@[simp] theorem mem_xOpenM11 {q : Fin 1 → ℝ} : q ∈ xOpenM11 ↔ -1 < q 0 ∧ q 0 < 1 := Iff.rfl

/-- `(-1, 0)` in `ℝ¹`. -/
def xOpenM10 : Set (Fin 1 → ℝ) := {q | -1 < q 0 ∧ q 0 < 0}

/-- Membership in `xOpenM10`. -/
@[simp] theorem mem_xOpenM10 {q : Fin 1 → ℝ} : q ∈ xOpenM10 ↔ -1 < q 0 ∧ q 0 < 0 := Iff.rfl

/-- `{0}` in `ℝ¹`. -/
def xEq0 : Set (Fin 1 → ℝ) := {q | q 0 = 0}

/-- Membership in `xEq0`. -/
@[simp] theorem mem_xEq0 {q : Fin 1 → ℝ} : q ∈ xEq0 ↔ q 0 = 0 := Iff.rfl

/-- `(0, 1)` in `ℝ¹`. -/
def xOpen01 : Set (Fin 1 → ℝ) := {q | 0 < q 0 ∧ q 0 < 1}

/-- Membership in `xOpen01`. -/
@[simp] theorem mem_xOpen01 {q : Fin 1 → ℝ} : q ∈ xOpen01 ↔ 0 < q 0 ∧ q 0 < 1 := Iff.rfl

/-- `{1}` in `ℝ¹`. -/
def xEq1 : Set (Fin 1 → ℝ) := {q | q 0 = 1}

/-- Membership in `xEq1`. -/
@[simp] theorem mem_xEq1 {q : Fin 1 → ℝ} : q ∈ xEq1 ↔ q 0 = 1 := Iff.rfl

/-- `(1, +∞)` in `ℝ¹`. -/
def xGt1 : Set (Fin 1 → ℝ) := {q | 1 < q 0}

/-- Membership in `xGt1`. -/
@[simp] theorem mem_xGt1 {q : Fin 1 → ℝ} : q ∈ xGt1 ↔ 1 < q 0 := Iff.rfl

/-- Strict monotonicity of `![-1, 1] : Fin 2 → ℝ`. -/
theorem strictMono_m11 : StrictMono (![-1, 1] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- 1D CAD of `ℝ¹` cut at `{-1, 1}` (5 cells). -/
noncomputable def cutM11CAD : CAD 1 :=
  CAD.ofLevel1 (![-1, 1] : Fin 2 → ℝ) strictMono_m11

/-- Explicit cells of the 5-cell stack defining `cutM11CAD`. -/
theorem cutM11CAD_stackCells :
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 2) _ ↦ (![-1, 1] : Fin 2 → ℝ) i) 0 =
      xLtM1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 2) _ ↦ (![-1, 1] : Fin 2 → ℝ) i) 1 =
      xEqM1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 2) _ ↦ (![-1, 1] : Fin 2 → ℝ) i) 2 =
      xOpenM11 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 2) _ ↦ (![-1, 1] : Fin 2 → ℝ) i) 3 =
      xEq1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 2) _ ↦ (![-1, 1] : Fin 2 → ℝ) i) 4 =
      xGt1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [snocStackCell_of_even _ _ 0 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ by simpa using h.2 0 (by decide), fun h ↦ ?_⟩
    have hq : q 0 < -1 := mem_xLtM1.1 h
    exact ⟨fun i hi ↦ by exfalso; fin_cases i <;> simp at hi,
      fun i _ ↦ by fin_cases i <;> simp <;> linarith⟩
  · rw [snocStackCell_of_odd _ _ 1 (by decide)]
    ext q; simp [mem_snocSection, eq_comm]
  · rw [snocStackCell_of_even _ _ 2 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ ⟨by simpa using h.1 0 (by decide), by simpa using h.2 1 (by decide)⟩,
      fun h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := mem_xOpenM11.1 h
    exact ⟨fun i hi ↦ by fin_cases i <;> simp_all,
      fun i hi ↦ by fin_cases i <;> simp_all⟩
  · rw [snocStackCell_of_odd _ _ 3 (by decide)]
    ext q; simp [mem_snocSection, eq_comm]
  · rw [snocStackCell_of_even _ _ 4 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ by simpa using h.1 1 (by decide), fun h ↦ ?_⟩
    have hq : 1 < q 0 := mem_xGt1.1 h
    exact ⟨fun i _ ↦ by fin_cases i <;> simp <;> linarith,
      fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩

/-- Cell characterization of `cutM11CAD`. -/
theorem mem_cutM11CAD_cells {C : Set (Fin 1 → ℝ)} :
    C ∈ cutM11CAD.cells ↔ C = xLtM1 ∨ C = xEqM1 ∨ C = xOpenM11 ∨ C = xEq1 ∨ C = xGt1 := by
  rw [cutM11CAD, CAD.ofLevel1_cells, mem_range]
  obtain ⟨h0, h1, h2, h3, h4⟩ := cutM11CAD_stackCells
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩

/-- `cutM11CAD` expressed as `CAD.ofStacks` over `CAD.trivial 0`. -/
theorem cutM11CAD_eq_ofStacks :
    cutM11CAD = CAD.ofStacks (CAD.trivial 0) (fun _ ↦ 2)
      (fun _ i _ ↦ (![-1, 1] : Fin 2 → ℝ) i)
      (fun _ hC ↦ isSnocSemialgebraicStack_const ((CAD.trivial 0).isCAD.isSemialgebraic hC)
        (![-1, 1] : Fin 2 → ℝ) strictMono_m11) :=
  CAD.ofLevel1_eq_ofStacks (![-1, 1] : Fin 2 → ℝ) strictMono_m11

/-- Strict monotonicity of `![-1, 0, 1] : Fin 3 → ℝ`. -/
theorem strictMono_m101 : StrictMono (![-1, 0, 1] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- 1D CAD of `ℝ¹` cut at `{-1, 0, 1}` (7 cells). -/
noncomputable def cutM101CAD : CAD 1 :=
  CAD.ofLevel1 (![-1, 0, 1] : Fin 3 → ℝ) strictMono_m101

/-- Explicit cells of the 7-cell stack defining `cutM101CAD`. -/
theorem cutM101CAD_stackCells :
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 0 =
      xLtM1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 1 =
      xEqM1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 2 =
      xOpenM10 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 3 =
      xEq0 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 4 =
      xOpen01 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 5 =
      xEq1 ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (i : Fin 3) _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i) 6 =
      xGt1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [snocStackCell_of_even _ _ 0 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ by simpa using h.2 0 (by decide), fun h ↦ ?_⟩
    have hq : q 0 < -1 := mem_xLtM1.1 h
    exact ⟨fun i hi ↦ by exfalso; fin_cases i <;> simp at hi,
      fun i _ ↦ by fin_cases i <;> simp <;> linarith⟩
  · rw [snocStackCell_of_odd _ _ 1 (by decide)]
    ext q; simp [mem_snocSection, eq_comm]
  · rw [snocStackCell_of_even _ _ 2 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ ⟨by simpa using h.1 0 (by decide), by simpa using h.2 1 (by decide)⟩,
      fun h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := mem_xOpenM10.1 h
    exact ⟨fun i hi ↦ by fin_cases i <;> simp_all,
      fun i hi ↦ by fin_cases i <;> simp_all; linarith⟩
  · rw [snocStackCell_of_odd _ _ 3 (by decide)]
    ext q; simp [mem_snocSection, eq_comm]
  · rw [snocStackCell_of_even _ _ 4 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ ⟨by simpa using h.1 1 (by decide), by simpa using h.2 2 (by decide)⟩,
      fun h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := mem_xOpen01.1 h
    exact ⟨fun i hi ↦ by fin_cases i <;> simp_all; linarith,
      fun i hi ↦ by fin_cases i <;> simp_all⟩
  · rw [snocStackCell_of_odd _ _ 5 (by decide)]
    ext q; simp [mem_snocSection, eq_comm]
  · rw [snocStackCell_of_even _ _ 6 (by decide)]
    ext q; simp only [mem_snocSector, mem_univ, exists_true_left]
    refine ⟨fun h ↦ by simpa using h.1 2 (by decide), fun h ↦ ?_⟩
    have hq : 1 < q 0 := mem_xGt1.1 h
    exact ⟨fun i _ ↦ by fin_cases i <;> simp <;> linarith,
      fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩

/-- Cell characterization of `cutM101CAD`. -/
theorem mem_cutM101CAD_cells {C : Set (Fin 1 → ℝ)} :
    C ∈ cutM101CAD.cells ↔
      C = xLtM1 ∨ C = xEqM1 ∨ C = xOpenM10 ∨ C = xEq0 ∨ C = xOpen01 ∨ C = xEq1 ∨ C = xGt1 := by
  rw [cutM101CAD, CAD.ofLevel1_cells, mem_range]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cutM101CAD_stackCells
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩

/-- `cutM101CAD` expressed as `CAD.ofStacks` over `CAD.trivial 0`. -/
theorem cutM101CAD_eq_ofStacks :
    cutM101CAD = CAD.ofStacks (CAD.trivial 0) (fun _ ↦ 3)
      (fun _ i _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i)
      (fun _ hC ↦ isSnocSemialgebraicStack_const ((CAD.trivial 0).isCAD.isSemialgebraic hC)
        (![-1, 0, 1] : Fin 3 → ℝ) strictMono_m101) :=
  CAD.ofLevel1_eq_ofStacks (![-1, 0, 1] : Fin 3 → ℝ) strictMono_m101

/-- `(-1, 0) ⊆ (-1, 1)`. -/
theorem xOpenM10_subset_xOpenM11 : xOpenM10 ⊆ xOpenM11 :=
  fun _ hq ↦ mem_xOpenM11.2 ⟨(mem_xOpenM10.1 hq).1, by linarith [(mem_xOpenM10.1 hq).2]⟩

/-- `{0} ⊆ (-1, 1)`. -/
theorem xEq0_subset_xOpenM11 : xEq0 ⊆ xOpenM11 :=
  fun _ hq ↦ mem_xOpenM11.2 ⟨by linarith [mem_xEq0.1 hq], by linarith [mem_xEq0.1 hq]⟩

/-- `(0, 1) ⊆ (-1, 1)`. -/
theorem xOpen01_subset_xOpenM11 : xOpen01 ⊆ xOpenM11 :=
  fun _ hq ↦ mem_xOpenM11.2 ⟨by linarith [(mem_xOpen01.1 hq).1], (mem_xOpen01.1 hq).2⟩

/-! ### Auxiliary depth-1 tree motifs -/

/-- Depth-1 tree `(false)` (0 sections). -/
def fTree : CADTree 1 := .node 0 ![.leaf false]

/-- Unfolding equation for `fTree`. -/
theorem fTree_eq : fTree = .node 0 ![.leaf false] := by rfl

/-- Leaf count of `fTree`. -/
@[simp] theorem leafCount_fTree : fTree.leafCount = 1 := by decide

/-- Depth-1 tree `(false, true, false)` (1 section). -/
def ftfTree : CADTree 1 := .node 1 ![.leaf false, .leaf true, .leaf false]

/-- Unfolding equation for `ftfTree`. -/
theorem ftfTree_eq : ftfTree = .node 1 ![.leaf false, .leaf true, .leaf false] := by rfl

/-- Leaf count of `ftfTree`. -/
@[simp] theorem leafCount_ftfTree : ftfTree.leafCount = 3 := by decide

/-- Depth-1 tree `(false, true, true, true, false)` (2 sections). -/
def ft3fTree : CADTree 1 :=
  .node 2 ![.leaf false, .leaf true, .leaf true, .leaf true, .leaf false]

/-- Unfolding equation for `ft3fTree`. -/
theorem ft3fTree_eq :
    ft3fTree = .node 2 ![.leaf false, .leaf true, .leaf true, .leaf true, .leaf false] := by rfl

/-- Leaf count of `ft3fTree`. -/
@[simp] theorem leafCount_ft3fTree : ft3fTree.leafCount = 5 := by decide

/-- Depth-1 tree `(false, true, true, true, false, false, false)` (3 sections). -/
def ft3ffTree : CADTree 1 :=
  .node 3 ![.leaf false, .leaf true, .leaf true, .leaf true, .leaf false, .leaf false, .leaf false]

/-- Unfolding equation for `ft3ffTree`. -/
theorem ft3ffTree_eq :
    ft3ffTree = .node 3
      ![.leaf false, .leaf true, .leaf true, .leaf true, .leaf false, .leaf false,
        .leaf false] := by
  rfl

/-- Leaf count of `ft3ffTree`. -/
@[simp] theorem leafCount_ft3ffTree : ft3ffTree.leafCount = 7 := by decide

/-- `fTree ≠ ftfTree`. -/
theorem fTree_ne_ftfTree : fTree ≠ ftfTree := fun h ↦ by cases h

/-- `ftfTree ≠ ft3fTree`. -/
theorem ftfTree_ne_ft3fTree : ftfTree ≠ ft3fTree := fun h ↦ by cases h

/-- `ftfTree ≠ ft3ffTree`. -/
theorem ftfTree_ne_ft3ffTree : ftfTree ≠ ft3ffTree := fun h ↦ by cases h

/-- `ft3fTree ≠ ft3ffTree`. -/
theorem ft3fTree_ne_ft3ffTree : ft3fTree ≠ ft3ffTree := fun h ↦ by cases h

/-- `ft3ffTree.reduce [6] = ft3fTree`. -/
theorem reduce_ft3ffTree_six : ft3ffTree.reduce [6] = ft3fTree := by
  rw [ft3ffTree_eq, ft3fTree_eq, CADTree.reduce_singleton _ (by omega)]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- `fTree` has no tree reduction rules. -/
theorem not_isTreeRedRule_fTree (B : List ℕ) : ¬ IsTreeRedRule fTree B := by
  cases B with
  | nil => exact not_isTreeRedRule_nil _
  | cons a rest =>
    cases rest with
    | nil => rw [fTree, isTreeRedRule_singleton_iff]; rintro ⟨ha, _⟩; omega
    | cons b rest' =>
      rw [fTree, isTreeRedRule_cons_cons_iff]
      rintro ⟨ha, hb⟩
      have ha1 : a = 1 := by omega
      subst ha1
      exact not_isTreeRedRule_leaf false _ hb

/-- `ftfTree` has no tree reduction rules. -/
theorem not_isTreeRedRule_ftfTree (B : List ℕ) : ¬ IsTreeRedRule ftfTree B :=
  not_isTreeRedRule_depth1 (Or.inl (by decide)) B

/-- `ft3fTree` has no tree reduction rules. -/
theorem not_isTreeRedRule_ft3fTree (B : List ℕ) : ¬ IsTreeRedRule ft3fTree B := by
  cases B with
  | nil => exact not_isTreeRedRule_nil _
  | cons a rest =>
    cases rest with
    | nil =>
      rw [ft3fTree, isTreeRedRule_singleton_iff]
      rintro ⟨ha, h1, h2⟩
      have ha24 : a = 2 ∨ a = 4 := by omega
      rcases ha24 with rfl | rfl
      · exact absurd (CADTree.leaf.inj h1) (by decide)
      · exact absurd (CADTree.leaf.inj h2) (by decide)
    | cons b rest' =>
      rw [ft3fTree, isTreeRedRule_cons_cons_iff]
      rintro ⟨ha, hb⟩
      have ha5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases ha5 with rfl | rfl | rfl | rfl | rfl <;> exact not_isTreeRedRule_leaf _ _ hb

/-- `ft3ffTree` has the unique tree reduction rule `[6]`. -/
theorem isTreeRedRule_ft3ffTree_iff (B : List ℕ) :
    IsTreeRedRule ft3ffTree B ↔ B = [6] := by
  cases B with
  | nil => exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim, fun h ↦ by cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [ft3ffTree, isTreeRedRule_singleton_iff]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by omega
        rcases ha246 with rfl | rfl | rfl
        · exact absurd (CADTree.leaf.inj h1) (by decide)
        · exact absurd (CADTree.leaf.inj h2) (by decide)
        · rfl
      · intro h; rcases List.cons.inj h with ⟨rfl, _⟩; exact ⟨by omega, rfl, rfl⟩
    | cons b rest' =>
      rw [ft3ffTree, isTreeRedRule_cons_cons_iff]
      constructor
      · rintro ⟨ha, hb⟩
        have ha7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (not_isTreeRedRule_leaf _ _ hb).elim
      · intro h; cases h

end Papers.arxiv_2411_13218
