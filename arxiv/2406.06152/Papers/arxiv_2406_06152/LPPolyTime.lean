module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity
public import Papers.arxiv_2406_06152.Hardness
public import Papers.arxiv_2406_06152.Hexagonalization

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Solvers for Theorems 3.5 & 4.2 and Union-Closure Counterexample

Provides unconditional multi-tape Turing machine polynomial-time solvers via Khachiyan's ellipsoid
LP engine (`PaperLib.Optimization.EllipsoidLP.lpMinimize` and
`computableInPolyTime_lpMinimize`) for:

- **Theorem 3.5** (`solveInverseMNL1`, `solveInverseMNLinf`): solving
  `Inverse-M^\natural-concave-Function` on rational-valued tables $g : T_\Phi \to \mathbb{Q}$ in
  polynomial time under both the $\ell_1$- and $\ell_\infty$-norms.
- **Theorem 4.2** (`solveInverseHexL1`, `solveInverseHexLinf`): solving `Inverse-Hexagon` on
  rational-valued tables $g : T_\Phi \to \mathbb{Q}$ and feasible hexagonalizations $\mathcal{H}$
  in polynomial time under both the $\ell_1$- and $\ell_\infty$-norms.

Also records the explicit $T_5$ counterexample
(`counterexample_finsetUnionClosure_not_lemma_closure`) showing that literal lattice-point set
union (`finsetUnionClosure`) does not satisfy Lemma 4.1's edge-length additivity or positive-type
preservation, justifying the polygonal tile-union semantics `IsTileUnionOf` / `hexUnionClosure` in
`Hexagonalization.lean`. -/

public section

open scoped Matrix

namespace Papers.arxiv_2406_06152

open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: $T_5$ Counterexample for Literal Lattice-Point Union Closure -/

/-- Explicit 15-tile hexagonalization of $T_5$ demonstrating that literal lattice-point union
(`finsetUnionClosure`) fails Lemma 4.1: tile 0 is positive-type, tile 1 is zero-type, and
`hex5Tiles 0 ∪ hex5Tiles 1` is a two-dimensional $M^\natural$-convex set of zero-type. -/
def hex5Tiles : Fin 15 → Finset (ℤ × ℤ)
  | 0 => {(1, 1), (2, 1), (1, 2)}
  | 1 => {(2, 1), (3, 1), (2, 2), (3, 2)}
  | 2 => {(2, 1), (1, 2), (2, 2), (1, 3)}
  | 3 => {(0, 0), (1, 0), (0, 1), (1, 1)}
  | 4 => {(1, 0), (2, 0), (1, 1), (2, 1)}
  | 5 => {(2, 0), (3, 0), (2, 1), (3, 1)}
  | 6 => {(3, 0), (4, 0), (3, 1), (4, 1)}
  | 7 => {(0, 1), (1, 1), (0, 2), (1, 2)}
  | 8 => {(0, 2), (1, 2), (0, 3), (1, 3)}
  | 9 => {(1, 3), (2, 2), (2, 3), (3, 2)}
  | 10 => {(4, 0), (5, 0), (4, 1)}
  | 11 => {(3, 1), (4, 1), (3, 2)}
  | 12 => {(1, 3), (2, 3), (1, 4)}
  | 13 => {(0, 3), (1, 3), (0, 4)}
  | 14 => {(0, 4), (1, 3), (1, 4), (0, 5)}

private def hex5Bounds : Fin 15 → HexagonBounds
  | 0 => ⟨1, 2, 1, 2, 2, 3⟩
  | 1 => ⟨2, 3, 1, 2, 3, 5⟩
  | 2 => ⟨1, 2, 1, 3, 3, 4⟩
  | 3 => ⟨0, 1, 0, 1, 0, 2⟩
  | 4 => ⟨1, 2, 0, 1, 1, 3⟩
  | 5 => ⟨2, 3, 0, 1, 2, 4⟩
  | 6 => ⟨3, 4, 0, 1, 3, 5⟩
  | 7 => ⟨0, 1, 1, 2, 1, 3⟩
  | 8 => ⟨0, 1, 2, 3, 2, 4⟩
  | 9 => ⟨1, 3, 2, 3, 4, 5⟩
  | 10 => ⟨4, 5, 0, 1, 4, 5⟩
  | 11 => ⟨3, 4, 1, 2, 4, 5⟩
  | 12 => ⟨1, 2, 3, 4, 4, 5⟩
  | 13 => ⟨0, 1, 3, 4, 3, 4⟩
  | 14 => ⟨0, 1, 3, 5, 4, 5⟩

private lemma hex5Tiles_eq_hexagonFinset (i : Fin 15) :
    hex5Tiles i = hexagonFinset (hex5Bounds i) := by
  ext ⟨x, y⟩
  rw [mem_hexagonFinset_iff]
  fin_cases i <;>
    simp only [hex5Tiles, hex5Bounds, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    omega

private lemma hex5Bounds_tight (i : Fin 15) : IsTightHexagonBounds (hex5Bounds i) := by
  rw [isTightHexagonBounds_def]
  fin_cases i <;> simp [hex5Bounds]

private lemma hex5_lowerTri_cover (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 4) :
    ∃ i : Fin 15, (a, b) ∈ lowerTriAnchors (hex5Tiles i) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    try omega
  · exact ⟨3, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 3,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨7, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 7,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨8, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 8,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨13, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 13,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨14, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 14,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨4, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 4,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨0, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 0,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨2, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 2,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨12, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 12,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨5, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 5,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨1, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 1,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨9, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 9,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨6, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 6,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨11, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 11,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨10, by rw [mem_lowerTriAnchors_iff, hex5Tiles_eq_hexagonFinset 10,
      lowerTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩

private lemma hex5_upperTri_cover (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 3) :
    ∃ i : Fin 15, (a, b) ∈ upperTriAnchors (hex5Tiles i) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl <;>
    try omega
  · exact ⟨3, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 3,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨7, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 7,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨8, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 8,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨14, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 14,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨4, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 4,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨2, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 2,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨9, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 9,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨5, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 5,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨1, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 1,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩
  · exact ⟨6, by rw [mem_upperTriAnchors_iff, hex5Tiles_eq_hexagonFinset 6,
      upperTri_subset_hexagonFinset_iff]; simp [hex5Bounds]⟩

private def hbLowerBool (b : HexagonBounds) (x y : ℤ) : Bool :=
  decide (b.lam1 ≤ x) && decide (x ≤ b.mu1 - 1) &&
  decide (b.lam2 ≤ y) && decide (y ≤ b.mu2 - 1) &&
  decide (b.lam0 ≤ x + y) && decide (x + y ≤ b.mu0 - 1)

private def hbUpperBool (b : HexagonBounds) (x y : ℤ) : Bool :=
  decide (b.lam1 ≤ x) && decide (x ≤ b.mu1 - 1) &&
  decide (b.lam2 ≤ y) && decide (y ≤ b.mu2 - 1) &&
  decide (b.lam0 - 1 ≤ x + y) && decide (x + y ≤ b.mu0 - 2)

private lemma hex5_lower_disjoint_decide :
    ((List.finRange 15).all fun i ↦ (List.finRange 15).all fun j ↦
      (i == j) || (List.range 6).all fun x ↦ (List.range 6).all fun y ↦
        !(hbLowerBool (hex5Bounds i) x y && hbLowerBool (hex5Bounds j) x y)) = true := by
  decide

private lemma hex5_upper_disjoint_decide :
    ((List.finRange 15).all fun i ↦ (List.finRange 15).all fun j ↦
      (i == j) || (List.range 6).all fun x ↦ (List.range 6).all fun y ↦
        !(hbUpperBool (hex5Bounds i) x y && hbUpperBool (hex5Bounds j) x y)) = true := by
  decide

private lemma hex5_bounds_box (i : Fin 15) :
    0 ≤ (hex5Bounds i).lam1 ∧ (hex5Bounds i).mu1 ≤ 5 ∧
    0 ≤ (hex5Bounds i).lam2 ∧ (hex5Bounds i).mu2 ≤ 5 := by
  fin_cases i <;> simp [hex5Bounds]

private lemma hex5Tiles_isFeasibleHexagonalization :
    IsFeasibleHexagonalization 5 hex5Tiles := by
  rw [isFeasibleHexagonalization_def, isHexagonalization_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [hex5Tiles_eq_hexagonFinset i]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, y⟩ hx
      rw [mem_hexagonFinset_iff] at hx
      rw [mem_triangleGrid_iff]
      fin_cases i <;> simp [hex5Bounds] at hx <;> omega
    · rw [coe_hexagonFinset]
      exact isMNaturalConvexSet2D_hexagonSet (hex5Bounds i)
    · rw [isTwoDimensional_hexagonFinset_iff (hex5Bounds_tight i)]
      fin_cases i <;> simp [hex5Bounds]
  · intro i j hij
    rw [hex5Tiles_eq_hexagonFinset i, hex5Tiles_eq_hexagonFinset j]
    have hbox := hex5_bounds_box i
    constructor <;> rw [Finset.disjoint_left] <;> intro ⟨x, y⟩ hxi hxj
    · rw [mem_lowerTriAnchors_iff, lowerTri_subset_hexagonFinset_iff] at hxi hxj
      have hxy : x.toNat < 6 ∧ y.toNat < 6 ∧ (x.toNat : ℤ) = x ∧ (y.toNat : ℤ) = y := by omega
      have hd := hex5_lower_disjoint_decide
      rw [List.all_eq_true] at hd
      have hdi := hd i (List.mem_finRange i)
      rw [List.all_eq_true] at hdi
      have hdij := hdi j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', Bool.and_eq_false_iff, hbLowerBool] at hdij
      have hdxy := hdij x.toNat hxy.1 y.toNat hxy.2.1
      rw [hxy.2.2.1, hxy.2.2.2] at hdxy
      rcases hdxy with hfalse | hfalse <;>
        simp only [decide_eq_false_iff_not] at hfalse <;> omega
    · rw [mem_upperTriAnchors_iff, upperTri_subset_hexagonFinset_iff] at hxi hxj
      have hxy : x.toNat < 6 ∧ y.toNat < 6 ∧ (x.toNat : ℤ) = x ∧ (y.toNat : ℤ) = y := by omega
      have hd := hex5_upper_disjoint_decide
      rw [List.all_eq_true] at hd
      have hdi := hd i (List.mem_finRange i)
      rw [List.all_eq_true] at hdi
      have hdij := hdi j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', Bool.and_eq_false_iff, hbUpperBool] at hdij
      have hdxy := hdij x.toNat hxy.1 y.toNat hxy.2.1
      rw [hxy.2.2.1, hxy.2.2.2] at hdxy
      rcases hdxy with hfalse | hfalse <;>
        simp only [decide_eq_false_iff_not] at hfalse <;> omega
  · intro a b ha hb hab
    exact hex5_lowerTri_cover a b ha hb (by omega)
  · intro a b ha hb hab
    exact hex5_upperTri_cover a b ha hb (by omega)
  · intro i
    rw [isNonnegTypeSet_iff, hex5Tiles_eq_hexagonFinset i,
      setTypeIndex_hexagonFinset (hex5Bounds_tight i), HexagonBounds.typeIndex_def]
    fin_cases i <;> simp [hex5Bounds]
  · refine ⟨0, ?_⟩
    rw [isPositiveTypeSet_iff, hex5Tiles_eq_hexagonFinset 0,
      setTypeIndex_hexagonFinset (hex5Bounds_tight 0), HexagonBounds.typeIndex_def]
    simp [hex5Bounds]

/-- Counterexample showing that literal lattice-point set union (`finsetUnionClosure`) does not
satisfy Lemma 4.1 on $T_5$: `S = hex5Tiles 0 ∪ hex5Tiles 1` is a nonempty two-dimensional
$M^\natural$-convex set in `finsetUnionClosure` containing the positive-type tile `hex5Tiles 0`,
yet `S` is of zero-type and `setTypeIndex S ≠ setTypeIndex (hex5Tiles 0) + setTypeIndex
(hex5Tiles 1)`. -/
theorem counterexample_finsetUnionClosure_not_lemma_closure :
    ∃ (H : Fin 15 → Finset (ℤ × ℤ)) (I : Finset (Fin 15)) (S : Finset (ℤ × ℤ)),
      IsFeasibleHexagonalization 5 H ∧
      I.Nonempty ∧
      S = I.biUnion H ∧
      S ∈ finsetUnionClosure (Finset.univ.image H) ∧
      IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)) ∧
      IsTwoDimensional S ∧
      (∃ i ∈ I, IsPositiveTypeSet (H i)) ∧
      ¬ IsPositiveTypeSet S ∧
      setTypeIndex S ≠ ∑ i ∈ I, setTypeIndex (H i) := by
  let I : Finset (Fin 15) := {0, 1}
  let S : Finset (ℤ × ℤ) := I.biUnion hex5Tiles
  let bS : HexagonBounds := ⟨1, 3, 1, 2, 2, 5⟩
  have hbS : IsTightHexagonBounds bS := by rw [isTightHexagonBounds_def]; simp [bS]
  have hSeq : S = hexagonFinset bS := by
    ext ⟨x, y⟩
    rw [mem_hexagonFinset_iff]
    simp only [S, I, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, hex5Tiles, Prod.mk.injEq, bS]
    omega
  refine ⟨hex5Tiles, I, S, hex5Tiles_isFeasibleHexagonalization, ⟨0, by simp [I]⟩, rfl, ?_, ?_,
    ?_, ⟨0, by simp [I], ?_⟩, ?_, ?_⟩
  · rw [mem_finsetUnionClosure_iff]
    refine ⟨{hex5Tiles 0, hex5Tiles 1}, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · ext x
      simp [I, S]
  · rw [hSeq, coe_hexagonFinset]
    exact isMNaturalConvexSet2D_hexagonSet bS
  · rw [hSeq, isTwoDimensional_hexagonFinset_iff hbS]
    simp [bS]
  · rw [isPositiveTypeSet_iff, hex5Tiles_eq_hexagonFinset 0,
      setTypeIndex_hexagonFinset (hex5Bounds_tight 0), HexagonBounds.typeIndex_def]
    simp [hex5Bounds]
  · rw [isPositiveTypeSet_iff, hSeq, setTypeIndex_hexagonFinset hbS, HexagonBounds.typeIndex_def]
    simp [bS]
  · rw [hSeq, setTypeIndex_hexagonFinset hbS, Finset.sum_pair (by decide),
      hex5Tiles_eq_hexagonFinset 0, hex5Tiles_eq_hexagonFinset 1,
      setTypeIndex_hexagonFinset (hex5Bounds_tight 0),
      setTypeIndex_hexagonFinset (hex5Bounds_tight 1)]
    simp_rw [HexagonBounds.typeIndex_def]
    simp [bS, hex5Bounds]

/-! ### Part 2: Grid Enumeration and Rational Table Evaluation -/

/-- Rational function table decoded on $T_\Phi$ in diagonal-major `triIdx` order, extended by
$0$ outside $T_\Phi$. -/
def triTableFn (Φ : ℕ) (t : List ℚ) (x : ℤ × ℤ) : ℝ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ (Φ : ℤ) then
    (t.getD (triIdx x.1.toNat x.2.toNat) 0 : ℝ)
  else 0

lemma triTableFn_nat (Φ : ℕ) (t : List ℚ) {k h : ℕ} (hkh : k + h ≤ Φ) :
    triTableFn Φ t ((k : ℤ), (h : ℤ)) = (t.getD (triIdx k h) 0 : ℝ) := by
  have hkhZ : (k : ℤ) + (h : ℤ) ≤ (Φ : ℤ) := by exact_mod_cast hkh
  simp [triTableFn, hkhZ]

/-- Canonical list of all integer lattice pairs `(k, h)` with `k + h ≤ m`. -/
def gridPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun k ↦
    (List.range (m + 1 - k)).map fun h ↦ (k, h)

lemma mem_gridPairs_iff {m k h : ℕ} :
    (k, h) ∈ gridPairs m ↔ k + h ≤ m := by
  simp only [gridPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', h', hh', rfl, rfl⟩
    omega
  · intro hkh
    exact ⟨k, by omega, h, by omega, rfl, rfl⟩

lemma nodup_gridPairs (m : ℕ) : (gridPairs m).Nodup := by
  rw [gridPairs, List.nodup_flatMap]
  refine ⟨fun k _ ↦ (List.nodup_range).map (fun a b hab ↦ (Prod.mk.inj hab).2), ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
  intro p ha hb
  simp only [List.mem_map, List.mem_range] at ha hb
  rcases ha with ⟨_, _, rfl⟩
  rcases hb with ⟨_, _, h1⟩
  exact hab (congrArg Prod.fst h1).symm

private lemma sum_range_sub (m : ℕ) :
    ((List.range (m + 1)).map fun k ↦ m + 1 - k).sum = triGridSize m := by
  induction m with
  | zero => rw [triGridSize_zero]; simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.sub_zero, List.map_map]
    have hcongr : (fun k ↦ m + 1 + 1 - k) ∘ Nat.succ = fun k ↦ m + 1 - k := by
      funext k; simp only [Function.comp_apply]; omega
    rw [hcongr, ih, triGridSize_succ]
    omega

lemma length_gridPairs (m : ℕ) : (gridPairs m).length = triGridSize m := by
  simp only [gridPairs, List.length_flatMap, List.length_map, List.length_range]
  exact sum_range_sub m

lemma sum_triangleGrid_eq_sum_gridPairs {M : Type*} [AddCommMonoid M]
    (Φ : ℕ) (F : ℤ × ℤ → M) :
    (∑ x ∈ triangleGrid (Φ : ℤ), F x) =
      ((gridPairs Φ).map fun p ↦ F ((p.1 : ℤ), (p.2 : ℤ))).sum := by
  let L : List (ℤ × ℤ) := (gridPairs Φ).map fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)
  have hnodup : L.Nodup := (nodup_gridPairs Φ).map hinj
  have hfin : L.toFinset = triangleGrid (Φ : ℤ) := by
    ext ⟨a, b⟩
    simp only [L, List.mem_toFinset, List.mem_map, Prod.mk.injEq, mem_triangleGrid_iff]
    constructor
    · rintro ⟨⟨k, h⟩, hkh, rfl, rfl⟩
      rw [mem_gridPairs_iff] at hkh
      exact ⟨Int.natCast_nonneg k, Int.natCast_nonneg h, by exact_mod_cast hkh⟩
    · rintro ⟨ha, hb, hab⟩
      have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      have h2 : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
      refine ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr (by omega), h1, h2⟩
  rw [← hfin, List.sum_toFinset _ hnodup, List.map_map]
  rfl

lemma sum_fin_triGridSize_eq_sum_gridPairs {M : Type*} [AddCommMonoid M]
    (Φ : ℕ) (G : Fin (triGridSize Φ) → M) :
    (∑ idx : Fin (triGridSize Φ), G idx) =
      ((gridPairs Φ).map fun p ↦
        if h : p.1 + p.2 ≤ Φ then G ⟨triIdx p.1 p.2, triIdx_lt_triGridSize h⟩ else 0).sum := by
  let L : List (Fin (triGridSize Φ)) :=
    (gridPairs Φ).map fun p ↦
      if h : p.1 + p.2 ≤ Φ then ⟨triIdx p.1 p.2, triIdx_lt_triGridSize h⟩ else ⟨0, by
        have := lt_triGridSize Φ; omega⟩
  have hnodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on (nodup_gridPairs Φ)]
    intro p₁ hp₁ p₂ hp₂ heq
    have h₁ : p₁.1 + p₁.2 ≤ Φ := mem_gridPairs_iff.mp hp₁
    have h₂ : p₂.1 + p₂.2 ≤ Φ := mem_gridPairs_iff.mp hp₂
    simp only [h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
    exact triIdx_injective heq
  have hcard : L.toFinset.card = triGridSize Φ := by
    rw [List.toFinset_card_of_nodup hnodup]
    simp [L, length_gridPairs]
  have huniv : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  rw [← huniv, List.sum_toFinset _ hnodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  have h : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
  simp [h]

/-! ### Part 3: Sparse Integer Inequality Rows and Evaluation Lemmas -/

/-- Four-variable integer inequality row `x[i1] + x[i2] - x[i3] - x[i4] ≤ 0`. -/
def mnRow4 (n i1 i2 i3 i4 : ℕ) : LinearInequality :=
  ⟨(List.range n).map fun j ↦
    (if j = i1 then (1 : ℤ) else 0) + (if j = i2 then 1 else 0) -
    (if j = i3 then 1 else 0) - (if j = i4 then 1 else 0), 0⟩

/-- Two-variable integer inequality row `c1 * x[i1] + c2 * x[i2] ≤ b`. -/
def twoTermRow (n i1 i2 : ℕ) (c1 c2 b : ℤ) : LinearInequality :=
  ⟨(List.range n).map fun j ↦
    (if j = i1 then c1 else 0) + (if j = i2 then c2 else 0), b⟩

lemma twoTermRow_def (n i1 i2 : ℕ) (c1 c2 b : ℤ) :
    twoTermRow n i1 i2 c1 c2 b =
      ⟨(List.range n).map fun j ↦
        (if j = i1 then c1 else 0) + (if j = i2 then c2 else 0), b⟩ := by rfl

/-- Hexagon supporting-hyperplane inequality row
`s * (x[iF] - x[iD] - x1 * x[iP1] - x2 * x[iP2]) ≤ 0`. -/
def hexRow (n iF iD iP1 iP2 : ℕ) (s x1 x2 : ℤ) : LinearInequality :=
  ⟨(List.range n).map fun j ↦
    (if j = iF then s else 0) + (if j = iD then -s else 0) +
    (if j = iP1 then -(s * x1) else 0) + (if j = iP2 then -(s * x2) else 0), 0⟩

private lemma sum_fin_ite_eq {K : Type*} [CommRing K] {n i : ℕ} (hi : i < n)
    (c : K) (v : Fin n → K) :
    (∑ j : Fin n, (if j.1 = i then c else 0) * v j) = c * v ⟨i, hi⟩ := by
  have h : ∀ j : Fin n, (if j.1 = i then c else 0) * v j =
      if j = ⟨i, hi⟩ then c * v ⟨i, hi⟩ else 0 := fun j ↦ by
    by_cases hj : j = ⟨i, hi⟩
    · subst hj; simp
    · have hj1 : j.1 ≠ i := fun h1 ↦ hj (Fin.ext h1)
      simp [hj, hj1]
  simp [h, Finset.sum_ite_eq']

private lemma row_dot_eq {K : Type*} [CommRing K] (n : ℕ) (f : ℕ → ℤ) (v : Fin n → K) :
    (∑ j : Fin n, (((List.range n).map f).getD j.1 0 : ℤ) * v j) =
      ∑ j : Fin n, (f j.1 : K) * v j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_range]

lemma eval_mnRow4_le_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n i1 i2 i3 i4 : ℕ}
    (h1 : i1 < n) (h2 : i2 < n) (h3 : i3 < n) (h4 : i4 < n) (v : Fin n → K) :
    (∑ j : Fin n, ((mnRow4 n i1 i2 i3 i4).coeffs.getD j.1 0 : K) * v j) ≤
        ((mnRow4 n i1 i2 i3 i4).bound : K) ↔
      v ⟨i1, h1⟩ + v ⟨i2, h2⟩ ≤ v ⟨i3, h3⟩ + v ⟨i4, h4⟩ := by
  simp only [mnRow4]
  rw [row_dot_eq]
  have hex : ∀ j : Fin n,
      ((((if j.1 = i1 then (1 : ℤ) else 0) + (if j.1 = i2 then 1 else 0) -
          (if j.1 = i3 then 1 else 0) - (if j.1 = i4 then 1 else 0) : ℤ) : K) * v j) =
        (if j.1 = i1 then (1 : K) else 0) * v j + (if j.1 = i2 then (1 : K) else 0) * v j -
          (if j.1 = i3 then (1 : K) else 0) * v j - (if j.1 = i4 then (1 : K) else 0) * v j := by
    intro j
    push_cast
    split_ifs <;> ring
  simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_fin_ite_eq h1, sum_fin_ite_eq h2, sum_fin_ite_eq h3, sum_fin_ite_eq h4]
  simp only [one_mul, Int.cast_zero]
  constructor <;> intro h <;> linarith

lemma eval_twoTermRow_le_iff {K : Type*} [CommRing K] [LinearOrder K]
    {n i1 i2 : ℕ} (h1 : i1 < n) (h2 : i2 < n)
    (c1 c2 b : ℤ) (v : Fin n → K) :
    (∑ j : Fin n, ((twoTermRow n i1 i2 c1 c2 b).coeffs.getD j.1 0 : K) * v j) ≤ (b : K) ↔
      (c1 : K) * v ⟨i1, h1⟩ + (c2 : K) * v ⟨i2, h2⟩ ≤ (b : K) := by
  simp only [twoTermRow]
  rw [row_dot_eq]
  have hex : ∀ j : Fin n,
      (((if j.1 = i1 then c1 else 0) + (if j.1 = i2 then c2 else 0) : ℤ) : K) * v j =
        (if j.1 = i1 then (c1 : K) else 0) * v j + (if j.1 = i2 then (c2 : K) else 0) * v j := by
    intro j
    push_cast
    split_ifs <;> ring
  simp_rw [hex, Finset.sum_add_distrib, sum_fin_ite_eq h1, sum_fin_ite_eq h2]

lemma eval_hexRow_le_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n iF iD iP1 iP2 : ℕ}
    (hF : iF < n) (hD : iD < n) (hP1 : iP1 < n) (hP2 : iP2 < n)
    (s x1 x2 : ℤ) (v : Fin n → K) :
    (∑ j : Fin n, ((hexRow n iF iD iP1 iP2 s x1 x2).coeffs.getD j.1 0 : K) * v j) ≤
        ((hexRow n iF iD iP1 iP2 s x1 x2).bound : K) ↔
      (s : K) * (v ⟨iF, hF⟩ - v ⟨iD, hD⟩ -
        (x1 : K) * v ⟨iP1, hP1⟩ - (x2 : K) * v ⟨iP2, hP2⟩) ≤ 0 := by
  simp only [hexRow]
  rw [row_dot_eq]
  have hex : ∀ j : Fin n,
      ((((if j.1 = iF then s else 0) + (if j.1 = iD then -s else 0) +
          (if j.1 = iP1 then -(s * x1) else 0) +
          (if j.1 = iP2 then -(s * x2) else 0) : ℤ) : K) * v j) =
        (if j.1 = iF then (s : K) else 0) * v j +
        (if j.1 = iD then (-s : K) else 0) * v j +
        (if j.1 = iP1 then -(s * x1 : K) else 0) * v j +
        (if j.1 = iP2 then -(s * x2 : K) else 0) * v j := by
    intro j
    push_cast
    split_ifs <;> ring
  simp_rw [hex, Finset.sum_add_distrib, sum_fin_ite_eq hF, sum_fin_ite_eq hD,
    sum_fin_ite_eq hP1, sum_fin_ite_eq hP2]
  simp only [Int.cast_zero]
  constructor <;> intro h <;> linarith

lemma sat_system_iff_forall_mem {K : Type*} [CommRing K] [LinearOrder K]
    (n : ℕ) (C : List LinearInequality) (v : Fin n → K) :
    ((LPFeasibility.matrix C n).map (Int.cast : ℤ → K) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : K)) ↔
      ∀ c ∈ C, (∑ j : Fin n, (c.coeffs.getD j.1 0 : K) * v j) ≤ (c.bound : K) := by
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct] using h ⟨i, hi⟩
  · intro h i
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct] using
      h C[i.1] (List.getElem_mem i.2)

/-! ### Part 4: Theorem 3.5 LP Construction and Optimality Proofs -/

/-- Local $M^\natural$-concavity inequality rows for `n` variables with `f(x)` at
`triIdx x.1 x.2`. -/
def mnLocalRows (Φ n : ℕ) : List LinearInequality :=
  if Φ < 2 then []
  else (gridPairs (Φ - 2)).flatMap fun kh ↦
    [mnRow4 n (triIdx kh.1 kh.2) (triIdx (kh.1 + 1) (kh.2 + 1))
      (triIdx (kh.1 + 1) kh.2) (triIdx kh.1 (kh.2 + 1)),
     mnRow4 n (triIdx kh.1 (kh.2 + 1)) (triIdx (kh.1 + 2) kh.2)
      (triIdx (kh.1 + 1) (kh.2 + 1)) (triIdx (kh.1 + 1) kh.2),
     mnRow4 n (triIdx (kh.1 + 1) kh.2) (triIdx kh.1 (kh.2 + 2))
      (triIdx (kh.1 + 1) (kh.2 + 1)) (triIdx kh.1 (kh.2 + 1))]

/-- Exact integer LP system for `Inverse-M^\natural-concave-Function` under the $\ell_1$-norm. -/
def inverseMNL1System (Φ : ℕ) (gTable : List ℚ) : List LinearInequality :=
  let N := triGridSize Φ
  let n := 2 * N
  let l1Rows := (gridPairs Φ).flatMap fun x ↦
    let idx := triIdx x.1 x.2
    let q := gTable.getD idx 0
    let d : ℤ := (q.den : ℤ)
    let a : ℤ := q.num
    [twoTermRow n idx (N + idx) d (-d) a, twoTermRow n idx (N + idx) (-d) (-d) (-a)]
  mnLocalRows Φ n ++ l1Rows

/-- Objective vector for `Inverse-M^\natural-concave-Function` under the $\ell_1$-norm. -/
def inverseMNL1ObjVec (Φ : ℕ) : List ℤ :=
  let N := triGridSize Φ
  List.replicate N 0 ++ List.replicate N 1

/-- Core polynomial-time $\ell_1$-norm solver for `Inverse-M^\natural-concave-Function`. -/
def solveInverseMNL1Core (Φ : ℕ) (gTable : List ℚ) : Option (List ℚ) :=
  (lpMinimize (2 * triGridSize Φ) (inverseMNL1System Φ gTable) (inverseMNL1ObjVec Φ)).map
    (List.take (triGridSize Φ))

/-- Binary-safe polynomial-time $\ell_1$-norm solver for `Inverse-M^\natural-concave-Function`
(clamping `Φ` by `gTable.length`, which is a no-op whenever `gTable.length = triGridSize Φ`). -/
def solveInverseMNL1 (Φ : ℕ) (gTable : List ℚ) : Option (List ℚ) :=
  solveInverseMNL1Core (min Φ gTable.length) gTable

/-- Exact integer LP system for `Inverse-M^\natural-concave-Function` under the
$\ell_\infty$-norm. -/
def inverseMNLinfSystem (Φ : ℕ) (gTable : List ℚ) : List LinearInequality :=
  let N := triGridSize Φ
  let n := N + 1
  let linfRows := (gridPairs Φ).flatMap fun x ↦
    let idx := triIdx x.1 x.2
    let q := gTable.getD idx 0
    let d : ℤ := (q.den : ℤ)
    let a : ℤ := q.num
    [twoTermRow n idx N d (-d) a, twoTermRow n idx N (-d) (-d) (-a)]
  mnLocalRows Φ n ++ linfRows

/-- Objective vector for `Inverse-M^\natural-concave-Function` under the $\ell_\infty$-norm. -/
def inverseMNLinfObjVec (Φ : ℕ) : List ℤ :=
  List.replicate (triGridSize Φ) 0 ++ [1]

/-- Core polynomial-time $\ell_\infty$-norm solver for `Inverse-M^\natural-concave-Function`. -/
def solveInverseMNLinfCore (Φ : ℕ) (gTable : List ℚ) : Option (List ℚ) :=
  (lpMinimize (triGridSize Φ + 1) (inverseMNLinfSystem Φ gTable) (inverseMNLinfObjVec Φ)).map
    (List.take (triGridSize Φ))

/-- Binary-safe polynomial-time $\ell_\infty$-norm solver for
`Inverse-M^\natural-concave-Function`. -/
def solveInverseMNLinf (Φ : ℕ) (gTable : List ℚ) : Option (List ℚ) :=
  solveInverseMNLinfCore (min Φ gTable.length) gTable

lemma sat_mnLocalRows_iff {Φ n : ℕ} (hN : triGridSize Φ ≤ n)
    (v : Fin n → ℝ) (f : ℤ × ℤ → ℝ)
    (hf : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f ((k : ℤ), (h : ℤ)) = v ⟨triIdx k h, (triIdx_lt_triGridSize hk).trans_le hN⟩) :
    (∀ c ∈ mnLocalRows Φ n, (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ)) ↔
      SatisfiesLocalMNaturalIneq (Φ : ℤ) f := by
  rw [satisfiesLocalMNaturalIneq_def]
  by_cases hlt : Φ < 2
  · simp only [mnLocalRows, hlt, ↓reduceIte, List.not_mem_nil, false_implies, implies_true,
      true_iff]
    intro k h hk hh hkh
    omega
  · simp only [mnLocalRows, hlt, ↓reduceIte, List.mem_flatMap]
    constructor
    · intro hsat k h hk hh hkh
      have hk' : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      have hh' : h = (h.toNat : ℤ) := (Int.toNat_of_nonneg hh).symm
      have hkhn : (k.toNat, h.toNat) ∈ gridPairs (Φ - 2) := mem_gridPairs_iff.mpr (by omega)
      have h00 : k.toNat + h.toNat ≤ Φ := by omega
      have h11 : (k.toNat + 1) + (h.toNat + 1) ≤ Φ := by omega
      have h10 : (k.toNat + 1) + h.toNat ≤ Φ := by omega
      have h01 : k.toNat + (h.toNat + 1) ≤ Φ := by omega
      have h20 : (k.toNat + 2) + h.toNat ≤ Φ := by omega
      have h02 : k.toNat + (h.toNat + 2) ≤ Φ := by omega
      have hr1 := hsat _ ⟨(k.toNat, h.toNat), hkhn, List.mem_cons_self⟩
      have hr2 := hsat _ ⟨(k.toNat, h.toNat), hkhn, List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hr3 := hsat _ ⟨(k.toNat, h.toNat), hkhn,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h00).trans_le hN)
        ((triIdx_lt_triGridSize h11).trans_le hN) ((triIdx_lt_triGridSize h10).trans_le hN)
        ((triIdx_lt_triGridSize h01).trans_le hN)] at hr1
      rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h01).trans_le hN)
        ((triIdx_lt_triGridSize h20).trans_le hN) ((triIdx_lt_triGridSize h11).trans_le hN)
        ((triIdx_lt_triGridSize h10).trans_le hN)] at hr2
      rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h10).trans_le hN)
        ((triIdx_lt_triGridSize h02).trans_le hN) ((triIdx_lt_triGridSize h11).trans_le hN)
        ((triIdx_lt_triGridSize h01).trans_le hN)] at hr3
      rw [← hf _ _ h00, ← hf _ _ h11, ← hf _ _ h10, ← hf _ _ h01] at hr1
      rw [← hf _ _ h01, ← hf _ _ h20, ← hf _ _ h11, ← hf _ _ h10] at hr2
      rw [← hf _ _ h10, ← hf _ _ h02, ← hf _ _ h11, ← hf _ _ h01] at hr3
      rw [hk', hh']
      exact ⟨hr1, hr2, hr3⟩
    · intro hloc c ⟨⟨k, h⟩, hkh, hc⟩
      rw [mem_gridPairs_iff] at hkh
      have h00 : k + h ≤ Φ := by omega
      have h11 : (k + 1) + (h + 1) ≤ Φ := by omega
      have h10 : (k + 1) + h ≤ Φ := by omega
      have h01 : k + (h + 1) ≤ Φ := by omega
      have h20 : (k + 2) + h ≤ Φ := by omega
      have h02 : k + (h + 2) ≤ Φ := by omega
      obtain ⟨i1, i2, i3⟩ := hloc k h (Int.natCast_nonneg k) (Int.natCast_nonneg h) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h00).trans_le hN)
          ((triIdx_lt_triGridSize h11).trans_le hN) ((triIdx_lt_triGridSize h10).trans_le hN)
          ((triIdx_lt_triGridSize h01).trans_le hN)]
        rw [← hf _ _ h00, ← hf _ _ h11, ← hf _ _ h10, ← hf _ _ h01]
        simpa using i1
      · rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h01).trans_le hN)
          ((triIdx_lt_triGridSize h20).trans_le hN) ((triIdx_lt_triGridSize h11).trans_le hN)
          ((triIdx_lt_triGridSize h10).trans_le hN)]
        rw [← hf _ _ h01, ← hf _ _ h20, ← hf _ _ h11, ← hf _ _ h10]
        simpa using i2
      · rw [eval_mnRow4_le_iff ((triIdx_lt_triGridSize h10).trans_le hN)
          ((triIdx_lt_triGridSize h02).trans_le hN) ((triIdx_lt_triGridSize h11).trans_le hN)
          ((triIdx_lt_triGridSize h01).trans_le hN)]
        rw [← hf _ _ h10, ← hf _ _ h02, ← hf _ _ h11, ← hf _ _ h01]
        simpa using i3

lemma sat_norm_pair_iff (q : ℚ) (fx z : ℝ) :
    ((((q.den : ℤ) : ℝ) * fx + ((-(q.den : ℤ) : ℤ) : ℝ) * z ≤ ((q.num : ℤ) : ℝ)) ∧
      (((-(q.den : ℤ) : ℤ) : ℝ) * fx + ((-(q.den : ℤ) : ℤ) : ℝ) * z ≤ ((-q.num : ℤ) : ℝ))) ↔
      |fx - (q : ℝ)| ≤ z := by
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hmul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    rw [hq, div_mul_cancel₀ _ hd.ne']
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (fx - (q : ℝ)) * (q.den : ℝ) ≤ z * (q.den : ℝ) := by push_cast at h1; linarith
    have h2' : ((q : ℝ) - fx) * (q.den : ℝ) ≤ z * (q.den : ℝ) := by push_cast at h2; linarith
    exact ⟨le_of_mul_le_mul_right h1' hd, le_of_mul_le_mul_right h2' hd⟩
  · rintro ⟨h1, h2⟩
    have h1' : (fx - (q : ℝ)) * (q.den : ℝ) ≤ z * (q.den : ℝ) := mul_le_mul_of_nonneg_right h1 hd.le
    have h2' : ((q : ℝ) - fx) * (q.den : ℝ) ≤ z * (q.den : ℝ) := mul_le_mul_of_nonneg_right h2 hd.le
    push_cast
    exact ⟨by linarith, by linarith⟩

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

lemma exists_gridPair_triIdx_eq {Φ : ℕ} (idx : Fin (triGridSize Φ)) :
    ∃ p ∈ gridPairs Φ, triIdx p.1 p.2 = idx.1 := by
  by_contra hnone
  have hne : ∀ p ∈ gridPairs Φ, triIdx p.1 p.2 ≠ idx.1 := fun p hp heq ↦ hnone ⟨p, hp, heq⟩
  have hsum : (∑ i : Fin (triGridSize Φ), if i = idx then (1 : ℕ) else 0) = 1 := by simp
  rw [sum_fin_triGridSize_eq_sum_gridPairs] at hsum
  have hzero : ((gridPairs Φ).map fun p ↦
      if h : p.1 + p.2 ≤ Φ then
        (if (⟨triIdx p.1 p.2, triIdx_lt_triGridSize h⟩ : Fin (triGridSize Φ)) = idx then
          (1 : ℕ) else 0)
      else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩
    have h : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
    simp only [h, ↓reduceDIte, Fin.ext_iff, hne p hp, ↓reduceIte]
  omega

/-- **Theorem 3.5 ($\ell_1$-norm, Turing-machine polynomial-time optimality)**: for any
$\Phi \in \mathbb{Z}_{\ge 0}$ and rational table `gTable` of length $|T_\Phi|$,
`solveInverseMNL1 Φ gTable` returns a rational table `fTable` of length $|T_\Phi|$ whose decoded
function `triTableFn Φ fTable` solves `Inverse-M^\natural-concave-Function` for
`triTableFn Φ gTable` under the $\ell_1$-norm. -/
theorem solveInverseMNL1_spec {Φ : ℕ} {gTable : List ℚ}
    (hlen : gTable.length = triGridSize Φ) :
    ∃ fTable : List ℚ,
      solveInverseMNL1 Φ gTable = some fTable ∧
      fTable.length = triGridSize Φ ∧
      IsInverseMNaturalOptimalL1 (Φ : ℤ) (triTableFn Φ gTable) (triTableFn Φ fTable) := by
  have hmin : min Φ gTable.length = Φ := min_eq_left ((lt_triGridSize Φ).le.trans_eq hlen.symm)
  rw [solveInverseMNL1, hmin, solveInverseMNL1Core]
  let N := triGridSize Φ
  let C := inverseMNL1System Φ gTable
  let obj := inverseMNL1ObjVec Φ
  have hfeas : ∃ v : Fin (2 * N) → ℝ,
      (LPFeasibility.matrix C (2 * N)).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    let v : Fin (2 * N) → ℝ := fun j ↦
      if j.1 < N then 0 else |(gTable.getD (j.1 - N) 0 : ℝ)|
    refine ⟨v, (sat_system_iff_forall_mem (2 * N) C v).mpr fun c hc ↦ ?_⟩
    simp only [C, inverseMNL1System, List.mem_append] at hc
    rcases hc with hc | hc
    · refine ((sat_mnLocalRows_iff (Φ := Φ) (n := 2 * N) (by omega) v (fun _ ↦ 0)
        fun k h hk ↦ by
          have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
          simp [v, hlt]).mpr ?_) c hc
      rw [satisfiesLocalMNaturalIneq_def]
      intro k h hk hh hkh; norm_num
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v ⟨triIdx x1 x2, hi1⟩ = 0 := by simp [v, hlt1]
      have hv2 : v ⟨N + triIdx x1 x2, hi2⟩ = |(gTable.getD (triIdx x1 x2) 0 : ℝ)| := by
        simp [v]
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N + triIdx x1 x2, hi2⟩)).mpr
        (by rw [hv1, hv2, zero_sub, abs_neg])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.1
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.2
  have hobj_formula : ∀ w : Fin (2 * N) → ℝ,
      (∑ j : Fin (2 * N), (obj.getD j.1 0 : ℝ) * w j) =
        ∑ idx : Fin N, w ⟨N + idx.1, by omega⟩ := fun w ↦ by
    have heq : (∑ j : Fin (2 * N), (obj.getD j.1 0 : ℝ) * w j) =
        ∑ j : Fin (N + N), (obj.getD j.1 0 : ℝ) * w ⟨j.1, by omega⟩ :=
      (Fintype.sum_equiv (finCongr (two_mul N)) _ _ fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_add]
    have h1 : (∑ j : Fin N, (obj.getD (Fin.castAdd N j).1 0 : ℝ) *
        w ⟨(Fin.castAdd N j).1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 < (List.replicate N (0 : ℤ)).length := by simp [j.2]
      have hget : obj.getD j.1 0 = 0 := by
        simp only [obj, inverseMNL1ObjVec]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
          List.getElem_replicate]
      change (obj.getD j.1 0 : ℝ) * w ⟨(Fin.castAdd N j).1, by omega⟩ = 0
      rw [hget]; simp
    have h2 : (∑ j : Fin N, (obj.getD (Fin.natAdd N j).1 0 : ℝ) *
        w ⟨(Fin.natAdd N j).1, by omega⟩) =
        ∑ idx : Fin N, w ⟨N + idx.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : (List.replicate N (0 : ℤ)).length ≤ N + j.1 := by simp
      have hlt : N + j.1 < (List.replicate N (0 : ℤ) ++ List.replicate N (1 : ℤ)).length := by
        simp
      have hget : obj.getD (N + j.1) 0 = 1 := by
        simp only [obj, inverseMNL1ObjVec]
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge, List.getElem_replicate]
      change (obj.getD (N + j.1) 0 : ℝ) * w ⟨N + j.1, by omega⟩ = w ⟨N + j.1, by omega⟩
      rw [hget]; simp
    rw [h1, zero_add, h2]
  have hbdd : BddBelow ((fun v : Fin (2 * N) → ℝ ↦
      ∑ j : Fin (2 * N), (obj.getD j.1 0 : ℝ) * v j) ''
      {v : Fin (2 * N) → ℝ | (LPFeasibility.matrix C (2 * N)).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ)}) := by
    refine ⟨0, fun r ⟨v, hv, hr⟩ ↦ ?_⟩
    dsimp only at hr
    rw [← hr, hobj_formula v]
    rw [Set.mem_ofPred_eq, sat_system_iff_forall_mem] at hv
    refine Finset.sum_nonneg fun idx _ ↦ ?_
    rcases exists_gridPair_triIdx_eq idx with ⟨⟨x1, x2⟩, hxp, hidx⟩
    have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
    have hi1 : triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N + triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
    have hr1 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x1, x2), hxp,
      List.mem_cons_self⟩))
    have hr2 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x1, x2), hxp,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨triIdx x1 x2, hi1⟩ +
        ((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨N + triIdx x1 x2, hi2⟩ ≤
          (((gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin (2 * N), ((twoTermRow (2 * N) (triIdx x1 x2) (N + triIdx x1 x2)
          ((gTable.getD (triIdx x1 x2) 0).den : ℤ) (-(gTable.getD (triIdx x1 x2) 0).den : ℤ)
          (gTable.getD (triIdx x1 x2) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨triIdx x1 x2, hi1⟩ +
        ((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨N + triIdx x1 x2, hi2⟩ ≤
          ((-(gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin (2 * N), ((twoTermRow (2 * N) (triIdx x1 x2) (N + triIdx x1 x2)
          (-(gTable.getD (triIdx x1 x2) 0).den : ℤ) (-(gTable.getD (triIdx x1 x2) 0).den : ℤ)
          (-(gTable.getD (triIdx x1 x2) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    have hle := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
      (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N + triIdx x1 x2, hi2⟩)).mp ⟨hr1', hr2'⟩
    have hz := (abs_nonneg _).trans hle
    simpa [hidx] using hz
  obtain ⟨sol, hsol_eq, hsol_len, hsol_feas, hsol_opt⟩ := lpMinimize_spec (2 * N) C obj hfeas hbdd
  refine ⟨sol.take N, by dsimp only [N, C, obj] at hsol_eq; rw [hsol_eq]; rfl,
    by rw [List.length_take, hsol_len]; exact min_eq_left (by omega), ?_⟩
  let v : Fin (2 * N) → ℝ := fun j ↦ (sol.getD j.1 0 : ℝ)
  have hv_sat : ∀ c ∈ C, (∑ j : Fin (2 * N), (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ) := by
    rw [← sat_system_iff_forall_mem]
    intro i
    have hi : ((LPFeasibility.matrix C (2 * N)).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin (2 * N) ↦ sol.getD j.1 0)) i ≤ (LPFeasibility.rhs C i : ℚ) := hsol_feas i
    have hq : (((LPFeasibility.matrix C (2 * N)).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin (2 * N) ↦ sol.getD j.1 0)) i : ℝ) ≤ (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hi
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct, v] using hq
  have hf_eq : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      triTableFn Φ (sol.take N) ((k : ℤ), (h : ℤ)) =
        v ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    rw [triTableFn_nat Φ (sol.take N) hk]
    have hidx : triIdx k h < N := triIdx_lt_triGridSize hk
    have htake : triIdx k h < (sol.take N).length := by
      rw [List.length_take, hsol_len]; exact lt_min hidx (by omega)
    rw [List.getD_eq_getElem _ _ htake, List.getElem_take]
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by rw [hsol_len]; omega)]
  have hloc : SatisfiesLocalMNaturalIneq (Φ : ℤ) (triTableFn Φ (sol.take N)) :=
    (sat_mnLocalRows_iff (Φ := Φ) (n := 2 * N) (by omega) v _ hf_eq).mp
      fun c hc ↦ hv_sat c (List.mem_append_left _ hc)
  rw [isInverseMNaturalOptimalL1_def]
  refine ⟨(isMNaturalConcave_iff_satisfiesLocalMNaturalIneq (Φ : ℤ) _).mpr hloc, fun f' hf' ↦ ?_⟩
  have hnorm_le : l1Dist (Φ : ℤ) (triTableFn Φ (sol.take N)) (triTableFn Φ gTable) ≤
      ∑ j : Fin (2 * N), (obj.getD j.1 0 : ℝ) * v j := by
    rw [l1Dist_def, sum_triangleGrid_eq_sum_gridPairs, hobj_formula v,
      sum_fin_triGridSize_eq_sum_gridPairs]
    refine list_sum_map_le (gridPairs Φ) _ _ fun p hp ↦ ?_
    have hkh : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
    simp only [hkh, ↓reduceDIte]
    rw [hf_eq p.1 p.2 hkh, triTableFn_nat Φ gTable hkh]
    have hi1 : triIdx p.1 p.2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N + triIdx p.1 p.2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
    have hr1 := hv_sat _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp,
      List.mem_cons_self⟩))
    have hr2 := hv_sat _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨triIdx p.1 p.2, hi1⟩ +
        ((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨N + triIdx p.1 p.2, hi2⟩ ≤
          (((gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin (2 * N), ((twoTermRow (2 * N) (triIdx p.1 p.2) (N + triIdx p.1 p.2)
          ((gTable.getD (triIdx p.1 p.2) 0).den : ℤ) (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ)
          (gTable.getD (triIdx p.1 p.2) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨triIdx p.1 p.2, hi1⟩ +
        ((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨N + triIdx p.1 p.2, hi2⟩ ≤
          ((-(gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin (2 * N), ((twoTermRow (2 * N) (triIdx p.1 p.2) (N + triIdx p.1 p.2)
          (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ)
          (-(gTable.getD (triIdx p.1 p.2) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    exact (sat_norm_pair_iff (gTable.getD (triIdx p.1 p.2) 0)
      (v ⟨triIdx p.1 p.2, hi1⟩) (v ⟨N + triIdx p.1 p.2, hi2⟩)).mp ⟨hr1', hr2'⟩
  let v' : Fin (2 * N) → ℝ := fun j ↦
    if j.1 < N then
      let kh := triCoord j.1
      f' ((kh.1 : ℤ), (kh.2 : ℤ))
    else
      let kh := triCoord (j.1 - N)
      |f' ((kh.1 : ℤ), (kh.2 : ℤ)) - (gTable.getD (j.1 - N) 0 : ℝ)|
  have hv'_f : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f' ((k : ℤ), (h : ℤ)) = v' ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
    simp [v', hlt, triCoord_triIdx]
  have hv'_feas : (LPFeasibility.matrix C (2 * N)).map (Int.cast : ℤ → ℝ) *ᵥ v' ≤
      fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    rw [sat_system_iff_forall_mem]
    intro c hc
    simp only [C, inverseMNL1System, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ((sat_mnLocalRows_iff (Φ := Φ) (n := 2 * N) (by omega) v' f' hv'_f).mpr
        ((isMNaturalConcave_iff_satisfiesLocalMNaturalIneq (Φ : ℤ) f').mp hf')) c hc
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + triIdx x1 x2 < 2 * N := by have := triIdx_lt_triGridSize hkh; omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v' ⟨triIdx x1 x2, hi1⟩ = f' ((x1 : ℤ), (x2 : ℤ)) := by
        simp [v', hlt1, triCoord_triIdx]
      have hv2 : v' ⟨N + triIdx x1 x2, hi2⟩ =
          |f' ((x1 : ℤ), (x2 : ℤ)) - (gTable.getD (triIdx x1 x2) 0 : ℝ)| := by
        simp [v', triCoord_triIdx]
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v' ⟨triIdx x1 x2, hi1⟩) (v' ⟨N + triIdx x1 x2, hi2⟩)).mpr (by rw [hv1, hv2])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.1
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.2
  have hopt_le := hsol_opt v' hv'_feas
  have hobj'_eq : (∑ j : Fin (2 * N), (obj.getD j.1 0 : ℝ) * v' j) =
      l1Dist (Φ : ℤ) f' (triTableFn Φ gTable) := by
    rw [hobj_formula v', sum_fin_triGridSize_eq_sum_gridPairs, l1Dist_def,
      sum_triangleGrid_eq_sum_gridPairs]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hkh : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
    simp [v', hkh, triCoord_triIdx, triTableFn_nat Φ gTable hkh]
  exact hnorm_le.trans (hopt_le.trans_eq hobj'_eq)

/-- **Theorem 3.5 ($\ell_\infty$-norm, Turing-machine polynomial-time optimality)**: for any
$\Phi \in \mathbb{Z}_{\ge 0}$ and rational table `gTable` of length $|T_\Phi|$,
`solveInverseMNLinf Φ gTable` returns a rational table `fTable` of length $|T_\Phi|$ whose decoded
function `triTableFn Φ fTable` solves `Inverse-M^\natural-concave-Function` for
`triTableFn Φ gTable` under the $\ell_\infty$-norm. -/
theorem solveInverseMNLinf_spec {Φ : ℕ} {gTable : List ℚ}
    (hlen : gTable.length = triGridSize Φ) :
    ∃ fTable : List ℚ,
      solveInverseMNLinf Φ gTable = some fTable ∧
      fTable.length = triGridSize Φ ∧
      IsInverseMNaturalOptimalLinf (Φ : ℤ) (triTableFn Φ gTable) (triTableFn Φ fTable) := by
  have hmin : min Φ gTable.length = Φ := min_eq_left ((lt_triGridSize Φ).le.trans_eq hlen.symm)
  rw [solveInverseMNLinf, hmin, solveInverseMNLinfCore]
  let N := triGridSize Φ
  let C := inverseMNLinfSystem Φ gTable
  let obj := inverseMNLinfObjVec Φ
  have hfeas : ∃ v : Fin (N + 1) → ℝ,
      (LPFeasibility.matrix C (N + 1)).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    let t0 := linfDist (Φ : ℤ) (fun _ ↦ 0) (triTableFn Φ gTable)
    let v : Fin (N + 1) → ℝ := fun j ↦ if j.1 < N then 0 else t0
    refine ⟨v, (sat_system_iff_forall_mem (N + 1) C v).mpr fun c hc ↦ ?_⟩
    simp only [C, inverseMNLinfSystem, List.mem_append] at hc
    rcases hc with hc | hc
    · refine ((sat_mnLocalRows_iff (Φ := Φ) (n := N + 1) (by omega) v (fun _ ↦ 0)
        fun k h hk ↦ by
          have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
          simp [v, hlt]).mpr ?_) c hc
      rw [satisfiesLocalMNaturalIneq_def]
      intro k h hk hh hkh; norm_num
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < N + 1 := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N < N + 1 := by omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v ⟨triIdx x1 x2, hi1⟩ = 0 := by simp [v, hlt1]
      have hv2 : v ⟨N, hi2⟩ = t0 := by simp [v]
      have hxmem : ((x1 : ℤ), (x2 : ℤ)) ∈ triangleGrid (Φ : ℤ) := by
        rw [mem_triangleGrid_iff]
        dsimp only
        exact ⟨Int.natCast_nonneg x1, Int.natCast_nonneg x2, by exact_mod_cast hkh⟩
      have hle : |v ⟨triIdx x1 x2, hi1⟩ - (gTable.getD (triIdx x1 x2) 0 : ℝ)| ≤ v ⟨N, hi2⟩ := by
        rw [hv1, hv2, ← triTableFn_nat Φ gTable hkh]
        exact abs_sub_le_linfDist (f := fun _ ↦ (0 : ℝ)) (g := triTableFn Φ gTable) hxmem
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N, hi2⟩)).mpr hle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.1
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.2
  have hobj_formula : ∀ w : Fin (N + 1) → ℝ,
      (∑ j : Fin (N + 1), (obj.getD j.1 0 : ℝ) * w j) = w ⟨N, by omega⟩ := fun w ↦ by
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin N, (obj.getD j.castSucc.1 0 : ℝ) * w j.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 < (List.replicate N (0 : ℤ)).length := by simp [j.2]
      have hget : obj.getD j.1 0 = 0 := by
        simp only [obj, inverseMNLinfObjVec]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
          List.getElem_replicate]
      change (obj.getD j.1 0 : ℝ) * w j.castSucc = 0
      rw [hget]; simp
    have hge : (List.replicate N (0 : ℤ)).length ≤ N := by simp
    have hlt : N < (List.replicate N (0 : ℤ) ++ [1]).length := by simp
    have hlast : obj.getD (Fin.last N).1 0 = 1 := by
      simp only [obj, inverseMNLinfObjVec, Fin.val_last]
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge]
      simp
    rw [h1, zero_add, hlast, Int.cast_one, one_mul]
    rfl
  have hbdd : BddBelow ((fun v : Fin (N + 1) → ℝ ↦
      ∑ j : Fin (N + 1), (obj.getD j.1 0 : ℝ) * v j) ''
      {v : Fin (N + 1) → ℝ | (LPFeasibility.matrix C (N + 1)).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ)}) := by
    refine ⟨0, fun r ⟨v, hv, hr⟩ ↦ ?_⟩
    dsimp only at hr
    rw [← hr, hobj_formula v]
    rw [Set.mem_ofPred_eq, sat_system_iff_forall_mem] at hv
    have h00 : (0, 0) ∈ gridPairs Φ := mem_gridPairs_iff.mpr (by omega)
    have h00' : 0 + 0 ≤ Φ := mem_gridPairs_iff.mp h00
    have hi1 : triIdx 0 0 < N + 1 := by have := triIdx_lt_triGridSize h00'; omega
    have hi2 : N < N + 1 := by omega
    have hr1 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(0, 0), h00,
      List.mem_cons_self⟩))
    have hr2 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(0, 0), h00,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨triIdx 0 0, hi1⟩ +
        ((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨N, hi2⟩ ≤
          (((gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin (N + 1), ((twoTermRow (N + 1) (triIdx 0 0) N
          ((gTable.getD (triIdx 0 0) 0).den : ℤ) (-(gTable.getD (triIdx 0 0) 0).den : ℤ)
          (gTable.getD (triIdx 0 0) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨triIdx 0 0, hi1⟩ +
        ((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨N, hi2⟩ ≤
          ((-(gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin (N + 1), ((twoTermRow (N + 1) (triIdx 0 0) N
          (-(gTable.getD (triIdx 0 0) 0).den : ℤ) (-(gTable.getD (triIdx 0 0) 0).den : ℤ)
          (-(gTable.getD (triIdx 0 0) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    have hle := (sat_norm_pair_iff (gTable.getD (triIdx 0 0) 0)
      (v ⟨triIdx 0 0, hi1⟩) (v ⟨N, hi2⟩)).mp ⟨hr1', hr2'⟩
    exact (abs_nonneg _).trans hle
  obtain ⟨sol, hsol_eq, hsol_len, hsol_feas, hsol_opt⟩ := lpMinimize_spec (N + 1) C obj hfeas hbdd
  refine ⟨sol.take N, by dsimp only [N, C, obj] at hsol_eq; rw [hsol_eq]; rfl,
    by rw [List.length_take, hsol_len]; exact min_eq_left (by omega), ?_⟩
  let v : Fin (N + 1) → ℝ := fun j ↦ (sol.getD j.1 0 : ℝ)
  have hv_sat : ∀ c ∈ C, (∑ j : Fin (N + 1), (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ) := by
    rw [← sat_system_iff_forall_mem]
    intro i
    have hi : ((LPFeasibility.matrix C (N + 1)).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin (N + 1) ↦ sol.getD j.1 0)) i ≤ (LPFeasibility.rhs C i : ℚ) := hsol_feas i
    have hq : (((LPFeasibility.matrix C (N + 1)).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin (N + 1) ↦ sol.getD j.1 0)) i : ℝ) ≤ (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hi
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct, v] using hq
  have hf_eq : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      triTableFn Φ (sol.take N) ((k : ℤ), (h : ℤ)) =
        v ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    rw [triTableFn_nat Φ (sol.take N) hk]
    have hidx : triIdx k h < N := triIdx_lt_triGridSize hk
    have htake : triIdx k h < (sol.take N).length := by
      rw [List.length_take, hsol_len]; exact lt_min hidx (by omega)
    rw [List.getD_eq_getElem _ _ htake, List.getElem_take]
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by rw [hsol_len]; omega)]
  have hloc : SatisfiesLocalMNaturalIneq (Φ : ℤ) (triTableFn Φ (sol.take N)) :=
    (sat_mnLocalRows_iff (Φ := Φ) (n := N + 1) (by omega) v _ hf_eq).mp
      fun c hc ↦ hv_sat c (List.mem_append_left _ hc)
  rw [isInverseMNaturalOptimalLinf_def]
  refine ⟨(isMNaturalConcave_iff_satisfiesLocalMNaturalIneq (Φ : ℤ) _).mpr hloc, fun f' hf' ↦ ?_⟩
  have hnorm_le : linfDist (Φ : ℤ) (triTableFn Φ (sol.take N)) (triTableFn Φ gTable) ≤
      ∑ j : Fin (N + 1), (obj.getD j.1 0 : ℝ) * v j := by
    rw [hobj_formula v, linfDist_le_iff (Int.natCast_nonneg Φ)]
    intro ⟨a, b⟩ hx
    rw [mem_triangleGrid_iff] at hx
    have hkh : a.toNat + b.toNat ≤ Φ := by omega
    have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hx.1
    have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hx.2.1
    rw [← ha', ← hb', hf_eq a.toNat b.toNat hkh, triTableFn_nat Φ gTable hkh]
    have hi1 : triIdx a.toNat b.toNat < N + 1 := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N < N + 1 := by omega
    have hr1 := hv_sat _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr hkh, List.mem_cons_self⟩))
    have hr2 := hv_sat _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr hkh,
        List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) *
          v ⟨triIdx a.toNat b.toNat, hi1⟩ +
        ((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) * v ⟨N, hi2⟩ ≤
          (((gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin (N + 1), ((twoTermRow (N + 1) (triIdx a.toNat b.toNat) N
          ((gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (gTable.getD (triIdx a.toNat b.toNat) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) *
          v ⟨triIdx a.toNat b.toNat, hi1⟩ +
        ((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) * v ⟨N, hi2⟩ ≤
          ((-(gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin (N + 1), ((twoTermRow (N + 1) (triIdx a.toNat b.toNat) N
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
        simpa [twoTermRow, N] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    exact (sat_norm_pair_iff (gTable.getD (triIdx a.toNat b.toNat) 0)
      (v ⟨triIdx a.toNat b.toNat, hi1⟩) (v ⟨N, hi2⟩)).mp ⟨hr1', hr2'⟩
  let t' := linfDist (Φ : ℤ) f' (triTableFn Φ gTable)
  let v' : Fin (N + 1) → ℝ := fun j ↦
    if j.1 < N then
      let kh := triCoord j.1
      f' ((kh.1 : ℤ), (kh.2 : ℤ))
    else t'
  have hv'_f : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f' ((k : ℤ), (h : ℤ)) = v' ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
    simp [v', hlt, triCoord_triIdx]
  have hv'_feas : (LPFeasibility.matrix C (N + 1)).map (Int.cast : ℤ → ℝ) *ᵥ v' ≤
      fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    rw [sat_system_iff_forall_mem]
    intro c hc
    simp only [C, inverseMNLinfSystem, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ((sat_mnLocalRows_iff (Φ := Φ) (n := N + 1) (by omega) v' f' hv'_f).mpr
        ((isMNaturalConcave_iff_satisfiesLocalMNaturalIneq (Φ : ℤ) f').mp hf')) c hc
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < N + 1 := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N < N + 1 := by omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v' ⟨triIdx x1 x2, hi1⟩ = f' ((x1 : ℤ), (x2 : ℤ)) := by
        simp [v', hlt1, triCoord_triIdx]
      have hv2 : v' ⟨N, hi2⟩ = t' := by simp [v']
      have hxmem : ((x1 : ℤ), (x2 : ℤ)) ∈ triangleGrid (Φ : ℤ) := by
        rw [mem_triangleGrid_iff]
        dsimp only
        exact ⟨Int.natCast_nonneg x1, Int.natCast_nonneg x2, by exact_mod_cast hkh⟩
      have hle : |v' ⟨triIdx x1 x2, hi1⟩ - (gTable.getD (triIdx x1 x2) 0 : ℝ)| ≤ v' ⟨N, hi2⟩ := by
        rw [hv1, hv2, ← triTableFn_nat Φ gTable hkh]
        exact abs_sub_le_linfDist hxmem
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v' ⟨triIdx x1 x2, hi1⟩) (v' ⟨N, hi2⟩)).mpr hle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.1
      · simpa only [twoTermRow, N] using (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.2
  have hopt_le := hsol_opt v' hv'_feas
  have hobj'_eq : (∑ j : Fin (N + 1), (obj.getD j.1 0 : ℝ) * v' j) = t' := by
    rw [hobj_formula v']
    simp [v']
  exact hnorm_le.trans (hopt_le.trans_eq hobj'_eq)

/-! ### Part 5: Polynomial-Time Certificates for Theorem 3.5 -/

@[local fun_prop]
lemma poly_triGridSize {α : Type} {encIn : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x ↦ triGridSize (m x)) encIn encUnary := by
  have heq : (fun x ↦ triGridSize (m x)) = fun x ↦ (m x + 1) * (m x + 2) / 2 := by
    funext x; exact triGridSize_def (m x)
  rw [heq]
  fun_prop

@[local fun_prop]
lemma poly_triIdx {α : Type} {encIn : α ↪ List Bool} {k h : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime (fun x ↦ triIdx (k x) (h x)) encIn encUnary := by
  have heq : (fun x ↦ triIdx (k x) (h x)) =
      fun x ↦ (k x + h x) * (k x + h x + 1) / 2 + k x := by
    funext x; exact triIdx_def (k x) (h x)
  rw [heq]
  fun_prop

@[local fun_prop]
lemma poly_gridPairs {α : Type} {encIn : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x ↦ gridPairs (m x)) encIn (encList (encPair encUnary encUnary)) := by
  unfold gridPairs
  fun_prop

@[local fun_prop]
lemma poly_mnRow4 {α : Type} {encIn : α ↪ List Bool} {n i1 i2 i3 i4 : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (h1 : ComputableInPolyTime i1 encIn encUnary)
    (h2 : ComputableInPolyTime i2 encIn encUnary)
    (h3 : ComputableInPolyTime i3 encIn encUnary)
    (h4 : ComputableInPolyTime i4 encIn encUnary) :
    ComputableInPolyTime (fun x ↦ mnRow4 (n x) (i1 x) (i2 x) (i3 x) (i4 x)) encIn
      encLinearInequality := by
  have heq : (fun x ↦ mnRow4 (n x) (i1 x) (i2 x) (i3 x) (i4 x)) =
      fun x ↦ LinearInequality.mk ((List.range (n x)).map fun j ↦
        ((if decide (j = i1 x) then (1 : ℤ) else 0) + (if decide (j = i2 x) then 1 else 0)) -
        (if decide (j = i3 x) then 1 else 0) - (if decide (j = i4 x) then 1 else 0)) 0 := by
    funext x; simp [mnRow4]
  rw [heq]
  fun_prop

@[local fun_prop]
lemma poly_twoTermRow {α : Type} {encIn : α ↪ List Bool} {n i1 i2 : α → ℕ}
    {c1 c2 b : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (h1 : ComputableInPolyTime i1 encIn encUnary)
    (h2 : ComputableInPolyTime i2 encIn encUnary)
    (hc1 : ComputableInPolyTime c1 encIn encIntBin)
    (hc2 : ComputableInPolyTime c2 encIn encIntBin)
    (hb : ComputableInPolyTime b encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ twoTermRow (n x) (i1 x) (i2 x) (c1 x) (c2 x) (b x)) encIn
      encLinearInequality := by
  have heq : (fun x ↦ twoTermRow (n x) (i1 x) (i2 x) (c1 x) (c2 x) (b x)) =
      fun x ↦ LinearInequality.mk ((List.range (n x)).map fun j ↦
        (if decide (j = i1 x) then c1 x else 0) + (if decide (j = i2 x) then c2 x else 0))
        (b x) := by
    funext x; simp [twoTermRow]
  rw [heq]
  fun_prop

lemma poly_hexRow {α : Type} {encIn : α ↪ List Bool} {n iF iD iP1 iP2 : α → ℕ}
    {s x1 x2 : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hF : ComputableInPolyTime iF encIn encUnary)
    (hD : ComputableInPolyTime iD encIn encUnary)
    (hP1 : ComputableInPolyTime iP1 encIn encUnary)
    (hP2 : ComputableInPolyTime iP2 encIn encUnary)
    (hs : ComputableInPolyTime s encIn encIntBin)
    (hx1 : ComputableInPolyTime x1 encIn encIntBin)
    (hx2 : ComputableInPolyTime x2 encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ hexRow (n x) (iF x) (iD x) (iP1 x) (iP2 x)
      (s x) (x1 x) (x2 x)) encIn encLinearInequality := by
  have heq : (fun x ↦ hexRow (n x) (iF x) (iD x) (iP1 x) (iP2 x) (s x) (x1 x) (x2 x)) =
      fun x ↦ LinearInequality.mk ((List.range (n x)).map fun j ↦
        (if decide (j = iF x) then s x else 0) + (if decide (j = iD x) then -s x else 0) +
        (if decide (j = iP1 x) then -(s x * x1 x) else 0) +
        (if decide (j = iP2 x) then -(s x * x2 x) else 0)) 0 := by
    funext x; simp [hexRow]
  rw [heq]
  fun_prop

@[local fun_prop]
lemma poly_mnLocalRows {α : Type} {encIn : α ↪ List Bool} {m n : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x ↦ mnLocalRows (m x) (n x)) encIn
      Cslib.Complexity.LPFeasibility.encSystem := by
  have heq : (fun x ↦ mnLocalRows (m x) (n x)) =
      fun x ↦ if decide (m x < 2) then []
        else (gridPairs (m x - 2)).flatMap fun kh ↦
          [mnRow4 (n x) (triIdx kh.1 kh.2) (triIdx (kh.1 + 1) (kh.2 + 1))
            (triIdx (kh.1 + 1) kh.2) (triIdx kh.1 (kh.2 + 1)),
           mnRow4 (n x) (triIdx kh.1 (kh.2 + 1)) (triIdx (kh.1 + 2) kh.2)
            (triIdx (kh.1 + 1) (kh.2 + 1)) (triIdx (kh.1 + 1) kh.2),
           mnRow4 (n x) (triIdx (kh.1 + 1) kh.2) (triIdx kh.1 (kh.2 + 2))
            (triIdx (kh.1 + 1) (kh.2 + 1)) (triIdx kh.1 (kh.2 + 1))] := by
    funext x; simp [mnLocalRows]
  rw [heq]
  fun_prop

@[local fun_prop]
lemma poly_lpMinimize' {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {C : α → List LinearInequality} {obj : α → List ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hC : ComputableInPolyTime C encIn Cslib.Complexity.LPFeasibility.encSystem)
    (hobj : ComputableInPolyTime obj encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ lpMinimize (n x) (C x) (obj x)) encIn
      (encOption (encList encRat)) :=
  computableInPolyTime_lpMinimize.comp ((hn.prod hC).prod hobj)

@[local fun_prop]
private lemma poly_inverseMNL1Core {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {gTable : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime gTable encIn (encList encRat)) :
    ComputableInPolyTime (fun x ↦ solveInverseMNL1Core (m x) (gTable x)) encIn
      (encOption (encList encRat)) := by
  unfold solveInverseMNL1Core inverseMNL1System inverseMNL1ObjVec
  fun_prop

@[local fun_prop]
private lemma poly_inverseMNLinfCore {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {gTable : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime gTable encIn (encList encRat)) :
    ComputableInPolyTime (fun x ↦ solveInverseMNLinfCore (m x) (gTable x)) encIn
      (encOption (encList encRat)) := by
  unfold solveInverseMNLinfCore inverseMNLinfSystem inverseMNLinfObjVec
  fun_prop

/-- **Theorem 3.5 ($\ell_1$-norm, multi-tape polynomial-time certificate)**:
`solveInverseMNL1` is computable in polynomial time on multi-tape Turing machines under binary
encoding of `Φ` and `gTable`. -/
theorem computableInPolyTime_solveInverseMNL1_multiTape :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List ℚ ↦ solveInverseMNL1 p.1 p.2)
      (encPair encNat (encList encRat)) (encOption (encList encRat)) := by
  have heq : (fun p : ℕ × List ℚ ↦ solveInverseMNL1 p.1 p.2) =
      fun p ↦ solveInverseMNL1Core (min p.2.length p.1) p.2 := by
    funext p; simp [solveInverseMNL1, min_comm]
  rw [heq]
  fun_prop

/-- **Theorem 3.5 ($\ell_1$-norm, multi-stack polynomial-time certificate)**:
`solveInverseMNL1` is computable in polynomial time under `Computability.ComputableInPolyTime`. -/
theorem computableInPolyTime_solveInverseMNL1 :
    _root_.Computability.ComputableInPolyTime
      (encPair encNat (encList encRat)) (encOption (encList encRat))
      (fun p : ℕ × List ℚ ↦ solveInverseMNL1 p.1 p.2) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    computableInPolyTime_solveInverseMNL1_multiTape

/-- **Theorem 3.5 ($\ell_\infty$-norm, multi-tape polynomial-time certificate)**:
`solveInverseMNLinf` is computable in polynomial time on multi-tape Turing machines under binary
encoding of `Φ` and `gTable`. -/
theorem computableInPolyTime_solveInverseMNLinf_multiTape :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List ℚ ↦ solveInverseMNLinf p.1 p.2)
      (encPair encNat (encList encRat)) (encOption (encList encRat)) := by
  have heq : (fun p : ℕ × List ℚ ↦ solveInverseMNLinf p.1 p.2) =
      fun p ↦ solveInverseMNLinfCore (min p.2.length p.1) p.2 := by
    funext p; simp [solveInverseMNLinf, min_comm]
  rw [heq]
  fun_prop

/-- **Theorem 3.5 ($\ell_\infty$-norm, multi-stack polynomial-time certificate)**:
`solveInverseMNLinf` is computable in polynomial time under `Computability.ComputableInPolyTime`.
-/
theorem computableInPolyTime_solveInverseMNLinf :
    _root_.Computability.ComputableInPolyTime
      (encPair encNat (encList encRat)) (encOption (encList encRat))
      (fun p : ℕ × List ℚ ↦ solveInverseMNLinf p.1 p.2) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    computableInPolyTime_solveInverseMNLinf_multiTape

end Papers.arxiv_2406_06152
