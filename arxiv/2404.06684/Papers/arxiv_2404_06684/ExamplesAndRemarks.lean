module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Beyond trees:
   the metric geometry of subsets of weighted Hamming cubes", arXiv:2404.06684 (v2),
   https://arxiv.org/abs/2404.06684, DOI: https://doi.org/10.1007/s00010-025-01254-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06684.Defs
public import Papers.arxiv_2404_06684.Background
public import Papers.arxiv_2404_06684.HammingDeterminants
public import Papers.arxiv_2404_06684.PolygonalEqualities
public import Papers.arxiv_2404_06684.MConstant
public import Papers.arxiv_2404_06684.WeightedTrees

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Supremal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples, Step Filtration of Polygonal Equalities, and Discrepancy Witnesses

This module formalizes the examples, counterexamples, step-filtration structure of polygonal
equalities in weighted Hamming cubes, non-tree 3D cube invariant verification, and verified
discrepancy witnesses for Ian Doust and Anthony Weston, *Beyond trees: the metric geometry of
subsets of weighted Hamming cubes*, `arXiv:2404.06684v2`, proved under standard Lean axioms:

1. **Zero-sum necessity and non-cube `ℓ¹` counterexamples**: explicit four-point cube witnesses
   with `ξ₁ ∉ F₀` (`∑ ξ₁ i x_i = 0`, `D_X ξ₁ ≠ 0`) and `ξ₂ ∉ F₀` (`⟪D_X ξ₂, ξ₂⟫ = 0`,
   `∑ ξ₂ i x_i ≠ 0`, `D_X ξ₂ ≠ 0`); the five-point non-cube `ℓ¹` example (`\label{Ex6.7}`)
   showing `ker(D_X) = span((1, -1, -1, 1, 0)^T) ≤ F₀(X)`, `ξ = (2, -2, -1, 0, 1)^T ∈ F₀(X)`
   with `∑ ξ_i x_i = 0`, `D_X ξ ≠ 0`, `⟪D_X ξ, ξ⟫ = -4`, and `rank(D_X) = 4 > 2 + 1`.
2. **Nonlinear `2`-polygonal locus on the 4-vertex star**: exact supremal exponent
   `wp(X) = log 3 / log 2 ∈ (1, 2)`, explicit parametric characterization of the `2`-isotropic
   zero-sum locus at `p = 2`, and non-closure under addition.
3. **Four-point `ℓ¹` counterexample (`\label{(1)&(3)}`) and discrepancy witnesses**: affine
   dependence together with `det(D_X) = -32 ≠ 0`, strict `1`-negative type, and
   `⟪D_X⁻¹ 1, 1⟫_ℝ = 1 / 2 ≠ 506 / 4727` (`arXiv:2404.06684v2`, `main.tex` line 1239), plus
   the `diag(1, 0)` counterexample to the singular cofactor-expansion step (`main.tex` lines
   838–841).
4. **Step filtration of polygonal-equality subsets `polyEqSubsets w p`**: characterization at
   `p = 1`, monotonicity, stability on `[1, δ]` for some `δ > 1`, dimension-one ultrametricity
   versus existence and least non-ultrametric collapse threshold `p_min > 1` for `2 ≤ n`, and
   the finite strictly increasing step filtration `1 = p₀ < p₁ < ⋯ < p_l`.
5. **Non-tree 3D cube invariant verification**: simultaneous verification of all main
   invariants on the affinely independent 4-point non-tree subset
   `{(0,0,0), (2,3,0), (2,0,5), (0,3,5)} ⊆ H_[2,3,5]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`):
* `main.tex` lines 838–841 (singular-matrix cofactor expansion step note).
* `main.tex` lines 1075–1101, 1129–1130 (Section 6 counterexamples and rank failure outside
  `H_W`).
* `main.tex` lines 1216–1300 (Section 7 remarks, `\label{(1)&(3)}`, and the step filtration on
  `polyEqSubsets`).

## Formalization notes

* `main.tex` line 1239 (`\label{(1)&(3)}`): for `X = {(0,0), (1,0), (1,2), (2,2)} ⊆ (ℝ^2, ‖·‖₁)`,
  `det(D_X) = -32`, `D_X⁻¹ 1 = (1/4, 0, 0, 1/4)^T`, and `⟪D_X⁻¹ 1, 1⟫_ℝ = 1 / 2` rather than
  `506 / 4727`. Strict `1`-negative type holds unchanged.
* `main.tex` lines 838–841: the singular-matrix Laplace expansion omits the entries `(D_X)_{i,j}`
  and does not vanish on arbitrary singular matrices (e.g., `diag(1, 0)` has `det = 0` and
  `cofSum = 1`).
* `main.tex` lines 1274–1294: the smallest non-ultrametric collapse threshold `p_min ∈ (1, ∞)` and
  strict `l ≥ 1` step filtration require `2 ≤ n`; for `n = 1` every subset of
  `weightedHammingCube w` is ultrametric and `polyEqSubsets w p = ∅` for all `p ≥ 1`.
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

private noncomputable def liftVec {X : Type*} {k : ℕ} (e : Fin k ≃ X) :
    (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ X where
  toFun v := WithLp.toLp 2 (fun x ↦ v (e.symm x))
  map_add' u v := by ext x; simp
  map_smul' c v := by ext x; simp
  invFun ξ i := ξ.ofLp (e i)
  left_inv v := by ext i; simp
  right_inv ξ := by ext x; simp

private lemma liftVec_mem_zeroSum_iff {X : Type*} [Fintype X] {k : ℕ} (e : Fin k ≃ X)
    (v : Fin k → ℝ) :
    liftVec e v ∈ EuclideanSpace.zeroSumSubmodule X ↔ ∑ i : Fin k, v i = 0 := by
  rw [EuclideanSpace.mem_zeroSumSubmodule_iff, ← e.sum_comp]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  simp [liftVec]

private lemma sum_liftVec_smul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {X : Set V} {k : ℕ} [Fintype X] (e : Fin k ≃ X) (v : Fin k → ℝ) :
    ∑ x : X, (liftVec e v).ofLp x • x.1 = ∑ i : Fin k, v i • (e i).1 := by
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [liftVec]

private lemma inner_pDistLin_liftVec {X : Type*} [PseudoMetricSpace X] [Fintype X] {k : ℕ}
    (e : Fin k ≃ X) (p : ℝ) (v : Fin k → ℝ) :
    ⟪Metric.pDistLin p X (liftVec e v), liftVec e v⟫_ℝ =
      ∑ i : Fin k, ∑ j : Fin k, Metric.distPow p (e i) (e j) * v i * v j := by
  rw [Metric.inner_pDistLin_self, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [liftVec]

private lemma pDistLin_one_liftVec_eq_zero_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {k : ℕ} (e : Fin k ≃ X) (v : Fin k → ℝ) :
    Metric.pDistLin 1 X (liftVec e v) = 0 ↔
      (Matrix.of fun i j : Fin k ↦ dist (e i) (e j)) *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hi := congrArg (fun ξ : EuclideanSpace ℝ X ↦ ξ.ofLp (e i)) h
    rw [Metric.ofLp_pDistLin_apply, PiLp.zero_apply, ← e.sum_comp] at hi
    simpa [Matrix.mulVec, dotProduct, Metric.distPow_one, liftVec] using hi
  · ext x
    rw [Metric.ofLp_pDistLin_apply, PiLp.zero_apply, ← e.sum_comp]
    have hi := congrFun h (e.symm x)
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    simpa [Matrix.mulVec, dotProduct, Metric.distPow_one, liftVec, hx] using hi

private lemma rank_distMatrix_eq_finrank_submatrix {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {k : ℕ} (e : Fin k ≃ X) :
    (Metric.distMatrix X).rank =
      (Matrix.of fun i j : Fin k ↦ dist (e i) (e j)).rank := by
  have hsub : (Metric.distMatrix X).submatrix e e =
      Matrix.of fun i j : Fin k ↦ dist (e i) (e j) := by
    ext i j
    rw [Matrix.submatrix_apply, Metric.distMatrix_apply, Matrix.of_apply]
  rw [← hsub, Matrix.rank_submatrix]

private lemma inv_distMatrix_allOnes_eq_liftVec {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] {k : ℕ} (e : Fin k ≃ X) {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : (Metric.distMatrix X).submatrix e e = D) (hdet : IsUnit D.det)
    {b : Fin k → ℝ} (hb : D *ᵥ b = 1) :
    Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X) = liftVec e b ∧
      ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ = ∑ i : Fin k, b i := by
  have hdetX : IsUnit (Metric.distMatrix X).det := by
    rwa [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hD]
  have hmulX : Metric.pDistLin 1 X (liftVec e b) = EuclideanSpace.allOnes X := by
    ext x
    rw [Metric.ofLp_pDistLin_apply, EuclideanSpace.ofLp_allOnes_apply, ← e.sum_comp]
    have hi := congrFun hb (e.symm x)
    have hDentry : ∀ j : Fin k, dist x (e j) = D (e.symm x) j := fun j ↦ by
      rw [← hD, Matrix.submatrix_apply, Metric.distMatrix_apply, e.apply_symm_apply]
    simpa [Matrix.mulVec, dotProduct, Metric.distPow_one, liftVec, hDentry] using hi
  have hinv : Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X) =
      liftVec e b := by
    rw [← hmulX, Metric.pDistLin_eq_toEuclideanLin, Metric.pDistMatrix_one]
    ext x
    change ((Metric.distMatrix X)⁻¹ *ᵥ ((Metric.distMatrix X) *ᵥ (liftVec e b).ofLp)) x =
      (liftVec e b).ofLp x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetX, Matrix.one_mulVec]
  refine ⟨hinv, ?_⟩
  rw [hinv, EuclideanSpace.inner_allOnes_right, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [liftVec]

private lemma inj_of_coords {k d : ℕ} (x : Fin k → PiLp 1 (fun _ : Fin d ↦ ℝ))
    (h : ∀ i j : Fin k, i ≠ j → ∃ c : Fin d, x i c ≠ x j c) : Function.Injective x :=
  fun i j hij ↦ not_ne_iff.mp fun hne ↦
    let ⟨c, hc⟩ := h i j hne; hc (congrArg (fun v ↦ v c) hij)

private noncomputable def equivOfInjectiveFin {α : Type*} {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (S : Set α) (hS : S = Set.range f) : Fin k ≃ S where
  toFun i := ⟨f i, by rw [hS]; exact Set.mem_range_self i⟩
  invFun p := Classical.choose (Set.mem_range.mp (by rw [← hS]; exact p.2))
  left_inv i := by
    dsimp only
    exact hf (Classical.choose_spec (Set.mem_range.mp
      (by rw [← hS]; exact (⟨f i, by rw [hS]; exact Set.mem_range_self i⟩ : S).2)))
  right_inv p := Subtype.ext (Classical.choose_spec (Set.mem_range.mp (by rw [← hS]; exact p.2)))

private lemma equivOfInjectiveFin_val {α : Type*} {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (S : Set α) (hS : S = Set.range f) (i : Fin k) :
    (equivOfInjectiveFin f hf S hS i).1 = f i := rfl

private lemma set_range_fin_four {α : Type*} (f : Fin 4 → α) :
    {f 0, f 1, f 2, f 3} = Set.range f := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩,
    by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩

private lemma set_range_fin_five {α : Type*} (f : Fin 5 → α) :
    {f 0, f 1, f 2, f 3, f 4} = Set.range f := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩,
    by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; norm_num; ring

/-! ### 1. Zero-Sum Necessity Counterexample (`main.tex` lines 1075–1082) -/

/-- Zero-sum necessity counterexample: on `X = {(0,0), (1,0), (0,2), (1,2)} ⊆ H_[1,2]`,
`ξ₁` corresponding to `![1, 0, 0, 0]` satisfies `ξ₁ ∉ F₀(X)` and `∑ p, ξ₁ p • p = 0`, yet
`D_X ξ₁ ≠ 0`; and `ξ₂` corresponding to `![1, -1, 0, 1]` satisfies `ξ₂ ∉ F₀(X)` and
`⟪D_X ξ₂, ξ₂⟫_ℝ = 0`, yet `∑ p, ξ₂ p • p ≠ 0` and `D_X ξ₂ ≠ 0`. -/
theorem zeroSum_necessity_counterexample :
    let w : Fin 2 → ℝ := ![1, 2]
    let x : Fin 4 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      ![WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![1, 0],
        WithLp.toLp 1 ![0, 2], WithLp.toLp 1 ![1, 2]]
    let X : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {x 0, x 1, x 2, x 3}
    let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ dist (x i) (x j)
    let ξ₁Vec : Fin 4 → ℝ := ![1, 0, 0, 0]
    let ξ₂Vec : Fin 4 → ℝ := ![1, -1, 0, 1]
    IsPosWeight w ∧ X ⊆ weightedHammingCube w ∧
      D = !![0, 1, 2, 3; 1, 0, 3, 2; 2, 3, 0, 1; 3, 2, 1, 0] ∧
      ∃ (e : Fin 4 ≃ X), (∀ i, (e i).1 = x i) ∧
        let ξ₁ : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ ξ₁Vec (e.symm p))
        let ξ₂ : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ ξ₂Vec (e.symm p))
        (ξ₁ ∉ EuclideanSpace.zeroSumSubmodule X ∧
          (∑ i : Fin 4, ξ₁Vec i • x i = 0) ∧
          (∑ p : X, ξ₁.ofLp p • p.1 = 0) ∧
          D *ᵥ ξ₁Vec ≠ 0 ∧
          Metric.pDistLin 1 X ξ₁ ≠ 0) ∧
        (ξ₂ ∉ EuclideanSpace.zeroSumSubmodule X ∧
          ⟪Metric.pDistLin 1 X ξ₂, ξ₂⟫_ℝ = 0 ∧
          (∑ i : Fin 4, ξ₂Vec i • x i ≠ 0) ∧
          (∑ p : X, ξ₂.ofLp p • p.1 ≠ 0) ∧
          D *ᵥ ξ₂Vec ≠ 0 ∧
          Metric.pDistLin 1 X ξ₂ ≠ 0) := by
  intro w x X D ξ₁Vec ξ₂Vec
  have hw : IsPosWeight w := isPosWeight_iff.mpr fun k ↦ by fin_cases k <;> norm_num [w]
  have hx_inj : Function.Injective x := inj_of_coords x fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;>
      solve | contradiction | (refine ⟨0, ?_⟩; norm_num [x]) | (refine ⟨1, ?_⟩; norm_num [x])
  have hX_range : X = Set.range x := set_range_fin_four x
  have hX_sub : X ⊆ weightedHammingCube w := by
    intro p hp; rw [mem_weightedHammingCube]; intro k
    rw [hX_range] at hp; rcases hp with ⟨i, rfl⟩
    fin_cases i <;> fin_cases k <;> simp [x, w]
  have hD_eq : D = !![(0 : ℝ), 1, 2, 3; 1, 0, 3, 2; 2, 3, 0, 1; 3, 2, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, x] <;> norm_num
  let e : Fin 4 ≃ X := equivOfInjectiveFin x hx_inj X hX_range
  have he_val : ∀ i, (e i).1 = x i := equivOfInjectiveFin_val x hx_inj X hX_range
  refine ⟨hw, hX_sub, hD_eq, e, he_val, ?_, ?_⟩
  · have h1_not : liftVec e ξ₁Vec ∉ EuclideanSpace.zeroSumSubmodule X := by
      rw [liftVec_mem_zeroSum_iff, Fin.sum_univ_four]; norm_num [ξ₁Vec]
    have h1_lin : ∑ i : Fin 4, ξ₁Vec i • x i = 0 := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_four, ξ₁Vec, x]
    have h1_lin_set : ∑ p : X, (liftVec e ξ₁Vec).ofLp p • p.1 = 0 := by
      rw [sum_liftVec_smul]; simpa [he_val] using h1_lin
    have h1_mul : D *ᵥ ξ₁Vec ≠ 0 := fun h0 ↦ by
      have hrow1 := congrFun h0 1
      simp [hD_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ξ₁Vec] at hrow1
    have h1_pDist : Metric.pDistLin 1 X (liftVec e ξ₁Vec) ≠ 0 := by
      rw [ne_eq, pDistLin_one_liftVec_eq_zero_iff]
      simpa [D, Subtype.dist_eq, he_val] using h1_mul
    exact ⟨h1_not, h1_lin, h1_lin_set, h1_mul, h1_pDist⟩
  · have h2_not : liftVec e ξ₂Vec ∉ EuclideanSpace.zeroSumSubmodule X := by
      rw [liftVec_mem_zeroSum_iff, Fin.sum_univ_four]; norm_num [ξ₂Vec]
    have h2_quad : ⟪Metric.pDistLin 1 X (liftVec e ξ₂Vec), liftVec e ξ₂Vec⟫_ℝ = 0 := by
      rw [inner_pDistLin_liftVec]
      simp only [Metric.distPow_one, Subtype.dist_eq, he_val]
      have hdist : ∀ i j, dist (x i) (x j) = D i j := fun _ _ ↦ rfl
      simp only [hdist, hD_eq, Fin.sum_univ_four, ξ₂Vec]; norm_num
    have h2_lin : ∑ i : Fin 4, ξ₂Vec i • x i ≠ 0 := fun h0 ↦ by
      have hk := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 1) h0
      simp [Fin.sum_univ_four, ξ₂Vec, x] at hk
    have h2_lin_set : ∑ p : X, (liftVec e ξ₂Vec).ofLp p • p.1 ≠ 0 := by
      rw [sum_liftVec_smul]; simpa [he_val] using h2_lin
    have h2_mul : D *ᵥ ξ₂Vec ≠ 0 := fun h0 ↦ by
      have hrow0 := congrFun h0 0
      simp [hD_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ξ₂Vec] at hrow0
      norm_num at hrow0
    have h2_pDist : Metric.pDistLin 1 X (liftVec e ξ₂Vec) ≠ 0 := by
      rw [ne_eq, pDistLin_one_liftVec_eq_zero_iff]
      simpa [D, Subtype.dist_eq, he_val] using h2_mul
    exact ⟨h2_not, h2_quad, h2_lin, h2_lin_set, h2_mul, h2_pDist⟩

/-! ### 2. Non-Cube `ℓ¹` Counterexample (`\label{Ex6.7}`, `main.tex` lines 1084–1092, 1129–1130) -/

private lemma nonCubeL1_mulVec_eq_zero_iff (v : Fin 5 → ℝ) :
    (!![(0 : ℝ), 1, 2, 3, 4; 1, 0, 3, 2, 3; 2, 3, 0, 1, 2;
        3, 2, 1, 0, 1; 4, 3, 2, 1, 0] : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ ({(![1, -1, -1, 1, 0] : Fin 5 → ℝ)} : Set (Fin 5 → ℝ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.zero_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    refine Submodule.mem_span_singleton.mpr ⟨v 0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp <;> linarith
  · rcases Submodule.mem_span_singleton.mp h with ⟨c, rfl⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- Non-cube `ℓ¹` counterexample (`\label{Ex6.7}`): on
`X = {(0,0), (1,0), (0,2), (1,2), (2,2)} ⊆ (ℝ^2, ‖·‖₁)`:
1. `X` is not contained in any weighted Hamming cube `weightedHammingCube w`.
2. `ker(D_X) = span ℝ {vec} ≤ F₀(X)` where `vec` corresponds to `(1, -1, -1, 1, 0)^T`.
3. `ξ` corresponding to `(2, -2, -1, 0, 1)^T` lies in `F₀(X)` and satisfies `∑ x, ξ x • x = 0`,
   yet `D_X ξ ≠ 0` and `⟪D_X ξ, ξ⟫_ℝ = -4 ≠ 0`.
4. `rank(D_X) = 4 > 2 + 1`. -/
theorem nonCubeL1_counterexample :
    let x : Fin 5 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      ![WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![1, 0], WithLp.toLp 1 ![0, 2],
        WithLp.toLp 1 ![1, 2], WithLp.toLp 1 ![2, 2]]
    let X : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {x 0, x 1, x 2, x 3, x 4}
    (¬ ∃ w : Fin 2 → ℝ, X ⊆ weightedHammingCube w) ∧
      ∃ (e : Fin 5 ≃ X), (∀ i, (e i).1 = x i) ∧
        let vec : EuclideanSpace ℝ X :=
          WithLp.toLp 2 (fun p ↦ (![1, -1, -1, 1, 0] : Fin 5 → ℝ) (e.symm p))
        let ξ : EuclideanSpace ℝ X :=
          WithLp.toLp 2 (fun p ↦ (![2, -2, -1, 0, 1] : Fin 5 → ℝ) (e.symm p))
        LinearMap.ker (Metric.pDistLin 1 X) = Submodule.span ℝ {vec} ∧
          LinearMap.ker (Metric.pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X ∧
          ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧
          (∑ p : X, ξ.ofLp p • p.1 = 0) ∧
          Metric.pDistLin 1 X ξ ≠ 0 ∧
          ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = -4 ∧
          ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ ≠ 0 ∧
          (Metric.distMatrix X).rank = 4 ∧
          2 + 1 < (Metric.distMatrix X).rank := by
  intro x X
  have hx_inj : Function.Injective x := inj_of_coords x fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;>
      solve | contradiction | (refine ⟨0, ?_⟩; norm_num [x]) | (refine ⟨1, ?_⟩; norm_num [x])
  have hX_range : X = Set.range x := set_range_fin_five x
  have hnot_cube : ¬ ∃ w : Fin 2 → ℝ, X ⊆ weightedHammingCube w := by
    rintro ⟨w, hw⟩
    have h1 := mem_weightedHammingCube.mp (hw (by simp [X, x] : x 1 ∈ X)) 0
    have h2 := mem_weightedHammingCube.mp (hw (by simp [X, x] : x 4 ∈ X)) 0
    simp [x] at h1 h2; linarith
  let D : Matrix (Fin 5) (Fin 5) ℝ :=
    !![(0 : ℝ), 1, 2, 3, 4; 1, 0, 3, 2, 3; 2, 3, 0, 1, 2; 3, 2, 1, 0, 1; 4, 3, 2, 1, 0]
  have hD_eq : (Matrix.of fun i j : Fin 5 ↦ dist (x i) (x j)) = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, x] <;> norm_num
  let e : Fin 5 ≃ X := equivOfInjectiveFin x hx_inj X hX_range
  have he_val : ∀ i, (e i).1 = x i := equivOfInjectiveFin_val x hx_inj X hX_range
  refine ⟨hnot_cube, e, he_val, ?_⟩
  let vec := liftVec e ![1, -1, -1, 1, 0]
  let ξ := liftVec e ![2, -2, -1, 0, 1]
  have hmat : (Matrix.of fun i j : Fin 5 ↦ dist (e i) (e j)) = D := by
    simpa only [Subtype.dist_eq, he_val] using hD_eq
  have hker_eq : LinearMap.ker (Metric.pDistLin 1 X) = Submodule.span ℝ {vec} := by
    ext η
    have hη_eq : η = liftVec e (fun i ↦ η.ofLp (e i)) := by ext p; simp [liftVec]
    rw [LinearMap.mem_ker, hη_eq, pDistLin_one_liftVec_eq_zero_iff, hmat,
      nonCubeL1_mulVec_eq_zero_iff, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    refine exists_congr fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · ext p; have hi := congrFun hc (e.symm p); simpa [vec, liftVec] using hi
    · ext i; have hp := congrArg (fun w : EuclideanSpace ℝ X ↦ w.ofLp (e i)) hc
      simpa [vec, liftVec] using hp
  have hker_le : LinearMap.ker (Metric.pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X := by
    rw [hker_eq, Submodule.span_le]; rintro _ rfl
    rw [SetLike.mem_coe, liftVec_mem_zeroSum_iff, Fin.sum_univ_five]; norm_num
  have hξ_mem : ξ ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [liftVec_mem_zeroSum_iff, Fin.sum_univ_five]; norm_num
  have hξ_lin : ∑ p : X, ξ.ofLp p • p.1 = 0 := by
    rw [sum_liftVec_smul]; simp_rw [he_val]
    ext k; fin_cases k <;> simp [x, Fin.sum_univ_five]
  have hξ_mul_ne : D *ᵥ (![2, -2, -1, 0, 1] : Fin 5 → ℝ) ≠ 0 := fun h0 ↦ by
    have hrow1 := congrFun h0 1
    simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hrow1
  have hξ_pDist_ne : Metric.pDistLin 1 X ξ ≠ 0 := by
    rw [ne_eq, pDistLin_one_liftVec_eq_zero_iff, hmat]; exact hξ_mul_ne
  have hξ_quad : ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = -4 := by
    rw [inner_pDistLin_liftVec]
    have hdist : ∀ i j : Fin 5, Metric.distPow 1 (e i) (e j) = D i j := fun i j ↦ by
      rw [Metric.distPow_one, Subtype.dist_eq, he_val i, he_val j, ← hD_eq, Matrix.of_apply]
    simp only [hdist, D, Fin.sum_univ_five]; norm_num
  have hrank : (Metric.distMatrix X).rank = 4 := by
    rw [rank_distMatrix_eq_finrank_submatrix e, hmat]
    have hkerD : LinearMap.ker D.mulVecLin =
        Submodule.span ℝ ({(![1, -1, -1, 1, 0] : Fin 5 → ℝ)} : Set (Fin 5 → ℝ)) := by
      ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact nonCubeL1_mulVec_eq_zero_iff v
    have hfin_ker : Module.finrank ℝ (LinearMap.ker D.mulVecLin) = 1 := by
      rw [hkerD, finrank_span_singleton fun h0 ↦ by have := congrFun h0 0; norm_num at this]
    have hr := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [← Matrix.rank, Module.finrank_fin_fun, hfin_ker] at hr; omega
  exact ⟨hker_eq, hker_le, hξ_mem, hξ_lin, hξ_pDist_ne, hξ_quad,
    by change ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ ≠ 0; rw [hξ_quad]; norm_num, hrank, by omega⟩

/-! ### 3. Nonlinear `2`-Polygonal Locus on the 4-Vertex Star (`main.tex` lines 1094–1101) -/

/-- Enumerated vertices `(0,0,0), (1,0,0), (0,1,0), (0,0,1)` of the 4-vertex star in `H_3`. -/
def fourStarPts : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  ![WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![1, 0, 0],
    WithLp.toLp 1 ![0, 1, 0], WithLp.toLp 1 ![0, 0, 1]]

theorem fourStarPts_def :
    fourStarPts =
      ![WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![1, 0, 0],
        WithLp.toLp 1 ![0, 1, 0], WithLp.toLp 1 ![0, 0, 1]] := by rfl

/-- The 4-vertex star `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)} ⊆ H_3`. -/
def fourStarSet : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![1, 0, 0],
    WithLp.toLp 1 ![0, 1, 0], WithLp.toLp 1 ![0, 0, 1]}

theorem fourStarSet_def :
    fourStarSet =
      {WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![1, 0, 0],
        WithLp.toLp 1 ![0, 1, 0], WithLp.toLp 1 ![0, 0, 1]} := by rfl

private lemma fourStarPts_injective : Function.Injective fourStarPts :=
  inj_of_coords fourStarPts fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;>
      solve | contradiction | (refine ⟨0, ?_⟩; norm_num [fourStarPts_def]) |
        (refine ⟨1, ?_⟩; norm_num [fourStarPts_def]) |
        (refine ⟨2, ?_⟩; norm_num [fourStarPts_def])

private lemma fourStarSet_eq_range : fourStarSet = Set.range fourStarPts := by
  rw [fourStarSet_def, ← set_range_fin_four fourStarPts]
  simp [fourStarPts_def]

/-- `fourStarSet` is contained in `hammingCube 3`. -/
theorem fourStarSet_subset_hammingCube : fourStarSet ⊆ hammingCube 3 := by
  intro x hx; rw [mem_hammingCube]; intro k
  rw [fourStarSet_eq_range] at hx; rcases hx with ⟨i, rfl⟩
  fin_cases i <;> fin_cases k <;> simp [fourStarPts_def]

private lemma fourStar_dist_eq (i j : Fin 4) :
    dist (fourStarPts i) (fourStarPts j) =
      (!![(0 : ℝ), 1, 1, 1; 1, 0, 2, 2; 1, 2, 0, 2; 1, 2, 2, 0] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.dist_eq_of_L1, Fin.sum_univ_three, Real.dist_eq, fourStarPts_def] <;> norm_num

private lemma fourStar_distPow_eq (p : ℝ) (i j : Fin 4) :
    Metric.distPow p (fourStarPts i) (fourStarPts j) =
      if i = j then 0 else if i = 0 ∨ j = 0 then 1 else (2 : ℝ) ^ p := by
  fin_cases i <;> fin_cases j
  all_goals first
    | (simp [Metric.distPow_self]; done)
    | (rw [Metric.distPow_of_dist_ne_zero (by rw [fourStar_dist_eq]; norm_num),
         fourStar_dist_eq]; simp)

private lemma fourStar_quad_formula (p : ℝ) {ξ : Fin 4 → ℝ} (hξ : ∑ i : Fin 4, ξ i = 0) :
    ∑ i : Fin 4, ∑ j : Fin 4,
        Metric.distPow p (fourStarPts i) (fourStarPts j) * ξ i * ξ j =
      ((2 : ℝ) ^ p - 2) * (ξ 1 + ξ 2 + ξ 3) ^ 2 -
        (2 : ℝ) ^ p * (ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2) := by
  have hξ0 : ξ 0 = -(ξ 1 + ξ 2 + ξ 3) := by rw [Fin.sum_univ_four] at hξ; linarith
  simp_rw [fourStar_distPow_eq]
  simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq, or_self, or_true, true_or,
    zero_mul, add_zero, zero_add, one_mul, hξ0]
  ring

private lemma two_rpow_log3_div_log2 : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2, Real.exp_log (by norm_num)]

/-- Exact supremal `p`-negative type of the 4-vertex star `fourStarSet`:
`wp(fourStarSet) = ENNReal.ofReal (Real.log 3 / Real.log 2)`, with
`1 < (wp(fourStarSet)).toReal < 2`. -/
theorem fourStar_supremalPNegativeType :
    Metric.supremalPNegativeType fourStarSet = ENNReal.ofReal (Real.log 3 / Real.log 2) ∧
      1 < (Metric.supremalPNegativeType fourStarSet).toReal ∧
      (Metric.supremalPNegativeType fourStarSet).toReal < 2 := by
  let e : Fin 4 ≃ fourStarSet :=
    equivOfInjectiveFin fourStarPts fourStarPts_injective fourStarSet fourStarSet_eq_range
  have he_val : ∀ i, (e i).1 = fourStarPts i :=
    equivOfInjectiveFin_val fourStarPts fourStarPts_injective fourStarSet fourStarSet_eq_range
  let _ : Fintype fourStarSet := Fintype.ofEquiv (Fin 4) e
  let p₀ : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_gt : 1 < p₀ := by
    dsimp only [p₀]; rw [lt_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hp₀_lt : p₀ < 2 := by
    dsimp only [p₀]; rw [div_lt_iff₀ hlog2_pos]
    have h2 : 2 * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h2]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hdp_eq : ∀ p (i j : Fin 4),
      Metric.distPow p (e i) (e j) = Metric.distPow p (fourStarPts i) (fourStarPts j) :=
    fun p i j ↦ by simp [Metric.distPow_def, Subtype.dist_eq, he_val]
  have hnot_gt : ∀ p : ℝ, p₀ < p → ¬ Metric.IsPNegativeType p fourStarSet := by
    intro p hp hpneg
    have hlt := (p_neg_type_iff_enumerated e).mp hpneg ![-3, 1, 1, 1]
      (by simp [Fin.sum_univ_four]; norm_num)
    have h2p : (3 : ℝ) < (2 : ℝ) ^ p :=
      two_rpow_log3_div_log2 ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
    have hq := fourStar_quad_formula p (ξ := ![-3, 1, 1, 1]) (by simp [Fin.sum_univ_four]; norm_num)
    simp_rw [hdp_eq] at hlt; rw [hq] at hlt; norm_num at hlt; linarith
  have hp₀_nt : Metric.IsPNegativeType p₀ fourStarSet := by
    rw [p_neg_type_iff_enumerated e]; intro ξ hξ; simp_rw [hdp_eq]
    rw [fourStar_quad_formula p₀ hξ, two_rpow_log3_div_log2]
    nlinarith [sq_nonneg (ξ 1 - ξ 2), sq_nonneg (ξ 2 - ξ 3), sq_nonneg (ξ 3 - ξ 1)]
  have hwp_le : Metric.supremalPNegativeType fourStarSet ≤ ENNReal.ofReal p₀ := by
    by_contra! hlt
    by_cases htop : Metric.supremalPNegativeType fourStarSet = ⊤
    · exact hnot_gt 2 hp₀_lt
        (Metric.isPNegativeType_of_lt_supremalPNegativeType (by norm_num) (by rw [htop]; simp))
    · have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀_gt
      have hpos : (Metric.supremalPNegativeType fourStarSet).toReal > 0 :=
        ENNReal.toReal_pos (lt_trans (ENNReal.ofReal_pos.mpr hp₀_pos) hlt).ne' htop
      have hp₀_lt_real : p₀ < (Metric.supremalPNegativeType fourStarSet).toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hpos]
        simpa [Metric.ofReal_toReal_supremalPNegativeType htop] using hlt
      let q : ℝ := (p₀ + (Metric.supremalPNegativeType fourStarSet).toReal) / 2
      have hq_pos : 0 < q := by dsimp only [q]; linarith
      have hq_lt : ENNReal.ofReal q < Metric.supremalPNegativeType fourStarSet := by
        rw [← Metric.ofReal_toReal_supremalPNegativeType htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by dsimp only [q]; linarith)
      exact hnot_gt q (by dsimp only [q]; linarith)
        (Metric.isPNegativeType_of_lt_supremalPNegativeType hq_pos.le hq_lt)
  have hwp : Metric.supremalPNegativeType fourStarSet = ENNReal.ofReal p₀ :=
    le_antisymm hwp_le (Metric.le_supremalPNegativeType_of_isPNegativeType hp₀_nt)
  refine ⟨hwp, ?_, ?_⟩ <;> rw [hwp, ENNReal.toReal_ofReal (by linarith)] <;> assumption

private lemma fourStar_inner_pDistLin_two_eq {X : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} [Fintype X]
    (e : Fin 4 ≃ X) (he_val : ∀ i, (e i).1 = fourStarPts i)
    {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ =
      -2 * ((ξ.ofLp (e 3) - (ξ.ofLp (e 1) + ξ.ofLp (e 2))) ^ 2 -
        4 * (ξ.ofLp (e 1) * ξ.ofLp (e 2))) := by
  let v : Fin 4 → ℝ := fun i ↦ ξ.ofLp (e i)
  have hξ_eq : ξ = liftVec e v := by ext p; simp [v, liftVec]
  have hsum : ∑ i : Fin 4, v i = 0 := (liftVec_mem_zeroSum_iff e v).mp (hξ_eq ▸ hξ)
  conv_lhs => rw [hξ_eq, inner_pDistLin_liftVec]
  have hdp : ∀ i j : Fin 4, Metric.distPow 2 (e i) (e j) =
      Metric.distPow 2 (fourStarPts i) (fourStarPts j) := fun i j ↦ by
    simp [Metric.distPow_def, Subtype.dist_eq, he_val]
  simp_rw [hdp]
  rw [fourStar_quad_formula 2 hsum]
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  simp only [v, h22]
  ring

/-- Explicit parametric characterization and non-additivity of the `2`-polygonal zero-sum locus
on the 4-vertex star `X = {(0,0,0), (1,0,0), (0,1,0), (0,0,1)} ⊆ H_3`:
1. `ξ ∈ F₀(X) ∧ ⟪D_{X,2} ξ, ξ⟫_ℝ = 0` holds iff `∃ s t, 0 ≤ s * t` with `ξ` equal to
   `(-2s - 2t ± 2√(st), s, t, s + t ∓ 2√(st))`.
2. `{ξ ∈ F₀(X) | ⟪D_{X,2} ξ, ξ⟫_ℝ = 0}` is not closed under addition (witnessed by
   `(-2, 1, 0, 1)` and `(-2, 0, 1, 1)`, whose sum `(-4, 1, 1, 2)` has pairing `8 ≠ 0`) and hence
   is not a linear subspace. -/
theorem fourStar_two_polygonal_locus :
    let X : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
      {WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![1, 0, 0],
        WithLp.toLp 1 ![0, 1, 0], WithLp.toLp 1 ![0, 0, 1]}
    let L : Set (EuclideanSpace ℝ X) :=
      {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = 0}
    ∃ (e : Fin 4 ≃ X), (∀ i, (e i).1 = fourStarPts i) ∧
      (∀ ξ : EuclideanSpace ℝ X, ξ ∈ L ↔
        ∃ s t : ℝ, 0 ≤ s * t ∧
          ((ξ.ofLp (e 0) = -2 * s - 2 * t + 2 * Real.sqrt (s * t) ∧
            ξ.ofLp (e 1) = s ∧ ξ.ofLp (e 2) = t ∧
            ξ.ofLp (e 3) = s + t - 2 * Real.sqrt (s * t)) ∨
           (ξ.ofLp (e 0) = -2 * s - 2 * t - 2 * Real.sqrt (s * t) ∧
            ξ.ofLp (e 1) = s ∧ ξ.ofLp (e 2) = t ∧
            ξ.ofLp (e 3) = s + t + 2 * Real.sqrt (s * t)))) ∧
      let ξₐ : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ (![-2, 1, 0, 1] : Fin 4 → ℝ) (e.symm p))
      let ξb : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ (![-2, 0, 1, 1] : Fin 4 → ℝ) (e.symm p))
      ξₐ ∈ L ∧ ξb ∈ L ∧
        ⟪Metric.pDistLin 2 X (ξₐ + ξb), ξₐ + ξb⟫_ℝ = 8 ∧
        (ξₐ + ξb) ∉ L ∧
        ¬ ∃ S : Submodule ℝ (EuclideanSpace ℝ X), (S : Set _) = L := by
  intro X L
  have hX_eq : X = fourStarSet := by rw [fourStarSet_def]
  have hX_range : X = Set.range fourStarPts := hX_eq ▸ fourStarSet_eq_range
  let e : Fin 4 ≃ X := equivOfInjectiveFin fourStarPts fourStarPts_injective X hX_range
  have he_val : ∀ i, (e i).1 = fourStarPts i :=
    equivOfInjectiveFin_val fourStarPts fourStarPts_injective X hX_range
  have hchar : ∀ ξ : EuclideanSpace ℝ X, ξ ∈ L ↔
      ∃ s t : ℝ, 0 ≤ s * t ∧
        ((ξ.ofLp (e 0) = -2 * s - 2 * t + 2 * Real.sqrt (s * t) ∧
          ξ.ofLp (e 1) = s ∧ ξ.ofLp (e 2) = t ∧
          ξ.ofLp (e 3) = s + t - 2 * Real.sqrt (s * t)) ∨
         (ξ.ofLp (e 0) = -2 * s - 2 * t - 2 * Real.sqrt (s * t) ∧
          ξ.ofLp (e 1) = s ∧ ξ.ofLp (e 2) = t ∧
          ξ.ofLp (e 3) = s + t + 2 * Real.sqrt (s * t))) := by
    intro ξ
    have hzero_iff : ξ ∈ EuclideanSpace.zeroSumSubmodule X ↔
        ξ.ofLp (e 0) + ξ.ofLp (e 1) + ξ.ofLp (e 2) + ξ.ofLp (e 3) = 0 := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff, ← e.sum_comp, Fin.sum_univ_four]
    constructor
    · rintro ⟨hmem, hq⟩
      rw [fourStar_inner_pDistLin_two_eq e he_val hmem] at hq
      have hst : 0 ≤ ξ.ofLp (e 1) * ξ.ofLp (e 2) := by
        nlinarith [sq_nonneg (ξ.ofLp (e 3) - (ξ.ofLp (e 1) + ξ.ofLp (e 2)))]
      have hsq2 : (ξ.ofLp (e 3) - (ξ.ofLp (e 1) + ξ.ofLp (e 2))) ^ 2 =
          (2 * Real.sqrt (ξ.ofLp (e 1) * ξ.ofLp (e 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hst]; linarith
      have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) + ξ.ofLp (e 2) + ξ.ofLp (e 3) = 0 :=
        hzero_iff.mp hmem
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with heq | heq
      · refine ⟨ξ.ofLp (e 1), ξ.ofLp (e 2), hst, Or.inr ⟨?_, rfl, rfl, ?_⟩⟩ <;> linarith
      · refine ⟨ξ.ofLp (e 1), ξ.ofLp (e 2), hst, Or.inl ⟨?_, rfl, rfl, ?_⟩⟩ <;> linarith
    · rintro ⟨s, t, hst, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩ <;>
      · have hmem : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
          hzero_iff.mpr (by rw [h0, h1, h2, h3]; ring)
        refine ⟨hmem, ?_⟩
        rw [fourStar_inner_pDistLin_two_eq e he_val hmem, h1, h2, h3]
        nlinarith [Real.sq_sqrt hst]
  let ξₐ : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ (![-2, 1, 0, 1] : Fin 4 → ℝ) (e.symm p))
  let ξb : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ (![-2, 0, 1, 1] : Fin 4 → ℝ) (e.symm p))
  have ha : ξₐ ∈ L := (hchar ξₐ).mpr ⟨1, 0, by norm_num, Or.inl (by simp [ξₐ])⟩
  have hb : ξb ∈ L := (hchar ξb).mpr ⟨0, 1, by norm_num, Or.inl (by simp [ξb])⟩
  have hsum_mem : ξₐ + ξb ∈ EuclideanSpace.zeroSumSubmodule X :=
    (EuclideanSpace.zeroSumSubmodule X).add_mem ha.1 hb.1
  have hsum_val : ⟪Metric.pDistLin 2 X (ξₐ + ξb), ξₐ + ξb⟫_ℝ = 8 := by
    rw [fourStar_inner_pDistLin_two_eq e he_val hsum_mem]; simp [ξₐ, ξb]; norm_num
  have hnot_mem : (ξₐ + ξb) ∉ L := fun h ↦ by linarith [h.2, hsum_val]
  refine ⟨e, he_val, hchar, ha, hb, hsum_val, hnot_mem, ?_⟩
  rintro ⟨S, hS⟩
  have haS : ξₐ ∈ S := by rw [← SetLike.mem_coe, hS]; exact ha
  have hbS : ξb ∈ S := by rw [← SetLike.mem_coe, hS]; exact hb
  exact hnot_mem (hS ▸ S.add_mem haS hbS)

/-! ### 4. Four-Point `ℓ¹` Counterexample (`\label{(1)&(3)}`) and Verified Discrepancy Witnesses -/

/-- Four-point `ℓ¹` counterexample (`\label{(1)&(3)}`) and verified inverse-sum calculation
(`506 / 4727` vs exact `1 / 2`): for `X = {(0,0), (1,0), (1,2), (2,2)} ⊆ (ℝ^2, ‖·‖₁)`:
`X` is affinely dependent, yet `det(D_X) = -32` is invertible, `D_X⁻¹ 1` corresponds to
`(1/4, 0, 0, 1/4)^T`, `⟪D_X⁻¹ 1, 1⟫_ℝ = 1 / 2 ≠ 506 / 4727`, and `X` has strict `1`-negative
type. -/
theorem fourPointL1_counterexample :
    let x : Fin 4 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      ![WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![1, 0],
        WithLp.toLp 1 ![1, 2], WithLp.toLp 1 ![2, 2]]
    let X : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {x 0, x 1, x 2, x 3}
    ∃ (e : Fin 4 ≃ X), (∀ i, (e i).1 = x i) ∧
      (Metric.distMatrix X).submatrix e e =
        !![0, 1, 3, 4; 1, 0, 2, 3; 3, 2, 0, 1; 4, 3, 1, 0] ∧
      ¬ AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin 2 ↦ ℝ)) ∧
      (Metric.distMatrix X).det = -32 ∧
      IsUnit (Metric.distMatrix X).det ∧
      Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X) =
        WithLp.toLp 2 (fun p ↦ (![1 / 4, 0, 0, 1 / 4] : Fin 4 → ℝ) (e.symm p)) ∧
      ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ = 1 / 2 ∧
      ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ ≠ 506 / 4727 ∧
      Metric.IsStrictPNegativeType 1 X := by
  intro x X
  have hx_inj : Function.Injective x := inj_of_coords x fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;>
      solve | contradiction | (refine ⟨0, ?_⟩; norm_num [x]) | (refine ⟨1, ?_⟩; norm_num [x])
  have hX_range : X = Set.range x := set_range_fin_four x
  let e : Fin 4 ≃ X := equivOfInjectiveFin x hx_inj X hX_range
  have he_val : ∀ i, (e i).1 = x i := equivOfInjectiveFin_val x hx_inj X hX_range
  let D : Matrix (Fin 4) (Fin 4) ℝ := !![(0 : ℝ), 1, 3, 4; 1, 0, 2, 3; 3, 2, 0, 1; 4, 3, 1, 0]
  have hD : (Metric.distMatrix X).submatrix e e = D := by
    ext i j; simp only [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq, he_val]
    fin_cases i <;> fin_cases j <;>
      simp [D, PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, x] <;> norm_num
  have hnot_aff : ¬ AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
    rw [← Metric.affineDepSubmodule_eq_bot_iff_affineIndependent, ← ne_eq, Submodule.ne_bot_iff]
    refine ⟨liftVec e ![1, -1, -1, 1], ?_, fun h0 ↦ by
      have := congrArg (fun ξ : EuclideanSpace ℝ X ↦ ξ.ofLp (e 0)) h0
      simp [liftVec] at this⟩
    rw [Metric.mem_affineDepSubmodule, sum_liftVec_smul]
    refine ⟨by rw [← e.sum_comp]; simp [liftVec, Fin.sum_univ_four], ?_⟩
    simp_rw [he_val]
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, x]; norm_num
  have hD_det : D.det = -32 := by
    rw [det_fin_four, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three]
    simp [D, Fin.succAbove]; norm_num
  have hdetX : (Metric.distMatrix X).det = -32 := by
    rw [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hD, hD_det]
  have hdet_unit : IsUnit (Metric.distMatrix X).det := by rw [hdetX, isUnit_iff_ne_zero]; norm_num
  have hD_unit : IsUnit D.det := by rw [hD_det, isUnit_iff_ne_zero]; norm_num
  have hDb : D *ᵥ (![1 / 4, 0, 0, 1 / 4] : Fin 4 → ℝ) = 1 := by
    ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  obtain ⟨hinv_vec, hinv_inner⟩ := inv_distMatrix_allOnes_eq_liftVec e hD hD_unit hDb
  have hinner_val : ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ = 1 / 2 := by
    rw [hinv_inner, Fin.sum_univ_four]; norm_num
  have hstrict : Metric.IsStrictPNegativeType 1 X := by
    have : Nontrivial X := ⟨⟨e 0, e 1, e.injective.ne Fin.zero_ne_one⟩⟩
    exact (isUnit_det_distMatrix_iff_isStrictPNegativeType_set_piLp X).mp hdet_unit
  exact ⟨e, he_val, hD, hnot_aff, hdetX, hdet_unit, hinv_vec, hinner_val,
    by rw [hinner_val]; norm_num, hstrict⟩

/-- Singular-matrix row-cofactor expansion counterexample: for `A = diag(1, 0)`,
`det(A) = 0`, yet the row-1 signed minor sum `∑ j, (-1)^(1 + j) det(A_{1|j}) = 1 ≠ 0` and
`cofSum A = 1 ≠ 0`. -/
theorem singularDiag2_cofactor_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    A.det = 0 ∧
      (∑ j : Fin 2, (-1 : ℝ) ^ (1 + (j : ℕ)) * (A.submatrix (1 : Fin 2).succAbove j.succAbove).det)
        = 1 ∧
      (∑ j : Fin 2, (-1 : ℝ) ^ (1 + (j : ℕ)) * (A.submatrix (1 : Fin 2).succAbove j.succAbove).det)
        ≠ 0 ∧
      cofSum A = 1 ∧
      cofSum A ≠ 0 := by
  intro A
  have hdet0 : A.det = 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hrow1 : (∑ j : Fin 2,
      (-1 : ℝ) ^ (1 + (j : ℕ)) * (A.submatrix (1 : Fin 2).succAbove j.succAbove).det) = 1 := by
    rw [Fin.sum_univ_two]; simp [A]
  have hcof : cofSum A = 1 := by
    rw [cofSum_eq_sum_submatrix_det, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]
  exact ⟨hdet0, hrow1, by rw [hrow1]; norm_num, hcof, by rw [hcof]; norm_num⟩

/-! ### 5. Step Filtration of Polygonal-Equality Subsets in Weighted Hamming Cubes -/

/-- The family `polyEqSubsets w p` (`\mathcal{X}_p`) of subsets of `weightedHammingCube w` that
admit a nontrivial `p`-polygonal equality (`\label{S:Examples}`). -/
def polyEqSubsets {n : ℕ} (w : Fin n → ℝ) (p : ℝ) : Set (Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :=
  {X | X ⊆ weightedHammingCube w ∧ Metric.HasNontrivialPolygonalEquality p X}

theorem polyEqSubsets_def {n : ℕ} (w : Fin n → ℝ) (p : ℝ) :
    polyEqSubsets w p =
      {X | X ⊆ weightedHammingCube w ∧ Metric.HasNontrivialPolygonalEquality p X} := by rfl

@[simp, grind =]
theorem mem_polyEqSubsets {n : ℕ} {w : Fin n → ℝ} {p : ℝ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} :
    X ∈ polyEqSubsets w p ↔
      X ⊆ weightedHammingCube w ∧ Metric.HasNontrivialPolygonalEquality p X := by rfl

/-- `polyEqSubsets w p` is finite since `weightedHammingCube w` is finite. -/
theorem finite_polyEqSubsets {n : ℕ} (w : Fin n → ℝ) (p : ℝ) : (polyEqSubsets w p).Finite :=
  (finite_weightedHammingCube w).finite_subsets.subset fun _ h ↦ h.1

/-- At `p = 1` with positive weights `w`, `polyEqSubsets w 1` consists precisely of the affinely
dependent subsets of `weightedHammingCube w`. -/
theorem polyEqSubsets_one_eq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    polyEqSubsets w 1 =
      {X | X ⊆ weightedHammingCube w ∧
        ¬ AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))} := by
  ext X
  simp only [mem_polyEqSubsets, Set.mem_ofPred_eq]
  refine and_congr_right fun hX ↦ ?_
  rw [← not_not (a := Metric.HasNontrivialPolygonalEquality 1 X),
    ← strictPNegativeType_iff_not_hasNontrivialPolygonalEquality]
  by_cases hnt : Nontrivial X
  · rw [isStrictPNegativeType_one_iff_affineIndependent hw hX]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact iff_of_false (not_not.mpr (Metric.isStrictPNegativeType_of_subsingleton 1))
      (not_not.mpr (affineIndependent_of_subsingleton _ _))

/-- Monotonicity of `polyEqSubsets w`: for `0 ≤ p ≤ q`, `polyEqSubsets w p ⊆ polyEqSubsets w q`. -/
theorem polyEqSubsets_mono {n : ℕ} (w : Fin n → ℝ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    polyEqSubsets w p ⊆ polyEqSubsets w q := by
  intro X hX
  rw [mem_polyEqSubsets] at hX ⊢
  refine ⟨hX.1, ?_⟩
  let _ : Finite X := (finite_of_subset_weightedHammingCube hX.1).to_subtype
  have hp_mem := (Metric.mem_setOf_hasNontrivialPolygonalEquality_iff (X := X) hp).mp hX.2
  rw [Metric.mem_setOf_hasNontrivialPolygonalEquality_iff (X := X) (le_trans hp hpq)]
  exact hp_mem.trans (ENNReal.ofReal_le_ofReal hpq)

/-- Stability near `1`: for any weight vector `w : Fin n → ℝ`, there exists `δ > 1` such that
`polyEqSubsets w p = polyEqSubsets w 1` for all `p ∈ [1, δ]`. -/
theorem exists_gt_one_polyEqSubsets_eq_one {n : ℕ} (w : Fin n → ℝ) :
    ∃ δ > 1, ∀ p ∈ Set.Icc (1 : ℝ) δ, polyEqSubsets w p = polyEqSubsets w 1 := by
  classical
  let Sset : Set (Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :=
    {X | X ⊆ weightedHammingCube w ∧ X ∉ polyEqSubsets w 1}
  have hS_fin : Sset.Finite := (finite_weightedHammingCube w).finite_subsets.subset fun _ h ↦ h.1
  let S := hS_fin.toFinset
  have hδ_each : ∀ X : S, ∃ δX : ℝ, 1 < δX ∧
      ∀ p : ℝ, 0 ≤ p → p < δX → Metric.IsStrictPNegativeType p X.1 := by
    rintro ⟨X, hX⟩
    have hXS : X ∈ Sset := hS_fin.mem_toFinset.mp hX
    have hstrict1 : Metric.IsStrictPNegativeType 1 X := by
      rw [strictPNegativeType_iff_not_hasNontrivialPolygonalEquality]
      exact fun hpol ↦ hXS.2 (mem_polyEqSubsets.mpr ⟨hXS.1, hpol⟩)
    let _ : Finite X := (finite_of_subset_weightedHammingCube hXS.1).to_subtype
    obtain ⟨ε, hε, hopen⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_setOf_isStrictPNegativeType X) 1 hstrict1
    refine ⟨1 + ε / 2, by linarith, fun p hp0 hp_lt ↦ ?_⟩
    have h1ε : Metric.IsStrictPNegativeType (1 + ε / 2) X := by
      apply hopen
      rw [Metric.mem_ball, Real.dist_eq, show (1 + ε / 2 : ℝ) - 1 = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith
    exact h1ε.isPNegativeType.isStrictPNegativeType_of_lt hp0 hp_lt
  choose δX hδX_gt hδX_strict using hδ_each
  by_cases hne : S.Nonempty
  · let _ : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    let m : ℝ := (Finset.univ : Finset S).inf' Finset.univ_nonempty δX
    have hm_gt : 1 < m := by
      dsimp only [m]; rw [Finset.lt_inf'_iff]; exact fun X _ ↦ hδX_gt X
    refine ⟨(1 + m) / 2, by linarith, fun p ⟨hp1, hpδ⟩ ↦
      subset_antisymm ?_ (polyEqSubsets_mono w zero_le_one hp1)⟩
    intro X hXp
    by_cases hX1 : X ∈ polyEqSubsets w 1
    · exact hX1
    · exfalso
      have hXS : X ∈ S := hS_fin.mem_toFinset.mpr ⟨(mem_polyEqSubsets.mp hXp).1, hX1⟩
      have hm_le : m ≤ δX ⟨X, hXS⟩ :=
        Finset.inf'_le (s := (Finset.univ : Finset S)) δX (Finset.mem_univ _)
      exact (strictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp
        (hδX_strict ⟨X, hXS⟩ p (by linarith) (by linarith))) (mem_polyEqSubsets.mp hXp).2
  · refine ⟨2, by norm_num, fun p ⟨hp1, _⟩ ↦
      subset_antisymm ?_ (polyEqSubsets_mono w zero_le_one hp1)⟩
    intro X hXp; by_contra hX1
    exact hne ⟨X, hS_fin.mem_toFinset.mpr ⟨(mem_polyEqSubsets.mp hXp).1, hX1⟩⟩

/-- In dimension `n = 1`, every subset of `weightedHammingCube w` has at most `2` points and is
therefore an ultrametric space. -/
theorem isUltrametricDist_of_subset_weightedHammingCube_dim_one {w : Fin 1 → ℝ}
    {X : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) :
    IsUltrametricDist X := by
  refine ⟨fun x y z ↦ ?_⟩
  rcases mem_weightedHammingCube.mp (hX x.2) 0 with hx | hx <;>
    rcases mem_weightedHammingCube.mp (hX y.2) 0 with hy | hy <;>
    rcases mem_weightedHammingCube.mp (hX z.2) 0 with hz | hz
  all_goals first
    | (have hxy : x = y := Subtype.ext (by ext k; fin_cases k; exact hx.trans hy.symm)
       subst hxy; simp)
    | (have hxz : x = z := Subtype.ext (by ext k; fin_cases k; exact hx.trans hz.symm)
       subst hxz; simp [dist_comm])
    | (have hyz : y = z := Subtype.ext (by ext k; fin_cases k; exact hy.trans hz.symm)
       subst hyz; simp)

/-- Dimension-one counterexample showing `2 ≤ n` is needed for the non-ultrametric collapse
threshold and strict `l ≥ 1` filtration (`main.tex` lines 1274–1294): for `w = ![1] : Fin 1 → ℝ`,
`IsPosWeight w` and `Nontrivial (weightedHammingCube w)` hold, yet every subset is ultrametric,
`polyEqSubsets w p = ∅` for all `p ≥ 1`, no least `p_min > 1` exists, and no `l ≥ 1` strict
filtration exists. -/
theorem dim_one_polyEqSubsets_counterexample :
    let w : Fin 1 → ℝ := ![1]
    IsPosWeight w ∧
      Nontrivial (weightedHammingCube w) ∧
      (∀ p : ℝ, 1 ≤ p → polyEqSubsets w p = ∅) ∧
      (¬ ∃ X ⊆ weightedHammingCube w, ¬ IsUltrametricDist X) ∧
      (¬ ∃ p_min : ℝ, IsLeast {p : ℝ | 1 < p ∧ ∀ X ⊆ weightedHammingCube w,
        ¬ IsUltrametricDist X → X ∈ polyEqSubsets w p} p_min) ∧
      (¬ ∃ (l : ℕ) (p : Fin (l + 1) → ℝ), 1 ≤ l ∧ p 0 = 1 ∧ StrictMono p ∧
        StrictMono (fun k : Fin (l + 1) ↦ polyEqSubsets w (p k))) := by
  intro w
  have hw : IsPosWeight w := isPosWeight_iff.mpr fun k ↦ by fin_cases k; norm_num [w]
  have hx0 : (0 : PiLp 1 (fun _ : Fin 1 ↦ ℝ)) ∈ weightedHammingCube w :=
    mem_weightedHammingCube.mpr fun _ ↦ Or.inl rfl
  have hx1 : WithLp.toLp 1 (![1] : Fin 1 → ℝ) ∈ weightedHammingCube w :=
    mem_weightedHammingCube.mpr fun k ↦ by fin_cases k; exact Or.inr rfl
  have hne01 : (0 : PiLp 1 (fun _ : Fin 1 ↦ ℝ)) ≠ WithLp.toLp 1 (![1] : Fin 1 → ℝ) := fun h ↦ by
    have hk := congrArg (fun v : PiLp 1 (fun _ : Fin 1 ↦ ℝ) ↦ v 0) h
    norm_num at hk
  have hnt : Nontrivial (weightedHammingCube w) := ⟨⟨⟨0, hx0⟩, ⟨_, hx1⟩, fun h ↦
    hne01 (congrArg Subtype.val h)⟩⟩
  have hempty : ∀ p : ℝ, 1 ≤ p → polyEqSubsets w p = ∅ := by
    intro p hp
    ext X
    simp only [Set.mem_empty_iff_false, iff_false, mem_polyEqSubsets, not_and]
    intro hX
    let _ : IsUltrametricDist X := isUltrametricDist_of_subset_weightedHammingCube_dim_one hX
    exact strictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp
      (Metric.isStrictPNegativeType_of_isUltrametricDist (zero_le_one.trans hp))
  have hno_nu : ¬ ∃ X ⊆ weightedHammingCube w, ¬ IsUltrametricDist X := by
    rintro ⟨X, hX, hnu⟩
    exact hnu (isUltrametricDist_of_subset_weightedHammingCube_dim_one hX)
  have hno_least : ¬ ∃ p_min : ℝ, IsLeast {p : ℝ | 1 < p ∧ ∀ X ⊆ weightedHammingCube w,
      ¬ IsUltrametricDist X → X ∈ polyEqSubsets w p} p_min := by
    rintro ⟨p_min, ⟨hp1, _⟩, hlb⟩
    have hmid : (1 + p_min) / 2 ∈ {p : ℝ | 1 < p ∧ ∀ X ⊆ weightedHammingCube w,
        ¬ IsUltrametricDist X → X ∈ polyEqSubsets w p} :=
      ⟨by linarith, fun X hX hnu ↦ False.elim (hnu
        (isUltrametricDist_of_subset_weightedHammingCube_dim_one hX))⟩
    linarith [hlb hmid]
  have hno_filt : ¬ ∃ (l : ℕ) (p : Fin (l + 1) → ℝ), 1 ≤ l ∧ p 0 = 1 ∧ StrictMono p ∧
      StrictMono (fun k : Fin (l + 1) ↦ polyEqSubsets w (p k)) := by
    rintro ⟨l, p, hl, hp0, hp_mono, hfilt⟩
    rcases l with _ | m
    · omega
    · have h1_lt : (1 : ℝ) < p 1 := by
        rw [← hp0]
        exact hp_mono Fin.zero_lt_one
      have hsub := hfilt Fin.zero_lt_one
      dsimp only at hsub
      rw [hempty (p 0) (by linarith), hempty (p 1) (by linarith)] at hsub
      exact lt_irrefl (∅ : Set (Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)))) hsub
  exact ⟨hw, hnt, hempty, hno_nu, hno_least, hno_filt⟩

/-- When `2 ≤ n` and `IsPosWeight w`, the 3-point path `{0, w 0 • e₀, w 0 • e₀ + w 1 • e₁}` is
an affinely independent, non-ultrametric subset of `weightedHammingCube w`. -/
theorem exists_nonUltrametric_subset_weightedHammingCube {n : ℕ} (hn : 2 ≤ n)
    {w : Fin n → ℝ} (hw : IsPosWeight w) :
    ∃ X ⊆ weightedHammingCube w, ¬ IsUltrametricDist X ∧
      AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let x0 : PiLp 1 (fun _ : Fin n ↦ ℝ) := 0
  let x1 : PiLp 1 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 1 (fun k ↦ if k = i0 then w i0 else 0)
  let x2 : PiLp 1 (fun _ : Fin n ↦ ℝ) :=
    WithLp.toLp 1 (fun k ↦ if k = i0 ∨ k = i1 then w k else 0)
  let X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) := {x0, x1, x2}
  have hX_sub : X ⊆ weightedHammingCube w := by
    intro x hx; rw [mem_weightedHammingCube]; intro k
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp only [x1]; split_ifs with h
      · exact Or.inr (h ▸ rfl)
      · exact Or.inl rfl
    · simp only [x2]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hx0_mem : x0 ∈ X := Set.mem_insert _ _
  have hx1_mem : x1 ∈ X := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hx2_mem : x2 ∈ X := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd01 : dist (⟨x0, hx0_mem⟩ : X) ⟨x1, hx1_mem⟩ = w i0 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
    have hterm : ∀ k : Fin n, dist (x0 k) (x1 k) = if k = i0 then w i0 else 0 := fun k ↦ by
      by_cases hk : k = i0
      · simp [x0, x1, hk, Real.dist_eq, abs_of_pos (hw.pos i0)]
      · simp [x0, x1, hk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hd12 : dist (⟨x1, hx1_mem⟩ : X) ⟨x2, hx2_mem⟩ = w i1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
    have hterm : ∀ k : Fin n, dist (x1 k) (x2 k) = if k = i1 then w i1 else 0 := fun k ↦ by
      by_cases hk1 : k = i1
      · simp [x1, x2, hk1, hi01.symm, Real.dist_eq, abs_of_pos (hw.pos i1)]
      · by_cases hk0 : k = i0 <;> simp [x1, x2, hk0, hk1, hi01]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hd02 : dist (⟨x0, hx0_mem⟩ : X) ⟨x2, hx2_mem⟩ = w i0 + w i1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
    have hterm : ∀ k : Fin n,
        dist (x0 k) (x2 k) = (if k = i0 then w i0 else 0) + (if k = i1 then w i1 else 0) :=
      fun k ↦ by
        by_cases hk0 : k = i0
        · simp [x0, x2, hk0, hi01, Real.dist_eq, abs_of_pos (hw.pos i0)]
        · by_cases hk1 : k = i1
          · simp [x0, x2, hk1, hi01.symm, Real.dist_eq, abs_of_pos (hw.pos i1)]
          · simp [x0, x2, hk0, hk1]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnot_ultra : ¬ IsUltrametricDist X := fun hU ↦ by
    have htri := hU.dist_triangle_max ⟨x0, hx0_mem⟩ ⟨x1, hx1_mem⟩ ⟨x2, hx2_mem⟩
    rw [hd02, hd01, hd12] at htri
    rcases max_cases (w i0) (w i1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hw.pos i0, hw.pos i1]
  have hpts_inj : Function.Injective ![x0, x1, x2] := inj_of_coords ![x0, x1, x2] fun a b hne ↦ by
    fin_cases a <;> fin_cases b <;>
      solve | contradiction |
        (refine ⟨i0, ?_⟩; simp [x0, x1, x2, hi01, hw.ne_zero i0, (hw.ne_zero i0).symm]) |
        (refine ⟨i1, ?_⟩; simp [x0, x1, x2, hi01.symm, hw.ne_zero i1, (hw.ne_zero i1).symm])
  have hX_eq : X = Set.range ![x0, x1, x2] := by
    ext z; simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun h ↦ by
      rcases h with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩,
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  let e : Fin 3 ≃ X := equivOfInjectiveFin ![x0, x1, x2] hpts_inj X hX_eq
  have he_val : ∀ i, (e i).1 = ![x0, x1, x2] i :=
    equivOfInjectiveFin_val ![x0, x1, x2] hpts_inj X hX_eq
  have haff_pts : AffineIndependent ℝ ![x0, x1, x2] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![x0, x1, x2] 0,
      Fintype.linearIndependent_iff]
    intro g hg i
    have hsum0 := congrArg (fun v : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ v i0) hg
    have hsum1 := congrArg (fun v : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ v i1) hg
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      vsub_eq_sub] at hsum0 hsum1
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
      by ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      rw [huniv, Finset.sum_pair (by decide)] at hsum1; dsimp only at hsum1
      have h10 : (![x0, x1, x2] 1 - ![x0, x1, x2] 0).ofLp i1 = 0 := by simp [x0, x1, hi01.symm]
      have h20 : (![x0, x1, x2] 2 - ![x0, x1, x2] 0).ofLp i1 = w i1 := by simp [x0, x2]
      rw [h10, h20, mul_zero, zero_add] at hsum1
      exact (mul_eq_zero.mp hsum1).resolve_right (hw.ne_zero i1)
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      rw [huniv, Finset.sum_pair (by decide)] at hsum0; dsimp only at hsum0
      have h10 : (![x0, x1, x2] 1 - ![x0, x1, x2] 0).ofLp i0 = w i0 := by simp [x0, x1]
      have h20 : (![x0, x1, x2] 2 - ![x0, x1, x2] 0).ofLp i0 = w i0 := by simp [x0, x2]
      rw [h10, h20, hg2, zero_mul, add_zero] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_right (hw.ne_zero i0)
    rcases i with ⟨i, hi⟩; fin_cases i
    · contradiction
    · exact hg1
    · exact hg2
  have haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
    rw [← affineIndependent_equiv e]; simpa [Function.comp_def, he_val] using haff_pts
  exact ⟨X, hX_sub, hnot_ultra, haff⟩

private lemma one_lt_supremal_toReal_of_nonUltrametric {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    (hnu : ¬ IsUltrametricDist X)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    1 < (Metric.supremalPNegativeType X).toReal := by
  have _ : Nontrivial X := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnu (Metric.isUltrametricDist_of_supremalPNegativeType_eq_top
      (Metric.supremalPNegativeType_of_subsingleton X))
  have hstrict : Metric.IsStrictPNegativeType 1 X :=
    (isStrictPNegativeType_one_iff_affineIndependent hw hX).mpr haff
  have htop : Metric.supremalPNegativeType X ≠ ⊤ :=
    fun h ↦ hnu (supremal_eq_top_iff_ultrametric.mp h)
  let _ : Finite X := (finite_of_subset_weightedHammingCube hX).to_subtype
  have hlt : (1 : ℝ≥0∞) < Metric.supremalPNegativeType X := by
    simpa only [ENNReal.ofReal_one] using
      (Metric.isStrictPNegativeType_iff_lt_supremalPNegativeType zero_le_one).mp hstrict
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hlt

private lemma mem_polyEqSubsets_iff_supremal_toReal_le {n : ℕ} {w : Fin n → ℝ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    (hnu : ¬ IsUltrametricDist X) {t : ℝ} (ht : 0 ≤ t) :
    X ∈ polyEqSubsets w t ↔ (Metric.supremalPNegativeType X).toReal ≤ t := by
  let _ : Finite X := (finite_of_subset_weightedHammingCube hX).to_subtype
  have htop : Metric.supremalPNegativeType X ≠ ⊤ :=
    fun h ↦ hnu (supremal_eq_top_iff_ultrametric.mp h)
  have hle := Metric.mem_setOf_hasNontrivialPolygonalEquality_iff (X := X) ht
  rw [← Metric.ofReal_toReal_supremalPNegativeType htop, ENNReal.ofReal_le_ofReal_iff ht] at hle
  rw [mem_polyEqSubsets, and_iff_right hX]
  exact hle

private lemma polyEqSubsets_eq_of_iff {n : ℕ} {w : Fin n → ℝ} {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hiff : ∀ X ⊆ weightedHammingCube w, ¬ IsUltrametricDist X →
      ((Metric.supremalPNegativeType X).toReal ≤ r ↔
        (Metric.supremalPNegativeType X).toReal ≤ t)) :
    polyEqSubsets w r = polyEqSubsets w t := by
  ext X; by_cases hX : X ⊆ weightedHammingCube w
  · by_cases hU : IsUltrametricDist X
    · have hnot : ∀ s, 0 ≤ s → X ∉ polyEqSubsets w s := fun s hs hmem ↦
        (strictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp
          (Metric.isStrictPNegativeType_of_isUltrametricDist hs)) (mem_polyEqSubsets.mp hmem).2
      exact iff_of_false (hnot r hr) (hnot t ht)
    · rw [mem_polyEqSubsets_iff_supremal_toReal_le hX hU hr,
        mem_polyEqSubsets_iff_supremal_toReal_le hX hU ht]
      exact hiff X hX hU
  · simp [mem_polyEqSubsets, hX]

/-- Smallest non-ultrametric collapse threshold: when `2 ≤ n` and `IsPosWeight w`, there exists a
least `p_min > 1` (attained as `(Metric.supremalPNegativeType X).toReal` for some non-ultrametric
`X ⊆ weightedHammingCube w`) such that every non-ultrametric subset of `weightedHammingCube w`
belongs to `polyEqSubsets w p_min`. -/
theorem exists_least_nonUltrametric_threshold {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : IsPosWeight w) :
    ∃ p_min : ℝ, 1 < p_min ∧
      (∃ X ⊆ weightedHammingCube w,
        ¬ IsUltrametricDist X ∧ p_min = (Metric.supremalPNegativeType X).toReal) ∧
      IsLeast {p : ℝ | 1 < p ∧ ∀ X ⊆ weightedHammingCube w,
        ¬ IsUltrametricDist X → X ∈ polyEqSubsets w p} p_min := by
  classical
  let Unon : Set (Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :=
    {X | X ⊆ weightedHammingCube w ∧ ¬ IsUltrametricDist X}
  have hUnon_fin : Unon.Finite :=
    (finite_weightedHammingCube w).finite_subsets.subset fun _ h ↦ h.1
  let F : Finset (Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) := hUnon_fin.toFinset
  obtain ⟨X₀, hX₀_sub, hX₀_nu, hX₀_aff⟩ :=
    exists_nonUltrametric_subset_weightedHammingCube hn hw
  let wp : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) → ℝ :=
    fun X ↦ (Metric.supremalPNegativeType X).toReal
  let W : Finset ℝ := F.image wp
  have hW_ne : W.Nonempty := ⟨wp X₀, Finset.mem_image_of_mem _ (hUnon_fin.mem_toFinset.mpr
    ⟨hX₀_sub, hX₀_nu⟩)⟩
  let p_min : ℝ := W.max' hW_ne
  obtain ⟨Xmax, hXmax_F, hXmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem W hW_ne)
  have hXmax_U : Xmax ∈ Unon := hUnon_fin.mem_toFinset.mp hXmax_F
  have hX₀_toReal : 1 < wp X₀ :=
    one_lt_supremal_toReal_of_nonUltrametric hw hX₀_sub hX₀_nu hX₀_aff
  have hp_min_gt : 1 < p_min := lt_of_lt_of_le hX₀_toReal
    (Finset.le_max' W _ (Finset.mem_image_of_mem _ (hUnon_fin.mem_toFinset.mpr ⟨hX₀_sub, hX₀_nu⟩)))
  have hmem_all : ∀ X ⊆ weightedHammingCube w, ¬ IsUltrametricDist X →
      X ∈ polyEqSubsets w p_min := fun X hX_sub hX_nu ↦
    (mem_polyEqSubsets_iff_supremal_toReal_le hX_sub hX_nu (by linarith)).mpr
      (Finset.le_max' W _ (Finset.mem_image_of_mem _ (hUnon_fin.mem_toFinset.mpr ⟨hX_sub, hX_nu⟩)))
  have hleast : IsLeast {p : ℝ | 1 < p ∧ ∀ X ⊆ weightedHammingCube w,
      ¬ IsUltrametricDist X → X ∈ polyEqSubsets w p} p_min := by
    refine ⟨⟨hp_min_gt, hmem_all⟩, fun p ⟨hp1, hp_all⟩ ↦ ?_⟩
    have hle := (mem_polyEqSubsets_iff_supremal_toReal_le hXmax_U.1 hXmax_U.2 (by linarith)).mp
      (hp_all Xmax hXmax_U.1 hXmax_U.2)
    simpa [p_min, ← hXmax_eq, wp] using hle
  exact ⟨p_min, hp_min_gt, ⟨Xmax, hXmax_U.1, hXmax_U.2, hXmax_eq.symm⟩, hleast⟩

/-- Full step filtration of polygonal-equality subsets: for `2 ≤ n` and `IsPosWeight w`, there
exist `l ≥ 1` and strictly increasing `1 = p₀ < p₁ < ⋯ < p_l` such that `polyEqSubsets w` is
constant on each `[p_k, p_{k+1})` and on `[p_l, ∞)` and strictly increasing along
`k ↦ polyEqSubsets w (p k)`. -/
theorem polyEqSubsets_step_filtration {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : IsPosWeight w) :
    ∃ (l : ℕ) (p : Fin (l + 1) → ℝ),
      1 ≤ l ∧ p 0 = 1 ∧ StrictMono p ∧
      (∀ k : Fin l, ∀ r ∈ Set.Ico (p k.castSucc) (p k.succ),
        polyEqSubsets w r = polyEqSubsets w (p k.castSucc)) ∧
      (∀ r ∈ Set.Ici (p (Fin.last l)),
        polyEqSubsets w r = polyEqSubsets w (p (Fin.last l))) ∧
      StrictMono (fun k : Fin (l + 1) ↦ polyEqSubsets w (p k)) := by
  classical
  let Unon : Set (Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :=
    {X | X ⊆ weightedHammingCube w ∧ ¬ IsUltrametricDist X}
  have hUnon_fin : Unon.Finite :=
    (finite_weightedHammingCube w).finite_subsets.subset fun _ h ↦ h.1
  let wp : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) → ℝ :=
    fun X ↦ (Metric.supremalPNegativeType X).toReal
  let Sset : Set ℝ := insert (1 : ℝ) (wp '' Unon)
  have hS_fin : Sset.Finite := (hUnon_fin.image wp).insert 1
  let S : Finset ℝ := hS_fin.toFinset
  have hmem_S : ∀ r : ℝ, r ∈ S ↔ r = 1 ∨ ∃ X ∈ Unon, wp X = r := fun r ↦ by
    rw [hS_fin.mem_toFinset]; rfl
  have h1_mem_S : (1 : ℝ) ∈ S := (hmem_S 1).mpr (Or.inl rfl)
  have hge_one : ∀ r ∈ S, 1 ≤ r := by
    intro r hr; rcases (hmem_S r).mp hr with rfl | ⟨X, ⟨_, hX_nu⟩, rfl⟩
    · exact le_rfl
    · have hX_nt1 : (1 : ℝ≥0∞) ≤ Metric.supremalPNegativeType X := by
        simpa only [ENNReal.ofReal_one] using
          Metric.le_supremalPNegativeType_of_isPNegativeType (isPNegativeType_one_subset_piLp X)
      have hX_fin_top : Metric.supremalPNegativeType X ≠ ⊤ :=
        fun htop ↦ hX_nu (supremal_eq_top_iff_ultrametric.mp htop)
      dsimp only [wp]; rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hX_fin_top).mpr hX_nt1
  obtain ⟨X₀, hX₀_sub, hX₀_nu, hX₀_aff⟩ :=
    exists_nonUltrametric_subset_weightedHammingCube hn hw
  have hX₀_gt1 : 1 < wp X₀ :=
    one_lt_supremal_toReal_of_nonUltrametric hw hX₀_sub hX₀_nu hX₀_aff
  have hcard_ge : 2 ≤ S.card :=
    Finset.one_lt_card.mpr ⟨1, h1_mem_S, wp X₀,
      (hmem_S (wp X₀)).mpr (Or.inr ⟨X₀, ⟨hX₀_sub, hX₀_nu⟩, rfl⟩), hX₀_gt1.ne⟩
  let l : ℕ := S.card - 1
  have hl : 1 ≤ l := by omega
  have hcard : S.card = l + 1 := by omega
  let iso : Fin (l + 1) ≃o S := S.orderIsoOfFin hcard
  let p : Fin (l + 1) → ℝ := fun k ↦ (iso k).1
  have hp_strict : StrictMono p := fun _ _ hab ↦ iso.strictMono hab
  have hp0 : p 0 = 1 := by
    let k1 := iso.symm ⟨1, h1_mem_S⟩
    have hle1 : p 0 ≤ p k1 := hp_strict.monotone (Fin.zero_le k1)
    have hk1_eq : p k1 = 1 := congrArg Subtype.val (iso.apply_symm_apply ⟨1, h1_mem_S⟩)
    exact le_antisymm (hle1.trans_eq hk1_eq) (hge_one (p 0) (iso 0).2)
  have hconst_ico : ∀ k : Fin l, ∀ r ∈ Set.Ico (p k.castSucc) (p k.succ),
      polyEqSubsets w r = polyEqSubsets w (p k.castSucc) := by
    intro k r ⟨hkr_lo, hkr_hi⟩
    have hpk_nonneg : 0 ≤ p k.castSucc := le_trans zero_le_one (hge_one _ (iso k.castSucc).2)
    refine polyEqSubsets_eq_of_iff hpk_nonneg (hpk_nonneg.trans hkr_lo) fun X hX_sub hU ↦ ?_
    have hwp_S : wp X ∈ S := (hmem_S (wp X)).mpr (Or.inr ⟨X, ⟨hX_sub, hU⟩, rfl⟩)
    let j := iso.symm ⟨wp X, hwp_S⟩
    have hj_eq : p j = wp X := congrArg Subtype.val (iso.apply_symm_apply ⟨wp X, hwp_S⟩)
    change wp X ≤ r ↔ wp X ≤ p k.castSucc; rw [← hj_eq]
    refine ⟨fun hjr ↦ ?_, fun hjk ↦ hjk.trans hkr_lo⟩
    have hj_lt : j < k.succ := hp_strict.lt_iff_lt.mp (lt_of_le_of_lt hjr hkr_hi)
    exact hp_strict.monotone (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hj_lt))
  have hconst_ici : ∀ r ∈ Set.Ici (p (Fin.last l)),
      polyEqSubsets w r = polyEqSubsets w (p (Fin.last l)) := by
    intro r hr
    have hpl_nonneg : 0 ≤ p (Fin.last l) := le_trans zero_le_one (hge_one _ (iso (Fin.last l)).2)
    refine polyEqSubsets_eq_of_iff hpl_nonneg (hpl_nonneg.trans hr) fun X hX_sub hU ↦ ?_
    have hwp_S : wp X ∈ S := (hmem_S (wp X)).mpr (Or.inr ⟨X, ⟨hX_sub, hU⟩, rfl⟩)
    let j := iso.symm ⟨wp X, hwp_S⟩
    have hj_eq : p j = wp X := congrArg Subtype.val (iso.apply_symm_apply ⟨wp X, hwp_S⟩)
    have hj_le : wp X ≤ p (Fin.last l) := hj_eq ▸ hp_strict.monotone (Fin.le_last j)
    exact iff_of_true (hj_le.trans hr) hj_le
  have hfilt_strict : StrictMono (fun k : Fin (l + 1) ↦ polyEqSubsets w (p k)) := by
    intro k₁ k₂ hk
    have hp1 : 0 ≤ p k₁ := le_trans zero_le_one (hge_one _ (iso k₁).2)
    have hp2 : 0 ≤ p k₂ := le_trans zero_le_one (hge_one _ (iso k₂).2)
    refine ssubset_iff_subset_ne.mpr ⟨polyEqSubsets_mono w hp1 (hp_strict hk).le, fun heq ↦ ?_⟩
    dsimp only at heq
    have hpk2_gt1 : 1 < p k₂ := by rw [← hp0]; exact hp_strict (lt_of_le_of_lt (Fin.zero_le k₁) hk)
    rcases (hmem_S (p k₂)).mp (iso k₂).2 with h1 | ⟨X, ⟨hX_sub, hX_nu⟩, hX_eq⟩
    · linarith
    · have hmem2 : X ∈ polyEqSubsets w (p k₂) :=
        (mem_polyEqSubsets_iff_supremal_toReal_le hX_sub hX_nu hp2).mpr hX_eq.le
      have hle := (mem_polyEqSubsets_iff_supremal_toReal_le hX_sub hX_nu hp1).mp (heq ▸ hmem2)
      linarith [hp_strict hk]
  exact ⟨l, p, hl, hp0, hp_strict, hconst_ico, hconst_ici, hfilt_strict⟩

/-! ### 6. Simultaneous Invariant Verification on Non-Tree 3D Cube Subset `H_[2,3,5]` -/

/-- Simultaneous invariant verification on the non-tree 3D cube subset
`X = {(0,0,0), (2,3,0), (2,0,5), (0,3,5)} ⊆ H_[2,3,5]`: simultaneously verifies `IsPosWeight`,
`Fintype.card = 4`, `AffineIndependent`, `det(B̂)^2 = 4 ≠ 1`, `IsStrictPNegativeType 1`,
`det(D_X) = -4800`, `M_fin(X) = 5`, `⟪D_X⁻¹ 1, 1⟫_ℝ = 1 / 5`, `cofSum(D_X) = -960`,
`rank(D_X) = 4`, `0 < Γ_1(X)`, `¬ HasNontrivialPolygonalEquality 1 X`, and `cubeBoxVolume w = 30`.
-/
theorem nonTreeCube3D_joint_witness :
    let w : Fin 3 → ℝ := ![2, 3, 5]
    let x : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
      ![WithLp.toLp 1 ![0, 0, 0], WithLp.toLp 1 ![2, 3, 0],
        WithLp.toLp 1 ![2, 0, 5], WithLp.toLp 1 ![0, 3, 5]]
    let X : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {x 0, x 1, x 2, x 3}
    IsPosWeight w ∧
      X ⊆ weightedHammingCube w ∧
      Fintype.card X = 4 ∧
      AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∧
      (unweightedRowMatrix w x).det ^ 2 = 4 ∧
      (unweightedRowMatrix w x).det ^ 2 ≠ 1 ∧
      Metric.IsStrictPNegativeType 1 X ∧
      (Metric.distMatrix X).det = -4800 ∧
      Metric.finiteQuadMConstant X = 5 ∧
      ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ = 1 / 5 ∧
      cofSum (Metric.distMatrix X) = -960 ∧
      (Metric.distMatrix X).rank = 4 ∧
      0 < Metric.pNegativeTypeGap 1 X ∧
      ¬ Metric.HasNontrivialPolygonalEquality 1 X ∧
      cubeBoxVolume w = 30 := by
  intro w x X
  have hw : IsPosWeight w := isPosWeight_iff.mpr fun k ↦ by fin_cases k <;> norm_num [w]
  have hx_inj : Function.Injective x := inj_of_coords x fun i j hne ↦ by
    fin_cases i <;> fin_cases j <;>
      solve | contradiction | (refine ⟨0, ?_⟩; norm_num [x]) | (refine ⟨1, ?_⟩; norm_num [x])
  have hX_range : X = Set.range x := set_range_fin_four x
  have hsub : X ⊆ weightedHammingCube w := by
    intro p hp; rw [mem_weightedHammingCube]; intro k
    rw [hX_range] at hp; rcases hp with ⟨i, rfl⟩
    fin_cases i <;> fin_cases k <;> simp [x, w]
  let e : Fin 4 ≃ X := equivOfInjectiveFin x hx_inj X hX_range
  have he_val : ∀ i, (e i).1 = x i := equivOfInjectiveFin_val x hx_inj X hX_range
  have hcard : Fintype.card X = 4 := by rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hBhat_det : (unweightedRowMatrix w x).det = -2 := by
    rw [Matrix.det_fin_three]; simp [unweightedRowMatrix_apply, unweightVec_apply, x, w]; norm_num
  have hBhat_sq : (unweightedRowMatrix w x).det ^ 2 = 4 := by rw [hBhat_det]; norm_num
  let D : Matrix (Fin 4) (Fin 4) ℝ := !![(0 : ℝ), 5, 7, 8; 5, 0, 8, 7; 7, 8, 0, 5; 8, 7, 5, 0]
  have hD : (Matrix.of fun i j : Fin 4 ↦ dist (x i) (x j)) = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, PiLp.dist_eq_of_L1, Fin.sum_univ_three, Real.dist_eq, x] <;> norm_num
  have hpts_aff : AffineIndependent ℝ x := by
    rw [affineIndependent_iff_det_distMatrix_enumerated_ne_zero (by omega) hw (fun i ↦
      hsub (hX_range ▸ Set.mem_range_self i)), hD, det_fin_four, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [D, Fin.succAbove]; norm_num
  have haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
    rw [← affineIndependent_equiv e]; simpa [Function.comp_def, he_val] using hpts_aff
  have : Nontrivial X := ⟨⟨e 0, e 1, e.injective.ne Fin.zero_ne_one⟩⟩
  have hstrict : Metric.IsStrictPNegativeType 1 X :=
    (isStrictPNegativeType_one_iff_affineIndependent hw hsub).mpr haff
  have hprod_w : (∏ k : Fin 3, w k) = 30 := by rw [Fin.prod_univ_three]; norm_num [w]
  have hsum_w : (∑ k : Fin 3, w k) = 10 := by rw [Fin.sum_univ_three]; norm_num [w]
  have he0 : (e 0).1 = 0 := by ext k; fin_cases k <;> simp [he_val, x]
  have hBhat_eq : (unweightedRowMatrix w fun i ↦ (e i).1) = unweightedRowMatrix w x := by
    ext i k; simp [unweightedRowMatrix_apply, unweightVec_apply, he_val]
  have hdet : (Metric.distMatrix X).det = -4800 := by
    rw [det_distMatrix_full_dim_set hw hsub e he0 haff, hprod_w, hsum_w, hBhat_eq, hBhat_sq]
    norm_num
  have hM : Metric.finiteQuadMConstant X = 5 := by
    have h := (quadMConstant_eq_half_sum_of_affineIndependent_fullDim hw hsub hcard haff).2.1
    rw [hsum_w] at h; linarith
  have hinv_inner : ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ = 1 / 5 := by
    have h := (doustWolf_strict_inv_formula hstrict).2.2.1
    rw [hM] at h; have hinv := congrArg Inv.inv h; rw [inv_inv] at hinv; linarith
  have hcof : cofSum (Metric.distMatrix X) = -960 := by
    rw [cofSum_distMatrix_weightedHammingCube hw hsub e he0, hprod_w, hBhat_eq, hBhat_sq]
    norm_num
  have hdet_unit : IsUnit (Metric.distMatrix X).det := by rw [hdet, isUnit_iff_ne_zero]; norm_num
  have hrank : (Metric.distMatrix X).rank = 4 := by
    rw [Matrix.rank_of_isUnit (Metric.distMatrix X) ⟨Matrix.nonsingInvUnit _ hdet_unit, rfl⟩,
      hcard]
  have hgap : 0 < Metric.pNegativeTypeGap 1 X :=
    (Metric.pNegativeTypeGap_pos_iff_isStrictPNegativeType
      (isPNegativeType_one_subset_piLp X)).mpr hstrict
  have hnot_pol : ¬ Metric.HasNontrivialPolygonalEquality 1 X :=
    strictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp hstrict
  have hvol : cubeBoxVolume w = 30 := by rw [cubeBoxVolume_def, hprod_w]
  exact ⟨hw, hsub, hcard, haff, hBhat_sq, by rw [hBhat_sq]; norm_num, hstrict, hdet, hM,
    hinv_inner, hcof, hrank, hgap, hnot_pol, hvol⟩

end Papers.arxiv_2404_06684
