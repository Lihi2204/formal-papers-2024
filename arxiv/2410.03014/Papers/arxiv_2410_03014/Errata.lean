module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v2), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs

import PaperLib.Optimization.Convex.PolyhedralRegression.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compiled Source Discrepancy Counterexamples (arXiv:2410.03014v2)

This module formalizes six explicit matrix and polyhedral counterexamples to statements in
James Yang and Trevor Hastie, *A Fast Coordinate Descent Method for High-Dimensional Non-Negative
Least Squares using a Unified Sparse Regression Framework* (`arXiv:2410.03014v2`):

- `erratum_polyhedron_interior_counterexample`: when a half-space presentation
  `A.halfspacePolyhedron b` contains a zero row `A i = 0` with `b i = 0`, the topological interior
  strictly contains `{x ∈ A.halfspacePolyhedron b | ∀ i, (A *ᵥ x) i < b i}`.
- `erratum_polyhedron_intersect_counterexample`: when `A` has a zero row `A i = 0` with `b i = 0`,
  a ray `y + t • v` from an interior point `y` along a kernel direction `v ∈ ker A` can still bind
  that zero row at nonzero `t`.
- `erratum_local_uniqueness_counterexample`: a full-dimensional polyhedron `A.halfspacePolyhedron b`
  and full-row-rank active submatrix `A_T` of size `dim - rank (Q * V)` can fail to uniquely
  determine `w` subject to `Q *ᵥ w = Q *ᵥ w₀` when the row space of `A_T` overlaps the row space
  of `Q * V` (i.e. when `ker (Q * V) ⊓ ker (A_T * V) ≠ ⊥`).
- `erratum_simplex_representation_counterexample`: the inequality system `1ᵀ x ≤ 1, -x ≤ 0`
  cuts out the solid simplex rather than the probability simplex, so its maximal affine constraint
  set is empty and its polyhedral dimension is `p` rather than `p - 1`.
- `erratum_box_lasso_reparametrization_counterexample`: reparametrizing the orthant box `[ℓ, u]`
  with lower bound `0` rather than `max (ℓ k) 0` (on positive orthants) produces an infeasible
  minimizer violating `ℓ ≤ D *ᵥ β` when `ℓ k > 0`.
- `erratum_bvls_kkt_fixed_bound_counterexample`: when `ℓ i = u i`, the piecewise KKT branch
  `β i = ℓ i` requires `0 ≤ ∂ᵢ f(β)` even though no perturbation is feasible and the unique
  feasible point is optimal for any gradient sign.

## Main declarations

- `erratum_polyhedron_interior_counterexample`
- `erratum_polyhedron_intersect_counterexample`
- `erratum_local_uniqueness_counterexample`
- `erratum_simplex_representation_counterexample`
- `erratum_box_lasso_reparametrization_counterexample`
- `erratum_bvls_kkt_fixed_bound_counterexample`

## Source correspondence

- Background appendix characterization of the topological interior of a half-space polyhedron:
  counterexample `erratum_polyhedron_interior_counterexample`.
- Background appendix characterization of boundary intersection along rays from an interior point:
  counterexample `erratum_polyhedron_intersect_counterexample`.
- Main theoretical local uniqueness claim for sparse polyhedral representations: counterexample
  `erratum_local_uniqueness_counterexample`.
- Proof of Carathéodory's theorem via solid-simplex half-space constraints: counterexample
  `erratum_simplex_representation_counterexample`.
- Proof of sparse box-constrained lasso via zero-lower-bound orthant reparametrization:
  counterexample `erratum_box_lasso_reparametrization_counterexample`.
- Section 4 piecewise KKT optimality characterization for BVLS when `ℓ i = u i`:
  counterexample `erratum_bvls_kkt_fixed_bound_counterexample`.

## Formalization Notes

Each declaration in this module provides a verified Lean counterexample on `Matrix` and `Set`
carriers satisfying the standing assumptions of `arXiv:2410.03014v2`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_03014

/-- Counterexample showing that `interior (A.halfspacePolyhedron b)` need not equal
`{x ∈ A.halfspacePolyhedron b | ∀ i, (A *ᵥ x) i < b i}` when `A` has a zero row: for the
`1 × 1` zero matrix and zero right-hand side, the polyhedron is all of `Fin 1 → ℝ`, whose interior
is all of `Fin 1 → ℝ`, whereas the strict-inequality locus is empty. -/
theorem erratum_polyhedron_interior_counterexample :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := 0
    interior (A.halfspacePolyhedron b) ≠
      {x ∈ A.halfspacePolyhedron b | ∀ i, (A *ᵥ x) i < b i}) := by
  intro A b h
  have hmem : (0 : Fin 1 → ℝ) ∈ interior (A.halfspacePolyhedron b) := by
    rw [PaperLib.Matrix.interior_halfspacePolyhedron_eq A b]
    refine ⟨fun i ↦ ?_, fun i hi ↦ False.elim (hi (by ext j; simp [A]))⟩
    simp [A, b]
  rw [h] at hmem
  have hlt : (A *ᵥ (0 : Fin 1 → ℝ)) 0 < b 0 := hmem.2 0
  simp [A, b] at hlt

/-- Counterexample showing that a ray `y + t • v` from an interior point `y` along a direction
`v ∈ LinearMap.ker A.mulVecLin` can still lie in `A.halfspacePolyhedron b` and bind a constraint
at `t ≠ 0` when `A` has a zero row `A i = 0` with `b i = 0`. -/
theorem erratum_polyhedron_intersect_counterexample :
    (let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
    let y : Fin 2 → ℝ := 0
    let v : Fin 2 → ℝ := fun j ↦ if j.1 = 1 then 1 else 0
    y ∈ interior (A.halfspacePolyhedron b) ∧
      v ∈ LinearMap.ker A.mulVecLin ∧
      ∃ t : ℝ, t ≠ 0 ∧ y + t • v ∈ A.halfspacePolyhedron b ∧
        ∃ i, i ∈ A.polyhedronBindingSet b (y + t • v)) := by
  intro A b y v
  refine ⟨?_, ?_, 1, one_ne_zero, ?_, 0, ?_⟩
  · rw [PaperLib.Matrix.interior_halfspacePolyhedron_eq A b]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp [A, b, y]
    · fin_cases i
      · exact False.elim (hi (by ext j; simp [A]))
      · simp [A, b, y]
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [A, b, y, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Matrix.mem_polyhedronBindingSet_iff]
    simp [A, b, y, v, Matrix.mulVec, dotProduct]

/-- Counterexample showing that binding a full-row-rank submatrix `A_T` of size
`A.polyhedronDim b - (Q * V).rank` inside a full-dimensional polyhedron `A.halfspacePolyhedron b`
does not imply uniqueness of `w` subject to `Q *ᵥ w = Q *ᵥ w₀` when the row space of `A_T`
intersects the row space of `Q * V` nontrivially. -/
theorem erratum_local_uniqueness_counterexample :
    (let Q : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
    let A : Matrix (Fin 6) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i.1 < 3 then (if i.1 = j.1 then -1 else 0)
        else (if i.1 - 3 = j.1 then 1 else 0)
    let b : Fin 6 → ℝ := fun i ↦ if i.1 < 3 ∨ i.1 = 5 then 1 else 0
    let V : Matrix (Fin 3) (Fin 3) ℝ := 1
    let w : Fin 3 → ℝ := 0
    let T : Finset (Fin 6) := {⟨3, by omega⟩, ⟨4, by omega⟩}
    (interior (A.halfspacePolyhedron b)).Nonempty ∧
      A.polyhedronMaxAffineSet b = ∅ ∧
      A.polyhedronDim b = 3 ∧
      (Q * V).mulVecLin.ker ⊓
        (A.submatrix (Subtype.val : {i // i ∉ A.polyhedronMaxAffineSet b} → Fin 6) id *
          V).mulVecLin.ker = ⊥ ∧
      A.polyhedronDim b - (Q * V).rank ≤
        A.rank - (A.submatrix (Subtype.val : A.polyhedronMaxAffineSet b → Fin 6) id).rank ∧
      w ∈ A.halfspacePolyhedron b ∧
      Q *ᵥ w = 0 ∧
      T.card = A.polyhedronDim b - (Q * V).rank ∧
      (A.submatrix (Subtype.val : T → Fin 6) id).rank = T.card ∧
      (∀ i ∈ T, i ∈ A.polyhedronBindingSet b w) ∧
      ∃ w' : Fin 3 → ℝ, w' ∈ A.halfspacePolyhedron b ∧
        (∀ i ∈ T, (A *ᵥ w') i = b i) ∧ Q *ᵥ w' = Q *ᵥ w ∧ w' ≠ w) := by
  intro Q A b V w T
  let x₀ : Fin 3 → ℝ := fun j ↦ if j.1 = 2 then 0 else -(1 / 2 : ℝ)
  have hx₀_strict : ∀ i : Fin 6, (A *ᵥ x₀) i < b i := by
    intro i
    fin_cases i <;>
      simp [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hx₀_mem : x₀ ∈ A.halfspacePolyhedron b := fun i ↦ (hx₀_strict i).le
  have hx₀_int : x₀ ∈ interior (A.halfspacePolyhedron b) := by
    rw [PaperLib.Matrix.interior_halfspacePolyhedron_eq A b]
    exact ⟨hx₀_mem, fun i _ ↦ hx₀_strict i⟩
  have hS_empty : A.polyhedronMaxAffineSet b = ∅ := by
    ext i
    simp only [Matrix.mem_polyhedronMaxAffineSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨x₀, hx₀_mem, (hx₀_strict i).ne⟩
  have hAS_rank :
      (A.submatrix (Subtype.val : A.polyhedronMaxAffineSet b → Fin 6) id).rank = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    ext ⟨i, hi⟩
    have hfalse : False := by
      rw [hS_empty] at hi
      exact hi
    exact False.elim hfalse
  have hdim : A.polyhedronDim b = 3 := by
    rw [Matrix.polyhedronDim_def, hAS_rank, Fintype.card_fin]
  have hQV_rank : (Q * V).rank = 1 := by
    have hle : (Q * V).rank ≤ 1 := by
      rw [Matrix.rank]
      simpa using Submodule.finrank_le (LinearMap.range (Q * V).mulVecLin)
    have hne : (Q * V).rank ≠ 0 := by
      intro h0
      rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at h0
      let e₀ : Fin 3 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
      have he₀ : (Q * V).mulVecLin e₀ = 0 := h0 _ ⟨e₀, rfl⟩
      have h0_eval := congrFun he₀ 0
      simp [Q, V, e₀, Matrix.mulVec, dotProduct] at h0_eval
    omega
  have hA_rank : A.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, Module.finrank_pi ℝ, Fintype.card_fin] at hrn
    have hker : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      ext j
      have hrow := congrFun hu ⟨j.1 + 3, by omega⟩
      fin_cases j <;>
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow
    rw [hker, finrank_bot, add_zero] at hrn
    exact hrn
  have hT_card : T.card = 2 := by
    refine Finset.card_pair ?_
    decide
  refine ⟨⟨x₀, hx₀_int⟩, hS_empty, hdim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro u hu
    have huA := (Submodule.mem_inf.mp hu).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at huA
    ext j
    have hj_not_mem : (⟨j.1 + 3, by omega⟩ : Fin 6) ∉ A.polyhedronMaxAffineSet b := by
      rw [hS_empty]
      exact Set.notMem_empty _
    have hrow := congrFun huA ⟨⟨j.1 + 3, by omega⟩, hj_not_mem⟩
    dsimp only [V] at hrow
    rw [Matrix.mul_one] at hrow
    fin_cases j <;>
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow
  · omega
  · intro i
    fin_cases i <;> simp [A, b, w]
  · ext i
    fin_cases i
    simp [Q, w]
  · rw [hT_card, hdim, hQV_rank]
  · let A_T := A.submatrix (Subtype.val : T → Fin 6) id
    have hAT_range : LinearMap.range A_T.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      let x : Fin 3 → ℝ := fun j ↦
        if j.1 = 0 then y ⟨⟨3, by omega⟩, by simp [T]⟩
        else if j.1 = 1 then y ⟨⟨4, by omega⟩, by simp [T]⟩
        else 0
      refine ⟨x, ?_⟩
      ext ⟨i, hi⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [A_T, A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [A_T, A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [Matrix.rank, hAT_range, finrank_top, Module.finrank_pi ℝ, Fintype.card_coe]
  · intro i hi
    rw [Matrix.mem_polyhedronBindingSet_iff]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [A, b, w]
  · refine ⟨fun j ↦ if j.1 = 2 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i
      fin_cases i
      simp [Q, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro h
      have h2 := congrFun h ⟨2, by omega⟩
      simp [w] at h2

/-- Counterexample showing that the inequality system `1ᵀ x ≤ 1, -x ≤ 0` in `Fin 2 → ℝ`
defines the solid simplex rather than the probability simplex: it is nonempty, its maximal affine
constraint set is empty, and its polyhedral dimension is `2` rather than `2 - 1`. -/
theorem erratum_simplex_representation_counterexample :
    (let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 0 then 1 else (if i.1 - 1 = j.1 then -1 else 0)
    let b : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    (A.halfspacePolyhedron b).Nonempty ∧
      A.polyhedronMaxAffineSet b = ∅ ∧
      A.polyhedronDim b ≠ 2 - 1) := by
  intro A b
  have h0_mem : (0 : Fin 2 → ℝ) ∈ A.halfspacePolyhedron b := by
    intro i
    fin_cases i <;> simp [A, b]
  have hS_empty : A.polyhedronMaxAffineSet b = ∅ := by
    ext i
    simp only [Matrix.mem_polyhedronMaxAffineSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    fin_cases i
    · exact ⟨0, h0_mem, by simp [A, b]⟩
    · refine ⟨fun j ↦ if j.1 = 0 then 1 else 0, ?_, ?_⟩
      · intro k
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        fin_cases k <;> simp [A, b]
      · simp [A, b, Matrix.mulVec, dotProduct]
    · refine ⟨fun j ↦ if j.1 = 1 then 1 else 0, ?_, ?_⟩
      · intro k
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        fin_cases k <;> simp [A, b]
      · simp [A, b, Matrix.mulVec, dotProduct]
  have hAS_rank :
      (A.submatrix (Subtype.val : A.polyhedronMaxAffineSet b → Fin 3) id).rank = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    ext ⟨i, hi⟩
    have hfalse : False := by
      rw [hS_empty] at hi
      exact hi
    exact False.elim hfalse
  refine ⟨⟨0, h0_mem⟩, hS_empty, ?_⟩
  rw [Matrix.polyhedronDim_def, hAS_rank, Fintype.card_fin]
  omega

/-- Counterexample showing that reparametrizing the box-constrained lasso on `0 ≤ D *ᵥ β` with
lower bound `0` instead of `max (ℓ k) 0` (when `D k k = 1`) yields an infeasible minimizer
violating `ℓ ≤ D *ᵥ β` whenever `ℓ k > 0`. -/
theorem erratum_box_lasso_reparametrization_counterexample :
    (let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 0
    let ℓ : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ 2
    let lam : ℝ := 0
    let β₀ : Fin 1 → ℝ := fun _ ↦ 1
    let C : ℝ := l1Norm β₀
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let utilde : Fin 1 → ℝ := u
    let βhat : Fin 1 → ℝ := 0
    ℓ ≤ u ∧ 0 ≤ lam ∧
      IsBoxLassoSol X y ℓ u lam β₀ ∧
      (0 ≤ βhat ∧ βhat ≤ utilde ∧ ∑ k : Fin 1, βhat k ≤ C) ∧
      (∀ β : Fin 1 → ℝ, 0 ≤ β → β ≤ utilde → ∑ k : Fin 1, β k ≤ C →
        leastSquaresLoss (X * D) y βhat ≤ leastSquaresLoss (X * D) y β) ∧
      ¬ (ℓ ≤ D *ᵥ βhat)) := by
  intro X y ℓ u lam β₀ C D utilde βhat
  refine ⟨fun _ ↦ by norm_num, le_rfl, ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, ?_⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, by simp [βhat, C, β₀]⟩, ?_, ?_⟩
  · intro β hℓ _
    have h1 : (1 : ℝ) ≤ β 0 := hℓ 0
    simp only [lassoLoss_apply, leastSquaresLoss_apply, Fin.sum_univ_one, y, Pi.zero_apply,
      zero_sub, neg_sq, lam, zero_mul, add_zero, X, Matrix.one_mulVec, β₀]
    nlinarith
  · intro β _ _ _
    simp only [leastSquaresLoss_apply, Fin.sum_univ_one, y, Pi.zero_apply, zero_sub, neg_sq,
      βhat, Matrix.mulVec_zero]
    have hnonneg : (0 : ℝ) ≤ 1 / 2 * ((X * D) *ᵥ β) 0 ^ 2 := by positivity
    linarith
  · intro h
    have h0 := h 0
    simp [ℓ, D, βhat] at h0
    norm_num at h0

/-- Counterexample showing that when `ℓ i = u i`, the piecewise BVLS KKT branch `β i = ℓ i`
requires `0 ≤ bvlsGrad X y β i`, whereas the unique feasible vector `β = ℓ` is optimal for BVLS
even when `bvlsGrad X y β i < 0` (while `bvlsViolation X y ℓ u β i = 0`). -/
theorem erratum_bvls_kkt_fixed_bound_counterexample :
    (let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let ℓ : Fin 1 → ℝ := 0
    let u : Fin 1 → ℝ := 0
    let β : Fin 1 → ℝ := 0
    ℓ ≤ u ∧
      IsBVLSSol X y ℓ u β ∧
      β 0 = ℓ 0 ∧
      bvlsGrad X y β 0 < 0 ∧
      bvlsViolation X y ℓ u β 0 = 0) := by
  intro X y ℓ u β
  refine ⟨le_rfl, ⟨⟨le_rfl, le_rfl⟩, fun β' hℓ hu ↦ ?_⟩, rfl, ?_, ?_⟩
  · have hβ' : β' = β := funext fun i ↦ le_antisymm (hu i) (hℓ i)
    rw [hβ']
  · simp [bvlsGrad_apply, X, y, β]
  · simp [bvlsViolation_eq_zero_iff, ℓ, u, β]

end Papers.arxiv_2410_03014
