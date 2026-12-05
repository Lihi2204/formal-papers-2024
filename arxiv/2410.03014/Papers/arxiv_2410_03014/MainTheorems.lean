module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs
public import PaperLib.Optimization.Convex.PolyhedralRegression.Basic
public import PaperLib.Optimization.Convex.PolyhedralRegression.Sparsity

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Polyhedral Carathéodory, Regression Sparsity, and Local Uniqueness Theorems

Formalization of the polyhedral geometry background, active-constraint Carathéodory sparsity
theorems, classical convex/conical Carathéodory corollaries, sparse polyhedral least-squares
attainment, and transversal local uniqueness results for James Yang and Trevor Hastie, *A Fast
Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified Sparse
Regression Framework* (`arXiv:2410.03014v1`).

## Main declarations

- `Papers.arxiv_2410_03014.interior_polyhedron_eq` and
  `Papers.arxiv_2410_03014.interior_polyhedron_eq_of_row_ne_zero`: topological interior of a
  half-space polyhedron via strict inequalities on nonzero rows (repaired for zero rows).
- `Papers.arxiv_2410_03014.polyhedron_decomposition`: decomposition of a nonempty polyhedron
  into a full-dimensional inequality polyhedron and the affine hull cut out by maximal affine
  constraints.
- `Papers.arxiv_2410_03014.polyhedronHull_isPolyhedron` and
  `Papers.arxiv_2410_03014.polyhedronHull_isConvexPolyhedron`: polyhedrality of linear images of
  half-space polyhedra.
- `Papers.arxiv_2410_03014.polyhedron_intersect_iff` and
  `Papers.arxiv_2410_03014.polyhedron_intersect_iff_of_row_ne_zero`: ray-hitting boundary
  characterization from interior points (repaired for zero rows).
- `Papers.arxiv_2410_03014.exists_fullColRank_ker_submatrix` and
  `Papers.arxiv_2410_03014.polyhedron_low_rank_reduction`: full-column-rank kernel basis and
  bijective subspace reduction onto a polyhedron with nonempty interior.
- `Papers.arxiv_2410_03014.caratheodory_hull_full`,
  `Papers.arxiv_2410_03014.caratheodory_hull_full_rank`, and
  `Papers.arxiv_2410_03014.caratheodory_hull`: active-constraint Carathéodory sparsity theorems
  for polyhedral hulls.
- `Papers.arxiv_2410_03014.caratheodory_convex` and
  `Papers.arxiv_2410_03014.caratheodory_conical`: classical convex and conical Carathéodory
  theorems derived via `caratheodory_hull` using the probability simplex and positive orthant.
- `Papers.arxiv_2410_03014.polyhedral_regression_sparse`: existence of a sparse full-row-rank
  optimal solution to polyhedral least squares.
- `Papers.arxiv_2410_03014.caratheodory_hull_local_uniqueness`,
  `Papers.arxiv_2410_03014.exists_locally_unique_caratheodory_hull`, and
  `Papers.arxiv_2410_03014.localUniqueness_rank_cond_iff`: transversal local uniqueness on active
  faces (repaired via trivial joint kernel of `Q * V` and `(A_{-S})_T * V`) and equivalent rank
  condition `Fintype.card p ≤ (Q * V).rank + A.rank`.

## Source correspondence

- `appendix.tex`, `\label{lem:polyhedron-interior}`: `interior_polyhedron_eq`,
  `interior_polyhedron_eq_of_row_ne_zero`.
- `appendix.tex`, `\label{lem:polyhedron-decomposition}`: `polyhedron_decomposition`.
- `appendix.tex`, `\label{lem:polyhedron-linear}`: `polyhedronHull_isPolyhedron`,
  `polyhedronHull_isConvexPolyhedron`.
- `appendix.tex`, `\label{lem:polyhedron-intersect}`: `polyhedron_intersect_iff`,
  `polyhedron_intersect_iff_of_row_ne_zero`.
- `appendix.tex`, `\label{lem:polyhedron-low-rank}`: `exists_fullColRank_ker_submatrix`,
  `polyhedron_low_rank_reduction`.
- `theoretical.tex`, `\label{lem:caratheodory-hull-full}`: `caratheodory_hull_full`.
- `appendix.tex`, `\label{app:proofs-main:caratheodory-hull}`: `caratheodory_hull_full_rank`.
- `theoretical.tex`, `\label{thm:caratheodory-hull}`: `caratheodory_hull`.
- `theoretical.tex`, `\label{cor:caratheodory}`: `caratheodory_convex`, `caratheodory_conical`.
- `theoretical.tex`, `\label{cor:polyhedral-regression}`: `polyhedral_regression_sparse`.
- `theoretical.tex`, `\label{thm:caratheodory-hull-local-uniqueness}`:
  `caratheodory_hull_local_uniqueness`, `exists_locally_unique_caratheodory_hull`,
  `localUniqueness_rank_cond_iff`.

## Formalization Notes

See `Papers/arxiv_2410_03014/Errata.lean` (`erratum_polyhedron_interior_counterexample`,
`erratum_polyhedron_intersect_counterexample`, `erratum_local_uniqueness_counterexample`, and
`erratum_simplex_representation_counterexample`) for verified counterexamples to the unguarded
interior, ray-intersection, local-uniqueness, and solid-simplex claims in `arXiv:2410.03014v1`.
-/

public section

open Topology
open scoped Matrix

namespace Papers.arxiv_2410_03014

private lemma rank_le_card_rows {n d : Type*} [Fintype n] [Fintype d] (M : Matrix n d ℝ) :
    M.rank ≤ Fintype.card n := by
  rw [Matrix.rank]
  simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range M.mulVecLin)

private lemma ker_inf_ker_eq_bot_of_forall {n m d : Type*} [Fintype d]
    (M₁ : Matrix n d ℝ) (M₂ : Matrix m d ℝ)
    (h : ∀ u : d → ℝ, u ∈ LinearMap.ker M₁.mulVecLin → u ≠ 0 →
      u ∉ LinearMap.ker M₂.mulVecLin) :
    LinearMap.ker M₁.mulVecLin ⊓ LinearMap.ker M₂.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u ⟨hu₁, hu₂⟩
  by_contra hu0
  exact h u hu₁ hu0 hu₂

/-! ### Polyhedral background results -/

section PolyhedralBackground

/-- Topological interior of `polyhedronSet A b`, characterized by strict inequalities on all
nonzero rows of `A` (repaired from the compiled source to account for zero rows). -/
theorem interior_polyhedron_eq {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) :
    interior (polyhedronSet A b) =
      {x ∈ polyhedronSet A b | ∀ i, A i ≠ 0 → (A *ᵥ x) i < b i} := by
  rw [polyhedronSet_def]
  exact PaperLib.Matrix.interior_halfspacePolyhedron_eq A b

/-- Topological interior of `polyhedronSet A b` when every row of `A` is nonzero. -/
theorem interior_polyhedron_eq_of_row_ne_zero {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hA : ∀ i, A i ≠ 0) :
    interior (polyhedronSet A b) =
      {x ∈ polyhedronSet A b | ∀ i, (A *ᵥ x) i < b i} := by
  rw [polyhedronSet_def]
  exact PaperLib.Matrix.interior_halfspacePolyhedron_eq_of_row_ne_zero A b hA

/-- Decomposition of a nonempty half-space polyhedron `polyhedronSet A b` into the intersection of
the inequality polyhedron on the complement of `S := maxAffineSet A b` (which has nonempty
topological interior) and the affine subspace `{x | ∀ i ∈ S, (A *ᵥ x) i = b i}` coinciding with
`affineSpan ℝ (polyhedronSet A b)`. -/
theorem polyhedron_decomposition {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (polyhedronSet A b).Nonempty) :
    let S := maxAffineSet A b
    polyhedronSet A b =
        polyhedronSet (A.submatrix (Subtype.val : {i // i ∉ S} → m) id) (fun i ↦ b i.1) ∩
          {x | ∀ i ∈ S, (A *ᵥ x) i = b i} ∧
      (interior (polyhedronSet (A.submatrix (Subtype.val : {i // i ∉ S} → m) id)
        (fun i ↦ b i.1))).Nonempty ∧
      {x | ∀ i ∈ S, (A *ᵥ x) i = b i} = (affineSpan ℝ (polyhedronSet A b) : Set (p → ℝ)) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [Set.mem_inter_iff, mem_polyhedronSet_iff, mem_polyhedronSet_iff, Set.mem_ofPred_eq,
      Pi.le_def, Pi.le_def]
    refine ⟨fun hx ↦ ⟨fun i ↦ hx i.1, fun i hi ↦ (mem_maxAffineSet_iff.mp hi) x hx⟩,
      fun ⟨hcompl, hS⟩ i ↦ ?_⟩
    by_cases hi : i ∈ S
    · exact (hS i hi).le
    · exact hcompl ⟨i, hi⟩
  · rw [polyhedronSet_def]
    rw [polyhedronSet_def] at hne
    simpa [S, maxAffineSet_def] using
      PaperLib.Matrix.interior_compl_halfspacePolyhedron_nonempty A b hne
  · rw [polyhedronSet_def]
    rw [polyhedronSet_def] at hne
    simpa [S, maxAffineSet_def] using
      PaperLib.Matrix.setOf_polyhedronMaxAffineSet_eq_affineSpan A b hne

/-- Every polyhedral hull `polyhedronHull Q A b` admits a finite matrix half-space presentation
`polyhedronSet C d`. -/
theorem polyhedronHull_isPolyhedron {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    ∃ (k : ℕ) (C : Matrix (Fin k) n ℝ) (d : Fin k → ℝ),
      polyhedronHull Q A b = polyhedronSet C d := by
  rw [polyhedronHull_def]
  simp_rw [polyhedronSet_def]
  exact Matrix.exists_halfspacePolyhedron_eq_polyhedronHull Q A b

/-- Every polyhedral hull `polyhedronHull Q A b` is a convex polyhedron. -/
theorem polyhedronHull_isConvexPolyhedron {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedronHull Q A b) := by
  rw [polyhedronHull_def]
  exact Matrix.isConvexPolyhedron_polyhedronHull Q A b

/-- Ray-hitting boundary characterization from an interior point `y ∈ interior (polyhedronSet A b)`:
a direction `v` lies outside `LinearMap.ker A.mulVecLin` if and only if moving from `y` along `v`
hits a nonzero binding constraint of `(A, b)` at some nonzero scalar `t`. -/
theorem polyhedron_intersect_iff {m p : Type*} [Finite m] [Fintype p]
    {A : Matrix m p ℝ} {b : m → ℝ} {y : p → ℝ}
    (hy : y ∈ interior (polyhedronSet A b)) (v : p → ℝ) :
    v ∉ LinearMap.ker A.mulVecLin ↔
      ∃ t : ℝ, t ≠ 0 ∧ ∃ i : m, A i ≠ 0 ∧
        y + t • v ∈ polyhedronSet A b ∧ BindsConstraint A b (y + t • v) i := by
  rw [polyhedronSet_def] at hy
  simp_rw [polyhedronSet_def, bindsConstraint_def]
  exact PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding hy v

/-- Ray-hitting boundary characterization from an interior point when every row of `A` is
nonzero. -/
theorem polyhedron_intersect_iff_of_row_ne_zero {m p : Type*} [Finite m] [Fintype p]
    {A : Matrix m p ℝ} {b : m → ℝ} (hA : ∀ i, A i ≠ 0) {y : p → ℝ}
    (hy : y ∈ interior (polyhedronSet A b)) (v : p → ℝ) :
    v ∉ LinearMap.ker A.mulVecLin ↔
      ∃ t : ℝ, t ≠ 0 ∧ ∃ i : m,
        y + t • v ∈ polyhedronSet A b ∧ BindsConstraint A b (y + t • v) i := by
  rw [polyhedronSet_def] at hy
  simp_rw [polyhedronSet_def, bindsConstraint_def]
  exact PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding_of_row_ne_zero hA hy v

/-- Existence of a full-column-rank matrix `V : Matrix p (Fin (polyhedronDim A b)) ℝ` spanning
the kernel of the maximal affine submatrix `A_S` for any nonempty `polyhedronSet A b`. -/
theorem exists_fullColRank_ker_submatrix {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (polyhedronSet A b).Nonempty) :
    ∃ V : Matrix p (Fin (polyhedronDim A b)) ℝ,
      LinearMap.ker V.mulVecLin = ⊥ ∧
        (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0 := by
  rw [polyhedronSet_def] at hne
  rw [polyhedronDim_def, maxAffineSet_def]
  exact PaperLib.Matrix.exists_fullColRank_ker_submatrix A b hne

/-- Subspace coordinate reduction: for a nonempty polyhedron `polyhedronSet A b`, an affine
basepoint `ξ` binding `S := maxAffineSet A b`, and an injective matrix `V` satisfying `A_S * V = 0`,
the map `x' ↦ ξ + V *ᵥ x'` is a bijection from `polyhedronSet A' b'` onto `polyhedronSet A b`, and
`polyhedronSet A' b'` has nonempty topological interior. -/
theorem polyhedron_low_rank_reduction {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (polyhedronSet A b).Nonempty)
    (ξ : p → ℝ) (hξ : ∀ i ∈ maxAffineSet A b, (A *ᵥ ξ) i = b i)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ)
    (hV : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0) :
    let S := maxAffineSet A b
    let A' := A.submatrix (Subtype.val : {i // i ∉ S} → m) id * V
    let b' := (fun i : {i // i ∉ S} ↦ b i.1) -
      A.submatrix (Subtype.val : {i // i ∉ S} → m) id *ᵥ ξ
    Set.BijOn (fun x' : Fin (polyhedronDim A b) → ℝ ↦ ξ + V *ᵥ x')
      (polyhedronSet A' b') (polyhedronSet A b) ∧
      (interior (polyhedronSet A' b')).Nonempty := by
  intro S A' b'
  rw [polyhedronSet_def] at hne
  rw [maxAffineSet_def] at hξ hVA
  simp_rw [polyhedronSet_def, S, A', b', maxAffineSet_def]
  refine ⟨?_, ?_⟩
  · exact PaperLib.Matrix.halfspacePolyhedron_subspace_bijOn
      A b hne ξ hξ V (Fintype.card_fin _) hV hVA
  · exact PaperLib.Matrix.interior_reducedPolyhedron_nonempty
      A b hne ξ hξ V (Fintype.card_fin _) hV hVA

end PolyhedralBackground

/-! ### Active-constraint Carathéodory sparsity and local uniqueness -/

section CaratheodoryAndSparsity

/-- Active-constraint Carathéodory sparsity for full-dimensional polyhedra: when
`interior (polyhedronSet A b)` is nonempty and `ker Q \ {0} ⊆ (ker A)ᶜ`, any
`x ∈ polyhedronHull Q A b` is a `polyhedronSet A b`-combination of `Q` binding at least
`min A.rank (Fintype.card p - Fintype.card n)` full-row-rank constraints of `A`. -/
theorem caratheodory_hull_full {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hint : (interior (polyhedronSet A b)).Nonempty)
    (hker : ∀ v : p → ℝ, v ∈ LinearMap.ker Q.mulVecLin → v ≠ 0 →
      v ∉ LinearMap.ker A.mulVecLin)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset m),
      IsPolyhedronCombination Q A b x w ∧
      (∀ i ∈ T, BindsConstraint A b w i) ∧
      (A.submatrix (Subtype.val : T → m) id).rank = T.card ∧
      min A.rank (Fintype.card p - Fintype.card n) ≤ T.card := by
  rw [polyhedronSet_def] at hint
  rw [polyhedronHull_def] at hx
  have hker' : LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ :=
    ker_inf_ker_eq_bot_of_forall Q A hker
  obtain ⟨w, T, hw, hQw, hbind, hrank, hmin, _⟩ :=
    PaperLib.Matrix.exists_fullRowRank_binding_of_interior Q A b hint hker' hx
  refine ⟨w, T, isPolyhedronCombination_iff.mpr ⟨by rwa [polyhedronSet_def], hQw⟩,
    fun i hi ↦ (bindsConstraint_def A b w i).mpr (hbind hi), hrank, ?_⟩
  have hsub : Fintype.card p - Fintype.card n ≤ Fintype.card p - Q.rank :=
    Nat.sub_le_sub_left (rank_le_card_rows Q) (Fintype.card p)
  exact le_trans (min_le_min_left A.rank hsub) hmin

/-- Rank-sharpened full-dimensional active-constraint Carathéodory sparsity (`Fintype.card p -
Q.rank` lower bound) from the proof of the general sparse representation theorem. -/
theorem caratheodory_hull_full_rank {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hint : (interior (polyhedronSet A b)).Nonempty)
    (hker : ∀ v : p → ℝ, v ∈ LinearMap.ker Q.mulVecLin → v ≠ 0 →
      v ∉ LinearMap.ker A.mulVecLin)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset m),
      IsPolyhedronCombination Q A b x w ∧
      (∀ i ∈ T, BindsConstraint A b w i) ∧
      (A.submatrix (Subtype.val : T → m) id).rank = T.card ∧
      min A.rank (Fintype.card p - Q.rank) ≤ T.card := by
  rw [polyhedronSet_def] at hint
  rw [polyhedronHull_def] at hx
  have hker' : LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ :=
    ker_inf_ker_eq_bot_of_forall Q A hker
  obtain ⟨w, T, hw, hQw, hbind, hrank, hmin, _⟩ :=
    PaperLib.Matrix.exists_fullRowRank_binding_of_interior Q A b hint hker' hx
  exact ⟨w, T, isPolyhedronCombination_iff.mpr ⟨by rwa [polyhedronSet_def], hQw⟩,
    fun i hi ↦ (bindsConstraint_def A b w i).mpr (hbind hi), hrank, hmin⟩

/-- General active-constraint Carathéodory sparsity theorem for `polyhedronHull Q A b`: for any
nonempty polyhedron `polyhedronSet A b`, full-column-rank `V` spanning `ker A_S`, and transversal
kernel condition `ker (Q * V) \ {0} ⊆ (ker (A_{-S} * V))ᶜ`, every `x ∈ polyhedronHull Q A b`
admits a witness `w` binding at least
`min (A.rank - A_S.rank) (polyhedronDim A b - (Q * V).rank)` full-row-rank constraints of
`A_{-S}`. -/
theorem caratheodory_hull {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (polyhedronSet A b).Nonempty)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ)
    (hV : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0)
    (hker : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id * V).mulVecLin)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset {i // i ∉ maxAffineSet A b}),
      IsPolyhedronCombination Q A b x w ∧
      (∀ i ∈ T, BindsConstraint A b w i.1) ∧
      ((A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ maxAffineSet A b}) id).rank = T.card ∧
      min (A.rank - (A.submatrix (Subtype.val : maxAffineSet A b → m) id).rank)
        (polyhedronDim A b - (Q * V).rank) ≤ T.card := by
  rw [polyhedronSet_def] at hne
  rw [polyhedronHull_def] at hx
  rw [maxAffineSet_def] at hVA hker ⊢
  have hd : Fintype.card (Fin (polyhedronDim A b)) = A.polyhedronDim b :=
    (Fintype.card_fin (polyhedronDim A b)).trans (polyhedronDim_def A b)
  have hker' := ker_inf_ker_eq_bot_of_forall (Q * V)
    (A.submatrix (Subtype.val : {i // i ∉ A.polyhedronMaxAffineSet b} → m) id * V) hker
  obtain ⟨w, T, hw, hQw, hT, hrank, hmin, _⟩ :=
    PaperLib.Matrix.exists_fullRowRank_binding_polyhedronHull Q A b hne V hd hV hVA hker' hx
  refine ⟨w, T, isPolyhedronCombination_iff.mpr ⟨by rwa [polyhedronSet_def], hQw⟩,
    fun i hi ↦ (bindsConstraint_def A b w i.1).mpr (hT i hi), hrank, ?_⟩
  simpa only [polyhedronDim_def] using hmin

private lemma rank_simplexAffine_eq_one {p : Type*} [Fintype p] (hp_ne : Nonempty p)
    (A : Matrix (Bool ⊕ p) p ℝ)
    (hA_true : ∀ v : p → ℝ, (A *ᵥ v) (Sum.inl true) = ∑ j : p, v j)
    (hA_false : ∀ v : p → ℝ, (A *ᵥ v) (Sum.inl false) = -∑ j : p, v j)
    (hS_iff : ∀ i : Bool ⊕ p, i ∈ maxAffineSet A
      (fun x : Bool ⊕ p ↦ match x with
        | Sum.inl true => (1 : ℝ)
        | Sum.inl false => -1
        | Sum.inr _ => 0) ↔
        ∃ c : Bool, i = Sum.inl c) :
    (A.submatrix (Subtype.val : maxAffineSet A
      (fun x : Bool ⊕ p ↦ match x with
        | Sum.inl true => (1 : ℝ)
        | Sum.inl false => -1
        | Sum.inr _ => 0) →
        Bool ⊕ p) id).rank = 1 := by
  classical
  let b : Bool ⊕ p → ℝ := fun x ↦ match x with
    | Sum.inl true => 1
    | Sum.inl false => -1
    | Sum.inr _ => 0
  let S := maxAffineSet A b
  let A_S := A.submatrix (Subtype.val : S → Bool ⊕ p) id
  let g : S → ℝ := fun i ↦ match i.1 with
    | Sum.inl true => 1
    | Sum.inl false => -1
    | Sum.inr _ => 0
  have hmul : ∀ v : p → ℝ, A_S *ᵥ v = (∑ j : p, v j) • g := by
    intro v
    ext ⟨i, hi⟩
    rcases i with c | k
    · cases c
      · change (A *ᵥ v) (Sum.inl false) = (∑ j : p, v j) * (-1)
        rw [hA_false v]
        ring
      · change (A *ᵥ v) (Sum.inl true) = (∑ j : p, v j) * 1
        rw [hA_true v]
        ring
    · exact False.elim (by obtain ⟨c, hc⟩ := (hS_iff (Sum.inr k)).mp hi; cases hc)
  have hrange : LinearMap.range A_S.mulVecLin = Submodule.span ℝ ({g} : Set (S → ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, hmul v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton g))
    · rw [Submodule.span_singleton_le_iff_mem]
      obtain ⟨j₀⟩ := hp_ne
      refine ⟨Pi.single j₀ (1 : ℝ), ?_⟩
      rw [Matrix.mulVecLin_apply, hmul (Pi.single j₀ 1)]
      simp
  have hg_ne : g ≠ 0 := by
    intro h0
    have hmem : (Sum.inl true : Bool ⊕ p) ∈ S := (hS_iff (Sum.inl true)).mpr ⟨true, rfl⟩
    have hval := congrFun h0 ⟨Sum.inl true, hmem⟩
    simp [g] at hval
  rw [Matrix.rank, hrange, finrank_span_singleton hg_ne]

/-- Classical convex Carathéodory theorem: every convex combination of the columns of
`Q : Matrix n p ℝ` can be written as a convex combination with at most `Fintype.card n + 1`
nonzero entries, proved via `caratheodory_hull` applied to the probability simplex. -/
theorem caratheodory_convex {n p : Type*} [Fintype n] [Fintype p]
    (Q : Matrix n p ℝ) {x : n → ℝ} (hx : IsConvexCombinationCols Q x) :
    ∃ w : p → ℝ, 0 ≤ w ∧ (∑ j : p, w j = 1) ∧ Q *ᵥ w = x ∧
      (nonzeroSupport w).card ≤ Fintype.card n + 1 := by
  classical
  rw [isConvexCombinationCols_iff] at hx
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hQw₀⟩ := hx
  have hp_ne : Nonempty p := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    simp at hw₀_sum
  let A : Matrix (Bool ⊕ p) p ℝ :=
    Matrix.of fun i j ↦ match i with
      | Sum.inl true => 1
      | Sum.inl false => -1
      | Sum.inr k => if k = j then -1 else 0
  let b : Bool ⊕ p → ℝ := fun i ↦ match i with
    | Sum.inl true => 1
    | Sum.inl false => -1
    | Sum.inr _ => 0
  have hA_true : ∀ v : p → ℝ, (A *ᵥ v) (Sum.inl true) = ∑ j : p, v j := fun v ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hA_false : ∀ v : p → ℝ, (A *ᵥ v) (Sum.inl false) = -∑ j : p, v j := fun v ↦ by
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hA_inr : ∀ (v : p → ℝ) (k : p), (A *ᵥ v) (Sum.inr k) = -v k := fun v k ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hmem_iff : ∀ w : p → ℝ, w ∈ polyhedronSet A b ↔ 0 ≤ w ∧ ∑ j : p, w j = 1 := by
    intro w
    rw [mem_polyhedronSet_iff, Pi.le_def, Sum.forall, Bool.forall_bool]
    simp only [hA_true, hA_false, hA_inr, b, neg_le_neg_iff, neg_nonpos]
    exact ⟨fun ⟨⟨hge, hle⟩, hn⟩ ↦ ⟨hn, le_antisymm hle hge⟩,
      fun ⟨hn, hs⟩ ↦ ⟨⟨hs.ge, hs.le⟩, hn⟩⟩
  have hne : (polyhedronSet A b).Nonempty := ⟨w₀, (hmem_iff w₀).mpr ⟨hw₀_nonneg, hw₀_sum⟩⟩
  have hS_iff : ∀ i : Bool ⊕ p, i ∈ maxAffineSet A b ↔ ∃ c : Bool, i = Sum.inl c := by
    intro i
    rw [mem_maxAffineSet_iff]
    rcases i with c | k
    · refine ⟨fun _ ↦ ⟨c, rfl⟩, fun _ w hw ↦ ?_⟩
      obtain ⟨_, hsum⟩ := (hmem_iff w).mp hw
      cases c <;> simp [hA_false, hA_true, b, hsum]
    · refine ⟨fun h ↦ False.elim ?_, fun ⟨c, hc⟩ ↦ by cases hc⟩
      have hwk : Pi.single k (1 : ℝ) ∈ polyhedronSet A b := by
        rw [hmem_iff]
        refine ⟨fun j ↦ ?_, by simp⟩
        by_cases hj : j = k <;> simp [hj]
      have hbind := h (Pi.single k 1) hwk
      simp [hA_inr, b] at hbind
  have hAS_rank : (A.submatrix (Subtype.val : maxAffineSet A b → Bool ⊕ p) id).rank = 1 :=
    rank_simplexAffine_eq_one hp_ne A hA_true hA_false hS_iff
  have hdim : polyhedronDim A b = Fintype.card p - 1 := by
    rw [polyhedronDim_eq, hAS_rank]
  have hA_rank : A.rank = Fintype.card p := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, Module.finrank_pi ℝ] at hrn
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      ext k
      have hk := congrFun hv (Sum.inr k)
      rw [hA_inr, Pi.zero_apply, neg_eq_zero] at hk
      exact hk
    rw [hkerA, finrank_bot, add_zero] at hrn
    exact hrn
  obtain ⟨V, hV, hVA⟩ := exists_fullColRank_ker_submatrix A b hne
  have hker : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix
            (Subtype.val : {i // i ∉ maxAffineSet A b} → Bool ⊕ p) id * V).mulVecLin := by
    intro u _ hu0 huA
    have hVu0 : V *ᵥ u ≠ 0 := fun hVu ↦ hu0 (LinearMap.ker_eq_bot.mp hV (by simpa using hVu))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hVu0
    have hkS : Sum.inr k ∉ maxAffineSet A b := by
      intro hmem
      obtain ⟨c, hc⟩ := (hS_iff (Sum.inr k)).mp hmem
      cases hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at huA
    have hrow := congrFun huA ⟨Sum.inr k, hkS⟩
    change (A *ᵥ (V *ᵥ u)) (Sum.inr k) = 0 at hrow
    rw [hA_inr, neg_eq_zero] at hrow
    exact hk hrow
  have hx_hull : x ∈ polyhedronHull Q A b := by
    rw [mem_polyhedronHull_iff_of_nonempty hne]
    exact ⟨w₀, (hmem_iff w₀).mpr ⟨hw₀_nonneg, hw₀_sum⟩, hQw₀⟩
  obtain ⟨w, T, hw_comb, hbind, _, hmin⟩ := caratheodory_hull Q A b hne V hV hVA hker hx_hull
  rw [isPolyhedronCombination_iff, hmem_iff] at hw_comb
  obtain ⟨⟨hw_nonneg, hw_sum⟩, hQw⟩ := hw_comb
  let extractCol : {i // i ∉ maxAffineSet A b} → p := fun i ↦ by
    rcases i with ⟨c | k, hi⟩
    · exact False.elim (hi ((hS_iff (Sum.inl c)).mpr ⟨c, rfl⟩))
    · exact k
  have hextract_spec : ∀ i : {i // i ∉ maxAffineSet A b}, Sum.inr (extractCol i) = i.1 := by
    rintro ⟨c | k, hi⟩
    · exact False.elim (hi ((hS_iff (Sum.inl c)).mpr ⟨c, rfl⟩))
    · rfl
  have hextract_inj : Function.Injective extractCol := by
    intro i₁ i₂ h
    ext1
    rw [← hextract_spec i₁, ← hextract_spec i₂, h]
  have hdisj : Disjoint (nonzeroSupport w) (T.image extractCol) := by
    rw [Finset.disjoint_left]
    intro k hk_supp hk_img
    rw [mem_nonzeroSupport_iff] at hk_supp
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hk_img
    have hbi := bindsConstraint_iff.mp (hbind i hiT)
    rw [← hextract_spec i, hA_inr, neg_eq_zero] at hbi
    exact hk_supp hbi
  have hsum_le : (nonzeroSupport w).card + T.card ≤ Fintype.card p := by
    rw [← Finset.card_image_of_injective T hextract_inj, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsub_dim : polyhedronDim A b - (Q * V).rank = Fintype.card p - 1 - (Q * V).rank :=
    congrArg (· - (Q * V).rank) hdim
  rw [hA_rank, hAS_rank, hsub_dim, min_eq_right (Nat.sub_le _ _)] at hmin
  have hp_pos : 1 ≤ Fintype.card p := Fintype.card_pos_iff.mpr hp_ne
  have hQV_rank := rank_le_card_rows (Q * V)
  refine ⟨w, hw_nonneg, hw_sum, hQw, ?_⟩
  omega

/-- Classical conical Carathéodory theorem: every conical combination of the columns of
`Q : Matrix n p ℝ` can be written as a conical combination with at most `Fintype.card n` nonzero
entries, proved via `caratheodory_hull` applied to the positive orthant. -/
theorem caratheodory_conical {n p : Type*} [Fintype n] [Fintype p]
    (Q : Matrix n p ℝ) {x : n → ℝ} (hx : IsConicalCombinationCols Q x) :
    ∃ w : p → ℝ, 0 ≤ w ∧ Q *ᵥ w = x ∧ (nonzeroSupport w).card ≤ Fintype.card n := by
  classical
  rw [isConicalCombinationCols_iff] at hx
  obtain ⟨w₀, hw₀_nonneg, hQw₀⟩ := hx
  let A : Matrix p p ℝ := -1
  let b : p → ℝ := 0
  have hmem_iff : ∀ w : p → ℝ, w ∈ polyhedronSet A b ↔ 0 ≤ w := by
    intro w
    rw [mem_polyhedronSet_iff, Pi.le_def, Pi.le_def]
    refine forall_congr' fun j ↦ ?_
    simp [A, b, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hne : (polyhedronSet A b).Nonempty := ⟨w₀, (hmem_iff w₀).mpr hw₀_nonneg⟩
  have hS_empty : maxAffineSet A b = ∅ := by
    ext j
    simp only [mem_maxAffineSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨Pi.single j (1 : ℝ), (hmem_iff _).mpr (fun k ↦ ?_), ?_⟩
    · by_cases hk : k = j <;> simp [hk]
    · simp [A, b]
  have hAS_rank : (A.submatrix (Subtype.val : maxAffineSet A b → p) id).rank = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    ext ⟨j, hj⟩
    have hfalse : False := by
      rw [hS_empty] at hj
      exact hj
    exact False.elim hfalse
  have hdim : polyhedronDim A b = Fintype.card p := by
    rw [polyhedronDim_eq, hAS_rank, Nat.sub_zero]
  have hA_rank : A.rank = Fintype.card p := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, Module.finrank_pi ℝ] at hrn
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv' : -1 *ᵥ v = 0 := hv
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_eq_zero] at hv'
      exact hv'
    rw [hkerA, finrank_bot, add_zero] at hrn
    exact hrn
  obtain ⟨V, hV, hVA⟩ := exists_fullColRank_ker_submatrix A b hne
  have hker : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → p) id * V).mulVecLin := by
    intro u _ hu0 huA
    have hVu0 : V *ᵥ u ≠ 0 := by
      intro hVu
      apply hu0
      apply LinearMap.ker_eq_bot.mp hV
      simpa using hVu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hVu0
    have hjS : j ∉ maxAffineSet A b := by
      rw [hS_empty]
      exact Set.notMem_empty j
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at huA
    have hrow := congrFun huA ⟨j, hjS⟩
    change (A *ᵥ (V *ᵥ u)) j = 0 at hrow
    simp only [A, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, neg_eq_zero] at hrow
    exact hj hrow
  have hx_hull : x ∈ polyhedronHull Q A b := by
    rw [mem_polyhedronHull_iff_of_nonempty hne]
    exact ⟨w₀, (hmem_iff w₀).mpr hw₀_nonneg, hQw₀⟩
  obtain ⟨w, T, hw_comb, hbind, _, hmin⟩ := caratheodory_hull Q A b hne V hV hVA hker hx_hull
  rw [isPolyhedronCombination_iff, hmem_iff] at hw_comb
  obtain ⟨hw_nonneg, hQw⟩ := hw_comb
  have hdisj : Disjoint (nonzeroSupport w) (T.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro j hj_supp hj_img
    rw [mem_nonzeroSupport_iff] at hj_supp
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hj_img
    have hbi := bindsConstraint_iff.mp (hbind i hiT)
    simp only [A, b, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
      neg_eq_zero] at hbi
    exact hj_supp hbi
  have hsum_le : (nonzeroSupport w).card + T.card ≤ Fintype.card p := by
    rw [← Finset.card_image_of_injective T Subtype.val_injective,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsub_dim : polyhedronDim A b - (Q * V).rank = Fintype.card p - (Q * V).rank :=
    congrArg (· - (Q * V).rank) hdim
  rw [hA_rank, hAS_rank, hsub_dim, Nat.sub_zero, min_eq_right (Nat.sub_le _ _)] at hmin
  have hQV_rank := rank_le_card_rows (Q * V)
  refine ⟨w, hw_nonneg, hQw, ?_⟩
  omega

/-- Sparse polyhedral least-squares attainment: under the hypotheses of `caratheodory_hull`,
minimizing `leastSquaresLoss X y β` over `β ∈ polyhedronSet A b` admits an optimal solution `βhat`
that binds at least `min (A.rank - A_S.rank) (polyhedronDim A b - (X * V).rank)` full-row-rank
constraints of `A_{-S}`. -/
theorem polyhedral_regression_sparse {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (polyhedronSet A b).Nonempty)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ)
    (hV : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0)
    (hker : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (X * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id * V).mulVecLin)
    (y : n → ℝ) :
    ∃ (βhat : p → ℝ) (T : Finset {i // i ∉ maxAffineSet A b}),
      IsPolyhedralRegSol X y A b βhat ∧
      (∀ i ∈ T, BindsConstraint A b βhat i.1) ∧
      ((A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ maxAffineSet A b}) id).rank = T.card ∧
      min (A.rank - (A.submatrix (Subtype.val : maxAffineSet A b → m) id).rank)
        (polyhedronDim A b - (X * V).rank) ≤ T.card := by
  rw [polyhedronSet_def] at hne
  rw [maxAffineSet_def] at hVA hker ⊢
  have hd : Fintype.card (Fin (polyhedronDim A b)) = A.polyhedronDim b :=
    (Fintype.card_fin (polyhedronDim A b)).trans (polyhedronDim_def A b)
  have hker' := ker_inf_ker_eq_bot_of_forall (X * V)
    (A.submatrix (Subtype.val : {i // i ∉ A.polyhedronMaxAffineSet b} → m) id * V) hker
  obtain ⟨βhat, T, hβhat, hmin_loss, hT, hrank, hmin_card, _⟩ :=
    PaperLib.Matrix.exists_sparse_polyhedral_least_squares X A b hne V hd hV hVA hker' y
  refine ⟨βhat, T, ?_, fun i hi ↦ (bindsConstraint_def A b βhat i.1).mpr (hT i hi), hrank, ?_⟩
  · rw [isPolyhedralRegSol_iff, polyhedronSet_def]
    refine ⟨hβhat, fun β hβ ↦ ?_⟩
    rw [leastSquaresLoss_eq_withLp, leastSquaresLoss_eq_withLp]
    exact hmin_loss β hβ
  · simpa only [polyhedronDim_def] using hmin_card

/-- Transversal local uniqueness property (repaired per `Errata.lean`): when the joint kernel
`ker (Q * V) ⊓ ker ((A_{-S})_T * V)` is trivial, there is at most one `w` satisfying
`IsPolyhedronCombination Q A b x w` and binding every constraint in `T`. -/
theorem caratheodory_hull_local_uniqueness {m n p : Type*} [Finite m] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ)
    (hV : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0)
    (T : Finset {i // i ∉ maxAffineSet A b})
    (hkerT : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (((A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id).submatrix
            (Subtype.val : T → {i // i ∉ maxAffineSet A b}) id) * V).mulVecLin)
    {x : n → ℝ} {w₁ w₂ : p → ℝ}
    (hw₁ : IsPolyhedronCombination Q A b x w₁) (hT₁ : ∀ i ∈ T, BindsConstraint A b w₁ i.1)
    (hw₂ : IsPolyhedronCombination Q A b x w₂) (hT₂ : ∀ i ∈ T, BindsConstraint A b w₂ i.1) :
    w₁ = w₂ := by
  rw [isPolyhedronCombination_iff, polyhedronSet_def] at hw₁ hw₂
  simp_rw [bindsConstraint_def] at hT₁ hT₂
  have hd : Fintype.card (Fin (polyhedronDim A b)) = A.polyhedronDim b :=
    (Fintype.card_fin (polyhedronDim A b)).trans (polyhedronDim_def A b)
  have hkerT' := ker_inf_ker_eq_bot_of_forall (Q * V)
    (((A.submatrix (Subtype.val : {i // i ∉ A.polyhedronMaxAffineSet b} → m) id).submatrix
      (Subtype.val : T → {i // i ∉ A.polyhedronMaxAffineSet b}) id) * V) hkerT
  exact PaperLib.Matrix.unique_of_polyhedronBindingSet_ker_eq_bot Q A b V hd
    hV hVA T hkerT' hw₁.1 hw₁.2 hT₁ hw₂.1 hw₂.2 hT₂

/-- Existence of a locally unique sparse polyhedral representation: under the hypotheses of
`caratheodory_hull`, every `x ∈ polyhedronHull Q A b` admits a witness `w` and a full-row-rank
active constraint set `T` of cardinality `polyhedronDim A b - (Q * V).rank` such that `w` is the
unique `polyhedronSet A b`-combination of `Q` for `x` binding `T`. -/
theorem exists_locally_unique_caratheodory_hull {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (polyhedronSet A b).Nonempty)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ)
    (hV : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : maxAffineSet A b → m) id) * V = 0)
    (hker : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V).mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id * V).mulVecLin)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset {i // i ∉ maxAffineSet A b}),
      IsPolyhedronCombination Q A b x w ∧
      (∀ i ∈ T, BindsConstraint A b w i.1) ∧
      ((A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ maxAffineSet A b}) id).rank = T.card ∧
      T.card = polyhedronDim A b - (Q * V).rank ∧
      ∀ w' : p → ℝ, IsPolyhedronCombination Q A b x w' →
        (∀ i ∈ T, BindsConstraint A b w' i.1) → w' = w := by
  rw [polyhedronSet_def] at hne
  rw [polyhedronHull_def] at hx
  rw [maxAffineSet_def] at hVA hker ⊢
  have hd : Fintype.card (Fin (polyhedronDim A b)) = A.polyhedronDim b :=
    (Fintype.card_fin (polyhedronDim A b)).trans (polyhedronDim_def A b)
  have hker' := ker_inf_ker_eq_bot_of_forall (Q * V)
    (A.submatrix (Subtype.val : {i // i ∉ A.polyhedronMaxAffineSet b} → m) id * V) hker
  obtain ⟨w, T, hw, hQw, hT, hrank, _, hcard, _, huniq⟩ :=
    PaperLib.Matrix.exists_fullRowRank_binding_polyhedronHull Q A b hne V hd hV hVA hker' hx
  refine ⟨w, T, isPolyhedronCombination_iff.mpr ⟨by rwa [polyhedronSet_def], hQw⟩,
    fun i hi ↦ (bindsConstraint_def A b w i.1).mpr (hT i hi), hrank,
    hcard.trans (congrArg (· - (Q * V).rank) (polyhedronDim_def A b).symm),
    fun w' hw' hT' ↦ ?_⟩
  rw [isPolyhedronCombination_iff, polyhedronSet_def] at hw'
  exact huniq w' hw'.1 hw'.2 fun i hi ↦ (bindsConstraint_def A b w' i.1).mp (hT' i hi)

/-- Equivalent rank condition `Fintype.card p ≤ (Q * V).rank + A.rank` for the dimension bound in
`caratheodory_hull_local_uniqueness`. -/
theorem localUniqueness_rank_cond_iff {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (V : Matrix p (Fin (polyhedronDim A b)) ℝ) :
    polyhedronDim A b - (Q * V).rank ≤
      A.rank - (A.submatrix (Subtype.val : maxAffineSet A b → m) id).rank ↔
      Fintype.card p ≤ (Q * V).rank + A.rank := by
  let A_S := A.submatrix (Subtype.val : maxAffineSet A b → m) id
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrn_AS := LinearMap.finrank_range_add_finrank_ker A_S.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi ℝ] at hrn_A hrn_AS
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker A_S.mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
    ext i
    exact congrFun hu i.1
  have hker_finrank : Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker A_S.mulVecLin) :=
    Submodule.finrank_mono hker_le
  have hdim := polyhedronDim_eq A b
  change (Fintype.card p - A_S.rank) - (Q * V).rank ≤ A.rank - A_S.rank ↔
    Fintype.card p ≤ (Q * V).rank + A.rank
  omega

end CaratheodoryAndSparsity

end Papers.arxiv_2410_03014
