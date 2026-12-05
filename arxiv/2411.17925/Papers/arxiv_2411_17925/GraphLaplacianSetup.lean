module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2411_17925.OrderParameter

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Weighted Graph Laplacians, Order-Parameter Identity, and Pseudoinverses

This module formalizes the algebraic and spectral graph-theoretic foundations from Section 2.1 of
Abhiram Gorle, *Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Weighted incidence Laplacians and orientation independence**: the oriented weighted incidence
   Laplacian `weightedIncidenceLaplacian`, reduction `weightedIncidenceLaplacian_one` to
   `SimpleGraph.lapMatrix`, symmetry, nullspace annihilation of constant vectors, kernel rigidity
   for connected graphs with positive weights (`weightedIncidenceLaplacian_mulVec_eq_zero_iff`),
   Dirichlet quadratic form `dotProduct_weightedIncidenceLaplacian_mulVec`, identification with
   `Matrix.outLaplacian` (`weightedIncidenceLaplacian_eq_outLaplacian`), orientation independence
   (`weightedIncidenceLaplacian_eq_of_isOrientationOf`), positive semidefiniteness, Rayleigh
   comparisons with `G.algebraicConnectivity` and `G.maxLapEigenvalue`, and complete-graph
   Laplacian spectral identities (`dotProduct_lapMatrix_top_mulVec_eq`,
   `algebraicConnectivity_top_eq`, `maxLapEigenvalue_top_eq`).
2. **Order-parameter Laplacian identity and source erratum witness**: trigonometric identity
   `dotProduct_cos_sin_lapMatrix_eq`, the exact relation `one_sub_orderParameter_sq_eq` with
   `1 / N^2` normalization, and the explicit `Fin 2` witness
   `erratum_orderParameter_sq_line200_counterexample` showing that the `1 / N` prefactor written
   in Section 2.1 evaluates to `-1 ≠ 0` at `(0, π)`.
3. **Moore–Penrose pseudoinverses of Laplacians and reduced incidence matrices**: rank-one shift
   invertibility `isUnit_weightedIncidenceLaplacian_add_avg`, closed-form pseudoinverse
   `weightedIncidenceLaplacian_pinv_eq`, right/left inverse actions on mean-zero vectors,
   spectral operator norm bound `norm_weightedIncidenceLaplacian_pinv_mulVec_le` in terms of
   `1 / (c * G.algebraicConnectivity)`, and reduced orthonormal-basis pseudoinverse identities
   `reducedIncidence_pinv_eq`, `lapMatrix_pinv_eq`, and `sin_incMatrix_transpose_range_proj`.

## Main declarations

* `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_one`,
  `Papers.«arxiv-2411.17925».isSymm_weightedIncidenceLaplacian`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_mulVec_one`,
  `Papers.«arxiv-2411.17925».sum_weightedIncidenceLaplacian_mulVec`,
  `Papers.«arxiv-2411.17925».dotProduct_weightedIncidenceLaplacian_mulVec`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_eq_outLaplacian`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_eq_of_isOrientationOf`,
  `Papers.«arxiv-2411.17925».posSemidef_weightedIncidenceLaplacian`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_rayleigh_ge`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_rayleigh_ge_algebraicConnectivity`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_rayleigh_le`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_rayleigh_le_maxLapEigenvalue`,
  `Papers.«arxiv-2411.17925».dotProduct_lapMatrix_top_mulVec_eq`,
  `Papers.«arxiv-2411.17925».algebraicConnectivity_top_eq`,
  `Papers.«arxiv-2411.17925».maxLapEigenvalue_top_eq`: weighted incidence Laplacians and
  complete-graph spectral formulas.
* `Papers.«arxiv-2411.17925».dotProduct_cos_sin_lapMatrix_eq`,
  `Papers.«arxiv-2411.17925».one_sub_orderParameter_sq_eq_lapMatrix`,
  `Papers.«arxiv-2411.17925».one_sub_orderParameter_sq_eq_incMatrix`,
  `Papers.«arxiv-2411.17925».one_sub_orderParameter_sq_eq`,
  `Papers.«arxiv-2411.17925».erratum_orderParameter_sq_line200_counterexample`: order-parameter
  Laplacian identities and `Fin 2` erratum counterexample.
* `Papers.«arxiv-2411.17925».allOnesMatrix`,
  `Papers.«arxiv-2411.17925».isUnit_weightedIncidenceLaplacian_add_avg`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_pinv_eq`,
  `Papers.«arxiv-2411.17925».weightedIncidenceLaplacian_mulVec_pinv_mulVec`,
  `Papers.«arxiv-2411.17925».pinv_mulVec_weightedIncidenceLaplacian_mulVec`,
  `Papers.«arxiv-2411.17925».norm_weightedIncidenceLaplacian_pinv_mulVec_le`,
  `Papers.«arxiv-2411.17925».isUnit_reducedLaplacian`,
  `Papers.«arxiv-2411.17925».reducedIncidence_pinv_eq`,
  `Papers.«arxiv-2411.17925».lapMatrix_pinv_eq`,
  `Papers.«arxiv-2411.17925».sin_incMatrix_transpose_range_proj`: Moore–Penrose pseudoinverse
  calculus and norm bounds.

## Source correspondence

Formalizes the incidence-matrix, weighted-Laplacian, order-parameter, and Moore–Penrose
pseudoinverse results in Section 2.1 (`Mathematical Setup`, lines 148–218) and the half-angle
order-parameter identity used in Section 2.2 (line 287) of
`main.tex` (`arXiv:2411.17925`).

## Formalization notes

* **Missing `1 / N` factor in the Laplacian order-parameter formula (`main.tex`, Section 2.1,
  line 200)**: the source writes
  `r^2 = 1 - (1 / N) ([cos θ]^T L [cos θ] + [sin θ]^T L [sin θ])` for the complete-graph
  Laplacian `L`, omitting one factor of `1 / N`. The true identity has prefactor `1 / N^2`
  (`one_sub_orderParameter_sq_eq`, matching the source's own later formula
  `1 - r^2 = 4 ‖sin(B^T θ / 2)‖^2 / N^2` on line 287), as witnessed on `Fin 2` at `θ = ![0, π]`
  by `erratum_orderParameter_sq_line200_counterexample` (`r^2 = 0` vs. `-1`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2411_17925

/-! ### 1. Weighted Incidence Laplacian, Orientation Independence, and Complete-Graph Spectrum -/

section WeightedIncidenceLaplacian

/-- The oriented weighted incidence Laplacian `B * diagonal w * Bᵀ` of a directed graph `D` with
arc weights `w : V × V → ℝ`. -/
def weightedIncidenceLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) : Matrix V V ℝ :=
  D.incMatrix ℝ * Matrix.diagonal w * (D.incMatrix ℝ)ᵀ

theorem weightedIncidenceLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) :
    weightedIncidenceLaplacian D w =
      D.incMatrix ℝ * Matrix.diagonal w * (D.incMatrix ℝ)ᵀ :=
  rfl

/-- With unit weights `fun _ ↦ 1`, `weightedIncidenceLaplacian D (fun _ ↦ 1)` equals `G.lapMatrix ℝ`
for any orientation `D` of `G`. -/
theorem weightedIncidenceLaplacian_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    weightedIncidenceLaplacian D (fun _ ↦ 1) = G.lapMatrix ℝ := by
  simp only [weightedIncidenceLaplacian_def, Matrix.diagonal_one, Matrix.mul_one,
    hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]

/-- The weighted incidence Laplacian `weightedIncidenceLaplacian D w` is symmetric. -/
theorem isSymm_weightedIncidenceLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) :
    (weightedIncidenceLaplacian D w).IsSymm := by
  rw [weightedIncidenceLaplacian_def, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Constant vectors lie in the right kernel of `weightedIncidenceLaplacian D w`. -/
theorem weightedIncidenceLaplacian_mulVec_const {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) (c : ℝ) :
    weightedIncidenceLaplacian D w *ᵥ (fun _ ↦ c) = 0 := by
  have hker : (D.incMatrix ℝ)ᵀ *ᵥ (fun _ : V ↦ c) = 0 := by
    ext e
    rw [D.incMatrix_transpose_mulVec_apply ℝ (fun _ ↦ c) e, Pi.zero_apply]
    split_ifs <;> simp
  rw [weightedIncidenceLaplacian_def, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]

/-- The all-ones vector lies in the right kernel of `weightedIncidenceLaplacian D w`. -/
theorem weightedIncidenceLaplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) :
    weightedIncidenceLaplacian D w *ᵥ 1 = 0 :=
  weightedIncidenceLaplacian_mulVec_const D w 1

/-- Every vector in the column space of `weightedIncidenceLaplacian D w` has zero coordinate sum. -/
theorem sum_weightedIncidenceLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) (x : V → ℝ) :
    ∑ i : V, (weightedIncidenceLaplacian D w *ᵥ x) i = 0 := by
  calc
    ∑ i : V, (weightedIncidenceLaplacian D w *ᵥ x) i
        = (1 : V → ℝ) ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) := by simp [dotProduct]
    _ = ((weightedIncidenceLaplacian D w)ᵀ *ᵥ 1) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (weightedIncidenceLaplacian D w *ᵥ 1) ⬝ᵥ x := by
          rw [(isSymm_weightedIncidenceLaplacian D w).eq]
    _ = 0 := by rw [weightedIncidenceLaplacian_mulVec_one, zero_dotProduct]

/-- Quadratic-form Dirichlet identity for `weightedIncidenceLaplacian D w`. -/
theorem dotProduct_weightedIncidenceLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) =
      ∑ e : V × V, if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then w e * (x e.2 - x e.1) ^ 2 else 0 := by
  have h1 : x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) =
      ((D.incMatrix ℝ)ᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal w *ᵥ ((D.incMatrix ℝ)ᵀ *ᵥ x)) := by
    rw [weightedIncidenceLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, D.incMatrix_transpose_mulVec_apply ℝ]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

private lemma eq_of_isSymm_of_dotProduct_mulVec_eq {V : Type*} [Fintype V]
    {M₁ M₂ : Matrix V V ℝ} (h1 : M₁.IsSymm) (h2 : M₂.IsSymm)
    (h : ∀ x : V → ℝ, x ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ x)) :
    M₁ = M₂ := by
  classical
  let M : Matrix V V ℝ := M₁ - M₂
  have hMsym : M.IsSymm := h1.sub h2
  have hMq : ∀ x : V → ℝ, x ⬝ᵥ (M *ᵥ x) = 0 := fun x ↦ by
    simp only [M, Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hbasis : ∀ i j : V, Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ)) = M i j := fun i j ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  ext i j
  have hii : M i i = 0 := by simpa [hbasis i i] using hMq (Pi.single i 1)
  have hjj : M j j = 0 := by simpa [hbasis j j] using hMq (Pi.single j 1)
  have hij_sum := hMq (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    hbasis i i, hbasis i j, hbasis j i, hbasis j j, hii, hjj, hMsym.apply i j] at hij_sum
  exact sub_eq_zero.mp (by linarith : M i j = 0)

private lemma dotProduct_weightedIncidenceLaplacian_of_isOrientationOf
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (weightedIncidenceLaplacian D (fun e ↦ A e.1 e.2) *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then A u v * (x u - x v) ^ 2 else 0 := by
  rw [dotProduct_weightedIncidenceLaplacian_mulVec, Fintype.sum_prod_type]
  let f : V → V → ℝ := fun u v ↦
    if D.Adj u v ∧ u ≠ v then A u v * (x v - x u) ^ 2 else 0
  change ∑ u : V, ∑ v : V, f u v =
    (2 : ℝ)⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then A u v * (x u - x v) ^ 2 else 0
  have hcomm : ∑ u : V, ∑ v : V, f u v = ∑ u : V, ∑ v : V, f v u := Finset.sum_comm
  have hpair :
      (∑ u : V, ∑ v : V, f u v) + (∑ u : V, ∑ v : V, f v u) =
        ∑ u : V, ∑ v : V, if G.Adj u v then A u v * (x u - x v) ^ 2 else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte]
      rcases hD.adj_or_adj_of_adj huv with h1 | h2
      · have hne : u ≠ v := hD.isLoopless.ne_of_adj h1
        have hn2 : ¬ D.Adj v u := hD.isOriented.not_adj_symm h1
        simp only [f, h1, hn2, false_and, ↓reduceIte, add_zero]
        split_ifs with hcond
        · ring
        · exact False.elim (hcond ⟨trivial, hne⟩)
      · have hne : v ≠ u := hD.isLoopless.ne_of_adj h2
        have hn1 : ¬ D.Adj u v := hD.isOriented.not_adj_symm h2
        simp only [f, h2, hn1, false_and, ↓reduceIte, zero_add, hA.apply v u]
        split_ifs with hcond
        · rfl
        · exact False.elim (hcond ⟨trivial, hne⟩)
    · have hn1 : ¬ D.Adj u v := fun h ↦ huv (hD.adj_of_adj h)
      have hn2 : ¬ D.Adj v u := fun h ↦ huv (hD.adj_of_adj h).symm
      simp [f, huv, hn1, hn2]
  linarith

/-- For any orientation `D` of `G` and any symmetric matrix `A` supported on the edges of `G`,
`weightedIncidenceLaplacian D (fun e ↦ A e.1 e.2)` coincides with `Matrix.outLaplacian A`. -/
theorem weightedIncidenceLaplacian_eq_outLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ u v, ¬G.Adj u v → A u v = 0) :
    weightedIncidenceLaplacian D (fun e ↦ A e.1 e.2) = Matrix.outLaplacian A := by
  classical
  refine eq_of_isSymm_of_dotProduct_mulVec_eq
    (isSymm_weightedIncidenceLaplacian D _) ((Matrix.isSymm_outLaplacian_iff A).mpr hA) fun x ↦ ?_
  rw [dotProduct_weightedIncidenceLaplacian_of_isOrientationOf hD hA x,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hA.isWeightBalanced x]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v <;> simp [huv, hsupp]

/-- Orientation independence of the weighted incidence Laplacian for any symmetric weight matrix
`A`. -/
theorem weightedIncidenceLaplacian_eq_of_isOrientationOf {V : Type*} [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} {G : SimpleGraph V} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (hD₁ : D₁.IsOrientationOf G) (hD₂ : D₂.IsOrientationOf G)
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    weightedIncidenceLaplacian D₁ (fun e ↦ A e.1 e.2) =
      weightedIncidenceLaplacian D₂ (fun e ↦ A e.1 e.2) := by
  classical
  exact eq_of_isSymm_of_dotProduct_mulVec_eq
    (isSymm_weightedIncidenceLaplacian D₁ _) (isSymm_weightedIncidenceLaplacian D₂ _)
    fun x ↦ (dotProduct_weightedIncidenceLaplacian_of_isOrientationOf hD₁ hA x).trans
      (dotProduct_weightedIncidenceLaplacian_of_isOrientationOf hD₂ hA x).symm

/-- Nonnegative arc weights yield a positive semidefinite weighted incidence Laplacian. -/
theorem posSemidef_weightedIncidenceLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {w : V × V → ℝ}
    (hw : ∀ e, D.Adj e.1 e.2 ∧ e.1 ≠ e.2 → 0 ≤ w e) :
    (weightedIncidenceLaplacian D w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedIncidenceLaplacian D w)) fun x ↦ ?_
  rw [star_trivial, dotProduct_weightedIncidenceLaplacian_mulVec]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs with he
  · exact mul_nonneg (hw e he) (sq_nonneg _)
  · exact le_rfl

/-- For a connected graph `G`, an orientation `D`, and strictly positive arc weights `w`, the
right kernel of `weightedIncidenceLaplacian D w` consists solely of constant vectors. -/
theorem weightedIncidenceLaplacian_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e) (x : V → ℝ) :
    weightedIncidenceLaplacian D w *ᵥ x = 0 ↔ ∀ u v : V, x u = x v := by
  refine ⟨fun hx ↦ ?_, fun hconst ↦ ?_⟩
  · have hq : x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [dotProduct_weightedIncidenceLaplacian_mulVec] at hq
    have hnonneg : ∀ e ∈ (Finset.univ : Finset (V × V)),
        0 ≤ if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then w e * (x e.2 - x e.1) ^ 2 else 0 := fun e _ ↦ by
      split_ifs with he
      · exact mul_nonneg (hw e he.1).le (sq_nonneg _)
      · exact le_rfl
    have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
      rcases hD.adj_or_adj_of_adj huv with h1 | h2
      · have hne : u ≠ v := hD.isLoopless.ne_of_adj h1
        have he0 : w (u, v) * (x v - x u) ^ 2 = 0 := by
          simpa [h1, hne] using
            (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hq (u, v) (Finset.mem_univ _)
        have hsub : x v - x u = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp he0).resolve_left (hw (u, v) h1).ne')
        exact (sub_eq_zero.mp hsub).symm
      · have hne : v ≠ u := hD.isLoopless.ne_of_adj h2
        have he0 : w (v, u) * (x u - x v) ^ 2 = 0 := by
          simpa [h2, hne] using
            (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hq (v, u) (Finset.mem_univ _)
        have hsub : x u - x v = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp he0).resolve_left (hw (v, u) h2).ne')
        exact sub_eq_zero.mp hsub
    intro u v
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  · obtain ⟨v₀⟩ := hG.nonempty
    have hx : x = fun _ ↦ x v₀ := funext fun v ↦ hconst v v₀
    rw [hx]
    exact weightedIncidenceLaplacian_mulVec_const D w (x v₀)

/-- Rayleigh lower comparison between `weightedIncidenceLaplacian D w` and `G.lapMatrix ℝ`. -/
theorem weightedIncidenceLaplacian_rayleigh_ge {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) {w : V × V → ℝ} {c : ℝ}
    (hw : ∀ e, D.Adj e.1 e.2 → c ≤ w e) (x : V → ℝ) :
    c * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ≤ x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) := by
  rw [← weightedIncidenceLaplacian_one hD, dotProduct_weightedIncidenceLaplacian_mulVec,
    dotProduct_weightedIncidenceLaplacian_mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · simpa using mul_le_mul_of_nonneg_right (hw e he.1) (sq_nonneg _)
  · rw [mul_zero]

/-- Mean-zero Rayleigh lower bound `c * G.algebraicConnectivity * (x ⬝ᵥ x)` for
`weightedIncidenceLaplacian D w`. -/
theorem weightedIncidenceLaplacian_rayleigh_ge_algebraicConnectivity
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {w : V × V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ e, D.Adj e.1 e.2 → c ≤ w e)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    c * G.algebraicConnectivity * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) := by
  classical
  calc
    c * G.algebraicConnectivity * (x ⬝ᵥ x)
        = c * (G.algebraicConnectivity * (x ⬝ᵥ x)) := by ring
    _ ≤ c * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :=
          mul_le_mul_of_nonneg_left (G.lapMatrix_rayleigh_sandwich hx).1 hc
    _ ≤ x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) :=
          weightedIncidenceLaplacian_rayleigh_ge hD hw x

/-- Rayleigh upper comparison between `weightedIncidenceLaplacian D w` and `G.lapMatrix ℝ`. -/
theorem weightedIncidenceLaplacian_rayleigh_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) {w : V × V → ℝ} {C : ℝ}
    (hw : ∀ e, D.Adj e.1 e.2 → w e ≤ C) (x : V → ℝ) :
    x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) ≤ C * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
  rw [← weightedIncidenceLaplacian_one hD, dotProduct_weightedIncidenceLaplacian_mulVec,
    dotProduct_weightedIncidenceLaplacian_mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · simpa using mul_le_mul_of_nonneg_right (hw e he.1) (sq_nonneg _)
  · rw [mul_zero]

/-- Spectral Rayleigh upper bound `C * G.maxLapEigenvalue * (x ⬝ᵥ x)` for
`weightedIncidenceLaplacian D w`. -/
theorem weightedIncidenceLaplacian_rayleigh_le_maxLapEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {w : V × V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ e, D.Adj e.1 e.2 → w e ≤ C)
    (x : V → ℝ) :
    x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) ≤ C * G.maxLapEigenvalue * (x ⬝ᵥ x) := by
  classical
  calc
    x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x)
        ≤ C * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :=
          weightedIncidenceLaplacian_rayleigh_le hD hw x
    _ ≤ C * (G.maxLapEigenvalue * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue x) hC
    _ = C * G.maxLapEigenvalue * (x ⬝ᵥ x) := by ring

private lemma lapMatrix_top_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (i : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x) i = (Fintype.card V : ℝ) * x i - ∑ j : V, x j := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have hsum :
      (∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, (x i - x j)) =
        ∑ j : V, (x i - x j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hij : j = i := by simpa [SimpleGraph.mem_neighborFinset] using hj
    rw [hij, sub_self]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Complete-graph Laplacian quadratic form:
`x ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x) = Fintype.card V * (x ⬝ᵥ x) - (∑ v : V, x v) ^ 2`. -/
theorem dotProduct_lapMatrix_top_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    x ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x) =
      (Fintype.card V : ℝ) * (x ⬝ᵥ x) - (∑ v : V, x v) ^ 2 := by
  simp only [dotProduct, lapMatrix_top_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 :
      (∑ i : V, x i * ((Fintype.card V : ℝ) * x i)) =
        (Fintype.card V : ℝ) * ∑ i : V, x i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : V, x i * ∑ j : V, x j) = (∑ v : V, x v) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  rw [h1, h2]

/-- On any vertex type with `2 ≤ Fintype.card V`, the algebraic connectivity of
`(⊤ : SimpleGraph V)` equals `Fintype.card V`. -/
theorem algebraicConnectivity_top_eq {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).algebraicConnectivity = Fintype.card V := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu1, hu0, heig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
  have htop : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u = (Fintype.card V : ℝ) • u := by
    ext i
    rw [lapMatrix_top_mulVec_apply, hu0, sub_zero, Pi.smul_apply, smul_eq_mul]
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  exact smul_left_injective ℝ hu_ne (heig.symm.trans htop)

/-- On any vertex type with `2 ≤ Fintype.card V`, the maximum Laplacian eigenvalue of
`(⊤ : SimpleGraph V)` equals `Fintype.card V`. -/
theorem maxLapEigenvalue_top_eq {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).maxLapEigenvalue = Fintype.card V := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < Fintype.card V := by omega
  refine le_antisymm ?_ ?_
  · let hH := (⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let y : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hymax : y ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ y) =
        (⊤ : SimpleGraph V).maxLapEigenvalue := by
      rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
        SimpleGraph.maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    rw [← hymax, dotProduct_lapMatrix_top_mulVec_eq, hy1, mul_one]
    linarith [sq_nonneg (∑ v : V, y v)]
  · rw [← algebraicConnectivity_top_eq hV]
    exact SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue (⊤ : SimpleGraph V)

end WeightedIncidenceLaplacian

/-! ### 2. Order Parameter Laplacian Identity and Source Erratum Counterexample -/

section OrderParameterLaplacian

/-- Trigonometric Laplacian quadratic-form identity: for any orientation `D` of `G` and phase
vector `θ : V → ℝ`,
`(cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (cos ∘ θ)) + (sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (sin ∘ θ))`
equals `4 * ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2`. -/
theorem dotProduct_cos_sin_lapMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (θ : V → ℝ) :
    (Real.cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
        (Real.sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.sin ∘ θ)) =
      4 * ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2 := by
  rw [← weightedIncidenceLaplacian_one hD, dotProduct_weightedIncidenceLaplacian_mulVec,
    dotProduct_weightedIncidenceLaplacian_mulVec, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [D.incMatrix_transpose_mulVec_apply ℝ θ e]
  split_ifs with he
  · have hcos2 : Real.cos (θ e.2 - θ e.1) = 1 - 2 * Real.sin ((θ e.2 - θ e.1) / 2) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq ((θ e.2 - θ e.1) / 2)
      have h2 := Real.cos_two_mul ((θ e.2 - θ e.1) / 2)
      rw [show 2 * ((θ e.2 - θ e.1) / 2) = θ e.2 - θ e.1 by ring] at h2
      linarith
    have hsub := Real.cos_sub (θ e.2) (θ e.1)
    have hpyth1 := Real.sin_sq_add_cos_sq (θ e.1)
    have hpyth2 := Real.sin_sq_add_cos_sq (θ e.2)
    simp only [Function.comp_apply, one_mul]
    linarith
  · simp

/-- Complete-graph Laplacian identity for `1 - orderParameter θ ^ 2` with `1 / N^2`
normalization. -/
theorem one_sub_orderParameter_sq_eq_lapMatrix {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (θ : V → ℝ) :
    1 - orderParameter θ ^ 2 =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        ((Real.cos ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
          (Real.sin ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set N : ℝ := (Fintype.card V : ℝ)
  have hcast : ((Fintype.card V : ℂ)⁻¹) = ((N⁻¹ : ℝ) : ℂ) := by push_cast [N]; rfl
  have hre : (orderParameterComplex θ).re = N⁻¹ * ∑ j : V, Real.cos (θ j) := by
    rw [orderParameterComplex_def, hcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re]
  have him : (orderParameterComplex θ).im = N⁻¹ * ∑ j : V, Real.sin (θ j) := by
    rw [orderParameterComplex_def, hcast, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.exp_ofReal_mul_I, Complex.sin_ofReal_re]
  have hr_sq : orderParameter θ ^ 2 =
      (N ^ 2)⁻¹ * ((∑ j : V, Real.cos (θ j)) ^ 2 + (∑ j : V, Real.sin (θ j)) ^ 2) := by
    rw [orderParameter_def, Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hquad :
      (Real.cos ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
          (Real.sin ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.sin ∘ θ)) =
        N ^ 2 - ((∑ j : V, Real.cos (θ j)) ^ 2 + (∑ j : V, Real.sin (θ j)) ^ 2) := by
    rw [dotProduct_lapMatrix_top_mulVec_eq, dotProduct_lapMatrix_top_mulVec_eq]
    have hdot :
        (Real.cos ∘ θ) ⬝ᵥ (Real.cos ∘ θ) + (Real.sin ∘ θ) ⬝ᵥ (Real.sin ∘ θ) = N := by
      simp only [dotProduct, Function.comp_apply, ← Finset.sum_add_distrib]
      have h1 : ∀ j : V, Real.cos (θ j) * Real.cos (θ j) + Real.sin (θ j) * Real.sin (θ j) = 1 :=
        fun j ↦ by linear_combination Real.sin_sq_add_cos_sq (θ j)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]
    calc
      N * ((Real.cos ∘ θ) ⬝ᵥ (Real.cos ∘ θ)) - (∑ v : V, Real.cos (θ v)) ^ 2 +
          (N * ((Real.sin ∘ θ) ⬝ᵥ (Real.sin ∘ θ)) - (∑ v : V, Real.sin (θ v)) ^ 2)
          = N * ((Real.cos ∘ θ) ⬝ᵥ (Real.cos ∘ θ) + (Real.sin ∘ θ) ⬝ᵥ (Real.sin ∘ θ)) -
              ((∑ v : V, Real.cos (θ v)) ^ 2 + (∑ v : V, Real.sin (θ v)) ^ 2) := by ring
      _ = N ^ 2 - ((∑ v : V, Real.cos (θ v)) ^ 2 + (∑ v : V, Real.sin (θ v)) ^ 2) := by
            rw [hdot, ← sq]
  rw [hr_sq, hquad]
  field_simp [hN0]

/-- Half-angle incidence form of `1 - orderParameter θ ^ 2` for any orientation `D` of the complete
graph `(⊤ : SimpleGraph V)`. -/
theorem one_sub_orderParameter_sq_eq_incMatrix {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (θ : V → ℝ) :
    1 - orderParameter θ ^ 2 =
      (4 / (Fintype.card V : ℝ) ^ 2) *
        ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2 := by
  rw [one_sub_orderParameter_sq_eq_lapMatrix θ, dotProduct_cos_sin_lapMatrix_eq hD θ]
  ring

/-- Combined Laplacian and incidence-matrix identities for `1 - orderParameter θ ^ 2`. -/
theorem one_sub_orderParameter_sq_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (θ : V → ℝ) :
    1 - orderParameter θ ^ 2 =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ((Real.cos ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
            (Real.sin ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) ∧
      ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ((Real.cos ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
            (Real.sin ∘ θ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) =
        (4 / (Fintype.card V : ℝ) ^ 2) *
          ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2 :=
  ⟨one_sub_orderParameter_sq_eq_lapMatrix θ,
    (one_sub_orderParameter_sq_eq_lapMatrix θ).symm.trans
      (one_sub_orderParameter_sq_eq_incMatrix hD θ)⟩

/-- Counterexample on `Fin 2` at `θ = ![0, Real.pi]` to the unnormalized `1 / N` prefactor in the
order-parameter formula of Section 2.1 (`main.tex`, line 200): `orderParameter θ ^ 2 = 0`, whereas
`1 - (2 : ℝ)⁻¹ * ((cos ∘ θ) ⬝ᵥ (L *ᵥ (cos ∘ θ)) + (sin ∘ θ) ⬝ᵥ (L *ᵥ (sin ∘ θ))) = -1 ≠ 0`. -/
theorem erratum_orderParameter_sq_line200_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ : Fin 2 → ℝ := ![0, Real.pi]
    orderParameter θ ^ 2 = 0 ∧
      1 - ((Fintype.card (Fin 2) : ℝ))⁻¹ *
        ((Real.cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
          (Real.sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) = -1 ∧
      1 - ((Fintype.card (Fin 2) : ℝ))⁻¹ *
        ((Real.cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
          (Real.sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) ≠
        orderParameter θ ^ 2 := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set θ : Fin 2 → ℝ := ![0, Real.pi]
  have hr : orderParameter θ ^ 2 = 0 := by
    have hc : orderParameterComplex θ = 0 := by
      rw [orderParameterComplex_def, Fin.sum_univ_two]
      simp [θ, Complex.exp_pi_mul_I]
    rw [orderParameter_def, hc, norm_zero, zero_pow two_ne_zero]
  have hquad :
      (Real.cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
        (Real.sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.sin ∘ θ)) = 4 := by
    rw [dotProduct_lapMatrix_top_mulVec_eq, dotProduct_lapMatrix_top_mulVec_eq]
    simp [dotProduct, Fin.sum_univ_two, θ]
    norm_num
  have hbad :
      1 - ((Fintype.card (Fin 2) : ℝ))⁻¹ *
        ((Real.cos ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.cos ∘ θ)) +
          (Real.sin ∘ θ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Real.sin ∘ θ))) = -1 := by
    rw [hquad, Fintype.card_fin]
    norm_num
  exact ⟨hr, hbad, by rw [hr, hbad]; norm_num⟩

end OrderParameterLaplacian

/-! ### 3. Moore–Penrose Pseudoinverses of Weighted and Combinatorial Laplacians -/

section Pseudoinverses

/-- The all-ones matrix `Matrix.of fun _ _ ↦ 1 : Matrix V V ℝ`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.of fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem allOnesMatrix_apply {V : Type*} (u v : V) :
    allOnesMatrix V u v = 1 :=
  rfl

private noncomputable def avgProj (V : Type*) [Fintype V] : Matrix V V ℝ :=
  ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V

private lemma isSymm_avgProj (V : Type*) [Fintype V] : (avgProj V).IsSymm := by
  ext u v
  simp [avgProj]

private lemma avgProj_mul_self (V : Type*) [Fintype V] [Nonempty V] :
    avgProj V * avgProj V = avgProj V := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u v
  simp only [avgProj, Matrix.mul_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN0]

private lemma avgProj_mulVec_apply {V : Type*} [Fintype V] (x : V → ℝ) (u : V) :
    (avgProj V *ᵥ x) u = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, x v := by
  simp [avgProj, Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma avgProj_mulVec_eq_zero_of_sum_eq_zero {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    avgProj V *ᵥ x = 0 := by
  ext u
  rw [avgProj_mulVec_apply, hx, mul_zero, Pi.zero_apply]

private lemma weightedIncidenceLaplacian_mul_avgProj {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) :
    weightedIncidenceLaplacian D w * avgProj V = 0 := by
  ext u v
  have h1 := congr_fun (weightedIncidenceLaplacian_mulVec_one D w) u
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
  simp only [avgProj, Matrix.mul_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul,
    mul_one, ← Finset.sum_mul, h1, zero_mul]
  rfl

private lemma avgProj_mul_weightedIncidenceLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V × V → ℝ) :
    avgProj V * weightedIncidenceLaplacian D w = 0 := by
  calc
    avgProj V * weightedIncidenceLaplacian D w
        = (avgProj V)ᵀ * (weightedIncidenceLaplacian D w)ᵀ := by
          rw [(isSymm_avgProj V).eq, (isSymm_weightedIncidenceLaplacian D w).eq]
    _ = (weightedIncidenceLaplacian D w * avgProj V)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 0 := by rw [weightedIncidenceLaplacian_mul_avgProj, Matrix.transpose_zero]

/-- For a connected graph `G`, an orientation `D`, and strictly positive arc weights `w`, adding
`(Fintype.card V)⁻¹ • allOnesMatrix V` to `weightedIncidenceLaplacian D w` yields an invertible
matrix. -/
theorem isUnit_weightedIncidenceLaplacian_add_avg {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e) :
    IsUnit (weightedIncidenceLaplacian D w + ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V) := by
  have : Nonempty V := hG.nonempty
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y₁ y₂ hy
  have hx : (weightedIncidenceLaplacian D w + avgProj V) *ᵥ (y₁ - y₂) = 0 := by
    change (weightedIncidenceLaplacian D w + avgProj V) *ᵥ y₁ =
      (weightedIncidenceLaplacian D w + avgProj V) *ᵥ y₂ at hy
    rw [Matrix.mulVec_sub, hy, sub_self]
  set x : V → ℝ := y₁ - y₂
  have hquad : x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) +
      (Fintype.card V : ℝ)⁻¹ * (∑ v : V, x v) ^ 2 = 0 := by
    have hp : x ⬝ᵥ (avgProj V *ᵥ x) = (Fintype.card V : ℝ)⁻¹ * (∑ v : V, x v) ^ 2 := by
      simp only [dotProduct, avgProj_mulVec_apply, ← Finset.sum_mul, sq]
      ring
    have h0 := congrArg (x ⬝ᵥ ·) hx
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_zero, hp] at h0
    exact h0
  have hpsd : 0 ≤ x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) := by
    have h := (posSemidef_weightedIncidenceLaplacian D
      fun e he ↦ (hw e he.1).le).dotProduct_mulVec_nonneg x
    simpa [star_trivial] using h
  have hp_nn : 0 ≤ (Fintype.card V : ℝ)⁻¹ * (∑ v : V, x v) ^ 2 := by positivity
  have hLw0 : x ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ x) = 0 := by linarith
  have hsum0 : ∑ v : V, x v = 0 := by
    have hsq0 : (Fintype.card V : ℝ)⁻¹ * (∑ v : V, x v) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left (inv_ne_zero hNpos.ne'))
  have hmulVec0 : weightedIncidenceLaplacian D w *ᵥ x = 0 := by
    rw [Matrix.add_mulVec, avgProj_mulVec_eq_zero_of_sum_eq_zero hsum0, add_zero] at hx
    exact hx
  have hconst := (weightedIncidenceLaplacian_mulVec_eq_zero_iff hD hG hw x).mp hmulVec0
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hmul0 : (Fintype.card V : ℝ) * x u₀ = 0 := by
    have hs : ∑ v : V, x v = (Fintype.card V : ℝ) * x u₀ := by
      rw [Finset.sum_congr rfl fun v _ ↦ hconst v u₀, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    linarith
  have hxu₀ : x u₀ = 0 := (mul_eq_zero.mp hmul0).resolve_left hNpos.ne'
  ext v
  exact sub_eq_zero.mp ((hconst v u₀).trans hxu₀)

private lemma weightedIncidenceLaplacian_add_avg_inv_facts {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e) :
    let M : Matrix V V ℝ := weightedIncidenceLaplacian D w + avgProj V
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  intro M
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_weightedIncidenceLaplacian_add_avg hD hG hw)
  exact ⟨M.mul_nonsing_inv hdet, M.nonsing_inv_mul hdet⟩

/-- Closed-form Moore–Penrose pseudoinverse of `weightedIncidenceLaplacian D w`:
`(L_W).pinv = (L_W + N⁻¹ • allOnesMatrix V)⁻¹ - N⁻¹ • allOnesMatrix V`. -/
theorem weightedIncidenceLaplacian_pinv_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e) :
    (weightedIncidenceLaplacian D w).pinv =
      (weightedIncidenceLaplacian D w + ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V)⁻¹ -
        ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V := by
  have : Nonempty V := hG.nonempty
  set L : Matrix V V ℝ := weightedIncidenceLaplacian D w
  set P : Matrix V V ℝ := avgProj V
  set M : Matrix V V ℝ := L + P
  obtain ⟨hMM, hM'M⟩ := weightedIncidenceLaplacian_add_avg_inv_facts hD hG hw
  have hLP : L * P = 0 := weightedIncidenceLaplacian_mul_avgProj D w
  have hPL : P * L = 0 := avgProj_mul_weightedIncidenceLaplacian D w
  have hPP : P * P = P := avgProj_mul_self V
  have hM_sub : M * (1 - P) = L := by
    calc
      M * (1 - P) = (L + P) - (L * P + P * P) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
      _ = L := by rw [hLP, hPP]; abel
  have hsub_M : (1 - P) * M = L := by
    calc
      (1 - P) * M = (L + P) - (P * L + P * P) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add]
      _ = L := by rw [hPL, hPP]; abel
  have hMP_eq : M * P = P := by rw [Matrix.add_mul, hLP, hPP, zero_add]
  have hMinvL : M⁻¹ * L = 1 - P := by
    rw [← hM_sub, ← Matrix.mul_assoc, hM'M, Matrix.one_mul]
  have hLMinv : L * M⁻¹ = 1 - P := by
    rw [← hsub_M, Matrix.mul_assoc, hMM, Matrix.mul_one]
  have hPM_eq : P * M = P := by rw [Matrix.mul_add, hPL, hPP, zero_add]
  have hPMinv : P * M⁻¹ = P := by
    calc
      P * M⁻¹ = (P * M) * M⁻¹ := by rw [hPM_eq]
      _ = P * (M * M⁻¹) := Matrix.mul_assoc _ _ _
      _ = P := by rw [hMM, Matrix.mul_one]
  have hLG : L * (M⁻¹ - P) = 1 - P := by rw [Matrix.mul_sub, hLMinv, hLP, sub_zero]
  have hGL : (M⁻¹ - P) * L = 1 - P := by rw [Matrix.sub_mul, hMinvL, hPL, sub_zero]
  have hHerm : (1 - P : Matrix V V ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one).sub (isSymm_avgProj V))
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hLG ▸ hHerm, hGL ▸ hHerm⟩
  · change L * (M⁻¹ - P) * L = L
    rw [hLG, Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
  · change (M⁻¹ - P) * L * (M⁻¹ - P) = M⁻¹ - P
    rw [hGL, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hPMinv, hPP]
    abel

/-- Right-inverse action of `(weightedIncidenceLaplacian D w).pinv` on mean-zero vectors, together
with zero coordinate sum of the resulting potential vector. -/
theorem weightedIncidenceLaplacian_mulVec_pinv_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e)
    {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    weightedIncidenceLaplacian D w *ᵥ ((weightedIncidenceLaplacian D w).pinv *ᵥ y) = y ∧
      ∑ v : V, ((weightedIncidenceLaplacian D w).pinv *ᵥ y) v = 0 := by
  have : Nonempty V := hG.nonempty
  set L : Matrix V V ℝ := weightedIncidenceLaplacian D w
  set P : Matrix V V ℝ := avgProj V
  set M : Matrix V V ℝ := L + P
  obtain ⟨hMM, _⟩ := weightedIncidenceLaplacian_add_avg_inv_facts hD hG hw
  have hPy : P *ᵥ y = 0 := avgProj_mulVec_eq_zero_of_sum_eq_zero hy
  have hpinv : L.pinv = M⁻¹ - P := weightedIncidenceLaplacian_pinv_eq hD hG hw
  have hpinv_y : L.pinv *ᵥ y = M⁻¹ *ᵥ y := by
    rw [hpinv, Matrix.sub_mulVec, hPy, sub_zero]
  have hMy : L *ᵥ (M⁻¹ *ᵥ y) + P *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [← Matrix.add_mulVec]
    change M *ᵥ (M⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hsum_z : ∑ v : V, (M⁻¹ *ᵥ y) v = 0 := by
    have h1sum := congrArg (fun f : V → ℝ ↦ ∑ v : V, f v) hMy
    simp_rw [Pi.add_apply, Finset.sum_add_distrib] at h1sum
    rw [sum_weightedIncidenceLaplacian_mulVec, zero_add, hy] at h1sum
    have hPsum : ∑ v : V, (P *ᵥ (M⁻¹ *ᵥ y)) v = ∑ v : V, (M⁻¹ *ᵥ y) v := by
      simp_rw [P, avgProj_mulVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hN0]
    exact hPsum.symm.trans h1sum
  have hPz : P *ᵥ (M⁻¹ *ᵥ y) = 0 := avgProj_mulVec_eq_zero_of_sum_eq_zero hsum_z
  have hLpinvy : L *ᵥ (L.pinv *ᵥ y) = y := by
    rw [hpinv_y]
    rw [hPz, add_zero] at hMy
    exact hMy
  exact ⟨hLpinvy, by rw [hpinv_y]; exact hsum_z⟩

/-- Left-inverse action of `(weightedIncidenceLaplacian D w).pinv` on mean-zero vectors. -/
theorem pinv_mulVec_weightedIncidenceLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} (hw : ∀ e, D.Adj e.1 e.2 → 0 < w e)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    (weightedIncidenceLaplacian D w).pinv *ᵥ (weightedIncidenceLaplacian D w *ᵥ x) = x := by
  have : Nonempty V := hG.nonempty
  set L : Matrix V V ℝ := weightedIncidenceLaplacian D w
  set P : Matrix V V ℝ := avgProj V
  set M : Matrix V V ℝ := L + P
  obtain ⟨_, hM'M⟩ := weightedIncidenceLaplacian_add_avg_inv_facts hD hG hw
  have hPL : P * L = 0 := avgProj_mul_weightedIncidenceLaplacian D w
  have hPx : P *ᵥ x = 0 := avgProj_mulVec_eq_zero_of_sum_eq_zero hx
  have hMx : M *ᵥ x = L *ᵥ x := by rw [Matrix.add_mulVec, hPx, add_zero]
  rw [weightedIncidenceLaplacian_pinv_eq hD hG hw]
  calc
    (M⁻¹ - P) *ᵥ (L *ᵥ x)
        = M⁻¹ *ᵥ (M *ᵥ x) - P *ᵥ (L *ᵥ x) := by rw [Matrix.sub_mulVec, hMx]
    _ = (M⁻¹ * M) *ᵥ x - (P * L) *ᵥ x := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = x := by rw [hM'M, Matrix.one_mulVec, hPL, Matrix.zero_mulVec, sub_zero]

/-- Spectral operator-norm bound for `(weightedIncidenceLaplacian D w).pinv` on mean-zero
vectors when every arc weight is bounded below by `c > 0`:
`‖WithLp.toLp 2 ((weightedIncidenceLaplacian D w).pinv *ᵥ y)‖ ≤`
`‖WithLp.toLp 2 y‖ / (c * G.algebraicConnectivity)`. -/
theorem norm_weightedIncidenceLaplacian_pinv_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {w : V × V → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ e, D.Adj e.1 e.2 → c ≤ w e)
    {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    ‖WithLp.toLp 2 ((weightedIncidenceLaplacian D w).pinv *ᵥ y)‖ ≤
      ‖WithLp.toLp 2 y‖ / (c * G.algebraicConnectivity) := by
  classical
  have hw_pos : ∀ e, D.Adj e.1 e.2 → 0 < w e := fun e he ↦ lt_of_lt_of_le hc (hw e he)
  obtain ⟨hLz, hz_sum⟩ := weightedIncidenceLaplacian_mulVec_pinv_mulVec hD hG hw_pos hy
  set z : V → ℝ := (weightedIncidenceLaplacian D w).pinv *ᵥ y
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hca_pos : 0 < c * G.algebraicConnectivity := mul_pos hc ha_pos
  have hray := weightedIncidenceLaplacian_rayleigh_ge_algebraicConnectivity hD hc.le hw hz_sum
  rw [hLz] at hray
  have hcs : z ⬝ᵥ y ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 y‖ := by
    have hinner := real_inner_le_norm (WithLp.toLp 2 z) (WithLp.toLp 2 y)
    rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at hinner
  have hz_sq : z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hz_sq] at hray
  have hquad : (c * G.algebraicConnectivity) * ‖WithLp.toLp 2 z‖ ^ 2 ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 y‖ := hray.trans hcs
  by_cases hz0 : ‖WithLp.toLp 2 z‖ = 0
  · rw [hz0]
    positivity
  · have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    rw [le_div_iff₀ hca_pos]
    have hmul : ‖WithLp.toLp 2 z‖ * (‖WithLp.toLp 2 z‖ * (c * G.algebraicConnectivity)) ≤
        ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 y‖ :=
      calc
        ‖WithLp.toLp 2 z‖ * (‖WithLp.toLp 2 z‖ * (c * G.algebraicConnectivity))
            = (c * G.algebraicConnectivity) * ‖WithLp.toLp 2 z‖ ^ 2 := by ring
        _ ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 y‖ := hquad
    exact (mul_le_mul_iff_right₀ hz_pos).mp hmul

/-- Invertibility of the reduced Laplacian `V_orthᵀ * G.lapMatrix ℝ * V_orth` on the orthogonal
complement of `1` for any connected graph `G` on a nontrivial vertex type. -/
theorem isUnit_reducedLaplacian {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (V_orth : Matrix V ι ℝ) (hV_left : V_orthᵀ * V_orth = 1)
    (hV_one : V_orthᵀ *ᵥ 1 = 0) :
    IsUnit (V_orthᵀ * G.lapMatrix ℝ * V_orth) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro z₁ z₂ hz_eq
  have hz : (V_orthᵀ * G.lapMatrix ℝ * V_orth) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, hz_eq, sub_self]
  set z : ι → ℝ := z₁ - z₂
  let x : V → ℝ := V_orth *ᵥ z
  have hx_sum : ∑ v : V, x v = 0 := by
    calc
      ∑ v : V, x v = (1 : V → ℝ) ⬝ᵥ (V_orth *ᵥ z) := by simp [dotProduct, x]
      _ = (1 ᵥ* V_orth) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec]
      _ = (V_orthᵀ *ᵥ 1) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
      _ = 0 := by rw [hV_one, zero_dotProduct]
  have hx_quad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
    calc
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)
          = (V_orth *ᵥ z) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (V_orth *ᵥ z)) := rfl
      _ = ((z ᵥ* V_orthᵀ) ᵥ* G.lapMatrix ℝ) ⬝ᵥ (V_orth *ᵥ z) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (z ᵥ* (V_orthᵀ * G.lapMatrix ℝ)) ⬝ᵥ (V_orth *ᵥ z) := by rw [Matrix.vecMul_vecMul]
      _ = z ⬝ᵥ ((V_orthᵀ * G.lapMatrix ℝ) *ᵥ (V_orth *ᵥ z)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
      _ = z ⬝ᵥ ((V_orthᵀ * G.lapMatrix ℝ * V_orth) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hz, dotProduct_zero]
  have hray := (G.lapMatrix_rayleigh_sandwich hx_sum).1
  rw [hx_quad] at hray
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hxx_nn : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun v _ ↦ sq_nonneg (x v)
  have hxx0 : x ⬝ᵥ x = 0 := by
    by_contra hne
    have hpos : 0 < G.algebraicConnectivity * (x ⬝ᵥ x) :=
      mul_pos ha_pos (lt_of_le_of_ne hxx_nn (Ne.symm hne))
    linarith
  have hx0 : x = 0 := by
    have hsum_sq : ∑ v : V, x v ^ 2 = 0 := by simpa [dotProduct, sq] using hxx0
    ext v
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq
      v (Finset.mem_univ v))
  have hz0 : z = 0 := by
    calc
      z = (1 : Matrix ι ι ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
      _ = (V_orthᵀ * V_orth) *ᵥ z := by rw [hV_left]
      _ = V_orthᵀ *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hz0

/-- Pseudoinverse formula `(V_orthᵀ * D.incMatrix ℝ).pinv = (D.incMatrix ℝ)ᵀ * V_orth * Λ⁻¹`
where `Λ = V_orthᵀ * G.lapMatrix ℝ * V_orth`. -/
theorem reducedIncidence_pinv_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nontrivial V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    (V_orth : Matrix V ι ℝ) (hV_left : V_orthᵀ * V_orth = 1)
    (hV_one : V_orthᵀ *ᵥ 1 = 0) :
    (V_orthᵀ * D.incMatrix ℝ).pinv =
      (D.incMatrix ℝ)ᵀ * V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ := by
  set R₀ : Matrix ι (V × V) ℝ := V_orthᵀ * D.incMatrix ℝ
  have hRR : R₀ * R₀ᴴ = V_orthᵀ * G.lapMatrix ℝ * V_orth := by
    calc
      R₀ * R₀ᴴ
          = (V_orthᵀ * D.incMatrix ℝ) * (V_orthᵀ * D.incMatrix ℝ)ᵀ := rfl
      _ = V_orthᵀ * (D.incMatrix ℝ * (D.incMatrix ℝ)ᵀ) * V_orth := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
      _ = V_orthᵀ * G.lapMatrix ℝ * V_orth := by
            rw [hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]
  have hunit : IsUnit (R₀ * R₀ᴴ) :=
    hRR ▸ isUnit_reducedLaplacian hG V_orth hV_left hV_one
  have hinj : Function.Injective R₀.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, hRR]
  change (V_orthᵀ * D.incMatrix ℝ)ᵀ * _ = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Pseudoinverse formula `(G.lapMatrix ℝ).pinv = V_orth * Λ⁻¹ * V_orthᵀ` where
`Λ = V_orthᵀ * G.lapMatrix ℝ * V_orth`. -/
theorem lapMatrix_pinv_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (V_orth : Matrix V ι ℝ) (hV_left : V_orthᵀ * V_orth = 1)
    (hV_right : V_orth * V_orthᵀ = 1 - ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V)
    (hV_one : V_orthᵀ *ᵥ 1 = 0) :
    (G.lapMatrix ℝ).pinv = V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ * V_orthᵀ := by
  set L : Matrix V V ℝ := G.lapMatrix ℝ
  set P : Matrix V V ℝ := avgProj V
  set Λ : Matrix ι ι ℝ := V_orthᵀ * L * V_orth
  have hΛ : IsUnit Λ := isUnit_reducedLaplacian hG V_orth hV_left hV_one
  have hdet : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛ
  have hΛΛ : Λ * Λ⁻¹ = 1 := Λ.mul_nonsing_inv hdet
  have hΛ'Λ : Λ⁻¹ * Λ = 1 := Λ.nonsing_inv_mul hdet
  have hLP : L * P = 0 := by
    ext u v
    have h1 := congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) u
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
    simp only [L, P, avgProj, Matrix.mul_apply, Matrix.smul_apply, allOnesMatrix_apply,
      smul_eq_mul, mul_one, ← Finset.sum_mul, h1, zero_mul]
    rfl
  have hPL : P * L = 0 := by
    calc
      P * L = Pᵀ * Lᵀ := by rw [(isSymm_avgProj V).eq, (G.isSymm_lapMatrix ℝ).eq]
      _ = (L * P)ᵀ := (Matrix.transpose_mul L P).symm
      _ = 0 := by rw [hLP, Matrix.transpose_zero]
  have hVVL : V_orth * V_orthᵀ * L = L := by
    calc
      V_orth * V_orthᵀ * L = (1 - P) * L := by rw [hV_right]; rfl
      _ = L := by rw [Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
  have hLVV : L * (V_orth * V_orthᵀ) = L := by
    calc
      L * (V_orth * V_orthᵀ) = L * (1 - P) := by rw [hV_right]; rfl
      _ = L := by rw [Matrix.mul_sub, Matrix.mul_one, hLP, sub_zero]
  have hLG : L * (V_orth * Λ⁻¹ * V_orthᵀ) = 1 - P := by
    calc
      L * (V_orth * Λ⁻¹ * V_orthᵀ)
          = (V_orth * V_orthᵀ * L) * V_orth * Λ⁻¹ * V_orthᵀ := by
            rw [hVVL]; simp only [Matrix.mul_assoc]
      _ = V_orth * (Λ * Λ⁻¹) * V_orthᵀ := by simp only [Λ, Matrix.mul_assoc]
      _ = V_orth * V_orthᵀ := by rw [hΛΛ, Matrix.mul_one]
      _ = 1 - P := hV_right
  have hGL : (V_orth * Λ⁻¹ * V_orthᵀ) * L = 1 - P := by
    calc
      (V_orth * Λ⁻¹ * V_orthᵀ) * L
          = V_orth * Λ⁻¹ * V_orthᵀ * (L * (V_orth * V_orthᵀ)) := by rw [hLVV]
      _ = V_orth * (Λ⁻¹ * Λ) * V_orthᵀ := by simp only [Λ, Matrix.mul_assoc]
      _ = V_orth * V_orthᵀ := by rw [hΛ'Λ, Matrix.mul_one]
      _ = 1 - P := hV_right
  have hHerm : (1 - P : Matrix V V ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one).sub (isSymm_avgProj V))
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hLG ▸ hHerm, hGL ▸ hHerm⟩
  · rw [hLG, Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
  · calc
      (V_orth * Λ⁻¹ * V_orthᵀ) * L * (V_orth * Λ⁻¹ * V_orthᵀ)
          = (V_orth * Λ⁻¹ * V_orthᵀ) * (V_orth * V_orthᵀ) := by
            rw [Matrix.mul_assoc, hLG, show (1 : Matrix V V ℝ) - P = V_orth * V_orthᵀ from
              hV_right.symm]
      _ = V_orth * Λ⁻¹ * (V_orthᵀ * V_orth) * V_orthᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V_orth * Λ⁻¹ * V_orthᵀ := by rw [hV_left, Matrix.mul_one]

/-- At any equilibrium `ω - (K / Fintype.card V) • (D.incMatrix ℝ *ᵥ sin (Bᵀ θ)) = 0` (`K ≠ 0`),
the range projection `Bᵀ * V_orth * Λ⁻¹ * V_orthᵀ *ᵥ B *ᵥ sin (Bᵀ θ)` equals
`Bᵀ *ᵥ (L.pinv *ᵥ ((Fintype.card V / K) • ω))`. -/
theorem sin_incMatrix_transpose_range_proj {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nontrivial V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    (V_orth : Matrix V ι ℝ) (hV_left : V_orthᵀ * V_orth = 1)
    (hV_right : V_orth * V_orthᵀ = 1 - ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V)
    (hV_one : V_orthᵀ *ᵥ 1 = 0)
    {ω : V → ℝ} {K : ℝ} (hK : K ≠ 0) {θ : V → ℝ}
    (heq : ω - (K / Fintype.card V) •
      (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) = 0) :
    ((D.incMatrix ℝ)ᵀ * V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ * V_orthᵀ) *ᵥ
        D.incMatrix ℝ *ᵥ (fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) =
      (D.incMatrix ℝ)ᵀ *ᵥ ((G.lapMatrix ℝ).pinv *ᵥ ((Fintype.card V / K) • ω)) := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let s : V × V → ℝ := fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)
  have hBs : D.incMatrix ℝ *ᵥ s = ((Fintype.card V : ℝ) / K) • ω := by
    have hsmul : (K / Fintype.card V) • (D.incMatrix ℝ *ᵥ s) = ω := (sub_eq_zero.mp heq).symm
    calc
      D.incMatrix ℝ *ᵥ s
          = (((Fintype.card V : ℝ) / K) * (K / Fintype.card V)) • (D.incMatrix ℝ *ᵥ s) := by
            have hinv : ((Fintype.card V : ℝ) / K) * (K / Fintype.card V) = 1 := by
              field_simp [hK, hN0]
            rw [hinv, one_smul]
      _ = ((Fintype.card V : ℝ) / K) • ((K / Fintype.card V) • (D.incMatrix ℝ *ᵥ s)) :=
            mul_smul _ _ _
      _ = ((Fintype.card V : ℝ) / K) • ω := by rw [hsmul]
  have hred : (V_orthᵀ * D.incMatrix ℝ).pinv =
      (D.incMatrix ℝ)ᵀ * V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ :=
    reducedIncidence_pinv_eq hD hG V_orth hV_left hV_one
  have hpinv : (G.lapMatrix ℝ).pinv = V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ * V_orthᵀ :=
    lapMatrix_pinv_eq hG V_orth hV_left hV_right hV_one
  calc
    ((D.incMatrix ℝ)ᵀ * V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ * V_orthᵀ) *ᵥ
        (D.incMatrix ℝ *ᵥ s)
        = ((V_orthᵀ * D.incMatrix ℝ).pinv * V_orthᵀ) *ᵥ (D.incMatrix ℝ *ᵥ s) := by rw [← hred]
    _ = ((D.incMatrix ℝ)ᵀ * (V_orth * (V_orthᵀ * G.lapMatrix ℝ * V_orth)⁻¹ * V_orthᵀ)) *ᵥ
          (D.incMatrix ℝ *ᵥ s) := by
          rw [hred]
          simp only [Matrix.mul_assoc]
    _ = ((D.incMatrix ℝ)ᵀ * (G.lapMatrix ℝ).pinv) *ᵥ (D.incMatrix ℝ *ᵥ s) := by rw [← hpinv]
    _ = (D.incMatrix ℝ)ᵀ *ᵥ ((G.lapMatrix ℝ).pinv *ᵥ (D.incMatrix ℝ *ᵥ s)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (D.incMatrix ℝ)ᵀ *ᵥ ((G.lapMatrix ℝ).pinv *ᵥ ((Fintype.card V / K) • ω)) := by
          rw [hBs]

end Pseudoinverses

end Papers.arxiv_2411_17925
