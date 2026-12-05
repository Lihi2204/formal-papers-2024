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

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2411_17925.OrderParameter
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Graph Kuramoto Dynamics, Global Flows, and Rotating-Frame Frequency Shift

This module formalizes the network Kuramoto differential equations, their oriented incidence-matrix
representations, global Lipschitz flows, and rotating-frame frequency centering from Section 2.1 of
Abhiram Gorle, *Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Graph and weighted Kuramoto vector fields**: unweighted (`graphKuramotoVectorField`) and
   weighted (`weightedGraphVectorField`) network Kuramoto vector fields, equivalence with the
   oriented incidence formulation (`graphKuramotoVectorField_eq_incMatrix`,
   `weightedGraphVectorField_eq_incMatrix`), complete-graph reduction to `kuramotoVectorField`,
   and total frequency conservation (`sum_graphKuramotoVectorField`,
   `sum_weightedGraphVectorField`).
2. **Global Lipschitz continuity and ODE flows**: global Lipschitz bounds
   (`lipschitzWith_graphKuramotoField`, `lipschitzWith_weightedGraphField`) and induced global
   flows (`graphKuramotoFlow`, `weightedGraphFlow`) constructed via `TauCeti.flowOfLipschitz`.
3. **Rotating-frame frequency shift**: population mean frequency `meanFrequency`, rotating-frame
   coordinate transformation `rotatingFrame`, zero-sum centering `sum_sub_meanFrequency`, and
   reduction of Kuramoto trajectories and flows to zero-mean natural frequencies
   (`hasDerivAt_rotatingFrame`, `hasDerivAt_rotatingFrame_weighted`,
   `graphKuramotoFlow_sub_meanFrequency`, `weightedGraphFlow_sub_meanFrequency`).

## Main declarations

* `Papers.«arxiv-2411.17925».graphKuramotoVectorField`,
  `Papers.«arxiv-2411.17925».weightedGraphVectorField`,
  `Papers.«arxiv-2411.17925».incMatrix_mulVec_apply`,
  `Papers.«arxiv-2411.17925».graphKuramotoVectorField_eq_incMatrix`,
  `Papers.«arxiv-2411.17925».weightedGraphVectorField_eq_incMatrix`,
  `Papers.«arxiv-2411.17925».graphKuramotoVectorField_top_eq`,
  `Papers.«arxiv-2411.17925».sum_graphKuramotoVectorField`,
  `Papers.«arxiv-2411.17925».sum_weightedGraphVectorField`: unweighted and weighted network
  Kuramoto vector fields and incidence-matrix identities.
* `Papers.«arxiv-2411.17925».graphKuramotoField`,
  `Papers.«arxiv-2411.17925».lipschitzWith_graphKuramotoField`,
  `Papers.«arxiv-2411.17925».graphKuramotoFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_graphKuramotoFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_graphKuramotoFlow_coord`,
  `Papers.«arxiv-2411.17925».eq_graphKuramotoFlow`,
  `Papers.«arxiv-2411.17925».eq_graphKuramotoFlow_of_coord`,
  `Papers.«arxiv-2411.17925».forall_graphKuramotoFlow_eq_self_iff`: global flow API for
  `graphKuramotoField`.
* `Papers.«arxiv-2411.17925».weightedGraphField`,
  `Papers.«arxiv-2411.17925».lipschitzWith_weightedGraphField`,
  `Papers.«arxiv-2411.17925».weightedGraphFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_weightedGraphFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_weightedGraphFlow_coord`,
  `Papers.«arxiv-2411.17925».eq_weightedGraphFlow`,
  `Papers.«arxiv-2411.17925».eq_weightedGraphFlow_of_coord`,
  `Papers.«arxiv-2411.17925».forall_weightedGraphFlow_eq_self_iff`: global flow API for
  `weightedGraphField`.
* `Papers.«arxiv-2411.17925».meanFrequency`,
  `Papers.«arxiv-2411.17925».rotatingFrame`,
  `Papers.«arxiv-2411.17925».sum_sub_meanFrequency`,
  `Papers.«arxiv-2411.17925».hasDerivAt_rotatingFrame`,
  `Papers.«arxiv-2411.17925».hasDerivAt_rotatingFrame_weighted`,
  `Papers.«arxiv-2411.17925».graphKuramotoFlow_sub_meanFrequency`,
  `Papers.«arxiv-2411.17925».weightedGraphFlow_sub_meanFrequency`: rotating-frame frequency shift.

## Source correspondence

Formalizes the graph Kuramoto dynamics, incidence-matrix formulation, and global rotating-frame
frequency shift in Section 2.1 (`Mathematical Setup`, lines 188–194 and 221–271) of
`main.tex` (`arXiv:2411.17925`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2411_17925

/-! ### 1. Graph Kuramoto Dynamics, Incidence Equivalence, and Global Flows -/

section GraphKuramotoDynamics

/-- Unweighted graph Kuramoto vector field on `G`:
`(graphKuramotoVectorField G ω K θ) i =`
`ω i - (K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j)`. -/
noncomputable def graphKuramotoVectorField {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ω i - (K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j)

theorem graphKuramotoVectorField_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    graphKuramotoVectorField G ω K θ =
      fun i ↦ ω i - (K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j) :=
  rfl

@[simp, grind =]
theorem graphKuramotoVectorField_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (i : V) :
    graphKuramotoVectorField G ω K θ i =
      ω i - (K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j) :=
  rfl

/-- Weighted network Kuramoto vector field for a coupling weight matrix `A : Matrix V V ℝ`. -/
noncomputable def weightedGraphVectorField {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ω i - ∑ j : V, A i j * Real.sin (θ i - θ j)

theorem weightedGraphVectorField_def {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : V → ℝ) :
    weightedGraphVectorField A ω θ =
      fun i ↦ ω i - ∑ j : V, A i j * Real.sin (θ i - θ j) :=
  rfl

@[simp, grind =]
theorem weightedGraphVectorField_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : V → ℝ) (i : V) :
    weightedGraphVectorField A ω θ i = ω i - ∑ j : V, A i j * Real.sin (θ i - θ j) :=
  rfl

/-- Coordinatewise action of `D.incMatrix ℝ` on an arc-indexed vector `z : V × V → ℝ`. -/
theorem incMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (z : V × V → ℝ) (i : V) :
    (D.incMatrix ℝ *ᵥ z) i =
      (∑ j : V, if D.Adj j i ∧ j ≠ i then z (j, i) else 0) -
        ∑ j : V, if D.Adj i j ∧ i ≠ j then z (i, j) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsplit : ∀ u v : V,
      D.incMatrix ℝ i (u, v) * z (u, v) =
        (if D.Adj u v ∧ u ≠ v ∧ i = v then z (u, v) else 0) -
          (if D.Adj u v ∧ u ≠ v ∧ i = u then z (u, v) else 0) := fun u v ↦ by
    rw [D.incMatrix_apply ℝ]
    by_cases hadj : D.Adj u v <;> by_cases hne : u = v <;> by_cases hiv : i = v <;>
      by_cases hiu : i = u <;> simp_all
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · by_cases hui : D.Adj u i ∧ u ≠ i <;> simp [hui]
    · intro v _ hvi
      simp [hvi.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · by_cases hiv : D.Adj i v ∧ i ≠ v <;> simp [hiv]
    · intro u _ hui
      simp [hui.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private lemma incMatrix_mulVec_weight_sin_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm) (θ : V → ℝ) (i : V) :
    (D.incMatrix ℝ *ᵥ fun e ↦ A e.1 e.2 * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) i =
      ∑ j : V, if G.Adj i j then A i j * Real.sin (θ i - θ j) else 0 := by
  rw [incMatrix_mulVec_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : G.Adj i j
  · simp only [hij, ↓reduceIte]
    rcases hD.adj_or_adj_of_adj hij with h1 | h2
    · have hne : i ≠ j := hD.isLoopless.ne_of_adj h1
      have hn2 : ¬ D.Adj j i := hD.isOriented.not_adj_symm h1
      simp only [h1, hn2, false_and, ↓reduceIte, zero_sub,
        D.incMatrix_transpose_mulVec_apply ℝ θ (i, j)]
      split_ifs with hcond
      · have hneg : θ j - θ i = -(θ i - θ j) := by ring
        rw [hneg, Real.sin_neg]
        ring
      · exact False.elim (hcond ⟨trivial, hne⟩)
    · have hne : j ≠ i := hD.isLoopless.ne_of_adj h2
      have hn1 : ¬ D.Adj i j := hD.isOriented.not_adj_symm h2
      simp only [h2, hn1, false_and, ↓reduceIte, sub_zero,
        D.incMatrix_transpose_mulVec_apply ℝ θ (j, i), hA.apply j i]
      split_ifs with hcond
      · rfl
      · exact False.elim (hcond ⟨trivial, hne⟩)
  · have hn1 : ¬ D.Adj j i := fun h ↦ hij (hD.adj_of_adj h).symm
    have hn2 : ¬ D.Adj i j := fun h ↦ hij (hD.adj_of_adj h)
    simp [hij, hn1, hn2]

/-- Incidence-matrix form of `graphKuramotoVectorField` for any orientation `D` of `G`. -/
theorem graphKuramotoVectorField_eq_incMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    graphKuramotoVectorField G ω K θ =
      ω - (K / Fintype.card V) •
        (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) := by
  ext i
  simp only [graphKuramotoVectorField_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsym1 : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).IsSymm := by ext; rfl
  have hinc := incMatrix_mulVec_weight_sin_eq hD hsym1 θ i
  simp only [Matrix.of_apply, one_mul] at hinc
  rw [hinc, ← Finset.sum_filter]
  congr 2
  refine Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

/-- Incidence-matrix form of `weightedGraphVectorField` for any orientation `D` of `G` and symmetric
coupling matrix `A` supported on `G`. -/
theorem weightedGraphVectorField_eq_incMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ u v, ¬G.Adj u v → A u v = 0) (ω : V → ℝ) (θ : V → ℝ) :
    weightedGraphVectorField A ω θ =
      ω - D.incMatrix ℝ *ᵥ fun e ↦ A e.1 e.2 * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e) := by
  classical
  ext i
  simp only [weightedGraphVectorField_apply, Pi.sub_apply]
  rw [incMatrix_mulVec_weight_sin_eq hD hA θ i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : G.Adj i j <;> simp [hij, hsupp]

/-- On `(⊤ : SimpleGraph V)`, `graphKuramotoVectorField` coincides with `kuramotoVectorField`. -/
theorem graphKuramotoVectorField_top_eq {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    graphKuramotoVectorField (⊤ : SimpleGraph V) ω K θ = kuramotoVectorField ω K θ := by
  ext i
  simp only [graphKuramotoVectorField_apply, kuramotoVectorField_apply]
  have hsum :
      (∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, Real.sin (θ i - θ j)) =
        ∑ j : V, Real.sin (θ i - θ j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hij : i = j := by simpa [SimpleGraph.mem_neighborFinset] using hj
    rw [hij, sub_self, Real.sin_zero]
  have hneg : (∑ j : V, Real.sin (θ i - θ j)) = -∑ j : V, Real.sin (θ j - θ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.sin_neg (θ j - θ i), neg_sub]
  rw [hsum, hneg, mul_neg, sub_neg_eq_add]

/-- Total frequency balance for `graphKuramotoVectorField`. -/
theorem sum_graphKuramotoVectorField {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    ∑ i : V, graphKuramotoVectorField G ω K θ i = ∑ i : V, ω i := by
  simp only [graphKuramotoVectorField_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsin : (∑ i : V, ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j)) = 0 := by
    have hrewrite :
        (∑ i : V, ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j)) =
          ∑ i : V, ∑ j : V, if G.Adj i j then Real.sin (θ i - θ j) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    have hneg :
        (∑ i : V, ∑ j : V, if G.Adj i j then Real.sin (θ i - θ j) else 0) =
          -(∑ i : V, ∑ j : V, if G.Adj i j then Real.sin (θ i - θ j) else 0) := by
      calc
        (∑ i : V, ∑ j : V, if G.Adj i j then Real.sin (θ i - θ j) else 0)
            = ∑ j : V, ∑ i : V, if G.Adj i j then Real.sin (θ i - θ j) else 0 := Finset.sum_comm
        _ = ∑ j : V, ∑ i : V, -(if G.Adj j i then Real.sin (θ j - θ i) else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hij : G.Adj j i
              · simp only [hij, hij.symm, ↓reduceIte]
                rw [← Real.sin_neg (θ j - θ i), neg_sub]
              · have hji : ¬ G.Adj i j := fun h ↦ hij h.symm
                simp [hij, hji]
        _ = -(∑ j : V, ∑ i : V, if G.Adj j i then Real.sin (θ j - θ i) else 0) := by
              simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsin, mul_zero, sub_zero]

/-- Total frequency balance for `weightedGraphVectorField` under a symmetric matrix `A`. -/
theorem sum_weightedGraphVectorField {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (ω : V → ℝ) (θ : V → ℝ) :
    ∑ i : V, weightedGraphVectorField A ω θ i = ∑ i : V, ω i := by
  simp only [weightedGraphVectorField_apply, Finset.sum_sub_distrib]
  have hsin : (∑ i : V, ∑ j : V, A i j * Real.sin (θ i - θ j)) = 0 := by
    have hneg :
        (∑ i : V, ∑ j : V, A i j * Real.sin (θ i - θ j)) =
          -(∑ i : V, ∑ j : V, A i j * Real.sin (θ i - θ j)) := by
      calc
        (∑ i : V, ∑ j : V, A i j * Real.sin (θ i - θ j))
            = ∑ j : V, ∑ i : V, A i j * Real.sin (θ i - θ j) := Finset.sum_comm
        _ = ∑ j : V, ∑ i : V, -(A j i * Real.sin (θ j - θ i)) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have hsub : θ i - θ j = -(θ j - θ i) := by ring
              rw [hA.apply i j, hsub, Real.sin_neg]
              ring
        _ = -(∑ j : V, ∑ i : V, A j i * Real.sin (θ j - θ i)) := by
              simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsin, sub_zero]

private lemma lipschitzWith_sinDiffField {V : Type*} [Fintype V] (c : V → V → ℝ)
    (ω : V → ℝ) {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i : V, ∑ j : V, |c i j| ≤ C)
    (hsq : ∑ i : V, ∑ j : V, |c i j| ^ 2 ≤ C ^ 2) :
    LipschitzWith ⟨2 * C, by positivity⟩
      (fun θ : EuclideanSpace ℝ V ↦
        WithLp.toLp 2 fun i : V ↦ ω i - ∑ j : V, c i j * Real.sin (θ i - θ j)) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let f : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun x ↦ WithLp.toLp 2 fun i : V ↦ ω i - ∑ j : V, c i j * Real.sin (x i - x j)
  change ‖f θ - f φ‖ ≤ (2 * C) * ‖θ - φ‖
  let a : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun i : V ↦ (∑ j : V, |c i j|) * |θ i - φ i|
  let b : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun i : V ↦ ∑ j : V, |c i j| * |θ j - φ j|
  have hcoord : ∀ i : V, |(f θ - f φ) i| ≤ |(a + b) i| := fun i ↦ by
    have ha_nn : 0 ≤ (∑ j : V, |c i j|) * |θ i - φ i| := by positivity
    have hb_nn : 0 ≤ ∑ j : V, |c i j| * |θ j - φ j| := by positivity
    rw [PiLp.add_apply, abs_of_nonneg (add_nonneg ha_nn hb_nn), PiLp.sub_apply]
    have hsub : f θ i - f φ i =
        -∑ j : V, c i j * (Real.sin (θ i - θ j) - Real.sin (φ i - φ j)) := by
      simp only [f]
      rw [sub_sub_sub_comm, sub_self, zero_sub, ← Finset.sum_sub_distrib, neg_inj]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    rw [hsub, abs_neg]
    calc
      |∑ j : V, c i j * (Real.sin (θ i - θ j) - Real.sin (φ i - φ j))|
          ≤ ∑ j : V, |c i j * (Real.sin (θ i - θ j) - Real.sin (φ i - φ j))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, |c i j| * (|θ i - φ i| + |θ j - φ j|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hrearr : (θ i - θ j) - (φ i - φ j) = (θ i - φ i) - (θ j - φ j) := by ring
            exact (Real.abs_sin_sub_sin_le _ _).trans (hrearr ▸ abs_sub _ _)
      _ = (∑ j : V, |c i j|) * |θ i - φ i| + ∑ j : V, |c i j| * |θ j - φ j| := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hnorm_ab : ‖f θ - f φ‖ ≤ ‖a + b‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (hcoord i)
  have ha_norm : ‖a‖ ≤ C * ‖θ - φ‖ := by
    have ha_sq : ‖a‖ ^ 2 ≤ (C * ‖θ - φ‖) ^ 2 := by
      have ha_eq : ‖a‖ ^ 2 = ∑ i : V, (a i) ^ 2 := EuclideanSpace.real_norm_sq_eq a
      have hd_eq : ‖θ - φ‖ ^ 2 = ∑ i : V, (θ i - φ i) ^ 2 := EuclideanSpace.real_norm_sq_eq (θ - φ)
      rw [ha_eq, mul_pow, hd_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrow_sq : (∑ j : V, |c i j|) ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hrow i) 2
      have hdiff_sq : (θ i - φ i) ^ 2 = |θ i - φ i| ^ 2 := (sq_abs _).symm
      simp only [a, mul_pow, ← hdiff_sq]
      exact mul_le_mul_of_nonneg_right hrow_sq (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' ha_sq (by positivity)).2
  have hb_norm : ‖b‖ ≤ C * ‖θ - φ‖ := by
    have hb_sq : ‖b‖ ^ 2 ≤ (C * ‖θ - φ‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hrow_cs : ∀ i : V,
          (∑ j : V, |c i j| * |θ j - φ j|) ^ 2 ≤ (∑ j : V, |c i j| ^ 2) * ‖θ - φ‖ ^ 2 :=
        fun i ↦ by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j ↦ |c i j|) (fun j ↦ |θ j - φ j|)
          have hdiff : (∑ j : V, |θ j - φ j| ^ 2) = ‖θ - φ‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp [sq_abs]
          rwa [hdiff] at hcs
      calc
        ∑ i : V, (b i) ^ 2
            ≤ ∑ i : V, (∑ j : V, |c i j| ^ 2) * ‖θ - φ‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hrow_cs i
        _ = (∑ i : V, ∑ j : V, |c i j| ^ 2) * ‖θ - φ‖ ^ 2 := by rw [← Finset.sum_mul]
        _ ≤ C ^ 2 * ‖θ - φ‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (C * ‖θ - φ‖) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hb_sq (by positivity)).2
  calc
    ‖f θ - f φ‖ ≤ ‖a + b‖ := hnorm_ab
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ ≤ C * ‖θ - φ‖ + C * ‖θ - φ‖ := add_le_add ha_norm hb_norm
    _ = 2 * C * ‖θ - φ‖ := by ring

/-- The unweighted graph Kuramoto vector field bundled as a self-map on `EuclideanSpace ℝ V`. -/
noncomputable def graphKuramotoField {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) :
    EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
  fun θ ↦ WithLp.toLp 2 (graphKuramotoVectorField G ω K θ)

theorem graphKuramotoField_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : EuclideanSpace ℝ V) :
    graphKuramotoField G ω K θ = WithLp.toLp 2 (graphKuramotoVectorField G ω K θ) :=
  rfl

@[simp, grind =]
theorem graphKuramotoField_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : EuclideanSpace ℝ V) (i : V) :
    graphKuramotoField G ω K θ i =
      ω i - (K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j) :=
  rfl

/-- Global Lipschitz continuity of `graphKuramotoField G ω K` with constant `2 * ‖K‖₊`. -/
theorem lipschitzWith_graphKuramotoField {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) :
    LipschitzWith (2 * ‖K‖₊) (graphKuramotoField G ω K) := by
  by_cases hV : Fintype.card V = 0
  · refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [dist_eq_norm, Subsingleton.elim (graphKuramotoField G ω K θ) (graphKuramotoField G ω K φ),
      sub_self, norm_zero]
    positivity
  · have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    let c : V → V → ℝ := fun i j ↦ if G.Adj i j then K / Fintype.card V else 0
    have hle : ∀ i j : V, |c i j| ≤ |K| / Fintype.card V := fun i j ↦ by
      by_cases hij : G.Adj i j
      · simp [c, hij, abs_div]
      · simp only [c, hij, ↓reduceIte, abs_zero]
        positivity
    have hrow : ∀ i : V, ∑ j : V, |c i j| ≤ |K| := fun i ↦
      calc
        ∑ j : V, |c i j| ≤ ∑ _j : V, |K| / Fintype.card V :=
          Finset.sum_le_sum fun j _ ↦ hle i j
        _ = (Fintype.card V : ℝ) * (|K| / Fintype.card V) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = |K| := by field_simp [hN0]
    have hsq : ∑ i : V, ∑ j : V, |c i j| ^ 2 ≤ |K| ^ 2 := by
      calc
        ∑ i : V, ∑ j : V, |c i j| ^ 2
            ≤ ∑ i : V, ∑ j : V, |c i j| * (|K| / Fintype.card V) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left (hle i j) (abs_nonneg _)
        _ = ∑ i : V, (∑ j : V, |c i j|) * (|K| / Fintype.card V) := by
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ _i : V, |K| * (|K| / Fintype.card V) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hrow i) (by positivity)
        _ = (Fintype.card V : ℝ) * (|K| * (|K| / Fintype.card V)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = |K| ^ 2 := by field_simp [hN0]
    have hlip := lipschitzWith_sinDiffField c ω (abs_nonneg K) hrow hsq
    have hfn :
        (fun θ : EuclideanSpace ℝ V ↦
            WithLp.toLp 2 fun i : V ↦ ω i - ∑ j : V, c i j * Real.sin (θ i - θ j)) =
          graphKuramotoField G ω K := by
      ext θ i
      simp only [graphKuramotoField_apply, c]
      have hite : ∀ j : V,
          (if G.Adj i j then K / Fintype.card V else 0) * Real.sin (θ i - θ j) =
            if G.Adj i j then (K / Fintype.card V) * Real.sin (θ i - θ j) else 0 :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 3
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    have hconst : (⟨2 * |K|, by positivity⟩ : ℝ≥0) = (2 : ℝ≥0) * ‖K‖₊ := by
      apply Subtype.ext
      change 2 * |K| = ((2 : ℝ≥0) * ‖K‖₊ : ℝ≥0).1
      simp [coe_nnNorm]
    rwa [hfn, hconst] at hlip

/-- The global flow `ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V` generated by
`graphKuramotoField G ω K` via `TauCeti.flowOfLipschitz`. -/
noncomputable def graphKuramotoFlow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) : Flow ℝ (EuclideanSpace ℝ V) :=
  TauCeti.flowOfLipschitz (graphKuramotoField G ω K) (lipschitzWith_graphKuramotoField G ω K)

theorem graphKuramotoFlow_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) :
    graphKuramotoFlow G ω K =
      TauCeti.flowOfLipschitz (graphKuramotoField G ω K)
        (lipschitzWith_graphKuramotoField G ω K) :=
  rfl

@[simp]
theorem graphKuramotoFlow_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (t : ℝ) (θ : EuclideanSpace ℝ V) :
    graphKuramotoFlow G ω K t θ =
      ODE.globalSolution (graphKuramotoField G ω K)
        (lipschitzWith_graphKuramotoField G ω K) θ t :=
  TauCeti.flowOfLipschitz_apply (lipschitzWith_graphKuramotoField G ω K) t θ

/-- Every orbit of `graphKuramotoFlow G ω K` differentiates to `graphKuramotoField G ω K`. -/
theorem hasDerivAt_graphKuramotoFlow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ graphKuramotoFlow G ω K s θ)
      (graphKuramotoField G ω K (graphKuramotoFlow G ω K t θ)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_graphKuramotoField G ω K) θ t

/-- Coordinatewise ODE satisfaction along `graphKuramotoFlow G ω K`. -/
theorem hasDerivAt_graphKuramotoFlow_coord {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : EuclideanSpace ℝ V) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ graphKuramotoFlow G ω K s θ i)
      (graphKuramotoVectorField G ω K (graphKuramotoFlow G ω K t θ) i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_graphKuramotoFlow G ω K θ t)

/-- Uniqueness of global solutions to `graphKuramotoField G ω K`. -/
theorem eq_graphKuramotoFlow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t, HasDerivAt γ (graphKuramotoField G ω K (γ t)) t) (t : ℝ) :
    γ t = graphKuramotoFlow G ω K t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_graphKuramotoField G ω K) hγ t

/-- Coordinatewise uniqueness for global solutions of `graphKuramotoVectorField G ω K`. -/
theorem eq_graphKuramotoFlow_of_coord {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t i, HasDerivAt (fun s ↦ γ s i) (graphKuramotoVectorField G ω K (γ t) i) t)
    (t : ℝ) :
    γ t = graphKuramotoFlow G ω K t (γ 0) := by
  classical
  refine eq_graphKuramotoFlow G ω K (fun s ↦ ?_) t
  have hstep :
      HasDerivAt (fun r ↦ ∑ j : V, (γ r j) • EuclideanSpace.single j (1 : ℝ))
        (∑ j : V, (graphKuramotoVectorField G ω K (γ s) j) • EuclideanSpace.single j (1 : ℝ)) s :=
    HasDerivAt.fun_sum fun j _ ↦ (hγ s j).smul_const (EuclideanSpace.single j (1 : ℝ))
  convert hstep using 1
  · funext r
    ext i
    simp [Pi.single_apply]
  · ext i
    simp [Pi.single_apply]

/-- Rest-point characterization for `graphKuramotoFlow G ω K`. -/
theorem forall_graphKuramotoFlow_eq_self_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : EuclideanSpace ℝ V) :
    (∀ t, graphKuramotoFlow G ω K t θ = θ) ↔ graphKuramotoField G ω K θ = 0 :=
  TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_graphKuramotoField G ω K) θ

/-- The weighted graph Kuramoto vector field bundled as a self-map on `EuclideanSpace ℝ V`. -/
noncomputable def weightedGraphField {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
  fun θ ↦ WithLp.toLp 2 (weightedGraphVectorField A ω θ)

theorem weightedGraphField_def {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : EuclideanSpace ℝ V) :
    weightedGraphField A ω θ = WithLp.toLp 2 (weightedGraphVectorField A ω θ) :=
  rfl

@[simp, grind =]
theorem weightedGraphField_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : EuclideanSpace ℝ V) (i : V) :
    weightedGraphField A ω θ i = ω i - ∑ j : V, A i j * Real.sin (θ i - θ j) :=
  rfl

/-- Global Lipschitz continuity of `weightedGraphField A ω` with constant
`2 * ∑ i : V, ∑ j : V, ‖A i j‖₊`. -/
theorem lipschitzWith_weightedGraphField {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) :
    LipschitzWith (2 * ∑ i : V, ∑ j : V, ‖A i j‖₊) (weightedGraphField A ω) := by
  set S : ℝ := ∑ i : V, ∑ j : V, |A i j|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrow : ∀ i : V, ∑ j : V, |A i j| ≤ S := fun i ↦
    Finset.single_le_sum (f := fun k ↦ ∑ j : V, |A k j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hsq : ∑ i : V, ∑ j : V, |A i j| ^ 2 ≤ S ^ 2 := by
    calc
      ∑ i : V, ∑ j : V, |A i j| ^ 2
          ≤ ∑ i : V, ∑ j : V, |A i j| * S := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hij_le : |A i j| ≤ S :=
              (Finset.single_le_sum (f := fun k ↦ |A i k|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hrow i)
            rw [sq]
            exact mul_le_mul_of_nonneg_left hij_le (abs_nonneg _)
      _ = S ^ 2 := by simp_rw [← Finset.sum_mul, sq, S]
  have hlip := lipschitzWith_sinDiffField (fun i j ↦ A i j) ω hS_nn hrow hsq
  have hconst : (⟨2 * S, by positivity⟩ : ℝ≥0) = (2 : ℝ≥0) * ∑ i : V, ∑ j : V, ‖A i j‖₊ := by
    apply Subtype.ext
    change 2 * S = ((2 : ℝ≥0) * ∑ i : V, ∑ j : V, ‖A i j‖₊ : ℝ≥0).1
    simp [S, coe_nnNorm]
  rwa [hconst] at hlip

/-- The global flow `ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V` generated by
`weightedGraphField A ω` via `TauCeti.flowOfLipschitz`. -/
noncomputable def weightedGraphFlow {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) : Flow ℝ (EuclideanSpace ℝ V) :=
  TauCeti.flowOfLipschitz (weightedGraphField A ω) (lipschitzWith_weightedGraphField A ω)

theorem weightedGraphFlow_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) :
    weightedGraphFlow A ω =
      TauCeti.flowOfLipschitz (weightedGraphField A ω) (lipschitzWith_weightedGraphField A ω) :=
  rfl

@[simp]
theorem weightedGraphFlow_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (t : ℝ) (θ : EuclideanSpace ℝ V) :
    weightedGraphFlow A ω t θ =
      ODE.globalSolution (weightedGraphField A ω) (lipschitzWith_weightedGraphField A ω) θ t :=
  TauCeti.flowOfLipschitz_apply (lipschitzWith_weightedGraphField A ω) t θ

/-- Every orbit of `weightedGraphFlow A ω` differentiates to `weightedGraphField A ω`. -/
theorem hasDerivAt_weightedGraphFlow {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedGraphFlow A ω s θ)
      (weightedGraphField A ω (weightedGraphFlow A ω t θ)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_weightedGraphField A ω) θ t

/-- Coordinatewise ODE satisfaction along `weightedGraphFlow A ω`. -/
theorem hasDerivAt_weightedGraphFlow_coord {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : EuclideanSpace ℝ V) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ weightedGraphFlow A ω s θ i)
      (weightedGraphVectorField A ω (weightedGraphFlow A ω t θ) i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_weightedGraphFlow A ω θ t)

/-- Uniqueness of global solutions to `weightedGraphField A ω`. -/
theorem eq_weightedGraphFlow {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t, HasDerivAt γ (weightedGraphField A ω (γ t)) t) (t : ℝ) :
    γ t = weightedGraphFlow A ω t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_weightedGraphField A ω) hγ t

/-- Coordinatewise uniqueness for global solutions of `weightedGraphVectorField A ω`. -/
theorem eq_weightedGraphFlow_of_coord {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t i, HasDerivAt (fun s ↦ γ s i) (weightedGraphVectorField A ω (γ t) i) t) (t : ℝ) :
    γ t = weightedGraphFlow A ω t (γ 0) := by
  classical
  refine eq_weightedGraphFlow A ω (fun s ↦ ?_) t
  have hstep :
      HasDerivAt (fun r ↦ ∑ j : V, (γ r j) • EuclideanSpace.single j (1 : ℝ))
        (∑ j : V, (weightedGraphVectorField A ω (γ s) j) • EuclideanSpace.single j (1 : ℝ)) s :=
    HasDerivAt.fun_sum fun j _ ↦ (hγ s j).smul_const (EuclideanSpace.single j (1 : ℝ))
  convert hstep using 1
  · funext r
    ext i
    simp [Pi.single_apply]
  · ext i
    simp [Pi.single_apply]

/-- Rest-point characterization for `weightedGraphFlow A ω`. -/
theorem forall_weightedGraphFlow_eq_self_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : EuclideanSpace ℝ V) :
    (∀ t, weightedGraphFlow A ω t θ = θ) ↔ weightedGraphField A ω θ = 0 :=
  TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_weightedGraphField A ω) θ

end GraphKuramotoDynamics

/-! ### 2. Rotating-Frame Frequency Shift -/

section RotatingFrame

/-- The population mean natural frequency `Ω = (∑ i, ω i) / Fintype.card V`. -/
noncomputable def meanFrequency {V : Type*} [Fintype V] (ω : V → ℝ) : ℝ :=
  (∑ i : V, ω i) / Fintype.card V

theorem meanFrequency_def {V : Type*} [Fintype V] (ω : V → ℝ) :
    meanFrequency ω = (∑ i : V, ω i) / Fintype.card V :=
  rfl

/-- Rotating-frame phase trajectory `θ̃ t i = θ t i - meanFrequency ω * t` removing the mean
angular velocity. -/
noncomputable def rotatingFrame {V : Type*} [Fintype V] (ω : V → ℝ)
    (θ : ℝ → V → ℝ) (t : ℝ) (i : V) : ℝ :=
  θ t i - meanFrequency ω * t

theorem rotatingFrame_def {V : Type*} [Fintype V] (ω : V → ℝ) (θ : ℝ → V → ℝ) :
    rotatingFrame ω θ = fun t i ↦ θ t i - meanFrequency ω * t :=
  rfl

@[simp, grind =]
theorem rotatingFrame_apply {V : Type*} [Fintype V] (ω : V → ℝ)
    (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    rotatingFrame ω θ t i = θ t i - meanFrequency ω * t :=
  rfl

/-- Subtracting `meanFrequency ω` from every oscillator frequency on a nonempty population `V`
yields zero total frequency sum. -/
theorem sum_sub_meanFrequency {V : Type*} [Fintype V] [Nonempty V] (ω : V → ℝ) :
    ∑ i : V, (ω i - meanFrequency ω) = 0 := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, meanFrequency_def]
  field_simp [hN0]
  ring

/-- Uniform phase shifts leave `graphKuramotoVectorField` invariant. -/
theorem graphKuramotoVectorField_sub_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (c : ℝ) :
    graphKuramotoVectorField G ω K (fun j ↦ θ j - c) = graphKuramotoVectorField G ω K θ := by
  ext i
  simp only [graphKuramotoVectorField_apply, sub_sub_sub_cancel_right]

/-- Uniform phase shifts leave `weightedGraphVectorField` invariant. -/
theorem weightedGraphVectorField_sub_const {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ : V → ℝ) (c : ℝ) :
    weightedGraphVectorField A ω (fun j ↦ θ j - c) = weightedGraphVectorField A ω θ := by
  ext i
  simp only [weightedGraphVectorField_apply, sub_sub_sub_cancel_right]

/-- Rotating-frame ODE reduction for the unweighted graph Kuramoto model. -/
theorem hasDerivAt_rotatingFrame {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) {θ : ℝ → V → ℝ} {t : ℝ}
    (hθ : ∀ i : V, HasDerivAt (fun s ↦ θ s i) (graphKuramotoVectorField G ω K (θ t) i) t)
    (i : V) :
    HasDerivAt (fun s ↦ rotatingFrame ω θ s i)
      (graphKuramotoVectorField G (fun k ↦ ω k - meanFrequency ω) K
        (rotatingFrame ω θ t) i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ meanFrequency ω * s) (meanFrequency ω) t := by
    simpa using (hasDerivAt_id t).const_mul (meanFrequency ω)
  have hsub := (hθ i).sub hlin
  have hrhs :
      graphKuramotoVectorField G ω K (θ t) i - meanFrequency ω =
        graphKuramotoVectorField G (fun k ↦ ω k - meanFrequency ω) K
          (rotatingFrame ω θ t) i := by
    change graphKuramotoVectorField G ω K (θ t) i - meanFrequency ω =
      graphKuramotoVectorField G (fun k ↦ ω k - meanFrequency ω) K
        (fun j ↦ θ t j - meanFrequency ω * t) i
    rw [graphKuramotoVectorField_sub_const]
    simp only [graphKuramotoVectorField_apply]
    ring
  exact hrhs ▸ hsub

/-- Rotating-frame ODE reduction for the weighted graph Kuramoto model. -/
theorem hasDerivAt_rotatingFrame_weighted {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) {θ : ℝ → V → ℝ} {t : ℝ}
    (hθ : ∀ i : V, HasDerivAt (fun s ↦ θ s i) (weightedGraphVectorField A ω (θ t) i) t)
    (i : V) :
    HasDerivAt (fun s ↦ rotatingFrame ω θ s i)
      (weightedGraphVectorField A (fun k ↦ ω k - meanFrequency ω)
        (rotatingFrame ω θ t) i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ meanFrequency ω * s) (meanFrequency ω) t := by
    simpa using (hasDerivAt_id t).const_mul (meanFrequency ω)
  have hsub := (hθ i).sub hlin
  have hrhs :
      weightedGraphVectorField A ω (θ t) i - meanFrequency ω =
        weightedGraphVectorField A (fun k ↦ ω k - meanFrequency ω)
          (rotatingFrame ω θ t) i := by
    change weightedGraphVectorField A ω (θ t) i - meanFrequency ω =
      weightedGraphVectorField A (fun k ↦ ω k - meanFrequency ω)
        (fun j ↦ θ t j - meanFrequency ω * t) i
    rw [weightedGraphVectorField_sub_const]
    simp only [weightedGraphVectorField_apply]
    ring
  exact hrhs ▸ hsub

/-- Zero-sum balance of the rotating-frame weighted Kuramoto vector field when `A` is symmetric. -/
theorem sum_weightedGraphVectorField_sub_meanFrequency {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (ω : V → ℝ) (θ : V → ℝ) :
    ∑ i : V, weightedGraphVectorField A (fun k ↦ ω k - meanFrequency ω) θ i = 0 := by
  rw [sum_weightedGraphVectorField hA, sum_sub_meanFrequency]

/-- Flow-level rotating-frame identity for `graphKuramotoFlow`. -/
theorem graphKuramotoFlow_sub_meanFrequency {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ₀ : EuclideanSpace ℝ V) (t : ℝ) (i : V) :
    graphKuramotoFlow G (fun k ↦ ω k - meanFrequency ω) K t θ₀ i =
      graphKuramotoFlow G ω K t θ₀ i - meanFrequency ω * t := by
  let γ : ℝ → EuclideanSpace ℝ V := fun s ↦
    WithLp.toLp 2 (rotatingFrame ω (fun r j ↦ graphKuramotoFlow G ω K r θ₀ j) s)
  have hγ0 : γ 0 = θ₀ := by
    ext j
    simp [γ]
  have hγ : ∀ s j,
      HasDerivAt (fun r ↦ γ r j)
        (graphKuramotoVectorField G (fun k ↦ ω k - meanFrequency ω) K (γ s) j) s :=
    fun s j ↦ hasDerivAt_rotatingFrame G ω K
      (fun k ↦ hasDerivAt_graphKuramotoFlow_coord G ω K θ₀ s k) j
  have heq := eq_graphKuramotoFlow_of_coord G (fun k ↦ ω k - meanFrequency ω) K hγ t
  rw [hγ0] at heq
  exact congr_fun (congrArg WithLp.ofLp heq.symm) i

/-- Flow-level rotating-frame identity for `weightedGraphFlow`. -/
theorem weightedGraphFlow_sub_meanFrequency {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω : V → ℝ) (θ₀ : EuclideanSpace ℝ V) (t : ℝ) (i : V) :
    weightedGraphFlow A (fun k ↦ ω k - meanFrequency ω) t θ₀ i =
      weightedGraphFlow A ω t θ₀ i - meanFrequency ω * t := by
  let γ : ℝ → EuclideanSpace ℝ V := fun s ↦
    WithLp.toLp 2 (rotatingFrame ω (fun r j ↦ weightedGraphFlow A ω r θ₀ j) s)
  have hγ0 : γ 0 = θ₀ := by
    ext j
    simp [γ]
  have hγ : ∀ s j,
      HasDerivAt (fun r ↦ γ r j)
        (weightedGraphVectorField A (fun k ↦ ω k - meanFrequency ω) (γ s) j) s :=
    fun s j ↦ hasDerivAt_rotatingFrame_weighted A ω
      (fun k ↦ hasDerivAt_weightedGraphFlow_coord A ω θ₀ s k) j
  have heq := eq_weightedGraphFlow_of_coord A (fun k ↦ ω k - meanFrequency ω) hγ t
  rw [hγ0] at heq
  exact congr_fun (congrArg WithLp.ofLp heq.symm) i

end RotatingFrame

end Papers.arxiv_2411_17925
