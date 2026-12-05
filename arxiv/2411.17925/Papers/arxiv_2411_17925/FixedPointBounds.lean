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

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Papers.arxiv_2411_17925.GraphKuramotoDynamics
public import Papers.arxiv_2411_17925.GraphLaplacianSetup
public import Papers.arxiv_2411_17925.WeightedSynchronization
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.Matrix

/-!
# Existence, Uniqueness, and Coupling Bounds for Cohesive Kuramoto Fixed Points

This module formalizes Sections 2.3 and 2.4 ("Existence and uniqueness of stable fixed points" and
"Bounds for existence of a unique fixed point") of Abhiram Gorle, *Stability and Synchronization of
Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Sinc-weighted Laplacian and pseudoinverse fixed-point reformulation**: arc weights
   `sincEdgeWeights D θ e = Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)`, the sinc-weighted Laplacian
   `sincWeightedLaplacian D θ`, the identity `sincWeightedLaplacian_mulVec_eq`, the pseudoinverse
   operator `fixedPointMap D ω K`, and the equivalence `equilibrium_iff_fixedPointMap` on
   zero-sum configurations in `|θ_v - θ_u| ≤ π / 2`.
2. **Existence of cohesive fixed points via Brouwer's theorem and `K_L` erratum witness**:
   continuity `continuousOn_fixedPointMap_lp`, the 2-norm existence threshold
   `exists_stable_fixedPoint_of_ge` (`K ≥ 2 N ‖ω‖₂ / λ₂(G)` yielding a zero-sum equilibrium with
   `‖θ*‖₂ ≤ π / 4`, hence `|θ*_i| ≤ π / 4` and `|θ*_i - θ*_j| < π / 2`), the edge-cohesive
   threshold `exists_edge_cohesive_fixedPoint_of_ge` (`K ≥ √2 N ‖ω‖₂ / λ₂(G)`), and the `Fin 100`
   counterexample `erratum_fixedPoint_KL_counterexample` to `2 √N ‖ω‖₂ / λ₂(G)`.
3. **Uniqueness of cohesive fixed points and order-parameter behavior**: strict uniqueness
   `unique_cohesive_equilibrium_mod_const` and `unique_cohesive_equilibrium_of_sum_eq_zero` on
   `|θ_i - θ_j| < π / 2` for every `K > 0`, existence and cohesive uniqueness under the weak
   coupling threshold `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`
   (`unique_stable_fixedPoint_mod_const_of_ge`, `unique_stable_fixedPoint_of_ge`,
   `unique_stable_fixedPoint_mod_const_of_injective_ge`,
   `unique_stable_fixedPoint_of_injective_ge`; see `TwistedEquilibria.lean` for the `C₅`
   twisted-equilibrium counterexample showing that restricting uniqueness to edge-cohesive
   equilibria is sharp), exact derivative of `orderParameter ^ 2` for identical all-to-all
   oscillators (`hasDerivAt_orderParameter_sq_identical`), and a `Fin 2` counterexample
   `erratum_orderParameter_strictlyIncreasing_counterexample` showing `orderParameter` need not be
   strictly increasing along trajectories when `ω ≠ 0`.

## Main declarations

* `Papers.«arxiv-2411.17925».sincEdgeWeights`, `Papers.«arxiv-2411.17925».sincWeightedLaplacian`,
  `Papers.«arxiv-2411.17925».sincWeightedLaplacian_mulVec_eq`,
  `Papers.«arxiv-2411.17925».fixedPointMap`,
  `Papers.«arxiv-2411.17925».equilibrium_iff_fixedPointMap`: sinc-weighted Laplacian and
  pseudoinverse fixed-point reformulation.
* `Papers.«arxiv-2411.17925».continuousOn_fixedPointMap_lp`,
  `Papers.«arxiv-2411.17925».norm_fixedPointMap_le`,
  `Papers.«arxiv-2411.17925».exists_stable_fixedPoint_of_ge`,
  `Papers.«arxiv-2411.17925».exists_edge_cohesive_fixedPoint_of_ge`,
  `Papers.«arxiv-2411.17925».erratum_fixedPoint_KL_counterexample`: Brouwer fixed-point existence
  bounds and `Fin 100` counterexample to the unadjusted `√N` threshold.
* `Papers.«arxiv-2411.17925».unique_cohesive_equilibrium_mod_const`,
  `Papers.«arxiv-2411.17925».unique_cohesive_equilibrium_of_sum_eq_zero`,
  `Papers.«arxiv-2411.17925».existence_threshold_le_uniqueness_threshold`,
  `Papers.«arxiv-2411.17925».unique_stable_fixedPoint_mod_const_of_ge`,
  `Papers.«arxiv-2411.17925».unique_stable_fixedPoint_of_ge`,
  `Papers.«arxiv-2411.17925».unique_stable_fixedPoint_mod_const_of_injective_ge`,
  `Papers.«arxiv-2411.17925».unique_stable_fixedPoint_of_injective_ge`,
  `Papers.«arxiv-2411.17925».hasDerivAt_orderParameter_sq_identical`,
  `Papers.«arxiv-2411.17925».erratum_orderParameter_strictlyIncreasing_counterexample`: cohesive
  uniqueness bounds, identical-oscillator dissipation, and heterogeneous order-parameter
  counterexample.

## Source correspondence

Formalizes Sections 2.3 and 2.4 (`main.tex`, lines 306–347) of `arXiv:2411.17925` (paired with
`Papers/arxiv-2411.17925/TwistedEquilibria.lean` for the `C₅` twisted-equilibrium counterexample).

## Formalization notes

* **Missing `√N` factor in the lower bound `K_L` (`main.tex`, Section 2.3, lines 329–334)**:
  `K_L = 2 √N ‖ω‖₂ / λ₂(G)` is missing a factor of `√N` (the 2-norm bound is `2 N ‖ω‖₂ / λ₂(G)`).
  Witnessed on `Fin 100` (`G = ⊤`, `ω = (1, -1, 0, …, 0)`, `K = 1 / 2 > K_L = √2 / 5`) by
  `erratum_fixedPoint_KL_counterexample`.
* **Twisted locally stable equilibria on cycles of length `≥ 5` (`main.tex`, Section 2.4, Item 2,
  lines 336–342)**: uniqueness up to `span(1_N)` holds within the edge-cohesive region
  `|θ_i - θ_j| < π / 2` (`unique_stable_fixedPoint_mod_const_of_ge`), whereas global uniqueness
  among all locally exponentially stable equilibria fails on `SimpleGraph.cycleGraph 5` (proved in
  `Papers/arxiv-2411.17925/TwistedEquilibria.lean`).
* **Non-monotonicity of the order parameter for heterogeneous frequencies (`main.tex`, Section 2.4,
  line 342)**: for `ω ≠ 0`, `r(θ(t))` is not strictly increasing along every trajectory even above
  the uniqueness threshold, as witnessed on `Fin 2` by
  `erratum_orderParameter_strictlyIncreasing_counterexample`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2411_17925

/-! ### 1. Sinc-Weighted Laplacian and Pseudoinverse Fixed-Point Reformulation -/

section SincFixedPointMap

/-- Edge-wise sinc weights `Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)` along the arcs of `D`. -/
noncomputable def sincEdgeWeights {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) (e : V × V) : ℝ :=
  Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)

theorem sincEdgeWeights_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) :
    sincEdgeWeights D θ = fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e) :=
  rfl

@[simp, grind =]
theorem sincEdgeWeights_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) (e : V × V) :
    sincEdgeWeights D θ e = Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e) :=
  rfl

/-- Whenever `|((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ π / 2`, we have `2 / π ≤ sincEdgeWeights D θ e`. -/
theorem two_div_pi_le_sincEdgeWeights {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {θ : V → ℝ} {e : V × V}
    (h : |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2) :
    2 / Real.pi ≤ sincEdgeWeights D θ e := by
  rw [sincEdgeWeights_apply, ← Real.sinc_pi_div_two]
  exact Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos Real.pi_div_two_pos])
    (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])

/-- Whenever `|((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ π / 2`, the sinc arc weight is strictly positive. -/
theorem sincEdgeWeights_pos_of_abs_le_pi_div_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {θ : V → ℝ} {e : V × V}
    (h : |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2) :
    0 < sincEdgeWeights D θ e :=
  lt_of_lt_of_le (div_pos two_pos Real.pi_pos) (two_div_pi_le_sincEdgeWeights D h)

/-- The sinc-weighted incidence Laplacian `L_W(θ) = B * diag(sinc(Bᵀ θ)) * Bᵀ`. -/
noncomputable def sincWeightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) : Matrix V V ℝ :=
  weightedIncidenceLaplacian D (sincEdgeWeights D θ)

theorem sincWeightedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) :
    sincWeightedLaplacian D θ = weightedIncidenceLaplacian D (sincEdgeWeights D θ) :=
  rfl

/-- Fundamental algebraic identity `L_W(θ) *ᵥ θ = B *ᵥ sin(Bᵀ θ)`. -/
theorem sincWeightedLaplacian_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) :
    sincWeightedLaplacian D θ *ᵥ θ =
      D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e) := by
  rw [sincWeightedLaplacian_def, weightedIncidenceLaplacian_def, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext e
  rw [Matrix.mulVec_diagonal, sincEdgeWeights_apply]
  by_cases hx : ((D.incMatrix ℝ)ᵀ *ᵥ θ) e = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

/-- The pseudoinverse fixed-point map `T(θ) = L_W(θ)⁺ ((N / K) ω)`. -/
noncomputable def fixedPointMap {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) : V → ℝ :=
  (sincWeightedLaplacian D θ).pinv *ᵥ (((Fintype.card V : ℝ) / K) • ω)

theorem fixedPointMap_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    fixedPointMap D ω K θ =
      (sincWeightedLaplacian D θ).pinv *ᵥ (((Fintype.card V : ℝ) / K) • ω) :=
  rfl

/-- For mean-zero `ω` and cohesive `θ`, `fixedPointMap D ω K θ` has zero coordinate sum. -/
theorem sum_fixedPointMap_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) (K : ℝ) {θ : V → ℝ}
    (hθ : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2) :
    ∑ i : V, fixedPointMap D ω K θ i = 0 := by
  have hw : ∀ e, D.Adj e.1 e.2 → 0 < sincEdgeWeights D θ e :=
    fun e he ↦ sincEdgeWeights_pos_of_abs_le_pi_div_two D (hθ e he)
  have hy : ∑ i : V, (((Fintype.card V : ℝ) / K) • ω) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hω, mul_zero]
  exact (weightedIncidenceLaplacian_mulVec_pinv_mulVec hD hG hw hy).2

/-- **Pseudoinverse fixed-point equivalence**: for a connected graph `G`, zero-sum `ω` and `θ`,
`K > 0`, and `|θ_v - θ_u| ≤ π / 2` on all edges, `graphKuramotoVectorField G ω K θ = 0` holds if
and only if `fixedPointMap D ω K θ = θ`. -/
theorem equilibrium_iff_fixedPointMap {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    {θ : V → ℝ} (hθ_sum : ∑ i : V, θ i = 0)
    (hθ : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2) :
    graphKuramotoVectorField G ω K θ = 0 ↔ fixedPointMap D ω K θ = θ := by
  have : Nonempty V := hG.nonempty
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∀ e, D.Adj e.1 e.2 → 0 < sincEdgeWeights D θ e :=
    fun e he ↦ sincEdgeWeights_pos_of_abs_le_pi_div_two D (hθ e he)
  have hy : ∑ i : V, (((Fintype.card V : ℝ) / K) • ω) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hω, mul_zero]
  constructor
  · intro heq
    rw [graphKuramotoVectorField_eq_incMatrix hD, sub_eq_zero, ← sincWeightedLaplacian_mulVec_eq]
      at heq
    have hscaled : ((Fintype.card V : ℝ) / K) • ω = sincWeightedLaplacian D θ *ᵥ θ := by
      rw [heq, smul_smul]
      have h1 : ((Fintype.card V : ℝ) / K) * (K / Fintype.card V) = 1 := by
        field_simp [hK.ne', hN0]
      rw [h1, one_smul]
    rw [fixedPointMap_def, hscaled, sincWeightedLaplacian_def]
    exact pinv_mulVec_weightedIncidenceLaplacian_mulVec hD hG hw hθ_sum
  · intro hfix
    have hLw := (weightedIncidenceLaplacian_mulVec_pinv_mulVec hD hG hw hy).1
    change sincWeightedLaplacian D θ *ᵥ fixedPointMap D ω K θ =
      ((Fintype.card V : ℝ) / K) • ω at hLw
    rw [hfix, sincWeightedLaplacian_mulVec_eq] at hLw
    rw [graphKuramotoVectorField_eq_incMatrix hD, sub_eq_zero]
    ext i
    have hi := congr_fun hLw i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    calc
      ω i = (K / Fintype.card V) * (((Fintype.card V : ℝ) / K) * ω i) := by
            field_simp [hK.ne', hN0]
      _ = ((K / Fintype.card V) •
            (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e))) i := by
            rw [← hi]; rfl

end SincFixedPointMap

/-! ### 2. Brouwer Fixed-Point Existence Bounds and `K_L` Erratum Witness -/

section BrouwerExistence

/-- Continuity of `x ↦ WithLp.toLp 2 (fixedPointMap D ω K (WithLp.ofLp x))` on the closed
edge-cohesive domain `|((D.incMatrix ℝ)ᵀ *ᵥ x) e| ≤ π / 2`. -/
theorem continuousOn_fixedPointMap_lp {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected) (ω : V → ℝ) (K : ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ V ↦ WithLp.toLp 2 (fixedPointMap D ω K (WithLp.ofLp x)))
      {x : EuclideanSpace ℝ V |
        ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ WithLp.ofLp x) e| ≤ Real.pi / 2} := by
  let P : Matrix V V ℝ := ((Fintype.card V : ℝ)⁻¹) • allOnesMatrix V
  let M : EuclideanSpace ℝ V → Matrix V V ℝ := fun x ↦ sincWeightedLaplacian D (WithLp.ofLp x) + P
  have hM_cont : Continuous M := by
    refine continuous_matrix fun i j ↦ Continuous.add ?_ continuous_const
    simp only [sincWeightedLaplacian_def, weightedIncidenceLaplacian_def, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine continuous_finsetSum (Finset.univ : Finset (V × V)) fun k _ ↦
      (continuous_const.mul (Real.continuous_sinc.comp ?_)).mul continuous_const
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum (Finset.univ : Finset V) fun v _ ↦
      continuous_const.mul (EuclideanSpace.proj v : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous
  let dom : Set (EuclideanSpace ℝ V) :=
    {x | ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ WithLp.ofLp x) e| ≤ Real.pi / 2}
  have hMinv_contOn : ContinuousOn (fun x ↦ (M x)⁻¹) dom := by
    intro x hx
    have hw := fun e he ↦ sincEdgeWeights_pos_of_abs_le_pi_div_two D (hx e he)
    have hdet : IsUnit (M x).det :=
      (Matrix.isUnit_iff_isUnit_det (M x)).mp (isUnit_weightedIncidenceLaplacian_add_avg hD hG hw)
    exact ((continuousAt_matrix_inv (M x) (NormedRing.inverse_continuousAt hdet.unit)).comp
      hM_cont.continuousAt).continuousWithinAt
  have hpi : ContinuousOn (fun x ↦ fixedPointMap D ω K (WithLp.ofLp x)) dom := by
    rw [continuousOn_pi]
    intro i
    have heq :
        Set.EqOn (fun x ↦ fixedPointMap D ω K (WithLp.ofLp x) i)
          (fun x ↦ (((M x)⁻¹ - P) *ᵥ (((Fintype.card V : ℝ) / K) • ω)) i) dom := by
      intro x hx
      dsimp only
      have hw := fun e he ↦ sincEdgeWeights_pos_of_abs_le_pi_div_two D (hx e he)
      rw [fixedPointMap_def, sincWeightedLaplacian_def,
        weightedIncidenceLaplacian_pinv_eq hD hG hw]
      rfl
    refine ContinuousOn.congr ?_ heq
    simp only [Matrix.mulVec, dotProduct]
    let f : EuclideanSpace ℝ V → V → ℝ :=
      fun x j ↦ ((M x)⁻¹ - P) i j * (((Fintype.card V : ℝ) / K) • ω) j
    have hf : ContinuousOn f dom := by
      rw [continuousOn_pi]
      intro j
      exact (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_id.sub continuous_const))).comp_continuousOn hMinv_contOn).mul
        continuousOn_const
    exact (continuous_finsetSum (Finset.univ : Finset V) fun j _ ↦
      continuous_apply j).comp_continuousOn hf
  exact ((EuclideanSpace.equiv V ℝ).symm :
    (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).continuous.comp_continuousOn hpi

private lemma incMatrix_transpose_mulVec_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (x : V → ℝ) {e : V × V} (he : D.Adj e.1 e.2) :
    ((D.incMatrix ℝ)ᵀ *ᵥ x) e = x e.2 - x e.1 := by
  simp [D.incMatrix_transpose_mulVec_apply ℝ x e, he, hD.isLoopless.ne_of_adj he]

private lemma abs_apply_le_norm_lp {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) (i : V) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

private lemma abs_sub_le_sqrt_two_mul_norm_lp {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) (i j : V) :
    |x i - x j| ≤ Real.sqrt 2 * ‖x‖ := by
  classical
  by_cases hij : i = j
  · subst hij; simp only [sub_self, abs_zero]; positivity
  · have hpair : (x i) ^ 2 + (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset V))
        fun k _ _ ↦ sq_nonneg (x k)
      rwa [Finset.sum_pair hij] at hsum
    have hsq : |x i - x j| ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (x i + x j)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Spectral operator-norm bound for `fixedPointMap D ω K θ` on mean-zero configurations inside
the cohesive domain `|θ_v - θ_u| ≤ π / 2`. -/
theorem norm_fixedPointMap_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K) {θ : V → ℝ}
    (hθ : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2) :
    ‖WithLp.toLp 2 (fixedPointMap D ω K θ)‖ ≤
      (Real.pi / 2) *
        ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hc_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hw := fun e he ↦ two_div_pi_le_sincEdgeWeights D (hθ e he)
  have hy : ∑ i : V, (((Fintype.card V : ℝ) / K) • ω) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hω, mul_zero]
  have hnorm_y :
      ‖WithLp.toLp 2 (((Fintype.card V : ℝ) / K) • ω)‖ =
        ((Fintype.card V : ℝ) / K) * ‖WithLp.toLp 2 ω‖ := by
    change ‖((Fintype.card V : ℝ) / K) • WithLp.toLp 2 ω‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    ‖WithLp.toLp 2 (fixedPointMap D ω K θ)‖
        ≤ ‖WithLp.toLp 2 (((Fintype.card V : ℝ) / K) • ω)‖ /
            ((2 / Real.pi) * G.algebraicConnectivity) :=
          norm_weightedIncidenceLaplacian_pinv_mulVec_le hD hG hc_pos hw hy
    _ = (((Fintype.card V : ℝ) / K) * ‖WithLp.toLp 2 ω‖) /
          ((2 / Real.pi) * G.algebraicConnectivity) := by rw [hnorm_y]
    _ = (Real.pi / 2) *
          ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) := by
          field_simp [hK.ne', ha_pos.ne', Real.pi_pos.ne']

private lemma exists_fixedPoint_in_ball_of_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR_pos : 0 < R) (hR_edge : Real.sqrt 2 * R ≤ Real.pi / 2)
    (hR_map :
      (Real.pi / 2) * ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) ≤
        R) :
    ∃ θ : V → ℝ,
      graphKuramotoVectorField G ω K θ = 0 ∧
      ∑ i : V, θ i = 0 ∧
      ‖WithLp.toLp 2 θ‖ ≤ R := by
  classical
  obtain ⟨D, hD⟩ := G.exists_isOrientationOf
  let S : Set (EuclideanSpace ℝ V) :=
    {x : EuclideanSpace ℝ V | ∑ i : V, WithLp.ofLp x i = 0} ∩ Metric.closedBall 0 R
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ V) R).inter_left
      (isClosed_eq (continuous_finsetSum (Finset.univ : Finset V) fun i _ ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous) continuous_const)
  have hS_conv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall 0 R)
    intro x hx y hy a b _ _ _
    change ∑ i : V, (a • x + b • y).ofLp i = 0
    have hx' : ∑ i : V, x.ofLp i = 0 := hx
    have hy' : ∑ i : V, y.ofLp i = 0 := hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx', hy', mul_zero, add_zero]
  have hS_sub : S ⊆
      {x : EuclideanSpace ℝ V |
        ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ WithLp.ofLp x) e| ≤ Real.pi / 2} := by
    intro x hx e he
    rw [incMatrix_transpose_mulVec_of_adj hD (WithLp.ofLp x) he]
    have hnorm : ‖x‖ ≤ R := by simpa [S, dist_zero_right] using hx.2
    exact (abs_sub_le_sqrt_two_mul_norm_lp x e.2 e.1).trans
      ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg 2)).trans hR_edge)
  let F : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun x ↦ WithLp.toLp 2 (fixedPointMap D ω K (WithLp.ofLp x))
  have hF_maps : Set.MapsTo F S S := by
    intro x hx
    refine ⟨sum_fixedPointMap_eq_zero hD hG hω K (hS_sub hx), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fixedPointMap_le hD hG hV hω hK (hS_sub hx)).trans hR_map
  obtain ⟨xstar, hxstar_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex hS_comp hS_conv ⟨0, by simp [S, hR_pos.le]⟩
      ⟨hF_maps.restrict F S S,
        ((continuousOn_fixedPointMap_lp hD hG ω K).mono hS_sub).mapsToRestrict hF_maps⟩
  have hx_eq : fixedPointMap D ω K (WithLp.ofLp xstar.1) = WithLp.ofLp xstar.1 :=
    congrArg (fun y : S ↦ WithLp.ofLp y.1) hxstar_fix
  exact ⟨WithLp.ofLp xstar.1,
    (equilibrium_iff_fixedPointMap hD hG hω hK xstar.2.1 (hS_sub xstar.2)).mpr hx_eq,
    xstar.2.1, by simpa [S, dist_zero_right] using xstar.2.2⟩

/-- **Existence of a stable cohesive fixed point (2-norm bound)**: for a connected graph `G` on
`N ≥ 2` vertices, mean-zero frequencies `ω`, and `K ≥ 2 N ‖ω‖₂ / λ₂(G)` (`K > 0`), Brouwer's
fixed-point theorem produces a zero-sum equilibrium `θ` with `‖θ‖₂ ≤ π / 4` (hence `|θ_i| ≤ π / 4`
for all `i` and `|θ_i - θ_j| < π / 2` for all `i, j`), with strict inequality `|θ_i| < π / 4`
whenever `K > 2 N ‖ω‖₂ / λ₂(G)`. -/
theorem exists_stable_fixedPoint_of_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    (hK_ge : 2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity ≤ K) :
    ∃ θ : V → ℝ,
      graphKuramotoVectorField G ω K θ = 0 ∧
      ∑ i : V, θ i = 0 ∧
      ‖WithLp.toLp 2 θ‖ ≤ Real.pi / 4 ∧
      (∀ i : V, |θ i| ≤ Real.pi / 4) ∧
      (∀ i j : V, |θ i - θ j| < Real.pi / 2) ∧
      (2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity < K →
        ‖WithLp.toLp 2 θ‖ < Real.pi / 4 ∧ ∀ i : V, |θ i| < Real.pi / 4) := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have hR_pos : 0 < Real.pi / 4 := by positivity
  have hR_edge : Real.sqrt 2 * (Real.pi / 4) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hR_map :
      (Real.pi / 2) * ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) ≤
        Real.pi / 4 := by
    have h1 := (div_le_iff₀ ha_pos).mp hK_ge
    have h2 : (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hK ha_pos) two_pos]; linarith
    nlinarith [Real.pi_pos]
  obtain ⟨θ, heq, hsum, hnorm⟩ :=
    exists_fixedPoint_in_ball_of_bound G hG hV hω hK hR_pos hR_edge hR_map
  refine ⟨θ, heq, hsum, hnorm, fun i ↦ (abs_apply_le_norm_lp (WithLp.toLp 2 θ) i).trans hnorm,
    fun i j ↦ ?_, fun hK_gt ↦ ?_⟩
  · calc
      |θ i - θ j| ≤ Real.sqrt 2 * ‖WithLp.toLp 2 θ‖ :=
        abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θ) i j
      _ ≤ Real.sqrt 2 * (Real.pi / 4) := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg 2)
      _ < 2 * (Real.pi / 4) := mul_lt_mul_of_pos_right hsqrt2_lt hR_pos
      _ = Real.pi / 2 := by ring
  · obtain ⟨D, hD⟩ := G.exists_isOrientationOf
    have hθ_edge : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2 := fun e he ↦ by
      rw [incMatrix_transpose_mulVec_of_adj hD θ he]
      exact (abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θ) e.2 e.1).trans
        ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg 2)).trans hR_edge)
    have hfix := (equilibrium_iff_fixedPointMap hD hG hω hK hsum hθ_edge).mp heq
    have h1 := (div_lt_iff₀ ha_pos).mp hK_gt
    have h2 : (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity) < 1 / 2 := by
      rw [div_lt_div_iff₀ (mul_pos hK ha_pos) two_pos]; linarith
    have hnorm_lt : ‖WithLp.toLp 2 θ‖ < Real.pi / 4 := by
      rw [← hfix]
      exact (norm_fixedPointMap_le hD hG hV hω hK hθ_edge).trans_lt (by nlinarith [Real.pi_pos])
    exact ⟨hnorm_lt, fun i ↦ (abs_apply_le_norm_lp (WithLp.toLp 2 θ) i).trans_lt hnorm_lt⟩

/-- **Existence of an edge-cohesive fixed point**: for a connected graph `G` on `N ≥ 2` vertices,
mean-zero frequencies `ω`, and `K ≥ √2 N ‖ω‖₂ / λ₂(G)` (`K > 0`), there exists a zero-sum
equilibrium `θ` with `‖θ‖₂ ≤ π / (2 √2)` and `|θ_i - θ_j| ≤ π / 2` for all `i, j` (strictly
`< π / 2` when the coupling inequality is strict). -/
theorem exists_edge_cohesive_fixedPoint_of_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    (hK_ge : Real.sqrt 2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity ≤ K) :
    ∃ θ : V → ℝ,
      graphKuramotoVectorField G ω K θ = 0 ∧
      ∑ i : V, θ i = 0 ∧
      ‖WithLp.toLp 2 θ‖ ≤ Real.pi / (2 * Real.sqrt 2) ∧
      (∀ i j : V, |θ i - θ j| ≤ Real.pi / 2) ∧
      (Real.sqrt 2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity < K →
        ‖WithLp.toLp 2 θ‖ < Real.pi / (2 * Real.sqrt 2) ∧
        ∀ i j : V, |θ i - θ j| < Real.pi / 2) := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hR_pos : 0 < Real.pi / (2 * Real.sqrt 2) := by positivity
  have hR_edge : Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) ≤ Real.pi / 2 := by
    have heq : Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) = Real.pi / 2 := by
      field_simp [hsq2_pos.ne']
    exact heq.le
  have hR_map :
      (Real.pi / 2) * ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) ≤
        Real.pi / (2 * Real.sqrt 2) := by
    have h1 := (div_le_iff₀ ha_pos).mp hK_ge
    have h2 : (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity) ≤
        1 / Real.sqrt 2 := by
      rw [div_le_div_iff₀ (mul_pos hK ha_pos) hsq2_pos]; linarith
    calc
      (Real.pi / 2) * ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity))
          ≤ (Real.pi / 2) * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left h2 Real.pi_div_two_pos.le
      _ = Real.pi / (2 * Real.sqrt 2) := by ring
  obtain ⟨θ, heq, hsum, hnorm⟩ :=
    exists_fixedPoint_in_ball_of_bound G hG hV hω hK hR_pos hR_edge hR_map
  refine ⟨θ, heq, hsum, hnorm, fun i j ↦
    (abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θ) i j).trans
      ((mul_le_mul_of_nonneg_left hnorm hsq2_pos.le).trans hR_edge), fun hK_gt ↦ ?_⟩
  obtain ⟨D, hD⟩ := G.exists_isOrientationOf
  have hθ_edge : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ) e| ≤ Real.pi / 2 := fun e he ↦ by
    rw [incMatrix_transpose_mulVec_of_adj hD θ he]
    exact (abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θ) e.2 e.1).trans
      ((mul_le_mul_of_nonneg_left hnorm hsq2_pos.le).trans hR_edge)
  have hfix := (equilibrium_iff_fixedPointMap hD hG hω hK hsum hθ_edge).mp heq
  have h1 := (div_lt_iff₀ ha_pos).mp hK_gt
  have h2 : (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity) <
      1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (mul_pos hK ha_pos) hsq2_pos]; linarith
  have hnorm_lt : ‖WithLp.toLp 2 θ‖ < Real.pi / (2 * Real.sqrt 2) := by
    rw [← hfix]
    calc
      ‖WithLp.toLp 2 (fixedPointMap D ω K θ)‖
          ≤ (Real.pi / 2) *
              ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity)) :=
            norm_fixedPointMap_le hD hG hV hω hK hθ_edge
      _ < (Real.pi / 2) * (1 / Real.sqrt 2) := mul_lt_mul_of_pos_left h2 Real.pi_div_two_pos
      _ = Real.pi / (2 * Real.sqrt 2) := by ring
  refine ⟨hnorm_lt, fun i j ↦ ?_⟩
  calc
    |θ i - θ j| ≤ Real.sqrt 2 * ‖WithLp.toLp 2 θ‖ :=
      abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θ) i j
    _ < Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) := mul_lt_mul_of_pos_left hnorm_lt hsq2_pos
    _ = Real.pi / 2 := by field_simp [hsq2_pos.ne']

/-- **Counterexample to the unadjusted `√N` threshold `K_L`**: on `Fin 100` with `G = ⊤`
(`λ₂(G) = 100`) and `ω = (1, -1, 0, …, 0)`, the unadjusted bound
`2 √N ‖ω‖₂ / λ₂(G) = √2 / 5` is strictly less than `1 / 2`, yet no fixed point of
`graphKuramotoVectorField G ω (1 / 2)` exists. -/
theorem erratum_fixedPoint_KL_counterexample :
    let G : SimpleGraph (Fin 100) := ⊤
    let ω : Fin 100 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    (∑ i : Fin 100, ω i = 0) ∧
      ‖WithLp.toLp 2 ω‖ = Real.sqrt 2 ∧
      2 * Real.sqrt (Fintype.card (Fin 100) : ℝ) * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity < 1 / 2 ∧
      ∀ θ : Fin 100 → ℝ, graphKuramotoVectorField G ω (1 / 2) θ ≠ 0 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 100) := ⊤
  set ω : Fin 100 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hsum_ω : ∑ i : Fin 100, ω i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 100)),
      ← Finset.add_sum_erase _ _ (by decide : (1 : Fin 100) ∈ Finset.univ.erase 0)]
    have hrest : (∑ i ∈ (Finset.univ.erase (0 : Fin 100)).erase 1, ω i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [ω, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    rw [hrest]; simp [ω]
  have hnorm_ω : ‖WithLp.toLp 2 ω‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 ω‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 100)),
        ← Finset.add_sum_erase _ _ (by decide : (1 : Fin 100) ∈ Finset.univ.erase 0)]
      have hrest : (∑ i ∈ (Finset.univ.erase (0 : Fin 100)).erase 1, (ω i) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [ω, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
      rw [hrest]; simp [ω]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq two_pos.le (norm_nonneg _)).mpr hsq.symm).symm
  have hKL :
      2 * Real.sqrt (Fintype.card (Fin 100) : ℝ) * ‖WithLp.toLp 2 ω‖ /
        G.algebraicConnectivity < 1 / 2 := by
    rw [algebraicConnectivity_top_eq (by decide : 2 ≤ Fintype.card (Fin 100)), hnorm_ω,
      Fintype.card_fin]
    have h100 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
      rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    rw [h100]; norm_num; linarith
  refine ⟨hsum_ω, hnorm_ω, hKL, fun θ heq ↦ ?_⟩
  have h0_eq := congr_fun heq 0
  have h1_eq := congr_fun heq 1
  have hsum_top : ∀ i : Fin 100,
      (∑ j ∈ G.neighborFinset i, Real.sin (θ i - θ j)) = ∑ j : Fin 100, Real.sin (θ i - θ j) :=
    fun i ↦ Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      have hij : i = j := by
        have hji : j = i := by simpa [G, SimpleGraph.mem_neighborFinset] using hj
        exact hji.symm
      rw [hij, sub_self, Real.sin_zero]
  rw [graphKuramotoVectorField_apply, Fintype.card_fin, hsum_top] at h0_eq h1_eq
  have hω0 : ω 0 = 1 := by simp [ω]
  have hω1 : ω 1 = -1 := by simp [ω]
  rw [hω0] at h0_eq; rw [hω1] at h1_eq
  have hs0 : (∑ j : Fin 100, Real.sin (θ 0 - θ j)) = 200 := by norm_num at h0_eq; linarith
  have hs1 : (∑ j : Fin 100, Real.sin (θ 1 - θ j)) = -200 := by norm_num at h1_eq; linarith
  have hdiff :
      (∑ j : Fin 100, (Real.sin (θ 0 - θ j) - Real.sin (θ 1 - θ j))) = 400 := by
    rw [Finset.sum_sub_distrib, hs0, hs1]; ring
  have hbound :
      (∑ j : Fin 100, (Real.sin (θ 0 - θ j) - Real.sin (θ 1 - θ j))) ≤ 200 := by
    calc
      (∑ j : Fin 100, (Real.sin (θ 0 - θ j) - Real.sin (θ 1 - θ j)))
          ≤ ∑ _j : Fin 100, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            linarith [Real.sin_le_one (θ 0 - θ j), Real.neg_one_le_sin (θ 1 - θ j)]
      _ = 200 := by simp; norm_num
  linarith

end BrouwerExistence

/-! ### 3. Uniqueness of Cohesive Fixed Points and Order Parameter Behavior -/

section UniquenessAndOrderParameter

/-- **Strict uniqueness of cohesive equilibria up to constant phase shifts**: on a connected graph
`G` with any `K > 0`, two equilibria `θ₁, θ₂` whose edge phase differences both lie in
`(-π / 2, π / 2)` differ by a uniform constant `c : ℝ`. -/
theorem unique_cohesive_equilibrium_mod_const {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {ω : V → ℝ} {K : ℝ} (hK : 0 < K)
    {θ₁ θ₂ : V → ℝ}
    (heq₁ : graphKuramotoVectorField G ω K θ₁ = 0)
    (heq₂ : graphKuramotoVectorField G ω K θ₂ = 0)
    (hcoh₁ : ∀ i j : V, G.Adj i j → |θ₁ i - θ₁ j| < Real.pi / 2)
    (hcoh₂ : ∀ i j : V, G.Adj i j → |θ₂ i - θ₂ j| < Real.pi / 2) :
    ∃ c : ℝ, ∀ i : V, θ₂ i = θ₁ i + c := by
  classical
  have : Nonempty V := hG.nonempty
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨D, hD⟩ := G.exists_isOrientationOf
  have hB1 : (K / Fintype.card V) •
      (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e)) = ω := by
    have h1 := heq₁; rw [graphKuramotoVectorField_eq_incMatrix hD, sub_eq_zero] at h1; exact h1.symm
  have hB2 : (K / Fintype.card V) •
      (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e)) = ω := by
    have h2 := heq₂; rw [graphKuramotoVectorField_eq_incMatrix hD, sub_eq_zero] at h2; exact h2.symm
  have hB_diff :
      D.incMatrix ℝ *ᵥ
        ((fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e)) -
          (fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e))) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact smul_right_injective (V → ℝ) (div_ne_zero hK.ne' hN0) (hB1.trans hB2.symm)
  have hdot :
      (∑ e : V × V,
        (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e - ((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e) *
          (Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e) -
            Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e))) = 0 := by
    have h0 :
        (θ₁ - θ₂) ⬝ᵥ
          (D.incMatrix ℝ *ᵥ
            ((fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e)) -
              (fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e)))) = 0 := by
      rw [hB_diff, dotProduct_zero]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub] at h0
    simpa [dotProduct] using h0
  have hnonneg : ∀ e ∈ (Finset.univ : Finset (V × V)),
      0 ≤ (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e - ((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e) *
        (Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₁) e) -
          Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ₂) e)) := by
    intro e _
    rw [D.incMatrix_transpose_mulVec_apply ℝ θ₁ e, D.incMatrix_transpose_mulVec_apply ℝ θ₂ e]
    split_ifs with he
    · have hadj : G.Adj e.2 e.1 := (hD.adj_of_adj he.1).symm
      have hb1 := abs_le.mp (hcoh₁ e.2 e.1 hadj).le
      have hb2 := abs_le.mp (hcoh₂ e.2 e.1 hadj).le
      rcases le_total (θ₁ e.2 - θ₁ e.1) (θ₂ e.2 - θ₂ e.1) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.strictMonoOn_sin.monotoneOn hb1 hb2 hle))
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (Real.strictMonoOn_sin.monotoneOn hb2 hb1 hle))
    · simp
  have hadj_eq : ∀ u v : V, G.Adj u v → θ₂ u - θ₁ u = θ₂ v - θ₁ v := by
    intro u v huv
    have hstep : ∀ a b : V, D.Adj a b → θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
      intro a b hab
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot (a, b) (Finset.mem_univ _)
      rw [incMatrix_transpose_mulVec_of_adj hD θ₁ hab,
        incMatrix_transpose_mulVec_of_adj hD θ₂ hab] at he0
      have hadj' : G.Adj b a := (hD.adj_of_adj hab).symm
      rcases mul_eq_zero.mp he0 with hsub | hsin
      · exact sub_eq_zero.mp hsub
      · exact Real.strictMonoOn_sin.injOn (abs_le.mp (hcoh₁ b a hadj').le)
          (abs_le.mp (hcoh₂ b a hadj').le) (sub_eq_zero.mp hsin)
    rcases hD.adj_or_adj_of_adj huv with h1 | h2
    · linarith [hstep u v h1]
    · linarith [hstep v u h2]
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine ⟨θ₂ v₀ - θ₁ v₀, fun i ↦ ?_⟩
  have hwalk : θ₂ i - θ₁ i = θ₂ v₀ - θ₁ v₀ := by
    obtain ⟨p⟩ := hG i v₀
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_eq _ _ h).trans ih
  linarith

/-- **Strict uniqueness of zero-sum cohesive equilibria**: on a connected graph `G` with any
`K > 0`, at most one equilibrium with a prescribed phase sum exists in the open edge-cohesive
region `|θ_i - θ_j| < π / 2`. -/
theorem unique_cohesive_equilibrium_of_sum_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {ω : V → ℝ} {K : ℝ} (hK : 0 < K)
    {θ₁ θ₂ : V → ℝ}
    (heq₁ : graphKuramotoVectorField G ω K θ₁ = 0)
    (heq₂ : graphKuramotoVectorField G ω K θ₂ = 0)
    (hsum : ∑ i : V, θ₁ i = ∑ i : V, θ₂ i)
    (hcoh₁ : ∀ i j : V, G.Adj i j → |θ₁ i - θ₁ j| < Real.pi / 2)
    (hcoh₂ : ∀ i j : V, G.Adj i j → |θ₂ i - θ₂ j| < Real.pi / 2) :
    θ₁ = θ₂ := by
  have : Nonempty V := hG.nonempty
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨c, hc⟩ := unique_cohesive_equilibrium_mod_const hG hK heq₁ heq₂ hcoh₁ hcoh₂
  have hsum_c : (Fintype.card V : ℝ) * c = 0 := by
    have hs : ∑ i : V, θ₂ i = ∑ i : V, (θ₁ i + c) := Finset.sum_congr rfl fun i _ ↦ hc i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    linarith
  have hc0 : c = 0 := (mul_eq_zero.mp hsum_c).resolve_left hN0
  ext i
  linarith [hc i]

/-- Comparison between the existence threshold `2 N ‖ω‖₂ / λ₂(G)` and the stronger uniqueness
threshold `(π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`. -/
theorem existence_threshold_le_uniqueness_threshold {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) :
    2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity ≤
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have ha_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G
  have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 / 4 := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith
  have hnum_nn : 0 ≤ (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ := by positivity
  calc
    2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity
        = 2 * ((Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ * G.algebraicConnectivity /
            G.algebraicConnectivity ^ 2) := by field_simp [ha_pos.ne']
    _ ≤ (Real.pi ^ 2 / 4) *
          ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
            G.algebraicConnectivity ^ 2) := by
          refine mul_le_mul hpi2 (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
            (by positivity) (by positivity)
          calc
            (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ * G.algebraicConnectivity
                ≤ (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ * G.maxLapEigenvalue :=
                  mul_le_mul_of_nonneg_left ha_le hnum_nn
            _ = (Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ := by ring

private lemma existence_threshold_lt_of_uniqueness_threshold_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (ω : V → ℝ)
    {K : ℝ} (hK : 0 < K)
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity < K := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have ha_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G
  by_cases hω0 : ‖WithLp.toLp 2 ω‖ = 0
  · rw [hω0]; simpa using hK
  · have hω_pos : 0 < ‖WithLp.toLp 2 ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hω0)
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hpi2 : (2 : ℝ) < Real.pi ^ 2 / 4 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hpos_frac :
        0 < (Fintype.card V : ℝ) * G.algebraicConnectivity * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2 := by positivity
    have hle_frac :
        (Fintype.card V : ℝ) * G.algebraicConnectivity * ‖WithLp.toLp 2 ω‖ /
            G.algebraicConnectivity ^ 2 ≤
          (Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
            G.algebraicConnectivity ^ 2 := by
      gcongr
    calc
      2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity
          = 2 * ((Fintype.card V : ℝ) * G.algebraicConnectivity * ‖WithLp.toLp 2 ω‖ /
              G.algebraicConnectivity ^ 2) := by field_simp [ha_pos.ne']
      _ < (Real.pi ^ 2 / 4) *
            ((Fintype.card V : ℝ) * G.algebraicConnectivity * ‖WithLp.toLp 2 ω‖ /
              G.algebraicConnectivity ^ 2) := mul_lt_mul_of_pos_right hpi2 hpos_frac
      _ ≤ (Real.pi ^ 2 / 4) *
            ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
              G.algebraicConnectivity ^ 2) :=
            mul_le_mul_of_nonneg_left hle_frac (by positivity)
      _ ≤ K := hK_ge

private lemma pos_coupling_of_injective_of_uniqueness_threshold_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω_inj : Function.Injective ω) {K : ℝ}
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    0 < K := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  have hω_ne : WithLp.toLp 2 ω ≠ 0 := fun h0 ↦ hij <| hω_inj <| by
    have hi : ω i = 0 := congr_arg (fun x : EuclideanSpace ℝ V ↦ x i) h0
    have hj : ω j = 0 := congr_arg (fun x : EuclideanSpace ℝ V ↦ x j) h0
    exact hi.trans hj.symm
  have hω_pos : 0 < ‖WithLp.toLp 2 ω‖ := norm_pos_iff.mpr hω_ne
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hmax_pos : 0 < G.maxLapEigenvalue :=
    lt_of_lt_of_le ha_pos (SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G)
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) hK_ge

/-- **Existence and uniqueness (up to `span(1_N)`) of a stable cohesive fixed point**: under
`0 < K` and the weak coupling bound `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`, there exists a
zero-sum locally exponentially stable equilibrium `θ*` with `‖θ*‖₂ < π / 4`, `|θ*_i| < π / 4`, and
`|θ*_i - θ*_j| < π / 2`, and every edge-cohesive equilibrium `θ` (`|θ_i - θ_j| < π / 2` on edges of
`G`) differs from `θ*` by a uniform constant shift. (On graphs containing cycles of length `≥ 5`,
restricting uniqueness to edge-cohesive equilibria is sharp; see
`erratum_unique_stable_fixedPoint_twisted_counterexample`.) -/
theorem unique_stable_fixedPoint_mod_const_of_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    ∃ θstar : V → ℝ,
      graphKuramotoVectorField G ω K θstar = 0 ∧
      ∑ i : V, θstar i = 0 ∧
      ‖WithLp.toLp 2 θstar‖ < Real.pi / 4 ∧
      (∀ i : V, |θstar i| < Real.pi / 4) ∧
      (∀ i j : V, |θstar i - θstar j| < Real.pi / 2) ∧
      (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ V, distToEquilibriumOrbit θstar θ₀ < δ →
        ∀ t ≥ 0,
          distToEquilibriumOrbit θstar (graphKuramotoFlow G ω K t θ₀) ≤
            Real.exp (-α * t) * distToEquilibriumOrbit θstar θ₀) ∧
      ∀ θ : V → ℝ,
        graphKuramotoVectorField G ω K θ = 0 →
        (∀ i j : V, G.Adj i j → |θ i - θ j| < Real.pi / 2) →
        ∃ c : ℝ, ∀ i : V, θ i = θstar i + c := by
  have hK1_lt :
      2 * (Fintype.card V : ℝ) * ‖WithLp.toLp 2 ω‖ / G.algebraicConnectivity < K :=
    existence_threshold_lt_of_uniqueness_threshold_le G hG hV ω hK hK_ge
  obtain ⟨θstar, heq, hsum, hnorm_le, _, hpair, hstrict⟩ :=
    exists_stable_fixedPoint_of_ge G hG hV hω hK hK1_lt.le
  obtain ⟨hnorm_lt, hcoord_lt⟩ := hstrict hK1_lt
  have hγ_le : ∀ i j : V, G.Adj i j → ∃ k : ℤ,
      |θstar i - θstar j - 2 * Real.pi * k| ≤ Real.sqrt 2 * (Real.pi / 4) := fun i j _ ↦
    ⟨0, by
      simpa using (abs_sub_le_sqrt_two_mul_norm_lp (WithLp.toLp 2 θstar) i j).trans
        (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg 2))⟩
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have hγ_lt : Real.sqrt 2 * (Real.pi / 4) < Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  obtain ⟨δ, hδ_pos, hstab⟩ := local_exponential_stability_graphKuramotoFlow_mod_two_pi
    G hV hG hK ω heq (by positivity) hγ_lt hγ_le
  set α : ℝ :=
    (K / Fintype.card V) * Real.cos ((Real.sqrt 2 * (Real.pi / 4) + Real.pi / 2) / 2) *
      G.algebraicConnectivity
  have hα_pos : 0 < α := by
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have ha_pos : 0 < G.algebraicConnectivity :=
      (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hγ_nn : 0 ≤ Real.sqrt 2 * (Real.pi / 4) := by positivity
    have hcos_pos : 0 < Real.cos ((Real.sqrt 2 * (Real.pi / 4) + Real.pi / 2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    dsimp [α]; positivity
  refine ⟨θstar, heq, hsum, hnorm_lt, hcoord_lt, hpair, ⟨δ, hδ_pos, α, hα_pos, ?_⟩,
    fun θ hθ_eq hθ_coh ↦
      unique_cohesive_equilibrium_mod_const hG hK heq hθ_eq (fun i j _ ↦ hpair i j) hθ_coh⟩
  intro θ₀ hθ₀ t ht
  exact (hstab θ₀ hθ₀).2.1 t ht

/-- **Existence and uniqueness of a zero-sum stable cohesive fixed point**: under `0 < K` and the
weak coupling threshold `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`, there is a unique zero-sum
equilibrium `θ*` in the open edge-cohesive region `|θ_i - θ_j| < π / 2`. -/
theorem unique_stable_fixedPoint_of_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0) {K : ℝ} (hK : 0 < K)
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    ∃! θstar : V → ℝ,
      graphKuramotoVectorField G ω K θstar = 0 ∧
      ∑ i : V, θstar i = 0 ∧
      ∀ i j : V, G.Adj i j → |θstar i - θstar j| < Real.pi / 2 := by
  obtain ⟨θstar, heq, hsum, _, _, hpair, _, _⟩ :=
    unique_stable_fixedPoint_mod_const_of_ge G hG hV hω hK hK_ge
  refine ⟨θstar, ⟨heq, hsum, fun i j _ ↦ hpair i j⟩, fun θ ⟨hθ_eq, hθ_sum, hθ_coh⟩ ↦ ?_⟩
  exact unique_cohesive_equilibrium_of_sum_eq_zero hG hK hθ_eq heq
    (hθ_sum.trans hsum.symm) hθ_coh (fun i j _ ↦ hpair i j)

/-- **Distinct-frequency existence and cohesive uniqueness (up to `span(1_N)`)**: for distinct
zero-mean natural frequencies (`Function.Injective ω`) and weak coupling inequality
`K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`, positivity `0 < K` holds automatically and there exists a
locally exponentially stable zero-sum cohesive equilibrium unique up to `span(1_N)` among all
edge-cohesive equilibria. -/
theorem unique_stable_fixedPoint_mod_const_of_injective_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω_inj : Function.Injective ω) (hω : ∑ i : V, ω i = 0) {K : ℝ}
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    ∃ θstar : V → ℝ,
      graphKuramotoVectorField G ω K θstar = 0 ∧
      ∑ i : V, θstar i = 0 ∧
      ‖WithLp.toLp 2 θstar‖ < Real.pi / 4 ∧
      (∀ i : V, |θstar i| < Real.pi / 4) ∧
      (∀ i j : V, |θstar i - θstar j| < Real.pi / 2) ∧
      (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ V, distToEquilibriumOrbit θstar θ₀ < δ →
        ∀ t ≥ 0,
          distToEquilibriumOrbit θstar (graphKuramotoFlow G ω K t θ₀) ≤
            Real.exp (-α * t) * distToEquilibriumOrbit θstar θ₀) ∧
      ∀ θ : V → ℝ,
        graphKuramotoVectorField G ω K θ = 0 →
        (∀ i j : V, G.Adj i j → |θ i - θ j| < Real.pi / 2) →
        ∃ c : ℝ, ∀ i : V, θ i = θstar i + c :=
  unique_stable_fixedPoint_mod_const_of_ge G hG hV hω
    (pos_coupling_of_injective_of_uniqueness_threshold_le G hG hV hω_inj hK_ge) hK_ge

/-- **Distinct-frequency existence and uniqueness of a zero-sum cohesive equilibrium**: for distinct
zero-mean natural frequencies (`Function.Injective ω`) and `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`,
there is a unique zero-sum equilibrium in `|θ_i - θ_j| < π / 2`. -/
theorem unique_stable_fixedPoint_of_injective_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {ω : V → ℝ} (hω_inj : Function.Injective ω) (hω : ∑ i : V, ω i = 0) {K : ℝ}
    (hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card V : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K) :
    ∃! θstar : V → ℝ,
      graphKuramotoVectorField G ω K θstar = 0 ∧
      ∑ i : V, θstar i = 0 ∧
      ∀ i j : V, G.Adj i j → |θstar i - θstar j| < Real.pi / 2 :=
  unique_stable_fixedPoint_of_ge G hG hV hω
    (pos_coupling_of_injective_of_uniqueness_threshold_le G hG hV hω_inj hK_ge) hK_ge

/-- **Order-parameter dissipation identity for identical all-to-all oscillators**: when `ω = 0` on
`G = ⊤`, along any trajectory of `graphKuramotoFlow (⊤ : SimpleGraph V) 0 K`,
`(d / dt) (orderParameter θ(t) ^ 2) =`
`(2 / (K * N)) * ∑ i, (graphKuramotoVectorField ⊤ 0 K θ(t) i) ^ 2`. -/
theorem hasDerivAt_orderParameter_sq_identical {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {K : ℝ} (hK : K ≠ 0)
    (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ orderParameter (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K s θ₀) ^ 2)
      ((2 / (K * Fintype.card V)) *
        ∑ i : V,
          (graphKuramotoVectorField (⊤ : SimpleGraph V) 0 K
            (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K t θ₀) i) ^ 2) t := by
  classical
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let θ : ℝ → EuclideanSpace ℝ V := fun s ↦ graphKuramotoFlow (⊤ : SimpleGraph V) 0 K s θ₀
  let v : V → ℝ := graphKuramotoVectorField (⊤ : SimpleGraph V) 0 K (θ t)
  have hr_eq : ∀ s : ℝ,
      orderParameter (θ s) ^ 2 =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ((∑ i : V, Real.cos (θ s i)) ^ 2 + (∑ i : V, Real.sin (θ s i)) ^ 2) := by
    intro s
    have h1 := one_sub_orderParameter_sq_eq_lapMatrix (WithLp.ofLp (θ s))
    rw [dotProduct_lapMatrix_top_mulVec_eq, dotProduct_lapMatrix_top_mulVec_eq] at h1
    have hdot :
        (∑ j : V, Real.cos (θ s j) * Real.cos (θ s j)) +
          (∑ j : V, Real.sin (θ s j) * Real.sin (θ s j)) = (Fintype.card V : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hpyth : ∀ j : V,
          Real.cos (θ s j) * Real.cos (θ s j) + Real.sin (θ s j) * Real.sin (θ s j) = 1 :=
        fun j ↦ by linear_combination Real.sin_sq_add_cos_sq (θ s j)
      simp_rw [hpyth, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [dotProduct, Function.comp_apply] at h1
    have hquad :
        (Fintype.card V : ℝ) * (∑ j : V, Real.cos (θ s j) * Real.cos (θ s j)) -
            (∑ j : V, Real.cos (θ s j)) ^ 2 +
            ((Fintype.card V : ℝ) * (∑ j : V, Real.sin (θ s j) * Real.sin (θ s j)) -
              (∑ j : V, Real.sin (θ s j)) ^ 2) =
          (Fintype.card V : ℝ) ^ 2 -
            ((∑ j : V, Real.cos (θ s j)) ^ 2 + (∑ j : V, Real.sin (θ s j)) ^ 2) := by
      calc
        _ = (Fintype.card V : ℝ) *
              ((∑ j : V, Real.cos (θ s j) * Real.cos (θ s j)) +
                (∑ j : V, Real.sin (θ s j) * Real.sin (θ s j))) -
            ((∑ j : V, Real.cos (θ s j)) ^ 2 + (∑ j : V, Real.sin (θ s j)) ^ 2) := by ring
        _ = (Fintype.card V : ℝ) ^ 2 -
              ((∑ j : V, Real.cos (θ s j)) ^ 2 + (∑ j : V, Real.sin (θ s j)) ^ 2) := by
              rw [hdot, ← sq]
    rw [hquad] at h1
    have h2 : 1 - orderParameter (θ s) ^ 2 =
        1 - ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ((∑ j : V, Real.cos (θ s j)) ^ 2 + (∑ j : V, Real.sin (θ s j)) ^ 2) := by
      rw [h1]; field_simp [hN0]
    linarith
  have hC : HasDerivAt (fun s ↦ ∑ i : V, Real.cos (θ s i))
      (∑ i : V, -Real.sin (θ t i) * v i) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hi := (Real.hasDerivAt_cos (θ t i)).comp t
        (hasDerivAt_graphKuramotoFlow_coord (⊤ : SimpleGraph V) 0 K θ₀ t i)
      exact hi
  have hS : HasDerivAt (fun s ↦ ∑ i : V, Real.sin (θ s i))
      (∑ i : V, Real.cos (θ t i) * v i) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hi := (Real.hasDerivAt_sin (θ t i)).comp t
        (hasDerivAt_graphKuramotoFlow_coord (⊤ : SimpleGraph V) 0 K θ₀ t i)
      exact hi
  have hCS := ((hC.pow 2).add (hS.pow 2)).const_mul (((Fintype.card V : ℝ) ^ 2)⁻¹)
  have hv_sin : ∀ i : V,
      (∑ j : V, Real.sin (θ t j)) * Real.cos (θ t i) -
        (∑ j : V, Real.cos (θ t j)) * Real.sin (θ t i) =
        ((Fintype.card V : ℝ) / K) * v i := fun i ↦ by
    have hsum_top :
        (∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, Real.sin (θ t i - θ t j)) =
          ∑ j : V, Real.sin (θ t i - θ t j) :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        have hij : i = j := by simpa [SimpleGraph.mem_neighborFinset] using hj
        rw [hij, sub_self, Real.sin_zero]
    have hvi : v i = -(K / Fintype.card V) * ∑ j : V, Real.sin (θ t i - θ t j) := by
      simp [v, graphKuramotoVectorField_apply, hsum_top]
    have hsin_diff :
        (∑ j : V, Real.sin (θ t j)) * Real.cos (θ t i) -
          (∑ j : V, Real.cos (θ t j)) * Real.sin (θ t i) =
          -∑ j : V, Real.sin (θ t i - θ t j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.sin_sub]; ring
    rw [hsin_diff, hvi]; field_simp [hK, hN0]
  have hderiv_eq :
      ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        (2 * (∑ i : V, Real.cos (θ t i)) ^ (2 - 1) * (∑ i : V, -Real.sin (θ t i) * v i) +
          2 * (∑ i : V, Real.sin (θ t i)) ^ (2 - 1) * (∑ i : V, Real.cos (θ t i) * v i)) =
        (2 / (K * Fintype.card V)) * ∑ i : V, (v i) ^ 2 := by
    have hpow : (2 : ℕ) - 1 = 1 := rfl
    rw [hpow, pow_one, pow_one]
    have hrearr :
        2 * (∑ j : V, Real.cos (θ t j)) * (∑ i : V, -Real.sin (θ t i) * v i) +
          2 * (∑ j : V, Real.sin (θ t j)) * (∑ i : V, Real.cos (θ t i) * v i) =
          2 * ∑ i : V,
            ((∑ j : V, Real.sin (θ t j)) * Real.cos (θ t i) -
              (∑ j : V, Real.cos (θ t j)) * Real.sin (θ t i)) * v i := by
      have h1 : 2 * (∑ j : V, Real.cos (θ t j)) * (∑ i : V, -Real.sin (θ t i) * v i) =
          2 * ∑ i : V, (∑ j : V, Real.cos (θ t j)) * (-Real.sin (θ t i) * v i) := by
        rw [mul_assoc, Finset.mul_sum]
      have h2 : 2 * (∑ j : V, Real.sin (θ t j)) * (∑ i : V, Real.cos (θ t i) * v i) =
          2 * ∑ i : V, (∑ j : V, Real.sin (θ t j)) * (Real.cos (θ t i) * v i) := by
        rw [mul_assoc, Finset.mul_sum]
      rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [hrearr]
    simp_rw [hv_sin]
    have hsum_v :
        (∑ i : V, ((Fintype.card V : ℝ) / K) * v i * v i) =
          ((Fintype.card V : ℝ) / K) * ∑ i : V, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_v]
    field_simp [hK, hN0]
  rw [← hderiv_eq]
  exact hCS.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hr_eq))

/-- Nonnegativity of `(d / dt) (orderParameter θ(t) ^ 2)` along identical all-to-all Kuramoto
flows for `K > 0`. -/
theorem deriv_orderParameter_sq_identical_nonneg {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {K : ℝ} (hK : 0 < K)
    (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    0 ≤ deriv (fun s ↦ orderParameter (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K s θ₀) ^ 2) t := by
  rw [(hasDerivAt_orderParameter_sq_identical hK.ne' θ₀ t).deriv]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Strict positivity of `(d / dt) (orderParameter θ(t) ^ 2)` whenever `K > 0` and `θ(t)` is not
an equilibrium of `graphKuramotoVectorField (⊤ : SimpleGraph V) 0 K`. -/
theorem deriv_orderParameter_sq_identical_pos_of_ne_zero {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {K : ℝ} (hK : 0 < K)
    (θ₀ : EuclideanSpace ℝ V) (t : ℝ)
    (hne : graphKuramotoVectorField (⊤ : SimpleGraph V) 0 K
      (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K t θ₀) ≠ 0) :
    0 < deriv (fun s ↦ orderParameter (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K s θ₀) ^ 2) t := by
  rw [(hasDerivAt_orderParameter_sq_identical hK.ne' θ₀ t).deriv]
  have hex : ∃ i : V,
      graphKuramotoVectorField (⊤ : SimpleGraph V) 0 K
        (graphKuramotoFlow (⊤ : SimpleGraph V) 0 K t θ₀) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  exact mul_pos (by positivity)
    (Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩)

/-- **Counterexample to strict monotonicity of the order parameter for heterogeneous frequencies**:
on `Fin 2` with `G = ⊤`, `ω = ![1, -1]`, `K = 100` (which strictly exceeds the uniqueness
threshold `(π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`), and `θ₀ = ![arcsin(1 / 100) / 2, 0]` (inside
`|θ_i| < π / 4`), the time derivative of `orderParameter ^ 2` at `t = 0` is strictly negative. -/
theorem erratum_orderParameter_strictlyIncreasing_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let ω : Fin 2 → ℝ := ![1, -1]
    let K : ℝ := 100
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.arcsin (1 / 100) / 2, 0]
    (∑ i : Fin 2, ω i = 0) ∧
      (Real.pi ^ 2 / 4) *
        ((Fintype.card (Fin 2) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) < K ∧
      (∀ i : Fin 2, |θ₀ i| < Real.pi / 4) ∧
      deriv (fun t ↦ orderParameter (graphKuramotoFlow G ω K t θ₀) ^ 2) 0 < 0 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set ω : Fin 2 → ℝ := ![1, -1]
  set K : ℝ := 100
  set α : ℝ := Real.arcsin (1 / 100) / 2
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α, 0]
  have hsum_ω : ∑ i : Fin 2, ω i = 0 := by rw [Fin.sum_univ_two]; simp [ω]
  have hnorm_ω : ‖WithLp.toLp 2 ω‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 ω‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ω]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq two_pos.le (norm_nonneg _)).mpr hsq.symm).symm
  have hK_gt :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card (Fin 2) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) < K := by
    rw [algebraicConnectivity_top_eq (by decide : 2 ≤ Fintype.card (Fin 2)),
      maxLapEigenvalue_top_eq (by decide : 2 ≤ Fintype.card (Fin 2)),
      hnorm_ω, Fintype.card_fin]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hα_pos : 0 < α := by
    dsimp only [α]; linarith [Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 1 / 100)]
  have hα_lt : α < Real.pi / 4 := by
    dsimp only [α]
    have hle := Real.arcsin_le_pi_div_two (1 / 100)
    have hne : Real.arcsin (1 / 100) ≠ Real.pi / 2 := fun heq ↦ by
      have hsin := congrArg Real.sin heq
      rw [Real.sin_arcsin (by norm_num) (by norm_num), Real.sin_pi_div_two] at hsin
      norm_num at hsin
    linarith [lt_of_le_of_ne hle hne]
  have hθ₀_box : ∀ i : Fin 2, |θ₀ i| < Real.pi / 4 := fun i ↦ by
    fin_cases i <;> simp [θ₀, abs_of_pos hα_pos, hα_lt, Real.pi_pos]
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ graphKuramotoFlow G ω K t θ₀
  let v : Fin 2 → ℝ := graphKuramotoVectorField G ω K (WithLp.ofLp θ₀)
  have hφ0 : φ 0 = θ₀ := congrFun ((graphKuramotoFlow G ω K).map_zero) θ₀
  have hr_fin2 : ∀ t : ℝ,
      orderParameter (φ t) ^ 2 = (1 + Real.cos (φ t 0 - φ t 1)) / 2 := fun t ↦ by
    have h1 := one_sub_orderParameter_sq_eq_lapMatrix (WithLp.ofLp (φ t))
    rw [dotProduct_lapMatrix_top_mulVec_eq, dotProduct_lapMatrix_top_mulVec_eq, Fintype.card_fin]
      at h1
    simp only [dotProduct, Function.comp_apply, Fin.sum_univ_two] at h1
    have hpyth0 := Real.sin_sq_add_cos_sq (φ t 0)
    have hpyth1 := Real.sin_sq_add_cos_sq (φ t 1)
    have hcos_sub := Real.cos_sub (φ t 0) (φ t 1)
    norm_num at h1; linarith
  have hd0 : HasDerivAt (fun t ↦ φ t 0) (v 0) 0 := by
    simpa [φ, v, hφ0] using hasDerivAt_graphKuramotoFlow_coord G ω K θ₀ 0 0
  have hd1 : HasDerivAt (fun t ↦ φ t 1) (v 1) 0 := by
    simpa [φ, v, hφ0] using hasDerivAt_graphKuramotoFlow_coord G ω K θ₀ 0 1
  have hd_cos :
      HasDerivAt (fun t ↦ (1 + Real.cos (φ t 0 - φ t 1)) / 2)
        (-Real.sin (φ 0 0 - φ 0 1) * (v 0 - v 1) / 2) 0 := by
    convert (((Real.hasDerivAt_cos (φ 0 0 - φ 0 1)).comp 0 (hd0.sub hd1)).const_add 1).div_const 2
      using 1
    ext t; simp [Function.comp_apply]
  have hd_r := hd_cos.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hr_fin2))
  have hφ0_diff : φ 0 0 - φ 0 1 = α := by simp [hφ0, θ₀]
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_α_lt : Real.sin α < 1 / 100 := by
    have hsin2 : Real.sin (2 * α) = 1 / 100 := by
      rw [show 2 * α = Real.arcsin (1 / 100) by dsimp only [α]; ring]
      exact Real.sin_arcsin (by norm_num) (by norm_num)
    rw [← hsin2]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hv_diff : 1 < v 0 - v 1 := by
    have hv0 : v 0 = 1 - 50 * Real.sin α := by
      simp only [v, graphKuramotoVectorField_apply, G, ω, K, θ₀, Fintype.card_fin,
        SimpleGraph.neighborFinset_top, show ({0}ᶜ : Finset (Fin 2)) = {1} by decide,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hv1 : v 1 = -1 + 50 * Real.sin α := by
      simp only [v, graphKuramotoVectorField_apply, G, ω, K, θ₀, Fintype.card_fin,
        SimpleGraph.neighborFinset_top, show ({1}ᶜ : Finset (Fin 2)) = {0} by decide,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, Real.sin_neg]
      norm_num
    linarith
  refine ⟨hsum_ω, hK_gt, hθ₀_box, ?_⟩
  change deriv (fun t ↦ orderParameter (φ t) ^ 2) 0 < 0
  rw [hd_r.deriv, hφ0_diff]
  nlinarith

end UniquenessAndOrderParameter

end Papers.arxiv_2411_17925
