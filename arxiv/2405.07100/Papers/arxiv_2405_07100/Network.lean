module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v2), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# Network Geometry, Composite Objective, and Spectral Contraction

Euclidean node/network spaces, consensus projections bridged to `Matrix.kronIdMap` and
`Matrix.completeConsensus`, smoothness via `TauCeti.HasLipschitzGrad`, the composite constrained
objective `(P)` / `(P_c)`, regularized indicator subdifferentials via `TauCeti.erealCompositeObj`,
`VariationalAnalysis.charIndicator`, and `TauCeti.subdifferential`, and the communication network
assumption `A7` with proof of spectral contraction `rhoW W < 1` for *Analysis of Decentralized
Stochastic Successive Convex Approximation for composite non-convex problems*
(`arXiv:2405.07100v2`).

## Main declarations

* `StateSpace`, `NetworkSpace`, `networkAvg`, `consensusLift`: agent and stacked network Hilbert
  spaces and consensus averaging operators.
* `globalSmooth`, `globalObjective`, `feasibleSet`, `regIndicator`,
  `neg_grad_mem_subdifferential_regIndicator_of_isMinOn`: smoothness (`TauCeti.HasLipschitzGrad`),
  composite objective, and variational optimality in `TauCeti.subdifferential`.
* `IsCommunicationNetwork`, `lamWMax`, `rhoW`, `rhoW_lt_one`: network assumption `A7` and
  contraction factor `ρ_W < 1`.

## Formalization Notes

See `README.md#formalization-notes`. Under `IsCommunicationNetwork`,
`‖kronIdMap (W - Matrix.completeConsensus (Fin n)) x‖ ≤ rhoW W * ‖x‖` holds with the
spectral-radius norm `rhoW W < 1` rather than the algebraic largest eigenvalue `lamWMax W`, and in
`(P_c)` the feasible set `{x | g x ≤ 0}` differs from `{x | g x < 0}` printed inline.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_07100

/-! ### 1. State Space, Network Space, Consensus Projections, and Kronecker Identities -/

section NetworkGeometry

/-- Local Euclidean decision space `ℝ^d`. -/
abbrev StateSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Stacked network space `(ℝ^d)^n` equipped with the `ℓ²` Hilbert structure. -/
abbrev NetworkSpace (n d : ℕ) := PiLp 2 (fun _ : Fin n ↦ StateSpace d)

/-- Network average `(1 / n) ∑_{i=1}^n x_i` of a stacked network vector. -/
def networkAvg {n d : ℕ} (x : NetworkSpace n d) : StateSpace d :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

theorem networkAvg_def {n d : ℕ} (x : NetworkSpace n d) :
    networkAvg x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := rfl

/-- Consensus lift `1_n ⊗ v`, replicating `v ∈ ℝ^d` across all `n` nodes. -/
def consensusLift {n d : ℕ} (v : StateSpace d) : NetworkSpace n d :=
  WithLp.toLp 2 (fun _ ↦ v)

@[simp, grind =] theorem consensusLift_apply {n d : ℕ} (v : StateSpace d) (i : Fin n) :
    consensusLift (n := n) v i = v := rfl

theorem consensusProjMatrix_eq_one_sub_completeConsensus (n : ℕ) :
    Matrix.consensusProjMatrix (Fin n) = 1 - Matrix.completeConsensus (Fin n) := by
  rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]

theorem completeConsensus_mem_doublyStochastic (n : ℕ) :
    Matrix.completeConsensus (Fin n) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := congrFun (Matrix.completeConsensus_mulVec_one (ι := Fin n)) i
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using h
  · have h := congrFun (Matrix.one_vecMul_completeConsensus (ι := Fin n)) j
    simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul] using h

theorem mul_completeConsensus_of_mem_doublyStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    W * Matrix.completeConsensus (Fin n) = Matrix.completeConsensus (Fin n) := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.completeConsensus_apply, Finset.sum_mul] using
    congrArg (· * (n : ℝ)⁻¹) (sum_row_of_mem_doublyStochastic hW i)

theorem completeConsensus_mul_of_mem_doublyStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    Matrix.completeConsensus (Fin n) * W = Matrix.completeConsensus (Fin n) := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.mul_sum] using
    congrArg ((n : ℝ)⁻¹ * ·) (sum_col_of_mem_doublyStochastic hW j)

theorem kronIdMap_completeConsensus {n d : ℕ} (x : NetworkSpace n d) :
    Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) x = consensusLift (networkAvg x) := by
  ext i
  simp [Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, networkAvg_def, Finset.smul_sum]

theorem kronIdMap_consensusProjMatrix {n d : ℕ} (x : NetworkSpace n d) :
    Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) x =
      x - consensusLift (networkAvg x) := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, Matrix.kronIdMap_sub,
    Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply, kronIdMap_completeConsensus]

@[simp] theorem networkAvg_consensusLift {n d : ℕ} [NeZero n] (v : StateSpace d) :
    networkAvg (consensusLift (n := n) v) = v := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [networkAvg_def, Finset.sum_congr rfl fun i _ ↦ consensusLift_apply v i, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

@[simp] theorem networkAvg_add {n d : ℕ} (x y : NetworkSpace n d) :
    networkAvg (x + y) = networkAvg x + networkAvg y := by
  simp [networkAvg_def, Finset.sum_add_distrib, smul_add]

@[simp] theorem networkAvg_sub {n d : ℕ} (x y : NetworkSpace n d) :
    networkAvg (x - y) = networkAvg x - networkAvg y := by
  simp [networkAvg_def, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem networkAvg_smul {n d : ℕ} (c : ℝ) (x : NetworkSpace n d) :
    networkAvg (c • x) = c • networkAvg x := by
  simp [networkAvg_def, ← Finset.smul_sum, smul_comm c]

@[simp] theorem consensusLift_add {n d : ℕ} (u v : StateSpace d) :
    consensusLift (n := n) (u + v) = consensusLift u + consensusLift v := by ext i; simp

@[simp] theorem consensusLift_sub {n d : ℕ} (u v : StateSpace d) :
    consensusLift (n := n) (u - v) = consensusLift u - consensusLift v := by ext i; simp

@[simp] theorem consensusLift_smul {n d : ℕ} (c : ℝ) (v : StateSpace d) :
    consensusLift (n := n) (c • v) = c • consensusLift v := by ext i; simp

@[simp] theorem consensusLift_zero {n d : ℕ} : consensusLift (n := n) (0 : StateSpace d) = 0 := by
  ext i; simp

theorem norm_sq_consensusLift {n d : ℕ} (v : StateSpace d) :
    ‖consensusLift (n := n) v‖ ^ 2 = (n : ℝ) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Finset.sum_const, nsmul_eq_mul]

theorem norm_consensusLift {n d : ℕ} (v : StateSpace d) :
    ‖consensusLift (n := n) v‖ = Real.sqrt n * ‖v‖ := by
  have hsq : ‖consensusLift (n := n) v‖ ^ 2 = (Real.sqrt n * ‖v‖) ^ 2 := by
    rw [norm_sq_consensusLift, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Jensen / Cauchy–Schwarz bound `‖\bar{x}‖^2 ≤ (1/n) ‖x‖^2`. -/
theorem norm_sq_networkAvg_le {n d : ℕ} [NeZero n] (x : NetworkSpace n d) :
    ‖networkAvg x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖x‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnorm : ‖∑ i : Fin n, x i‖ ≤ ∑ i : Fin n, (1 : ℝ) * ‖x i‖ := by
    simpa using norm_sum_le Finset.univ (fun i : Fin n ↦ x i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  have hsum : ‖∑ i : Fin n, x i‖ ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa [PiLp.norm_sq_eq_of_L2] using hcs)
  calc ‖networkAvg x‖ ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
          rw [networkAvg_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ‖x‖ ^ 2) := by gcongr
    _ = (n : ℝ)⁻¹ * ‖x‖ ^ 2 := by field_simp [hn.ne']

theorem inner_consensusLift_sub_avg {n d : ℕ} [NeZero n] (v : StateSpace d)
    (x : NetworkSpace n d) : ⟪consensusLift v, x - consensusLift (networkAvg x)⟫_ℝ = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin n, ⟪consensusLift (n := n) v i,
      (x - consensusLift (n := n) (networkAvg x)) i⟫_ℝ = ⟪v, x i⟫_ℝ - ⟪v, networkAvg x⟫_ℝ :=
    fun i ↦ by rw [consensusLift_apply, PiLp.sub_apply, consensusLift_apply, inner_sub_right]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← inner_sum, networkAvg_def,
    inner_smul_right]
  have hmul : (n : ℝ)⁻¹ * (⟪v, ∑ i : Fin n, x i⟫_ℝ * n) = ⟪v, ∑ i : Fin n, x i⟫_ℝ := by
    field_simp [hn]
  linarith

theorem norm_sq_eq_consensus_add_disagreement {n d : ℕ} [NeZero n] (x : NetworkSpace n d) :
    ‖x‖ ^ 2 = (n : ℝ) * ‖networkAvg x‖ ^ 2 + ‖x - consensusLift (networkAvg x)‖ ^ 2 := by
  have hsplit : x = consensusLift (networkAvg x) + (x - consensusLift (networkAvg x)) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_consensusLift_sub_avg, mul_zero, add_zero, norm_sq_consensusLift]

theorem kronIdMap_consensusLift_of_doublyStochastic {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (v : StateSpace d) :
    Matrix.kronIdMap W (consensusLift v) = consensusLift v := by
  ext i; simp [Matrix.kronIdMap_apply, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i]

theorem networkAvg_kronIdMap_of_doublyStochastic {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : NetworkSpace n d) :
    networkAvg (Matrix.kronIdMap W x) = networkAvg x := by
  simp only [networkAvg_def, Matrix.kronIdMap_apply]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j]

theorem kronIdMap_sub_consensusLift_eq {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : NetworkSpace n d) :
    Matrix.kronIdMap W x - consensusLift (networkAvg (Matrix.kronIdMap W x)) =
      Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) x := by
  rw [networkAvg_kronIdMap_of_doublyStochastic hW, ← kronIdMap_completeConsensus,
    Matrix.kronIdMap_sub, LinearMap.sub_apply]

end NetworkGeometry

/-! ### 2. Smoothness, Composite Objective, Regularized Indicator, and Optimality -/

section ObjectiveAndSmoothness

/-- Global smooth objective `u(x) = (1 / n) ∑_{i=1}^n u_i(x)`. -/
def globalSmooth {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (x : StateSpace d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, u i x

theorem globalSmooth_def {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (x : StateSpace d) :
    globalSmooth u x = (n : ℝ)⁻¹ * ∑ i : Fin n, u i x := rfl

/-- Global smooth gradient `∇u(x) = (1 / n) ∑_{i=1}^n ∇u_i(x)`. -/
def globalSmoothGrad {n d : ℕ} (gradU : Fin n → StateSpace d → StateSpace d)
    (x : StateSpace d) : StateSpace d :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradU i x

/-- Composite objective `U(x) = u(x) + h(x)`. -/
def globalObjective {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (h : StateSpace d → ℝ)
    (x : StateSpace d) : ℝ :=
  globalSmooth u x + h x

theorem globalObjective_def {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (h : StateSpace d → ℝ)
    (x : StateSpace d) : globalObjective u h x = globalSmooth u x + h x := rfl

/-- Closed feasible set `{x ∈ ℝ^d | g(x) ≤ 0}` from `(P)`. -/
def feasibleSet {d : ℕ} (g : StateSpace d → ℝ) : Set (StateSpace d) := {x | g x ≤ 0}

@[simp] theorem mem_feasibleSet_iff {d : ℕ} (g : StateSpace d → ℝ) (x : StateSpace d) :
    x ∈ feasibleSet g ↔ g x ≤ 0 := Iff.rfl

/-- Strict feasible set `{x ∈ ℝ^d | g(x) < 0}` printed inline in `(P_c)`. -/
def strictFeasibleSet {d : ℕ} (g : StateSpace d → ℝ) : Set (StateSpace d) := {x | g x < 0}

/-- Constrained optimal value `U^⋆ = inf_{x ∈ feasibleSet g} U(x)`. -/
def optimalValue {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (h g : StateSpace d → ℝ) : ℝ :=
  sInf (globalObjective u h '' feasibleSet g)

/-- Constrained optimal value `inf_{x ∈ X} U(x)` over a general feasible set `X`. -/
def optimalValueOn {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (h : StateSpace d → ℝ)
    (X : Set (StateSpace d)) : ℝ :=
  sInf (globalObjective u h '' X)

/-- Unconstrained infimum `inf_{x ∈ ℝ^d} U(x)`. -/
def unconstrainedInf {n d : ℕ} (u : Fin n → StateSpace d → ℝ) (h : StateSpace d → ℝ) : ℝ :=
  sInf (Set.range (globalObjective u h))

/-- Assumption `A1`: `U(x)` is bounded below on `ℝ^d`. -/
def IsObjectiveBoundedBelow {n d : ℕ} (u : Fin n → StateSpace d → ℝ)
    (h : StateSpace d → ℝ) : Prop :=
  BddBelow (Set.range (globalObjective u h))

theorem unconstrainedInf_le_optimalValueOn {n d : ℕ} {u : Fin n → StateSpace d → ℝ}
    {h : StateSpace d → ℝ} {X : Set (StateSpace d)} (hA1 : IsObjectiveBoundedBelow u h)
    (hX : X.Nonempty) : unconstrainedInf u h ≤ optimalValueOn u h X := by
  obtain ⟨x, hx⟩ := hX
  exact csInf_le_csInf hA1 ⟨globalObjective u h x, x, hx, rfl⟩ (Set.image_subset_range _ X)

theorem optimalValueOn_le {n d : ℕ} {u : Fin n → StateSpace d → ℝ}
    {h : StateSpace d → ℝ} {X : Set (StateSpace d)} (hA1 : IsObjectiveBoundedBelow u h)
    {x : StateSpace d} (hx : x ∈ X) : optimalValueOn u h X ≤ globalObjective u h x :=
  csInf_le (hA1.mono (Set.image_subset_range _ X)) ⟨x, hx, rfl⟩

theorem continuous_of_convexOn_univ {d : ℕ} {φ : StateSpace d → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : Continuous φ :=
  continuousOn_univ.mp (hφ.continuousOn isOpen_univ)

theorem convex_feasibleSet {d : ℕ} {g : StateSpace d → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ (feasibleSet g) := by simpa [feasibleSet] using hg.convex_le 0

theorem isClosed_feasibleSet_of_convexOn {d : ℕ} {g : StateSpace d → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : IsClosed (feasibleSet g) :=
  isClosed_le (continuous_of_convexOn_univ hg) continuous_const

theorem hasFDerivAt_globalSmooth {n d : ℕ} {u : Fin n → StateSpace d → ℝ}
    {gradU : Fin n → StateSpace d → StateSpace d}
    (hu : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) (x : StateSpace d) :
    HasFDerivAt (globalSmooth u) (innerSL ℝ (globalSmoothGrad gradU x)) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ Finset.univ, u i z)
      (∑ i ∈ Finset.univ, innerSL ℝ (gradU i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hu i x
  refine (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v; simp [globalSmoothGrad]

theorem hasLipschitzGrad_globalSmooth {n d : ℕ} [NeZero n] {L : ℝ}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    (hu : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i)) :
    TauCeti.HasLipschitzGrad L (globalSmooth u) (globalSmoothGrad gradU) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨(hu 0).nonneg, hasFDerivAt_globalSmooth (fun i x ↦ (hu i).hasFDerivAt x), fun x y ↦ ?_⟩
  rw [globalSmoothGrad, globalSmoothGrad, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradU i x - gradU i y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradU i x - gradU i y‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (L * ‖x - y‖) := by gcongr with i; exact (hu i).lipschitz x y
    _ = L * ‖x - y‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn.ne']

/-- Extended-real regularized indicator `h + 1_X` using `TauCeti.erealCompositeObj` and
`VariationalAnalysis.charIndicator`. -/
abbrev regIndicator {d : ℕ} (h : StateSpace d → ℝ) (X : Set (StateSpace d))
    (x : StateSpace d) : EReal :=
  TauCeti.erealCompositeObj h (VariationalAnalysis.charIndicator X) x

theorem regIndicator_eq_ite {d : ℕ} (h : StateSpace d → ℝ) (X : Set (StateSpace d))
    (x : StateSpace d) :
    regIndicator h X x = by classical exact if x ∈ X then (h x : EReal) else ⊤ := by
  classical by_cases hx : x ∈ X <;> simp [regIndicator, TauCeti.erealCompositeObj_def, hx]

theorem mem_subdifferential_regIndicator_iff {d : ℕ} {h : StateSpace d → ℝ}
    {X : Set (StateSpace d)} {xHat w : StateSpace d} (hx : xHat ∈ X) :
    w ∈ TauCeti.subdifferential (innerₗ (StateSpace d)) (regIndicator h X) xHat ↔
      ∀ x ∈ X, h xHat + ⟪w, x - xHat⟫_ℝ ≤ h x := by
  classical
  have hfun : regIndicator h X = fun x ↦ if x ∈ X then (h x : EReal) else ⊤ :=
    funext fun x ↦ regIndicator_eq_ite h X x
  rw [hfun, TauCeti.mem_subdifferential_ite_iff (innerₗ (StateSpace d)) hx]
  refine forall₂_congr fun x _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- First-order variational optimality: if `xHat ∈ X` minimizes `ψ + h` on convex `X`,
`h` is convex on `X`, and `ψ` has gradient `g` at `xHat`, then `-g ∈ ∂(h + 1_X)(xHat)`. -/
theorem neg_grad_mem_subdifferential_regIndicator_of_isMinOn {d : ℕ}
    {X : Set (StateSpace d)} {h ψ : StateSpace d → ℝ} {xHat g : StateSpace d}
    (hXc : Convex ℝ X) (hh : ConvexOn ℝ X h) (hx : xHat ∈ X)
    (hψ : HasFDerivAt ψ (innerSL ℝ g) xHat)
    (hmin : IsMinOn (fun x ↦ ψ x + h x) X xHat) :
    -g ∈ TauCeti.subdifferential (innerₗ (StateSpace d)) (regIndicator h X) xHat := by
  rw [mem_subdifferential_regIndicator_iff hx]
  intro x hx'
  have hline : HasDerivAt (fun t : ℝ ↦ ψ (xHat + t • (x - xHat))) ⟪g, x - xHat⟫_ℝ 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ xHat + t • (x - xHat)) (x - xHat) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xHat)).const_add xHat
    have hψ' : HasFDerivAt ψ (innerSL ℝ g) (xHat + (0 : ℝ) • (x - xHat)) := by simpa using hψ
    simpa [Function.comp_def] using hψ'.comp_hasDerivAt 0 hp
  have hslope : Tendsto (slope (fun t : ℝ ↦ ψ (xHat + t • (x - xHat))) 0) (𝓝[>] 0)
      (𝓝 ⟪g, x - xHat⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hline).mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, h xHat - h x ≤
      slope (fun s : ℝ ↦ ψ (xHat + s • (x - xHat))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hxt : xHat + t • (x - xHat) = (1 - t) • xHat + t • x := by module
    have hmem : xHat + t • (x - xHat) ∈ X := by
      rw [hxt]; exact hXc hx hx' (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hm : ψ xHat + h xHat ≤ ψ (xHat + t • (x - xHat)) + h (xHat + t • (x - xHat)) :=
      hmin hmem
    have hconv := hh.2 hx hx' (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hxt] at hconv
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, smul_eq_mul] at hconv ⊢
    rw [le_div_iff₀ ht.1]; nlinarith
  have hle : h xHat - h x ≤ ⟪g, x - xHat⟫_ℝ := ge_of_tendsto hslope hev
  rw [inner_neg_left]; linarith

end ObjectiveAndSmoothness

/-! ### 3. Network Assumption `A7` and Spectral Contraction -/

section CommunicationNetwork

/-- Assumption `A7`: connected undirected graph `G` with symmetric doubly stochastic matrix `W`
satisfying `W_{ii} > 0` and `W_{ij} > 0 ↔ (i, j) ∈ E` for `i ≠ j`. -/
def IsCommunicationNetwork {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.Connected ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ W.IsSymm ∧
    (∀ i : Fin n, 0 < W i i) ∧ (∀ i j : Fin n, i ≠ j → (0 < W i j ↔ G.Adj i j))

namespace IsCommunicationNetwork

variable {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}

theorem connected (h : IsCommunicationNetwork G W) : G.Connected := h.1
theorem doublyStochastic (h : IsCommunicationNetwork G W) : W ∈ doublyStochastic ℝ (Fin n) := h.2.1
theorem isSymm (h : IsCommunicationNetwork G W) : W.IsSymm := h.2.2.1
theorem diag_pos (h : IsCommunicationNetwork G W) (i : Fin n) : 0 < W i i := h.2.2.2.1 i
theorem adj_iff_pos (h : IsCommunicationNetwork G W) {i j : Fin n} (hij : i ≠ j) :
    0 < W i j ↔ G.Adj i j := h.2.2.2.2 i j hij
theorem nonneg (h : IsCommunicationNetwork G W) {i j : Fin n} : 0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic h.doublyStochastic
theorem sum_row (h : IsCommunicationNetwork G W) (i : Fin n) : ∑ j, W i j = 1 :=
  sum_row_of_mem_doublyStochastic h.doublyStochastic i

end IsCommunicationNetwork

theorem isHermitian_sub_completeConsensus {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) : (W - Matrix.completeConsensus (Fin n)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hSymm.sub (Matrix.isSymm_completeConsensus (Fin n))

/-- Algebraic largest eigenvalue `λ_max(W - (1/n) 1_n 1_nᵀ)` printed in the source paper. -/
def lamWMax {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (hSymm : W.IsSymm) : ℝ :=
  Matrix.largestEigenvalue (isHermitian_sub_completeConsensus hSymm)

/-- Sharp spectral contraction factor `‖(W - (1/n) 1_n 1_nᵀ) ⊗ I_ℝ‖_2`. -/
def rhoW {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.kronIdCLM (E := ℝ) (W - Matrix.completeConsensus (Fin n))‖

theorem rhoW_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ rhoW W := norm_nonneg _

private theorem posSemidef_sq_sub_mul_self_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {b : ℝ} (hb : ∀ i, (hM.eigenvalues i) ^ 2 ≤ b ^ 2) :
    (b ^ 2 • 1 - Mᵀ * M).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hMM : Mᵀ * M = U * Matrix.diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
    rw [hM.isSymm]; conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hM.eigenvalues * star U) *
            (U * Matrix.diagonal hM.eigenvalues * star U)
        = U * Matrix.diagonal hM.eigenvalues * (star U * U) *
            Matrix.diagonal hM.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
          rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hdiag : b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun _ ↦ b ^ 2) * star U := by
    calc b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
        = U * (b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * star U := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
      _ = U * Matrix.diagonal (fun _ ↦ b ^ 2) * star U := by
          simp [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Pi.smul_def]
  rw [hMM, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hD := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hb i)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.star_eq_conjTranspose] using
    hD.mul_mul_conjTranspose_same U

private theorem abs_eigenvalue_le_rhoW {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (i : Fin n) :
    |(isHermitian_sub_completeConsensus hSymm).eigenvalues i| ≤ rhoW W := by
  let hM := isHermitian_sub_completeConsensus hSymm
  let v : PiLp 2 (fun _ : Fin n ↦ ℝ) := hM.eigenvectorBasis i
  have hkv : Matrix.kronIdCLM (E := ℝ) (W - Matrix.completeConsensus (Fin n)) v =
      hM.eigenvalues i • v := by
    ext j
    simpa [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct, v,
      mul_comm] using congrFun (hM.mulVec_eigenvectorBasis i) j
  have hle := (Matrix.kronIdCLM (E := ℝ) (W - Matrix.completeConsensus (Fin n))).le_opNorm v
  rw [hkv, norm_smul, Real.norm_eq_abs, hM.eigenvectorBasis.orthonormal.1 i, mul_one] at hle
  simpa [rhoW] using hle

theorem norm_kronIdMap_sub_completeConsensus_le_all {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (x : NetworkSpace n d) :
    ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) x‖ ≤ rhoW W * ‖x‖ := by
  refine Matrix.norm_kronIdMap_le_of_mul_transpose (rhoW_nonneg W)
    (posSemidef_sq_sub_mul_self_of_isHermitian (isHermitian_sub_completeConsensus hSymm) fun i ↦
      sq_le_sq.mpr (by simpa [abs_of_nonneg (rhoW_nonneg W)] using abs_eigenvalue_le_rhoW hSymm i))
    x

/-- Contraction on the disagreement subspace. -/
theorem norm_kronIdMap_sub_completeConsensus_le {n d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (hSymm : W.IsSymm)
    (x : NetworkSpace n d) :
    ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) x‖ ≤
      rhoW W * ‖x - consensusLift (networkAvg x)‖ := by
  have hid : (W - Matrix.completeConsensus (Fin n)) * Matrix.consensusProjMatrix (Fin n) =
      W - Matrix.completeConsensus (Fin n) := by
    rw [consensusProjMatrix_eq_one_sub_completeConsensus, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, mul_completeConsensus_of_mem_doublyStochastic hW,
      Matrix.completeConsensus_mul_self, sub_self, sub_zero]
  have hmap : Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) x =
      Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n))
        (x - consensusLift (networkAvg x)) := by
    rw [← kronIdMap_consensusProjMatrix, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hid]
  rw [hmap]; exact norm_kronIdMap_sub_completeConsensus_le_all hSymm _

/-- Contraction of `(W ⊗ I_d)` toward `consensusLift (networkAvg x)`. -/
theorem norm_kronIdMap_sub_consensusLift_le {n d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (hSymm : W.IsSymm)
    (x : NetworkSpace n d) :
    ‖Matrix.kronIdMap W x - consensusLift (networkAvg x)‖ ≤
      rhoW W * ‖x - consensusLift (networkAvg x)‖ := by
  conv_lhs =>
    rw [← kronIdMap_completeConsensus, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub]
  exact norm_kronIdMap_sub_completeConsensus_le hW hSymm x

theorem rhoW_eq_sup'_abs_eigenvalues {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) :
    rhoW W = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ |(isHermitian_sub_completeConsensus hSymm).eigenvalues i|) := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n ↦ |(isHermitian_sub_completeConsensus hSymm).eigenvalues i|)
  have hS : 0 ≤ S := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : Fin n ↦ |(isHermitian_sub_completeConsensus hSymm).eigenvalues i|)
      (Finset.mem_univ (0 : Fin n)))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ abs_eigenvalue_le_rhoW hSymm i)
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun x ↦ by
    rw [Matrix.kronIdCLM_apply]
    refine Matrix.norm_kronIdMap_le_of_mul_transpose hS
      (posSemidef_sq_sub_mul_self_of_isHermitian (isHermitian_sub_completeConsensus hSymm)
        fun i ↦ sq_le_sq.mpr ?_) x
    rw [abs_of_nonneg hS]
    exact Finset.le_sup'
      (fun j : Fin n ↦ |(isHermitian_sub_completeConsensus hSymm).eigenvalues j|)
      (Finset.mem_univ i)

theorem rhoW_eq_lamWMax_of_posSemidef {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hPSD : (W - Matrix.completeConsensus (Fin n)).PosSemidef) :
    rhoW W = lamWMax W hSymm := by
  let hM := isHermitian_sub_completeConsensus hSymm
  rw [rhoW_eq_sup'_abs_eigenvalues hSymm, lamWMax, Matrix.largestEigenvalue_def]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [abs_of_nonneg (hPSD.eigenvalues_nonneg i), Matrix.IsHermitian.eigenvalues]
    exact hM.eigenvalues₀_antitone (Fin.zero_le _)
  · let i₀ : Fin n := e ⟨0, Fintype.card_pos⟩
    have hi₀ : hM.eigenvalues i₀ = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp [i₀, e, Matrix.IsHermitian.eigenvalues]
    rw [← hi₀, ← abs_of_nonneg (hPSD.eigenvalues_nonneg i₀)]
    exact Finset.le_sup' (fun j : Fin n ↦ |hM.eigenvalues j|) (Finset.mem_univ i₀)

private lemma mulVec_eq_smul_abs_lt_one {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hNet : IsCommunicationNetwork G W)
    {μ : ℝ} {v : Fin n → ℝ} (hv0 : v ≠ 0) (hvsum : ∑ i, v i = 0)
    (hmul : W *ᵥ v = μ • v) : |μ| < 1 := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hk₀_pos : 0 < |v k₀| := by
    by_contra hle; push Not at hle; apply hv0; ext i
    exact abs_nonpos_iff.mp ((hk₀ i (Finset.mem_univ i)).trans hle)
  let sgn : ℝ := if 0 ≤ v k₀ then 1 else -1
  let u : Fin n → ℝ := sgn • v
  have hu_k₀ : u k₀ = |v k₀| := by
    dsimp [u, sgn]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge]
  have hu_pos : 0 < u k₀ := hu_k₀ ▸ hk₀_pos
  have hu_abs : ∀ i, |u i| ≤ u k₀ := fun i ↦ by
    have h1 : |u i| = |v i| := by dsimp [u, sgn]; split_ifs <;> simp [abs_neg]
    rw [h1, hu_k₀]; exact hk₀ i (Finset.mem_univ i)
  have hu_max : ∀ i, u i ≤ u k₀ := fun i ↦ (le_abs_self (u i)).trans (hu_abs i)
  have hu_min : ∀ i, -u k₀ ≤ u i := fun i ↦ (abs_le.mp (hu_abs i)).1
  have hu_sum : ∑ i, u i = 0 := by simp [u, ← Finset.mul_sum, hvsum]
  have humul : W *ᵥ u = μ • u := by simp [u, Matrix.mulVec_smul, hmul, smul_comm sgn μ]
  rw [abs_lt]; refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have h1 : μ * u k₀ ≤ -u k₀ := by nlinarith [hu_pos]
    have h2 : (W *ᵥ u) k₀ = W k₀ k₀ * u k₀ + ∑ j ∈ Finset.univ.erase k₀, W k₀ j * u j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hsum_er : ∑ j ∈ Finset.univ.erase k₀, W k₀ j = 1 - W k₀ k₀ := by
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ W k₀ j) (Finset.mem_univ k₀),
        hNet.sum_row k₀]
    have hrest : (1 - W k₀ k₀) * (-u k₀) ≤ ∑ j ∈ Finset.univ.erase k₀, W k₀ j * u j := by
      calc (1 - W k₀ k₀) * (-u k₀) = ∑ j ∈ Finset.univ.erase k₀, W k₀ j * (-u k₀) := by
              rw [← Finset.sum_mul, hsum_er]
        _ ≤ ∑ j ∈ Finset.univ.erase k₀, W k₀ j * u j := by
              gcongr with j _
              · exact hNet.nonneg
              · exact hu_min j
    have hdiag : 0 < 2 * W k₀ k₀ * u k₀ := by positivity [hNet.diag_pos k₀]
    have hμeq : (W *ᵥ u) k₀ = μ * u k₀ := by simpa using congrFun humul k₀
    linarith
  · by_contra hle; push Not at hle
    have hstep : ∀ i j : Fin n, u i = u k₀ → G.Adj i j → u j = u k₀ := fun i j hi hij ↦ by
      have hWij : 0 < W i j := (hNet.adj_iff_pos hij.ne).mpr hij
      have h1 : u k₀ ≤ (W *ᵥ u) i := by
        rw [congrFun humul i, Pi.smul_apply, smul_eq_mul, hi]; nlinarith [hu_pos]
      have hsum0 : ∑ r : Fin n, W i r * (u k₀ - u r) ≤ 0 := by
        have hs : ∑ r : Fin n, W i r * (u k₀ - u r) = (∑ r, W i r) * u k₀ - (W *ᵥ u) i := by
          simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Matrix.mulVec, dotProduct]
        rw [hs, hNet.sum_row i, one_mul]; linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
        mul_nonneg hNet.nonneg (sub_nonneg.mpr (hu_max r)))).mp
        (le_antisymm hsum0 (Finset.sum_nonneg fun r _ ↦
          mul_nonneg hNet.nonneg (sub_nonneg.mpr (hu_max r)))) j (Finset.mem_univ j)
      rcases mul_eq_zero.mp h0 with hW0 | hu0 <;> linarith
    have hprop : ∀ l : Fin n, u l = u k₀ := fun l ↦ by
      obtain ⟨w⟩ := hNet.connected k₀ l
      have hwalk : ∀ {a b : Fin n}, G.Walk a b → u a = u k₀ → u b = u k₀ := by
        intro a b w' ha; induction w' with
        | nil => exact ha | cons hab _ ih => exact ih (hstep _ _ ha hab)
      exact hwalk w rfl
    have hsum_pos : 0 < ∑ l : Fin n, u l := by
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hsum_eq : ∑ l : Fin n, u l = (n : ℝ) * u k₀ := by
        rw [Finset.sum_congr rfl fun l _ ↦ hprop l, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      rw [hsum_eq]; positivity
    linarith [hu_sum, hsum_pos]

/-- Under `A7` (`IsCommunicationNetwork`), `rhoW W < 1`. -/
theorem rhoW_lt_one {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hNet : IsCommunicationNetwork G W) : rhoW W < 1 := by
  let hM := isHermitian_sub_completeConsensus hNet.isSymm
  rw [rhoW_eq_sup'_abs_eigenvalues hNet.isSymm, Finset.sup'_lt_iff]
  intro i _
  set μ := hM.eigenvalues i
  let v : Fin n → ℝ := ⇑(hM.eigenvectorBasis i)
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have hn1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hn0 : ‖hM.eigenvectorBasis i‖ = 0 := by
      rw [PiLp.norm_eq_of_L2]; simp [show ∀ j, hM.eigenvectorBasis i j = 0 from congrFun h0]
    linarith
  have hmul : (W - Matrix.completeConsensus (Fin n)) *ᵥ v = μ • v := hM.mulVec_eigenvectorBasis i
  have hsum0 : μ * ∑ j : Fin n, v j = 0 := by
    have h1 : ∑ j : Fin n, ((W - Matrix.completeConsensus (Fin n)) *ᵥ v) j =
        μ * ∑ j : Fin n, v j := by
      simp [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have h2 : ∑ j : Fin n, ((W - Matrix.completeConsensus (Fin n)) *ᵥ v) j = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcolW := sum_col_of_mem_doublyStochastic hNet.doublyStochastic r
      simp [← Finset.sum_mul, Finset.sum_sub_distrib, hcolW]
    linarith
  rcases eq_or_ne μ 0 with hμ0 | hμ0
  · rw [hμ0]; norm_num
  · have hvsum : ∑ j : Fin n, v j = 0 := (mul_eq_zero.mp hsum0).resolve_left hμ0
    have hJv : Matrix.completeConsensus (Fin n) *ᵥ v = 0 := by
      ext j; simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hvsum]
    exact mulVec_eq_smul_abs_lt_one hNet hv0 hvsum
      (by rwa [Matrix.sub_mulVec, hJv, sub_zero] at hmul)

end CommunicationNetwork

end Papers.arxiv_2405_07100
