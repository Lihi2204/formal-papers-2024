/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Analysis.ODE.UnitBallSignum
public import PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for Predefined-Time Distributed Zero-Gradient-Sum Optimization

Core mathematical operators, graph and cost assumptions, optimization objectives, and
continuous-time distributed dynamics for Zhang, Guo, and Zhou (`arXiv:2412.16163v1`).

## Main declarations

* `Papers.arxiv_2412_16163.sigVec`, `sgnNorm`, `sigNorm`: coordinatewise signed power
  `\mathrm{sig}^\alpha`, norm-normalized signum `\mathrm{SGN}`, and `\mathrm{SIG}^\alpha` on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2412_16163.IsUndirectedConnectedWeight`, `undirectedEdgeCount`, `minPosWeight`:
  undirected connected weighted communication graph assumptions (Assumption 1) and graph
  edge-count / minimum positive weight parameters.
* `Papers.arxiv_2412_16163.IsStronglyConvexSmoothCost`, `IsIdenticalHessianTimeVaryingCost`:
  cost-function regularity assumptions (Assumptions 2 and 3).
* `Papers.arxiv_2412_16163.AchievesPredefinedTimeOpt`, `AchievesPredefinedTimeApproxOpt`:
  predefined-time exact and approximate optimization definitions (Section 3).
* `Papers.arxiv_2412_16163.IsAlg1Sol`, `IsAlg2ClassicalSol`, `IsAlg2FilippovSol`:
  solution predicates for the time-invariant (Algorithm 1) and time-varying (Algorithm 2)
  distributed optimization dynamics.
* `Papers.arxiv_2412_16163.kappaFactor`: sharp edge-count gain correction factor
  `\kappa(E, p)` repairing the convexity/Jensen step in Theorems 1 and 2.

## Source correspondence

* Section 2 (`bare_jrnl_Final_Revised_SGN.tex`, L615): `sigVec`, `sgnNorm`, `sigNorm`.
* Section 3 (`bare_jrnl_Final_Revised_SGN.tex`, L664–706): `IsGlobalOptTimeInvariant`,
  `IsGlobalOptTimeVarying`, `IsUndirectedConnectedWeight`, `IsStronglyConvexSmoothCost`,
  `AchievesPredefinedTimeOpt`, `AchievesPredefinedTimeApproxOpt`.
* Section 4 (`bare_jrnl_Final_Revised_SGN.tex`, L713–724, L932–953): `IsAlg1Sol`,
  `IsIdenticalHessianTimeVaryingCost`, `IsAlg2ClassicalSol`, `IsAlg2FilippovSol`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ODE

/-- Compatibility definition for `PaperLib.ODE.signedRpow`. -/
@[expose] def signedRpow (α x : ℝ) : ℝ := PaperLib.ODE.signedRpow α x

/-- Compatibility lemma for `PaperLib.ODE.signedRpow_zero_right`. -/
theorem signedRpow_zero_right (α : ℝ) : signedRpow α 0 = 0 :=
  PaperLib.ODE.signedRpow_zero_right α

/-- Compatibility lemma for `PaperLib.ODE.signedRpow_of_pos`. -/
theorem signedRpow_of_pos {x : ℝ} (hx : 0 < x) (α : ℝ) : signedRpow α x = x ^ α :=
  PaperLib.ODE.signedRpow_of_pos hx α

/-- Compatibility lemma for `PaperLib.ODE.signedRpow_of_neg`. -/
theorem signedRpow_of_neg {x : ℝ} (hx : x < 0) (α : ℝ) : signedRpow α x = -((-x) ^ α) :=
  PaperLib.ODE.signedRpow_of_neg hx α

/-- Compatibility lemma for `PaperLib.ODE.signedRpow_neg`. -/
theorem signedRpow_neg (α x : ℝ) : signedRpow α (-x) = -signedRpow α x :=
  PaperLib.ODE.signedRpow_neg α x

/-- Compatibility lemma for `PaperLib.ODE.abs_signedRpow`. -/
theorem abs_signedRpow {α : ℝ} (hα : 0 < α) (x : ℝ) : |signedRpow α x| = |x| ^ α :=
  PaperLib.ODE.abs_signedRpow hα x

/-- Compatibility lemma for `PaperLib.ODE.signedRpow_mul_eq_abs_rpow`. -/
theorem signedRpow_mul_eq_abs_rpow {α : ℝ} (hα : 0 < α) (x : ℝ) :
    signedRpow α x * x = |x| ^ (α + 1) :=
  PaperLib.ODE.signedRpow_mul_eq_abs_rpow hα x

/-- Compatibility lemma for `PaperLib.ODE.continuous_signedRpow`. -/
theorem continuous_signedRpow {α : ℝ} (hα : 0 < α) : Continuous (signedRpow α) :=
  PaperLib.ODE.continuous_signedRpow hα

end ODE

namespace Papers.arxiv_2412_16163

/-! ### 1. Signed-Power and Norm-Normalized Signum Operators -/

section VectorOperators

/-- Coordinatewise signed power `\mathrm{sig}^\alpha(z)` on `EuclideanSpace ℝ (Fin n)`, defined by
`(\mathrm{sig}^\alpha(z))_k = |z_k|^\alpha \mathrm{sgn}(z_k)` via `ODE.signedRpow`. -/
def sigVec {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ ODE.signedRpow α (z k))

/-- Defining formula for `sigVec`. -/
theorem sigVec_def {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sigVec α z = WithLp.toLp 2 (fun k : Fin n ↦ ODE.signedRpow α (z k)) := by rfl

/-- Coordinate evaluation of `sigVec`. -/
@[simp]
theorem sigVec_apply {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sigVec α z k = ODE.signedRpow α (z k) := by rfl

/-- `sigVec` vanishes at zero. -/
@[simp]
theorem sigVec_zero {n : ℕ} (α : ℝ) : sigVec α (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext k
  simp [ODE.signedRpow_zero_right]

/-- `sigVec` is an odd map. -/
@[simp]
theorem sigVec_neg {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sigVec α (-z) = -sigVec α z := by
  ext k
  simp [ODE.signedRpow_neg]

/-- Inner product of `z` with `sigVec α z` for `0 < α`: equals `\sum_k |z_k|^{\alpha + 1}`. -/
theorem inner_sigVec {n : ℕ} {α : ℝ} (hα : 0 < α) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, sigVec α z⟫ = ∑ k : Fin n, |z k| ^ (α + 1) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sigVec_apply, RCLike.inner_apply, conj_trivial, ODE.signedRpow_mul_eq_abs_rpow hα]

/-- Continuity of `sigVec α` for `0 < α`. -/
theorem continuous_sigVec {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (sigVec (n := n) α) := by
  have hpi : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
      fun k : Fin n ↦ ODE.signedRpow α (w k)) :=
    continuous_pi fun k ↦ (ODE.continuous_signedRpow hα).comp
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hpi

/-- Norm-normalized signum `\mathrm{SGN}(z)` on `EuclideanSpace ℝ (Fin n)`: equals `z / ‖z‖`
for `z ≠ 0` and `0` for `z = 0`. -/
def sgnNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical exact if z = 0 then 0 else ‖z‖⁻¹ • z

/-- Defining formula for `sgnNorm`. -/
theorem sgnNorm_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    sgnNorm z = (by classical exact if z = 0 then 0 else ‖z‖⁻¹ • z) := by rfl

/-- `sgnNorm` vanishes at zero. -/
@[simp]
theorem sgnNorm_zero {n : ℕ} : sgnNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  classical simp [sgnNorm]

/-- Evaluation of `sgnNorm` at a nonzero vector. -/
theorem sgnNorm_of_ne_zero {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    sgnNorm z = ‖z‖⁻¹ • z := by
  classical simp [sgnNorm, hz]

/-- `sgnNorm` is an odd map. -/
@[simp]
theorem sgnNorm_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : sgnNorm (-z) = -sgnNorm z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [sgnNorm_of_ne_zero hnz, sgnNorm_of_ne_zero hz, norm_neg, smul_neg]

/-- Norm of `sgnNorm z` is at most `1`. -/
theorem norm_sgnNorm_le_one {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ‖sgnNorm z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sgnNorm_of_ne_zero hz, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- `sgnNorm z` belongs to the Filippov unit-ball signum set `ODE.unitBallSgn z`. -/
theorem sgnNorm_mem_unitBallSgn {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    sgnNorm z ∈ ODE.unitBallSgn z := by
  by_cases hz : z = 0
  · rw [hz, sgnNorm_zero, ODE.unitBallSgn_zero]
    simp
  · rw [sgnNorm_of_ne_zero hz, ODE.unitBallSgn_of_ne_zero hz]
    rfl

/-- Inner product of `z` with `sgnNorm z` equals `‖z‖`. -/
@[simp]
theorem inner_sgnNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, sgnNorm z⟫ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sgnNorm_of_ne_zero hz, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

/-- Norm-normalized signed power `\mathrm{SIG}^\alpha(z) = ‖z‖^\alpha \mathrm{SGN}(z)` on
`EuclideanSpace ℝ (Fin n)`, with `\mathrm{SIG}^\alpha(0) = 0`. -/
def sigNorm {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical exact if z = 0 then 0 else (‖z‖ ^ α) • sgnNorm z

/-- Defining formula for `sigNorm`. -/
theorem sigNorm_def {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sigNorm α z = (by classical exact if z = 0 then 0 else (‖z‖ ^ α) • sgnNorm z) := by rfl

/-- `sigNorm` vanishes at zero. -/
@[simp]
theorem sigNorm_zero {n : ℕ} (α : ℝ) : sigNorm α (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  classical simp [sigNorm]

/-- Evaluation of `sigNorm` at a nonzero vector. -/
theorem sigNorm_of_ne_zero {n : ℕ} (α : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    sigNorm α z = (‖z‖ ^ α) • sgnNorm z := by
  classical simp [sigNorm, hz]

/-- Alternative nonzero formula `sigNorm α z = ‖z‖^(α - 1) • z`. -/
theorem sigNorm_eq_rpow_sub_one_smul {n : ℕ} (α : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) :
    sigNorm α z = (‖z‖ ^ (α - 1)) • z := by
  rw [sigNorm_of_ne_zero α hz, sgnNorm_of_ne_zero hz, smul_smul,
    Real.rpow_sub (norm_pos_iff.mpr hz), Real.rpow_one, div_eq_mul_inv]

/-- `sigNorm` is an odd map. -/
@[simp]
theorem sigNorm_neg {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sigNorm α (-z) = -sigNorm α z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [sigNorm_of_ne_zero α hnz, sigNorm_of_ne_zero α hz, norm_neg, sgnNorm_neg, smul_neg]

/-- Norm of `sigNorm α z` for `0 < α`: equals `‖z‖ ^ α`. -/
theorem norm_sigNorm {n : ℕ} {α : ℝ} (hα : 0 < α) (z : EuclideanSpace ℝ (Fin n)) :
    ‖sigNorm α z‖ = ‖z‖ ^ α := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow hα.ne']
  · rw [sigNorm_of_ne_zero α hz, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      sgnNorm_of_ne_zero hz, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]

/-- Inner product of `z` with `sigNorm α z` for `0 < α + 1`: equals `‖z‖ ^ (α + 1)`. -/
theorem inner_sigNorm {n : ℕ} {α : ℝ} (hα : 0 < α + 1) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, sigNorm α z⟫ = ‖z‖ ^ (α + 1) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow hα.ne']
  · rw [sigNorm_of_ne_zero α hz, inner_smul_right, inner_sgnNorm,
      Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_one]

/-- Continuity of `sigNorm α` for `0 < α`. -/
theorem continuous_sigNorm {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (sigNorm (n := n) α) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε ^ (1 / α), Real.rpow_pos_of_pos hε _, fun w hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    rw [sigNorm_zero, dist_zero_right, norm_sigNorm hα]
    calc ‖w‖ ^ α < (ε ^ (1 / α)) ^ α :=
          Real.rpow_lt_rpow (norm_nonneg w) hw hα
      _ = ε := by
          rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  · have hcont_at : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (‖w‖ ^ (α - 1)) • w) z :=
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))).smul
        continuousAt_id
    refine hcont_at.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (sigNorm_eq_rpow_sub_one_smul α hw).symm

end VectorOperators

/-! ### 2. Communication Graph, Cost Assumptions, and Objectives -/

section Assumptions

/-- Assumption 1: weighted adjacency matrix `A` represents an undirected
connected graph with zero diagonal, nonnegative symmetric weights, and connected support graph. -/
def IsUndirectedConnectedWeight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i : Fin N, A i i = 0) ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ A.supportSimpleGraph.Connected

/-- Defining condition of `IsUndirectedConnectedWeight`. -/
theorem isUndirectedConnectedWeight_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsUndirectedConnectedWeight A =
      ((∀ i : Fin N, A i i = 0) ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧
        A.supportSimpleGraph.Connected) := by rfl

/-- Characterization of `IsUndirectedConnectedWeight`. -/
@[simp]
theorem isUndirectedConnectedWeight_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    IsUndirectedConnectedWeight A ↔
      (∀ i : Fin N, A i i = 0) ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧
        A.supportSimpleGraph.Connected := by exact Iff.rfl

/-- Number of undirected positive-weight edges `E = |\{(i, j) : i < j \land a_{ij} > 0\}|`. -/
def undirectedEdgeCount {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2).card

/-- Defining formula for `undirectedEdgeCount`. -/
theorem undirectedEdgeCount_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    undirectedEdgeCount A =
      (by classical
        exact (Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2).card) := by
  rfl

/-- Minimum nonzero entry `\underline{a} = \min\{a_{ij} : a_{ij} \neq 0\}` of an adjacency matrix,
defaulting to `0` if all entries vanish. -/
def minPosWeight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sInf {w : ℝ | ∃ i j : Fin N, A i j ≠ 0 ∧ w = A i j}

/-- Defining formula for `minPosWeight`. -/
theorem minPosWeight_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    minPosWeight A = sInf {w : ℝ | ∃ i j : Fin N, A i j ≠ 0 ∧ w = A i j} := by rfl

/-- Maximum value `\bar{\Psi} = \max_i \Psi_i` over `Fin N`, defined via `sSup (Set.range Ψ)`. -/
def maxParam {N : ℕ} (Ψ : Fin N → ℝ) : ℝ := sSup (Set.range Ψ)

/-- Defining formula for `maxParam`. -/
theorem maxParam_def {N : ℕ} (Ψ : Fin N → ℝ) : maxParam Ψ = sSup (Set.range Ψ) := by rfl

/-- Minimum value `\underline{\psi} = \min_i \psi_i` over `Fin N`, defined via `sInf (Set.range ψ)`.
-/
def minParam {N : ℕ} (ψ : Fin N → ℝ) : ℝ := sInf (Set.range ψ)

/-- Defining formula for `minParam`. -/
theorem minParam_def {N : ℕ} (ψ : Fin N → ℝ) : minParam ψ = sInf (Set.range ψ) := by rfl

/-- Every coordinate is bounded above by `maxParam`. -/
theorem le_maxParam {N : ℕ} (Ψ : Fin N → ℝ) (i : Fin N) : Ψ i ≤ maxParam Ψ :=
  le_csSup (Set.finite_range Ψ).bddAbove ⟨i, rfl⟩

/-- `maxParam` is bounded above by any uniform upper bound when `0 < N`. -/
theorem maxParam_le {N : ℕ} [NeZero N] {Ψ : Fin N → ℝ} {M : ℝ} (h : ∀ i, Ψ i ≤ M) :
    maxParam Ψ ≤ M :=
  csSup_le (Set.range_nonempty Ψ) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- `minParam` is bounded above by every coordinate. -/
theorem minParam_le {N : ℕ} (ψ : Fin N → ℝ) (i : Fin N) : minParam ψ ≤ ψ i :=
  csInf_le (Set.finite_range ψ).bddBelow ⟨i, rfl⟩

/-- Every uniform lower bound lies below `minParam` when `0 < N`. -/
theorem le_minParam {N : ℕ} [NeZero N] {ψ : Fin N → ℝ} {m : ℝ} (h : ∀ i, m ≤ ψ i) :
    m ≤ minParam ψ :=
  le_csInf (Set.range_nonempty ψ) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Assumption 2: `f` is twice continuously differentiable,
`\psi`-strongly convex (`\psi > 0`), and has `\Psi`-Lipschitz gradient `g` (`\Psi > 0`). -/
def IsStronglyConvexSmoothCost {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ψ Ψ : ℝ) : Prop :=
  0 < ψ ∧ 0 < Ψ ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ ψ f ∧ TauCeti.HasLipschitzGrad Ψ f g

/-- Defining condition of `IsStronglyConvexSmoothCost`. -/
theorem isStronglyConvexSmoothCost_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ψ Ψ : ℝ) :
    IsStronglyConvexSmoothCost f g ψ Ψ =
      (0 < ψ ∧ 0 < Ψ ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ ψ f ∧
        TauCeti.HasLipschitzGrad Ψ f g) := by rfl

/-- Characterization of `IsStronglyConvexSmoothCost`. -/
@[simp]
theorem isStronglyConvexSmoothCost_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : ℝ} :
    IsStronglyConvexSmoothCost f g ψ Ψ ↔
      0 < ψ ∧ 0 < Ψ ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ ψ f ∧
        TauCeti.HasLipschitzGrad Ψ f g := by exact Iff.rfl

/-- Assumptions 2 and 3 for
time-varying local costs `f_i(z, t)`: each `f_i(\cdot, t)` is `C^2`, `\psi_i`-strongly convex with
`\Psi_i`-Lipschitz gradient `g_i(\cdot, t)`, all agents share the identical Hessian `H(t)`, and
the gradient time-derivative `gt_i(z, t) = \partial_t \nabla f_i(z, t)` satisfies the
`\ell_\infty`-norm bound `\max_k |gt_i(z, t)_k| \le \omega`. -/
def IsIdenticalHessianTimeVaryingCost {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ Ψ : Fin N → ℝ) (ω : ℝ) : Prop :=
  0 ≤ ω ∧
    (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧
    ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      ContDiff ℝ 2 (fun z ↦ f i z t) ∧
      StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
      TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ∀ k : Fin n, |gt i z t k| ≤ ω)

/-- Defining condition of `IsIdenticalHessianTimeVaryingCost`. -/
theorem isIdenticalHessianTimeVaryingCost_def {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ Ψ : Fin N → ℝ) (ω : ℝ) :
    IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω =
      (0 ≤ ω ∧
        (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧
        ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
          ContDiff ℝ 2 (fun z ↦ f i z t) ∧
          StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
          TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), ∀ k : Fin n, |gt i z t k| ≤ ω)) := by rfl

/-- Characterization of `IsIdenticalHessianTimeVaryingCost`. -/
@[simp]
theorem isIdenticalHessianTimeVaryingCost_iff {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ Ψ : Fin N → ℝ} {ω : ℝ} :
    IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω ↔
      0 ≤ ω ∧
        (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧
        ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
          ContDiff ℝ 2 (fun z ↦ f i z t) ∧
          StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
          TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧
          (∀ z : EuclideanSpace ℝ (Fin n), ∀ k : Fin n, |gt i z t k| ≤ ω) := by exact Iff.rfl

/-- Global optimality predicate for the time-invariant distributed problem
`\min_{x_1 = \dots = x_N} \sum_i f_i(x_i)`. -/
def IsGlobalOptTimeInvariant {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun z ↦ ∑ i : Fin N, f i z) Set.univ xStar

/-- Defining condition of `IsGlobalOptTimeInvariant`. -/
theorem isGlobalOptTimeInvariant_def {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsGlobalOptTimeInvariant f xStar =
      IsMinOn (fun z ↦ ∑ i : Fin N, f i z) Set.univ xStar := by rfl

/-- Characterization of `IsGlobalOptTimeInvariant`. -/
@[simp]
theorem isGlobalOptTimeInvariant_iff {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsGlobalOptTimeInvariant f xStar ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∑ i : Fin N, f i xStar ≤ ∑ i : Fin N, f i z := by
  simp [IsGlobalOptTimeInvariant, isMinOn_univ_iff]

/-- Global optimality predicate for the time-varying distributed problem
`\min_{x_1 = \dots = x_N} \sum_i f_i(x_i, t)`. -/
def IsGlobalOptTimeVarying {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ≥ (0 : ℝ), IsMinOn (fun z ↦ ∑ i : Fin N, f i z t) Set.univ (xStar t)

/-- Defining condition of `IsGlobalOptTimeVarying`. -/
theorem isGlobalOptTimeVarying_def {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGlobalOptTimeVarying f xStar =
      (∀ t ≥ (0 : ℝ), IsMinOn (fun z ↦ ∑ i : Fin N, f i z t) Set.univ (xStar t)) := by rfl

/-- Characterization of `IsGlobalOptTimeVarying`. -/
@[simp]
theorem isGlobalOptTimeVarying_iff {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsGlobalOptTimeVarying f xStar ↔
      ∀ t ≥ (0 : ℝ), ∀ z : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin N, f i (xStar t) t ≤ ∑ i : Fin N, f i z t := by
  simp [IsGlobalOptTimeVarying, isMinOn_univ_iff]

/-! ### 3. Predefined-Time Optimization Definitions -/

/-- Definition 1 (Predefined-time optimization, Section 3 L697–699): every agent trajectory
`x_i(t)` satisfies `\lim_{t \to T_m} ‖x_i(t) - x^*(t)‖ = 0` and `‖x_i(t) - x^*(t)‖ = 0`
for all `t > T_m`. -/
def AchievesPredefinedTimeOpt {N n : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) (Tm : ℝ) : Prop :=
  ∀ i : Fin N,
    Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝 Tm) (𝓝 0) ∧
    ∀ t > Tm, ‖x i t - xStar t‖ = 0

/-- Defining condition of `AchievesPredefinedTimeOpt`. -/
theorem achievesPredefinedTimeOpt_def {N n : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) (Tm : ℝ) :
    AchievesPredefinedTimeOpt x xStar Tm =
      (∀ i : Fin N,
        Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝 Tm) (𝓝 0) ∧
        ∀ t > Tm, ‖x i t - xStar t‖ = 0) := by rfl

/-- Characterization of `AchievesPredefinedTimeOpt`. -/
@[simp]
theorem achievesPredefinedTimeOpt_iff {N n : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {Tm : ℝ} :
    AchievesPredefinedTimeOpt x xStar Tm ↔
      ∀ i : Fin N,
        Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝 Tm) (𝓝 0) ∧
        ∀ t > Tm, ‖x i t - xStar t‖ = 0 := by exact Iff.rfl

/-- Definition 2 (Predefined-time approximate optimization, Section 3 L700–706): every agent
trajectory `x_i(t)` satisfies `‖x_i(t) - x^*(t)‖ \le \varepsilon` for all `t > T_m`,
`\lim_{t \to T_m^+} ‖x_i(t) - x^*(t)‖ \le \varepsilon`, and
`\lim_{t \to \infty} ‖x_i(t) - x^*(t)‖ = 0`. -/
def AchievesPredefinedTimeApproxOpt {N n : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) (Tm ε : ℝ) : Prop :=
  ∀ i : Fin N,
    (∀ t > Tm, ‖x i t - xStar t‖ ≤ ε) ∧
    (∃ L ≤ ε, Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝[>] Tm) (𝓝 L)) ∧
    Tendsto (fun t ↦ ‖x i t - xStar t‖) atTop (𝓝 0)

/-- Defining condition of `AchievesPredefinedTimeApproxOpt`. -/
theorem achievesPredefinedTimeApproxOpt_def {N n : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) (Tm ε : ℝ) :
    AchievesPredefinedTimeApproxOpt x xStar Tm ε =
      (∀ i : Fin N,
        (∀ t > Tm, ‖x i t - xStar t‖ ≤ ε) ∧
        (∃ L ≤ ε, Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝[>] Tm) (𝓝 L)) ∧
        Tendsto (fun t ↦ ‖x i t - xStar t‖) atTop (𝓝 0)) := by rfl

/-- Characterization of `AchievesPredefinedTimeApproxOpt`. -/
@[simp]
theorem achievesPredefinedTimeApproxOpt_iff {N n : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {Tm ε : ℝ} :
    AchievesPredefinedTimeApproxOpt x xStar Tm ε ↔
      ∀ i : Fin N,
        (∀ t > Tm, ‖x i t - xStar t‖ ≤ ε) ∧
        (∃ L ≤ ε, Tendsto (fun t ↦ ‖x i t - xStar t‖) (𝓝[>] Tm) (𝓝 L)) ∧
        Tendsto (fun t ↦ ‖x i t - xStar t‖) atTop (𝓝 0) := by exact Iff.rfl

/-- Exact predefined-time optimization implies approximate predefined-time optimization for every
nonnegative tolerance `\varepsilon \ge 0`. -/
theorem AchievesPredefinedTimeOpt.toApprox {N n : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {Tm ε : ℝ} (hε : 0 ≤ ε)
    (h : AchievesPredefinedTimeOpt x xStar Tm) :
    AchievesPredefinedTimeApproxOpt x xStar Tm ε := by
  intro i
  obtain ⟨hlim, hzero⟩ := h i
  refine ⟨fun t ht ↦ (hzero t ht).le.trans hε, ⟨0, hε, hlim.mono_left nhdsWithin_le_nhds⟩, ?_⟩
  exact tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop Tm] with t ht
    exact (hzero t ht).symm)

end Assumptions

/-! ### 4. Distributed Optimization Algorithms (Time-Invariant & Time-Varying) -/

section Algorithms

/-- Sliding-mode feedback term
`\frac{1}{2 p \eta T_m} \exp(‖s‖^{2p}) \mathrm{sig}^{1-2p}(s)` shared by Algorithms 1 and 2. -/
def algSlidingTerm {n : ℕ} (η p Tm : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (2 * p * η * Tm) * Real.exp (‖s‖ ^ (2 * p))) • sigVec (1 - 2 * p) s

/-- Defining formula for `algSlidingTerm`. -/
theorem algSlidingTerm_def {n : ℕ} (η p Tm : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    algSlidingTerm η p Tm s =
      (1 / (2 * p * η * Tm) * Real.exp (‖s‖ ^ (2 * p))) • sigVec (1 - 2 * p) s := by rfl

/-- `algSlidingTerm` vanishes at `s = 0`. -/
@[simp]
theorem algSlidingTerm_zero {n : ℕ} (η p Tm : ℝ) :
    algSlidingTerm η p Tm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [algSlidingTerm]

/-- Consensus coupling sum for Algorithm 1:
`\sum_j \exp((a_{ij} ‖x_i - x_j‖^2)^p) a_{ij}^{1-p} \mathrm{sig}^{1-2p}(x_i - x_j)`. -/
def alg1Coupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin N,
    (Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
      sigVec (1 - 2 * p) (x i - x j)

/-- Defining formula for `alg1Coupling`. -/
theorem alg1Coupling_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    alg1Coupling A p x i =
      ∑ j : Fin N,
        (Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
          sigVec (1 - 2 * p) (x i - x j) := by rfl

/-- Solution predicate for the time-invariant distributed algorithm
(`\label{Predefined_Algorithm}`, eqs. (716–723)). Because `\nabla^2 f_i(x_i)` is invertible under
Assumption 2, multiplying eq. (717) on the left by `\nabla^2 f_i(x_i)` yields an equivalent form
expressed directly via `fderiv ℝ (g i) (x i t)`. -/
def IsAlg1Sol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η p Tm c : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
    s i t = g i (x i t) +
      ∫ τ in (0 : ℝ)..t, (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j τ) i) ∧
  (∀ i : Fin N, ∀ t > (0 : ℝ),
    ∃ dx : EuclideanSpace ℝ (Fin n),
      HasDerivAt (x i) dx t ∧
      fderiv ℝ (g i) (x i t) dx =
        -(algSlidingTerm η p Tm (s i t) +
          (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i))

/-- Defining condition of `IsAlg1Sol`. -/
theorem isAlg1Sol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η p Tm c : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAlg1Sol A g η p Tm c x s =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
        s i t = g i (x i t) +
          ∫ τ in (0 : ℝ)..t, (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j τ) i) ∧
      (∀ i : Fin N, ∀ t > (0 : ℝ),
        ∃ dx : EuclideanSpace ℝ (Fin n),
          HasDerivAt (x i) dx t ∧
          fderiv ℝ (g i) (x i t) dx =
            -(algSlidingTerm η p Tm (s i t) +
              (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i))) := by rfl

/-- Norm-normalized consensus coupling sum for Algorithm 2:
`\sum_j \exp((a_{ij} ‖x_i - x_j‖^2)^p) a_{ij}^{1-p} \mathrm{SIG}^{1-2p}(x_i - x_j)`. -/
def alg2SigCoupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin N,
    (Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
      sigNorm (1 - 2 * p) (x i - x j)

/-- Defining formula for `alg2SigCoupling`. -/
theorem alg2SigCoupling_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    alg2SigCoupling A p x i =
      ∑ j : Fin N,
        (Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
          sigNorm (1 - 2 * p) (x i - x j) := by rfl

/-- Pointwise `\mathrm{SGN}` coupling sum `\sum_j a_{ij} \mathrm{SGN}(x_i - x_j)` for Algorithm 2.
-/
def alg2SgnCoupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin N, A i j • sgnNorm (x i - x j)

/-- Defining formula for `alg2SgnCoupling`. -/
theorem alg2SgnCoupling_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    alg2SgnCoupling A x i = ∑ j : Fin N, A i j • sgnNorm (x i - x j) := by rfl

/-- Filippov solution predicate for the time-varying distributed algorithm
(`\label{Prescribed_Algorithm_time-varying}`, eqs. (944–951)), replacing the discontinuous
`\mathrm{SGN}(x_i - x_j)` by an antisymmetric integrable selection in the canonical unit-ball
signum set `ODE.unitBallSgn (x_i - x_j)`. -/
def IsAlg2FilippovSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η p Tm c μ : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ξ : Fin N → Fin N → ℝ → EuclideanSpace ℝ (Fin n),
    (∀ i j : Fin N, ∀ t ≥ (0 : ℝ), ξ i j t ∈ ODE.unitBallSgn (x i t - x j t) ∧
      ξ j i t = -ξ i j t) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ),
      IntervalIntegrable (fun τ ↦ ∑ j : Fin N, A i j • ξ i j τ) volume 0 T) ∧
    (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
      s i t = g i (x i t) t +
        ∫ τ in (0 : ℝ)..t,
          (μ • (∑ j : Fin N, A i j • ξ i j τ) +
            (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j τ) i)) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        H t (deriv (x i) t) =
          -(algSlidingTerm η p Tm (s i t) +
            (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
            μ • (∑ j : Fin N, A i j • ξ i j t) +
            gt i (x i t) t))

/-- Defining condition of `IsAlg2FilippovSol`. -/
theorem isAlg2FilippovSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η p Tm c μ : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAlg2FilippovSol A g gt H η p Tm c μ x s =
      (∃ ξ : Fin N → Fin N → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ i j : Fin N, ∀ t ≥ (0 : ℝ), ξ i j t ∈ ODE.unitBallSgn (x i t - x j t) ∧
          ξ j i t = -ξ i j t) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ),
          IntervalIntegrable (fun τ ↦ ∑ j : Fin N, A i j • ξ i j τ) volume 0 T) ∧
        (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
          s i t = g i (x i t) t +
            ∫ τ in (0 : ℝ)..t,
              (μ • (∑ j : Fin N, A i j • ξ i j τ) +
                (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j τ) i)) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ),
          ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
            H t (deriv (x i) t) =
              -(algSlidingTerm η p Tm (s i t) +
                (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
                μ • (∑ j : Fin N, A i j • ξ i j t) +
                gt i (x i t) t))) := by rfl

/-- Classical `C^1` solution predicate for Algorithm 2
using the pointwise norm-normalized signum `sgnNorm`. -/
def IsAlg2ClassicalSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η p Tm c μ : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ∀ T > (0 : ℝ),
    IntervalIntegrable (fun τ ↦ alg2SgnCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
  (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
    s i t = g i (x i t) t +
      ∫ τ in (0 : ℝ)..t,
        (μ • alg2SgnCoupling A (fun j ↦ x j τ) i +
          (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j τ) i)) ∧
  (∀ i : Fin N, ∀ t > (0 : ℝ),
    ∃ dx : EuclideanSpace ℝ (Fin n),
      HasDerivAt (x i) dx t ∧
      H t dx =
        -(algSlidingTerm η p Tm (s i t) +
          (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
          μ • alg2SgnCoupling A (fun j ↦ x j t) i +
          gt i (x i t) t))

/-- Defining condition of `IsAlg2ClassicalSol`. -/
theorem isAlg2ClassicalSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g gt : Fin N → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (H : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η p Tm c μ : ℝ) (x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAlg2ClassicalSol A g gt H η p Tm c μ x s =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ∀ T > (0 : ℝ),
        IntervalIntegrable (fun τ ↦ alg2SgnCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
      (∀ i : Fin N, ∀ t ≥ (0 : ℝ),
        s i t = g i (x i t) t +
          ∫ τ in (0 : ℝ)..t,
            (μ • alg2SgnCoupling A (fun j ↦ x j τ) i +
              (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j τ) i)) ∧
      (∀ i : Fin N, ∀ t > (0 : ℝ),
        ∃ dx : EuclideanSpace ℝ (Fin n),
          HasDerivAt (x i) dx t ∧
          H t dx =
            -(algSlidingTerm η p Tm (s i t) +
              (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
              μ • alg2SgnCoupling A (fun j ↦ x j t) i +
              gt i (x i t) t))) := by rfl

end Algorithms

/-! ### 5. Sharp Edge-Count Gain Correction Factor `\kappa(E, p)` -/

section KappaFactor

/-- Sharp edge-count gain correction factor `\kappa(E, p)` for the repaired convergence bounds of
Theorems 1 and 2: equals `1` when `E \le 1` and `(E^p \cdot p \log E) / (E^p - 1)` when `E \ge 2`.
-/
def kappaFactor (E : ℕ) (p : ℝ) : ℝ :=
  if E ≤ 1 then 1 else ((E : ℝ) ^ p * (p * Real.log (E : ℝ))) / ((E : ℝ) ^ p - 1)

/-- Defining formula for `kappaFactor`. -/
theorem kappaFactor_def (E : ℕ) (p : ℝ) :
    kappaFactor E p =
      if E ≤ 1 then 1 else ((E : ℝ) ^ p * (p * Real.log (E : ℝ))) / ((E : ℝ) ^ p - 1) := by rfl

/-- `kappaFactor 1 p = 1`. -/
@[simp]
theorem kappaFactor_one (p : ℝ) : kappaFactor 1 p = 1 := by
  simp [kappaFactor]

/-- Evaluation of `kappaFactor` for `2 ≤ E`. -/
theorem kappaFactor_of_two_le {E : ℕ} (hE : 2 ≤ E) (p : ℝ) :
    kappaFactor E p = ((E : ℝ) ^ p * (p * Real.log (E : ℝ))) / ((E : ℝ) ^ p - 1) := by
  have hnot : ¬ E ≤ 1 := by omega
  simp [kappaFactor, hnot]

private lemma kappa_exp_aux {E : ℕ} (hE : 2 ≤ E) {p : ℝ} (hp : 0 < p) :
    0 < (E : ℝ) ∧ 0 < Real.log (E : ℝ) ∧
      (E : ℝ) ^ p = Real.exp (p * Real.log (E : ℝ)) ∧ 0 < (E : ℝ) ^ p - 1 := by
  have hE2 : (2 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hEpos : (0 : ℝ) < (E : ℝ) := by linarith
  have hlog : 0 < Real.log (E : ℝ) := Real.log_pos (by linarith)
  have hEp_eq : (E : ℝ) ^ p = Real.exp (p * Real.log (E : ℝ)) := by
    rw [Real.rpow_def_of_pos hEpos, mul_comm]
  have hx : 0 < p * Real.log (E : ℝ) := mul_pos hp hlog
  exact ⟨hEpos, hlog, hEp_eq, by rw [hEp_eq]; linarith [Real.add_one_lt_exp hx.ne']⟩

/-- `kappaFactor E p` is at least `1` for `0 < p`. -/
theorem one_le_kappaFactor (E : ℕ) {p : ℝ} (hp : 0 < p) : 1 ≤ kappaFactor E p := by
  by_cases hE : E ≤ 1
  · simp [kappaFactor, hE]
  · obtain ⟨_, _, hEp_eq, hden⟩ := kappa_exp_aux (by omega : 2 ≤ E) hp
    rw [kappaFactor_of_two_le (by omega), one_le_div hden]
    have hneg : -(p * Real.log (E : ℝ)) + 1 ≤ Real.exp (-(p * Real.log (E : ℝ))) :=
      Real.add_one_le_exp _
    rw [Real.exp_neg] at hneg
    have hmul : Real.exp (p * Real.log (E : ℝ)) * (1 - p * Real.log (E : ℝ)) ≤ 1 := by
      calc Real.exp (p * Real.log (E : ℝ)) * (1 - p * Real.log (E : ℝ))
          ≤ Real.exp (p * Real.log (E : ℝ)) * (Real.exp (p * Real.log (E : ℝ)))⁻¹ := by
            gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    rw [hEp_eq]; linarith

/-- `kappaFactor E p` is strictly positive for `0 < p`. -/
theorem kappaFactor_pos (E : ℕ) {p : ℝ} (hp : 0 < p) : 0 < kappaFactor E p :=
  lt_of_lt_of_le zero_lt_one (one_le_kappaFactor E hp)

/-- `kappaFactor E p ≤ (E : ℝ) ^ p` for `1 ≤ E` and `0 < p`. -/
theorem kappaFactor_le_rpow {E : ℕ} (hE : 1 ≤ E) {p : ℝ} (hp : 0 < p) :
    kappaFactor E p ≤ (E : ℝ) ^ p := by
  by_cases hE1 : E ≤ 1
  · have hEq : E = 1 := by omega
    subst hEq; simp [kappaFactor]
  · obtain ⟨hEpos, _, hEp_eq, hden⟩ := kappa_exp_aux (by omega : 2 ≤ E) hp
    rw [kappaFactor_of_two_le (by omega), div_le_iff₀ hden]
    have hle : p * Real.log (E : ℝ) ≤ (E : ℝ) ^ p - 1 := by
      rw [hEp_eq]; linarith [Real.add_one_le_exp (p * Real.log (E : ℝ))]
    have hEp_pos : 0 ≤ (E : ℝ) ^ p := Real.rpow_nonneg hEpos.le _
    nlinarith

/-- `kappaFactor E p ≤ 1 + p * Real.log E` for `1 ≤ E` and `0 < p`. -/
theorem kappaFactor_le_one_add_mul_log {E : ℕ} (hE : 1 ≤ E) {p : ℝ} (hp : 0 < p) :
    kappaFactor E p ≤ 1 + p * Real.log (E : ℝ) := by
  by_cases hE1 : E ≤ 1
  · have hEq : E = 1 := by omega
    subst hEq; simp [kappaFactor]
  · obtain ⟨_, _, hEp_eq, hden⟩ := kappa_exp_aux (by omega : 2 ≤ E) hp
    rw [kappaFactor_of_two_le (by omega), div_le_iff₀ hden]
    have hexp : p * Real.log (E : ℝ) + 1 ≤ (E : ℝ) ^ p := by
      rw [hEp_eq]; exact Real.add_one_le_exp _
    nlinarith

end KappaFactor

end Papers.arxiv_2412_16163
