/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v2),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample to Theorem 2 of `arXiv:2412.16163v2` (Missing Dimension Factor)

Constructs an explicit, `sorry`-free counterexample under standard Lean axioms showing that the
sliding-mode gain threshold `\mu \ge 2 N \omega \bar{\Psi} / (\underline{a} \underline{\psi})`
stated in Theorem 2 of Zhang, Guo, and Zhou
(`arXiv:2412.16163v2`) is insufficient in dimension `n = 25`, even on the two-node complete graph
`K_2` where `E = 1` and `\kappa(1, p) = 1`.

In dimension `n = 25`, the `\ell_\infty` bound `\max_k |\partial_t \nabla_k f_i| \le 1` permits
`gt_0 = -1_{25}` with Euclidean norm `5 = \sqrt{25}`, while `\mu \, \mathrm{SGN}(x_0 - x_1)` at
`\mu = 4` has norm `4 < 5`. Choosing `y > 0` by the intermediate value theorem so that the
`SIG^{1-2p}` coupling supplies the remaining unit of norm yields a constant non-optimal trajectory
solving Algorithm 2 both classically (`IsAlg2ClassicalSol`) and in the Filippov sense
(`IsAlg2FilippovSol`) at constant positive distance `5 y` from `x^*(t) = 0`.

## Main declarations

* `Papers.arxiv_2412_16163.complete2Matrix`: unweighted complete graph `K_2` on `Fin 2`, with
  `algebraicConnectivity = 2`, `minPosWeight = 1`, and `undirectedEdgeCount = 1`.
* `Papers.arxiv_2412_16163.ones25`: all-ones vector in `EuclideanSpace ℝ (Fin 25)` of norm `5`.
* `Papers.arxiv_2412_16163.ce2BalanceFunc`, `Papers.arxiv_2412_16163.exists_ce2_equilibrium`:
  existence of the equilibrium separation scalar `y ∈ (0, 1]`.
* `Papers.arxiv_2412_16163.counterexample_theorem_PT_Algorithm_time_varying`: bundled
  counterexample refuting predefined-time and asymptotic convergence under the stated gain bound.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

/-! ### 1. Two-Node Complete Graph `K₂`, Vector `ones25`, and Equilibrium Scalar -/

section Setup

/-- Unweighted adjacency matrix of the two-node complete graph `K_2` on `Fin 2`. -/
def complete2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Defining formula for `complete2Matrix`. -/
theorem complete2Matrix_def :
    complete2Matrix = Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by rfl

/-- Entrywise evaluation of `complete2Matrix`. -/
@[simp]
theorem complete2Matrix_apply (i j : Fin 2) :
    complete2Matrix i j = if i = j then 0 else 1 := by rfl

/-- `complete2Matrix` satisfies Assumption 1 (`IsUndirectedConnectedWeight`). -/
theorem isUndirectedConnectedWeight_complete2Matrix :
    IsUndirectedConnectedWeight complete2Matrix := by
  rw [isUndirectedConnectedWeight_iff]
  refine ⟨fun i ↦ by simp, Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_,
    by ext i j; simp [Matrix.transpose_apply, eq_comm], SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  · simp only [complete2Matrix_apply]; split_ifs <;> norm_num
  · by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable <|
        (Matrix.supportSimpleGraph_adj ..).mpr ⟨huv, by simp [huv], by simp [Ne.symm huv]⟩

/-- The algebraic connectivity of `K_2` equals `2`. -/
theorem algebraicConnectivity_complete2Matrix :
    complete2Matrix.algebraicConnectivity = 2 := by
  rw [Matrix.algebraicConnectivity_def]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hset :
      {r : ℝ | ∃ u : Fin 2 → ℝ, (∑ x : Fin 2, u x ^ 2) = 1 ∧ (∑ x : Fin 2, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : Fin 2, ∑ y : Fin 2,
          complete2Matrix x y * (u x - u y) ^ 2} = {2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu1, hu0, rfl⟩
      simp only [Fin.sum_univ_two, complete2Matrix_apply, h01, h10, ite_true,
        ite_false] at hu1 hu0 ⊢
      nlinarith
    · rintro rfl
      refine ⟨fun i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹, ?_,
        by simp [Fin.sum_univ_two, h10], ?_⟩
      · simp only [Fin.sum_univ_two, h10, ite_true, ite_false, neg_sq, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · simp only [Fin.sum_univ_two, complete2Matrix_apply, h01, h10, ite_true, ite_false]
        have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [hsq]
  rw [hset, csInf_singleton]

/-- The minimum positive edge weight of `K_2` equals `1`. -/
theorem minPosWeight_complete2Matrix : minPosWeight complete2Matrix = 1 := by
  rw [minPosWeight_def]
  have hset :
      {w : ℝ | ∃ i j : Fin 2, complete2Matrix i j ≠ 0 ∧ w = complete2Matrix i j} = {1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, 1, by simp, by simp⟩⟩
    rintro ⟨i, j, hne, rfl⟩
    by_cases hij : i = j <;> simp [hij] at hne ⊢
  rw [hset, csInf_singleton]

/-- The undirected edge count of `K_2` equals `1`. -/
theorem undirectedEdgeCount_complete2Matrix : undirectedEdgeCount complete2Matrix = 1 := by
  rw [undirectedEdgeCount_def]
  classical
  have hfilt : (Finset.univ.filter fun e : Fin 2 × Fin 2 ↦
      e.1 < e.2 ∧ 0 < complete2Matrix e.1 e.2) = {(0, 1)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [hfilt, Finset.card_singleton]

/-- The all-ones vector `1_{25} ∈ EuclideanSpace ℝ (Fin 25)`. -/
def ones25 : EuclideanSpace ℝ (Fin 25) :=
  WithLp.toLp 2 (fun _ : Fin 25 ↦ (1 : ℝ))

/-- Defining formula for `ones25`. -/
theorem ones25_def : ones25 = WithLp.toLp 2 (fun _ : Fin 25 ↦ (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `ones25`. -/
@[simp]
theorem ones25_apply (k : Fin 25) : ones25 k = 1 := by rfl

/-- The Euclidean norm of `ones25` is `5`. -/
theorem norm_ones25 : ‖ones25‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [ones25_apply, Real.norm_eq_abs, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

/-- `ones25` is nonzero. -/
theorem ones25_ne_zero : ones25 ≠ 0 := fun h ↦ by
  have h5 := norm_ones25; rw [h, norm_zero] at h5; norm_num at h5

/-- Equilibrium balance function for the `SIG^{1-2p}` coupling magnitude at `η = 1/2`, `p = 1/4`,
`Tm = 1`, `c = 1/8` in dimension `n = 25`. -/
def ce2BalanceFunc (y : ℝ) : ℝ :=
  (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) *
    Real.exp ((4 * 25 * y ^ 2) ^ (1 / 4 : ℝ)) * (2 * 5 * y) ^ (1 - 2 * (1 / 4 : ℝ)) / 5

/-- Defining formula for `ce2BalanceFunc`. -/
theorem ce2BalanceFunc_def (y : ℝ) :
    ce2BalanceFunc y =
      (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) *
        Real.exp ((4 * 25 * y ^ 2) ^ (1 / 4 : ℝ)) * (2 * 5 * y) ^ (1 - 2 * (1 / 4 : ℝ)) / 5 := by
  rfl

/-- There exists an equilibrium separation scalar `y ∈ (0, 1]` satisfying
`ce2BalanceFunc y = 1 / 5`. -/
theorem exists_ce2_equilibrium : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ ce2BalanceFunc y = 1 / 5 := by
  have hcont : Continuous ce2BalanceFunc := by
    have h1 : Continuous (fun y : ℝ ↦ (4 * 25 * y ^ 2) ^ (1 / 4 : ℝ)) :=
      (continuous_const.mul (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)
    have h2 : Continuous (fun y : ℝ ↦ (2 * 5 * y) ^ (1 - 2 * (1 / 4 : ℝ))) :=
      (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
    rw [show ce2BalanceFunc = fun y : ℝ ↦
        (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) *
          Real.exp ((4 * 25 * y ^ 2) ^ (1 / 4 : ℝ)) *
          (2 * 5 * y) ^ (1 - 2 * (1 / 4 : ℝ)) / 5 from funext ce2BalanceFunc_def]
    exact ((continuous_const.mul (Real.continuous_exp.comp h1)).mul h2).div_const 5
  have h0 : ce2BalanceFunc 0 = 0 := by
    rw [ce2BalanceFunc_def, mul_zero, Real.zero_rpow (by norm_num)]; ring
  have h1_ge : (1 / 5 : ℝ) ≤ ce2BalanceFunc 1 := by
    rw [ce2BalanceFunc_def,
      show (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) = 2 by norm_num]
    have hexp : (1 : ℝ) ≤ Real.exp ((4 * 25 * (1 : ℝ) ^ 2) ^ (1 / 4 : ℝ)) :=
      Real.one_le_exp (Real.rpow_nonneg (by norm_num) _)
    have hrpow : (1 : ℝ) ≤ (2 * 5 * (1 : ℝ)) ^ (1 - 2 * (1 / 4 : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith
  obtain ⟨y, ⟨hy0, hy1⟩, hy_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn (by rw [h0]; exact ⟨by norm_num, h1_ge⟩)
  exact ⟨y, hy0.lt_of_ne' fun h ↦ by linarith [h ▸ hy_eq], hy1, hy_eq⟩

end Setup

/-! ### 2. Cost Functions, Coupling Evaluation, and Main Counterexample -/

section Counterexample

private def ce2Sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private lemma ce2Sign_zero : ce2Sign 0 = 1 := rfl
private lemma ce2Sign_one : ce2Sign 1 = -1 := rfl
private lemma ce2Sign_abs (i : Fin 2) : |ce2Sign i| = 1 := by fin_cases i <;> simp [ce2Sign]

private def ce2Cost (y : ℝ) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 25)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖z - (ce2Sign i * y) • ones25‖ ^ 2 - (ce2Sign i * t) * ⟪ones25, z⟫

private def ce2Grad (y : ℝ) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 25)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 25) :=
  (z - (ce2Sign i * y) • ones25) - (ce2Sign i * t) • ones25

private def ce2GradTime (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 25)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 25) :=
  -(ce2Sign i • ones25)

private def ce2Traj (y : ℝ) (i : Fin 2) (_ : ℝ) : EuclideanSpace ℝ (Fin 25) :=
  (ce2Sign i * y) • ones25

private lemma ce2Cost_strongConvexOn (y : ℝ) (i : Fin 2) (t : ℝ) :
    StrongConvexOn Set.univ 1 (fun z ↦ ce2Cost y i z t) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  set p₀ : EuclideanSpace ℝ (Fin 25) := (ce2Sign i * y) • ones25
  have hcomb : a • u + b • v - p₀ = a • (u - p₀) + b • (v - p₀) := by
    calc a • u + b • v - p₀ = a • u + b • v - (a + b) • p₀ := by rw [hab, one_smul]
      _ = a • (u - p₀) + b • (v - p₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hquad : ‖a • u + b • v - p₀‖ ^ 2 =
      a * ‖u - p₀‖ ^ 2 + b * ‖v - p₀‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
    rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow,
      mul_pow]
    have hsub := norm_sub_sq_real (u - p₀) (v - p₀)
    rw [show (u - p₀) - (v - p₀) = u - v by abel] at hsub
    rw [show b = 1 - a by linarith, hsub]; ring
  dsimp only [ce2Cost, smul_eq_mul]
  change (1 / 2 : ℝ) * ‖a • u + b • v - p₀‖ ^ 2 - (ce2Sign i * t) * ⟪ones25, a • u + b • v⟫ ≤
    a * ((1 / 2 : ℝ) * ‖u - p₀‖ ^ 2 - (ce2Sign i * t) * ⟪ones25, u⟫) +
    b * ((1 / 2 : ℝ) * ‖v - p₀‖ ^ 2 - (ce2Sign i * t) * ⟪ones25, v⟫) -
    a * b * (1 / 2 * ‖u - v‖ ^ 2)
  rw [hquad, inner_add_right, inner_smul_right, inner_smul_right]; linarith

private lemma hasFDerivAt_quad_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ b₀ z : E) :
    HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - p₀‖ ^ 2 - ⟪b₀, w⟫)
      (innerSL ℝ ((z - p₀) - b₀)) z := by
  have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (z - p₀)
  have h1 : HasFDerivAt (fun w : E ↦ ‖w - p₀‖ ^ 2 / 2) (innerSL ℝ (z - p₀)) z := by
    simpa [Function.comp_def] using hhalf.comp z ((hasFDerivAt_id z).sub_const p₀)
  refine ((h1.sub (innerSL ℝ b₀).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.sub_apply, innerSL_apply_apply]; ring)).congr_fderiv ?_
  ext w; simp

private lemma isIdenticalHessianTimeVaryingCost_ce2 (y : ℝ) :
    IsIdenticalHessianTimeVaryingCost (ce2Cost y) (ce2Grad y) ce2GradTime
      (fun _ ↦ ContinuousLinearMap.id ℝ _) (fun _ ↦ 1) (fun _ ↦ 1) 1 := by
  rw [isIdenticalHessianTimeVaryingCost_iff]
  refine ⟨by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t _ i ↦
    ⟨?_, ce2Cost_strongConvexOn y i t, ?_,
      fun z ↦ (((hasFDerivAt_id z).sub_const _).sub_const _).fderiv,
      ?_, fun _ k ↦ by simp [ce2GradTime, ce2Sign_abs]⟩⟩
  · have hsub : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 25) ↦ z - (ce2Sign i * y) • ones25) :=
      contDiff_id.sub contDiff_const
    have hsq : ContDiff ℝ 2
        (fun z : EuclideanSpace ℝ (Fin 25) ↦ ‖z - (ce2Sign i * y) • ones25‖ ^ 2) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 25) ↦ ‖z - (ce2Sign i * y) • ones25‖ ^ 2) =
          fun z ↦ ⟪z - (ce2Sign i * y) • ones25, z - (ce2Sign i * y) • ones25⟫ from
        funext fun z ↦ (real_inner_self_eq_norm_sq _).symm]
      exact hsub.inner ℝ hsub
    exact (contDiff_const.mul hsq).sub (contDiff_const.mul (innerSL ℝ ones25).contDiff)
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ by
      rw [show ce2Grad y i z₁ t - ce2Grad y i z₂ t = z₁ - z₂ by simp only [ce2Grad]; abel,
        one_mul]⟩
    rw [show (fun w ↦ ce2Cost y i w t) =
        fun w ↦ (1 / 2 : ℝ) * ‖w - (ce2Sign i * y) • ones25‖ ^ 2 -
          ⟪(ce2Sign i * t) • ones25, w⟫ from funext fun w ↦ by
      simp only [ce2Cost, inner_smul_left, RCLike.conj_to_real]]
    exact hasFDerivAt_quad_sub_inner ((ce2Sign i * y) • ones25) ((ce2Sign i * t) • ones25) z
  · intro z
    rw [hasDerivAt_iff_hasFDerivAt]
    rw [show (fun τ : ℝ ↦ ce2Grad y i z τ) =
        fun τ ↦ (z - (ce2Sign i * y) • ones25) +
          ContinuousLinearMap.toSpanSingleton ℝ (ce2GradTime i z t) τ from funext fun τ ↦ by
      simp only [ce2Grad, ce2GradTime, ContinuousLinearMap.toSpanSingleton_apply, smul_neg,
        ← sub_eq_add_neg, mul_comm (ce2Sign i) τ, mul_smul]]
    exact ((ContinuousLinearMap.toSpanSingleton ℝ (ce2GradTime i z t)).hasFDerivAt).const_add _

private lemma isGlobalOptTimeVarying_ce2 (y : ℝ) :
    IsGlobalOptTimeVarying (ce2Cost y) (fun _ ↦ 0) := by
  rw [isGlobalOptTimeVarying_iff]
  intro t _ z
  simp only [Fin.sum_univ_two, ce2Cost, ce2Sign_zero, ce2Sign_one, one_mul, neg_smul,
    sub_neg_eq_add, neg_mul, inner_zero_right, mul_zero, sub_zero, zero_sub, norm_neg]
  nlinarith [norm_add_sq_real z (y • ones25), norm_sub_sq_real z (y • ones25), sq_nonneg ‖z‖]

private lemma ce2_alg2Couplings {y : ℝ} (hy : 0 < y) (t : ℝ) (i : Fin 2) :
    alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j t) i =
      (ce2Sign i * (1 / 5 : ℝ)) • ones25 ∧
    (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) •
      alg2SigCoupling complete2Matrix (1 / 4) (fun j ↦ ce2Traj y j t) i =
      (ce2Sign i * ce2BalanceFunc y) • ones25 := by
  have hnorm : ‖(2 * y) • ones25‖ = 10 * y := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * y), norm_ones25]; ring
  have hne : (2 * y) • ones25 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
  have hsgn01 : sgnNorm ((2 * y) • ones25) = (1 / 5 : ℝ) • ones25 := by
    rw [sgnNorm_of_ne_zero hne, hnorm, smul_smul]; congr 1; field_simp [hy.ne']; ring
  have hsig01 : sigNorm (1 - 2 * (1 / 4 : ℝ)) ((2 * y) • ones25) =
      ((2 * 5 * y) ^ (1 - 2 * (1 / 4 : ℝ)) / 5) • ones25 := by
    rw [sigNorm_of_ne_zero _ hne, hnorm, hsgn01, smul_smul]; congr 1; ring_nf
  have hsq : ‖(2 * y) • ones25‖ ^ 2 = 4 * 25 * y ^ 2 := by rw [hnorm]; ring
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  revert i; rw [Fin.forall_fin_two]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [alg2SgnCoupling_def]
    simp only [Fin.sum_univ_two, complete2Matrix_apply, h01, ite_true, ite_false, zero_smul,
      one_smul, zero_add, ce2Traj, ce2Sign_zero, ce2Sign_one, one_mul, neg_one_mul, neg_smul,
      sub_neg_eq_add]
    rw [show y • ones25 + y • ones25 = (2 * y) • ones25 by module]; exact hsgn01
  · rw [alg2SigCoupling_def, ce2BalanceFunc_def]
    simp only [Fin.sum_univ_two, complete2Matrix_apply, h01, ite_true, ite_false, sub_self,
      sigNorm_zero, smul_zero, zero_add, one_mul, Real.one_rpow, mul_one, ce2Traj, ce2Sign_zero,
      ce2Sign_one, neg_one_mul, neg_smul, sub_neg_eq_add]
    rw [show y • ones25 + y • ones25 = (2 * y) • ones25 by module, hsq, hsig01, smul_smul,
      smul_smul]
    congr 1; ring
  · rw [alg2SgnCoupling_def]
    simp only [Fin.sum_univ_two, complete2Matrix_apply, h10, ite_true, ite_false, zero_smul,
      one_smul, add_zero, ce2Traj, ce2Sign_zero, ce2Sign_one, one_mul, neg_one_mul, neg_smul]
    rw [show -(y • ones25) - y • ones25 = -((2 * y) • ones25) by module, sgnNorm_neg, hsgn01]
  · rw [alg2SigCoupling_def, ce2BalanceFunc_def]
    simp only [Fin.sum_univ_two, complete2Matrix_apply, h10, ite_true, ite_false, sub_self,
      sigNorm_zero, smul_zero, add_zero, one_mul, Real.one_rpow, mul_one, ce2Traj, ce2Sign_zero,
      ce2Sign_one, neg_one_mul, neg_smul]
    rw [show -(y • ones25) - y • ones25 = -((2 * y) • ones25) by module, norm_neg, hsq,
      sigNorm_neg, hsig01, smul_neg, smul_neg, smul_smul, smul_smul]
    congr 2; ring

private lemma ce2_classical_and_filippov {y : ℝ} (hy : 0 < y) (hbal : ce2BalanceFunc y = 1 / 5) :
    IsAlg2ClassicalSol complete2Matrix (ce2Grad y) ce2GradTime
      (fun _ ↦ ContinuousLinearMap.id ℝ _) (1 / 2) (1 / 4) 1 (1 / 8) 4 (ce2Traj y) (fun _ _ ↦ 0) ∧
    IsAlg2FilippovSol complete2Matrix (ce2Grad y) ce2GradTime
      (fun _ ↦ ContinuousLinearMap.id ℝ _) (1 / 2) (1 / 4) 1 (1 / 8) 4
      (ce2Traj y) (fun _ _ ↦ 0) := by
  have hsum_coup : ∀ t : ℝ, ∀ i : Fin 2,
      (4 : ℝ) • alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j t) i +
        (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) •
          alg2SigCoupling complete2Matrix (1 / 4) (fun j ↦ ce2Traj y j t) i =
        ce2Sign i • ones25 := fun t i ↦ by
    obtain ⟨hs, hg⟩ := ce2_alg2Couplings hy t i
    rw [hs, hg, hbal, smul_smul, ← add_smul]; congr 1; ring
  have hint_eq : ∀ i : Fin 2, ∀ t : ℝ,
      (0 : EuclideanSpace ℝ (Fin 25)) =
        ce2Grad y i (ce2Traj y i t) t +
          ∫ τ in (0 : ℝ)..t,
            ((4 : ℝ) • alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j τ) i +
              (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) •
                alg2SigCoupling complete2Matrix (1 / 4) (fun j ↦ ce2Traj y j τ) i) := fun i t ↦ by
    rw [show (fun τ : ℝ ↦
        (4 : ℝ) • alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j τ) i +
          (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) •
            alg2SigCoupling complete2Matrix (1 / 4) (fun j ↦ ce2Traj y j τ) i) =
        fun _ ↦ ce2Sign i • ones25 from funext fun τ ↦ hsum_coup τ i,
      intervalIntegral.integral_const, sub_zero]
    simp only [ce2Grad, ce2Traj, sub_self, zero_sub, mul_comm (ce2Sign i) t, mul_smul,
      neg_add_cancel]
  have hrhs_zero : ∀ i : Fin 2, ∀ t : ℝ,
      -(algSlidingTerm (1 / 2) (1 / 4) 1 (0 : EuclideanSpace ℝ (Fin 25)) +
        (2 * (1 / 8 : ℝ) / ((1 / 4 : ℝ) * (1 - 1 / 2) * 1)) •
          alg2SigCoupling complete2Matrix (1 / 4) (fun j ↦ ce2Traj y j t) i +
        (4 : ℝ) • alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j t) i +
        ce2GradTime i (ce2Traj y i t) t) = 0 := fun i t ↦ by
    rw [algSlidingTerm_zero, zero_add, add_comm ((2 * (1 / 8 : ℝ) / _) • _), hsum_coup t i]
    simp [ce2GradTime]
  have hsgn_sum : ∀ i : Fin 2, ∀ τ : ℝ,
      ∑ j : Fin 2, complete2Matrix i j • sgnNorm (ce2Traj y i τ - ce2Traj y j τ) =
        alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j τ) i :=
    fun i τ ↦ (alg2SgnCoupling_def complete2Matrix (fun j ↦ ce2Traj y j τ) i).symm
  have hsgn_int : ∀ i : Fin 2, ∀ T : ℝ,
      IntervalIntegrable (fun τ ↦ alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j τ) i)
        volume 0 T := fun i _ ↦ by
    rw [show (fun τ : ℝ ↦ alg2SgnCoupling complete2Matrix (fun j ↦ ce2Traj y j τ) i) =
        fun _ ↦ (ce2Sign i * (1 / 5 : ℝ)) • ones25 from
      funext fun τ ↦ (ce2_alg2Couplings hy τ i).1]
    exact intervalIntegrable_const
  constructor
  · rw [isAlg2ClassicalSol_def]
    exact ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun i T _ ↦ hsgn_int i T,
      fun i t _ ↦ hint_eq i t,
      fun i t _ ↦ ⟨0, hasDerivAt_const t _, by rw [ContinuousLinearMap.id_apply, hrhs_zero i t]⟩⟩
  · rw [isAlg2FilippovSol_def]
    refine ⟨fun i j t ↦ sgnNorm (ce2Traj y i t - ce2Traj y j t),
      fun i j t _ ↦ ⟨sgnNorm_mem_unitBallSgn _, by dsimp only; rw [← neg_sub, sgnNorm_neg]⟩,
      fun i _ _ ↦ (LipschitzWith.const
        ((ce2Sign i * y) • ones25)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun i T _ ↦ by simp_rw [hsgn_sum i]; exact hsgn_int i T,
      fun i t _ ↦ by simp_rw [hsgn_sum i]; exact hint_eq i t,
      fun i _ _ ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [hsgn_sum i t, hrhs_zero i t, ContinuousLinearMap.id_apply]
        exact (hasDerivAt_const t _).deriv⟩

/-- Full counterexample to Theorem 2 of
`arXiv:2412.16163v2`. On the two-node complete graph `K_2` (`E = 1`, `\kappa(1, p) = 1`,
`\lambda_2 = 2`, `\underline{a} = 1`) in dimension `n = 25`, all graph, cost, identical-Hessian,
and parameter hypotheses of Theorem 2 hold with equality in both `c = \bar{\Psi} / (4 \lambda_2)`
and `\mu = 2 N \omega \bar{\Psi} / (\underline{a} \underline{\psi})`, yet there exists a constant
trajectory that is simultaneously a classical (`IsAlg2ClassicalSol`) and Filippov
(`IsAlg2FilippovSol`) solution while remaining at constant positive distance `δ > 0` from the
unique global minimizer `x^*(t) = 0` for all `t`, failing predefined-time, approximate, and
asymptotic convergence. -/
theorem counterexample_theorem_PT_Algorithm_time_varying :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 25) → ℝ → ℝ)
      (g gt : Fin 2 → EuclideanSpace ℝ (Fin 25) → ℝ → EuclideanSpace ℝ (Fin 25))
      (H : ℝ → EuclideanSpace ℝ (Fin 25) →L[ℝ] EuclideanSpace ℝ (Fin 25))
      (ψ Ψ : Fin 2 → ℝ) (ω η p Tm c μ : ℝ)
      (xStar : ℝ → EuclideanSpace ℝ (Fin 25))
      (x s : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 25)),
      IsUndirectedConnectedWeight A ∧
      A.algebraicConnectivity = 2 ∧
      minPosWeight A = 1 ∧
      undirectedEdgeCount A = 1 ∧
      kappaFactor (undirectedEdgeCount A) p = 1 ∧
      IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω ∧
      IsGlobalOptTimeVarying f xStar ∧
      0 < η ∧ η < 1 ∧ 0 < p ∧ p < 1 / 2 ∧ 0 < Tm ∧
      maxParam Ψ / (4 * A.algebraicConnectivity) ≤ c ∧
      kappaFactor (undirectedEdgeCount A) p *
        (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c ∧
      2 * (2 : ℝ) * ω * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ ∧
      IsAlg2ClassicalSol A g gt H η p Tm c μ x s ∧
      IsAlg2FilippovSol A g gt H η p Tm c μ x s ∧
      (∃ δ > (0 : ℝ), ∀ t : ℝ, ‖x 0 t - xStar t‖ = δ) ∧
      ¬ AchievesPredefinedTimeOpt x xStar Tm ∧
      ¬ Tendsto (fun t ↦ ‖x 0 t - xStar t‖) atTop (𝓝 0) ∧
      ∀ ε : ℝ, ¬ AchievesPredefinedTimeApproxOpt x xStar Tm ε := by
  obtain ⟨y, hy_pos, _, hy_bal⟩ := exists_ce2_equilibrium
  have hmaxΨ : maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) 0)
  have hminψ : minParam (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (minParam_le (fun _ : Fin 2 ↦ (1 : ℝ)) 0) (le_minParam fun _ ↦ le_rfl)
  have hdist : ∀ t : ℝ, ‖ce2Traj y 0 t - (0 : EuclideanSpace ℝ (Fin 25))‖ = 5 * y := fun t ↦ by
    simp only [ce2Traj, ce2Sign_zero, one_mul, sub_zero, norm_smul, Real.norm_of_nonneg hy_pos.le,
      norm_ones25]; ring
  have hnot_lim : ¬ Tendsto (fun t ↦ ‖ce2Traj y 0 t - (0 : EuclideanSpace ℝ (Fin 25))‖)
      atTop (𝓝 0) := fun hlim ↦ by
    have hconst : Tendsto (fun t : ℝ ↦ ‖ce2Traj y 0 t - (0 : EuclideanSpace ℝ (Fin 25))‖)
        atTop (𝓝 (5 * y)) := by simp_rw [hdist]; exact tendsto_const_nhds
    linarith [tendsto_nhds_unique hconst hlim]
  have hnot_pt : ¬ AchievesPredefinedTimeOpt (ce2Traj y) (fun _ ↦ 0) 1 := fun hpt ↦ by
    rw [achievesPredefinedTimeOpt_iff] at hpt
    have hzero := (hpt 0).2 2 (by norm_num)
    rw [hdist 2] at hzero; linarith
  have hnot_approx : ∀ ε : ℝ, ¬ AchievesPredefinedTimeApproxOpt (ce2Traj y) (fun _ ↦ 0) 1 ε :=
    fun ε happrox ↦ hnot_lim ((achievesPredefinedTimeApproxOpt_iff.mp happrox) 0).2.2
  obtain ⟨hclass, hfil⟩ := ce2_classical_and_filippov hy_pos hy_bal
  refine ⟨complete2Matrix, ce2Cost y, ce2Grad y, ce2GradTime,
    fun _ ↦ ContinuousLinearMap.id ℝ _, fun _ ↦ 1, fun _ ↦ 1,
    1, 1 / 2, 1 / 4, 1, 1 / 8, 4, fun _ ↦ 0, ce2Traj y, fun _ _ ↦ 0,
    isUndirectedConnectedWeight_complete2Matrix, algebraicConnectivity_complete2Matrix,
    minPosWeight_complete2Matrix, undirectedEdgeCount_complete2Matrix,
    by rw [undirectedEdgeCount_complete2Matrix, kappaFactor_one],
    isIdenticalHessianTimeVaryingCost_ce2 y, isGlobalOptTimeVarying_ce2 y,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hmaxΨ, algebraicConnectivity_complete2Matrix]; norm_num,
    by rw [undirectedEdgeCount_complete2Matrix, kappaFactor_one, hmaxΨ,
      algebraicConnectivity_complete2Matrix]; norm_num,
    by rw [hmaxΨ, minPosWeight_complete2Matrix, hminψ]; norm_num,
    hclass, hfil, ⟨5 * y, by linarith, hdist⟩, hnot_pt, hnot_lim, hnot_approx⟩

end Counterexample

end Papers.arxiv_2412_16163
