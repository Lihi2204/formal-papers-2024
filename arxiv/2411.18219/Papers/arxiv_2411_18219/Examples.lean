/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18219.Oracles
public import Papers.arxiv_2411_18219.Dissipativity
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples and Numerical Verification for Open Optimization Algorithms

This module formalizes the motivating examples and Section 6 numerical study from Jaap Eising
and Florian Dörfler, *"On analysis of open optimization algorithms"* (`arXiv:2411.18219`):

1. **Example 1**: Nesterov's accelerated gradient method written as
   a closed discrete-time linear system (`nesterovClosedSystem`, `nesterovClosedSystem1D`)
   together with explicit coordinate recurrences.
2. **Example 2 (Illustrative example)**: Scalar closed-loop interconnection of an unstable plant
   `ξ_{k+1} = -ξ_k + ν_k` (`ex2Plant`) with a gradient-descent controller, proving Schur
   stability of the idealized loop iff `0 < K < 2` (`ex2_idealized_isSchurStable_iff`), Schur
   stability of the frozen-state algorithm iff `0 < η < 2` (`ex2_frozen_alg_isSchurStable_iff`),
   instability of the coupled closed loop for all `0 < K, η < 2`
   (`ex2ClosedLoopMatrix_not_isSchurStable_of_Ioo`), and Schur stability at `(K, η) = (3, -1/2)`
   (`ex2ClosedLoopMatrix_isSchurStable_witness`).
3. **Example 3**: Open Nesterov system subject to gradient noise
   `d_k` (`openNesterovSystem`, `openNesterovSystem1D`) and trajectory equivalence with the
   noise-corrupted gradient `d_k + φ(y_k)`.
4. **Section 6 (Numerical example, Table 1)**: Parameterized 2-state open optimization
   algorithms (`sec6OpenAlgSystem`), all seven parameter families (`GD`, `GDL`, `GD10L`, `HB`,
   `FG`, `TM`, `RM`), cocoercive-sector supply certificate (`sec6_oracle_cocoercive_supply`),
   the 2-state linear plant and small-gain threshold (`sec6Plant`,
   `sec6Plant_smallGain_threshold`), and a concrete positive-semidefinite LMI witness for `GDL`
   applied to a quadratic potential (`sec6_GDL_l2Gain_LMI_witness`).

## Main declarations

* **Example 1**: `nesterovClosedSystem`, `nesterovClosedSystem_isTrajectory_iff`,
  `nesterovClosedSystem1D`, `nesterovClosedSystem1D_isTrajectory_iff`,
  `nesterovClosedSystem_one_eq`.
* **Example 2**: `ex2Plant`, `ex2_idealized_isSchurStable_iff`,
  `ex2_frozen_alg_isSchurStable_iff`, `ex2ClosedLoopMatrix`,
  `ex2ClosedLoopMatrix_not_isSchurStable_of_Ioo`, `ex2ClosedLoopMatrix_isSchurStable_witness`.
* **Example 3**: `openNesterovSystem`, `openNesterovSystem1D`,
  `openNesterovSystem_trajectory_eq`, `openNesterovSystem1D_trajectory_eq`.
* **Section 6**: `sec6OpenAlgSystem`, `sec6GDParams`, `sec6GDLParams`, `sec6GD10LParams`,
  `sec6HBParams`, `sec6FGParams`, `sec6TMParams`, `sec6RMParams`, `sec6RMDefaultR`,
  `sec6_oracle_cocoercive_supply`, `sec6Plant`, `sec6Plant_smallGain_threshold`,
  `sec6QuadPotential`, `sec6_GDL_l2Gain_LMI_witness`,
  `sec6_GDL_quadPotential_isExpIncrementallyDissipative`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 2 (`\label{ex:closed loop}`, lines 226–234): `nesterovClosedSystem`,
  `nesterovClosedSystem1D`, `nesterovClosedSystem_isTrajectory_iff`,
  `nesterovClosedSystem1D_isTrajectory_iff`.
* Section 3.1 (Illustrative example, lines 293–303): `ex2Plant`,
  `ex2_idealized_isSchurStable_iff`, `ex2_frozen_alg_isSchurStable_iff`,
  `ex2ClosedLoopMatrix`, `ex2ClosedLoopMatrix_not_isSchurStable_of_Ioo`,
  `ex2ClosedLoopMatrix_isSchurStable_witness`.
* Section 3.2 (`\label{ex:open nesterov 1}`, lines 310–319): `openNesterovSystem`,
  `openNesterovSystem1D`, `openNesterovSystem_trajectory_eq`.
* Section 6 (lines 550–608, Table 1): `sec6OpenAlgSystem`, `sec6GDParams`, `sec6GDLParams`,
  `sec6GD10LParams`, `sec6HBParams`, `sec6FGParams`, `sec6TMParams`, `sec6RMParams`,
  `sec6RMDefaultR`, `sec6_oracle_cocoercive_supply`, `sec6Plant`,
  `sec6Plant_smallGain_threshold`, `sec6_GDL_l2Gain_LMI_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_18219

open Matrix Filter
open scoped Topology InnerProductSpace

/-! ### Example 1: Nesterov acceleration as a closed linear system -/

section ExampleOne

/-- Nesterov's accelerated gradient method on `ℝ^q` written as a `ClosedLinearSystem` of state
dimension `q + q`, driven by `u_k = ∇c(y_k)`. -/
noncomputable def nesterovClosedSystem (q : ℕ) (β η : ℝ) : ClosedLinearSystem (q + q) q q where
  A := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((1 + β) • (1 : Matrix (Fin q) (Fin q) ℝ))
      ((-β) • (1 : Matrix (Fin q) (Fin q) ℝ))
      (1 : Matrix (Fin q) (Fin q) ℝ) 0)
  B := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin q))
    (Matrix.fromRows ((-η) • (1 : Matrix (Fin q) (Fin q) ℝ)) 0)
  C := Matrix.reindex (Equiv.refl (Fin q)) finSumFinEquiv
    (Matrix.fromCols ((1 + β) • (1 : Matrix (Fin q) (Fin q) ℝ))
      ((-β) • (1 : Matrix (Fin q) (Fin q) ℝ)))
  D := 0

@[simp]
theorem nesterovClosedSystem_D (q : ℕ) (β η : ℝ) :
    (nesterovClosedSystem q β η).D = 0 := by
  unfold nesterovClosedSystem
  rfl

private lemma nesterovClosedSystem_mulVec_inl {q : ℕ} (β η : ℝ)
    (x : Fin (q + q) → ℝ) (u : Fin q → ℝ) (i : Fin q) :
    ((nesterovClosedSystem q β η).A *ᵥ x + (nesterovClosedSystem q β η).B *ᵥ u)
      (finSumFinEquiv (Sum.inl i)) =
    (1 + β) * x (finSumFinEquiv (Sum.inl i)) -
      β * x (finSumFinEquiv (Sum.inr i)) - η * u i := by
  simp only [nesterovClosedSystem, Pi.add_apply, mulVec, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma nesterovClosedSystem_mulVec_inr {q : ℕ} (β η : ℝ)
    (x : Fin (q + q) → ℝ) (u : Fin q → ℝ) (i : Fin q) :
    ((nesterovClosedSystem q β η).A *ᵥ x + (nesterovClosedSystem q β η).B *ᵥ u)
      (finSumFinEquiv (Sum.inr i)) =
    x (finSumFinEquiv (Sum.inl i)) := by
  simp only [nesterovClosedSystem, Pi.add_apply, mulVec, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr, Matrix.zero_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero]

private lemma nesterovClosedSystem_out {q : ℕ} (β η : ℝ)
    (x : Fin (q + q) → ℝ) (u : Fin q → ℝ) (i : Fin q) :
    ((nesterovClosedSystem q β η).C *ᵥ x + (nesterovClosedSystem q β η).D *ᵥ u) i =
    (1 + β) * x (finSumFinEquiv (Sum.inl i)) - β * x (finSumFinEquiv (Sum.inr i)) := by
  simp only [nesterovClosedSystem, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
    mulVec, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Coordinate-level recurrence characterization of trajectories of `nesterovClosedSystem`. -/
theorem nesterovClosedSystem_isTrajectory_iff {q : ℕ} (β η : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin (q + q)))
    (u : ℕ → EuclideanSpace ℝ (Fin q)) (y : ℕ → EuclideanSpace ℝ (Fin q)) :
    (nesterovClosedSystem q β η).IsTrajectory x u y ↔
      ∀ k : ℕ, ∀ i : Fin q,
        (x (k + 1)).ofLp (finSumFinEquiv (Sum.inl i)) =
          (1 + β) * (x k).ofLp (finSumFinEquiv (Sum.inl i)) -
            β * (x k).ofLp (finSumFinEquiv (Sum.inr i)) - η * (u k).ofLp i ∧
        (x (k + 1)).ofLp (finSumFinEquiv (Sum.inr i)) =
          (x k).ofLp (finSumFinEquiv (Sum.inl i)) ∧
        (y k).ofLp i =
          (1 + β) * (x k).ofLp (finSumFinEquiv (Sum.inl i)) -
            β * (x k).ofLp (finSumFinEquiv (Sum.inr i)) := by
  rw [ClosedLinearSystem.isTrajectory_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨hx, hy⟩ i
    refine ⟨?_, ?_, ?_⟩
    · rw [congrFun hx (finSumFinEquiv (Sum.inl i)), nesterovClosedSystem_mulVec_inl]
    · rw [congrFun hx (finSumFinEquiv (Sum.inr i)), nesterovClosedSystem_mulVec_inr]
    · rw [congrFun hy i, nesterovClosedSystem_out]
  · intro h
    refine ⟨funext fun idx ↦ ?_, funext fun i ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      rcases s with i | i
      · rw [(h i).1, nesterovClosedSystem_mulVec_inl]
      · rw [(h i).2.1, nesterovClosedSystem_mulVec_inr]
    · rw [(h i).2.2, nesterovClosedSystem_out]

/-- Scalar (`q = 1`) Nesterov closed-loop linear system with explicit
`2 × 2` system matrices `A = !![1 + β, -β; 1, 0]`, `B = !![-η; 0]`, `C = !![1 + β, -β]`,
`D = 0`. -/
@[expose] def nesterovClosedSystem1D (β η : ℝ) : ClosedLinearSystem 2 1 1 where
  A := !![1 + β, -β; 1, 0]
  B := !![-η; 0]
  C := !![1 + β, -β]
  D := 0

@[simp]
theorem nesterovClosedSystem1D_A (β η : ℝ) :
    (nesterovClosedSystem1D β η).A = !![1 + β, -β; 1, 0] := rfl

@[simp]
theorem nesterovClosedSystem1D_B (β η : ℝ) :
    (nesterovClosedSystem1D β η).B = !![-η; 0] := rfl

@[simp]
theorem nesterovClosedSystem1D_C (β η : ℝ) :
    (nesterovClosedSystem1D β η).C = !![1 + β, -β] := rfl

@[simp]
theorem nesterovClosedSystem1D_D (β η : ℝ) :
    (nesterovClosedSystem1D β η).D = 0 := rfl

/-- Explicit scalar recurrence characterization of `nesterovClosedSystem1D`. -/
theorem nesterovClosedSystem1D_isTrajectory_iff (β η : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2))
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (y : ℕ → EuclideanSpace ℝ (Fin 1)) :
    (nesterovClosedSystem1D β η).IsTrajectory x u y ↔
      ∀ k : ℕ,
        (x (k + 1)).ofLp 0 =
          (1 + β) * (x k).ofLp 0 - β * (x k).ofLp 1 - η * (u k).ofLp 0 ∧
        (x (k + 1)).ofLp 1 = (x k).ofLp 0 ∧
        (y k).ofLp 0 = (1 + β) * (x k).ofLp 0 - β * (x k).ofLp 1 := by
  rw [ClosedLinearSystem.isTrajectory_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨hx, hy⟩
    have hx0 := congrFun hx 0
    have hx1 := congrFun hx 1
    have hy0 := congrFun hy 0
    simp only [nesterovClosedSystem1D_A, nesterovClosedSystem1D_B, nesterovClosedSystem1D_C,
      nesterovClosedSystem1D_D, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1 hy0
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hy0⟩
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · fin_cases i
      · simp only [nesterovClosedSystem1D_A, nesterovClosedSystem1D_B, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      · simp only [nesterovClosedSystem1D_A, nesterovClosedSystem1D_B, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    · fin_cases j
      simp only [nesterovClosedSystem1D_C, nesterovClosedSystem1D_D, Pi.add_apply,
        Matrix.zero_mulVec, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith

/-- For `q = 1`, `nesterovClosedSystem 1 β η` agrees with `nesterovClosedSystem1D β η`. -/
theorem nesterovClosedSystem_one_eq (β η : ℝ) :
    nesterovClosedSystem 1 β η = nesterovClosedSystem1D β η := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [nesterovClosedSystem, nesterovClosedSystem1D, finSumFinEquiv, Fin.addCases]

end ExampleOne

/-! ### Example 2: Scalar closed-loop optimization and loss of stability -/

section ExampleTwo

/-- Scalar linear plant `ξ_{k+1} = -ξ_k + ν_k`, `ζ_k = ξ_k` from Example 2 (Section 3.1). -/
def ex2Plant : NonlinearPlant 1 1 1 where
  f ξ ν := WithLp.toLp 2 ![-ξ.ofLp 0 + ν.ofLp 0]
  g ξ _ := ξ

/-- Trajectory characterization of `ex2Plant`. -/
theorem ex2Plant_isTrajectory_iff (ξ ν ζ : ℕ → EuclideanSpace ℝ (Fin 1)) :
    ex2Plant.IsTrajectory ξ ν ζ ↔
      ∀ k : ℕ,
        (ξ (k + 1)).ofLp 0 = -(ξ k).ofLp 0 + (ν k).ofLp 0 ∧
        (ζ k).ofLp 0 = (ξ k).ofLp 0 := by
  rw [NonlinearPlant.isTrajectory_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨hf, hg⟩
    exact ⟨congrFun (congrArg WithLp.ofLp hf) 0, congrFun (congrArg WithLp.ofLp hg) 0⟩
  · rintro ⟨hf, hg⟩
    refine ⟨WithLp.ofLp_injective 2 (funext fun i ↦ ?_),
      WithLp.ofLp_injective 2 (funext fun i ↦ ?_)⟩
    · fin_cases i; exact hf
    · fin_cases i; exact hg

private lemma abs_lt_one_of_tendsto_pow_zero {r : ℝ}
    (h : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0)) : |r| < 1 := by
  by_contra hle
  rw [not_lt] at hle
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_pow] at h1
  have hpow : (1 : ℝ) ≤ |r| ^ N := one_le_pow₀ hle
  linarith

/-- The idealized scalar closed loop `ξ_{k+1} = (K - 1) ξ_k` is Schur stable if and only if
`0 < K < 2`. -/
theorem ex2_idealized_isSchurStable_iff (K : ℝ) :
    ((K - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSchurStable ↔ 0 < K ∧ K < 2 := by
  constructor
  · intro h
    rw [Matrix.isSchurStable_iff] at h
    have hentry : Tendsto (fun k : ℕ ↦ (((K - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0)
        atTop (𝓝 0) :=
      ((continuous_apply 0).tendsto 0).comp (((continuous_apply 0).tendsto 0).comp h)
    have hpow : Tendsto (fun k : ℕ ↦ (K - 1) ^ k) atTop (𝓝 0) := by
      refine hentry.congr fun k ↦ ?_
      simp [smul_pow]
    have habs := abs_lt_one_of_tendsto_pow_zero hpow
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hK₀, hK₂⟩
    exact Matrix.isSchurStable_smul_one (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- For constant state `ξ`, the gradient-descent update `ν_{k+1} = (1 - η) ν_k + η K ξ` has
transition matrix `1 - η`, which is Schur stable if and only if `0 < η < 2`. -/
theorem ex2_frozen_alg_isSchurStable_iff (η : ℝ) :
    ((1 - η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSchurStable ↔ 0 < η ∧ η < 2 := by
  constructor
  · intro h
    rw [Matrix.isSchurStable_iff] at h
    have hentry : Tendsto (fun k : ℕ ↦ (((1 - η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0)
        atTop (𝓝 0) :=
      ((continuous_apply 0).tendsto 0).comp (((continuous_apply 0).tendsto 0).comp h)
    have hpow : Tendsto (fun k : ℕ ↦ (1 - η) ^ k) atTop (𝓝 0) := by
      refine hentry.congr fun k ↦ ?_
      simp [smul_pow]
    have habs := abs_lt_one_of_tendsto_pow_zero hpow
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hη₀, hη₂⟩
    exact Matrix.isSchurStable_smul_one (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Coupled closed-loop state matrix `!![-1, 1; η * K, 1 - η]` for `(ξ_k, ν_k)` in Example 2. -/
@[expose] def ex2ClosedLoopMatrix (K η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 1; η * K, 1 - η]

/-- Defining formula for `ex2ClosedLoopMatrix`. -/
theorem ex2ClosedLoopMatrix_def (K η : ℝ) :
    ex2ClosedLoopMatrix K η = !![-1, 1; η * K, 1 - η] := rfl

private lemma ex2ClosedLoopMatrix_mulVec_eigenvector {K η lam : ℝ}
    (hroot : lam ^ 2 + η * lam + (η - 1 - η * K) = 0) :
    ex2ClosedLoopMatrix K η *ᵥ ![-1, -(lam + 1)] = lam • ![-1, -(lam + 1)] := by
  ext i
  fin_cases i
  · simp only [ex2ClosedLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [ex2ClosedLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    linarith

private lemma ex2ClosedLoopMatrix_pow_mulVec_eigenvector {K η lam : ℝ}
    (hroot : lam ^ 2 + η * lam + (η - 1 - η * K) = 0) (k : ℕ) :
    (ex2ClosedLoopMatrix K η ^ k) *ᵥ ![-1, -(lam + 1)] = (lam ^ k) • ![-1, -(lam + 1)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (ex2ClosedLoopMatrix K η ^ (k + 1)) *ᵥ ![-1, -(lam + 1)]
        = ex2ClosedLoopMatrix K η *ᵥ ((ex2ClosedLoopMatrix K η ^ k) *ᵥ ![-1, -(lam + 1)]) := by
          rw [pow_succ', Matrix.mulVec_mulVec]
      _ = ex2ClosedLoopMatrix K η *ᵥ ((lam ^ k) • ![-1, -(lam + 1)]) := by rw [ih]
      _ = (lam ^ k) • (ex2ClosedLoopMatrix K η *ᵥ ![-1, -(lam + 1)]) := by
          rw [Matrix.mulVec_smul]
      _ = (lam ^ k) • (lam • ![-1, -(lam + 1)]) := by
          rw [ex2ClosedLoopMatrix_mulVec_eigenvector hroot]
      _ = (lam ^ (k + 1)) • ![-1, -(lam + 1)] := by
          rw [smul_smul, pow_succ]

/-- For every `0 < K < 2` and `0 < η < 2` (even when `0 < η`), `ex2ClosedLoopMatrix K η` has a
real eigenvalue `lam < -1` and is therefore not Schur stable. -/
theorem ex2ClosedLoopMatrix_not_isSchurStable_of_Ioo {K η : ℝ}
    (hK₀ : 0 < K) (_hK₂ : K < 2) (hη₀ : 0 < η) (_hη₂ : η < 2) :
    ¬ (ex2ClosedLoopMatrix K η).IsSchurStable := by
  intro hstab
  let p : ℝ → ℝ := fun t ↦ t ^ 2 + η * t + (η - 1 - η * K)
  let a : ℝ := -(2 + η + η * K)
  have ha_le : a ≤ -1 := by
    have : 0 < η * K := mul_pos hη₀ hK₀
    linarith [show a = -(2 + η + η * K) from rfl]
  have hpa : 0 ≤ p a := by
    have hid : p a = 3 + 3 * η + 3 * η * K + η ^ 2 * K + η ^ 2 * K ^ 2 := by
      simp only [p, a]
      ring
    rw [hid]
    positivity
  have hpm1 : p (-1) < 0 := by
    have hid : p (-1) = -(η * K) := by
      simp only [p]
      ring
    rw [hid]
    have : 0 < η * K := mul_pos hη₀ hK₀
    linarith
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc' ha_le (by fun_prop : Continuous p).continuousOn ⟨hpm1.le, hpa⟩
  have hlam_lt : lam < -1 := by
    refine lt_of_le_of_ne hlam_mem.2 fun heq ↦ ?_
    rw [heq] at hlam_root
    linarith
  rw [Matrix.isSchurStable_iff] at hstab
  have h00 : Tendsto (fun k : ℕ ↦ (ex2ClosedLoopMatrix K η ^ k) 0 0) atTop (𝓝 0) :=
    ((continuous_apply 0).tendsto 0).comp (((continuous_apply 0).tendsto 0).comp hstab)
  have h01 : Tendsto (fun k : ℕ ↦ (ex2ClosedLoopMatrix K η ^ k) 0 1) atTop (𝓝 0) :=
    ((continuous_apply 1).tendsto 0).comp (((continuous_apply 0).tendsto 0).comp hstab)
  have hv0 : Tendsto (fun k : ℕ ↦ ((ex2ClosedLoopMatrix K η ^ k) *ᵥ ![-1, -(lam + 1)]) 0)
      atTop (𝓝 0) := by
    have hcomb := (h00.mul_const (-1 : ℝ)).add (h01.mul_const (-(lam + 1)))
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcomb
  have hpow : Tendsto (fun k : ℕ ↦ lam ^ k) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k : ℕ ↦ -(lam ^ k)) atTop (𝓝 0) := by
      refine hv0.congr fun k ↦ ?_
      rw [ex2ClosedLoopMatrix_pow_mulVec_eigenvector hlam_root k]
      simp
    simpa using hneg.neg
  have habs := abs_lt_one_of_tendsto_pow_zero hpow
  rw [abs_lt] at habs
  linarith

private lemma ex2ClosedLoopMatrix_witness_sq :
    ex2ClosedLoopMatrix 3 (-(1 / 2)) ^ 2 = (1 / 2 : ℝ) • ex2ClosedLoopMatrix 3 (-(1 / 2)) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2ClosedLoopMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex2ClosedLoopMatrix_witness_pow_succ (k : ℕ) :
    ex2ClosedLoopMatrix 3 (-(1 / 2)) ^ (k + 1) =
      ((1 / 2 : ℝ) ^ k) • ex2ClosedLoopMatrix 3 (-(1 / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ex2ClosedLoopMatrix 3 (-(1 / 2)) ^ (k + 2)
        = ex2ClosedLoopMatrix 3 (-(1 / 2)) ^ (k + 1) * ex2ClosedLoopMatrix 3 (-(1 / 2)) := by
          rw [pow_succ]
      _ = (((1 / 2 : ℝ) ^ k) • ex2ClosedLoopMatrix 3 (-(1 / 2))) *
            ex2ClosedLoopMatrix 3 (-(1 / 2)) := by rw [ih]
      _ = ((1 / 2 : ℝ) ^ k) • (ex2ClosedLoopMatrix 3 (-(1 / 2)) ^ 2) := by
          rw [Matrix.smul_mul, sq]
      _ = ((1 / 2 : ℝ) ^ k) • ((1 / 2 : ℝ) • ex2ClosedLoopMatrix 3 (-(1 / 2))) := by
          rw [ex2ClosedLoopMatrix_witness_sq]
      _ = ((1 / 2 : ℝ) ^ (k + 1)) • ex2ClosedLoopMatrix 3 (-(1 / 2)) := by
          rw [smul_smul, pow_succ]

/-- At `(K, η) = (3, -1/2)`, `ex2ClosedLoopMatrix 3 (-1/2)` is Schur stable even though neither
`0 < K < 2` nor `0 < η < 2` holds. -/
theorem ex2ClosedLoopMatrix_isSchurStable_witness :
    (ex2ClosedLoopMatrix 3 (-(1 / 2))).IsSchurStable ∧
      ¬ (0 < (3 : ℝ) ∧ (3 : ℝ) < 2) ∧
      ¬ (0 < -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < 2) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [Matrix.isSchurStable_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • ex2ClosedLoopMatrix 3 (-(1 / 2)))
      atTop (𝓝 ((0 : ℝ) • ex2ClosedLoopMatrix 3 (-(1 / 2)))) :=
    hgeom.smul_const _
  rw [zero_smul] at hlim
  exact hlim.congr fun k ↦ (ex2ClosedLoopMatrix_witness_pow_succ k).symm

end ExampleTwo

/-! ### Example 3: Open Nesterov with gradient noise -/

section ExampleThree

/-- Open Nesterov system on `ℝ^q` subject to additive gradient noise `d_k`, with `ū_k = d_k +
φ(y_k)` and `z_k = y_k`. -/
noncomputable def openNesterovSystem (q : ℕ) (β η : ℝ) : OpenLinearSystem (q + q) q q q q where
  A := (nesterovClosedSystem q β η).A
  B₁ := (nesterovClosedSystem q β η).B
  B₂ := (nesterovClosedSystem q β η).B
  C₁ := (nesterovClosedSystem q β η).C
  D₁₁ := 0
  D₁₂ := 0
  C₂ := (nesterovClosedSystem q β η).C
  D₂₁ := 0
  D₂₂ := 0

/-- Scalar (`q = 1`) open Nesterov system with gradient noise. -/
def openNesterovSystem1D (β η : ℝ) : OpenLinearSystem 2 1 1 1 1 where
  A := !![1 + β, -β; 1, 0]
  B₁ := !![-η; 0]
  B₂ := !![-η; 0]
  C₁ := !![1 + β, -β]
  D₁₁ := 0
  D₁₂ := 0
  C₂ := !![1 + β, -β]
  D₂₁ := 0
  D₂₂ := 0

/-- Along an open-algorithm trajectory of `openNesterovSystem q β η` interconnected with `φ`,
the state and oracle output `(x, y)` satisfy the `nesterovClosedSystem` trajectory equations
driven by the corrupted gradient `d_k + φ(y_k)`, and the external output satisfies `z_k = y_k`. -/
theorem openNesterovSystem_trajectory_eq {q : ℕ} (β η : ℝ)
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {x : ℕ → EuclideanSpace ℝ (Fin (q + q))}
    {u y d z : ℕ → EuclideanSpace ℝ (Fin q)}
    (htraj : (openNesterovSystem q β η).IsOpenAlgTrajectory φ x u y d z) :
    (nesterovClosedSystem q β η).IsTrajectory x (fun k ↦ d k + φ (y k)) y ∧
      ∀ k : ℕ, z k = y k := by
  rw [OpenLinearSystem.isOpenAlgTrajectory_iff, OpenLinearSystem.isTrajectory_iff] at htraj
  obtain ⟨hsys, horacle⟩ := htraj
  refine ⟨(nesterovClosedSystem q β η).isTrajectory_iff x (fun k ↦ d k + φ (y k)) y |>.mpr
    fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hx, hy, -⟩ := hsys k
    refine ⟨?_, ?_⟩
    · rw [hx, horacle k]
      simp only [openNesterovSystem, WithLp.ofLp_add, Matrix.mulVec_add]
      abel
    · rw [hy]
      simp [openNesterovSystem]
  · obtain ⟨-, hy, hz⟩ := hsys k
    apply WithLp.ofLp_injective 2
    rw [hz, hy]
    simp [openNesterovSystem]

/-- Explicit scalar trajectory equations for `openNesterovSystem1D β η`. -/
theorem openNesterovSystem1D_trajectory_eq (β η : ℝ)
    {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {u y d z : ℕ → EuclideanSpace ℝ (Fin 1)}
    (htraj : (openNesterovSystem1D β η).IsOpenAlgTrajectory φ x u y d z) :
    ∀ k : ℕ,
      (x (k + 1)).ofLp 0 =
        (1 + β) * (x k).ofLp 0 - β * (x k).ofLp 1 - η * (d k + φ (y k)).ofLp 0 ∧
      (x (k + 1)).ofLp 1 = (x k).ofLp 0 ∧
      (y k).ofLp 0 = (1 + β) * (x k).ofLp 0 - β * (x k).ofLp 1 ∧
      z k = y k := by
  rw [OpenLinearSystem.isOpenAlgTrajectory_iff, OpenLinearSystem.isTrajectory_iff] at htraj
  obtain ⟨hsys, horacle⟩ := htraj
  intro k
  obtain ⟨hx, hy, hz⟩ := hsys k
  have hx0 := congrFun hx 0
  have hx1 := congrFun hx 1
  have hy0 := congrFun hy 0
  have hz_eq : z k = y k := WithLp.ofLp_injective 2 (by rw [hz, hy]; rfl)
  simp only [openNesterovSystem1D, horacle k, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply,
    add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1 hy0
  refine ⟨?_, ?_, ?_, hz_eq⟩
  · simp only [WithLp.ofLp_add, Pi.add_apply]
    linarith
  · linarith
  · linarith

end ExampleThree

/-! ### Section 6: Parameterized algorithms, plant, and LMI witness (Table 1) -/

section SectionSix

/-- Section 6 parameterized 2-state scalar open optimization algorithm (`α, β, η`) with
`A = !![1 + β, -β; 1, 0]`, `B₁ = B₂ = !![-α; 0]`, `C₁ = C₂ = !![1 + η, -η]`, `D = 0`. -/
def sec6OpenAlgSystem (α β η : ℝ) : OpenLinearSystem 2 1 1 1 1 where
  A := !![1 + β, -β; 1, 0]
  B₁ := !![-α; 0]
  B₂ := !![-α; 0]
  C₁ := !![1 + η, -η]
  D₁₁ := 0
  D₁₂ := 0
  C₂ := !![1 + η, -η]
  D₂₁ := 0
  D₂₂ := 0

/-- Table 1 tuning `(α, β, η) = (2 / (L + m), 0, 0)` for Gradient Descent (`GD`). -/
noncomputable def sec6GDParams (m L : ℝ) : ℝ × ℝ × ℝ :=
  (2 / (L + m), 0, 0)

/-- Table 1 tuning `(α, β, η) = (1 / L, 0, 0)` for Gradient Descent (`GDL`). -/
noncomputable def sec6GDLParams (L : ℝ) : ℝ × ℝ × ℝ :=
  (1 / L, 0, 0)

/-- Table 1 tuning `(α, β, η) = (1 / (10 L), 0, 0)` for Gradient Descent (`GD10L`). -/
noncomputable def sec6GD10LParams (L : ℝ) : ℝ × ℝ × ℝ :=
  (1 / (10 * L), 0, 0)

/-- Table 1 tuning for Heavy Ball (`HB`). -/
noncomputable def sec6HBParams (m L : ℝ) : ℝ × ℝ × ℝ :=
  (4 / (Real.sqrt L + Real.sqrt m) ^ 2,
    ((Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)) ^ 2, 0)

/-- Table 1 tuning for Fast Gradient (`FG`). -/
noncomputable def sec6FGParams (m L : ℝ) : ℝ × ℝ × ℝ :=
  (1 / L,
    (Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m),
    (Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m))

/-- Table 1 tuning for Triple Momentum (`TM`). -/
noncomputable def sec6TMParams (m L : ℝ) : ℝ × ℝ × ℝ :=
  ((2 * Real.sqrt L - Real.sqrt m) / (L * Real.sqrt L),
    (Real.sqrt L - Real.sqrt m) ^ 2 / (L + Real.sqrt (m * L)),
    (Real.sqrt L - Real.sqrt m) ^ 2 / (2 * L - m + Real.sqrt (m * L)))

/-- Table 1 tuning for Robust Momentum (`RM`) parameterized by `r`. -/
noncomputable def sec6RMParams (m L r : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - r) ^ 2 * (1 + r) / m,
    L * r ^ 3 / (L - m),
    m * r ^ 3 / ((L - m) * (1 - r) ^ 2 * (1 + r)))

/-- Default midpoint parameter `r` in `[1 - √(m / L), 1 - m / L]` for Robust Momentum (`RM`). -/
noncomputable def sec6RMDefaultR (m L : ℝ) : ℝ :=
  ((1 - Real.sqrt (m / L)) + (1 - m / L)) / 2

/-- Section 6 cocoercive-sector quadratic supply bound for `gradient c` on `ℝ^1`. -/
theorem sec6_oracle_cocoercive_supply {m L : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    {c : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hc : StrongConvexOn Set.univ m c) (hdiff : Differentiable ℝ c)
    (hlip : LipschitzWith (Real.toNNReal L) (gradient c))
    (y₁ y₂ : EuclideanSpace ℝ (Fin 1)) :
    quadSupply (cocoerciveSectorSupplyMatrix 1 m L)
      (y₁ - y₂) (gradient c y₁ - gradient c y₂) ≤ 0 :=
  quadSupply_cocoerciveSectorSupplyMatrix_le_zero hm hL hc hdiff hlip y₁ y₂

/-- Section 6.1 linear plant `ξ_{k+1} = !![-0.9, 0.3; 0.2, 0.8] ξ_k + !![0; 1] ν_k`,
`ζ_k = !![1, 0] ξ_k + ν_k`. -/
noncomputable def sec6Plant : NonlinearPlant 2 1 1 where
  f ξ ν := WithLp.toLp 2
    ((!![-(9 / 10 : ℝ), 3 / 10; 1 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ.ofLp +
      (!![(0 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ν.ofLp)
  g ξ ν := WithLp.toLp 2
    ((!![(1 : ℝ), 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ ξ.ofLp +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ν.ofLp)

/-- With plant incremental `ℓ²`-gain bound `μ_p = 3.5001`, the small-gain threshold `1 / μ_p` is
strictly below `1`, so every algorithm gain bound `μ_o ≥ 1` violates `μ_p * μ_o ≤ 1`. -/
theorem sec6Plant_smallGain_threshold :
    1 / (35001 / 10000 : ℝ) < 1 ∧
      ∀ μ_o : ℝ, 1 ≤ μ_o → ¬ ((35001 / 10000 : ℝ) * μ_o ≤ 1) :=
  ⟨by norm_num, fun _ hμ ↦ by nlinarith⟩

/-- Concrete scalar quadratic potential `c(y) = (y 0)^2` on `EuclideanSpace ℝ (Fin 1)`, which is
`1`-strongly convex with `6`-Lipschitz gradient `∇c(y) = 2 y`. -/
def sec6QuadPotential (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (y.ofLp 0) ^ 2

private lemma sec6QuadPotential_eq_inner (y : EuclideanSpace ℝ (Fin 1)) :
    sec6QuadPotential y = ⟪y, y⟫_ℝ := by
  have h1 := quadForm_one y
  rw [quadForm_apply, ← real_inner_self_eq_norm_sq] at h1
  simp only [sec6QuadPotential, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one] at h1 ⊢
  linarith [sq (y.ofLp 0)]

private lemma sec6QuadPotential_hasFDerivAt (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt sec6QuadPotential (innerSL ℝ ((2 : ℝ) • y)) y := by
  have heq : sec6QuadPotential = fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪w, w⟫_ℝ :=
    funext sec6QuadPotential_eq_inner
  rw [heq]
  refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
  ext v
  simp [two_smul, real_inner_comm]

/-- `sec6QuadPotential` is `1`-strongly convex on `Set.univ`. -/
theorem sec6QuadPotential_strongConvexOn :
    StrongConvexOn Set.univ (1 : ℝ) sec6QuadPotential := by
  rw [strongConvexOn_iff_isStronglyMonotoneOperator_of_hasFDerivAt
    sec6QuadPotential_hasFDerivAt, isStronglyMonotoneOperator_iff]
  intro x y
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖x - y‖]

/-- `sec6QuadPotential` is Fréchet differentiable everywhere. -/
theorem sec6QuadPotential_differentiable : Differentiable ℝ sec6QuadPotential :=
  fun y ↦ (sec6QuadPotential_hasFDerivAt y).differentiableAt

/-- The gradient of `sec6QuadPotential` is `y ↦ 2 • y`. -/
theorem sec6QuadPotential_gradient :
    gradient sec6QuadPotential = fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • y :=
  funext fun y ↦ ((hasGradientAt_iff_hasFDerivAt).mpr (sec6QuadPotential_hasFDerivAt y)).gradient

/-- `gradient sec6QuadPotential` is `6`-Lipschitz (`L = 6`). -/
theorem sec6QuadPotential_lipschitzWith :
    LipschitzWith (Real.toNNReal 6) (gradient sec6QuadPotential) := by
  rw [sec6QuadPotential_gradient, lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_ofNat,
    Real.coe_toNNReal 6 (by norm_num)]
  nlinarith [norm_nonneg (y₁ - y₂)]

private lemma sec6_witness_P_posDef :
    (!![(21 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]

private lemma bigRobustnessLMI_isHermitian {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ} (hS : S_φ.IsSymm)
    (γ lam μ : ℝ) :
    (bigRobustnessLMI sys P S_φ γ lam μ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, bigRobustnessLMI_eq_block]
  refine Matrix.IsSymm.add ?_ ?_
  · simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_zero,
      Matrix.transpose_neg, hP.eq, Matrix.mul_assoc]
  · have hl2 : (l2GainSupplyMatrix p_z m_d μ).IsSymm := by
      simp only [l2GainSupplyMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_smul]
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_zero,
      hS.eq, hl2.eq, Matrix.mul_assoc]

private lemma sec6_GDL_quadForm_eq
    (Δx : EuclideanSpace ℝ (Fin 2)) (Δu Δd : EuclideanSpace ℝ (Fin 1)) :
    quadForm
        (bigRobustnessLMI (sec6OpenAlgSystem (1 / 6) 0 0) !![(21 : ℝ), 0; 0, 1]
          (cocoerciveSectorSupplyMatrix 1 1 6) (9 / 10) 1 10)
        (stackVec Δx (stackVec Δu Δd)) =
      (19 / 10) * (Δx.ofLp 0 + 35 / 19 * Δd.ofLp 0) ^ 2 +
        (9 / 10) * Δx.ofLp 1 ^ 2 +
        (5 / 12) * (Δu.ofLp 0 - 7 / 5 * Δd.ofLp 0) ^ 2 +
        (17509 / 190) * Δd.ofLp 0 ^ 2 := by
  rw [quadForm_bigRobustnessLMI, quadSupply_cocoerciveSectorSupplyMatrix]
  simp only [quadStorage_apply, sec6OpenAlgSystem, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, Pi.add_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, EuclideanSpace.real_norm_sq_eq]
  ring

/-- Concrete non-vacuity LMI witness for `GDL` (`α = 1 / 6`, `β = 0`, `η = 0`) at `m = 1, L = 6`:
with `P = !![21, 0; 0, 1]`, `γ = 9 / 10`, `λ = 1`, `μ = 10`, `P` is positive definite,
`0 < γ < 1`, `0 < λ`, and `bigRobustnessLMI` is positive semidefinite. -/
theorem sec6_GDL_l2Gain_LMI_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![21, 0; 0, 1]
    P.PosDef ∧ (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (bigRobustnessLMI (sec6OpenAlgSystem (1 / 6) 0 0) P
        (cocoerciveSectorSupplyMatrix 1 1 6) (9 / 10) 1 10).PosSemidef := by
  dsimp only
  refine ⟨sec6_witness_P_posDef, by norm_num, by norm_num, by norm_num, ?_⟩
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![21, 0; 0, 1]
  set M := bigRobustnessLMI (sec6OpenAlgSystem (1 / 6) 0 0) P
    (cocoerciveSectorSupplyMatrix 1 1 6) (9 / 10) 1 10
  have hS_symm : (cocoerciveSectorSupplyMatrix 1 1 6).IsSymm := by
    simp only [cocoerciveSectorSupplyMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (bigRobustnessLMI_isHermitian _ (Matrix.isHermitian_iff_isSymm.mp sec6_witness_P_posDef.1)
      hS_symm _ _ _) fun v ↦ ?_
  let Δx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v (Sum.inl 0), v (Sum.inl 1)]
  let Δu : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![v (Sum.inr (Sum.inl 0))]
  let Δd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![v (Sum.inr (Sum.inr 0))]
  have hv : v = (stackVec Δx (stackVec Δu Δd)).ofLp := by
    ext idx
    rcases idx with i | (i | i) <;> fin_cases i <;>
      simp [ofLp_stackVec, Δx, Δu, Δd]
  have hquad : star v ⬝ᵥ M *ᵥ v = quadForm M (stackVec Δx (stackVec Δu Δd)) := by
    rw [quadForm_apply, ← hv, star_trivial]
  rw [hquad, sec6_GDL_quadForm_eq]
  nlinarith [sq_nonneg (Δx.ofLp 0 + 35 / 19 * Δd.ofLp 0), sq_nonneg (Δx.ofLp 1),
    sq_nonneg (Δu.ofLp 0 - 7 / 5 * Δd.ofLp 0), sq_nonneg (Δd.ofLp 0)]

/-- Applying `sec6_GDL_l2Gain_LMI_witness` and `sec6_oracle_cocoercive_supply` to
`sec6QuadPotential` (`c(y) = (y 0)^2`) yields `(9 / 10)`-exponential incremental
dissipativity of the open `GDL` algorithm with `ℓ²`-gain bound `μ = 10`. -/
theorem sec6_GDL_quadPotential_isExpIncrementallyDissipative :
    IsExpIncrementallyDissipative
      (fun x d z ↦ (sec6OpenAlgSystem (1 / 6) 0 0).IsExtAlgTrajectory
        (gradient sec6QuadPotential) x d z)
      (quadSupply (l2GainSupplyMatrix 1 1 10))
      (quadStorage !![(21 : ℝ), 0; 0, 1]) (9 / 10) := by
  obtain ⟨hP, -, -, hlam, hLMI⟩ := sec6_GDL_l2Gain_LMI_witness
  rw [bigRobustnessLMI_def] at hLMI
  exact (sec6OpenAlgSystem (1 / 6) 0 0).isExpIncrementallyDissipative_of_LMI
    hP.posSemidef hlam.le
    (sec6_oracle_cocoercive_supply zero_le_one (by norm_num)
      sec6QuadPotential_strongConvexOn sec6QuadPotential_differentiable
      sec6QuadPotential_lipschitzWith)
    hLMI

end SectionSix

end Papers.arxiv_2411_18219
