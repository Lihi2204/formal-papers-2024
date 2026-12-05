module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Setting, Spectral Quantities, and Reductions for Coupled-Constraint Optimization

Euclidean primal/dual carriers, consensus and zero-sum subspaces, spectral and singular-value
quantities, Problem (1) operators and Assumptions 1–3, primal solvability, regularized linear
regression and VFL reductions, and the Appendix A consensus-to-coupled condition-number bound.

## Main declarations

* `PrimalSpace`, `DualNodeSpace`, `consensusSubspace`, `zeroSumSubspace`,
  `sigmaMaxSq`, `sigmaMinPosSq`, `lambdaMax`, `lambdaMinPos`.
* `separableObj`, `coupledBlockOp`, `avgGramMatrix`, `IsSmoothStronglyConvex`,
  `IsCoupledConstraintRegular`, `IsGossipMatrix`, `liftedGossipOp`,
  `existsUnique_coupledConstrainedMin`.
* `sigmaMinPosSq_le_two_mul_sup_col_norm_sq`, `half_mul_le_cond_of_ker_eq_consensus`,
  `completeGraph_lapMatrix_cond_eq_sub_one`, `regLinRegLoss`, `vflConstraintMatrix`.

## Source correspondence

* `\label{eq:main}`, `\label{eq:Lperp}`: `PrimalSpace`, `DualNodeSpace`, `consensusSubspace`,
  `zeroSumSubspace`, `orthogonal_consensusSubspace_eq_zeroSumSubspace`, `separableObj`,
  `coupledBlockOp`, `existsUnique_coupledConstrainedMin`.
* `\label{ass:f}`, `\label{eq:mat_Lmu}`:
  `sigmaMaxSq`, `sigmaMinPosSq`, `lambdaMax`, `lambdaMinPos`, `lambdaMax_adjoint_comp_self`,
  `lambdaMinPos_adjoint_comp_self`, `avgGramMatrix`, `IsSmoothStronglyConvex`,
  `IsCoupledConstraintRegular`.
* `\label{ass:W}`, `\label{eq:range_W}`: `IsGossipMatrix`,
  `liftedGossipOp`, `ker_liftedGossipOp_eq_consensusSubspace`,
  `range_liftedGossipOp_eq_zeroSumSubspace`, `lambdaMax_liftedGossipOp`,
  `lambdaMinPos_liftedGossipOp`.
* `\label{eq:vfl-1}`,
  `\label{sec:consensus_vs_coupled}`: `vflConstraintMatrix`, `vfl_coupledConstraint_iff`,
  `separableObj_vflNodeObj`, `regLinRegLoss`, `isSmoothStronglyConvex_regLinRegLoss`,
  `half_mul_le_cond_of_ker_eq_consensus`, `completeGraph_lapMatrix_cond_eq_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Module PaperLib.Optimization.FirstOrder Set SimpleGraph
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2407_02020

/-! ### 1. Multi-Agent Euclidean Carriers & Consensus Subspaces -/

/-- Stacked primal space `∏_{i=1}^n ℝ^{d_i}` with the `ℓ₂` product inner product. -/
abbrev PrimalSpace (n : ℕ) (d : Fin n → ℕ) : Type :=
  PiLp 2 (fun i : Fin n ↦ EuclideanSpace ℝ (Fin (d i)))
/-- Stacked `n`-node dual space `(ℝ^m)^n` with the `ℓ₂` product inner product. -/
abbrev DualNodeSpace (n m : ℕ) : Type := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))
/-- The consensus subspace `𝓛_m = {y ∈ (ℝ^m)^n | ∀ i j, y_i = y_j}` of `DualNodeSpace n m`. -/
def consensusSubspace (n m : ℕ) : Submodule ℝ (DualNodeSpace n m) where
  carrier := {y : DualNodeSpace n m | ∀ i j : Fin n, y i = y j}
  add_mem' ha hb i j := by rw [Set.mem_ofPred_eq] at ha hb; simp [ha i j, hb i j]
  zero_mem' _ _ := by simp
  smul_mem' c _ hy i j := by rw [Set.mem_ofPred_eq] at hy; simp [hy i j]
@[simp, grind =] theorem mem_consensusSubspace_iff {n m : ℕ} {y : DualNodeSpace n m} :
    y ∈ consensusSubspace n m ↔ ∀ i j : Fin n, y i = y j := Iff.rfl
/-- The zero-sum subspace `𝓛_m^⊥ = {y ∈ (ℝ^m)^n | ∑ i, y_i = 0}` of `DualNodeSpace n m`. -/
def zeroSumSubspace (n m : ℕ) : Submodule ℝ (DualNodeSpace n m) where
  carrier := {y : DualNodeSpace n m | ∑ i : Fin n, y i = 0}
  add_mem' ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; simp [Finset.sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' c _ hy := by rw [Set.mem_ofPred_eq] at hy ⊢; simp [← Finset.smul_sum, hy]
@[simp, grind =] theorem mem_zeroSumSubspace_iff {n m : ℕ} {y : DualNodeSpace n m} :
    y ∈ zeroSumSubspace n m ↔ ∑ i : Fin n, y i = 0 := Iff.rfl
/-- The orthogonal complement of `consensusSubspace n m` is `zeroSumSubspace n m`. -/
theorem orthogonal_consensusSubspace_eq_zeroSumSubspace (n m : ℕ) :
    (consensusSubspace n m)ᗮ = zeroSumSubspace n m := by
  ext y; rw [Submodule.mem_orthogonal, mem_zeroSumSubspace_iff]
  refine ⟨fun hy ↦ ?_, fun hy z hz ↦ ?_⟩
  · set s : EuclideanSpace ℝ (Fin m) := ∑ i : Fin n, y i
    have hs := hy (WithLp.toLp 2 fun _ : Fin n ↦ s) fun _ _ ↦ rfl
    rw [PiLp.inner_apply, ← inner_sum] at hs; exact inner_self_eq_zero.mp hs
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [PiLp.inner_apply]
    · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      rw [PiLp.inner_apply, Finset.sum_congr rfl fun i _ ↦ by rw [hz i i₀], ← inner_sum, hy,
        inner_zero_right]
/-- The orthogonal complement of `zeroSumSubspace n m` is `consensusSubspace n m`. -/
theorem orthogonal_zeroSumSubspace_eq_consensusSubspace (n m : ℕ) :
    (zeroSumSubspace n m)ᗮ = consensusSubspace n m := by
  rw [← orthogonal_consensusSubspace_eq_zeroSumSubspace, Submodule.orthogonal_orthogonal]

/-! ### 2. Spectral and Singular-Value Quantities -/

section SpectralNormDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Squared largest singular value `σ_max^2(M) = ‖M‖^2` of a continuous linear map `M`. -/
noncomputable def sigmaMaxSq (M : E →L[ℝ] F) : ℝ := ‖M‖ ^ 2
theorem sigmaMaxSq_def (M : E →L[ℝ] F) : sigmaMaxSq M = ‖M‖ ^ 2 := rfl
theorem sigmaMaxSq_nonneg (M : E →L[ℝ] F) : 0 ≤ sigmaMaxSq M := sq_nonneg ‖M‖
/-- Pointwise squared operator-norm bound `‖M x‖^2 ≤ σ_max^2(M) * ‖x‖^2`. -/
theorem norm_apply_sq_le_sigmaMaxSq_mul_norm_sq (M : E →L[ℝ] F) (x : E) :
    ‖M x‖ ^ 2 ≤ sigmaMaxSq M * ‖x‖ ^ 2 := by
  rw [sigmaMaxSq_def, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm x) 2
/-- Adjoint invariance of `sigmaMaxSq`. -/
@[simp] theorem sigmaMaxSq_adjoint [CompleteSpace E] [CompleteSpace F] (M : E →L[ℝ] F) :
    sigmaMaxSq M.adjoint = sigmaMaxSq M := by
  rw [sigmaMaxSq_def, sigmaMaxSq_def, ContinuousLinearMap.adjoint.norm_map]
/-- Largest singular value (largest eigenvalue on symmetric PSD operators) `λ_max(T) = ‖T‖`. -/
noncomputable def lambdaMax (T : E →L[ℝ] E) : ℝ := ‖T‖
theorem lambdaMax_def (T : E →L[ℝ] E) : lambdaMax T = ‖T‖ := rfl
theorem lambdaMax_nonneg (T : E →L[ℝ] E) : 0 ≤ lambdaMax T := norm_nonneg T
/-- Upper quadratic-form bound `⟪x, T x⟫ ≤ λ_max(T) * ‖x‖^2`. -/
theorem inner_le_lambdaMax_mul_norm_sq (T : E →L[ℝ] E) (x : E) :
    ⟪x, T x⟫_ℝ ≤ lambdaMax T * ‖x‖ ^ 2 := by
  calc ⟪x, T x⟫_ℝ ≤ ‖x‖ * (‖T‖ * ‖x‖) := (real_inner_le_norm x (T x)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x))
    _ = lambdaMax T * ‖x‖ ^ 2 := by rw [lambdaMax_def]; ring
/-- Gram operator-norm identity `λ_max(M† M) = σ_max^2(M)`. -/
theorem lambdaMax_adjoint_comp_self [CompleteSpace E] [CompleteSpace F] (M : E →L[ℝ] F) :
    lambdaMax (M.adjoint.comp M) = sigmaMaxSq M := by
  rw [lambdaMax_def, sigmaMaxSq_def]
  refine le_antisymm ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq <| by
    rw [ContinuousLinearMap.adjoint.norm_map, sq]) ?_
  have hbound : ∀ x : E, ‖M x‖ ≤ Real.sqrt ‖M.adjoint.comp M‖ * ‖x‖ := fun x ↦ by
    have h1 : ‖M x‖ ^ 2 ≤ ‖M.adjoint.comp M‖ * ‖x‖ ^ 2 := by
      calc ‖M x‖ ^ 2 = ⟪x, (M.adjoint.comp M) x⟫_ℝ := by
            rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖x‖ * (‖M.adjoint.comp M‖ * ‖x‖) := (real_inner_le_norm x _).trans
            (mul_le_mul_of_nonneg_left ((M.adjoint.comp M).le_opNorm x) (norm_nonneg x))
        _ = ‖M.adjoint.comp M‖ * ‖x‖ ^ 2 := by ring
    exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]) (by positivity)
  simpa [Real.sq_sqrt (norm_nonneg _)] using
    pow_le_pow_left₀ (norm_nonneg M) (M.opNorm_le_bound (Real.sqrt_nonneg _) hbound) 2
end SpectralNormDefs

section SmallestSingularDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Squared smallest nonzero singular value `σ_{min^+}^2(M)` of a finite-dimensional operator. -/
noncomputable def sigmaMinPosSq (M : E →L[ℝ] F) : ℝ := M.smallestNonzeroSingularValue ^ 2
theorem sigmaMinPosSq_def (M : E →L[ℝ] F) :
    sigmaMinPosSq M = M.smallestNonzeroSingularValue ^ 2 := rfl
theorem sigmaMinPosSq_nonneg (M : E →L[ℝ] F) : 0 ≤ sigmaMinPosSq M := sq_nonneg _
/-- `sigmaMinPosSq M` is strictly positive if and only if `M ≠ 0`. -/
theorem sigmaMinPosSq_pos_iff (M : E →L[ℝ] F) : 0 < sigmaMinPosSq M ↔ M ≠ 0 := by
  rw [sigmaMinPosSq_def, sq_pos_iff, ne_eq, M.smallestNonzeroSingularValue_eq_zero_iff]
/-- `σ_{min^+}^2(M) ≤ σ_max^2(M)`. -/
theorem sigmaMinPosSq_le_sigmaMaxSq (M : E →L[ℝ] F) : sigmaMinPosSq M ≤ sigmaMaxSq M :=
  pow_le_pow_left₀ M.smallestNonzeroSingularValue_nonneg M.smallestNonzeroSingularValue_le_opNorm 2
/-- Adjoint invariance of `sigmaMinPosSq`. -/
@[simp] theorem sigmaMinPosSq_adjoint (M : E →L[ℝ] F) : sigmaMinPosSq M.adjoint = sigmaMinPosSq M :=
  by rw [sigmaMinPosSq_def, sigmaMinPosSq_def, M.smallestNonzeroSingularValue_adjoint]
/-- Coercivity of `‖M x‖^2` on `(ker M)ᗮ`: `σ_{min^+}^2(M) * ‖x‖^2 ≤ ‖M x‖^2`. -/
theorem sigmaMinPosSq_mul_norm_sq_le {M : E →L[ℝ] F} {x : E}
    (hx : x ∈ (LinearMap.ker M.toLinearMap)ᗮ) : sigmaMinPosSq M * ‖x‖ ^ 2 ≤ ‖M x‖ ^ 2 := by
  rw [sigmaMinPosSq_def, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg M.smallestNonzeroSingularValue_nonneg (norm_nonneg x))
    (M.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx) 2
/-- Smallest positive singular value (smallest positive eigenvalue on symmetric PSD operators). -/
noncomputable def lambdaMinPos (T : E →L[ℝ] E) : ℝ := T.smallestNonzeroSingularValue
theorem lambdaMinPos_def (T : E →L[ℝ] E) : lambdaMinPos T = T.smallestNonzeroSingularValue := rfl
theorem lambdaMinPos_nonneg (T : E →L[ℝ] E) : 0 ≤ lambdaMinPos T :=
  T.smallestNonzeroSingularValue_nonneg
theorem lambdaMinPos_pos_iff (T : E →L[ℝ] E) : 0 < lambdaMinPos T ↔ T ≠ 0 :=
  T.smallestNonzeroSingularValue_pos_iff
/-- Squared-norm coercivity on `(ker T)ᗮ`: `λ_{min^+}(T)^2 * ‖x‖^2 ≤ ‖T x‖^2`. -/
theorem lambdaMinPos_sq_mul_norm_sq_le {T : E →L[ℝ] E} {x : E}
    (hx : x ∈ (LinearMap.ker T.toLinearMap)ᗮ) : lambdaMinPos T ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 :=
  sigmaMinPosSq_mul_norm_sq_le hx
private lemma ker_adjoint_comp_self_eq (M : E →L[ℝ] F) :
    LinearMap.ker (M.adjoint.comp M).toLinearMap = LinearMap.ker M.toLinearMap := by
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hx ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_, fun hx ↦ by rw [hx, map_zero]⟩
  rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right]
private lemma apply_mem_ker_adjoint_orthogonal (M : E →L[ℝ] F) (x : E) :
    M x ∈ (LinearMap.ker M.adjoint.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro y hy; change M.adjoint y = 0 at hy
  rw [← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left]
/-- Gram smallest-eigenvalue identity `λ_{min^+}(M† M) = σ_{min^+}^2(M)`. -/
theorem lambdaMinPos_adjoint_comp_self (M : E →L[ℝ] F) :
    lambdaMinPos (M.adjoint.comp M) = sigmaMinPosSq M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [lambdaMinPos_def, sigmaMinPosSq_def]
  set S : E →L[ℝ] E := M.adjoint.comp M; have hker := ker_adjoint_comp_self_eq M
  have hS : S ≠ 0 := fun hS0 ↦ by
    obtain ⟨v, hv_orth, hv_norm, _⟩ := M.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hM
    simp [(inner_self_eq_zero (𝕜 := ℝ)).mp (hv_orth v (hker ▸ DFunLike.congr_fun hS0 v))] at hv_norm
  refine le_antisymm ?_ ?_
  · set A := M.toLinearMap; set r := Module.finrank ℝ (LinearMap.range A)
    have hr : r ≠ 0 := fun hr0 ↦ hM <| ContinuousLinearMap.ext fun x ↦
      LinearMap.congr_fun (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)) x
    have hr_le : r ≤ Module.finrank ℝ E := A.finrank_range_le
    let i₀ : Fin (Module.finrank ℝ E) := ⟨r - 1, by omega⟩; let v : E := A.rightSingularBasis i₀
    have hv_norm : ‖v‖ = 1 := A.rightSingularBasis.norm_eq_one i₀
    have hv_orth : v ∈ (LinearMap.ker S.toLinearMap)ᗮ := by
      rw [hker, Submodule.mem_orthogonal]; intro u hu
      have hinner := A.inner_apply_rightSingularBasis i₀ u
      rw [LinearMap.mem_ker.mp hu, inner_zero_right] at hinner
      have hσ_pos := A.singularValues_pos_iff_lt_finrank_range.mpr (show r - 1 < r by omega)
      exact real_inner_comm v u ▸
        (mul_eq_zero.mp hinner.symm).resolve_left (pow_ne_zero 2 hσ_pos.ne')
    have hadj : M.adjoint.toLinearMap = LinearMap.adjoint A := LinearMap.ext fun x ↦
      ext_inner_right ℝ fun y ↦ (ContinuousLinearMap.adjoint_inner_left M y x).trans
        (LinearMap.adjoint_inner_left A y x).symm
    have hSv : S v = (sigmaMinPosSq M) • v := by
      change M.adjoint (M v) = _; rw [show M.adjoint (M v) = (LinearMap.adjoint A ∘ₗ A) v by
        rw [← hadj]; rfl, A.adjoint_comp_self_rightSingularBasis i₀, sigmaMinPosSq_def,
        M.smallestNonzeroSingularValue_def, ite_eq_right hr]; rfl
    have hcoerc := S.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hv_orth
    rwa [hv_norm, mul_one, hSv, norm_smul, hv_norm, mul_one,
      Real.norm_of_nonneg (sigmaMinPosSq_nonneg M)] at hcoerc
  · obtain ⟨w, hw_orth, hw_norm, hw_eq⟩ := S.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hS
    have h1 := M.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal (hker ▸ hw_orth)
    have h2 := M.smallestNonzeroSingularValue_adjoint ▸
      M.adjoint.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
        (apply_mem_ker_adjoint_orthogonal M w)
    rw [lambdaMinPos_def, ← hw_eq, sigmaMinPosSq_def, sq]
    exact (by rw [hw_norm, mul_one] : _ = _ * (_ * ‖w‖)).trans_le <|
      (mul_le_mul_of_nonneg_left h1 M.smallestNonzeroSingularValue_nonneg).trans h2
/-- Positive-semidefinite Rayleigh lower bound on `(ker T)ᗮ`. -/
theorem lambdaMinPos_mul_norm_sq_le_inner {T : E →L[ℝ] E}
    (hSymm : T.toLinearMap.IsSymmetric) (hPSD : ∀ y : E, 0 ≤ ⟪y, T y⟫_ℝ)
    {x : E} (hx : x ∈ (LinearMap.ker T.toLinearMap)ᗮ) : lambdaMinPos T * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ := by
  have hPos : T.toLinearMap.IsPositive := ⟨hSymm, fun y ↦ by simpa [real_inner_comm] using hPSD y⟩
  let S : E →L[ℝ] E := hPos.sqrt.toContinuousLinearMap
  have hS_adj : S.adjoint = S := ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact (hPos.sqrt_isSymmetric v u).trans (real_inner_comm _ _)
  have hSS : S.adjoint.comp S = T := by
    rw [hS_adj]; exact ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun hPos.sqrt_sq u
  rw [← (by simpa [S, real_inner_comm] using hPos.norm_sqrt_apply_sq x : ‖S x‖ ^ 2 = ⟪x, T x⟫_ℝ),
    ← hSS, lambdaMinPos_adjoint_comp_self]
  exact sigmaMinPosSq_mul_norm_sq_le (hPos.ker_sqrt.symm ▸ hx)
end SmallestSingularDefs

/-! ### 3. Problem (1) Operators, Assumptions 1–3, and Primal Solvability -/
private lemma inner_toEuclideanLin {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma toEuclideanLin_adjoint_clm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    M.toEuclideanLin.toContinuousLinearMap.adjoint = Mᵀ.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; exact inner_toEuclideanLin M y x
private lemma toEuclideanLin_mul_apply {m p q : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm
section CoupledOperators
variable {n m : ℕ} {d : Fin n → ℕ}
/-- Separable multi-agent objective `F(x) = ∑_{i=1}^n f_i(x_i)` on `PrimalSpace n d`. -/
def separableObj (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (x : PrimalSpace n d) : ℝ :=
  ∑ i : Fin n, f i (x i)
theorem separableObj_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (x : PrimalSpace n d) : separableObj f x = ∑ i : Fin n, f i (x i) := rfl
/-- Block-diagonal coupled-constraint operator `𝐀 = diag(𝐀_1, …, 𝐀_n)`. -/
noncomputable def coupledBlockOp (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) :
    PrimalSpace n d →L[ℝ] DualNodeSpace n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (A i).toEuclideanLin (x i)
      map_add' := fun x₁ x₂ ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ map_add _ (x₁ i) (x₂ i)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ map_smul _ c (x i) }
@[simp, grind =] theorem coupledBlockOp_apply (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (x : PrimalSpace n d) (i : Fin n) : coupledBlockOp A x i = (A i).toEuclideanLin (x i) := rfl
/-- Explicit block-diagonal adjoint formula `((𝐀† y)_i) = 𝐀_i^⊤ y_i`. -/
@[simp, grind =] theorem coupledBlockOp_adjoint_apply
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (y : DualNodeSpace n m) (i : Fin n) :
    ((coupledBlockOp A).adjoint y) i = ((A i)ᵀ).toEuclideanLin (y i) :=
  congr_fun (congr_arg (WithLp.ofLp (p := 2)) <| show (coupledBlockOp A).adjoint y =
    WithLp.toLp 2 fun j ↦ ((A j)ᵀ).toEuclideanLin (y j) from ext_inner_right ℝ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ inner_toEuclideanLin (A j) (y j) (x j)) i
/-- Equivalence between `𝐀 x - 𝐛 ∈ 𝓛_m^⊥` and `∑_{i=1}^n (𝐀_i x_i - b_i) = 0`. -/
theorem coupledBlockOp_sub_mem_zeroSumSubspace_iff (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : DualNodeSpace n m) (x : PrimalSpace n d) : coupledBlockOp A x - b ∈ zeroSumSubspace n m ↔
      ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0 := Iff.rfl
/-- Squared largest singular value of `𝐀`: `σ_max^2(𝐀) = max_{i ∈ {1, …, n}} σ_max^2(𝐀_i)`. -/
theorem sigmaMaxSq_coupledBlockOp_eq_sup [NeZero n]
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) : sigmaMaxSq (coupledBlockOp A) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap) := by
  classical
  let g := fun i : Fin n ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap
  set S := Finset.univ.sup' Finset.univ_nonempty g
  have hS0 : 0 ≤ S := (sigmaMaxSq_nonneg _).trans (Finset.le_sup' g (Finset.mem_univ (0 : Fin n)))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) 2)
  · simpa [sigmaMaxSq_def, Real.sq_sqrt hS0] using pow_le_pow_left₀ (norm_nonneg _)
      ((coupledBlockOp A).opNorm_le_bound (Real.sqrt_nonneg S) fun x ↦ le_of_sq_le_sq (by
        rw [mul_pow, Real.sq_sqrt hS0, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (norm_apply_sq_le_sigmaMaxSq_mul_norm_sq _ (x i)).trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' g (Finset.mem_univ i)) (sq_nonneg _)))
        (by positivity)) 2
  · have hs : coupledBlockOp A (PiLp.single 2 i v) = PiLp.single 2 i ((A i).toEuclideanLin v) :=
      WithLp.ofLp_injective 2 <| funext fun j ↦ by
        rcases eq_or_ne j i with rfl | h <;> [simp; simp [h]]
    simpa [hs, PiLp.norm_single] using (coupledBlockOp A).le_opNorm (PiLp.single 2 i v)
/-- Average Gram matrix `𝐒 = (1 / n) ∑_{i=1}^n 𝐀_i 𝐀_i^⊤ ∈ ℝ^{m × m}` of the constraint blocks. -/
noncomputable def avgGramMatrix (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := (1 / (n : ℝ)) • ∑ i : Fin n, A i * (A i)ᵀ
theorem avgGramMatrix_def (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) :
    avgGramMatrix A = (1 / (n : ℝ)) • ∑ i : Fin n, A i * (A i)ᵀ := rfl
private lemma inner_sum_gram_eq (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ⟪v, (∑ i : Fin n, A i * (A i)ᵀ).toEuclideanLin v⟫_ℝ =
      ∑ i : Fin n, ‖((A i)ᵀ).toEuclideanLin v‖ ^ 2 := by
  rw [map_sum, LinearMap.sum_apply, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [toEuclideanLin_mul_apply, inner_toEuclideanLin, real_inner_self_eq_norm_sq]
/-- `avgGramMatrix A` is positive semidefinite (`PosSemidef`). -/
theorem posSemidef_avgGramMatrix (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) :
    (avgGramMatrix A).PosSemidef := by
  have hs : (avgGramMatrix A).IsSymm := by
    rw [Matrix.IsSymm, avgGramMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose])
  refine Matrix.isPositive_toEuclideanLin_iff.mp
    ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs), fun v ↦ ?_⟩
  rw [RCLike.re_to_real, real_inner_comm, avgGramMatrix_def, map_smul, LinearMap.smul_apply,
    inner_smul_right, inner_sum_gram_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Scaled quadratic-form identity `n ⟪v, 𝐒 v⟫ = ∑_{i=1}^n ‖𝐀_i^⊤ v‖^2`. -/
theorem mul_inner_avgGramMatrix_eq_sum_norm_sq (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : (n : ℝ) * ⟪v, (avgGramMatrix A).toEuclideanLin v⟫_ℝ =
      ∑ i : Fin n, ‖((A i)ᵀ).toEuclideanLin v‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [avgGramMatrix_def, map_smul, LinearMap.smul_apply, inner_smul_right, inner_sum_gram_eq,
    ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), one_mul]
/-- Kernel characterization `v ∈ ker 𝐒 ↔ ∀ i, 𝐀_i^⊤ v = 0`. -/
theorem mem_ker_avgGramMatrix_iff (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : v ∈ LinearMap.ker (avgGramMatrix A).toEuclideanLin ↔
      ∀ i : Fin n, ((A i)ᵀ).toEuclideanLin v = 0 := by
  rw [LinearMap.mem_ker]; refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
  · have hsum := mul_inner_avgGramMatrix_eq_sum_norm_sq A v
    rw [hv, inner_zero_right, mul_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
  · rw [avgGramMatrix_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_zero fun i _ ↦ by rw [toEuclideanLin_mul_apply, hv i, map_zero], smul_zero]
/-- Upper bound `λ_{min^+}(𝐒) ≤ max_i σ_max^2(𝐀_i)` whenever `𝐒 ≠ 0`. -/
theorem lambdaMinPos_avgGramMatrix_le_sup [NeZero n]
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} (hS : avgGramMatrix A ≠ 0) :
    lambdaMinPos (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap ≤ Finset.univ.sup'
      Finset.univ_nonempty (fun i ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap) := by
  set S_op := (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap
  have hS_op : S_op ≠ 0 := fun h0 ↦ hS <| Matrix.toEuclideanLin.injective <| by
    rw [map_zero]; exact LinearMap.toContinuousLinearMap.injective h0
  have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr (posSemidef_avgGramMatrix A)
  obtain ⟨v, hv_orth, hv_norm, _⟩ :=
    S_op.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hS_op
  have hray := lambdaMinPos_mul_norm_sq_le_inner hpos.1
    (fun y ↦ by simpa [S_op, real_inner_comm] using hpos.2 y) hv_orth
  rw [hv_norm, one_pow, mul_one] at hray
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let g := fun i : Fin n ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap
  set M_sup := Finset.univ.sup' Finset.univ_nonempty g; refine le_of_mul_le_mul_left ?_ hn_pos
  calc (n : ℝ) * lambdaMinPos S_op ≤ (n : ℝ) * ⟪v, (avgGramMatrix A).toEuclideanLin v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hray hn_pos.le
    _ = ∑ i : Fin n, ‖((A i)ᵀ).toEuclideanLin v‖ ^ 2 := mul_inner_avgGramMatrix_eq_sum_norm_sq A v
    _ ≤ ∑ _i : Fin n, M_sup := Finset.sum_le_sum fun i _ ↦ by
        have h1 : ‖((A i)ᵀ).toEuclideanLin v‖ ^ 2 ≤
            sigmaMaxSq ((A i)ᵀ).toEuclideanLin.toContinuousLinearMap * ‖v‖ ^ 2 :=
          norm_apply_sq_le_sigmaMaxSq_mul_norm_sq ((A i)ᵀ).toEuclideanLin.toContinuousLinearMap v
        rw [hv_norm, one_pow, mul_one, ← toEuclideanLin_adjoint_clm, sigmaMaxSq_adjoint] at h1
        exact h1.trans (Finset.le_sup' g (Finset.mem_univ i))
    _ = (n : ℝ) * M_sup := by simp
end CoupledOperators

section SmoothStronglyConvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Smoothness and strong convexity predicate for continuously differentiable functions. -/
def IsSmoothStronglyConvex (μ L : ℝ) (h : E → ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ ContDiff ℝ 1 h ∧ ∀ x₁ x₂ : E,
    μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ bregmanDivergence h x₂ x₁ ∧
      bregmanDivergence h x₂ x₁ ≤ L / 2 * ‖x₂ - x₁‖ ^ 2
@[simp, grind =] theorem isSmoothStronglyConvex_iff {μ L : ℝ} {h : E → ℝ} :
    IsSmoothStronglyConvex μ L h ↔ 0 < μ ∧ μ ≤ L ∧ ContDiff ℝ 1 h ∧ ∀ x₁ x₂ : E,
      μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ bregmanDivergence h x₂ x₁ ∧
        bregmanDivergence h x₂ x₁ ≤ L / 2 * ‖x₂ - x₁‖ ^ 2 := Iff.rfl
/-- Parameter monotonicity of `IsSmoothStronglyConvex`. -/
theorem IsSmoothStronglyConvex.mono {μ μ' L L' : ℝ} {h : E → ℝ}
    (hh : IsSmoothStronglyConvex μ L h) (hμ' : 0 < μ') (hμ : μ' ≤ μ) (hL : L ≤ L') :
    IsSmoothStronglyConvex μ' L' h :=
  ⟨hμ', hμ.trans (hh.2.1.trans hL), hh.2.2.1, fun x₁ x₂ ↦
    ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hh.2.2.2 x₁ x₂).1,
      (hh.2.2.2 x₁ x₂).2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩⟩
/-- Bridge from `IsSmoothStronglyConvex μ L h` to `StrongConvexOn Set.univ μ h`. -/
theorem IsSmoothStronglyConvex.strongConvexOn {μ L : ℝ} {h : E → ℝ}
    (hh : IsSmoothStronglyConvex μ L h) : StrongConvexOn Set.univ μ h := by
  have hd : Differentiable ℝ h := hh.2.2.1.differentiable one_ne_zero
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hd z).hasFDerivAt.hasFDerivWithinAt)]
  intro x _ y _; have hlow := (hh.2.2.2 y x).1; rw [bregmanDivergence_def] at hlow; linarith
/-- Bridge from `IsSmoothStronglyConvex μ L h` to `LipschitzWith (Real.toNNReal L) (gradient h)`. -/
theorem IsSmoothStronglyConvex.lipschitzWith_gradient [CompleteSpace E] {μ L : ℝ} {h : E → ℝ}
    (hh : IsSmoothStronglyConvex μ L h) : LipschitzWith (Real.toNNReal L) (gradient h) := by
  have hLpos : 0 < L := hh.1.trans_le hh.2.1; have hL0 : L ≠ 0 := hLpos.ne'
  have hgrad : ∀ z : E, HasFDerivAt h (innerSL ℝ (gradient h z)) z := fun z ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hh.2.2.1.differentiable one_ne_zero z).hasGradientAt
  have hhalf : ∀ u v : E,
      1 / (2 * L) * ‖gradient h u - gradient h v‖ ^ 2 ≤ bregmanDivergence h u v := fun u v ↦ by
    set d := gradient h u - gradient h v; set z : E := u - (1 / L) • d
    have h3 := (hgrad u).bregmanDivergence_three_point (hgrad v) z
    have hz0 := (mul_nonneg (by linarith [hh.1]) (sq_nonneg _)).trans (hh.2.2.2 v z).1
    have hupp := (hh.2.2.2 u z).2; have hsub : z - u = -((1 / L) • d) := by simp [z]
    have hlin : (innerSL ℝ (gradient h u) - innerSL ℝ (gradient h v)) (z - u) =
        -(1 / L) * ‖d‖ ^ 2 := by
      rw [hsub, map_neg, map_smul, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
        ← inner_sub_left, smul_eq_mul, real_inner_self_eq_norm_sq]; ring
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hupp
    have hc : L / 2 * ((1 / L) ^ 2 * ‖d‖ ^ 2) + (-(1 / L) * ‖d‖ ^ 2) = -(1 / (2 * L)) * ‖d‖ ^ 2 :=
      by field_simp; ring
    linarith
  refine ((baillon_haddad_lipschitzWith_iff (Real.toNNReal_pos.mpr hLpos) hgrad).mpr ?_).2
  intro x y; rw [Real.coe_toNNReal L hLpos.le]
  have h1 := hhalf x y; have h2 := norm_sub_rev (gradient h y) (gradient h x) ▸ hhalf y x
  have hsymm := (hgrad x).bregmanDivergence_add_symm (hgrad y)
  have hi : (innerSL ℝ (gradient h x) - innerSL ℝ (gradient h y)) (x - y) =
      ⟪gradient h x - gradient h y, x - y⟫_ℝ := by simp [inner_sub_left]
  have h2L : 1 / (2 * L) * ‖gradient h x - gradient h y‖ ^ 2 +
      1 / (2 * L) * ‖gradient h x - gradient h y‖ ^ 2 =
      (1 / L) * ‖gradient h x - gradient h y‖ ^ 2 := by field_simp; ring
  linarith
end SmoothStronglyConvex

/-- When every node cost `f_i` satisfies `IsSmoothStronglyConvex μ L`, so does `separableObj f`. -/
theorem isSmoothStronglyConvex_separableObj {n : ℕ} [NeZero n] {d : Fin n → ℕ} {μ L : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ L (f i)) :
    IsSmoothStronglyConvex μ L (separableObj f) := by
  let pr := fun i : Fin n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin n ↦ EuclideanSpace ℝ (Fin (d j))) i
  have hcd : ContDiff ℝ 1 (separableObj f) := by
    unfold separableObj; exact ContDiff.sum fun i _ ↦ (hf i).2.2.1.comp (pr i).contDiff
  refine ⟨(hf 0).1, (hf 0).2.1, hcd, fun x₁ x₂ ↦ ?_⟩
  have hsum : HasFDerivAt (separableObj f)
      (∑ i : Fin n, (fderiv ℝ (f i) (x₁ i)).comp (pr i)) x₁ := by
    convert HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) (fun i _ ↦
      (((hf i).2.2.1.differentiable one_ne_zero (x₁ i)).hasFDerivAt.comp x₁ (pr i).hasFDerivAt))
      using 1
    ext x; simp [separableObj_def, pr]
  have hbreg : bregmanDivergence (separableObj f) x₂ x₁ =
      ∑ i : Fin n, bregmanDivergence (f i) (x₂ i) (x₁ i) := by
    rw [hsum.bregmanDivergence_eq, separableObj_def, separableObj_def, sum_apply]
    simp [bregmanDivergence_def, Finset.sum_sub_distrib, pr]
  rw [hbreg, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hf i).2.2.2 (x₁ i) (x₂ i) |>.1,
    Finset.sum_le_sum fun i _ ↦ (hf i).2.2.2 (x₁ i) (x₂ i) |>.2⟩

/-- Existence and uniqueness of the coupled-constrained primal minimizer `x^*` for
`separableObj f`. -/
theorem existsUnique_coupledConstrainedMin {n m : ℕ} [NeZero n] {d : Fin n → ℕ} {μ L : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ L (f i))
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (hfeas : ∃ x : PrimalSpace n d, ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) :
    ∃! xStar : PrimalSpace n d, (∑ i : Fin n, ((A i).toEuclideanLin (xStar i) - b i) = 0) ∧
      IsMinOn (separableObj f)
        {x : PrimalSpace n d | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0} xStar := by
  have hF := isSmoothStronglyConvex_separableObj hf
  set C : Set (PrimalSpace n d) := {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0}
  let Lsum : PrimalSpace n d →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ∑ i : Fin n, (A i).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ i)
  have hC_eq : C = Lsum ⁻¹' {∑ i : Fin n, b i} := by
    ext x; simp [C, Lsum, Finset.sum_sub_distrib, sub_eq_zero]
  have hC_closed : IsClosed C := hC_eq ▸ isClosed_singleton.preimage Lsum.continuous
  have hC_conv : Convex ℝ C := hC_eq ▸ (convex_singleton _).linear_preimage Lsum.toLinearMap
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hx₀_sub : x₀ ∈ {x : PrimalSpace n d | separableObj f x ≤ separableObj f x₀} :=
    show separableObj f x₀ ≤ separableObj f x₀ from le_rfl
  obtain ⟨xStar, ⟨_, hxStar_C⟩, hxStar_minK⟩ := ((isCompact_sublevel_of_strongConvexOn hF.1
    hF.strongConvexOn (separableObj f x₀)).inter_right hC_closed).exists_isMinOn
    ⟨x₀, hx₀_sub, hx₀⟩ hF.2.2.1.continuous.continuousOn
  have hxStar_min : IsMinOn (separableObj f) C xStar := fun y hy ↦
    if hle : separableObj f y ≤ separableObj f x₀ then hxStar_minK ⟨hle, hy⟩
    else (hxStar_minK ⟨hx₀_sub, hx₀⟩).trans (lt_of_not_ge hle).le
  refine ⟨xStar, ⟨hxStar_C, hxStar_min⟩, fun y ⟨hy_C, hy_min⟩ ↦ ?_⟩; by_contra hne
  have hstrict := (hF.strongConvexOn.strictConvexOn hF.1).2 (mem_univ xStar) (mem_univ y)
    (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_C : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ C :=
    hC_conv hxStar_C hy_C (by norm_num) (by norm_num) (by norm_num)
  have hmid : separableObj f xStar ≤ separableObj f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) :=
    hxStar_min hmid_C
  have heq := le_antisymm (hxStar_min hy_C) (hy_min hxStar_C)
  simp only [smul_eq_mul] at hstrict; linarith

section CoupledRegularity
variable {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
/-- Coupled-constraint regularity predicate requiring primal feasibility,
`0 < μ_A ≤ L_A`, `max_i σ_max^2(A_i) ≤ L_A`, and `μ_A ≤ λ_{min^+}(S)`. -/
def IsCoupledConstraintRegular (μ_A L_A : ℝ) (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : DualNodeSpace n m) : Prop :=
  (∃ x : PrimalSpace n d, ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) ∧
    0 < μ_A ∧ μ_A ≤ L_A ∧ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap) ≤ L_A ∧
    μ_A ≤ lambdaMinPos (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap
@[simp, grind =] theorem isCoupledConstraintRegular_iff {μ_A L_A : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m} :
    IsCoupledConstraintRegular μ_A L_A A b ↔
      (∃ x : PrimalSpace n d, ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) ∧
        0 < μ_A ∧ μ_A ≤ L_A ∧ Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin n ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap) ≤ L_A ∧
        μ_A ≤ lambdaMinPos (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap := Iff.rfl
/-- Under `IsCoupledConstraintRegular`, the average Gram matrix `𝐒` is nonzero. -/
theorem IsCoupledConstraintRegular.avgGramMatrix_ne_zero {μ_A L_A : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b) : avgGramMatrix A ≠ 0 :=
  fun h0 ↦ (lambdaMinPos_pos_iff _).mp (hA.2.1.trans_le hA.2.2.2.2) (by simp [h0])
/-- Under `IsCoupledConstraintRegular`, the constraint dimension `m` is strictly positive. -/
theorem IsCoupledConstraintRegular.m_pos {μ_A L_A : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b) : 0 < m := by
  by_contra hm; have hm0 : m = 0 := by omega
  subst hm0; exact hA.avgGramMatrix_ne_zero (Subsingleton.elim _ _)
end CoupledRegularity

/-- Gossip-matrix predicate on a network graph `G` requiring positive semidefiniteness, graph
sparsity support, consensus kernel `ker W = 𝓛_1`, and squared spectral bounds `[μ_W, L_W]`. -/
def IsGossipMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.PosSemidef ∧ (∀ i j : Fin n, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j)) ∧
    (∀ y : Fin n → ℝ, W *ᵥ y = 0 ↔ ∀ i j : Fin n, y i = y j) ∧ 0 < μ_W ∧ μ_W ≤ L_W ∧
    μ_W ≤ lambdaMinPos W.toEuclideanLin.toContinuousLinearMap ^ 2 ∧
    lambdaMax W.toEuclideanLin.toContinuousLinearMap ^ 2 ≤ L_W
@[simp, grind =] theorem isGossipMatrix_iff {n : ℕ} {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} :
    IsGossipMatrix G μ_W L_W W ↔
      W.PosSemidef ∧ (∀ i j : Fin n, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j)) ∧
        (∀ y : Fin n → ℝ, W *ᵥ y = 0 ↔ ∀ i j : Fin n, y i = y j) ∧ 0 < μ_W ∧ μ_W ≤ L_W ∧
        μ_W ≤ lambdaMinPos W.toEuclideanLin.toContinuousLinearMap ^ 2 ∧
        lambdaMax W.toEuclideanLin.toContinuousLinearMap ^ 2 ≤ L_W := Iff.rfl
/-- Any network admitting a gossip matrix under `IsGossipMatrix` has `2 ≤ n` nodes. -/
theorem IsGossipMatrix.two_le {n : ℕ} {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) : 2 ≤ n := by
  have hsq : 0 < lambdaMinPos W.toEuclideanLin.toContinuousLinearMap ^ 2 :=
    hW.2.2.2.1.trans_le hW.2.2.2.2.2.1
  have hne : W.toEuclideanLin.toContinuousLinearMap ≠ 0 := (lambdaMinPos_pos_iff _).mp
    (lt_of_le_of_ne (lambdaMinPos_nonneg _) fun h0 ↦ by simp [← h0] at hsq)
  by_contra hn; have hsub : Subsingleton (Fin n) := ⟨fun i j ↦ by omega⟩
  have hW0 : W = 0 := Matrix.ext fun i j ↦ by
    classical
    simpa using congr_fun ((hW.2.2.1 (Pi.single j (1 : ℝ))).mpr
      fun a b ↦ congr_arg _ (Subsingleton.elim a b)) i
  exact hne (by simp [hW0])
/-- Dimension-lifted gossip operator `𝐖 = W ⊗ 𝐈_m` acting on `DualNodeSpace n m`. -/
noncomputable def liftedGossipOp {n : ℕ} (m : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    DualNodeSpace n m →L[ℝ] DualNodeSpace n m := Matrix.kronIdCLM W
theorem liftedGossipOp_def {n : ℕ} (m : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    liftedGossipOp m W = Matrix.kronIdCLM W := rfl
@[simp, grind =] theorem liftedGossipOp_apply {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (y : DualNodeSpace n m) (i : Fin n) : liftedGossipOp m W y i = ∑ j : Fin n, W i j • y j := by
  rw [liftedGossipOp_def, Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
/-- When `W` is symmetric, `liftedGossipOp m W` is symmetric. -/
theorem isSymmetric_liftedGossipOp {n : ℕ} (m : ℕ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) : (liftedGossipOp m W).toLinearMap.IsSymmetric := fun x y ↦ by
  change ⟪liftedGossipOp m W x, y⟫_ℝ = ⟪x, liftedGossipOp m W y⟫_ℝ
  rw [liftedGossipOp_def, Matrix.kronIdCLM_apply, Matrix.kronIdCLM_apply,
    Matrix.inner_kronIdMap_left, hSymm]
/-- When `W` is positive semidefinite, `liftedGossipOp m W` has nonnegative quadratic form. -/
theorem inner_liftedGossipOp_nonneg {n : ℕ} (m : ℕ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (y : DualNodeSpace n m) : 0 ≤ ⟪y, liftedGossipOp m W y⟫_ℝ := by
  rw [liftedGossipOp_def, Matrix.kronIdCLM_apply]; exact hPSD.inner_kronIdMap_nonneg y
/-- Whenever `W v = 0 ↔ v ∈ 𝓛_1`, `ker (W ⊗ 𝐈_m) = 𝓛_m` (`consensusSubspace n m`). -/
theorem ker_liftedGossipOp_eq_consensusSubspace {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hker : ∀ v : Fin n → ℝ, W *ᵥ v = 0 ↔ ∀ i j : Fin n, v i = v j) :
    LinearMap.ker (liftedGossipOp m W).toLinearMap = consensusSubspace n m := by
  ext y; rw [LinearMap.mem_ker, mem_consensusSubspace_iff]
  change liftedGossipOp m W y = 0 ↔ ∀ i j : Fin n, y i = y j
  refine ⟨fun hy i j ↦ ?_, fun hy ↦ WithLp.ofLp_injective 2 <| funext fun r ↦ ?_⟩
  · ext k; refine (hker fun r ↦ y r k).mp (funext fun r ↦ ?_) i j
    simpa [liftedGossipOp_apply, Matrix.mulVec, dotProduct] using
      (show (liftedGossipOp m W y r) k = 0 by rw [hy]; rfl)
  · ext k; simpa [liftedGossipOp_apply, Matrix.mulVec, dotProduct] using congr_fun
      ((hker fun j ↦ y j k).mpr fun i j ↦ congr_fun (congr_arg (WithLp.ofLp (p := 2)) (hy i j)) k) r
/-- Under symmetry of `W` and `ker W = 𝓛_1`, `range (W ⊗ 𝐈_m) = 𝓛_m^⊥` (`zeroSumSubspace n m`). -/
theorem range_liftedGossipOp_eq_zeroSumSubspace {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hker : ∀ v : Fin n → ℝ, W *ᵥ v = 0 ↔ ∀ i j : Fin n, v i = v j) :
    LinearMap.range (liftedGossipOp m W).toLinearMap = zeroSumSubspace n m := by
  set T := (liftedGossipOp m W).toLinearMap
  have horth : (LinearMap.range T)ᗮ = LinearMap.ker T := by
    ext y; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.mem_ker]
    exact ⟨fun hy ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((isSymmetric_liftedGossipOp m hSymm (T y) y).symm.trans (hy (T y))),
      fun hy x ↦ by rw [isSymmetric_liftedGossipOp m hSymm x y, hy, inner_zero_right]⟩
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range T), horth,
    ker_liftedGossipOp_eq_consensusSubspace hker, orthogonal_consensusSubspace_eq_zeroSumSubspace]
private abbrev CoordVec (n m : ℕ) : Fin m → Type := fun _ ↦ EuclideanSpace ℝ (Fin n)
private abbrev SwappedDualSpace (n m : ℕ) : Type := PiLp 2 (CoordVec n m)
private noncomputable def dualSwapEquiv (n m : ℕ) :
    DualNodeSpace n m ≃ₗᵢ[ℝ] SwappedDualSpace n m where
  toFun y := WithLp.toLp 2 fun k : Fin m ↦ WithLp.toLp 2 fun i : Fin n ↦ y i k
  invFun z := WithLp.toLp 2 fun i : Fin n ↦ WithLp.toLp 2 fun k : Fin m ↦ z k i
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_comm
private noncomputable def coordDiagOp {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    SwappedDualSpace n m →L[ℝ] SwappedDualSpace n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun k : Fin m ↦ W.toEuclideanLin (z k)
      map_add' := fun z₁ z₂ ↦ WithLp.ofLp_injective 2 <| funext fun k ↦ map_add _ (z₁ k) (z₂ k)
      map_smul' := fun c z ↦ WithLp.ofLp_injective 2 <| funext fun k ↦ map_smul _ c (z k) }
private lemma coordDiagOp_single {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (k : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) : coordDiagOp W (PiLp.single (β := CoordVec n m) 2 k v) =
      PiLp.single (β := CoordVec n m) 2 k (W.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 <| funext fun j ↦ by
    rcases eq_or_ne j k with rfl | hjk <;> [simp [coordDiagOp]; simp [coordDiagOp, hjk]]
private lemma dualSwapEquiv_conj_liftedGossipOp {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ((dualSwapEquiv n m : DualNodeSpace n m →L[ℝ] SwappedDualSpace n m).comp
      (liftedGossipOp m W)).comp
      ((dualSwapEquiv n m).symm : SwappedDualSpace n m →L[ℝ] DualNodeSpace n m) = coordDiagOp W :=
  ContinuousLinearMap.ext fun z ↦ WithLp.ofLp_injective 2 <| funext fun k ↦
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      let y : DualNodeSpace n m := WithLp.toLp 2 fun j : Fin n ↦ WithLp.toLp 2 fun r : Fin m ↦ z r j
      change (liftedGossipOp m W y i) k = (W.toEuclideanLin (z k)) i
      simp [y, liftedGossipOp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Kronecker spectral invariance `λ_max(W ⊗ 𝐈_m) = λ_max(W)` for `m ≥ 1`. -/
theorem lambdaMax_liftedGossipOp {n m : ℕ} [NeZero m] (W : Matrix (Fin n) (Fin n) ℝ) :
    lambdaMax (liftedGossipOp m W) = lambdaMax W.toEuclideanLin.toContinuousLinearMap := by
  have hiso : ‖coordDiagOp (m := m) W‖ = ‖liftedGossipOp m W‖ := by
    rw [← dualSwapEquiv_conj_liftedGossipOp]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦
        by simpa using (liftedGossipOp m W).le_opNorm ((dualSwapEquiv n m).symm z))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        simpa using (((dualSwapEquiv n m : DualNodeSpace n m →L[ℝ] SwappedDualSpace n m).comp
          (liftedGossipOp m W)).comp
          ((dualSwapEquiv n m).symm : SwappedDualSpace n m →L[ℝ] DualNodeSpace n m)).le_opNorm
          (dualSwapEquiv n m y))
  rw [lambdaMax_def, lambdaMax_def, ← hiso]; set T₀ := W.toEuclideanLin.toContinuousLinearMap
  refine le_antisymm ((coordDiagOp (m := m) W).opNorm_le_bound (norm_nonneg T₀) fun z ↦ ?_)
    (T₀.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_)
  · have hsq : ‖coordDiagOp W z‖ ^ 2 ≤ ‖T₀‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T₀.le_opNorm (z k)) 2).trans_eq (mul_pow _ _ 2)
    exact le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)
  · have hle := (coordDiagOp (m := m) W).le_opNorm (PiLp.single (β := CoordVec n m) 2 0 v)
    rwa [coordDiagOp_single, PiLp.norm_single, PiLp.norm_single] at hle
private lemma inner_coordSingle {n m : ℕ} (k : Fin m) (u : EuclideanSpace ℝ (Fin n))
    (z : SwappedDualSpace n m) : ⟪PiLp.single (β := CoordVec n m) 2 k u, z⟫_ℝ = ⟪u, z k⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
/-- Kronecker spectral invariance `λ_{min^+}(W ⊗ 𝐈_m) = λ_{min^+}(W)` for `m ≥ 1`. -/
theorem lambdaMinPos_liftedGossipOp {n m : ℕ} [NeZero m] (W : Matrix (Fin n) (Fin n) ℝ) :
    lambdaMinPos (liftedGossipOp m W) = lambdaMinPos W.toEuclideanLin.toContinuousLinearMap := by
  have hiso : (coordDiagOp (m := m) W).smallestNonzeroSingularValue =
      (liftedGossipOp m W).smallestNonzeroSingularValue := by
    rw [← dualSwapEquiv_conj_liftedGossipOp,
      ContinuousLinearMap.smallestNonzeroSingularValue_comp_linearIsometryEquiv,
      ContinuousLinearMap.smallestNonzeroSingularValue_linearIsometryEquiv_comp]
  rw [lambdaMinPos_def, lambdaMinPos_def, ← hiso]; set T₀ := W.toEuclideanLin.toContinuousLinearMap
  rcases eq_or_ne T₀ 0 with hT0 | hT0
  · have hdiag0 : coordDiagOp (m := m) W = 0 := ContinuousLinearMap.ext fun z ↦
      WithLp.ofLp_injective 2 <| funext fun k ↦ show T₀ (z k) = 0 by simp [hT0]
    simp [hdiag0, hT0]
  obtain ⟨v₀, hv₀_orth, hv₀_norm, hv₀_eq⟩ :=
    T₀.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT0
  let z₀ := PiLp.single (β := CoordVec n m) 2 0 v₀
  have hz₀_orth : z₀ ∈ (LinearMap.ker (coordDiagOp (m := m) W).toLinearMap)ᗮ := fun u hu ↦ by
    rw [real_inner_comm, inner_coordSingle, real_inner_comm]
    exact hv₀_orth (u 0) (congr_fun (congr_arg (WithLp.ofLp (p := 2)) hu) 0)
  have hTz₀ : ‖coordDiagOp W z₀‖ = T₀.smallestNonzeroSingularValue := by
    rw [show z₀ = PiLp.single (β := CoordVec n m) 2 0 v₀ from rfl,
      coordDiagOp_single, PiLp.norm_single]; exact hv₀_eq
  have hdiag_ne : coordDiagOp (m := m) W ≠ 0 := fun h0 ↦
    (T₀.smallestNonzeroSingularValue_pos_iff.mpr hT0).ne' (by simpa [h0] using hTz₀.symm)
  refine le_antisymm ?_ ?_
  · have hle := (coordDiagOp W).smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
      hz₀_orth
    rwa [show ‖z₀‖ = 1 by simp [z₀, PiLp.norm_single, hv₀_norm], mul_one, hTz₀] at hle
  · obtain ⟨w, hw_orth, hw_norm, hw_eq⟩ :=
      (coordDiagOp W).exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hdiag_ne
    have hwk : ∀ k : Fin m, w k ∈ (LinearMap.ker T₀.toLinearMap)ᗮ := fun k u hu ↦ by
      rw [← inner_coordSingle k u w]; refine hw_orth _ ?_
      change coordDiagOp W _ = 0; change W.toEuclideanLin u = 0 at hu
      rw [coordDiagOp_single, hu]; simp
    have hsq : T₀.smallestNonzeroSingularValue ^ 2 ≤ ‖coordDiagOp W w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (coordDiagOp W w),
        show T₀.smallestNonzeroSingularValue ^ 2 =
          ∑ k : Fin m, T₀.smallestNonzeroSingularValue ^ 2 * ‖w k‖ ^ 2 by
            rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, hw_norm, one_pow, mul_one]]
      exact Finset.sum_le_sum fun k _ ↦ sigmaMinPosSq_mul_norm_sq_le (hwk k)
    exact hw_eq ▸ (sq_le_sq₀ T₀.smallestNonzeroSingularValue_nonneg (norm_nonneg _)).mp hsq

/-! ### 4. Consensus-to-Coupled Reduction, Linear Regression, and Vertical Federated Learning -/

/-- Upper bound on `σ_{min^+}^2(𝐀')`: for `n ≥ 2` and any `𝐀' ∈ ℝ^{m × n}` whose kernel is the
consensus line `𝓛_1`, `σ_{min^+}^2(𝐀') ≤ 2 max_i ‖𝐀'_i‖^2`. -/
theorem sigmaMinPosSq_le_two_mul_sup_col_norm_sq {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ)
    (hker : ∀ v : EuclideanSpace ℝ (Fin n), A'.toEuclideanLin v = 0 ↔ ∀ i j : Fin n, v i = v j) :
    sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap ≤ 2 * Finset.univ.sup'
      Finset.univ_nonempty (fun i : Fin n ↦ ‖A'.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) :=
  by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1; let v := e₀ - e₁
  have hv_orth : v ∈ (LinearMap.ker A'.toEuclideanLin.toContinuousLinearMap.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    simp [v, inner_sub_right, e₀, e₁, EuclideanSpace.inner_single_right,
      (hker u).mp (LinearMap.mem_ker.mp hu) i₀ i₁]
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    have horth : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₀, h01.symm]
    rw [norm_sub_sq_real, horth, mul_zero, sub_zero]; simp [e₀, e₁, PiLp.norm_single]; norm_num
  have hcoerc := sigmaMinPosSq_mul_norm_sq_le hv_orth; rw [hv_norm_sq] at hcoerc
  let colSq := fun i : Fin n ↦ ‖A'.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2
  set M_sup := Finset.univ.sup' Finset.univ_nonempty colSq
  have hAv : ‖A'.toEuclideanLin v‖ ^ 2 ≤ 4 * M_sup := by
    change ‖A'.toEuclideanLin (e₀ - e₁)‖ ^ 2 ≤ 4 * M_sup; rw [map_sub]
    nlinarith [parallelogram_law_with_norm ℝ (A'.toEuclideanLin e₀) (A'.toEuclideanLin e₁),
      Finset.le_sup' colSq (Finset.mem_univ i₀), Finset.le_sup' colSq (Finset.mem_univ i₁),
      sq_nonneg ‖A'.toEuclideanLin e₀ + A'.toEuclideanLin e₁‖]
  have hc' : sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap * 2 ≤
    ‖A'.toEuclideanLin v‖ ^ 2 := hcoerc
  linarith
/-- Condition-number lower bound `κ_A = L_A / μ_A ≥ n / 2` for consensus-encoding matrices
with `n ≥ 2` nodes. -/
theorem half_mul_le_cond_of_ker_eq_consensus {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ)
    (hker : ∀ v : EuclideanSpace ℝ (Fin n), A'.toEuclideanLin v = 0 ↔ ∀ i j : Fin n, v i = v j) :
    (n : ℝ) / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖A'.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) /
      ((1 / (n : ℝ)) * sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap) := by
  have hbound := sigmaMinPosSq_le_two_mul_sup_col_norm_sq hn A' hker
  have hclm_ne : A'.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
    have hconst := (hker (EuclideanSpace.single i₀ 1)).mp
      (DFunLike.congr_fun h0 (EuclideanSpace.single i₀ 1)) i₀ i₁
    simp [h01.symm] at hconst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [le_div_iff₀ (mul_pos (one_div_pos.mpr hn_pos) ((sigmaMinPosSq_pos_iff _).mpr hclm_ne))]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcancel : (n : ℝ) / 2 * (1 / (n : ℝ) *
      sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap) =
      sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap / 2 := by field_simp
  linarith

private lemma lapMatrix_top_eq_smul_consensusProjMatrix (n : ℕ) [NeZero n] :
    (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ = (n : ℝ) • Matrix.consensusProjMatrix (Fin n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i j; rw [SimpleGraph.lapMatrix_top, Matrix.smul_apply, Matrix.consensusProjMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.sub_apply, Fintype.card_fin, Matrix.natCast_apply, ↓reduceIte,
      Matrix.of_apply, Pi.one_apply, smul_eq_mul]; field_simp
  · simp [Matrix.natCast_apply, hij, smul_eq_mul, mul_inv_cancel₀ hn0]
private lemma smallestNonzeroSingularValue_consensusProjMatrix {n : ℕ} (hn : 2 ≤ n) :
    ((Matrix.consensusProjMatrix (Fin n)).toEuclideanLin.toContinuousLinearMap
      ).smallestNonzeroSingularValue = 1 := by
  set Pmat := Matrix.consensusProjMatrix (Fin n); set P := Pmat.toEuclideanLin.toContinuousLinearMap
  have hPadj : P.adjoint = P := by
    rw [toEuclideanLin_adjoint_clm, Matrix.transpose_consensusProjMatrix]
  have hPP : ∀ x : EuclideanSpace ℝ (Fin n), P (P x) = P x := fun x ↦ by
    change Pmat.toEuclideanLin (Pmat.toEuclideanLin x) = Pmat.toEuclideanLin x
    rw [← toEuclideanLin_mul_apply, Matrix.consensusProjMatrix_mul_self]
  have hfixed : ∀ x ∈ (LinearMap.ker P.toLinearMap)ᗮ, P x = x := fun x hx ↦ by
    have hker : x - P x ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker]; change P (x - P x) = 0; rw [map_sub, hPP, sub_self]
    have horth := Submodule.sub_mem _ hx (hPadj ▸ apply_mem_ker_adjoint_orthogonal P x)
    exact (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth (x - P x) hker))).symm
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
    obtain ⟨c, hc⟩ := (Matrix.consensusProjMatrix_mulVec_eq_zero_iff _).mp
      (congr_arg (WithLp.ofLp (p := 2)) (DFunLike.congr_fun h0 (EuclideanSpace.single i₀ 1)))
    have hc0 := congr_fun hc i₀; have hc1 := congr_fun hc i₁; simp [h01.symm] at hc0 hc1; linarith
  obtain ⟨u, hu_orth, hu_norm, hu_eq⟩ :=
    P.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hP_ne
  rw [← hu_eq, hfixed u hu_orth, hu_norm]

/-- Tightness witness: on `n ≥ 2` nodes, the complete-graph Laplacian achieves exact coupled
condition number `κ_A = n - 1`. -/
theorem completeGraph_lapMatrix_cond_eq_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∀ v : EuclideanSpace ℝ (Fin n), ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).toEuclideanLin v = 0 ↔
      ∀ i j : Fin n, v i = v j) ∧ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ ‖((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).toEuclideanLin
          (EuclideanSpace.single i 1)‖ ^ 2) / ((1 / (n : ℝ)) * sigmaMinPosSq
          ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).toEuclideanLin.toContinuousLinearMap) =
        (n : ℝ) - 1 := by
  set L := (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ; refine ⟨fun v ↦ ?_, ?_⟩
  · rw [show (L.toEuclideanLin v = 0) ↔ (L *ᵥ v.ofLp = 0) from
      ⟨congr_arg (WithLp.ofLp (p := 2)), fun h ↦ WithLp.ofLp_injective 2 h⟩,
      SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    refine ⟨fun h a b ↦ ?_, fun h a b _ ↦ h a b⟩; rcases eq_or_ne a b with rfl | hab
    · rfl
    · exact h a b (SimpleGraph.Adj.reachable (by simp [hab]))
  · have hcol : ∀ i : Fin n,
        ‖L.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      have hentry : ∀ j : Fin n, ‖(L.toEuclideanLin (EuclideanSpace.single i 1)) j‖ ^ 2 =
          1 + if j = i then (n : ℝ) * ((n : ℝ) - 2) else 0 := fun j ↦ by
        have hj : (L.toEuclideanLin (EuclideanSpace.single i 1)) j = L j i := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hj, Real.norm_eq_abs, sq_abs]
        rcases eq_or_ne j i with rfl | hji
        · simp [L, SimpleGraph.lapMatrix_top, Matrix.natCast_apply]; ring
        · simp [L, SimpleGraph.lapMatrix_top, Matrix.natCast_apply, hji]
      simp_rw [hentry, Finset.sum_add_distrib]; simp; ring
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ ‖L.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) =
        (n : ℝ) * ((n : ℝ) - 1) := by simp_rw [hcol]; exact Finset.sup'_const Finset.univ_nonempty _
    have hclm : L.toEuclideanLin.toContinuousLinearMap =
        (n : ℝ) • (Matrix.consensusProjMatrix (Fin n)).toEuclideanLin.toContinuousLinearMap := by
      rw [show L = (n : ℝ) • Matrix.consensusProjMatrix (Fin n) from
        lapMatrix_top_eq_smul_consensusProjMatrix n, map_smul, map_smul]
    have hσ : sigmaMinPosSq L.toEuclideanLin.toContinuousLinearMap = (n : ℝ) ^ 2 := by
      rw [sigmaMinPosSq_def, hclm, ContinuousLinearMap.smallestNonzeroSingularValue_smul,
        smallestNonzeroSingularValue_consensusProjMatrix hn, mul_one,
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); rw [hsup, hσ]; field_simp

/-- Local `ℓ₂`-regularized linear-regression objective. -/
noncomputable def regLinRegLoss {p d : ℕ} (C : Matrix (Fin p) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖C.toEuclideanLin x - v‖ ^ 2 + (θ / 2) * ‖x‖ ^ 2
theorem regLinRegLoss_def {p d : ℕ} (C : Matrix (Fin p) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regLinRegLoss C v θ x = (1 / 2 : ℝ) * ‖C.toEuclideanLin x - v‖ ^ 2 + (θ / 2) * ‖x‖ ^ 2 := rfl
/-- For `θ > 0`, `regLinRegLoss C v θ` satisfies `IsSmoothStronglyConvex θ (σ_max^2(C) + θ)`. -/
theorem isSmoothStronglyConvex_regLinRegLoss {p d : ℕ} (C : Matrix (Fin p) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) {θ : ℝ} (hθ : 0 < θ) :
    IsSmoothStronglyConvex θ (sigmaMaxSq C.toEuclideanLin.toContinuousLinearMap + θ)
      (regLinRegLoss C v θ) := by
  set M := C.toEuclideanLin.toContinuousLinearMap
  have hcd : ContDiff ℝ 1 (regLinRegLoss C v θ) :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (M.contDiff.sub contDiff_const))).add
      (contDiff_const.mul (contDiff_norm_sq ℝ))
  refine ⟨hθ, le_add_of_nonneg_left (sigmaMaxSq_nonneg M), hcd, fun x₁ x₂ ↦ ?_⟩
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖M x - v‖ ^ 2)
      ((innerSL ℝ (M x₁ - v)).comp M) x₁ := by
    convert (hasFDerivAt_half_norm_sq (M x₁ - v)).comp x₁ (M.hasFDerivAt.sub_const v) using 1; rfl
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (θ / 2) * ‖x‖ ^ 2)
      (θ • innerSL ℝ x₁) x₁ := by
    convert (hasFDerivAt_half_norm_sq x₁).const_mul θ using 1; ext x; ring
  have hderiv : HasFDerivAt (regLinRegLoss C v θ)
      (((innerSL ℝ (M x₁ - v)).comp M) + θ • innerSL ℝ x₁) x₁ := h1.add h2
  have hbreg : bregmanDivergence (regLinRegLoss C v θ) x₂ x₁ =
      (1 / 2 : ℝ) * ‖M (x₂ - x₁)‖ ^ 2 + (θ / 2) * ‖x₂ - x₁‖ ^ 2 := by
    rw [hderiv.bregmanDivergence_eq, regLinRegLoss_def, regLinRegLoss_def]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    change 1 / 2 * ‖M x₂ - v‖ ^ 2 + θ / 2 * ‖x₂‖ ^ 2 - (1 / 2 * ‖M x₁ - v‖ ^ 2 + θ / 2 * ‖x₁‖ ^ 2) -
      (⟪M x₁ - v, M (x₂ - x₁)⟫_ℝ + θ * ⟪x₁, x₂ - x₁⟫_ℝ) = _
    have hnorm2 := norm_add_sq_real x₁ (x₂ - x₁); rw [add_sub_cancel] at hnorm2
    rw [show M x₂ - v = (M x₁ - v) + M (x₂ - x₁) by rw [map_sub]; abel,
      norm_add_sq_real (M x₁ - v) (M (x₂ - x₁)), hnorm2]; ring
  rw [hbreg]; have hupp := norm_apply_sq_le_sigmaMaxSq_mul_norm_sq M (x₂ - x₁)
  exact ⟨le_add_of_nonneg_left (by positivity), by linarith⟩
section VerticalFederatedLearning
variable {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
/-- Node primal dimensions for the vertical federated learning reduction. -/
def vflDim (m : ℕ) (d : Fin n → ℕ) (i : Fin n) : ℕ := if i = 0 then d i + m else d i
theorem vflDim_def (m : ℕ) (d : Fin n → ℕ) (i : Fin n) :
    vflDim m d i = if i = 0 then d i + m else d i := rfl
/-- Vertical federated learning coupled-constraint matrices `𝐀_0 = (𝐅_0  -𝐈_m)` and
`𝐀_i = 𝐅_i` (`i ≠ 0`). -/
def vflConstraintMatrix (F : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (i : Fin n) :
    Matrix (Fin m) (Fin (vflDim m d i)) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.val < d i then F i r ⟨c.val, hc⟩ else if r.val = c.val - d i then -1 else 0
/-- Packing `(w, z)` into `PrimalSpace n (vflDim m d)` by stacking `z` onto node `0`. -/
def vflPackPrimal (w : PrimalSpace n d) (z : EuclideanSpace ℝ (Fin m)) :
    PrimalSpace n (vflDim m d) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun c ↦
    if hc : c.val < d i then w i ⟨c.val, hc⟩ else z ⟨c.val - d i, by
      have hlt : c.val < vflDim m d i := c.isLt; unfold vflDim at hlt; split_ifs at hlt <;> omega⟩
/-- Local node objectives for the vertical federated learning reduction. -/
def vflNodeObj (loss : EuclideanSpace ℝ (Fin m) → ℝ)
    (reg : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (i : Fin n) (xi : EuclideanSpace ℝ (Fin (vflDim m d i))) : ℝ :=
  reg i (WithLp.toLp 2 fun c : Fin (d i) ↦
    xi ⟨c.val, by have := c.isLt; unfold vflDim; split_ifs <;> omega⟩) +
    if hi : i = 0 then
      loss (WithLp.toLp 2 fun r : Fin m ↦ xi ⟨d i + r.val, by unfold vflDim; simp [hi]⟩)
    else 0
/-- Node-wise action of `vflConstraintMatrix F i` on `vflPackPrimal w z`. -/
theorem vflConstraintMatrix_packPrimal_apply (F : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (w : PrimalSpace n d) (z : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (vflConstraintMatrix F i).toEuclideanLin (vflPackPrimal w z i) =
      (F i).toEuclideanLin (w i) - if i = 0 then z else 0 := by
  ext r; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.sub_apply]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]
    let e : Fin (d 0 + m) ≃ Fin (vflDim m d 0) := finCongr (by simp [vflDim_def])
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hl : ∑ c : Fin (d 0), vflConstraintMatrix F 0 r (e (Fin.castAdd m c)) *
        (vflPackPrimal w z 0) (e (Fin.castAdd m c)) = ∑ c : Fin (d 0), F 0 r c * w 0 c :=
      Finset.sum_congr rfl fun c _ ↦ by
        have he : (e (Fin.castAdd m c)).val = c.val := rfl
        simp [vflConstraintMatrix, vflPackPrimal, he, c.isLt]
    have ht : ∀ k : Fin m, vflConstraintMatrix F 0 r (e (Fin.natAdd (d 0) k)) *
        (vflPackPrimal w z 0) (e (Fin.natAdd (d 0) k)) = if r = k then -z k else 0 := fun k ↦ by
      have he : (e (Fin.natAdd (d 0) k)).val = d 0 + k.val := rfl
      have hnot : ¬ (e (Fin.natAdd (d 0) k)).val < d 0 := by rw [he]; omega
      simp only [vflConstraintMatrix, Matrix.of_apply, vflPackPrimal, WithLp.ofLp_toLp,
        dite_eq_right hnot, show (e (Fin.natAdd (d 0) k)).val - d 0 = k.val by rw [he]; omega,
        Fin.val_inj]
      split_ifs with hrk <;> [subst hrk; skip] <;> simp
    simp_rw [hl, ht]; simp [sub_eq_add_neg]
  · simp only [hi, ↓reduceIte, PiLp.zero_apply, sub_zero]
    let e : Fin (d i) ≃ Fin (vflDim m d i) := finCongr (by simp [vflDim_def, hi])
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have he : (e c).val = c.val := rfl; simp [vflConstraintMatrix, vflPackPrimal, he, c.isLt]
/-- Total coupled sum `∑_i 𝐀_i x_i = ∑_i 𝐅_i w_i - z`. -/
theorem sum_vflConstraintMatrix_apply (F : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (w : PrimalSpace n d) (z : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, (vflConstraintMatrix F i).toEuclideanLin (vflPackPrimal w z i) =
      (∑ i : Fin n, (F i).toEuclideanLin (w i)) - z := by
  simp_rw [vflConstraintMatrix_packPrimal_apply, Finset.sum_sub_distrib]; simp
/-- Vertical federated learning coupled-constraint equivalence. -/
theorem vfl_coupledConstraint_iff (F : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (w : PrimalSpace n d) (z : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, (vflConstraintMatrix F i).toEuclideanLin (vflPackPrimal w z i) = 0 ↔
      ∑ i : Fin n, (F i).toEuclideanLin (w i) = z := by
  rw [sum_vflConstraintMatrix_apply, sub_eq_zero]
/-- Vertical federated learning separable objective equivalence. -/
theorem separableObj_vflNodeObj (loss : EuclideanSpace ℝ (Fin m) → ℝ)
    (reg : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (w : PrimalSpace n d) (z : EuclideanSpace ℝ (Fin m)) :
    separableObj (vflNodeObj loss reg) (vflPackPrimal w z) = loss z + ∑ i : Fin n, reg i (w i) := by
  rw [separableObj_def]
  have hreg : ∀ i : Fin n, (WithLp.toLp 2 fun c : Fin (d i) ↦
      (vflPackPrimal w z i) ⟨c.val, by have := c.isLt; unfold vflDim; split_ifs <;> omega⟩) = w i :=
    fun i ↦ by ext c; simp [vflPackPrimal, c.isLt]
  have hpred : (WithLp.toLp 2 fun r : Fin m ↦ (vflPackPrimal w z 0)
      ⟨d 0 + r.val, by unfold vflDim; simp⟩) = z := by
    ext r; simp [vflPackPrimal, show ¬ d 0 + r.val < d 0 by omega,
      show d 0 + r.val - d 0 = r.val by omega]
  have hnode : ∀ i : Fin n, vflNodeObj loss reg i (vflPackPrimal w z i) =
      reg i (w i) + if i = 0 then loss z else 0 := fun i ↦ by
    dsimp [vflNodeObj]; rw [hreg i]; split_ifs with hi <;> [subst hi; rfl]; rw [hpred]
  simp_rw [hnode, Finset.sum_add_distrib]; simp [add_comm]
end VerticalFederatedLearning
end Papers.arxiv_2407_02020
