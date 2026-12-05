/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2403_03331.Primitives
public import Papers.arxiv_2403_03331.Tightening

/-!
# Semidefinite Relaxations of Verification Objectives, Primitive Steps, and Initial Sets

Semidefinite relaxation framework for performance verification of first-order methods on parametric
quadratic programs (`arXiv:2403.03331`), covering the lifted objective, primitive affine and
element-wise maximum steps, proximal operator constraint tables, and initial iterate / parameter set
relaxations:

1. **PSD product trace and objective reformulation (`vpObjExact`, `vpObjRelaxed`)**:
   nonnegativity of `trace(A B)` bridging `ProperCone.psdCone` and `Matrix.PosSemidef`, upper bound
   `vpObjExact x y ≤ vpObjRelaxed M` under `(Matrix.rankOneLift M (Sum.elim x y)).PosSemidef`,
   exactness at `Matrix.vecMulVec (Sum.elim x y) (Sum.elim x y)`, and trajectory soundness for
   `IsVerifiedWithin` and `vpOptVal`.
2. **Primitive step relaxations (`affineExactSet`, `affineRelaxSet`, `maxExactSet`,
   `maxRelaxSet`)**: unconditional inclusions `affineExactSet D A B ⊆ affineRelaxSet D A B` and
   `maxExactSet ⊆ maxRelaxSet`, plus unique fiber solvability and nonemptiness when `IsUnit D.det`.
3. **Lifted proximal constraints (`IsQuadLinearLift`, `nonnegComplTraceMat`, `IsNonnegProxRelaxed`,
   `IsBoxProxRelaxed`, `l1PosComplTraceMat`, `l1NegComplTraceMat`, `IsL1ProxRelaxed2d`,
   `IsL1ProxRelaxed3d`)**: soundness for quadratic, nonnegative-orthant, box, and both `2d × 2d`
   and `3d × 3d` `ℓ₁` soft-thresholding lifts.
4. **Initial and parameter set relaxations (`hypercubeExactSet`, `hypercubeRelaxSet`,
   `polyhedraExactSet`, `polyhedraRelaxSet`, `l1BallPolyMat`, `l1BallPolyRhs`, `l2BallExactSet`,
   `l2BallRelaxSet`)**: unconditional inclusions `F ⊆ G`, converse projection recoveries with
   sharpness counterexamples, and `ℓ₁`/`ℓ_∞`-ball polyhedral and hypercube reductions.
5. **Concrete `[Nontrivial]` `Fin 2` witnesses**: strict SDP relaxation gaps in
   `maxRelaxSet \ maxExactSet` and `affineRelaxSet \ affineExactSet`, plus positive and negative
   witnesses for every new set and proximal predicate.

## Main declarations

- `trace_mul_nonneg_of_mem_psdCone`, `posSemidef_mem_psdCone_and_trace_mul_nonneg`, `vpObjExact`,
  `vpObjRelaxed`, `vpObjExact_le_vpObjRelaxed`, `vpObjRelaxed_exact_at_vecMulVec`,
  `isVerifiedWithin_of_trajectory_sdp_lift`, `vpOptVal_le_of_trajectory_sdp_lift`,
  `vpOptVal_le_sSup_vpObjRelaxed`.
- `affineExactSet`, `affineRelaxSet`, `posSemidef_and_isSymm_of_mem_affineRelaxSet`,
  `affineExactSet_subset_affineRelaxSet`, `existsUnique_mem_affineExactSet`,
  `affineExactSet_nonempty_of_isUnit_det`, `maxExactSet`, `maxRelaxSet`,
  `maxExactSet_subset_maxRelaxSet`.
- `IsQuadLinearLift`, `isQuadLinearLift_iff_mem_affineRelaxSet`,
  `isQuadLinearLift_vecMulVec_of_mulVec_eq`, `isQuadLinearLift_table1_literal`,
  `isQuadLinearLift_of_isCoordProxMin_scaledQuad`,
  `isQuadLinearLift_of_isCoordProxMin_scaledHalfQuad`, `nonnegComplTraceMat`,
  `trace_nonnegComplTraceMat_mul_vecMulVec`, `trace_nonnegComplTraceMat_mul_fromBlocks`,
  `IsNonnegProxRelaxed`, `isNonnegProxRelaxed_vecMulVec_iff_eq_vecMax`,
  `isNonnegProxRelaxed_vecMulVec_of_isSetProxMin`, `IsBoxProxRelaxed`,
  `isBoxProxRelaxed_vecMulVec_of_eq_min_max`, `exists_isBoxProxRelaxed_of_eq_boxClip`,
  `l1PosComplTraceMat`, `l1NegComplTraceMat`, `trace_l1PosComplTraceMat_mul_vecMulVec`,
  `trace_l1NegComplTraceMat_mul_vecMulVec`, `table1_l1Prox_M4_dim_mismatch`, `IsL1ProxRelaxed2d`,
  `IsL1ProxRelaxed3d`, `isL1ProxRelaxed2d_of_isL1ProxRelaxed3d`,
  `exists_isL1ProxRelaxed2d_of_eq_softThresholdMax`,
  `exists_isL1ProxRelaxed3d_of_eq_softThresholdMax`, `exists_isL1ProxRelaxed_of_isCoordProxMin`.
- `hypercubeExactSet`, `hypercubeRelaxSet`, `mem_hypercubeRelaxSet_iff_isRltRelaxedBox`,
  `hypercubeExactSet_subset_hypercubeRelaxSet`, `mem_boxSet_of_mem_hypercubeRelaxSet`,
  `exists_mem_hypercubeRelaxSet_iff_mem_boxSet`, `hypercubeRelaxSet_not_mem_boxSet_of_gt_fin2`,
  `polyhedraExactSet`, `polyhedraRelaxSet`, `polyhedraExactSet_subset_polyhedraRelaxSet`,
  `exists_mem_polyhedraExactSet_iff_isQPFeasible`, `exists_mem_polyhedraRelaxSet_iff_isQPFeasible`,
  `l1BallPolyMat`, `l1BallPolyRhs`, `l1Ball_norm_le_iff_exists_isQPFeasible`,
  `l1Ball_norm_le_iff_exists_mem_polyhedraRelaxSet`, `linfBall_vecMulVec_mem_hypercubeRelaxSet`,
  `linfBall_norm_le_iff_exists_mem_hypercubeRelaxSet`, `prop7_l2Ball_M_dim_mismatch`,
  `l2BallExactSet`, `l2BallRelaxSet`, `l2BallExactSet_subset_l2BallRelaxSet`,
  `norm_sub_le_of_mem_l2BallRelaxSet`, `exists_mem_l2BallRelaxSet_iff_norm_sub_le`,
  `l2BallRelaxSet_neg_radius_sharpness`.
- `maxRelaxSet_strict_gap_witness_fin2`, `affineRelaxSet_witnesses_fin2`,
  `proxRelaxed_witnesses_fin2`, `initialSetRelax_witnesses_fin2`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:sdp_obj}`,
  `\label{lemma:psd_matrix_prod_trace}` (lines 709–734, 2285–2320):
  `trace_mul_nonneg_of_mem_psdCone`, `posSemidef_mem_psdCone_and_trace_mul_nonneg`, `vpObjExact`,
  `vpObjRelaxed`, `vpObjExact_le_vpObjRelaxed`, `vpObjRelaxed_exact_at_vecMulVec`,
  `isVerifiedWithin_of_trajectory_sdp_lift`, `vpOptVal_le_of_trajectory_sdp_lift`,
  `vpOptVal_le_sSup_vpObjRelaxed`.
- `\label{sec:cvx_algsteps}`, `\label{apx:proof_affine_relax}`
  (lines 744–795, 2321–2350): `affineExactSet`, `affineRelaxSet`,
  `posSemidef_and_isSymm_of_mem_affineRelaxSet`, `affineExactSet_subset_affineRelaxSet`,
  `existsUnique_mem_affineExactSet`, `affineExactSet_nonempty_of_isUnit_det`,
  `affineRelaxSet_witnesses_fin2`.
- `\label{prop:max_relax}`, `\label{apx:proof_max_relax}` (lines 797–829, 2351–2399):
  `maxExactSet`, `maxRelaxSet`, `maxExactSet_subset_maxRelaxSet`,
  `maxRelaxSet_strict_gap_witness_fin2`.
- `\label{tab:proxoper_constraints}` (lines 835–952): `IsQuadLinearLift`,
  `isQuadLinearLift_iff_mem_affineRelaxSet`, `isQuadLinearLift_vecMulVec_of_mulVec_eq`,
  `isQuadLinearLift_table1_literal`, `isQuadLinearLift_of_isCoordProxMin_scaledQuad`,
  `isQuadLinearLift_of_isCoordProxMin_scaledHalfQuad`, `nonnegComplTraceMat`,
  `trace_nonnegComplTraceMat_mul_vecMulVec`, `trace_nonnegComplTraceMat_mul_fromBlocks`,
  `IsNonnegProxRelaxed`, `isNonnegProxRelaxed_vecMulVec_iff_eq_vecMax`,
  `isNonnegProxRelaxed_vecMulVec_of_isSetProxMin`, `IsBoxProxRelaxed`,
  `isBoxProxRelaxed_vecMulVec_of_eq_min_max`, `exists_isBoxProxRelaxed_of_eq_boxClip`,
  `l1PosComplTraceMat`, `l1NegComplTraceMat`, `trace_l1PosComplTraceMat_mul_vecMulVec`,
  `trace_l1NegComplTraceMat_mul_vecMulVec`, `table1_l1Prox_M4_dim_mismatch`, `IsL1ProxRelaxed2d`,
  `IsL1ProxRelaxed3d`, `isL1ProxRelaxed2d_of_isL1ProxRelaxed3d`,
  `exists_isL1ProxRelaxed2d_of_eq_softThresholdMax`,
  `exists_isL1ProxRelaxed3d_of_eq_softThresholdMax`, `exists_isL1ProxRelaxed_of_isCoordProxMin`,
  `proxRelaxed_witnesses_fin2`.
- `\label{prop:hypercube_relax}`, `\label{apx:proof_hypercube_relax}` (lines 958–985, 2400–2415):
  `hypercubeExactSet`, `hypercubeRelaxSet`, `mem_hypercubeRelaxSet_iff_isRltRelaxedBox`,
  `hypercubeExactSet_subset_hypercubeRelaxSet`, `mem_boxSet_of_mem_hypercubeRelaxSet`,
  `exists_mem_hypercubeRelaxSet_iff_mem_boxSet`, `hypercubeRelaxSet_not_mem_boxSet_of_gt_fin2`.
- `\label{prop:polyhedra_relax}`, `\label{apx:proof_polyhedra_relax}` (lines 988–1035, 2419–2451):
  `polyhedraExactSet`, `polyhedraRelaxSet`, `polyhedraExactSet_subset_polyhedraRelaxSet`,
  `exists_mem_polyhedraExactSet_iff_isQPFeasible`, `exists_mem_polyhedraRelaxSet_iff_isQPFeasible`,
  `l1BallPolyMat`, `l1BallPolyRhs`, `l1Ball_norm_le_iff_exists_isQPFeasible`,
  `l1Ball_norm_le_iff_exists_mem_polyhedraRelaxSet`, `linfBall_vecMulVec_mem_hypercubeRelaxSet`,
  `linfBall_norm_le_iff_exists_mem_hypercubeRelaxSet`.
- `\label{prop:l2ball_relax}`, `\label{apx:proof_l2_ball_relax}` (lines 1036–1055, 2452–2468):
  `prop7_l2Ball_M_dim_mismatch`, `l2BallExactSet`, `l2BallRelaxSet`,
  `l2BallExactSet_subset_l2BallRelaxSet`, `norm_sub_le_of_mem_l2BallRelaxSet`,
  `exists_mem_l2BallRelaxSet_iff_norm_sub_le`, `l2BallRelaxSet_neg_radius_sharpness`,
  `initialSetRelax_witnesses_fin2`.

## Formalization notes

1. **Table 1 Row 1 (`\label{tab:proxoper_constraints}`, lines 845–862)**: per
   `table1_quadProx_counterexample` (`Primitives.lean`), $(A + \lambda I) z = v - b$ omits the
   factor $2$ and $\lambda$-scaling. Soundness of `IsQuadLinearLift` is proved for both the literal
   equation (`isQuadLinearLift_table1_literal`) and the sharp proximal systems
   (`isQuadLinearLift_of_isCoordProxMin_scaledQuad`,
   `isQuadLinearLift_of_isCoordProxMin_scaledHalfQuad`).
2. **Table 1 Row 4 (`\label{tab:proxoper_constraints}`, lines 915–920 vs 936–941)**:
   $M_3 = [I, -I] M_4 [I; -I]$ requires $M_4 \in \mathbb{S}^{2d \times 2d}$, whereas lifting
   $[z; y; w]$ requires $M_4 \in \mathbb{S}^{3d \times 3d}$ (`2 * |d| ≠ 3 * |d|` for nonempty `d`,
   `table1_l1Prox_M4_dim_mismatch`). Both consistent repairs `IsL1ProxRelaxed2d` and
   `IsL1ProxRelaxed3d` are formalized with an explicit submatrix projection between them.
3. **Proposition 7 (`\label{prop:l2ball_relax}`, line 1040)**: writes
   $F, G \subseteq \mathbb{R}^d \times \mathbb{S}^{2d \times 2d}$, whereas $M = z z^\top$ and
   `rankOneLift M z` for $z \in \mathbb{R}^d$ require $M \in \mathbb{S}^{d \times d}$
   (`prop7_l2Ball_M_dim_mismatch`); repaired via `M : Matrix d d ℝ` in `l2BallExactSet` and
   `l2BallRelaxSet`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. PSD Product Trace and Objective SDP Relaxation -/

section PsdTrace
variable {d : Type*} [Fintype d]

/-- For `A, B ∈ ProperCone.psdCone d`, `inner ℝ A B = (A.toMatrix * B.toMatrix).trace ≥ 0`. -/
theorem trace_mul_nonneg_of_mem_psdCone {A B : Matrix.SymmFrobenius d}
    (hA : A ∈ ProperCone.psdCone d) (hB : B ∈ ProperCone.psdCone d) :
    inner ℝ A B = (A.toMatrix * B.toMatrix).trace ∧ 0 ≤ (A.toMatrix * B.toMatrix).trace :=
  ⟨Matrix.SymmFrobenius.inner_eq_trace_mul A B,
    (ProperCone.mem_psdCone_iff.mp hA).trace_mul_nonneg (ProperCone.mem_psdCone_iff.mp hB)⟩

/-- Positive semidefinite matrices `A, B : Matrix d d ℝ` lift into `ProperCone.psdCone d` and
satisfy `0 ≤ (A * B).trace`. -/
theorem posSemidef_mem_psdCone_and_trace_mul_nonneg {A B : Matrix d d ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.SymmFrobenius.ofIsSymm A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) ∈
        ProperCone.psdCone d ∧
      Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian) ∈
        ProperCone.psdCone d ∧ 0 ≤ (A * B).trace := by
  let As := Matrix.SymmFrobenius.ofIsSymm A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  let Bs := Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
  have hAs : As ∈ ProperCone.psdCone d := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact hA
  have hBs : Bs ∈ ProperCone.psdCone d := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact hB
  have htr := (trace_mul_nonneg_of_mem_psdCone hAs hBs).2
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at htr
  exact ⟨hAs, hBs, htr⟩

/-- Exact verification objective `‖WithLp.toLp 2 (x - y)‖ ^ 2` on `d → ℝ`. -/
noncomputable def vpObjExact (x y : d → ℝ) : ℝ := ‖WithLp.toLp 2 (x - y)‖ ^ 2
lemma vpObjExact_def (x y : d → ℝ) : vpObjExact x y = ‖WithLp.toLp 2 (x - y)‖ ^ 2 := rfl

/-- Dot-product form `(x - y) ⬝ᵥ (x - y)` of `vpObjExact x y`. -/
theorem vpObjExact_eq_dotProduct (x y : d → ℝ) : vpObjExact x y = (x - y) ⬝ᵥ (x - y) := by
  rw [vpObjExact_def, norm_toLp_two_sq_eq_dotProduct]

@[simp, grind =] lemma vpObjExact_self (x : d → ℝ) : vpObjExact x x = 0 := by
  simp [vpObjExact_eq_dotProduct]

/-- Symmetry `vpObjExact x y = vpObjExact y x`. -/
theorem vpObjExact_comm (x y : d → ℝ) : vpObjExact x y = vpObjExact y x := by
  rw [vpObjExact_eq_dotProduct, vpObjExact_eq_dotProduct]
  simp only [dotProduct, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity `0 ≤ vpObjExact x y`. -/
theorem vpObjExact_nonneg (x y : d → ℝ) : 0 ≤ vpObjExact x y := sq_nonneg _

end PsdTrace

section RelaxedObj
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Linearized SDP verification objective `(Matrix.diffSqMat d * M).trace`. -/
noncomputable def vpObjRelaxed (M : Matrix (d ⊕ d) (d ⊕ d) ℝ) : ℝ := (Matrix.diffSqMat d * M).trace
lemma vpObjRelaxed_def (M : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
    vpObjRelaxed M = (Matrix.diffSqMat d * M).trace := rfl
@[simp, grind =] lemma vpObjRelaxed_zero : vpObjRelaxed (0 : Matrix (d ⊕ d) (d ⊕ d) ℝ) = 0 := by
  simp [vpObjRelaxed_def]

/-- Additivity of `vpObjRelaxed`. -/
theorem vpObjRelaxed_add (M₁ M₂ : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
    vpObjRelaxed (M₁ + M₂) = vpObjRelaxed M₁ + vpObjRelaxed M₂ := by
  rw [vpObjRelaxed_def, vpObjRelaxed_def, vpObjRelaxed_def, Matrix.mul_add, Matrix.trace_add]

/-- Scalar homogeneity of `vpObjRelaxed`. -/
theorem vpObjRelaxed_smul (c : ℝ) (M : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
    vpObjRelaxed (c • M) = c * vpObjRelaxed M := by
  rw [vpObjRelaxed_def, vpObjRelaxed_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

@[simp, grind =] lemma vpObjRelaxed_vecMulVec (x y : d → ℝ) :
    vpObjRelaxed (Matrix.vecMulVec (Sum.elim x y) (Sum.elim x y)) = vpObjExact x y := by
  rw [vpObjRelaxed_def, vpObjExact_def, Matrix.trace_diffSqMat_mul_vecMulVec_eq_norm_sq]

/-- Nonnegativity `0 ≤ vpObjRelaxed M` for `M.PosSemidef`. -/
theorem vpObjRelaxed_nonneg_of_posSemidef {M : Matrix (d ⊕ d) (d ⊕ d) ℝ} (hM : M.PosSemidef) :
    0 ≤ vpObjRelaxed M := by
  rw [vpObjRelaxed_def]
  exact (posSemidef_mem_psdCone_and_trace_mul_nonneg Matrix.posSemidef_diffSqMat hM).2.2

/-- **Objective SDP relaxation bound**: `(Matrix.rankOneLift M (Sum.elim x y)).PosSemidef` implies
`vpObjExact x y ≤ vpObjRelaxed M`. -/
theorem vpObjExact_le_vpObjRelaxed {M : Matrix (d ⊕ d) (d ⊕ d) ℝ} {x y : d → ℝ}
    (hM : (Matrix.rankOneLift M (Sum.elim x y)).PosSemidef) : vpObjExact x y ≤ vpObjRelaxed M := by
  rw [vpObjExact_def, vpObjRelaxed_def]; exact Matrix.norm_sq_sub_le_trace_diffSqMat_mul hM

/-- **Exactness of the rank-one objective lift** at `vecMulVec (Sum.elim x y) (Sum.elim x y)`. -/
theorem vpObjRelaxed_exact_at_vecMulVec (x y : d → ℝ) :
    let v := Sum.elim x y; let M := Matrix.vecMulVec v v
    (Matrix.rankOneLift M v).PosSemidef ∧ vpObjRelaxed M = vpObjExact x y :=
  ⟨Matrix.posSemidef_rankOneLift_self _, vpObjRelaxed_vecMulVec x y⟩

/-- **Trajectory SDP upper-bound soundness (`IsVerifiedWithin`)**: if every feasible `K`-step
trajectory admits a `rankOneLift`-feasible matrix `M` for `(z K, z (K - 1))` with
`vpObjRelaxed M ≤ u`, then `IsVerifiedWithin T Z Θ_set K u` holds. -/
theorem isVerifiedWithin_of_trajectory_sdp_lift {Θ : Type*}
    (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ) (K : ℕ) {u : ℝ}
    (hlift : ∀ (z : ℕ → d → ℝ) (θ : Θ), z 0 ∈ Z → θ ∈ Θ_set → IsFOMTrajectory T θ K z →
      ∃ M : Matrix (d ⊕ d) (d ⊕ d) ℝ,
        (Matrix.rankOneLift M (Sum.elim (z K) (z (K - 1)))).PosSemidef ∧ vpObjRelaxed M ≤ u) :
    IsVerifiedWithin T Z Θ_set K u := by
  rw [isVerifiedWithin_iff_trajectory]; intro z θ hz₀ hθ htraj
  obtain ⟨M, hM, hle⟩ := hlift z θ hz₀ hθ htraj
  rw [← vpObjExact_def]; exact (vpObjExact_le_vpObjRelaxed hM).trans hle

/-- **Optimal-value SDP upper-bound soundness (`vpOptVal`)**: on nonempty `Z ×ˢ Θ_set`, trajectory
SDP lift bounds imply `vpOptVal T Z Θ_set K ≤ u` and `IsVerifiedWithin T Z Θ_set K u`. -/
theorem vpOptVal_le_of_trajectory_sdp_lift {Θ : Type*}
    (T : Θ → (d → ℝ) → (d → ℝ)) {Z : Set (d → ℝ)} {Θ_set : Set Θ} (K : ℕ) {u : ℝ}
    (hne : (Z ×ˢ Θ_set).Nonempty)
    (hlift : ∀ (z : ℕ → d → ℝ) (θ : Θ), z 0 ∈ Z → θ ∈ Θ_set → IsFOMTrajectory T θ K z →
      ∃ M : Matrix (d ⊕ d) (d ⊕ d) ℝ,
        (Matrix.rankOneLift M (Sum.elim (z K) (z (K - 1)))).PosSemidef ∧ vpObjRelaxed M ≤ u) :
    vpOptVal T Z Θ_set K ≤ u ∧ IsVerifiedWithin T Z Θ_set K u := by
  have hver := isVerifiedWithin_of_trajectory_sdp_lift T Z Θ_set K hlift
  exact ⟨(isVerifiedWithin_iff_vpOptVal_le hne
    (bddAbove_vpResidualSq_of_isVerifiedWithin hver) u).mp hver, hver⟩

/-- **Supremum SDP relaxation bound**: if `(Z ×ˢ Θ_set).Nonempty`, `vpObjRelaxed '' G_sdp` is
bounded above, and every feasible trajectory admits `M ∈ G_sdp` lifting `(z K, z (K - 1))`, then
`vpOptVal T Z Θ_set K ≤ sSup (vpObjRelaxed '' G_sdp)`. -/
theorem vpOptVal_le_sSup_vpObjRelaxed {Θ : Type*}
    (T : Θ → (d → ℝ) → (d → ℝ)) {Z : Set (d → ℝ)} {Θ_set : Set Θ} (K : ℕ)
    {G_sdp : Set (Matrix (d ⊕ d) (d ⊕ d) ℝ)} (hne : (Z ×ˢ Θ_set).Nonempty)
    (hbdd : BddAbove (vpObjRelaxed '' G_sdp))
    (hlift : ∀ (z : ℕ → d → ℝ) (θ : Θ), z 0 ∈ Z → θ ∈ Θ_set → IsFOMTrajectory T θ K z →
      ∃ M ∈ G_sdp, (Matrix.rankOneLift M (Sum.elim (z K) (z (K - 1)))).PosSemidef) :
    vpOptVal T Z Θ_set K ≤ sSup (vpObjRelaxed '' G_sdp) ∧
      IsVerifiedWithin T Z Θ_set K (sSup (vpObjRelaxed '' G_sdp)) := by
  refine vpOptVal_le_of_trajectory_sdp_lift T K hne fun z θ hz₀ hθ htraj ↦ ?_
  obtain ⟨M, hMG, hMpsd⟩ := hlift z θ hz₀ hθ htraj
  exact ⟨M, hMpsd, le_csSup hbdd ⟨M, hMG, rfl⟩⟩

end RelaxedObj

/-! ### 2. Primitive Affine and Element-Wise Maximum Step Relaxations -/

section AffineRelax
variable {k d d₁ n : Type*} [Fintype d] [Fintype d₁] [Fintype n]

/-- Exact rank-one lifted constraint set `F` for `D *ᵥ y = A *ᵥ x + B *ᵥ q`. -/
def affineExactSet (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) :
    Set ((d → ℝ) × (d₁ → ℝ) × (n → ℝ) × Matrix d d ℝ × Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ) :=
  {p | IsAffineStep D A B p.2.2.1 p.2.1 p.1 ∧ p.2.2.2.1 = Matrix.vecMulVec p.1 p.1 ∧
    p.2.2.2.2 = Matrix.vecMulVec (Sum.elim p.2.1 p.2.2.1) (Sum.elim p.2.1 p.2.2.1)}
lemma affineExactSet_def (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) :
    affineExactSet D A B = {p | IsAffineStep D A B p.2.2.1 p.2.1 p.1 ∧
      p.2.2.2.1 = Matrix.vecMulVec p.1 p.1 ∧
      p.2.2.2.2 = Matrix.vecMulVec (Sum.elim p.2.1 p.2.2.1) (Sum.elim p.2.1 p.2.2.1)} := rfl
@[simp, grind =] lemma mem_affineExactSet_iff {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ}
    {B : Matrix k n ℝ} {y : d → ℝ} {x : d₁ → ℝ} {q : n → ℝ}
    {M₁ : Matrix d d ℝ} {M₂ : Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ} :
    (y, x, q, M₁, M₂) ∈ affineExactSet D A B ↔ D *ᵥ y = A *ᵥ x + B *ᵥ q ∧
      M₁ = Matrix.vecMulVec y y ∧ M₂ = Matrix.vecMulVec (Sum.elim x q) (Sum.elim x q) := by
  simp [affineExactSet_def]

/-- Semidefinite relaxation set `G` for `D *ᵥ y = A *ᵥ x + B *ᵥ q`. -/
def affineRelaxSet (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) :
    Set ((d → ℝ) × (d₁ → ℝ) × (n → ℝ) × Matrix d d ℝ × Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ) :=
  {p | IsAffineStep D A B p.2.2.1 p.2.1 p.1 ∧
    D * p.2.2.2.1 * Dᵀ = Matrix.fromCols A B * p.2.2.2.2 * (Matrix.fromCols A B)ᵀ ∧
    (Matrix.rankOneLift p.2.2.2.1 p.1).PosSemidef ∧
    (Matrix.rankOneLift p.2.2.2.2 (Sum.elim p.2.1 p.2.2.1)).PosSemidef}
lemma affineRelaxSet_def (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) :
    affineRelaxSet D A B = {p | IsAffineStep D A B p.2.2.1 p.2.1 p.1 ∧
      D * p.2.2.2.1 * Dᵀ = Matrix.fromCols A B * p.2.2.2.2 * (Matrix.fromCols A B)ᵀ ∧
      (Matrix.rankOneLift p.2.2.2.1 p.1).PosSemidef ∧
      (Matrix.rankOneLift p.2.2.2.2 (Sum.elim p.2.1 p.2.2.1)).PosSemidef} := rfl
@[simp, grind =] lemma mem_affineRelaxSet_iff {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ}
    {B : Matrix k n ℝ} {y : d → ℝ} {x : d₁ → ℝ} {q : n → ℝ}
    {M₁ : Matrix d d ℝ} {M₂ : Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ} :
    (y, x, q, M₁, M₂) ∈ affineRelaxSet D A B ↔ D *ᵥ y = A *ᵥ x + B *ᵥ q ∧
      D * M₁ * Dᵀ = Matrix.fromCols A B * M₂ * (Matrix.fromCols A B)ᵀ ∧
      (Matrix.rankOneLift M₁ y).PosSemidef ∧
      (Matrix.rankOneLift M₂ (Sum.elim x q)).PosSemidef := by simp [affineRelaxSet_def]

/-- Every `(y, x, q, M₁, M₂) ∈ affineRelaxSet D A B` has PSD symmetric `M₁, M₂`. -/
theorem posSemidef_and_isSymm_of_mem_affineRelaxSet {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ}
    {B : Matrix k n ℝ} {y : d → ℝ} {x : d₁ → ℝ} {q : n → ℝ}
    {M₁ : Matrix d d ℝ} {M₂ : Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ}
    (h : (y, x, q, M₁, M₂) ∈ affineRelaxSet D A B) :
    M₁.PosSemidef ∧ M₁.IsSymm ∧ M₂.PosSemidef ∧ M₂.IsSymm := by
  obtain ⟨-, -, h1, h2⟩ := mem_affineRelaxSet_iff.mp h
  have hp1 := Matrix.posSemidef_of_posSemidef_rankOneLift h1
  have hp2 := Matrix.posSemidef_of_posSemidef_rankOneLift h2
  exact ⟨hp1, Matrix.isHermitian_iff_isSymm.mp hp1.isHermitian,
    hp2, Matrix.isHermitian_iff_isSymm.mp hp2.isHermitian⟩

/-- **Affine-step SDP relaxation soundness**: `affineExactSet D A B ⊆ affineRelaxSet D A B`. -/
theorem affineExactSet_subset_affineRelaxSet (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ)
    (B : Matrix k n ℝ) : affineExactSet D A B ⊆ affineRelaxSet D A B := by
  rintro ⟨y, x, q, M₁, M₂⟩ h; obtain ⟨heq, rfl, rfl⟩ := mem_affineExactSet_iff.mp h
  exact mem_affineRelaxSet_iff.mpr ⟨heq, Matrix.affineLift_posSemidef_of_mulVec_eq heq⟩

end AffineRelax

section AffineInvertible
variable {d d₁ n : Type*} [Fintype d] [DecidableEq d] [Fintype d₁] [Fintype n]

/-- **Unique exact fiber solvability for invertible `D`**: under `IsUnit D.det`, every `(x, q)`
determines a unique `(y, M₁, M₂)` with `(y, x, q, M₁, M₂) ∈ affineExactSet D A B`. -/
theorem existsUnique_mem_affineExactSet {D : Matrix d d ℝ} (hD : IsUnit D.det)
    (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) (x : d₁ → ℝ) (q : n → ℝ) :
    ∃! t : (d → ℝ) × Matrix d d ℝ × Matrix (d₁ ⊕ n) (d₁ ⊕ n) ℝ,
      (t.1, x, q, t.2.1, t.2.2) ∈ affineExactSet D A B := by
  let y₀ := affineStepOp D A B q x
  have hy₀ : D *ᵥ y₀ = A *ᵥ x + B *ᵥ q :=
    isAffineStep_iff.mp ((isAffineStep_iff_eq_affineStepOp hD A B q x y₀).mpr rfl)
  refine ⟨(y₀, Matrix.vecMulVec y₀ y₀, Matrix.vecMulVec (Sum.elim x q) (Sum.elim x q)),
    mem_affineExactSet_iff.mpr ⟨hy₀, rfl, rfl⟩, ?_⟩
  rintro ⟨y, M₁, M₂⟩ hmem; dsimp only at hmem
  obtain ⟨hy, hM₁, hM₂⟩ := mem_affineExactSet_iff.mp hmem
  have hy_eq : y = y₀ :=
    (isAffineStep_iff_eq_affineStepOp hD A B q x y).mp (isAffineStep_iff.mpr hy)
  rw [hM₁, hM₂, hy_eq]

/-- **Nonemptiness of `affineExactSet` and `affineRelaxSet`** whenever `IsUnit D.det`. -/
theorem affineExactSet_nonempty_of_isUnit_det {D : Matrix d d ℝ} (hD : IsUnit D.det)
    (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) :
    (affineExactSet D A B).Nonempty ∧ (affineRelaxSet D A B).Nonempty := by
  obtain ⟨t, ht, -⟩ := existsUnique_mem_affineExactSet hD A B 0 0
  exact ⟨⟨(t.1, 0, 0, t.2.1, t.2.2), ht⟩,
    ⟨(t.1, 0, 0, t.2.1, t.2.2), affineExactSet_subset_affineRelaxSet D A B ht⟩⟩

end AffineInvertible

section MaxRelax

/-- Exact rank-one lifted constraint set `F` for `y = Optimization.vecMax x l`. -/
def maxExactSet {d : Type*} :
    Set ((d → ℝ) × (d → ℝ) × (d → ℝ) × Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) :=
  {p | p.1 = Optimization.vecMax p.2.1 p.2.2.1 ∧
    p.2.2.2 = Matrix.vecMulVec (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)
      (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)}
lemma maxExactSet_def {d : Type*} :
    maxExactSet (d := d) = {p | p.1 = Optimization.vecMax p.2.1 p.2.2.1 ∧
      p.2.2.2 = Matrix.vecMulVec (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)
        (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)} := rfl
@[simp, grind =] lemma mem_maxExactSet_iff {d : Type*} {y x l : d → ℝ}
    {M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ} :
    (y, x, l, M) ∈ maxExactSet ↔ y = Optimization.vecMax x l ∧
      M = Matrix.vecMulVec (Sum.elim (Sum.elim y x) l) (Sum.elim (Sum.elim y x) l) := Iff.rfl

/-- Semidefinite relaxation set `G` for `y = max(x, l)` using `Matrix.complTraceMat d`. -/
noncomputable def maxRelaxSet {d : Type*} [Fintype d] [DecidableEq d] :
    Set ((d → ℝ) × (d → ℝ) × (d → ℝ) × Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) :=
  {p | (∀ i, p.2.1 i ≤ p.1 i) ∧ (∀ i, p.2.2.1 i ≤ p.1 i) ∧
    (Matrix.complTraceMat d * p.2.2.2).trace = 0 ∧
    (Matrix.rankOneLift p.2.2.2 (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)).PosSemidef}
lemma maxRelaxSet_def {d : Type*} [Fintype d] [DecidableEq d] :
    maxRelaxSet (d := d) = {p | (∀ i, p.2.1 i ≤ p.1 i) ∧ (∀ i, p.2.2.1 i ≤ p.1 i) ∧
      (Matrix.complTraceMat d * p.2.2.2).trace = 0 ∧
      (Matrix.rankOneLift p.2.2.2 (Sum.elim (Sum.elim p.1 p.2.1) p.2.2.1)).PosSemidef} := rfl
@[simp, grind =] lemma mem_maxRelaxSet_iff {d : Type*} [Fintype d] [DecidableEq d]
    {y x l : d → ℝ} {M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ} :
    (y, x, l, M) ∈ maxRelaxSet ↔ (∀ i, x i ≤ y i) ∧ (∀ i, l i ≤ y i) ∧
      (Matrix.complTraceMat d * M).trace = 0 ∧
      (Matrix.rankOneLift M (Sum.elim (Sum.elim y x) l)).PosSemidef := Iff.rfl

/-- **Element-wise maximum SDP relaxation soundness**: `maxExactSet ⊆ maxRelaxSet`. -/
theorem maxExactSet_subset_maxRelaxSet {d : Type*} [Fintype d] [DecidableEq d] :
    maxExactSet (d := d) ⊆ maxRelaxSet (d := d) := by
  rintro ⟨y, x, l, M⟩ h; obtain ⟨hy, rfl⟩ := mem_maxExactSet_iff.mp h
  rw [Optimization.vecMax_def] at hy
  obtain ⟨hle, htr, hpsd⟩ := Optimization.maxLift_feasible_of_eq_max hy
  exact mem_maxRelaxSet_iff.mpr ⟨fun i ↦ (hle i).2, fun i ↦ (hle i).1, htr, hpsd⟩

end MaxRelax

/-! ### 3. Lifted Proximal Operator Constraints (Quadratic, Nonnegative, Box, and `ℓ₁`) -/

section QuadLinearProx
variable {k d : Type*} [Fintype d] [Fintype k] [DecidableEq k]

/-- Lifted SDP constraint system for a linear proximal equation `D *ᵥ z = v - c`. -/
def IsQuadLinearLift (D : Matrix k d ℝ) (v c : k → ℝ) (z : d → ℝ)
    (M₁ : Matrix d d ℝ) (M₂ : Matrix (k ⊕ k) (k ⊕ k) ℝ) : Prop :=
  D *ᵥ z = v - c ∧
    D * M₁ * Dᵀ = Matrix.fromCols (1 : Matrix k k ℝ) (-1) * M₂ *
      (Matrix.fromCols (1 : Matrix k k ℝ) (-1))ᵀ ∧
    (Matrix.rankOneLift M₁ z).PosSemidef ∧ (Matrix.rankOneLift M₂ (Sum.elim v c)).PosSemidef
lemma isQuadLinearLift_def (D : Matrix k d ℝ) (v c : k → ℝ) (z : d → ℝ)
    (M₁ : Matrix d d ℝ) (M₂ : Matrix (k ⊕ k) (k ⊕ k) ℝ) :
    IsQuadLinearLift D v c z M₁ M₂ = (D *ᵥ z = v - c ∧
      D * M₁ * Dᵀ = Matrix.fromCols (1 : Matrix k k ℝ) (-1) * M₂ *
        (Matrix.fromCols (1 : Matrix k k ℝ) (-1))ᵀ ∧
      (Matrix.rankOneLift M₁ z).PosSemidef ∧
      (Matrix.rankOneLift M₂ (Sum.elim v c)).PosSemidef) := rfl
@[simp, grind =] lemma isQuadLinearLift_iff {D : Matrix k d ℝ} {v c : k → ℝ} {z : d → ℝ}
    {M₁ : Matrix d d ℝ} {M₂ : Matrix (k ⊕ k) (k ⊕ k) ℝ} :
    IsQuadLinearLift D v c z M₁ M₂ ↔ D *ᵥ z = v - c ∧
      D * M₁ * Dᵀ = Matrix.fromCols (1 : Matrix k k ℝ) (-1) * M₂ *
        (Matrix.fromCols (1 : Matrix k k ℝ) (-1))ᵀ ∧
      (Matrix.rankOneLift M₁ z).PosSemidef ∧
      (Matrix.rankOneLift M₂ (Sum.elim v c)).PosSemidef := Iff.rfl

/-- Equivalence `IsQuadLinearLift D v c z M₁ M₂ ↔ (z, v, c, M₁, M₂) ∈ affineRelaxSet D 1 (-1)`. -/
theorem isQuadLinearLift_iff_mem_affineRelaxSet (D : Matrix k d ℝ) (v c : k → ℝ) (z : d → ℝ)
    (M₁ : Matrix d d ℝ) (M₂ : Matrix (k ⊕ k) (k ⊕ k) ℝ) :
    IsQuadLinearLift D v c z M₁ M₂ ↔ (z, v, c, M₁, M₂) ∈ affineRelaxSet D 1 (-1) := by
  rw [isQuadLinearLift_iff, mem_affineRelaxSet_iff, Matrix.one_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec, ← sub_eq_add_neg]

/-- Exact rank-one lift soundness for any linear system `D *ᵥ z = v - c`. -/
theorem isQuadLinearLift_vecMulVec_of_mulVec_eq {D : Matrix k d ℝ} {v c : k → ℝ} {z : d → ℝ}
    (h : D *ᵥ z = v - c) :
    IsQuadLinearLift D v c z (Matrix.vecMulVec z z)
      (Matrix.vecMulVec (Sum.elim v c) (Sum.elim v c)) := by
  rw [isQuadLinearLift_iff_mem_affineRelaxSet]; apply affineExactSet_subset_affineRelaxSet
  rw [mem_affineExactSet_iff, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    ← sub_eq_add_neg]; exact ⟨h, rfl, rfl⟩

end QuadLinearProx

section QuadProxRepairs
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Literal algebraic soundness of `IsQuadLinearLift` for `(A + lam • 1) *ᵥ z = v - b`. -/
theorem isQuadLinearLift_table1_literal {A : Matrix d d ℝ} {lam : ℝ} {v b z : d → ℝ}
    (h : (A + lam • (1 : Matrix d d ℝ)) *ᵥ z = v - b) :
    IsQuadLinearLift (A + lam • (1 : Matrix d d ℝ)) v b z (Matrix.vecMulVec z z)
      (Matrix.vecMulVec (Sum.elim v b) (Sum.elim v b)) :=
  isQuadLinearLift_vecMulVec_of_mulVec_eq h

/-- **Repaired quadratic proximal lift soundness** for `f(x) = xᵀ A x + bᵀ x`. -/
theorem isQuadLinearLift_of_isCoordProxMin_scaledQuad {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) {b v z : d → ℝ}
    (hmin : IsCoordProxMin (fun x ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) v z) :
    IsQuadLinearLift (1 + (2 * lam) • A) v (lam • b) z (Matrix.vecMulVec z z)
      (Matrix.vecMulVec (Sum.elim v (lam • b)) (Sum.elim v (lam • b))) :=
  isQuadLinearLift_vecMulVec_of_mulVec_eq
    ((isCoordProxMin_scaledQuad_iff_mulVec_eq hA hlam b v z).mp hmin)

/-- **Repaired half-quadratic proximal lift soundness** for `f(x) = (1 / 2) xᵀ A x + bᵀ x`. -/
theorem isQuadLinearLift_of_isCoordProxMin_scaledHalfQuad {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) {b v z : d → ℝ}
    (hmin : IsCoordProxMin (fun x ↦ lam * ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) v z) :
    IsQuadLinearLift (1 + lam • A) v (lam • b) z (Matrix.vecMulVec z z)
      (Matrix.vecMulVec (Sum.elim v (lam • b)) (Sum.elim v (lam • b))) :=
  isQuadLinearLift_vecMulVec_of_mulVec_eq
    ((isCoordProxMin_scaledHalfQuad_iff_mulVec_eq hA hlam b v z).mp hmin)

end QuadProxRepairs

section NonnegProxMat

/-- Symmetric `2d × 2d` complementarity matrix `[[I, -(1/2) I], [-(1/2) I, 0]]` on `d ⊕ d`. -/
noncomputable def nonnegComplTraceMat (d : Type*) [DecidableEq d] : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks 1 (-(1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1) 0
lemma nonnegComplTraceMat_def (d : Type*) [DecidableEq d] :
    nonnegComplTraceMat d = Matrix.fromBlocks 1 (-(1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1) 0 := rfl
@[simp, grind =] lemma nonnegComplTraceMat_inl_inl (d : Type*) [DecidableEq d] (i j : d) :
    nonnegComplTraceMat d (Sum.inl i) (Sum.inl j) = (1 : Matrix d d ℝ) i j := rfl
@[simp, grind =] lemma nonnegComplTraceMat_inl_inr (d : Type*) [DecidableEq d] (i j : d) :
    nonnegComplTraceMat d (Sum.inl i) (Sum.inr j) = (-(1 / 2 : ℝ) • (1 : Matrix d d ℝ)) i j := rfl
@[simp, grind =] lemma nonnegComplTraceMat_inr_inl (d : Type*) [DecidableEq d] (i j : d) :
    nonnegComplTraceMat d (Sum.inr i) (Sum.inl j) = (-(1 / 2 : ℝ) • (1 : Matrix d d ℝ)) i j := rfl
@[simp, grind =] lemma nonnegComplTraceMat_inr_inr (d : Type*) [DecidableEq d] (i j : d) :
    nonnegComplTraceMat d (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `nonnegComplTraceMat d` is symmetric. -/
theorem isSymm_nonnegComplTraceMat (d : Type*) [DecidableEq d] :
    (nonnegComplTraceMat d).IsSymm := by
  rw [nonnegComplTraceMat_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero]

end NonnegProxMat

section NonnegProx
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Quadratic form of `nonnegComplTraceMat d` on `Sum.elim z v` equals `z ⬝ᵥ (z - v)`. -/
@[simp] theorem dotProduct_nonnegComplTraceMat_mulVec_sumElim (z v : d → ℝ) :
    Sum.elim z v ⬝ᵥ (nonnegComplTraceMat d *ᵥ Sum.elim z v) = z ⬝ᵥ (z - v) := by
  rw [nonnegComplTraceMat_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm v z]; ring

/-- Trace of `nonnegComplTraceMat d * vecMulVec (Sum.elim z v) (Sum.elim z v)` is `z ⬝ᵥ (z - v)`. -/
@[simp] theorem trace_nonnegComplTraceMat_mul_vecMulVec (z v : d → ℝ) :
    (nonnegComplTraceMat d * Matrix.vecMulVec (Sum.elim z v) (Sum.elim z v)).trace =
      z ⬝ᵥ (z - v) := by
  rw [Matrix.trace_mul_vecMulVec, dotProduct_nonnegComplTraceMat_mulVec_sumElim]

/-- Block-matrix trace formula for `nonnegComplTraceMat d * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`. -/
theorem trace_nonnegComplTraceMat_mul_fromBlocks (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix d d ℝ) :
    (nonnegComplTraceMat d * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace =
      M₁₁.trace - (1 / 2 : ℝ) * (M₂₁.trace + M₁₂.trace) := by
  rw [nonnegComplTraceMat_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_mul, Matrix.smul_mul, Matrix.zero_mul, add_zero,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Lifted SDP constraint system for the nonnegative-orthant proximal step `z = (v)_+`. -/
def IsNonnegProxRelaxed (z v : d → ℝ) (M : Matrix (d ⊕ d) (d ⊕ d) ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, v i ≤ z i) ∧ (nonnegComplTraceMat d * M).trace = 0 ∧
    (Matrix.rankOneLift M (Sum.elim z v)).PosSemidef
lemma isNonnegProxRelaxed_def (z v : d → ℝ) (M : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
    IsNonnegProxRelaxed z v M = ((∀ i, 0 ≤ z i) ∧ (∀ i, v i ≤ z i) ∧
      (nonnegComplTraceMat d * M).trace = 0 ∧
      (Matrix.rankOneLift M (Sum.elim z v)).PosSemidef) := rfl
@[simp, grind =] lemma isNonnegProxRelaxed_iff {z v : d → ℝ} {M : Matrix (d ⊕ d) (d ⊕ d) ℝ} :
    IsNonnegProxRelaxed z v M ↔ (∀ i, 0 ≤ z i) ∧ (∀ i, v i ≤ z i) ∧
      (nonnegComplTraceMat d * M).trace = 0 ∧
      (Matrix.rankOneLift M (Sum.elim z v)).PosSemidef := Iff.rfl

/-- Exact rank-one characterization `IsNonnegProxRelaxed z v (vecMulVec ...) ↔ z = vecMax v 0`. -/
theorem isNonnegProxRelaxed_vecMulVec_iff_eq_vecMax (z v : d → ℝ) :
    IsNonnegProxRelaxed z v (Matrix.vecMulVec (Sum.elim z v) (Sum.elim z v)) ↔
      z = Optimization.vecMax v 0 := by
  rw [isNonnegProxRelaxed_iff, trace_nonnegComplTraceMat_mul_vecMulVec,
    eq_vecMax_zero_iff_nonneg_and_dotProduct_eq_zero]
  exact ⟨fun ⟨hz0, hzv, hdot, _⟩ ↦ ⟨fun i ↦ ⟨hz0 i, hzv i⟩, hdot⟩,
    fun ⟨hle, hdot⟩ ↦ ⟨fun i ↦ (hle i).1, fun i ↦ (hle i).2, hdot,
      Matrix.posSemidef_rankOneLift_self _⟩⟩

/-- Soundness of `IsNonnegProxRelaxed` from `z = Optimization.vecMax v 0`. -/
theorem isNonnegProxRelaxed_vecMulVec_of_eq_vecMax {z v : d → ℝ}
    (hz : z = Optimization.vecMax v 0) :
    IsNonnegProxRelaxed z v (Matrix.vecMulVec (Sum.elim z v) (Sum.elim z v)) :=
  (isNonnegProxRelaxed_vecMulVec_iff_eq_vecMax z v).mpr hz

/-- **Nonnegative-orthant proximal lift soundness** from `IsSetProxMin {w | ∀ i, 0 ≤ w i} v z`. -/
theorem isNonnegProxRelaxed_vecMulVec_of_isSetProxMin {z v : d → ℝ}
    (hmin : IsSetProxMin {w : d → ℝ | ∀ i, 0 ≤ w i} v z) :
    IsNonnegProxRelaxed z v (Matrix.vecMulVec (Sum.elim z v) (Sum.elim z v)) :=
  isNonnegProxRelaxed_vecMulVec_of_eq_vecMax ((isSetProxMin_nonneg_iff_eq_vecMax_zero v z).mp hmin)

end NonnegProx

section BoxProx
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Two-stage lifted SDP constraint system for box projection `z = min(u, max(v, l))`. -/
def IsBoxProxRelaxed (l u v y z : d → ℝ)
    (M₁ M₂ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) : Prop :=
  (∀ i, l i ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, z i ≤ u i) ∧ (∀ i, z i ≤ y i) ∧
    (Matrix.complTraceMat d * M₁).trace = 0 ∧ (Matrix.complTraceMat d * M₂).trace = 0 ∧
    (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) l)).PosSemidef ∧
    (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim z y) u)).PosSemidef
lemma isBoxProxRelaxed_def (l u v y z : d → ℝ) (M₁ M₂ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) :
    IsBoxProxRelaxed l u v y z M₁ M₂ = ((∀ i, l i ≤ y i) ∧ (∀ i, v i ≤ y i) ∧
      (∀ i, z i ≤ u i) ∧ (∀ i, z i ≤ y i) ∧ (Matrix.complTraceMat d * M₁).trace = 0 ∧
      (Matrix.complTraceMat d * M₂).trace = 0 ∧
      (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) l)).PosSemidef ∧
      (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim z y) u)).PosSemidef) := rfl
@[simp, grind =] lemma isBoxProxRelaxed_iff {l u v y z : d → ℝ}
    {M₁ M₂ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ} :
    IsBoxProxRelaxed l u v y z M₁ M₂ ↔ (∀ i, l i ≤ y i) ∧ (∀ i, v i ≤ y i) ∧
      (∀ i, z i ≤ u i) ∧ (∀ i, z i ≤ y i) ∧ (Matrix.complTraceMat d * M₁).trace = 0 ∧
      (Matrix.complTraceMat d * M₂).trace = 0 ∧
      (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) l)).PosSemidef ∧
      (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim z y) u)).PosSemidef := Iff.rfl

/-- **Box-indicator lift soundness (`min(u, max(v, l))`)**, holding unconditionally without `l ≤ u`.
-/
theorem isBoxProxRelaxed_vecMulVec_of_eq_min_max {l u v z : d → ℝ}
    (hz : z = fun i ↦ min (u i) (max (v i) (l i))) :
    let y := Optimization.vecMax v l
    let w₁ := Sum.elim (Sum.elim y v) l; let w₂ := Sum.elim (Sum.elim z y) u
    IsBoxProxRelaxed l u v y z (Matrix.vecMulVec w₁ w₁) (Matrix.vecMulVec w₂ w₂) := by
  intro y w₁ w₂
  obtain ⟨y', hy'_le, hy'_dot, hz_le, hz_dot⟩ :=
    (exists_boxProxConstraints_iff_eq_min_max l u v z).mpr hz
  have hy_eq : y' = y := by
    dsimp only [y]; rw [Optimization.vecMax_def]
    exact Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mpr ⟨hy'_le, hy'_dot⟩
  rw [hy_eq] at hy'_le hy'_dot hz_le hz_dot
  have htr₂ : (z - u) ⬝ᵥ (z - y) = 0 := by
    have hneg : (z - u) ⬝ᵥ (z - y) = (u - z) ⬝ᵥ (y - z) := by
      simp only [dotProduct, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, hz_dot]
  exact isBoxProxRelaxed_iff.mpr
    ⟨fun i ↦ (hy'_le i).1, fun i ↦ (hy'_le i).2, fun i ↦ (hz_le i).1, fun i ↦ (hz_le i).2,
      by rw [Matrix.trace_complTraceMat_mul_vecMulVec, hy'_dot],
      by rw [Matrix.trace_complTraceMat_mul_vecMulVec, htr₂],
      Matrix.posSemidef_rankOneLift_self w₁, Matrix.posSemidef_rankOneLift_self w₂⟩

/-- **Box-indicator lift soundness (`boxClip` / `IsSetProxMin`)** under `∀ i, l i ≤ u i`. -/
theorem exists_isBoxProxRelaxed_of_eq_boxClip {l u v z : d → ℝ} (hlu : ∀ i, l i ≤ u i)
    (hz : z = boxClip l u v) :
    IsSetProxMin (Set.boxSet l u) v z ∧
      ∃ (y : d → ℝ) (M₁ M₂ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ),
        IsBoxProxRelaxed l u v y z M₁ M₂ := by
  have hminmax : z = fun i ↦ min (u i) (max (v i) (l i)) := by
    rw [hz]; ext i; exact (min_max_eq_boxClip hlu v i).symm
  exact ⟨(isSetProxMin_boxSet_iff_eq_boxClip hlu v z).mpr hz,
    Optimization.vecMax v l, _, _, isBoxProxRelaxed_vecMulVec_of_eq_min_max hminmax⟩

end BoxProx

section L1ProxMatrices

/-- Positive-branch `(2d + 1) × (2d + 1)` complementarity matrix on `(d ⊕ d) ⊕ Unit` representing
`(y - fun _ ↦ lam) ⬝ᵥ (y - v)`. -/
noncomputable def l1PosComplTraceMat (d : Type*) [DecidableEq d] :
    Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (nonnegComplTraceMat d)
    (Matrix.replicateCol Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ))))
    (Matrix.replicateRow Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ)))) 0
lemma l1PosComplTraceMat_def (d : Type*) [DecidableEq d] :
    l1PosComplTraceMat d = Matrix.fromBlocks (nonnegComplTraceMat d)
      (Matrix.replicateCol Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ))))
      (Matrix.replicateRow Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ))))
      0 := rfl
@[simp, grind =] lemma l1PosComplTraceMat_inl_inl (d : Type*) [DecidableEq d] (a b : d ⊕ d) :
    l1PosComplTraceMat d (Sum.inl a) (Sum.inl b) = nonnegComplTraceMat d a b := rfl
@[simp, grind =] lemma l1PosComplTraceMat_inl_inr (d : Type*) [DecidableEq d] (a : d ⊕ d)
    (u : Unit) : l1PosComplTraceMat d (Sum.inl a) (Sum.inr u) =
      Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ)) a := rfl
@[simp, grind =] lemma l1PosComplTraceMat_inr_inl (d : Type*) [DecidableEq d] (u : Unit)
    (b : d ⊕ d) : l1PosComplTraceMat d (Sum.inr u) (Sum.inl b) =
      Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ)) b := rfl
@[simp, grind =] lemma l1PosComplTraceMat_inr_inr (d : Type*) [DecidableEq d] (u₁ u₂ : Unit) :
    l1PosComplTraceMat d (Sum.inr u₁) (Sum.inr u₂) = 0 := rfl

/-- `l1PosComplTraceMat d` is symmetric. -/
theorem isSymm_l1PosComplTraceMat (d : Type*) [DecidableEq d] :
    (l1PosComplTraceMat d).IsSymm := by
  rw [l1PosComplTraceMat_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    (isSymm_nonnegComplTraceMat d).eq, Matrix.transpose_replicateCol,
    Matrix.transpose_replicateRow, Matrix.transpose_zero]

/-- Negative-branch `(2d + 1) × (2d + 1)` complementarity matrix on `(d ⊕ d) ⊕ Unit` representing
`(w - fun _ ↦ lam) ⬝ᵥ (w + v)`. -/
noncomputable def l1NegComplTraceMat (d : Type*) [DecidableEq d] :
    Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 0)
    (Matrix.replicateCol Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ))))
    (Matrix.replicateRow Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ)))) 0
lemma l1NegComplTraceMat_def (d : Type*) [DecidableEq d] :
    l1NegComplTraceMat d =
      Matrix.fromBlocks (Matrix.fromBlocks 1 ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 0)
        (Matrix.replicateCol Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ))))
        (Matrix.replicateRow Unit (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ))))
        0 := rfl
@[simp, grind =] lemma l1NegComplTraceMat_inl_inl (d : Type*) [DecidableEq d] (a b : d ⊕ d) :
    l1NegComplTraceMat d (Sum.inl a) (Sum.inl b) =
      Matrix.fromBlocks (1 : Matrix d d ℝ) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 0 a b := rfl
@[simp, grind =] lemma l1NegComplTraceMat_inl_inr (d : Type*) [DecidableEq d] (a : d ⊕ d)
    (u : Unit) : l1NegComplTraceMat d (Sum.inl a) (Sum.inr u) = -(1 / 2 : ℝ) := by cases a <;> rfl
@[simp, grind =] lemma l1NegComplTraceMat_inr_inl (d : Type*) [DecidableEq d] (u : Unit)
    (b : d ⊕ d) : l1NegComplTraceMat d (Sum.inr u) (Sum.inl b) = -(1 / 2 : ℝ) := by cases b <;> rfl
@[simp, grind =] lemma l1NegComplTraceMat_inr_inr (d : Type*) [DecidableEq d] (u₁ u₂ : Unit) :
    l1NegComplTraceMat d (Sum.inr u₁) (Sum.inr u₂) = 0 := rfl

/-- `l1NegComplTraceMat d` is symmetric. -/
theorem isSymm_l1NegComplTraceMat (d : Type*) [DecidableEq d] :
    (l1NegComplTraceMat d).IsSymm := by
  rw [l1NegComplTraceMat_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_zero,
    Matrix.transpose_replicateCol, Matrix.transpose_replicateRow]

/-- **Dimension incompatibility witness for `M₄` in the `ℓ₁` lifted proximal table**: for every
nonempty finite `d`, `|d ⊕ d| = 2 * |d| ≠ 3 * |d| = |(d ⊕ d) ⊕ d|` and `IsEmpty ((d ⊕ d) ≃ ...)`. -/
theorem table1_l1Prox_M4_dim_mismatch (d : Type*) [Fintype d] [Nonempty d] :
    Fintype.card (d ⊕ d) = 2 * Fintype.card d ∧
      Fintype.card ((d ⊕ d) ⊕ d) = 3 * Fintype.card d ∧
      Fintype.card (d ⊕ d) ≠ Fintype.card ((d ⊕ d) ⊕ d) ∧
      IsEmpty ((d ⊕ d) ≃ ((d ⊕ d) ⊕ d)) := by
  have hpos : 0 < Fintype.card d := Fintype.card_pos
  have hc2 : Fintype.card (d ⊕ d) = 2 * Fintype.card d := by rw [Fintype.card_sum]; omega
  have hc3 : Fintype.card ((d ⊕ d) ⊕ d) = 3 * Fintype.card d := by
    rw [Fintype.card_sum, Fintype.card_sum]; omega
  have hne : Fintype.card (d ⊕ d) ≠ Fintype.card ((d ⊕ d) ⊕ d) := by omega
  exact ⟨hc2, hc3, hne, ⟨fun e ↦ hne (Fintype.card_congr e)⟩⟩

end L1ProxMatrices

section L1ProxRelax
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Trace of `l1PosComplTraceMat d` against the outer product of `(y, v, lam)` equals
`(y - fun _ ↦ lam) ⬝ᵥ (y - v)`. -/
@[simp] theorem trace_l1PosComplTraceMat_mul_vecMulVec (y v : d → ℝ) (lam : ℝ) :
    let u := Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam)
    (l1PosComplTraceMat d * Matrix.vecMulVec u u).trace = (y - fun _ ↦ lam) ⬝ᵥ (y - v) := by
  intro u; rw [Matrix.trace_mul_vecMulVec]; dsimp only [u]
  rw [l1PosComplTraceMat_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  have hcol : Matrix.replicateCol Unit
      (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ))) *ᵥ (fun _ : Unit ↦ lam) =
      Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ) * lam) (fun _ : d ↦ (1 / 2 : ℝ) * lam) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct]
  have hrow : Matrix.replicateRow Unit
      (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ (1 / 2 : ℝ))) *ᵥ Sum.elim y v =
      fun _ : Unit ↦ (∑ i : d, -(1 / 2 : ℝ) * y i) + ∑ i : d, (1 / 2 : ℝ) * v i := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [dotProduct_add, dotProduct_nonnegComplTraceMat_mulVec_sumElim, hcol, hrow,
    sumElim_dotProduct_sumElim]
  simp only [dotProduct, Pi.sub_apply, Finset.univ_unique, Finset.sum_singleton, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Trace of `l1NegComplTraceMat d` against the outer product of `(w, v, lam)` equals
`(w - fun _ ↦ lam) ⬝ᵥ (w + v)`. -/
@[simp] theorem trace_l1NegComplTraceMat_mul_vecMulVec (w v : d → ℝ) (lam : ℝ) :
    let u := Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam)
    (l1NegComplTraceMat d * Matrix.vecMulVec u u).trace = (w - fun _ ↦ lam) ⬝ᵥ (w + v) := by
  intro u; rw [Matrix.trace_mul_vecMulVec]; dsimp only [u]
  rw [l1NegComplTraceMat_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  have hblk : Sum.elim w v ⬝ᵥ
      (Matrix.fromBlocks (1 : Matrix d d ℝ) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 0 *ᵥ
        Sum.elim w v) = w ⬝ᵥ (w + v) := by
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.zero_mulVec, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v w]; ring
  have hcol : Matrix.replicateCol Unit
      (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ))) *ᵥ (fun _ : Unit ↦ lam) =
      Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ) * lam) (fun _ : d ↦ -(1 / 2 : ℝ) * lam) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct]
  have hrow : Matrix.replicateRow Unit
      (Sum.elim (fun _ : d ↦ -(1 / 2 : ℝ)) (fun _ : d ↦ -(1 / 2 : ℝ))) *ᵥ Sum.elim w v =
      fun _ : Unit ↦ (∑ i : d, -(1 / 2 : ℝ) * w i) + ∑ i : d, -(1 / 2 : ℝ) * v i := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
  rw [dotProduct_add, hblk, hcol, hrow, sumElim_dotProduct_sumElim]
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Finset.univ_unique, Finset.sum_singleton,
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **First consistent repair (`2d × 2d` `M₄`)** of the `ℓ₁` soft-thresholding SDP relaxation,
lifting `Sum.elim y w` with `M₃ = [I, -I] * M₄ * [I, -I]ᵀ`. -/
def IsL1ProxRelaxed2d (lam : ℝ) (v y w z : d → ℝ)
    (M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ)
    (M₃ : Matrix d d ℝ) (M₄ : Matrix (d ⊕ d) (d ⊕ d) ℝ) : Prop :=
  (∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
    (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
    M₃ = Matrix.fromCols (1 : Matrix d d ℝ) (-1) * M₄ * (Matrix.fromCols (1 : Matrix d d ℝ) (-1))ᵀ ∧
    (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
    (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
    (Matrix.rankOneLift M₃ z).PosSemidef ∧ (Matrix.rankOneLift M₄ (Sum.elim y w)).PosSemidef
lemma isL1ProxRelaxed2d_def (lam : ℝ) (v y w z : d → ℝ)
    (M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ)
    (M₃ : Matrix d d ℝ) (M₄ : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
    IsL1ProxRelaxed2d lam v y w z M₁ M₂ M₃ M₄ =
      ((∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
        (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
        M₃ = Matrix.fromCols (1 : Matrix d d ℝ) (-1) * M₄ *
          (Matrix.fromCols (1 : Matrix d d ℝ) (-1))ᵀ ∧
        (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₃ z).PosSemidef ∧
        (Matrix.rankOneLift M₄ (Sum.elim y w)).PosSemidef) := rfl
@[simp, grind =] lemma isL1ProxRelaxed2d_iff {lam : ℝ} {v y w z : d → ℝ}
    {M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ}
    {M₃ : Matrix d d ℝ} {M₄ : Matrix (d ⊕ d) (d ⊕ d) ℝ} :
    IsL1ProxRelaxed2d lam v y w z M₁ M₂ M₃ M₄ ↔
      (∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
        (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
        M₃ = Matrix.fromCols (1 : Matrix d d ℝ) (-1) * M₄ *
          (Matrix.fromCols (1 : Matrix d d ℝ) (-1))ᵀ ∧
        (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₃ z).PosSemidef ∧
        (Matrix.rankOneLift M₄ (Sum.elim y w)).PosSemidef := Iff.rfl

/-- **Second consistent repair (`3d × 3d` `M₄`)** of the `ℓ₁` soft-thresholding SDP relaxation,
lifting `Sum.elim (Sum.elim z y) w` with `M₃ = [0, I, -I] * M₄ * [0, I, -I]ᵀ`. -/
def IsL1ProxRelaxed3d (lam : ℝ) (v y w z : d → ℝ)
    (M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ)
    (M₃ : Matrix d d ℝ) (M₄ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) : Prop :=
  (∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
    (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
    M₃ = Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1) * M₄ *
      (Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1))ᵀ ∧
    (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
    (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
    (Matrix.rankOneLift M₃ z).PosSemidef ∧
    (Matrix.rankOneLift M₄ (Sum.elim (Sum.elim z y) w)).PosSemidef
lemma isL1ProxRelaxed3d_def (lam : ℝ) (v y w z : d → ℝ)
    (M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ)
    (M₃ : Matrix d d ℝ) (M₄ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) :
    IsL1ProxRelaxed3d lam v y w z M₁ M₂ M₃ M₄ =
      ((∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
        (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
        M₃ = Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1) * M₄ *
          (Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1))ᵀ ∧
        (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₃ z).PosSemidef ∧
        (Matrix.rankOneLift M₄ (Sum.elim (Sum.elim z y) w)).PosSemidef) := rfl
@[simp, grind =] lemma isL1ProxRelaxed3d_iff {lam : ℝ} {v y w z : d → ℝ}
    {M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ}
    {M₃ : Matrix d d ℝ} {M₄ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ} :
    IsL1ProxRelaxed3d lam v y w z M₁ M₂ M₃ M₄ ↔
      (∀ i, lam ≤ y i) ∧ (∀ i, v i ≤ y i) ∧ (∀ i, lam ≤ w i) ∧ (∀ i, -v i ≤ w i) ∧ z = y - w ∧
        (l1PosComplTraceMat d * M₁).trace = 0 ∧ (l1NegComplTraceMat d * M₂).trace = 0 ∧
        M₃ = Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1) * M₄ *
          (Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1))ᵀ ∧
        (Matrix.rankOneLift M₁ (Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₂ (Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam))).PosSemidef ∧
        (Matrix.rankOneLift M₃ z).PosSemidef ∧
        (Matrix.rankOneLift M₄ (Sum.elim (Sum.elim z y) w)).PosSemidef := Iff.rfl

/-- Submatrix restriction along `Sum.map Sum.inr id` from `IsL1ProxRelaxed3d` to
`IsL1ProxRelaxed2d`. -/
theorem isL1ProxRelaxed2d_of_isL1ProxRelaxed3d {lam : ℝ} {v y w z : d → ℝ}
    {M₁ M₂ : Matrix ((d ⊕ d) ⊕ Unit) ((d ⊕ d) ⊕ Unit) ℝ}
    {M₃ : Matrix d d ℝ} {M₄ : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ}
    (h : IsL1ProxRelaxed3d lam v y w z M₁ M₂ M₃ M₄) :
    let ι : d ⊕ d → (d ⊕ d) ⊕ d := Sum.map Sum.inr id
    IsL1ProxRelaxed2d lam v y w z M₁ M₂ M₃ (M₄.submatrix ι ι) := by
  intro ι
  obtain ⟨hy1, hy2, hw1, hw2, hz, htr1, htr2, hM3, hp1, hp2, hp3, hp4⟩ :=
    isL1ProxRelaxed3d_iff.mp h
  let P₃ : Matrix d ((d ⊕ d) ⊕ d) ℝ := Matrix.fromCols (Matrix.fromCols 0 1) (-1)
  let P₂ : Matrix d (d ⊕ d) ℝ := Matrix.fromCols 1 (-1)
  have hP0 : ∀ i j, P₃ i (Sum.inl (Sum.inl j)) = 0 := fun _ _ ↦ rfl
  have hmul_sub : P₃ * M₄ * P₃ᵀ = P₂ * M₄.submatrix ι ι * P₂ᵀ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, hP0, zero_mul,
      mul_zero, zero_add, Finset.sum_const_zero]
    rfl
  have hlift_sub : (Matrix.rankOneLift (M₄.submatrix ι ι) (Sum.elim y w)).PosSemidef := by
    let κ : (d ⊕ d) ⊕ Unit → (((d ⊕ d) ⊕ d) ⊕ Unit) := Sum.map ι id
    have hsub_eq : (Matrix.rankOneLift M₄ (Sum.elim (Sum.elim z y) w)).submatrix κ κ =
        Matrix.rankOneLift (M₄.submatrix ι ι) (Sum.elim y w) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> rfl
    exact hsub_eq ▸ hp4.submatrix κ
  exact isL1ProxRelaxed2d_iff.mpr
    ⟨hy1, hy2, hw1, hw2, hz, htr1, htr2, hM3.trans hmul_sub, hp1, hp2, hp3, hlift_sub⟩

/-- **Soundness of `IsL1ProxRelaxed3d` for `softThresholdMax`** (unconditional on `lam : ℝ`). -/
theorem exists_isL1ProxRelaxed3d_of_eq_softThresholdMax {v z : d → ℝ} {lam : ℝ}
    (hz : z = softThresholdMax v lam) :
    let y := Optimization.vecMax v (fun _ ↦ lam); let w := Optimization.vecMax (-v) (fun _ ↦ lam)
    let u₁ := Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam)
    let u₂ := Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam)
    let u₄ := Sum.elim (Sum.elim z y) w
    IsL1ProxRelaxed3d lam v y w z (Matrix.vecMulVec u₁ u₁) (Matrix.vecMulVec u₂ u₂)
      (Matrix.vecMulVec z z) (Matrix.vecMulVec u₄ u₄) := by
  intro y w u₁ u₂ u₄
  obtain ⟨hy_le, hy_dot⟩ := Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mp
    (Optimization.vecMax_def v (fun _ ↦ lam))
  obtain ⟨hw_le, hw_dot⟩ := Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mp
    (Optimization.vecMax_def (-v) (fun _ ↦ lam))
  have hw_add : (w - fun _ ↦ lam) ⬝ᵥ (w + v) = 0 := by
    rwa [show w + v = w - (-v) from (sub_neg_eq_add w v).symm]
  have hz_sub : z = y - w := by rw [hz, softThresholdMax_def]
  have hM3 : Matrix.vecMulVec z z =
      Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1) * Matrix.vecMulVec u₄ u₄ *
        (Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1))ᵀ := by
    rw [Matrix.mul_vecMulVec_mul_transpose]
    have hmv : Matrix.fromCols (Matrix.fromCols (0 : Matrix d d ℝ) 1) (-1) *ᵥ u₄ = z := by
      dsimp only [u₄]
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
        zero_add, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, ← sub_eq_add_neg,
        hz_sub]
    rw [hmv]
  exact isL1ProxRelaxed3d_iff.mpr
    ⟨fun i ↦ (hy_le i).1, fun i ↦ (hy_le i).2, fun i ↦ (hw_le i).1, fun i ↦ (hw_le i).2, hz_sub,
      by rw [trace_l1PosComplTraceMat_mul_vecMulVec, hy_dot],
      by rw [trace_l1NegComplTraceMat_mul_vecMulVec, hw_add], hM3,
      Matrix.posSemidef_rankOneLift_self u₁, Matrix.posSemidef_rankOneLift_self u₂,
      Matrix.posSemidef_rankOneLift_self z, Matrix.posSemidef_rankOneLift_self u₄⟩

/-- **Soundness of `IsL1ProxRelaxed2d` for `softThresholdMax`** (unconditional on `lam : ℝ`). -/
theorem exists_isL1ProxRelaxed2d_of_eq_softThresholdMax {v z : d → ℝ} {lam : ℝ}
    (hz : z = softThresholdMax v lam) :
    let y := Optimization.vecMax v (fun _ ↦ lam); let w := Optimization.vecMax (-v) (fun _ ↦ lam)
    let u₁ := Sum.elim (Sum.elim y v) (fun _ : Unit ↦ lam)
    let u₂ := Sum.elim (Sum.elim w v) (fun _ : Unit ↦ lam)
    let u₄ := Sum.elim y w
    IsL1ProxRelaxed2d lam v y w z (Matrix.vecMulVec u₁ u₁) (Matrix.vecMulVec u₂ u₂)
      (Matrix.vecMulVec z z) (Matrix.vecMulVec u₄ u₄) := by
  intro y w u₁ u₂ u₄
  have h3 := isL1ProxRelaxed2d_of_isL1ProxRelaxed3d
    (exists_isL1ProxRelaxed3d_of_eq_softThresholdMax hz)
  have hsub : (Matrix.vecMulVec (Sum.elim (Sum.elim z y) w)
      (Sum.elim (Sum.elim z y) w)).submatrix (Sum.map Sum.inr id) (Sum.map Sum.inr id) =
      Matrix.vecMulVec u₄ u₄ := by ext (i | i) (j | j) <;> rfl
  dsimp only at h3; rwa [hsub] at h3

/-- **`ℓ₁`-norm proximal lift soundness (`IsCoordProxMin`)** when `0 ≤ lam`. -/
theorem exists_isL1ProxRelaxed_of_isCoordProxMin {lam : ℝ} (hlam : 0 ≤ lam) {v z : d → ℝ}
    (hmin : IsCoordProxMin (fun u ↦ lam * ∑ i : d, |u i|) v z) :
    (∃ y w M₁ M₂ M₃ M₄, IsL1ProxRelaxed2d lam v y w z M₁ M₂ M₃ M₄) ∧
      (∃ y w M₁ M₂ M₃ M₄, IsL1ProxRelaxed3d lam v y w z M₁ M₂ M₃ M₄) := by
  have hz := (isCoordProxMin_l1_iff_eq_softThresholdMax hlam v z).mp hmin
  exact ⟨⟨_, _, _, _, _, _, exists_isL1ProxRelaxed2d_of_eq_softThresholdMax hz⟩,
    ⟨_, _, _, _, _, _, exists_isL1ProxRelaxed3d_of_eq_softThresholdMax hz⟩⟩

end L1ProxRelax

/-! ### 4. Initial Iterate and Parameter Set Relaxations -/

section Hypercube
variable {d : Type*}

/-- Exact rank-one lifted hypercube set `F = {(z, M) | z ∈ Set.boxSet l u ∧ M = vecMulVec z z}`. -/
def hypercubeExactSet (l u : d → ℝ) : Set ((d → ℝ) × Matrix d d ℝ) :=
  {p | p.1 ∈ Set.boxSet l u ∧ p.2 = Matrix.vecMulVec p.1 p.1}
lemma hypercubeExactSet_def (l u : d → ℝ) :
    hypercubeExactSet l u = {p | p.1 ∈ Set.boxSet l u ∧ p.2 = Matrix.vecMulVec p.1 p.1} := rfl
@[simp, grind =] lemma mem_hypercubeExactSet_iff {l u z : d → ℝ} {M : Matrix d d ℝ} :
    (z, M) ∈ hypercubeExactSet l u ↔ z ∈ Set.boxSet l u ∧ M = Matrix.vecMulVec z z := Iff.rfl

/-- Semidefinite/RLT relaxation set `G` for the hypercube `[l, u]`. -/
def hypercubeRelaxSet (l u : d → ℝ) : Set ((d → ℝ) × Matrix d d ℝ) :=
  {p | (∀ i j, 0 ≤ Matrix.rltCrossMat l u p.1 p.2 i j) ∧
    (∀ i j, 0 ≤ Matrix.rltUpperMat u p.1 p.2 i j) ∧
    (∀ i j, 0 ≤ Matrix.rltLowerMat l p.1 p.2 i j) ∧ (Matrix.rankOneLift p.2 p.1).PosSemidef}
lemma hypercubeRelaxSet_def (l u : d → ℝ) :
    hypercubeRelaxSet l u = {p | (∀ i j, 0 ≤ Matrix.rltCrossMat l u p.1 p.2 i j) ∧
      (∀ i j, 0 ≤ Matrix.rltUpperMat u p.1 p.2 i j) ∧
      (∀ i j, 0 ≤ Matrix.rltLowerMat l p.1 p.2 i j) ∧
      (Matrix.rankOneLift p.2 p.1).PosSemidef} := rfl
@[simp, grind =] lemma mem_hypercubeRelaxSet_iff {l u z : d → ℝ} {M : Matrix d d ℝ} :
    (z, M) ∈ hypercubeRelaxSet l u ↔ (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧
      (∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧ (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
      (Matrix.rankOneLift M z).PosSemidef := Iff.rfl

/-- Equivalence `(z, M) ∈ hypercubeRelaxSet l u ↔ IsRltRelaxedBox l u z M ∧ ...`. -/
theorem mem_hypercubeRelaxSet_iff_isRltRelaxedBox {l u z : d → ℝ} {M : Matrix d d ℝ} :
    (z, M) ∈ hypercubeRelaxSet l u ↔
      IsRltRelaxedBox l u z M ∧ (Matrix.rankOneLift M z).PosSemidef := by
  rw [mem_hypercubeRelaxSet_iff, isRltRelaxedBox_iff]
  exact ⟨fun ⟨hcr, hup, hlo, hlift⟩ ↦
      ⟨⟨hup, hlo, hcr, Matrix.posSemidef_of_posSemidef_rankOneLift hlift⟩, hlift⟩,
    fun ⟨⟨hup, hlo, hcr, _⟩, hlift⟩ ↦ ⟨hcr, hup, hlo, hlift⟩⟩

/-- **Hypercube SDP relaxation soundness**: `hypercubeExactSet l u ⊆ hypercubeRelaxSet l u`. -/
theorem hypercubeExactSet_subset_hypercubeRelaxSet [Finite d] (l u : d → ℝ) :
    hypercubeExactSet l u ⊆ hypercubeRelaxSet l u := by
  rintro ⟨z, M⟩ h; obtain ⟨hz, rfl⟩ := mem_hypercubeExactSet_iff.mp h
  obtain ⟨hup, hlo, hcr, hlift⟩ := Matrix.rltMat_nonneg_of_mem_boxSet hz
  exact mem_hypercubeRelaxSet_iff.mpr ⟨hcr, hup, hlo, hlift⟩

/-- **Converse hypercube box recovery** under `∀ i, l i ≤ u i`. -/
theorem mem_boxSet_of_mem_hypercubeRelaxSet [Finite d] {l u z : d → ℝ} {M : Matrix d d ℝ}
    (hlu : ∀ i, l i ≤ u i) (h : (z, M) ∈ hypercubeRelaxSet l u) : z ∈ Set.boxSet l u := by
  obtain ⟨hrlt, hlift⟩ := mem_hypercubeRelaxSet_iff_isRltRelaxedBox.mp h
  exact mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift hlu hrlt hlift

/-- **Exact hypercube projection characterization** under `∀ i, l i ≤ u i`. -/
theorem exists_mem_hypercubeRelaxSet_iff_mem_boxSet [Finite d] {l u z : d → ℝ}
    (hlu : ∀ i, l i ≤ u i) : (∃ M, (z, M) ∈ hypercubeRelaxSet l u) ↔ z ∈ Set.boxSet l u :=
  ⟨fun ⟨_, hM⟩ ↦ mem_boxSet_of_mem_hypercubeRelaxSet hlu hM,
    fun hz ↦ ⟨Matrix.vecMulVec z z,
      hypercubeExactSet_subset_hypercubeRelaxSet l u (mem_hypercubeExactSet_iff.mpr ⟨hz, rfl⟩)⟩⟩

end Hypercube

/-- **Sharpness of `∀ i, l i ≤ u i` for converse hypercube recovery on `Fin 2`**: at `l = ![2, 2]`
and `u = ![0, 0]`, `hypercubeExactSet l u = ∅`, while `(![1, 1], vecMulVec z z)` lies in
`hypercubeRelaxSet l u` outside `Set.boxSet l u`. -/
theorem hypercubeRelaxSet_not_mem_boxSet_of_gt_fin2 :
    let l : Fin 2 → ℝ := ![2, 2]; let u : Fin 2 → ℝ := ![0, 0]
    let z : Fin 2 → ℝ := ![1, 1]; let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec z z
    (∀ i, u i < l i) ∧ hypercubeExactSet l u = ∅ ∧
      (z, M) ∈ hypercubeRelaxSet l u ∧ z ∉ Set.boxSet l u := by
  intro l u z M
  have hempty : Set.boxSet l u = ∅ := by
    ext w; simp only [Set.mem_boxSet_iff, Set.mem_empty_iff_false, iff_false]; push Not
    exact ⟨0, fun h0 ↦ lt_of_lt_of_le (by norm_num [u, l]) h0⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [l, u], by ext ⟨w, N⟩; simp [hempty], ?_,
    by simp [hempty]⟩
  rw [mem_hypercubeRelaxSet_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, Matrix.posSemidef_rankOneLift_self z⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.rltCrossMat_apply, Matrix.vecMulVec_apply, l, u, z, M]
  · fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.rltUpperMat_apply, Matrix.vecMulVec_apply, u, z, M]
  · fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.rltLowerMat_apply, Matrix.vecMulVec_apply, l, z, M]

section Polyhedra
variable {m d : Type*} [Fintype d]

/-- Exact rank-one lifted polyhedral slack set `F` for `A *ᵥ z + s = b`, `0 ≤ s`. -/
def polyhedraExactSet (A : Matrix m d ℝ) (b : m → ℝ) :
    Set ((d → ℝ) × (m → ℝ) × Matrix (d ⊕ m) (d ⊕ m) ℝ) :=
  {p | A *ᵥ p.1 + p.2.1 = b ∧ (∀ i, 0 ≤ p.2.1 i) ∧
    p.2.2 = Matrix.vecMulVec (Sum.elim p.1 p.2.1) (Sum.elim p.1 p.2.1)}
lemma polyhedraExactSet_def (A : Matrix m d ℝ) (b : m → ℝ) :
    polyhedraExactSet A b = {p | A *ᵥ p.1 + p.2.1 = b ∧ (∀ i, 0 ≤ p.2.1 i) ∧
      p.2.2 = Matrix.vecMulVec (Sum.elim p.1 p.2.1) (Sum.elim p.1 p.2.1)} := rfl
@[simp, grind =] lemma mem_polyhedraExactSet_iff {A : Matrix m d ℝ} {b : m → ℝ}
    {z : d → ℝ} {s : m → ℝ} {M : Matrix (d ⊕ m) (d ⊕ m) ℝ} :
    (z, s, M) ∈ polyhedraExactSet A b ↔ A *ᵥ z + s = b ∧ (∀ i, 0 ≤ s i) ∧
      M = Matrix.vecMulVec (Sum.elim z s) (Sum.elim z s) := Iff.rfl

/-- Exact projection equivalence between `polyhedraExactSet A b` and `Optimization.IsQPFeasible`. -/
theorem exists_mem_polyhedraExactSet_iff_isQPFeasible (A : Matrix m d ℝ) (b : m → ℝ) (z : d → ℝ) :
    (∃ s M, (z, s, M) ∈ polyhedraExactSet A b) ↔ Optimization.IsQPFeasible A b z := by
  rw [Optimization.isQPFeasible_iff, polyhedron_le_iff_exists_nonneg_slack]
  exact ⟨fun ⟨s, _, h⟩ ↦ ⟨s, (mem_polyhedraExactSet_iff.mp h).1,
      (mem_polyhedraExactSet_iff.mp h).2.1⟩,
    fun ⟨s, heq, hs⟩ ↦ ⟨s, _, mem_polyhedraExactSet_iff.mpr ⟨heq, hs, rfl⟩⟩⟩

end Polyhedra

section PolyhedraRelax
variable {m d : Type*} [Fintype d] [Fintype m] [DecidableEq m]

/-- Semidefinite relaxation set `G` for the polyhedron `A *ᵥ z ≤ b`. -/
def polyhedraRelaxSet (A : Matrix m d ℝ) (b : m → ℝ) :
    Set ((d → ℝ) × (m → ℝ) × Matrix (d ⊕ m) (d ⊕ m) ℝ) :=
  {p | A *ᵥ p.1 + p.2.1 = b ∧ (∀ i, 0 ≤ p.2.1 i) ∧
    Matrix.fromCols A (1 : Matrix m m ℝ) * p.2.2 *
      (Matrix.fromCols A (1 : Matrix m m ℝ))ᵀ = Matrix.vecMulVec b b ∧
    (Matrix.rankOneLift p.2.2 (Sum.elim p.1 p.2.1)).PosSemidef}
lemma polyhedraRelaxSet_def (A : Matrix m d ℝ) (b : m → ℝ) :
    polyhedraRelaxSet A b = {p | A *ᵥ p.1 + p.2.1 = b ∧ (∀ i, 0 ≤ p.2.1 i) ∧
      Matrix.fromCols A (1 : Matrix m m ℝ) * p.2.2 *
        (Matrix.fromCols A (1 : Matrix m m ℝ))ᵀ = Matrix.vecMulVec b b ∧
      (Matrix.rankOneLift p.2.2 (Sum.elim p.1 p.2.1)).PosSemidef} := rfl
@[simp, grind =] lemma mem_polyhedraRelaxSet_iff {A : Matrix m d ℝ} {b : m → ℝ}
    {z : d → ℝ} {s : m → ℝ} {M : Matrix (d ⊕ m) (d ⊕ m) ℝ} :
    (z, s, M) ∈ polyhedraRelaxSet A b ↔ A *ᵥ z + s = b ∧ (∀ i, 0 ≤ s i) ∧
      Matrix.fromCols A (1 : Matrix m m ℝ) * M *
        (Matrix.fromCols A (1 : Matrix m m ℝ))ᵀ = Matrix.vecMulVec b b ∧
      (Matrix.rankOneLift M (Sum.elim z s)).PosSemidef := Iff.rfl

/-- **Polyhedral SDP relaxation soundness**: `polyhedraExactSet A b ⊆ polyhedraRelaxSet A b`. -/
theorem polyhedraExactSet_subset_polyhedraRelaxSet (A : Matrix m d ℝ) (b : m → ℝ) :
    polyhedraExactSet A b ⊆ polyhedraRelaxSet A b := by
  rintro ⟨z, s, M⟩ h; obtain ⟨heq, hs, rfl⟩ := mem_polyhedraExactSet_iff.mp h
  exact mem_polyhedraRelaxSet_iff.mpr (Matrix.polyhedralLift_feasible_of_mulVec_add_eq heq hs)

/-- Exact projection equivalence between `polyhedraRelaxSet A b` and `Optimization.IsQPFeasible`. -/
theorem exists_mem_polyhedraRelaxSet_iff_isQPFeasible (A : Matrix m d ℝ) (b : m → ℝ) (z : d → ℝ) :
    (∃ s M, (z, s, M) ∈ polyhedraRelaxSet A b) ↔ Optimization.IsQPFeasible A b z := by
  refine ⟨fun ⟨s, _, h⟩ ↦ ?_, fun hqp ↦ ?_⟩
  · obtain ⟨heq, hs, -, -⟩ := mem_polyhedraRelaxSet_iff.mp h
    exact Optimization.isQPFeasible_iff.mpr ((polyhedron_le_iff_exists_nonneg_slack A b z).mpr
      ⟨s, heq, hs⟩)
  · obtain ⟨s, M, hex⟩ := (exists_mem_polyhedraExactSet_iff_isQPFeasible A b z).mpr hqp
    exact ⟨s, M, polyhedraExactSet_subset_polyhedraRelaxSet A b hex⟩

end PolyhedraRelax

section LpBallReductions

/-- Block polyhedral matrix `[[I, -I], [-I, -I], [0, 1ᵀ]]` encoding the `ℓ₁`-ball epigraph. -/
def l1BallPolyMat (d : Type*) [DecidableEq d] : Matrix ((d ⊕ d) ⊕ Unit) (d ⊕ d) ℝ :=
  Matrix.fromRows (Matrix.fromBlocks (1 : Matrix d d ℝ) (-1) (-1) (-1))
    (Matrix.fromCols (0 : Matrix Unit d ℝ) (Matrix.replicateRow Unit (fun _ : d ↦ 1)))
lemma l1BallPolyMat_def (d : Type*) [DecidableEq d] :
    l1BallPolyMat d = Matrix.fromRows (Matrix.fromBlocks (1 : Matrix d d ℝ) (-1) (-1) (-1))
      (Matrix.fromCols (0 : Matrix Unit d ℝ) (Matrix.replicateRow Unit (fun _ : d ↦ 1))) := rfl
@[simp, grind =] lemma l1BallPolyMat_inl_inl_inl (d : Type*) [DecidableEq d] (i j : d) :
    l1BallPolyMat d (Sum.inl (Sum.inl i)) (Sum.inl j) = (1 : Matrix d d ℝ) i j := rfl
@[simp, grind =] lemma l1BallPolyMat_inl_inl_inr (d : Type*) [DecidableEq d] (i j : d) :
    l1BallPolyMat d (Sum.inl (Sum.inl i)) (Sum.inr j) = -(1 : Matrix d d ℝ) i j := rfl
@[simp, grind =] lemma l1BallPolyMat_inl_inr_inl (d : Type*) [DecidableEq d] (i j : d) :
    l1BallPolyMat d (Sum.inl (Sum.inr i)) (Sum.inl j) = -(1 : Matrix d d ℝ) i j := rfl
@[simp, grind =] lemma l1BallPolyMat_inl_inr_inr (d : Type*) [DecidableEq d] (i j : d) :
    l1BallPolyMat d (Sum.inl (Sum.inr i)) (Sum.inr j) = -(1 : Matrix d d ℝ) i j := rfl
@[simp, grind =] lemma l1BallPolyMat_inr_inl (d : Type*) [DecidableEq d] (u : Unit) (j : d) :
    l1BallPolyMat d (Sum.inr u) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma l1BallPolyMat_inr_inr (d : Type*) [DecidableEq d] (u : Unit) (j : d) :
    l1BallPolyMat d (Sum.inr u) (Sum.inr j) = 1 := rfl

/-- Stacked right-hand side vector `(c, -c, r)` on `(d ⊕ d) ⊕ Unit` for `l1BallPolyMat d`. -/
def l1BallPolyRhs {d : Type*} (c : d → ℝ) (r : ℝ) : (d ⊕ d) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim c (-c)) (fun _ : Unit ↦ r)
lemma l1BallPolyRhs_def {d : Type*} (c : d → ℝ) (r : ℝ) :
    l1BallPolyRhs c r = Sum.elim (Sum.elim c (-c)) (fun _ : Unit ↦ r) := rfl
@[simp, grind =] lemma l1BallPolyRhs_inl_inl {d : Type*} (c : d → ℝ) (r : ℝ) (i : d) :
    l1BallPolyRhs c r (Sum.inl (Sum.inl i)) = c i := rfl
@[simp, grind =] lemma l1BallPolyRhs_inl_inr {d : Type*} (c : d → ℝ) (r : ℝ) (i : d) :
    l1BallPolyRhs c r (Sum.inl (Sum.inr i)) = -c i := rfl
@[simp, grind =] lemma l1BallPolyRhs_inr {d : Type*} (c : d → ℝ) (r : ℝ) (u : Unit) :
    l1BallPolyRhs c r (Sum.inr u) = r := rfl

/-- Matrix–vector product of `l1BallPolyMat d` on `Sum.elim z u`. -/
@[simp] theorem l1BallPolyMat_mulVec_sumElim {d : Type*} [Fintype d] [DecidableEq d]
    (z u : d → ℝ) :
    l1BallPolyMat d *ᵥ Sum.elim z u =
      Sum.elim (Sum.elim (z - u) (-z - u)) (fun _ : Unit ↦ ∑ i : d, u i) := by
  ext ((i | i) | ⟨⟩)
  · simp [l1BallPolyMat_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
  · simp [l1BallPolyMat_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
  · simp [l1BallPolyMat_def, Matrix.mulVec, dotProduct]

/-- **Exact polyhedral reduction of the `ℓ₁`-ball** via `Optimization.IsQPFeasible`. -/
theorem l1Ball_norm_le_iff_exists_isQPFeasible {d : Type*} [Fintype d] [DecidableEq d]
    (c z : d → ℝ) (r : ℝ) :
    ‖WithLp.toLp 1 (z - c)‖ ≤ r ↔ ∃ u : d → ℝ,
      Optimization.IsQPFeasible (l1BallPolyMat d) (l1BallPolyRhs c r) (Sum.elim z u) := by
  rw [l1Ball_norm_le_iff_exists_epigraph]; refine exists_congr fun u ↦ ?_
  rw [Optimization.isQPFeasible_iff, l1BallPolyMat_mulVec_sumElim]
  refine ⟨fun ⟨h1, h2, h3⟩ k ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, hall (Sum.inr ())⟩⟩
  · rcases k with ((i | i) | ⟨⟩)
    · simp only [Sum.elim_inl, Pi.sub_apply, l1BallPolyRhs_inl_inl]; linarith [h1 i]
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, l1BallPolyRhs_inl_inr]
      linarith [h2 i]
    · exact h3
  · have hi := hall (Sum.inl (Sum.inl i))
    simp only [Sum.elim_inl, Pi.sub_apply, l1BallPolyRhs_inl_inl] at hi; linarith
  · have hi := hall (Sum.inl (Sum.inr i))
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, l1BallPolyRhs_inl_inr] at hi
    linarith

/-- **Exact lifted polyhedral characterization of the `ℓ₁`-ball** via `polyhedraRelaxSet`. -/
theorem l1Ball_norm_le_iff_exists_mem_polyhedraRelaxSet {d : Type*} [Fintype d] [DecidableEq d]
    (c z : d → ℝ) (r : ℝ) :
    ‖WithLp.toLp 1 (z - c)‖ ≤ r ↔
      ∃ u s M, (Sum.elim z u, s, M) ∈ polyhedraRelaxSet (l1BallPolyMat d) (l1BallPolyRhs c r) := by
  rw [l1Ball_norm_le_iff_exists_isQPFeasible]
  exact exists_congr fun u ↦
    (exists_mem_polyhedraRelaxSet_iff_isQPFeasible (l1BallPolyMat d) (l1BallPolyRhs c r)
      (Sum.elim z u)).symm

/-- **Forward `ℓ_∞`-ball hypercube relaxation** on `[Nonempty d]`. -/
theorem linfBall_vecMulVec_mem_hypercubeRelaxSet {d : Type*} [Fintype d] [Nonempty d]
    {c z : d → ℝ} {r : ℝ} (hz : ‖WithLp.toLp ⊤ (z - c)‖ ≤ r) :
    (z, Matrix.vecMulVec z z) ∈ hypercubeRelaxSet (fun i ↦ c i - r) (fun i ↦ c i + r) :=
  hypercubeExactSet_subset_hypercubeRelaxSet _ _
    (mem_hypercubeExactSet_iff.mpr ⟨(linfBall_norm_le_iff_mem_boxSet c z r).mp hz, rfl⟩)

/-- **Exact `ℓ_∞`-ball hypercube relaxation equivalence** on `[Nonempty d]` for `0 ≤ r`. -/
theorem linfBall_norm_le_iff_exists_mem_hypercubeRelaxSet {d : Type*} [Fintype d] [Nonempty d]
    (c z : d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖WithLp.toLp ⊤ (z - c)‖ ≤ r ↔
      ∃ M, (z, M) ∈ hypercubeRelaxSet (fun i ↦ c i - r) (fun i ↦ c i + r) := by
  rw [linfBall_norm_le_iff_mem_boxSet,
    ← exists_mem_hypercubeRelaxSet_iff_mem_boxSet (fun i ↦ by linarith : ∀ i, c i - r ≤ c i + r)]

end LpBallReductions

/-- **Dimension mismatch witness for the `ℓ₂`-ball matrix carrier**: for every nonempty finite `d`,
`Fintype.card d ≠ Fintype.card (d ⊕ d)` and `IsEmpty (d ≃ (d ⊕ d))`. -/
theorem prop7_l2Ball_M_dim_mismatch (d : Type*) [Fintype d] [Nonempty d] :
    Fintype.card d ≠ Fintype.card (d ⊕ d) ∧ IsEmpty (d ≃ (d ⊕ d)) := by
  have hpos : 0 < Fintype.card d := Fintype.card_pos
  have hne : Fintype.card d ≠ Fintype.card (d ⊕ d) := by rw [Fintype.card_sum]; omega
  exact ⟨hne, ⟨fun e ↦ hne (Fintype.card_congr e)⟩⟩

section L2Ball
variable {d : Type*} [Fintype d]

/-- Exact rank-one lifted `ℓ₂`-ball set `F = {(z, M) | ‖WithLp.toLp 2 (z - c)‖ ≤ r ∧ M = z zᵀ}`. -/
def l2BallExactSet (c : d → ℝ) (r : ℝ) : Set ((d → ℝ) × Matrix d d ℝ) :=
  {p | ‖WithLp.toLp 2 (p.1 - c)‖ ≤ r ∧ p.2 = Matrix.vecMulVec p.1 p.1}
lemma l2BallExactSet_def (c : d → ℝ) (r : ℝ) :
    l2BallExactSet c r = {p | ‖WithLp.toLp 2 (p.1 - c)‖ ≤ r ∧ p.2 = Matrix.vecMulVec p.1 p.1} := rfl
@[simp, grind =] lemma mem_l2BallExactSet_iff {c z : d → ℝ} {r : ℝ} {M : Matrix d d ℝ} :
    (z, M) ∈ l2BallExactSet c r ↔ ‖WithLp.toLp 2 (z - c)‖ ≤ r ∧ M = Matrix.vecMulVec z z := Iff.rfl

/-- Semidefinite relaxation set `G` for the `ℓ₂`-ball `‖WithLp.toLp 2 (z - c)‖ ≤ r`. -/
def l2BallRelaxSet (c : d → ℝ) (r : ℝ) : Set ((d → ℝ) × Matrix d d ℝ) :=
  {p | p.2.trace - 2 * (c ⬝ᵥ p.1) + c ⬝ᵥ c ≤ r ^ 2 ∧ (Matrix.rankOneLift p.2 p.1).PosSemidef}
lemma l2BallRelaxSet_def (c : d → ℝ) (r : ℝ) :
    l2BallRelaxSet c r = {p | p.2.trace - 2 * (c ⬝ᵥ p.1) + c ⬝ᵥ c ≤ r ^ 2 ∧
      (Matrix.rankOneLift p.2 p.1).PosSemidef} := rfl
@[simp, grind =] lemma mem_l2BallRelaxSet_iff {c z : d → ℝ} {r : ℝ} {M : Matrix d d ℝ} :
    (z, M) ∈ l2BallRelaxSet c r ↔
      M.trace - 2 * (c ⬝ᵥ z) + c ⬝ᵥ c ≤ r ^ 2 ∧ (Matrix.rankOneLift M z).PosSemidef := Iff.rfl

/-- **`ℓ₂`-ball SDP relaxation soundness**: `l2BallExactSet c r ⊆ l2BallRelaxSet c r` for all
`r : ℝ`. -/
theorem l2BallExactSet_subset_l2BallRelaxSet (c : d → ℝ) (r : ℝ) :
    l2BallExactSet c r ⊆ l2BallRelaxSet c r := by
  rintro ⟨z, M⟩ h; obtain ⟨hz, rfl⟩ := mem_l2BallExactSet_iff.mp h
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  exact mem_l2BallRelaxSet_iff.mpr
    (Matrix.l2BallLift_of_dotProduct_le ((l2Ball_norm_le_iff_dotProduct_le_sq c z hr).mp hz))

/-- **Converse `ℓ₂`-ball projection recovery** under `0 ≤ r`. -/
theorem norm_sub_le_of_mem_l2BallRelaxSet {c z : d → ℝ} {r : ℝ} {M : Matrix d d ℝ}
    (hr : 0 ≤ r) (h : (z, M) ∈ l2BallRelaxSet c r) : ‖WithLp.toLp 2 (z - c)‖ ≤ r := by
  obtain ⟨htr, hpsd⟩ := mem_l2BallRelaxSet_iff.mp h
  exact (l2Ball_norm_le_iff_dotProduct_le_sq c z hr).mpr
    (Matrix.dotProduct_sub_le_sq_of_l2BallLift hpsd htr)

/-- **Exact `ℓ₂`-ball projection equivalence** under `0 ≤ r`. -/
theorem exists_mem_l2BallRelaxSet_iff_norm_sub_le (c z : d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ M, (z, M) ∈ l2BallRelaxSet c r) ↔ ‖WithLp.toLp 2 (z - c)‖ ≤ r :=
  ⟨fun ⟨_, hM⟩ ↦ norm_sub_le_of_mem_l2BallRelaxSet hr hM,
    fun hz ↦ ⟨Matrix.vecMulVec z z,
      l2BallExactSet_subset_l2BallRelaxSet c r (mem_l2BallExactSet_iff.mpr ⟨hz, rfl⟩)⟩⟩

/-- **Sharpness of `0 ≤ r` in converse `ℓ₂`-ball recovery** at `r = -1`. -/
theorem l2BallRelaxSet_neg_radius_sharpness (c : d → ℝ) :
    l2BallExactSet c (-1) = ∅ ∧ (c, Matrix.vecMulVec c c) ∈ l2BallRelaxSet c (-1) := by
  refine ⟨?_, ?_⟩
  · ext ⟨z, M⟩; simp only [mem_l2BallExactSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hz, -⟩; linarith [norm_nonneg (WithLp.toLp 2 (z - c))]
  · rw [mem_l2BallRelaxSet_iff, Matrix.trace_vecMulVec_sub_two_dotProduct_add, sub_self,
      dotProduct_zero]
    exact ⟨by norm_num, Matrix.posSemidef_rankOneLift_self c⟩

end L2Ball

/-! ### 5. Concrete `[Nontrivial]` `Fin 2` Witnesses and Strict SDP Relaxation Gaps -/

section Witnesses

/-- **Strict SDP relaxation gap witness for `maxRelaxSet` on `Fin 2`**: `(y, x, l, M) ∈ maxRelaxSet`
holds with `y = ![1, 0] ≠ 0 = vecMax x l` (so `(y, x, l, M) ∉ maxExactSet`), alongside exact and
negative witnesses. -/
theorem maxRelaxSet_strict_gap_witness_fin2 :
    let x : Fin 2 → ℝ := 0; let l : Fin 2 → ℝ := 0; let y : Fin 2 → ℝ := ![1, 0]
    let z := Sum.elim (Sum.elim y x) l
    let w := Sum.elim (Sum.elim (![0, 0] : Fin 2 → ℝ) ![1, 0]) ![-1, 0]
    let M := Matrix.vecMulVec z z + Matrix.vecMulVec w w
    (x, x, l, Matrix.vecMulVec (Sum.elim (Sum.elim x x) l) (Sum.elim (Sum.elim x x) l)) ∈
        maxExactSet ∧
      (y, x, l, M) ∈ maxRelaxSet ∧ y ≠ Optimization.vecMax x l ∧
      (y, x, l, M) ∉ maxExactSet ∧ (![-1, 0], x, l, M) ∉ maxRelaxSet := by
  intro x l y z w M
  have hy_ne : y ≠ Optimization.vecMax x l := fun h ↦ by
    have h0 := congrFun h 0; norm_num [y, x, l] at h0
  refine ⟨mem_maxExactSet_iff.mpr ⟨by ext i; simp [x, l], rfl⟩, ?_, hy_ne,
    fun h ↦ hy_ne (mem_maxExactSet_iff.mp h).1, fun h ↦ ?_⟩
  · rw [mem_maxRelaxSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x, y],
      fun i ↦ by fin_cases i <;> norm_num [l, y], ?_, ?_⟩
    · dsimp only [M]
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_complTraceMat_mul_vecMulVec,
        Matrix.trace_complTraceMat_mul_vecMulVec]
      norm_num [y, x, l, dotProduct, Fin.sum_univ_two]
    · rw [Matrix.rankOneLift_posSemidef_iff]; dsimp only [M]; rw [add_sub_cancel_left]
      exact Matrix.posSemidef_of_posSemidef_rankOneLift (Matrix.posSemidef_rankOneLift_self w)
  · have h0 := (mem_maxRelaxSet_iff.mp h).1 0; norm_num [x] at h0

/-- **Exact, strict-gap, and negative witnesses for `affineRelaxSet` on `Fin 2`**. -/
theorem affineRelaxSet_witnesses_fin2 :
    let x : Fin 2 → ℝ := ![1, 2]; let q : Fin 2 → ℝ := ![3, 4]
    let M₁ := Matrix.vecMulVec x x + 1
    let M₂ := Matrix.vecMulVec (Sum.elim x q) (Sum.elim x q) + 1
    (x, x, q, Matrix.vecMulVec x x, Matrix.vecMulVec (Sum.elim x q) (Sum.elim x q)) ∈
        affineExactSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
      (x, x, q, M₁, M₂) ∈ affineRelaxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
      (x, x, q, M₁, M₂) ∉ affineExactSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
      ((0 : Fin 2 → ℝ), x, q, M₁, M₂) ∉ affineRelaxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
  intro x q M₁ M₂
  have hId : Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) *
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = 1 := by
    rw [Matrix.mul_one, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]; simp
  refine ⟨mem_affineExactSet_iff.mpr ⟨by simp, rfl, rfl⟩, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_affineRelaxSet_iff]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · dsimp only [M₁, M₂]
      rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
        hId, Matrix.mul_vecMulVec_mul_transpose, Matrix.fromCols_mulVec_sumElim]
      simp
    · rw [Matrix.rankOneLift_posSemidef_iff]; dsimp only [M₁]; rw [add_sub_cancel_left]
      exact Matrix.PosDef.one.posSemidef
    · rw [Matrix.rankOneLift_posSemidef_iff]; dsimp only [M₂]; rw [add_sub_cancel_left]
      exact Matrix.PosDef.one.posSemidef
  · have hM := (mem_affineExactSet_iff.mp h).2.1
    have h00 := congrFun (congrFun hM 0) 0; simp [M₁] at h00
  · have heq := (mem_affineRelaxSet_iff.mp h).1
    have h0 := congrFun heq 0; norm_num [x] at h0

/-- **Positive and negative witnesses on `Fin 2` for `IsQuadLinearLift`, `IsNonnegProxRelaxed`,
`IsBoxProxRelaxed`, `IsL1ProxRelaxed2d`, and `IsL1ProxRelaxed3d`**. -/
theorem proxRelaxed_witnesses_fin2 :
    (∃ M₁ M₂, IsQuadLinearLift (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1] ![1, 1] ![2, 0] M₁ M₂) ∧
      (∀ M₁ M₂,
        ¬ IsQuadLinearLift (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1] ![1, 1] ![0, 0] M₁ M₂) ∧
      (∃ M, IsNonnegProxRelaxed (![2, 0] : Fin 2 → ℝ) ![2, -1] M) ∧
      (∀ M, ¬ IsNonnegProxRelaxed (![-1, 0] : Fin 2 → ℝ) ![2, -1] M) ∧
      (∃ y M₁ M₂, IsBoxProxRelaxed (![0, -1] : Fin 2 → ℝ) ![2, 1] ![5, -3] y ![2, -1] M₁ M₂) ∧
      (∀ y M₁ M₂, ¬ IsBoxProxRelaxed (![0, -1] : Fin 2 → ℝ) ![2, 1] ![5, -3] y ![3, 0] M₁ M₂) ∧
      (∃ y w M₁ M₂ M₃ M₄, IsL1ProxRelaxed2d 1 (![3, -1 / 2] : Fin 2 → ℝ) y w ![2, 0]
        M₁ M₂ M₃ M₄) ∧
      (∃ y w M₁ M₂ M₃ M₄, IsL1ProxRelaxed3d 1 (![3, -1 / 2] : Fin 2 → ℝ) y w ![2, 0]
        M₁ M₂ M₃ M₄) ∧
      (∀ M₁ M₂ M₃ M₄, ¬ IsL1ProxRelaxed2d 1 (![3, -1 / 2] : Fin 2 → ℝ) ![3, 1] ![1, 1] ![0, 0]
        M₁ M₂ M₃ M₄) ∧
      (∀ M₁ M₂ M₃ M₄, ¬ IsL1ProxRelaxed3d 1 (![3, -1 / 2] : Fin 2 → ℝ) ![3, 1] ![1, 1] ![0, 0]
        M₁ M₂ M₃ M₄) := by
  have hst : (![2, 0] : Fin 2 → ℝ) = softThresholdMax (![3, -1 / 2] : Fin 2 → ℝ) 1 := by
    ext i; fin_cases i <;> norm_num [softThresholdMax_apply]
  refine ⟨⟨_, _, isQuadLinearLift_vecMulVec_of_mulVec_eq (by ext i; fin_cases i <;> norm_num)⟩,
    fun M₁ M₂ h ↦ ?_,
    ⟨_, isNonnegProxRelaxed_vecMulVec_of_eq_vecMax (by ext i; fin_cases i <;> norm_num)⟩,
    fun M h ↦ ?_,
    ⟨_, _, _, isBoxProxRelaxed_vecMulVec_of_eq_min_max (by ext i; fin_cases i <;> norm_num)⟩,
    fun y M₁ M₂ h ↦ ?_,
    ⟨_, _, _, _, _, _, exists_isL1ProxRelaxed2d_of_eq_softThresholdMax hst⟩,
    ⟨_, _, _, _, _, _, exists_isL1ProxRelaxed3d_of_eq_softThresholdMax hst⟩,
    fun M₁ M₂ M₃ M₄ h ↦ ?_, fun M₁ M₂ M₃ M₄ h ↦ ?_⟩
  · have h0 := congrFun (isQuadLinearLift_iff.mp h).1 0; norm_num at h0
  · have h0 := (isNonnegProxRelaxed_iff.mp h).1 0; norm_num at h0
  · have h0 := (isBoxProxRelaxed_iff.mp h).2.2.1 0; norm_num at h0
  · have h0 := congrFun (isL1ProxRelaxed2d_iff.mp h).2.2.2.2.1 0; norm_num at h0
  · have h0 := congrFun (isL1ProxRelaxed3d_iff.mp h).2.2.2.2.1 0; norm_num at h0

/-- **Positive and negative witnesses on `Fin 2` for `hypercubeRelaxSet`, `polyhedraRelaxSet`
(via `l1BallPolyMat`), and `l2BallRelaxSet`**. -/
theorem initialSetRelax_witnesses_fin2 :
    (∃ M, (![1 / 2, 1], M) ∈ hypercubeRelaxSet (![0, 0] : Fin 2 → ℝ) ![1, 2]) ∧
      ¬ (∃ M, (![2, 0], M) ∈ hypercubeRelaxSet (![0, 0] : Fin 2 → ℝ) ![1, 2]) ∧
      (∃ u s M, (Sum.elim (![1 / 2, 1 / 2] : Fin 2 → ℝ) u, s, M) ∈
        polyhedraRelaxSet (l1BallPolyMat (Fin 2)) (l1BallPolyRhs 0 1)) ∧
      ¬ (∃ u s M, (Sum.elim (![1, 1] : Fin 2 → ℝ) u, s, M) ∈
        polyhedraRelaxSet (l1BallPolyMat (Fin 2)) (l1BallPolyRhs 0 1)) ∧
      (∃ M, (![3 / 5, 4 / 5], M) ∈ l2BallRelaxSet (0 : Fin 2 → ℝ) 1) ∧
      ¬ (∃ M, (![1, 1], M) ∈ l2BallRelaxSet (0 : Fin 2 → ℝ) 1) := by
  have hlu : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ (![1, 2] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  rw [exists_mem_hypercubeRelaxSet_iff_mem_boxSet hlu,
    exists_mem_hypercubeRelaxSet_iff_mem_boxSet hlu,
    ← l1Ball_norm_le_iff_exists_mem_polyhedraRelaxSet,
    ← l1Ball_norm_le_iff_exists_mem_polyhedraRelaxSet,
    exists_mem_l2BallRelaxSet_iff_norm_sub_le 0 _ zero_le_one,
    exists_mem_l2BallRelaxSet_iff_norm_sub_le 0 _ zero_le_one,
    l2Ball_norm_le_iff_dotProduct_le_sq 0 _ zero_le_one,
    l2Ball_norm_le_iff_dotProduct_le_sq 0 _ zero_le_one]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun hz ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := (Set.mem_boxSet_iff.mp hz 0).2; norm_num at h0
  · rw [PiLp.norm_eq_of_L1]; norm_num [Fin.sum_univ_two]
  · rw [PiLp.norm_eq_of_L1]; norm_num [Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]

end Witnesses

end Papers.arxiv_2403_03331
