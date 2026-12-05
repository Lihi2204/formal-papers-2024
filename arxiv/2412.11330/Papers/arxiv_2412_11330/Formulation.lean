module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, and Bartolomeo Stellato,
"Exact Verification of First-Order Methods via Mixed-Integer Linear Programming",
arXiv:2412.11330, https://arxiv.org/abs/2412.11330.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Verification Problem Formulation, Objective Encoding, and Affine Steps

Formalization of Section 1.1 (`eq:prob`, `eq:verify`, `eq:vp`) and Sections 2.0–2.2
(`eq:iterations`, `apx:obj`, `eq:affinestep`, `eq:gd_step`, `eq:prox_constrained_qp`) of Ranjan,
Park, Gualandi, Lodi, and Stellato, *Exact Verification of First-Order Methods via Mixed-Integer
Linear Programming* (`arXiv:2412.11330`).

## Main declarations

- **Parametric conic quadratic programs (`eq:prob`)**: `zeroCone`, `nonnegOrthant`, `boxCone`,
  `IsSelectedCone`, `conicProduct`, `isConvexPolyhedron_zeroCone`,
  `isConvexPolyhedron_nonnegOrthant`, `isConvexPolyhedron_boxCone`,
  `IsSelectedCone.isConvexPolyhedron`, `isConvexPolyhedron_conicProduct`, `ParametricQP`,
  `ParametricQP.obj`, `ParametricQP.IsFeasible`, `ParametricQP.IsOptimal`,
  `ParametricQP.obj_eq_dotProduct_of_quadMat_eq_zero`, `ParametricQP.convex_feasiblePrimal`,
  `ParametricQP.convexOn_obj`.
- **Verification problem and multi-step decomposition (`eq:verify`, `eq:vp`, `eq:iterations`)**:
  `IsParametricLipschitz`, `iterStep`, `iterStep_lipschitz`, `fixedPointResidual`,
  `iterStep_sub_pred_eq_fixedPointResidual`, `residualNormSet`, `worstCaseResidual`,
  `norm_le_worstCaseResidual`, `worstCaseResidual_le_iff`, `verify_iff_worstCaseResidual_le`,
  `worstCaseResidual_bddAbove_of_isCompact`, `exists_attains_worstCaseResidual_of_isCompact`,
  `IsVpTrajectory`, `worstCaseResidual_eq_vpSup`, `iterStepList`,
  `iterStepList_ofFn_iff_existsUnique`, `trajectory_iff_existsUnique_intermediate`.
- **Objective MILP encoding (`apx:obj`)**: `residualLowerBound`, `residualUpperBound`,
  `residual_bounds_sound`, `objMilpBigM`, `IsObjMilpFeasible`, `IsObjMilpFeasible.abs_eq_add`,
  `IsObjMilpFeasible.eq_norm`, `isObjMilpFeasible_iff_bounds_and_max`,
  `isObjMilpFeasible_iff_eq_norm`, `IsObjMilpLocalFeasible`,
  `erratum_obj_milp_local_bigM_infeasible`.
- **Affine steps (`eq:affinestep`, `eq:gd_step`, `eq:prox_constrained_qp`)**: `IsAffineStep`,
  `isAffineStep_iff_eq_inv_mul`, `gdStep`, `eq_gdStep_iff_isAffineStep`, `affineStep_momentum_eq`,
  `eq_momentumStep_iff_isAffineStep`, `shrinkageProxObj`, `shrinkage_minimizer_iff`,
  `eq_shrinkage_iff_isAffineStep`, `onesKroneckerId`, `onesKroneckerId_mulVec`,
  `eq_avgRestart_iff_isAffineStep`, `avgRestart_mem_of_convex`, `halpernStep_eq`,
  `eq_halpernStep_iff_isAffineStep`, `qpProxObj`, `constrainedQpProxLhs`, `constrainedQpProxRhs`,
  `isAffineStep_constrainedQpProx_iff`, `constrainedQpProx_of_kkt`, `posDef_add_inv_smul_one`,
  `isUnit_det_add_inv_smul_one`, `unconstrainedQpProx_iff_minimizer`,
  `erratum_unconstrained_prox_missing_inv_lam`, `rightPseudoInv`, `affineSubspaceProj`,
  `linearIndependent_rows_iff_isUnit_det_mul_transpose`, `mul_rightPseudoInv`,
  `affineSubspaceProj_feasible`, `affineSubspaceProj_minimizer_iff`,
  `eq_affineSubspaceProj_iff_isAffineStep`.
- **Non-vacuity witness**: `formulation_fin2_witness`.

## Source correspondence

- `eq:prob` (Section 1.1, lines 208–221): `zeroCone`, `nonnegOrthant`, `boxCone`, `IsSelectedCone`,
  `conicProduct`, `ParametricQP`, `ParametricQP.obj`, `ParametricQP.IsFeasible`,
  `ParametricQP.IsOptimal`, `ParametricQP.convex_feasiblePrimal`, `ParametricQP.convexOn_obj`.
- `eq:verify`, `eq:vp` (Section 1.1, lines 223–253): `IsParametricLipschitz`, `iterStep`,
  `fixedPointResidual`, `worstCaseResidual`, `worstCaseResidual_le_iff`,
  `verify_iff_worstCaseResidual_le`, `exists_attains_worstCaseResidual_of_isCompact`,
  `IsVpTrajectory`, `worstCaseResidual_eq_vpSup`.
- `eq:iterations` (Section 2, lines 303–312): `iterStepList`, `iterStepList_ofFn_iff_existsUnique`,
  `trajectory_iff_existsUnique_intermediate`.
- `apx:obj` (Section 2.1, lines 317–330): `residualLowerBound`, `residualUpperBound`,
  `objMilpBigM`, `IsObjMilpFeasible`, `isObjMilpFeasible_iff_bounds_and_max`,
  `isObjMilpFeasible_iff_eq_norm`, `erratum_obj_milp_local_bigM_infeasible`.
- `eq:affinestep`, `eq:gd_step`, `eq:prox_constrained_qp` (Section 2.2, lines 336–439):
  `IsAffineStep`, `isAffineStep_iff_eq_inv_mul`, `gdStep`, `eq_gdStep_iff_isAffineStep`,
  `affineStep_momentum_eq`, `eq_momentumStep_iff_isAffineStep`, `shrinkage_minimizer_iff`,
  `eq_shrinkage_iff_isAffineStep`, `eq_avgRestart_iff_isAffineStep`,
  `eq_halpernStep_iff_isAffineStep`, `constrainedQpProx_of_kkt`,
  `unconstrainedQpProx_iff_minimizer`, `erratum_unconstrained_prox_missing_inv_lam`,
  `affineSubspaceProj_minimizer_iff`, `eq_affineSubspaceProj_iff_isAffineStep`.

## Formalization Notes

1. **Section 2.1 (`apx:obj`, lines 321–327)**: The displayed upper bound
   `δ_K ≤ t⁺ + t⁻ + max{t̄, -t̲} ⊙ (1 - γ)` uses coordinatewise `max{t̄_i, -t̲_i}` rather than a
   uniform scalar upper bound. On `d = 2` with `t̲ = (-10, -1)`, `t̄ = (10, 1)`, `t = (10, 0)`, the
   coordinatewise system is infeasible (`erratum_obj_milp_local_bigM_infeasible`); `objMilpBigM`
   restores exactness (`isObjMilpFeasible_iff_eq_norm`).
2. **Section 2.2 (Unconstrained quadratic proximal step, lines 425–428)**: Dropping `A` and `ν`
   omits `λ⁻¹` on `v`, writing `(P + λ⁻¹ I) w = v - x` instead of `(P + λ⁻¹ I) w = λ⁻¹ v - x`. On
   `d = 1` with `P = 0, x = 0, v = 1, λ = 2`, the former gives `w = 2 ≠ 1`
   (`erratum_unconstrained_prox_missing_inv_lam`); `unconstrainedQpProx_iff_minimizer` proves the
   repaired characterization.
-/

namespace Papers.arxiv_2412_11330

@[expose] public section

open scoped Matrix BigOperators

/-! ### Private Linear-Algebra Helpers -/

section Helpers

private lemma dotProduct_transpose_mulVec {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (u : Fin m → ℝ) (v : Fin d → ℝ) :
    dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma eq_of_sum_sq_sub_eq_zero {d : ℕ} {u v : Fin d → ℝ}
    (h : (∑ i : Fin d, (u i - v i) ^ 2) = 0) : u = v := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i - v i)).mp h
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))

private lemma posSemidef_quad_nonneg {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (v : Fin d → ℝ) : 0 ≤ dotProduct v (P *ᵥ v) := by
  simpa using hP.dotProduct_mulVec_nonneg v

private lemma quad_taylor_eq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (q z w : Fin d → ℝ) :
    ((1 / 2 : ℝ) * dotProduct z (P *ᵥ z) + dotProduct q z) -
        ((1 / 2 : ℝ) * dotProduct w (P *ᵥ w) + dotProduct q w) =
      dotProduct (P *ᵥ w + q) (z - w) +
        (1 / 2 : ℝ) * dotProduct (z - w) (P *ᵥ (z - w)) := by
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hsym : dotProduct z (P *ᵥ w) = dotProduct w (P *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, dotProduct_comm]
  have hc1 : dotProduct (P *ᵥ w) z = dotProduct z (P *ᵥ w) := dotProduct_comm _ _
  have hc2 : dotProduct (P *ᵥ w) w = dotProduct w (P *ᵥ w) := dotProduct_comm _ _
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, add_dotProduct]
  linarith

end Helpers

/-! ### Section 1.1: Parametric Conic Quadratic Programs -/

section ParametricConicQP

/-- The zero equality-constraint set `{0}^k ⊆ ℝ^k` in `eq:prob`. -/
def zeroCone (k : ℕ) : Set (Fin k → ℝ) := {0}

@[simp] theorem mem_zeroCone_iff {k : ℕ} {r : Fin k → ℝ} : r ∈ zeroCone k ↔ r = 0 := Iff.rfl

/-- The nonnegative orthant `ℝ₊^k = {r ∈ ℝ^k | ∀ j, 0 ≤ r j}` in `eq:prob`. -/
def nonnegOrthant (k : ℕ) : Set (Fin k → ℝ) := {r | ∀ j, 0 ≤ r j}

@[simp] theorem mem_nonnegOrthant_iff {k : ℕ} {r : Fin k → ℝ} :
    r ∈ nonnegOrthant k ↔ ∀ j, 0 ≤ r j := Iff.rfl

/-- The coordinate box `[lo, hi] = {r ∈ ℝ^k | ∀ j, lo j ≤ r j ∧ r j ≤ hi j}` in `eq:prob`. -/
def boxCone {k : ℕ} (lo hi : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {r | ∀ j, lo j ≤ r j ∧ r j ≤ hi j}

@[simp] theorem mem_boxCone_iff {k : ℕ} {lo hi r : Fin k → ℝ} :
    r ∈ boxCone lo hi ↔ ∀ j, lo j ≤ r j ∧ r j ≤ hi j := Iff.rfl

/-- `boxCone lo hi` coincides with `Set.pi Set.univ (fun j ↦ Set.Icc (lo j) (hi j))`. -/
theorem boxCone_eq_pi_Icc {k : ℕ} (lo hi : Fin k → ℝ) :
    boxCone lo hi = Set.pi Set.univ fun j ↦ Set.Icc (lo j) (hi j) := by
  ext r; simp only [boxCone, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

/-- The zero cone is the degenerate box `[0, 0]`. -/
theorem zeroCone_eq_boxCone (k : ℕ) : zeroCone k = boxCone (0 : Fin k → ℝ) 0 := by
  ext r
  simp only [mem_zeroCone_iff, mem_boxCone_iff, Pi.zero_apply, funext_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩

/-- Every coordinate box `boxCone lo hi` is a convex polyhedron. -/
theorem isConvexPolyhedron_boxCone {k : ℕ} (lo hi : Fin k → ℝ) :
    TauCeti.IsConvexPolyhedron (boxCone lo hi) :=
  boxCone_eq_pi_Icc lo hi ▸ TauCeti.isConvexPolyhedron_pi_Icc lo hi

/-- The zero cone `zeroCone k` is a convex polyhedron. -/
theorem isConvexPolyhedron_zeroCone (k : ℕ) : TauCeti.IsConvexPolyhedron (zeroCone k) :=
  zeroCone_eq_boxCone k ▸ isConvexPolyhedron_boxCone 0 0

/-- The nonnegative orthant `nonnegOrthant k` is a convex polyhedron. -/
theorem isConvexPolyhedron_nonnegOrthant (k : ℕ) :
    TauCeti.IsConvexPolyhedron (nonnegOrthant k) := by
  let ineq (j : Fin k) : (Fin k → ℝ) →ᴬ[ℝ] ℝ :=
    -(ContinuousLinearMap.proj j).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall ineq using 1
  ext r; simp [ineq]

/-- Membership of a block `C ⊆ ℝ^k` in `{zeroCone, nonnegOrthant, boxCone}`. -/
def IsSelectedCone {k : ℕ} (C : Set (Fin k → ℝ)) : Prop :=
  C = zeroCone k ∨ C = nonnegOrthant k ∨ ∃ lo hi : Fin k → ℝ, C = boxCone lo hi

@[simp] theorem isSelectedCone_iff {k : ℕ} {C : Set (Fin k → ℝ)} :
    IsSelectedCone C ↔
      C = zeroCone k ∨ C = nonnegOrthant k ∨ ∃ lo hi : Fin k → ℝ, C = boxCone lo hi := Iff.rfl

/-- Every block from `IsSelectedCone` is a convex polyhedron. -/
theorem IsSelectedCone.isConvexPolyhedron {k : ℕ} {C : Set (Fin k → ℝ)} (hC : IsSelectedCone C) :
    TauCeti.IsConvexPolyhedron C := by
  rcases hC with rfl | rfl | ⟨lo, hi, rfl⟩
  · exact isConvexPolyhedron_zeroCone k
  · exact isConvexPolyhedron_nonnegOrthant k
  · exact isConvexPolyhedron_boxCone lo hi

/-- Cartesian product `C_0 × ⋯ × C_{L-1}` of block constraint sets `C l ⊆ ℝ^{nBlk l}`. -/
def conicProduct {L : ℕ} {nBlk : Fin L → ℕ} (C : ∀ l : Fin L, Set (Fin (nBlk l) → ℝ)) :
    Set ((Σ l : Fin L, Fin (nBlk l)) → ℝ) :=
  {r | ∀ l : Fin L, (fun j ↦ r ⟨l, j⟩) ∈ C l}

@[simp] theorem mem_conicProduct_iff {L : ℕ} {nBlk : Fin L → ℕ}
    {C : ∀ l : Fin L, Set (Fin (nBlk l) → ℝ)} {r : (Σ l : Fin L, Fin (nBlk l)) → ℝ} :
    r ∈ conicProduct C ↔ ∀ l : Fin L, (fun j ↦ r ⟨l, j⟩) ∈ C l := Iff.rfl

private lemma isConvexPolyhedron_biInter_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (F : Finset ι) {P : ι → Set E}
    (hP : ∀ i ∈ F, TauCeti.IsConvexPolyhedron (P i)) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ F, x ∈ P i} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    convert TauCeti.isConvexPolyhedron_univ (E := E) using 1
    ext x; simp
  | insert a s _ ih =>
    have haP := hP a (Finset.mem_insert_self a s)
    have hsP := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    convert haP.inter hsP using 1
    ext x; simp

/-- A finite product `conicProduct C` of convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_conicProduct {L : ℕ} {nBlk : Fin L → ℕ}
    {C : ∀ l : Fin L, Set (Fin (nBlk l) → ℝ)}
    (hC : ∀ l : Fin L, TauCeti.IsConvexPolyhedron (C l)) :
    TauCeti.IsConvexPolyhedron (conicProduct C) := by
  let blockProj (l : Fin L) :
      (((Σ i : Fin L, Fin (nBlk i)) → ℝ) →ᴬ[ℝ] (Fin (nBlk l) → ℝ)) :=
    (ContinuousLinearMap.pi fun j : Fin (nBlk l) ↦
      ContinuousLinearMap.proj (⟨l, j⟩ : Σ i : Fin L, Fin (nBlk i))).toContinuousAffineMap
  have hpre : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      TauCeti.IsConvexPolyhedron (blockProj l ⁻¹' C l) :=
    fun l _ ↦ (hC l).preimage (blockProj l)
  convert isConvexPolyhedron_biInter_finset Finset.univ hpre using 1
  ext r; simp [blockProj]

/-- Parametric convex quadratic program (`eq:prob`):
`minimize (1 / 2) zᵀ P z + q(x)ᵀ z` subject to `A z + r = b(x)` and `r ∈ conicProduct cones`
for instance parameters `x ∈ paramSet ⊆ ℝ^p`. -/
structure ParametricQP (n p L : ℕ) (nBlk : Fin L → ℕ) where
  /-- Positive semidefinite quadratic cost matrix `P ∈ S₊ⁿ`. -/
  quadMat : Matrix (Fin n) (Fin n) ℝ
  /-- Affine linear-cost map `q : ℝ^p →ᵃ[ℝ] ℝ^n`. -/
  linCost : (Fin p → ℝ) →ᵃ[ℝ] (Fin n → ℝ)
  /-- Constraint matrix `A` from `ℝ^n` into the block slack space. -/
  constrMat : Matrix (Σ l : Fin L, Fin (nBlk l)) (Fin n) ℝ
  /-- Affine right-hand side map `b : ℝ^p →ᵃ[ℝ] ∏ l, ℝ^{nBlk l}`. -/
  rhs : (Fin p → ℝ) →ᵃ[ℝ] ((Σ l : Fin L, Fin (nBlk l)) → ℝ)
  /-- Block constraint sets `C_0, …, C_{L-1}`. -/
  cones : ∀ l : Fin L, Set (Fin (nBlk l) → ℝ)
  /-- Polyhedral instance parameter set `X ⊆ ℝ^p`. -/
  paramSet : Set (Fin p → ℝ)
  /-- Positive semidefiniteness of `quadMat`. -/
  posSemidef_quadMat : quadMat.PosSemidef
  /-- Convex-polyhedrality of `paramSet`. -/
  isConvexPolyhedron_paramSet : TauCeti.IsConvexPolyhedron paramSet
  /-- Membership of every block `cones l` in `{zeroCone, nonnegOrthant, boxCone}`. -/
  selected_cones : ∀ l : Fin L, IsSelectedCone (cones l)

/-- Parametric quadratic objective `f(z, x) = (1 / 2) zᵀ P z + q(x)ᵀ z` of `eq:prob`. -/
noncomputable def ParametricQP.obj {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (z : Fin n → ℝ) (x : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (prob.quadMat *ᵥ z) + dotProduct (prob.linCost x) z

theorem ParametricQP.obj_def {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (z : Fin n → ℝ) (x : Fin p → ℝ) :
    prob.obj z x =
      (1 / 2 : ℝ) * dotProduct z (prob.quadMat *ᵥ z) + dotProduct (prob.linCost x) z := rfl

/-- Linear-programming specialization (`P = 0`): when `prob.quadMat = 0`, `prob.obj z x` reduces
to the linear cost `q(x)ᵀ z`. -/
theorem ParametricQP.obj_eq_dotProduct_of_quadMat_eq_zero {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (hP0 : prob.quadMat = 0) (z : Fin n → ℝ) (x : Fin p → ℝ) :
    prob.obj z x = dotProduct (prob.linCost x) z := by
  simp [ParametricQP.obj, hP0]

/-- Primal-slack feasibility `A z + r = b(x)` and `r ∈ conicProduct prob.cones` at parameter `x`. -/
def ParametricQP.IsFeasible {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) (z : Fin n → ℝ)
    (r : (Σ l : Fin L, Fin (nBlk l)) → ℝ) : Prop :=
  prob.constrMat *ᵥ z + r = prob.rhs x ∧ r ∈ conicProduct prob.cones

@[simp]
theorem ParametricQP.isFeasible_iff {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) (z : Fin n → ℝ)
    (r : (Σ l : Fin L, Fin (nBlk l)) → ℝ) :
    prob.IsFeasible x z r ↔
      prob.constrMat *ᵥ z + r = prob.rhs x ∧ r ∈ conicProduct prob.cones := Iff.rfl

/-- Global primal optimality of `zStar` for `prob` at instance parameter `x`. -/
def ParametricQP.IsOptimal {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) (zStar : Fin n → ℝ) : Prop :=
  (∃ rStar, prob.IsFeasible x zStar rStar) ∧
    ∀ z r, prob.IsFeasible x z r → prob.obj zStar x ≤ prob.obj z x

theorem ParametricQP.isOptimal_iff {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) (zStar : Fin n → ℝ) :
    prob.IsOptimal x zStar ↔
      (∃ rStar, prob.IsFeasible x zStar rStar) ∧
        ∀ z r, prob.IsFeasible x z r → prob.obj zStar x ≤ prob.obj z x := Iff.rfl

/-- The primal feasible set `{z | ∃ r, prob.IsFeasible x z r}` of any `ParametricQP` is convex. -/
theorem ParametricQP.convex_feasiblePrimal {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) :
    Convex ℝ {z : Fin n → ℝ | ∃ r, prob.IsFeasible x z r} := by
  have hCone : Convex ℝ (conicProduct prob.cones) :=
    (isConvexPolyhedron_conicProduct fun l ↦ (prob.selected_cones l).isConvexPolyhedron).convex
  intro z₁ ⟨r₁, heq₁, hr₁⟩ z₂ ⟨r₂, heq₂, hr₂⟩ a b ha hb hab
  refine ⟨a • r₁ + b • r₂, ?_, hCone hr₁ hr₂ ha hb hab⟩
  calc
    prob.constrMat *ᵥ (a • z₁ + b • z₂) + (a • r₁ + b • r₂) =
        a • (prob.constrMat *ᵥ z₁ + r₁) + b • (prob.constrMat *ᵥ z₂ + r₂) := by
      ext idx
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = a • prob.rhs x + b • prob.rhs x := by rw [heq₁, heq₂]
    _ = (a + b) • prob.rhs x := (add_smul a b (prob.rhs x)).symm
    _ = prob.rhs x := by rw [hab, one_smul]

/-- For every parameter `x`, the objective `z ↦ prob.obj z x` of a `ParametricQP` is convex on
`ℝ^n`. -/
theorem ParametricQP.convexOn_obj {n p L : ℕ} {nBlk : Fin L → ℕ}
    (prob : ParametricQP n p L nBlk) (x : Fin p → ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ prob.obj z x) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let zc := a • z₁ + b • z₂
  have h₁ := quad_taylor_eq prob.posSemidef_quadMat (prob.linCost x) z₁ zc
  have h₂ := quad_taylor_eq prob.posSemidef_quadMat (prob.linCost x) z₂ zc
  have hnn₁ : 0 ≤ (a / 2) * dotProduct (z₁ - zc) (prob.quadMat *ᵥ (z₁ - zc)) :=
    mul_nonneg (by positivity) (posSemidef_quad_nonneg prob.posSemidef_quadMat (z₁ - zc))
  have hnn₂ : 0 ≤ (b / 2) * dotProduct (z₂ - zc) (prob.quadMat *ᵥ (z₂ - zc)) :=
    mul_nonneg (by positivity) (posSemidef_quad_nonneg prob.posSemidef_quadMat (z₂ - zc))
  have hcomb : a • (z₁ - zc) + b • (z₂ - zc) = 0 := by
    ext j
    simp only [zc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    calc
      a * (z₁ j - (a * z₁ j + b * z₂ j)) + b * (z₂ j - (a * z₁ j + b * z₂ j)) =
          (1 - (a + b)) * (a * z₁ j + b * z₂ j) := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have hlin : a * dotProduct (prob.quadMat *ᵥ zc + prob.linCost x) (z₁ - zc) +
      b * dotProduct (prob.quadMat *ᵥ zc + prob.linCost x) (z₂ - zc) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add,
      hcomb, dotProduct_zero]
  change prob.obj zc x ≤ a * prob.obj z₁ x + b * prob.obj z₂ x
  have hdiff : a * prob.obj z₁ x + b * prob.obj z₂ x - prob.obj zc x =
      (a / 2) * dotProduct (z₁ - zc) (prob.quadMat *ᵥ (z₁ - zc)) +
        (b / 2) * dotProduct (z₂ - zc) (prob.quadMat *ᵥ (z₂ - zc)) := by
    calc
      a * prob.obj z₁ x + b * prob.obj z₂ x - prob.obj zc x =
          a * prob.obj z₁ x + b * prob.obj z₂ x - (a + b) * prob.obj zc x := by
        rw [hab, one_mul]
      _ = a * (prob.obj z₁ x - prob.obj zc x) + b * (prob.obj z₂ x - prob.obj zc x) := by ring
      _ = (a * dotProduct (prob.quadMat *ᵥ zc + prob.linCost x) (z₁ - zc) +
            b * dotProduct (prob.quadMat *ᵥ zc + prob.linCost x) (z₂ - zc)) +
          (a / 2) * dotProduct (z₁ - zc) (prob.quadMat *ᵥ (z₁ - zc)) +
          (b / 2) * dotProduct (z₂ - zc) (prob.quadMat *ᵥ (z₂ - zc)) := by
        simp only [ParametricQP.obj] at h₁ h₂ ⊢; rw [h₁, h₂]; ring
      _ = (a / 2) * dotProduct (z₁ - zc) (prob.quadMat *ᵥ (z₁ - zc)) +
          (b / 2) * dotProduct (z₂ - zc) (prob.quadMat *ᵥ (z₂ - zc)) := by rw [hlin, zero_add]
  linarith

end ParametricConicQP

/-! ### Section 1.1 & Section 2.0: Verification Problem and Multi-Step Iterations -/

section VerificationProblem

/-- Parametric `L`-Lipschitz regularity (`L > 0`) of `T : ℝ^d → ℝ^p → ℝ^d` in its first argument. -/
def IsParametricLipschitz {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)) (L : ℝ) :
    Prop :=
  0 < L ∧ ∀ x s₁ s₂, ‖T s₁ x - T s₂ x‖ ≤ L * ‖s₁ - s₂‖

@[simp] theorem isParametricLipschitz_iff {d p : ℕ}
    {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)} {L : ℝ} :
    IsParametricLipschitz T L ↔ 0 < L ∧ ∀ x s₁ s₂, ‖T s₁ x - T s₂ x‖ ≤ L * ‖s₁ - s₂‖ := Iff.rfl

/-- `k`-fold iterate `(s ↦ T s x)^[k] s0` of a parametric first-order operator `T`. -/
def iterStep {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (k : ℕ) (s0 : Fin d → ℝ) (x : Fin p → ℝ) : Fin d → ℝ :=
  (fun s ↦ T s x)^[k] s0

@[simp] theorem iterStep_zero {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (s0 : Fin d → ℝ) (x : Fin p → ℝ) : iterStep T 0 s0 x = s0 := rfl

@[simp] theorem iterStep_succ {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (k : ℕ) (s0 : Fin d → ℝ) (x : Fin p → ℝ) :
    iterStep T (k + 1) s0 x = T (iterStep T k s0 x) x :=
  Function.iterate_succ_apply' (fun s ↦ T s x) k s0

/-- `K`-fold Lipschitz stability of `iterStep T K · x` when `T` is `L`-Lipschitz. -/
theorem iterStep_lipschitz {d p : ℕ} {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)} {L : ℝ}
    (hLip : IsParametricLipschitz T L) (K : ℕ) (s₁ s₂ : Fin d → ℝ) (x : Fin p → ℝ) :
    ‖iterStep T K s₁ x - iterStep T K s₂ x‖ ≤ L ^ K * ‖s₁ - s₂‖ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [iterStep_succ, iterStep_succ, pow_succ']
    exact (hLip.2 x _ _).trans
      ((mul_le_mul_of_nonneg_left ih hLip.1.le).trans_eq (mul_assoc _ _ _).symm)

/-- Fixed-point residual `T(s, x) - s` of `T` at iterate `s` and parameter `x`. -/
def fixedPointResidual {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (s : Fin d → ℝ) (x : Fin p → ℝ) : Fin d → ℝ := T s x - s

@[simp] theorem fixedPointResidual_eq_zero_iff {d p : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)) (s : Fin d → ℝ) (x : Fin p → ℝ) :
    fixedPointResidual T s x = 0 ↔ T s x = s := sub_eq_zero

/-- For `1 ≤ K`, `T^K(s0, x) - T^{K-1}(s0, x)` equals `fixedPointResidual T (T^{K-1}(s0, x)) x`. -/
theorem iterStep_sub_pred_eq_fixedPointResidual {d p : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    {K : ℕ} (hK : 1 ≤ K) (s0 : Fin d → ℝ) (x : Fin p → ℝ) :
    (fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0 =
      fixedPointResidual T ((fun s ↦ T s x)^[K - 1] s0) x := by
  conv_lhs => rw [(Nat.sub_add_cancel hK).symm, Function.iterate_succ_apply']
  rfl

/-- Set of `K`-step `ℓ∞` residual norms achieved across `s0 ∈ S` and `x ∈ X`. -/
def residualNormSet {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ)) (K : ℕ) : Set ℝ :=
  {r : ℝ | ∃ s0 ∈ S, ∃ x ∈ X, r = ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖}

@[simp] theorem mem_residualNormSet_iff {d p : ℕ} {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)}
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} {K : ℕ} {r : ℝ} :
    r ∈ residualNormSet T S X K ↔
      ∃ s0 ∈ S, ∃ x ∈ X, r = ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖ := Iff.rfl

/-- Worst-case `K`-step `ℓ∞` fixed-point residual `δ_K` (`eq:vp`) over `s0 ∈ S` and `x ∈ X`. -/
noncomputable def worstCaseResidual {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ)) (K : ℕ) : ℝ :=
  sSup (residualNormSet T S X K)

theorem worstCaseResidual_def {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ)) (K : ℕ) :
    worstCaseResidual T S X K =
      sSup {r : ℝ | ∃ s0 ∈ S, ∃ x ∈ X,
        r = ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖} := rfl

/-- Every `(s0, x) ∈ S × X` has residual norm at most `worstCaseResidual T S X K` when bounded. -/
theorem norm_le_worstCaseResidual {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} {K : ℕ}
    (hbdd : BddAbove (residualNormSet T S X K))
    {s0 : Fin d → ℝ} (hs0 : s0 ∈ S) {x : Fin p → ℝ} (hx : x ∈ X) :
    ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖ ≤ worstCaseResidual T S X K :=
  le_csSup hbdd ⟨s0, hs0, x, hx, rfl⟩

/-- Characterization of `worstCaseResidual T S X K ≤ ε` when `S, X` are nonempty and bounded. -/
theorem worstCaseResidual_le_iff {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} (hS : S.Nonempty) (hX : X.Nonempty)
    {K : ℕ} (hbdd : BddAbove (residualNormSet T S X K)) (ε : ℝ) :
    worstCaseResidual T S X K ≤ ε ↔
      ∀ s0 ∈ S, ∀ x ∈ X, ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖ ≤ ε := by
  rcases hS with ⟨s0, hs0⟩; rcases hX with ⟨x0, hx0⟩
  rw [worstCaseResidual, csSup_le_iff hbdd ⟨_, s0, hs0, x0, hx0, rfl⟩]
  constructor
  · intro h s hs x hx; exact h _ ⟨s, hs, x, hx, rfl⟩
  · rintro h _ ⟨s, hs, x, hx, rfl⟩; exact h s hs x hx

/-- Equivalence between `eq:verify` and `worstCaseResidual T S X K ≤ ε` (`eq:vp`). -/
theorem verify_iff_worstCaseResidual_le {d p : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} (hS : S.Nonempty) (hX : X.Nonempty)
    {K : ℕ} (hbdd : BddAbove (residualNormSet T S X K)) (ε : ℝ) :
    (∀ x ∈ X, ∀ s0 ∈ S, ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖ ≤ ε) ↔
      worstCaseResidual T S X K ≤ ε := by
  rw [worstCaseResidual_le_iff T hS hX hbdd ε]
  exact ⟨fun h s0 hs0 x hx ↦ h x hx s0 hs0, fun h x hx s0 hs0 ↦ h s0 hs0 x hx⟩

private lemma continuous_iter_uncurry {d p : ℕ}
    {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)}
    (hT : Continuous (Function.uncurry T)) (k : ℕ) :
    Continuous (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦ (fun s ↦ T s q.2)^[k] q.1) := by
  induction k with
  | zero => exact continuous_fst
  | succ j ih =>
    have hstep : (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦ (fun s ↦ T s q.2)^[j + 1] q.1) =
        fun q ↦ Function.uncurry T ((fun s ↦ T s q.2)^[j] q.1, q.2) := by
      ext q; simp [Function.iterate_succ_apply']
    rw [hstep]
    exact hT.comp (ih.prodMk continuous_snd)

/-- Compactness of `S` and `X` with joint continuity of `T` ensures `BddAbove` for
`residualNormSet T S X K`. -/
theorem worstCaseResidual_bddAbove_of_isCompact {d p : ℕ}
    {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)} (hT : Continuous (Function.uncurry T))
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} (hS : IsCompact S) (hX : IsCompact X) (K : ℕ) :
    BddAbove (residualNormSet T S X K) := by
  have himg : residualNormSet T S X K =
      (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
        ‖(fun s ↦ T s q.2)^[K] q.1 - (fun s ↦ T s q.2)^[K - 1] q.1‖) '' (S ×ˢ X) := by
    ext r
    simp only [mem_residualNormSet_iff, Set.mem_image, Prod.exists, Set.mem_prod]
    exact ⟨fun ⟨s0, hs0, x, hx, hr⟩ ↦ ⟨s0, x, ⟨hs0, hx⟩, hr.symm⟩,
      fun ⟨s0, x, ⟨hs0, hx⟩, hr⟩ ↦ ⟨s0, hs0, x, hx, hr.symm⟩⟩
  rw [himg]
  exact ((hS.prod hX).image
    (((continuous_iter_uncurry hT K).sub (continuous_iter_uncurry hT (K - 1))).norm)).bddAbove

/-- Weierstrass attainment: when `S, X` are nonempty compact sets and `T` is jointly continuous,
`worstCaseResidual T S X K` is attained at some `s0 ∈ S` and `x ∈ X`. -/
theorem exists_attains_worstCaseResidual_of_isCompact {d p : ℕ}
    {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)} (hT : Continuous (Function.uncurry T))
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)}
    (hS : IsCompact S) (hX : IsCompact X) (hSne : S.Nonempty) (hXne : X.Nonempty) (K : ℕ) :
    ∃ s0 ∈ S, ∃ x ∈ X,
      worstCaseResidual T S X K =
        ‖(fun s ↦ T s x)^[K] s0 - (fun s ↦ T s x)^[K - 1] s0‖ := by
  let g : (Fin d → ℝ) × (Fin p → ℝ) → ℝ := fun q ↦
    ‖(fun s ↦ T s q.2)^[K] q.1 - (fun s ↦ T s q.2)^[K - 1] q.1‖
  have hcont : Continuous g :=
    ((continuous_iter_uncurry hT K).sub (continuous_iter_uncurry hT (K - 1))).norm
  obtain ⟨⟨s0, x⟩, ⟨hs0, hx⟩, hmax⟩ :=
    (hS.prod hX).exists_isMaxOn (hSne.prod hXne) hcont.continuousOn
  have hbdd := worstCaseResidual_bddAbove_of_isCompact hT hS hX K
  refine ⟨s0, hs0, x, hx, le_antisymm ?_ (norm_le_worstCaseResidual T hbdd hs0 hx)⟩
  rw [worstCaseResidual_le_iff T hSne hXne hbdd]
  exact fun s' hs' x' hx' ↦ hmax (a := (s', x')) ⟨hs', hx'⟩

/-- Trajectory constraint system of `(VP)` (`eq:vp`). -/
def IsVpTrajectory {d p K : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) : Prop :=
  s 0 ∈ S ∧ x ∈ X ∧ ∀ k : Fin K, s k.succ = T (s k.castSucc) x

@[simp]
theorem isVpTrajectory_iff {d p K : ℕ} (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    IsVpTrajectory T S X s x ↔
      s 0 ∈ S ∧ x ∈ X ∧ ∀ k : Fin K, s k.succ = T (s k.castSucc) x := Iff.rfl

/-- Every `(VP)` trajectory `s` satisfies `s k = (T · x)^[k] (s 0)`. -/
theorem IsVpTrajectory.eq_iterate {d p K : ℕ} {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)}
    {S : Set (Fin d → ℝ)} {X : Set (Fin p → ℝ)} {s : Fin (K + 1) → (Fin d → ℝ)} {x : Fin p → ℝ}
    (h : IsVpTrajectory T S X s x) (k : Fin (K + 1)) :
    s k = (fun u ↦ T u x)^[k.1] (s 0) := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih => rw [h.2.2 j, ih, Fin.val_succ, Function.iterate_succ_apply']; rfl

/-- For `1 ≤ K`, `worstCaseResidual T S X K` coincides with the trajectory-constrained `(VP)`
supremum (`eq:vp`), where the penultimate iterate lies in `Fin K` via `hK : 1 ≤ K`. -/
theorem worstCaseResidual_eq_vpSup {d p K : ℕ} (hK : 1 ≤ K)
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ)) :
    worstCaseResidual T S X K =
      sSup {r : ℝ | ∃ (s : Fin (K + 1) → Fin d → ℝ) (x : Fin p → ℝ),
        IsVpTrajectory T S X s x ∧
          r = ‖s (Fin.last K) - s (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).castSucc‖} := by
  refine congr_arg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨s0, hs0, x, hx, rfl⟩
    refine ⟨fun k ↦ (fun u ↦ T u x)^[k.1] s0, x, ⟨hs0, hx, fun k ↦ ?_⟩, ?_⟩
    · simp [Fin.val_succ, Function.iterate_succ_apply']
    · simp [Fin.last]
  · rintro ⟨s, x, htr, rfl⟩
    rw [htr.eq_iterate (Fin.last K),
      htr.eq_iterate (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).castSucc]
    exact ⟨s 0, htr.1, x, htr.2.1, rfl⟩

/-- Left-to-right composition of intermediate step mappings `steps = [φ_0, …, φ_{l-1}]` at `x`
(`eq:iterations`). -/
def iterStepList {d p : ℕ} (steps : List ((Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)))
    (s : Fin d → ℝ) (x : Fin p → ℝ) : Fin d → ℝ :=
  steps.foldl (fun v φ ↦ φ v x) s

@[simp] theorem iterStepList_nil {d p : ℕ} (s : Fin d → ℝ) (x : Fin p → ℝ) :
    iterStepList ([] : List ((Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))) s x = s := rfl

@[simp] theorem iterStepList_cons {d p : ℕ} (φ : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (rest : List ((Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))) (s : Fin d → ℝ) (x : Fin p → ℝ) :
    iterStepList (φ :: rest) s x = iterStepList rest (φ s x) x := rfl

@[simp] theorem iterStepList_append {d p : ℕ}
    (steps₁ steps₂ : List ((Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)))
    (s : Fin d → ℝ) (x : Fin p → ℝ) :
    iterStepList (steps₁ ++ steps₂) s x = iterStepList steps₂ (iterStepList steps₁ s x) x := by
  simp [iterStepList, List.foldl_append]

private def stepTrace {d p l : ℕ} (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr : Fin d → ℝ) (x : Fin p → ℝ) : Fin (l + 1) → (Fin d → ℝ) :=
  Fin.induction (motive := fun _ ↦ Fin d → ℝ) sCurr (fun j prev ↦ φ j prev x)

private lemma stepTrace_zero {d p l : ℕ} (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr : Fin d → ℝ) (x : Fin p → ℝ) : stepTrace φ sCurr x 0 = sCurr :=
  Fin.induction_zero (motive := fun _ ↦ Fin d → ℝ) sCurr (fun j prev ↦ φ j prev x)

private lemma stepTrace_succ {d p l : ℕ} (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr : Fin d → ℝ) (x : Fin p → ℝ) (j : Fin l) :
    stepTrace φ sCurr x j.succ = φ j (stepTrace φ sCurr x j.castSucc) x :=
  Fin.induction_succ (motive := fun _ ↦ Fin d → ℝ) sCurr (fun i prev ↦ φ i prev x) j

private lemma stepTrace_unique {d p l : ℕ} (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr : Fin d → ℝ) (x : Fin p → ℝ) (v : Fin (l + 1) → (Fin d → ℝ))
    (hv0 : v 0 = sCurr) (hvstep : ∀ j : Fin l, v j.succ = φ j (v j.castSucc) x) :
    v = stepTrace φ sCurr x := by
  ext j : 1
  induction j using Fin.induction with
  | zero => rw [hv0, stepTrace_zero]
  | succ i ih => rw [hvstep i, stepTrace_succ, ih]

private lemma stepTrace_last_eq_iterStepList {d p l : ℕ}
    (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr : Fin d → ℝ) (x : Fin p → ℝ) :
    stepTrace φ sCurr x (Fin.last l) = iterStepList (List.ofFn φ) sCurr x := by
  induction l generalizing sCurr with
  | zero => simp [List.ofFn_zero, Fin.last, stepTrace_zero]
  | succ m ih =>
    rw [List.ofFn_succ, iterStepList_cons]
    have hlast : stepTrace φ sCurr x (Fin.last (m + 1)) =
        stepTrace (fun i : Fin m ↦ φ i.succ) (φ 0 sCurr x) x (Fin.last m) := by
      let w : Fin (m + 1) → Fin d → ℝ := fun k ↦ stepTrace φ sCurr x k.succ
      have hw : w = stepTrace (fun i : Fin m ↦ φ i.succ) (φ 0 sCurr x) x :=
        stepTrace_unique _ _ _ w (by simp [w, stepTrace_succ, stepTrace_zero])
          (fun i ↦ by simp [w, stepTrace_succ])
      exact congr_fun hw (Fin.last m)
    rw [hlast, ih]

/-- Single-iteration multi-step equivalence (`eq:iterations`): `sNext = iterStepList (List.ofFn φ)
sCurr x` holds iff there is a unique intermediate trace `v` linking `sCurr` to `sNext`. -/
theorem iterStepList_ofFn_iff_existsUnique {d p l : ℕ}
    (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (sCurr sNext : Fin d → ℝ) (x : Fin p → ℝ) :
    sNext = iterStepList (List.ofFn φ) sCurr x ↔
      ∃! v : Fin (l + 1) → (Fin d → ℝ),
        v 0 = sCurr ∧ (∀ j : Fin l, v j.succ = φ j (v j.castSucc) x) ∧ sNext = v (Fin.last l) := by
  refine ⟨fun hs ↦ ⟨stepTrace φ sCurr x, ⟨stepTrace_zero φ sCurr x, stepTrace_succ φ sCurr x,
      by rw [hs, stepTrace_last_eq_iterStepList]⟩,
    fun v ⟨hv0, hvstep, _⟩ ↦ stepTrace_unique φ sCurr x v hv0 hvstep⟩, ?_⟩
  rintro ⟨v, ⟨hv0, hvstep, hs⟩, _⟩
  rw [hs, stepTrace_unique φ sCurr x v hv0 hvstep, stepTrace_last_eq_iterStepList]

/-- Bijective lifting of `K`-iteration trajectories (`eq:iterations`) between `T` and intermediate
step trajectories `v : Fin K → Fin (l + 1) → ℝ^d`. -/
theorem trajectory_iff_existsUnique_intermediate {d p K l : ℕ}
    {T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ)}
    (φ : Fin l → (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (hT : ∀ s x, T s x = iterStepList (List.ofFn φ) s x)
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    (∀ k : Fin K, s k.succ = T (s k.castSucc) x) ↔
      ∃! v : Fin K → Fin (l + 1) → (Fin d → ℝ), ∀ k : Fin K,
        v k 0 = s k.castSucc ∧ (∀ j : Fin l, v k j.succ = φ j (v k j.castSucc) x) ∧
          s k.succ = v k (Fin.last l) := by
  refine ⟨fun hs ↦ ⟨fun k ↦ stepTrace φ (s k.castSucc) x, fun k ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
  · dsimp only
    exact ⟨stepTrace_zero φ (s k.castSucc) x, stepTrace_succ φ (s k.castSucc) x,
      by rw [hs k, hT, stepTrace_last_eq_iterStepList]⟩
  · ext k j : 2
    exact congr_fun (stepTrace_unique φ (s k.castSucc) x (v k) (hv k).1 (hv k).2.1) j
  · rintro ⟨v, hv, _⟩ k
    rw [hT, iterStepList_ofFn_iff_existsUnique]
    exact ⟨v k, hv k, fun w ⟨hw0, hwstep, _⟩ ↦ (stepTrace_unique φ (s k.castSucc) x w hw0
      hwstep).trans (stepTrace_unique φ (s k.castSucc) x (v k) (hv k).1 (hv k).2.1).symm⟩

end VerificationProblem

/-! ### Section 2.1: Objective MILP Encoding and Coordinatewise Big-M Counterexample -/

section ObjectiveMilp

/-- Derived lower bound `t̲ = s̲^K - s̄^{K-1}` on the final residual `t = s^K - s^{K-1}`. -/
def residualLowerBound {d : ℕ} (lbK ubPrev : Fin d → ℝ) : Fin d → ℝ := lbK - ubPrev

/-- Derived upper bound `t̄ = s̄^K - s̲^{K-1}` on the final residual `t = s^K - s^{K-1}`. -/
def residualUpperBound {d : ℕ} (ubK lbPrev : Fin d → ℝ) : Fin d → ℝ := ubK - lbPrev

@[simp] theorem residualLowerBound_apply {d : ℕ} (lbK ubPrev : Fin d → ℝ) (i : Fin d) :
    residualLowerBound lbK ubPrev i = lbK i - ubPrev i := rfl

@[simp] theorem residualUpperBound_apply {d : ℕ} (ubK lbPrev : Fin d → ℝ) (i : Fin d) :
    residualUpperBound ubK lbPrev i = ubK i - lbPrev i := rfl

/-- Soundness of `[lbK - ubPrev, ubK - lbPrev]` when `sK ∈ [lbK, ubK]` and
`sPrev ∈ [lbPrev, ubPrev]`. -/
theorem residual_bounds_sound {d : ℕ} {lbK ubK lbPrev ubPrev sK sPrev : Fin d → ℝ}
    (hsK : ∀ i, lbK i ≤ sK i ∧ sK i ≤ ubK i)
    (hsPrev : ∀ i, lbPrev i ≤ sPrev i ∧ sPrev i ≤ ubPrev i) (i : Fin d) :
    residualLowerBound lbK ubPrev i ≤ (sK - sPrev) i ∧
      (sK - sPrev) i ≤ residualUpperBound ubK lbPrev i :=
  ⟨sub_le_sub (hsK i).1 (hsPrev i).2, sub_le_sub (hsK i).2 (hsPrev i).1⟩

/-- Global scalar Big-`M` constant `max_j max(tHi j, -tLo j)` for the `ℓ∞` objective MILP
reformulation on `Fin d` (`d ≥ 1`). -/
def objMilpBigM {d : ℕ} [NeZero d] (tLo tHi : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max (tHi j) (-tLo j))

theorem objMilpBigM_def {d : ℕ} [NeZero d] (tLo tHi : Fin d → ℝ) :
    objMilpBigM tLo tHi =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max (tHi j) (-tLo j)) := rfl

/-- Repaired MILP feasibility predicate (`apx:obj`) encoding `δ = ‖t‖` using nonnegative split
variables `tPos, tNeg`, binaries `w, γ ∈ {0, 1}^d` with `∑ γ_i = 1`, and `objMilpBigM tLo tHi`. -/
def IsObjMilpFeasible {d : ℕ} [NeZero d]
    (tLo tHi t tPos tNeg w γ : Fin d → ℝ) (δ : ℝ) : Prop :=
  (∀ i, t i = tPos i - tNeg i) ∧ (∀ i, 0 ≤ tPos i ∧ tPos i ≤ tHi i * w i) ∧
    (∀ i, 0 ≤ tNeg i ∧ tNeg i ≤ (-tLo i) * (1 - w i)) ∧ (∀ i, w i = 0 ∨ w i = 1) ∧
    (∀ i, γ i = 0 ∨ γ i = 1) ∧ (∑ i : Fin d, γ i) = 1 ∧
    (∀ i, tPos i + tNeg i ≤ δ ∧ δ ≤ tPos i + tNeg i + objMilpBigM tLo tHi * (1 - γ i))

@[simp] theorem isObjMilpFeasible_iff {d : ℕ} [NeZero d]
    (tLo tHi t tPos tNeg w γ : Fin d → ℝ) (δ : ℝ) :
    IsObjMilpFeasible tLo tHi t tPos tNeg w γ δ ↔
      (∀ i, t i = tPos i - tNeg i) ∧ (∀ i, 0 ≤ tPos i ∧ tPos i ≤ tHi i * w i) ∧
        (∀ i, 0 ≤ tNeg i ∧ tNeg i ≤ (-tLo i) * (1 - w i)) ∧ (∀ i, w i = 0 ∨ w i = 1) ∧
        (∀ i, γ i = 0 ∨ γ i = 1) ∧ (∑ i : Fin d, γ i) = 1 ∧
        (∀ i, tPos i + tNeg i ≤ δ ∧
          δ ≤ tPos i + tNeg i + objMilpBigM tLo tHi * (1 - γ i)) := Iff.rfl

private lemma abs_eq_add_of_binary_split {tLo_i tHi_i t_i tp tn wi : ℝ}
    (ht : t_i = tp - tn) (htp : 0 ≤ tp ∧ tp ≤ tHi_i * wi)
    (htn : 0 ≤ tn ∧ tn ≤ (-tLo_i) * (1 - wi)) (hw : wi = 0 ∨ wi = 1) :
    tp + tn = |t_i| := by
  rcases hw with rfl | rfl
  · have htp0 : tp = 0 := le_antisymm (by simpa using htp.2) htp.1
    rw [ht, htp0, zero_sub, zero_add, abs_neg, abs_of_nonneg htn.1]
  · have htn0 : tn = 0 := le_antisymm (by simpa using htn.2) htn.1
    rw [ht, htn0, sub_zero, add_zero, abs_of_nonneg htp.1]

/-- Any MILP-feasible split `(tPos, tNeg, w)` satisfies `tPos i + tNeg i = |t i|`. -/
theorem IsObjMilpFeasible.abs_eq_add {d : ℕ} [NeZero d]
    {tLo tHi t tPos tNeg w γ : Fin d → ℝ} {δ : ℝ}
    (h : IsObjMilpFeasible tLo tHi t tPos tNeg w γ δ) (i : Fin d) :
    tPos i + tNeg i = |t i| :=
  abs_eq_add_of_binary_split (h.1 i) (h.2.1 i) (h.2.2.1 i) (h.2.2.2.1 i)

/-- Soundness of `IsObjMilpFeasible`: every feasible solution forces `δ = ‖t‖`. -/
theorem IsObjMilpFeasible.eq_norm {d : ℕ} [NeZero d]
    {tLo tHi t tPos tNeg w γ : Fin d → ℝ} {δ : ℝ}
    (h : IsObjMilpFeasible tLo tHi t tPos tNeg w γ δ) : δ = ‖t‖ := by
  have habs : ∀ i, |t i| ≤ δ := fun i ↦ h.abs_eq_add i ▸ (h.2.2.2.2.2.2 i).1
  have hnorm_le : ‖t‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg ((abs_nonneg (t 0)).trans (habs 0))).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using habs i
  have hex_one : ∃ i : Fin d, γ i = 1 := by
    by_contra! hno
    have hsum0 : (∑ i : Fin d, γ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (h.2.2.2.2.1 i).resolve_right (hno i)
    linarith [h.2.2.2.2.2.1]
  rcases hex_one with ⟨iStar, hiStar⟩
  have hδ_le_i : δ ≤ |t iStar| := by
    have hub := (h.2.2.2.2.2.2 iStar).2
    rwa [hiStar, sub_self, mul_zero, add_zero, h.abs_eq_add iStar] at hub
  exact le_antisymm
    (hδ_le_i.trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t iStar)) hnorm_le

private lemma norm_eq_sup'_abs {d : ℕ} [NeZero d] (t : Fin d → ℝ) :
    ‖t‖ = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ |t j|) := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j ↦ ?_
    · exact (abs_nonneg (t 0)).trans
        (Finset.le_sup' (fun k : Fin d ↦ |t k|) (Finset.mem_univ 0))
    · rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun k : Fin d ↦ |t k|) (Finset.mem_univ j)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm t j

private lemma exists_objMilp_witness {d : ℕ} [NeZero d]
    {tLo tHi t : Fin d → ℝ} (ht : ∀ i, tLo i ≤ t i ∧ t i ≤ tHi i) :
    ∃ tPos tNeg w γ : Fin d → ℝ, IsObjMilpFeasible tLo tHi t tPos tNeg w γ ‖t‖ := by
  classical
  obtain ⟨iStar, _, hiStar_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ |t j|)
  have hnorm_eq : ‖t‖ = |t iStar| := (norm_eq_sup'_abs t).trans hiStar_eq
  have hnorm_le_M : ‖t‖ ≤ objMilpBigM tLo tHi := by
    rw [hnorm_eq, objMilpBigM]
    refine le_trans ?_
      (Finset.le_sup' (fun j : Fin d ↦ max (tHi j) (-tLo j)) (Finset.mem_univ iStar))
    rcases le_total 0 (t iStar) with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_max_of_le_left (ht iStar).2
    · rw [abs_of_nonpos h0]; exact le_max_of_le_right (neg_le_neg (ht iStar).1)
  let tPos : Fin d → ℝ := fun i ↦ max (t i) 0
  let tNeg : Fin d → ℝ := fun i ↦ max (-t i) 0
  let w : Fin d → ℝ := fun i ↦ if 0 ≤ t i then 1 else 0
  let γ : Fin d → ℝ := fun i ↦ if i = iStar then 1 else 0
  refine ⟨tPos, tNeg, w, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases le_total 0 (t i) with h0 | h0
    · simp [tPos, tNeg, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [tPos, tNeg, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  · intro i; simp only [tPos, w]; split_ifs with h0
    · exact ⟨le_max_right _ _, by rw [max_eq_left h0, mul_one]; exact (ht i).2⟩
    · push Not at h0; exact ⟨le_max_right _ _, by rw [max_eq_right h0.le, mul_zero]⟩
  · intro i; simp only [tNeg, w]; split_ifs with h0
    · exact ⟨le_max_right _ _, by rw [max_eq_right (neg_nonpos.mpr h0), sub_self, mul_zero]⟩
    · push Not at h0
      exact ⟨le_max_right _ _, by
        rw [max_eq_left (neg_nonneg.mpr h0.le), sub_zero, mul_one]; exact neg_le_neg (ht i).1⟩
  · intro i; simp only [w]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · intro i; simp only [γ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · simp [γ]
  · intro i
    have hsum_abs : tPos i + tNeg i = |t i| := by
      rcases le_total 0 (t i) with h0 | h0
      · simp [tPos, tNeg, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), abs_of_nonneg h0]
      · simp [tPos, tNeg, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), abs_of_nonpos h0]
    rw [hsum_abs]
    refine ⟨by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i, ?_⟩
    simp only [γ]; split_ifs with hi
    · subst hi; rw [sub_self, mul_zero, add_zero, hnorm_eq]
    · rw [sub_zero, mul_one]; linarith [abs_nonneg (t i)]

/-- Soundness and completeness of `IsObjMilpFeasible` in terms of `(∀ i, |t i| ≤ δ) ∧ (∃ i, δ ≤
|t i|)` when `t ∈ [tLo, tHi]`. -/
theorem isObjMilpFeasible_iff_bounds_and_max {d : ℕ} [NeZero d]
    {tLo tHi t : Fin d → ℝ} (ht : ∀ i, tLo i ≤ t i ∧ t i ≤ tHi i) (δ : ℝ) :
    (∃ tPos tNeg w γ, IsObjMilpFeasible tLo tHi t tPos tNeg w γ δ) ↔
      (∀ i, |t i| ≤ δ) ∧ (∃ i, δ ≤ |t i|) := by
  constructor
  · rintro ⟨tPos, tNeg, w, γ, hfeas⟩
    have hδ := hfeas.eq_norm; subst hδ
    obtain ⟨iStar, _, hiStar⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ |t j|)
    exact ⟨fun i ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i,
      iStar, by rw [norm_eq_sup'_abs, hiStar]⟩
  · rintro ⟨hle, ⟨iStar, hge⟩⟩
    have hδ_eq : δ = ‖t‖ := le_antisymm
      (hge.trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t iStar))
      ((pi_norm_le_iff_of_nonneg ((abs_nonneg (t 0)).trans (hle 0))).mpr fun i ↦ by
        simpa only [Real.norm_eq_abs] using hle i)
    subst hδ_eq; exact exists_objMilp_witness ht

/-- Exact uniqueness theorem for the `ℓ∞` objective MILP reformulation: for `d ≥ 1` and
`t ∈ [tLo, tHi]`, `IsObjMilpFeasible` is satisfiable at `δ` if and only if `δ = ‖t‖`. -/
theorem isObjMilpFeasible_iff_eq_norm {d : ℕ} [NeZero d]
    {tLo tHi t : Fin d → ℝ} (ht : ∀ i, tLo i ≤ t i ∧ t i ≤ tHi i) (δ : ℝ) :
    (∃ tPos tNeg w γ, IsObjMilpFeasible tLo tHi t tPos tNeg w γ δ) ↔ δ = ‖t‖ :=
  ⟨fun ⟨_, _, _, _, h⟩ ↦ h.eq_norm, fun h ↦ h ▸ exists_objMilp_witness ht⟩

/-- Literal coordinatewise Big-`M` objective constraint system as written in Section 2.1
(lines 321–327), using `max (tHi i) (-tLo i) * (1 - γ i)` at coordinate `i`. -/
def IsObjMilpLocalFeasible {d : ℕ}
    (tLo tHi t tPos tNeg w γ : Fin d → ℝ) (δ : ℝ) : Prop :=
  (∀ i, t i = tPos i - tNeg i) ∧
    (∀ i, 0 ≤ tPos i ∧ tPos i ≤ tHi i * w i) ∧
    (∀ i, 0 ≤ tNeg i ∧ tNeg i ≤ (-tLo i) * (1 - w i)) ∧
    (∀ i, w i = 0 ∨ w i = 1) ∧
    (∀ i, γ i = 0 ∨ γ i = 1) ∧
    (∑ i : Fin d, γ i) = 1 ∧
    (∀ i, tPos i + tNeg i ≤ δ ∧
      δ ≤ tPos i + tNeg i + max (tHi i) (-tLo i) * (1 - γ i))

/-- Counterexample to the coordinatewise Big-`M` objective inequality on `d = 2`:
for `tLo = (-10, -1)`, `tHi = (10, 1)`, and `t = (10, 0)`, all iterate and residual box bounds
hold, yet `IsObjMilpLocalFeasible` is infeasible (`10 ≤ δ ≤ 1`). -/
theorem erratum_obj_milp_local_bigM_infeasible :
    let lbK : Fin 2 → ℝ := fun i ↦ if i = 0 then -10 else -1
    let ubK : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 1
    let lbPrev : Fin 2 → ℝ := 0
    let ubPrev : Fin 2 → ℝ := 0
    let sK : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 0
    let sPrev : Fin 2 → ℝ := 0
    let tLo := residualLowerBound lbK ubPrev
    let tHi := residualUpperBound ubK lbPrev
    let t := sK - sPrev
    (∀ i, lbK i ≤ sK i ∧ sK i ≤ ubK i) ∧
      (∀ i, lbPrev i ≤ sPrev i ∧ sPrev i ≤ ubPrev i) ∧
      (∀ i, tLo i ≤ t i ∧ t i ≤ tHi i) ∧
      ¬ ∃ tPos tNeg w γ δ, IsObjMilpLocalFeasible tLo tHi t tPos tNeg w γ δ := by
  intro lbK ubK lbPrev ubPrev sK sPrev tLo tHi t
  have hsK : ∀ i, lbK i ≤ sK i ∧ sK i ≤ ubK i := fun i ↦ by fin_cases i <;> simp [lbK, ubK, sK]
  have hsPrev : ∀ i, lbPrev i ≤ sPrev i ∧ sPrev i ≤ ubPrev i := fun i ↦ by
    simp [lbPrev, ubPrev, sPrev]
  refine ⟨hsK, hsPrev, residual_bounds_sound hsK hsPrev, ?_⟩
  rintro ⟨tPos, tNeg, w, γ, δ, ht_eq, htp, htn, hw, hγ, _, hδ⟩
  have habs0 : tPos 0 + tNeg 0 = 10 := by
    simpa [t, sK, sPrev] using abs_eq_add_of_binary_split (ht_eq 0) (htp 0) (htn 0) (hw 0)
  have habs1 : tPos 1 + tNeg 1 = 0 := by
    simpa [t, sK, sPrev] using abs_eq_add_of_binary_split (ht_eq 1) (htp 1) (htn 1) (hw 1)
  have hmax1 : max (tHi 1) (-tLo 1) = 1 := by
    simp [tHi, tLo, residualUpperBound, residualLowerBound, ubK, lbK, lbPrev, ubPrev]
  have h1_sub_le : 1 - γ 1 ≤ 1 := by rcases hγ 1 with h0 | h1 <;> linarith
  have hub1 := (hδ 1).2
  rw [habs1, hmax1] at hub1
  linarith [(hδ 0).1]

end ObjectiveMilp

/-! ### Section 2.2: Explicit and Implicit Affine Steps -/

section AffineSteps

/-- General affine step relation (`eq:affinestep`) `M *ᵥ w = B *ᵥ Sum.elim v x`. -/
def IsAffineStep {ι_w ι_v ι_x : Type*} [Fintype ι_w] [Fintype ι_v] [Fintype ι_x]
    (M : Matrix ι_w ι_w ℝ) (B : Matrix ι_w (ι_v ⊕ ι_x) ℝ)
    (v : ι_v → ℝ) (x : ι_x → ℝ) (w : ι_w → ℝ) : Prop :=
  M *ᵥ w = B *ᵥ Sum.elim v x

@[simp]
theorem isAffineStep_iff {ι_w ι_v ι_x : Type*} [Fintype ι_w] [Fintype ι_v] [Fintype ι_x]
    (M : Matrix ι_w ι_w ℝ) (B : Matrix ι_w (ι_v ⊕ ι_x) ℝ)
    (v : ι_v → ℝ) (x : ι_x → ℝ) (w : ι_w → ℝ) :
    IsAffineStep M B v x w ↔ M *ᵥ w = B *ᵥ Sum.elim v x := Iff.rfl

/-- When `IsUnit M.det`, `IsAffineStep M B v x w` is equivalent to
`w = (M⁻¹ * B) *ᵥ Sum.elim v x`. -/
theorem isAffineStep_iff_eq_inv_mul {ι_w ι_v ι_x : Type*}
    [Fintype ι_w] [DecidableEq ι_w] [Fintype ι_v] [Fintype ι_x]
    {M : Matrix ι_w ι_w ℝ} (hM : IsUnit M.det) (B : Matrix ι_w (ι_v ⊕ ι_x) ℝ)
    (v : ι_v → ℝ) (x : ι_x → ℝ) (w : ι_w → ℝ) :
    IsAffineStep M B v x w ↔ w = (M⁻¹ * B) *ᵥ Sum.elim v x := by
  rw [IsAffineStep]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul _ hM, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_mulVec]
  · rw [hw, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- Explicit gradient descent step `v - η • (P *ᵥ v + x)` (`eq:gd_step`). -/
def gdStep {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (v x : Fin d → ℝ) : Fin d → ℝ :=
  v - η • (P *ᵥ v + x)

@[simp] theorem gdStep_apply {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (v x : Fin d → ℝ) (i : Fin d) : gdStep P η v x i = v i - η * ((P *ᵥ v) i + x i) := rfl

/-- Gradient descent step `eq:gd_step` matches `IsAffineStep` with `M = 1` and
`B = [I - η P | -η I]`. -/
theorem eq_gdStep_iff_isAffineStep {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (v x w : Fin d → ℝ) :
    w = v - η • (P *ᵥ v + x) ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols (1 - η • P) (-η • (1 : Matrix (Fin d) (Fin d) ℝ))) v x w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hrhs : (1 - η • P) *ᵥ v + (-η • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x =
      v - η • (P *ᵥ v + x) := by
    ext i; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrhs]

/-- Substitution identity for Nesterov-style momentum updates (`vTilde = gCurr + β • (gCurr -
gPrev)`). -/
theorem affineStep_momentum_eq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ)
    (gCurr gPrev x : Fin d → ℝ) :
    let vTilde := gCurr + β • (gCurr - gPrev)
    vTilde - η • (P *ᵥ vTilde + x) =
      (1 + β) • ((1 - η • P) *ᵥ gCurr) - β • ((1 - η • P) *ᵥ gPrev) - η • x := by
  intro vTilde; ext i
  simp only [vTilde, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The substituted momentum step matches `IsAffineStep` with `M = 1` and
`B = [(1 + β)(I - η P) | -β(I - η P) | -η I]`. -/
theorem eq_momentumStep_iff_isAffineStep {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ)
    (gCurr gPrev x w : Fin d → ℝ) :
    w = (1 + β) • ((1 - η • P) *ᵥ gCurr) - β • ((1 - η • P) *ᵥ gPrev) - η • x ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols (Matrix.fromCols ((1 + β) • (1 - η • P)) (-β • (1 - η • P)))
          (-η • (1 : Matrix (Fin d) (Fin d) ℝ))) (Sum.elim gCurr gPrev) x w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hrhs : ((1 + β) • (1 - η • P)) *ᵥ gCurr + (-β • (1 - η • P)) *ᵥ gPrev +
      (-η • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x =
      (1 + β) • ((1 - η • P) *ᵥ gCurr) - β • ((1 - η • P) *ᵥ gPrev) - η • x := by
    ext i; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hrhs]

/-- Proximal objective `(lam / 2) ‖y‖₂² + (1 / 2) ‖y - v‖₂²` defining the shrinkage operator. -/
noncomputable def shrinkageProxObj {d : ℕ} (lam : ℝ) (v y : Fin d → ℝ) : ℝ :=
  (lam / 2) * (∑ i : Fin d, (y i) ^ 2) + (1 / 2) * (∑ i : Fin d, (y i - v i) ^ 2)

theorem shrinkageProxObj_def {d : ℕ} (lam : ℝ) (v y : Fin d → ℝ) :
    shrinkageProxObj lam v y =
      (lam / 2) * (∑ i : Fin d, (y i) ^ 2) + (1 / 2) * (∑ i : Fin d, (y i - v i) ^ 2) := rfl

/-- For `lam > 0`, `z = (1 + lam)⁻¹ • v` is the unique global minimizer of `shrinkageProxObj`. -/
theorem shrinkage_minimizer_iff {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (v z : Fin d → ℝ) :
    (∀ y : Fin d → ℝ, shrinkageProxObj lam v z ≤ shrinkageProxObj lam v y) ↔
      z = (1 + lam)⁻¹ • v := by
  let w : Fin d → ℝ := (1 + lam)⁻¹ • v
  have h1lam : 0 < 1 + lam := by linarith
  have hexpand : ∀ y : Fin d → ℝ, shrinkageProxObj lam v y - shrinkageProxObj lam v w =
      ((1 + lam) / 2) * ∑ i : Fin d, (y i - w i) ^ 2 := by
    intro y
    simp only [shrinkageProxObj, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : (1 + lam) * w i = v i := mul_inv_cancel_left₀ h1lam.ne' (v i)
    calc
      lam / 2 * y i ^ 2 + 1 / 2 * (y i - v i) ^ 2 - (lam / 2 * w i ^ 2 + 1 / 2 * (w i - v i) ^ 2) =
          ((1 + lam) * w i - v i) * (y i - w i) + (1 + lam) / 2 * (y i - w i) ^ 2 := by ring
      _ = (1 + lam) / 2 * (y i - w i) ^ 2 := by rw [hwi, sub_self, zero_mul, zero_add]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : shrinkageProxObj lam v z - shrinkageProxObj lam v w ≤ 0 := sub_nonpos.mpr (hmin w)
    rw [hexpand z] at hle
    have hnn : 0 ≤ ∑ i : Fin d, (z i - w i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact eq_of_sum_sq_sub_eq_zero (by nlinarith)
  · rintro rfl y; have hdiff := hexpand y
    have hnn : 0 ≤ ((1 + lam) / 2) * ∑ i : Fin d, (y i - w i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith

/-- The shrinkage step `w = (1 + lam)⁻¹ • v` matches `IsAffineStep` with
`B = [(1 + lam)⁻¹ I | 0]`. -/
theorem eq_shrinkage_iff_isAffineStep {d p : ℕ} (lam : ℝ) (v w : Fin d → ℝ) (x : Fin p → ℝ) :
    w = (1 + lam)⁻¹ • v ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols ((1 + lam)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
          (0 : Matrix (Fin d) (Fin p) ℝ)) v x w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Horizontal Kronecker stack `1ᵀ ⊗ I_d` of `H` identity blocks for average restarts. -/
def onesKroneckerId (H d : ℕ) : Matrix (Fin d) (Fin H × Fin d) ℝ :=
  Matrix.of fun i q ↦ if i = q.2 then 1 else 0

@[simp] theorem onesKroneckerId_apply (H d : ℕ) (i : Fin d) (q : Fin H × Fin d) :
    onesKroneckerId H d i q = if i = q.2 then 1 else 0 := rfl

/-- Multiplying `onesKroneckerId H d` by `(j, i) ↦ g j i` sums the `H` iterates `∑ j, g j`. -/
theorem onesKroneckerId_mulVec {H d : ℕ} (g : Fin H → Fin d → ℝ) :
    onesKroneckerId H d *ᵥ (fun q : Fin H × Fin d ↦ g q.1 q.2) = ∑ j : Fin H, g j := by
  ext i; simp [onesKroneckerId, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Fixed-schedule average restart `w = (1 / H) • ∑ j, g j` matches `IsAffineStep`. -/
theorem eq_avgRestart_iff_isAffineStep {H d p : ℕ}
    (g : Fin H → Fin d → ℝ) (x : Fin p → ℝ) (w : Fin d → ℝ) :
    w = (1 / (H : ℝ)) • ∑ j : Fin H, g j ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols ((1 / (H : ℝ)) • onesKroneckerId H d) (0 : Matrix (Fin d) (Fin p) ℝ))
        (fun q : Fin H × Fin d ↦ g q.1 q.2) x w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, onesKroneckerId_mulVec]

/-- For `0 < H`, averaging `H` iterates inside a convex set `C` preserves membership in `C`. -/
theorem avgRestart_mem_of_convex {H d : ℕ} (hH : 0 < H) {C : Set (Fin d → ℝ)}
    (hC : Convex ℝ C) {g : Fin H → Fin d → ℝ} (hg : ∀ j : Fin H, g j ∈ C) :
    (1 / (H : ℝ)) • (∑ j : Fin H, g j) ∈ C := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hmem := hC.sum_mem (t := Finset.univ) (w := fun _ : Fin H ↦ (1 / (H : ℝ))) (z := g)
    (fun _ _ ↦ by positivity) (by simp [mul_inv_cancel₀ hHpos.ne']) (fun j _ ↦ hg j)
  simpa [Finset.smul_sum] using hmem

/-- Substitution of the gradient step into the Halpern anchor step. -/
theorem halpernStep_eq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) (g s0 x : Fin d → ℝ) :
    β • (g - η • (P *ᵥ g + x)) + (1 - β) • s0 =
      β • ((1 - η • P) *ᵥ g - η • x) + (1 - β) • s0 := by
  ext i; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The Halpern anchor step matches `IsAffineStep` with `B = [β(I - η P) | (1 - β) I | -β η I]`. -/
theorem eq_halpernStep_iff_isAffineStep {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ)
    (g s0 x w : Fin d → ℝ) :
    w = β • ((1 - η • P) *ᵥ g - η • x) + (1 - β) • s0 ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols (Matrix.fromCols (β • (1 - η • P)) ((1 - β) • 1))
          (-(β * η) • (1 : Matrix (Fin d) (Fin d) ℝ))) (Sum.elim g s0) x w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hrhs : (β • (1 - η • P)) *ᵥ g + ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s0 +
      (-(β * η) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x =
      β • ((1 - η • P) *ᵥ g - η • x) + (1 - β) • s0 := by
    ext i; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hrhs]

/-- Quadratic proximal objective `(1 / 2) zᵀ P z + xᵀ z + (1 / (2 lam)) ‖z - v‖₂²`. -/
noncomputable def qpProxObj {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (v x z : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (P *ᵥ z) + dotProduct x z +
    (1 / (2 * lam)) * ∑ i : Fin d, (z i - v i) ^ 2

theorem qpProxObj_def {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (v x z : Fin d → ℝ) :
    qpProxObj P lam v x z = (1 / 2 : ℝ) * dotProduct z (P *ᵥ z) + dotProduct x z +
      (1 / (2 * lam)) * ∑ i : Fin d, (z i - v i) ^ 2 := rfl

/-- Left-hand KKT block matrix `[[P + lam⁻¹ I, Aᵀ], [A, 0]]` (`eq:prox_constrained_qp`). -/
noncomputable def constrainedQpProxLhs {d m : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) Aᵀ A 0

/-- Right-hand KKT block matrix `[[lam⁻¹ I, -I, 0], [0, 0, I]]` (`eq:prox_constrained_qp`). -/
noncomputable def constrainedQpProxRhs (d m : ℕ) (lam : ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ (Fin d ⊕ Fin m)) ℝ :=
  Matrix.fromBlocks (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Matrix.fromCols (-1 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin m) ℝ))
    (0 : Matrix (Fin m) (Fin d) ℝ)
    (Matrix.fromCols (0 : Matrix (Fin m) (Fin d) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Block-wise characterization of `IsAffineStep` for `(constrainedQpProxLhs,
constrainedQpProxRhs)`. -/
theorem isAffineStep_constrainedQpProx_iff {d m : ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin m) (Fin d) ℝ) (lam : ℝ)
    (v x w : Fin d → ℝ) (b ν : Fin m → ℝ) :
    IsAffineStep (constrainedQpProxLhs P A lam) (constrainedQpProxRhs d m lam)
        v (Sum.elim x b) (Sum.elim w ν) ↔
      (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w + Aᵀ *ᵥ ν = lam⁻¹ • v - x ∧ A *ᵥ w = b := by
  rw [IsAffineStep, constrainedQpProxLhs, constrainedQpProxRhs, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, Matrix.smul_mulVec, add_zero, zero_add, ← sub_eq_add_neg]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i),
      funext fun j ↦ congr_fun h (Sum.inr j)⟩, fun ⟨h1, h2⟩ ↦ funext fun k ↦ ?_⟩
  cases k with
  | inl i => exact congr_fun h1 i
  | inr j => exact congr_fun h2 j

private lemma qpProxObj_sub_eq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    {lam : ℝ} (hlam : lam ≠ 0) (v x z w : Fin d → ℝ) :
    qpProxObj P lam v x z - qpProxObj P lam v x w =
      dotProduct ((P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w - (lam⁻¹ • v - x)) (z - w) +
        (1 / 2 : ℝ) * dotProduct (z - w) (P *ᵥ (z - w)) +
        (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 := by
  have hquad := quad_taylor_eq hP x z w
  have hprox : (1 / (2 * lam)) * (∑ i : Fin d, (z i - v i) ^ 2) -
      (1 / (2 * lam)) * (∑ i : Fin d, (w i - v i) ^ 2) =
      dotProduct (lam⁻¹ • (w - v)) (z - w) +
        (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 := by
    have hsq : ∀ i : Fin d, (z i - v i) ^ 2 - (w i - v i) ^ 2 =
        2 * (w i - v i) * (z i - w i) + (z i - w i) ^ 2 := fun _ ↦ by ring
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ ↦ hsq i),
      Finset.sum_add_distrib, mul_add, dotProduct, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hlam]
  have hgrad : P *ᵥ w + x + lam⁻¹ • (w - v) =
      (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w - (lam⁻¹ • v - x) := by
    ext i; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [qpProxObj, qpProxObj, ← hgrad]
  simp only [add_dotProduct] at hquad ⊢
  linarith

/-- KKT sufficiency and primal uniqueness for the equality-constrained quadratic proximal operator
(`eq:prox_constrained_qp`). -/
theorem constrainedQpProx_of_kkt {d m : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (A : Matrix (Fin m) (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (v x w : Fin d → ℝ) (b ν : Fin m → ℝ)
    (hkkt : IsAffineStep (constrainedQpProxLhs P A lam) (constrainedQpProxRhs d m lam)
      v (Sum.elim x b) (Sum.elim w ν)) :
    A *ᵥ w = b ∧
      (∀ z : Fin d → ℝ, A *ᵥ z = b → qpProxObj P lam v x w ≤ qpProxObj P lam v x z) ∧
      (∀ z : Fin d → ℝ, A *ᵥ z = b → qpProxObj P lam v x z ≤ qpProxObj P lam v x w → z = w) := by
  obtain ⟨hstat, hfeas⟩ := (isAffineStep_constrainedQpProx_iff P A lam v x w b ν).mp hkkt
  have hres : (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w - (lam⁻¹ • v - x) =
      -(Aᵀ *ᵥ ν) := by
    ext i; have hi := congr_fun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  have hdiff : ∀ z : Fin d → ℝ, A *ᵥ z = b →
      qpProxObj P lam v x z - qpProxObj P lam v x w =
        (1 / 2 : ℝ) * dotProduct (z - w) (P *ᵥ (z - w)) +
          (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 := by
    intro z hz
    rw [qpProxObj_sub_eq hP hlam.ne' v x z w, hres, neg_dotProduct, dotProduct_transpose_mulVec,
      Matrix.mulVec_sub, hz, hfeas, sub_self, dotProduct_zero, neg_zero, zero_add]
  refine ⟨hfeas, fun z hz ↦ ?_, fun z hz hle ↦ ?_⟩
  · have hq := hdiff z hz
    have h1 := posSemidef_quad_nonneg hP (z - w)
    have h2 : 0 ≤ (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  · have hq := hdiff z hz
    have h1 := posSemidef_quad_nonneg hP (z - w)
    have h2 : 0 ≤ ∑ i : Fin d, (z i - w i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hcoef : 0 < 1 / (2 * lam) := by positivity
    exact eq_of_sum_sq_sub_eq_zero (by nlinarith)

/-- Positive definiteness of `P + lam⁻¹ • 1` when `P.PosSemidef` and `0 < lam`. -/
theorem posDef_add_inv_smul_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hP.isHermitian.add ?_, fun z hz ↦ ?_⟩
  · ext i j; simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hsq_pos : 0 < dotProduct z z := by
      rw [dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hPz := posSemidef_quad_nonneg hP z
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    nlinarith

/-- Nonsingularity (`IsUnit det`) of `P + lam⁻¹ • 1` when `P.PosSemidef` and `0 < lam`. -/
theorem isUnit_det_add_inv_smul_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_inv_smul_one hP hlam).isUnit

/-- Repaired unconstrained quadratic proximal characterization: when `P.PosSemidef` and `0 < lam`,
`(P + lam⁻¹ • 1) *ᵥ w = lam⁻¹ • v - x` holds iff `w` globally minimizes `qpProxObj P lam v x`. -/
theorem unconstrainedQpProx_iff_minimizer {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (v x w : Fin d → ℝ) :
    (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w = lam⁻¹ • v - x ↔
      ∀ z : Fin d → ℝ, qpProxObj P lam v x w ≤ qpProxObj P lam v x z := by
  let g : Fin d → ℝ := (P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w - (lam⁻¹ • v - x)
  constructor
  · intro heq z
    have hg0 : g = 0 := sub_eq_zero.mpr heq
    have hdiff := qpProxObj_sub_eq hP hlam.ne' v x z w
    change qpProxObj P lam v x z - qpProxObj P lam v x w =
      dotProduct g (z - w) + (1 / 2 : ℝ) * dotProduct (z - w) (P *ᵥ (z - w)) +
        (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 at hdiff
    rw [hg0, zero_dotProduct, zero_add] at hdiff
    have h1 := posSemidef_quad_nonneg hP (z - w)
    have h2 : 0 ≤ (1 / (2 * lam)) * ∑ i : Fin d, (z i - w i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  · intro hmin
    have hgg_le : dotProduct g g ≤ 0 := by
      by_contra! hgg_pos
      let C : ℝ := dotProduct g (P *ᵥ g) + lam⁻¹ * dotProduct g g + 1
      have hPg := posSemidef_quad_nonneg hP g
      have hlam_gg : 0 ≤ lam⁻¹ * dotProduct g g := mul_nonneg (inv_nonneg.mpr hlam.le) hgg_pos.le
      have hC_pos : 0 < C := by dsimp [C]; linarith
      let t : ℝ := dotProduct g g / C
      have ht_pos : 0 < t := div_pos hgg_pos hC_pos
      have hstep := sub_nonneg.mpr (hmin (w - t • g))
      rw [qpProxObj_sub_eq hP hlam.ne' v x (w - t • g) w] at hstep
      change 0 ≤ dotProduct g (w - t • g - w) +
        (1 / 2 : ℝ) * dotProduct (w - t • g - w) (P *ᵥ (w - t • g - w)) +
        (1 / (2 * lam)) * ∑ i : Fin d, ((w - t • g) i - w i) ^ 2 at hstep
      have hsub : w - t • g - w = (-t) • g := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsq_sum : (∑ i : Fin d, ((w - t • g) i - w i) ^ 2) = t ^ 2 * dotProduct g g := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, hsq_sum, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        at hstep
      simp only [smul_eq_mul] at hstep
      have hsimp : -t * dotProduct g g + 1 / 2 * (-t * (-t * dotProduct g (P *ᵥ g))) +
          1 / (2 * lam) * (t ^ 2 * dotProduct g g) =
          t * (-dotProduct g g + (t / 2) * (C - 1)) := by
        dsimp [C]; field_simp [hlam.ne']; ring
      rw [hsimp] at hstep
      have hfrac : (t / 2) * (C - 1) < (1 / 2 : ℝ) * dotProduct g g := by
        dsimp [t]
        rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < C * 2)]
        nlinarith
      have hneg_inner : -dotProduct g g + (t / 2) * (C - 1) < 0 := by linarith
      linarith [mul_neg_of_pos_of_neg ht_pos hneg_inner]
    have hsum0 : (∑ i : Fin d, (g i - 0) ^ 2) = 0 := by
      have hge : 0 ≤ ∑ i : Fin d, (g i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)
      have heq_gg : dotProduct g g = ∑ i : Fin d, (g i) ^ 2 := by simp [dotProduct, sq]
      simpa using (show (∑ i : Fin d, (g i) ^ 2) = 0 by linarith)
    exact sub_eq_zero.mp (eq_of_sum_sq_sub_eq_zero hsum0)

/-- Counterexample to the unscaled right-hand side `(P + lam⁻¹ I) w = v - x` in Section 2.2
(line 426): on `d = 1` with `P = 0`, `x = 0`, `v = 1`, and `lam = 2`, the solution `w = 2` fails
to minimize `qpProxObj P lam v x` (whose unique minimizer is `z = 1`). -/
theorem erratum_unconstrained_prox_missing_inv_lam :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x : Fin 1 → ℝ := 0
    let v : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := 2
    let wPaper : Fin 1 → ℝ := fun _ ↦ 2
    P.PosSemidef ∧ 0 < lam ∧
      (P + lam⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ wPaper = v - x ∧
      ¬ (∀ z : Fin 1 → ℝ, qpProxObj P lam v x wPaper ≤ qpProxObj P lam v x z) := by
  intro P x v lam wPaper
  refine ⟨Matrix.PosSemidef.zero, by norm_num, ?_, ?_⟩
  · ext i; fin_cases i
    simp only [P, x, v, lam, wPaper, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    norm_num
  · intro hmin
    have h1 := hmin (fun _ ↦ 1)
    simp only [qpProxObj, P, x, v, lam, wPaper, Matrix.zero_mulVec, dotProduct_zero,
      zero_dotProduct, mul_zero, add_zero, zero_add, Fin.sum_univ_one] at h1
    norm_num at h1

/-- Right Moore–Penrose pseudoinverse `A† = Aᵀ (A Aᵀ)⁻¹` for a full-row-rank matrix `A`. -/
noncomputable def rightPseudoInv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin m) ℝ := Aᵀ * (A * Aᵀ)⁻¹

theorem rightPseudoInv_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    rightPseudoInv A = Aᵀ * (A * Aᵀ)⁻¹ := rfl

/-- Explicit orthogonal projection `(I - A† A) v + A† b` onto `{z | A z = b}`. -/
noncomputable def affineSubspaceProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) (b : Fin m → ℝ) : Fin d → ℝ :=
  (1 - rightPseudoInv A * A) *ᵥ v + rightPseudoInv A *ᵥ b

theorem affineSubspaceProj_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) (b : Fin m → ℝ) :
    affineSubspaceProj A v b = (1 - rightPseudoInv A * A) *ᵥ v + rightPseudoInv A *ᵥ b := rfl

/-- Row linear independence of `A` holds if and only if `IsUnit (A * Aᵀ).det`. -/
theorem linearIndependent_rows_iff_isUnit_det_mul_transpose {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    LinearIndependent ℝ A.row ↔ IsUnit (A * Aᵀ).det := by
  rw [← Matrix.vecMul_injective_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj u₁ u₂ heq
    have hsub : (A * Aᵀ) *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have hdot : dotProduct (Aᵀ *ᵥ (u₁ - u₂)) (Aᵀ *ᵥ (u₁ - u₂)) = 0 := by
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hsub, dotProduct_zero]
    have hsum0 : (∑ j : Fin d, ((Aᵀ *ᵥ u₁) j - (Aᵀ *ᵥ u₂) j) ^ 2) = 0 := by
      simpa [dotProduct, sq, Matrix.mulVec_sub] using hdot
    apply hinj
    simpa only [Matrix.mulVec_transpose] using eq_of_sum_sq_sub_eq_zero hsum0
  · intro hinj u₁ u₂ (heq : u₁ ᵥ* A = u₂ ᵥ* A)
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      Matrix.mulVec_transpose, heq]

/-- Right-inverse identity `A * A† = 1` when `IsUnit (A * Aᵀ).det`. -/
theorem mul_rightPseudoInv {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : IsUnit (A * Aᵀ).det) : A * rightPseudoInv A = 1 := by
  rw [rightPseudoInv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA]

/-- Feasibility `A *ᵥ affineSubspaceProj A v b = b` when `IsUnit (A * Aᵀ).det`. -/
theorem affineSubspaceProj_feasible {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : IsUnit (A * Aᵀ).det) (v : Fin d → ℝ) (b : Fin m → ℝ) :
    A *ᵥ affineSubspaceProj A v b = b := by
  rw [affineSubspaceProj, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_rightPseudoInv hA, Matrix.one_mul,
    sub_self, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]

/-- Exact characterization of the orthogonal projection onto `{z | A *ᵥ z = b}`: when
`IsUnit (A * Aᵀ).det`, `z₀` satisfies `A *ᵥ z₀ = b` and minimizes `∑ i, (z i - v i) ^ 2` over
`{z | A *ᵥ z = b}` if and only if `z₀ = affineSubspaceProj A v b`. -/
theorem affineSubspaceProj_minimizer_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : IsUnit (A * Aᵀ).det) (v : Fin d → ℝ) (b : Fin m → ℝ) (z₀ : Fin d → ℝ) :
    (A *ᵥ z₀ = b ∧
      ∀ z : Fin d → ℝ, A *ᵥ z = b →
        ∑ i : Fin d, (z₀ i - v i) ^ 2 ≤ ∑ i : Fin d, (z i - v i) ^ 2) ↔
      z₀ = affineSubspaceProj A v b := by
  let w := affineSubspaceProj A v b
  have hw_feas : A *ᵥ w = b := affineSubspaceProj_feasible hA v b
  have hpyth : ∀ z : Fin d → ℝ, A *ᵥ z = b →
      (∑ i : Fin d, (z i - v i) ^ 2) =
        (∑ i : Fin d, (z i - w i) ^ 2) + ∑ i : Fin d, (w i - v i) ^ 2 := by
    intro z hz
    let μ : Fin m → ℝ := (A * Aᵀ)⁻¹ *ᵥ (b - A *ᵥ v)
    have hw_sub : w - v = Aᵀ *ᵥ μ := by
      simp only [w, affineSubspaceProj, rightPseudoInv, μ]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have horth : dotProduct (z - w) (w - v) = 0 := by
      rw [hw_sub, dotProduct_comm, dotProduct_transpose_mulVec, Matrix.mulVec_sub, hz, hw_feas,
        sub_self, dotProduct_zero]
    have hsplit : ∀ i : Fin d, (z i - v i) ^ 2 =
        (z i - w i) ^ 2 + 2 * ((z i - w i) * (w i - v i)) + (w i - v i) ^ 2 := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hcross0 : (∑ i : Fin d, (z i - w i) * (w i - v i)) = 0 := horth
    rw [hcross0, mul_zero, add_zero]
  refine ⟨fun ⟨hz₀, hmin⟩ ↦ ?_, ?_⟩
  · have hle := hmin w hw_feas; rw [hpyth z₀ hz₀] at hle
    have hnn : 0 ≤ ∑ i : Fin d, (z₀ i - w i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact eq_of_sum_sq_sub_eq_zero (by linarith)
  · rintro rfl; refine ⟨hw_feas, fun z hz ↦ ?_⟩
    rw [hpyth z hz]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (z i - w i)]

/-- Explicit affine-step representation (`M = 1`, `B = [I - A† A | A†]`) of `affineSubspaceProj`. -/
theorem eq_affineSubspaceProj_iff_isAffineStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v w : Fin d → ℝ) (b : Fin m → ℝ) :
    w = (1 - rightPseudoInv A * A) *ᵥ v + rightPseudoInv A *ᵥ b ↔
      IsAffineStep (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.fromCols (1 - rightPseudoInv A * A) (rightPseudoInv A)) v b w := by
  rw [IsAffineStep, Matrix.one_mulVec, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

end AffineSteps

/-! ### Non-Vacuity Witness (`d = 2`) -/

section NonVacuityWitness

/-- Concrete `d = 2` non-vacuity witness simultaneously instantiating `ParametricQP`,
`IsObjMilpFeasible`, gradient-step `IsAffineStep` and Lipschitz regularity, and the equality-
constrained quadratic proximal KKT minimizer. -/
theorem formulation_fin2_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 2 else 4) else 0
    let Aeq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let lbK : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else -1
    let ubK : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 2
    let lbPrev : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let ubPrev : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1
    let sK : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -1 / 2
    let sPrev : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 / 2 else 1 / 2
    let t := sK - sPrev
    let tLo := residualLowerBound lbK ubPrev
    let tHi := residualUpperBound ubK lbPrev
    let wProx : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 2 else 1 / 2
    let νProx : Fin 1 → ℝ := fun _ ↦ -5 / 2
    let vProx : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let bProx : Fin 1 → ℝ := fun _ ↦ 2
    Nonempty (ParametricQP 2 2 2 (fun _ ↦ 1)) ∧
      P.PosSemidef ∧
      IsParametricLipschitz (gdStep P (1 / 4)) (1 / 2) ∧
      IsAffineStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.fromCols (1 - (1 / 4 : ℝ) • P) (-(1 / 4 : ℝ) • 1))
        vProx (0 : Fin 2 → ℝ) (gdStep P (1 / 4) vProx 0) ∧
      (∃ tPos tNeg wBin γ, IsObjMilpFeasible tLo tHi t tPos tNeg wBin γ (5 / 2)) ∧
      IsAffineStep (constrainedQpProxLhs P Aeq 1) (constrainedQpProxRhs 2 1 1)
        vProx (Sum.elim (0 : Fin 2 → ℝ) bProx) (Sum.elim wProx νProx) ∧
      (Aeq *ᵥ wProx = bProx ∧
        ∀ z : Fin 2 → ℝ, Aeq *ᵥ z = bProx →
          qpProxObj P 1 vProx 0 wProx ≤ qpProxObj P 1 vProx 0 z) := by
  intro P Aeq lbK ubK lbPrev ubPrev sK sPrev t tLo tHi wProx νProx vProx bProx
  have hP : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P], fun z ↦ ?_⟩
    have hz : star z ⬝ᵥ P *ᵥ z = 2 * (z 0) ^ 2 + 4 * (z 1) ^ 2 := by
      simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hz]; positivity
  have hqp : Nonempty (ParametricQP 2 2 2 (fun _ ↦ 1)) :=
    ⟨{ quadMat := P, linCost := LinearMap.id.toAffineMap, constrMat := Matrix.of fun _ _ ↦ 1,
       rhs := AffineMap.const ℝ (Fin 2 → ℝ) 0,
       cones := fun l ↦ if l = 0 then zeroCone 1 else boxCone (-1) 1,
       paramSet := boxCone (-1) 1, posSemidef_quadMat := hP,
       isConvexPolyhedron_paramSet := isConvexPolyhedron_boxCone (-1) 1,
       selected_cones := fun l ↦ by
         fin_cases l
         · exact Or.inl rfl
         · exact Or.inr (Or.inr ⟨-1, 1, rfl⟩) }⟩
  have hLip : IsParametricLipschitz (gdStep P (1 / 4)) (1 / 2) := by
    refine ⟨by norm_num, fun x u₁ u₂ ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _))).mpr fun i ↦ ?_
    fin_cases i
    · change ‖(gdStep P (1 / 4) u₁ x - gdStep P (1 / 4) u₂ x) 0‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖
      have h0 : (gdStep P (1 / 4) u₁ x - gdStep P (1 / 4) u₂ x) 0 =
          (1 / 2 : ℝ) * (u₁ - u₂) 0 := by
        simp [gdStep_apply, P, Matrix.mulVec, dotProduct]; ring
      rw [h0, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u₁ - u₂) 0) (by norm_num)
    · change ‖(gdStep P (1 / 4) u₁ x - gdStep P (1 / 4) u₂ x) 1‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖
      have h1 : (gdStep P (1 / 4) u₁ x - gdStep P (1 / 4) u₂ x) 1 = 0 := by
        simp [gdStep_apply, P, Matrix.mulVec, dotProduct]; ring
      rw [h1, norm_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)
  have hGdAff := (eq_gdStep_iff_isAffineStep P (1 / 4) vProx 0 (gdStep P (1 / 4) vProx 0)).mp rfl
  have hsK : ∀ i, lbK i ≤ sK i ∧ sK i ≤ ubK i := fun i ↦ by
    fin_cases i <;> simp [lbK, ubK, sK] <;> norm_num
  have hsPrev : ∀ i, lbPrev i ≤ sPrev i ∧ sPrev i ≤ ubPrev i := fun i ↦ by
    fin_cases i <;> simp [lbPrev, ubPrev, sPrev] <;> norm_num
  have ht_box := residual_bounds_sound hsK hsPrev
  have ht_norm : ‖t‖ = (5 / 2 : ℝ) := by
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        fin_cases i <;> simp [t, sK, sPrev] <;> norm_num) ?_
    have h0 := norm_le_pi_norm t 0
    have ht0 : ‖t 0‖ = (5 / 2 : ℝ) := by
      simp only [t, sK, sPrev, Pi.sub_apply, Real.norm_eq_abs]; norm_num
    linarith
  have hMilp := (isObjMilpFeasible_iff_eq_norm ht_box (5 / 2)).mpr ht_norm.symm
  have hKkt : IsAffineStep (constrainedQpProxLhs P Aeq 1) (constrainedQpProxRhs 2 1 1)
      vProx (Sum.elim (0 : Fin 2 → ℝ) bProx) (Sum.elim wProx νProx) := by
    rw [isAffineStep_constrainedQpProx_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [P, Aeq, wProx, νProx, vProx, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    · ext j; fin_cases j
      simp [Aeq, wProx, bProx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  have hOpt := constrainedQpProx_of_kkt hP Aeq (by norm_num : (0 : ℝ) < 1)
    vProx 0 wProx bProx νProx hKkt
  exact ⟨hqp, hP, hLip, hGdAff, hMilp, hKkt, hOpt.1, hOpt.2.1⟩

end NonVacuityWitness

end

end Papers.arxiv_2412_11330
