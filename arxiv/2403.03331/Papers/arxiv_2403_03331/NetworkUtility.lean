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
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Papers.arxiv_2403_03331.Primitives

/-!
# Network Utility Maximization and Douglas–Rachford Performance Verification

Formalization of Section 5.2 ("Network utility maximization",
Algorithm 2 `\label{alg:dr}`, Figure 6 `\label{fig:num}`, and Table 3 `\label{tab:num_results}`) of
*Verification of First-Order Methods for Parametric Quadratic Optimization*
(Ranjan & Stellato, `arXiv:2403.03331`):

1. **NUM & parametric LP model**: binary routing matrices `IsRoutingMatrix`, flow feasibility
   `IsNumFlowFeasible`, linear utility `numUtility` and `IsNumOptimal`, stacked matrix `numMatA` and
   parametric vector `numVecB`, and exact equivalences with `Optimization.IsQPFeasible`,
   `Optimization.IsQPPrimalOpt`, `IsPQPFeasible`, and `IsPQPOptimal`.
2. **Conic complementarity for general LPs**: primal cone `numCone`, dual cone `numDualCone` with
   exact dual-cone identity, skew-symmetric matrix `numSkewMat` and vector `numVecQ`, strict
   coercivity and unconditional invertibility of `numSkewMat A + 1`, and `IsLpComplementarity`
   bridged to `Optimization.IsQPKKT 0 c A b` and strong LP duality.
3. **Douglas–Rachford splitting**: cone projection `numConeProj` (`IsSetProxMin` and primitive
   `Optimization.vecMax`), resolvent `drResolventOp`, operator `drStepOp` and primitive-step
   relation `IsDrStepRel`, `IsFOMTrajectory`/`operatorChain` bridges, firm nonexpansiveness,
   residual monotonicity in `K`, and fixed-point ↔ complementarity ↔ KKT optimality.
4. **Warm-starting strategies**: Mattingley–Boyd edge counts `numEdgeFlowCount`, active-edge guarded
   flow rate `numHeuristicAlpha` and iterate `numHeuristicInit`, primal flow feasibility,
   `1`-Lipschitz parameter sensitivity and $\ell_2$-ball warm-start bounds, and a `Fin 2 × Fin 2`
   witness exhibiting $K = 1$ heuristic advantage and $K = 2$ cold-start crossover.

## Main declarations

In `namespace Papers.arxiv_2403_03331`:
- `IsRoutingMatrix`, `IsNumFlowFeasible`, `numFlowFeasibleSet`, `numUtility`, `IsNumOptimal`,
  `numMatA`, `numVecB`, `numCapacityBall`, `isQPFeasible_numMatA_iff`, `isPQPFeasible_numMatA_iff`,
  `isQPPrimalOpt_numMatA_iff`, `isPQPOptimal_numMatA_iff`, `section52_dimension_mismatch_witness`.
- `numCone`, `numDualCone`, `setOf_forall_mem_numCone_dotProduct_nonneg_eq`, `numSkewMat`,
  `numVecQ`, `transpose_numSkewMat`, `dotProduct_numSkewMat_mulVec_self`,
  `dotProduct_numSkewMat_add_one_mulVec_self`, `numSkewMat_add_one_mulVec_eq_zero_iff`,
  `ker_mulVecLin_numSkewMat_add_one`, `isUnit_det_numSkewMat_add_one`, `IsLpComplementarity`,
  `isLpComplementarity_sumElim_iff_isQPKKT`, `isQPPrimalOpt_of_isLpComplementarity`,
  `strong_duality_of_isLpComplementarity`, `isQPPrimalOpt_zero_iff_exists_isLpComplementarity`.
- `numConeProj`, `numConeProj_eq_vecMax`, `eq_numConeProj_iff_mem_and_sub_mem_dual`,
  `isSetProxMin_numCone_iff_eq_numConeProj`, `norm_numConeProj_sub_sq_add_le`, `drResolventOp`,
  `norm_drResolventOp_sub_sq_add_eq`, `drStepOp`, `IsDrStepRel`, `isDrStepRel_iff_eq_drStepOp`,
  `forall_isDrStepRel_iff_isFOMTrajectory`, `operatorChain_replicate_drStepOp`,
  `norm_drStepOp_sub_sq_add_residual_sub_sq_le`, `norm_drStepOp_sub_le`,
  `vpResidualSq_drStepOp_succ_le`, `isFixedPt_drStepOp_iff_isLpComplementarity`,
  `isFixedPt_drStepOp_iff_isQPKKT`, `isFixedPt_drStepOp_lift_iff_isLpComplementarity`,
  `isNumOptimal_of_isFixedPt_drStepOp`.
- `numEdgeFlowCount`, `numHeuristicAlpha`, `numHeuristicInit`,
  `isNumFlowFeasible_numHeuristicAlpha`, `norm_drStepOp_param_sub_le`,
  `norm_drStepOp_numVecB_sub_le`, `vpResidualSq_drStepOp_eq_zero_of_isFixedPt`,
  `isVerifiedWithin_drStepOp_numCapacityBall_of_isFixedPt`, `num_predicates_witnesses_fin2`,
  `num_warm_cold_heuristic_comparison_fin2`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{prob:generalLP}` (lines 1343–1359): `IsRoutingMatrix`, `IsNumFlowFeasible`, `numUtility`,
  `IsNumOptimal`, `numMatA`, `numVecB`, `isQPFeasible_numMatA_iff`, `isQPPrimalOpt_numMatA_iff`.
- Conic complementarity (lines 1359–1382): `numCone`, `numDualCone`,
  `setOf_forall_mem_numCone_dotProduct_nonneg_eq`, `numSkewMat`, `numVecQ`,
  `isUnit_det_numSkewMat_add_one`, `IsLpComplementarity`, `isLpComplementarity_sumElim_iff_isQPKKT`.
- `\label{alg:dr}` (lines 1383–1400): `numConeProj`, `isSetProxMin_numCone_iff_eq_numConeProj`,
  `numConeProj_eq_vecMax`, `drResolventOp`, `drStepOp`, `IsDrStepRel`,
  `isDrStepRel_iff_eq_drStepOp`, `norm_drStepOp_sub_sq_add_residual_sub_sq_le`,
  `vpResidualSq_drStepOp_succ_le`, `isFixedPt_drStepOp_iff_isLpComplementarity`.
- Warm-starting, `\label{tab:num_results}` (lines 1405–1435, 2762–2788):
  `numEdgeFlowCount`, `numHeuristicAlpha`, `numHeuristicInit`,
  `isNumFlowFeasible_numHeuristicAlpha`, `isVerifiedWithin_drStepOp_numCapacityBall_of_isFixedPt`,
  `num_warm_cold_heuristic_comparison_fin2`.

## Formalization notes

Two clerical dimension typos in Section 5.2 of `perf_verify_qp.tex`
are repaired by canonical index types and witnessed in `section52_dimension_mismatch_witness`:
1. **Constraint transpose dimension (line 1358)**: writes
   $A^\top = [R^\top \; -I \; I] \in \mathbb{R}^{m \times n}$ ($m = p + 2n$), whereas
   $[R^\top \; -I \; I]$ has dimension $n \times m$ and $A$ has dimension $m \times n$
   (`(5, 20) ≠ (20, 5)` at $p = 10, n = 5$).
2. **Capacity ball ambient dimension (line 1414)**: writes
   $\Theta = \{\theta \in \mathbb{R}^n \mid \|\theta - 10\mathbf{1}\|_2 \le 0.4\}$, whereas edge
   capacities $\theta$ have dimension $p$ (`10 ≠ 5` at $p = 10, n = 5$; repaired by
   `numCapacityBall` on `p → ℝ`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_03331

open Optimization PaperLib

/-! ### 1. Network Utility Maximization and Parametric LP Reformulation -/

section NumModel

section RoutingDefs
variable {p n : Type*}

/-- Binary routing matrix predicate $R \in \{0, 1\}^{p \times n}$. -/
def IsRoutingMatrix (R : Matrix p n ℝ) : Prop := ∀ i j, R i j = 0 ∨ R i j = 1
lemma isRoutingMatrix_def (R : Matrix p n ℝ) :
    IsRoutingMatrix R = ∀ i j, R i j = 0 ∨ R i j = 1 := rfl
@[simp, grind =] lemma isRoutingMatrix_iff {R : Matrix p n ℝ} :
    IsRoutingMatrix R ↔ ∀ i j, R i j = 0 ∨ R i j = 1 := Iff.rfl

/-- Equivalence between `IsRoutingMatrix` and `UnitCommitment.IsBinaryMatrix`. -/
theorem isRoutingMatrix_iff_isBinaryMatrix (R : Matrix p n ℝ) :
    IsRoutingMatrix R ↔ UnitCommitment.IsBinaryMatrix R := by
  rw [isRoutingMatrix_iff, UnitCommitment.isBinaryMatrix_iff]

/-- Entries of a binary routing matrix are nonnegative. -/
theorem IsRoutingMatrix.entry_nonneg {R : Matrix p n ℝ} (hR : IsRoutingMatrix R) (i : p) (j : n) :
    0 ≤ R i j := by
  rcases hR i j with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- Entries of a binary routing matrix are bounded above by `1`. -/
theorem IsRoutingMatrix.entry_le_one {R : Matrix p n ℝ} (hR : IsRoutingMatrix R) (i : p) (j : n) :
    R i j ≤ 1 := by
  rcases hR i j with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

/-- Edge-capacity $\ell_2$-ball $\{\theta \in \mathbb{R}^p \mid \|\theta - \bar\theta\|_2 \le r\}$.
-/
def numCapacityBall [Fintype p] (θ_bar : p → ℝ) (r : ℝ) : Set (p → ℝ) :=
  {θ : p → ℝ | ‖WithLp.toLp 2 (θ - θ_bar)‖ ≤ r}
lemma numCapacityBall_def [Fintype p] (θ_bar : p → ℝ) (r : ℝ) :
    numCapacityBall θ_bar r = {θ : p → ℝ | ‖WithLp.toLp 2 (θ - θ_bar)‖ ≤ r} := rfl
@[simp, grind =] lemma mem_numCapacityBall_iff [Fintype p] {θ_bar θ : p → ℝ} {r : ℝ} :
    θ ∈ numCapacityBall θ_bar r ↔ ‖WithLp.toLp 2 (θ - θ_bar)‖ ≤ r := Iff.rfl

/-- Parametric LP right-hand side vector $b(\theta) = (\theta, 0, s) \in \mathbb{R}^{p + 2n}$. -/
def numVecB (s : n → ℝ) (θ : p → ℝ) : p ⊕ (n ⊕ n) → ℝ := Sum.elim θ (Sum.elim 0 s)
lemma numVecB_def (s : n → ℝ) (θ : p → ℝ) : numVecB s θ = Sum.elim θ (Sum.elim 0 s) := rfl
@[simp, grind =] lemma numVecB_inl (s : n → ℝ) (θ : p → ℝ) (i : p) :
    numVecB s θ (Sum.inl i) = θ i := rfl
@[simp, grind =] lemma numVecB_inr_inl (s : n → ℝ) (θ : p → ℝ) (j : n) :
    numVecB s θ (Sum.inr (Sum.inl j)) = 0 := rfl
@[simp, grind =] lemma numVecB_inr_inr (s : n → ℝ) (θ : p → ℝ) (j : n) :
    numVecB s θ (Sum.inr (Sum.inr j)) = s j := rfl
end RoutingDefs

section StackedMatrix
variable {p n : Type*} [DecidableEq n]

/-- Stacked LP matrix $A \in \mathbb{R}^{(p + 2n) \times n}$ with block rows $R$, $-I$, and $I$. -/
def numMatA (R : Matrix p n ℝ) : Matrix (p ⊕ (n ⊕ n)) n ℝ :=
  Matrix.fromRows R (Matrix.fromRows (-1 : Matrix n n ℝ) (1 : Matrix n n ℝ))
lemma numMatA_def (R : Matrix p n ℝ) : numMatA R =
    Matrix.fromRows R (Matrix.fromRows (-1 : Matrix n n ℝ) (1 : Matrix n n ℝ)) := rfl
@[simp, grind =] lemma numMatA_inl (R : Matrix p n ℝ) (i : p) (j : n) :
    numMatA R (Sum.inl i) j = R i j := rfl
@[simp, grind =] lemma numMatA_inr_inl (R : Matrix p n ℝ) (j₁ j₂ : n) :
    numMatA R (Sum.inr (Sum.inl j₁)) j₂ = (-1 : Matrix n n ℝ) j₁ j₂ := rfl
@[simp, grind =] lemma numMatA_inr_inr (R : Matrix p n ℝ) (j₁ j₂ : n) :
    numMatA R (Sum.inr (Sum.inr j₁)) j₂ = (1 : Matrix n n ℝ) j₁ j₂ := rfl

/-- Column-block transpose identity $(A)^\top = [R^\top \; -I \; I]$ in `Matrix n (p ⊕ (n ⊕ n)) ℝ`.
-/
theorem transpose_numMatA (R : Matrix p n ℝ) :
    (numMatA R)ᵀ = Matrix.fromCols Rᵀ (Matrix.fromCols (-1 : Matrix n n ℝ) (1 : Matrix n n ℝ)) := by
  ext j (i | (j₁ | j₁)) <;> simp [Matrix.one_apply, eq_comm]
end StackedMatrix

section FlowAndLPBridge
variable {p n : Type*} [Fintype n]

/-- Nonnegative flows induce nonnegative edge traffic under a binary routing matrix. -/
theorem IsRoutingMatrix.mulVec_nonneg {R : Matrix p n ℝ} (hR : IsRoutingMatrix R) {x : n → ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : p) : 0 ≤ (R *ᵥ x) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR.entry_nonneg i j) (hx j)

/-- Flow feasibility predicate: edge traffic $R x \le \theta$ and box bounds $0 \le x \le s$. -/
def IsNumFlowFeasible (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) : Prop :=
  (∀ i, (R *ᵥ x) i ≤ θ i) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ s j
lemma isNumFlowFeasible_def (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    IsNumFlowFeasible R s θ x = ((∀ i, (R *ᵥ x) i ≤ θ i) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ s j) := rfl
@[simp, grind =] lemma isNumFlowFeasible_iff {R : Matrix p n ℝ} {s : n → ℝ} {θ : p → ℝ}
    {x : n → ℝ} : IsNumFlowFeasible R s θ x ↔
      (∀ i, (R *ᵥ x) i ≤ θ i) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ s j := Iff.rfl

/-- Feasible flow polyhedron `{x : n → ℝ | IsNumFlowFeasible R s θ x}`. -/
def numFlowFeasibleSet (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) : Set (n → ℝ) :=
  {x | IsNumFlowFeasible R s θ x}
lemma numFlowFeasibleSet_def (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) :
    numFlowFeasibleSet R s θ = {x | IsNumFlowFeasible R s θ x} := rfl
@[simp, grind =] lemma mem_numFlowFeasibleSet_iff {R : Matrix p n ℝ} {s : n → ℝ} {θ : p → ℝ}
    {x : n → ℝ} : x ∈ numFlowFeasibleSet R s θ ↔ IsNumFlowFeasible R s θ x := Iff.rfl

/-- Any feasible flow for a binary routing matrix witnesses nonnegativity of edge capacities. -/
theorem IsNumFlowFeasible.theta_nonneg {R : Matrix p n ℝ} (hR : IsRoutingMatrix R) {s : n → ℝ}
    {θ : p → ℝ} {x : n → ℝ} (hx : IsNumFlowFeasible R s θ x) (i : p) : 0 ≤ θ i :=
  (hR.mulVec_nonneg (fun j ↦ (hx.2 j).1) i).trans (hx.1 i)

/-- Linear network utility objective $w^\top x$. -/
def numUtility (w x : n → ℝ) : ℝ := w ⬝ᵥ x
lemma numUtility_def (w x : n → ℝ) : numUtility w x = w ⬝ᵥ x := rfl
@[simp, grind =] lemma numUtility_zero_right (w : n → ℝ) : numUtility w 0 = 0 := by
  simp [numUtility_def]
@[simp, grind =] lemma numUtility_zero_left (x : n → ℝ) : numUtility 0 x = 0 := by
  simp [numUtility_def]

/-- Exact sign bridge `numUtility w x = -Optimization.qpObj 0 (-w) x`. -/
theorem numUtility_eq_neg_qpObj_zero (w x : n → ℝ) :
    numUtility w x = -Optimization.qpObj 0 (-w) x := by
  rw [numUtility_def, Optimization.qpObj_zero_hessian, neg_dotProduct, neg_neg]

/-- Global optimality predicate for maximizing `numUtility w` over `IsNumFlowFeasible R s θ`. -/
def IsNumOptimal (R : Matrix p n ℝ) (w s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) : Prop :=
  IsNumFlowFeasible R s θ x ∧ ∀ y, IsNumFlowFeasible R s θ y → numUtility w y ≤ numUtility w x
lemma isNumOptimal_def (R : Matrix p n ℝ) (w s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    IsNumOptimal R w s θ x = (IsNumFlowFeasible R s θ x ∧
      ∀ y, IsNumFlowFeasible R s θ y → numUtility w y ≤ numUtility w x) := rfl
@[simp, grind =] lemma isNumOptimal_iff {R : Matrix p n ℝ} {w s : n → ℝ} {θ : p → ℝ}
    {x : n → ℝ} : IsNumOptimal R w s θ x ↔ IsNumFlowFeasible R s θ x ∧
      ∀ y, IsNumFlowFeasible R s θ y → numUtility w y ≤ numUtility w x := Iff.rfl

/-- Characterization of `IsNumOptimal` via `IsMaxOn` on `numFlowFeasibleSet`. -/
theorem isNumOptimal_iff_isMaxOn (R : Matrix p n ℝ) (w s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    IsNumOptimal R w s θ x ↔
      x ∈ numFlowFeasibleSet R s θ ∧ IsMaxOn (numUtility w) (numFlowFeasibleSet R s θ) x :=
  ⟨fun h ↦ ⟨h.1, fun _ hy ↦ h.2 _ hy⟩, fun h ↦ ⟨h.1, fun _ hy ↦ h.2 hy⟩⟩

section WithDecidableEq
variable [DecidableEq n]

/-- Block evaluation of `numMatA R *ᵥ x` as `Sum.elim (R *ᵥ x) (Sum.elim (-x) x)`. -/
theorem numMatA_mulVec (R : Matrix p n ℝ) (x : n → ℝ) :
    numMatA R *ᵥ x = Sum.elim (R *ᵥ x) (Sum.elim (-x) x) := by
  rw [numMatA_def, fromRows_mulVec, fromRows_mulVec, neg_mulVec, one_mulVec]

/-- Exact equivalence between stacked LP feasibility and `IsNumFlowFeasible R s θ x`. -/
theorem isQPFeasible_numMatA_iff (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    Optimization.IsQPFeasible (numMatA R) (numVecB s θ) x ↔ IsNumFlowFeasible R s θ x := by
  rw [Optimization.isQPFeasible_iff, isNumFlowFeasible_iff, numMatA_mulVec, numVecB_def]
  refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ ⟨?_, h (Sum.inr (Sum.inr j))⟩⟩, ?_⟩
  · simpa using h (Sum.inr (Sum.inl j))
  · rintro ⟨hcap, hbox⟩ (i | (j | j))
    · exact hcap i
    · simpa using (hbox j).1
    · exact (hbox j).2

/-- Extended-box feasibility bridge `IsPQPFeasible` for the stacked NUM linear program. -/
theorem isPQPFeasible_numMatA_iff (R : Matrix p n ℝ) (s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    IsPQPFeasible (numMatA R) (fun _ ↦ ⊥) (fun idx ↦ (numVecB s θ idx : EReal)) x ↔
      IsNumFlowFeasible R s θ x := by
  rw [isPQPFeasible_bot_coe_iff, isQPFeasible_numMatA_iff]

/-- Exact equivalence between LP primal optimality and `IsNumOptimal R w s θ x`. -/
theorem isQPPrimalOpt_numMatA_iff (R : Matrix p n ℝ) (w s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    Optimization.IsQPPrimalOpt 0 (-w) (numMatA R) (numVecB s θ) x ↔ IsNumOptimal R w s θ x := by
  rw [Optimization.isQPPrimalOpt_iff, isNumOptimal_iff, isQPFeasible_numMatA_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [isQPFeasible_numMatA_iff, Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian,
    neg_dotProduct, neg_dotProduct, neg_le_neg_iff, ← numUtility_def, ← numUtility_def]

/-- Extended-box optimality bridge `IsPQPOptimal` for network utility maximization. -/
theorem isPQPOptimal_numMatA_iff (R : Matrix p n ℝ) (w s : n → ℝ) (θ : p → ℝ) (x : n → ℝ) :
    IsPQPOptimal 0 (-w) (numMatA R) (fun _ ↦ ⊥) (fun idx ↦ (numVecB s θ idx : EReal)) x ↔
      IsNumOptimal R w s θ x := by
  rw [isPQPOptimal_bot_coe_iff, isQPPrimalOpt_numMatA_iff]
end WithDecidableEq
end FlowAndLPBridge

/-- Explicit witness for $p = 10$ edges and $n = 5$ flows confirming $m = 20$, $n + m = 25$,
$(n, m) = (5, 20) \ne (20, 5)$ for $A^\top$ vs $A$, and $p = 10 \ne 5 = n$ for $\Theta$. -/
theorem section52_dimension_mismatch_witness :
    Fintype.card (Fin 10 ⊕ (Fin 5 ⊕ Fin 5)) = 20 ∧
      Fintype.card (Fin 5 ⊕ (Fin 10 ⊕ (Fin 5 ⊕ Fin 5))) = 25 ∧
      (Fintype.card (Fin 5), Fintype.card (Fin 10 ⊕ (Fin 5 ⊕ Fin 5))) ≠
        (Fintype.card (Fin 10 ⊕ (Fin 5 ⊕ Fin 5)), Fintype.card (Fin 5)) ∧
      Fintype.card (Fin 10) ≠ Fintype.card (Fin 5) := by decide
end NumModel

/-! ### 2. Conic Complementarity Formulation for General Parametric LPs -/

section ConicComplementarity

section ConesAndSkewDefs
variable {n m : Type*}

/-- Primal LP cone $\mathcal{C} = \mathbb{R}^n \times \mathbb{R}^m_+$ on `n ⊕ m → ℝ`. -/
def numCone (n m : Type*) : Set (n ⊕ m → ℝ) := {z | ∀ i : m, 0 ≤ z (Sum.inr i)}
lemma numCone_def (n m : Type*) : numCone n m = {z | ∀ i : m, 0 ≤ z (Sum.inr i)} := rfl
@[simp, grind =] lemma mem_numCone_iff {z : n ⊕ m → ℝ} :
    z ∈ numCone n m ↔ ∀ i : m, 0 ≤ z (Sum.inr i) := Iff.rfl
@[grind =] lemma sumElim_mem_numCone_iff {x : n → ℝ} {y : m → ℝ} :
    Sum.elim x y ∈ numCone n m ↔ ∀ i : m, 0 ≤ y i := Iff.rfl

/-- Convexity of the primal cone `numCone n m`. -/
theorem convex_numCone (n m : Type*) : Convex ℝ (numCone n m) := fun _ hz₁ _ hz₂ _ _ ha hb _ i ↦
  add_nonneg (mul_nonneg ha (hz₁ i)) (mul_nonneg hb (hz₂ i))

/-- Dual LP cone $\mathcal{C}^* = \{0\}^n \times \mathbb{R}^m_+$ on `n ⊕ m → ℝ`. -/
def numDualCone (n m : Type*) : Set (n ⊕ m → ℝ) :=
  {w | (∀ j : n, w (Sum.inl j) = 0) ∧ ∀ i : m, 0 ≤ w (Sum.inr i)}
lemma numDualCone_def (n m : Type*) : numDualCone n m =
    {w | (∀ j : n, w (Sum.inl j) = 0) ∧ ∀ i : m, 0 ≤ w (Sum.inr i)} := rfl
@[simp, grind =] lemma mem_numDualCone_iff {w : n ⊕ m → ℝ} :
    w ∈ numDualCone n m ↔ (∀ j : n, w (Sum.inl j) = 0) ∧ ∀ i : m, 0 ≤ w (Sum.inr i) := Iff.rfl
@[grind =] lemma sumElim_mem_numDualCone_iff {u : n → ℝ} {v : m → ℝ} :
    Sum.elim u v ∈ numDualCone n m ↔ u = 0 ∧ ∀ i : m, 0 ≤ v i := by
  rw [mem_numDualCone_iff, funext_iff]; rfl

/-- Convexity of the dual cone `numDualCone n m`. -/
theorem convex_numDualCone (n m : Type*) : Convex ℝ (numDualCone n m) := by
  rintro w₁ ⟨hw₁_l, hw₁_r⟩ w₂ ⟨hw₂_l, hw₂_r⟩ a b ha hb _
  exact ⟨fun j ↦ by simp [hw₁_l j, hw₂_l j],
    fun i ↦ add_nonneg (mul_nonneg ha (hw₁_r i)) (mul_nonneg hb (hw₂_r i))⟩

/-- Skew-symmetric primal-dual LP block matrix `[[0, Aᵀ], [-A, 0]]`. -/
def numSkewMat (A : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks 0 Aᵀ (-A) 0
lemma numSkewMat_def (A : Matrix m n ℝ) : numSkewMat A = Matrix.fromBlocks 0 Aᵀ (-A) 0 := rfl
@[simp, grind =] lemma numSkewMat_inl_inl (A : Matrix m n ℝ) (j₁ j₂ : n) :
    numSkewMat A (Sum.inl j₁) (Sum.inl j₂) = 0 := rfl
@[simp, grind =] lemma numSkewMat_inl_inr (A : Matrix m n ℝ) (j : n) (i : m) :
    numSkewMat A (Sum.inl j) (Sum.inr i) = A i j := rfl
@[simp, grind =] lemma numSkewMat_inr_inl (A : Matrix m n ℝ) (i : m) (j : n) :
    numSkewMat A (Sum.inr i) (Sum.inl j) = -A i j := rfl
@[simp, grind =] lemma numSkewMat_inr_inr (A : Matrix m n ℝ) (i₁ i₂ : m) :
    numSkewMat A (Sum.inr i₁) (Sum.inr i₂) = 0 := rfl

/-- Stacked linear-program data vector $q = (c, b) \in \mathbb{R}^{n + m}$. -/
def numVecQ (c : n → ℝ) (b : m → ℝ) : n ⊕ m → ℝ := Sum.elim c b
lemma numVecQ_def (c : n → ℝ) (b : m → ℝ) : numVecQ c b = Sum.elim c b := rfl
@[simp, grind =] lemma numVecQ_inl (c : n → ℝ) (b : m → ℝ) (j : n) :
    numVecQ c b (Sum.inl j) = c j := rfl
@[simp, grind =] lemma numVecQ_inr (c : n → ℝ) (b : m → ℝ) (i : m) :
    numVecQ c b (Sum.inr i) = b i := rfl

/-- Skew-symmetry `(numSkewMat A)ᵀ = -numSkewMat A` for every matrix `A`. -/
theorem transpose_numSkewMat (A : Matrix m n ℝ) : (numSkewMat A)ᵀ = -numSkewMat A := by
  ext (j₁ | i₁) (j₂ | i₂) <;> simp
end ConesAndSkewDefs

section FiniteConicTheory
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma dotProduct_comp_sum (u v : n ⊕ m → ℝ) :
    u ⬝ᵥ v = (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Exact dual-cone identity `{w | ∀ u ∈ numCone n m, 0 ≤ w ⬝ᵥ u} = numDualCone n m`. -/
theorem setOf_forall_mem_numCone_dotProduct_nonneg_eq :
    {w : n ⊕ m → ℝ | ∀ u ∈ numCone n m, 0 ≤ w ⬝ᵥ u} = numDualCone n m := by
  ext w; rw [Set.mem_ofPred_eq, mem_numDualCone_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨hw_l, hw_r⟩ u hu ↦ ?_⟩
  · have h_inl : ∀ j : n, w (Sum.inl j) = 0 := by
      have hle := hw (Sum.elim (fun j ↦ -w (Sum.inl j)) 0) (fun _ ↦ le_rfl)
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, mul_neg, Finset.sum_neg_distrib] at hle
      have hle' : ∑ j : n, w (Sum.inl j) * w (Sum.inl j) ≤ 0 := by linarith
      have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ w (Sum.inl j) * w (Sum.inl j) :=
        fun _ _ ↦ mul_self_nonneg _
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
        (le_antisymm hle' (Finset.sum_nonneg hnn))
      exact fun j ↦ mul_self_eq_zero.mp (hz j (Finset.mem_univ j))
    refine ⟨h_inl, fun i ↦ ?_⟩
    have hle := hw (Sum.elim 0 (fun k ↦ max (-w (Sum.inr k)) 0)) (fun _ ↦ le_max_right _ _)
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add] at hle
    have hterm : ∀ k : m, w (Sum.inr k) * max (-w (Sum.inr k)) 0 =
        -(max (-w (Sum.inr k)) 0 * max (-w (Sum.inr k)) 0) := fun k ↦ by
      rcases le_total (-w (Sum.inr k)) 0 with hk | hk
      · rw [max_eq_right hk]; ring
      · rw [max_eq_left hk]; ring
    simp only [hterm, Finset.sum_neg_distrib] at hle
    have hle' : ∑ k : m, max (-w (Sum.inr k)) 0 * max (-w (Sum.inr k)) 0 ≤ 0 := by linarith
    have hnn : ∀ k ∈ (Finset.univ : Finset m),
        0 ≤ max (-w (Sum.inr k)) 0 * max (-w (Sum.inr k)) 0 := fun _ _ ↦ mul_self_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle' (Finset.sum_nonneg hnn))
    have hi : max (-w (Sum.inr i)) 0 = 0 := mul_self_eq_zero.mp (hz i (Finset.mem_univ i))
    linarith [hi ▸ le_max_left (-w (Sum.inr i)) 0]
  · simp only [dotProduct, Fintype.sum_sum_type, hw_l, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_r i) (hu i)

/-- Block multiplication identity for `numSkewMat A` on `Sum.elim x y`. -/
theorem numSkewMat_mulVec_sumElim (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    numSkewMat A *ᵥ Sum.elim x y = Sum.elim (Aᵀ *ᵥ y) (-(A *ᵥ x)) := by
  rw [numSkewMat_def, fromBlocks_mulVec]; simp [neg_mulVec]

/-- Skew-adjointness of `numSkewMat A` with respect to the Euclidean dot product. -/
theorem dotProduct_numSkewMat_mulVec (A : Matrix m n ℝ) (u v : n ⊕ m → ℝ) :
    u ⬝ᵥ (numSkewMat A *ᵥ v) = -(v ⬝ᵥ (numSkewMat A *ᵥ u)) := by
  calc u ⬝ᵥ (numSkewMat A *ᵥ v)
      = (u ᵥ* numSkewMat A) ⬝ᵥ v := dotProduct_mulVec u (numSkewMat A) v
    _ = ((numSkewMat A)ᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = (-numSkewMat A *ᵥ u) ⬝ᵥ v := by rw [transpose_numSkewMat]
    _ = -(v ⬝ᵥ (numSkewMat A *ᵥ u)) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- Vanishing quadratic form `z ⬝ᵥ (numSkewMat A *ᵥ z) = 0` for every matrix `A` and vector `z`. -/
@[simp, grind =] theorem dotProduct_numSkewMat_mulVec_self (A : Matrix m n ℝ) (z : n ⊕ m → ℝ) :
    z ⬝ᵥ (numSkewMat A *ᵥ z) = 0 := by linarith [dotProduct_numSkewMat_mulVec A z z]

section SkewInvertible
variable [DecidableEq n] [DecidableEq m]

/-- Exact unit coercivity `z ⬝ᵥ ((numSkewMat A + 1) *ᵥ z) = z ⬝ᵥ z` for every matrix `A`. -/
theorem dotProduct_numSkewMat_add_one_mulVec_self (A : Matrix m n ℝ) (z : n ⊕ m → ℝ) :
    z ⬝ᵥ ((numSkewMat A + 1) *ᵥ z) = z ⬝ᵥ z := by
  rw [add_mulVec, one_mulVec, dotProduct_add, dotProduct_numSkewMat_mulVec_self, zero_add]

/-- Exact Pythagorean norm-squared identity for `(numSkewMat A + 1) *ᵥ z`. -/
theorem dotProduct_numSkewMat_add_one_mulVec_eq_add (A : Matrix m n ℝ) (z : n ⊕ m → ℝ) :
    ((numSkewMat A + 1) *ᵥ z) ⬝ᵥ ((numSkewMat A + 1) *ᵥ z) =
      (numSkewMat A *ᵥ z) ⬝ᵥ (numSkewMat A *ᵥ z) + z ⬝ᵥ z := by
  rw [add_mulVec, one_mulVec, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (numSkewMat A *ᵥ z) z, dotProduct_numSkewMat_mulVec_self]; ring

/-- Triviality of the kernel `(numSkewMat A + 1) *ᵥ z = 0 ↔ z = 0` for every matrix `A`. -/
@[simp, grind =] theorem numSkewMat_add_one_mulVec_eq_zero_iff (A : Matrix m n ℝ)
    (z : n ⊕ m → ℝ) : (numSkewMat A + 1) *ᵥ z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, mulVec_zero]⟩
  have hdot : z ⬝ᵥ z = 0 := by
    rw [← dotProduct_numSkewMat_add_one_mulVec_self A z, hz, dotProduct_zero]
  have hnn : ∀ k ∈ (Finset.univ : Finset (n ⊕ m)), 0 ≤ z k * z k := fun _ _ ↦ mul_self_nonneg _
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot
  ext k; exact mul_self_eq_zero.mp (hall k (Finset.mem_univ k))

/-- Triviality of `LinearMap.ker (Matrix.mulVecLin (numSkewMat A + 1))` for every matrix `A`. -/
theorem ker_mulVecLin_numSkewMat_add_one (A : Matrix m n ℝ) :
    LinearMap.ker (Matrix.mulVecLin (numSkewMat A + 1)) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun z hz ↦ (numSkewMat_add_one_mulVec_eq_zero_iff A z).mp hz

/-- Unconditional determinant invertibility `IsUnit (numSkewMat A + 1).det` for every `A`. -/
theorem isUnit_det_numSkewMat_add_one (A : Matrix m n ℝ) : IsUnit (numSkewMat A + 1).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne ((numSkewMat_add_one_mulVec_eq_zero_iff A v).mp hv_zero)
end SkewInvertible

/-- Conic complementarity predicate $\mathcal{C} \ni z \perp M z + q \in \mathcal{C}^*$. -/
def IsLpComplementarity (A : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ) (z : n ⊕ m → ℝ) : Prop :=
  z ∈ numCone n m ∧ numSkewMat A *ᵥ z + numVecQ c b ∈ numDualCone n m ∧
    z ⬝ᵥ (numSkewMat A *ᵥ z + numVecQ c b) = 0
lemma isLpComplementarity_def (A : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ) (z : n ⊕ m → ℝ) :
    IsLpComplementarity A c b z = (z ∈ numCone n m ∧
      numSkewMat A *ᵥ z + numVecQ c b ∈ numDualCone n m ∧
      z ⬝ᵥ (numSkewMat A *ᵥ z + numVecQ c b) = 0) := rfl
@[simp, grind =] lemma isLpComplementarity_iff {A : Matrix m n ℝ} {c : n → ℝ} {b : m → ℝ}
    {z : n ⊕ m → ℝ} : IsLpComplementarity A c b z ↔ z ∈ numCone n m ∧
      numSkewMat A *ᵥ z + numVecQ c b ∈ numDualCone n m ∧
      z ⬝ᵥ (numSkewMat A *ᵥ z + numVecQ c b) = 0 := Iff.rfl

/-- Exact equivalence between conic complementarity and LP KKT optimality `IsQPKKT 0 c A b x y`. -/
theorem isLpComplementarity_sumElim_iff_isQPKKT (A : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    IsLpComplementarity A c b (Sum.elim x y) ↔ Optimization.IsQPKKT 0 c A b x y := by
  have hw : numSkewMat A *ᵥ Sum.elim x y + numVecQ c b = Sum.elim (c + Aᵀ *ᵥ y) (b - A *ᵥ x) := by
    rw [numSkewMat_mulVec_sumElim, numVecQ_def]; ext (j | i) <;> simp [add_comm, sub_eq_add_neg]
  rw [isLpComplementarity_iff, Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff, hw,
    sumElim_mem_numCone_iff, sumElim_mem_numDualCone_iff]
  simp only [zero_mulVec, add_zero]
  refine ⟨fun ⟨hy_nn, ⟨hstat, hfeas⟩, hdot⟩ ↦ ?_, fun ⟨hfeas, hy_nn, hcomp, hstat⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ sub_nonneg.mp (hfeas i), hy_nn, fun i ↦ ?_, hstat⟩
    rw [hstat] at hdot
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Pi.sub_apply] at hdot
    have hnn : ∀ k ∈ (Finset.univ : Finset m), 0 ≤ y k * (b k - (A *ᵥ x) k) :=
      fun k _ ↦ mul_nonneg (hy_nn k) (hfeas k)
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot i (Finset.mem_univ i)]
  · refine ⟨hy_nn, ⟨hstat, fun i ↦ sub_nonneg.mpr (hfeas i)⟩, ?_⟩
    rw [hstat]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Pi.sub_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by linarith [hcomp i]

/-- Component-projected KKT equivalence for an arbitrary `z : n ⊕ m → ℝ`. -/
theorem isLpComplementarity_iff_isQPKKT (A : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ)
    (z : n ⊕ m → ℝ) :
    IsLpComplementarity A c b z ↔ Optimization.IsQPKKT 0 c A b (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  simpa only [Sum.elim_comp_inl_inr] using
    isLpComplementarity_sumElim_iff_isQPKKT A c b (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- Every conic complementarity solution yields a global primal LP minimizer. -/
theorem isQPPrimalOpt_of_isLpComplementarity {A : Matrix m n ℝ} {c : n → ℝ} {b : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} (h : IsLpComplementarity A c b (Sum.elim x y)) :
    Optimization.IsQPPrimalOpt 0 c A b x :=
  Optimization.isQPPrimalOpt_of_isQPKKT Matrix.PosSemidef.zero
    ((isLpComplementarity_sumElim_iff_isQPKKT A c b x y).mp h)

/-- Strong LP duality identity `c ⬝ᵥ x = -(b ⬝ᵥ y)` at any conic complementarity solution. -/
theorem strong_duality_of_isLpComplementarity {A : Matrix m n ℝ} {c : n → ℝ} {b : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} (h : IsLpComplementarity A c b (Sum.elim x y)) :
    c ⬝ᵥ x = -(b ⬝ᵥ y) := by
  have hdot := h.2.2
  rw [dotProduct_add, dotProduct_numSkewMat_mulVec_self, zero_add, numVecQ_def] at hdot
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_comm] at hdot ⊢
  linarith

/-- Exact existence characterization of primal LP optimality via conic complementarity. -/
theorem isQPPrimalOpt_zero_iff_exists_isLpComplementarity (A : Matrix m n ℝ) (c : n → ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    Optimization.IsQPPrimalOpt 0 c A b x ↔
      ∃ y : m → ℝ, IsLpComplementarity A c b (Sum.elim x y) := by
  rw [Optimization.isQPPrimalOpt_iff_exists_isQPKKT Matrix.PosSemidef.zero]
  exact exists_congr fun y ↦ (isLpComplementarity_sumElim_iff_isQPKKT A c b x y).symm
end FiniteConicTheory
end ConicComplementarity

/-! ### 3. Douglas–Rachford Splitting, Primitive Steps, Contraction, and Fixed-Point Optimality -/

section DouglasRachford

section ConeProjBasic
variable {n m : Type*}

/-- Euclidean projection onto $\mathcal{C} = \mathbb{R}^n \times \mathbb{R}^m_+$. -/
def numConeProj (v : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  Sum.elim (v ∘ Sum.inl) (Optimization.vecMax (v ∘ Sum.inr) 0)
lemma numConeProj_def (v : n ⊕ m → ℝ) :
    numConeProj v = Sum.elim (v ∘ Sum.inl) (Optimization.vecMax (v ∘ Sum.inr) 0) := rfl
@[simp, grind =] lemma numConeProj_inl (v : n ⊕ m → ℝ) (j : n) :
    numConeProj v (Sum.inl j) = v (Sum.inl j) := rfl
@[simp, grind =] lemma numConeProj_inr (v : n ⊕ m → ℝ) (i : m) :
    numConeProj v (Sum.inr i) = max (v (Sum.inr i)) 0 := by simp [numConeProj_def]
@[simp, grind =] lemma numConeProj_sumElim (x : n → ℝ) (y : m → ℝ) :
    numConeProj (Sum.elim x y) = Sum.elim x (Optimization.vecMax y 0) := rfl

/-- `numConeProj v` always belongs to `numCone n m`. -/
theorem numConeProj_mem_numCone (v : n ⊕ m → ℝ) : numConeProj v ∈ numCone n m :=
  fun i ↦ by rw [numConeProj_inr]; exact le_max_right _ _

/-- Fixed-point characterization `numConeProj v = v ↔ v ∈ numCone n m`. -/
theorem numConeProj_eq_self_iff {v : n ⊕ m → ℝ} : numConeProj v = v ↔ v ∈ numCone n m := by
  refine ⟨fun h ↦ h ▸ numConeProj_mem_numCone v, fun hv ↦ ?_⟩
  ext (j | i)
  · rfl
  · rw [numConeProj_inr, max_eq_left (hv i)]

/-- Primitive element-wise `max` step representation of `numConeProj`. -/
theorem numConeProj_eq_vecMax (v : n ⊕ m → ℝ) :
    numConeProj v = Optimization.vecMax v (Sum.elim (v ∘ Sum.inl) 0) := by
  ext (j | i) <;> simp
end ConeProjBasic

section ConeProjMetric
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Moreau conic complementarity characterization of `numConeProj`. -/
theorem eq_numConeProj_iff_mem_and_sub_mem_dual (v u : n ⊕ m → ℝ) :
    u = numConeProj v ↔ u ∈ numCone n m ∧ u - v ∈ numDualCone n m ∧ u ⬝ᵥ (u - v) = 0 := by
  have hlhs : u = numConeProj v ↔
      u ∘ Sum.inl = v ∘ Sum.inl ∧ u ∘ Sum.inr = Optimization.vecMax (v ∘ Sum.inr) 0 := by
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
    ext (j | i)
    · exact congrFun hl j
    · exact congrFun hr i
  rw [hlhs, eq_vecMax_zero_iff_nonneg_and_dotProduct_eq_zero, mem_numCone_iff, mem_numDualCone_iff]
  refine ⟨fun ⟨hl, hr_le, hr_dot⟩ ↦ ?_, fun ⟨hu_c, ⟨hsub_l, hsub_r⟩, hdot⟩ ↦ ?_⟩
  · have hl_sub : ∀ j : n, (u - v) (Sum.inl j) = 0 := fun j ↦ sub_eq_zero.mpr (congrFun hl j)
    refine ⟨fun i ↦ (hr_le i).1, ⟨hl_sub, fun i ↦ sub_nonneg.mpr (hr_le i).2⟩, ?_⟩
    have hl0 : (u ∘ Sum.inl) ⬝ᵥ ((u - v) ∘ Sum.inl) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hl_sub j]
    rw [dotProduct_comp_sum, hl0, zero_add]; exact hr_dot
  · refine ⟨funext fun j ↦ sub_eq_zero.mp (hsub_l j),
      ⟨fun i ↦ ⟨hu_c i, sub_nonneg.mp (hsub_r i)⟩, ?_⟩⟩
    have hl0 : (u ∘ Sum.inl) ⬝ᵥ ((u - v) ∘ Sum.inl) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hsub_l j]
    rwa [dotProduct_comp_sum, hl0, zero_add] at hdot

private lemma numConeProj_vi (v : n ⊕ m → ℝ) {w : n ⊕ m → ℝ} (hw : w ∈ numCone n m) :
    0 ≤ (w - numConeProj v) ⬝ᵥ (numConeProj v - v) := by
  obtain ⟨_, hdual, horth⟩ := (eq_numConeProj_iff_mem_and_sub_mem_dual v (numConeProj v)).mp rfl
  have hmem : numConeProj v - v ∈ {q : n ⊕ m → ℝ | ∀ u ∈ numCone n m, 0 ≤ q ⬝ᵥ u} := by
    rwa [setOf_forall_mem_numCone_dotProduct_nonneg_eq]
  rw [sub_dotProduct, dotProduct_comm w (numConeProj v - v), horth, sub_zero]
  exact hmem w hw

/-- Exact proximal-minimizer (`IsSetProxMin`) characterization of `numConeProj`. -/
theorem isSetProxMin_numCone_iff_eq_numConeProj (v z : n ⊕ m → ℝ) :
    IsSetProxMin (numCone n m) v z ↔ z = numConeProj v := by
  have hgap : ∀ w ∈ numCone n m, (numConeProj v - v) ⬝ᵥ (numConeProj v - v) +
      (w - numConeProj v) ⬝ᵥ (w - numConeProj v) ≤ (w - v) ⬝ᵥ (w - v) := fun w hw ↦ by
    have hsplit : w - v = (w - numConeProj v) + (numConeProj v - v) := by abel
    have hexp : (w - v) ⬝ᵥ (w - v) = (numConeProj v - v) ⬝ᵥ (numConeProj v - v) +
        (w - numConeProj v) ⬝ᵥ (w - numConeProj v) +
        2 * ((w - numConeProj v) ⬝ᵥ (numConeProj v - v)) := by
      rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (numConeProj v - v) (w - numConeProj v)]; ring
    linarith [numConeProj_vi v hw]
  rw [isSetProxMin_iff]
  refine ⟨fun ⟨hz_mem, hz_min⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hle : (z - numConeProj v) ⬝ᵥ (z - numConeProj v) ≤ 0 := by
      linarith [hz_min (numConeProj v) (numConeProj_mem_numCone v), hgap z hz_mem]
    have hnn : ∀ k ∈ (Finset.univ : Finset (n ⊕ m)),
        0 ≤ (z k - numConeProj v k) * (z k - numConeProj v k) := fun _ _ ↦ mul_self_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn))
    ext k; exact sub_eq_zero.mp (mul_self_eq_zero.mp (hall k (Finset.mem_univ k)))
  · rw [hz]; refine ⟨numConeProj_mem_numCone v, fun w hw ↦ ?_⟩
    have hsq : 0 ≤ (w - numConeProj v) ⬝ᵥ (w - numConeProj v) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [hgap w hw]

/-- Inner-product firm nonexpansiveness of `numConeProj`. -/
theorem dotProduct_numConeProj_sub_nonneg (v₁ v₂ : n ⊕ m → ℝ) :
    0 ≤ (numConeProj v₁ - numConeProj v₂) ⬝ᵥ
      ((v₁ - v₂) - (numConeProj v₁ - numConeProj v₂)) := by
  have h1 := numConeProj_vi v₁ (numConeProj_mem_numCone v₂)
  have h2 := numConeProj_vi v₂ (numConeProj_mem_numCone v₁)
  have hs1 : numConeProj v₂ - numConeProj v₁ = -(numConeProj v₁ - numConeProj v₂) := by abel
  have hs2 : (v₁ - v₂) - (numConeProj v₁ - numConeProj v₂) =
      -(numConeProj v₁ - v₁) + (numConeProj v₂ - v₂) := by abel
  rw [hs1] at h1; rw [hs2, dotProduct_add, dotProduct_neg]; rw [neg_dotProduct] at h1; linarith

/-- Euclidean firm nonexpansiveness of `numConeProj`. -/
theorem norm_numConeProj_sub_sq_add_le (v₁ v₂ : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (numConeProj v₁ - numConeProj v₂)‖ ^ 2 +
      ‖WithLp.toLp 2 ((v₁ - numConeProj v₁) - (v₂ - numConeProj v₂))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (v₁ - v₂)‖ ^ 2 := by
  repeat rw [norm_toLp_two_sq_eq_dotProduct]
  set dp := numConeProj v₁ - numConeProj v₂
  set dr := (v₁ - v₂) - dp
  have hrem : (v₁ - numConeProj v₁) - (v₂ - numConeProj v₂) = dr := by dsimp [dr, dp]; abel
  have hsplit : v₁ - v₂ = dp + dr := by dsimp [dr, dp]; abel
  rw [hrem, hsplit, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm dr dp]
  linarith [dotProduct_numConeProj_sub_nonneg v₁ v₂]
end ConeProjMetric

section DrOperators
variable {Θ n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Linear-system resolvent `u = (numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ))`. -/
noncomputable def drResolventOp (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z : n ⊕ m → ℝ) : n ⊕ m → ℝ := (numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ))
lemma drResolventOp_def (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    drResolventOp A c b θ z = (numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ)) := rfl
@[simp, grind =] lemma drResolventOp_apply (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ)
    (θ : Θ) (z : n ⊕ m → ℝ) (k : n ⊕ m) :
    drResolventOp A c b θ z k = ((numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ))) k := rfl

/-- Exact linear equation `(numSkewMat A + 1) *ᵥ drResolventOp A c b θ z = z - numVecQ c (b θ)`. -/
@[simp, grind =] theorem numSkewMat_add_one_mulVec_drResolventOp (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    (numSkewMat A + 1) *ᵥ drResolventOp A c b θ z = z - numVecQ c (b θ) := by
  rw [drResolventOp_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_numSkewMat_add_one A), one_mulVec]

/-- Unique linear-system characterization of `drResolventOp`. -/
theorem eq_drResolventOp_iff (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z u : n ⊕ m → ℝ) :
    u = drResolventOp A c b θ z ↔ (numSkewMat A + 1) *ᵥ u = z - numVecQ c (b θ) := by
  refine ⟨fun hu ↦ hu ▸ numSkewMat_add_one_mulVec_drResolventOp A c b θ z, fun hmul ↦ ?_⟩
  have hcongr := congrArg ((numSkewMat A + 1)⁻¹ *ᵥ ·) hmul
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_numSkewMat_add_one A),
    one_mulVec, ← drResolventOp_def] at hcongr

/-- Exact Pythagorean firm nonexpansiveness identity for `drResolventOp`. -/
theorem norm_drResolventOp_sub_sq_add_eq (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z₁ z₂ : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drResolventOp A c b θ z₁ - drResolventOp A c b θ z₂)‖ ^ 2 +
      ‖WithLp.toLp 2 ((z₁ - drResolventOp A c b θ z₁) - (z₂ - drResolventOp A c b θ z₂))‖ ^ 2 =
      ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 := by
  repeat rw [norm_toLp_two_sq_eq_dotProduct]
  set du := drResolventOp A c b θ z₁ - drResolventOp A c b θ z₂
  have hdz : (numSkewMat A + 1) *ᵥ du = z₁ - z₂ := by
    rw [mulVec_sub, numSkewMat_add_one_mulVec_drResolventOp,
      numSkewMat_add_one_mulVec_drResolventOp]; abel
  have hrem : (z₁ - drResolventOp A c b θ z₁) - (z₂ - drResolventOp A c b θ z₂) =
      numSkewMat A *ᵥ du := by
    have h1 : (z₁ - drResolventOp A c b θ z₁) - (z₂ - drResolventOp A c b θ z₂) =
        (z₁ - z₂) - du := by dsimp [du]; abel
    rw [h1, ← hdz, add_mulVec, one_mulVec]; abel
  rw [hrem, ← hdz, dotProduct_numSkewMat_add_one_mulVec_eq_add, add_comm]

/-- Firm nonexpansiveness inequality for `drResolventOp`. -/
theorem norm_drResolventOp_sub_sq_add_le (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z₁ z₂ : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drResolventOp A c b θ z₁ - drResolventOp A c b θ z₂)‖ ^ 2 +
      ‖WithLp.toLp 2 ((z₁ - drResolventOp A c b θ z₁) - (z₂ - drResolventOp A c b θ z₂))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 := (norm_drResolventOp_sub_sq_add_eq A c b θ z₁ z₂).le

/-- One iteration of Douglas–Rachford splitting on `n ⊕ m → ℝ`, computing
`u = (M + I)⁻¹ (z - q(θ))`, `u_tilde = numConeProj (2 • u - z)`, and `z + u_tilde - u`. -/
noncomputable def drStepOp (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  let u := (numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ))
  let u_tilde := numConeProj ((2 : ℝ) • u - z)
  z + u_tilde - u
lemma drStepOp_def (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    drStepOp A c b θ z =
      z + numConeProj ((2 : ℝ) • ((numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ))) - z) -
        (numSkewMat A + 1)⁻¹ *ᵥ (z - numVecQ c (b θ)) := rfl
@[simp, grind =] lemma drStepOp_apply (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z : n ⊕ m → ℝ) (k : n ⊕ m) :
    drStepOp A c b θ z k = z k +
      numConeProj ((2 : ℝ) • drResolventOp A c b θ z - z) k - drResolventOp A c b θ z k := rfl

/-- Decomposition of `drStepOp` in terms of `drResolventOp` and `numConeProj`. -/
theorem drStepOp_eq_add_sub_drResolventOp (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ)
    (θ : Θ) (z : n ⊕ m → ℝ) : drStepOp A c b θ z =
      z + numConeProj ((2 : ℝ) • drResolventOp A c b θ z - z) - drResolventOp A c b θ z := rfl

/-- Exact fixed-point residual `fixedPointResidual (drStepOp A c b) θ z = u_tilde - u`. -/
@[simp, grind =] theorem fixedPointResidual_drStepOp (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    fixedPointResidual (drStepOp A c b) θ z =
      numConeProj ((2 : ℝ) • drResolventOp A c b θ z - z) - drResolventOp A c b θ z := by
  rw [fixedPointResidual_def, drStepOp_eq_add_sub_drResolventOp]; abel

/-- Relational Douglas–Rachford step via primitive `IsAffineStep` and `Optimization.vecMax`. -/
def IsDrStepRel (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z z' : n ⊕ m → ℝ) : Prop :=
  let idMat : Matrix (n ⊕ m) (n ⊕ m) ℝ := 1
  ∃ u v l u_tilde : n ⊕ m → ℝ,
    IsAffineStep (numSkewMat A + 1) idMat (-idMat) (numVecQ c (b θ)) z u ∧
    IsAffineStep idMat (Matrix.fromCols (-idMat) ((2 : ℝ) • idMat)) 0
      (numVecQ c (b θ)) (Sum.elim z u) v ∧
    IsAffineStep idMat (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix m m ℝ)) 0
      (numVecQ c (b θ)) v l ∧
    u_tilde = Optimization.vecMax v l ∧
    IsAffineStep idMat (Matrix.fromCols idMat (Matrix.fromCols (-idMat) idMat)) 0
      (numVecQ c (b θ)) (Sum.elim z (Sum.elim u u_tilde)) z'
lemma isDrStepRel_def (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z z' : n ⊕ m → ℝ) : IsDrStepRel A c b θ z z' =
      (let idMat : Matrix (n ⊕ m) (n ⊕ m) ℝ := 1
       ∃ u v l u_tilde : n ⊕ m → ℝ,
        IsAffineStep (numSkewMat A + 1) idMat (-idMat) (numVecQ c (b θ)) z u ∧
        IsAffineStep idMat (Matrix.fromCols (-idMat) ((2 : ℝ) • idMat)) 0
          (numVecQ c (b θ)) (Sum.elim z u) v ∧
        IsAffineStep idMat (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix m m ℝ)) 0
          (numVecQ c (b θ)) v l ∧
        u_tilde = Optimization.vecMax v l ∧
        IsAffineStep idMat (Matrix.fromCols idMat (Matrix.fromCols (-idMat) idMat)) 0
          (numVecQ c (b θ)) (Sum.elim z (Sum.elim u u_tilde)) z') := rfl
@[simp, grind =] lemma isDrStepRel_iff {A : Matrix m n ℝ} {c : n → ℝ} {b : Θ → m → ℝ} {θ : Θ}
    {z z' : n ⊕ m → ℝ} : IsDrStepRel A c b θ z z' ↔
      let idMat : Matrix (n ⊕ m) (n ⊕ m) ℝ := 1
      ∃ u v l u_tilde : n ⊕ m → ℝ,
        IsAffineStep (numSkewMat A + 1) idMat (-idMat) (numVecQ c (b θ)) z u ∧
        IsAffineStep idMat (Matrix.fromCols (-idMat) ((2 : ℝ) • idMat)) 0
          (numVecQ c (b θ)) (Sum.elim z u) v ∧
        IsAffineStep idMat (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix m m ℝ)) 0
          (numVecQ c (b θ)) v l ∧
        u_tilde = Optimization.vecMax v l ∧
        IsAffineStep idMat (Matrix.fromCols idMat (Matrix.fromCols (-idMat) idMat)) 0
          (numVecQ c (b θ)) (Sum.elim z (Sum.elim u u_tilde)) z' := Iff.rfl

/-- Unconditional equivalence between the primitive relational step `IsDrStepRel` and `drStepOp`. -/
theorem isDrStepRel_iff_eq_drStepOp (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z z' : n ⊕ m → ℝ) : IsDrStepRel A c b θ z z' ↔ z' = drStepOp A c b θ z := by
  have hfloor : ∀ v : n ⊕ m → ℝ,
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix m m ℝ) *ᵥ v =
        Sum.elim (v ∘ Sum.inl) 0 := fun v ↦ by
    conv_lhs => rw [(Sum.elim_comp_inl_inr v).symm]
    rw [fromBlocks_mulVec]; simp
  have hrefl : ∀ u : n ⊕ m → ℝ,
      Matrix.fromCols (-1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ((2 : ℝ) • 1) *ᵥ Sum.elim z u =
        (2 : ℝ) • u - z := fun u ↦ by
    rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, smul_mulVec]
    simp only [one_mulVec]; abel
  have hupd : ∀ u u_tilde : n ⊕ m → ℝ,
      Matrix.fromCols (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) (Matrix.fromCols (-1) 1) *ᵥ
          Sum.elim z (Sum.elim u u_tilde) = z + u_tilde - u := fun u u_tilde ↦ by
    rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, neg_mulVec]
    simp only [one_mulVec]; abel
  rw [isDrStepRel_iff, drStepOp_eq_add_sub_drResolventOp]; dsimp only
  refine ⟨?_, fun hz' ↦ ?_⟩
  · rintro ⟨u, v, l, u_tilde, hu, hv, hl, hut, hz'⟩
    rw [isAffineStep_iff, one_mulVec, neg_mulVec, one_mulVec, ← sub_eq_add_neg,
      ← eq_drResolventOp_iff] at hu
    rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hrefl] at hv
    rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hfloor] at hl
    rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hupd] at hz'
    rw [hz', hut, hl, ← numConeProj_eq_vecMax, hv, hu]
  · let u := drResolventOp A c b θ z
    let v := (2 : ℝ) • u - z
    refine ⟨u, v, Sum.elim (v ∘ Sum.inl) 0, numConeProj v, ?_, ?_, ?_, numConeProj_eq_vecMax v, ?_⟩
    · rw [isAffineStep_iff, one_mulVec, neg_mulVec, one_mulVec, ← sub_eq_add_neg]
      exact numSkewMat_add_one_mulVec_drResolventOp A c b θ z
    · rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hrefl]
    · rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hfloor]
    · rw [isAffineStep_iff, one_mulVec, zero_mulVec, add_zero, hupd, hz']

/-- Equivalence between `K` relational `IsDrStepRel` steps and `IsFOMTrajectory (drStepOp A c b)`.
-/
theorem forall_isDrStepRel_iff_isFOMTrajectory (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ)
    (θ : Θ) (K : ℕ) (z : ℕ → n ⊕ m → ℝ) :
    (∀ k < K, IsDrStepRel A c b θ (z k) (z (k + 1))) ↔
      IsFOMTrajectory (drStepOp A c b) θ K z := by
  rw [isFOMTrajectory_iff]
  exact forall₂_congr fun k _ ↦ isDrStepRel_iff_eq_drStepOp A c b θ (z k) (z (k + 1))

/-- `K`-fold `operatorChain` composition of `drStepOp` equals `(drStepOp A c b θ)^[K] z₀`. -/
@[simp, grind =] theorem operatorChain_replicate_drStepOp (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (K : ℕ) (z₀ : n ⊕ m → ℝ) :
    operatorChain (List.replicate K (drStepOp A c b)) θ z₀ = (drStepOp A c b θ)^[K] z₀ := by
  induction K with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, operatorChain_cons, ih, Function.iterate_succ_apply']

/-- **Firm nonexpansiveness of `drStepOp`** on `EuclideanSpace ℝ (n ⊕ m)`. -/
theorem norm_drStepOp_sub_sq_add_residual_sub_sq_le (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (z₁ z₂ : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drStepOp A c b θ z₁ - drStepOp A c b θ z₂)‖ ^ 2 +
      ‖WithLp.toLp 2 (fixedPointResidual (drStepOp A c b) θ z₁ -
        fixedPointResidual (drStepOp A c b) θ z₂)‖ ^ 2 ≤ ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 := by
  repeat rw [norm_toLp_two_sq_eq_dotProduct]
  rw [fixedPointResidual_drStepOp, fixedPointResidual_drStepOp, drStepOp_eq_add_sub_drResolventOp,
    drStepOp_eq_add_sub_drResolventOp]
  set u₁ := drResolventOp A c b θ z₁; set u₂ := drResolventOp A c b θ z₂
  set r₁ := (2 : ℝ) • u₁ - z₁; set r₂ := (2 : ℝ) • u₂ - z₂
  set ut₁ := numConeProj r₁; set ut₂ := numConeProj r₂
  set dz := z₁ - z₂; set du := u₁ - u₂; set dut := ut₁ - ut₂
  have hdz_eq : (numSkewMat A + 1) *ᵥ du = dz := by
    dsimp [dz, du]; rw [mulVec_sub, numSkewMat_add_one_mulVec_drResolventOp,
      numSkewMat_add_one_mulVec_drResolventOp]; abel
  have hdu_dz : du ⬝ᵥ dz = du ⬝ᵥ du := by
    rw [← hdz_eq, dotProduct_numSkewMat_add_one_mulVec_self]
  have hfne : 0 ≤ dut ⬝ᵥ ((r₁ - r₂) - dut) := dotProduct_numConeProj_sub_nonneg r₁ r₂
  have hr_diff : (r₁ - r₂) - dut = (2 : ℝ) • du - dz - dut := by
    dsimp [r₁, r₂, du, dz, dut]; ext k; simp; ring
  have hstep_diff : (z₁ + ut₁ - u₁) - (z₂ + ut₂ - u₂) = dz + (dut - du) := by
    dsimp [dz, dut, du]; abel
  have hres_diff : (ut₁ - u₁) - (ut₂ - u₂) = dut - du := by dsimp [dut, du]; abel
  rw [hr_diff] at hfne; rw [hstep_diff, hres_diff]
  have hid : dz ⬝ᵥ dz - ((dz + (dut - du)) ⬝ᵥ (dz + (dut - du)) + (dut - du) ⬝ᵥ (dut - du)) =
      2 * (dut ⬝ᵥ ((2 : ℝ) • du - dz - dut)) := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_comm dz du, dotProduct_comm dz dut, dotProduct_comm du dut, hdu_dz]
    ring
  linarith

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `drStepOp A c b θ` in `ℓ₂`. -/
theorem norm_drStepOp_sub_le (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z₁ z₂ : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drStepOp A c b θ z₁ - drStepOp A c b θ z₂)‖ ≤ ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_drStepOp_sub_sq_add_residual_sub_sq_le A c b θ z₁ z₂,
    sq_nonneg ‖WithLp.toLp 2 (fixedPointResidual (drStepOp A c b) θ z₁ -
      fixedPointResidual (drStepOp A c b) θ z₂)‖]

/-- Monotonicity of `vpResidualSq` with respect to `K` (`1 ≤ K`) for `drStepOp`. -/
theorem vpResidualSq_drStepOp_succ_le (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) {K : ℕ}
    (hK : 1 ≤ K) (z₀ : n ⊕ m → ℝ) (θ : Θ) :
    vpResidualSq (drStepOp A c b) (K + 1) (z₀, θ) ≤ vpResidualSq (drStepOp A c b) K (z₀, θ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp only [vpResidualSq_mk, Nat.add_sub_cancel]
  rw [Function.iterate_succ_apply' (drStepOp A c b θ) (k + 1) z₀,
    Function.iterate_succ_apply' (drStepOp A c b θ) k z₀]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_drStepOp_sub_le A c b θ _ _)

/-- Verification monotonicity in horizon `K` (`1 ≤ K`) for `drStepOp`. -/
theorem isVerifiedWithin_drStepOp_succ {A : Matrix m n ℝ} {c : n → ℝ} {b : Θ → m → ℝ}
    {Z : Set (n ⊕ m → ℝ)} {Θ_set : Set Θ} {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hver : IsVerifiedWithin (drStepOp A c b) Z Θ_set K ε) :
    IsVerifiedWithin (drStepOp A c b) Z Θ_set (K + 1) ε := by
  rw [isVerifiedWithin_iff] at hver ⊢
  exact fun z₀ hz₀ θ hθ ↦ (vpResidualSq_drStepOp_succ_le A c b hK z₀ θ).trans (hver z₀ hz₀ θ hθ)

/-- **Exact Fixed-Point ↔ Conic Complementarity Theorem** for `drStepOp`. -/
theorem isFixedPt_drStepOp_iff_isLpComplementarity (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    Function.IsFixedPt (drStepOp A c b θ) z ↔
      IsLpComplementarity A c (b θ) (drResolventOp A c b θ z) := by
  set u := drResolventOp A c b θ z
  have hres_eq : u - ((2 : ℝ) • u - z) = numSkewMat A *ᵥ u + numVecQ c (b θ) := by
    have hmul := numSkewMat_add_one_mulVec_drResolventOp A c b θ z
    rw [add_mulVec, one_mulVec] at hmul; ext k; have hk := congrFun hmul k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linarith
  rw [← fixedPointResidual_eq_zero_iff, fixedPointResidual_drStepOp, sub_eq_zero, eq_comm,
    eq_numConeProj_iff_mem_and_sub_mem_dual ((2 : ℝ) • u - z) u, hres_eq, isLpComplementarity_iff]

/-- **Exact Fixed-Point ↔ LP KKT Optimality Theorem** for `drStepOp`. -/
theorem isFixedPt_drStepOp_iff_isQPKKT (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ) (θ : Θ)
    (z : n ⊕ m → ℝ) :
    Function.IsFixedPt (drStepOp A c b θ) z ↔
      Optimization.IsQPKKT 0 c A (b θ) (drResolventOp A c b θ z ∘ Sum.inl)
        (drResolventOp A c b θ z ∘ Sum.inr) := by
  rw [isFixedPt_drStepOp_iff_isLpComplementarity, isLpComplementarity_iff_isQPKKT]

/-- Exact fixed-point lifting formula `(numSkewMat A + 1) *ᵥ u + numVecQ c (b θ)` for `drStepOp`. -/
theorem isFixedPt_drStepOp_lift_iff_isLpComplementarity (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (u : n ⊕ m → ℝ) :
    Function.IsFixedPt (drStepOp A c b θ) ((numSkewMat A + 1) *ᵥ u + numVecQ c (b θ)) ↔
      IsLpComplementarity A c (b θ) u := by
  have hu : drResolventOp A c b θ ((numSkewMat A + 1) *ᵥ u + numVecQ c (b θ)) = u :=
    ((eq_drResolventOp_iff A c b θ _ u).mpr (by abel)).symm
  rw [isFixedPt_drStepOp_iff_isLpComplementarity, hu]

/-- Bijective parameterization of Douglas–Rachford fixed points by conic complementarity solutions.
-/
theorem isFixedPt_drStepOp_iff_exists_isLpComplementarity (A : Matrix m n ℝ) (c : n → ℝ)
    (b : Θ → m → ℝ) (θ : Θ) (z : n ⊕ m → ℝ) :
    Function.IsFixedPt (drStepOp A c b θ) z ↔
      ∃ u : n ⊕ m → ℝ, z = (numSkewMat A + 1) *ᵥ u + numVecQ c (b θ) ∧
        IsLpComplementarity A c (b θ) u := by
  refine ⟨fun hz ↦ ⟨drResolventOp A c b θ z,
      by rw [numSkewMat_add_one_mulVec_drResolventOp]; abel,
      (isFixedPt_drStepOp_iff_isLpComplementarity A c b θ z).mp hz⟩, ?_⟩
  rintro ⟨u, rfl, hu⟩; exact (isFixedPt_drStepOp_lift_iff_isLpComplementarity A c b θ u).mpr hu

/-- Every Douglas–Rachford fixed point for the stacked NUM LP extracts an optimal network flow. -/
theorem isNumOptimal_of_isFixedPt_drStepOp {p : Type*} [Fintype p] [DecidableEq p]
    {R : Matrix p n ℝ} {w s : n → ℝ} {θ : p → ℝ} {z : n ⊕ (p ⊕ (n ⊕ n)) → ℝ}
    (hz : Function.IsFixedPt (drStepOp (numMatA R) (-w) (numVecB s) θ) z) :
    IsNumOptimal R w s θ (drResolventOp (numMatA R) (-w) (numVecB s) θ z ∘ Sum.inl) := by
  have hkkt := (isFixedPt_drStepOp_iff_isQPKKT (numMatA R) (-w) (numVecB s) θ z).mp hz
  exact (isQPPrimalOpt_numMatA_iff R w s θ _).mp
    (Optimization.isQPPrimalOpt_of_isQPKKT Matrix.PosSemidef.zero hkkt)
end DrOperators
end DouglasRachford

/-! ### 4. Cold, Mattingley–Boyd Heuristic, and Representative Warm-Start Strategies -/

section WarmStarting

section HeuristicDefs
variable {p n : Type*} [Fintype n]

/-- Edge-load flow count $k_i = \sum_{j} R_{ij}$. -/
def numEdgeFlowCount (R : Matrix p n ℝ) (i : p) : ℝ := ∑ j : n, R i j
lemma numEdgeFlowCount_def (R : Matrix p n ℝ) (i : p) : numEdgeFlowCount R i = ∑ j : n, R i j := rfl
@[simp, grind =] lemma numEdgeFlowCount_apply (R : Matrix p n ℝ) (i : p) :
    numEdgeFlowCount R i = ∑ j : n, R i j := rfl

/-- Identification of `numEdgeFlowCount` with `UnitCommitment.rowSum`. -/
theorem numEdgeFlowCount_eq_rowSum (R : Matrix p n ℝ) :
    numEdgeFlowCount R = UnitCommitment.rowSum R := rfl

/-- Identification of `numEdgeFlowCount R i` with `(R *ᵥ 1) i`. -/
theorem numEdgeFlowCount_eq_mulVec_one (R : Matrix p n ℝ) (i : p) :
    numEdgeFlowCount R i = (R *ᵥ 1) i := by simp [numEdgeFlowCount_apply, mulVec, dotProduct]

/-- Nonnegativity of `numEdgeFlowCount R i` for a binary routing matrix `R`. -/
theorem IsRoutingMatrix.numEdgeFlowCount_nonneg {R : Matrix p n ℝ} (hR : IsRoutingMatrix R)
    (i : p) : 0 ≤ numEdgeFlowCount R i := Finset.sum_nonneg fun j _ ↦ hR.entry_nonneg i j

/-- If an edge `i` has nonpositive flow count under `IsRoutingMatrix R`, no flow uses edge `i`. -/
theorem IsRoutingMatrix.entry_eq_zero_of_numEdgeFlowCount_nonpos {R : Matrix p n ℝ}
    (hR : IsRoutingMatrix R) {i : p} (hi : numEdgeFlowCount R i ≤ 0) (j : n) : R i j = 0 := by
  have hnn : ∀ k ∈ (Finset.univ : Finset n), 0 ≤ R i k := fun k _ ↦ hR.entry_nonneg i k
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hi (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)

section FiniteEdges
variable [Fintype p]

/-- Mattingley–Boyd uniform flow rate $\alpha = \min_{i : k_i > 0} \bar\theta_i / k_i$ over active
edges, guarded by `hact : ∃ i, 0 < numEdgeFlowCount R i` against `/ 0` and empty `inf'`. -/
noncomputable def numHeuristicAlpha (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) : ℝ :=
  let active : Finset p :=
    @Finset.filter p (fun i ↦ 0 < numEdgeFlowCount R i) (Classical.decPred _) Finset.univ
  let hne : active.Nonempty :=
    let ⟨i, hi⟩ := hact
    ⟨i, (@Finset.mem_filter p _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, hi⟩⟩
  active.inf' hne (fun i ↦ θ_bar i / numEdgeFlowCount R i)
lemma numHeuristicAlpha_def (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) : numHeuristicAlpha R θ_bar hact =
      (@Finset.filter p (fun i ↦ 0 < numEdgeFlowCount R i) (Classical.decPred _) Finset.univ).inf'
        (let ⟨i, hi⟩ := hact
         ⟨i, (@Finset.mem_filter p _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ θ_bar i / numEdgeFlowCount R i) := rfl

/-- Greatest-lower-bound universal property of `numHeuristicAlpha` over active edges. -/
@[simp, grind =] theorem le_numHeuristicAlpha_iff {R : Matrix p n ℝ} {θ_bar : p → ℝ}
    {hact : ∃ i : p, 0 < numEdgeFlowCount R i} {c : ℝ} :
    c ≤ numHeuristicAlpha R θ_bar hact ↔
      ∀ i : p, 0 < numEdgeFlowCount R i → c ≤ θ_bar i / numEdgeFlowCount R i := by
  rw [numHeuristicAlpha_def, Finset.le_inf'_iff]
  exact ⟨fun h i hi ↦ h i ((@Finset.mem_filter p _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_univ i, hi⟩), fun h i hi ↦ h i
      (((@Finset.mem_filter p _ (Classical.decPred _) _ _).mp hi).2)⟩

/-- `numHeuristicAlpha` is bounded above by `θ_bar i / numEdgeFlowCount R i` on active edges. -/
theorem numHeuristicAlpha_le {R : Matrix p n ℝ} {θ_bar : p → ℝ}
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) {i : p} (hi : 0 < numEdgeFlowCount R i) :
    numHeuristicAlpha R θ_bar hact ≤ θ_bar i / numEdgeFlowCount R i :=
  (le_numHeuristicAlpha_iff.mp le_rfl) i hi

/-- Attainment of `numHeuristicAlpha` at an active bottleneck edge. -/
theorem exists_numHeuristicAlpha_eq {R : Matrix p n ℝ} {θ_bar : p → ℝ}
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) :
    ∃ i : p, 0 < numEdgeFlowCount R i ∧
      numHeuristicAlpha R θ_bar hact = θ_bar i / numEdgeFlowCount R i := by
  rw [numHeuristicAlpha_def]
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf'
    (let ⟨i₀, hi₀⟩ := hact
     ⟨i₀, (@Finset.mem_filter p _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
    (fun i ↦ θ_bar i / numEdgeFlowCount R i)
  exact ⟨i, ((@Finset.mem_filter p _ (Classical.decPred _) _ _).mp hi_mem).2, hi_eq⟩

/-- Nonnegativity of `numHeuristicAlpha` when `∀ i, 0 ≤ θ_bar i`. -/
theorem numHeuristicAlpha_nonneg {R : Matrix p n ℝ} {θ_bar : p → ℝ} (hθ : ∀ i, 0 ≤ θ_bar i)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) : 0 ≤ numHeuristicAlpha R θ_bar hact :=
  le_numHeuristicAlpha_iff.mpr fun i hi ↦ div_nonneg (hθ i) hi.le

/-- Mattingley–Boyd heuristic initial primal-dual iterate $\tilde{z} = (\alpha \mathbf{1}, 0)$. -/
noncomputable def numHeuristicInit (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) : n ⊕ (p ⊕ (n ⊕ n)) → ℝ :=
  Sum.elim (numHeuristicAlpha R θ_bar hact • (1 : n → ℝ)) 0
lemma numHeuristicInit_def (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) :
    numHeuristicInit R θ_bar hact = Sum.elim (numHeuristicAlpha R θ_bar hact • (1 : n → ℝ)) 0 := rfl
@[simp, grind =] lemma numHeuristicInit_inl (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) (j : n) :
    numHeuristicInit R θ_bar hact (Sum.inl j) = numHeuristicAlpha R θ_bar hact := by
  simp [numHeuristicInit_def]
@[simp, grind =] lemma numHeuristicInit_inr (R : Matrix p n ℝ) (θ_bar : p → ℝ)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i) (idx : p ⊕ (n ⊕ n)) :
    numHeuristicInit R θ_bar hact (Sum.inr idx) = 0 := rfl

/-- Primal flow feasibility of the Mattingley–Boyd uniform flow rate `numHeuristicAlpha`. -/
theorem isNumFlowFeasible_numHeuristicAlpha {R : Matrix p n ℝ} (hR : IsRoutingMatrix R)
    {s : n → ℝ} {θ_bar : p → ℝ} (hθ : ∀ i, 0 ≤ θ_bar i)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i)
    (hs : ∀ j, numHeuristicAlpha R θ_bar hact ≤ s j) :
    IsNumFlowFeasible R s θ_bar (fun _ ↦ numHeuristicAlpha R θ_bar hact) := by
  set α := numHeuristicAlpha R θ_bar hact
  refine ⟨fun i ↦ ?_, fun j ↦ ⟨numHeuristicAlpha_nonneg hθ hact, hs j⟩⟩
  have hload : (R *ᵥ fun _ : n ↦ α) i = α * numEdgeFlowCount R i := by
    simp only [mulVec, dotProduct, numEdgeFlowCount_apply, ← Finset.sum_mul, mul_comm]
  rw [hload]
  by_cases hi : 0 < numEdgeFlowCount R i
  · exact (mul_le_mul_of_nonneg_right (numHeuristicAlpha_le hact hi) hi.le).trans_eq
      (div_mul_cancel₀ (θ_bar i) hi.ne')
  · push Not at hi
    rw [le_antisymm hi (hR.numEdgeFlowCount_nonneg i), mul_zero]; exact hθ i

/-- Primal flow feasibility of the primal block `numHeuristicInit R θ_bar hact ∘ Sum.inl`. -/
theorem isNumFlowFeasible_numHeuristicInit_primal {R : Matrix p n ℝ} (hR : IsRoutingMatrix R)
    {s : n → ℝ} {θ_bar : p → ℝ} (hθ : ∀ i, 0 ≤ θ_bar i)
    (hact : ∃ i : p, 0 < numEdgeFlowCount R i)
    (hs : ∀ j, numHeuristicAlpha R θ_bar hact ≤ s j) :
    IsNumFlowFeasible R s θ_bar (numHeuristicInit R θ_bar hact ∘ Sum.inl) := by
  have heq : numHeuristicInit R θ_bar hact ∘ Sum.inl =
      fun _ : n ↦ numHeuristicAlpha R θ_bar hact := by ext j; simp
  rw [heq]; exact isNumFlowFeasible_numHeuristicAlpha hR hθ hact hs
end FiniteEdges
end HeuristicDefs

section PerturbationBounds
variable {Θ p n m : Type*} [Fintype p] [Fintype n] [Fintype m]
  [DecidableEq p] [DecidableEq n] [DecidableEq m]

/-- `1`-Lipschitz parameter sensitivity of `drResolventOp` with respect to `b θ`. -/
theorem norm_drResolventOp_param_sub_le (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ)
    (θ₁ θ₂ : Θ) (z : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drResolventOp A c b θ₁ z - drResolventOp A c b θ₂ z)‖ ≤
      ‖WithLp.toLp 2 (b θ₁ - b θ₂)‖ := by
  set du := drResolventOp A c b θ₁ z - drResolventOp A c b θ₂ z
  have hmul : (numSkewMat A + 1) *ᵥ du = Sum.elim (0 : n → ℝ) (b θ₂ - b θ₁) := by
    rw [mulVec_sub, numSkewMat_add_one_mulVec_drResolventOp,
      numSkewMat_add_one_mulVec_drResolventOp, numVecQ_def, numVecQ_def]; ext (j | i) <;> simp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct]
  have hpyth := dotProduct_numSkewMat_add_one_mulVec_eq_add A du; rw [hmul] at hpyth
  have hrhs : Sum.elim (0 : n → ℝ) (b θ₂ - b θ₁) ⬝ᵥ Sum.elim (0 : n → ℝ) (b θ₂ - b θ₁) =
      (b θ₁ - b θ₂) ⬝ᵥ (b θ₁ - b θ₂) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Pi.sub_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hskew : 0 ≤ (numSkewMat A *ᵥ du) ⬝ᵥ (numSkewMat A *ᵥ du) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

/-- `1`-Lipschitz parameter sensitivity of `drStepOp` with respect to `b θ` for every `A`. -/
theorem norm_drStepOp_param_sub_le (A : Matrix m n ℝ) (c : n → ℝ) (b : Θ → m → ℝ)
    (θ₁ θ₂ : Θ) (z : n ⊕ m → ℝ) :
    ‖WithLp.toLp 2 (drStepOp A c b θ₁ z - drStepOp A c b θ₂ z)‖ ≤
      ‖WithLp.toLp 2 (b θ₁ - b θ₂)‖ := by
  set u₁ := drResolventOp A c b θ₁ z; set u₂ := drResolventOp A c b θ₂ z
  set v₁ := (2 : ℝ) • u₁ - z; set v₂ := (2 : ℝ) • u₂ - z
  set dp := numConeProj v₁ - numConeProj v₂; set du := u₁ - u₂
  have hdv : v₁ - v₂ = (2 : ℝ) • du := by dsimp [v₁, v₂, du]; ext k; simp; ring
  have hfne : 0 ≤ dp ⬝ᵥ ((2 : ℝ) • du - dp) := by
    simpa only [hdv] using dotProduct_numConeProj_sub_nonneg v₁ v₂
  have hstep : drStepOp A c b θ₁ z - drStepOp A c b θ₂ z = dp - du := by
    rw [drStepOp_eq_add_sub_drResolventOp, drStepOp_eq_add_sub_drResolventOp]
    dsimp [dp, du, v₁, v₂]; abel
  have hle_du : ‖WithLp.toLp 2 (drStepOp A c b θ₁ z - drStepOp A c b θ₂ z)‖ ≤
      ‖WithLp.toLp 2 du‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hstep, norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct]
    have hid : du ⬝ᵥ du - (dp - du) ⬝ᵥ (dp - du) = dp ⬝ᵥ ((2 : ℝ) • du - dp) := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm du dp]; ring
    linarith
  exact hle_du.trans (norm_drResolventOp_param_sub_le A c b θ₁ θ₂ z)

/-- Exact capacity perturbation bound `‖drStepOp ... θ₁ z - drStepOp ... θ₂ z‖_2 ≤ ‖θ₁ - θ₂‖_2`. -/
theorem norm_drStepOp_numVecB_sub_le (R : Matrix p n ℝ) (w s : n → ℝ) (θ₁ θ₂ : p → ℝ)
    (z : n ⊕ (p ⊕ (n ⊕ n)) → ℝ) :
    ‖WithLp.toLp 2 (drStepOp (numMatA R) (-w) (numVecB s) θ₁ z -
      drStepOp (numMatA R) (-w) (numVecB s) θ₂ z)‖ ≤ ‖WithLp.toLp 2 (θ₁ - θ₂)‖ := by
  have hb : ‖WithLp.toLp 2 (numVecB s θ₁ - numVecB s θ₂)‖ = ‖WithLp.toLp 2 (θ₁ - θ₂)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct, numVecB_def, numVecB_def]
    simp [dotProduct, Fintype.sum_sum_type]
  exact (norm_drStepOp_param_sub_le (numMatA R) (-w) (numVecB s) θ₁ θ₂ z).trans_eq hb

/-- Vanishing squared residual at a representative fixed point `z_bar` for every horizon `K`. -/
theorem vpResidualSq_drStepOp_eq_zero_of_isFixedPt {A : Matrix m n ℝ} {c : n → ℝ}
    {b : Θ → m → ℝ} {θ_bar : Θ} {z_bar : n ⊕ m → ℝ}
    (hz : Function.IsFixedPt (drStepOp A c b θ_bar) z_bar) (K : ℕ) :
    vpResidualSq (drStepOp A c b) K (z_bar, θ_bar) = 0 := by
  rw [vpResidualSq_mk, hz.iterate K, hz.iterate (K - 1), sub_self]; simp

/-- Representative warm-start verification bound on `numCapacityBall θ_bar r` (`0 ≤ r`, `1 ≤ K`). -/
theorem isVerifiedWithin_drStepOp_numCapacityBall_of_isFixedPt {R : Matrix p n ℝ}
    {w s : n → ℝ} {θ_bar : p → ℝ} {z_bar : n ⊕ (p ⊕ (n ⊕ n)) → ℝ}
    (hz : Function.IsFixedPt (drStepOp (numMatA R) (-w) (numVecB s) θ_bar) z_bar)
    {r : ℝ} (hr : 0 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    IsVerifiedWithin (drStepOp (numMatA R) (-w) (numVecB s)) {z_bar}
      (numCapacityBall θ_bar r) K (r ^ 2) := by
  have hmon : ∀ (k : ℕ) (θ : p → ℝ), 1 ≤ k →
      vpResidualSq (drStepOp (numMatA R) (-w) (numVecB s)) k (z_bar, θ) ≤
        vpResidualSq (drStepOp (numMatA R) (-w) (numVecB s)) 1 (z_bar, θ) := by
    intro k θ hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (vpResidualSq_drStepOp_succ_le (numMatA R) (-w) (numVecB s)
        (Nat.le_add_left 1 d) z_bar θ).trans (ih (Nat.le_add_left 1 d))
  rw [isVerifiedWithin_iff]; intro z₀ hz₀ θ hθ; rw [Set.mem_singleton_iff.mp hz₀]
  refine (hmon K θ hK).trans ?_
  rw [vpResidualSq_mk]; simp only [Nat.sub_self, Function.iterate_one, Function.iterate_zero, id_eq]
  have hsub : drStepOp (numMatA R) (-w) (numVecB s) θ z_bar - z_bar =
      drStepOp (numMatA R) (-w) (numVecB s) θ z_bar -
        drStepOp (numMatA R) (-w) (numVecB s) θ_bar z_bar := by rw [hz.eq]
  rw [hsub]
  exact (sq_le_sq₀ (norm_nonneg _) hr).mpr
    ((norm_drStepOp_numVecB_sub_le R w s θ θ_bar z_bar).trans (mem_numCapacityBall_iff.mp hθ))
end PerturbationBounds
end WarmStarting

/-! ### 5. Concrete `[Nontrivial]` `Fin 2` Witnesses and Warm/Cold/Heuristic Crossover -/

section Witnesses

/-- Active positive and negative witnesses on `Fin 2` for `IsRoutingMatrix`, `IsNumFlowFeasible`,
`IsNumOptimal`, `numCone`, `numDualCone`, `IsLpComplementarity`, and `IsDrStepRel`. -/
theorem num_predicates_witnesses_fin2 :
    let R1 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rbad : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let w : Fin 2 → ℝ := ![1, 1]
    let s : Fin 2 → ℝ := ![1, 1]
    let θ : Fin 2 → ℝ := ![1, 1]
    IsRoutingMatrix R1 ∧ ¬ IsRoutingMatrix Rbad ∧
      IsNumFlowFeasible R1 s θ ![1, 1] ∧ ¬ IsNumFlowFeasible R1 s θ ![2, 0] ∧
      IsNumOptimal R1 w s θ ![1, 1] ∧ ¬ IsNumOptimal R1 w s θ ![0, 0] ∧
      (Sum.elim ![1, -1] ![0, 2] : Fin 2 ⊕ Fin 2 → ℝ) ∈ numCone (Fin 2) (Fin 2) ∧
      (Sum.elim ![1, 0] ![-1, 2] : Fin 2 ⊕ Fin 2 → ℝ) ∉ numCone (Fin 2) (Fin 2) ∧
      (Sum.elim ![0, 0] ![1, 2] : Fin 2 ⊕ Fin 2 → ℝ) ∈ numDualCone (Fin 2) (Fin 2) ∧
      (Sum.elim ![1, 0] ![1, 2] : Fin 2 ⊕ Fin 2 → ℝ) ∉ numDualCone (Fin 2) (Fin 2) ∧
      IsLpComplementarity (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1] ![1, 1]
        (Sum.elim ![1, 1] ![1, 1]) ∧
      ¬ IsLpComplementarity (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1] ![1, 1]
        (Sum.elim ![0, 0] ![1, 1]) ∧
      IsDrStepRel (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ : Unit ↦ 0) () 0 0 ∧
      ¬ IsDrStepRel (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ : Unit ↦ 0) () 0
        (Sum.elim ![1, 0] 0) := by
  intro R1 Rbad w s θ
  have hfeas11 : IsNumFlowFeasible R1 s θ ![1, 1] := isNumFlowFeasible_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [R1, θ], fun j ↦ by fin_cases j <;> norm_num [s]⟩
  have hdr0 : drStepOp (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ : Unit ↦ 0) () 0 = 0 := by
    have hu0 : drResolventOp (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ : Unit ↦ 0) () 0 = 0 :=
      ((eq_drResolventOp_iff _ _ _ () 0 0).mpr (by ext (j | i) <;> simp)).symm
    rw [drStepOp_eq_add_sub_drResolventOp, hu0]; ext (j | i) <;> simp
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [R1], ?_, hfeas11, ?_, ?_, ?_,
    fun i ↦ by fin_cases i <;> norm_num, fun hbad ↦ by have h0 := hbad 0; norm_num at h0,
    ⟨fun j ↦ by fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> norm_num⟩,
    fun ⟨hl, _⟩ ↦ by have h0 := hl 0; norm_num at h0, ?_, ?_,
    by rw [isDrStepRel_iff_eq_drStepOp, hdr0], ?_⟩
  · intro hbad; rcases hbad 0 0 with h0 | h1
    · norm_num [Rbad] at h0
    · norm_num [Rbad] at h1
  · rw [isNumFlowFeasible_iff]; intro ⟨hcap, _⟩; have h0 := hcap 0; norm_num [R1, θ] at h0
  · rw [isNumOptimal_iff]; refine ⟨hfeas11, fun y hy ↦ ?_⟩
    have hy0 := (hy.2 0).2; have hy1 := (hy.2 1).2
    simp only [numUtility_def, dotProduct, Fin.sum_univ_two, w, s, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy0 hy1 ⊢; linarith
  · rw [isNumOptimal_iff]; intro ⟨_, hmax⟩; have hle := hmax ![1, 1] hfeas11
    norm_num [numUtility_def, dotProduct, Fin.sum_univ_two, w] at hle
  · rw [isLpComplementarity_sumElim_iff_isQPKKT, Optimization.isQPKKT_iff,
      Optimization.isQPFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num, by ext j; fin_cases j <;> norm_num⟩
  · rw [isLpComplementarity_sumElim_iff_isQPKKT, Optimization.isQPKKT_iff]
    intro ⟨_, _, hcomp, _⟩; have h0 := hcomp 0; norm_num at h0
  · rw [isDrStepRel_iff_eq_drStepOp, hdr0]; intro hbad
    have h0 := congrFun hbad (Sum.inl 0); norm_num at h0

private def numWitnessVec (x c yneg ypos : ℝ) : Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) → ℝ :=
  Sum.elim (fun _ ↦ x) (Sum.elim (fun _ ↦ c) (Sum.elim (fun _ ↦ yneg) (fun _ ↦ ypos)))

private lemma numWitnessVec_congr {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    numWitnessVec a₁ b₁ c₁ d₁ = numWitnessVec a₂ b₂ c₂ d₂ := by subst ha hb hc hd; rfl

private lemma drStepOp_numWitnessVec {x c yneg ypos ux : ℝ}
    (hux : 4 * ux = x - c + yneg - ypos + 3) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![1, 1]
    let s : Fin 2 → ℝ := ![1, 1]
    let θ_bar : Fin 2 → ℝ := ![1, 1]
    drStepOp (numMatA R) (-w) (numVecB s) θ_bar (numWitnessVec x c yneg ypos) =
      numWitnessVec (2 * ux - x + x - ux)
        (c + max (2 * (c - 1 + ux) - c) 0 - (c - 1 + ux))
        (yneg + max (2 * (yneg - ux) - yneg) 0 - (yneg - ux))
        (ypos + max (2 * (ypos - 1 + ux) - ypos) 0 - (ypos - 1 + ux)) := by
  intro R w s θ_bar
  have hs_one : ∀ k : Fin 2, s k = 1 := fun k ↦ by fin_cases k <;> rfl
  let z := numWitnessVec x c yneg ypos
  let u := numWitnessVec ux (c - 1 + ux) (yneg - ux) (ypos - 1 + ux)
  have hu : drResolventOp (numMatA R) (-w) (numVecB s) θ_bar z = u := by
    refine ((eq_drResolventOp_iff (numMatA R) (-w) (numVecB s) θ_bar z u).mpr ?_).symm
    have hmul : numSkewMat (numMatA R) *ᵥ u =
        Sum.elim ((numMatA R)ᵀ *ᵥ (u ∘ Sum.inr)) (-(numMatA R *ᵥ (u ∘ Sum.inl))) := by
      simpa only [Sum.elim_comp_inl_inr] using
        numSkewMat_mulVec_sumElim (numMatA R) (u ∘ Sum.inl) (u ∘ Sum.inr)
    rw [add_mulVec, one_mulVec, hmul, numMatA_mulVec]
    ext (j | (i | (j | j)))
    · fin_cases j <;> (
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, transpose_apply, numMatA_inl,
          numMatA_inr_inl, numMatA_inr_inr, Matrix.one_apply, Matrix.neg_apply, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ite_true, ite_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, R, w, z, u, numWitnessVec,
          Function.comp_apply, numVecQ_inl]
        linarith)
    · fin_cases i <;> (
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Sum.elim_inr, Sum.elim_inl, mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          one_ne_zero, zero_ne_one, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
          R, s, θ_bar, z, u, numWitnessVec, Function.comp_apply, numVecQ_inr, numVecB_inl]
        linarith)
    · fin_cases j <;> (
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Sum.elim_inr, Sum.elim_inl, s, θ_bar,
          z, u, numWitnessVec, Function.comp_apply, numVecQ_inr, numVecB_inr_inl]
        linarith)
    · fin_cases j <;> (
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Sum.elim_inr, Sum.elim_inl, z, u,
          numWitnessVec, Function.comp_apply, numVecQ_inr, numVecB_inr_inr, hs_one]
        linarith)
  rw [drStepOp_eq_add_sub_drResolventOp, hu]
  ext (j | (i | (j | j))) <;>
    simp [u, numWitnessVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma norm_sq_numWitnessVec_sub (x₁ c₁ yn₁ yp₁ x₂ c₂ yn₂ yp₂ : ℝ) :
    ‖WithLp.toLp 2 (numWitnessVec x₁ c₁ yn₁ yp₁ - numWitnessVec x₂ c₂ yn₂ yp₂)‖ ^ 2 =
      2 * ((x₁ - x₂) ^ 2 + (c₁ - c₂) ^ 2 + (yn₁ - yn₂) ^ 2 + (yp₁ - yp₂) ^ 2) := by
  rw [norm_toLp_two_sq_eq_dotProduct]
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.sub_apply, numWitnessVec,
    Sum.elim_inl, Sum.elim_inr]; ring

/-- **Nontrivial `Fin 2 × Fin 2` Warm / Cold / Mattingley–Boyd Heuristic Comparison Theorem**:
For `R = 1` ($2$ edges, $2$ flows), weights `w = ![1, 1]`, saturations `s = ![1, 1]`, and
representative capacities `θ_bar = ![1, 1]`, warm start achieves `0` squared residual at all `K`,
heuristic start (`2`) beats cold start (`5 / 2`) at `K = 1`, and **cold start (`1 / 4`) crosses
below and strictly beats the Mattingley–Boyd heuristic start (`1 / 2`)** at `K = 2`. -/
theorem num_warm_cold_heuristic_comparison_fin2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![1, 1]
    let s : Fin 2 → ℝ := ![1, 1]
    let θ_bar : Fin 2 → ℝ := ![1, 1]
    let T := drStepOp (numMatA R) (-w) (numVecB s)
    ∃ (hact : ∃ i : Fin 2, 0 < numEdgeFlowCount R i)
      (z_warm : Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) → ℝ),
      let z_heur := numHeuristicInit R θ_bar hact
      IsRoutingMatrix R ∧ numHeuristicAlpha R θ_bar hact = 1 ∧
        IsNumFlowFeasible R s θ_bar (z_heur ∘ Sum.inl) ∧
        Function.IsFixedPt (T θ_bar) z_warm ∧
        IsLpComplementarity (numMatA R) (-w) (numVecB s θ_bar)
          (drResolventOp (numMatA R) (-w) (numVecB s) θ_bar z_warm) ∧
        vpResidualSq T 1 (z_warm, θ_bar) = 0 ∧ vpResidualSq T 1 (z_heur, θ_bar) = 2 ∧
        vpResidualSq T 1 (0, θ_bar) = 5 / 2 ∧ vpResidualSq T 2 (z_warm, θ_bar) = 0 ∧
        vpResidualSq T 2 (0, θ_bar) = 1 / 4 ∧ vpResidualSq T 2 (z_heur, θ_bar) = 1 / 2 ∧
        vpResidualSq T 2 (z_warm, θ_bar) < vpResidualSq T 2 (0, θ_bar) ∧
        vpResidualSq T 2 (0, θ_bar) < vpResidualSq T 2 (z_heur, θ_bar) := by
  intro R w s θ_bar T
  have hR : IsRoutingMatrix R := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [R]
  have hcount : ∀ i : Fin 2, numEdgeFlowCount R i = 1 := fun i ↦ by
    fin_cases i <;> simp [numEdgeFlowCount_apply, Fin.sum_univ_two, R]
  have hpos0 : 0 < numEdgeFlowCount R 0 := by rw [hcount 0]; exact zero_lt_one
  have hact : ∃ i : Fin 2, 0 < numEdgeFlowCount R i := ⟨0, hpos0⟩
  have halpha_le : numHeuristicAlpha R θ_bar hact ≤ 1 := by
    have hle := numHeuristicAlpha_le (θ_bar := θ_bar) hact hpos0
    rw [hcount 0] at hle; simpa [θ_bar] using hle
  have halpha : numHeuristicAlpha R θ_bar hact = 1 := le_antisymm halpha_le
    (le_numHeuristicAlpha_iff.mpr fun i _ ↦ by rw [hcount i]; fin_cases i <;> norm_num [θ_bar])
  let z_warm := numWitnessVec 1 1 1 0
  refine ⟨hact, z_warm, ?_⟩; intro z_heur
  have hz_heur_eq : z_heur = numWitnessVec 1 0 0 0 := by
    ext (j | (i | (j | j))) <;> simp [z_heur, numHeuristicInit_inl, numHeuristicInit_inr,
      halpha, numWitnessVec]
  have hz0_eq : (0 : Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) → ℝ) = numWitnessVec 0 0 0 0 := by
    ext (j | (i | (j | j))) <;> rfl
  have hwarm_fp : Function.IsFixedPt (T θ_bar) z_warm := by
    have h := drStepOp_numWitnessVec (x := 1) (c := 1) (yneg := 1) (ypos := 0) (ux := 1)
      (by norm_num)
    dsimp [Function.IsFixedPt, T, z_warm] at h ⊢
    rw [h]; apply numWitnessVec_congr <;> norm_num
  have hcold1 : T θ_bar (numWitnessVec 0 0 0 0) =
      numWitnessVec (3 / 4) (1 / 4) (3 / 4) (1 / 4) := by
    have h := drStepOp_numWitnessVec (x := 0) (c := 0) (yneg := 0) (ypos := 0) (ux := 3 / 4)
      (by norm_num)
    dsimp [T] at h ⊢; rw [h]; apply numWitnessVec_congr <;> norm_num
  have hcold2 : T θ_bar (numWitnessVec (3 / 4) (1 / 4) (3 / 4) (1 / 4)) =
      numWitnessVec 1 (1 / 4) 1 (1 / 4) := by
    have h := drStepOp_numWitnessVec (x := 3 / 4) (c := 1 / 4) (yneg := 3 / 4) (ypos := 1 / 4)
      (ux := 1) (by norm_num)
    dsimp [T] at h ⊢; rw [h]; apply numWitnessVec_congr <;> norm_num
  have hheur1 : T θ_bar (numWitnessVec 1 0 0 0) = numWitnessVec 1 0 1 0 := by
    have h := drStepOp_numWitnessVec (x := 1) (c := 0) (yneg := 0) (ypos := 0) (ux := 1)
      (by norm_num)
    dsimp [T] at h ⊢; rw [h]; apply numWitnessVec_congr <;> norm_num
  have hheur2 : T θ_bar (numWitnessVec 1 0 1 0) =
      numWitnessVec (5 / 4) (1 / 4) (5 / 4) (1 / 4) := by
    have h := drStepOp_numWitnessVec (x := 1) (c := 0) (yneg := 1) (ypos := 0) (ux := 5 / 4)
      (by norm_num)
    dsimp [T] at h ⊢; rw [h]; apply numWitnessVec_congr <;> norm_num
  have hres_c1 : vpResidualSq T 1 (0, θ_bar) = 5 / 2 := by
    rw [vpResidualSq_mk, hz0_eq]; simp only [Nat.sub_self, Function.iterate_one,
      Function.iterate_zero, id_eq, hcold1, norm_sq_numWitnessVec_sub]; norm_num
  have hres_c2 : vpResidualSq T 2 (0, θ_bar) = 1 / 4 := by
    rw [vpResidualSq_mk, hz0_eq]; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, hcold1, hcold2, norm_sq_numWitnessVec_sub]; norm_num
  have hres_h1 : vpResidualSq T 1 (z_heur, θ_bar) = 2 := by
    rw [vpResidualSq_mk, hz_heur_eq]; simp only [Nat.sub_self, Function.iterate_one,
      Function.iterate_zero, id_eq, hheur1, norm_sq_numWitnessVec_sub]; norm_num
  have hres_h2 : vpResidualSq T 2 (z_heur, θ_bar) = 1 / 2 := by
    rw [vpResidualSq_mk, hz_heur_eq]; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, hheur1, hheur2, norm_sq_numWitnessVec_sub]; norm_num
  have hres_w1 : vpResidualSq T 1 (z_warm, θ_bar) = 0 :=
    vpResidualSq_drStepOp_eq_zero_of_isFixedPt hwarm_fp 1
  have hres_w2 : vpResidualSq T 2 (z_warm, θ_bar) = 0 :=
    vpResidualSq_drStepOp_eq_zero_of_isFixedPt hwarm_fp 2
  exact ⟨hR, halpha,
    isNumFlowFeasible_numHeuristicInit_primal hR (fun i ↦ by fin_cases i <;> norm_num [θ_bar])
      hact (fun j ↦ by rw [halpha]; fin_cases j <;> norm_num [s]),
    hwarm_fp,
    (isFixedPt_drStepOp_iff_isLpComplementarity (numMatA R) (-w) (numVecB s) θ_bar z_warm).mp
      hwarm_fp,
    hres_w1, hres_h1, hres_c1, hres_w2, hres_c2, hres_h2, by linarith, by linarith⟩
end Witnesses

end Papers.arxiv_2403_03331
